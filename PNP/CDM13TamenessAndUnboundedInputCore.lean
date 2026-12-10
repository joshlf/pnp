/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CDM13TensorContractionCore

/-!
# CDM '13 Total Tameness (`Thm 20`, `Prop 14`, `Lem 13`) & Unbounded Input Reduction (`Prop 16`)

This module formalizes Sections 4.2, 4.3, and 6 of Florent Capelli, Arnaud Durand, and Stefan
Mengel, *The Arithmetic Complexity of Tensor Contractions*, *STACS 2013*, LIPIcs Vol. 20,
pp. 365–376, `https://doi.org/10.4230/LIPIcs.STACS.2013.365` (journal version: *Theory of
Computing Systems* 58(4), pp. 506–527, 2016, `https://doi.org/10.1007/s00224-015-9630-8`),
uniformly over every commutative ring `[CommRing R]`.

## Core Components & Verified Errata Repairs

1. **Unified Non-Sketched Zero-Blowup Total Tameness (`Lemma 13`, `Proposition 14`, `Theorem 20`):**
   Defines `IsTame` (Definition 11) and `IsTotallyTame` (Definition 12) and constructs a complete,
   structurally recursive algorithm `tameContractVec` + `makeTotallyTame` for general
   `{*_{i,j}}`-formulas. Preserves exact tensor value, exact `rawSize`, exact `repSize`,
   exact `inputDim`, exact `maxOrder`, and `IsStdFormula` across all axis cases without any
   asymmetric `inputDim` restriction.
2. **Repaired Unbounded Input-Dimension Reduction (`Proposition 16`):**
   Constructs computable mixed-radix bijection `decodeIdx` / `encodeIdx` and the `inputDim ≤ 3`
   standard `{*}`-formula `prop16Formula T = (E * (T₁ * ⋯ * Tᵣ)) * E` computing any `r`-dimensional
   input tensor `T` (`r ≥ 1`, `L = ‖T‖`), proving the exact raw size identity
   `rawSize = r + 1 + 2 * L + L ^ 2 * T.dims.sum` and exact representation size
   `repSize = 4 * r + 3 + 2 * L + L ^ 2 * T.dims.sum`.
3. **Formalized Counterexamples to Printed `Proposition 16` & `Definition 5`:**
   - Proves `cdm13_prop_16_published_bound_counterexample`: on shape `[1, 1, 2]` (`24 > 22`) and
     `List.replicate 10 1` (`23 > 14`), the printed bound `r + 1 + L + 2 * L ^ 3` fails, while
     proving it holds whenever every axis extent satisfies `2 ≤ nᵢ`.
   - Proves `cdm13_def_5_trivial_axis_blowup`: under raw `rawSize`, shape `List.replicate r 1`
     has `rawSize = 1` yet expands to `2 * r + 3`, whereas under `repSize`,
     `eliminateHighDimInputs F` reduces any `{*_{i,j}}`-formula to `inputDim ≤ 3` with polynomial
     bound `repSize ≤ 10 * (repSize F) ^ 4`.
-/

set_option autoImplicit false

namespace PNP.CDM13TamenessAndUnboundedInputCore

open scoped BigOperators
open PNP.CDM13TensorContractionCore

/-! ## Section 1: Tameness & Unified Zero-Blowup `Theorem 20` Construction -/

/-- **Tameness (CDM '13 Definition 11):** `F` is tame if `maxdim(F) ≤ max(dim(F), inputDim(F))`. -/
def IsTame {R : Type} {n : Nat} (F : GenTensorFormula R n) : Prop :=
  F.maxdim ≤ max F.dim F.inputDim

/-- **Total Tameness (CDM '13 Definition 12):** every subformula of `F` is tame. -/
def IsTotallyTame {R : Type} {n : Nat} : GenTensorFormula R n → Prop
  | .leaf _ => True
  | .contract i j F₁ F₂ =>
      IsTame (.contract i j F₁ F₂) ∧ IsTotallyTame F₁ ∧ IsTotallyTame F₂

/-- Every totally tame formula is tame. -/
theorem IsTotallyTame.isTame {R : Type} {n : Nat} :
    ∀ {F : GenTensorFormula R n}, IsTotallyTame F → IsTame F
  | .leaf _, _ => by simp [IsTame, GenTensorFormula.maxdim, GenTensorFormula.dim,
      GenTensorFormula.inputDim]
  | .contract _ _ _ _, h => h.1

/-- Helper contracting a tensor formula `F` with a 1D vector formula `E` at axis `c` of `F`:
`side = true` builds `F *_{c,0} E`, while `side = false` builds `E *_{0,c} F`. -/
def mkVecContract {R : Type} {n : Nat} (side : Bool)
    (F : GenTensorFormula R n) (c : Nat) (E : GenTensorFormula R n) : GenTensorFormula R n :=
  if side then .contract c 0 F E else .contract 0 c E F

private theorem eraseIdx_zero_eq_nil_of_dim_one {ds : List Nat} (h : ds.length = 1) :
    ds.eraseIdx 0 = [] := by
  cases ds with
  | nil => simp at h
  | cons _ tl =>
      cases tl with
      | nil => rfl
      | cons _ _ => simp at h

private theorem mkVecContract_dims {R : Type} {n : Nat} (side : Bool)
    (F E : GenTensorFormula R n) (c : Nat) (hE : E.dim = 1) :
    (mkVecContract side F c E).dims = F.dims.eraseIdx c := by
  have hE0 : E.dims.eraseIdx 0 = [] := eraseIdx_zero_eq_nil_of_dim_one hE
  cases side <;> simp [mkVecContract, GenTensorFormula.dims, hE0]

private theorem mkVecContract_wellFormed {R : Type} {n : Nat} (side : Bool)
    {F E : GenTensorFormula R n} {c : Nat}
    (hFw : F.WellFormed = true) (hEw : E.WellFormed = true)
    (hE : E.dim = 1) (hc : c < F.dim) (hm : F.dims.getD c 0 = E.dims.getD 0 0) :
    (mkVecContract side F c E).WellFormed = true := by
  have h0 : 0 < E.dim := by omega
  cases side
  · simp only [mkVecContract, Bool.false_eq_true, ↓reduceIte, GenTensorFormula.WellFormed,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨hEw, hFw⟩, h0⟩, hc⟩, hm.symm⟩
  · simp only [mkVecContract, ↓reduceIte, GenTensorFormula.WellFormed,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨hFw, hEw⟩, hc⟩, h0⟩, hm⟩

private theorem mkVecContract_eval {R S : Type} [CommSemiring R] [CommSemiring S] {n : Nat}
    (side : Bool) (φ : R →+* S) (x : Fin n → S)
    {F E : GenTensorFormula R n} {c : Nat}
    (hE : E.dim = 1) (hm : F.dims.getD c 0 = E.dims.getD 0 0) :
    (mkVecContract side F c E).eval φ x = contractIJ c 0 (F.eval φ x) (E.eval φ x) := by
  cases side
  · simp only [mkVecContract, Bool.false_eq_true, ↓reduceIte, GenTensorFormula.eval]
    exact contractIJ_vec_comm (by simpa using hE) (by simpa using hm.symm)
  · rfl

private theorem mkVecContract_rawSize {R : Type} {n : Nat} (side : Bool)
    (F E : GenTensorFormula R n) (c : Nat) :
    (mkVecContract side F c E).rawSize = F.rawSize + E.rawSize + 1 := by
  cases side
  · simp only [mkVecContract, Bool.false_eq_true, ↓reduceIte, GenTensorFormula.rawSize]; omega
  · rfl

private theorem mkVecContract_repSize {R : Type} {n : Nat} (side : Bool)
    (F E : GenTensorFormula R n) (c : Nat) :
    (mkVecContract side F c E).repSize = F.repSize + E.repSize + 1 := by
  cases side
  · simp only [mkVecContract, Bool.false_eq_true, ↓reduceIte, GenTensorFormula.repSize]; omega
  · rfl

private theorem mkVecContract_inputDim {R : Type} {n : Nat} (side : Bool)
    (F E : GenTensorFormula R n) (c : Nat) :
    (mkVecContract side F c E).inputDim = max F.inputDim E.inputDim := by
  cases side <;> simp [mkVecContract, GenTensorFormula.inputDim, max_comm]

private theorem mkVecContract_maxOrder {R : Type} {n : Nat} (side : Bool)
    (F E : GenTensorFormula R n) (c : Nat) :
    (mkVecContract side F c E).maxOrder = max F.maxOrder E.maxOrder := by
  cases side <;> simp [mkVecContract, GenTensorFormula.maxOrder, max_comm]

private theorem mkVecContract_isStd {R : Type} {n : Nat} (side : Bool)
    {F E : GenTensorFormula R n} {c : Nat}
    (hFs : F.IsStdFormula = true) (hEs : E.IsStdFormula = true) (hE : E.dim = 1)
    (hR : side = true → c = F.dim - 1) (hL : side = false → c = 0) :
    (mkVecContract side F c E).IsStdFormula = true := by
  cases side
  · simp only [mkVecContract, Bool.false_eq_true, ↓reduceIte, GenTensorFormula.IsStdFormula,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨hEs, hFs⟩, by omega⟩, hL rfl⟩
  · simp only [mkVecContract, ↓reduceIte, GenTensorFormula.IsStdFormula,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨hFs, hEs⟩, hR rfl⟩, trivial⟩

private theorem mkVecContract_maxdim_eq {R : Type} {n : Nat} (side : Bool)
    (F E : GenTensorFormula R n) (c : Nat) (hE : E.dim = 1) :
    (mkVecContract side F c E).maxdim =
      max (F.dims.eraseIdx c).length (max F.maxdim E.maxdim) := by
  have hE0 : E.dims.eraseIdx 0 = [] := eraseIdx_zero_eq_nil_of_dim_one hE
  cases side
  · simp only [mkVecContract, Bool.false_eq_true, ↓reduceIte, GenTensorFormula.maxdim, hE0,
      List.nil_append, max_comm E.maxdim F.maxdim]
  · simp only [mkVecContract, ↓reduceIte, GenTensorFormula.maxdim, hE0, List.append_nil]

/-- **Unified Non-Sketched Vector-Contraction Tameness Algorithm (`tameContractVec`):**
Given totally tame `F` (`dim F ≥ 1`) and totally tame 1D vector `E` (`dim E = 1`), contracts
axis `c` of `F` with axis `0` of `E` (`side = true` for right `F *_{c,0} E`, `side = false`
for left `E *_{0,c} F`) while maintaining total tameness, exact tensor value, exact `rawSize`,
exact `repSize`, and `IsStdFormula`. Structural recursion on `F` terminates unconditionally. -/
def tameContractVec {R : Type} {n : Nat} (side : Bool) :
    GenTensorFormula R n → Nat → GenTensorFormula R n → GenTensorFormula R n
  | .leaf T, c, E => mkVecContract side (.leaf T) c E
  | .contract i j F₁ F₂, c, E =>
      let k₁ := F₁.dim
      let k₂ := F₂.dim
      if k₁ ≤ 1 ∨ k₂ ≤ 1 then
        mkVecContract side (.contract i j F₁ F₂) c E
      else if c < k₁ - 1 then
        let a := if c < i then c else c + 1
        let i' := if c < i then i - 1 else i
        let G₁ := tameContractVec side F₁ a E
        if k₁ = 2 then
          tameContractVec false F₂ j G₁
        else
          .contract i' j G₁ F₂
      else
        let c₂ := c - (k₁ - 1)
        let b := if c₂ < j then c₂ else c₂ + 1
        let j' := if c₂ < j then j - 1 else j
        let G₂ := tameContractVec side F₂ b E
        if k₂ = 2 then
          tameContractVec true F₁ i G₂
        else
          .contract i j' F₁ G₂

/-- Complete specification of `tameContractVec` covering all axis cases and arbitrary
`inputDim E` vs `inputDim F`, proving exact tensor value, total tameness, exact `rawSize`
and `repSize` preservation, and `IsStdFormula` preservation. -/
theorem tameContractVec_spec {R : Type} [CommSemiring R] {n : Nat} :
    ∀ (F : GenTensorFormula R n) (side : Bool) (c : Nat) (E : GenTensorFormula R n),
      F.WellFormed = true → E.WellFormed = true →
      IsTotallyTame F → IsTotallyTame E →
      E.dim = 1 → c < F.dim → F.dims.getD c 0 = E.dims.getD 0 0 →
      let G := tameContractVec side F c E
      G.WellFormed = true ∧
      G.dims = F.dims.eraseIdx c ∧
      IsTotallyTame G ∧
      G.rawSize = F.rawSize + E.rawSize + 1 ∧
      G.repSize = F.repSize + E.repSize + 1 ∧
      G.inputDim = max F.inputDim E.inputDim ∧
      G.maxOrder = max F.maxOrder E.maxOrder ∧
      (F.IsStdFormula = true → E.IsStdFormula = true →
        (side = true → c = F.dim - 1) → (side = false → c = 0) →
        G.IsStdFormula = true) ∧
      (∀ {S : Type} [CommSemiring S] (φ : R →+* S) (x : Fin n → S),
        G.eval φ x = contractIJ c 0 (F.eval φ x) (E.eval φ x))
  | .leaf T, side, c, E, hFw, hEw, _, hEt, hEd, hc, hm => by
      dsimp only [tameContractVec]
      have hE_in : 1 ≤ E.inputDim :=
        GenTensorFormula.one_le_inputDim_of_dim_pos hEw (by omega)
      have hE_md : E.maxdim ≤ E.inputDim := by
        have ht := hEt.isTame; unfold IsTame at ht; omega
      have hdims := mkVecContract_dims side (.leaf T) E c hEd
      have hmd : (mkVecContract side (.leaf T) c E).maxdim ≤
          max (mkVecContract side (.leaf T) c E).dim (mkVecContract side (.leaf T) c E).inputDim := by
        rw [mkVecContract_maxdim_eq side (.leaf T) E c hEd, mkVecContract_inputDim]
        have hlen : (T.dims.eraseIdx c).length = T.dims.length - 1 :=
          List.length_eraseIdx_of_lt hc
        change max (T.dims.eraseIdx c).length (max T.dims.length E.maxdim) ≤ _
        rw [hlen]
        have h1 : T.dims.length ≤ max (mkVecContract side (.leaf T) c E).dim
            (max T.dims.length E.inputDim) :=
          le_trans (le_max_left _ _) (le_max_right _ _)
        have h2 : E.maxdim ≤ max (mkVecContract side (.leaf T) c E).dim
            (max T.dims.length E.inputDim) :=
          le_trans hE_md (le_trans (le_max_right _ _) (le_max_right _ _))
        have h3 : (GenTensorFormula.leaf T).inputDim = T.dims.length := rfl
        rw [h3]
        omega
      have htt : IsTotallyTame (mkVecContract side (.leaf T) c E) := by
        cases side
        · exact ⟨hmd, hEt, trivial⟩
        · exact ⟨hmd, trivial, hEt⟩
      exact ⟨mkVecContract_wellFormed side hFw hEw hEd hc hm, hdims, htt,
        mkVecContract_rawSize side (.leaf T) E c,
        mkVecContract_repSize side (.leaf T) E c,
        mkVecContract_inputDim side (.leaf T) E c,
        mkVecContract_maxOrder side (.leaf T) E c,
        fun hFs hEs hR hL => mkVecContract_isStd side hFs hEs hEd hR hL,
        fun φ x => mkVecContract_eval side φ x hEd hm⟩
  | .contract i j F₁ F₂, side, c, E, hFw, hEw, hFt, hEt, hEd, hc, hm => by
      have hFw' := hFw
      simp only [GenTensorFormula.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hFw'
      obtain ⟨⟨⟨⟨hF1w, hF2w⟩, hi⟩, hj⟩, hm12⟩ := hFw'
      obtain ⟨hFt_tame, hF1t, hF2t⟩ := hFt
      have hE_in : 1 ≤ E.inputDim :=
        GenTensorFormula.one_le_inputDim_of_dim_pos hEw (by omega)
      have hE_md : E.maxdim ≤ E.inputDim := by
        have ht := hEt.isTame; unfold IsTame at ht; omega
      have hF_dim : (GenTensorFormula.contract i j F₁ F₂).dim = F₁.dim + F₂.dim - 2 := by
        simp only [GenTensorFormula.dim, GenTensorFormula.dims, List.length_append,
          List.length_eraseIdx_of_lt hi, List.length_eraseIdx_of_lt hj]
        unfold GenTensorFormula.dim at hi hj; omega
      dsimp only [tameContractVec]
      by_cases hsmall : F₁.dim ≤ 1 ∨ F₂.dim ≤ 1
      · simp only [hsmall, ↓reduceIte]
        have hF_md_le_in : (GenTensorFormula.contract i j F₁ F₂).maxdim ≤
            (GenTensorFormula.contract i j F₁ F₂).inputDim := by
          unfold IsTame at hFt_tame
          have hbig : F₁.dim ≤ (GenTensorFormula.contract i j F₁ F₂).maxdim ∧
              F₂.dim ≤ (GenTensorFormula.contract i j F₁ F₂).maxdim := by
            have h1 := GenTensorFormula.dim_le_maxdim F₁
            have h2 := GenTensorFormula.dim_le_maxdim F₂
            simp only [GenTensorFormula.maxdim]
            exact ⟨le_trans h1 (le_trans (le_max_left _ _) (le_max_right _ _)),
                   le_trans h2 (le_trans (le_max_right _ _) (le_max_right _ _))⟩
          rcases hsmall with h1 | h2
          · have : F₁.dim = 1 := by omega
            omega
          · have : F₂.dim = 1 := by omega
            omega
        have hmd : IsTame (mkVecContract side (.contract i j F₁ F₂) c E) := by
          unfold IsTame
          rw [mkVecContract_maxdim_eq side _ E c hEd, mkVecContract_inputDim]
          have hlen : ((GenTensorFormula.contract i j F₁ F₂).dims.eraseIdx c).length =
              (GenTensorFormula.contract i j F₁ F₂).dim - 1 := List.length_eraseIdx_of_lt hc
          have hd_le : (GenTensorFormula.contract i j F₁ F₂).dim ≤
              (GenTensorFormula.contract i j F₁ F₂).maxdim := GenTensorFormula.dim_le_maxdim _
          omega
        have htt : IsTotallyTame (mkVecContract side (.contract i j F₁ F₂) c E) := by
          cases side
          · exact ⟨hmd, hEt, ⟨hFt_tame, hF1t, hF2t⟩⟩
          · exact ⟨hmd, ⟨hFt_tame, hF1t, hF2t⟩, hEt⟩
        exact ⟨mkVecContract_wellFormed side hFw hEw hEd hc hm,
          mkVecContract_dims side _ E c hEd, htt,
          mkVecContract_rawSize side _ E c,
          mkVecContract_repSize side _ E c,
          mkVecContract_inputDim side _ E c,
          mkVecContract_maxOrder side _ E c,
          fun hFs hEs hR hL => mkVecContract_isStd side hFs hEs hEd hR hL,
          fun φ x => mkVecContract_eval side φ x hEd hm⟩
      · simp only [hsmall, ↓reduceIte]
        have hk1 : 2 ≤ F₁.dim := by omega
        have hk2 : 2 ≤ F₂.dim := by omega
        have hdL_len : (F₁.dims.eraseIdx i).length = F₁.dim - 1 := List.length_eraseIdx_of_lt hi
        have hdR_len : (F₂.dims.eraseIdx j).length = F₂.dim - 1 := List.length_eraseIdx_of_lt hj
        by_cases hleft : c < F₁.dim - 1
        · simp only [hleft, ↓reduceIte]
          set a := if c < i then c else c + 1
          set i' := if c < i then i - 1 else i
          have ha_lt : a < F₁.dim := by
            dsimp only [a]; unfold GenTensorFormula.dim at hi hleft ⊢; split_ifs <;> omega
          have hi'_lt : i' < F₁.dim - 1 := by
            dsimp only [i']; unfold GenTensorFormula.dim at hi hleft ⊢; split_ifs <;> omega
          have hm_a : F₁.dims.getD a 0 = E.dims.getD 0 0 := by
            have hget : (GenTensorFormula.contract i j F₁ F₂).dims.getD c 0 =
                (F₁.dims.eraseIdx i).getD c 0 := by
              simp only [GenTensorFormula.dims]
              have hcL : c < (F₁.dims.eraseIdx i).length := by rw [hdL_len]; exact hleft
              rw [list_getD_eq_getElem _ _ (by rw [List.length_append]; omega),
                List.getElem_append_left hcL, ← list_getD_eq_getElem _ _ hcL]
            rw [← hm, hget]
            exact (getD_eraseIdx_shift F₁.dims hi hleft).symm
          have ih1 := tameContractVec_spec F₁ side a E hF1w hEw hF1t hEt hEd ha_lt hm_a
          set G₁ := tameContractVec side F₁ a E
          obtain ⟨hG1w, hG1d, hG1t, hG1raw, hG1rep, hG1in, hG1mo, hG1std, hG1ev⟩ := ih1
          have hG1_dim : G₁.dim = F₁.dim - 1 := by
            unfold GenTensorFormula.dim; rw [hG1d, List.length_eraseIdx_of_lt ha_lt]
          have hi'_get : G₁.dims.getD i' 0 = F₁.dims.getD i 0 := by
            rw [hG1d, getD_eraseIdx_shift F₁.dims ha_lt hi'_lt]
            congr 1; dsimp only [a, i']; split_ifs <;> omega
          have herase1 : (F₁.dims.eraseIdx i).eraseIdx c = (F₁.dims.eraseIdx a).eraseIdx i' := by
            dsimp only [a, i']; split_ifs with hci
            · exact eraseIdx_eraseIdx_lt F₁.dims hci
            · exact eraseIdx_eraseIdx_ge F₁.dims (Nat.le_of_not_lt hci)
          have hpush : ∀ {S : Type} [CommSemiring S] (φ : R →+* S) (x : Fin n → S),
              contractIJ c 0 ((GenTensorFormula.contract i j F₁ F₂).eval φ x) (E.eval φ x) =
                contractIJ i' j (G₁.eval φ x) (F₂.eval φ x) := by
            intro S _ φ x
            rw [hG1ev φ x]
            exact contractIJ_vec_push_left (F₁ := F₁.eval φ x) (F₂ := F₂.eval φ x)
              (E := E.eval φ x) (by simpa using hi) (by simpa using hleft)
              (by simpa using hEd) (by simpa [GenTensorFormula.dims] using hm)
          by_cases hk1_2 : F₁.dim = 2
          · simp only [hk1_2, ↓reduceIte]
            have hG1_dim1 : G₁.dim = 1 := by omega
            have hi'_zero : i' = 0 := by omega
            have hm_G1 : F₂.dims.getD j 0 = G₁.dims.getD 0 0 := by
              have h1 := hi'_get; rw [hi'_zero] at h1; rw [h1, ← hm12]
            have ih2 := tameContractVec_spec F₂ false j G₁ hF2w hG1w hF2t hG1t hG1_dim1 hj hm_G1
            obtain ⟨hGw, hGd, hGt, hGraw, hGrep, hGin, hGmo, hGstd, hGev⟩ := ih2
            have hF1_er : (F₁.dims.eraseIdx i).eraseIdx c = [] := by
              rw [herase1, ← hG1d, hi'_zero]
              exact eraseIdx_zero_eq_nil_of_dim_one hG1_dim1
            have hdims_eq : F₂.dims.eraseIdx j =
                (GenTensorFormula.contract i j F₁ F₂).dims.eraseIdx c := by
              simp only [GenTensorFormula.dims]
              rw [eraseIdx_append_left' (F₁.dims.eraseIdx i) (F₂.dims.eraseIdx j)
                (by rw [hdL_len]; exact hleft), hF1_er, List.nil_append]
            refine ⟨hGw, hGd.trans hdims_eq, hGt, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simp only [GenTensorFormula.rawSize]; omega
            · simp only [GenTensorFormula.repSize]; omega
            · rw [hGin, hG1in]; simp only [GenTensorFormula.inputDim]; omega
            · rw [hGmo, hG1mo]; simp only [GenTensorFormula.maxOrder]; omega
            · intro hFs hEs hR hL
              simp only [GenTensorFormula.IsStdFormula, Bool.and_eq_true, decide_eq_true_eq] at hFs
              obtain ⟨⟨⟨hF1s, hF2s⟩, hi_eq⟩, hj_eq⟩ := hFs
              have hside_f : side = false := by
                cases side
                · rfl
                · have hc_eq := hR rfl; omega
              have hG1s : G₁.IsStdFormula = true :=
                hG1std hF1s hEs (fun hs => absurd hs (by rw [hside_f]; decide))
                  (fun _ => by have hc0 := hL hside_f; dsimp only [a]; split_ifs <;> omega)
              exact hGstd hF2s hG1s (fun h => by cases h) (fun _ => hj_eq)
            · intro S _ φ x
              rw [hGev φ x, hpush φ x, hi'_zero]
              exact (contractIJ_vec_comm (by simpa using hG1_dim1)
                (by simpa using hm_G1.symm)).symm
          · simp only [hk1_2, ↓reduceIte]
            have hG1_ge2 : 2 ≤ G₁.dim := by omega
            have hdims_eq : (GenTensorFormula.contract i' j G₁ F₂).dims =
                (GenTensorFormula.contract i j F₁ F₂).dims.eraseIdx c := by
              simp only [GenTensorFormula.dims, hG1d]
              rw [eraseIdx_append_left' (F₁.dims.eraseIdx i) (F₂.dims.eraseIdx j)
                (by rw [hdL_len]; exact hleft), herase1]
            have hwf : (GenTensorFormula.contract i' j G₁ F₂).WellFormed = true := by
              simp only [GenTensorFormula.WellFormed, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨⟨⟨⟨hG1w, hF2w⟩, by omega⟩, hj⟩, hi'_get.trans hm12⟩
            have hdim_out : (GenTensorFormula.contract i' j G₁ F₂).dim = G₁.dim + F₂.dim - 2 := by
              have hG1_len : 2 ≤ G₁.dims.length := hG1_ge2
              have hF2_len : 2 ≤ F₂.dims.length := hk2
              have hi'_l : i' < G₁.dims.length := by change i' < G₁.dim; omega
              simp only [GenTensorFormula.dim, GenTensorFormula.dims, List.length_append,
                List.length_eraseIdx_of_lt hi'_l, List.length_eraseIdx_of_lt hj]
              omega
            have htame : IsTame (.contract i' j G₁ F₂) := by
              have ht1 := hG1t.isTame; have ht2 := hF2t.isTame
              unfold IsTame at ht1 ht2 ⊢
              simp only [GenTensorFormula.maxdim, GenTensorFormula.inputDim]
              change max (GenTensorFormula.contract i' j G₁ F₂).dim (max G₁.maxdim F₂.maxdim) ≤
                max (GenTensorFormula.contract i' j G₁ F₂).dim (max G₁.inputDim F₂.inputDim)
              omega
            refine ⟨hwf, hdims_eq, ⟨htame, hG1t, hF2t⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simp only [GenTensorFormula.rawSize]; omega
            · simp only [GenTensorFormula.repSize]; omega
            · simp only [GenTensorFormula.inputDim, hG1in]; omega
            · simp only [GenTensorFormula.maxOrder, hG1mo]; omega
            · intro hFs hEs hR hL
              simp only [GenTensorFormula.IsStdFormula, Bool.and_eq_true, decide_eq_true_eq] at hFs ⊢
              obtain ⟨⟨⟨hF1s, hF2s⟩, hi_eq⟩, hj_eq⟩ := hFs
              have hside_f : side = false := by
                cases side
                · rfl
                · have hc_eq := hR rfl; omega
              have hc0 : c = 0 := hL hside_f
              have hG1s : G₁.IsStdFormula = true :=
                hG1std hF1s hEs (fun hs => absurd hs (by rw [hside_f]; decide))
                  (fun _ => by dsimp only [a]; split_ifs <;> omega)
              refine ⟨⟨⟨hG1s, hF2s⟩, ?_⟩, hj_eq⟩
              dsimp only [i']; split_ifs <;> omega
            · intro S _ φ x
              exact (hpush φ x).symm
        · simp only [hleft, ↓reduceIte]
          set c₂ := c - (F₁.dim - 1)
          set b := if c₂ < j then c₂ else c₂ + 1
          set j' := if c₂ < j then j - 1 else j
          have hc₂_lt : c₂ < F₂.dim - 1 := by dsimp only [c₂]; omega
          have hb_lt : b < F₂.dim := by
            dsimp only [b]; unfold GenTensorFormula.dim at hj hc₂_lt ⊢; split_ifs <;> omega
          have hj'_lt : j' < F₂.dim - 1 := by
            dsimp only [j']; unfold GenTensorFormula.dim at hj hc₂_lt ⊢; split_ifs <;> omega
          have hm_b : F₂.dims.getD b 0 = E.dims.getD 0 0 := by
            have hget : (GenTensorFormula.contract i j F₁ F₂).dims.getD c 0 =
                (F₂.dims.eraseIdx j).getD c₂ 0 := by
              simp only [GenTensorFormula.dims]
              have htot : c < (F₁.dims.eraseIdx i ++ F₂.dims.eraseIdx j).length := by
                rw [List.length_append, hdL_len, hdR_len]; omega
              have hge : (F₁.dims.eraseIdx i).length ≤ c := by rw [hdL_len]; omega
              have hsub : c - (F₁.dims.eraseIdx i).length = c₂ := by simp [c₂, hdL_len]
              rw [list_getD_eq_getElem _ _ htot, List.getElem_append_right hge,
                list_getD_eq_getElem _ _ (by rw [hdR_len]; exact hc₂_lt)]
              simp only [hsub]
            rw [← hm, hget]
            exact (getD_eraseIdx_shift F₂.dims hj hc₂_lt).symm
          have ih2 := tameContractVec_spec F₂ side b E hF2w hEw hF2t hEt hEd hb_lt hm_b
          set G₂ := tameContractVec side F₂ b E
          obtain ⟨hG2w, hG2d, hG2t, hG2raw, hG2rep, hG2in, hG2mo, hG2std, hG2ev⟩ := ih2
          have hG2_dim : G₂.dim = F₂.dim - 1 := by
            unfold GenTensorFormula.dim; rw [hG2d, List.length_eraseIdx_of_lt hb_lt]
          have hj'_get : G₂.dims.getD j' 0 = F₂.dims.getD j 0 := by
            rw [hG2d, getD_eraseIdx_shift F₂.dims hb_lt hj'_lt]
            congr 1; dsimp only [b, j']; split_ifs <;> omega
          have herase2 : (F₂.dims.eraseIdx j).eraseIdx c₂ = (F₂.dims.eraseIdx b).eraseIdx j' := by
            dsimp only [b, j']; split_ifs with hcj
            · exact eraseIdx_eraseIdx_lt F₂.dims hcj
            · exact eraseIdx_eraseIdx_ge F₂.dims (Nat.le_of_not_lt hcj)
          have hpush : ∀ {S : Type} [CommSemiring S] (φ : R →+* S) (x : Fin n → S),
              contractIJ c 0 ((GenTensorFormula.contract i j F₁ F₂).eval φ x) (E.eval φ x) =
                contractIJ i j' (F₁.eval φ x) (G₂.eval φ x) := by
            intro S _ φ x
            rw [hG2ev φ x]
            have h := contractIJ_vec_push_right (F₁ := F₁.eval φ x) (F₂ := F₂.eval φ x)
              (E := E.eval φ x) (by simpa using hi) (by simpa using hj)
              (by simpa using Nat.le_of_not_lt hleft) (by simpa [hF_dim] using hc)
              (by simpa using hEd) (by simpa using hm12)
              (by simpa [GenTensorFormula.dims] using hm)
            dsimp only at h
            simp only [GenTensorFormula.eval_dim] at h
            exact h
          by_cases hk2_2 : F₂.dim = 2
          · simp only [hk2_2, ↓reduceIte]
            have hG2_dim1 : G₂.dim = 1 := by omega
            have hj'_zero : j' = 0 := by omega
            have hm_G2 : F₁.dims.getD i 0 = G₂.dims.getD 0 0 := by
              have h1 := hj'_get; rw [hj'_zero] at h1; rw [h1, hm12]
            have ih1 := tameContractVec_spec F₁ true i G₂ hF1w hG2w hF1t hG2t hG2_dim1 hi hm_G2
            obtain ⟨hGw, hGd, hGt, hGraw, hGrep, hGin, hGmo, hGstd, hGev⟩ := ih1
            have hF2_er : (F₂.dims.eraseIdx j).eraseIdx c₂ = [] := by
              rw [herase2, ← hG2d, hj'_zero]
              exact eraseIdx_zero_eq_nil_of_dim_one hG2_dim1
            have hdims_eq : F₁.dims.eraseIdx i =
                (GenTensorFormula.contract i j F₁ F₂).dims.eraseIdx c := by
              simp only [GenTensorFormula.dims]
              rw [eraseIdx_append_right' (F₁.dims.eraseIdx i) (F₂.dims.eraseIdx j)
                (by rw [hdL_len]; omega), hdL_len, hF2_er, List.append_nil]
            refine ⟨hGw, hGd.trans hdims_eq, hGt, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simp only [GenTensorFormula.rawSize]; omega
            · simp only [GenTensorFormula.repSize]; omega
            · rw [hGin, hG2in]; simp only [GenTensorFormula.inputDim]; omega
            · rw [hGmo, hG2mo]; simp only [GenTensorFormula.maxOrder]; omega
            · intro hFs hEs hR hL
              simp only [GenTensorFormula.IsStdFormula, Bool.and_eq_true, decide_eq_true_eq] at hFs
              obtain ⟨⟨⟨hF1s, hF2s⟩, hi_eq⟩, hj_eq⟩ := hFs
              have hside_t : side = true := by
                cases side
                · have hc0 := hL rfl; omega
                · rfl
              have hc_last := hR hside_t
              have hG2s : G₂.IsStdFormula = true :=
                hG2std hF2s hEs
                  (fun _ => by dsimp only [b, c₂]; split_ifs <;> omega)
                  (fun hs => absurd hs (by rw [hside_t]; decide))
              exact hGstd hF1s hG2s (fun _ => hi_eq) (fun h => by cases h)
            · intro S _ φ x
              rw [hGev φ x, hpush φ x, hj'_zero]
          · simp only [hk2_2, ↓reduceIte]
            have hG2_ge2 : 2 ≤ G₂.dim := by omega
            have hdims_eq : (GenTensorFormula.contract i j' F₁ G₂).dims =
                (GenTensorFormula.contract i j F₁ F₂).dims.eraseIdx c := by
              simp only [GenTensorFormula.dims, hG2d]
              rw [eraseIdx_append_right' (F₁.dims.eraseIdx i) (F₂.dims.eraseIdx j)
                (by rw [hdL_len]; omega), hdL_len, herase2]
            have hwf : (GenTensorFormula.contract i j' F₁ G₂).WellFormed = true := by
              simp only [GenTensorFormula.WellFormed, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨⟨⟨⟨hF1w, hG2w⟩, hi⟩, by omega⟩, hm12.trans hj'_get.symm⟩
            have hdim_out : (GenTensorFormula.contract i j' F₁ G₂).dim = F₁.dim + G₂.dim - 2 := by
              have hF1_len : 2 ≤ F₁.dims.length := hk1
              have hG2_len : 2 ≤ G₂.dims.length := hG2_ge2
              have hj'_l : j' < G₂.dims.length := by change j' < G₂.dim; omega
              simp only [GenTensorFormula.dim, GenTensorFormula.dims, List.length_append,
                List.length_eraseIdx_of_lt hi, List.length_eraseIdx_of_lt hj'_l]
              omega
            have htame : IsTame (.contract i j' F₁ G₂) := by
              have ht1 := hF1t.isTame; have ht2 := hG2t.isTame
              unfold IsTame at ht1 ht2 ⊢
              simp only [GenTensorFormula.maxdim, GenTensorFormula.inputDim]
              change max (GenTensorFormula.contract i j' F₁ G₂).dim (max F₁.maxdim G₂.maxdim) ≤
                max (GenTensorFormula.contract i j' F₁ G₂).dim (max F₁.inputDim G₂.inputDim)
              omega
            refine ⟨hwf, hdims_eq, ⟨htame, hF1t, hG2t⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simp only [GenTensorFormula.rawSize]; omega
            · simp only [GenTensorFormula.repSize]; omega
            · simp only [GenTensorFormula.inputDim, hG2in]; omega
            · simp only [GenTensorFormula.maxOrder, hG2mo]; omega
            · intro hFs hEs hR hL
              simp only [GenTensorFormula.IsStdFormula, Bool.and_eq_true, decide_eq_true_eq] at hFs ⊢
              obtain ⟨⟨⟨hF1s, hF2s⟩, hi_eq⟩, hj_eq⟩ := hFs
              have hside_t : side = true := by
                cases side
                · have hc0 := hL rfl; omega
                · rfl
              have hc_last := hR hside_t
              have hG2s : G₂.IsStdFormula = true :=
                hG2std hF2s hEs
                  (fun _ => by dsimp only [b, c₂]; split_ifs <;> omega)
                  (fun hs => absurd hs (by rw [hside_t]; decide))
              refine ⟨⟨⟨hF1s, hG2s⟩, hi_eq⟩, ?_⟩
              dsimp only [j', c₂]; split_ifs <;> omega
            · intro S _ φ x
              exact (hpush φ x).symm

/-- **CDM '13 Lemma 13 (Totally Tame Left & Right Vector Contraction for `{*}`-Formulas):**
For any well-formed totally tame `{*}`-formula `F` (`1 ≤ F.dim`) and totally tame 1D vector
`{*}`-formula `E`, there exist totally tame `{*}`-formulas `Gr ≃ F * E` and `Gl ≃ E * F`
of exact size `|F| + |E| + 1` (both raw and representation size), with no `inputDim` restriction. -/
theorem cdm13_lem_13 {R : Type} [CommSemiring R] {n : Nat} (F E : GenTensorFormula R n)
    (hFw : F.WellFormed = true) (hEw : E.WellFormed = true)
    (hFs : F.IsStdFormula = true) (hEs : E.IsStdFormula = true)
    (hFt : IsTotallyTame F) (hEt : IsTotallyTame E)
    (hFpos : 1 ≤ F.dim) (hEd : E.dim = 1) :
    (F.dims.getD (F.dim - 1) 0 = E.dims.getD 0 0 →
      let Gr := tameContractVec true F (F.dim - 1) E
      Gr.WellFormed = true ∧ Gr.IsStdFormula = true ∧ IsTotallyTame Gr ∧
      Gr.rawSize = F.rawSize + E.rawSize + 1 ∧
      Gr.repSize = F.repSize + E.repSize + 1 ∧
      ∀ {S : Type} [CommSemiring S] (φ : R →+* S) (x : Fin n → S),
        Gr.eval φ x = contractStd (F.eval φ x) (E.eval φ x)) ∧
    (E.dims.getD 0 0 = F.dims.getD 0 0 →
      let Gl := tameContractVec false F 0 E
      Gl.WellFormed = true ∧ Gl.IsStdFormula = true ∧ IsTotallyTame Gl ∧
      Gl.rawSize = F.rawSize + E.rawSize + 1 ∧
      Gl.repSize = F.repSize + E.repSize + 1 ∧
      ∀ {S : Type} [CommSemiring S] (φ : R →+* S) (x : Fin n → S),
        Gl.eval φ x = contractStd (E.eval φ x) (F.eval φ x)) := by
  constructor
  · intro hmR
    have hsp := tameContractVec_spec F true (F.dim - 1) E hFw hEw hFt hEt hEd (by omega) hmR
    refine ⟨hsp.1, hsp.2.2.2.2.2.2.2.1 hFs hEs (fun _ => rfl) (fun h => by cases h),
      hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1, fun φ x => ?_⟩
    simpa [contractStd] using hsp.2.2.2.2.2.2.2.2 φ x
  · intro hmL
    have hsp := tameContractVec_spec F false 0 E hFw hEw hFt hEt hEd (by omega) hmL.symm
    refine ⟨hsp.1, hsp.2.2.2.2.2.2.2.1 hFs hEs (fun h => by cases h) (fun _ => rfl),
      hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1, fun φ x => ?_⟩
    rw [hsp.2.2.2.2.2.2.2.2 φ x]
    have hE1 : (E.eval φ x).dim = 1 := by simpa using hEd
    rw [contractStd, hE1]
    exact (contractIJ_vec_comm hE1 (by simpa using hmL)).symm

/-- **Unified Total-Tameness Compiler (`makeTotallyTame`):**
Transforms any `{*_{i,j}}`-formula (and in particular any `{*}`-formula) into an equivalent
totally tame formula with exact same `rawSize`, `repSize`, `inputDim`, `maxOrder`, and `dims`. -/
def makeTotallyTame {R : Type} {n : Nat} : GenTensorFormula R n → GenTensorFormula R n
  | .leaf T => .leaf T
  | .contract i j F₁ F₂ =>
      let G₁ := makeTotallyTame F₁
      let G₂ := makeTotallyTame F₂
      if G₁.dim = 1 then
        tameContractVec false G₂ j G₁
      else if G₂.dim = 1 then
        tameContractVec true G₁ i G₂
      else
        .contract i j G₁ G₂

/-- **Unified CDM '13 `Theorem 20` Total-Tameness Theorem (Generalized `{*_{i,j}}`-Formulas):**
Every well-formed `{*_{i,j}}`-formula `F` compiles via `makeTotallyTame F` to an equivalent
totally tame `{*_{i,j}}`-formula `F'` with exact same `dims`, `rawSize`, `repSize`, `inputDim`,
and `maxOrder`, preserving `IsStdFormula` on `{*}`-formulas. -/
theorem cdm13_thm_20_tameness {R : Type} [CommSemiring R] {n : Nat} :
    ∀ (F : GenTensorFormula R n), F.WellFormed = true →
      let F' := makeTotallyTame F
      F'.WellFormed = true ∧
      F'.dims = F.dims ∧
      IsTotallyTame F' ∧
      F'.rawSize = F.rawSize ∧
      F'.repSize = F.repSize ∧
      F'.inputDim = F.inputDim ∧
      F'.maxOrder = F.maxOrder ∧
      (F.IsStdFormula = true → F'.IsStdFormula = true) ∧
      (∀ {S : Type} [CommSemiring S] (φ : R →+* S) (x : Fin n → S),
        F'.eval φ x = F.eval φ x)
  | .leaf T, hwf =>
      ⟨hwf, rfl, trivial, rfl, rfl, rfl, rfl, fun h => h, fun _ _ => rfl⟩
  | .contract i j F₁ F₂, hwf => by
      simp only [GenTensorFormula.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf
      obtain ⟨⟨⟨⟨h1w, h2w⟩, hi⟩, hj⟩, hm⟩ := hwf
      obtain ⟨hG1w, hG1d, hG1t, hG1raw, hG1rep, hG1in, hG1mo, hG1s, hG1ev⟩ :=
        cdm13_thm_20_tameness F₁ h1w
      obtain ⟨hG2w, hG2d, hG2t, hG2raw, hG2rep, hG2in, hG2mo, hG2s, hG2ev⟩ :=
        cdm13_thm_20_tameness F₂ h2w
      dsimp only [makeTotallyTame]
      set G₁ := makeTotallyTame F₁
      set G₂ := makeTotallyTame F₂
      have hG1_dim : G₁.dim = F₁.dim := by simp [GenTensorFormula.dim, hG1d]
      have hG2_dim : G₂.dim = F₂.dim := by simp [GenTensorFormula.dim, hG2d]
      split_ifs with hd1 hd2
      · have hi0 : i = 0 := by omega
        have hm' : G₂.dims.getD j 0 = G₁.dims.getD 0 0 := by
          have h1 := hm; rw [hi0] at h1; rw [hG1d, hG2d]; exact h1.symm
        have hsp := tameContractVec_spec G₂ false j G₁ hG2w hG1w hG2t hG1t hd1
          (by omega) hm'
        have hG1_er : G₁.dims.eraseIdx 0 = [] := eraseIdx_zero_eq_nil_of_dim_one hd1
        have hdims : (tameContractVec false G₂ j G₁).dims =
            (GenTensorFormula.contract i j F₁ F₂).dims := by
          rw [hsp.2.1, GenTensorFormula.dims, ← hG1d, ← hG2d, hi0, hG1_er, List.nil_append]
        refine ⟨hsp.1, hdims, hsp.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hsp.2.2.2.1]; simp only [GenTensorFormula.rawSize]; omega
        · rw [hsp.2.2.2.2.1]; simp only [GenTensorFormula.repSize]; omega
        · rw [hsp.2.2.2.2.2.1]; simp only [GenTensorFormula.inputDim]; omega
        · rw [hsp.2.2.2.2.2.2.1]; simp only [GenTensorFormula.maxOrder]; omega
        · intro hFs
          simp only [GenTensorFormula.IsStdFormula, Bool.and_eq_true, decide_eq_true_eq] at hFs
          exact hsp.2.2.2.2.2.2.2.1 (hG2s hFs.1.1.2) (hG1s hFs.1.1.1)
            (fun h => by cases h) (fun _ => hFs.2)
        · intro S _ φ x
          rw [hsp.2.2.2.2.2.2.2.2 φ x, GenTensorFormula.eval, ← hG1ev φ x, ← hG2ev φ x, hi0]
          exact (contractIJ_vec_comm (by simpa using hd1) (by simpa using hm'.symm)).symm
      · have hj0 : j = 0 := by omega
        have hm' : G₁.dims.getD i 0 = G₂.dims.getD 0 0 := by
          have h1 := hm; rw [hj0] at h1; rw [hG1d, hG2d]; exact h1
        have hsp := tameContractVec_spec G₁ true i G₂ hG1w hG2w hG1t hG2t hd2
          (by omega) hm'
        have hG2_er : G₂.dims.eraseIdx 0 = [] := eraseIdx_zero_eq_nil_of_dim_one hd2
        have hdims : (tameContractVec true G₁ i G₂).dims =
            (GenTensorFormula.contract i j F₁ F₂).dims := by
          rw [hsp.2.1, GenTensorFormula.dims, ← hG1d, ← hG2d, hj0, hG2_er, List.append_nil]
        refine ⟨hsp.1, hdims, hsp.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hsp.2.2.2.1]; simp only [GenTensorFormula.rawSize]; omega
        · rw [hsp.2.2.2.2.1]; simp only [GenTensorFormula.repSize]; omega
        · rw [hsp.2.2.2.2.2.1]; simp only [GenTensorFormula.inputDim]; omega
        · rw [hsp.2.2.2.2.2.2.1]; simp only [GenTensorFormula.maxOrder]; omega
        · intro hFs
          simp only [GenTensorFormula.IsStdFormula, Bool.and_eq_true, decide_eq_true_eq] at hFs
          exact hsp.2.2.2.2.2.2.2.1 (hG1s hFs.1.1.1) (hG2s hFs.1.1.2)
            (fun _ => by omega) (fun h => by cases h)
        · intro S _ φ x
          rw [hsp.2.2.2.2.2.2.2.2 φ x, GenTensorFormula.eval, ← hG1ev φ x, ← hG2ev φ x, hj0]
      · have hG1_ge2 : 2 ≤ G₁.dim := by omega
        have hG2_ge2 : 2 ≤ G₂.dim := by omega
        have hwf_out : (GenTensorFormula.contract i j G₁ G₂).WellFormed = true := by
          simp only [GenTensorFormula.WellFormed, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨⟨⟨hG1w, hG2w⟩, by omega⟩, by omega⟩, by rw [hG1d, hG2d]; exact hm⟩
        have hdims : (GenTensorFormula.contract i j G₁ G₂).dims =
            (GenTensorFormula.contract i j F₁ F₂).dims := by
          simp only [GenTensorFormula.dims, hG1d, hG2d]
        have hdim_out : (GenTensorFormula.contract i j G₁ G₂).dim = G₁.dim + G₂.dim - 2 := by
          have hG1_len : 2 ≤ G₁.dims.length := hG1_ge2
          have hG2_len : 2 ≤ G₂.dims.length := hG2_ge2
          have hi_l : i < G₁.dims.length := by change i < G₁.dim; omega
          have hj_l : j < G₂.dims.length := by change j < G₂.dim; omega
          simp only [GenTensorFormula.dim, GenTensorFormula.dims, List.length_append,
            List.length_eraseIdx_of_lt hi_l, List.length_eraseIdx_of_lt hj_l]
          omega
        have htame : IsTame (.contract i j G₁ G₂) := by
          have ht1 := hG1t.isTame; have ht2 := hG2t.isTame
          unfold IsTame at ht1 ht2 ⊢
          simp only [GenTensorFormula.maxdim, GenTensorFormula.inputDim]
          change max (GenTensorFormula.contract i j G₁ G₂).dim (max G₁.maxdim G₂.maxdim) ≤
            max (GenTensorFormula.contract i j G₁ G₂).dim (max G₁.inputDim G₂.inputDim)
          omega
        refine ⟨hwf_out, hdims, ⟨htame, hG1t, hG2t⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [GenTensorFormula.rawSize, hG1raw, hG2raw]
        · simp only [GenTensorFormula.repSize, hG1rep, hG2rep]
        · simp only [GenTensorFormula.inputDim, hG1in, hG2in]
        · simp only [GenTensorFormula.maxOrder, hG1mo, hG2mo]
        · intro hFs
          simp only [GenTensorFormula.IsStdFormula, Bool.and_eq_true, decide_eq_true_eq] at hFs ⊢
          exact ⟨⟨⟨hG1s hFs.1.1.1, hG2s hFs.1.1.2⟩, by omega⟩, hFs.2⟩
        · intro S _ φ x
          simp only [GenTensorFormula.eval, hG1ev φ x, hG2ev φ x]

/-- **CDM '13 Proposition 14 (Zero-Blowup Total Tameness for Standard `{*}`-Formulas):**
Specialization of `cdm13_thm_20_tameness` showing every `{*}`-formula admits an equivalent
totally tame `{*}`-formula of identical size `|F'| = |F|`. -/
theorem cdm13_prop_14 {R : Type} [CommSemiring R] {n : Nat} (F : GenTensorFormula R n)
    (hwf : F.WellFormed = true) (hstd : F.IsStdFormula = true) :
    let F' := makeTotallyTame F
    F'.WellFormed = true ∧ F'.IsStdFormula = true ∧ IsTotallyTame F' ∧
    F'.dims = F.dims ∧ F'.rawSize = F.rawSize ∧ F'.repSize = F.repSize ∧
    F'.inputDim = F.inputDim ∧ F'.maxOrder = F.maxOrder ∧
    (∀ {S : Type} [CommSemiring S] (φ : R →+* S) (x : Fin n → S), F'.eval φ x = F.eval φ x) := by
  have h := cdm13_thm_20_tameness F hwf
  exact ⟨h.1, h.2.2.2.2.2.2.2.1 hstd, h.2.2.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

/-! ## Section 2: Mixed-Radix Bijection & Repaired `Proposition 16` -/

/-- Mixed-radix decoding `B : [L] → [n₁] × ⋯ × [nᵣ]` mapping `m < dims.prod` to a valid
multi-index for shape `dims`. -/
def decodeIdx : List Nat → Nat → List Nat
  | [], _ => []
  | _ :: ds, m => (m / ds.prod) :: decodeIdx ds (m % ds.prod)

/-- Mixed-radix encoding `B⁻¹ : [n₁] × ⋯ × [nᵣ] → [L]` inverse to `decodeIdx`. -/
def encodeIdx : List Nat → List Nat → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | _ :: ds, i :: is => i * ds.prod + encodeIdx ds is

/-- `decodeIdx dims m` always has length `dims.length`. -/
@[simp] theorem decodeIdx_length : ∀ (dims : List Nat) (m : Nat),
    (decodeIdx dims m).length = dims.length
  | [], _ => rfl
  | _ :: ds, m => by simp [decodeIdx, decodeIdx_length ds]

/-- For positive axis extents and `m < dims.prod`, `decodeIdx dims m` is a valid multi-index. -/
theorem validIdx_decodeIdx :
    ∀ {dims : List Nat} {m : Nat},
      dims.all (fun d => decide (0 < d)) = true → m < dims.prod → ValidIdx dims (decodeIdx dims m)
  | [], _, _, _ => trivial
  | d :: ds, m, hpos, hm => by
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hpos
      have hp : 0 < ds.prod := list_prod_pos_of_all_pos hpos.2
      simp only [List.prod_cons] at hm
      exact ⟨Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]),
        validIdx_decodeIdx hpos.2 (Nat.mod_lt m hp)⟩

/-- Every valid multi-index encodes to a natural number `< dims.prod`. -/
theorem encodeIdx_lt :
    ∀ {dims idx : List Nat}, ValidIdx dims idx → encodeIdx dims idx < dims.prod
  | [], [], _ => Nat.zero_lt_one
  | d :: ds, i :: is, h => by
      have ih := encodeIdx_lt h.2
      simp only [encodeIdx, List.prod_cons]
      have h1 : i + 1 ≤ d := h.1
      have h2 : (i + 1) * ds.prod ≤ d * ds.prod := Nat.mul_le_mul_right ds.prod h1
      rw [Nat.add_mul, Nat.one_mul] at h2
      omega

/-- Left inverse: `decodeIdx dims (encodeIdx dims idx) = idx` for every valid multi-index. -/
theorem decodeIdx_encodeIdx :
    ∀ {dims idx : List Nat}, ValidIdx dims idx → decodeIdx dims (encodeIdx dims idx) = idx
  | [], [], _ => rfl
  | d :: ds, i :: is, h => by
      have ih_lt := encodeIdx_lt h.2
      have hpos : 0 < ds.prod := Nat.lt_of_le_of_lt (Nat.zero_le _) ih_lt
      have hdiv : (i * ds.prod + encodeIdx ds is) / ds.prod = i := by
        rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt ih_lt, Nat.add_zero]
      have hmod : (i * ds.prod + encodeIdx ds is) % ds.prod = encodeIdx ds is := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ih_lt]
      simp only [encodeIdx, decodeIdx, hdiv, hmod, decodeIdx_encodeIdx h.2]

/-- Right inverse: `encodeIdx dims (decodeIdx dims m) = m` for `m < dims.prod`. -/
theorem encodeIdx_decodeIdx :
    ∀ {dims : List Nat} {m : Nat},
      dims.all (fun d => decide (0 < d)) = true → m < dims.prod →
      encodeIdx dims (decodeIdx dims m) = m
  | [], m, _, hm => by simp only [List.prod_nil] at hm; simp only [encodeIdx]; omega
  | d :: ds, m, hpos, hm => by
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hpos
      have hp : 0 < ds.prod := list_prod_pos_of_all_pos hpos.2
      simp only [encodeIdx, decodeIdx, encodeIdx_decodeIdx hpos.2 (Nat.mod_lt m hp)]
      rw [Nat.mul_comm]
      exact Nat.div_add_mod m ds.prod

/-- `1`-dimensional all-ones vector `E` of length `L` used in Proposition 16. -/
def prop16VecE (R : Type) [One R] (n L : Nat) : InputTensor R n where
  dims := [L]
  entry := fun _ => .const 1

/-- First 3D tensor `T₁` of order `(L, n₁, L)` in Proposition 16, encoding `T[B(m)]` along the
diagonal `m = p` with `B₁(m) = k`. -/
def prop16Tensor1 {R : Type} [Zero R] {n : Nat} (T : InputTensor R n) (d₀ : Nat) :
    InputTensor R n where
  dims := [T.dims.prod, d₀, T.dims.prod]
  entry := fun idx =>
    match idx with
    | [m, k, p] =>
        if m = p ∧ m < T.dims.prod ∧ (decodeIdx T.dims m).getD 0 0 = k then
          T.entry (decodeIdx T.dims m)
        else .const 0
    | _ => .const 0

/-- Subsequent 3D tensor `T_{pos+1}` (`pos ≥ 1`) of order `(L, n_{pos+1}, L)` in Proposition 16,
encoding `1` along `m = p` with `B_{pos+1}(m) = k`. -/
def prop16TensorAt {R : Type} [Zero R] [One R] {n : Nat} (T : InputTensor R n)
    (pos d_pos : Nat) : InputTensor R n where
  dims := [T.dims.prod, d_pos, T.dims.prod]
  entry := fun idx =>
    match idx with
    | [m, k, p] =>
        if m = p ∧ m < T.dims.prod ∧ (decodeIdx T.dims m).getD pos 0 = k then
          .const 1
        else .const 0
    | _ => .const 0

/-- Left-associated standard contraction prefix `T₁ * T₂ * ⋯ * T_{t+1}` for `t < T.dims.length`. -/
def prop16Prefix {R : Type} [Zero R] [One R] {n : Nat} (T : InputTensor R n) :
    Nat → GenTensorFormula R n
  | 0 => .leaf (prop16Tensor1 T (T.dims.getD 0 0))
  | t + 1 =>
      GenTensorFormula.stdContract (prop16Prefix T t)
        (.leaf (prop16TensorAt T (t + 1) (T.dims.getD (t + 1) 0)))

/-- **Proposition 16 `inputDim ≤ 3` Standard `{*}`-Formula for an `r`-Dimensional Input `T` (`r ≥ 1`):**
Constructs `(E * (T₁ * ⋯ * Tᵣ)) * E`. -/
def prop16Formula {R : Type} [Zero R] [One R] {n : Nat} (T : InputTensor R n) :
    GenTensorFormula R n :=
  let L := T.dims.prod
  let chain := prop16Prefix T (T.dims.length - 1)
  GenTensorFormula.stdContract
    (GenTensorFormula.stdContract (.leaf (prop16VecE R n L)) chain)
    (.leaf (prop16VecE R n L))

private theorem take_succ_eq_append_getD {α : Type} (xs : List α) (d : α) {t : Nat}
    (ht : t < xs.length) :
    xs.take (t + 1) = xs.take t ++ [xs.getD t d] := by
  rw [List.take_succ_eq_append_getElem ht, list_getD_eq_getElem xs d ht]

private theorem sum_take_succ_getD (xs : List Nat) {t : Nat} (ht : t < xs.length) :
    (xs.take (t + 1)).sum = (xs.take t).sum + xs.getD t 0 := by
  rw [take_succ_eq_append_getD xs 0 ht, List.sum_append, List.sum_singleton]

private theorem eval_stdContract {R S : Type} [CommSemiring R] [CommSemiring S] {n : Nat}
    (φ : R →+* S) (x : Fin n → S) (A B : GenTensorFormula R n) :
    (GenTensorFormula.stdContract A B).eval φ x = contractStd (A.eval φ x) (B.eval φ x) := by
  simp [GenTensorFormula.stdContract, GenTensorFormula.eval, contractStd]

private theorem prop16Prefix_spec {R : Type} [CommSemiring R] {n : Nat} (T : InputTensor R n)
    (hwf : T.WellFormed = true) :
    ∀ t < T.dims.length,
      let P := prop16Prefix T t
      let L := T.dims.prod
      P.WellFormed = true ∧
      P.IsStdFormula = true ∧
      P.inputDim ≤ 3 ∧
      P.dims = [L] ++ T.dims.take (t + 1) ++ [L] ∧
      P.rawSize = t + L ^ 2 * (T.dims.take (t + 1)).sum ∧
      P.repSize = t + 3 * (t + 1) + L ^ 2 * (T.dims.take (t + 1)).sum ∧
      P.maxOrder ≤ L ∧
      (∀ {S : Type} [CommSemiring S] (φ : R →+* S) (x : Fin n → S)
          (m p : Nat) (ks : List Nat),
        m < L → p < L → ValidIdx (T.dims.take (t + 1)) ks →
        (P.eval φ x).entry (m :: ks ++ [p]) =
          if m = p ∧ (decodeIdx T.dims m).take (t + 1) = ks then
            (T.entry (decodeIdx T.dims m)).eval φ x
          else 0)
  | 0, ht => by
      have hL_pos : 0 < T.dims.prod := list_prod_pos_of_all_pos hwf
      have hd0_pos : 0 < T.dims.getD 0 0 := by
        cases hd : T.dims with
        | nil => simp [hd] at ht
        | cons d ds =>
            simp only [InputTensor.WellFormed, hd, List.all_cons, Bool.and_eq_true,
              decide_eq_true_eq] at hwf
            simpa using hwf.1
      have hd0_le : T.dims.getD 0 0 ≤ T.dims.prod := by
        have hmem : T.dims.getD 0 0 ∈ T.dims := by
          rw [list_getD_eq_getElem _ _ ht]; exact List.getElem_mem ht
        exact le_trans (le_maxOrderDims_of_mem hmem) (maxOrderDims_le_prod hwf)
      have htake1 : T.dims.take 1 = [T.dims.getD 0 0] := by
        have h := take_succ_eq_append_getD T.dims 0 ht
        rwa [List.take_zero, List.nil_append] at h
      refine ⟨?_, rfl, by simp [prop16Prefix, GenTensorFormula.inputDim, prop16Tensor1], ?_, ?_, ?_, ?_, ?_⟩
      · simp only [prop16Prefix, GenTensorFormula.WellFormed, InputTensor.WellFormed, prop16Tensor1,
          List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hL_pos, hd0_pos, hL_pos⟩
      · simp [prop16Prefix, GenTensorFormula.dims, prop16Tensor1, htake1]
      · simp only [prop16Prefix, GenTensorFormula.rawSize, prop16Tensor1, htake1,
          List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil]
        ring
      · simp only [prop16Prefix, GenTensorFormula.repSize, prop16Tensor1, htake1,
          List.prod_cons, List.prod_nil, List.length_cons, List.length_nil,
          List.sum_cons, List.sum_nil]
        ring
      · simp only [prop16Prefix, GenTensorFormula.maxOrder, prop16Tensor1, maxOrderDims,
          List.foldr_cons, List.foldr_nil]
        omega
      · intro S _ φ x m p ks hm hp hks
        rw [htake1] at hks
        cases ks with
        | nil => simp [ValidIdx] at hks
        | cons k ks' =>
            cases ks' with
            | cons _ _ => simp [ValidIdx] at hks
            | nil =>
                have hdec1 : (decodeIdx T.dims m).take 1 = [(decodeIdx T.dims m).getD 0 0] := by
                  have h := take_succ_eq_append_getD (decodeIdx T.dims m) 0
                    (by rw [decodeIdx_length]; exact ht)
                  rwa [List.take_zero, List.nil_append] at h
                have hv : ValidIdx [T.dims.prod, T.dims.getD 0 0, T.dims.prod] [m, k, p] :=
                  ⟨hm, hks.1, hp, trivial⟩
                simp only [prop16Prefix, GenTensorFormula.eval, InputTensor.eval, prop16Tensor1,
                  List.cons_append, List.nil_append, Tensor.mkNorm_entry_of_valid _ _ hv, hdec1,
                  List.cons.injEq, and_true, hm, true_and]
                split_ifs <;> simp [TensorAtom.eval]
  | t + 1, ht => by
      have ht_prev : t < T.dims.length := by omega
      obtain ⟨hPw, hPs, hPin, hPd, hPraw, hPrep, hPmo, hPev⟩ := prop16Prefix_spec T hwf t ht_prev
      have hL_pos : 0 < T.dims.prod := list_prod_pos_of_all_pos hwf
      have hd_mem : T.dims.getD (t + 1) 0 ∈ T.dims := by
        rw [list_getD_eq_getElem _ _ ht]; exact List.getElem_mem ht
      have hd_pos : 0 < T.dims.getD (t + 1) 0 := by
        simpa using List.all_eq_true.mp hwf (T.dims.getD (t + 1) 0) hd_mem
      have hd_le : T.dims.getD (t + 1) 0 ≤ T.dims.prod :=
        le_trans (le_maxOrderDims_of_mem hd_mem) (maxOrderDims_le_prod hwf)
      have hTnw : (prop16TensorAt T (t + 1) (T.dims.getD (t + 1) 0)).WellFormed = true := by
        simp only [prop16TensorAt, InputTensor.WellFormed, List.all_cons, List.all_nil,
          Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hL_pos, hd_pos, hL_pos⟩
      have hP_dim : (prop16Prefix T t).dim = t + 3 := by
        simp only [GenTensorFormula.dim, hPd, List.length_append, List.length_singleton,
          List.length_take]
        omega
      have hP_last : (prop16Prefix T t).dims.getD ((prop16Prefix T t).dim - 1) 0 = T.dims.prod := by
        rw [hPd, hP_dim]
        have hidx : t + 3 - 1 = ([T.dims.prod] ++ T.dims.take (t + 1)).length := by
          simp only [List.length_append, List.length_singleton, List.length_take]; omega
        rw [hidx, list_getD_eq_getElem _ _ (by simp), List.getElem_append_right (Nat.le_refl _)]
        simp
      have hP_drop : (prop16Prefix T t).dims.eraseIdx ((prop16Prefix T t).dim - 1) =
          [T.dims.prod] ++ T.dims.take (t + 1) := by
        rw [show (prop16Prefix T t).dim = (prop16Prefix T t).dims.length from rfl,
          eraseIdx_last_eq_dropLast (prop16Prefix T t).dims (by unfold GenTensorFormula.dim at hP_dim; omega),
          hPd, List.dropLast_concat]
      have hdims_out : (prop16Prefix T (t + 1)).dims =
          [T.dims.prod] ++ T.dims.take (t + 2) ++ [T.dims.prod] := by
        simp only [prop16Prefix, GenTensorFormula.stdContract, GenTensorFormula.dims, hP_drop]
        have htr : (prop16TensorAt T (t + 1) (T.dims.getD (t + 1) 0)).dims.eraseIdx 0 =
            [T.dims.getD (t + 1) 0, T.dims.prod] := rfl
        rw [htr, take_succ_eq_append_getD T.dims 0 ht]
        simp [List.append_assoc]
      have hwf_out : (prop16Prefix T (t + 1)).WellFormed = true := by
        simp only [prop16Prefix, GenTensorFormula.stdContract, GenTensorFormula.WellFormed,
          Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨⟨⟨hPw, hTnw⟩, by omega⟩, by simp [GenTensorFormula.dim, GenTensorFormula.dims,
          prop16TensorAt]⟩, ?_⟩
        exact hP_last
      have hstd_out : (prop16Prefix T (t + 1)).IsStdFormula = true := by
        simp [prop16Prefix, GenTensorFormula.stdContract, GenTensorFormula.IsStdFormula, hPs]
      have hin_out : (prop16Prefix T (t + 1)).inputDim ≤ 3 := by
        simp only [prop16Prefix, GenTensorFormula.stdContract, GenTensorFormula.inputDim,
          prop16TensorAt, List.length_cons, List.length_nil]
        omega
      have hsum_step : (T.dims.take (t + 2)).sum =
          (T.dims.take (t + 1)).sum + T.dims.getD (t + 1) 0 :=
        sum_take_succ_getD T.dims ht
      have hraw_out : (prop16Prefix T (t + 1)).rawSize =
          (t + 1) + T.dims.prod ^ 2 * (T.dims.take (t + 2)).sum := by
        simp only [prop16Prefix, GenTensorFormula.stdContract, GenTensorFormula.rawSize, hPraw,
          prop16TensorAt, List.prod_cons, List.prod_nil, hsum_step]
        ring
      have hrep_out : (prop16Prefix T (t + 1)).repSize =
          (t + 1) + 3 * (t + 2) + T.dims.prod ^ 2 * (T.dims.take (t + 2)).sum := by
        simp only [prop16Prefix, GenTensorFormula.stdContract, GenTensorFormula.repSize, hPrep,
          prop16TensorAt, List.prod_cons, List.prod_nil, List.length_cons, List.length_nil,
          hsum_step]
        ring
      have hmo_out : (prop16Prefix T (t + 1)).maxOrder ≤ T.dims.prod := by
        simp only [prop16Prefix, GenTensorFormula.stdContract, GenTensorFormula.maxOrder,
          prop16TensorAt, maxOrderDims, List.foldr_cons, List.foldr_nil]
        omega
      refine ⟨hwf_out, hstd_out, hin_out, hdims_out, hraw_out, hrep_out, hmo_out, ?_⟩
      intro S _ φ x m p ks hm hp hks
      have htake2 : T.dims.take (t + 2) = T.dims.take (t + 1) ++ [T.dims.getD (t + 1) 0] :=
        take_succ_eq_append_getD T.dims 0 ht
      rw [htake2] at hks
      have hsp := (validIdx_append_iff (d₁ := T.dims.take (t + 1))
        (d₂ := [T.dims.getD (t + 1) 0])).mp hks
      set ks_pre := ks.take (T.dims.take (t + 1)).length
      set ks_suf := ks.drop (T.dims.take (t + 1)).length
      have hks_eq : ks = ks_pre ++ ks_suf := (List.take_append_drop _ _).symm
      have hks_suf_v := hsp.2
      cases hkss : ks_suf with
      | nil => rw [hkss] at hks_suf_v; simp [ValidIdx] at hks_suf_v
      | cons k rest =>
          cases rest with
          | cons _ _ => rw [hkss] at hks_suf_v; simp [ValidIdx] at hks_suf_v
          | nil =>
              rw [hkss] at hks_suf_v hks_eq
              have hk_lt : k < T.dims.getD (t + 1) 0 := hks_suf_v.1
              have hL_v : ValidIdx ((prop16Prefix T t).eval φ x).dims.dropLast (m :: ks_pre) := by
                rw [GenTensorFormula.eval_dims, hPd, List.dropLast_concat]
                exact ⟨hm, hsp.1⟩
              have hR_v : ValidIdx ((GenTensorFormula.leaf (prop16TensorAt T (t + 1)
                  (T.dims.getD (t + 1) 0))).eval φ x).dims.tail [k, p] := by
                simp only [GenTensorFormula.eval_dims, GenTensorFormula.dims, prop16TensorAt,
                  List.tail_cons]
                exact ⟨hk_lt, hp, trivial⟩
              have happ : m :: ks ++ [p] = (m :: ks_pre) ++ [k, p] := by
                rw [hks_eq]; simp [List.append_assoc]
              have hP_dim_ge1 : 1 ≤ ((prop16Prefix T t).eval φ x).dim := by
                rw [GenTensorFormula.eval_dim]; omega
              rw [prop16Prefix, eval_stdContract, happ, contractStd_entry_append hP_dim_ge1 hL_v hR_v,
                GenTensorFormula.eval_dims, GenTensorFormula.eval_dim, hP_last]
              have hterm : ∀ q ∈ Finset.range T.dims.prod,
                  ((prop16Prefix T t).eval φ x).entry (m :: ks_pre ++ [q]) *
                    ((GenTensorFormula.leaf (prop16TensorAt T (t + 1)
                      (T.dims.getD (t + 1) 0))).eval φ x).entry [q, k, p] =
                  if q = p ∧ (decodeIdx T.dims p).getD (t + 1) 0 = k then
                    ((prop16Prefix T t).eval φ x).entry (m :: ks_pre ++ [p])
                  else 0 := by
                intro q hq
                have hq_lt : q < T.dims.prod := Finset.mem_range.mp hq
                have hvq : ValidIdx [T.dims.prod, T.dims.getD (t + 1) 0, T.dims.prod] [q, k, p] :=
                  ⟨hq_lt, hk_lt, hp, trivial⟩
                simp only [GenTensorFormula.eval, InputTensor.eval, prop16TensorAt,
                  Tensor.mkNorm_entry_of_valid _ _ hvq, hq_lt, true_and]
                by_cases hqp : q = p
                · subst hqp
                  simp only [true_and]
                  split_ifs <;> simp [TensorAtom.eval]
                · simp only [hqp, false_and, ↓reduceIte, TensorAtom.eval, map_zero, mul_zero]
              have hsum_eq : ∑ q ∈ Finset.range T.dims.prod,
                  ((prop16Prefix T t).eval φ x).entry ((m :: ks_pre) ++ [q]) *
                    ((GenTensorFormula.leaf (prop16TensorAt T (t + 1)
                      (T.dims.getD (t + 1) 0))).eval φ x).entry (q :: [k, p]) =
                  if (decodeIdx T.dims p).getD (t + 1) 0 = k then
                    ((prop16Prefix T t).eval φ x).entry (m :: ks_pre ++ [p])
                  else 0 := by
                trans (∑ q ∈ Finset.range T.dims.prod,
                    if q = p ∧ (decodeIdx T.dims p).getD (t + 1) 0 = k then
                      ((prop16Prefix T t).eval φ x).entry (m :: ks_pre ++ [p])
                    else 0)
                · exact Finset.sum_congr rfl fun q hq => hterm q hq
                · by_cases hdk : (decodeIdx T.dims p).getD (t + 1) 0 = k
                  · simp only [hdk, and_true, ↓reduceIte, Finset.sum_ite_eq',
                      Finset.mem_range.mpr hp]
                  · simp only [hdk, and_false, ↓reduceIte, Finset.sum_const_zero]
              rw [hsum_eq, hPev φ x m p ks_pre hm hp hsp.1]
              have hdec_step : (decodeIdx T.dims m).take (t + 2) =
                  (decodeIdx T.dims m).take (t + 1) ++ [(decodeIdx T.dims m).getD (t + 1) 0] :=
                take_succ_eq_append_getD (decodeIdx T.dims m) 0
                  (by rw [decodeIdx_length]; exact ht)
              by_cases hmp : m = p
              · subst hmp
                by_cases hdk : (decodeIdx T.dims m).getD (t + 1) 0 = k
                · by_cases hpre : (decodeIdx T.dims m).take (t + 1) = ks_pre
                  · simp only [hdk, hpre, hdec_step, hks_eq, true_and, ↓reduceIte]
                  · have hne : (decodeIdx T.dims m).take (t + 2) ≠ ks := by
                      rw [hdec_step, hks_eq]
                      intro heq
                      exact hpre (List.append_inj_left' heq (by simp))
                    simp only [hdk, hpre, hne, true_and, ↓reduceIte]
                · have hne : (decodeIdx T.dims m).take (t + 2) ≠ ks := by
                    rw [hdec_step, hks_eq]
                    intro heq
                    have hr := List.append_inj_right' heq (by simp)
                    exact hdk (List.cons.inj hr).1
                  simp only [hdk, hne, true_and, ↓reduceIte]
              · simp [hmp]

/-- **CDM '13 Proposition 16 (Repaired Exact Unbounded Input-Dimension Reduction):**
Every `r`-dimensional (`r ≥ 1`) well-formed input tensor `T` of entry count `L = T.dims.prod`
equals the `inputDim ≤ 3` standard `{*}`-formula `prop16Formula T = (E * (T₁ * ⋯ * Tᵣ)) * E`
over every commutative ring `R`, with:
- exact raw size **`r + 1 + 2 * L + L ^ 2 * T.dims.sum`**,
- exact representation size **`4 * r + 3 + 2 * L + L ^ 2 * T.dims.sum`**,
- `maxOrder ≤ L`, and
- recovery of the published bound `r + 1 + L + 2 * L ^ 3` whenever every axis satisfies `2 ≤ nᵢ`. -/
theorem cdm13_prop_16 {R : Type} [CommSemiring R] {n : Nat} (T : InputTensor R n)
    (hwf : T.WellFormed = true) (hr : 1 ≤ T.dims.length) :
    let F := prop16Formula T
    let r := T.dims.length
    let L := T.dims.prod
    F.WellFormed = true ∧
    F.IsStdFormula = true ∧
    F.inputDim ≤ 3 ∧
    F.dims = T.dims ∧
    F.maxOrder ≤ L ∧
    F.rawSize = r + 1 + 2 * L + L ^ 2 * T.dims.sum ∧
    F.repSize = 4 * r + 3 + 2 * L + L ^ 2 * T.dims.sum ∧
    (∀ {S : Type} [CommSemiring S] (φ : R →+* S) (x : Fin n → S),
      F.eval φ x = T.eval φ x) := by
  have hL_pos : 0 < T.dims.prod := list_prod_pos_of_all_pos hwf
  have hrt : T.dims.length - 1 < T.dims.length := by omega
  have hr_eq : T.dims.length - 1 + 1 = T.dims.length := by omega
  obtain ⟨hPw, hPs, hPin, hPd, hPraw, hPrep, hPmo, hPev⟩ :=
    prop16Prefix_spec T hwf (T.dims.length - 1) hrt
  have htake_all : T.dims.take (T.dims.length - 1 + 1) = T.dims := by
    rw [hr_eq]; exact List.take_length
  rw [htake_all] at hPd hPraw hPrep hPev
  have hEw : (prop16VecE R n T.dims.prod).WellFormed = true := by
    simp only [prop16VecE, InputTensor.WellFormed, List.all_cons, List.all_nil,
      Bool.and_true, decide_eq_true_eq]
    exact hL_pos
  have hEP_dims : (GenTensorFormula.stdContract (.leaf (prop16VecE R n T.dims.prod))
      (prop16Prefix T (T.dims.length - 1))).dims = T.dims ++ [T.dims.prod] := by
    simp only [GenTensorFormula.stdContract, GenTensorFormula.dims, GenTensorFormula.dim,
      prop16VecE, hPd]
    simp
  have hEP_dim : (GenTensorFormula.stdContract (.leaf (prop16VecE R n T.dims.prod))
      (prop16Prefix T (T.dims.length - 1))).dim = T.dims.length + 1 := by
    simp [GenTensorFormula.dim, hEP_dims]
  have hEP_last : (GenTensorFormula.stdContract (.leaf (prop16VecE R n T.dims.prod))
      (prop16Prefix T (T.dims.length - 1))).dims.getD
      ((GenTensorFormula.stdContract (.leaf (prop16VecE R n T.dims.prod))
        (prop16Prefix T (T.dims.length - 1))).dim - 1) 0 = T.dims.prod := by
    rw [hEP_dims, hEP_dim]
    have h1 : T.dims.length + 1 - 1 = T.dims.length := by omega
    rw [h1, list_getD_eq_getElem _ _ (by simp), List.getElem_append_right (Nat.le_refl _)]
    simp
  have hEP_wf : (GenTensorFormula.stdContract (.leaf (prop16VecE R n T.dims.prod))
      (prop16Prefix T (T.dims.length - 1))).WellFormed = true := by
    simp only [GenTensorFormula.stdContract, GenTensorFormula.WellFormed, Bool.and_eq_true,
      decide_eq_true_eq]
    refine ⟨⟨⟨⟨hEw, hPw⟩, by simp [GenTensorFormula.dim, GenTensorFormula.dims, prop16VecE]⟩,
      by simp [GenTensorFormula.dim, hPd]⟩, ?_⟩
    simp [GenTensorFormula.dim, GenTensorFormula.dims, prop16VecE, hPd]
  have hF_dims : (prop16Formula T).dims = T.dims := by
    unfold prop16Formula
    dsimp only
    rw [GenTensorFormula.stdContract, GenTensorFormula.dims]
    rw [show (GenTensorFormula.stdContract (.leaf (prop16VecE R n T.dims.prod))
        (prop16Prefix T (T.dims.length - 1))).dim =
        (GenTensorFormula.stdContract (.leaf (prop16VecE R n T.dims.prod))
          (prop16Prefix T (T.dims.length - 1))).dims.length from rfl,
      eraseIdx_last_eq_dropLast _ (by rw [hEP_dims]; simp), hEP_dims, List.dropLast_concat]
    simp [GenTensorFormula.dims, prop16VecE]
  have hF_wf : (prop16Formula T).WellFormed = true := by
    unfold prop16Formula
    dsimp only
    rw [GenTensorFormula.stdContract, GenTensorFormula.WellFormed]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨hEP_wf, hEw⟩, by omega⟩,
      by simp [GenTensorFormula.dim, GenTensorFormula.dims, prop16VecE]⟩, hEP_last⟩
  have hF_std : (prop16Formula T).IsStdFormula = true := by
    simp [prop16Formula, GenTensorFormula.stdContract, GenTensorFormula.IsStdFormula, hPs]
  have hF_in : (prop16Formula T).inputDim ≤ 3 := by
    have h1 : (prop16Formula T).inputDim =
        max (max 1 (prop16Prefix T (T.dims.length - 1)).inputDim) 1 := rfl
    omega
  have hF_mo : (prop16Formula T).maxOrder ≤ T.dims.prod := by
    have h1 : (prop16Formula T).maxOrder =
        max (max (max T.dims.prod 0) (prop16Prefix T (T.dims.length - 1)).maxOrder)
          (max T.dims.prod 0) := rfl
    omega
  have hF_raw : (prop16Formula T).rawSize =
      T.dims.length + 1 + 2 * T.dims.prod + T.dims.prod ^ 2 * T.dims.sum := by
    have h1 : (prop16Formula T).rawSize =
        T.dims.prod + (prop16Prefix T (T.dims.length - 1)).rawSize + 1 + T.dims.prod + 1 := by
      change (T.dims.prod * 1 + (prop16Prefix T (T.dims.length - 1)).rawSize + 1) +
        T.dims.prod * 1 + 1 = _
      omega
    omega
  have hF_rep : (prop16Formula T).repSize =
      4 * T.dims.length + 3 + 2 * T.dims.prod + T.dims.prod ^ 2 * T.dims.sum := by
    have h1 : (prop16Formula T).repSize =
        (T.dims.prod + 1) + (prop16Prefix T (T.dims.length - 1)).repSize + 1 +
          (T.dims.prod + 1) + 1 := by
      change ((T.dims.prod * 1 + 1) + (prop16Prefix T (T.dims.length - 1)).repSize + 1) +
        (T.dims.prod * 1 + 1) + 1 = _
      omega
    rw [hr_eq] at hPrep
    omega
  refine ⟨hF_wf, hF_std, hF_in, hF_dims, hF_mo, hF_raw, hF_rep, ?_⟩
  intro S _ φ x
  apply Tensor.ext
  · rw [GenTensorFormula.eval_dims, hF_dims, InputTensor.eval, Tensor.mkNorm_dims]
  intro ks hks
  rw [GenTensorFormula.eval_dims, hF_dims] at hks
  have hEP_ev : ∀ p < T.dims.prod,
      ((GenTensorFormula.stdContract (.leaf (prop16VecE R n T.dims.prod))
        (prop16Prefix T (T.dims.length - 1))).eval φ x).entry (ks ++ [p]) =
        if decodeIdx T.dims p = ks then (T.entry (decodeIdx T.dims p)).eval φ x else 0 := by
    intro p hp
    have hE_d1 : 1 ≤ ((GenTensorFormula.leaf (prop16VecE R n T.dims.prod)).eval φ x).dim := by
      simp [GenTensorFormula.eval_dim, GenTensorFormula.dim, GenTensorFormula.dims, prop16VecE]
    have hL_v : ValidIdx ((GenTensorFormula.leaf (prop16VecE R n T.dims.prod)).eval φ x).dims.dropLast [] := by
      simp [GenTensorFormula.eval_dims, GenTensorFormula.dims, prop16VecE]
    have hR_v : ValidIdx ((prop16Prefix T (T.dims.length - 1)).eval φ x).dims.tail (ks ++ [p]) := by
      rw [GenTensorFormula.eval_dims, hPd]
      exact validIdx_append hks ⟨hp, trivial⟩
    have hce := contractStd_entry_append
      (T := (GenTensorFormula.leaf (prop16VecE R n T.dims.prod)).eval φ x)
      (G := (prop16Prefix T (T.dims.length - 1)).eval φ x) hE_d1 hL_v hR_v
    have hE_last : ((GenTensorFormula.leaf (prop16VecE R n T.dims.prod)).eval φ x).dims.getD
        (((GenTensorFormula.leaf (prop16VecE R n T.dims.prod)).eval φ x).dim - 1) 0 =
        T.dims.prod := rfl
    rw [eval_stdContract]
    have hks_p : ks ++ [p] = [] ++ (ks ++ [p]) := rfl
    rw [hks_p, hce, hE_last]
    have hsum : ∑ m ∈ Finset.range T.dims.prod,
        ((GenTensorFormula.leaf (prop16VecE R n T.dims.prod)).eval φ x).entry ([] ++ [m]) *
          ((prop16Prefix T (T.dims.length - 1)).eval φ x).entry (m :: (ks ++ [p])) =
        ∑ m ∈ Finset.range T.dims.prod,
          if m = p ∧ decodeIdx T.dims m = ks then
            (T.entry (decodeIdx T.dims m)).eval φ x
          else 0 := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm_lt : m < T.dims.prod := Finset.mem_range.mp hm
      have hEv1 : ((GenTensorFormula.leaf (prop16VecE R n T.dims.prod)).eval φ x).entry [m] = 1 := by
        simp [GenTensorFormula.eval, InputTensor.eval, prop16VecE, TensorAtom.eval, hm_lt]
      have htake_m : (decodeIdx T.dims m).take (T.dims.length - 1 + 1) = decodeIdx T.dims m := by
        rw [hr_eq]; exact List.take_of_length_le (by simp)
      have hPm := hPev φ x m p ks hm_lt hp hks
      rw [htake_m] at hPm
      simp only [List.nil_append, hEv1, one_mul]
      exact hPm
    rw [hsum]
    by_cases hdec : decodeIdx T.dims p = ks
    · have hcongr : ∑ m ∈ Finset.range T.dims.prod,
          (if m = p ∧ decodeIdx T.dims m = ks then
            (T.entry (decodeIdx T.dims m)).eval φ x else 0) =
          ∑ m ∈ Finset.range T.dims.prod,
            if m = p then (T.entry (decodeIdx T.dims p)).eval φ x else 0 := by
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hmp : m = p
        · subst hmp; simp [hdec]
        · simp [hmp]
      rw [hcongr]
      simp [hdec, Finset.mem_range.mpr hp]
    · have hzero : ∀ m ∈ Finset.range T.dims.prod,
          (if m = p ∧ decodeIdx T.dims m = ks then
            (T.entry (decodeIdx T.dims m)).eval φ x else 0) = 0 := by
        intro m _
        by_cases hmp : m = p
        · subst hmp; simp [hdec]
        · simp [hmp]
      rw [Finset.sum_eq_zero hzero]
      simp [hdec]
  have hEP_d1 : 1 ≤ ((GenTensorFormula.stdContract (.leaf (prop16VecE R n T.dims.prod))
      (prop16Prefix T (T.dims.length - 1))).eval φ x).dim := by
    rw [GenTensorFormula.eval_dim, hEP_dim]; omega
  have hL_v : ValidIdx ((GenTensorFormula.stdContract (.leaf (prop16VecE R n T.dims.prod))
      (prop16Prefix T (T.dims.length - 1))).eval φ x).dims.dropLast ks := by
    rw [GenTensorFormula.eval_dims, hEP_dims, List.dropLast_concat]; exact hks
  have hR_v : ValidIdx ((GenTensorFormula.leaf (prop16VecE R n T.dims.prod)).eval φ x).dims.tail [] := by
    simp [GenTensorFormula.eval_dims, GenTensorFormula.dims, prop16VecE]
  have hce2 := contractStd_entry_append
    (T := (GenTensorFormula.stdContract (.leaf (prop16VecE R n T.dims.prod))
      (prop16Prefix T (T.dims.length - 1))).eval φ x)
    (G := (GenTensorFormula.leaf (prop16VecE R n T.dims.prod)).eval φ x) hEP_d1 hL_v hR_v
  have hstep : ((prop16Formula T).eval φ x).entry ks =
      ∑ p ∈ Finset.range T.dims.prod,
        ((GenTensorFormula.stdContract (.leaf (prop16VecE R n T.dims.prod))
          (prop16Prefix T (T.dims.length - 1))).eval φ x).entry (ks ++ [p]) *
          ((GenTensorFormula.leaf (prop16VecE R n T.dims.prod)).eval φ x).entry [p] := by
    have hks_app : ks = ks ++ [] := (List.append_nil ks).symm
    conv_lhs => rw [hks_app]
    rw [prop16Formula, eval_stdContract, hce2, GenTensorFormula.eval_dims,
      GenTensorFormula.eval_dim, hEP_last]
  rw [hstep, InputTensor.eval, Tensor.mkNorm_entry_of_valid _ _ hks]
  set p₀ := encodeIdx T.dims ks
  have hp₀_lt : p₀ < T.dims.prod := encodeIdx_lt hks
  have hdec_p₀ : decodeIdx T.dims p₀ = ks := decodeIdx_encodeIdx hks
  have huniq : ∀ p ∈ Finset.range T.dims.prod,
      ((GenTensorFormula.stdContract (.leaf (prop16VecE R n T.dims.prod))
        (prop16Prefix T (T.dims.length - 1))).eval φ x).entry (ks ++ [p]) *
        ((GenTensorFormula.leaf (prop16VecE R n T.dims.prod)).eval φ x).entry [p] =
      if p = p₀ then (T.entry ks).eval φ x else 0 := by
    intro p hp
    have hp_lt : p < T.dims.prod := Finset.mem_range.mp hp
    have hEv1 : ((GenTensorFormula.leaf (prop16VecE R n T.dims.prod)).eval φ x).entry [p] = 1 := by
      simp [GenTensorFormula.eval, InputTensor.eval, prop16VecE, TensorAtom.eval, hp_lt]
    rw [hEP_ev p hp_lt, hEv1, mul_one]
    by_cases hpp : p = p₀
    · subst hpp; simp [hdec_p₀]
    · have hne : decodeIdx T.dims p ≠ ks := by
        intro heq
        have h1 := congrArg (encodeIdx T.dims) heq
        rw [encodeIdx_decodeIdx hwf hp_lt] at h1
        exact hpp h1
      simp [hpp, hne]
  rw [Finset.sum_congr rfl huniq]
  simp [Finset.mem_range.mpr hp₀_lt]

/-- Whenever every axis extent satisfies `2 ≤ d`, `dims.sum ≤ dims.prod`. -/
theorem list_sum_le_prod_of_ge_two :
    ∀ {dims : List Nat}, (∀ d ∈ dims, 2 ≤ d) → dims.sum ≤ dims.prod
  | [], _ => Nat.zero_le 1
  | [d], _ => by simp
  | d₁ :: d₂ :: ds, h => by
      have hd1 : 2 ≤ d₁ := h d₁ List.mem_cons_self
      have htl : ∀ d ∈ d₂ :: ds, 2 ≤ d := fun d hd => h d (List.mem_cons_of_mem _ hd)
      have ih := list_sum_le_prod_of_ge_two htl
      have hp2 : 2 ≤ (d₂ :: ds).prod := by
        have hd2 : 2 ≤ d₂ := htl d₂ List.mem_cons_self
        have hpos : 1 ≤ ds.prod := list_prod_pos_of_all_pos (by
          rw [List.all_eq_true]; intro x hx
          have hx2 := htl x (List.mem_cons_of_mem _ hx); simp; omega)
        simp only [List.prod_cons]
        nlinarith
      have ih' : d₂ + ds.sum ≤ d₂ * ds.prod := ih
      have hp2' : 2 ≤ d₂ * ds.prod := hp2
      simp only [List.sum_cons, List.prod_cons]
      nlinarith

/-- **Conditional Recovery of Published Proposition 16 Bound:**
When every axis extent satisfies `2 ≤ nᵢ`, the exact `prop16Formula` raw size
`r + 1 + 2 * L + L ^ 2 * dims.sum` is bounded by the published expression `r + 1 + L + 2 * L ^ 3`. -/
theorem cdm13_prop_16_published_bound_of_ge_two {R : Type} [CommSemiring R] {n : Nat}
    (T : InputTensor R n) (hwf : T.WellFormed = true) (hr : 1 ≤ T.dims.length)
    (hge2 : ∀ d ∈ T.dims, 2 ≤ d) :
    (prop16Formula T).rawSize ≤ T.dims.length + 1 + T.dims.prod + 2 * T.dims.prod ^ 3 := by
  have h16 := cdm13_prop_16 T hwf hr
  have hsp : T.dims.sum ≤ T.dims.prod := list_sum_le_prod_of_ge_two hge2
  have hL : 1 ≤ T.dims.prod := list_prod_pos_of_all_pos hwf
  have hL3 : T.dims.prod ≤ T.dims.prod ^ 3 := by
    have : 1 ≤ T.dims.prod ^ 2 := Nat.one_le_pow 2 _ hL
    nlinarith
  have hmul : T.dims.prod ^ 2 * T.dims.sum ≤ T.dims.prod ^ 3 := by
    have : T.dims.prod ^ 2 * T.dims.prod = T.dims.prod ^ 3 := by ring
    nlinarith
  rw [h16.2.2.2.2.2.1]; omega

/-- **Formalized Counterexample to Published `Proposition 16` Size Bound (`r + 1 + L + 2 L^3`):**
When trivial size-`1` axes occur, the exact raw size `r + 1 + 2 L + L^2 ∑ nᵢ` strictly exceeds
the published bound `r + 1 + L + 2 L^3`:
1. On shape `[1, 1, 2]` (`r = 3, L = 2`): exact raw size is `24 > 22`.
2. On shape `List.replicate 10 1` (`r = 10, L = 1`): exact raw size is `23 > 14`. -/
theorem cdm13_prop_16_published_bound_counterexample :
    let T₁ : InputTensor Int 0 := ⟨[1, 1, 2], fun _ => .const 1⟩
    let T₂ : InputTensor Int 0 := ⟨List.replicate 10 1, fun _ => .const 1⟩
    T₁.WellFormed = true ∧ T₂.WellFormed = true ∧
    (prop16Formula T₁).rawSize = 24 ∧
    T₁.dims.length + 1 + T₁.dims.prod + 2 * T₁.dims.prod ^ 3 = 22 ∧
    (prop16Formula T₁).rawSize > T₁.dims.length + 1 + T₁.dims.prod + 2 * T₁.dims.prod ^ 3 ∧
    (prop16Formula T₂).rawSize = 23 ∧
    T₂.dims.length + 1 + T₂.dims.prod + 2 * T₂.dims.prod ^ 3 = 14 ∧
    (prop16Formula T₂).rawSize > T₂.dims.length + 1 + T₂.dims.prod + 2 * T₂.dims.prod ^ 3 := by
  decide

/-- **Formalized `Definition 5` Trivial-Axis Blowup Witness:**
Under raw `rawSize` (omitting `dim(T)`), a single leaf of shape `List.replicate r 1` (`r ≥ 1`)
has constant `rawSize = 1` yet expands under `prop16Formula` to raw size `2 * r + 3`, which is
unbounded as `r → ∞`, motivating `repSize = |*-gates| + ∑ (‖T‖ + dim T)`. -/
theorem cdm13_def_5_trivial_axis_blowup (r : Nat) (hr : 1 ≤ r) :
    let T : InputTensor Int 0 := ⟨List.replicate r 1, fun _ => .const 1⟩
    T.WellFormed = true ∧
    (GenTensorFormula.leaf T).rawSize = 1 ∧
    (GenTensorFormula.leaf T).repSize = r + 1 ∧
    (prop16Formula T).rawSize = 2 * r + 3 := by
  set T : InputTensor Int 0 := ⟨List.replicate r 1, fun _ => .const 1⟩
  have hwf : T.WellFormed = true := by
    simp [T, InputTensor.WellFormed]
  have hprod : (List.replicate r 1).prod = 1 := by simp
  have hsum : (List.replicate r 1).sum = r := by simp
  have h16 := cdm13_prop_16 T hwf (by simp [T, hr])
  refine ⟨hwf, by simp [T, GenTensorFormula.rawSize, hprod],
    by simp [T, GenTensorFormula.repSize, hprod, Nat.add_comm], ?_⟩
  rw [h16.2.2.2.2.2.1]
  simp only [T, List.length_replicate, hprod, hsum]
  omega

/-! ## Section 3: Polynomial-Size Elimination of High-Dimension Inputs (`inputDim ≤ 3`) -/

/-- Replace every input leaf of dimension `> 3` in `F` by its equivalent `inputDim ≤ 3`
standard formula `prop16Formula T`, keeping leaves of dimension `≤ 3` unchanged. -/
def eliminateHighDimInputs {R : Type} [Zero R] [One R] {n : Nat} :
    GenTensorFormula R n → GenTensorFormula R n
  | .leaf T => if T.dims.length ≤ 3 then .leaf T else prop16Formula T
  | .contract i j F₁ F₂ =>
      .contract i j (eliminateHighDimInputs F₁) (eliminateHighDimInputs F₂)

private theorem list_sum_le_len_mul_prod :
    ∀ {dims : List Nat}, dims.all (fun d => decide (0 < d)) = true →
      dims.sum ≤ dims.length * dims.prod
  | [], _ => Nat.le_refl 0
  | d :: ds, h => by
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
      have hpos_ds : 1 ≤ ds.prod := list_prod_pos_of_all_pos h.2
      have ih := list_sum_le_len_mul_prod h.2
      have hd_le : d ≤ d * ds.prod := Nat.le_mul_of_pos_right d hpos_ds
      have hds_le : ds.length * ds.prod ≤ ds.length * (d * ds.prod) :=
        Nat.mul_le_mul_left ds.length (Nat.le_mul_of_pos_left ds.prod h.1)
      simp only [List.sum_cons, List.length_cons, List.prod_cons, Nat.add_mul, Nat.one_mul]
      omega

/-- **Complete Specification of `eliminateHighDimInputs`:**
Every well-formed `{*_{i,j}}`-formula `F` compiles to an equivalent formula `F'` with:
- `inputDim F' ≤ 3`,
- exact same `dims` and `eval`,
- `IsStdFormula` preserved, and
- polynomial representation size `repSize F' ≤ 4 * (repSize F) ^ 4`. -/
theorem eliminateHighDimInputs_spec {R : Type} [CommSemiring R] {n : Nat} :
    ∀ (F : GenTensorFormula R n), F.WellFormed = true →
      let F' := eliminateHighDimInputs F
      F'.WellFormed = true ∧
      F'.dims = F.dims ∧
      F'.inputDim ≤ 3 ∧
      F'.repSize ≤ 4 * F.repSize ^ 4 ∧
      (F.IsStdFormula = true → F'.IsStdFormula = true) ∧
      (∀ {S : Type} [CommSemiring S] (φ : R →+* S) (x : Fin n → S),
        F'.eval φ x = F.eval φ x)
  | .leaf T, hwf => by
      dsimp only [eliminateHighDimInputs]
      split_ifs with h3
      · have hpos : 1 ≤ (GenTensorFormula.leaf T).repSize := by
          have := list_prod_pos_of_all_pos hwf
          simp only [GenTensorFormula.repSize]; omega
        have hpow : (GenTensorFormula.leaf T).repSize ≤ 4 * (GenTensorFormula.leaf T).repSize ^ 4 := by
          have h1 : 1 ≤ (GenTensorFormula.leaf T).repSize ^ 3 := Nat.one_le_pow 3 _ hpos
          nlinarith
        exact ⟨hwf, rfl, h3, hpow, fun h => h, fun _ _ => rfl⟩
      · have hr : 1 ≤ T.dims.length := by omega
        have h16 := cdm13_prop_16 T hwf hr
        have hsum_le : T.dims.sum ≤ T.dims.length * T.dims.prod :=
          list_sum_le_len_mul_prod hwf
        set s := T.dims.prod + T.dims.length
        have hr_le_s : T.dims.length ≤ s := Nat.le_add_left _ _
        have hL_le_s : T.dims.prod ≤ s := Nat.le_add_right _ _
        have hs4 : 4 ≤ s := by
          have := list_prod_pos_of_all_pos hwf; omega
        have hrep_bound : (prop16Formula T).repSize ≤ 4 * s ^ 4 := by
          rw [h16.2.2.2.2.2.2.1]
          have hterm : T.dims.prod ^ 2 * T.dims.sum ≤ s ^ 4 := calc
            T.dims.prod ^ 2 * T.dims.sum
                ≤ T.dims.prod ^ 2 * (T.dims.length * T.dims.prod) :=
              Nat.mul_le_mul_left _ hsum_le
            _ ≤ s ^ 2 * (s * s) :=
              Nat.mul_le_mul (Nat.pow_le_pow_left hL_le_s 2) (Nat.mul_le_mul hr_le_s hL_le_s)
            _ = s ^ 4 := by ring
          have hlin : 4 * T.dims.length + 3 + 2 * T.dims.prod ≤ 3 * s ^ 4 := by
            have hs2 : 16 * s ≤ s ^ 4 := by
              have hsq : 16 ≤ s ^ 2 := by nlinarith
              have hcu : 16 * s ≤ s ^ 3 := by nlinarith
              nlinarith
            nlinarith
          omega
        exact ⟨h16.1, h16.2.2.2.1, h16.2.2.1, hrep_bound, fun _ => h16.2.1, h16.2.2.2.2.2.2.2⟩
  | .contract i j F₁ F₂, hwf => by
      simp only [GenTensorFormula.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf
      obtain ⟨⟨⟨⟨h1w, h2w⟩, hi⟩, hj⟩, hm⟩ := hwf
      obtain ⟨h1w', h1d', h1in', h1rep', h1s', h1ev'⟩ := eliminateHighDimInputs_spec F₁ h1w
      obtain ⟨h2w', h2d', h2in', h2rep', h2s', h2ev'⟩ := eliminateHighDimInputs_spec F₂ h2w
      dsimp only [eliminateHighDimInputs]
      have hwf' : (GenTensorFormula.contract i j (eliminateHighDimInputs F₁)
          (eliminateHighDimInputs F₂)).WellFormed = true := by
        simp only [GenTensorFormula.WellFormed, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨⟨⟨h1w', h2w'⟩, ?_⟩, ?_⟩, ?_⟩
        · unfold GenTensorFormula.dim at hi ⊢; rw [h1d']; exact hi
        · unfold GenTensorFormula.dim at hj ⊢; rw [h2d']; exact hj
        · rw [h1d', h2d']; exact hm
      have hdims' : (GenTensorFormula.contract i j (eliminateHighDimInputs F₁)
          (eliminateHighDimInputs F₂)).dims = (GenTensorFormula.contract i j F₁ F₂).dims := by
        simp only [GenTensorFormula.dims, h1d', h2d']
      have hin' : (GenTensorFormula.contract i j (eliminateHighDimInputs F₁)
          (eliminateHighDimInputs F₂)).inputDim ≤ 3 := by
        simp only [GenTensorFormula.inputDim]; omega
      have hrep' : (GenTensorFormula.contract i j (eliminateHighDimInputs F₁)
          (eliminateHighDimInputs F₂)).repSize ≤
          4 * (GenTensorFormula.contract i j F₁ F₂).repSize ^ 4 := by
        simp only [GenTensorFormula.repSize]
        set a := F₁.repSize
        set b := F₂.repSize
        have hpoly : a ^ 4 + b ^ 4 + 1 ≤ (a + b + 1) ^ 4 := by
          have hexp : (a + b + 1) ^ 4 =
              a ^ 4 + b ^ 4 + 1 +
              (4 * a ^ 3 * b + 6 * a ^ 2 * b ^ 2 + 4 * a * b ^ 3 +
               4 * a ^ 3 + 12 * a ^ 2 * b + 12 * a * b ^ 2 + 4 * b ^ 3 +
               6 * a ^ 2 + 12 * a * b + 6 * b ^ 2 + 4 * a + 4 * b) := by ring
          omega
        nlinarith
      refine ⟨hwf', hdims', hin', hrep', ?_, ?_⟩
      · intro hstd
        simp only [GenTensorFormula.IsStdFormula, Bool.and_eq_true, decide_eq_true_eq] at hstd ⊢
        refine ⟨⟨⟨h1s' hstd.1.1.1, h2s' hstd.1.1.2⟩, ?_⟩, hstd.2⟩
        unfold GenTensorFormula.dim; rw [h1d']; exact hstd.1.2
      · intro S _ φ x
        simp only [GenTensorFormula.eval, h1ev' φ x, h2ev' φ x]

/-- **Combined Unbounded-Input + Total-Tameness Reduction (`normalizeToMaxDimThree`):**
Given any well-formed `{*_{i,j}}`-formula `F` computing a `dim ≤ 3` tensor (in particular any
`dim = 0` scalar formula), `makeTotallyTame (eliminateHighDimInputs F)` computes the exact same
tensor with `maxdim ≤ 3`, `inputDim ≤ 3`, `IsTotallyTame`, `IsStdFormula` preserved, and
representation size `≤ 4 * (repSize F) ^ 4`. -/
def normalizeToMaxDimThree {R : Type} [Zero R] [One R] {n : Nat}
    (F : GenTensorFormula R n) : GenTensorFormula R n :=
  makeTotallyTame (eliminateHighDimInputs F)

/-- Complete specification of `normalizeToMaxDimThree`. -/
theorem normalizeToMaxDimThree_spec {R : Type} [CommSemiring R] {n : Nat}
    (F : GenTensorFormula R n) (hwf : F.WellFormed = true) (hdim : F.dim ≤ 3) :
    let F' := normalizeToMaxDimThree F
    F'.WellFormed = true ∧
    F'.dims = F.dims ∧
    IsTotallyTame F' ∧
    F'.inputDim ≤ 3 ∧
    F'.maxdim ≤ 3 ∧
    F'.repSize ≤ 4 * F.repSize ^ 4 ∧
    (F.IsStdFormula = true → F'.IsStdFormula = true) ∧
    (∀ {S : Type} [CommSemiring S] (φ : R →+* S) (x : Fin n → S),
      F'.eval φ x = F.eval φ x) := by
  obtain ⟨h1w, h1d, h1in, h1rep, h1s, h1ev⟩ := eliminateHighDimInputs_spec F hwf
  obtain ⟨h2w, h2d, h2t, _, h2rep, h2in, _, h2s, h2ev⟩ :=
    cdm13_thm_20_tameness (eliminateHighDimInputs F) h1w
  have hdim' : (normalizeToMaxDimThree F).dim ≤ 3 := by
    unfold normalizeToMaxDimThree GenTensorFormula.dim; rw [h2d, h1d]; exact hdim
  have hmd' : (normalizeToMaxDimThree F).maxdim ≤ 3 := by
    have ht := h2t.isTame; unfold IsTame at ht
    change (makeTotallyTame (eliminateHighDimInputs F)).maxdim ≤ 3
    change (makeTotallyTame (eliminateHighDimInputs F)).dim ≤ 3 at hdim'
    omega
  refine ⟨h2w, h2d.trans h1d, h2t, ?_, hmd', h2rep.trans_le h1rep,
    fun hs => h2s (h1s hs), fun φ x => (h2ev φ x).trans (h1ev φ x)⟩
  change (makeTotallyTame (eliminateHighDimInputs F)).inputDim ≤ 3
  omega

end PNP.CDM13TamenessAndUnboundedInputCore
