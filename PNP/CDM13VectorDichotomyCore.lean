/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CDM13VPCaptureCore

/-!
# CDM '13 `VP` Reverse Compilation & Vector-Free `VBP = VP_{ws}` Dichotomy

This module completes the reverse tensor-formula-to-circuit compilations and the Section 5
vector-free contraction dichotomy of:

- Florent Capelli, Arnaud Durand, and Stefan Mengel, *The Arithmetic Complexity of Tensor
  Contractions*, *STACS 2013*, LIPIcs Vol. 20, pp. 365–376,
  `https://doi.org/10.4230/LIPIcs.STACS.2013.365` (journal version: *Theory of Computing Systems*
  58(4), pp. 506–527, 2016, `https://doi.org/10.1007/s00224-015-9630-8`),

uniformly over every commutative ring `[CommRing R]`.

## Core Results

1. **Multi-Output Multiplicatively Disjoint Compilation & Headline `VP` Equivalences
   (`Proposition 9`, `Corollary 10`, `Theorems 15, 17, 20`, `cdm13_vp_characterization`):**
   Every well-formed `{*_{i,j}}`-formula `F` of `maxdim ≤ k` compiles bottom-up into a
   multiplicatively disjoint `ArithDAG` of size `≤ 2 n^{k+1} |F|` (`cdm13_prop_9`). Combined with
   total tameness (`cdm13_prop_14`, `cdm13_thm_20_tameness`), unbounded-input elimination
   (`normalizeToMaxDimThree_spec`), `cdm13_thm_6`, and `inVPmd_iff_inVP`, this proves that
   `InVP R`, `InVPmd R`, `InTensorStdMaxDim R 3`, `InTensorStdInputDim R 3`, `InTensorStd R`, and
   `InTensorGen R` all coincide over every `[CommRing R]`.
2. **Sharpened Vector-Free Weakly Skew Compilation (`Proposition 18`, `≤ 2 n^2 |F|`):**
   Associative left-spine normalization (`leftAssocVF`, via `cdm13_prop_2`) followed by inline
   right-leaf-private matrix-vector updates (`compileVectorFreeEntry`) compiles any valid output
   entry `F[e]` of a vector-free `{*}`-formula `F` into a weakly skew `ArithDAG`
   (`dagIsWeaklySkew = true`) of size `≤ 2 * F.maxOrder ^ 2 * F.rawSize`, sharpening the published
   `2 n^3 |F|` bound by a factor of `n`.
3. **Vector-Free Dichotomy (`Theorem 19`, `InTensorVectorFree R P ↔ InVPws R P ↔ InVBP R P`):**
   Compiles any topological Algebraic Branching Program `A : ABP R v` into a left-associated
   chain of `(V + 2) × (V + 2)` atomic `2D` input matrices (`abpToVectorFreeFormula`), and joins
   `inTensorVectorFree_subset_inVPws` with `inVPws_iff_inVBP` to establish that disallowing `1D`
   vector contractions drops `{*}`-formula expressivity from `InVP R` to `InVBP R = InVPws R`.
-/

set_option autoImplicit false

namespace PNP.CDM13VectorDichotomyCore

open scoped BigOperators
open PNP.CDM13TensorContractionCore
open PNP.CDM13TamenessAndUnboundedInputCore
open PNP.CDM13VPCaptureCore
open PNP.AlgebraicNaturalProofsCore
open PNP.VSBRDepthReduction
open PNP.VSBRMainTheorem
open PNP.MultDisjointCircuitEquivCore
open PNP.WeaklySkewAndABPEquivCore

/-! ## Section 1: `Proposition 9`, `Corollary 10`, `Theorems 15, 17, 20`, & `VP` Characterization -/

/-- Emit `2 * m - 1` gates computing `∑_{r < m} gs[wL r] * gs[wR r]` (`m ≥ 1`). -/
def emitDotGates {R : Type} {v : Nat} (base : Nat) (wL wR : Nat → Nat) :
    Nat → List (ArithGate R v) × Nat
  | 0 => ([], base)
  | 1 => ([.mul (wL 0) (wR 0)], base)
  | m + 2 =>
      let (prev, acc) := emitDotGates base wL wR (m + 1)
      let pWire := base + prev.length
      (prev ++ [.mul (wL (m + 1)) (wR (m + 1)), .add acc pWire], pWire + 1)

private theorem emitDotGates_spec {R : Type} [CommSemiring R] {v : Nat}
    (base : Nat) (wL wR : Nat → Nat) (hwL : ∀ r, wL r < base) (hwR : ∀ r, wR r < base) :
    ∀ m ≥ 1,
      let (ngs, out) := emitDotGates (R := R) (v := v) base wL wR m
      ngs.length = 2 * m - 1 ∧
      out = base + (2 * m - 2) ∧
      ArithDAG.gatesValidFrom base ngs = true ∧
      (∀ (k : Nat) (hk : k < ngs.length) (a b : Nat),
        ngs[k]'hk = .mul a b → ∃ r < m, a = wL r ∧ b = wR r) ∧
      (∀ {S : Type} [CommSemiring S] (φ : R →+* S) (x : Fin v → S) (pref : List (ArithGate R v)),
        pref.length = base → ArithDAG.gatesValidFrom 0 pref = true →
        (ArithDAG.evalWires φ x (pref ++ ngs)).getD out 0 =
          ∑ r ∈ Finset.range m,
            (ArithDAG.evalWires φ x pref).getD (wL r) 0 *
            (ArithDAG.evalWires φ x pref).getD (wR r) 0)
  | 0, hm => absurd hm (by omega)
  | 1, _ => by
      refine ⟨rfl, rfl, ?_, ?_, ?_⟩
      · simp only [ArithDAG.gatesValidFrom, ArithGate.valid, Bool.and_true,
          Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hwL 0, hwR 0⟩
      · intro k hk a b hmul
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0; simp only [List.getElem_cons_zero, ArithGate.mul.injEq] at hmul
        exact ⟨0, Nat.zero_lt_one, hmul.1.symm, hmul.2.symm⟩
      · intro S _ φ x pref hlen hval
        simp only [Finset.sum_range_one]
        have hval_all : ArithDAG.gatesValidFrom 0 (pref ++ [.mul (wL 0) (wR 0)]) = true := by
          rw [gatesValidFrom_iff_all]; intro k hk; rw [Nat.zero_add]
          by_cases hkp : k < base
          · rw [List.getElem_append_left (by omega)]
            simpa using (gatesValidFrom_iff_all pref 0).mp hval k (by omega)
          · have hkb : k = base := by simp only [List.length_append, List.length_singleton, hlen] at hk; omega
            rw [List.getElem_append_right (by omega)]
            simp [hkb, hlen, ArithGate.valid, hwL 0, hwR 0]
        rw [evalWires_getD_eq_step φ x _ hval_all (by simp [hlen])]
        have hget : GetElem.getElem (pref ++ [ArithGate.mul (wL 0) (wR 0)]) base (by simp [hlen]) =
            ArithGate.mul (wL 0) (wR 0) := by
          rw [List.getElem_append_right (by omega)]; simp [hlen]
        rw [hget]
        simp only [ArithGate.evalStep,
          evalWires_getD_append_left φ x pref _ (by rw [hlen]; exact hwL 0),
          evalWires_getD_append_left φ x pref _ (by rw [hlen]; exact hwR 0)]
  | m + 2, _ => by
      dsimp only [emitDotGates]
      obtain ⟨ih_len, ih_out, ih_val, ih_mul, ih_ev⟩ :=
        emitDotGates_spec (R := R) (v := v) base wL wR hwL hwR (m + 1) (Nat.succ_pos m)
      set prev := (emitDotGates (R := R) (v := v) base wL wR (m + 1)).1
      set acc := (emitDotGates (R := R) (v := v) base wL wR (m + 1)).2
      have hlen : (prev ++ [ArithGate.mul (wL (m + 1)) (wR (m + 1)),
          ArithGate.add acc (base + prev.length)]).length = 2 * (m + 2) - 1 := by
        simp [ih_len]; omega
      have hout : base + prev.length + 1 = base + (2 * (m + 2) - 2) := by omega
      have hval_ext : ArithDAG.gatesValidFrom base
          (prev ++ [ArithGate.mul (wL (m + 1)) (wR (m + 1)),
            ArithGate.add acc (base + prev.length)]) = true := by
        rw [gatesValidFrom_iff_all]; intro k hk
        by_cases hkp : k < prev.length
        · rw [List.getElem_append_left hkp]; exact (gatesValidFrom_iff_all prev base).mp ih_val k hkp
        · have hk2 : k = prev.length ∨ k = prev.length + 1 := by
            simp only [List.length_append, List.length_cons, List.length_nil] at hk; omega
          rcases hk2 with rfl | rfl
          · rw [List.getElem_append_right (le_refl _)]
            simp only [Nat.sub_self, List.getElem_cons_zero, ArithGate.valid, Bool.and_eq_true,
              decide_eq_true_eq]
            exact ⟨Nat.lt_of_lt_of_le (hwL (m + 1)) (Nat.le_add_right _ _),
                   Nat.lt_of_lt_of_le (hwR (m + 1)) (Nat.le_add_right _ _)⟩
          · simp [ArithGate.valid]; omega
      refine ⟨hlen, hout, hval_ext, ?_, ?_⟩
      · intro k hk a b hmul
        by_cases hkp : k < prev.length
        · rw [List.getElem_append_left hkp] at hmul
          obtain ⟨r, hr, ha, hb⟩ := ih_mul k hkp a b hmul
          exact ⟨r, Nat.lt_succ_of_lt hr, ha, hb⟩
        · have hk2 : k = prev.length ∨ k = prev.length + 1 := by
            simp only [List.length_append, List.length_cons, List.length_nil] at hk; omega
          rcases hk2 with rfl | rfl
          · rw [List.getElem_append_right (le_refl _)] at hmul
            simp only [Nat.sub_self, List.getElem_cons_zero, ArithGate.mul.injEq] at hmul
            exact ⟨m + 1, Nat.lt_succ_self _, hmul.1.symm, hmul.2.symm⟩
          · rw [List.getElem_append_right (Nat.le_succ _)] at hmul
            have hsub : prev.length + 1 - prev.length = 1 := by omega
            simp only [hsub, List.getElem_cons_succ, List.getElem_cons_zero] at hmul
            cases hmul
      · intro S _ φ x pref hplen hpval
        let total := pref ++ (prev ++ [ArithGate.mul (wL (m + 1)) (wR (m + 1)),
          ArithGate.add acc (base + prev.length)])
        have htot_len : total.length = base + prev.length + 2 := by simp [total, hplen]; omega
        have htot_val : ArithDAG.gatesValidFrom 0 total = true := by
          rw [gatesValidFrom_iff_all]; intro k hk; rw [Nat.zero_add]
          by_cases hkp : k < base
          · rw [List.getElem_append_left (by omega)]
            simpa using (gatesValidFrom_iff_all pref 0).mp hpval k (by omega)
          · rw [List.getElem_append_right (by omega)]
            simp only [hplen]
            have h1 := (gatesValidFrom_iff_all _ base).mp hval_ext (k - base) (by
              rw [List.length_append, List.length_cons, List.length_cons, List.length_nil]; omega)
            rwa [show base + (k - base) = k by omega] at h1
        have htot_assoc : total = (pref ++ prev) ++
            [ArithGate.mul (wL (m + 1)) (wR (m + 1)), ArithGate.add acc (base + prev.length)] := by
          simp [total, List.append_assoc]
        have hmul_idx : base + prev.length < total.length := by omega
        have hadd_idx : base + prev.length + 1 < total.length := by omega
        have hget_mul : total[base + prev.length]'hmul_idx = .mul (wL (m + 1)) (wR (m + 1)) := by
          simp only [htot_assoc]; rw [List.getElem_append_right (by simp [hplen])]; simp [hplen]
        have hget_add : total[base + prev.length + 1]'hadd_idx = .add acc (base + prev.length) := by
          simp only [htot_assoc]; rw [List.getElem_append_right (by simp [hplen])]; simp [hplen]
        change (ArithDAG.evalWires φ x total).getD (base + prev.length + 1) 0 = _
        rw [evalWires_getD_eq_step φ x total htot_val hadd_idx, hget_add, ArithGate.evalStep,
          evalWires_getD_eq_step φ x total htot_val hmul_idx, hget_mul, ArithGate.evalStep]
        have hacc_eq : (ArithDAG.evalWires φ x total).getD acc 0 =
            (ArithDAG.evalWires φ x (pref ++ prev)).getD acc 0 := by
          rw [htot_assoc]
          exact evalWires_getD_append_left φ x (pref ++ prev) _ (by rw [List.length_append, hplen]; omega)
        have hwL_eq : (ArithDAG.evalWires φ x total).getD (wL (m + 1)) 0 =
            (ArithDAG.evalWires φ x pref).getD (wL (m + 1)) 0 :=
          evalWires_getD_append_left φ x pref _ (by rw [hplen]; exact hwL (m + 1))
        have hwR_eq : (ArithDAG.evalWires φ x total).getD (wR (m + 1)) 0 =
            (ArithDAG.evalWires φ x pref).getD (wR (m + 1)) 0 :=
          evalWires_getD_append_left φ x pref _ (by rw [hplen]; exact hwR (m + 1))
        rw [hacc_eq, ih_ev φ x pref hplen hpval, hwL_eq, hwR_eq, Finset.sum_range_succ _ (m + 1)]

/-- Compile a `GenTensorFormula R v` bottom-up into a multi-output multiplicatively disjoint
gate list `(gs, outMap)` computing every valid entry `F[e]` at wire `outMap e`. -/
def compileFormulaMulti {R : Type} {v : Nat} :
    GenTensorFormula R v → List (ArithGate R v) × (List Nat → Nat)
  | .leaf T =>
      let gs := (List.range T.dims.prod).map fun p => atomToGate (T.entry (decodeIdx T.dims p))
      (gs, fun e => encodeIdx T.dims e)
  | .contract i j G H =>
      let (gsG, mapG) := compileFormulaMulti G
      let (gsH, mapH) := compileFormulaMulti H
      let off := gsG.length
      let base := gsG.length + gsH.length
      let pref := gsG ++ gsH.map (shiftArithGate off)
      let dL := G.dims.eraseIdx i
      let dR := H.dims.eraseIdx j
      let outDims := dL ++ dR
      let kL := dL.length
      let m := G.dims.getD i 0
      let L := outDims.prod
      let step := 2 * m - 1
      let extra := (List.range L).flatMap fun p =>
        let e := decodeIdx outDims p
        let eL := e.take kL
        let eR := e.drop kL
        (emitDotGates (base + p * step)
          (fun r => mapG (insertAt i r eL))
          (fun r => off + mapH (insertAt j r eR)) m).1
      (pref ++ extra, fun e => base + encodeIdx outDims e * step + (2 * m - 2))

private theorem reachGates_subset_of_lt {R : Type} {v : Nat} (C : ArithDAG R v)
    (hval : ArithDAG.gatesValidFrom 0 C.gates = true) (B : Nat) (hB : B ≤ C.gates.length) :
    ∀ w < B, reachGates C w ⊆ Finset.range B := fun w hw x hx =>
  Finset.mem_range.mpr (by have := reachGates_le C hval w (Nat.lt_of_lt_of_le hw hB) x hx; omega)

private theorem reachGates_shift_subset {R : Type} {v : Nat} (gs₁ gs₂ rest : List (ArithGate R v))
    (hval : ArithDAG.gatesValidFrom 0 ((gs₁ ++ gs₂.map (shiftArithGate gs₁.length)) ++ rest) = true)
    (hval2 : ArithDAG.gatesValidFrom 0 gs₂ = true) :
    ∀ j < gs₂.length,
      ∀ x ∈ reachGates ⟨(gs₁ ++ gs₂.map (shiftArithGate gs₁.length)) ++ rest, 0⟩ (gs₁.length + j),
        gs₁.length ≤ x := by
  intro j; induction j using Nat.strong_induction_on with
  | h j ih =>
      intro hj x hx
      let total := (gs₁ ++ gs₂.map (shiftArithGate gs₁.length)) ++ rest
      have hlt : gs₁.length + j < total.length := by simp [total]; omega
      rw [reachGates_eq_of_lt ⟨total, 0⟩ hval hlt] at hx
      have hget : total[gs₁.length + j]'hlt = shiftArithGate gs₁.length (gs₂[j]'hj) := by
        simp only [total]
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (Nat.le_add_right _ _)]
        simp
      rw [hget] at hx
      have hgv := (gatesValidFrom_iff_all gs₂ 0).mp hval2 j hj; rw [Nat.zero_add] at hgv
      cases hg : gs₂[j]'hj with
      | const _ | var _ =>
          rw [hg] at hx; simp only [shiftArithGate, Finset.mem_singleton] at hx; omega
      | add a b | mul a b =>
          rw [hg] at hx hgv
          simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgv
          simp only [shiftArithGate, Finset.mem_insert, Finset.mem_union] at hx
          rcases hx with rfl | hxa | hxb
          · omega
          · rw [Nat.add_comm a gs₁.length] at hxa; exact ih a hgv.1 (by omega) x hxa
          · rw [Nat.add_comm b gs₁.length] at hxb; exact ih b hgv.2 (by omega) x hxb

private theorem reachGates_prefix_eq {R : Type} {v : Nat} (gs₁ gs₂ : List (ArithGate R v))
    (hval1 : ArithDAG.gatesValidFrom 0 gs₁ = true)
    (hval12 : ArithDAG.gatesValidFrom 0 (gs₁ ++ gs₂) = true) :
    ∀ w < gs₁.length, reachGates ⟨gs₁ ++ gs₂, 0⟩ w = reachGates ⟨gs₁, 0⟩ w := by
  intro w; induction w using Nat.strong_induction_on with
  | h w ih =>
      intro hw; have hw12 : w < (gs₁ ++ gs₂).length := by simp; omega
      rw [reachGates_eq_of_lt ⟨gs₁ ++ gs₂, 0⟩ hval12 hw12,
        reachGates_eq_of_lt ⟨gs₁, 0⟩ hval1 hw, List.getElem_append_left hw]
      have hgv := (gatesValidFrom_iff_all gs₁ 0).mp hval1 w hw; rw [Nat.zero_add] at hgv
      cases hg : gs₁[w]'hw with
      | const _ | var _ => rfl
      | add a b | mul a b =>
          simp only [ArithGate.valid, hg, Bool.and_eq_true, decide_eq_true_eq] at hgv
          dsimp only; rw [ih a hgv.1 (by omega), ih b hgv.2 (by omega)]

private theorem reachGates_shift_image {R : Type} {v : Nat} (gs₁ gs₂ rest : List (ArithGate R v))
    (hval2 : ArithDAG.gatesValidFrom 0 gs₂ = true)
    (hval_all : ArithDAG.gatesValidFrom 0 ((gs₁ ++ gs₂.map (shiftArithGate gs₁.length)) ++ rest) = true) :
    ∀ j < gs₂.length,
      reachGates ⟨(gs₁ ++ gs₂.map (shiftArithGate gs₁.length)) ++ rest, 0⟩ (gs₁.length + j) =
        (reachGates ⟨gs₂, 0⟩ j).image (· + gs₁.length) := by
  intro j; induction j using Nat.strong_induction_on with
  | h j ih =>
      intro hj
      let total := (gs₁ ++ gs₂.map (shiftArithGate gs₁.length)) ++ rest
      have hlt : gs₁.length + j < total.length := by simp [total]; omega
      rw [reachGates_eq_of_lt ⟨total, 0⟩ hval_all hlt, reachGates_eq_of_lt ⟨gs₂, 0⟩ hval2 hj]
      have hget : total[gs₁.length + j]'hlt = shiftArithGate gs₁.length (gs₂[j]'hj) := by
        simp only [total]
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (Nat.le_add_right _ _)]
        simp
      rw [hget]
      have hgv := (gatesValidFrom_iff_all gs₂ 0).mp hval2 j hj; rw [Nat.zero_add] at hgv
      cases hg : gs₂[j]'hj with
      | const _ | var _ => simp [shiftArithGate, Nat.add_comm]
      | add a b | mul a b =>
          simp only [ArithGate.valid, hg, Bool.and_eq_true, decide_eq_true_eq] at hgv
          simp only [shiftArithGate, Finset.image_insert, Finset.image_union]
          have ha_c : a + gs₁.length = gs₁.length + a := Nat.add_comm _ _
          have hb_c : b + gs₁.length = gs₁.length + b := Nat.add_comm _ _
          rw [Nat.add_comm j gs₁.length, ha_c, hb_c, ih a hgv.1 (by omega), ih b hgv.2 (by omega)]


/-- **CDM '13 Proposition 9 (`maxdim ≤ k` `{*_{i,j}}`-Formula `→` Multiplicatively Disjoint Circuit):**
Every well-formed `{*_{i,j}}`-formula `F` of `maxdim F ≤ k` compiles into a multiplicatively
disjoint multi-output `ArithDAG` of size `≤ 2 * (max F.maxOrder 1) ^ (k + 1) * F.rawSize`
computing every valid entry `F[e]` across all commutative rings. -/
theorem cdm13_prop_9 {R : Type} [CommSemiring R] {v : Nat} :
    ∀ (F : GenTensorFormula R v) (k N : Nat),
      F.WellFormed = true → F.maxdim ≤ k → max F.maxOrder 1 ≤ N →
      let (gs, outMap) := compileFormulaMulti F
      ArithDAG.gatesValidFrom 0 gs = true ∧
      (∀ (w : Nat) (hw : w < gs.length) (a b : Nat),
        gs[w]'hw = .mul a b → Disjoint (reachGates ⟨gs, 0⟩ a) (reachGates ⟨gs, 0⟩ b)) ∧
      gs.length ≤ 2 * N ^ (k + 1) * F.rawSize ∧
      (∀ e, ValidIdx F.dims e → outMap e < gs.length) ∧
      (∀ {S : Type} [CommSemiring S] (φ : R →+* S) (x : Fin v → S) (e : List Nat),
        ValidIdx F.dims e →
        (ArithDAG.evalWires φ x gs).getD (outMap e) 0 = (F.eval φ x).entry e)
  | .leaf T, k, N, hwf, _, hN => by
      dsimp only [compileFormulaMulti]
      have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
      have hpow1 : 1 ≤ 2 * N ^ (k + 1) := by have := Nat.one_le_pow (k + 1) N hN1; omega
      let gs := (List.range T.dims.prod).map fun p => atomToGate (T.entry (decodeIdx T.dims p))
      have hval : ArithDAG.gatesValidFrom 0 gs = true := by
        rw [gatesValidFrom_iff_all]; intro w hw
        simp only [gs, List.getElem_map, List.getElem_range]
        cases T.entry (decodeIdx T.dims w) <;> rfl
      have hmul : ∀ (w : Nat) (hw : w < gs.length) (a b : Nat),
          gs[w]'hw = .mul a b → Disjoint (reachGates ⟨gs, 0⟩ a) (reachGates ⟨gs, 0⟩ b) := by
        intro w hw a b hm; simp only [gs, List.getElem_map, List.getElem_range] at hm
        cases h : T.entry (decodeIdx T.dims w) <;> rw [h] at hm <;> cases hm
      have hsz : gs.length ≤ 2 * N ^ (k + 1) * (GenTensorFormula.leaf T).rawSize := by
        simp only [gs, List.length_map, List.length_range, GenTensorFormula.rawSize]
        exact Nat.le_mul_of_pos_left _ (by omega)
      refine ⟨hval, hmul, hsz, fun e he => ?_, ?_⟩
      · dsimp only [GenTensorFormula.dims] at he; simpa [gs] using encodeIdx_lt he
      · intro S _ φ x e he
        dsimp only [GenTensorFormula.dims] at he
        have hlt : encodeIdx T.dims e < gs.length := by simpa [gs] using encodeIdx_lt he
        rw [evalWires_getD_eq_step φ x gs hval hlt]
        have hget : gs[encodeIdx T.dims e]'hlt = atomToGate (T.entry e) := by
          simp only [gs, List.getElem_map, List.getElem_range, decodeIdx_encodeIdx he]
        rw [hget]
        simp only [GenTensorFormula.eval, InputTensor.eval, Tensor.mkNorm_entry_of_valid _ _ he]
        cases T.entry e <;> rfl
  | .contract i j G H, k, N, hwf, hmd, hN => by
      dsimp only [compileFormulaMulti]
      have hwf_orig := hwf
      simp only [GenTensorFormula.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf
      obtain ⟨⟨⟨⟨hGw, hHw⟩, hi⟩, hj⟩, hm_eq⟩ := hwf
      have hmdG : G.maxdim ≤ k := by simp only [GenTensorFormula.maxdim] at hmd; omega
      have hmdH : H.maxdim ≤ k := by simp only [GenTensorFormula.maxdim] at hmd; omega
      have hNG : max G.maxOrder 1 ≤ N := by simp only [GenTensorFormula.maxOrder] at hN; omega
      have hNH : max H.maxOrder 1 ≤ N := by simp only [GenTensorFormula.maxOrder] at hN; omega
      obtain ⟨hGv, hGm, hGsz, hGout, hGev⟩ := cdm13_prop_9 G k N hGw hmdG hNG
      obtain ⟨hHv, hHm, hHsz, hHout, hHev⟩ := cdm13_prop_9 H k N hHw hmdH hNH
      let gsG := (compileFormulaMulti G).1; let mapG := (compileFormulaMulti G).2
      let gsH := (compileFormulaMulti H).1; let mapH := (compileFormulaMulti H).2
      let off := gsG.length; let base := gsG.length + gsH.length
      let pref := gsG ++ gsH.map (shiftArithGate off)
      let dL := G.dims.eraseIdx i; let dR := H.dims.eraseIdx j
      let outDims := dL ++ dR; let kL := dL.length
      let m := G.dims.getD i 0; let L := outDims.prod; let step := 2 * m - 1
      have hm_pos : 1 ≤ m := by
        have hpos := GenTensorFormula.dims_all_pos_of_wellFormed hGw
        have hmem : m ∈ G.dims := by dsimp only [m]; rw [list_getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
        have h0 : 0 < m := of_decide_eq_true (List.all_eq_true.mp hpos m hmem)
        omega
      have hm_le_N : m ≤ N := by
        have hmem : m ∈ G.dims := by dsimp only [m]; rw [list_getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
        have := le_trans (le_maxOrderDims_of_mem hmem) (GenTensorFormula.maxOrderDims_le_maxOrder G)
        omega
      have hstep_pos : 0 < step := by omega
      have hL_le : L ≤ N ^ k := by
        have hdim_le : outDims.length ≤ k := by
          simp only [GenTensorFormula.maxdim] at hmd; exact le_trans (le_max_left _ _) hmd
        have hmo_out : maxOrderDims outDims ≤ N := by
          have := GenTensorFormula.maxOrderDims_le_maxOrder (.contract i j G H)
          change maxOrderDims outDims ≤ (GenTensorFormula.contract i j G H).maxOrder at this; omega
        have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
        exact le_trans (prod_le_pow_of_maxOrderDims_le hmo_out) (Nat.pow_le_pow_right hN1 hdim_le)
      have hout_pos : outDims.all (fun d => decide (0 < d)) = true :=
        GenTensorFormula.dims_all_pos_of_wellFormed hwf_orig
      have hpref_len : pref.length = base := by simp [pref, base]
      have hpref_val : ArithDAG.gatesValidFrom 0 pref = true := by
        rw [gatesValidFrom_iff_all]; intro w hw; rw [Nat.zero_add]
        by_cases hw1 : w < off
        · rw [List.getElem_append_left hw1]
          simpa using (gatesValidFrom_iff_all gsG 0).mp hGv w hw1
        · rw [List.getElem_append_right (by omega)]
          have hjw : w - off < gsH.length := by simp only [pref, List.length_append, List.length_map] at hw; omega
          simp only [List.getElem_map]
          have hgv := (gatesValidFrom_iff_all gsH 0).mp hHv (w - off) hjw; rw [Nat.zero_add] at hgv
          cases hg : gsH[w - off]'hjw with
          | const _ | var _ => rfl
          | add a b | mul a b =>
              simp only [shiftArithGate, ArithGate.valid, hg, Bool.and_eq_true, decide_eq_true_eq] at hgv ⊢; omega
      let blk : Nat → List (ArithGate R v) := fun p =>
        let e := decodeIdx outDims p
        (emitDotGates (base + p * step)
          (fun r => mapG (insertAt i r (e.take kL)))
          (fun r => off + mapH (insertAt j r (e.drop kL))) m).1
      let extra := (List.range L).flatMap blk
      have hblk_valid_child : ∀ p < L, ∀ r < m,
          mapG (insertAt i r ((decodeIdx outDims p).take kL)) < off ∧
          off + mapH (insertAt j r ((decodeIdx outDims p).drop kL)) < base := by
        intro p hp r hr
        have hv_e := validIdx_decodeIdx hout_pos hp
        have hsp := (validIdx_append_iff (d₁ := dL) (d₂ := dR)).mp hv_e
        have hrG : r < G.dims[i]'hi := by rw [← list_getD_eq_getElem G.dims 0 hi]; exact hr
        have hrH : r < H.dims[j]'hj := by rw [← list_getD_eq_getElem H.dims 0 hj, ← hm_eq]; exact hr
        have hvG : ValidIdx G.dims (insertAt i r ((decodeIdx outDims p).take kL)) :=
          (validIdx_insertAt_iff hi).mpr ⟨hrG, hsp.1⟩
        have hvH : ValidIdx H.dims (insertAt j r ((decodeIdx outDims p).drop kL)) :=
          (validIdx_insertAt_iff hj).mpr ⟨hrH, hsp.2⟩
        exact ⟨hGout _ hvG, Nat.add_lt_add_left (hHout _ hvH) off⟩
      have hblk_len : ∀ p, (blk p).length = step := fun p => by
        have hlen : ∀ (b0 : Nat) (wL wR : Nat → Nat) (k : Nat), 1 ≤ k →
            (emitDotGates (R := R) (v := v) b0 wL wR k).1.length = 2 * k - 1 := by
          intro b0 wL wR k hk; induction k with
          | zero => omega
          | succ k ih =>
              cases k with
              | zero => rfl
              | succ k' =>
                  simp only [emitDotGates, List.length_append, List.length_cons, List.length_nil]
                  have := ih (Nat.succ_pos k'); omega
        exact hlen _ _ _ m hm_pos
      obtain ⟨hflat_len, hflat_get⟩ := flatMap_range_uniform blk step hblk_len
      have hblk_spec : ∀ p < L,
          ArithDAG.gatesValidFrom (base + p * step) (blk p) = true ∧
          (∀ (t : Nat) (ht : t < (blk p).length) (a b : Nat),
            GetElem.getElem (blk p) t ht = ArithGate.mul a b → a < off ∧ off ≤ b ∧ b < base) ∧
          (∀ {S : Type} [CommSemiring S] (φ : R →+* S) (x : Fin v → S) (p_pre : List (ArithGate R v)),
            p_pre.length = base + p * step → ArithDAG.gatesValidFrom 0 p_pre = true →
            (∀ u < base, (ArithDAG.evalWires φ x p_pre).getD u 0 =
              (ArithDAG.evalWires φ x pref).getD u 0) →
            (ArithDAG.evalWires φ x (p_pre ++ blk p)).getD (base + p * step + (2 * m - 2)) 0 =
              ∑ r ∈ Finset.range m,
                (ArithDAG.evalWires φ x pref).getD (mapG (insertAt i r ((decodeIdx outDims p).take kL))) 0 *
                (ArithDAG.evalWires φ x pref).getD (off + mapH (insertAt j r ((decodeIdx outDims p).drop kL))) 0) := by
        intro p hp
        let e := decodeIdx outDims p
        let wL : Nat → Nat := fun r => if r < m then mapG (insertAt i r (e.take kL)) else 0
        let wR : Nat → Nat := fun r => if r < m then off + mapH (insertAt j r (e.drop kL)) else 0
        have hdot_eq : ∀ k ≤ m,
            emitDotGates (R := R) (v := v) (base + p * step)
              (fun r => mapG (insertAt i r (e.take kL)))
              (fun r => off + mapH (insertAt j r (e.drop kL))) k =
            emitDotGates (base + p * step) wL wR k := by
          intro k; induction k with
          | zero => intro _; rfl
          | succ k ih =>
              cases k with
              | zero =>
                  intro hm1
                  change emitDotGates (base + p * step) _ _ 1 = emitDotGates (base + p * step) wL wR 1
                  unfold emitDotGates
                  have h0m : 0 < m := by omega
                  simp only [wL, wR, h0m, ↓reduceIte]
              | succ k' =>
                  intro hk; simp only [emitDotGates, ih (by omega)]
                  have hlt : k' + 1 < m := by omega
                  simp [wL, wR, hlt]
        have hpos_off : 0 < off := by
          have hne : ValidIdx G.dims (decodeIdx G.dims 0) :=
            validIdx_decodeIdx (GenTensorFormula.dims_all_pos_of_wellFormed hGw)
              (list_prod_pos_of_all_pos (GenTensorFormula.dims_all_pos_of_wellFormed hGw))
          have := hGout _ hne; dsimp only [off, gsG]; omega
        have hwL_lt : ∀ r, wL r < base + p * step := fun r => by
          dsimp only [wL, e, base]; split_ifs with hr
          · have := (hblk_valid_child p hp r hr).1; omega
          · omega
        have hwR_lt : ∀ r, wR r < base + p * step := fun r => by
          dsimp only [wR, e, base]; split_ifs with hr
          · have := (hblk_valid_child p hp r hr).2; dsimp only [base] at this; omega
          · omega
        have hsp := emitDotGates_spec (R := R) (v := v) (base + p * step) wL wR hwL_lt hwR_lt m hm_pos
        have hblk_eq : blk p = (emitDotGates (base + p * step) wL wR m).1 :=
          congrArg Prod.fst (hdot_eq m (le_refl m))
        refine ⟨hblk_eq.symm ▸ hsp.2.2.1, ?_, ?_⟩
        · intro t ht a b hmul
          have hmul' : (emitDotGates (base + p * step) wL wR m).1[t]'(hblk_eq ▸ ht) =
              ArithGate.mul a b := by
            have h1 : Option.some (GetElem.getElem (blk p) t ht) =
                (emitDotGates (base + p * step) wL wR m).1[t]? := by
              rw [← List.getElem?_eq_getElem ht, hblk_eq]
            rw [List.getElem?_eq_getElem (hblk_eq ▸ ht)] at h1
            exact (Option.some.inj h1).symm.trans hmul
          obtain ⟨r, hr, ha, hb⟩ := hsp.2.2.2.1 t (hblk_eq ▸ ht) a b hmul'
          have hvc := hblk_valid_child p hp r hr
          simp only [wL, wR, hr, ↓reduceIte] at ha hb
          exact ⟨ha ▸ hvc.1, hb ▸ Nat.le_add_right off _, hb ▸ hvc.2⟩
        · intro S _ φ x p_pre hplen hpval hagree
          rw [hblk_eq, ← hsp.2.1, hsp.2.2.2.2 φ x p_pre hplen hpval]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hr_lt : r < m := Finset.mem_range.mp hr
          have hvc := hblk_valid_child p hp r hr_lt
          simp only [wL, wR, hr_lt, ↓reduceIte]
          have hlt1 : mapG (insertAt i r (e.take kL)) < base := by
            dsimp only [e, base]; have := hvc.1; omega
          have hlt2 : off + mapH (insertAt j r (e.drop kL)) < base := by
            dsimp only [e]; exact hvc.2
          rw [hagree _ hlt1, hagree _ hlt2]
      have hall_val : ArithDAG.gatesValidFrom 0 (pref ++ extra) = true := by
        rw [gatesValidFrom_iff_all]; intro w hw; rw [Nat.zero_add]
        by_cases hwb : w < base
        · rw [List.getElem_append_left (by omega)]
          simpa using (gatesValidFrom_iff_all pref 0).mp hpref_val w (by omega)
        · rw [List.getElem_append_right (by omega)]
          have hw_ex : w - base < L * step := by
            simp only [List.length_append, hpref_len, extra, hflat_len] at hw; omega
          let p := (w - base) / step; let t := (w - base) % step
          have hp_lt : p < L := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
          have ht_lt : t < step := Nat.mod_lt _ hstep_pos
          have hsplit : w - base = p * step + t := by
            have := Nat.div_add_mod (w - base) step; rw [Nat.mul_comm] at this; exact this.symm
          have hget : extra[w - base]'(by rw [hflat_len]; exact hw_ex) =
              GetElem.getElem (blk p) t (by rw [hblk_len]; exact ht_lt) := by
            simpa only [extra, ← hsplit] using hflat_get L p t hp_lt ht_lt
          simp only [hpref_len]; rw [hget]
          have hgv := (gatesValidFrom_iff_all (blk p) (base + p * step)).mp (hblk_spec p hp_lt).1 t
            (by rw [hblk_len]; exact ht_lt)
          rwa [show base + p * step + t = w by omega] at hgv
      have hall_mul : ∀ (w : Nat) (hw : w < (pref ++ extra).length) (a b : Nat),
          GetElem.getElem (pref ++ extra) w hw = ArithGate.mul a b →
          Disjoint (reachGates ⟨pref ++ extra, 0⟩ a) (reachGates ⟨pref ++ extra, 0⟩ b) := by
        intro w hw a b hmul
        by_cases hw1 : w < off
        · rw [List.getElem_append_left (by rw [hpref_len]; omega),
            List.getElem_append_left hw1] at hmul
          have hgv := (gatesValidFrom_iff_all gsG 0).mp hGv w hw1
          rw [Nat.zero_add, hmul] at hgv
          simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgv
          have htot_assoc : pref ++ extra = gsG ++ (gsH.map (shiftArithGate off) ++ extra) := by
            simp [pref, List.append_assoc]
          have hval_assoc : ArithDAG.gatesValidFrom 0
              (gsG ++ (gsH.map (shiftArithGate off) ++ extra)) = true := htot_assoc ▸ hall_val
          rw [htot_assoc, reachGates_prefix_eq gsG _ hGv hval_assoc a (by omega),
            reachGates_prefix_eq gsG _ hGv hval_assoc b (by omega)]
          exact hGm w hw1 a b hmul
        · by_cases hw2 : w < base
          · rw [List.getElem_append_left (by rw [hpref_len]; omega),
              List.getElem_append_right (by omega)] at hmul
            have hjw : w - off < gsH.length := by omega
            simp only [List.getElem_map] at hmul
            cases hg : gsH[w - off]'hjw with
            | const _ | var _ | add _ _ => rw [hg] at hmul; cases hmul
            | mul a' b' =>
                rw [hg] at hmul; simp only [shiftArithGate, ArithGate.mul.injEq] at hmul
                rcases hmul with ⟨rfl, rfl⟩
                have hgv := (gatesValidFrom_iff_all gsH 0).mp hHv (w - off) hjw
                rw [Nat.zero_add, hg] at hgv
                simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgv
                have ha_c : a' + off = off + a' := Nat.add_comm _ _
                have hb_c : b' + off = off + b' := Nat.add_comm _ _
                rw [ha_c, hb_c,
                  reachGates_shift_image gsG gsH extra hHv hall_val a' (by omega),
                  reachGates_shift_image gsG gsH extra hHv hall_val b' (by omega)]
                rw [Finset.disjoint_left]; intro x hx1 hx2
                obtain ⟨u1, hu1, rfl⟩ := Finset.mem_image.mp hx1
                obtain ⟨u2, hu2, heq⟩ := Finset.mem_image.mp hx2
                have hu12 : u1 = u2 := by omega
                subst hu12
                exact Finset.disjoint_left.mp (hHm (w - off) hjw a' b' hg) hu1 hu2
          · rw [List.getElem_append_right (by omega)] at hmul
            have hw_ex : w - base < L * step := by
              simp only [List.length_append, hpref_len, extra, hflat_len] at hw; omega
            let p := (w - base) / step; let t := (w - base) % step
            have hp_lt : p < L := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
            have ht_lt : t < step := Nat.mod_lt _ hstep_pos
            have hsplit : w - base = p * step + t := by
              have := Nat.div_add_mod (w - base) step; rw [Nat.mul_comm] at this; exact this.symm
            have hget : extra[w - base]'(by rw [hflat_len]; exact hw_ex) =
                GetElem.getElem (blk p) t (by rw [hblk_len]; exact ht_lt) := by
              simpa only [extra, ← hsplit] using hflat_get L p t hp_lt ht_lt
            simp only [hpref_len] at hmul; rw [hget] at hmul
            obtain ⟨ha_lt, hb_ge, hb_lt⟩ := (hblk_spec p hp_lt).2.1 t (by rw [hblk_len]; exact ht_lt) a b hmul
            rw [Finset.disjoint_left]; intro x hxa hxb
            have hx_lt : x < off := Finset.mem_range.mp
              (reachGates_subset_of_lt ⟨pref ++ extra, 0⟩ hall_val off (by simp [pref]; omega) a ha_lt hxa)
            have hx_ge : off ≤ x := by
              have hb_eq : b = off + (b - off) := by omega
              rw [hb_eq] at hxb
              exact reachGates_shift_subset gsG gsH extra hall_val hHv (b - off) (by omega) x hxb
            omega
      have hall_sz : (pref ++ extra).length ≤
          2 * N ^ (k + 1) * (GenTensorFormula.contract i j G H).rawSize := by
        simp only [List.length_append, hpref_len, extra, hflat_len, GenTensorFormula.rawSize]
        have hmul_step : L * step ≤ 2 * N ^ (k + 1) := by
          have h1 : L * step ≤ N ^ k * (2 * N) := Nat.mul_le_mul hL_le (by dsimp only [step]; omega)
          have h2 : N ^ k * (2 * N) = 2 * N ^ (k + 1) := by rw [pow_succ]; ring
          omega
        have hexp : 2 * N ^ (k + 1) * (G.rawSize + H.rawSize + 1) =
            2 * N ^ (k + 1) * G.rawSize + 2 * N ^ (k + 1) * H.rawSize + 2 * N ^ (k + 1) := by ring
        rw [hexp]; dsimp only [base, gsG, gsH]; omega
      have hall_out : ∀ e, ValidIdx outDims e →
          base + encodeIdx outDims e * step + (2 * m - 2) < (pref ++ extra).length := by
        intro e he; have hp : encodeIdx outDims e < L := encodeIdx_lt he
        simp only [List.length_append, hpref_len, extra, hflat_len]
        have h1 : (encodeIdx outDims e + 1) * step ≤ L * step := Nat.mul_le_mul_right step hp
        rw [Nat.add_mul, Nat.one_mul] at h1; dsimp only [step] at h1 ⊢; omega
      refine ⟨hall_val, hall_mul, hall_sz, hall_out, ?_⟩
      intro S _ φ x e he
      let p := encodeIdx outDims e
      have hp_lt : p < L := encodeIdx_lt he
      have hdec_p : decodeIdx outDims p = e := decodeIdx_encodeIdx he
      have hpref_evG : ∀ u < off, (ArithDAG.evalWires φ x pref).getD u 0 =
          (ArithDAG.evalWires φ x gsG).getD u 0 := fun u hu => evalWires_getD_append_left φ x gsG _ hu
      have hpref_evH : ∀ j' < gsH.length, (ArithDAG.evalWires φ x pref).getD (off + j') 0 =
          (ArithDAG.evalWires φ x gsH).getD j' 0 := by
        intro j'; induction j' using Nat.strong_induction_on with
        | h j' ih =>
            intro hj'
            have hlt_p : off + j' < pref.length := by rw [hpref_len]; dsimp only [base]; omega
            rw [evalWires_getD_eq_step φ x pref hpref_val hlt_p,
              evalWires_getD_eq_step φ x gsH hHv hj']
            have hget : pref[off + j']'hlt_p = shiftArithGate off (gsH[j']'hj') := by
              simp only [pref]; rw [List.getElem_append_right (Nat.le_add_right _ _)]; simp
            rw [hget]
            have hgv := (gatesValidFrom_iff_all gsH 0).mp hHv j' hj'; rw [Nat.zero_add] at hgv
            cases hg : gsH[j']'hj' with
            | const _ | var _ => rfl
            | add a b | mul a b =>
                simp only [ArithGate.valid, hg, Bool.and_eq_true, decide_eq_true_eq] at hgv
                simp only [shiftArithGate, ArithGate.evalStep]
                rw [Nat.add_comm a off, Nat.add_comm b off, ih a hgv.1 (by omega), ih b hgv.2 (by omega)]
      have hextra_split : extra =
          (List.range p).flatMap blk ++ blk p ++
            ((List.range (L - p - 1)).map (· + (p + 1))).flatMap blk := by
        have hr1 : List.range L = List.range (p + 1) ++ (List.range (L - (p + 1))).map (· + (p + 1)) := by
          have hadd : List.range ((p + 1) + (L - (p + 1))) =
              List.range (p + 1) ++ (List.range (L - (p + 1))).map ((p + 1) + ·) := List.range_add
          rw [show p + 1 + (L - (p + 1)) = L by omega] at hadd
          simpa [Nat.add_comm] using hadd
        have hr2 : List.range (p + 1) = List.range p ++ [p] := List.range_succ
        simp only [extra, hr1, hr2, List.flatMap_append, List.flatMap_singleton,
          show L - (p + 1) = L - p - 1 by omega]
      let p_pre := pref ++ (List.range p).flatMap blk
      have hp_pre_len : p_pre.length = base + p * step := by simp [p_pre, hpref_len, hflat_len]
      have hp_pre_val : ArithDAG.gatesValidFrom 0 p_pre = true := by
        rw [gatesValidFrom_iff_all]; intro w hw
        have hw_all : w < (pref ++ extra).length := by
          rw [hextra_split]; simp only [p_pre, List.length_append] at hw ⊢; omega
        have hget_eq : GetElem.getElem (pref ++ extra) w hw_all = p_pre[w]'hw := by
          have h1 : pref ++ extra =
              p_pre ++ (blk p ++ ((List.range (L - p - 1)).map (· + (p + 1))).flatMap blk) := by
            rw [hextra_split]; simp [p_pre, List.append_assoc]
          simp only [h1, List.getElem_append_left hw]
        rw [← hget_eq]; exact (gatesValidFrom_iff_all (pref ++ extra) 0).mp hall_val w hw_all
      have hagree : ∀ u < base, (ArithDAG.evalWires φ x p_pre).getD u 0 =
          (ArithDAG.evalWires φ x pref).getD u 0 := fun u hu =>
        evalWires_getD_append_left φ x pref _ (by rw [hpref_len]; exact hu)
      have htot_eq : pref ++ extra = (p_pre ++ blk p) ++
          ((List.range (L - p - 1)).map (· + (p + 1))).flatMap blk := by
        rw [hextra_split]; simp [p_pre, List.append_assoc]
      have htarget_lt : base + p * step + (2 * m - 2) < (p_pre ++ blk p).length := by
        rw [List.length_append, hp_pre_len, hblk_len]; dsimp only [step]; omega
      rw [htot_eq, evalWires_getD_append_left φ x (p_pre ++ blk p) _ htarget_lt,
        (hblk_spec p hp_lt).2.2 φ x p_pre hp_pre_len hp_pre_val hagree]
      have hsp := (validIdx_append_iff (d₁ := dL) (d₂ := dR)).mp he
      have he_eq : e = e.take kL ++ e.drop kL := (List.take_append_drop kL e).symm
      rw [GenTensorFormula.eval]; conv_rhs => rw [he_eq]
      rw [contractIJ_entry_append (T := G.eval φ x) (G := H.eval φ x)
        (by simpa [dL] using hsp.1) (by simpa [dR] using hsp.2)]
      simp only [GenTensorFormula.eval_dims, hdec_p]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr_lt : r < m := Finset.mem_range.mp hr
      have hrG : r < G.dims[i]'hi := by rw [← list_getD_eq_getElem G.dims 0 hi]; exact hr_lt
      have hrH : r < H.dims[j]'hj := by rw [← list_getD_eq_getElem H.dims 0 hj, ← hm_eq]; exact hr_lt
      have hvG : ValidIdx G.dims (insertAt i r (e.take kL)) := (validIdx_insertAt_iff hi).mpr ⟨hrG, hsp.1⟩
      have hvH : ValidIdx H.dims (insertAt j r (e.drop kL)) := (validIdx_insertAt_iff hj).mpr ⟨hrH, hsp.2⟩
      rw [hpref_evG _ (hGout _ hvG), hGev φ x _ hvG, hpref_evH _ (hHout _ hvH), hHev φ x _ hvH]

/-- Extract a single-output multiplicatively disjoint `ArithDAG` for a scalar (`F.dims = []`) formula. -/
def compileScalarFormula {R : Type} {v : Nat} (F : GenTensorFormula R v) : ArithDAG R v :=
  let (gs, outMap) := compileFormulaMulti F
  { gates := gs, output := outMap [] }

/-- **CDM '13 Corollary 10 (Generalized `{*_{i,j}}`, `maxdim ≤ k` `→` `InVPmd R`).** -/
theorem cdm13_cor_10_gen {R : Type} [CommRing R] {k : Nat}
    {P : PNP.IdealProofSystem.PolyFamily R}
    (hV : PNP.IdealProofSystem.IsPolyBounded P.numVars)
    (F : (n : Nat) → GenTensorFormula R (P.numVars n)) (cs ks : Nat)
    (hmd : ∀ n, (F n).maxdim ≤ k)
    (hsz : ∀ n, (F n).repSize ≤ cs * (n + 2) ^ ks)
    (hcomp : ∀ n, FormulaComputesPolyAt P n (F n)) :
    InVPmd R P := by
  refine ⟨hV, fun n => compileScalarFormula (F n),
    2 * (cs + 1) ^ (k + 2), (k + 2) * ks, ?_, ?_, ?_⟩
  · intro n
    obtain ⟨hwf, hdim0, _⟩ := hcomp n
    have hmo : max (F n).maxOrder 1 ≤ (cs + 1) * (n + 2) ^ ks := by
      have h1 := (GenTensorFormula.maxOrder_le_rawSize hwf).trans (GenTensorFormula.rawSize_le_repSize (F n))
      have h2 := hsz n; have hp : 1 ≤ (n + 2) ^ ks := Nat.one_le_pow _ _ (by omega)
      rw [Nat.add_mul, Nat.one_mul]; omega
    obtain ⟨hval, hmul, _, hout, _⟩ := cdm13_prop_9 (F n) k ((cs + 1) * (n + 2) ^ ks) hwf (hmd n) hmo
    rw [isMultDisjoint_iff]; refine ⟨⟨hval, hout [] (by rw [hdim0]; trivial)⟩, hmul⟩
  · intro n
    obtain ⟨hwf, _, _⟩ := hcomp n
    have hp : 1 ≤ (n + 2) ^ ks := Nat.one_le_pow _ _ (by omega)
    have hN : max (F n).maxOrder 1 ≤ (cs + 1) * (n + 2) ^ ks := by
      have h1 := (GenTensorFormula.maxOrder_le_rawSize hwf).trans (GenTensorFormula.rawSize_le_repSize (F n))
      have h2 := hsz n; rw [Nat.add_mul, Nat.one_mul]; omega
    obtain ⟨_, _, hlen, _, _⟩ := cdm13_prop_9 (F n) k ((cs + 1) * (n + 2) ^ ks) hwf (hmd n) hN
    have hraw : (F n).rawSize ≤ (cs + 1) * (n + 2) ^ ks := by
      have h1 := (GenTensorFormula.rawSize_le_repSize (F n)).trans (hsz n)
      rw [Nat.add_mul, Nat.one_mul]; omega
    calc (compileScalarFormula (F n)).size
        ≤ 2 * ((cs + 1) * (n + 2) ^ ks) ^ (k + 1) * (F n).rawSize := hlen
      _ ≤ 2 * ((cs + 1) * (n + 2) ^ ks) ^ (k + 1) * ((cs + 1) * (n + 2) ^ ks) :=
          Nat.mul_le_mul_left _ hraw
      _ = 2 * (cs + 1) ^ (k + 2) * (n + 2) ^ ((k + 2) * ks) := by
          rw [mul_pow, ← pow_mul, show k + 2 = (k + 1) + 1 by omega, pow_succ,
            show (k + 1 + 1) * ks = (k + 1) * ks + ks by ring, pow_add]; ring
  · intro S _ ι n x
    obtain ⟨hwf, hdim0, hev⟩ := hcomp n
    have hp : 1 ≤ (n + 2) ^ ks := Nat.one_le_pow _ _ (by omega)
    have hN : max (F n).maxOrder 1 ≤ (cs + 1) * (n + 2) ^ ks := by
      have h1 := (GenTensorFormula.maxOrder_le_rawSize hwf).trans (GenTensorFormula.rawSize_le_repSize (F n))
      have h2 := hsz n; rw [Nat.add_mul, Nat.one_mul]; omega
    obtain ⟨_, _, _, _, h9ev⟩ := cdm13_prop_9 (F n) k ((cs + 1) * (n + 2) ^ ks) hwf (hmd n) hN
    exact (h9ev ι x [] (by rw [hdim0]; trivial)).trans (hev ι x)

/-- **CDM '13 Corollary 10 (`InTensorStdMaxDim R k P → InVP R P`).** -/
theorem cdm13_cor_10 {R : Type} [CommRing R] {k : Nat}
    {P : PNP.IdealProofSystem.PolyFamily R} (h : InTensorStdMaxDim R k P) :
    PNP.IdealProofSystem.InVP R P := by
  obtain ⟨hV, F, cs, ks, _, hmd, hsz, hcomp⟩ := h
  exact (inVPmd_iff_inVP R P).mp (cdm13_cor_10_gen hV F cs ks hmd hsz hcomp)

/-- **CDM '13 Theorem 15 (`InTensorStdInputDim R p P → InVP R P`).** -/
theorem cdm13_thm_15 {R : Type} [CommRing R] {p : Nat}
    {P : PNP.IdealProofSystem.PolyFamily R} (h : InTensorStdInputDim R p P) :
    PNP.IdealProofSystem.InVP R P := by
  obtain ⟨hV, F, cs, ks, hstd, hin, hsz, hcomp⟩ := h
  refine cdm13_cor_10 (k := p) ⟨hV, fun n => makeTotallyTame (F n), cs, ks, ?_, ?_, ?_, ?_⟩
  · intro n; exact (cdm13_prop_14 (F n) (hcomp n).1 (hstd n)).2.1
  · intro n
    have h14 := cdm13_prop_14 (F n) (hcomp n).1 (hstd n)
    have ht := h14.2.2.1.isTame
    have hd0 : (makeTotallyTame (F n)).dim = 0 := by
      unfold GenTensorFormula.dim; rw [h14.2.2.2.1, (hcomp n).2.1]; rfl
    unfold IsTame at ht
    have hi_le : (makeTotallyTame (F n)).inputDim ≤ p := by rw [h14.2.2.2.2.2.2.1]; exact hin n
    dsimp only; omega
  · intro n; rw [(cdm13_prop_14 (F n) (hcomp n).1 (hstd n)).2.2.2.2.2.1]; exact hsz n
  · intro n
    have h14 := cdm13_prop_14 (F n) (hcomp n).1 (hstd n)
    refine ⟨h14.1, h14.2.2.2.1.trans (hcomp n).2.1, fun ι x => ?_⟩
    unfold GenTensorFormula.evalScalar
    rw [h14.2.2.2.2.2.2.2.2 ι x]; exact (hcomp n).2.2 ι x

/-- **CDM '13 Theorem 20 (`InTensorGen R P → InVP R P`).** -/
theorem cdm13_thm_20_vp {R : Type} [CommRing R]
    {P : PNP.IdealProofSystem.PolyFamily R} (h : InTensorGen R P) :
    PNP.IdealProofSystem.InVP R P := by
  obtain ⟨hV, F, cs, ks, hsz, hcomp⟩ := h
  refine (inVPmd_iff_inVP R P).mp (cdm13_cor_10_gen (k := 3) hV
    (fun n => normalizeToMaxDimThree (F n)) (4 * cs ^ 4) (4 * ks) ?_ ?_ ?_)
  · intro n
    have hd0 : (F n).dim ≤ 3 := by unfold GenTensorFormula.dim; rw [(hcomp n).2.1]; simp
    exact (normalizeToMaxDimThree_spec (F n) (hcomp n).1 hd0).2.2.2.2.1
  · intro n
    have hd0 : (F n).dim ≤ 3 := by unfold GenTensorFormula.dim; rw [(hcomp n).2.1]; simp
    have hsp := normalizeToMaxDimThree_spec (F n) (hcomp n).1 hd0
    calc (normalizeToMaxDimThree (F n)).repSize
        ≤ 4 * (F n).repSize ^ 4 := hsp.2.2.2.2.2.1
      _ ≤ 4 * (cs * (n + 2) ^ ks) ^ 4 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (hsz n) 4)
      _ = 4 * cs ^ 4 * (n + 2) ^ (4 * ks) := by rw [mul_pow, ← pow_mul, Nat.mul_comm ks 4]; ring
  · intro n
    have hd0 : (F n).dim ≤ 3 := by unfold GenTensorFormula.dim; rw [(hcomp n).2.1]; simp
    have hsp := normalizeToMaxDimThree_spec (F n) (hcomp n).1 hd0
    refine ⟨hsp.1, hsp.2.1.trans (hcomp n).2.1, fun ι x => ?_⟩
    unfold GenTensorFormula.evalScalar
    rw [hsp.2.2.2.2.2.2.2 ι x]; exact (hcomp n).2.2 ι x

/-- **CDM '13 Theorem 17 (`InTensorStd R P → InVP R P`).** -/
theorem cdm13_thm_17 {R : Type} [CommRing R]
    {P : PNP.IdealProofSystem.PolyFamily R} (h : InTensorStd R P) :
    PNP.IdealProofSystem.InVP R P := by
  obtain ⟨hV, F, cs, ks, _, hsz, hcomp⟩ := h
  exact cdm13_thm_20_vp ⟨hV, F, cs, ks, hsz, hcomp⟩

/-- **Headline CDM '13 `VP` Tensor-Contraction Characterization Theorem (`cdm13_vp_characterization`):**
Over every commutative ring `[CommRing R]`, Valiant's `InVP R`, `InVPmd R`, `maxdim ≤ 3`
`{*}`-formulas, `inputDim ≤ 3` `{*}`-formulas, unrestricted `{*}`-formulas, and unrestricted
`{*_{i,j}}`-formulas all define the **exact same complexity class**. -/
theorem cdm13_vp_characterization (R : Type) [CommRing R]
    (P : PNP.IdealProofSystem.PolyFamily R) :
    (PNP.IdealProofSystem.InVP R P ↔ InVPmd R P) ∧
    (PNP.IdealProofSystem.InVP R P ↔ InTensorStdMaxDim R 3 P) ∧
    (PNP.IdealProofSystem.InVP R P ↔ InTensorStdInputDim R 3 P) ∧
    (PNP.IdealProofSystem.InVP R P ↔ InTensorStd R P) ∧
    (PNP.IdealProofSystem.InVP R P ↔ InTensorGen R P) := by
  have h1 : PNP.IdealProofSystem.InVP R P → InTensorStdMaxDim R 3 P := cdm13_thm_6
  have h2 : InTensorStdMaxDim R 3 P → InTensorStdInputDim R 3 P := by
    rintro ⟨hV, F, cs, ks, hstd, hmd, hsz, hcomp⟩
    exact ⟨hV, F, cs, ks, hstd, fun n => le_trans (GenTensorFormula.inputDim_le_maxdim _) (hmd n),
      hsz, hcomp⟩
  have h3 : InTensorStdInputDim R 3 P → InTensorStd R P := by
    rintro ⟨hV, F, cs, ks, hstd, _, hsz, hcomp⟩
    exact ⟨hV, F, cs, ks, hstd, hsz, hcomp⟩
  have h4 : InTensorStd R P → InTensorGen R P := by
    rintro ⟨hV, F, cs, ks, _, hsz, hcomp⟩
    exact ⟨hV, F, cs, ks, hsz, hcomp⟩
  have h5 : InTensorGen R P → PNP.IdealProofSystem.InVP R P := cdm13_thm_20_vp
  exact ⟨(inVPmd_iff_inVP R P).symm,
    ⟨h1, fun h => h5 (h4 (h3 (h2 h)))⟩,
    ⟨fun h => h2 (h1 h), fun h => h5 (h4 (h3 h))⟩,
    ⟨fun h => h3 (h2 (h1 h)), fun h => h5 (h4 h)⟩,
    ⟨fun h => h4 (h3 (h2 (h1 h))), h5⟩⟩


/-! ## Section 2: Associative Left-Spine Normalization & Sharpened `Proposition 18` -/

/-- Every well-formed tensor formula `F` with `k` contraction gates has raw size `≥ 2 * k + 1`. -/
theorem two_mul_numContractions_add_one_le_rawSize {R : Type} {v : Nat} :
    ∀ {F : GenTensorFormula R v}, F.WellFormed = true →
      2 * F.numContractions + 1 ≤ F.rawSize
  | .leaf _, hwf => by
      simp only [GenTensorFormula.numContractions, GenTensorFormula.rawSize]
      have := list_prod_pos_of_all_pos hwf
      omega
  | .contract _ _ G H, hwf => by
      simp only [GenTensorFormula.WellFormed, Bool.and_eq_true] at hwf
      have h1 := two_mul_numContractions_add_one_le_rawSize hwf.1.1.1.1
      have h2 := two_mul_numContractions_add_one_le_rawSize hwf.1.1.1.2
      simp only [GenTensorFormula.numContractions, GenTensorFormula.rawSize]
      omega

/-- Predicate identifying left-associated contraction spines `(((.leaf T₀ * .leaf T₁) * ...) * .leaf T_k)`. -/
def IsLeftSpine {R : Type} {v : Nat} : GenTensorFormula R v → Bool
  | .leaf _ => true
  | .contract _ _ G (.leaf _) => IsLeftSpine G
  | .contract _ _ _ (.contract _ _ _ _) => false

/-- Append all leaves of `H` in left-to-right order onto a left-spine accumulator `acc` via
standard contraction `stdContract`. -/
def leftAssocCat {R : Type} {v : Nat} (acc : GenTensorFormula R v) :
    GenTensorFormula R v → GenTensorFormula R v
  | .leaf T => acc.stdContract (.leaf T)
  | .contract _ _ H₁ H₂ => leftAssocCat (leftAssocCat acc H₁) H₂

/-- Normalize a vector-free `{*}`-formula into an equivalent left-spine vector-free `{*}`-formula
preserving exact `dims`, `rawSize`, `numContractions`, and `maxOrder`. -/
def leftAssocVF {R : Type} {v : Nat} : GenTensorFormula R v → GenTensorFormula R v
  | .leaf T => .leaf T
  | .contract _ _ G H => leftAssocCat (leftAssocVF G) H

private theorem dropLast_getD_zero :
    ∀ (xs : List Nat), 2 ≤ xs.length → xs.dropLast.getD 0 0 = xs.getD 0 0
  | [], h => by simp at h
  | [_], h => by simp at h
  | _ :: _ :: _, _ => rfl

private theorem tail_last_getD :
    ∀ (xs : List Nat), 2 ≤ xs.length →
      xs.tail.getD (xs.tail.length - 1) 0 = xs.getD (xs.length - 1) 0
  | [], h => by simp at h
  | [_], h => by simp at h
  | a :: b :: rest, _ => by
      change (b :: rest).getD rest.length 0 = (a :: b :: rest).getD (rest.length + 1) 0
      simp [List.getD]

private theorem append_last_getD (xs ys : List Nat) (_hys : 1 ≤ ys.length) :
    (xs ++ ys).getD ((xs ++ ys).length - 1) 0 = ys.getD (ys.length - 1) 0 := by
  have h1 : (xs ++ ys).length - 1 = xs.length + (ys.length - 1) := by
    rw [List.length_append]; omega
  simp only [List.getD, h1, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]

private theorem tail_dropLast_comm :
    ∀ (xs : List Nat), 2 ≤ xs.length → xs.tail.dropLast = xs.dropLast.tail
  | [], h => by simp at h
  | [_], h => by simp at h
  | _ :: _ :: _, _ => rfl

private theorem stdContract_dims_of_ge_one {R : Type} {v : Nat}
    (A B : GenTensorFormula R v) (hA : 1 ≤ A.dim) :
    (A.stdContract B).dims = A.dims.dropLast ++ B.dims.tail := by
  simp only [GenTensorFormula.stdContract, GenTensorFormula.dims, eraseIdx_zero_eq_tail]
  rw [GenTensorFormula.dim, eraseIdx_last_eq_dropLast A.dims hA]

private theorem leftAssocCat_spec {R : Type} [CommSemiring R] {v : Nat}
    (acc : GenTensorFormula R v) :
    ∀ (H : GenTensorFormula R v),
      acc.IsVectorFree = true → IsLeftSpine acc = true → H.IsVectorFree = true →
      acc.dims.getD (acc.dim - 1) 0 = H.dims.getD 0 0 →
      let F' := leftAssocCat acc H
      F'.IsVectorFree = true ∧
      IsLeftSpine F' = true ∧
      F'.dims = acc.dims.dropLast ++ H.dims.tail ∧
      F'.rawSize = acc.rawSize + H.rawSize + 1 ∧
      F'.numContractions = acc.numContractions + H.numContractions + 1 ∧
      F'.maxOrder = max acc.maxOrder H.maxOrder ∧
      (∀ {S : Type} [CommSemiring S] (φ : R →+* S) (x : Fin v → S),
        F'.eval φ x = contractStd (acc.eval φ x) (H.eval φ x))
  | .leaf T, hacc_vf, hacc_sp, hH_vf, hmatch => by
      dsimp only [leftAssocCat]
      have hacc_p := GenTensorFormula.vectorFree_props hacc_vf
      have hdims := stdContract_dims_of_ge_one acc (.leaf T) (by omega)
      have hvf : (acc.stdContract (.leaf T)).IsVectorFree = true := by
        unfold GenTensorFormula.stdContract GenTensorFormula.IsVectorFree
        rw [hacc_vf, hH_vf, hmatch]
        simp
      have hsp : IsLeftSpine (acc.stdContract (.leaf T)) = true := by
        simpa [GenTensorFormula.stdContract, IsLeftSpine] using hacc_sp
      refine ⟨hvf, hsp, hdims, rfl, rfl, rfl, fun φ x => ?_⟩
      simp only [GenTensorFormula.stdContract, GenTensorFormula.eval, contractStd,
        GenTensorFormula.eval_dim]
  | .contract i j H₁ H₂, hacc_vf, hacc_sp, hH_vf, hmatch => by
      dsimp only [leftAssocCat]
      have hH_orig := hH_vf
      simp only [GenTensorFormula.IsVectorFree, Bool.and_eq_true, decide_eq_true_eq] at hH_vf
      obtain ⟨⟨⟨⟨h1_vf, h2_vf⟩, hi⟩, hj⟩, hm12⟩ := hH_vf
      have hacc_p := GenTensorFormula.vectorFree_props hacc_vf
      have h1_p := GenTensorFormula.vectorFree_props h1_vf
      have h2_p := GenTensorFormula.vectorFree_props h2_vf
      have hH_dims : (GenTensorFormula.contract i j H₁ H₂).dims =
          H₁.dims.dropLast ++ H₂.dims.tail := by
        rw [hi, hj]; exact stdContract_dims_of_ge_one H₁ H₂ (by omega)
      have h1_dl_pos : 1 ≤ H₁.dims.dropLast.length := by
        rw [List.length_dropLast]; unfold GenTensorFormula.dim at h1_p; omega
      have h1_tl_pos : 1 ≤ H₁.dims.tail.length := by
        rw [List.length_tail]; unfold GenTensorFormula.dim at h1_p; omega
      have hH_first : (GenTensorFormula.contract i j H₁ H₂).dims.getD 0 0 =
          H₁.dims.getD 0 0 := by
        rw [hH_dims, list_getD_eq_getElem _ _ (by rw [List.length_append]; omega),
          List.getElem_append_left (by omega), ← list_getD_eq_getElem _ _ (by omega)]
        exact dropLast_getD_zero H₁.dims h1_p.2.2.1
      have hmatch1 : acc.dims.getD (acc.dim - 1) 0 = H₁.dims.getD 0 0 := by
        rwa [hH_first] at hmatch
      obtain ⟨h1w, h1sp, h1d, h1r, h1c, h1m, h1ev⟩ :=
        leftAssocCat_spec acc H₁ hacc_vf hacc_sp h1_vf hmatch1
      let acc₁ := leftAssocCat acc H₁
      have hmatch2 : acc₁.dims.getD (acc₁.dim - 1) 0 = H₂.dims.getD 0 0 := by
        change (leftAssocCat acc H₁).dims.getD ((leftAssocCat acc H₁).dims.length - 1) 0 = _
        rw [h1d, append_last_getD _ _ h1_tl_pos, tail_last_getD H₁.dims h1_p.2.2.1]
        simpa [GenTensorFormula.dim, hi, hj] using hm12
      obtain ⟨h2w, h2sp, h2d, h2r, h2c, h2m, h2ev⟩ :=
        leftAssocCat_spec acc₁ H₂ h1w h1sp h2_vf hmatch2
      have hdims_eq : (leftAssocCat acc₁ H₂).dims =
          acc.dims.dropLast ++ (GenTensorFormula.contract i j H₁ H₂).dims.tail := by
        rw [h2d, h1d, List.dropLast_append_of_ne_nil (List.ne_nil_of_length_pos h1_tl_pos),
          hH_dims, List.tail_append_of_ne_nil (List.ne_nil_of_length_pos h1_dl_pos),
          tail_dropLast_comm H₁.dims h1_p.2.2.1, List.append_assoc]
      have hraw_eq : (leftAssocCat acc₁ H₂).rawSize =
          acc.rawSize + (GenTensorFormula.contract i j H₁ H₂).rawSize + 1 := by
        rw [h2r, h1r]; simp only [GenTensorFormula.rawSize]; omega
      have hcnt_eq : (leftAssocCat acc₁ H₂).numContractions =
          acc.numContractions + (GenTensorFormula.contract i j H₁ H₂).numContractions + 1 := by
        rw [h2c, h1c]; simp only [GenTensorFormula.numContractions]; omega
      have hmo_eq : (leftAssocCat acc₁ H₂).maxOrder =
          max acc.maxOrder (GenTensorFormula.contract i j H₁ H₂).maxOrder := by
        rw [h2m, h1m, GenTensorFormula.maxOrder, max_assoc]
      refine ⟨h2w, h2sp, hdims_eq, hraw_eq, hcnt_eq, hmo_eq, fun φ x => ?_⟩
      rw [h2ev φ x, h1ev φ x]
      have h_assoc := cdm13_prop_2 (acc.eval φ x) (H₁.eval φ x) (H₂.eval φ x)
        (by rw [GenTensorFormula.eval_dim]; omega)
        (by rw [GenTensorFormula.eval_dim]; exact h1_p.2.2.1)
        (by simpa [GenTensorFormula.eval_dims, GenTensorFormula.eval_dim] using hmatch1)
      rw [h_assoc]
      simp only [GenTensorFormula.eval, hi, hj, contractStd, GenTensorFormula.eval_dim]

/-- Complete specification of `leftAssocVF`: converts any vector-free `{*}`-formula `F` into an
equivalent left-spine vector-free `{*}`-formula with identical shape, raw size, contraction count,
and `maxOrder`. -/
theorem leftAssocVF_spec {R : Type} [CommSemiring R] {v : Nat} :
    ∀ (F : GenTensorFormula R v), F.IsVectorFree = true →
      let F' := leftAssocVF F
      F'.IsVectorFree = true ∧
      IsLeftSpine F' = true ∧
      F'.dims = F.dims ∧
      F'.rawSize = F.rawSize ∧
      F'.numContractions = F.numContractions ∧
      F'.maxOrder = F.maxOrder ∧
      (∀ {S : Type} [CommSemiring S] (φ : R →+* S) (x : Fin v → S),
        F'.eval φ x = F.eval φ x)
  | .leaf T, hvf => ⟨hvf, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  | .contract i j G H, hvf => by
      dsimp only [leftAssocVF]
      simp only [GenTensorFormula.IsVectorFree, Bool.and_eq_true, decide_eq_true_eq] at hvf
      obtain ⟨⟨⟨⟨hG_vf, hH_vf⟩, hi⟩, hj⟩, hmatch⟩ := hvf
      obtain ⟨hGw, hGsp, hGd, hGr, hGc, hGm, hGev⟩ := leftAssocVF_spec G hG_vf
      have hGp := GenTensorFormula.vectorFree_props hG_vf
      have hmatch' : (leftAssocVF G).dims.getD ((leftAssocVF G).dim - 1) 0 =
          H.dims.getD 0 0 := by
        unfold GenTensorFormula.dim; rw [hGd]
        simpa [GenTensorFormula.dim, hi, hj] using hmatch
      obtain ⟨hFw, hFsp, hFd, hFr, hFc, hFm, hFev⟩ :=
        leftAssocCat_spec (leftAssocVF G) H hGw hGsp hH_vf hmatch'
      have hdims_orig : (GenTensorFormula.contract i j G H).dims =
          G.dims.dropLast ++ H.dims.tail := by
        rw [hi, hj]; exact stdContract_dims_of_ge_one G H (by omega)
      refine ⟨hFw, hFsp, by rw [hFd, hGd, hdims_orig],
        by rw [hFr, hGr]; rfl, by rw [hFc, hGc]; rfl, by rw [hFm, hGm]; rfl, fun φ x => ?_⟩
      rw [hFev φ x, hGev φ x]
      simp only [GenTensorFormula.eval, hi, hj, contractStd, GenTensorFormula.eval_dim]

/-- Boolean check whether an `ArithGate` is an input leaf (`.const` or `.var`). -/
def isLeafGate {R : Type} {v : Nat} : ArithGate R v → Bool
  | .const _ | .var _ => true
  | .add _ _ | .mul _ _ => false

/-- Right-leaf-skew gate-list invariant: valid wiring, and every `.mul a b` gate at `k` has
`a < k`, `b < k`, `a ≠ b`, with `b` a leaf gate referenced by no gate other than `k`. -/
def IsRightLeafSkew {R : Type} {v : Nat} (gs : List (ArithGate R v)) : Prop :=
  ArithDAG.gatesValidFrom 0 gs = true ∧
  ∀ (k : Nat) (hk : k < gs.length) (a b : Nat),
    gs[k]'hk = .mul a b →
      a < k ∧
      ∃ (hb : b < k),
        a ≠ b ∧
        isLeafGate (gs[b]'(Nat.lt_trans hb hk)) = true ∧
        ∀ (m : Nat) (hm : m < gs.length), m ≠ k → gateUsesWire b (gs[m]'hm) = false

private theorem dagIsWeaklySkew_of_rightLeafSkew {R : Type} {v : Nat} (C : ArithDAG R v)
    (hskew : IsRightLeafSkew C.gates) (hout : C.output < C.gates.length)
    (hout_ne : ∀ (k : Nat) (hk : k < C.gates.length) (a b : Nat),
      C.gates[k]'hk = .mul a b → C.output ≠ b) :
    dagIsWeaklySkew C = true := by
  obtain ⟨hval, hmul_inv⟩ := hskew
  unfold dagIsWeaklySkew
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨hval, hout⟩, fun k hk => ?_⟩
  rw [List.getElem?_eq_getElem hk]
  cases hg : C.gates[k]'hk with
  | const _ | var _ | add _ _ => trivial
  | mul a b =>
      obtain ⟨hak, ⟨hbk, hab, hleaf, hpriv⟩⟩ := hmul_inv k hk a b hg
      have hb_lt : b < C.gates.length := Nat.lt_trans hbk hk
      have hreach_b : reachGates C b = {b} := by
        rw [reachGates_eq_of_lt C hval hb_lt]
        cases hgb : C.gates[b]'hb_lt <;> simp [hgb, isLeafGate] at hleaf ⊢
      rw [Bool.or_eq_true]; right
      unfold isPrivateChild
      simp only [hreach_b, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
        Finset.mem_singleton]
      refine ⟨⟨⟨⟨hbk, hak⟩, hab⟩, hout_ne k hk a b hg⟩, fun m hm => ?_⟩
      by_cases hc : (decide (m = b) || m == k) = true
      · simp [hc]
      · simp only [Bool.not_eq_true] at hc
        rw [hc]
        simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_eq_getElem hm]
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at hc
        have hnu := hpriv m hm hc.2
        have heq_use : gateUsesAnyIn ({b} : Finset Nat) (C.gates[m]'hm) =
            gateUsesWire b (C.gates[m]'hm) := by
          cases C.gates[m]'hm <;> simp [gateUsesAnyIn, gateUsesWire, eq_comm]
        simp [heq_use, hnu]

/-- Emit a `3 * m - 1`-gate right-leaf-skew dot product `∑_{r < m} gs[curWire r] * atomAt r`
(`m ≥ 1`), placing each fresh atomic leaf immediately before its unique `.mul` gate. -/
def emitSkewDot {R : Type} {v : Nat} (base : Nat) (curWire : Nat → Nat)
    (atomAt : Nat → TensorAtom R v) : Nat → List (ArithGate R v) × Nat
  | 0 => ([], base)
  | 1 => ([atomToGate (atomAt 0), .mul (curWire 0) base], base + 1)
  | m + 2 =>
      let (prev, acc) := emitSkewDot base curWire atomAt (m + 1)
      let p := base + prev.length
      (prev ++ [atomToGate (atomAt (m + 1)), .mul (curWire (m + 1)) p, .add acc (p + 1)], p + 2)

private theorem isLeafGate_atomToGate {R : Type} {v : Nat} (a : TensorAtom R v) :
    isLeafGate (atomToGate a) = true := by
  cases a <;> rfl

private theorem gateUsesWire_atomToGate {R : Type} {v : Nat} (w : Nat) (a : TensorAtom R v) :
    gateUsesWire w (atomToGate a) = false := by
  cases a <;> rfl

private theorem gateUsesWire_lt_of_valid {R : Type} {v : Nat} {g : ArithGate R v} {bnd w : Nat}
    (hv : g.valid bnd = true) (hw : bnd ≤ w) : gateUsesWire w g = false := by
  cases g with
  | const _ | var _ => rfl
  | add p q | mul p q =>
      simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
      simp only [gateUsesWire, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega

private theorem emitSkewDot_spec {R : Type} [CommSemiring R] {v : Nat}
    (base : Nat) (curWire : Nat → Nat) (atomAt : Nat → TensorAtom R v)
    (hcur : ∀ r, curWire r < base) :
    ∀ m ≥ 1,
      let (ngs, out) := emitSkewDot base curWire atomAt m
      ngs.length = 3 * m - 1 ∧
      out = base + (3 * m - 2) ∧
      ArithDAG.gatesValidFrom base ngs = true ∧
      (∀ hlt : 3 * m - 2 < ngs.length, isLeafGate (ngs[3 * m - 2]'hlt) = false) ∧
      (∀ (t : Nat) (ht : t < ngs.length) (a b : Nat),
        ngs[t]'ht = .mul a b →
          ∃ r < m,
            a = curWire r ∧
            ∃ (ht1 : 1 ≤ t),
              b = base + (t - 1) ∧
              isLeafGate (ngs[t - 1]'(by omega)) = true ∧
              ∀ (s : Nat) (hs : s < ngs.length), s ≠ t →
                gateUsesWire (base + (t - 1)) (ngs[s]'hs) = false) ∧
      (∀ (s : Nat) (hs : s < ngs.length) (w : Nat),
        w < base → gateUsesWire w (ngs[s]'hs) = true → ∃ r < m, w = curWire r) ∧
      (∀ {S : Type} [CommSemiring S] (φ : R →+* S) (x : Fin v → S) (pref : List (ArithGate R v)),
        pref.length = base → ArithDAG.gatesValidFrom 0 pref = true →
        (ArithDAG.evalWires φ x (pref ++ ngs)).getD out 0 =
          ∑ r ∈ Finset.range m,
            (ArithDAG.evalWires φ x pref).getD (curWire r) 0 * (atomAt r).eval φ x)
  | 0, hm => absurd hm (by omega)
  | 1, _ => by
      dsimp only [emitSkewDot]
      have hval : ArithDAG.gatesValidFrom base
          [atomToGate (atomAt 0), .mul (curWire 0) base] = true := by
        rw [gatesValidFrom_iff_all]; intro t ht
        have ht2 : t = 0 ∨ t = 1 := by simp at ht; omega
        rcases ht2 with rfl | rfl
        · cases atomAt 0 <;> rfl
        · simp only [List.getElem_cons_succ, List.getElem_cons_zero, ArithGate.valid,
            Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨Nat.lt_of_lt_of_le (hcur 0) (Nat.le_add_right _ _), by omega⟩
      refine ⟨rfl, rfl, hval, fun _ => rfl, ?_, ?_, ?_⟩
      · intro t ht a b hmul
        have ht2 : t = 0 ∨ t = 1 := by simp at ht; omega
        rcases ht2 with rfl | rfl
        · simp only [List.getElem_cons_zero] at hmul
          cases h0 : atomAt 0 <;> simp [h0, atomToGate] at hmul
        · simp only [List.getElem_cons_succ, List.getElem_cons_zero, ArithGate.mul.injEq] at hmul
          refine ⟨0, Nat.zero_lt_one, hmul.1.symm, le_refl 1, by simp [hmul.2],
            isLeafGate_atomToGate _, fun s hs hne => ?_⟩
          have hs0 : s = 0 := by simp at hs; omega
          subst hs0; exact gateUsesWire_atomToGate _ _
      · intro s hs w hw huse
        have hs2 : s = 0 ∨ s = 1 := by simp at hs; omega
        rcases hs2 with rfl | rfl
        · simp [gateUsesWire_atomToGate] at huse
        · simp only [List.getElem_cons_succ, List.getElem_cons_zero, gateUsesWire,
            Bool.or_eq_true, decide_eq_true_eq] at huse
          rcases huse with rfl | rfl
          · exact ⟨0, Nat.zero_lt_one, rfl⟩
          · omega
      · intro S _ φ x pref hplen hpval
        simp only [Finset.sum_range_one]
        let tot := pref ++ [atomToGate (atomAt 0), ArithGate.mul (curWire 0) base]
        have htot_len : tot.length = base + 2 := by simp [tot, hplen]
        have htot_val : ArithDAG.gatesValidFrom 0 tot = true := by
          rw [gatesValidFrom_iff_all]; intro k hk; rw [Nat.zero_add]
          by_cases hkb : k < base
          · rw [List.getElem_append_left (by omega)]
            simpa using (gatesValidFrom_iff_all pref 0).mp hpval k (by omega)
          · rw [List.getElem_append_right (by omega)]; simp only [hplen]
            have h1 := (gatesValidFrom_iff_all _ base).mp hval (k - base) (by simp; omega)
            rwa [show base + (k - base) = k by omega] at h1
        have hi0 : base < tot.length := by omega
        have hi1 : base + 1 < tot.length := by omega
        have hg0 : tot[base]'hi0 = atomToGate (atomAt 0) := by
          simp only [tot]; rw [List.getElem_append_right (by omega)]; simp [hplen]
        have hg1 : tot[base + 1]'hi1 = .mul (curWire 0) base := by
          simp only [tot]; rw [List.getElem_append_right (by omega)]; simp [hplen]
        change (ArithDAG.evalWires φ x tot).getD (base + 1) 0 = _
        rw [evalWires_getD_eq_step φ x tot htot_val hi1, hg1, ArithGate.evalStep,
          evalWires_getD_eq_step φ x tot htot_val hi0, hg0]
        have hcur_eq : (ArithDAG.evalWires φ x tot).getD (curWire 0) 0 =
            (ArithDAG.evalWires φ x pref).getD (curWire 0) 0 :=
          evalWires_getD_append_left φ x pref _ (by rw [hplen]; exact hcur 0)
        rw [hcur_eq]
        cases atomAt 0 <;> rfl
  | m + 2, _ => by
      dsimp only [emitSkewDot]
      obtain ⟨ih_len, ih_out, ih_val, ih_nleaf, ih_mul, ih_ext, ih_ev⟩ :=
        emitSkewDot_spec base curWire atomAt hcur (m + 1) (Nat.succ_pos m)
      set prev := (emitSkewDot base curWire atomAt (m + 1)).1
      set acc := (emitSkewDot base curWire atomAt (m + 1)).2
      let p := base + prev.length
      let tail3 : List (ArithGate R v) :=
        [atomToGate (atomAt (m + 1)), .mul (curWire (m + 1)) p, .add acc (p + 1)]
      let ngs := prev ++ tail3
      have hlen : ngs.length = 3 * (m + 2) - 1 := by simp [ngs, tail3, ih_len]; omega
      have hout : p + 2 = base + (3 * (m + 2) - 2) := by dsimp only [p]; omega
      have hacc_lt_p : acc < p := by dsimp only [p]; omega
      have hval_ngs : ArithDAG.gatesValidFrom base ngs = true := by
        rw [gatesValidFrom_iff_all]; intro t ht
        by_cases htp : t < prev.length
        · dsimp only [ngs]; rw [List.getElem_append_left htp]
          exact (gatesValidFrom_iff_all prev base).mp ih_val t htp
        · dsimp only [ngs]; rw [List.getElem_append_right (by omega)]
          have ht3 : t - prev.length = 0 ∨ t - prev.length = 1 ∨ t - prev.length = 2 := by
            simp only [ngs, tail3, List.length_append, List.length_cons, List.length_nil] at ht
            omega
          rcases ht3 with h0 | h1 | h2
          · simp only [h0, tail3, List.getElem_cons_zero]; cases atomAt (m + 1) <;> rfl
          · simp only [h1, tail3, List.getElem_cons_succ, List.getElem_cons_zero, ArithGate.valid,
              Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨Nat.lt_of_lt_of_le (hcur (m + 1)) (Nat.le_add_right _ _), by dsimp only [p]; omega⟩
          · simp only [h2, tail3, List.getElem_cons_succ, List.getElem_cons_zero, ArithGate.valid,
              Bool.and_eq_true, decide_eq_true_eq]
            dsimp only [p] at hacc_lt_p ⊢; omega
      have hnleaf : ∀ hlt : 3 * (m + 2) - 2 < ngs.length,
          isLeafGate (ngs[3 * (m + 2) - 2]'hlt) = false := fun hlt => by
        have hidx : 3 * (m + 2) - 2 = prev.length + 2 := by omega
        have hget : ngs[3 * (m + 2) - 2]'hlt = .add acc (p + 1) := by
          dsimp only [ngs]
          rw [List.getElem_append_right (by omega)]
          have hsub : 3 * (m + 2) - 2 - prev.length = 2 := by omega
          simp [hsub, tail3]
        rw [hget]; rfl
      refine ⟨hlen, hout, hval_ngs, hnleaf, ?_, ?_, ?_⟩
      · intro t ht a b hmul
        by_cases htp : t < prev.length
        · have hmul' : prev[t]'htp = .mul a b := by
            rwa [List.getElem_append_left htp] at hmul
          obtain ⟨r, hr, ha, ht1, hb, hlf, hnu⟩ := ih_mul t htp a b hmul'
          have hlf_ngs : isLeafGate (ngs[t - 1]'(by omega)) = true := by
            dsimp only [ngs]; rw [List.getElem_append_left (by omega)]; exact hlf
          refine ⟨r, Nat.lt_succ_of_lt hr, ha, ht1, hb, hlf_ngs, fun s hs hne => ?_⟩
          by_cases hsp : s < prev.length
          · rw [List.getElem_append_left hsp]; exact hnu s hsp hne
          · rw [List.getElem_append_right (by omega)]
            have hs3 : s - prev.length = 0 ∨ s - prev.length = 1 ∨ s - prev.length = 2 := by
              simp only [List.length_append, List.length_cons, List.length_nil] at hs
              omega
            rcases hs3 with h0 | h1 | h2
            · simp only [h0, List.getElem_cons_zero]; exact gateUsesWire_atomToGate _ _
            · simp only [h1, List.getElem_cons_succ, List.getElem_cons_zero, gateUsesWire,
                Bool.or_eq_false_iff, decide_eq_false_iff_not]
              have hlt_cur := hcur (m + 1)
              omega
            · simp only [h2, List.getElem_cons_succ, List.getElem_cons_zero, gateUsesWire,
                Bool.or_eq_false_iff, decide_eq_false_iff_not]
              have hne_acc : base + (t - 1) ≠ acc := by
                intro heq
                have ht_idx : t - 1 = 3 * (m + 1) - 2 := by omega
                have hq1 : (prev[t - 1]?).map isLeafGate = some true := by
                  rw [List.getElem?_eq_getElem (by omega)]; simp [hlf]
                have hq2 : (prev[3 * (m + 1) - 2]?).map isLeafGate = some false := by
                  rw [List.getElem?_eq_getElem (by omega)]; simp [ih_nleaf (by omega)]
                rw [ht_idx, hq2] at hq1; cases hq1
              exact ⟨hne_acc, by omega⟩
        · rw [List.getElem_append_right (by omega)] at hmul
          have ht3 : t - prev.length = 0 ∨ t - prev.length = 1 ∨ t - prev.length = 2 := by
            simp only [List.length_append, List.length_cons, List.length_nil] at ht
            omega
          rcases ht3 with h0 | h1 | h2
          · exfalso
            simp only [h0, List.getElem_cons_zero] at hmul
            cases ha0 : atomAt (m + 1) <;> simp [ha0, atomToGate] at hmul
          · have hteq : t = prev.length + 1 := by omega
            simp only [h1, List.getElem_cons_succ, List.getElem_cons_zero,
              ArithGate.mul.injEq] at hmul
            have hlf_p : isLeafGate (ngs[t - 1]'(by omega)) = true := by
              dsimp only [ngs]; rw [List.getElem_append_right (by omega)]
              have hsub : t - 1 - prev.length = 0 := by omega
              simp only [hsub, tail3, List.getElem_cons_zero]; exact isLeafGate_atomToGate _
            refine ⟨m + 1, Nat.lt_succ_self _, hmul.1.symm, by omega, by omega,
              hlf_p, fun s hs hne => ?_⟩
            have hbp : base + (t - 1) = base + prev.length := by omega
            rw [hbp]
            by_cases hsp : s < prev.length
            · rw [List.getElem_append_left hsp]
              have hgv := (gatesValidFrom_iff_all prev base).mp ih_val s hsp
              exact gateUsesWire_lt_of_valid hgv (by omega)
            · rw [List.getElem_append_right (by omega)]
              have hs2 : s - prev.length = 0 ∨ s - prev.length = 2 := by
                simp only [List.length_append, List.length_cons, List.length_nil] at hs
                omega
              rcases hs2 with hs0 | hs2
              · simp only [hs0, List.getElem_cons_zero]; exact gateUsesWire_atomToGate _ _
              · simp only [hs2, List.getElem_cons_succ, List.getElem_cons_zero, gateUsesWire,
                  Bool.or_eq_false_iff, decide_eq_false_iff_not]
                omega
          · simp only [h2, List.getElem_cons_succ, List.getElem_cons_zero] at hmul
            cases hmul
      · intro s hs w hw huse
        by_cases hsp : s < prev.length
        · rw [List.getElem_append_left hsp] at huse
          obtain ⟨r, hr, hwr⟩ := ih_ext s hsp w hw huse
          exact ⟨r, Nat.lt_succ_of_lt hr, hwr⟩
        · rw [List.getElem_append_right (by omega)] at huse
          have hs3 : s - prev.length = 0 ∨ s - prev.length = 1 ∨ s - prev.length = 2 := by
            simp only [List.length_append, List.length_cons, List.length_nil] at hs
            omega
          rcases hs3 with h0 | h1 | h2
          · simp [h0, gateUsesWire_atomToGate] at huse
          · simp only [h1, List.getElem_cons_succ, List.getElem_cons_zero, gateUsesWire,
              Bool.or_eq_true, decide_eq_true_eq] at huse
            rcases huse with rfl | rfl
            · exact ⟨m + 1, Nat.lt_succ_self _, rfl⟩
            · omega
          · simp only [h2, List.getElem_cons_succ, List.getElem_cons_zero, gateUsesWire,
              Bool.or_eq_true, decide_eq_true_eq] at huse
            rcases huse with rfl | rfl <;> omega
      · intro S _ φ x pref hplen hpval
        let tot := pref ++ ngs
        have htot_len : tot.length = base + ngs.length := by simp [tot, hplen]
        have htot_assoc : tot = (pref ++ prev) ++ tail3 := by simp [tot, ngs, List.append_assoc]
        have htot_val : ArithDAG.gatesValidFrom 0 tot = true := by
          rw [gatesValidFrom_iff_all]; intro k hk; rw [Nat.zero_add]
          by_cases hkb : k < base
          · rw [List.getElem_append_left (by omega)]
            simpa using (gatesValidFrom_iff_all pref 0).mp hpval k (by omega)
          · rw [List.getElem_append_right (by omega)]; simp only [hplen]
            have h1 := (gatesValidFrom_iff_all ngs base).mp hval_ngs (k - base) (by omega)
            rwa [show base + (k - base) = k by omega] at h1
        have hp0 : p < tot.length := by dsimp only [p]; omega
        have hp1 : p + 1 < tot.length := by dsimp only [p]; omega
        have hp2 : p + 2 < tot.length := by dsimp only [p]; omega
        have hlen_pp : (pref ++ prev).length = p := by simp [hplen, p]
        have hg0 : tot[p]'hp0 = atomToGate (atomAt (m + 1)) := by
          simp only [htot_assoc]; rw [List.getElem_append_right (by rw [hlen_pp])]; simp [hlen_pp, tail3]
        have hg1 : tot[p + 1]'hp1 = .mul (curWire (m + 1)) p := by
          simp only [htot_assoc]; rw [List.getElem_append_right (by rw [hlen_pp]; omega)]
          have hsub : p + 1 - (pref ++ prev).length = 1 := by omega
          simp only [hsub, tail3, List.getElem_cons_succ, List.getElem_cons_zero]
        have hg2 : tot[p + 2]'hp2 = .add acc (p + 1) := by
          simp only [htot_assoc]; rw [List.getElem_append_right (by rw [hlen_pp]; omega)]
          have hsub : p + 2 - (pref ++ prev).length = 2 := by omega
          simp only [hsub, tail3, List.getElem_cons_succ, List.getElem_cons_zero]
        change (ArithDAG.evalWires φ x tot).getD (p + 2) 0 = _
        rw [evalWires_getD_eq_step φ x tot htot_val hp2, hg2, ArithGate.evalStep,
          evalWires_getD_eq_step φ x tot htot_val hp1, hg1, ArithGate.evalStep,
          evalWires_getD_eq_step φ x tot htot_val hp0, hg0]
        have hacc_eq : (ArithDAG.evalWires φ x tot).getD acc 0 =
            (ArithDAG.evalWires φ x (pref ++ prev)).getD acc 0 := by
          rw [htot_assoc]
          exact evalWires_getD_append_left φ x (pref ++ prev) tail3 (by omega)
        have hcur_eq : (ArithDAG.evalWires φ x tot).getD (curWire (m + 1)) 0 =
            (ArithDAG.evalWires φ x pref).getD (curWire (m + 1)) 0 :=
          evalWires_getD_append_left φ x pref ngs (by rw [hplen]; exact hcur (m + 1))
        have hleaf_ev : (atomToGate (atomAt (m + 1))).evalStep φ x (ArithDAG.evalWires φ x tot) =
            (atomAt (m + 1)).eval φ x := by
          cases atomAt (m + 1) <;> rfl
        rw [hacc_eq, ih_ev φ x pref hplen hpval, hcur_eq, hleaf_ev, Finset.sum_range_succ _ (m + 1)]

private theorem appendSkewDot_spec {R : Type} [CommSemiring R] {v : Nat}
    (pref : List (ArithGate R v)) (wG : Nat → Nat) (atomAt : Nat → TensorAtom R v) (m : Nat)
    (hm : 1 ≤ m) (hskew : IsRightLeafSkew pref)
    (hwG_lt : ∀ r < m, wG r < pref.length)
    (hwG_ne : ∀ (k : Nat) (hk : k < pref.length) (a b : Nat),
      pref[k]'hk = .mul a b → ∀ r < m, wG r ≠ b) :
    let curWire : Nat → Nat := fun r => if r < m then wG r else 0
    let (ngs, out) := emitSkewDot pref.length curWire atomAt m
    let tot := pref ++ ngs
    tot.length = pref.length + (3 * m - 1) ∧
    IsRightLeafSkew tot ∧
    out < tot.length ∧
    (∀ (k : Nat) (hk : k < tot.length) (a b : Nat), tot[k]'hk = .mul a b → out ≠ b) ∧
    (∀ u < pref.length,
      (∀ (k : Nat) (hk : k < pref.length) (a b : Nat), pref[k]'hk = .mul a b → u ≠ b) →
      ∀ (k : Nat) (hk : k < tot.length) (a b : Nat), tot[k]'hk = .mul a b → u ≠ b) ∧
    (∀ {S : Type} [CommSemiring S] (φ : R →+* S) (x : Fin v → S),
      (∀ u < pref.length, (ArithDAG.evalWires φ x tot).getD u 0 =
        (ArithDAG.evalWires φ x pref).getD u 0) ∧
      (ArithDAG.evalWires φ x tot).getD out 0 =
        ∑ r ∈ Finset.range m,
          (ArithDAG.evalWires φ x pref).getD (wG r) 0 * (atomAt r).eval φ x) := by
  intro curWire
  have hpos_pref : 0 < pref.length := Nat.lt_of_le_of_lt (Nat.zero_le _) (hwG_lt 0 (by omega))
  have hcur : ∀ r, curWire r < pref.length := fun r => by
    dsimp only [curWire]; by_cases hr : r < m
    · simp only [hr, ↓reduceIte]; exact hwG_lt r hr
    · simp only [hr, ↓reduceIte]; exact hpos_pref
  obtain ⟨hlen, hout, hval_ngs, hnleaf, hmul_ngs, hext_ngs, hev_ngs⟩ :=
    emitSkewDot_spec pref.length curWire atomAt hcur m hm
  set ngs := (emitSkewDot pref.length curWire atomAt m).1
  set out := (emitSkewDot pref.length curWire atomAt m).2
  let tot := pref ++ ngs
  have htot_len : tot.length = pref.length + (3 * m - 1) := by simp [tot, hlen]
  have htot_val : ArithDAG.gatesValidFrom 0 tot = true := by
    rw [gatesValidFrom_iff_all]; intro k hk; rw [Nat.zero_add]
    by_cases hkb : k < pref.length
    · dsimp only [tot]; rw [List.getElem_append_left hkb]
      simpa using (gatesValidFrom_iff_all pref 0).mp hskew.1 k hkb
    · dsimp only [tot]; rw [List.getElem_append_right (by omega)]
      have h1 := (gatesValidFrom_iff_all ngs pref.length).mp hval_ngs (k - pref.length) (by omega)
      rwa [show pref.length + (k - pref.length) = k by omega] at h1
  have htot_skew : IsRightLeafSkew tot := by
    refine ⟨htot_val, fun k hk a b hmul => ?_⟩
    by_cases hkb : k < pref.length
    · have hmul_p : pref[k]'hkb = .mul a b := by
        dsimp only [tot] at hmul; rwa [List.getElem_append_left hkb] at hmul
      obtain ⟨hak, ⟨hbk, hab, hlf, hpriv⟩⟩ := hskew.2 k hkb a b hmul_p
      have hlf_t : isLeafGate (tot[b]'(Nat.lt_trans hbk hk)) = true := by
        dsimp only [tot]; rw [List.getElem_append_left (Nat.lt_trans hbk hkb)]; exact hlf
      refine ⟨hak, ⟨hbk, hab, hlf_t, fun s hs hne => ?_⟩⟩
      by_cases hsb : s < pref.length
      · dsimp only [tot]; rw [List.getElem_append_left hsb]; exact hpriv s hsb hne
      · dsimp only [tot]; rw [List.getElem_append_right (by omega)]
        by_contra huse_neg
        have hs_lt : s - pref.length < ngs.length := by omega
        have huse : gateUsesWire b (ngs[s - pref.length]'hs_lt) = true := by
          cases h : gateUsesWire b (ngs[s - pref.length]'hs_lt)
          · exact absurd h huse_neg
          · rfl
        obtain ⟨r, hr, hbr⟩ := hext_ngs (s - pref.length) hs_lt b
          (Nat.lt_trans hbk hkb) huse
        simp only [curWire, hr, ↓reduceIte] at hbr
        exact hwG_ne k hkb a b hmul_p r hr hbr.symm
    · have hk_lt : k - pref.length < ngs.length := by omega
      have hmul_n : ngs[k - pref.length]'hk_lt = .mul a b := by
        dsimp only [tot] at hmul; rwa [List.getElem_append_right (by omega)] at hmul
      obtain ⟨r, hr, ha, ht1, hb, hlf, hnu⟩ := hmul_ngs (k - pref.length) hk_lt a b hmul_n
      have ha_lt_base : a < pref.length := by rw [ha]; exact hcur r
      have hbk : b < k := by omega
      have hab : a ≠ b := by omega
      have hlf_t : isLeafGate (tot[b]'(Nat.lt_trans hbk hk)) = true := by
        dsimp only [tot]; rw [List.getElem_append_right (by omega)]
        have hsub : b - pref.length = k - pref.length - 1 := by omega
        simpa only [hsub] using hlf
      refine ⟨Nat.lt_of_lt_of_le ha_lt_base (by omega), ⟨hbk, hab, hlf_t, fun s hs hne => ?_⟩⟩
      by_cases hsb : s < pref.length
      · dsimp only [tot]; rw [List.getElem_append_left hsb]
        have hgv := (gatesValidFrom_iff_all pref 0).mp hskew.1 s hsb
        rw [Nat.zero_add] at hgv
        exact gateUsesWire_lt_of_valid hgv (by omega)
      · dsimp only [tot]; rw [List.getElem_append_right (by omega)]
        exact hb ▸ hnu (s - pref.length) (by omega) (by omega)
  have hout_lt : out < tot.length := by omega
  have hout_ne : ∀ (k : Nat) (hk : k < tot.length) (a b : Nat),
      tot[k]'hk = .mul a b → out ≠ b := by
    intro k hk a b hmul heq
    obtain ⟨_, ⟨hbk, _, hlf_b, _⟩⟩ := htot_skew.2 k hk a b hmul
    have hnl_out : isLeafGate (tot[out]'hout_lt) = false := by
      dsimp only [tot]; rw [List.getElem_append_right (by omega)]
      have hsub : out - pref.length = 3 * m - 2 := by omega
      simpa only [hsub] using hnleaf (by omega)
    have hlf_out : isLeafGate (tot[out]'hout_lt) = true := by simpa [heq] using hlf_b
    rw [hlf_out] at hnl_out; cases hnl_out
  have hold_ne : ∀ u < pref.length,
      (∀ (k : Nat) (hk : k < pref.length) (a b : Nat), pref[k]'hk = .mul a b → u ≠ b) →
      ∀ (k : Nat) (hk : k < tot.length) (a b : Nat), tot[k]'hk = .mul a b → u ≠ b := by
    intro u hu hu_ne k hk a b hmul
    by_cases hkb : k < pref.length
    · dsimp only [tot] at hmul; rw [List.getElem_append_left hkb] at hmul
      exact hu_ne k hkb a b hmul
    · dsimp only [tot] at hmul; rw [List.getElem_append_right (by omega)] at hmul
      obtain ⟨_, _, _, _, hb, _, _⟩ := hmul_ngs (k - pref.length) (by omega) a b hmul
      omega
  refine ⟨htot_len, htot_skew, hout_lt, hout_ne, hold_ne, fun φ x => ⟨?_, ?_⟩⟩
  · intro u hu; exact evalWires_getD_append_left φ x pref ngs hu
  · rw [hev_ngs φ x pref rfl hskew.1]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr_lt : r < m := Finset.mem_range.mp hr
    simp [curWire, hr_lt]

/-- Sequentially append `cCount` right-leaf-skew dot-product columns onto `gs`. -/
def emitSkewCols {R : Type} {v : Nat} (wG : Nat → Nat)
    (matAtom : Nat → Nat → TensorAtom R v) (mG : Nat) :
    Nat → List (ArithGate R v) → List (ArithGate R v) × (Nat → Nat)
  | 0, gs => (gs, fun _ => 0)
  | c + 1, gs =>
      let (gs₁, map₁) := emitSkewCols wG matAtom mG c gs
      let curWire : Nat → Nat := fun r => if r < mG then wG r else 0
      let (ngs, out) := emitSkewDot gs₁.length curWire (fun r => matAtom r c) mG
      (gs₁ ++ ngs, fun j => if j = c then out else map₁ j)

private theorem emitSkewCols_spec {R : Type} [CommSemiring R] {v : Nat}
    (wG : Nat → Nat) (matAtom : Nat → Nat → TensorAtom R v) (mG : Nat) (hmG : 1 ≤ mG)
    (gs : List (ArithGate R v)) (hskew : IsRightLeafSkew gs)
    (hwG_lt : ∀ r < mG, wG r < gs.length)
    (hwG_ne : ∀ (k : Nat) (hk : k < gs.length) (a b : Nat),
      gs[k]'hk = .mul a b → ∀ r < mG, wG r ≠ b) :
    ∀ cCount : Nat,
      let (gsOut, mapOut) := emitSkewCols wG matAtom mG cCount gs
      gsOut.length = gs.length + cCount * (3 * mG - 1) ∧
      IsRightLeafSkew gsOut ∧
      (∀ r < mG, wG r < gsOut.length) ∧
      (∀ (k : Nat) (hk : k < gsOut.length) (a b : Nat),
        gsOut[k]'hk = .mul a b → ∀ r < mG, wG r ≠ b) ∧
      (∀ j < cCount, mapOut j < gsOut.length) ∧
      (∀ (k : Nat) (hk : k < gsOut.length) (a b : Nat),
        gsOut[k]'hk = .mul a b → ∀ j < cCount, mapOut j ≠ b) ∧
      (∀ {S : Type} [CommSemiring S] (φ : R →+* S) (x : Fin v → S),
        (∀ u < gs.length, (ArithDAG.evalWires φ x gsOut).getD u 0 =
          (ArithDAG.evalWires φ x gs).getD u 0) ∧
        (∀ j < cCount, (ArithDAG.evalWires φ x gsOut).getD (mapOut j) 0 =
          ∑ r ∈ Finset.range mG,
            (ArithDAG.evalWires φ x gs).getD (wG r) 0 * (matAtom r j).eval φ x))
  | 0 => by
      dsimp only [emitSkewCols]
      exact ⟨by simp, hskew, hwG_lt, hwG_ne, fun _ h => absurd h (Nat.not_lt_zero _),
        fun _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _),
        fun _ _ => ⟨fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩
  | c + 1 => by
      dsimp only [emitSkewCols]
      obtain ⟨ih_len, ih_skew, ih_wlt, ih_wne, ih_mlt, ih_mne, ih_ev⟩ :=
        emitSkewCols_spec wG matAtom mG hmG gs hskew hwG_lt hwG_ne c
      set gs₁ := (emitSkewCols wG matAtom mG c gs).1
      set map₁ := (emitSkewCols wG matAtom mG c gs).2
      obtain ⟨ap_len, ap_skew, ap_olt, ap_one, ap_old, ap_ev⟩ :=
        appendSkewDot_spec gs₁ wG (fun r => matAtom r c) mG hmG ih_skew ih_wlt ih_wne
      let curWire : Nat → Nat := fun r => if r < mG then wG r else 0
      set ngs := (emitSkewDot gs₁.length curWire (fun r => matAtom r c) mG).1
      set out := (emitSkewDot gs₁.length curWire (fun r => matAtom r c) mG).2
      have hlen_c : (gs₁ ++ ngs).length = gs.length + (c + 1) * (3 * mG - 1) := by
        rw [ap_len, ih_len, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      have hwlt_c : ∀ r < mG, wG r < (gs₁ ++ ngs).length := fun r hr =>
        Nat.lt_of_lt_of_le (ih_wlt r hr) (by simp)
      have hwne_c : ∀ (k : Nat) (hk : k < (gs₁ ++ ngs).length) (a b : Nat),
          GetElem.getElem (gs₁ ++ ngs) k hk = .mul a b → ∀ r < mG, wG r ≠ b :=
        fun k hk a b hmul r hr =>
          ap_old (wG r) (ih_wlt r hr) (fun k' hk' a' b' hm' => ih_wne k' hk' a' b' hm' r hr)
            k hk a b hmul
      have hmlt_c : ∀ j < c + 1, (if j = c then out else map₁ j) < (gs₁ ++ ngs).length := by
        intro j hj; by_cases hjc : j = c
        · simp only [hjc, ↓reduceIte]; exact ap_olt
        · simp only [hjc, ↓reduceIte]
          exact Nat.lt_of_lt_of_le (ih_mlt j (by omega)) (by simp)
      have hmne_c : ∀ (k : Nat) (hk : k < (gs₁ ++ ngs).length) (a b : Nat),
          GetElem.getElem (gs₁ ++ ngs) k hk = .mul a b →
          ∀ j < c + 1, (if j = c then out else map₁ j) ≠ b := by
        intro k hk a b hmul j hj; by_cases hjc : j = c
        · simp only [hjc, ↓reduceIte]; exact ap_one k hk a b hmul
        · simp only [hjc, ↓reduceIte]
          have hj_lt : j < c := by omega
          exact ap_old (map₁ j) (ih_mlt j hj_lt)
            (fun k' hk' a' b' hm' => ih_mne k' hk' a' b' hm' j hj_lt) k hk a b hmul
      refine ⟨hlen_c, ap_skew, hwlt_c, hwne_c, hmlt_c, hmne_c, fun φ x => ⟨?_, ?_⟩⟩
      · intro u hu
        have hu1 : u < gs₁.length := by omega
        rw [(ap_ev φ x).1 u hu1, (ih_ev φ x).1 u hu]
      · intro j hj; by_cases hjc : j = c
        · simp only [hjc, ↓reduceIte]
          rw [(ap_ev φ x).2]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hr_lt : r < mG := Finset.mem_range.mp hr
          rw [(ih_ev φ x).1 (wG r) (hwG_lt r hr_lt)]
        · simp only [hjc, ↓reduceIte]
          have hj_lt : j < c := by omega
          rw [(ap_ev φ x).1 (map₁ j) (ih_mlt j hj_lt), (ih_ev φ x).2 j hj_lt]

/-- Compile the 1D boundary fiber `c ↦ F.entry (ePre ++ [c])` (`c < F.dims[F.dim - 1]`) of a
left-spine vector-free `{*}`-formula `F` into a right-leaf-skew gate list. -/
def compileSpineRow {R : Type} {v : Nat} :
    GenTensorFormula R v → List Nat → List (ArithGate R v) × (Nat → Nat)
  | .leaf T, ePre =>
      let m := T.dims.getD (T.dims.length - 1) 0
      ((List.range m).map fun c => atomToGate (T.entry (ePre ++ [c])), fun c => c)
  | .contract _ _ G (.leaf T), ePre =>
      let eG := ePre.take (G.dim - 1)
      let eT := ePre.drop (G.dim - 1)
      let (gsG, wG) := compileSpineRow G eG
      let mG := G.dims.getD (G.dim - 1) 0
      let mT := T.dims.getD (T.dims.length - 1) 0
      emitSkewCols wG (fun r c => T.entry ((r :: eT) ++ [c])) mG mT gsG
  | .contract _ _ _ (.contract _ _ _ _), _ => ([], fun _ => 0)

private theorem validIdx_dropLast_snoc {dims ePre : List Nat} {c : Nat}
    (hlen : 1 ≤ dims.length) (hpre : ValidIdx dims.dropLast ePre)
    (hc : c < dims.getD (dims.length - 1) 0) :
    ValidIdx dims (ePre ++ [c]) := by
  have hne : dims ≠ [] := List.ne_nil_of_length_pos hlen
  have hgl : dims.getLast hne = dims.getD (dims.length - 1) 0 := by
    rw [List.getLast_eq_getElem, ← list_getD_eq_getElem _ _ (by omega)]
  have hsplit : dims = dims.dropLast ++ [dims.getD (dims.length - 1) 0] := by
    rw [← hgl, List.dropLast_append_getLast hne]
  rw [hsplit]
  exact validIdx_append hpre ⟨hc, trivial⟩

private theorem compileSpineRow_spec {R : Type} [CommSemiring R] {v : Nat} :
    ∀ (F : GenTensorFormula R v) (N : Nat) (ePre : List Nat),
      F.IsVectorFree = true → IsLeftSpine F = true → F.maxOrder ≤ N →
      ValidIdx F.dims.dropLast ePre →
      let m := F.dims.getD (F.dim - 1) 0
      let (gs, wOut) := compileSpineRow F ePre
      1 ≤ m ∧ m ≤ N ∧
      gs.length ≤ N + F.numContractions * (3 * N ^ 2) ∧
      IsRightLeafSkew gs ∧
      (∀ c < m, wOut c < gs.length) ∧
      (∀ (k : Nat) (hk : k < gs.length) (a b : Nat),
        gs[k]'hk = .mul a b → ∀ c < m, wOut c ≠ b) ∧
      (∀ {S : Type} [CommSemiring S] (φ : R →+* S) (x : Fin v → S) (c : Nat),
        c < m → (ArithDAG.evalWires φ x gs).getD (wOut c) 0 =
          (F.eval φ x).entry (ePre ++ [c]))
  | .leaf T, N, ePre, hvf, _, hN, hpre => by
      dsimp only [compileSpineRow]
      have hfp := GenTensorFormula.vectorFree_props hvf
      simp only [GenTensorFormula.IsVectorFree, Bool.and_eq_true, decide_eq_true_eq] at hvf
      let m := T.dims.getD (T.dims.length - 1) 0
      have hlt_last : T.dims.length - 1 < T.dims.length := by omega
      have hm_mem : m ∈ T.dims := by
        dsimp only [m]; rw [list_getD_eq_getElem _ _ hlt_last]; exact List.getElem_mem hlt_last
      have hm_pos : 1 ≤ m := by
        have h0 : 0 < m := of_decide_eq_true (List.all_eq_true.mp hvf.1 m hm_mem)
        omega
      have hm_le_N : m ≤ N := le_trans (le_maxOrderDims_of_mem hm_mem) hN
      let gs := (List.range m).map fun c => atomToGate (T.entry (ePre ++ [c]))
      have hval : ArithDAG.gatesValidFrom 0 gs = true := by
        rw [gatesValidFrom_iff_all]; intro k hk
        simp only [gs, List.getElem_map, List.getElem_range]
        cases T.entry (ePre ++ [k]) <;> rfl
      have hskew : IsRightLeafSkew gs := by
        refine ⟨hval, fun k hk a b hmul => ?_⟩
        simp only [gs, List.getElem_map, List.getElem_range] at hmul
        cases h0 : T.entry (ePre ++ [k]) <;> simp [h0, atomToGate] at hmul
      have hne : ∀ (k : Nat) (hk : k < gs.length) (a b : Nat),
          gs[k]'hk = .mul a b → ∀ c < m, c ≠ b := by
        intro k hk a b hmul
        simp only [gs, List.getElem_map, List.getElem_range] at hmul
        cases h0 : T.entry (ePre ++ [k]) <;> simp [h0, atomToGate] at hmul
      refine ⟨hm_pos, hm_le_N, ?_, hskew, ?_, hne, fun φ x c hc => ?_⟩
      · simp only [List.length_map, List.length_range, GenTensorFormula.numContractions,
          Nat.zero_mul, Nat.add_zero]
        exact hm_le_N
      · intro c hc
        dsimp only [GenTensorFormula.dims, GenTensorFormula.dim] at hc
        simp only [List.length_map, List.length_range]; exact hc
      · dsimp only [GenTensorFormula.dims, GenTensorFormula.dim] at hc
        have hc_lt : c < gs.length := by
          simp only [gs, List.length_map, List.length_range]; exact hc
        rw [evalWires_getD_eq_step φ x gs hval hc_lt]
        have hget : gs[c]'hc_lt = atomToGate (T.entry (ePre ++ [c])) := by simp [gs]
        rw [hget]
        have hv_idx : ValidIdx T.dims (ePre ++ [c]) :=
          validIdx_dropLast_snoc (by omega) hpre hc
        simp only [GenTensorFormula.eval, InputTensor.eval,
          Tensor.mkNorm_entry_of_valid _ _ hv_idx]
        cases T.entry (ePre ++ [c]) <;> rfl
  | .contract _ _ _ (.contract _ _ _ _), _, _, _, hsp, _, _ => by
      simp [IsLeftSpine] at hsp
  | .contract i j G (.leaf T), N, ePre, hvf, hsp, hN, hpre => by
      dsimp only [compileSpineRow]
      have hvf_orig := hvf
      simp only [GenTensorFormula.IsVectorFree, Bool.and_eq_true, decide_eq_true_eq] at hvf
      obtain ⟨⟨⟨⟨hG_vf, hT_pair⟩, hi⟩, hj⟩, hmatch⟩ := hvf
      obtain ⟨hT_wf, hT_dim⟩ := hT_pair
      have hGp := GenTensorFormula.vectorFree_props hG_vf
      have hNG : G.maxOrder ≤ N := le_trans (le_max_left _ _) hN
      have hNT : maxOrderDims T.dims ≤ N := le_trans (le_max_right _ _) hN
      have hT_tl_pos : 1 ≤ T.dims.tail.length := by simp; omega
      have hF_dims : (GenTensorFormula.contract i j G (.leaf T)).dims =
          G.dims.dropLast ++ T.dims.tail := by
        rw [hi, hj]; exact stdContract_dims_of_ge_one G (.leaf T) (by omega)
      have hF_dl : (GenTensorFormula.contract i j G (.leaf T)).dims.dropLast =
          G.dims.dropLast ++ T.dims.tail.dropLast := by
        rw [hF_dims, List.dropLast_append_of_ne_nil (List.ne_nil_of_length_pos hT_tl_pos)]
      rw [hF_dl] at hpre
      have hsp_pre := (validIdx_append_iff (d₁ := G.dims.dropLast)
        (d₂ := T.dims.tail.dropLast)).mp hpre
      have hkG_len : G.dims.dropLast.length = G.dim - 1 := List.length_dropLast
      let eG := ePre.take (G.dim - 1)
      let eT := ePre.drop (G.dim - 1)
      have hvG_pre : ValidIdx G.dims.dropLast eG := by simpa [eG, hkG_len] using hsp_pre.1
      have hvT_mid : ValidIdx T.dims.tail.dropLast eT := by simpa [eT, hkG_len] using hsp_pre.2
      have hePre_eq : ePre = eG ++ eT := (List.take_append_drop _ _).symm
      obtain ⟨hmG_pos, hmG_le, hG_len, hG_skew, hwG_lt, hwG_ne, hG_ev⟩ :=
        compileSpineRow_spec G N eG hG_vf hsp hNG hvG_pre
      set gsG := (compileSpineRow G eG).1
      set wG := (compileSpineRow G eG).2
      let mG := G.dims.getD (G.dim - 1) 0
      let mT := T.dims.getD (T.dims.length - 1) 0
      have hmF_eq : (GenTensorFormula.contract i j G (.leaf T)).dims.getD
          ((GenTensorFormula.contract i j G (.leaf T)).dim - 1) 0 = mT := by
        unfold GenTensorFormula.dim
        rw [hF_dims, append_last_getD _ _ hT_tl_pos, tail_last_getD T.dims hT_dim]
      have hlt_T : T.dims.length - 1 < T.dims.length := by omega
      have hmT_mem : mT ∈ T.dims := by
        dsimp only [mT]; rw [list_getD_eq_getElem _ _ hlt_T]; exact List.getElem_mem hlt_T
      have hmT_pos : 1 ≤ mT := by
        have h0 : 0 < mT := of_decide_eq_true (List.all_eq_true.mp hT_wf mT hmT_mem)
        omega
      have hmT_le : mT ≤ N := le_trans (le_maxOrderDims_of_mem hmT_mem) hNT
      obtain ⟨hc_len, hc_skew, _, _, hc_mlt, hc_mne, hc_ev⟩ :=
        emitSkewCols_spec wG (fun r c => T.entry ((r :: eT) ++ [c])) mG hmG_pos
          gsG hG_skew hwG_lt hwG_ne mT
      have hsz_tot : (emitSkewCols wG (fun r c => T.entry ((r :: eT) ++ [c])) mG mT gsG).1.length ≤
          N + (GenTensorFormula.contract i j G (.leaf T)).numContractions * (3 * N ^ 2) := by
        rw [hc_len]
        have hcol_le : mT * (3 * mG - 1) ≤ 3 * N ^ 2 := by
          calc mT * (3 * mG - 1)
              ≤ N * (3 * N) := Nat.mul_le_mul hmT_le (by omega)
            _ = 3 * N ^ 2 := by ring
        simp only [GenTensorFormula.numContractions, Nat.add_zero, Nat.add_mul, Nat.one_mul]
        omega
      rw [hmF_eq]
      refine ⟨hmT_pos, hmT_le, hsz_tot, hc_skew, hc_mlt, hc_mne, fun φ x c hc => ?_⟩
      rw [(hc_ev φ x).2 c hc]
      have hc_tail : c < T.dims.tail.getD (T.dims.tail.length - 1) 0 := by
        rwa [tail_last_getD T.dims hT_dim]
      have hvT_tail : ValidIdx T.dims.tail (eT ++ [c]) :=
        validIdx_dropLast_snoc hT_tl_pos hvT_mid hc_tail
      have hF_ev : ((GenTensorFormula.contract i j G (.leaf T)).eval φ x).entry (ePre ++ [c]) =
          (contractStd (G.eval φ x) (T.eval φ x)).entry (eG ++ (eT ++ [c])) := by
        rw [hePre_eq, List.append_assoc]
        simp only [GenTensorFormula.eval, hi, hj, contractStd, GenTensorFormula.eval_dim]
      rw [hF_ev, contractStd_entry_append (by rw [GenTensorFormula.eval_dim]; omega)
        (by simpa [GenTensorFormula.eval_dims] using hvG_pre)
        (by simpa [InputTensor.eval] using hvT_tail)]
      simp only [GenTensorFormula.eval_dims, GenTensorFormula.eval_dim]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr_lt : r < mG := Finset.mem_range.mp hr
      rw [hG_ev φ x r hr_lt]
      have hr_T0 : r < T.dims.getD 0 0 := by
        have hm' : mG = T.dims.getD 0 0 := by
          simpa [mG, GenTensorFormula.dims, hi, hj] using hmatch
        omega
      have hvT_full : ValidIdx T.dims (r :: (eT ++ [c])) := by
        cases hd : T.dims with
        | nil => simp [hd] at hT_dim
        | cons d0 ds =>
            rw [hd] at hr_T0 hvT_tail
            simp only [List.getD_cons_zero] at hr_T0
            simp only [List.tail_cons] at hvT_tail
            exact ⟨hr_T0, hvT_tail⟩
      rw [List.cons_append, InputTensor.eval, Tensor.mkNorm_entry_of_valid _ _ hvT_full]

/-- Compile a designated output entry `e` of a left-spine vector-free `{*}`-formula `F` into a
weakly skew `ArithDAG R v`. -/
def compileSpineEntry {R : Type} {v : Nat} :
    GenTensorFormula R v → List Nat → ArithDAG R v
  | .leaf T, e => { gates := [atomToGate (T.entry e)], output := 0 }
  | .contract _ _ G (.leaf T), e =>
      let eG := e.take (G.dim - 1)
      let eT := e.drop (G.dim - 1)
      let (gsG, wG) := compileSpineRow G eG
      let mG := G.dims.getD (G.dim - 1) 0
      let curWire : Nat → Nat := fun r => if r < mG then wG r else 0
      let (ngs, out) := emitSkewDot gsG.length curWire (fun r => T.entry (r :: eT)) mG
      { gates := gsG ++ ngs, output := out }
  | .contract _ _ G (.contract _ _ _ _), e => compileSpineEntry G e

/-- Compile any valid output entry `e` of an arbitrary vector-free `{*}`-formula `F` into a
weakly skew `ArithDAG R v` via associative left-spine normalization (`leftAssocVF`). -/
def compileVectorFreeEntry {R : Type} {v : Nat} (F : GenTensorFormula R v) (e : List Nat) :
    ArithDAG R v :=
  compileSpineEntry (leftAssocVF F) e

/-- **CDM '13 Proposition 18 (Sharpened Vector-Free Weakly Skew Compilation, `≤ 2 n^2 |F|`):**
For every vector-free `{*}`-formula `F` over `[CommSemiring R]` and every valid output index
`e ∈ D(F)`, `compileVectorFreeEntry F e` is a weakly skew algebraic circuit
(`dagIsWeaklySkew = true`) of size `≤ 2 * F.maxOrder ^ 2 * F.rawSize` (sharpening the published
`2 n^3 |F|` bound by a factor of `n`) computing `(F.eval φ x).entry e` across all commutative
`R`-algebras. -/
theorem cdm13_prop_18_sharpened {R : Type} [CommSemiring R] {v : Nat}
    (F : GenTensorFormula R v) (hvf : F.IsVectorFree = true)
    (e : List Nat) (he : ValidIdx F.dims e) :
    let C := compileVectorFreeEntry F e
    dagIsWeaklySkew C = true ∧
    C.size ≤ 2 * F.maxOrder ^ 2 * F.rawSize ∧
    (∀ {S : Type} [CommSemiring S] (φ : R →+* S) (x : Fin v → S),
      C.evalRing φ x = (F.eval φ x).entry e) := by
  dsimp only [compileVectorFreeEntry]
  obtain ⟨hFw, hFsp, hFd, hFr, hFc, hFm, hFev⟩ := leftAssocVF_spec F hvf
  set F' := leftAssocVF F
  have he' : ValidIdx F'.dims e := hFd.symm ▸ he
  have hFp := GenTensorFormula.vectorFree_props hFw
  rw [← hFm, ← hFr]
  cases hF' : F' with
  | leaf T =>
      rw [hF'] at hFw he' hFp
      dsimp only [compileSpineEntry]
      have hval : ArithDAG.gatesValidFrom 0 [atomToGate (T.entry e)] = true := by
        cases T.entry e <;> rfl
      have hskew : IsRightLeafSkew [atomToGate (T.entry e)] := by
        refine ⟨hval, fun k hk a b hmul => ?_⟩
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0; simp only [List.getElem_cons_zero] at hmul
        cases h0 : T.entry e <;> simp [h0, atomToGate] at hmul
      have hws : dagIsWeaklySkew { gates := [atomToGate (T.entry e)], output := 0 } = true := by
        refine dagIsWeaklySkew_of_rightLeafSkew _ hskew (by simp) fun k hk a b hmul => ?_
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0; simp only [List.getElem_cons_zero] at hmul
        cases h0 : T.entry e <;> simp [h0, atomToGate] at hmul
      have hsz : 1 ≤ 2 * (GenTensorFormula.leaf T).maxOrder ^ 2 *
          (GenTensorFormula.leaf T).rawSize := by
        have hraw1 := GenTensorFormula.one_le_rawSize hFp.1
        have hmo1 := Nat.one_le_pow 2 _ hFp.2.2.2
        have hm1 : 1 ≤ (GenTensorFormula.leaf T).maxOrder ^ 2 *
            (GenTensorFormula.leaf T).rawSize := Nat.mul_pos hmo1 hraw1
        rw [Nat.mul_assoc]
        exact le_trans hm1 (Nat.le_mul_of_pos_left _ (by omega))
      refine ⟨hws, hsz, fun φ x => ?_⟩
      change (ArithDAG.evalWires φ x [atomToGate (T.entry e)]).getD 0 0 = _
      rw [← hFev φ x, hF']
      rw [evalWires_getD_eq_step φ x _ hval (by simp)]
      dsimp only [GenTensorFormula.dims] at he'
      simp only [List.getElem_cons_zero]
      rw [GenTensorFormula.eval, InputTensor.eval, Tensor.mkNorm_entry_of_valid _ _ he']
      cases T.entry e <;> rfl
  | contract i j G H =>
      cases hH : H with
      | contract _ _ _ _ =>
          rw [hF', hH] at hFsp; simp [IsLeftSpine] at hFsp
      | leaf T =>
          rw [hF', hH] at hFw hFsp he' hFp
          dsimp only [compileSpineEntry]
          have hvf_c := hFw
          simp only [GenTensorFormula.IsVectorFree, Bool.and_eq_true, decide_eq_true_eq] at hvf_c
          obtain ⟨⟨⟨⟨hG_vf, hT_pair⟩, hi⟩, hj⟩, hmatch⟩ := hvf_c
          let N := (GenTensorFormula.contract i j G (.leaf T)).maxOrder
          have hN1 : 1 ≤ N := hFp.2.2.2
          have hNG : G.maxOrder ≤ N := le_max_left _ _
          have hF_dims : (GenTensorFormula.contract i j G (.leaf T)).dims =
              G.dims.dropLast ++ T.dims.tail := by
            rw [hi, hj]; exact stdContract_dims_of_ge_one G (.leaf T)
              (by have := (GenTensorFormula.vectorFree_props hG_vf).2.2.1; omega)
          rw [hF_dims] at he'
          have hsp_e := (validIdx_append_iff (d₁ := G.dims.dropLast) (d₂ := T.dims.tail)).mp he'
          have hkG_len : G.dims.dropLast.length = G.dim - 1 := List.length_dropLast
          let eG := e.take (G.dim - 1)
          let eT := e.drop (G.dim - 1)
          have hvG : ValidIdx G.dims.dropLast eG := by simpa [eG, hkG_len] using hsp_e.1
          have hvT : ValidIdx T.dims.tail eT := by simpa [eT, hkG_len] using hsp_e.2
          have he_eq : e = eG ++ eT := (List.take_append_drop _ _).symm
          obtain ⟨hmG_pos, hmG_le, hG_len, hG_skew, hwG_lt, hwG_ne, hG_ev⟩ :=
            compileSpineRow_spec G N eG hG_vf hFsp hNG hvG
          set gsG := (compileSpineRow G eG).1
          set wG := (compileSpineRow G eG).2
          let mG := G.dims.getD (G.dim - 1) 0
          obtain ⟨ap_len, ap_skew, ap_olt, ap_one, _, ap_ev⟩ :=
            appendSkewDot_spec gsG wG (fun r => T.entry (r :: eT)) mG hmG_pos
              hG_skew hwG_lt hwG_ne
          let curWire : Nat → Nat := fun r => if r < mG then wG r else 0
          set ngs := (emitSkewDot gsG.length curWire (fun r => T.entry (r :: eT)) mG).1
          set out := (emitSkewDot gsG.length curWire (fun r => T.entry (r :: eT)) mG).2
          have hws : dagIsWeaklySkew { gates := gsG ++ ngs, output := out } = true :=
            dagIsWeaklySkew_of_rightLeafSkew _ ap_skew ap_olt ap_one
          have hsz : (gsG ++ ngs).length ≤
              2 * N ^ 2 * (GenTensorFormula.contract i j G (.leaf T)).rawSize := by
            have hraw_lb := two_mul_numContractions_add_one_le_rawSize hFp.1
            let kC := G.numContractions
            have hkC_eq : (GenTensorFormula.contract i j G (.leaf T)).numContractions = kC + 1 := by
              simp [kC, GenTensorFormula.numContractions]
            rw [hkC_eq] at hraw_lb
            have hN_le_sq : N ≤ N ^ 2 := by
              have : N * 1 ≤ N * N := Nat.mul_le_mul_left N hN1
              simpa [sq] using this
            have hstep_le : gsG.length + (3 * mG - 1) ≤ (3 * kC + 4) * N ^ 2 := by
              have h1 : gsG.length ≤ N + kC * (3 * N ^ 2) := hG_len
              have h2 : 3 * mG - 1 ≤ 3 * N := by have : mG ≤ N := hmG_le; omega
              calc gsG.length + (3 * mG - 1)
                  ≤ (N + kC * (3 * N ^ 2)) + 3 * N := Nat.add_le_add h1 h2
                _ = 3 * kC * N ^ 2 + 4 * N := by ring
                _ ≤ 3 * kC * N ^ 2 + 4 * N ^ 2 := Nat.add_le_add_left (Nat.mul_le_mul_left 4 hN_le_sq) _
                _ = (3 * kC + 4) * N ^ 2 := by ring
            have hcoef : (3 * kC + 4) * N ^ 2 ≤ 2 * N ^ 2 * (2 * (kC + 1) + 1) := by
              have h1 : 3 * kC + 4 ≤ 2 * (2 * (kC + 1) + 1) := by omega
              calc (3 * kC + 4) * N ^ 2
                  ≤ 2 * (2 * (kC + 1) + 1) * N ^ 2 := Nat.mul_le_mul_right _ h1
                _ = 2 * N ^ 2 * (2 * (kC + 1) + 1) := by ring
            rw [ap_len]
            exact le_trans hstep_le (le_trans hcoef (Nat.mul_le_mul_left _ hraw_lb))
          refine ⟨hws, hsz, fun φ x => ?_⟩
          change (ArithDAG.evalWires φ x (gsG ++ ngs)).getD out 0 = _
          rw [← hFev φ x, hF', hH, (ap_ev φ x).2, he_eq]
          simp only [GenTensorFormula.eval, hi, hj]
          have hstd_ev : (contractIJ (G.dim - 1) 0 (G.eval φ x) (T.eval φ x)).entry (eG ++ eT) =
              (contractStd (G.eval φ x) (T.eval φ x)).entry (eG ++ eT) := by
            simp [contractStd, GenTensorFormula.eval_dim]
          rw [hstd_ev, contractStd_entry_append
            (by rw [GenTensorFormula.eval_dim]; have := (GenTensorFormula.vectorFree_props hG_vf).2.2.1; omega)
            (by simpa [GenTensorFormula.eval_dims] using hvG)
            (by simpa [InputTensor.eval] using hvT)]
          simp only [GenTensorFormula.eval_dims, GenTensorFormula.eval_dim]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hr_lt : r < mG := Finset.mem_range.mp hr
          rw [hG_ev φ x r hr_lt]
          have hr_T0 : r < T.dims.getD 0 0 := by
            have hm' : mG = T.dims.getD 0 0 := by
              simpa [mG, GenTensorFormula.dims, hi, hj] using hmatch
            omega
          have hvT_full : ValidIdx T.dims (r :: eT) := by
            cases hd : T.dims with
            | nil => simp [hd] at hT_pair
            | cons d0 ds =>
                rw [hd] at hr_T0 hvT
                simp only [List.getD_cons_zero] at hr_T0
                simp only [List.tail_cons] at hvT
                exact ⟨hr_T0, hvT⟩
          rw [InputTensor.eval, Tensor.mkNorm_entry_of_valid _ _ hvT_full]

/-- **Vector-Free Tensor Formulas Embed into `VP_{ws}` (`inTensorVectorFree_subset_inVPws`):**
Every polynomial-size vector-free `{*}`-formula family belongs to Malod–Portier's `InVPws R`. -/
theorem inTensorVectorFree_subset_inVPws {R : Type} [CommRing R]
    {P : PNP.IdealProofSystem.PolyFamily R} (h : InTensorVectorFree R P) :
    InVPws R P := by
  obtain ⟨hV, F, e, cs, ks, hvf, he, hsz, hev⟩ := h
  refine ⟨hV, fun n => compileVectorFreeEntry (F n) (e n), 2 * cs ^ 3, 3 * ks, ?_, ?_, ?_⟩
  · intro n; exact (cdm13_prop_18_sharpened (F n) (hvf n) (e n) (he n)).1
  · intro n
    have hwf := (GenTensorFormula.vectorFree_props (hvf n)).1
    have hraw : (F n).rawSize ≤ cs * (n + 2) ^ ks :=
      le_trans (GenTensorFormula.rawSize_le_repSize (F n)) (hsz n)
    have hmo : (F n).maxOrder ≤ cs * (n + 2) ^ ks :=
      le_trans (GenTensorFormula.maxOrder_le_rawSize hwf) hraw
    have h18 := (cdm13_prop_18_sharpened (F n) (hvf n) (e n) (he n)).2.1
    calc (compileVectorFreeEntry (F n) (e n)).size
        ≤ 2 * (F n).maxOrder ^ 2 * (F n).rawSize := h18
      _ ≤ 2 * (cs * (n + 2) ^ ks) ^ 2 * (cs * (n + 2) ^ ks) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hmo 2)) hraw
      _ = 2 * cs ^ 3 * (n + 2) ^ (3 * ks) := by
          rw [mul_pow, ← pow_mul, show 3 * ks = 2 * ks + ks by ring, pow_add]; ring
  · intro S _ ι n x
    rw [(cdm13_prop_18_sharpened (F n) (hvf n) (e n) (he n)).2.2 ι x]
    exact hev ι n x

/-! ## Section 3: `ABP → InTensorVectorFree` & `Theorem 19` (`VectorFree = VP_{ws} = VBP`) -/

/-- Initial `(V + 2) × (V + 2)` atomic `2D` input matrix placing `1` at `[V, src]` and `[V, V]`. -/
def abpInitMat (R : Type) [Zero R] [One R] (v V src : Nat) : InputTensor R v where
  dims := [V + 2, V + 2]
  entry := fun idx =>
    match idx with
    | [r, c] => if r = V ∧ (c = src ∨ c = V) then .const 1 else .const 0
    | _ => .const 0

/-- Elementary `M × M` atomic `2D` transvection matrix `I_M + atom * E_{srcCol, dstCol}`
(`srcCol ≠ dstCol`). -/
def abpElemAddMat (R : Type) [Zero R] [One R] (v M srcCol dstCol : Nat)
    (atom : TensorAtom R v) : InputTensor R v where
  dims := [M, M]
  entry := fun idx =>
    match idx with
    | [r, c] =>
        if r = c then .const 1
        else if r = srcCol ∧ c = dstCol then atom
        else .const 0
    | _ => .const 0

/-- Scratch-load `(V + 2) × (V + 2)` atomic `2D` matrix acting as the identity on columns `0..V`
while setting scratch column `V + 1` to `c * row[srcCol]`. -/
def abpResetScratchLoadMat (R : Type) [Zero R] [One R] (v V srcCol : Nat) (c : R) :
    InputTensor R v where
  dims := [V + 2, V + 2]
  entry := fun idx =>
    match idx with
    | [r, col] =>
        if col = V + 1 then
          if r = srcCol then .const c else .const 0
        else if r = col then .const 1 else .const 0
    | _ => .const 0

/-- Right-multiply a `(V + 2) × (V + 2)` vector-free formula `F` by `1` or `2` atomic matrices
implementing a single `ABPEdge` transition `e.u → e.v` (`e.u < e.v < V`). -/
def stepABPEdgeFormula {R : Type} [Zero R] [One R] {v : Nat} (V : Nat)
    (F : GenTensorFormula R v) (e : ABPEdge R v) : GenTensorFormula R v :=
  let M := V + 2
  match e.label with
  | .const c => F.stdContract (.leaf (abpElemAddMat R v M e.u e.v (.const c)))
  | .var i => F.stdContract (.leaf (abpElemAddMat R v M e.u e.v (.var i)))
  | .scaleVar c i =>
      let F₁ := F.stdContract (.leaf (abpResetScratchLoadMat R v V e.u c))
      F₁.stdContract (.leaf (abpElemAddMat R v M (V + 1) e.v (.var i)))

/-- Process all incoming `ABP` edges targeting vertex `k` onto formula `F`. -/
def abpVertStep {R : Type} [Zero R] [One R] {v : Nat} (V : Nat) (edges : List (ABPEdge R v))
    (F : GenTensorFormula R v) (k : Nat) : GenTensorFormula R v :=
  (edges.filter fun e => e.v == k).foldl (stepABPEdgeFormula V) F

/-- Build the `(V + 2) × (V + 2)` vector-free `{*}`-formula simulating the first `k` vertices of
`A : ABP R v`. -/
def abpPrefixFormula {R : Type} [Zero R] [One R] {v : Nat} (A : ABP R v) :
    Nat → GenTensorFormula R v
  | 0 => .leaf (abpInitMat R v A.numVerts A.src)
  | k + 1 => abpVertStep A.numVerts A.edges (abpPrefixFormula A k) k

/-- Compile a topological `ABP R v` into a vector-free `{*}`-formula whose entry `[A.numVerts, A.snk]`
computes `A.evalRing φ x`. -/
def abpToVectorFreeFormula {R : Type} [Zero R] [One R] {v : Nat} (A : ABP R v) :
    GenTensorFormula R v :=
  abpPrefixFormula A A.numVerts

private theorem stdContract_sqMat_spec {R : Type} [CommSemiring R] {v : Nat}
    (M : Nat) (hM : 1 ≤ M) (F : GenTensorFormula R v) (B : InputTensor R v)
    (hF_vf : F.IsVectorFree = true) (hF_d : F.dims = [M, M]) (hB_d : B.dims = [M, M]) :
    let F' := F.stdContract (.leaf B)
    F'.IsVectorFree = true ∧
    F'.dims = [M, M] ∧
    F'.repSize = F.repSize + (M * M + 3) ∧
    (∀ {S : Type} [CommSemiring S] (φ : R →+* S) (x : Fin v → S) (i j : Nat),
      i < M → j < M →
      (F'.eval φ x).entry [i, j] =
        ∑ r ∈ Finset.range M, (F.eval φ x).entry [i, r] * (B.entry [r, j]).eval φ x) := by
  have hB_wf : B.WellFormed = true := by
    simp [InputTensor.WellFormed, hB_d]; omega
  have hF_dim : F.dim = 2 := by unfold GenTensorFormula.dim; simp [hF_d]
  have hvf' : (F.stdContract (.leaf B)).IsVectorFree = true := by
    unfold GenTensorFormula.stdContract GenTensorFormula.IsVectorFree
    rw [hF_vf]
    simp [GenTensorFormula.IsVectorFree, GenTensorFormula.dims, hB_wf, hF_dim, hF_d, hB_d]
  have hd' : (F.stdContract (.leaf B)).dims = [M, M] := by
    simp [GenTensorFormula.stdContract, GenTensorFormula.dims, hF_dim, hF_d, hB_d]
  have hrep' : (F.stdContract (.leaf B)).repSize = F.repSize + (M * M + 3) := by
    simp only [GenTensorFormula.stdContract, GenTensorFormula.repSize, hB_d, List.prod_cons,
      List.prod_nil, Nat.mul_one, List.length_cons, List.length_nil]
    omega
  refine ⟨hvf', hd', hrep', fun φ x i j hi hj => ?_⟩
  have h1 : (F.stdContract (.leaf B)).eval φ x = contractStd (F.eval φ x) (B.eval φ x) := by
    simp [GenTensorFormula.stdContract, GenTensorFormula.eval, contractStd,
      GenTensorFormula.eval_dim]
  rw [h1]
  have hvL : ValidIdx (F.eval φ x).dims.dropLast [i] := by
    rw [GenTensorFormula.eval_dims, hF_d]; exact ⟨hi, trivial⟩
  have hvR : ValidIdx (B.eval φ x).dims.tail [j] := by
    have hBd : (B.eval φ x).dims = [M, M] := by simp [InputTensor.eval, hB_d]
    rw [hBd]; exact ⟨hj, trivial⟩
  have heq_ij : ([i, j] : List Nat) = [i] ++ [j] := rfl
  rw [heq_ij, contractStd_entry_append (by rw [GenTensorFormula.eval_dim, hF_dim]; omega) hvL hvR]
  simp only [GenTensorFormula.eval_dims, GenTensorFormula.eval_dim, hF_dim, hF_d]
  change ∑ r ∈ Finset.range M, _ = _
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr_lt : r < M := Finset.mem_range.mp hr
  have hvB : ValidIdx B.dims [r, j] := by rw [hB_d]; exact ⟨hr_lt, hj, trivial⟩
  simp only [List.cons_append, List.nil_append, InputTensor.eval,
    Tensor.mkNorm_entry_of_valid _ _ hvB]

private theorem stepABPEdgeFormula_spec {R : Type} [CommRing R] {v : Nat}
    (V : Nat) (F : GenTensorFormula R v) (e : ABPEdge R v)
    (hF_vf : F.IsVectorFree = true) (hF_d : F.dims = [V + 2, V + 2])
    (heu : e.u < e.v) (hev_lt : e.v < V) :
    let F' := stepABPEdgeFormula V F e
    F'.IsVectorFree = true ∧
    F'.dims = [V + 2, V + 2] ∧
    F'.repSize ≤ F.repSize + 2 * ((V + 2) * (V + 2) + 3) ∧
    (∀ {S : Type} [CommRing S] (φ : R →+* S) (x : Fin v → S),
      ((F'.eval φ x).entry [V, V] = (F.eval φ x).entry [V, V]) ∧
      (∀ j < V, j ≠ e.v → (F'.eval φ x).entry [V, j] = (F.eval φ x).entry [V, j]) ∧
      ((F'.eval φ x).entry [V, e.v] =
        (F.eval φ x).entry [V, e.v] + (F.eval φ x).entry [V, e.u] * e.label.eval φ x)) := by
  let M := V + 2
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  have hVM : V < M := by dsimp only [M]; omega
  have heu_M : e.u < M := by dsimp only [M]; omega
  have hev_M : e.v < M := by dsimp only [M]; omega
  have helem_step : ∀ (G : GenTensorFormula R v) (src dst : Nat) (atom : TensorAtom R v),
      G.IsVectorFree = true → G.dims = [M, M] → src < M → dst < M → src ≠ dst → dst < V →
      let G' := G.stdContract (.leaf (abpElemAddMat R v M src dst atom))
      G'.IsVectorFree = true ∧ G'.dims = [M, M] ∧ G'.repSize = G.repSize + (M * M + 3) ∧
      (∀ {S : Type} [CommRing S] (φ : R →+* S) (x : Fin v → S),
        (G'.eval φ x).entry [V, V] = (G.eval φ x).entry [V, V] ∧
        (∀ j < V, j ≠ dst → (G'.eval φ x).entry [V, j] = (G.eval φ x).entry [V, j]) ∧
        (G'.eval φ x).entry [V, dst] =
          (G.eval φ x).entry [V, dst] + (G.eval φ x).entry [V, src] * atom.eval φ x) := by
    intro G src dst atom hG_vf hG_d hsrc hdst hne hdst_V
    obtain ⟨hvf', hd', hrep', hev'⟩ := stdContract_sqMat_spec M hM1 G
      (abpElemAddMat R v M src dst atom) hG_vf hG_d rfl
    refine ⟨hvf', hd', hrep', fun φ x => ⟨?_, ?_, ?_⟩⟩
    · rw [hev' φ x V V hVM hVM]
      have hV_ne_dst : V ≠ dst := by omega
      have hsum : ∑ r ∈ Finset.range M,
          (G.eval φ x).entry [V, r] * ((abpElemAddMat R v M src dst atom).entry [r, V]).eval φ x =
          ∑ r ∈ Finset.range M, if r = V then (G.eval φ x).entry [V, r] else 0 := by
        refine Finset.sum_congr rfl fun r _ => ?_
        dsimp only [abpElemAddMat]
        by_cases hrV : r = V
        · subst hrV; simp [TensorAtom.eval]
        · have hfalse : ¬ (r = src ∧ V = dst) := fun h => hV_ne_dst h.2
          simp [hrV, hfalse, TensorAtom.eval]
      rw [hsum]; simp [Finset.mem_range, hVM]
    · intro j hj hne_j
      rw [hev' φ x V j hVM (by dsimp only [M]; omega)]
      have hsum : ∑ r ∈ Finset.range M,
          (G.eval φ x).entry [V, r] * ((abpElemAddMat R v M src dst atom).entry [r, j]).eval φ x =
          ∑ r ∈ Finset.range M, if r = j then (G.eval φ x).entry [V, r] else 0 := by
        refine Finset.sum_congr rfl fun r _ => ?_
        dsimp only [abpElemAddMat]
        by_cases hrj : r = j
        · subst hrj; simp [TensorAtom.eval]
        · have hfalse : ¬ (r = src ∧ j = dst) := fun h => hne_j h.2
          simp [hrj, hfalse, TensorAtom.eval]
      rw [hsum]; simp [Finset.mem_range, show j < M by dsimp only [M]; omega]
    · rw [hev' φ x V dst hVM hdst]
      have hsum : ∑ r ∈ Finset.range M,
          (G.eval φ x).entry [V, r] * ((abpElemAddMat R v M src dst atom).entry [r, dst]).eval φ x =
          ∑ r ∈ Finset.range M,
            ((if r = dst then (G.eval φ x).entry [V, dst] else 0) +
             (if r = src then (G.eval φ x).entry [V, src] * atom.eval φ x else 0)) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        dsimp only [abpElemAddMat]
        by_cases hrd : r = dst
        · subst hrd
          have hns : r ≠ src := fun h => hne h.symm
          simp [hns, TensorAtom.eval]
        · by_cases hrs : r = src
          · subst hrs; simp [hrd]
          · simp [hrd, hrs, TensorAtom.eval]
      rw [hsum, Finset.sum_add_distrib]
      simp [Finset.mem_range, hdst, hsrc]
  cases hlbl : e.label with
  | const c =>
      have hstep := helem_step F e.u e.v (.const c) hF_vf hF_d heu_M hev_M (by omega) hev_lt
      dsimp only [stepABPEdgeFormula]; rw [hlbl]
      have hrep_c : (F.stdContract (.leaf (abpElemAddMat R v M e.u e.v (.const c)))).repSize ≤
          F.repSize + 2 * ((V + 2) * (V + 2) + 3) := by
        have hr1 := hstep.2.2.1; dsimp only [M] at hr1 ⊢; omega
      refine ⟨hstep.1, hstep.2.1, hrep_c, fun φ x => ?_⟩
      simpa [ABPLabel.eval, TensorAtom.eval] using hstep.2.2.2 φ x
  | var i =>
      have hstep := helem_step F e.u e.v (.var i) hF_vf hF_d heu_M hev_M (by omega) hev_lt
      dsimp only [stepABPEdgeFormula]; rw [hlbl]
      have hrep_v : (F.stdContract (.leaf (abpElemAddMat R v M e.u e.v (.var i)))).repSize ≤
          F.repSize + 2 * ((V + 2) * (V + 2) + 3) := by
        have hr1 := hstep.2.2.1; dsimp only [M] at hr1 ⊢; omega
      refine ⟨hstep.1, hstep.2.1, hrep_v, fun φ x => ?_⟩
      simpa [ABPLabel.eval, TensorAtom.eval] using hstep.2.2.2 φ x
  | scaleVar c i =>
      dsimp only [stepABPEdgeFormula]; rw [hlbl]
      obtain ⟨hvf1, hd1, hrep1, hev1⟩ := stdContract_sqMat_spec M hM1 F
        (abpResetScratchLoadMat R v V e.u c) hF_vf hF_d rfl
      let F₁ := F.stdContract (.leaf (abpResetScratchLoadMat R v V e.u c))
      have hstep2 := helem_step F₁ (V + 1) e.v (.var i) hvf1 hd1
        (by dsimp only [M]; omega) hev_M (by omega) hev_lt
      have hrep_s : (F₁.stdContract (.leaf (abpElemAddMat R v M (V + 1) e.v (.var i)))).repSize ≤
          F.repSize + 2 * ((V + 2) * (V + 2) + 3) := by
        have hr1 : F₁.repSize = F.repSize + (M * M + 3) := hrep1
        have hr2 := hstep2.2.2.1
        dsimp only [M] at hr1 hr2 ⊢; omega
      refine ⟨hstep2.1, hstep2.2.1, hrep_s, fun φ x => ?_⟩
      have hF1_keep : ∀ col ≤ V, (F₁.eval φ x).entry [V, col] = (F.eval φ x).entry [V, col] := by
        intro col hcol
        have hcolM : col < M := by dsimp only [M]; omega
        rw [hev1 φ x V col hVM hcolM]
        have hne_sc : col ≠ V + 1 := by omega
        have hsum : ∑ r ∈ Finset.range M,
            (F.eval φ x).entry [V, r] *
              ((abpResetScratchLoadMat R v V e.u c).entry [r, col]).eval φ x =
            ∑ r ∈ Finset.range M, if r = col then (F.eval φ x).entry [V, r] else 0 := by
          refine Finset.sum_congr rfl fun r _ => ?_
          dsimp only [abpResetScratchLoadMat]
          simp only [hne_sc, ↓reduceIte]
          by_cases hrc : r = col <;> simp [hrc, TensorAtom.eval]
        rw [hsum]; simp [Finset.mem_range, hcolM]
      have hF1_sc : (F₁.eval φ x).entry [V, V + 1] = (F.eval φ x).entry [V, e.u] * φ c := by
        rw [hev1 φ x V (V + 1) hVM (by dsimp only [M]; omega)]
        have hsum : ∑ r ∈ Finset.range M,
            (F.eval φ x).entry [V, r] *
              ((abpResetScratchLoadMat R v V e.u c).entry [r, V + 1]).eval φ x =
            ∑ r ∈ Finset.range M, if r = e.u then (F.eval φ x).entry [V, e.u] * φ c else 0 := by
          refine Finset.sum_congr rfl fun r _ => ?_
          dsimp only [abpResetScratchLoadMat]
          simp only [↓reduceIte]
          by_cases hru : r = e.u
          · subst hru; simp [TensorAtom.eval]
          · simp [hru, TensorAtom.eval]
        rw [hsum]; simp [Finset.mem_range, heu_M]
      obtain ⟨h2V, h2other, h2dst⟩ := hstep2.2.2.2 φ x
      refine ⟨h2V.trans (hF1_keep V (le_refl V)),
        fun j hj hne => (h2other j hj hne).trans (hF1_keep j (Nat.le_of_lt hj)), ?_⟩
      rw [h2dst, hF1_keep e.v (Nat.le_of_lt hev_lt), hF1_sc]
      simp only [TensorAtom.eval, ABPLabel.eval]; ring

private theorem foldl_stepABPEdge_spec {R : Type} [CommRing R] {v : Nat}
    (V k : Nat) (hk : k < V) :
    ∀ (es : List (ABPEdge R v)) (F : GenTensorFormula R v),
      F.IsVectorFree = true → F.dims = [V + 2, V + 2] →
      (∀ e ∈ es, e.u < k ∧ e.v = k) →
      let F' := es.foldl (stepABPEdgeFormula V) F
      F'.IsVectorFree = true ∧
      F'.dims = [V + 2, V + 2] ∧
      F'.repSize ≤ F.repSize + es.length * (2 * ((V + 2) * (V + 2) + 3)) ∧
      (∀ {S : Type} [CommRing S] (φ : R →+* S) (x : Fin v → S),
        (F'.eval φ x).entry [V, V] = (F.eval φ x).entry [V, V] ∧
        (∀ j < V, j ≠ k → (F'.eval φ x).entry [V, j] = (F.eval φ x).entry [V, j]) ∧
        (F'.eval φ x).entry [V, k] =
          (F.eval φ x).entry [V, k] +
            (es.map fun e => (F.eval φ x).entry [V, e.u] * e.label.eval φ x).sum)
  | [], F, hvf, hd, _ => by
      dsimp only [List.foldl]
      exact ⟨hvf, hd, by simp, fun _ _ => ⟨rfl, fun _ _ _ => rfl, by simp⟩⟩
  | e :: es, F, hvf, hd, hes => by
      dsimp only [List.foldl]
      have he_mem : e.u < k ∧ e.v = k := hes e List.mem_cons_self
      have heu_v : e.u < e.v := by omega
      have hev_V : e.v < V := by omega
      obtain ⟨h1w, h1d, h1r, h1ev⟩ := stepABPEdgeFormula_spec V F e hvf hd heu_v hev_V
      let F₁ := stepABPEdgeFormula V F e
      obtain ⟨h2w, h2d, h2r, h2ev⟩ := foldl_stepABPEdge_spec V k hk es F₁ h1w h1d
        (fun e' he' => hes e' (List.mem_cons_of_mem e he'))
      have hrep_tot : (es.foldl (stepABPEdgeFormula V) F₁).repSize ≤
          F.repSize + (e :: es).length * (2 * ((V + 2) * (V + 2) + 3)) := by
        have hf1 : F₁.repSize ≤ F.repSize + 2 * ((V + 2) * (V + 2) + 3) := h1r
        rw [List.length_cons, Nat.succ_mul es.length]
        exact le_trans h2r (by omega)
      refine ⟨h2w, h2d, hrep_tot, fun φ x => ?_⟩
      obtain ⟨h1V, h1o, h1dst⟩ := h1ev φ x
      obtain ⟨h2V, h2o, h2k⟩ := h2ev φ x
      refine ⟨h2V.trans h1V, fun j hj hne => (h2o j hj hne).trans (h1o j hj (by omega)), ?_⟩
      rw [h2k, show k = e.v from he_mem.2.symm, h1dst]
      have hmap_eq : (es.map fun e' => (F₁.eval φ x).entry [V, e'.u] * e'.label.eval φ x) =
          (es.map fun e' => (F.eval φ x).entry [V, e'.u] * e'.label.eval φ x) := by
        refine List.map_congr_left fun e' he' => ?_
        have hm' := hes e' (List.mem_cons_of_mem e he')
        rw [h1o e'.u (by omega) (by omega)]
      rw [hmap_eq]; simp only [List.map_cons, List.sum_cons]; ring

private theorem evalABPVerts_len_loc {R S : Type} [CommRing R] [CommRing S] {v : Nat}
    (src : Nat) (edges : List (ABPEdge R v)) (φ : R →+* S) (x : Fin v → S) :
    ∀ k : Nat, (evalABPVerts src edges φ x k).length = k
  | 0 => rfl
  | k + 1 => by simp [evalABPVerts, evalABPVerts_len_loc src edges φ x k]

private theorem abpPrefixFormula_spec {R : Type} [CommRing R] {v : Nat}
    (A : ABP R v) (hwf : A.WellFormed = true) :
    ∀ k ≤ A.numVerts,
      let V := A.numVerts
      let F := abpPrefixFormula A k
      F.IsVectorFree = true ∧
      F.dims = [V + 2, V + 2] ∧
      F.repSize ≤ ((V + 2) * (V + 2) + 2) +
        k * (A.edges.length * (2 * ((V + 2) * (V + 2) + 3))) ∧
      (∀ {S : Type} [CommRing S] (φ : R →+* S) (x : Fin v → S),
        (∀ j < k, (F.eval φ x).entry [V, j] =
          (evalABPVerts A.src A.edges φ x k).getD j 0) ∧
        (∀ j, k ≤ j → j < V → (F.eval φ x).entry [V, j] = if j = A.src then 1 else 0))
  | 0, _ => by
      let V := A.numVerts
      dsimp only [abpPrefixFormula]
      have hvf0 : (GenTensorFormula.leaf (abpInitMat R v V A.src)).IsVectorFree = true := by
        simp [GenTensorFormula.IsVectorFree, InputTensor.WellFormed, abpInitMat]
      have hrep0 : (GenTensorFormula.leaf (abpInitMat R v V A.src)).repSize ≤
          ((V + 2) * (V + 2) + 2) + 0 * (A.edges.length * (2 * ((V + 2) * (V + 2) + 3))) := by
        simp [GenTensorFormula.repSize, abpInitMat]
      refine ⟨hvf0, rfl, hrep0, fun φ x => ⟨fun _ h => absurd h (Nat.not_lt_zero _), ?_⟩⟩
      intro j _ hjV
      have hv_idx : ValidIdx (abpInitMat R v V A.src).dims [V, j] :=
        ⟨by omega, by omega, trivial⟩
      rw [GenTensorFormula.eval, InputTensor.eval, Tensor.mkNorm_entry_of_valid _ _ hv_idx]
      dsimp only [abpInitMat, V]
      have hj_ne_V : j ≠ A.numVerts := by omega
      by_cases hjs : j = A.src
      · subst hjs; simp [TensorAtom.eval]
      · simp [hjs, hj_ne_V, TensorAtom.eval]
  | k + 1, hk_le => by
      let V := A.numVerts
      have hk_lt : k < V := by dsimp only [V]; omega
      obtain ⟨ih_vf, ih_d, ih_rep, ih_ev⟩ := abpPrefixFormula_spec A hwf k (Nat.le_of_lt hk_lt)
      set Fk := abpPrefixFormula A k
      dsimp only [abpPrefixFormula, abpVertStep]
      simp only [ABP.WellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hwf
      let es := A.edges.filter fun e => e.v == k
      have hes_prop : ∀ e ∈ es, e.u < k ∧ e.v = k := by
        intro e he
        simp only [es, List.mem_filter, beq_iff_eq] at he
        have hew := hwf.2 e he.1
        exact ⟨he.2 ▸ hew.1, he.2⟩
      obtain ⟨hw', hd', hrep', hev'⟩ := foldl_stepABPEdge_spec V k hk_lt es Fk ih_vf ih_d hes_prop
      have hes_len : es.length ≤ A.edges.length := List.length_filter_le _ _
      have hrep_tot : (es.foldl (stepABPEdgeFormula V) Fk).repSize ≤
          ((V + 2) * (V + 2) + 2) +
            (k + 1) * (A.edges.length * (2 * ((V + 2) * (V + 2) + 3))) := by
        have hmul_e : es.length * (2 * ((V + 2) * (V + 2) + 3)) ≤
            A.edges.length * (2 * ((V + 2) * (V + 2) + 3)) := Nat.mul_le_mul_right _ hes_len
        have hfk : Fk.repSize ≤ ((V + 2) * (V + 2) + 2) +
            k * (A.edges.length * (2 * ((V + 2) * (V + 2) + 3))) := ih_rep
        rw [Nat.succ_mul k]
        exact le_trans hrep' (by omega)
      refine ⟨hw', hd', hrep_tot, fun φ x => ⟨?_, ?_⟩⟩
      · intro j hj
        obtain ⟨ih_lt, ih_ge⟩ := ih_ev φ x
        obtain ⟨_, hother, htarget⟩ := hev' φ x
        let prev := evalABPVerts A.src A.edges φ x k
        have hprev_len : prev.length = k := evalABPVerts_len_loc A.src A.edges φ x k
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | rfl
        · rw [hother j (Nat.lt_trans hj_lt hk_lt) (by omega), ih_lt j hj_lt]
          dsimp only [evalABPVerts]
          have hleft : (prev ++ [stepABPVal A.src A.edges φ x prev]).getD j 0 = prev.getD j 0 := by
            rw [List.getD, List.getD, List.getElem?_append_left (by rw [hprev_len]; exact hj_lt)]
          exact hleft.symm
        · rw [htarget, ih_ge j (le_refl j) hk_lt]
          dsimp only [evalABPVerts]
          have hsnoc : (prev ++ [stepABPVal A.src A.edges φ x prev]).getD j 0 =
              stepABPVal A.src A.edges φ x prev := by
            rw [List.getD, List.getElem?_append_right (by rw [hprev_len])]
            simp [hprev_len]
          rw [hsnoc]; dsimp only [stepABPVal]
          rw [hprev_len]
          congr 1
          have hmap_eq : (es.map fun e => (Fk.eval φ x).entry [V, e.u] * e.label.eval φ x) =
              (es.map fun e => prev.getD e.u 0 * e.label.eval φ x) := by
            refine List.map_congr_left fun e he => ?_
            rw [ih_lt e.u (hes_prop e he).1]
          rw [hmap_eq]
      · intro j hj1 hj2
        rw [(hev' φ x).2.1 j hj2 (by omega), (ih_ev φ x).2 j (by omega) hj2]

/-- Complete specification of `abpToVectorFreeFormula`: compiles any well-formed `A : ABP R v`
into a polynomial-size vector-free `{*}`-formula of `repSize ≤ 6 * (A.size + 2) ^ 4` computing
`A.evalRing φ x` at valid output entry `[A.numVerts, A.snk]`. -/
theorem abpToVectorFreeFormula_spec {R : Type} [CommRing R] {v : Nat}
    (A : ABP R v) (hwf : A.WellFormed = true) :
    let F := abpToVectorFreeFormula A
    F.IsVectorFree = true ∧
    ValidIdx F.dims [A.numVerts, A.snk] ∧
    F.repSize ≤ 6 * (A.size + 2) ^ 4 ∧
    (∀ {S : Type} [CommRing S] (φ : R →+* S) (x : Fin v → S),
      (F.eval φ x).entry [A.numVerts, A.snk] = A.evalRing φ x) := by
  obtain ⟨hvf, hd, hrep, hev⟩ := abpPrefixFormula_spec A hwf A.numVerts (le_refl _)
  have hwf' := hwf
  simp only [ABP.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf'
  have hsnk : A.snk < A.numVerts := hwf'.1.2
  have hv_out : ValidIdx (abpToVectorFreeFormula A).dims [A.numVerts, A.snk] := by
    have hd_eq : (abpToVectorFreeFormula A).dims = [A.numVerts + 2, A.numVerts + 2] := hd
    rw [hd_eq]; exact ⟨by omega, by omega, trivial⟩
  have hsz_b : (abpToVectorFreeFormula A).repSize ≤ 6 * (A.size + 2) ^ 4 := by
    let S := A.size + 2
    have hV_le : A.numVerts + 2 ≤ S := by dsimp only [S, ABP.size]; omega
    have hV1 : A.numVerts ≤ S := by dsimp only [S, ABP.size]; omega
    have hE1 : A.edges.length ≤ S := by dsimp only [S, ABP.size]; omega
    have hS3 : 3 ≤ S := by dsimp only [S, ABP.size]; omega
    have h3_le_sq : 3 ≤ S * S := by nlinarith
    have hmat_le : (A.numVerts + 2) * (A.numVerts + 2) + 3 ≤ 2 * (S * S) := by
      have h1 : (A.numVerts + 2) * (A.numVerts + 2) ≤ S * S := Nat.mul_le_mul hV_le hV_le
      omega
    have hve_le : A.numVerts * A.edges.length ≤ S * S := Nat.mul_le_mul hV1 hE1
    have hstep_b : ((A.numVerts + 2) * (A.numVerts + 2) + 2) +
        A.numVerts * (A.edges.length * (2 * ((A.numVerts + 2) * (A.numVerts + 2) + 3))) ≤
        2 * (S * S) + (S * S) * (2 * (2 * (S * S))) := by
      have hmul1 : A.numVerts * (A.edges.length * (2 * ((A.numVerts + 2) * (A.numVerts + 2) + 3))) =
          (A.numVerts * A.edges.length) * (2 * ((A.numVerts + 2) * (A.numVerts + 2) + 3)) :=
        (Nat.mul_assoc _ _ _).symm
      rw [hmul1]
      exact Nat.add_le_add (by omega) (Nat.mul_le_mul hve_le (Nat.mul_le_mul_left 2 hmat_le))
    have hpow4 : 2 * (S * S) + (S * S) * (2 * (2 * (S * S))) ≤ 6 * S ^ 4 := by
      have hss : 1 ≤ S * S := by omega
      have h2 : 2 * (S * S) ≤ 2 * (S * S) * (S * S) :=
        Nat.le_mul_of_pos_right _ hss
      have heq : 2 * (S * S) * (S * S) + (S * S) * (2 * (2 * (S * S))) = 6 * S ^ 4 := by ring
      omega
    exact le_trans hrep (le_trans hstep_b hpow4)
  refine ⟨hvf, hv_out, hsz_b, fun φ x => ?_⟩
  exact (hev φ x).1 A.snk hsnk

/-- **`VBP` Embeds into Vector-Free Tensor Formulas (`inVBP_subset_inTensorVectorFree`):**
Every polynomial-size Algebraic Branching Program family is computed at a designated valid entry
by a polynomial-size vector-free `{*}`-formula family. -/
theorem inVBP_subset_inTensorVectorFree {R : Type} [CommRing R]
    {P : PNP.IdealProofSystem.PolyFamily R} (h : InVBP R P) :
    InTensorVectorFree R P := by
  obtain ⟨hV, A, cs, ks, hwf, hsz, hev⟩ := h
  refine ⟨hV, fun n => abpToVectorFreeFormula (A n),
    fun n => [(A n).numVerts, (A n).snk], 6 * (cs + 2) ^ 4, 4 * ks, ?_, ?_, ?_, ?_⟩
  · intro n; exact (abpToVectorFreeFormula_spec (A n) (hwf n)).1
  · intro n; exact (abpToVectorFreeFormula_spec (A n) (hwf n)).2.1
  · intro n
    have hsp := (abpToVectorFreeFormula_spec (A n) (hwf n)).2.2.1
    have hp : 1 ≤ (n + 2) ^ ks := Nat.one_le_pow _ _ (by omega)
    have hAsz : (A n).size + 2 ≤ (cs + 2) * (n + 2) ^ ks := by
      have hn := hsz n; rw [Nat.add_mul]; omega
    calc (abpToVectorFreeFormula (A n)).repSize
        ≤ 6 * ((A n).size + 2) ^ 4 := hsp
      _ ≤ 6 * ((cs + 2) * (n + 2) ^ ks) ^ 4 :=
          Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hAsz 4)
      _ = 6 * (cs + 2) ^ 4 * (n + 2) ^ (4 * ks) := by
          rw [mul_pow, ← pow_mul, Nat.mul_comm ks 4]; ring
  · intro S _ ι n x
    rw [(abpToVectorFreeFormula_spec (A n) (hwf n)).2.2.2 ι x]
    exact hev ι n x

/-- **CDM '13 Theorem 19 (Vector-Free Contraction Dichotomy: `InTensorVectorFree = VP_{ws} = VBP`):**
Over every commutative ring `[CommRing R]`, disallowing `1D` vector contractions collapses
`{*}`-formula expressivity cleanly from Valiant's `InVP R` to `InVPws R = InVBP R`. -/
theorem cdm13_thm_19_vector_free_dichotomy (R : Type) [CommRing R]
    (P : PNP.IdealProofSystem.PolyFamily R) :
    (InTensorVectorFree R P ↔ InVPws R P) ∧
    (InTensorVectorFree R P ↔ InVBP R P) := by
  have h1 : InTensorVectorFree R P → InVPws R P := inTensorVectorFree_subset_inVPws
  have h2 : InVPws R P ↔ InVBP R P := inVPws_iff_inVBP R P
  have h3 : InVBP R P → InTensorVectorFree R P := inVBP_subset_inTensorVectorFree
  exact ⟨⟨h1, fun h => h3 (h2.mp h)⟩, ⟨fun h => h2.mp (h1 h), h3⟩⟩

/-- Choice-free finite `decide` witness verifying zero-blowup `makeTotallyTame` (`maxdim` drops
from `4` to `3` with `rawSize = 19`, `repSize = 29`) and sharpened `Proposition 18`
(`compileVectorFreeEntry` emits `7 ≤ 72` weakly skew, multiplicatively disjoint gates evaluating
to `17` at `(3, 5)`). -/
theorem cdm13_vector_free_and_tameness_decide_witness :
    let v2 : InputTensor Int 2 := ⟨[2], fun _ => .const 1⟩
    let v1 : InputTensor Int 2 := ⟨[1], fun _ => .const 1⟩
    let tA : InputTensor Int 2 :=
      ⟨[2, 1, 2], fun idx => if idx = [0, 0, 0] then .var ⟨0, by decide⟩ else .const 1⟩
    let tB : InputTensor Int 2 :=
      ⟨[2, 1, 2], fun idx => if idx = [0, 0, 0] then .var ⟨1, by decide⟩ else .const 1⟩
    let untamed : GenTensorFormula Int 2 :=
      ((((GenTensorFormula.leaf tA).stdContract (.leaf tB)).stdContract (.leaf v2)).stdContract
        (.leaf v1)).stdContract (.leaf v1) |> fun G => G.stdContract (.leaf v2)
    let tamed := makeTotallyTame untamed
    let x : Fin 2 → Int := fun i => if i.val = 0 then 3 else 5
    let mA : InputTensor Int 2 :=
      ⟨[2, 2], fun idx => if idx = [0, 0] then .var 0 else .const 1⟩
    let mB : InputTensor Int 2 :=
      ⟨[2, 2], fun idx => if idx = [0, 0] then .var 1 else .const 2⟩
    let F_vf := (GenTensorFormula.leaf mA).stdContract (.leaf mB)
    let C_vf := compileVectorFreeEntry F_vf [0, 0]
    let A : ABP Int 2 :=
      { numVerts := 2, src := 0, snk := 1, edges := [{ u := 0, v := 1, label := .var 0 }] }
    let F_abp := abpToVectorFreeFormula A
    (untamed.WellFormed = true ∧ untamed.IsStdFormula = true ∧
      untamed.maxdim = 4 ∧ tamed.maxdim = 3 ∧
      tamed.rawSize = untamed.rawSize ∧ tamed.rawSize = 19 ∧
      tamed.repSize = untamed.repSize ∧ tamed.repSize = 29) ∧
    (F_vf.IsVectorFree = true ∧ dagIsWeaklySkew C_vf = true ∧ dagIsMultDisjoint C_vf = true ∧
      C_vf.size = 7 ∧ C_vf.size ≤ 2 * F_vf.maxOrder ^ 2 * F_vf.rawSize ∧
      C_vf.evalRing (RingHom.id Int) x = 17 ∧
      A.WellFormed = true ∧ F_abp.IsVectorFree = true ∧
      A.evalRing (RingHom.id Int) x = 3 ∧
      (compileVectorFreeEntry F_abp [2, 1]).evalRing (RingHom.id Int) x = 3) := by
  decide

end PNP.CDM13VectorDichotomyCore
