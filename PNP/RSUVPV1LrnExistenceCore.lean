/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RSUVPV1FuncGraphV1

/-!
# Constructive `PV₁` Bit-Length Bounds, Congruence & `lrn` Core (`V¹`)

This module proves polynomial bit-length bounds (`v1_pv1FuncEval_bitLenBound`), output-string
congruence (`v1_pv1FuncEval_outCongr`), base/composition graph existence, and the comprehension
table building blocks needed for bounded recursion on notation (`PV1Func.lrn`) inside `V¹`,
strictly choice-free (`[propext, Quot.sound]`).

## Main Theorems

- `v1_pv1FuncEval_bitLenBound`: proves `bitLen(Z) ≤ polyBound` inside `V¹` from `pv1FuncEval`.
- `v1_pv1FuncEval_outCongr`: proves `binEqForm` extensional uniqueness in `V¹`.
- `v1_pv1FuncEval_exists_base`, `v1_pv1FuncEval_exists_comp`, `v1_compR_tblInit`,
  `v1_compR_tblStep`, and `v1_lrn_innerStep_transport`: constructive building blocks for
  `v1_pv1FuncEval_exists`.
-/

namespace PNP.RSUVIsomorphism

open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderPSpaceExpArith
open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.S12FreeCutElimination
/-! ## Section 1: Constructive `PV₁` Bit-Length Bounds, Congruence & Graph Existence -/

private theorem maxVar_natConstNumTerm' : ∀ n, (natConstNumTerm n).maxVar = 0
  | 0 => rfl
  | n + 1 => by dsimp only [natConstNumTerm, NumTerm.maxVar]; rw [maxVar_natConstNumTerm' n]; rfl

private theorem maxVar_powNumTerm_lt (vj : Nat) : ∀ (d : Nat) (u : NumTerm),
    u.maxVar < vj → (powNumTerm u d).maxVar < vj
  | 0, _, hu => Nat.lt_of_le_of_lt (Nat.zero_le _) hu
  | d + 1, u, hu => by
      dsimp only [powNumTerm, NumTerm.maxVar]
      exact Nat.max_lt.mpr ⟨maxVar_powNumTerm_lt vj d u hu, hu⟩

/-- Variable bound on `polyBoundNumTerm p t` when `t.maxVar < vj`. -/
theorem maxVar_polyBoundNumTerm_lt (p : PolyBound) {t : NumTerm} {vj : Nat}
    (ht : t.maxVar < vj) : (polyBoundNumTerm p t).maxVar < vj := by
  dsimp only [polyBoundNumTerm, NumTerm.maxVar]
  rw [maxVar_natConstNumTerm']
  exact Nat.max_lt.mpr ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) ht,
    maxVar_powNumTerm_lt vj p.deg (.add t .one)
      (by dsimp only [NumTerm.maxVar]; exact Nat.max_lt.mpr ⟨ht, Nat.lt_of_le_of_lt (Nat.zero_le _) ht⟩)⟩

private theorem hasStrVarTerm_natConst_eq_false (Z : Nat) : ∀ n, (natConstNumTerm n).hasStrVar Z = false
  | 0 => rfl
  | n + 1 => by dsimp only [natConstNumTerm, NumTerm.hasStrVar]; rw [hasStrVarTerm_natConst_eq_false Z n]; rfl

private theorem hasStrVarTerm_pow_eq_false (Z : Nat) : ∀ d u,
    u.hasStrVar Z = false → (powNumTerm u d).hasStrVar Z = false
  | 0, _, _ => rfl
  | d + 1, u, hu => by
      dsimp only [powNumTerm, NumTerm.hasStrVar]; rw [hasStrVarTerm_pow_eq_false Z d u hu, hu]; rfl

/-- `polyBoundNumTerm p t` avoids string variable `Z` when `t` does. -/
theorem hasStrVarTerm_polyBound_eq_false (p : PolyBound) {t : NumTerm} {Z : Nat}
    (ht : t.hasStrVar Z = false) : (polyBoundNumTerm p t).hasStrVar Z = false := by
  dsimp only [polyBoundNumTerm, NumTerm.hasStrVar]
  rw [hasStrVarTerm_natConst_eq_false, hasStrVarTerm_pow_eq_false _ _ _
    (by dsimp only [NumTerm.hasStrVar]; rw [ht]; rfl)]; rfl

/-- `sumInputLens vs` avoids string variable `Z` when every `vs i ≠ Z`. -/
theorem hasStrVarTerm_sumInputLens_eq_false {Z : Nat} : ∀ {k : Nat} (vs : Fin k → Nat),
    (∀ i, vs i ≠ Z) → (sumInputLens vs).hasStrVar Z = false
  | 0, _, _ => rfl
  | _ + 1, vs, h => by
      dsimp only [sumInputLens, NumTerm.hasStrVar]
      rw [decide_eq_false (h 0), hasStrVarTerm_sumInputLens_eq_false (fun j => vs j.succ) (fun j => h j.succ)]; rfl

private theorem hasStrVarTerm_s11CodeLenBound_eq_false {Z k : Nat} (sm : Fin k → Nat)
    (h : ∀ i, sm i ≠ Z) : ∀ c : S11Code k, (s11CodeLenBound sm c).hasStrVar Z = false
  | .cvar i => by dsimp only [s11CodeLenBound, NumTerm.hasStrVar]; exact decide_eq_false (h i)
  | .zero | .one | .two => rfl
  | .s0 c | .s1 c => by
      dsimp only [s11CodeLenBound, NumTerm.hasStrVar]
      rw [hasStrVarTerm_s11CodeLenBound_eq_false sm h c]; rfl
  | .half c => hasStrVarTerm_s11CodeLenBound_eq_false sm h c
  | .smash c₁ c₂ => by
      dsimp only [s11CodeLenBound, NumTerm.hasStrVar]
      rw [hasStrVarTerm_s11CodeLenBound_eq_false sm h c₁, hasStrVarTerm_s11CodeLenBound_eq_false sm h c₂]; rfl

private theorem hasStrVarS0_s11CodeBitForm_eq_false {Z k : Nat} (sm : Fin k → Nat)
    (h : ∀ i, sm i ≠ Z) : ∀ (c : S11Code k) (tIdx : NumTerm) (nB : Nat),
      tIdx.hasStrVar Z = false → (s11CodeBitForm sm c tIdx nB).hasStrVar Z = false := by
  intro c tIdx nB ht
  induction c generalizing tIdx nB with
  | cvar i => dsimp only [s11CodeBitForm, SigmaB0Form.hasStrVar]; rw [ht, decide_eq_false (h i)]; rfl
  | zero => rfl
  | one | two => dsimp only [s11CodeBitForm, SigmaB0Form.hasStrVar]; rw [ht]; rfl
  | s0 c ih | s1 c ih =>
      dsimp only [s11CodeBitForm, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
      rw [ht, ih (.var nB) (nB + 1) rfl]; rfl
  | half c ih => exact ih (.add tIdx .one) nB (by dsimp only [NumTerm.hasStrVar]; rw [ht]; rfl)
  | smash c₁ c₂ ih1 ih2 =>
      dsimp only [s11CodeBitForm, maxBitLenPredForm, SigmaB0Form.imp,
        SigmaB0Form.iff, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
      rw [hasStrVarTerm_s11CodeLenBound_eq_false sm h c₁,
        hasStrVarTerm_s11CodeLenBound_eq_false sm h c₂, ht,
        ih1 (.var (nB + 2)) (nB + 4) rfl, ih1 (.var (nB + 2 + 1)) (nB + 4) rfl,
        ih2 (.var (nB + 2)) (nB + 4) rfl, ih2 (.var (nB + 2 + 1)) (nB + 4) rfl]; rfl

private theorem hasStrVarS0_binForms_eq_false {Z : Nat} (A B nB : Nat) (hA : A ≠ Z) (hB : B ≠ Z) :
    (binEqForm A B nB).hasStrVar Z = false ∧ (binLeForm A B nB).hasStrVar Z = false ∧
    (binZeroForm A nB).hasStrVar Z = false := by
  dsimp only [binLeForm, binEqForm, binZeroForm, SigmaB0Form.iff, SigmaB0Form.imp,
    SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  rw [decide_eq_false hA, decide_eq_false hB]; exact ⟨rfl, rfl, rfl⟩

private theorem le_maxPolyFin {m : Nat} (ps : Fin m → PolyBound) (i : Fin m) (x : Nat) :
    (ps i).eval x ≤ (maxPolyFin ps).eval x := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
      cases i using Fin.cases with
      | zero => exact PolyBound.le_eval_max_left _ _ x
      | succ j =>
          dsimp only [maxPolyFin]
          exact Nat.le_trans (ih (fun r => ps r.succ) j) (PolyBound.le_eval_max_right _ _ x)

private theorem hasBitLenLeForm_mono {Γ Δ : List SOForm} {X vj : Nat} {t₁ t₂ : NumTerm}
    (ht1 : t₁.maxVar < vj) (ht2 : t₂.maxVar < vj)
    (hle : ∀ (ρ : Nat → Nat) (σ : Nat → Word), t₁.eval ρ σ ≤ t₂.eval ρ σ) :
    V1SOProof (.s0 (hasBitLenLeForm X t₁ vj) :: Γ) (.s0 (hasBitLenLeForm X t₂ vj) :: Δ) :=
  .weaken
    (fun _ m => (List.mem_cons.mp m).elim (· ▸ List.mem_cons_self) fun m0 => False.elim (List.not_mem_nil m0))
    (fun _ m => (List.mem_cons.mp m).elim (· ▸ List.mem_cons_self) fun m0 => False.elim (List.not_mem_nil m0))
    (v1_s0_1 (Γ := [hasBitLenLeForm X t₁ vj]) (d := hasBitLenLeForm X t₂ vj) fun ρ σ hall => by
      have h1 := hall _ List.mem_cons_self
      rw [sat_hasBitLenLeForm ht1, decide_eq_true_eq] at h1
      rw [sat_hasBitLenLeForm ht2, decide_eq_true_eq]
      exact Nat.le_trans h1 (hle ρ σ))

private theorem maxBitLen_le_of_bound {k : Nat} (xs : Fin k → Nat) (B : Nat)
    (h : ∀ i : Fin k, bitLen (xs i) ≤ B) : maxBitLen xs ≤ B := by
  induction k with
  | zero => exact Nat.zero_le B
  | succ k ih =>
      dsimp only [maxBitLen]
      exact Nat.max_le.mpr ⟨h 0, ih (fun j => xs j.succ) (fun j => h j.succ)⟩

private theorem renameFreeStrSO_bindCompArgs {k m : Nat} (g : PV1Func false m) (hs : Fin m → PV1Func false k)
    (iv : Fin k → Nat) (ov nB sB W Z : Nat) :
    ∀ (rem idx : Nat) (midVars : Fin m → Nat),
      rem + idx ≤ m →
      (W < sB + idx ∨ sB + m + max (pv1StrSpan g) (finMaxNat fun j => pv1StrSpan (hs j)) ≤ W) →
      (∀ i, iv i ≠ W) → ov ≠ W →
      renameFreeStrSO W Z
        (bindCompArgs m (fun i V => pv1FuncEval (hs i) iv V nB (sB + m))
          (fun i => polyBoundNumTerm (lenPoly (hs i)) (sumInputLens iv))
          (pv1FuncEval g midVars ov nB (sB + m)) sB rem idx) =
      bindCompArgs m (fun i V => pv1FuncEval (hs i) iv V nB (sB + m))
        (fun i => polyBoundNumTerm (lenPoly (hs i)) (sumInputLens iv))
        (pv1FuncEval g (fun j => if midVars j = W then Z else midVars j) ov nB (sB + m))
        sB rem idx
  | 0, idx, midVars, _, hW, _, hov => by
      dsimp only [bindCompArgs]
      have hWg : W < sB + m ∨ sB + m + pv1StrSpan g ≤ W :=
        hW.elim (fun h => Or.inl (by omega))
          (fun h => Or.inr (by have := Nat.le_max_left (pv1StrSpan g) (finMaxNat fun j => pv1StrSpan (hs j)); omega))
      rw [renameFreeStrSO_pv1FuncEval W Z g midVars ov nB (sB + m) hWg]
      simp only [hov, ↓reduceIte]
  | rem + 1, idx, midVars, hle, hW, hWin, hov => by
      have hlt : idx < m := by omega
      dsimp only [bindCompArgs]; simp only [hlt, ↓reduceDIte, renameFreeStrSO]
      have hne : sB + idx ≠ W := hW.elim (fun h => by omega) (fun h => by omega)
      have hren_t : renameStrTerm W Z (polyBoundNumTerm (lenPoly (hs ⟨idx, hlt⟩)) (sumInputLens iv)) =
          polyBoundNumTerm (lenPoly (hs ⟨idx, hlt⟩)) (sumInputLens iv) :=
        renameStrTerm_unused _ (hasStrVarTerm_polyBound_eq_false _ (hasStrVarTerm_sumInputLens_eq_false iv hWin))
      have hfin : (fun j => if iv j = W then Z else iv j) = iv :=
        funext fun j => by simp only [hWin j, ↓reduceIte]
      have hWh : W < sB + m ∨ sB + m + pv1StrSpan (hs ⟨idx, hlt⟩) ≤ W :=
        hW.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by
          have := Nat.le_trans (le_finMaxNat (fun j => pv1StrSpan (hs j)) ⟨idx, hlt⟩)
            (Nat.le_max_right (pv1StrSpan g) _); omega))
      have hren_h := renameFreeStrSO_pv1FuncEval W Z (hs ⟨idx, hlt⟩) iv (sB + idx) nB (sB + m) hWh
      rw [hfin] at hren_h; simp only [hne, ↓reduceIte] at hren_h
      have hren_rest := renameFreeStrSO_bindCompArgs g hs iv ov nB sB W Z rem (idx + 1) midVars
        (by omega) (hW.elim (fun h => Or.inl (by omega)) Or.inr) hWin hov
      simp only [hne, ↓reduceIte, hren_t, hren_h, hren_rest]

private theorem renameFreeStrSO_bindCompArgs_ov {k m : Nat} (g : PV1Func false m)
    (hs : Fin m → PV1Func false k) (iv : Fin k → Nat) (ov ovNew nB sB : Nat) :
    ∀ (rem idx : Nat) (midVars : Fin m → Nat),
      rem + idx ≤ m →
      sB + m + max (pv1StrSpan g) (finMaxNat fun j => pv1StrSpan (hs j)) ≤ ov →
      (∀ i, iv i ≠ ov) → (∀ j, midVars j ≠ ov) →
      renameFreeStrSO ov ovNew
        (bindCompArgs m (fun i V => pv1FuncEval (hs i) iv V nB (sB + m))
          (fun i => polyBoundNumTerm (lenPoly (hs i)) (sumInputLens iv))
          (pv1FuncEval g midVars ov nB (sB + m)) sB rem idx) =
      bindCompArgs m (fun i V => pv1FuncEval (hs i) iv V nB (sB + m))
        (fun i => polyBoundNumTerm (lenPoly (hs i)) (sumInputLens iv))
        (pv1FuncEval g midVars ovNew nB (sB + m)) sB rem idx
  | 0, idx, midVars, _, hov, _, hmid => by
      dsimp only [bindCompArgs]
      have hov_g : ov < sB + m ∨ sB + m + pv1StrSpan g ≤ ov :=
        Or.inr (by have := Nat.le_max_left (pv1StrSpan g) (finMaxNat fun j => pv1StrSpan (hs j)); omega)
      rw [renameFreeStrSO_pv1FuncEval ov ovNew g midVars ov nB (sB + m) hov_g]
      have hfin : (fun j => if midVars j = ov then ovNew else midVars j) = midVars :=
        funext fun j => by simp only [hmid j, ↓reduceIte]
      rw [hfin]; simp only [↓reduceIte]
  | rem + 1, idx, midVars, hle, hov, hiv, hmid => by
      have hlt : idx < m := by omega
      dsimp only [bindCompArgs]; simp only [hlt, ↓reduceDIte, renameFreeStrSO]
      have hne : sB + idx ≠ ov := by omega
      have hren_t : renameStrTerm ov ovNew (polyBoundNumTerm (lenPoly (hs ⟨idx, hlt⟩)) (sumInputLens iv)) =
          polyBoundNumTerm (lenPoly (hs ⟨idx, hlt⟩)) (sumInputLens iv) :=
        renameStrTerm_unused _
          (hasStrVarTerm_polyBound_eq_false _ (hasStrVarTerm_sumInputLens_eq_false iv hiv))
      have hfin : (fun j => if iv j = ov then ovNew else iv j) = iv :=
        funext fun j => by simp only [hiv j, ↓reduceIte]
      have hov_h : ov < sB + m ∨ sB + m + pv1StrSpan (hs ⟨idx, hlt⟩) ≤ ov :=
        Or.inr (by
          have := Nat.le_trans (le_finMaxNat (fun j => pv1StrSpan (hs j)) ⟨idx, hlt⟩)
            (Nat.le_max_right (pv1StrSpan g) _); omega)
      have hren_h := renameFreeStrSO_pv1FuncEval ov ovNew (hs ⟨idx, hlt⟩) iv (sB + idx) nB (sB + m) hov_h
      rw [hfin] at hren_h; simp only [hne, ↓reduceIte] at hren_h
      have hren_rest := renameFreeStrSO_bindCompArgs_ov g hs iv ov ovNew nB sB rem (idx + 1) midVars
        (by omega) hov hiv hmid
      simp only [hne, ↓reduceIte, hren_t, hren_h, hren_rest]

private theorem v1_pv1FuncEval_bitLenBound_base {k : Nat} (f : PV1Func false k)
    (inVars : Fin k → Nat) (outVar nBase sBase vj : Nat) (tB : NumTerm) {Γ Δ : List SOForm}
    (baseS0 : SigmaB0Form) (hpe : ∀ sX, pv1FuncEval f inVars outVar nBase sX = .s0 baseS0)
    (hp : 0 < nBase) (hvj : tB.maxVar < vj)
    (hΓ : ∀ i : Fin k, .s0 (hasBitLenLeForm (inVars i) tB vj) ∈ Γ) :
    V1SOProof (pv1FuncEval f inVars outVar nBase sBase :: Γ)
      (.s0 (hasBitLenLeForm outVar (polyBoundNumTerm (lenPoly f) tB) vj) :: Δ) := by
  have ht_pb : (polyBoundNumTerm (lenPoly f) tB).maxVar < vj := maxVar_polyBoundNumTerm_lt _ hvj
  let Γb := baseS0 :: (List.finRange k).map (fun i => hasBitLenLeForm (inVars i) tB vj)
  have hvalid := v1_s0_1 (Γ := Γb) (d := hasBitLenLeForm outVar (polyBoundNumTerm (lenPoly f) tB) vj)
    fun ρ σ hall => by
      let sBig := max outVar (finMaxNat inVars) + 1
      have hsat_f : SOSat ρ σ (pv1FuncEval f inVars outVar nBase sBig) := by
        rw [hpe sBig]; exact hall _ List.mem_cons_self
      rw [pv1FuncEval_sat_iff f inVars outVar nBase sBig ρ σ hp
        (fun i => Nat.lt_succ_of_le (Nat.le_trans (le_finMaxNat inVars i) (Nat.le_max_right _ _)))
        (Nat.lt_succ_of_le (Nat.le_max_left _ _))] at hsat_f
      rw [sat_hasBitLenLeForm ht_pb, decide_eq_true_eq, eval_polyBoundNumTerm, hsat_f]
      refine Nat.le_trans (pv1_poly_bitLen f _) ((lenPoly f).eval_mono (maxBitLen_le_of_bound _ _ fun i => ?_))
      have hi := hall (hasBitLenLeForm (inVars i) tB vj)
        (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
      rw [sat_hasBitLenLeForm hvj, decide_eq_true_eq] at hi; exact hi
  refine .weaken (fun g mg => ?_) (fun d md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
    (fun m => False.elim (List.not_mem_nil m))) hvalid
  dsimp only [Γb, List.map_cons, List.map_map] at mg
  rcases List.mem_cons.mp mg with rfl | m1
  · rw [← hpe sBase]; exact List.mem_cons_self
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp m1
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    exact List.mem_cons_of_mem _ (hΓ i)

private theorem v1_pv1FuncEval_bitLenBound_comp {m k : Nat} (g : PV1Func false m)
    (hs : Fin m → PV1Func false k) (inVars : Fin k → Nat) (outVar nBase sBase vj : Nat) (tB : NumTerm)
    {Γ Δ : List SOForm} (_hp : 0 < nBase) (hvj : tB.maxVar < vj)
    (hIn : ∀ i, inVars i < sBase ∨ sBase + pv1StrSpan (.comp g hs) ≤ inVars i)
    (ho : outVar < sBase ∨ sBase + pv1StrSpan (.comp g hs) ≤ outVar)
    (htB_str : ∀ Z, sBase ≤ Z → Z < sBase + pv1StrSpan (.comp g hs) → tB.hasStrVar Z = false)
    (hΓ : ∀ i : Fin k, .s0 (hasBitLenLeForm (inVars i) tB vj) ∈ Γ)
    (ihg : ∀ (mid : Fin m → Nat) {Γg Δg : List SOForm},
      (∀ i, mid i < sBase + m ∨ sBase + m + pv1StrSpan g ≤ mid i) →
      (outVar < sBase + m ∨ sBase + m + pv1StrSpan g ≤ outVar) →
      (∀ Z, sBase + m ≤ Z → Z < sBase + m + pv1StrSpan g →
        (polyBoundNumTerm (maxPolyFin fun j => lenPoly (hs j)) tB).hasStrVar Z = false) →
      (∀ j : Fin m, .s0 (hasBitLenLeForm (mid j)
        (polyBoundNumTerm (maxPolyFin fun r => lenPoly (hs r)) tB) vj) ∈ Γg) →
      V1SOProof (pv1FuncEval g mid outVar nBase (sBase + m) :: Γg)
        (.s0 (hasBitLenLeForm outVar
          (polyBoundNumTerm (lenPoly g) (polyBoundNumTerm (maxPolyFin fun r => lenPoly (hs r)) tB)) vj) :: Δg))
    (ihs : ∀ (i : Fin m) (Z : Nat) {Γi Δi : List SOForm},
      (Z < sBase + m ∨ sBase + m + pv1StrSpan (hs i) ≤ Z) →
      (∀ j : Fin k, .s0 (hasBitLenLeForm (inVars j) tB vj) ∈ Γi) →
      V1SOProof (pv1FuncEval (hs i) inVars Z nBase (sBase + m) :: Γi)
        (.s0 (hasBitLenLeForm Z (polyBoundNumTerm (lenPoly (hs i)) tB) vj) :: Δi)) :
    V1SOProof (pv1FuncEval (.comp g hs) inVars outVar nBase sBase :: Γ)
      (.s0 (hasBitLenLeForm outVar (polyBoundNumTerm (lenPoly (.comp g hs)) tB) vj) :: Δ) := by
  let pMax := maxPolyFin fun r => lenPoly (hs r)
  let tMid := polyBoundNumTerm pMax tB
  have htMid_mv : tMid.maxVar < vj := maxVar_polyBoundNumTerm_lt pMax hvj
  have htComp_mv : (polyBoundNumTerm (lenPoly (.comp g hs)) tB).maxVar < vj := maxVar_polyBoundNumTerm_lt _ hvj
  have htGMid_mv : (polyBoundNumTerm (lenPoly g) tMid).maxVar < vj := maxVar_polyBoundNumTerm_lt _ htMid_mv
  have hrec : ∀ (rem idx : Nat) (mid : Fin m → Nat) (Γacc : List SOForm),
      rem + idx = m →
      (∀ j : Fin m, j.val < idx → sBase + m + pv1StrSpan g ≤ mid j) →
      (∀ j : Fin m, idx ≤ j.val → mid j = sBase + j.val) →
      (∀ j : Fin m, j.val < idx → .s0 (hasBitLenLeForm (mid j) tMid vj) ∈ Γacc) →
      V1SOProof
        (bindCompArgs m (fun i W => pv1FuncEval (hs i) inVars W nBase (sBase + m))
          (fun i => polyBoundNumTerm (lenPoly (hs i)) (sumInputLens inVars))
          (pv1FuncEval g mid outVar nBase (sBase + m)) sBase rem idx :: Γ ++ Γacc)
        (.s0 (hasBitLenLeForm outVar (polyBoundNumTerm (lenPoly (.comp g hs)) tB) vj) :: Δ) := by
    intro rem; induction rem with
    | zero =>
        intro idx mid Γacc hsum hm_ok _ hm_acc
        dsimp only [bindCompArgs]
        have hpg := ihg mid (Γg := Γ ++ Γacc) (Δg := [])
          (fun j => Or.inr (hm_ok j (by omega)))
          (ho.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by dsimp only [pv1StrSpan] at h; omega)))
          (fun Z hZ1 hZ2 => hasStrVarTerm_polyBound_eq_false pMax
            (htB_str Z (by omega) (by dsimp only [pv1StrSpan]; omega)))
          (fun j => List.mem_append_right _ (hm_acc j (by omega)))
        refine v1_cut1L (SOForm.s0 (hasBitLenLeForm outVar (polyBoundNumTerm (lenPoly g) tMid) vj)) hpg ?_
        exact hasBitLenLeForm_mono htGMid_mv htComp_mv fun ρ σ => by
          rw [eval_polyBoundNumTerm, eval_polyBoundNumTerm, eval_polyBoundNumTerm]
          exact PolyBound.le_eval_comp _ _ _
    | succ rem ih =>
        intro idx mid Γacc hsum hm_ok hm_eq hm_acc
        have hlt : idx < m := by omega
        dsimp only [bindCompArgs]; simp only [hlt, ↓reduceDIte]
        let fl := max (sBase + pv1StrSpan (.comp g hs))
          (max (maxStrList Γ) (max (maxStrList Δ) (max (maxStrList Γacc)
            (max outVar (finMaxNat inVars)))))
        refine v1_exStrL_any fl fun Z hZ_fl _ => ?_
        refine v1_wSwapL (.andL ?_)
        have hZ_lt : sBase + pv1StrSpan (.comp g hs) < Z :=
          Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hZ_fl
        have hZ_span : sBase + m + max (pv1StrSpan g) (pv1StrSpan (hs ⟨idx, hlt⟩)) < Z := by
          have hi := le_finMaxNat (fun j => pv1StrSpan (hs j)) ⟨idx, hlt⟩
          dsimp only [pv1StrSpan] at hZ_lt; omega
        have hZ_g : sBase + m + pv1StrSpan g ≤ Z := Nat.le_of_lt (Nat.lt_of_le_of_lt
          (Nat.add_le_add_left (Nat.le_max_left _ _) _) hZ_span)
        have hZ_hs : sBase + m + pv1StrSpan (hs ⟨idx, hlt⟩) ≤ Z := Nat.le_of_lt (Nat.lt_of_le_of_lt
          (Nat.add_le_add_left (Nat.le_max_right _ _) _) hZ_span)
        have hW_in : ∀ i, inVars i ≠ sBase + idx := fun i =>
          (hIn i).elim (fun h => by omega) (fun h => by dsimp only [pv1StrSpan] at h; omega)
        have hW_ov : outVar ≠ sBase + idx :=
          ho.elim (fun h => by omega) (fun h => by dsimp only [pv1StrSpan] at h; omega)
        have hren_h := renameFreeStrSO_pv1FuncEval (sBase + idx) Z (hs ⟨idx, hlt⟩) inVars (sBase + idx)
          nBase (sBase + m) (Or.inl (by omega))
        have hfin_in : (fun i => if inVars i = sBase + idx then Z else inVars i) = inVars :=
          funext fun i => by simp only [hW_in i, ↓reduceIte]
        rw [hfin_in] at hren_h; simp only [↓reduceIte] at hren_h
        rw [hren_h, renameFreeStrSO_bindCompArgs g hs inVars outVar nBase sBase (sBase + idx) Z
          rem (idx + 1) mid (by omega) (by omega) hW_in hW_ov]
        let mid' : Fin m → Nat := fun j => if mid j = sBase + idx then Z else mid j
        have ht_i_mv := maxVar_polyBoundNumTerm_lt (lenPoly (hs ⟨idx, hlt⟩)) hvj
        have hbound_mid : V1SOProof
            (pv1FuncEval (hs ⟨idx, hlt⟩) inVars Z nBase (sBase + m) :: Γ ++ Γacc)
            [.s0 (hasBitLenLeForm Z tMid vj)] :=
          v1_cut1L
            (SOForm.s0 (hasBitLenLeForm Z (polyBoundNumTerm (lenPoly (hs ⟨idx, hlt⟩)) tB) vj))
            (ihs ⟨idx, hlt⟩ Z (Δi := []) (Or.inr hZ_hs) fun j => List.mem_append_left _ (hΓ j))
            (hasBitLenLeForm_mono ht_i_mv htMid_mv fun ρ σ => by
              rw [eval_polyBoundNumTerm, eval_polyBoundNumTerm]
              exact le_maxPolyFin (fun r => lenPoly (hs r)) ⟨idx, hlt⟩ _)
        refine v1_cut1L (SOForm.s0 (hasBitLenLeForm Z tMid vj))
          (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
              fun m' => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m')))
            (fun _ m' => m') hbound_mid) ?_
        have hnext := ih (idx + 1) mid' (.s0 (hasBitLenLeForm Z tMid vj) :: Γacc) (by omega)
          (fun j hj => by
            dsimp only [mid']
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | heq
            · have hge := hm_ok j hj'
              rw [ite_eq_right fun e => by omega]; exact hge
            · rw [hm_eq j (Nat.le_of_eq heq.symm), heq]; simp only [↓reduceIte]; exact hZ_g)
          (fun j hj => by
            dsimp only [mid']; rw [hm_eq j (by omega)]
            exact ite_eq_right fun e => by omega)
          (fun j hj => by
            dsimp only [mid']
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | heq
            · have hge := hm_ok j hj'
              rw [ite_eq_right fun e => by omega]; exact List.mem_cons_of_mem _ (hm_acc j hj')
            · rw [hm_eq j (Nat.le_of_eq heq.symm), heq]; simp only [↓reduceIte]; exact List.mem_cons_self)
        exact .weaken (fun _ mg => by
            rcases List.mem_cons.mp mg with rfl | m1
            · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
            · rcases List.mem_append.mp m1 with mΓ | mAcc
              · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
                  (List.mem_append_left Γacc mΓ))))
              · rcases List.mem_cons.mp mAcc with rfl | mAcc'
                · exact List.Mem.head _
                · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
                    (List.mem_append_right Γ mAcc')))))
          (fun _ m' => m') hnext
  have hfin := hrec m 0 (fun j => sBase + j.val) [] (Nat.add_zero m)
    (fun _ h => absurd h (Nat.not_lt_zero _)) (fun _ _ => rfl)
    (fun _ h => absurd h (Nat.not_lt_zero _))
  rwa [List.append_nil] at hfin

private theorem v1_pv1FuncEval_bitLenBound_lrn {k : Nat} (base : PV1Func false k)
    (step0 step1 : PV1Func false (k + 2)) (bound : PV1Func false (k + 1))
    (inVars : Fin (k + 1) → Nat) (outVar nBase sBase vj : Nat) (tB : NumTerm) {Γ Δ : List SOForm}
    (hp : 0 < nBase) (hvj : tB.maxVar < vj)
    (hIn : ∀ i, inVars i < sBase ∨ sBase + pv1StrSpan (.lrn base step0 step1 bound) ≤ inVars i)
    (ho : outVar < sBase ∨ sBase + pv1StrSpan (.lrn base step0 step1 bound) ≤ outVar)
    (_htB_str : ∀ Z, sBase ≤ Z → Z < sBase + pv1StrSpan (.lrn base step0 step1 bound) → tB.hasStrVar Z = false)
    (hΓ : ∀ i : Fin (k + 1), .s0 (hasBitLenLeForm (inVars i) tB vj) ∈ Γ)
    (ih_base : ∀ {Z0 : Nat} {Γb Δb : List SOForm},
      (Z0 < sBase + 8 ∨ sBase + 8 + pv1StrSpan base ≤ Z0) →
      (∀ j : Fin k, .s0 (hasBitLenLeForm (inVars j.succ) tB vj) ∈ Γb) →
      V1SOProof (pv1FuncEval base (fun j => inVars j.succ) Z0 (nBase + 6) (sBase + 8) :: Γb)
        (.s0 (hasBitLenLeForm Z0 (polyBoundNumTerm (lenPoly base) tB) vj) :: Δb))
    (ih_bound : ∀ {Zc ZB : Nat} {Γb Δb : List SOForm},
      (Zc < sBase + 8 ∨ sBase + 8 + pv1StrSpan bound ≤ Zc) →
      (ZB < sBase + 8 ∨ sBase + 8 + pv1StrSpan bound ≤ ZB) →
      .s0 (hasBitLenLeForm Zc tB vj) ∈ Γb →
      (∀ j : Fin k, .s0 (hasBitLenLeForm (inVars j.succ) tB vj) ∈ Γb) →
      V1SOProof (pv1FuncEval bound (Fin.cases Zc fun j => inVars j.succ) ZB (nBase + 6) (sBase + 8) :: Γb)
        (.s0 (hasBitLenLeForm ZB (polyBoundNumTerm (lenPoly bound) tB) vj) :: Δb)) :
    V1SOProof (pv1FuncEval (.lrn base step0 step1 bound) inVars outVar nBase sBase :: Γ)
      (.s0 (hasBitLenLeForm outVar (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) tB) vj) :: Δ) := by
  dsimp only [pv1FuncEval]
  let span := pv1StrSpan (.lrn base step0 step1 bound)
  let tM := sumInputLens inVars
  let tW := NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) tM) .one
  let eb := pv1FuncEval base (fun j => inVars j.succ) (sBase + 1) (nBase + 6) (sBase + 8)
  let ebnd := pv1FuncEval bound (Fin.cases (sBase + 3) fun j => inVars j.succ) (sBase + 6) (nBase + 6) (sBase + 8)
  let est0 := pv1FuncEval step0 (Fin.cases (sBase + 3) (Fin.cases (sBase + 4) fun j => inVars j.succ))
    (sBase + 7) (nBase + 6) (sBase + 8)
  let est1 := pv1FuncEval step1 (Fin.cases (sBase + 3) (Fin.cases (sBase + 4) fun j => inVars j.succ))
    (sBase + 7) (nBase + 6) (sBase + 8)
  let stB := lrnStepBodyForm (inVars 0) sBase tM tW (lenPoly bound) (lenPoly step0) (lenPoly step1)
    nBase sBase ebnd est0 est1
  have htM_mv : tM.maxVar = 0 := maxVar_sumInputLens inVars
  have htW_mv : tW.maxVar = 0 := by dsimp only [tW, NumTerm.maxVar]; rw [maxVar_polyBoundNumTerm _ _ htM_mv]; rfl
  have hGoal_mv : (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) tB).maxVar < vj :=
    maxVar_polyBoundNumTerm_lt _ hvj
  have htBase_mv : (polyBoundNumTerm (lenPoly base) tB).maxVar < vj := maxVar_polyBoundNumTerm_lt _ hvj
  have htBnd_mv : (polyBoundNumTerm (lenPoly bound) tB).maxVar < vj := maxVar_polyBoundNumTerm_lt _ hvj
  have hfl_st := maxVars_lrnStepBodyForm_ge (inVars 0) sBase tM tW (lenPoly bound) (lenPoly step0)
    (lenPoly step1) nBase sBase ebnd est0 est1
  let flY := max (nBase + 6) (max vj (max (maxNumVarSO eb) (max (maxNumVarSO stB)
    (max (maxNumList Γ) (maxNumList Δ)))))
  refine v1_bExL_any flY fun yL hyL _ => ?_
  dsimp only [substNumSO, NumTerm.substNum]; refine v1_wSwapL (.andL (v1_wSwapL ?_))
  let flZT := max (sBase + span) (max (maxStrVarSO eb) (max (maxStrVarSO stB)
    (max (maxStrList Γ) (max (maxStrList Δ) (max outVar (finMaxNat inVars))))))
  refine v1_exStrL_any flZT fun ZT hZT _ => ?_
  change V1SOProof (_ :: applyOps [.inr (sBase, ZT), .inl (nBase, .var yL)]
    (lrnTableBodyForm (inVars 0) outVar tM tW (lenPoly bound) (lenPoly step0) (lenPoly step1)
      nBase sBase eb ebnd est0 est1) :: _) _
  dsimp only [lrnTableBodyForm]; rw [applyOps_and, applyOps_and]
  refine v1_wSwapL (.andL (v1_wSwapL (.andL ?_)))
  have hZT_s : sBase + span < ZT := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hZT
  have hZT_eb : maxStrVarSO eb < ZT := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _)
    (Nat.le_max_right _ _)) hZT
  have hZT_st : maxStrVarSO stB < ZT := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _)
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) hZT
  have hyL_nb : nBase + 4 < yL := Nat.lt_of_lt_of_le (by omega : nBase + 4 < nBase + 6)
    (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_of_lt hyL))
  have hyL_eb : maxNumVarSO eb < yL := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _)
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) hyL
  have hyL_st : maxNumVarSO stB < yL := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _)
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))) hyL
  refine v1_focusL (v1_lrn_rowFin_elim base step0 step1 bound inVars outVar nBase sBase yL ZT hp
    (by omega) hZT_s hIn ho fun ZR => ?_) (List.Mem.tail _ (List.Mem.head _))
  let flYp := max flY (max yL (maxNumVarSO (applyOps [.inr (sBase, ZT), .inl (nBase, .var yL)] stB))) + 1
  refine v1_cut1L (.or (.s0 (.eq (.var yL) .zero)) (.bEx flYp (.var yL) (.s0 (.eq (.add (.var flYp) .one) (.var yL)))))
    (v1_pred_exists flYp (.var yL) (by dsimp only [NumTerm.maxVar]; omega)) ?_
  refine .orL ?_ ?_
  · refine v1_focusL (v1_lrn_row0_elim base step0 step1 bound inVars nBase sBase yL ZT hp hyL_eb hZT_eb
        hZT_s hIn fun Z0 hZ0_sp _ => ?_) (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail))
    have hZ0_b : sBase + 8 + pv1StrSpan base ≤ Z0 := by
      dsimp only [pv1StrSpan] at hZ0_sp; omega
    have hb0 := ih_base (Z0 := Z0) (Γb := [.s0 (.eq (.var yL) .zero), .s0 (.eq (.len Z0) tW),
        .s0 (lrnRowCopyForm (nBase + 3) Z0 ZT tW .zero), .s0 (.eq (.len ZR) tW),
        .s0 (lrnRowCopyForm (nBase + 3) ZR ZT tW (.var yL)), .s0 (binEqForm outVar ZR (nBase + 4))] ++ Γ) (Δb := [])
      (Or.inr hZ0_b) (fun j => List.mem_append_right _ (hΓ j.succ))
    refine v1_cut1L (.s0 (hasBitLenLeForm Z0 (polyBoundNumTerm (lenPoly base) tB) vj))
      (.weaken (fun _ mg => by
          rcases List.mem_cons.mp mg with rfl | m1
          · repeat (first | exact List.Mem.head _ | apply List.Mem.tail)
          · rcases List.mem_append.mp m1 with mL | mR
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at mL
              rcases mL with rfl | rfl | rfl | rfl | rfl | rfl <;>
                repeat (first | exact List.Mem.head _ | apply List.Mem.tail)
            · repeat (first | exact mR | apply List.Mem.tail)) (fun _ m => m) hb0) ?_
    refine .weaken
      (fun _ mg => by
        obtain ⟨g, mg', rfl⟩ := List.mem_map.mp mg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mg'
        rcases mg' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          repeat (first | exact List.Mem.head _ | apply List.Mem.tail))
      (fun _ m => (List.mem_cons.mp m).elim (· ▸ List.mem_cons_self) fun m0 => False.elim (List.not_mem_nil m0))
      (v1_s0_1 (Γ := [hasBitLenLeForm Z0 (polyBoundNumTerm (lenPoly base) tB) vj,
        .eq (.var yL) .zero, .eq (.len Z0) tW, lrnRowCopyForm (nBase + 3) Z0 ZT tW .zero,
        .eq (.len ZR) tW, lrnRowCopyForm (nBase + 3) ZR ZT tW (.var yL), binEqForm outVar ZR (nBase + 4)])
        (d := hasBitLenLeForm outVar (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) tB) vj)
        fun ρ σ hall => by
          simp only [List.mem_cons, forall_eq_or_imp, List.not_mem_nil, false_implies] at hall
          obtain ⟨hb_z0, hy0, hl0, hc0, hlr, hcr, heq_or, _⟩ := hall
          rw [sat_hasBitLenLeForm htBase_mv, decide_eq_true_eq, eval_polyBoundNumTerm] at hb_z0
          dsimp only [satSigmaB0] at hy0 hl0 hlr
          rw [decide_eq_true_eq] at hy0 hl0 hlr
          dsimp only [NumTerm.eval, NumTerm.evalLen] at hy0 hl0 hlr
          rw [sat_binEqForm, decide_eq_true_eq] at heq_or
          have hnz : hasNumVarTerm (nBase + 3) (NumTerm.var yL) = false := by
            dsimp only [hasNumVarTerm]; exact decide_eq_false (by omega)
          have he0 := binWordToNat_eq_extractRow_of_rowCopy rfl hl0 (by rw [htW_mv]; omega) rfl hc0
          have her := binWordToNat_eq_extractRow_of_rowCopy rfl hlr (by rw [htW_mv]; omega) hnz hcr
          dsimp only [NumTerm.eval, NumTerm.evalLen] at he0 her; rw [hy0] at her
          rw [sat_hasBitLenLeForm hGoal_mv, decide_eq_true_eq, eval_polyBoundNumTerm, heq_or, her, ← he0]
          exact Nat.le_trans hb_z0 (PolyBound.le_eval_max_left _ _ _))
  · refine v1_bExL_any flYp fun ys hys _ => ?_
    have hys_st : maxNumVarSO (applyOps [.inr (sBase, ZT), .inl (nBase, .var yL)] stB) < ys :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        (Nat.lt_trans (Nat.lt_succ_self _) hys)
    refine v1_focusL (v1_lrn_step_elim base step0 step1 bound inVars nBase sBase yL ys ZT hp
        hyL_st hys_st hZT_st hZT_s hIn fun b yd ZC ZP ZN ZB ZS rawS0 hZC hZP hZN hZB hZS hsem => ?_)
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail))
    have hZC_bnd : sBase + 8 + pv1StrSpan bound ≤ ZC := by dsimp only [pv1StrSpan] at hZC; omega
    have hZB_bnd : sBase + 8 + pv1StrSpan bound ≤ ZB := by dsimp only [pv1StrSpan] at hZB; omega
    have hZC_le : V1SOProof (rawS0.map SOForm.s0 ++ [.s0 (hasBitLenLeForm (inVars 0) tB vj)])
        [.s0 (hasBitLenLeForm ZC tB vj)] := by
      have h0 := v1_s0_1 (Γ := rawS0 ++ [hasBitLenLeForm (inVars 0) tB vj]) (d := hasBitLenLeForm ZC tB vj)
        fun ρ σ hall => by
          have hraw : ∀ g ∈ rawS0, satSigmaB0 ρ σ g = true := fun g mg =>
            hall g (List.mem_append_left _ mg)
          have hx0 := hall (hasBitLenLeForm (inVars 0) tB vj) (List.mem_append_right _ List.mem_cons_self)
          rw [sat_hasBitLenLeForm hvj, decide_eq_true_eq] at hx0 ⊢
          obtain ⟨_, hZC_eq, _⟩ := hsem ρ σ hraw
          rw [hZC_eq, bitLen_div_two_pow]; exact Nat.le_trans (Nat.sub_le _ _) hx0
      rw [List.map_append, List.map_cons, List.map_nil] at h0; exact h0
    refine v1_cut1L (.s0 (hasBitLenLeForm ZC tB vj))
      (.weaken (fun _ mg => by
          rcases List.mem_append.mp mg with m1 | m2
          · obtain ⟨g, mg', rfl⟩ := List.mem_map.mp m1
            exact List.mem_append_left _ (List.mem_map.mpr ⟨g, mg', rfl⟩)
          · rcases List.mem_cons.mp m2 with rfl | m0
            · exact List.mem_append_right _ (by repeat (first | exact hΓ 0 | apply List.Mem.tail))
            · exact False.elim (List.not_mem_nil m0))
        (fun _ m => m) hZC_le) ?_
    let eqStepS0 : SigmaB0Form := (SigmaB0Form.eq (.add (.var flYp) .one) (.var yL)).substNum flYp (.var ys)
    have hbb := ih_bound (Zc := ZC) (ZB := ZB)
      (Γb := [.s0 (hasBitLenLeForm ZC tB vj)] ++ (rawS0.map SOForm.s0) ++
        [.s0 eqStepS0, .s0 (.eq (.len ZR) tW),
         .s0 (lrnRowCopyForm (nBase + 3) ZR ZT tW (.var yL)), .s0 (binEqForm outVar ZR (nBase + 4))] ++ Γ) (Δb := [])
      (Or.inr hZC_bnd) (Or.inr hZB_bnd) List.mem_cons_self
      (fun j => List.mem_append_right _ (hΓ j.succ))
    refine v1_cut1L (.s0 (hasBitLenLeForm ZB (polyBoundNumTerm (lenPoly bound) tB) vj))
      (.weaken (fun _ mg => by
          rcases List.mem_cons.mp mg with rfl | m1
          · apply List.Mem.tail; exact List.mem_append_right _ (List.Mem.head _)
          · rcases List.mem_append.mp m1 with mA | mΓ
            · rcases List.mem_append.mp mA with mZC | mRest
              · rcases List.mem_cons.mp mZC with rfl | m0
                · exact List.Mem.head _
                · rcases List.mem_append.mp m0 with mNil | mRaw
                  · exact False.elim (List.not_mem_nil mNil)
                  · apply List.Mem.tail; exact List.mem_append_left _ mRaw
              · rcases List.mem_cons.mp mRest with rfl | mRest2
                · apply List.Mem.tail; apply List.mem_append_right
                  repeat (first | exact List.Mem.head _ | apply List.Mem.tail)
                · rcases List.mem_cons.mp mRest2 with rfl | mRest3
                  · apply List.Mem.tail; apply List.mem_append_right
                    repeat (first | exact List.Mem.head _ | apply List.Mem.tail)
                  · rcases List.mem_cons.mp mRest3 with rfl | mRest4
                    · apply List.Mem.tail; apply List.mem_append_right
                      repeat (first | exact List.Mem.head _ | apply List.Mem.tail)
                    · rcases List.mem_cons.mp mRest4 with rfl | mNil
                      · apply List.Mem.tail; apply List.mem_append_right
                        repeat (first | exact List.Mem.head _ | apply List.Mem.tail)
                      · exact False.elim (List.not_mem_nil mNil)
            · apply List.Mem.tail; apply List.mem_append_right
              repeat (first | exact mΓ | apply List.Mem.tail))
        (fun _ m => m) hbb) ?_
    have hfin := v1_s0_1 (Γ := [hasBitLenLeForm ZB (polyBoundNumTerm (lenPoly bound) tB) vj] ++ rawS0 ++
        [eqStepS0, .eq (.len ZR) tW,
         lrnRowCopyForm (nBase + 3) ZR ZT tW (.var yL), binEqForm outVar ZR (nBase + 4)])
      (d := hasBitLenLeForm outVar (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) tB) vj)
      fun ρ σ hall => by
        have hzb : bitLen (binWordToNat (σ ZB)) ≤ (polyBoundNumTerm (lenPoly bound) tB).eval ρ σ := by
          have h1 := hall _ List.mem_cons_self
          rw [sat_hasBitLenLeForm htBnd_mv, decide_eq_true_eq] at h1; exact h1
        have hraw : ∀ g ∈ rawS0, satSigmaB0 ρ σ g = true := fun g mg =>
          hall g (List.mem_cons_of_mem _ (List.mem_append_left _ mg))
        have htail : ∀ g ∈ [eqStepS0, SigmaB0Form.eq (.len ZR) tW,
            lrnRowCopyForm (nBase + 3) ZR ZT tW (.var yL), binEqForm outVar ZR (nBase + 4)],
            satSigmaB0 ρ σ g = true := fun g mg =>
          hall g (List.mem_cons_of_mem _ (List.mem_append_right _ mg))
        simp only [List.mem_cons, forall_eq_or_imp, List.not_mem_nil, false_implies] at htail
        obtain ⟨hy_step, hlr, hcr, heq_or, _⟩ := htail
        dsimp only [eqStepS0] at hy_step
        rw [satSigmaB0_substNum] at hy_step
        dsimp only [satSigmaB0] at hy_step hlr
        rw [decide_eq_true_eq] at hy_step hlr
        dsimp only [NumTerm.eval, NumTerm.evalLen] at hy_step hlr
        rw [updateEnv_same, updateEnv_ne _ _ (by omega : yL ≠ flYp)] at hy_step
        rw [sat_binEqForm, decide_eq_true_eq] at heq_or
        obtain ⟨_, _, _, hZN_eq, _, hZN_min⟩ := hsem ρ σ hraw
        have hnz : hasNumVarTerm (nBase + 3) (.var yL) = false := by
          dsimp only [hasNumVarTerm]; exact decide_eq_false (by omega)
        have her := binWordToNat_eq_extractRow_of_rowCopy rfl hlr (by rw [htW_mv]; omega) hnz hcr
        dsimp only [tW, NumTerm.eval, NumTerm.evalLen] at her hZN_eq; rw [← hy_step] at her
        have hle_zb : binWordToNat (σ outVar) ≤ binWordToNat (σ ZB) := by
          rw [heq_or, her, ← hZN_eq, hZN_min]; exact Nat.min_le_right _ _
        rw [sat_hasBitLenLeForm hGoal_mv, decide_eq_true_eq, eval_polyBoundNumTerm]
        rw [eval_polyBoundNumTerm] at hzb
        exact Nat.le_trans (bitLen_mono hle_zb) (Nat.le_trans hzb (PolyBound.le_eval_max_right _ _ _))
    rw [List.map_append, List.map_append, List.map_cons, List.map_nil] at hfin
    exact .weaken (fun _ mg => by
        rcases List.mem_append.mp mg with mA | mTail
        · rcases List.mem_append.mp mA with mZB | mRaw
          · rcases List.mem_cons.mp mZB with rfl | m0
            · exact List.Mem.head _
            · exact False.elim (List.not_mem_nil m0)
          · apply List.Mem.tail; apply List.Mem.tail
            exact List.mem_append_left _ mRaw
        · simp only [List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at mTail
          rcases mTail with ⟨_, (rfl | rfl | rfl | rfl), rfl⟩ <;>
            (apply List.Mem.tail; apply List.Mem.tail; apply List.mem_append_right;
              repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
      (fun _ m => (List.mem_cons.mp m).elim (· ▸ List.mem_cons_self) fun m0 => False.elim (List.not_mem_nil m0)) hfin

/-- Provable bit-length upper bound propagation through `pv1FuncEval` in `V1SOProof`.
Given `hasBitLenLeForm (inVars i) tB vj` for every input, `pv1FuncEval f inVars outVar nB sB`
implies `hasBitLenLeForm outVar (polyBoundNumTerm (lenPoly f) tB) vj`. -/
theorem v1_pv1FuncEval_bitLenBound : ∀ {k : Nat} (f : PV1Func false k)
    (inVars : Fin k → Nat) (outVar nBase sBase vj : Nat) (tB : NumTerm) {Γ Δ : List SOForm},
    0 < nBase → tB.maxVar < vj →
    (∀ i, inVars i < sBase ∨ sBase + pv1StrSpan f ≤ inVars i) →
    (outVar < sBase ∨ sBase + pv1StrSpan f ≤ outVar) →
    (∀ Z, sBase ≤ Z → Z < sBase + pv1StrSpan f → tB.hasStrVar Z = false) →
    (∀ i : Fin k, .s0 (hasBitLenLeForm (inVars i) tB vj) ∈ Γ) →
    V1SOProof (pv1FuncEval f inVars outVar nBase sBase :: Γ)
      (.s0 (hasBitLenLeForm outVar (polyBoundNumTerm (lenPoly f) tB) vj) :: Δ)
  | _, .zero _, iv, ov, nB, sB, vj, tB, _, _, hp, hvj, _, _, _, hΓ =>
      v1_pv1FuncEval_bitLenBound_base (.zero _) iv ov nB sB vj tB _ (fun _ => rfl) hp hvj hΓ
  | _, .proj i, iv, ov, nB, sB, vj, tB, _, _, hp, hvj, _, _, _, hΓ =>
      v1_pv1FuncEval_bitLenBound_base (.proj i) iv ov nB sB vj tB _ (fun _ => rfl) hp hvj hΓ
  | _, .s0, iv, ov, nB, sB, vj, tB, _, _, hp, hvj, _, _, _, hΓ =>
      v1_pv1FuncEval_bitLenBound_base .s0 iv ov nB sB vj tB _ (fun _ => rfl) hp hvj hΓ
  | _, .s1, iv, ov, nB, sB, vj, tB, _, _, hp, hvj, _, _, _, hΓ =>
      v1_pv1FuncEval_bitLenBound_base .s1 iv ov nB sB vj tB _ (fun _ => rfl) hp hvj hΓ
  | _, .half, iv, ov, nB, sB, vj, tB, _, _, hp, hvj, _, _, _, hΓ =>
      v1_pv1FuncEval_bitLenBound_base .half iv ov nB sB vj tB _ (fun _ => rfl) hp hvj hΓ
  | _, .smash, iv, ov, nB, sB, vj, tB, _, _, hp, hvj, _, _, _, hΓ =>
      v1_pv1FuncEval_bitLenBound_base .smash iv ov nB sB vj tB _ (fun _ => rfl) hp hvj hΓ
  | _, .cond, iv, ov, nB, sB, vj, tB, _, _, hp, hvj, _, _, _, hΓ =>
      v1_pv1FuncEval_bitLenBound_base .cond iv ov nB sB vj tB _ (fun _ => rfl) hp hvj hΓ
  | _, .eqB, iv, ov, nB, sB, vj, tB, _, _, hp, hvj, _, _, _, hΓ =>
      v1_pv1FuncEval_bitLenBound_base .eqB iv ov nB sB vj tB _ (fun _ => rfl) hp hvj hΓ
  | _, .leB, iv, ov, nB, sB, vj, tB, _, _, hp, hvj, _, _, _, hΓ =>
      v1_pv1FuncEval_bitLenBound_base .leB iv ov nB sB vj tB _ (fun _ => rfl) hp hvj hΓ
  | _, .comp (m := m) g hs, iv, ov, nB, sB, vj, tB, Γ, Δ, hp, hvj, hIn, ho, htB_str, hΓ =>
      v1_pv1FuncEval_bitLenBound_comp g hs iv ov nB sB vj tB hp hvj hIn ho htB_str hΓ
        (fun mid {Γg Δg} h1 h2 h3 h4 => v1_pv1FuncEval_bitLenBound g mid ov nB (sB + m) vj _
          (Γ := Γg) (Δ := Δg) hp (maxVar_polyBoundNumTerm_lt _ hvj) h1 h2 h3 h4)
        (fun i Z {Γi Δi} h1 h2 => v1_pv1FuncEval_bitLenBound (hs i) iv Z nB (sB + m) vj tB
          (Γ := Γi) (Δ := Δi) hp hvj
          (fun j => (hIn j).elim (fun h => Or.inl (by omega)) (fun h => by
            have hi := le_finMaxNat (fun r => pv1StrSpan (hs r)) i
            dsimp only [pv1StrSpan] at h; exact Or.inr (by omega)))
          h1
          (fun W hW1 hW2 => htB_str W (by omega) (by
            have hi := le_finMaxNat (fun r => pv1StrSpan (hs r)) i
            dsimp only [pv1StrSpan]; omega))
          h2)
  | _, .lrn base step0 step1 bound, iv, ov, nB, sB, vj, tB, Γ, Δ, hp, hvj, hIn, ho, htB_str, hΓ =>
      v1_pv1FuncEval_bitLenBound_lrn base step0 step1 bound iv ov nB sB vj tB hp hvj hIn ho htB_str hΓ
        (fun {Z0 Γb Δb} hZ0 hbΓ => v1_pv1FuncEval_bitLenBound base (fun j => iv j.succ) Z0 (nB + 6) (sB + 8) vj tB
          (Γ := Γb) (Δ := Δb) (by omega) hvj
          (fun j => (hIn j.succ).elim (fun h => Or.inl (by omega)) (fun h => by
            dsimp only [pv1StrSpan] at h; exact Or.inr (by omega)))
          hZ0
          (fun W hW1 hW2 => htB_str W (by omega) (by dsimp only [pv1StrSpan]; omega))
          hbΓ)
        (fun {Zc ZB Γb Δb} hZc hZB hZcΓ hbΓ => v1_pv1FuncEval_bitLenBound bound (Fin.cases Zc fun j => iv j.succ) ZB
          (nB + 6) (sB + 8) vj tB (Γ := Γb) (Δ := Δb) (by omega) hvj
          (fun j => by
            cases j using Fin.cases with
            | zero => simp only [Fin.cases_zero]; exact hZc
            | succ r =>
                simp only [Fin.cases_succ]
                exact (hIn r.succ).elim (fun h => Or.inl (by omega)) (fun h => by
                  dsimp only [pv1StrSpan] at h; exact Or.inr (by omega)))
          hZB
          (fun W hW1 hW2 => htB_str W (by omega) (by dsimp only [pv1StrSpan]; omega))
          (fun j => by cases j using Fin.cases with | zero => exact hZcΓ | succ r => exact hbΓ r))
  | _, .oracleF hb, _, _, _, _, _, _, _, _, _, _, _, _, _, _
  | _, .oracleG hb, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by cases hb

/-- Substituting an unused number variable `x > t.maxVar` leaves `t` unchanged. -/
theorem substNumTerm_unused {x : Nat} {s t : NumTerm} (h : t.maxVar < x) :
    t.substNum x s = t := by
  induction t with
  | var z =>
      dsimp only [NumTerm.maxVar] at h
      dsimp only [NumTerm.substNum]; exact ite_eq_right fun e => absurd e (Nat.ne_of_lt h)
  | zero | one | len _ => rfl
  | add _ _ ih1 ih2 | mul _ _ ih1 ih2 =>
      dsimp only [NumTerm.maxVar] at h; dsimp only [NumTerm.substNum]
      rw [ih1 (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h),
        ih2 (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h)]

private theorem hasBoundStrSO_substNum_var {x y Z : Nat} (φ : SOForm)
    (hZ : hasBoundStrSO Z φ = false) : hasBoundStrSO Z (substNumSO x (.var y) φ) = false := by
  induction φ generalizing x with
  | s0 _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
      dsimp only [hasBoundStrSO, substNumSO] at hZ ⊢
      rcases Bool.or_eq_false_iff.mp hZ with ⟨h1, h2⟩
      rw [ih1 h1, ih2 h2]; rfl
  | bAll z _ _ ih | bEx z _ _ ih =>
      dsimp only [hasBoundStrSO, substNumSO] at hZ ⊢
      cases Decidable.em (z = x) with
      | inl e => simp only [e, ↓reduceIte]; exact hZ
      | inr hne => simp only [hne, ↓reduceIte]; exact ih hZ
  | exStr X _ _ ih | allStr X _ _ ih =>
      dsimp only [hasBoundStrSO, substNumSO] at hZ ⊢
      rcases Bool.or_eq_false_iff.mp hZ with ⟨h1, h2⟩
      rw [h1, ih h2]; rfl

private theorem eval_renameStrTerm' (Y Z : Nat) (ρ : Nat → Nat) (σ : Nat → List Bool) :
    ∀ t : NumTerm, (renameStrTerm Y Z t).eval ρ σ = t.eval ρ (updateEnv σ Y (σ Z))
  | .var _ | .zero | .one => rfl
  | .len X => by
      dsimp only [renameStrTerm, NumTerm.eval, NumTerm.evalLen, updateEnv]
      rcases Decidable.em (X = Y) with h | h <;> simp only [h, ↓reduceIte]
  | .add t₁ t₂ => congrArg₂ (· + ·) (eval_renameStrTerm' Y Z ρ σ t₁) (eval_renameStrTerm' Y Z ρ σ t₂)
  | .mul t₁ t₂ => congrArg₂ (· * ·) (eval_renameStrTerm' Y Z ρ σ t₁) (eval_renameStrTerm' Y Z ρ σ t₂)

/-- Evaluation of `renameStrS0 Y Z φ` without assuming `Y` fresh. -/
theorem satSigmaB0_renameStrS0' (Y Z : Nat) (φ : SigmaB0Form) :
    ∀ (ρ : Nat → Nat) (σ : Nat → List Bool),
      satSigmaB0 ρ σ (renameStrS0 Y Z φ) = satSigmaB0 ρ (updateEnv σ Y (σ Z)) φ := by
  induction φ with
  | eq _ _ | le _ _ | lt _ _ => intro ρ σ; simp only [renameStrS0, satSigmaB0, eval_renameStrTerm']
  | mem t X =>
      intro ρ σ; dsimp only [renameStrS0, satSigmaB0, updateEnv]; rw [eval_renameStrTerm']
      rcases Decidable.em (X = Y) with h | h <;> simp only [h, ↓reduceIte]
  | const _ => intro _ _; rfl
  | neg _ ih => intro ρ σ; exact congrArg Bool.not (ih ρ σ)
  | and _ _ ih1 ih2 => intro ρ σ; exact congrArg₂ Bool.and (ih1 ρ σ) (ih2 ρ σ)
  | or _ _ ih1 ih2 => intro ρ σ; exact congrArg₂ Bool.or (ih1 ρ σ) (ih2 ρ σ)
  | bAll x _ _ ih | bEx x _ _ ih =>
      intro ρ σ; dsimp only [renameStrS0, satSigmaB0]; rw [eval_renameStrTerm']
      congr 1; funext i; exact ih (updateEnv ρ x i) σ

private theorem v1_pv1FuncEval_outCongr_base {k : Nat} (f : PV1Func false k)
    (inVars : Fin k → Nat) (out₁ out₂ nBase sBase vj : Nat) {Γ Δ : List SOForm}
    (mkS0 : Nat → SigmaB0Form) (hpe : ∀ ov sX, pv1FuncEval f inVars ov nBase sX = .s0 (mkS0 ov))
    (hp : 0 < nBase) :
    V1SOProof (.s0 (binEqForm out₁ out₂ vj) :: pv1FuncEval f inVars out₁ nBase sBase :: Γ)
      (pv1FuncEval f inVars out₂ nBase sBase :: Δ) := by
  have hvalid := v1_s0_1 (Γ := [binEqForm out₁ out₂ vj, mkS0 out₁]) (d := mkS0 out₂)
    fun ρ σ hall => by
      have heq := hall _ List.mem_cons_self
      have hm1 := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [sat_binEqForm, decide_eq_true_eq] at heq
      let sBig := max (max out₁ out₂) (finMaxNat inVars) + 1
      have hsat1 : SOSat ρ σ (pv1FuncEval f inVars out₁ nBase sBig) := by
        rw [hpe out₁ sBig]; exact hm1
      rw [pv1FuncEval_sat_iff f inVars out₁ nBase sBig ρ σ hp
        (fun i => Nat.lt_succ_of_le (Nat.le_trans (le_finMaxNat inVars i) (Nat.le_max_right _ _)))
        (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))] at hsat1
      have hsat2 : SOSat ρ σ (pv1FuncEval f inVars out₂ nBase sBig) := by
        rw [pv1FuncEval_sat_iff f inVars out₂ nBase sBig ρ σ hp
          (fun i => Nat.lt_succ_of_le (Nat.le_trans (le_finMaxNat inVars i) (Nat.le_max_right _ _)))
          (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))), ← heq, hsat1]
      rw [hpe out₂ sBig] at hsat2; exact hsat2
  refine .weaken (fun _ mg => ?_) (fun _ md => ?_) hvalid
  · rcases List.mem_cons.mp mg with rfl | m1
    · exact List.Mem.head _
    · rcases List.mem_cons.mp m1 with rfl | m2
      · rw [← hpe out₁ sBase]; exact List.Mem.tail _ (List.Mem.head _)
      · exact False.elim (List.not_mem_nil m2)
  · rcases List.mem_cons.mp md with rfl | m0
    · rw [← hpe out₂ sBase]; exact List.Mem.head _
    · exact False.elim (List.not_mem_nil m0)

private theorem hasBoundStrSO_bindCompArgs {m k : Nat} (g : PV1Func false m)
    (hs : Fin m → PV1Func false k) (inVars : Fin k → Nat) (out₂ nBase sBase Z : Nat)
    (hZ_g : Z < sBase + m ∨ sBase + m + pv1StrSpan g ≤ Z)
    (hZ_hs : ∀ i : Fin m, sBase + m + pv1StrSpan (hs i) < Z) :
    ∀ (rem idx : Nat) (mid : Fin m → Nat),
      hasBoundStrSO Z (bindCompArgs m
        (fun i W => pv1FuncEval (hs i) inVars W nBase (sBase + m))
        (fun i => polyBoundNumTerm (lenPoly (hs i)) (sumInputLens inVars))
        (pv1FuncEval g mid out₂ nBase (sBase + m)) sBase rem idx) = false
  | 0, _, mid => hasBoundStrSO_pv1FuncEval g mid out₂ nBase (sBase + m) Z hZ_g
  | rem + 1, idx, mid => by
      dsimp only [bindCompArgs]
      rcases Decidable.em (idx < m) with h | h
      · simp only [h, ↓reduceDIte, hasBoundStrSO]
        have hZ_h1 := hZ_hs ⟨idx, h⟩
        rw [decide_eq_false (by omega), Bool.false_or,
          hasBoundStrSO_pv1FuncEval (hs ⟨idx, h⟩) inVars (sBase + idx) nBase (sBase + m) Z
            (Or.inr (Nat.le_of_lt hZ_h1)),
          hasBoundStrSO_bindCompArgs g hs inVars out₂ nBase sBase Z hZ_g hZ_hs rem (idx + 1) mid]
        rfl
      · simp only [h, ↓reduceDIte]
        exact hasBoundStrSO_pv1FuncEval g mid out₂ nBase (sBase + m) Z hZ_g

private theorem v1_pv1FuncEval_outCongr_comp {m k : Nat} (g : PV1Func false m)
    (hs : Fin m → PV1Func false k) (inVars : Fin k → Nat) (out₁ out₂ nBase sBase vj : Nat)
    {Γ Δ : List SOForm} (_hp : 0 < nBase)
    (hIn : ∀ i, inVars i < sBase ∨ sBase + pv1StrSpan (.comp g hs) ≤ inVars i)
    (ho1 : out₁ < sBase ∨ sBase + pv1StrSpan (.comp g hs) ≤ out₁)
    (ho2 : out₂ < sBase ∨ sBase + pv1StrSpan (.comp g hs) ≤ out₂)
    (ihg : ∀ (mid : Fin m → Nat) {Γg Δg : List SOForm},
      (∀ j, mid j < sBase + m ∨ sBase + m + pv1StrSpan g ≤ mid j) →
      (out₁ < sBase + m ∨ sBase + m + pv1StrSpan g ≤ out₁) →
      (out₂ < sBase + m ∨ sBase + m + pv1StrSpan g ≤ out₂) →
      V1SOProof (.s0 (binEqForm out₁ out₂ vj) :: pv1FuncEval g mid out₁ nBase (sBase + m) :: Γg)
        (pv1FuncEval g mid out₂ nBase (sBase + m) :: Δg)) :
    V1SOProof (.s0 (binEqForm out₁ out₂ vj) :: pv1FuncEval (.comp g hs) inVars out₁ nBase sBase :: Γ)
      (pv1FuncEval (.comp g hs) inVars out₂ nBase sBase :: Δ) := by
  have hrec : ∀ (rem idx : Nat) (mid : Fin m → Nat) {Γr Δr : List SOForm},
      rem + idx = m →
      (∀ j : Fin m, j.val < idx → sBase + m + pv1StrSpan g ≤ mid j) →
      (∀ j : Fin m, idx ≤ j.val → mid j = sBase + j.val) →
      V1SOProof
        (.s0 (binEqForm out₁ out₂ vj) ::
          bindCompArgs m (fun i W => pv1FuncEval (hs i) inVars W nBase (sBase + m))
            (fun i => polyBoundNumTerm (lenPoly (hs i)) (sumInputLens inVars))
            (pv1FuncEval g mid out₁ nBase (sBase + m)) sBase rem idx :: Γr)
        (bindCompArgs m (fun i W => pv1FuncEval (hs i) inVars W nBase (sBase + m))
          (fun i => polyBoundNumTerm (lenPoly (hs i)) (sumInputLens inVars))
          (pv1FuncEval g mid out₂ nBase (sBase + m)) sBase rem idx :: Δr) := by
    intro rem; induction rem with
    | zero =>
        intro idx mid Γr Δr hsum hm_ok _
        dsimp only [bindCompArgs]
        exact ihg mid (fun j => Or.inr (hm_ok j (by omega)))
          (ho1.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by dsimp only [pv1StrSpan] at h; omega)))
          (ho2.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by dsimp only [pv1StrSpan] at h; omega)))
    | succ rem ih =>
        intro idx mid Γr Δr hsum hm_ok hm_eq
        have hlt : idx < m := by omega
        dsimp only [bindCompArgs]; simp only [hlt, ↓reduceDIte]
        refine v1_focusL (v1_exStrL_any (max (sBase + pv1StrSpan (.comp g hs))
            (max out₁ (max out₂ (finMaxNat inVars)))) fun Z hZ _ => ?_)
          (List.Mem.tail _ List.mem_cons_self)
        refine v1_wSwapL (.andL ?_)
        have hZ_lt : sBase + pv1StrSpan (.comp g hs) < Z := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hZ
        have hZ_span : sBase + m + max (pv1StrSpan g) (pv1StrSpan (hs ⟨idx, hlt⟩)) < Z := by
          have hi := le_finMaxNat (fun j => pv1StrSpan (hs j)) ⟨idx, hlt⟩
          dsimp only [pv1StrSpan] at hZ_lt; omega
        have hZ_g : sBase + m + pv1StrSpan g ≤ Z :=
          Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_max_left _ _) _) hZ_span)
        have hZ_out1 : out₁ ≠ Z := Nat.ne_of_lt (Nat.lt_of_le_of_lt
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hZ)
        have hZ_out2 : out₂ ≠ Z := Nat.ne_of_lt (Nat.lt_of_le_of_lt
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) hZ)
        have hW_in : ∀ i, inVars i ≠ sBase + idx := fun i =>
          (hIn i).elim (fun h => by omega) (fun h => by dsimp only [pv1StrSpan] at h; omega)
        have hW_ov1 : out₁ ≠ sBase + idx :=
          ho1.elim (fun h => by omega) (fun h => by dsimp only [pv1StrSpan] at h; omega)
        have hW_ov2 : out₂ ≠ sBase + idx :=
          ho2.elim (fun h => by omega) (fun h => by dsimp only [pv1StrSpan] at h; omega)
        have hren_h := renameFreeStrSO_pv1FuncEval (sBase + idx) Z (hs ⟨idx, hlt⟩) inVars (sBase + idx)
          nBase (sBase + m) (Or.inl (by omega))
        have hfin_in : (fun i => if inVars i = sBase + idx then Z else inVars i) = inVars :=
          funext fun i => by simp only [hW_in i, ↓reduceIte]
        rw [hfin_in] at hren_h; simp only [↓reduceIte] at hren_h
        have hren_bc1 := renameFreeStrSO_bindCompArgs g hs inVars out₁ nBase sBase (sBase + idx) Z
          rem (idx + 1) mid (by omega) (by omega) hW_in hW_ov1
        have hren_bc2 := renameFreeStrSO_bindCompArgs g hs inVars out₂ nBase sBase (sBase + idx) Z
          rem (idx + 1) mid (by omega) (by omega) hW_in hW_ov2
        rw [hren_h, hren_bc1]
        have hZ_bs_h : hasBoundStrSO Z (pv1FuncEval (hs ⟨idx, hlt⟩) inVars (sBase + idx) nBase (sBase + m)) = false :=
          hasBoundStrSO_pv1FuncEval (hs ⟨idx, hlt⟩) inVars (sBase + idx) nBase (sBase + m) Z (by omega)
        have hZ_bs_g : hasBoundStrSO Z (pv1FuncEval g mid out₂ nBase (sBase + m)) = false :=
          hasBoundStrSO_pv1FuncEval g mid out₂ nBase (sBase + m) Z (by omega)
        have hZ_bs_bc : hasBoundStrSO Z (bindCompArgs m
            (fun i W => pv1FuncEval (hs i) inVars W nBase (sBase + m))
            (fun i => polyBoundNumTerm (lenPoly (hs i)) (sumInputLens inVars))
            (pv1FuncEval g mid out₂ nBase (sBase + m)) sBase rem (idx + 1)) = false :=
          hasBoundStrSO_bindCompArgs g hs inVars out₂ nBase sBase Z
            (Or.inr (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_max_left _ _) _) (by
              dsimp only [pv1StrSpan] at hZ_lt; omega))))
            (fun r => by
              have hle := Nat.le_trans (le_finMaxNat (fun j => pv1StrSpan (hs j)) r)
                (Nat.le_max_right (pv1StrSpan g) _)
              dsimp only [pv1StrSpan] at hZ_lt
              exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add_left hle _) (Nat.add_assoc _ _ _).le) hZ_lt)
            rem (idx + 1) mid
        refine .exStrR Z (show hasBoundStrSO Z _ = false by
            dsimp only [hasBoundStrSO]; rw [hZ_bs_h, hZ_bs_bc]; rfl)
          (.ax (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) List.mem_cons_self) ?_
        dsimp only [renameFreeStrSO]; rw [hren_h, hren_bc2]
        refine .andR (.ax (List.Mem.head _) List.mem_cons_self) ?_
        let mid' : Fin m → Nat := fun j => if mid j = sBase + idx then Z else mid j
        have hnext := ih (idx + 1) mid' (Γr := pv1FuncEval (hs ⟨idx, hlt⟩) inVars Z nBase (sBase + m) ::
            .s0 (.eq (.len Z) (polyBoundNumTerm (lenPoly (hs ⟨idx, hlt⟩)) (sumInputLens inVars))) :: Γr)
          (Δr := Δr) (by omega)
          (fun j hj => by
            dsimp only [mid']
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | heq
            · have hge := hm_ok j hj'
              rw [ite_eq_right fun e => by omega]; exact hge
            · rw [hm_eq j (Nat.le_of_eq heq.symm), heq]; simp only [↓reduceIte]; exact hZ_g)
          (fun j hj => by
            dsimp only [mid']; rw [hm_eq j (by omega)]
            exact ite_eq_right fun e => by omega)
        exact .weaken (fun _ mg => by
            rcases List.mem_cons.mp mg with rfl | m1
            · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
            · rcases List.mem_cons.mp m1 with rfl | m2
              · exact List.Mem.tail _ (List.Mem.head _)
              · rcases List.mem_cons.mp m2 with rfl | m3
                · exact List.Mem.head _
                · rcases List.mem_cons.mp m3 with rfl | m4
                  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
                  · repeat (first | exact m4 | apply List.Mem.tail))
          (fun _ m' => m') hnext
  exact hrec m 0 (fun j => sBase + j.val) (Nat.add_zero m)
    (fun _ h => absurd h (Nat.not_lt_zero _)) (fun _ _ => rfl)

private theorem v1_pv1FuncEval_outCongr_lrn {k : Nat} (base : PV1Func false k)
    (step0 step1 : PV1Func false (k + 2)) (bound : PV1Func false (k + 1))
    (inVars : Fin (k + 1) → Nat) (out₁ out₂ nBase sBase vj : Nat) {Γ Δ : List SOForm}
    (hp : 0 < nBase)
    (hIn : ∀ i, inVars i < sBase ∨ sBase + pv1StrSpan (.lrn base step0 step1 bound) ≤ inVars i)
    (ho1 : out₁ < sBase ∨ sBase + pv1StrSpan (.lrn base step0 step1 bound) ≤ out₁)
    (ho2 : out₂ < sBase ∨ sBase + pv1StrSpan (.lrn base step0 step1 bound) ≤ out₂) :
    V1SOProof (.s0 (binEqForm out₁ out₂ vj) ::
        pv1FuncEval (.lrn base step0 step1 bound) inVars out₁ nBase sBase :: Γ)
      (pv1FuncEval (.lrn base step0 step1 bound) inVars out₂ nBase sBase :: Δ) := by
  dsimp only [pv1FuncEval]
  let span := pv1StrSpan (.lrn base step0 step1 bound)
  let tM := sumInputLens inVars
  let tW := NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) tM) .one
  let eb := pv1FuncEval base (fun j => inVars j.succ) (sBase + 1) (nBase + 6) (sBase + 8)
  let ebnd := pv1FuncEval bound (Fin.cases (sBase + 3) fun j => inVars j.succ) (sBase + 6) (nBase + 6) (sBase + 8)
  let est0 := pv1FuncEval step0 (Fin.cases (sBase + 3) (Fin.cases (sBase + 4) fun j => inVars j.succ))
    (sBase + 7) (nBase + 6) (sBase + 8)
  let est1 := pv1FuncEval step1 (Fin.cases (sBase + 3) (Fin.cases (sBase + 4) fun j => inVars j.succ))
    (sBase + 7) (nBase + 6) (sBase + 8)
  let stB := lrnStepBodyForm (inVars 0) sBase tM tW (lenPoly bound) (lenPoly step0) (lenPoly step1)
    nBase sBase ebnd est0 est1
  let rc0 := lrnRowCopyForm (nBase + 3) (sBase + 1) sBase tW .zero
  let row0Body : SOForm := .exStr (sBase + 1) tW (.and (.s0 rc0) eb)
  let rc1 := lrnRowCopyForm (nBase + 3) (sBase + 2) sBase tW (.var nBase)
  let tailBody (ov : Nat) : SOForm :=
    .exStr (sBase + 2) tW (.and (.s0 rc1) (.s0 (binEqForm ov (sBase + 2) (nBase + 4))))
  let midBody (ov : Nat) : SOForm :=
    .exStr sBase (.mul (.add (.len (inVars 0)) .one) tW) (.and row0Body (.and stB (tailBody ov)))
  let outerBody (ov : Nat) : SOForm :=
    .and (.s0 (isBinBitLenForm (inVars 0) (.var nBase) (nBase + 4))) (midBody ov)
  let flY := max (nBase + 6) (max vj (max (maxNumVarSO eb) (max (maxNumVarSO stB)
    (max (maxNumList Γ) (maxNumList Δ)))))
  refine v1_focusL (v1_bExL_any flY fun yL hyL _ => ?_) (List.Mem.tail _ List.mem_cons_self)
  refine v1_wSwapL (.andL ?_)
  have hyL_nb6 : nBase + 6 < yL := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hyL
  have hyL_eb : maxNumVarSO eb < yL := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _)
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) hyL
  have hyL_st : maxNumVarSO stB < yL := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _)
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))) hyL
  have hnc_outer2 : noCaptureSubstSO nBase (.var yL) (outerBody out₂) = true := by
    refine noCaptureSubstSO_of_gt (fun z hz => (decide_eq_true_eq.mp hz).symm) (fun _ => rfl) ?_
    change max (isBinBitLenForm (inVars 0) (.var nBase) (nBase + 4)).maxVar
      (max (NumTerm.mul (.add (.len (inVars 0)) .one) tW).maxVar
        (max (max tW.maxVar (max rc0.maxVar (maxNumVarSO eb)))
          (max (maxNumVarSO stB)
            (max tW.maxVar (max rc1.maxVar (binEqForm out₂ (sBase + 2) (nBase + 4)).maxVar))))) < yL
    have h1 : (isBinBitLenForm (inVars 0) (.var nBase) (nBase + 4)).maxVar ≤ nBase + 5 := by
      dsimp only [isBinBitLenForm, maxBitLenPredForm, SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar]
      omega
    have h2 : (NumTerm.mul (.add (.len (inVars 0)) .one) tW).maxVar = 0 := by
      dsimp [NumTerm.maxVar, tW]; rw [maxVar_polyBoundNumTerm _ _ (maxVar_sumInputLens inVars)]; rfl
    have h3 : (binEqForm out₂ (sBase + 2) (nBase + 4)).maxVar ≤ nBase + 5 := by
      dsimp only [binEqForm, SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar]
      omega
    have h4 : rc1.maxVar ≤ nBase + 3 := by
      dsimp only [rc1, lrnRowCopyForm, SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar]
      rw [show tW.maxVar = 0 by
        dsimp [tW, NumTerm.maxVar]; rw [maxVar_polyBoundNumTerm _ _ (maxVar_sumInputLens inVars)]; rfl]
      omega
    have h40 : rc0.maxVar ≤ nBase + 3 := by
      dsimp only [rc0, lrnRowCopyForm, SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar]
      rw [show tW.maxVar = 0 by
        dsimp [tW, NumTerm.maxVar]; rw [maxVar_polyBoundNumTerm _ _ (maxVar_sumInputLens inVars)]; rfl]
      omega
    have h5 : tW.maxVar = 0 := by
      dsimp [tW, NumTerm.maxVar]; rw [maxVar_polyBoundNumTerm _ _ (maxVar_sumInputLens inVars)]; rfl
    omega
  refine .bExR (.var yL) hnc_outer2
    (.ax (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (List.Mem.head _)) ?_
  dsimp only [outerBody, substNumSO, NumTerm.substNum]
  refine .andR (.ax (List.Mem.head _) (List.Mem.head _)) ?_
  have htW_num : (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound))
      (sumInputLens inVars)).substNum nBase (.var yL) =
      polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) (sumInputLens inVars) :=
    substNumTerm_unused (by rw [maxVar_polyBoundNumTerm _ _ (maxVar_sumInputLens inVars)]; exact hp)
  rw [htW_num]
  let flZT := max (sBase + span) (max out₁ (max out₂ (max (maxStrVarSO eb) (max (maxStrVarSO stB)
    (max (maxStrList Γ) (max (maxStrList Δ) (finMaxNat inVars)))))))
  refine v1_focusL (v1_exStrL_any flZT fun ZT hZT _ => ?_)
    (List.Mem.tail _ (List.Mem.head _))
  refine v1_wSwapL (.andL ?_)
  have hZT_sp : sBase + span < ZT := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hZT
  have hZT_eb : maxStrVarSO eb < ZT := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _)
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))) hZT
  have hZT_st : maxStrVarSO stB < ZT := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _)
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))) hZT
  have hsp_ge : 8 ≤ span := by dsimp [span, pv1StrSpan]; omega
  have hbs_mid2 : hasBoundStrSO ZT (substNumSO nBase (.var yL)
      (.and row0Body (.and stB (tailBody out₂)))) = false := by
    refine hasBoundStrSO_substNum_var _ ?_
    dsimp only [hasBoundStrSO, row0Body, tailBody]
    rw [decide_eq_false (by omega), (soForm_freshStr_of_gt hZT_eb).2,
      (soForm_freshStr_of_gt hZT_st).2, decide_eq_false (by omega)]; rfl
  refine .exStrR ZT hbs_mid2
    (.ax (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (List.Mem.head _)) ?_
  dsimp only [substNumSO, renameFreeStrSO]
  refine .andR (.ax (List.Mem.head _) (List.Mem.head _)) ?_
  refine .weaken (fun _ mg => by
      rcases List.mem_cons.mp mg with rfl | m1
      · exact List.Mem.tail _ (List.Mem.head _)
      · exact List.Mem.tail _ (List.Mem.tail _ m1)) (fun _ m => m)
    (.andL (.andR (.ax (List.Mem.head _) (List.Mem.head _)) ?_))
  dsimp only [tailBody, substNumSO, renameFreeStrSO, NumTerm.substNum, NumTerm.hasStrVar]
  have htw_s0 : (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound))
      (sumInputLens inVars)).hasStrVar sBase = false :=
    hasStrVarTerm_polyBound_eq_false _ (hasStrVarTerm_sumInputLens_eq_false inVars fun i =>
      (hIn i).elim (fun h => Nat.ne_of_lt h) (fun h => by dsimp only [pv1StrSpan] at h; omega))
  rw [htW_num, renameStrTerm_unused (t := tW) (by dsimp only [tW, NumTerm.hasStrVar]; rw [htw_s0]; rfl)]
  simp only [show sBase + 2 ≠ sBase from by omega, ↓reduceIte]
  let flZR := max ZT (max (sBase + span) (max out₁ (max out₂ (max (maxStrList Γ)
    (max (maxStrList Δ) (finMaxNat inVars))))))
  refine v1_focusL (v1_exStrL_any flZR fun ZR hZR _ => ?_)
    (List.Mem.tail _ (List.Mem.head _))
  refine v1_wSwapL (.andL ?_)
  have hbs_tail2 : hasBoundStrSO ZR (.and (.s0 (renameStrS0 sBase ZT (rc1.substNum nBase (.var yL))))
      (.s0 (renameStrS0 sBase ZT ((binEqForm out₂ (sBase + 2) (nBase + 4)).substNum nBase (.var yL))))) =
      false := rfl
  refine .exStrR ZR hbs_tail2
    (.ax (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (List.Mem.head _)) ?_
  dsimp only [renameFreeStrSO]
  refine .andR (.ax (List.Mem.head _) (List.Mem.head _)) ?_
  have ho1_s0 : out₁ ≠ sBase := ho1.elim (fun h => Nat.ne_of_lt h)
    (fun h => by dsimp only [pv1StrSpan] at h; omega)
  have ho1_s2 : out₁ ≠ sBase + 2 := ho1.elim (fun h => by omega)
    (fun h => by dsimp only [pv1StrSpan] at h; omega)
  have ho2_s0 : out₂ ≠ sBase := ho2.elim (fun h => Nat.ne_of_lt h)
    (fun h => by dsimp only [pv1StrSpan] at h; omega)
  have ho2_s2 : out₂ ≠ sBase + 2 := ho2.elim (fun h => by omega)
    (fun h => by dsimp only [pv1StrSpan] at h; omega)
  have htrans := v1_s0_1
    (Γ := [binEqForm out₁ out₂ vj,
      renameStrS0 (sBase + 2) ZR (renameStrS0 sBase ZT
        ((binEqForm out₁ (sBase + 2) (nBase + 4)).substNum nBase (.var yL)))])
    (d := renameStrS0 (sBase + 2) ZR (renameStrS0 sBase ZT
      ((binEqForm out₂ (sBase + 2) (nBase + 4)).substNum nBase (.var yL))))
    fun ρ σ hall => by
      have h1 := hall _ List.mem_cons_self
      have h2 := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [sat_binEqForm, decide_eq_true_eq] at h1
      rw [satSigmaB0_renameStrS0', satSigmaB0_renameStrS0', satSigmaB0_substNum,
        sat_binEqForm, decide_eq_true_eq] at h2 ⊢
      rw [updateEnv_ne _ _ ho1_s0, updateEnv_ne _ _ ho1_s2,
        updateEnv_ne _ _ (by omega : sBase + 2 ≠ sBase), updateEnv_same] at h2
      rw [updateEnv_ne _ _ ho2_s0, updateEnv_ne _ _ ho2_s2,
        updateEnv_ne _ _ (by omega : sBase + 2 ≠ sBase), updateEnv_same, ← h1, h2]
  exact .weaken (fun _ mg => by
      rcases List.mem_cons.mp mg with rfl | m1
      · repeat (first | exact List.Mem.head _ | apply List.Mem.tail)
      · rcases List.mem_cons.mp m1 with rfl | m2
        · exact List.Mem.tail _ (List.Mem.head _)
        · exact False.elim (List.not_mem_nil m2))
    (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.Mem.head _)
      fun m0 => False.elim (List.not_mem_nil m0)) htrans

/-- Output congruence for `pv1FuncEval`: binary equality `out₁ = out₂` transports `pv1FuncEval`
from `out₁` to `out₂` constructively in `V1SOProof`. -/
theorem v1_pv1FuncEval_outCongr : ∀ {k : Nat} (f : PV1Func false k)
    (inVars : Fin k → Nat) (out₁ out₂ nBase sBase vj : Nat) {Γ Δ : List SOForm},
    0 < nBase →
    (∀ i, inVars i < sBase ∨ sBase + pv1StrSpan f ≤ inVars i) →
    (out₁ < sBase ∨ sBase + pv1StrSpan f ≤ out₁) →
    (out₂ < sBase ∨ sBase + pv1StrSpan f ≤ out₂) →
    V1SOProof (.s0 (binEqForm out₁ out₂ vj) :: pv1FuncEval f inVars out₁ nBase sBase :: Γ)
      (pv1FuncEval f inVars out₂ nBase sBase :: Δ)
  | _, .zero _, iv, o1, o2, nB, sB, vj, _, _, hp, _, _, _ =>
      v1_pv1FuncEval_outCongr_base (.zero _) iv o1 o2 nB sB vj _ (fun _ _ => rfl) hp
  | _, .proj i, iv, o1, o2, nB, sB, vj, _, _, hp, _, _, _ =>
      v1_pv1FuncEval_outCongr_base (.proj i) iv o1 o2 nB sB vj _ (fun _ _ => rfl) hp
  | _, .s0, iv, o1, o2, nB, sB, vj, _, _, hp, _, _, _ =>
      v1_pv1FuncEval_outCongr_base .s0 iv o1 o2 nB sB vj _ (fun _ _ => rfl) hp
  | _, .s1, iv, o1, o2, nB, sB, vj, _, _, hp, _, _, _ =>
      v1_pv1FuncEval_outCongr_base .s1 iv o1 o2 nB sB vj _ (fun _ _ => rfl) hp
  | _, .half, iv, o1, o2, nB, sB, vj, _, _, hp, _, _, _ =>
      v1_pv1FuncEval_outCongr_base .half iv o1 o2 nB sB vj _ (fun _ _ => rfl) hp
  | _, .smash, iv, o1, o2, nB, sB, vj, _, _, hp, _, _, _ =>
      v1_pv1FuncEval_outCongr_base .smash iv o1 o2 nB sB vj _ (fun _ _ => rfl) hp
  | _, .cond, iv, o1, o2, nB, sB, vj, _, _, hp, _, _, _ =>
      v1_pv1FuncEval_outCongr_base .cond iv o1 o2 nB sB vj _ (fun _ _ => rfl) hp
  | _, .eqB, iv, o1, o2, nB, sB, vj, _, _, hp, _, _, _ =>
      v1_pv1FuncEval_outCongr_base .eqB iv o1 o2 nB sB vj _ (fun _ _ => rfl) hp
  | _, .leB, iv, o1, o2, nB, sB, vj, _, _, hp, _, _, _ =>
      v1_pv1FuncEval_outCongr_base .leB iv o1 o2 nB sB vj _ (fun _ _ => rfl) hp
  | _, .comp (m := m) g hs, iv, o1, o2, nB, sB, vj, _, _, hp, hIn, ho1, ho2 =>
      v1_pv1FuncEval_outCongr_comp g hs iv o1 o2 nB sB vj hp hIn ho1 ho2
        (fun mid {Γg Δg} h1 h2 h3 => v1_pv1FuncEval_outCongr g mid o1 o2 nB (sB + m) vj hp h1 h2 h3)
  | _, .lrn base step0 step1 bound, iv, o1, o2, nB, sB, vj, _, _, hp, hIn, ho1, ho2 =>
      v1_pv1FuncEval_outCongr_lrn base step0 step1 bound iv o1 o2 nB sB vj hp hIn ho1 ho2
  | _, .oracleF hb, _, _, _, _, _, _, _, _, _, _, _, _
  | _, .oracleG hb, _, _, _, _, _, _, _, _, _, _, _, _ => by cases hb

/-- Constructive predecessor existence (`z > 0 → ∃ d < z, d + a + 1 = z`) in `V¹`. -/
theorem v1_sub1_exists (z a d : Nat) {Γ Δ : List SOForm} (ha : a ≠ d) (hz : z ≠ d) :
    V1SOProof (.s0 (.lt (.var a) (.var z)) :: Γ)
      (.bEx d (.var z) (.s0 (.eq (.add (.add (.var d) (.var a)) .one) (.var z))) :: Δ) := by
  let x := max (max z a) (max d (max (maxNumList Γ) (maxNumList Δ))) + 1
  let y := x + 1
  let φ : SOForm := .or (.s0 (.le (.var x) (.var a)))
    (.bEx d (.var x) (.s0 (.eq (.add (.add (.var d) (.var a)) .one) (.var x))))
  have hcap : noCaptureSubstSO x (.var z) φ = true := by
    dsimp only [φ, noCaptureSubstSO, hasNumVarTerm, NumTerm.hasStrVar]
    simp only [show d ≠ x by omega, ↓reduceIte, decide_eq_false hz]; rfl
  have hmax : maxNumVarSO φ < y := by
    dsimp only [φ, maxNumVarSO, SigmaB0Form.maxVar, NumTerm.maxVar]; omega
  have hbase : V1SOProof [] [substNumSO x .zero φ] := by
    dsimp only [φ, substNumSO, NumTerm.substNum]
    simp only [show d ≠ x by omega, ↓reduceIte]
    exact .orR (v1_wR1 (v1_s0_1 (Γ := []) (d := (SigmaB0Form.le (.var x) (.var a)).substNum x .zero)
      fun ρ _ _ => by
        rw [satSigmaB0_substNum]; dsimp only [satSigmaB0]; rw [decide_eq_true_eq]
        dsimp only [NumTerm.eval, NumTerm.evalLen]
        rw [updateEnv_same, updateEnv_ne _ _ (by omega : a ≠ x)]; exact Nat.zero_le _)
      List.mem_cons_self)
  have hstep : V1SOProof [substNumSO x (.var y) φ] [substNumSO x (.add (.var y) .one) φ] := by
    dsimp only [φ, substNumSO, NumTerm.substNum]
    simp only [show d ≠ x by omega, ↓reduceIte]
    have hsp := v1_s0_valid [(SigmaB0Form.le (.var x) (.var a)).substNum x (.var y)]
        [.lt (.var y) (.var a), .eq (.var y) (.var a)] fun ρ _ hall => by
      have hle := hall _ List.mem_cons_self; rw [satSigmaB0_substNum] at hle
      dsimp only [satSigmaB0] at hle; rw [decide_eq_true_eq] at hle
      dsimp only [NumTerm.eval, NumTerm.evalLen] at hle
      rw [updateEnv_same, updateEnv_ne _ _ (by omega : a ≠ x)] at hle
      rcases Nat.lt_or_eq_of_le hle with hlt | heq
      · exact ⟨_, List.mem_cons_self, by
          dsimp only [satSigmaB0]; rw [decide_eq_true_eq]; exact hlt⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by
          dsimp only [satSigmaB0]; rw [decide_eq_true_eq]; exact heq⟩
    refine .orL ?_ ?_
    · refine .cut (.s0 (.lt (.var y) (.var a))) ?_ ?_
      · refine .cut (.s0 (.eq (.var y) (.var a))) ?_ ?_
        · exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
              fun m0 => False.elim (List.not_mem_nil m0))
            (fun _ md => by
              rcases List.mem_cons.mp md with rfl | m1
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · rcases List.mem_cons.mp m1 with rfl | m2
                · exact List.mem_cons_self
                · exact False.elim (List.not_mem_nil m2)) hsp
        · refine v1_wR1 (.orR (v1_wR1 ?_ (List.mem_cons_of_mem _ List.mem_cons_self)))
            (List.mem_cons_of_mem _ List.mem_cons_self)
          refine .bExR .zero rfl
            (.weaken (fun _ m => False.elim (List.not_mem_nil m)) (fun _ m => m)
              (v1_s0_1 (Γ := []) (d := .lt .zero (.add (.var y) .one)) fun _ _ _ => rfl)) ?_
          exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
              fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m)
            (v1_s0_1 (Γ := [.eq (.var y) (.var a)])
              (d := ((SigmaB0Form.eq (.add (.add (.var d) (.var a)) .one) (.var x)).substNum x
                (.add (.var y) .one)).substNum d .zero) fun ρ _ hall => by
                have h := hall _ List.mem_cons_self
                rw [satSigmaB0_substNum, satSigmaB0_substNum]
                dsimp only [satSigmaB0] at h ⊢; rw [decide_eq_true_eq] at h ⊢
                dsimp only [NumTerm.eval, NumTerm.evalLen] at h ⊢
                rw [updateEnv_ne _ _ (by omega : d ≠ x), updateEnv_same,
                  updateEnv_ne _ _ (by omega : a ≠ x), updateEnv_ne _ _ ha,
                  updateEnv_same, updateEnv_ne _ _ (by omega : y ≠ d)]; omega)
      · refine .orR (v1_wR1 ?_ List.mem_cons_self)
        exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim
            (· ▸ List.mem_cons_self) fun m0 => False.elim (List.not_mem_nil m0))
          (fun _ m => m)
          (v1_s0_1 (Γ := [.lt (.var y) (.var a)])
            (d := (SigmaB0Form.le (.var x) (.var a)).substNum x (.add (.var y) .one)) fun ρ _ hall => by
              have h := hall _ List.mem_cons_self; rw [satSigmaB0_substNum]
              dsimp only [satSigmaB0] at h ⊢; rw [decide_eq_true_eq] at h ⊢
              dsimp only [NumTerm.eval, NumTerm.evalLen] at h ⊢
              rw [updateEnv_same, updateEnv_ne _ _ (by omega : a ≠ x)]; omega)
    · refine v1_bExL_any (y + 1) fun d1 hd1 _ => ?_
      refine .orR (v1_wR1 ?_ (List.mem_cons_of_mem _ List.mem_cons_self))
      refine .bExR (.add (.var d1) .one) rfl
        (v1_wL1 (v1_s0_1 (Γ := [.lt (.var d1) (.var y)]) (d := .lt (.add (.var d1) .one) (.add (.var y) .one))
          fun ρ _ hall => by
            have h := hall _ List.mem_cons_self
            dsimp only [satSigmaB0] at h ⊢; rw [decide_eq_true_eq] at h ⊢
            dsimp only [NumTerm.eval, NumTerm.evalLen] at h ⊢; omega) List.mem_cons_self) ?_
      exact v1_wL1 (v1_s0_1
        (Γ := [((SigmaB0Form.eq (.add (.add (.var d) (.var a)) .one) (.var x)).substNum x (.var y)).substNum
          d (.var d1)])
        (d := ((SigmaB0Form.eq (.add (.add (.var d) (.var a)) .one) (.var x)).substNum x
          (.add (.var y) .one)).substNum d (.add (.var d1) .one)) fun ρ _ hall => by
          have h := hall _ List.mem_cons_self
          rw [satSigmaB0_substNum, satSigmaB0_substNum] at h ⊢
          dsimp only [satSigmaB0] at h ⊢; rw [decide_eq_true_eq] at h ⊢
          dsimp only [NumTerm.eval, NumTerm.evalLen] at h ⊢
          rw [updateEnv_ne _ _ (by omega : d ≠ x), updateEnv_same,
            updateEnv_ne _ _ (by omega : a ≠ x), updateEnv_ne _ _ ha,
            updateEnv_same, updateEnv_ne _ _ (by omega : y ≠ d)] at h
          rw [updateEnv_ne _ _ (by omega : d ≠ x), updateEnv_same,
            updateEnv_ne _ _ (by omega : a ≠ x), updateEnv_ne _ _ ha,
            updateEnv_same, updateEnv_ne _ _ (by omega : y ≠ d)]
          omega) (List.mem_cons_of_mem _ List.mem_cons_self)
  have hind := V1SOProof.indSigma11b (Γ := []) (Δ := []) x y (.var z) φ rfl hcap
    ⟨hmax, fun _ m => False.elim (List.not_mem_nil m), fun _ m => False.elim (List.not_mem_nil m)⟩
    hbase hstep
  dsimp only [φ, substNumSO, NumTerm.substNum] at hind
  simp only [show d ≠ x by omega, ↓reduceIte] at hind
  refine .cut (substNumSO x (.var z) φ)
    (.weaken (fun _ m => False.elim (List.not_mem_nil m)) (fun _ md => by
        rcases List.mem_cons.mp md with rfl | m0
        · dsimp only [φ, substNumSO, NumTerm.substNum]; simp only [show d ≠ x by omega, ↓reduceIte]
          exact List.mem_cons_self
        · exact False.elim (List.not_mem_nil m0)) hind) ?_
  refine .orL ?_ ?_
  · exact .weaken (fun _ mg => by
        rcases List.mem_cons.mp mg with rfl | m1
        · exact List.Mem.head _
        · rcases List.mem_cons.mp m1 with rfl | m2
          · exact List.Mem.tail _ (List.Mem.head _)
          · exact False.elim (List.not_mem_nil m2)) (fun _ m => False.elim (List.not_mem_nil m))
      (v1_s0_0 (Γ := [(SigmaB0Form.le (.var x) (.var a)).substNum x (.var z), .lt (.var a) (.var z)])
        fun ρ _ hall => by
          have h1 := hall _ List.mem_cons_self
          have h2 := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
          rw [satSigmaB0_substNum] at h1
          dsimp only [satSigmaB0] at h1 h2; rw [decide_eq_true_eq] at h1 h2
          dsimp only [NumTerm.eval, NumTerm.evalLen] at h1 h2
          rw [updateEnv_same, updateEnv_ne _ _ (by omega : a ≠ x)] at h1; omega)
  · refine v1_bExL_any (x + 2) fun d1 hd1 _ => ?_
    simp only [NumTerm.substNum, show d ≠ x by omega, ↓reduceIte, substNumSO]
    refine .bExR (.var d1) rfl
      (.ax List.mem_cons_self List.mem_cons_self) ?_
    exact .weaken (fun _ mg => by
        rcases List.mem_cons.mp mg with rfl | m1
        · exact List.Mem.tail _ (List.Mem.head _)
        · exact False.elim (List.not_mem_nil m1))
      (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
        fun m0 => False.elim (List.not_mem_nil m0))
      (v1_s0_1
        (Γ := [((SigmaB0Form.eq (.add (.add (.var d) (.var a)) .one) (.var x)).substNum x (.var z)).substNum
          d (.var d1)])
        (d := (SigmaB0Form.eq (.add (.add (.var d) (.var a)) .one) (.var z)).substNum d (.var d1))
        fun ρ _ hall => by
          have h := hall _ List.mem_cons_self
          rw [satSigmaB0_substNum, satSigmaB0_substNum] at h; rw [satSigmaB0_substNum]
          dsimp only [satSigmaB0] at h ⊢; rw [decide_eq_true_eq] at h ⊢
          dsimp only [NumTerm.eval, NumTerm.evalLen] at h ⊢
          rw [updateEnv_ne _ _ (by omega : d ≠ x), updateEnv_same, updateEnv_ne _ _ (by omega : a ≠ x),
            updateEnv_ne _ _ ha, updateEnv_same, updateEnv_ne _ _ (by omega : z ≠ d)] at h
          rw [updateEnv_same, updateEnv_ne _ _ ha, updateEnv_ne _ _ (by omega : z ≠ d)]; exact h)

/-- Semantic evaluation of `binMinForm A B R nBase`. -/
theorem sat_binMinForm' (ρ : Nat → Nat) (σ : Nat → List Bool) (A B R nBase : Nat) :
    satSigmaB0 ρ σ (binMinForm A B R nBase) =
      decide (binWordToNat (σ R) = min (binWordToNat (σ A)) (binWordToNat (σ B))) := by
  dsimp only [binMinForm]; simp only [satSigmaB0, sat_binLeForm, sat_binEqForm]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not]
  rcases Nat.lt_or_ge (binWordToNat (σ B)) (binWordToNat (σ A)) with hlt | hle
  · rw [Nat.min_eq_right (Nat.le_of_lt hlt)]
    exact ⟨fun h => h.elim (fun h1 => absurd hlt (Nat.not_lt.mpr h1.1)) And.right,
      fun h => Or.inr ⟨Nat.not_le.mpr hlt, h⟩⟩
  · rw [Nat.min_eq_left hle]
    exact ⟨fun h => h.elim And.right (fun h2 => absurd hle h2.1), fun h => Or.inl ⟨hle, h⟩⟩

/-- Updating string variable `Z` unused in `t` preserves `t.evalLen`. -/
theorem evalLen_updateStr_unused' {Z : Nat} (w : List Bool) (ρ : Nat → Nat) (σ : Nat → List Bool) :
    ∀ {t : NumTerm}, t.hasStrVar Z = false →
      NumTerm.evalLen ρ (fun X => (updateEnv σ Z w X).length) t = NumTerm.evalLen ρ (fun X => (σ X).length) t
  | .var _, _ | .zero, _ | .one, _ => rfl
  | .len X, h => by
      dsimp only [NumTerm.hasStrVar] at h
      dsimp only [NumTerm.evalLen]; rw [updateEnv_ne _ _ (decide_eq_false_iff_not.mp h)]
  | .add t₁ t₂, h => by
      dsimp only [NumTerm.hasStrVar] at h; rcases Bool.or_eq_false_iff.mp h with ⟨h1, h2⟩
      exact congrArg₂ (· + ·) (evalLen_updateStr_unused' w ρ σ h1) (evalLen_updateStr_unused' w ρ σ h2)
  | .mul t₁ t₂, h => by
      dsimp only [NumTerm.hasStrVar] at h; rcases Bool.or_eq_false_iff.mp h with ⟨h1, h2⟩
      exact congrArg₂ (· * ·) (evalLen_updateStr_unused' w ρ σ h1) (evalLen_updateStr_unused' w ρ σ h2)

/-- Constructive bounded-minimum string existence (`min(A, B)`) in `V¹`. -/
theorem v1_min_exists (A B R nB : Nat) (tW : NumTerm) {Γ Δ : List SOForm}
    (htW_R : tW.hasStrVar R = false) (htW_mv : tW.maxVar < nB + 2)
    (hAR : A ≠ R) (hBR : B ≠ R)
    (hB_bd : V1SOProof Γ (.s0 (hasBitLenLeForm B tW (nB + 2)) :: Δ)) :
    V1SOProof Γ (.exStr R tW (.s0 (binMinForm A B R nB)) :: Δ) := by
  let vi := max tW.maxVar (nB + 2) + 1
  let minBit : SigmaB0Form :=
    .or (.and (binLeForm A B nB) (.mem (.var vi) A))
        (.and (.neg (binLeForm A B nB)) (.mem (.var vi) B))
  have hR_bit : minBit.hasStrVar R = false := by
    have hAB := hasStrVarS0_binForms_eq_false A B nB hAR hBR
    dsimp only [minBit, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
    rw [hAB.2.1, decide_eq_false hAR, decide_eq_false hBR]; rfl
  have hcomp : V1SOProof Γ (.exStr R tW (.s0 (.bAll vi tW (.iff (.mem (.var vi) R) minBit))) :: Δ) :=
    V1SOProof.compR R vi tW minBit htW_R hR_bit (Nat.lt_succ_of_le (Nat.le_max_left _ _))
  refine .cut (.exStr R tW (.s0 (.bAll vi tW (.iff (.mem (.var vi) R) minBit))))
    (.weaken (fun _ m => m) (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
      (fun m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))) hcomp) ?_
  refine v1_exStrL_any (max R (max A (max B (max (maxStrList Γ) (maxStrList Δ))))) fun Z _ _ => ?_
  refine .cut (.s0 (hasBitLenLeForm B tW (nB + 2)))
    (.weaken (fun _ m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))
      (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
        (fun m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))) hB_bd) ?_
  refine .exStrR Z rfl (.ax (List.Mem.tail _ (List.Mem.head _)) List.mem_cons_self) ?_
  dsimp only [renameFreeStrSO]
  have hcp := v1_s0_1
    (Γ := [hasBitLenLeForm B tW (nB + 2), .eq (.len Z) tW,
      renameStrS0 R Z (.bAll vi tW (.iff (.mem (.var vi) R) minBit))])
    (d := renameStrS0 R Z (binMinForm A B R nB)) fun ρ σ hall => by
      have hbl := hall _ List.mem_cons_self
      have hlen := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hbit := hall _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      rw [sat_hasBitLenLeForm htW_mv, decide_eq_true_eq] at hbl
      dsimp only [satSigmaB0] at hlen; rw [decide_eq_true_eq] at hlen
      change (σ Z).length = tW.eval ρ σ at hlen
      rw [satSigmaB0_renameStrS0', sat_binMinForm', decide_eq_true_eq,
        updateEnv_same, updateEnv_ne _ _ hAR, updateEnv_ne _ _ hBR]
      rw [satSigmaB0_renameStrS0'] at hbit
      dsimp only [satSigmaB0] at hbit
      simp only [List.all_eq_true, List.mem_range, satSigmaB0_iff, beq_iff_eq] at hbit
      have hlt_min : min (binWordToNat (σ A)) (binWordToNat (σ B)) < 2 ^ tW.eval ρ σ :=
        Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (bitLen_le_iff_lt_two_pow.mp hbl)
      have hlt_Z : binWordToNat (σ Z) < 2 ^ tW.eval ρ σ := hlen ▸ binWordToNat_lt_two_pow (σ Z)
      rw [← sumPow2Bits_testBit_eq_of_lt (tW.eval ρ σ) (binWordToNat (σ Z)) hlt_Z,
        ← sumPow2Bits_testBit_eq_of_lt (tW.eval ρ σ)
          (min (binWordToNat (σ A)) (binWordToNat (σ B))) hlt_min]
      refine sumPow2Bits_congr fun j hj => ?_
      have hj_t : j < (NumTerm.evalLen ρ (fun X => (updateEnv σ R (σ Z) X).length) tW) := by
        rw [evalLen_updateStr_unused' (σ Z) ρ σ htW_R]; exact hj
      have hj_b := hbit j hj_t
      dsimp only [minBit, satSigmaB0] at hj_b
      simp only [sat_binLeForm, NumTerm.eval, NumTerm.evalLen, updateEnv_same, updateEnv_ne _ _ hAR,
        updateEnv_ne _ _ hBR] at hj_b
      rw [testBit_binWordToNat]
      rcases Decidable.em (binWordToNat (σ A) ≤ binWordToNat (σ B)) with hle | hgt
      · rw [Nat.min_eq_left hle, testBit_binWordToNat]
        simp only [hle, decide_true, Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false] at hj_b
        exact hj_b
      · rw [Nat.min_eq_right (Nat.le_of_not_le hgt), testBit_binWordToNat]
        simp only [hgt, decide_false, Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_or] at hj_b
        exact hj_b
  exact .weaken (fun _ mg => by
      rcases List.mem_cons.mp mg with rfl | m1
      · exact List.Mem.head _
      · rcases List.mem_cons.mp m1 with rfl | m2
        · exact List.Mem.tail _ (List.Mem.head _)
        · rcases List.mem_cons.mp m2 with rfl | m3
          · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
          · exact False.elim (List.not_mem_nil m3))
    (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
      fun m0 => False.elim (List.not_mem_nil m0)) hcp

private def basePV1BitForm : ∀ {k : Nat}, PV1Func false k → (Fin k → Nat) → NumTerm → Nat → SigmaB0Form
  | _, .zero _, _, _, _ => .const false
  | _, .proj i, iv, tIdx, _ => .mem tIdx (iv i)
  | _, .s0, iv, tIdx, nB => s11CodeBitForm iv (.s0 (.cvar 0)) tIdx nB
  | _, .s1, iv, tIdx, nB => s11CodeBitForm iv (.s1 (.cvar 0)) tIdx nB
  | _, .half, iv, tIdx, nB => s11CodeBitForm iv (.half (.cvar 0)) tIdx nB
  | _, .smash, iv, tIdx, nB => s11CodeBitForm iv (.smash (.cvar 0) (.cvar 1)) tIdx nB
  | _, .cond, iv, tIdx, nB =>
      .or (.and (.neg (binZeroForm (iv 0) nB)) (.mem tIdx (iv 1)))
          (.and (binZeroForm (iv 0) nB) (.mem tIdx (iv 2)))
  | _, .eqB, iv, tIdx, nB => .and (.eq tIdx .zero) (binEqForm (iv 0) (iv 1) nB)
  | _, .leB, iv, tIdx, nB => .and (.eq tIdx .zero) (binLeForm (iv 0) (iv 1) nB)
  | _, .comp _ _, _, _, _ => .const false
  | _, .lrn _ _ _ _, _, _, _ => .const false
  | _, .oracleF hb, _, _, _ => by cases hb
  | _, .oracleG hb, _, _, _ => by cases hb

private theorem hasStrVarS0_basePV1BitForm_eq_false {Z : Nat} : ∀ {k : Nat} (f : PV1Func false k)
    (iv : Fin k → Nat) (tIdx : NumTerm) (nB : Nat),
    (∀ i, iv i ≠ Z) → tIdx.hasStrVar Z = false → (basePV1BitForm f iv tIdx nB).hasStrVar Z = false
  | _, .zero _, _, _, _, _, _ => rfl
  | _, .proj i, iv, tIdx, _, hiv, ht => by
      dsimp only [basePV1BitForm, SigmaB0Form.hasStrVar]; rw [ht, decide_eq_false (hiv i)]; rfl
  | _, .s0, iv, tIdx, nB, hiv, ht => hasStrVarS0_s11CodeBitForm_eq_false iv hiv (.s0 (.cvar 0)) tIdx nB ht
  | _, .s1, iv, tIdx, nB, hiv, ht => hasStrVarS0_s11CodeBitForm_eq_false iv hiv (.s1 (.cvar 0)) tIdx nB ht
  | _, .half, iv, tIdx, nB, hiv, ht => hasStrVarS0_s11CodeBitForm_eq_false iv hiv (.half (.cvar 0)) tIdx nB ht
  | _, .smash, iv, tIdx, nB, hiv, ht =>
      hasStrVarS0_s11CodeBitForm_eq_false iv hiv (.smash (.cvar 0) (.cvar 1)) tIdx nB ht
  | _, .cond, iv, tIdx, nB, hiv, ht => by
      have h0 := (hasStrVarS0_binForms_eq_false (iv 0) (iv 0) nB (hiv 0) (hiv 0)).2.2
      dsimp only [basePV1BitForm, SigmaB0Form.hasStrVar]
      rw [h0, ht, decide_eq_false (hiv 1), decide_eq_false (hiv 2)]; rfl
  | _, .eqB, iv, tIdx, nB, hiv, ht => by
      have h0 := (hasStrVarS0_binForms_eq_false (iv 0) (iv 1) nB (hiv 0) (hiv 1)).1
      dsimp only [basePV1BitForm, SigmaB0Form.hasStrVar]; rw [ht, h0]; rfl
  | _, .leB, iv, tIdx, nB, hiv, ht => by
      have h0 := (hasStrVarS0_binForms_eq_false (iv 0) (iv 1) nB (hiv 0) (hiv 1)).2.1
      dsimp only [basePV1BitForm, SigmaB0Form.hasStrVar]; rw [ht, h0]; rfl
  | _, .comp _ _, _, _, _, _, _ => rfl
  | _, .lrn _ _ _ _, _, _, _, _, _ => rfl
  | _, .oracleF hb, _, _, _, _, _ => by cases hb
  | _, .oracleG hb, _, _, _, _, _ => by cases hb

private def isBasePV1Func : ∀ {k : Nat}, PV1Func false k → Bool
  | _, .zero _ | _, .proj _ | _, .s0 | _, .s1 | _, .half | _, .smash
  | _, .cond | _, .eqB | _, .leB => true
  | _, .comp _ _ | _, .lrn _ _ _ _ => false
  | _, .oracleF hb | _, .oracleG hb => by cases hb

private theorem sat_basePV1BitForm {k : Nat} (f : PV1Func false k) (iv : Fin k → Nat)
    (tIdx : NumTerm) (nB : Nat) (hf : isBasePV1Func f = true) (hnB : tIdx.maxVar < nB)
    (ρ : Nat → Nat) (σ : Nat → List Bool) :
    satSigmaB0 ρ σ (basePV1BitForm f iv tIdx nB) =
      (evalPV1Pure f (fun i => binWordToNat (σ (iv i)))).testBit (tIdx.eval ρ σ) := by
  cases f with
  | zero _ => dsimp only [basePV1BitForm, satSigmaB0, evalPV1Pure, evalPV1]; rw [Nat.zero_testBit]
  | proj i =>
      dsimp only [basePV1BitForm, satSigmaB0, evalPV1Pure, evalPV1]
      exact (testBit_binWordToNat (σ (iv i)) (tIdx.eval ρ σ)).symm
  | s0 =>
      dsimp only [basePV1BitForm, evalPV1Pure, evalPV1]
      exact sat_s11CodeBitForm iv σ (.s0 (.cvar 0)) ρ tIdx nB (Nat.lt_of_le_of_lt (Nat.zero_le _) hnB) hnB
  | s1 =>
      dsimp only [basePV1BitForm, evalPV1Pure, evalPV1]
      exact sat_s11CodeBitForm iv σ (.s1 (.cvar 0)) ρ tIdx nB (Nat.lt_of_le_of_lt (Nat.zero_le _) hnB) hnB
  | half =>
      dsimp only [basePV1BitForm, evalPV1Pure, evalPV1]
      exact sat_s11CodeBitForm iv σ (.half (.cvar 0)) ρ tIdx nB (Nat.lt_of_le_of_lt (Nat.zero_le _) hnB) hnB
  | smash =>
      dsimp only [basePV1BitForm, evalPV1Pure, evalPV1]
      exact sat_s11CodeBitForm iv σ (.smash (.cvar 0) (.cvar 1)) ρ tIdx nB (Nat.lt_of_le_of_lt (Nat.zero_le _) hnB) hnB
  | cond =>
      dsimp only [basePV1BitForm, evalPV1Pure, evalPV1]
      dsimp only [satSigmaB0]; rw [sat_binZeroForm]
      rcases Decidable.em (binWordToNat (σ (iv 0)) = 0) with h0 | hne
      · simp only [h0, decide_true, Bool.not_true, Bool.false_and, Bool.true_and, Bool.false_or, ↓reduceIte]
        exact (testBit_binWordToNat (σ (iv 2)) (tIdx.eval ρ σ)).symm
      · simp only [hne, decide_false, Bool.not_false, Bool.true_and, Bool.false_and, Bool.or_false, ↓reduceIte]
        exact (testBit_binWordToNat (σ (iv 1)) (tIdx.eval ρ σ)).symm
  | eqB =>
      dsimp only [basePV1BitForm, evalPV1Pure, evalPV1]
      dsimp only [satSigmaB0]; rw [sat_binEqForm]
      rcases Decidable.em (binWordToNat (σ (iv 0)) = binWordToNat (σ (iv 1))) with heq | hne
      · simp only [heq, decide_true, Bool.and_true, ↓reduceIte]
        change decide (tIdx.eval ρ σ = 0) = Nat.testBit 1 (tIdx.eval ρ σ)
        rcases Nat.eq_zero_or_pos (tIdx.eval ρ σ) with h0 | hpos
        · rw [h0]; rfl
        · have hne0 : tIdx.eval ρ σ ≠ 0 := Nat.ne_of_gt hpos
          simp only [hne0, decide_false]
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (Nat.one_lt_two_pow hne0)]; rfl
      · simp only [hne, decide_false, Bool.and_false, ↓reduceIte, Nat.zero_testBit]
  | leB =>
      dsimp only [basePV1BitForm, evalPV1Pure, evalPV1]
      dsimp only [satSigmaB0]; rw [sat_binLeForm]
      rcases Decidable.em (binWordToNat (σ (iv 0)) ≤ binWordToNat (σ (iv 1))) with hle | hgt
      · simp only [hle, decide_true, Bool.and_true, ↓reduceIte]
        change decide (tIdx.eval ρ σ = 0) = Nat.testBit 1 (tIdx.eval ρ σ)
        rcases Nat.eq_zero_or_pos (tIdx.eval ρ σ) with h0 | hpos
        · rw [h0]; rfl
        · have hne0 : tIdx.eval ρ σ ≠ 0 := Nat.ne_of_gt hpos
          simp only [hne0, decide_false]
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (Nat.one_lt_two_pow hne0)]; rfl
      · simp only [hgt, decide_false, Bool.and_false, ↓reduceIte, Nat.zero_testBit]
  | comp _ _ => cases hf
  | lrn _ _ _ _ => cases hf
  | oracleF hb => cases hb
  | oracleG hb => cases hb

/-- Existence of `pv1FuncEval` output string for base non-recursive `PV₁` functions. -/
theorem v1_pv1FuncEval_exists_base {k : Nat} (f : PV1Func false k)
    (inVars : Fin k → Nat) (outVar nBase sBase : Nat) {Γ Δ : List SOForm}
    (baseS0 : Nat → SigmaB0Form)
    (hpe : ∀ ov sX, pv1FuncEval f inVars ov nBase sX = .s0 (baseS0 ov))
    (hp : 0 < nBase) (hf : isBasePV1Func f = true) (ho_in : ∀ i, outVar ≠ inVars i) :
    V1SOProof Γ (.exStr outVar (polyBoundNumTerm (lenPoly f) (sumInputLens inVars))
      (pv1FuncEval f inVars outVar nBase sBase) :: Δ) := by
  let tL := polyBoundNumTerm (lenPoly f) (sumInputLens inVars)
  have htL_mv : tL.maxVar = 0 := maxVar_polyBoundNumTerm _ _ (maxVar_sumInputLens inVars)
  let Z0 := max outVar (max (finMaxNat inVars) (max (maxStrList Γ) (maxStrList Δ))) + 1
  let vi := max (finMaxNat inVars) 0 + 1
  let bitF := basePV1BitForm f inVars (.var vi) (vi + 1)
  have htL_Z0 : tL.hasStrVar Z0 = false :=
    hasStrVarTerm_polyBound_eq_false _ (hasStrVarTerm_sumInputLens_eq_false inVars fun i =>
      Nat.ne_of_lt (Nat.lt_succ_of_le (Nat.le_trans (le_finMaxNat inVars i)
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))))
  have hbit_Z0 : bitF.hasStrVar Z0 = false :=
    hasStrVarS0_basePV1BitForm_eq_false f inVars (.var vi) (vi + 1)
      (fun i => Nat.ne_of_lt (Nat.lt_succ_of_le (Nat.le_trans (le_finMaxNat inVars i)
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))) rfl
  have hcomp : V1SOProof Γ (.exStr Z0 tL (.s0 (.bAll vi tL (.iff (.mem (.var vi) Z0) bitF))) :: Δ) :=
    V1SOProof.compR Z0 vi tL bitF htL_Z0 hbit_Z0 (by omega)
  refine .cut (.exStr Z0 tL (.s0 (.bAll vi tL (.iff (.mem (.var vi) Z0) bitF))))
    (.weaken (fun _ m => m) (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
      (fun m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))) hcomp) ?_
  refine v1_exStrL_any Z0 fun W hW _ => ?_
  rw [hpe outVar sBase]
  refine .exStrR W rfl (.ax List.mem_cons_self List.mem_cons_self) ?_
  dsimp only [renameFreeStrSO]
  have hW_in : ∀ i, inVars i ≠ W := fun i =>
    Nat.ne_of_lt (Nat.lt_trans (Nat.lt_succ_of_le (Nat.le_trans (le_finMaxNat inVars i)
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))) hW)
  have hcp := v1_s0_1
    (Γ := [.eq (.len W) tL, renameStrS0 Z0 W (.bAll vi tL (.iff (.mem (.var vi) Z0) bitF))])
    (d := renameStrS0 outVar W (baseS0 outVar)) fun ρ σ hall => by
      have hlen := hall _ List.mem_cons_self
      have hbit := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
      dsimp only [satSigmaB0] at hlen; rw [decide_eq_true_eq] at hlen
      change (σ W).length = tL.eval ρ σ at hlen
      rw [satSigmaB0_renameStrS0'] at hbit
      dsimp only [satSigmaB0] at hbit
      simp only [List.all_eq_true, List.mem_range, satSigmaB0_iff, beq_iff_eq] at hbit
      have hval_W : binWordToNat (σ W) = evalPV1Pure f (fun i => binWordToNat (σ (inVars i))) := by
        have hlt_W : binWordToNat (σ W) < 2 ^ tL.eval ρ σ := hlen ▸ binWordToNat_lt_two_pow (σ W)
        have hlt_f : evalPV1Pure f (fun i => binWordToNat (σ (inVars i))) < 2 ^ tL.eval ρ σ := by
          refine bitLen_le_iff_lt_two_pow.mp ?_
          dsimp only [tL]; rw [eval_polyBoundNumTerm]
          exact Nat.le_trans (pv1_rel_poly_bitLen defaultOracleFamily f _)
            ((lenPoly f).eval_mono (maxBitLen_le_sumInputLens inVars ρ σ))
        rw [← sumPow2Bits_testBit_eq_of_lt (tL.eval ρ σ) (binWordToNat (σ W)) hlt_W,
          ← sumPow2Bits_testBit_eq_of_lt (tL.eval ρ σ)
            (evalPV1Pure f (fun i => binWordToNat (σ (inVars i)))) hlt_f]
        refine sumPow2Bits_congr fun j hj => ?_
        have hj_b := hbit j (by
          change j < NumTerm.evalLen ρ (fun X => (updateEnv σ Z0 (σ W) X).length) tL
          rw [evalLen_updateStr_unused' (σ W) ρ σ htL_Z0]; exact hj)
        have hsat_j := sat_basePV1BitForm f inVars (.var vi) (vi + 1) hf (by dsimp [NumTerm.maxVar]; omega)
          (updateEnv ρ vi j) (updateEnv σ Z0 (σ W))
        dsimp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen] at hj_b
        rw [updateEnv_same, updateEnv_same] at hj_b
        have hin_j : (fun i => binWordToNat (updateEnv σ Z0 (σ W) (inVars i))) =
            fun i => binWordToNat (σ (inVars i)) := funext fun i => by
          rw [updateEnv_ne _ _ (Nat.ne_of_lt (Nat.lt_succ_of_le (Nat.le_trans (le_finMaxNat inVars i)
            (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))))]
        dsimp only [NumTerm.eval, NumTerm.evalLen] at hsat_j
        rw [updateEnv_same, hin_j] at hsat_j
        rw [testBit_binWordToNat, hj_b, hsat_j]
      let σ' := updateEnv σ outVar (σ W)
      let sBig := max W (finMaxNat inVars) + 1
      have hsat_s : SOSat ρ σ' (pv1FuncEval f inVars outVar nBase sBig) := by
        rw [pv1FuncEval_sat_iff f inVars outVar nBase sBig ρ σ' hp
          (fun i => Nat.lt_succ_of_le (Nat.le_trans (le_finMaxNat inVars i) (Nat.le_max_right _ _)))
          (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_of_le
            (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_refl _))) hW)) (Nat.le_max_left _ _)))]
        dsimp only [σ']; rw [updateEnv_same, hval_W]
        exact congrArg (evalPV1Pure f) (funext fun i => by rw [updateEnv_ne _ _ (ho_in i).symm])
      rw [hpe outVar sBig] at hsat_s
      rw [satSigmaB0_renameStrS0']; exact hsat_s
  exact .weaken (fun _ mg => by
      rcases List.mem_cons.mp mg with rfl | m1
      · exact List.Mem.head _
      · rcases List.mem_cons.mp m1 with rfl | m2
        · exact List.Mem.tail _ (List.Mem.head _)
        · exact False.elim (List.not_mem_nil m2))
    (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
      fun m0 => False.elim (List.not_mem_nil m0)) hcp

private theorem v1_wrap_bindCompArgs {m k : Nat} (g : PV1Func false m)
    (hs : Fin m → PV1Func false k) (inVars : Fin k → Nat) (mid : Fin m → Nat)
    (W_out nBase sBase : Nat) {Γ Δ : List SOForm}
    (hIn : ∀ i, inVars i < sBase ∨ sBase + pv1StrSpan (.comp g hs) ≤ inVars i)
    (hW_sp : sBase + pv1StrSpan (.comp g hs) < W_out)
    (hW_in : ∀ i, W_out ≠ inVars i)
    (hMid_sp : ∀ j : Fin m, sBase + pv1StrSpan (.comp g hs) < mid j)
    (hMid_eq : ∀ j : Fin m, .s0 (.eq (.len (mid j))
      (polyBoundNumTerm (lenPoly (hs j)) (sumInputLens inVars))) ∈ Γ)
    (hMid_ev : ∀ j : Fin m, pv1FuncEval (hs j) inVars (mid j) nBase (sBase + m) ∈ Γ)
    (hG_ev : pv1FuncEval g mid W_out nBase (sBase + m) ∈ Γ) :
    ∀ (rem idx : Nat) (mid' : Fin m → Nat),
      rem + idx = m →
      (∀ j : Fin m, j.val < idx → mid' j = mid j) →
      (∀ j : Fin m, idx ≤ j.val → mid' j = sBase + j.val) →
      V1SOProof Γ (bindCompArgs m (fun i W => pv1FuncEval (hs i) inVars W nBase (sBase + m))
        (fun i => polyBoundNumTerm (lenPoly (hs i)) (sumInputLens inVars))
        (pv1FuncEval g mid' W_out nBase (sBase + m)) sBase rem idx :: Δ)
  | 0, idx, mid', hsum, hm_lt, _ => by
      dsimp only [bindCompArgs]
      have hmid_eq : mid' = mid := funext fun j => hm_lt j (by omega)
      rw [hmid_eq]; exact .ax hG_ev List.mem_cons_self
  | rem + 1, idx, mid', hsum, hm_lt, hm_ge => by
      have hlt : idx < m := by omega
      dsimp only [bindCompArgs]; simp only [hlt, ↓reduceDIte]
      let Z := mid ⟨idx, hlt⟩
      have hZ_sp : sBase + pv1StrSpan (.comp g hs) < Z := hMid_sp ⟨idx, hlt⟩
      have hZ_g : sBase + m + pv1StrSpan g < Z := by
        have hg := Nat.le_max_left (pv1StrSpan g) (finMaxNat fun j => pv1StrSpan (hs j))
        dsimp only [pv1StrSpan] at hZ_sp; omega
      have hZ_hs : ∀ r : Fin m, sBase + m + pv1StrSpan (hs r) < Z := fun r => by
        have hr := Nat.le_trans (le_finMaxNat (fun j => pv1StrSpan (hs j)) r)
          (Nat.le_max_right (pv1StrSpan g) _)
        dsimp only [pv1StrSpan] at hZ_sp; omega
      have hZ_bs_h : hasBoundStrSO Z (pv1FuncEval (hs ⟨idx, hlt⟩) inVars (sBase + idx) nBase (sBase + m)) =
          false :=
        hasBoundStrSO_pv1FuncEval (hs ⟨idx, hlt⟩) inVars (sBase + idx) nBase (sBase + m) Z
          (Or.inr (Nat.le_of_lt (hZ_hs ⟨idx, hlt⟩)))
      have hZ_bs_bc : hasBoundStrSO Z (bindCompArgs m
          (fun i W => pv1FuncEval (hs i) inVars W nBase (sBase + m))
          (fun i => polyBoundNumTerm (lenPoly (hs i)) (sumInputLens inVars))
          (pv1FuncEval g mid' W_out nBase (sBase + m)) sBase rem (idx + 1)) = false :=
        hasBoundStrSO_bindCompArgs g hs inVars W_out nBase sBase Z
          (Or.inr (Nat.le_of_lt hZ_g)) hZ_hs rem (idx + 1) mid'
      refine .exStrR Z (show hasBoundStrSO Z _ = false by
          dsimp only [hasBoundStrSO]; rw [hZ_bs_h, hZ_bs_bc]; rfl)
        (.ax (hMid_eq ⟨idx, hlt⟩) List.mem_cons_self) ?_
      dsimp only [renameFreeStrSO]
      have hW_in_idx : ∀ i, inVars i ≠ sBase + idx := fun i =>
        (hIn i).elim (fun h => by omega) (fun h => by dsimp only [pv1StrSpan] at h; omega)
      have hW_out_idx : W_out ≠ sBase + idx := by
        dsimp only [pv1StrSpan] at hW_sp; omega
      have hren_h := renameFreeStrSO_pv1FuncEval (sBase + idx) Z (hs ⟨idx, hlt⟩) inVars (sBase + idx)
        nBase (sBase + m) (Or.inl (by omega))
      have hfin_in : (fun i => if inVars i = sBase + idx then Z else inVars i) = inVars :=
        funext fun i => by simp only [hW_in_idx i, ↓reduceIte]
      rw [hfin_in] at hren_h; simp only [↓reduceIte] at hren_h
      have hren_bc := renameFreeStrSO_bindCompArgs g hs inVars W_out nBase sBase (sBase + idx) Z
        rem (idx + 1) mid' (by omega) (by omega) hW_in_idx hW_out_idx
      rw [hren_h, hren_bc]
      refine .andR (.ax (hMid_ev ⟨idx, hlt⟩) List.mem_cons_self) ?_
      let mid'' : Fin m → Nat := fun j => if mid' j = sBase + idx then Z else mid' j
      exact v1_wrap_bindCompArgs g hs inVars mid W_out nBase sBase hIn hW_sp hW_in hMid_sp
        hMid_eq hMid_ev hG_ev rem (idx + 1) mid'' (by omega)
        (fun j hj => by
          dsimp only [mid'']
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h' | heq
          · rw [hm_lt j h']
            have hne : mid j ≠ sBase + idx := by
              have hm := hMid_sp j; dsimp only [pv1StrSpan] at hm; omega
            exact ite_eq_right fun e => absurd e hne
          · rw [hm_ge j (Nat.le_of_eq heq.symm), heq]; simp only [↓reduceIte]
            exact congrArg mid (Fin.ext heq.symm))
        (fun j hj => by
          dsimp only [mid'']; rw [hm_ge j (by omega)]
          exact ite_eq_right fun e => by omega)

private theorem maxStrVarTerm_natConst : ∀ c : Nat, maxStrVarTerm (natConstNumTerm c) = 0
  | 0 => rfl
  | c + 1 => by
      dsimp only [natConstNumTerm, maxStrVarTerm]; rw [maxStrVarTerm_natConst c]; rfl

private theorem maxStrVarTerm_pow (t : NumTerm) : ∀ d : Nat,
    maxStrVarTerm (powNumTerm t d) ≤ maxStrVarTerm t
  | 0 => Nat.zero_le _
  | d + 1 => by dsimp only [powNumTerm, maxStrVarTerm]; exact Nat.max_le.mpr ⟨maxStrVarTerm_pow t d, Nat.le_refl _⟩

/-- `maxStrVarTerm (polyBoundNumTerm p t) ≤ maxStrVarTerm t`. -/
theorem maxStrVarTerm_polyBound (p : PolyBound) (t : NumTerm) :
    maxStrVarTerm (polyBoundNumTerm p t) ≤ maxStrVarTerm t := by
  dsimp only [polyBoundNumTerm, maxStrVarTerm]
  rw [maxStrVarTerm_natConst]
  exact Nat.max_le.mpr ⟨Nat.zero_le _, Nat.le_trans (maxStrVarTerm_pow _ _)
    (Nat.max_le.mpr ⟨Nat.le_refl _, Nat.zero_le _⟩)⟩

/-- `maxStrVarTerm (sumInputLens vs) ≤ finMaxNat vs`. -/
theorem maxStrVarTerm_sumInputLens : ∀ {k : Nat} (vs : Fin k → Nat),
    maxStrVarTerm (sumInputLens vs) ≤ finMaxNat vs
  | 0, _ => Nat.zero_le _
  | _ + 1, vs => by
      dsimp only [sumInputLens, maxStrVarTerm, finMaxNat]
      exact Nat.max_le.mpr ⟨Nat.le_max_left _ _,
        Nat.le_trans (maxStrVarTerm_sumInputLens _) (Nat.le_max_right _ _)⟩

/-- Composition step for constructive `pv1FuncEval` output string existence. -/
theorem v1_pv1FuncEval_exists_comp {m k : Nat} (g : PV1Func false m)
    (hs : Fin m → PV1Func false k) (inVars : Fin k → Nat) (outVar nBase sBase : Nat)
    {Γ Δ : List SOForm} (hp : 0 < nBase)
    (hIn : ∀ i, inVars i < sBase ∨ sBase + pv1StrSpan (.comp g hs) ≤ inVars i)
    (ho : sBase + pv1StrSpan (.comp g hs) ≤ outVar)
    (ho_in : ∀ i, outVar ≠ inVars i)
    (ihs : ∀ (i : Fin m) (Z : Nat) {Γi Δi : List SOForm},
      (∀ r, inVars r < sBase + m ∨ sBase + m + pv1StrSpan (hs i) ≤ inVars r) →
      sBase + m + pv1StrSpan (hs i) ≤ Z → (∀ r, Z ≠ inVars r) →
      V1SOProof Γi (.exStr Z (polyBoundNumTerm (lenPoly (hs i)) (sumInputLens inVars))
        (pv1FuncEval (hs i) inVars Z nBase (sBase + m)) :: Δi))
    (ihg : ∀ (mid : Fin m → Nat) (Zg : Nat) {Γg Δg : List SOForm},
      (∀ j, mid j < sBase + m ∨ sBase + m + pv1StrSpan g ≤ mid j) →
      sBase + m + pv1StrSpan g ≤ Zg → (∀ j, Zg ≠ mid j) →
      V1SOProof Γg (.exStr Zg (polyBoundNumTerm (lenPoly g) (sumInputLens mid))
        (pv1FuncEval g mid Zg nBase (sBase + m)) :: Δg)) :
    V1SOProof Γ (.exStr outVar (polyBoundNumTerm (lenPoly (.comp g hs)) (sumInputLens inVars))
      (pv1FuncEval (.comp g hs) inVars outVar nBase sBase) :: Δ) := by
  let span := pv1StrSpan (.comp g hs)
  let tM := sumInputLens inVars
  let tComp := polyBoundNumTerm (lenPoly (.comp g hs)) tM
  have hrec : ∀ (rem idx : Nat) (mid : Fin m → Nat) (Γacc : List SOForm),
      rem + idx = m →
      (∀ j : Fin m, j.val < idx → sBase + span < mid j) →
      (∀ j : Fin m, j.val < idx → finMaxNat inVars < mid j) →
      (∀ j : Fin m, j.val < idx → .s0 (.eq (.len (mid j)) (polyBoundNumTerm (lenPoly (hs j)) tM)) ∈ Γacc) →
      (∀ j : Fin m, j.val < idx → pv1FuncEval (hs j) inVars (mid j) nBase (sBase + m) ∈ Γacc) →
      V1SOProof (Γ ++ Γacc) (.exStr outVar tComp (pv1FuncEval (.comp g hs) inVars outVar nBase sBase) :: Δ) := by
    intro rem; induction rem with
    | zero =>
        intro idx mid Γacc hsum hMid_sp hMid_in hMid_eq hMid_ev
        let flG := max (sBase + span) (max outVar (max (finMaxNat inVars)
          (max (finMaxNat mid) (max (maxStrList Γ) (max (maxStrList Δ) (maxStrList Γacc))))))
        let Zg := flG + 1
        have hZg_g : sBase + m + pv1StrSpan g ≤ Zg := by
          have hg := Nat.le_max_left (pv1StrSpan g) (finMaxNat fun j => pv1StrSpan (hs j))
          dsimp only [Zg, flG, span, pv1StrSpan]; omega
        have hZg_mid : ∀ j, Zg ≠ mid j := fun j => Nat.ne_of_gt (Nat.lt_succ_of_le
          (Nat.le_trans (le_finMaxNat mid j) (Nat.le_trans (Nat.le_max_left _ _)
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _)
              (Nat.le_max_right _ _))))))
        have hmid_g : ∀ j : Fin m, mid j < sBase + m ∨ sBase + m + pv1StrSpan g ≤ mid j := fun j => by
          have hsp := hMid_sp j (by omega)
          have hg := Nat.le_max_left (pv1StrSpan g) (finMaxNat fun j => pv1StrSpan (hs j))
          dsimp only [span, pv1StrSpan] at hsp; exact Or.inr (by omega)
        have hZg_ex := ihg mid Zg (Γg := Γ ++ Γacc) (Δg := .exStr outVar tComp
            (pv1FuncEval (.comp g hs) inVars outVar nBase sBase) :: Δ) hmid_g hZg_g hZg_mid
        refine .cut (.exStr Zg (polyBoundNumTerm (lenPoly g) (sumInputLens mid))
          (pv1FuncEval g mid Zg nBase (sBase + m))) hZg_ex ?_
        refine v1_exStrL_any flG fun Wg hWg _ => ?_
        have hWg_g : sBase + m + pv1StrSpan g ≤ Wg := by
          have hg := Nat.le_max_left (pv1StrSpan g) (finMaxNat fun j => pv1StrSpan (hs j))
          dsimp only [flG, span, pv1StrSpan] at hWg; omega
        have hWg_in : ∀ r, mid r ≠ Zg := fun r => (hZg_mid r).symm
        have hren_g := renameFreeStrSO_pv1FuncEval Zg Wg g mid Zg nBase (sBase + m) (Or.inr hZg_g)
        have hfin_mid : (fun r => if mid r = Zg then Wg else mid r) = mid :=
          funext fun r => by simp only [hWg_in r, ↓reduceIte]
        rw [hfin_mid] at hren_g; simp only [↓reduceIte] at hren_g; rw [hren_g]
        let vj := nBase + 1
        let pMax := maxPolyFin fun r => lenPoly (hs r)
        let tMid := polyBoundNumTerm pMax tM
        have htM_mv : tM.maxVar = 0 := maxVar_sumInputLens inVars
        have htMid_mv : tMid.maxVar < vj := maxVar_polyBoundNumTerm_lt pMax (by omega)
        have htComp_mv : tComp.maxVar < vj := maxVar_polyBoundNumTerm_lt _ (by omega)
        have htGMid_mv : (polyBoundNumTerm (lenPoly g) tMid).maxVar < vj :=
          maxVar_polyBoundNumTerm_lt _ htMid_mv
        have hMid_bnd : ∀ j : Fin m,
            V1SOProof (Γ ++ Γacc) [.s0 (hasBitLenLeForm (mid j) tMid vj)] := fun j => by
          have hb_j := v1_pv1FuncEval_bitLenBound (hs j) inVars (mid j) nBase (sBase + m) vj tM
            (Γ := (List.finRange k).map fun r => .s0 (hasBitLenLeForm (inVars r) tM vj)) (Δ := [])
            hp (by rw [htM_mv]; omega)
            (fun r => (hIn r).elim (fun h => Or.inl (by omega)) (fun h => by
              have hr := le_finMaxNat (fun r => pv1StrSpan (hs r)) j
              dsimp only [pv1StrSpan] at h; exact Or.inr (by omega)))
            (Or.inr (by
              have hsp := hMid_sp j (by omega)
              have hr := le_finMaxNat (fun r => pv1StrSpan (hs r)) j
              dsimp only [span, pv1StrSpan] at hsp; omega))
            (fun Z hZ1 hZ2 => hasStrVarTerm_sumInputLens_eq_false inVars fun r => by
              have hr := le_finMaxNat (fun u => pv1StrSpan (hs u)) j
              rcases hIn r with h1 | h2 <;> dsimp only [pv1StrSpan] at * <;> omega)
            (fun r => List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩)
          have hin_ok : ∀ r : Fin k, V1SOProof [] [.s0 (hasBitLenLeForm (inVars r) tM vj)] := fun r =>
            v1_s0_1 (Γ := []) (d := hasBitLenLeForm (inVars r) tM vj) fun ρ σ _ => by
              rw [sat_hasBitLenLeForm (by rw [htM_mv]; omega), decide_eq_true_eq]
              exact Nat.le_trans (bitLen_le_maxBitLen (fun i => binWordToNat (σ (inVars i))) r)
                (maxBitLen_le_sumInputLens inVars ρ σ)
          have hcut_in : ∀ (L : List (Fin k)) {Γc Δc : List SOForm},
              (∀ r ∈ L, V1SOProof Γc [.s0 (hasBitLenLeForm (inVars r) tM vj)]) →
              V1SOProof (L.map (fun r => SOForm.s0 (hasBitLenLeForm (inVars r) tM vj)) ++ Γc) Δc →
              V1SOProof Γc Δc := by
            intro L; induction L with
            | nil => exact fun _ p => p
            | cons r rs ihr =>
                intro Γc Δc hok p
                refine ihr (fun u hu => hok u (List.mem_cons_of_mem _ hu)) ?_
                exact v1_cut1L (.s0 (hasBitLenLeForm (inVars r) tM vj))
                  (.weaken (fun _ m => List.mem_append_right _ m) (fun _ m => m) (hok r List.mem_cons_self))
                  (.weaken (fun _ mg => by
                      rcases List.mem_cons.mp mg with rfl | m1
                      · exact List.Mem.head _
                      · rcases List.mem_append.mp m1 with mL | mR
                        · exact List.Mem.tail _ (List.mem_append_left _ mL)
                        · exact List.Mem.tail _ (List.mem_append_right _ mR)) (fun _ m => m) p)
          have hb_j' : V1SOProof [pv1FuncEval (hs j) inVars (mid j) nBase (sBase + m)]
              [.s0 (hasBitLenLeForm (mid j) tMid vj)] :=
            v1_cut1L (.s0 (hasBitLenLeForm (mid j) (polyBoundNumTerm (lenPoly (hs j)) tM) vj))
              (hcut_in (List.finRange k) (fun r _ => .weaken (fun _ m => False.elim (List.not_mem_nil m))
                  (fun _ m => m) (hin_ok r))
                (.weaken (fun _ mg => by
                    rcases List.mem_cons.mp mg with rfl | m1
                    · exact List.mem_append_right _ List.mem_cons_self
                    · exact List.mem_append_left _ m1) (fun _ m => m) hb_j))
              (hasBitLenLeForm_mono (maxVar_polyBoundNumTerm_lt _ (by rw [htM_mv]; omega)) htMid_mv fun ρ σ => by
                rw [eval_polyBoundNumTerm, eval_polyBoundNumTerm]
                exact le_maxPolyFin (fun r => lenPoly (hs r)) j _)
          exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim
              (fun e => e ▸ List.mem_append_right _ (hMid_ev j (by omega)))
              fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m) hb_j'
        have hg_bnd : V1SOProof
            (pv1FuncEval g mid Wg nBase (sBase + m) :: Γ ++ Γacc)
            [.s0 (hasBitLenLeForm Wg tComp vj)] := by
          have hb_g := v1_pv1FuncEval_bitLenBound g mid Wg nBase (sBase + m) vj tMid
            (Γ := (List.finRange m).map fun j => .s0 (hasBitLenLeForm (mid j) tMid vj)) (Δ := [])
            hp htMid_mv hmid_g (Or.inr hWg_g)
            (fun Z hZ1 hZ2 => hasStrVarTerm_polyBound_eq_false pMax
              (hasStrVarTerm_sumInputLens_eq_false inVars fun r => by
                have hg := Nat.le_max_left (pv1StrSpan g) (finMaxNat fun j => pv1StrSpan (hs j))
                rcases hIn r with h1 | h2 <;> dsimp only [pv1StrSpan] at * <;> omega))
            (fun j => List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
          have hcut_m : ∀ (L : List (Fin m)) {Γc Δc : List SOForm},
              (∀ j ∈ L, V1SOProof Γc [.s0 (hasBitLenLeForm (mid j) tMid vj)]) →
              V1SOProof (L.map (fun j => SOForm.s0 (hasBitLenLeForm (mid j) tMid vj)) ++ Γc) Δc →
              V1SOProof Γc Δc := by
            intro L; induction L with
            | nil => exact fun _ p => p
            | cons j js ihm =>
                intro Γc Δc hok p
                refine ihm (fun u hu => hok u (List.mem_cons_of_mem _ hu)) ?_
                exact v1_cut1L (.s0 (hasBitLenLeForm (mid j) tMid vj))
                  (.weaken (fun _ m => List.mem_append_right _ m) (fun _ m => m) (hok j List.mem_cons_self))
                  (.weaken (fun _ mg => by
                      rcases List.mem_cons.mp mg with rfl | m1
                      · exact List.Mem.head _
                      · rcases List.mem_append.mp m1 with mL | mR
                        · exact List.Mem.tail _ (List.mem_append_left _ mL)
                        · exact List.Mem.tail _ (List.mem_append_right _ mR)) (fun _ m => m) p)
          have hb_g' := hcut_m (List.finRange m)
            (fun j _ => .weaken (fun _ m => List.mem_cons_of_mem _ m) (fun _ m => m) (hMid_bnd j))
            (.weaken (fun _ mg => by
                rcases List.mem_cons.mp mg with rfl | m1
                · exact List.mem_append_right _ List.mem_cons_self
                · exact List.mem_append_left _ m1) (fun _ m => m) hb_g)
          exact v1_cut1L (.s0 (hasBitLenLeForm Wg (polyBoundNumTerm (lenPoly g) tMid) vj)) hb_g'
            (hasBitLenLeForm_mono htGMid_mv htComp_mv fun ρ σ => by
              rw [eval_polyBoundNumTerm, eval_polyBoundNumTerm, eval_polyBoundNumTerm]
              exact PolyBound.le_eval_comp _ _ _)
        let Γctx := .s0 (.eq (.len Wg) (polyBoundNumTerm (lenPoly g) (sumInputLens mid))) ::
          pv1FuncEval g mid Wg nBase (sBase + m) :: Γ ++ Γacc
        let Δctx := .exStr outVar tComp (pv1FuncEval (.comp g hs) inVars outVar nBase sBase) :: Δ
        let Wout := max Wg (max flG (max (maxStrList Γctx) (maxStrList Δctx))) + 1
        have hflG_lt : flG < Wout := Nat.lt_trans hWg (Nat.lt_succ_of_le (Nat.le_max_left _ _))
        have hWout_sp : sBase + span < Wout := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hflG_lt
        have hWout_g : sBase + m + pv1StrSpan g ≤ Wout := by
          have hg := Nat.le_max_left (pv1StrSpan g) (finMaxNat fun j => pv1StrSpan (hs j))
          dsimp only [span, pv1StrSpan] at hWout_sp; omega
        have hWout_in : ∀ i, Wout ≠ inVars i := fun i => Nat.ne_of_gt (Nat.lt_of_le_of_lt
          (Nat.le_trans (le_finMaxNat inVars i) (Nat.le_trans (Nat.le_max_left _ _)
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))) hflG_lt)
        have htComp_st : maxStrVarTerm tComp < Wout := Nat.lt_of_le_of_lt
          (Nat.le_trans (maxStrVarTerm_polyBound _ _) (maxStrVarTerm_sumInputLens inVars))
          (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _)
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) hflG_lt)
        refine v1_compR_copy Wout htComp_mv (Nat.ne_of_lt (Nat.lt_succ_of_le (Nat.le_max_left _ _))) htComp_st
          (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_max_left _ _)
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
          (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_max_right _ _)
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))) ?_ ?_
        · exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.Mem.tail _ (List.Mem.head _))
              fun m' => List.Mem.tail _ (List.Mem.tail _ m'))
            (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
              fun m0 => False.elim (List.not_mem_nil m0)) hg_bnd
        · refine v1_cut1L (.s0 (binEqForm Wg Wout 1))
            (v1_wL1 (v1_s0_1 (Γ := [binEqForm Wout Wg 1]) (d := binEqForm Wg Wout 1) fun ρ σ hall => by
              have h := hall _ List.mem_cons_self
              rw [sat_binEqForm, decide_eq_true_eq] at h ⊢; exact h.symm)
              (List.Mem.tail _ (List.Mem.head _))) ?_
          have hcong := v1_pv1FuncEval_outCongr g mid Wg Wout nBase (sBase + m) 1
            (Γ := .s0 (.eq (.len Wout) tComp) :: .s0 (binEqForm Wout Wg 1) :: Γctx) (Δ := []) hp
            hmid_g (Or.inr hWg_g) (Or.inr hWout_g)
          refine v1_cut1L (pv1FuncEval g mid Wout nBase (sBase + m))
            (.weaken (fun _ mg => by
                rcases List.mem_cons.mp mg with rfl | m1
                · exact List.Mem.head _
                · rcases List.mem_cons.mp m1 with rfl | m2
                  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
                  · exact List.Mem.tail _ m2)
              (fun _ m => m) hcong) ?_
          have hW_bs : hasBoundStrSO Wout (pv1FuncEval (.comp g hs) inVars outVar nBase sBase) = false :=
            hasBoundStrSO_pv1FuncEval (.comp g hs) inVars outVar nBase sBase Wout (Or.inr (Nat.le_of_lt hWout_sp))
          refine .exStrR Wout hW_bs (.ax (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) List.mem_cons_self) ?_
          dsimp only [pv1FuncEval]
          have hW_in0 : ∀ i, inVars i ≠ outVar := fun i => (ho_in i).symm
          have hov_s : ∀ j, j < m → outVar ≠ sBase + j := fun j hj => by
            dsimp only [span, pv1StrSpan] at ho; omega
          have hov_bnd : sBase + m + max (pv1StrSpan g) (finMaxNat fun j => pv1StrSpan (hs j)) ≤ outVar := by
            dsimp only [span, pv1StrSpan] at ho; omega
          rw [renameFreeStrSO_bindCompArgs_ov g hs inVars outVar Wout nBase sBase m 0
            (fun j => sBase + j.val) (Nat.le_refl m) hov_bnd hW_in0 (fun j => (hov_s j.val j.isLt).symm)]
          exact v1_wrap_bindCompArgs g hs inVars mid Wout nBase sBase hIn hWout_sp hWout_in
            (fun j => hMid_sp j (by omega))
            (fun j => List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
              (List.Mem.tail _ (List.Mem.tail _ (List.mem_append_right _ (hMid_eq j (by omega)))))))))
            (fun j => List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
              (List.Mem.tail _ (List.Mem.tail _ (List.mem_append_right _ (hMid_ev j (by omega)))))))))
            (List.Mem.head _) m 0 (fun j => sBase + j.val) (Nat.add_zero m)
            (fun _ h => absurd h (Nat.not_lt_zero _)) (fun _ _ => rfl)
    | succ rem ih =>
        intro idx mid Γacc hsum hMid_sp hMid_in hMid_eq hMid_ev
        have hlt : idx < m := by omega
        let fl := max (sBase + span) (max outVar (max (finMaxNat inVars)
          (max (maxStrList Γ) (max (maxStrList Δ) (maxStrList Γacc)))))
        let Ztmp := fl + 1
        have hZ_hs : sBase + m + pv1StrSpan (hs ⟨idx, hlt⟩) ≤ Ztmp := by
          have hr := Nat.le_trans (le_finMaxNat (fun j => pv1StrSpan (hs j)) ⟨idx, hlt⟩)
            (Nat.le_max_right (pv1StrSpan g) _)
          dsimp only [Ztmp, fl, span, pv1StrSpan]; omega
        have hZ_in : ∀ r, Ztmp ≠ inVars r := fun r => Nat.ne_of_gt (Nat.lt_succ_of_le
          (Nat.le_trans (le_finMaxNat inVars r) (Nat.le_trans (Nat.le_max_left _ _)
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))))
        have hIn_i : ∀ r, inVars r < sBase + m ∨ sBase + m + pv1StrSpan (hs ⟨idx, hlt⟩) ≤ inVars r :=
          fun r => (hIn r).elim (fun h => Or.inl (by omega)) (fun h => by
            have hr := Nat.le_trans (le_finMaxNat (fun j => pv1StrSpan (hs j)) ⟨idx, hlt⟩)
              (Nat.le_max_right (pv1StrSpan g) _)
            dsimp only [pv1StrSpan] at h; exact Or.inr (by omega))
        have hEx := ihs ⟨idx, hlt⟩ Ztmp (Γi := Γ ++ Γacc)
          (Δi := .exStr outVar tComp (pv1FuncEval (.comp g hs) inVars outVar nBase sBase) :: Δ)
          hIn_i hZ_hs hZ_in
        refine .cut (.exStr Ztmp (polyBoundNumTerm (lenPoly (hs ⟨idx, hlt⟩)) tM)
          (pv1FuncEval (hs ⟨idx, hlt⟩) inVars Ztmp nBase (sBase + m))) hEx ?_
        refine v1_exStrL_any fl fun Widx hWidx _ => ?_
        have hW_in : ∀ r, inVars r ≠ Ztmp := fun r => (hZ_in r).symm
        have hren := renameFreeStrSO_pv1FuncEval Ztmp Widx (hs ⟨idx, hlt⟩) inVars Ztmp nBase (sBase + m)
          (Or.inr hZ_hs)
        have hfin : (fun r => if inVars r = Ztmp then Widx else inVars r) = inVars :=
          funext fun r => by simp only [hW_in r, ↓reduceIte]
        rw [hfin] at hren; simp only [↓reduceIte] at hren; rw [hren]
        let mid' : Fin m → Nat := fun j => if j.val = idx then Widx else mid j
        have hnext := ih (idx + 1) mid'
          (.s0 (.eq (.len Widx) (polyBoundNumTerm (lenPoly (hs ⟨idx, hlt⟩)) tM)) ::
            pv1FuncEval (hs ⟨idx, hlt⟩) inVars Widx nBase (sBase + m) :: Γacc) (by omega)
          (fun j hj => by
            dsimp only [mid']
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | heq
            · simp only [show j.val ≠ idx by omega, ↓reduceIte]; exact hMid_sp j hj'
            · simp only [heq, ↓reduceIte]; exact Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hWidx)
          (fun j hj => by
            dsimp only [mid']
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | heq
            · simp only [show j.val ≠ idx by omega, ↓reduceIte]; exact hMid_in j hj'
            · simp only [heq, ↓reduceIte]
              exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _)
                (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) hWidx)
          (fun j hj => by
            dsimp only [mid']
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | heq
            · simp only [show j.val ≠ idx by omega, ↓reduceIte]
              exact List.Mem.tail _ (List.Mem.tail _ (hMid_eq j hj'))
            · have e : j = ⟨idx, hlt⟩ := Fin.ext heq
              subst e; simp only [↓reduceIte]; exact List.Mem.head _)
          (fun j hj => by
            dsimp only [mid']
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | heq
            · simp only [show j.val ≠ idx by omega, ↓reduceIte]
              exact List.Mem.tail _ (List.Mem.tail _ (hMid_ev j hj'))
            · have e : j = ⟨idx, hlt⟩ := Fin.ext heq
              subst e; simp only [↓reduceIte]; exact List.Mem.tail _ (List.Mem.head _))
        exact .weaken (fun _ mg => by
            rcases List.mem_append.mp mg with mΓ | mAcc
            · exact List.Mem.tail _ (List.Mem.tail _ (List.mem_append_left Γacc mΓ))
            · rcases List.mem_cons.mp mAcc with rfl | m1
              · exact List.Mem.head _
              · rcases List.mem_cons.mp m1 with rfl | m2
                · exact List.Mem.tail _ (List.Mem.head _)
                · exact List.Mem.tail _ (List.Mem.tail _ (List.mem_append_right Γ m2)))
          (fun _ m => m) hnext
  have hfin := hrec m 0 (fun _ => 0) [] (Nat.add_zero m)
    (fun _ h => absurd h (Nat.not_lt_zero _)) (fun _ h => absurd h (Nat.not_lt_zero _))
    (fun _ h => absurd h (Nat.not_lt_zero _)) (fun _ h => absurd h (Nat.not_lt_zero _))
  rwa [List.append_nil] at hfin

/-- Decidable check whether first-sort variable `z` is bound in an `SOForm`. -/
def hasSOBinder (z : Nat) : SOForm → Bool
  | .s0 _ => false
  | .and φ ψ | .or φ ψ => hasSOBinder z φ || hasSOBinder z ψ
  | .bAll w _ φ | .bEx w _ φ => decide (w = z) || hasSOBinder z φ
  | .exStr _ _ φ | .allStr _ _ φ => hasSOBinder z φ

/-- Fresh first-sort variable `z > maxNumVarSO φ` is not bound in `φ`. -/
theorem hasSOBinder_of_gt {z : Nat} : ∀ {φ : SOForm},
    maxNumVarSO φ < z → hasSOBinder z φ = false
  | .s0 _, _ => rfl
  | .and _ _, h | .or _ _, h => by
      dsimp only [maxNumVarSO] at h; dsimp only [hasSOBinder]
      rw [hasSOBinder_of_gt (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h),
        hasSOBinder_of_gt (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h)]; rfl
  | .bAll w _ _, h | .bEx w _ _, h => by
      dsimp only [maxNumVarSO] at h; dsimp only [hasSOBinder]
      rw [decide_eq_false (by omega),
        hasSOBinder_of_gt (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) h)]; rfl
  | .exStr _ _ _, h | .allStr _ _ _, h => by
      dsimp only [maxNumVarSO] at h; dsimp only [hasSOBinder]
      exact hasSOBinder_of_gt (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h)

/-- `substNumSO` preserves bound first-sort variables (`hasSOBinder z`). -/
theorem hasSOBinder_substNumSO (z x : Nat) (s : NumTerm) :
    ∀ φ : SOForm, hasSOBinder z (substNumSO x s φ) = hasSOBinder z φ
  | .s0 _ => rfl
  | .and φ ψ | .or φ ψ => by
      dsimp only [substNumSO, hasSOBinder]
      rw [hasSOBinder_substNumSO z x s φ, hasSOBinder_substNumSO z x s ψ]
  | .bAll w _ φ | .bEx w _ φ => by
      dsimp only [substNumSO, hasSOBinder]
      rcases Decidable.em (w = x) with h | h <;>
        simp only [h, ↓reduceIte, hasSOBinder_substNumSO z x s φ]
  | .exStr _ _ φ | .allStr _ _ φ => hasSOBinder_substNumSO z x s φ

/-- `renameFreeStrSO` preserves bound first-sort variables (`hasSOBinder z`). -/
theorem hasSOBinder_renameFreeStrSO (z Y Z : Nat) :
    ∀ φ : SOForm, hasSOBinder z (renameFreeStrSO Y Z φ) = hasSOBinder z φ
  | .s0 _ => rfl
  | .and φ ψ | .or φ ψ => by
      dsimp only [renameFreeStrSO, hasSOBinder]
      rw [hasSOBinder_renameFreeStrSO z Y Z φ, hasSOBinder_renameFreeStrSO z Y Z ψ]
  | .bAll _ _ φ | .bEx _ _ φ => by
      dsimp only [renameFreeStrSO, hasSOBinder]; rw [hasSOBinder_renameFreeStrSO z Y Z φ]
  | .exStr X _ φ | .allStr X _ φ => by
      dsimp only [renameFreeStrSO, hasSOBinder]
      rcases Decidable.em (X = Y) with h | h <;>
        simp only [h, ↓reduceIte, hasSOBinder_renameFreeStrSO z Y Z φ]

/-- Capture-avoidance criterion for `substNumSO x s φ` from `hasSOBinder`. -/
theorem noCaptureSubstSO_of_hasSOBinder (x : Nat) (s : NumTerm)
    (hs : ∀ X, s.hasStrVar X = false) :
    ∀ {φ : SOForm}, (∀ z, hasNumVarTerm z s = true → hasSOBinder z φ = false) →
      noCaptureSubstSO x s φ = true
  | .s0 _, _ => rfl
  | .and φ ψ, h | .or φ ψ, h => by
      dsimp only [noCaptureSubstSO]
      rw [noCaptureSubstSO_of_hasSOBinder x s hs (fun z hz => by
          have := h z hz; dsimp only [hasSOBinder] at this
          exact (Bool.or_eq_false_iff.mp this).1),
        noCaptureSubstSO_of_hasSOBinder x s hs (fun z hz => by
          have := h z hz; dsimp only [hasSOBinder] at this
          exact (Bool.or_eq_false_iff.mp this).2)]; rfl
  | .bAll w _ φ, h | .bEx w _ φ, h => by
      dsimp only [noCaptureSubstSO]
      rcases Decidable.em (w = x) with he | hne
      · simp only [he, ↓reduceIte]
      · simp only [hne, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true']
        refine ⟨?_, noCaptureSubstSO_of_hasSOBinder x s hs (fun z hz => by
          have := h z hz; dsimp only [hasSOBinder] at this
          exact (Bool.or_eq_false_iff.mp this).2)⟩
        cases hzw : hasNumVarTerm w s with
        | false => rfl
        | true =>
            have hb := h w hzw
            dsimp only [hasSOBinder] at hb; simp at hb
  | .exStr X _ φ, h | .allStr X _ φ, h => by
      dsimp only [noCaptureSubstSO]; rw [hs X]
      exact noCaptureSubstSO_of_hasSOBinder x s hs h

private theorem hasStrVarTerm_substNum_of_false {Y x : Nat} {s : NumTerm} (hs : s.hasStrVar Y = false) :
    ∀ {t : NumTerm}, t.hasStrVar Y = false → (t.substNum x s).hasStrVar Y = false
  | .var z, h => by
      dsimp only [NumTerm.substNum]
      rcases Decidable.em (z = x) with hz | hz
      · simp only [hz, ↓reduceIte, hs]
      · simp only [hz, ↓reduceIte, h]
  | .zero, _ | .one, _ => rfl
  | .len _, h => h
  | .add _ _, h | .mul _ _, h => by
      dsimp only [NumTerm.hasStrVar, NumTerm.substNum] at h ⊢
      rcases Bool.or_eq_false_iff.mp h with ⟨h1, h2⟩
      rw [hasStrVarTerm_substNum_of_false hs h1, hasStrVarTerm_substNum_of_false hs h2]; rfl

private theorem hasStrVarTerm_mapVar (Y : Nat) (f : Nat → Nat) :
    ∀ t : NumTerm, (t.mapVar f).hasStrVar Y = t.hasStrVar Y
  | .var _ | .zero | .one | .len _ => rfl
  | .add t₁ t₂ | .mul t₁ t₂ => by
      dsimp only [NumTerm.mapVar, NumTerm.hasStrVar]
      rw [hasStrVarTerm_mapVar Y f t₁, hasStrVarTerm_mapVar Y f t₂]

private theorem hasStrVar_freshen (Y : Nat) :
    ∀ (φ : SigmaB0Form) (ren : Nat → Nat) (next : Nat),
      (φ.freshen ren next).1.hasStrVar Y = φ.hasStrVar Y
  | .eq t₁ t₂, ren, _ | .le t₁ t₂, ren, _ | .lt t₁ t₂, ren, _ => by
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.hasStrVar]
      rw [hasStrVarTerm_mapVar, hasStrVarTerm_mapVar]
  | .mem t _, ren, _ => by
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.hasStrVar]; rw [hasStrVarTerm_mapVar]
  | .const _, _, _ => rfl
  | .neg φ, ren, next => hasStrVar_freshen Y φ ren next
  | .and φ ψ, ren, next | .or φ ψ, ren, next => by
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.hasStrVar]
      rw [hasStrVar_freshen Y φ ren next, hasStrVar_freshen Y ψ ren _]
  | .bAll _ b φ, ren, next | .bEx _ b φ, ren, next => by
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.hasStrVar]
      rw [hasStrVarTerm_mapVar, hasStrVar_freshen Y φ _ _]

private theorem hasStrVarS0_substNumRaw_of_false {Y x : Nat} {s : NumTerm}
    (hs : s.hasStrVar Y = false) :
    ∀ (φ : SigmaB0Form), φ.hasStrVar Y = false → (φ.substNumRaw x s).hasStrVar Y = false
  | .eq _ _ => fun h => by
      dsimp only [SigmaB0Form.hasStrVar, SigmaB0Form.substNumRaw] at h ⊢
      rcases Bool.or_eq_false_iff.mp h with ⟨h1, h2⟩
      rw [hasStrVarTerm_substNum_of_false hs h1, hasStrVarTerm_substNum_of_false hs h2]; rfl
  | .le _ _ => fun h => by
      dsimp only [SigmaB0Form.hasStrVar, SigmaB0Form.substNumRaw] at h ⊢
      rcases Bool.or_eq_false_iff.mp h with ⟨h1, h2⟩
      rw [hasStrVarTerm_substNum_of_false hs h1, hasStrVarTerm_substNum_of_false hs h2]; rfl
  | .lt _ _ => fun h => by
      dsimp only [SigmaB0Form.hasStrVar, SigmaB0Form.substNumRaw] at h ⊢
      rcases Bool.or_eq_false_iff.mp h with ⟨h1, h2⟩
      rw [hasStrVarTerm_substNum_of_false hs h1, hasStrVarTerm_substNum_of_false hs h2]; rfl
  | .mem _ _ => fun h => by
      dsimp only [SigmaB0Form.hasStrVar, SigmaB0Form.substNumRaw] at h ⊢
      rcases Bool.or_eq_false_iff.mp h with ⟨h1, h2⟩
      rw [hasStrVarTerm_substNum_of_false hs h1, h2]; rfl
  | .const _ => fun _ => rfl
  | .neg φ => fun h => hasStrVarS0_substNumRaw_of_false hs φ h
  | .and φ ψ => fun h => by
      dsimp only [SigmaB0Form.hasStrVar, SigmaB0Form.substNumRaw] at h ⊢
      rcases Bool.or_eq_false_iff.mp h with ⟨h1, h2⟩
      rw [hasStrVarS0_substNumRaw_of_false hs φ h1, hasStrVarS0_substNumRaw_of_false hs ψ h2]; rfl
  | .or φ ψ => fun h => by
      dsimp only [SigmaB0Form.hasStrVar, SigmaB0Form.substNumRaw] at h ⊢
      rcases Bool.or_eq_false_iff.mp h with ⟨h1, h2⟩
      rw [hasStrVarS0_substNumRaw_of_false hs φ h1, hasStrVarS0_substNumRaw_of_false hs ψ h2]; rfl
  | .bAll w _ φ => fun h => by
      dsimp only [SigmaB0Form.hasStrVar, SigmaB0Form.substNumRaw] at h ⊢
      rcases Bool.or_eq_false_iff.mp h with ⟨h1, h2⟩
      rw [hasStrVarTerm_substNum_of_false hs h1]
      rcases Decidable.em (w = x) with hw | hw
      · simp only [hw, ↓reduceIte, h2]; rfl
      · simp only [hw, ↓reduceIte, hasStrVarS0_substNumRaw_of_false hs φ h2]; rfl
  | .bEx w _ φ => fun h => by
      dsimp only [SigmaB0Form.hasStrVar, SigmaB0Form.substNumRaw] at h ⊢
      rcases Bool.or_eq_false_iff.mp h with ⟨h1, h2⟩
      rw [hasStrVarTerm_substNum_of_false hs h1]
      rcases Decidable.em (w = x) with hw | hw
      · simp only [hw, ↓reduceIte, h2]; rfl
      · simp only [hw, ↓reduceIte, hasStrVarS0_substNumRaw_of_false hs φ h2]; rfl

private theorem hasStrVar_substNum_of_false {Y x : Nat} {s : NumTerm}
    (hs : s.hasStrVar Y = false) {φ : SigmaB0Form} (h : φ.hasStrVar Y = false) :
    (φ.substNum x s).hasStrVar Y = false := by
  dsimp only [SigmaB0Form.substNum]
  exact hasStrVarS0_substNumRaw_of_false hs _ (by rw [hasStrVar_freshen]; exact h)

private theorem hasStrVarTerm_renameStrTerm_ne {Y A B : Nat} (hYA : Y ≠ A) (hYB : Y ≠ B) :
    ∀ {t : NumTerm}, t.hasStrVar Y = false → (renameStrTerm A B t).hasStrVar Y = false
  | .var _, _ | .zero, _ | .one, _ => rfl
  | .len X, h => by
      dsimp only [NumTerm.hasStrVar, renameStrTerm] at h ⊢
      rcases Decidable.em (X = A) with rfl | hXA
      · simp only [↓reduceIte]; exact decide_eq_false hYB.symm
      · simp only [hXA, ↓reduceIte, h]
  | .add _ _, h | .mul _ _, h => by
      dsimp only [NumTerm.hasStrVar, renameStrTerm] at h ⊢
      rcases Bool.or_eq_false_iff.mp h with ⟨h1, h2⟩
      rw [hasStrVarTerm_renameStrTerm_ne hYA hYB h1, hasStrVarTerm_renameStrTerm_ne hYA hYB h2]; rfl

private theorem hasStrVar_renameStrS0_ne {Y A B : Nat} (hYA : Y ≠ A) (hYB : Y ≠ B) :
    ∀ (φ : SigmaB0Form), φ.hasStrVar Y = false → (renameStrS0 A B φ).hasStrVar Y = false
  | .eq _ _ => fun h => by
      dsimp only [SigmaB0Form.hasStrVar, renameStrS0] at h ⊢
      rcases Bool.or_eq_false_iff.mp h with ⟨h1, h2⟩
      rw [hasStrVarTerm_renameStrTerm_ne hYA hYB h1, hasStrVarTerm_renameStrTerm_ne hYA hYB h2]; rfl
  | .le _ _ => fun h => by
      dsimp only [SigmaB0Form.hasStrVar, renameStrS0] at h ⊢
      rcases Bool.or_eq_false_iff.mp h with ⟨h1, h2⟩
      rw [hasStrVarTerm_renameStrTerm_ne hYA hYB h1, hasStrVarTerm_renameStrTerm_ne hYA hYB h2]; rfl
  | .lt _ _ => fun h => by
      dsimp only [SigmaB0Form.hasStrVar, renameStrS0] at h ⊢
      rcases Bool.or_eq_false_iff.mp h with ⟨h1, h2⟩
      rw [hasStrVarTerm_renameStrTerm_ne hYA hYB h1, hasStrVarTerm_renameStrTerm_ne hYA hYB h2]; rfl
  | .mem _ X => fun h => by
      dsimp only [SigmaB0Form.hasStrVar, renameStrS0] at h ⊢
      rcases Bool.or_eq_false_iff.mp h with ⟨h1, h2⟩
      rw [hasStrVarTerm_renameStrTerm_ne hYA hYB h1]
      rcases Decidable.em (X = A) with rfl | hXA
      · simp only [↓reduceIte]; rw [decide_eq_false hYB.symm]; rfl
      · simp only [hXA, ↓reduceIte, h2]; rfl
  | .const _ => fun _ => rfl
  | .neg φ => fun h => hasStrVar_renameStrS0_ne hYA hYB φ h
  | .and φ ψ => fun h => by
      dsimp only [SigmaB0Form.hasStrVar, renameStrS0] at h ⊢
      rcases Bool.or_eq_false_iff.mp h with ⟨h1, h2⟩
      rw [hasStrVar_renameStrS0_ne hYA hYB φ h1, hasStrVar_renameStrS0_ne hYA hYB ψ h2]; rfl
  | .or φ ψ => fun h => by
      dsimp only [SigmaB0Form.hasStrVar, renameStrS0] at h ⊢
      rcases Bool.or_eq_false_iff.mp h with ⟨h1, h2⟩
      rw [hasStrVar_renameStrS0_ne hYA hYB φ h1, hasStrVar_renameStrS0_ne hYA hYB ψ h2]; rfl
  | .bAll _ _ φ => fun h => by
      dsimp only [SigmaB0Form.hasStrVar, renameStrS0] at h ⊢
      rcases Bool.or_eq_false_iff.mp h with ⟨h1, h2⟩
      rw [hasStrVarTerm_renameStrTerm_ne hYA hYB h1, hasStrVar_renameStrS0_ne hYA hYB φ h2]; rfl
  | .bEx _ _ φ => fun h => by
      dsimp only [SigmaB0Form.hasStrVar, renameStrS0] at h ⊢
      rcases Bool.or_eq_false_iff.mp h with ⟨h1, h2⟩
      rw [hasStrVarTerm_renameStrTerm_ne hYA hYB h1, hasStrVar_renameStrS0_ne hYA hYB φ h2]; rfl

private theorem hasFreeStrSO_substNumSO (Y x : Nat) (s : NumTerm)
    (hs : s.hasStrVar Y = false) : ∀ (φ : SOForm),
    hasFreeStrSO Y φ = false → hasFreeStrSO Y (substNumSO x s φ) = false
  | .s0 θ => fun h => by
      dsimp only [substNumSO, hasFreeStrSO] at h ⊢
      exact hasStrVar_substNum_of_false (hs := hs) h
  | .and φ ψ => fun h => by
      dsimp only [substNumSO, hasFreeStrSO] at h ⊢
      rcases Bool.or_eq_false_iff.mp h with ⟨h1, h2⟩
      rw [hasFreeStrSO_substNumSO Y x s hs φ h1, hasFreeStrSO_substNumSO Y x s hs ψ h2]; rfl
  | .or φ ψ => fun h => by
      dsimp only [substNumSO, hasFreeStrSO] at h ⊢
      rcases Bool.or_eq_false_iff.mp h with ⟨h1, h2⟩
      rw [hasFreeStrSO_substNumSO Y x s hs φ h1, hasFreeStrSO_substNumSO Y x s hs ψ h2]; rfl
  | .bAll w _ φ => fun h => by
      dsimp only [substNumSO, hasFreeStrSO] at h ⊢
      rcases Bool.or_eq_false_iff.mp h with ⟨hb, hφ⟩
      rw [hasStrVarTerm_substNum_of_false hs hb]
      rcases Decidable.em (w = x) with hw | hw
      · simp only [hw, ↓reduceIte, hφ]; rfl
      · simp only [hw, ↓reduceIte, hasFreeStrSO_substNumSO Y x s hs φ hφ]; rfl
  | .bEx w _ φ => fun h => by
      dsimp only [substNumSO, hasFreeStrSO] at h ⊢
      rcases Bool.or_eq_false_iff.mp h with ⟨hb, hφ⟩
      rw [hasStrVarTerm_substNum_of_false hs hb]
      rcases Decidable.em (w = x) with hw | hw
      · simp only [hw, ↓reduceIte, hφ]; rfl
      · simp only [hw, ↓reduceIte, hasFreeStrSO_substNumSO Y x s hs φ hφ]; rfl
  | .exStr X _ φ => fun h => by
      dsimp only [substNumSO, hasFreeStrSO] at h ⊢
      rcases Bool.or_eq_false_iff.mp h with ⟨ht, hφ⟩
      rw [hasStrVarTerm_substNum_of_false hs ht]
      rcases Decidable.em (X = Y) with hX | hX
      · simp only [hX, ↓reduceIte]; rfl
      · simp only [hX, ↓reduceIte] at hφ ⊢
        rw [hasFreeStrSO_substNumSO Y x s hs φ hφ]; rfl
  | .allStr X _ φ => fun h => by
      dsimp only [substNumSO, hasFreeStrSO] at h ⊢
      rcases Bool.or_eq_false_iff.mp h with ⟨ht, hφ⟩
      rw [hasStrVarTerm_substNum_of_false hs ht]
      rcases Decidable.em (X = Y) with hX | hX
      · simp only [hX, ↓reduceIte]; rfl
      · simp only [hX, ↓reduceIte] at hφ ⊢
        rw [hasFreeStrSO_substNumSO Y x s hs φ hφ]; rfl

private theorem hasFreeStrSO_renameFreeStrSO_ne {Y A B : Nat} (hYA : Y ≠ A) (hYB : Y ≠ B) :
    ∀ (φ : SOForm), hasFreeStrSO Y φ = false → hasFreeStrSO Y (renameFreeStrSO A B φ) = false
  | .s0 θ => fun h => by
      dsimp only [renameFreeStrSO, hasFreeStrSO] at h ⊢
      exact hasStrVar_renameStrS0_ne hYA hYB _ h
  | .and φ ψ => fun h => by
      dsimp only [renameFreeStrSO, hasFreeStrSO] at h ⊢
      rcases Bool.or_eq_false_iff.mp h with ⟨h1, h2⟩
      rw [hasFreeStrSO_renameFreeStrSO_ne hYA hYB φ h1, hasFreeStrSO_renameFreeStrSO_ne hYA hYB ψ h2]; rfl
  | .or φ ψ => fun h => by
      dsimp only [renameFreeStrSO, hasFreeStrSO] at h ⊢
      rcases Bool.or_eq_false_iff.mp h with ⟨h1, h2⟩
      rw [hasFreeStrSO_renameFreeStrSO_ne hYA hYB φ h1, hasFreeStrSO_renameFreeStrSO_ne hYA hYB ψ h2]; rfl
  | .bAll _ _ φ => fun h => by
      dsimp only [renameFreeStrSO, hasFreeStrSO] at h ⊢
      rcases Bool.or_eq_false_iff.mp h with ⟨hb, hφ⟩
      rw [hasStrVarTerm_renameStrTerm_ne hYA hYB hb, hasFreeStrSO_renameFreeStrSO_ne hYA hYB φ hφ]; rfl
  | .bEx _ _ φ => fun h => by
      dsimp only [renameFreeStrSO, hasFreeStrSO] at h ⊢
      rcases Bool.or_eq_false_iff.mp h with ⟨hb, hφ⟩
      rw [hasStrVarTerm_renameStrTerm_ne hYA hYB hb, hasFreeStrSO_renameFreeStrSO_ne hYA hYB φ hφ]; rfl
  | .exStr X _ φ => fun h => by
      dsimp only [renameFreeStrSO, hasFreeStrSO] at h ⊢
      rcases Bool.or_eq_false_iff.mp h with ⟨ht, hφ⟩
      rw [hasStrVarTerm_renameStrTerm_ne hYA hYB ht]
      rcases Decidable.em (X = Y) with hXY | hXY
      · simp only [hXY, ↓reduceIte]; rfl
      · simp only [hXY, ↓reduceIte] at hφ ⊢
        rcases Decidable.em (X = A) with hXA | hXA
        · simp only [hXA, ↓reduceIte, hφ]; rfl
        · simp only [hXA, ↓reduceIte, hasFreeStrSO_renameFreeStrSO_ne hYA hYB φ hφ]; rfl
  | .allStr X _ φ => fun h => by
      dsimp only [renameFreeStrSO, hasFreeStrSO] at h ⊢
      rcases Bool.or_eq_false_iff.mp h with ⟨ht, hφ⟩
      rw [hasStrVarTerm_renameStrTerm_ne hYA hYB ht]
      rcases Decidable.em (X = Y) with hXY | hXY
      · simp only [hXY, ↓reduceIte]; rfl
      · simp only [hXY, ↓reduceIte] at hφ ⊢
        rcases Decidable.em (X = A) with hXA | hXA
        · simp only [hXA, ↓reduceIte, hφ]; rfl
        · simp only [hXA, ↓reduceIte, hasFreeStrSO_renameFreeStrSO_ne hYA hYB φ hφ]; rfl

/-- `renameFreeStrSO A B` preserves `hasBoundStrSO Z` when `Z ≠ B`. -/
theorem hasBoundStrSO_renameFreeStrSO_ne {Z A B : Nat} (hZ : Z ≠ B) :
    ∀ (φ : SOForm), hasBoundStrSO Z φ = false → hasBoundStrSO Z (renameFreeStrSO A B φ) = false
  | .s0 _ => fun _ => rfl
  | .and φ ψ => fun h => by
      dsimp only [renameFreeStrSO, hasBoundStrSO] at h ⊢
      rcases Bool.or_eq_false_iff.mp h with ⟨h1, h2⟩
      rw [hasBoundStrSO_renameFreeStrSO_ne hZ φ h1, hasBoundStrSO_renameFreeStrSO_ne hZ ψ h2]; rfl
  | .or φ ψ => fun h => by
      dsimp only [renameFreeStrSO, hasBoundStrSO] at h ⊢
      rcases Bool.or_eq_false_iff.mp h with ⟨h1, h2⟩
      rw [hasBoundStrSO_renameFreeStrSO_ne hZ φ h1, hasBoundStrSO_renameFreeStrSO_ne hZ ψ h2]; rfl
  | .bAll _ _ φ => fun h => hasBoundStrSO_renameFreeStrSO_ne hZ φ h
  | .bEx _ _ φ => fun h => hasBoundStrSO_renameFreeStrSO_ne hZ φ h
  | .exStr X _ φ => fun h => by
      dsimp only [renameFreeStrSO, hasBoundStrSO] at h ⊢
      rcases Bool.or_eq_false_iff.mp h with ⟨h1, h2⟩
      rw [h1]
      rcases Decidable.em (X = A) with hXA | hXA
      · simp only [hXA, ↓reduceIte, h2]; rfl
      · simp only [hXA, ↓reduceIte, hasBoundStrSO_renameFreeStrSO_ne hZ φ h2]; rfl
  | .allStr X _ φ => fun h => by
      dsimp only [renameFreeStrSO, hasBoundStrSO] at h ⊢
      rcases Bool.or_eq_false_iff.mp h with ⟨h1, h2⟩
      rw [h1]
      rcases Decidable.em (X = A) with hXA | hXA
      · simp only [hXA, ↓reduceIte, h2]; rfl
      · simp only [hXA, ↓reduceIte, hasBoundStrSO_renameFreeStrSO_ne hZ φ h2]; rfl

/-- `hasNumVarTerm z (.var y) = decide (y = z)`. -/
theorem hasNumVarTerm_var_iff (z y : Nat) : hasNumVarTerm z (.var y) = decide (y = z) := rfl

/-- `t.maxVar < z` implies `hasNumVarTerm z t = false`. -/
theorem hasNumVarTerm_of_maxVar_lt {x : Nat} :
    ∀ {t : NumTerm}, t.maxVar < x → hasNumVarTerm x t = false
  | .var _, h => by
      dsimp only [NumTerm.maxVar] at h; dsimp only [hasNumVarTerm]; exact decide_eq_false (Nat.ne_of_lt h)
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .add _ _, h | .mul _ _, h => by
      dsimp only [NumTerm.maxVar] at h; dsimp only [hasNumVarTerm]
      rw [hasNumVarTerm_of_maxVar_lt (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h),
        hasNumVarTerm_of_maxVar_lt (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h)]; rfl

private theorem eval_substNum_unused_term {x : Nat} {v : Nat} {ρ : Nat → Nat} {σ : Nat → List Bool}
    {t : NumTerm} (ht : t.maxVar < x) : t.eval (updateEnv ρ x v) σ = t.eval ρ σ :=
  eval_update_fresh x v ρ σ t ht

/-- Unsubstituted inner step body of `lrnStepBodyForm` for inductive proofs. -/
def lrnInnerRaw {k : Nat} (base : PV1Func false k) (step0 step1 : PV1Func false (k + 2))
    (bound : PV1Func false (k + 1)) (iv : Fin (k + 1) → Nat) (nB sB : Nat) : SOForm :=
  let X0 := iv 0; let restVars := fun j => iv j.succ
  let tM := sumInputLens iv
  let tW := NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) tM) .one
  let nRec := nB + 6; let sRec := sB + 8
  let evalBnd := pv1FuncEval bound (Fin.cases (sB + 3) restVars) (sB + 6) nRec sRec
  let evalSt0 := pv1FuncEval step0 (Fin.cases (sB + 3) (Fin.cases (sB + 4) restVars)) (sB + 7) nRec sRec
  let evalSt1 := pv1FuncEval step1 (Fin.cases (sB + 3) (Fin.cases (sB + 4) restVars)) (sB + 7) nRec sRec
  let tBndW := polyBoundNumTerm (lenPoly bound) (.add tM .one)
  let tSt0W := polyBoundNumTerm (lenPoly step0) (.add (.add tM tW) .one)
  let tSt1W := polyBoundNumTerm (lenPoly step1) (.add (.add tM tW) .one)
  .bEx (nB + 2) (.len X0)
    (.and (.s0 (.eq (.add (.add (.var (nB + 2)) (.var (nB + 1))) .one) (.var nB)))
      (.exStr (sB + 3) (.len X0)
        (.and (.s0 (.bAll (nB + 3) (.len X0)
            (.iff (.mem (.var (nB + 3)) (sB + 3)) (.mem (.add (.var (nB + 2)) (.var (nB + 3))) X0))))
          (.exStr (sB + 4) tW
            (.and (.s0 (lrnRowCopyForm (nB + 3) (sB + 4) sB tW (.var (nB + 1))))
              (.exStr (sB + 5) tW
                (.and (.s0 (lrnRowCopyForm (nB + 3) (sB + 5) sB tW (.add (.var (nB + 1)) .one)))
                  (.exStr (sB + 6) tBndW
                    (.and evalBnd
                      (.or
                        (.and (.s0 (.neg (.mem (.var (nB + 2)) X0)))
                          (.exStr (sB + 7) tSt0W
                            (.and evalSt0 (.s0 (binMinForm (sB + 7) (sB + 6) (sB + 5) (nB + 4))))))
                        (.and (.s0 (.mem (.var (nB + 2)) X0))
                          (.exStr (sB + 7) tSt1W
                            (.and evalSt1 (.s0 (binMinForm (sB + 7) (sB + 6) (sB + 5) (nB + 4))))))))))))))))

/-- Tail portion of `lrnInnerRaw` below `Ccur`, `Pprev`, `Rnext` binders. -/
def lrnTailNoT {k : Nat} (base : PV1Func false k) (step0 step1 : PV1Func false (k + 2))
    (bound : PV1Func false (k + 1)) (iv : Fin (k + 1) → Nat) (nB sB : Nat) : SOForm :=
  let X0 := iv 0; let restVars := fun j => iv j.succ
  let tM := sumInputLens iv
  let tW := NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) tM) .one
  let nRec := nB + 6; let sRec := sB + 8
  let evalBnd := pv1FuncEval bound (Fin.cases (sB + 3) restVars) (sB + 6) nRec sRec
  let evalSt0 := pv1FuncEval step0 (Fin.cases (sB + 3) (Fin.cases (sB + 4) restVars)) (sB + 7) nRec sRec
  let evalSt1 := pv1FuncEval step1 (Fin.cases (sB + 3) (Fin.cases (sB + 4) restVars)) (sB + 7) nRec sRec
  let tBndW := polyBoundNumTerm (lenPoly bound) (.add tM .one)
  let tSt0W := polyBoundNumTerm (lenPoly step0) (.add (.add tM tW) .one)
  let tSt1W := polyBoundNumTerm (lenPoly step1) (.add (.add tM tW) .one)
  .exStr (sB + 6) tBndW
    (.and evalBnd
      (.or
        (.and (.s0 (.neg (.mem (.var (nB + 2)) X0)))
          (.exStr (sB + 7) tSt0W
            (.and evalSt0 (.s0 (binMinForm (sB + 7) (sB + 6) (sB + 5) (nB + 4))))))
        (.and (.s0 (.mem (.var (nB + 2)) X0))
          (.exStr (sB + 7) tSt1W
            (.and evalSt1 (.s0 (binMinForm (sB + 7) (sB + 6) (sB + 5) (nB + 4))))))))

private theorem hasFreeStrSO_lrnTailNoT {k : Nat} (base : PV1Func false k)
    (step0 step1 : PV1Func false (k + 2)) (bound : PV1Func false (k + 1))
    (iv : Fin (k + 1) → Nat) (nB sB : Nat)
    (hIn : ∀ i, iv i < sB ∨ sB + pv1StrSpan (.lrn base step0 step1 bound) ≤ iv i) :
    hasFreeStrSO sB (lrnTailNoT base step0 step1 bound iv nB sB) = false := by
  have hne : ∀ i, iv i ≠ sB := fun i =>
    (hIn i).elim (fun h => Nat.ne_of_lt h) (fun h => by dsimp only [pv1StrSpan] at h; omega)
  have htM := hasStrVarTerm_sumInputLens_eq_false iv hne
  have htW' : (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound))
      (sumInputLens iv)).hasStrVar sB = false :=
    hasStrVarTerm_polyBound_eq_false _ htM
  have htW : (NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound))
      (sumInputLens iv)) .one).hasStrVar sB = false := by
    dsimp only [NumTerm.hasStrVar]; rw [htW']; rfl
  have heb := hasFreeStrSO_pv1FuncEval bound (Fin.cases (sB + 3) fun j => iv j.succ) (sB + 6)
    (nB + 6) (sB + 8) sB (fun j => by cases j using Fin.cases with
      | zero => simp only [Fin.cases_zero]; omega
      | succ r => exact hne r.succ) (by omega)
  have he0 := hasFreeStrSO_pv1FuncEval step0 (Fin.cases (sB + 3) (Fin.cases (sB + 4) fun j => iv j.succ))
    (sB + 7) (nB + 6) (sB + 8) sB (fun j => by cases j using Fin.cases with
      | zero => simp only [Fin.cases_zero]; omega
      | succ r => cases r using Fin.cases with
        | zero => simp only [Fin.cases_succ, Fin.cases_zero]; omega
        | succ u => exact hne u.succ) (by omega)
  have he1 := hasFreeStrSO_pv1FuncEval step1 (Fin.cases (sB + 3) (Fin.cases (sB + 4) fun j => iv j.succ))
    (sB + 7) (nB + 6) (sB + 8) sB (fun j => by cases j using Fin.cases with
      | zero => simp only [Fin.cases_zero]; omega
      | succ r => cases r using Fin.cases with
        | zero => simp only [Fin.cases_succ, Fin.cases_zero]; omega
        | succ u => exact hne u.succ) (by omega)
  have hm : (binMinForm (sB + 7) (sB + 6) (sB + 5) (nB + 4)).hasStrVar sB = false := by
    have h1 := (hasStrVarS0_binForms_eq_false (Z := sB) (sB + 7) (sB + 6) (nB + 4) (by omega) (by omega)).2.1
    have h2 := (hasStrVarS0_binForms_eq_false (Z := sB) (sB + 5) (sB + 7) (nB + 4) (by omega) (by omega)).1
    have h3 := (hasStrVarS0_binForms_eq_false (Z := sB) (sB + 5) (sB + 6) (nB + 4) (by omega) (by omega)).1
    dsimp only [binMinForm, SigmaB0Form.hasStrVar]; rw [h1, h2, h3]; rfl
  dsimp only [lrnTailNoT, hasFreeStrSO]
  rw [hasStrVarTerm_polyBound_eq_false _ (by dsimp only [NumTerm.hasStrVar]; rw [htM]; rfl),
    hasStrVarTerm_polyBound_eq_false _ (by dsimp only [NumTerm.hasStrVar]; rw [htM, htW']; rfl),
    hasStrVarTerm_polyBound_eq_false _ (by dsimp only [NumTerm.hasStrVar]; rw [htM, htW']; rfl),
    heb, he0, he1, hm]
  dsimp only [SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  rw [decide_eq_false (hne 0), ite_eq_right fun e => by omega, ite_eq_right fun e => by omega]
  rfl

/-- Bound string variables of `lrnTailNoT` exclude fresh `Z`. -/
theorem hasBoundStrSO_lrnTailNoT {k : Nat} (base : PV1Func false k)
    (step0 step1 : PV1Func false (k + 2)) (bound : PV1Func false (k + 1))
    (iv : Fin (k + 1) → Nat) (nB sB Z : Nat)
    (hZ : sB + pv1StrSpan (.lrn base step0 step1 bound) ≤ Z) :
    hasBoundStrSO Z (lrnTailNoT base step0 step1 bound iv nB sB) = false := by
  dsimp only [pv1StrSpan] at hZ
  have h1 : sB + 8 + pv1StrSpan bound ≤ Z := by omega
  have h2 : sB + 8 + pv1StrSpan step0 ≤ Z := by omega
  have h3 : sB + 8 + pv1StrSpan step1 ≤ Z := by omega
  dsimp only [lrnTailNoT, hasBoundStrSO]
  rw [decide_eq_false (by omega), decide_eq_false (by omega),
    hasBoundStrSO_pv1FuncEval _ _ _ _ _ Z (Or.inr h1),
    hasBoundStrSO_pv1FuncEval _ _ _ _ _ Z (Or.inr h2),
    hasBoundStrSO_pv1FuncEval _ _ _ _ _ Z (Or.inr h3)]; rfl

/-- Distribution of `substNumSO` over `SOForm.and`. -/
theorem substNumSO_and (x : Nat) (s : NumTerm) (φ ψ : SOForm) :
    substNumSO x s (.and φ ψ) = .and (substNumSO x s φ) (substNumSO x s ψ) := rfl

/-- Distribution of `substNumSO` over `SOForm.s0`. -/
theorem substNumSO_s0 (x : Nat) (s : NumTerm) (θ : SigmaB0Form) :
    substNumSO x s (.s0 θ) = .s0 (θ.substNum x s) := rfl

private theorem substNumSO_bEx_ne {x y : Nat} (hne : y ≠ x) (s b : NumTerm) (φ : SOForm) :
    substNumSO x s (.bEx y b φ) = .bEx y (b.substNum x s) (substNumSO x s φ) := by
  dsimp only [substNumSO]; simp only [hne, ↓reduceIte]

/-- Distribution of `substNumSO` over `SOForm.exStr`. -/
theorem substNumSO_exStr (x : Nat) (s : NumTerm) (X : Nat) (t : NumTerm) (φ : SOForm) :
    substNumSO x s (.exStr X t φ) = .exStr X (t.substNum x s) (substNumSO x s φ) := rfl

/-- Distribution of `renameFreeStrSO` over `SOForm.and`. -/
theorem renameFreeStrSO_and (Y Z : Nat) (φ ψ : SOForm) :
    renameFreeStrSO Y Z (.and φ ψ) = .and (renameFreeStrSO Y Z φ) (renameFreeStrSO Y Z ψ) := rfl

/-- Distribution of `renameFreeStrSO` over `SOForm.s0`. -/
theorem renameFreeStrSO_s0 (Y Z : Nat) (θ : SigmaB0Form) :
    renameFreeStrSO Y Z (.s0 θ) = .s0 (renameStrS0 Y Z θ) := rfl

private theorem renameFreeStrSO_bEx (Y Z x : Nat) (b : NumTerm) (φ : SOForm) :
    renameFreeStrSO Y Z (.bEx x b φ) = .bEx x (renameStrTerm Y Z b) (renameFreeStrSO Y Z φ) := rfl

/-- Distribution of `renameFreeStrSO` over non-shadowing `SOForm.exStr`. -/
theorem renameFreeStrSO_exStr_ne {Y Z X : Nat} (hne : X ≠ Y) (t : NumTerm) (φ : SOForm) :
    renameFreeStrSO Y Z (.exStr X t φ) = .exStr X (renameStrTerm Y Z t) (renameFreeStrSO Y Z φ) := by
  dsimp only [renameFreeStrSO]; simp only [hne, ↓reduceIte]

/-- `renameStrS0 Y Z θ = θ` when `θ.hasStrVar Y = false`. -/
theorem renameStrS0_unused (Y Z : Nat) :
    ∀ (θ : SigmaB0Form), θ.hasStrVar Y = false → renameStrS0 Y Z θ = θ
  | .eq _ _, h | .le _ _, h | .lt _ _, h => by
      dsimp only [SigmaB0Form.hasStrVar, renameStrS0] at h ⊢
      rcases Bool.or_eq_false_iff.mp h with ⟨h1, h2⟩
      rw [renameStrTerm_unused _ h1, renameStrTerm_unused _ h2]
  | .mem _ X, h => by
      dsimp only [SigmaB0Form.hasStrVar, renameStrS0] at h ⊢
      rcases Bool.or_eq_false_iff.mp h with ⟨h1, h2⟩
      rw [renameStrTerm_unused _ h1, ite_eq_right fun e => by
        rw [e, decide_eq_true rfl] at h2; exact Bool.noConfusion h2]
  | .const _, _ => rfl
  | .neg φ, h => congrArg SigmaB0Form.neg (renameStrS0_unused Y Z φ h)
  | .and φ ψ, h => by
      dsimp only [SigmaB0Form.hasStrVar, renameStrS0] at h ⊢
      rcases Bool.or_eq_false_iff.mp h with ⟨h1, h2⟩
      rw [renameStrS0_unused Y Z φ h1, renameStrS0_unused Y Z ψ h2]
  | .or φ ψ, h => by
      dsimp only [SigmaB0Form.hasStrVar, renameStrS0] at h ⊢
      rcases Bool.or_eq_false_iff.mp h with ⟨h1, h2⟩
      rw [renameStrS0_unused Y Z φ h1, renameStrS0_unused Y Z ψ h2]
  | .bAll _ _ φ, h | .bEx _ _ φ, h => by
      dsimp only [SigmaB0Form.hasStrVar, renameStrS0] at h ⊢
      rcases Bool.or_eq_false_iff.mp h with ⟨h1, h2⟩
      rw [renameStrTerm_unused _ h1, renameStrS0_unused Y Z φ h2]

/-- Commuting variable instantiation `lrnInnerRaw` into `applyOps` form. -/
theorem lrnInnerRaw_inst {k : Nat} (base : PV1Func false k) (step0 step1 : PV1Func false (k + 2))
    (bound : PV1Func false (k + 1)) (iv : Fin (k + 1) → Nat) (nB sB yL vs1 Z : Nat)
    (hX0 : iv 0 ≠ sB)
    (htW_s : (NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound))
      (sumInputLens iv)) .one).hasStrVar sB = false)
    (htW_mv : (NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound))
      (sumInputLens iv)) .one).maxVar = 0)
    (hp : 0 < nB) :
    let X0 := iv 0
    let tW := NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) (sumInputLens iv)) .one
    let tailRaw := lrnTailNoT base step0 step1 bound iv nB sB
    substNumSO (nB + 1) (.var vs1) (renameFreeStrSO sB Z (substNumSO nB (.var yL)
      (lrnInnerRaw base step0 step1 bound iv nB sB))) =
    .bEx (nB + 2) (.len X0)
      (.and (.s0 (SigmaB0Form.substNum (nB + 1) (.var vs1) (renameStrS0 sB Z (SigmaB0Form.substNum nB (.var yL)
          (.eq (.add (.add (.var (nB + 2)) (.var (nB + 1))) .one) (.var nB))))))
        (.exStr (sB + 3) (.len X0)
          (.and (.s0 (SigmaB0Form.substNum (nB + 1) (.var vs1) (renameStrS0 sB Z (SigmaB0Form.substNum nB (.var yL)
              (.bAll (nB + 3) (.len X0)
                (.iff (.mem (.var (nB + 3)) (sB + 3)) (.mem (.add (.var (nB + 2)) (.var (nB + 3))) X0)))))))
            (.exStr (sB + 4) tW
              (.and (.s0 (SigmaB0Form.substNum (nB + 1) (.var vs1) (renameStrS0 sB Z (SigmaB0Form.substNum nB (.var yL)
                  (lrnRowCopyForm (nB + 3) (sB + 4) sB tW (.var (nB + 1)))))))
                (.exStr (sB + 5) tW
                  (.and (.s0 (SigmaB0Form.substNum (nB + 1) (.var vs1) (renameStrS0 sB Z
                      (SigmaB0Form.substNum nB (.var yL)
                        (lrnRowCopyForm (nB + 3) (sB + 5) sB tW (.add (.var (nB + 1)) .one))))))
                    (substNumSO (nB + 1) (.var vs1)
                      (renameFreeStrSO sB Z (substNumSO nB (.var yL) tailRaw)))))))))) := by
  intro X0 tW tailRaw
  have hX0_sub : (NumTerm.len X0).substNum nB (.var yL) = .len X0 := rfl
  have hX0_sub1 : (NumTerm.len X0).substNum (nB + 1) (.var vs1) = .len X0 := rfl
  have hX0_ren : renameStrTerm sB Z (.len X0) = .len X0 := renameStrTerm_unused _ (by
    dsimp only [NumTerm.hasStrVar]; exact decide_eq_false hX0)
  have htW_sub : tW.substNum nB (.var yL) = tW := substNumTerm_unused (by rw [htW_mv]; exact hp)
  have htW_sub1 : tW.substNum (nB + 1) (.var vs1) = tW := substNumTerm_unused (by rw [htW_mv]; omega)
  have htW_ren : renameStrTerm sB Z tW = tW := renameStrTerm_unused _ htW_s
  dsimp only [lrnInnerRaw]
  rw [substNumSO_bEx_ne (by omega), renameFreeStrSO_bEx, substNumSO_bEx_ne (by omega)]
  rw [hX0_sub, hX0_ren, hX0_sub1]
  rw [substNumSO_and, renameFreeStrSO_and, substNumSO_and]
  rw [substNumSO_s0, renameFreeStrSO_s0, substNumSO_s0]
  rw [substNumSO_exStr, renameFreeStrSO_exStr_ne (by omega), substNumSO_exStr]
  rw [hX0_sub, hX0_ren, hX0_sub1]
  rw [substNumSO_and, renameFreeStrSO_and, substNumSO_and]
  rw [substNumSO_s0, renameFreeStrSO_s0, substNumSO_s0]
  rw [substNumSO_exStr, renameFreeStrSO_exStr_ne (by omega), substNumSO_exStr]
  rw [htW_sub, htW_ren, htW_sub1]
  rw [substNumSO_and, renameFreeStrSO_and, substNumSO_and]
  rw [substNumSO_s0, renameFreeStrSO_s0, substNumSO_s0]
  rw [substNumSO_exStr, renameFreeStrSO_exStr_ne (by omega), substNumSO_exStr]
  rw [htW_sub, htW_ren, htW_sub1]
  rw [substNumSO_and, renameFreeStrSO_and, substNumSO_and]
  rw [substNumSO_s0, renameFreeStrSO_s0, substNumSO_s0]
  rfl

/-- Fresh string binder exclusion for `lrnTailNoT` at `sB + 4` step. -/
theorem hasBoundStrSO_lrnTailInst1 {k : Nat} (base : PV1Func false k)
    (step0 step1 : PV1Func false (k + 2)) (bound : PV1Func false (k + 1))
    (iv : Fin (k + 1) → Nat) (nB sB yL vs1 vd1 ZT Z : Nat)
    (hZ : sB + pv1StrSpan (.lrn base step0 step1 bound) ≤ Z) (hZT : Z ≠ ZT) :
    hasBoundStrSO Z (substNumSO (nB + 2) (.var vd1) (substNumSO (nB + 1) (.var vs1)
      (renameFreeStrSO sB ZT (substNumSO nB (.var yL)
        (lrnTailNoT base step0 step1 bound iv nB sB))))) = false :=
  hasBoundStrSO_substNum_var _ (hasBoundStrSO_substNum_var _
    (hasBoundStrSO_renameFreeStrSO_ne hZT _ (hasBoundStrSO_substNum_var _
      (hasBoundStrSO_lrnTailNoT base step0 step1 bound iv nB sB Z hZ))))

/-- Fresh string binder exclusion for `lrnTailNoT` at `sB + 5` step. -/
theorem hasBoundStrSO_lrnTailInst2 {k : Nat} (base : PV1Func false k)
    (step0 step1 : PV1Func false (k + 2)) (bound : PV1Func false (k + 1))
    (iv : Fin (k + 1) → Nat) (nB sB yL vs1 vd1 ZT ZC Z : Nat)
    (hZ : sB + pv1StrSpan (.lrn base step0 step1 bound) ≤ Z) (hZT : Z ≠ ZT) (hZC : Z ≠ ZC) :
    hasBoundStrSO Z (renameFreeStrSO (sB + 3) ZC (substNumSO (nB + 2) (.var vd1)
      (substNumSO (nB + 1) (.var vs1) (renameFreeStrSO sB ZT (substNumSO nB (.var yL)
        (lrnTailNoT base step0 step1 bound iv nB sB)))))) = false :=
  hasBoundStrSO_renameFreeStrSO_ne hZC _
    (hasBoundStrSO_lrnTailInst1 base step0 step1 bound iv nB sB yL vs1 vd1 ZT Z hZ hZT)

/-- Fresh string binder exclusion for `lrnTailNoT` at `sB + 6` step. -/
theorem hasBoundStrSO_lrnTailInst3 {k : Nat} (base : PV1Func false k)
    (step0 step1 : PV1Func false (k + 2)) (bound : PV1Func false (k + 1))
    (iv : Fin (k + 1) → Nat) (nB sB yL vs1 vd1 ZT ZC ZP Z : Nat)
    (hZ : sB + pv1StrSpan (.lrn base step0 step1 bound) ≤ Z)
    (hZT : Z ≠ ZT) (hZC : Z ≠ ZC) (hZP : Z ≠ ZP) :
    hasBoundStrSO Z (renameFreeStrSO (sB + 4) ZP (renameFreeStrSO (sB + 3) ZC
      (substNumSO (nB + 2) (.var vd1) (substNumSO (nB + 1) (.var vs1)
        (renameFreeStrSO sB ZT (substNumSO nB (.var yL)
          (lrnTailNoT base step0 step1 bound iv nB sB))))))) = false :=
  hasBoundStrSO_renameFreeStrSO_ne hZP _
    (hasBoundStrSO_lrnTailInst2 base step0 step1 bound iv nB sB yL vs1 vd1 ZT ZC Z hZ hZT hZC)

/-- Transports `lrnTailNoT` across `V1Iff` renaming of table and row variables. -/
theorem v1_lrn_innerStep_transport {k : Nat} (base : PV1Func false k)
    (step0 step1 : PV1Func false (k + 2)) (bound : PV1Func false (k + 1))
    (iv : Fin (k + 1) → Nat) (nB sB yL xStep vs1 ZT ZT' vj : Nat) {Γ Δ : List SOForm}
    (hp : 0 < nB)
    (hIn : ∀ i, iv i < sB ∨ sB + pv1StrSpan (.lrn base step0 step1 bound) ≤ iv i)
    (hZT : sB + pv1StrSpan (.lrn base step0 step1 bound) < ZT)
    (hZT' : sB + pv1StrSpan (.lrn base step0 step1 bound) < ZT')
    (hZT_tail : maxStrVarSO (lrnTailNoT base step0 step1 bound iv nB sB) < ZT)
    (hZT'_tail : maxStrVarSO (lrnTailNoT base step0 step1 bound iv nB sB) < ZT')
    (hyL_st : maxNumVarSO (lrnInnerRaw base step0 step1 bound iv nB sB) < yL)
    (hvs1 : yL < vs1) (hyL : nB + 4 < yL) (hvj_mv : nB + 3 < vj)
    (hLT_Γ : .s0 (.lt (.var vs1) (.var xStep)) ∈ Γ)
    (hEqT_Γ : .s0 (.eq (.len ZT) (.mul (.add (.len (iv 0)) .one)
      (NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) (sumInputLens iv)) .one))) ∈ Γ)
    (hEqT'_Γ : .s0 (.eq (.len ZT') (.mul (.add (.len (iv 0)) .one)
      (NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) (sumInputLens iv)) .one))) ∈ Γ)
    (hPref_Γ : .s0 (.bAll vj (.mul (.add (.var xStep) .one)
      (NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) (sumInputLens iv)) .one))
      (.iff (.mem (.var vj) ZT') (.mem (.var vj) ZT))) ∈ Γ)
    (hIn_Γ : substNumSO (nB + 1) (.var vs1) (renameFreeStrSO sB ZT
      (substNumSO nB (.var yL) (lrnInnerRaw base step0 step1 bound iv nB sB))) ∈ Γ) :
    V1SOProof Γ (substNumSO (nB + 1) (.var vs1) (renameFreeStrSO sB ZT'
      (substNumSO nB (.var yL) (lrnInnerRaw base step0 step1 bound iv nB sB))) :: Δ) := by
  let X0 := iv 0
  let tM := sumInputLens iv
  let tW := NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) tM) .one
  let tailRaw := lrnTailNoT base step0 step1 bound iv nB sB
  have hsp8 : 8 ≤ pv1StrSpan (.lrn base step0 step1 bound) := by dsimp only [pv1StrSpan]; omega
  have hmax_tail : maxNumVarSO tailRaw < yL := by
    refine Nat.lt_of_le_of_lt ?_ hyL_st
    dsimp only [lrnInnerRaw, tailRaw, maxNumVarSO]
    (iterate 9 (apply Nat.le_trans _ (Nat.le_max_right _ _))); exact Nat.le_refl _
  have htW_mv : tW.maxVar = 0 := by
    dsimp only [tW, NumTerm.maxVar]; rw [maxVar_polyBoundNumTerm _ _ (maxVar_sumInputLens iv)]; rfl
  have hX0_s : X0 ≠ sB := (hIn 0).elim (fun h => Nat.ne_of_lt h) (fun h => by dsimp only [pv1StrSpan] at h; omega)
  have htW_s : ∀ r, r < 8 → tW.hasStrVar (sB + r) = false := fun r hr => by
    dsimp only [tW, NumTerm.hasStrVar]
    rw [hasStrVarTerm_polyBound_eq_false _ (hasStrVarTerm_sumInputLens_eq_false iv fun i =>
      (hIn i).elim (fun h => by omega) (fun h => by dsimp only [pv1StrSpan] at h; omega))]; rfl
  let fl := max (max nB (max yL (max xStep (max vs1 vj))))
    (max (max ZT ZT') (max (sB + pv1StrSpan (.lrn base step0 step1 bound))
      (max (finMaxNat iv) (max (maxNumVarSO (substNumSO nB (.var yL) tailRaw))
        (max (maxStrVarSO tailRaw) (max (maxNumList Γ) (maxStrList Γ)))))))
  have hfl_yL : yL ≤ fl :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
  have hfl_ZT : ZT ≤ fl :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  have hfl_ZT' : ZT' ≤ fl :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  have hfl_sp : sB + pv1StrSpan (.lrn base step0 step1 bound) ≤ fl :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  rw [lrnInnerRaw_inst base step0 step1 bound iv nB sB yL vs1 ZT' hX0_s (htW_s 0 (by omega)) htW_mv hp]
  have hIn_Γ' : substNumSO (nB + 1) (.var vs1) (renameFreeStrSO sB ZT
      (substNumSO nB (.var yL) (lrnInnerRaw base step0 step1 bound iv nB sB))) ∈ Γ := hIn_Γ
  rw [lrnInnerRaw_inst base step0 step1 bound iv nB sB yL vs1 ZT hX0_s (htW_s 0 (by omega)) htW_mv hp] at hIn_Γ'
  refine v1_focusL (v1_bExL_any fl fun vd1 hvd1 _ => ?_) hIn_Γ'
  have hX0_sub2 : (NumTerm.len X0).substNum (nB + 2) (.var vd1) = .len X0 := rfl
  have htW_sub2 : tW.substNum (nB + 2) (.var vd1) = tW := substNumTerm_unused (by rw [htW_mv]; omega)
  have hX0_s3 : X0 ≠ sB + 3 := (hIn 0).elim (fun h => by omega) (fun h => by dsimp only [pv1StrSpan] at h; omega)
  have hX0_s4 : X0 ≠ sB + 4 := (hIn 0).elim (fun h => by omega) (fun h => by dsimp only [pv1StrSpan] at h; omega)
  have hX0_s5 : X0 ≠ sB + 5 := (hIn 0).elim (fun h => by omega) (fun h => by dsimp only [pv1StrSpan] at h; omega)
  have hX0_ren3 : ∀ Z, renameStrTerm (sB + 3) Z (.len X0) = .len X0 := fun Z =>
    renameStrTerm_unused _ (by dsimp only [NumTerm.hasStrVar]; exact decide_eq_false hX0_s3)
  have htW_ren3 : ∀ Z, renameStrTerm (sB + 3) Z tW = tW := fun Z => renameStrTerm_unused _ (htW_s 3 (by omega))
  have htW_ren4 : ∀ Z, renameStrTerm (sB + 4) Z tW = tW := fun Z => renameStrTerm_unused _ (htW_s 4 (by omega))
  have hvd1_max : maxNumVarSO tailRaw < vd1 :=
    Nat.lt_of_lt_of_le hmax_tail (Nat.le_trans hfl_yL (Nat.le_of_lt hvd1))
  rw [substNumSO_and, substNumSO_s0, substNumSO_exStr, hX0_sub2]
  refine v1_wSwapL (.andL ?_)
  refine v1_focusL (v1_exStrL_any (max fl vd1) fun ZC hZC _ => ?_) (List.Mem.tail _ (List.Mem.head _))
  have hZC_sp : sB + pv1StrSpan (.lrn base step0 step1 bound) ≤ ZC := Nat.le_trans hfl_sp (by omega)
  rw [substNumSO_and, renameFreeStrSO_and, substNumSO_s0, renameFreeStrSO_s0,
    substNumSO_exStr, renameFreeStrSO_exStr_ne (by omega), htW_sub2, htW_ren3 ZC]
  refine v1_wSwapL (.andL ?_)
  refine v1_focusL (v1_exStrL_any (max fl (max vd1 ZC)) fun ZP hZP _ => ?_) (List.Mem.tail _ (List.Mem.head _))
  have hZP_sp : sB + pv1StrSpan (.lrn base step0 step1 bound) ≤ ZP := Nat.le_trans hfl_sp (by omega)
  rw [substNumSO_and, renameFreeStrSO_and, renameFreeStrSO_and,
    substNumSO_s0, renameFreeStrSO_s0, renameFreeStrSO_s0,
    substNumSO_exStr, renameFreeStrSO_exStr_ne (by omega), renameFreeStrSO_exStr_ne (by omega),
    htW_sub2, htW_ren3 ZC, htW_ren4 ZP]
  refine v1_wSwapL (.andL ?_)
  refine v1_focusL (v1_exStrL_any (max fl (max vd1 (max ZC ZP))) fun ZN hZN _ => ?_)
    (List.Mem.tail _ (List.Mem.head _))
  have hZN_sp : sB + pv1StrSpan (.lrn base step0 step1 bound) ≤ ZN := Nat.le_trans hfl_sp (by omega)
  rw [substNumSO_and, renameFreeStrSO_and, renameFreeStrSO_and, renameFreeStrSO_and,
    substNumSO_s0, renameFreeStrSO_s0, renameFreeStrSO_s0, renameFreeStrSO_s0]
  have hc0_eq : renameStrS0 sB ZT' (SigmaB0Form.substNum nB (.var yL)
      (.eq (.add (.add (.var (nB + 2)) (.var (nB + 1))) .one) (.var nB))) =
      renameStrS0 sB ZT (SigmaB0Form.substNum nB (.var yL)
      (.eq (.add (.add (.var (nB + 2)) (.var (nB + 1))) .one) (.var nB))) := by
    rw [renameStrS0_unused _ _ _ (hasStrVar_substNum_of_false rfl rfl),
      renameStrS0_unused _ _ _ (hasStrVar_substNum_of_false rfl rfl)]
  have hc3_f : (SigmaB0Form.bAll (nB + 3) (.len X0)
      (.iff (.mem (.var (nB + 3)) (sB + 3)) (.mem (.add (.var (nB + 2)) (.var (nB + 3))) X0))).hasStrVar sB =
      false := by
    dsimp only [SigmaB0Form.hasStrVar, SigmaB0Form.iff, SigmaB0Form.imp, NumTerm.hasStrVar]
    rw [decide_eq_false hX0_s, decide_eq_false (by omega : sB + 3 ≠ sB)]; rfl
  have hc3_eq : renameStrS0 sB ZT' (SigmaB0Form.substNum nB (.var yL)
      (.bAll (nB + 3) (.len (iv 0))
        (.iff (.mem (.var (nB + 3)) (sB + 3)) (.mem (.add (.var (nB + 2)) (.var (nB + 3))) (iv 0))))) =
      renameStrS0 sB ZT (SigmaB0Form.substNum nB (.var yL)
      (.bAll (nB + 3) (.len (iv 0))
        (.iff (.mem (.var (nB + 3)) (sB + 3)) (.mem (.add (.var (nB + 2)) (.var (nB + 3))) (iv 0))))) := by
    rw [renameStrS0_unused _ _ _ (hasStrVar_substNum_of_false rfl hc3_f),
      renameStrS0_unused _ _ _ (hasStrVar_substNum_of_false rfl hc3_f)]
  refine v1_wSwapL (.andL ?_)
  refine .bExR (.var vd1) ?_ ?_ ?_
  · refine noCaptureSubstSO_of_hasSOBinder (nB + 2) (.var vd1) (fun _ => rfl) fun z hz => ?_
    rw [hasNumVarTerm_var_iff, decide_eq_true_eq] at hz; subst hz
    dsimp only [hasSOBinder]; simp only [Bool.false_or]
    rw [hasSOBinder_substNumSO, hasSOBinder_renameFreeStrSO, hasSOBinder_substNumSO]
    exact hasSOBinder_of_gt hvd1_max
  · exact .ax (by (iterate 11 apply List.Mem.tail); exact List.Mem.head _) List.mem_cons_self
  · rw [substNumSO_and, substNumSO_s0, substNumSO_exStr, hX0_sub2]
    refine .andR ?_ ?_
    · rw [hc0_eq]; exact .ax (by (iterate 9 apply List.Mem.tail); exact List.Mem.head _) List.mem_cons_self
    · refine .exStrR ZC ?_ (.ax (by (iterate 8 apply List.Mem.tail); exact List.Mem.head _) List.mem_cons_self) ?_
      · rw [substNumSO_and, substNumSO_s0, substNumSO_exStr, substNumSO_and, substNumSO_s0, substNumSO_exStr,
          substNumSO_and, substNumSO_s0]
        dsimp only [hasBoundStrSO]
        rw [decide_eq_false (by omega), decide_eq_false (by omega),
          hasBoundStrSO_lrnTailInst1 base step0 step1 bound iv nB sB yL vs1 vd1 ZT' ZC hZC_sp (by omega)]
        rfl
      · rw [substNumSO_and, renameFreeStrSO_and, substNumSO_s0, renameFreeStrSO_s0,
          substNumSO_exStr, renameFreeStrSO_exStr_ne (by omega), htW_sub2, htW_ren3 ZC]
        refine .andR ?_ ?_
        · rw [hc3_eq]; exact .ax (by (iterate 6 apply List.Mem.tail); exact List.Mem.head _) List.mem_cons_self
        · refine .exStrR ZP ?_ (.ax (by (iterate 5 apply List.Mem.tail); exact List.Mem.head _) List.mem_cons_self) ?_
          · rw [substNumSO_and, renameFreeStrSO_and, substNumSO_s0, renameFreeStrSO_s0,
              substNumSO_exStr, renameFreeStrSO_exStr_ne (by omega), substNumSO_and, renameFreeStrSO_and]
            dsimp only [hasBoundStrSO]
            rw [decide_eq_false (by omega), hasBoundStrSO_lrnTailInst2 base step0 step1 bound iv nB sB
              yL vs1 vd1 ZT' ZC ZP hZP_sp (by omega) (by omega)]
            rfl
          · rw [substNumSO_and, renameFreeStrSO_and, renameFreeStrSO_and,
              substNumSO_s0, renameFreeStrSO_s0, renameFreeStrSO_s0,
              substNumSO_exStr, renameFreeStrSO_exStr_ne (by omega), renameFreeStrSO_exStr_ne (by omega),
              htW_sub2, htW_ren3 ZC, htW_ren4 ZP]
            refine .andR ?_ ?_
            · have hP_s0 := (v1_s0_1
                (Γ := [renameStrS0 (sB + 4) ZP (renameStrS0 (sB + 3) ZC
                    (SigmaB0Form.substNum (nB + 2) (.var vd1) (SigmaB0Form.substNum (nB + 1) (.var vs1)
                      (renameStrS0 sB ZT (SigmaB0Form.substNum nB (.var yL)
                        (lrnRowCopyForm (nB + 3) (sB + 4) sB tW (.var (nB + 1)))))))),
                  .lt (.var vs1) (.var xStep), .eq (.len ZT) (.mul (.add (.len X0) .one) tW),
                  .bAll vj (.mul (.add (.var xStep) .one) tW) (.iff (.mem (.var vj) ZT') (.mem (.var vj) ZT))])
                (d := renameStrS0 (sB + 4) ZP (renameStrS0 (sB + 3) ZC
                    (SigmaB0Form.substNum (nB + 2) (.var vd1) (SigmaB0Form.substNum (nB + 1) (.var vs1)
                      (renameStrS0 sB ZT' (SigmaB0Form.substNum nB (.var yL)
                        (lrnRowCopyForm (nB + 3) (sB + 4) sB tW (.var (nB + 1)))))))))
                fun ρ σ hall => by
              have h1 := hall _ List.mem_cons_self
              have hlt := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
              have hpref := hall _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                List.mem_cons_self)))
              dsimp only [satSigmaB0] at hlt hpref; rw [decide_eq_true_eq] at hlt
              simp only [List.all_eq_true, List.mem_range, satSigmaB0_iff, beq_iff_eq] at hpref
              rw [satSigmaB0_renameStrS0', satSigmaB0_renameStrS0', satSigmaB0_substNum, satSigmaB0_substNum,
                satSigmaB0_renameStrS0', satSigmaB0_substNum] at h1 ⊢
              dsimp only [lrnRowCopyForm, satSigmaB0] at h1 ⊢
              simp only [List.all_eq_true, List.mem_range, satSigmaB0_iff, satSigmaB0, beq_iff_eq,
                NumTerm.eval, NumTerm.evalLen] at h1 ⊢
              have h_vs1 : updateEnv ρ (nB + 2) (ρ vd1) vs1 = ρ vs1 := updateEnv_ne _ _ (by omega)
              have h_yL : updateEnv (updateEnv ρ (nB + 2) (ρ vd1)) (nB + 1) (ρ vs1) yL = ρ yL := by
                rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
              have h_ZC : updateEnv σ (sB + 4) (σ ZP) ZC = σ ZC := updateEnv_ne _ _ (by omega)
              have h_ZT : updateEnv (updateEnv σ (sB + 4) (σ ZP)) (sB + 3) (σ ZC) ZT = σ ZT := by
                rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
              have h_ZT' : updateEnv (updateEnv σ (sB + 4) (σ ZP)) (sB + 3) (σ ZC) ZT' = σ ZT' := by
                rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
              rw [h_vs1, h_yL, h_ZC, h_ZT] at h1
              rw [h_vs1, h_yL, h_ZC, h_ZT']
              intro q hq
              have htW_s0 : tW.hasStrVar sB = false := Nat.add_zero sB ▸ htW_s 0 (by omega)
              have htW_nv : ∀ x, 0 < x → hasNumVarTerm x tW = false :=
                fun x hx => hasNumVarTerm_of_maxVar_lt (by rw [htW_mv]; exact hx)
              have hq' : q < tW.eval ρ σ := by
                rw [evalLen_updateStr_unused' (σ ZT') _ _ htW_s0,
                  evalLen_updateStr_unused' (σ ZC) _ _ (htW_s 3 (by omega)),
                  evalLen_updateStr_unused' (σ ZP) _ _ (htW_s 4 (by omega)),
                  evalLen_updateNum_unused _ _ _ (htW_nv nB hp),
                  evalLen_updateNum_unused _ _ _ (htW_nv (nB + 1) (by omega)),
                  evalLen_updateNum_unused _ _ _ (htW_nv (nB + 2) (by omega))] at hq; exact hq
              have hbit := h1 q (by
                rw [evalLen_updateStr_unused' (σ ZT) _ _ htW_s0,
                  evalLen_updateStr_unused' (σ ZC) _ _ (htW_s 3 (by omega)),
                  evalLen_updateStr_unused' (σ ZP) _ _ (htW_s 4 (by omega)),
                  evalLen_updateNum_unused _ _ _ (htW_nv nB hp),
                  evalLen_updateNum_unused _ _ _ (htW_nv (nB + 1) (by omega)),
                  evalLen_updateNum_unused _ _ _ (htW_nv (nB + 2) (by omega))]; exact hq')
              have hW_e : ∀ σ0, tW.evalLen (updateEnv (updateEnv (updateEnv (updateEnv ρ (nB + 2) (ρ vd1))
                  (nB + 1) (ρ vs1)) nB (ρ yL)) (nB + 3) q) σ0 = tW.evalLen ρ σ0 := fun σ0 => by
                rw [evalLen_updateNum_unused _ _ _ (htW_nv (nB + 3) (by omega)),
                  evalLen_updateNum_unused _ _ _ (htW_nv nB hp),
                  evalLen_updateNum_unused _ _ _ (htW_nv (nB + 1) (by omega)),
                  evalLen_updateNum_unused _ _ _ (htW_nv (nB + 2) (by omega))]
              have hp_w : (updateEnv (updateEnv (updateEnv (updateEnv ρ (nB + 2) (ρ vd1)) (nB + 1) (ρ vs1))
                  nB (ρ yL)) (nB + 3) q) (nB + 1) = ρ vs1 := by
                rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_same]
              rw [hW_e, evalLen_updateStr_unused' _ _ _ htW_s0,
                evalLen_updateStr_unused' (σ ZC) _ _ (htW_s 3 (by omega)),
                evalLen_updateStr_unused' (σ ZP) _ _ (htW_s 4 (by omega)), hp_w,
                updateEnv_ne _ _ (by omega : (sB + 4) ≠ sB),
                updateEnv_ne _ _ (by omega : (sB + 4) ≠ sB + 3)] at hbit
              simp only [updateEnv_same] at hbit
              rw [hW_e, evalLen_updateStr_unused' _ _ _ htW_s0,
                evalLen_updateStr_unused' (σ ZC) _ _ (htW_s 3 (by omega)),
                evalLen_updateStr_unused' (σ ZP) _ _ (htW_s 4 (by omega)), hp_w,
                updateEnv_ne _ _ (by omega : (sB + 4) ≠ sB),
                updateEnv_ne _ _ (by omega : (sB + 4) ≠ sB + 3)]
              simp only [updateEnv_same]
              have hidx_lt : ρ vs1 * tW.eval ρ σ + q < (ρ xStep + 1) * tW.eval ρ σ := by
                have h1' : (ρ vs1 + 1) * tW.eval ρ σ ≤ ρ xStep * tW.eval ρ σ :=
                  Nat.mul_le_mul_right _ (by dsimp [NumTerm.eval] at hlt; exact hlt)
                rw [Nat.add_mul, Nat.one_mul] at h1' ⊢; omega
              have hpe := hpref (ρ vs1 * tW.eval ρ σ + q) (by
                dsimp only [NumTerm.eval, NumTerm.evalLen] at hidx_lt ⊢; exact hidx_lt)
              dsimp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen] at hpe
              simp only [updateEnv_same] at hpe; exact hbit.trans hpe.symm)
              exact .weaken (fun _ mg => by
                  rcases List.mem_cons.mp mg with rfl | m1
                  · (iterate 3 apply List.Mem.tail); exact List.Mem.head _
                  · rcases List.mem_cons.mp m1 with rfl | m2
                    · (iterate 12 apply List.Mem.tail); exact hLT_Γ
                    · rcases List.mem_cons.mp m2 with rfl | m3
                      · (iterate 12 apply List.Mem.tail); exact hEqT_Γ
                      · rcases List.mem_cons.mp m3 with rfl | m4
                        · (iterate 12 apply List.Mem.tail); exact hPref_Γ
                        · exact False.elim (List.not_mem_nil m4))
                (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
                  fun m0 => False.elim (List.not_mem_nil m0)) hP_s0
            · refine .exStrR ZN ?_ (.ax (by (iterate 2 apply List.Mem.tail); exact List.Mem.head _)
                List.mem_cons_self) ?_
              · rw [substNumSO_and, renameFreeStrSO_and]
                exact hasBoundStrSO_lrnTailInst3 base step0 step1 bound iv nB sB yL vs1 vd1 ZT' ZC ZP ZN
                  hZN_sp (by omega) (by omega) (by omega)
              · rw [substNumSO_and, renameFreeStrSO_and, renameFreeStrSO_and, renameFreeStrSO_and,
                  substNumSO_s0, renameFreeStrSO_s0, renameFreeStrSO_s0, renameFreeStrSO_s0]
                refine .andR ?_ ?_
                · have hN_s0 := (v1_s0_1
                    (Γ := [renameStrS0 (sB + 5) ZN (renameStrS0 (sB + 4) ZP (renameStrS0 (sB + 3) ZC
                        (SigmaB0Form.substNum (nB + 2) (.var vd1) (SigmaB0Form.substNum (nB + 1) (.var vs1)
                          (renameStrS0 sB ZT (SigmaB0Form.substNum nB (.var yL)
                            (lrnRowCopyForm (nB + 3) (sB + 5) sB tW (.add (.var (nB + 1)) .one)))))))),
                      .lt (.var vs1) (.var xStep),
                      .bAll vj (.mul (.add (.var xStep) .one) tW) (.iff (.mem (.var vj) ZT') (.mem (.var vj) ZT))])
                    (d := renameStrS0 (sB + 5) ZN (renameStrS0 (sB + 4) ZP (renameStrS0 (sB + 3) ZC
                        (SigmaB0Form.substNum (nB + 2) (.var vd1) (SigmaB0Form.substNum (nB + 1) (.var vs1)
                          (renameStrS0 sB ZT' (SigmaB0Form.substNum nB (.var yL)
                            (lrnRowCopyForm (nB + 3) (sB + 5) sB tW (.add (.var (nB + 1)) .one)))))))))
                    fun ρ σ hall => by
                      have h1 := hall _ List.mem_cons_self
                      have hlt := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
                      have hpref := hall _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                      dsimp only [satSigmaB0] at hlt; rw [decide_eq_true_eq] at hlt
                      dsimp only [satSigmaB0] at hpref
                      simp only [List.all_eq_true, List.mem_range, satSigmaB0_iff, beq_iff_eq] at hpref
                      rw [satSigmaB0_renameStrS0', satSigmaB0_renameStrS0', satSigmaB0_renameStrS0',
                        satSigmaB0_substNum, satSigmaB0_substNum, satSigmaB0_renameStrS0',
                        satSigmaB0_substNum] at h1 ⊢
                      dsimp only [lrnRowCopyForm, satSigmaB0] at h1 ⊢
                      simp only [List.all_eq_true, List.mem_range, satSigmaB0_iff, satSigmaB0, beq_iff_eq,
                        NumTerm.eval, NumTerm.evalLen] at h1 ⊢
                      have h_vs1 : updateEnv ρ (nB + 2) (ρ vd1) vs1 = ρ vs1 := updateEnv_ne _ _ (by omega)
                      have h_yL : updateEnv (updateEnv ρ (nB + 2) (ρ vd1)) (nB + 1) (ρ vs1) yL = ρ yL := by
                        rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
                      have h_ZP : updateEnv σ (sB + 5) (σ ZN) ZP = σ ZP := updateEnv_ne _ _ (by omega)
                      have h_ZC : updateEnv (updateEnv σ (sB + 5) (σ ZN)) (sB + 4) (σ ZP) ZC = σ ZC := by
                        rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
                      have h_ZT : updateEnv (updateEnv (updateEnv σ (sB + 5) (σ ZN)) (sB + 4) (σ ZP))
                          (sB + 3) (σ ZC) ZT = σ ZT := by
                        rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
                      have h_ZT' : updateEnv (updateEnv (updateEnv σ (sB + 5) (σ ZN)) (sB + 4) (σ ZP))
                          (sB + 3) (σ ZC) ZT' = σ ZT' := by
                        rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
                      rw [h_vs1, h_yL, h_ZP, h_ZC, h_ZT] at h1
                      rw [h_vs1, h_yL, h_ZP, h_ZC, h_ZT']
                      intro q hq
                      have htW_s0 : tW.hasStrVar sB = false := Nat.add_zero sB ▸ htW_s 0 (by omega)
                      have htW_nv : ∀ x, 0 < x → hasNumVarTerm x tW = false :=
                        fun x hx => hasNumVarTerm_of_maxVar_lt (by rw [htW_mv]; exact hx)
                      have hq' : q < tW.eval ρ σ := by
                        rw [evalLen_updateStr_unused' (σ ZT') _ _ htW_s0,
                          evalLen_updateStr_unused' (σ ZC) _ _ (htW_s 3 (by omega)),
                          evalLen_updateStr_unused' (σ ZP) _ _ (htW_s 4 (by omega)),
                          evalLen_updateStr_unused' (σ ZN) _ _ (htW_s 5 (by omega)),
                          evalLen_updateNum_unused _ _ _ (htW_nv nB hp),
                          evalLen_updateNum_unused _ _ _ (htW_nv (nB + 1) (by omega)),
                          evalLen_updateNum_unused _ _ _ (htW_nv (nB + 2) (by omega))] at hq; exact hq
                      have hbit := h1 q (by
                        rw [evalLen_updateStr_unused' (σ ZT) _ _ htW_s0,
                          evalLen_updateStr_unused' (σ ZC) _ _ (htW_s 3 (by omega)),
                          evalLen_updateStr_unused' (σ ZP) _ _ (htW_s 4 (by omega)),
                          evalLen_updateStr_unused' (σ ZN) _ _ (htW_s 5 (by omega)),
                          evalLen_updateNum_unused _ _ _ (htW_nv nB hp),
                          evalLen_updateNum_unused _ _ _ (htW_nv (nB + 1) (by omega)),
                          evalLen_updateNum_unused _ _ _ (htW_nv (nB + 2) (by omega))]; exact hq')
                      have hW_e : ∀ σ0, tW.evalLen (updateEnv (updateEnv (updateEnv (updateEnv ρ (nB + 2) (ρ vd1))
                          (nB + 1) (ρ vs1)) nB (ρ yL)) (nB + 3) q) σ0 = tW.evalLen ρ σ0 := fun σ0 => by
                        rw [evalLen_updateNum_unused _ _ _ (htW_nv (nB + 3) (by omega)),
                          evalLen_updateNum_unused _ _ _ (htW_nv nB hp),
                          evalLen_updateNum_unused _ _ _ (htW_nv (nB + 1) (by omega)),
                          evalLen_updateNum_unused _ _ _ (htW_nv (nB + 2) (by omega))]
                      have hp_w : (updateEnv (updateEnv (updateEnv (updateEnv ρ (nB + 2) (ρ vd1)) (nB + 1) (ρ vs1))
                          nB (ρ yL)) (nB + 3) q) (nB + 1) = ρ vs1 := by
                        rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_same]
                      rw [hW_e, evalLen_updateStr_unused' _ _ _ htW_s0,
                        evalLen_updateStr_unused' (σ ZC) _ _ (htW_s 3 (by omega)),
                        evalLen_updateStr_unused' (σ ZP) _ _ (htW_s 4 (by omega)),
                        evalLen_updateStr_unused' (σ ZN) _ _ (htW_s 5 (by omega)), hp_w,
                        updateEnv_ne _ _ (by omega : (sB + 5) ≠ sB),
                        updateEnv_ne _ _ (by omega : (sB + 5) ≠ sB + 3),
                        updateEnv_ne _ _ (by omega : (sB + 5) ≠ sB + 4)] at hbit
                      simp only [updateEnv_same] at hbit
                      rw [hW_e, evalLen_updateStr_unused' _ _ _ htW_s0,
                        evalLen_updateStr_unused' (σ ZC) _ _ (htW_s 3 (by omega)),
                        evalLen_updateStr_unused' (σ ZP) _ _ (htW_s 4 (by omega)),
                        evalLen_updateStr_unused' (σ ZN) _ _ (htW_s 5 (by omega)), hp_w,
                        updateEnv_ne _ _ (by omega : (sB + 5) ≠ sB),
                        updateEnv_ne _ _ (by omega : (sB + 5) ≠ sB + 3),
                        updateEnv_ne _ _ (by omega : (sB + 5) ≠ sB + 4)]
                      simp only [updateEnv_same]
                      have hidx_lt : (ρ vs1 + 1) * tW.eval ρ σ + q < (ρ xStep + 1) * tW.eval ρ σ := by
                        have h1' : (ρ vs1 + 1) * tW.eval ρ σ ≤ ρ xStep * tW.eval ρ σ :=
                          Nat.mul_le_mul_right _ (by dsimp [NumTerm.eval] at hlt; exact hlt)
                        simp only [Nat.add_mul, Nat.one_mul] at h1' ⊢; omega
                      have hpe := hpref ((ρ vs1 + 1) * tW.eval ρ σ + q) (by
                        dsimp only [NumTerm.eval, NumTerm.evalLen] at hidx_lt ⊢; exact hidx_lt)
                      dsimp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen] at hpe
                      simp only [updateEnv_same] at hpe; exact hbit.trans hpe.symm)
                  exact .weaken (fun _ mg => by
                      rcases List.mem_cons.mp mg with rfl | m1
                      · exact List.Mem.head _
                      · rcases List.mem_cons.mp m1 with rfl | m2
                        · (iterate 12 apply List.Mem.tail); exact hLT_Γ
                        · rcases List.mem_cons.mp m2 with rfl | m3
                          · (iterate 12 apply List.Mem.tail); exact hPref_Γ
                          · exact False.elim (List.not_mem_nil m3))
                    (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
                      fun m0 => False.elim (List.not_mem_nil m0)) hN_s0
                · let ops1 : List SubOp := [.inr (sB + 5, ZN), .inr (sB + 4, ZP), .inr (sB + 3, ZC),
                    .inl (nB + 2, .var vd1), .inl (nB + 1, .var vs1), .inr (sB, ZT), .inl (nB, .var yL)]
                  let ops2 : List SubOp := [.inr (sB + 5, ZN), .inr (sB + 4, ZP), .inr (sB + 3, ZC),
                    .inl (nB + 2, .var vd1), .inl (nB + 1, .var vs1), .inr (sB, ZT'), .inl (nB, .var yL)]
                  have hfree := hasFreeStrSO_lrnTailNoT base step0 step1 bound iv nB sB hIn
                  have h12 := v1_applyOps_congr tailRaw ops1 ops2
                    (opsNoCapture_of_fresh tailRaw ops1
                      (fun _ _ m => by
                        simp only [ops1, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, Sum.inl.injEq,
                          Prod.mk.injEq, false_or] at m
                        rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                        · exact ⟨vd1, rfl, hvd1_max⟩
                        · exact ⟨vs1, rfl, Nat.lt_trans hmax_tail hvs1⟩
                        · exact ⟨yL, rfl, hmax_tail⟩)
                      (fun _ _ m => by
                        simp only [ops1, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, Sum.inr.injEq,
                          Prod.mk.injEq, false_or] at m
                        rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                        · exact Nat.lt_of_lt_of_le hZT_tail (Nat.le_trans hfl_ZT (by omega))
                        · exact Nat.lt_of_lt_of_le hZT_tail (Nat.le_trans hfl_ZT (by omega))
                        · exact Nat.lt_of_lt_of_le hZT_tail (Nat.le_trans hfl_ZT (by omega))
                        · exact hZT_tail))
                    (opsNoCapture_of_fresh tailRaw ops2
                      (fun _ _ m => by
                        simp only [ops2, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, Sum.inl.injEq,
                          Prod.mk.injEq, false_or] at m
                        rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                        · exact ⟨vd1, rfl, hvd1_max⟩
                        · exact ⟨vs1, rfl, Nat.lt_trans hmax_tail hvs1⟩
                        · exact ⟨yL, rfl, hmax_tail⟩)
                      (fun _ _ m => by
                        simp only [ops2, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, Sum.inr.injEq,
                          Prod.mk.injEq, false_or] at m
                        rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                        · exact Nat.lt_of_lt_of_le hZT'_tail (Nat.le_trans hfl_ZT' (by omega))
                        · exact Nat.lt_of_lt_of_le hZT'_tail (Nat.le_trans hfl_ZT' (by omega))
                        · exact Nat.lt_of_lt_of_le hZT'_tail (Nat.le_trans hfl_ZT' (by omega))
                        · exact hZT'_tail))
                    fun ρ σ => by
                      refine ⟨fun _ _ => rfl, fun X hX => ?_⟩
                      have hXs : X ≠ sB := fun e => by rw [e, hfree] at hX; exact Bool.noConfusion hX
                      dsimp only [ops1, ops2, evalOps]
                      rw [updateEnv_ne _ _ hXs, updateEnv_ne _ _ hXs]
                  exact .weaken (fun _ m => m) (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
                      fun m0 => False.elim (List.not_mem_nil m0))
                    (v1_wL1 h12.1 (List.Mem.tail _ (List.Mem.head _)))

/-- Distribution of `substNumSO` over `SOForm.or`. -/
theorem substNumSO_or (x : Nat) (s : NumTerm) (φ ψ : SOForm) :
    substNumSO x s (.or φ ψ) = .or (substNumSO x s φ) (substNumSO x s ψ) := rfl

/-- Distribution of `substNumSO` over non-shadowing `SOForm.bAll`. -/
theorem substNumSO_bAll_ne {x y : Nat} (hne : y ≠ x) (s b : NumTerm) (φ : SOForm) :
    substNumSO x s (.bAll y b φ) = .bAll y (b.substNum x s) (substNumSO x s φ) := by
  dsimp only [substNumSO]; rw [ite_eq_right fun e => absurd e hne]

/-- Distribution of `renameFreeStrSO` over `SOForm.or`. -/
theorem renameFreeStrSO_or (Y Z : Nat) (φ ψ : SOForm) :
    renameFreeStrSO Y Z (.or φ ψ) = .or (renameFreeStrSO Y Z φ) (renameFreeStrSO Y Z ψ) := rfl

/-- Distribution of `renameFreeStrSO` over `SOForm.bAll`. -/
theorem renameFreeStrSO_bAll (Y Z x : Nat) (b : NumTerm) (φ : SOForm) :
    renameFreeStrSO Y Z (.bAll x b φ) = .bAll x (renameStrTerm Y Z b) (renameFreeStrSO Y Z φ) := rfl

/-- Comprehension witness for row `0`-initialized recursion table `Z0`. -/
theorem v1_compR_tblInit {Γ Δ : List SOForm} (X0 R0 vj : Nat) (tW : NumTerm) (Z0 : Nat)
    (htW_mv : tW.maxVar = 0) (htW_Z : tW.hasStrVar Z0 = false) (hXR : X0 ≠ Z0) (hRR : R0 ≠ Z0)
    (hR0_len : .s0 (.eq (.len R0) tW) ∈ Γ)
    (huse : ∀ ZT : Nat, Z0 < ZT →
      V1SOProof (.s0 (.eq (.len ZT) (.mul (.add (.len X0) .one) tW)) ::
        .s0 (lrnRowCopyForm vj R0 ZT tW .zero) :: Γ) Δ) :
    V1SOProof Γ Δ := by
  let tTbl := NumTerm.mul (.add (.len X0) .one) tW
  let vi := vj + 1
  have hvi_t : tTbl.maxVar < vi := by
    dsimp only [tTbl, NumTerm.maxVar]; rw [htW_mv]; omega
  let bitP : SigmaB0Form := .and (.lt (.var vi) tW) (.mem (.var vi) R0)
  have ht_Z : tTbl.hasStrVar Z0 = false := by
    dsimp only [tTbl, NumTerm.hasStrVar]; rw [decide_eq_false hXR, htW_Z]; rfl
  have hbit_Z : bitP.hasStrVar Z0 = false := by
    dsimp only [bitP, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
    rw [htW_Z, decide_eq_false hRR]; rfl
  have hcomp : V1SOProof Γ (.exStr Z0 tTbl (.s0 (.bAll vi tTbl (.iff (.mem (.var vi) Z0) bitP))) :: Δ) :=
    .compR Z0 vi tTbl bitP ht_Z hbit_Z hvi_t
  refine .cut (.exStr Z0 tTbl (.s0 (.bAll vi tTbl (.iff (.mem (.var vi) Z0) bitP)))) hcomp ?_
  refine v1_exStrL_any Z0 fun ZT hZT _ => ?_
  dsimp only [renameFreeStrSO, renameStrS0, SigmaB0Form.iff, SigmaB0Form.imp, renameStrTerm]
  rw [renameStrTerm_unused _ ht_Z, renameStrS0_unused _ _ _ hbit_Z]
  simp only [↓reduceIte]
  have hcopy := v1_s0_1 (Γ := [.eq (.len ZT) tTbl,
      .bAll vi tTbl (.iff (.mem (.var vi) ZT) bitP), .eq (.len R0) tW])
    (d := lrnRowCopyForm vj R0 ZT tW .zero) fun ρ σ hall => by
      have hlt := hall _ List.mem_cons_self
      have hcp := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hlr := hall _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      dsimp only [satSigmaB0] at hlt hlr; rw [decide_eq_true_eq] at hlt hlr
      dsimp only [bitP, satSigmaB0] at hcp
      simp only [List.all_eq_true, List.mem_range, satSigmaB0_iff, satSigmaB0, beq_iff_eq,
        NumTerm.eval, NumTerm.evalLen, updateEnv_same] at hcp
      dsimp only [lrnRowCopyForm, satSigmaB0]
      simp only [List.all_eq_true, List.mem_range, satSigmaB0_iff, satSigmaB0, beq_iff_eq,
        NumTerm.eval, NumTerm.evalLen, updateEnv_same]
      intro q hq
      have hqt : 0 * tW.eval ρ σ + q < ((σ X0).length + 1) * tW.eval ρ σ := by
        rw [Nat.zero_mul, Nat.zero_add]
        have hle : tW.eval ρ σ ≤ ((σ X0).length + 1) * tW.eval ρ σ :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        exact Nat.lt_of_lt_of_le hq hle
      have hbit := hcp (0 * tW.eval ρ σ + q) (by dsimp only [tTbl, NumTerm.evalLen, NumTerm.eval]; exact hqt)
      rw [Nat.zero_mul, Nat.zero_add, evalLen_updateNum_unused _ _ _ (hasNumVarTerm_of_maxVar_lt
        (by rw [htW_mv]; omega))] at hbit
      rw [Nat.zero_mul, Nat.zero_add]
      have hlt_b : decide (q < NumTerm.evalLen ρ (fun X => (σ X).length) tW) = true := decide_eq_true hq
      rw [hlt_b, Bool.true_and] at hbit
      exact hbit.symm
  refine v1_cut1L (.s0 (lrnRowCopyForm vj R0 ZT tW .zero))
    (.weaken (fun _ mg => by
        rcases List.mem_cons.mp mg with rfl | m1
        · exact List.Mem.head _
        · rcases List.mem_cons.mp m1 with rfl | m2
          · exact List.Mem.tail _ (List.Mem.head _)
          · rcases List.mem_cons.mp m2 with rfl | m3
            · exact List.Mem.tail _ (List.Mem.tail _ hR0_len)
            · exact False.elim (List.not_mem_nil m3))
      (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
        fun m0 => False.elim (List.not_mem_nil m0)) hcopy) ?_
  exact .weaken (fun _ mg => by
      rcases List.mem_cons.mp mg with rfl | m1
      · exact List.Mem.tail _ (List.Mem.head _)
      · rcases List.mem_cons.mp m1 with rfl | m2
        · exact List.Mem.head _
        · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ m2)))
    (fun _ m => m) (huse ZT hZT)

/-- Comprehension witness for row-updated recursion table extending `T` at row `yInd + 1`. -/
theorem v1_compR_tblStep {Γ Δ : List SOForm}
    (X0 yL xStep R0 ZT Rnext vj : Nat) (tW : NumTerm) (Z0 : Nat)
    (htW_mv : tW.maxVar = 0) (htW_Z : tW.hasStrVar Z0 = false)
    (hXR : X0 ≠ Z0) (hZT_Z : ZT ≠ Z0) (hRN_Z : Rnext ≠ Z0)
    (hvi_x : xStep < vj)
    (hLT_Γ : .s0 (.lt (.var xStep) (.var yL)) ∈ Γ)
    (hYL_Γ : .s0 (.lt (.var yL) (.add (.len X0) .one)) ∈ Γ)
    (hR0_Γ : .s0 (lrnRowCopyForm vj R0 ZT tW .zero) ∈ Γ)
    (hRN_len : .s0 (.eq (.len Rnext) tW) ∈ Γ)
    (huse : ∀ ZT' : Nat, Z0 < ZT' →
      V1SOProof (.s0 (.eq (.len ZT') (.mul (.add (.len X0) .one) tW)) ::
        .s0 (.bAll vj (.mul (.add (.var xStep) .one) tW) (.iff (.mem (.var vj) ZT') (.mem (.var vj) ZT))) ::
        .s0 (lrnRowCopyForm vj R0 ZT' tW .zero) ::
        .s0 (lrnRowCopyForm vj Rnext ZT' tW (.add (.var xStep) .one)) :: Γ) Δ) :
    V1SOProof Γ Δ := by
  let tTbl := NumTerm.mul (.add (.len X0) .one) tW
  let vi := vj + 1; let vq := vj + 2
  have hvi_t : tTbl.maxVar < vi := by
    dsimp only [tTbl, NumTerm.maxVar]; rw [htW_mv]; omega
  let rowBase := NumTerm.mul (.add (.var xStep) .one) tW
  let bitP : SigmaB0Form := .or (.and (.lt (.var vi) rowBase) (.mem (.var vi) ZT))
    (.bEx vq tW (.and (.eq (.add rowBase (.var vq)) (.var vi)) (.mem (.var vq) Rnext)))
  have ht_Z : tTbl.hasStrVar Z0 = false := by
    dsimp only [tTbl, NumTerm.hasStrVar]; rw [decide_eq_false hXR, htW_Z]; rfl
  have hbit_Z : bitP.hasStrVar Z0 = false := by
    dsimp only [bitP, rowBase, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
    rw [htW_Z, decide_eq_false hZT_Z, decide_eq_false hRN_Z]; rfl
  have hcomp : V1SOProof Γ (.exStr Z0 tTbl (.s0 (.bAll vi tTbl (.iff (.mem (.var vi) Z0) bitP))) :: Δ) :=
    .compR Z0 vi tTbl bitP ht_Z hbit_Z hvi_t
  refine .cut (.exStr Z0 tTbl (.s0 (.bAll vi tTbl (.iff (.mem (.var vi) Z0) bitP)))) hcomp ?_
  refine v1_exStrL_any Z0 fun ZT' hZT' _ => ?_
  dsimp only [renameFreeStrSO, renameStrS0, SigmaB0Form.iff, SigmaB0Form.imp, renameStrTerm]
  rw [renameStrTerm_unused _ ht_Z, renameStrS0_unused _ _ _ hbit_Z]
  simp only [↓reduceIte]
  have hne_ix : vi ≠ xStep := by omega
  have hne_qx : vq ≠ xStep := by omega
  have hne_qi : vq ≠ vi := by omega
  have hpref := v1_s0_1 (Γ := [.eq (.len ZT') tTbl,
      .bAll vi tTbl (.iff (.mem (.var vi) ZT') bitP),
      .lt (.var xStep) (.var yL), .lt (.var yL) (.add (.len X0) .one)])
    (d := .bAll vj rowBase (.iff (.mem (.var vj) ZT') (.mem (.var vj) ZT))) fun ρ σ hall => by
      have hcp := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have h1 := hall _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have h2 := hall _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      dsimp only [satSigmaB0] at h1 h2; rw [decide_eq_true_eq] at h1 h2
      dsimp only [NumTerm.eval, NumTerm.evalLen] at h1 h2
      dsimp only [bitP, rowBase, satSigmaB0] at hcp
      simp only [List.all_eq_true, List.mem_range, satSigmaB0_iff, satSigmaB0, beq_iff_eq,
        NumTerm.eval, NumTerm.evalLen, updateEnv_same] at hcp
      dsimp only [rowBase, satSigmaB0]
      simp only [List.all_eq_true, List.mem_range, satSigmaB0_iff, satSigmaB0, beq_iff_eq,
        NumTerm.eval, NumTerm.evalLen, updateEnv_same]
      intro j hj
      have hj_tbl : j < ((σ X0).length + 1) * tW.eval ρ σ := by
        have hle : (ρ xStep + 1) * tW.eval ρ σ ≤ ((σ X0).length + 1) * tW.eval ρ σ :=
          Nat.mul_le_mul_right _ (by omega)
        exact Nat.lt_of_lt_of_le hj hle
      have hbit := hcp j (by dsimp only [tTbl, NumTerm.evalLen, NumTerm.eval]; exact hj_tbl)
      rw [updateEnv_ne _ _ hne_ix.symm, evalLen_updateNum_unused _ _ _ (hasNumVarTerm_of_maxVar_lt
        (by rw [htW_mv]; omega))] at hbit
      rw [hbit, decide_eq_true hj, Bool.true_and]
      have hany : ((List.range (NumTerm.evalLen ρ (fun X => (σ X).length) tW)).any fun i =>
          decide ((updateEnv (updateEnv ρ vi j) vq i xStep + 1) * NumTerm.evalLen (updateEnv (updateEnv ρ vi j) vq i)
            (fun X => (σ X).length) tW + i = updateEnv (updateEnv ρ vi j) vq i vi) &&
            OracleCircuit.lookup (σ Rnext) i) = false := by
        rw [List.any_eq_false]
        intro q hq
        rw [List.mem_range] at hq
        rw [updateEnv_ne _ _ hne_qx.symm, updateEnv_ne _ _ hne_ix.symm, updateEnv_ne _ _ hne_qi.symm, updateEnv_same,
          evalLen_updateNum_unused _ _ _ (hasNumVarTerm_of_maxVar_lt (by rw [htW_mv]; omega)),
          evalLen_updateNum_unused _ _ _ (hasNumVarTerm_of_maxVar_lt (by rw [htW_mv]; omega))]
        have hne : (ρ xStep + 1) * NumTerm.evalLen ρ (fun X => (σ X).length) tW + q ≠ j := by
          have hj' : j < (ρ xStep + 1) * NumTerm.evalLen ρ (fun X => (σ X).length) tW := hj
          omega
        rw [decide_eq_false hne, Bool.false_and]; exact Bool.false_ne_true
      rw [hany, Bool.or_false]
  have hr0 := v1_s0_1 (Γ := [.bAll vj rowBase (.iff (.mem (.var vj) ZT') (.mem (.var vj) ZT)),
      lrnRowCopyForm vj R0 ZT tW .zero])
    (d := lrnRowCopyForm vj R0 ZT' tW .zero) fun ρ σ hall => by
      have hp := hall _ List.mem_cons_self
      have h0 := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
      dsimp only [rowBase, lrnRowCopyForm, satSigmaB0] at hp h0 ⊢
      simp only [List.all_eq_true, List.mem_range, satSigmaB0_iff, satSigmaB0, beq_iff_eq,
        NumTerm.eval, NumTerm.evalLen, updateEnv_same] at hp h0 ⊢
      intro q hq
      have h0q := h0 q hq
      have hpq := hp q (Nat.lt_of_lt_of_le hq (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
      rw [Nat.zero_mul, Nat.zero_add] at h0q ⊢
      exact h0q.trans hpq.symm
  have hrn := v1_s0_1 (Γ := [.bAll vi tTbl (.iff (.mem (.var vi) ZT') bitP),
      .lt (.var xStep) (.var yL), .lt (.var yL) (.add (.len X0) .one), .eq (.len Rnext) tW])
    (d := lrnRowCopyForm vj Rnext ZT' tW (.add (.var xStep) .one)) fun ρ σ hall => by
      have hcp := hall _ List.mem_cons_self
      have h1 := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have h2 := hall _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      dsimp only [satSigmaB0] at h1 h2; rw [decide_eq_true_eq] at h1 h2
      dsimp only [NumTerm.eval, NumTerm.evalLen] at h1 h2
      dsimp only [bitP, rowBase, satSigmaB0] at hcp
      simp only [List.all_eq_true, List.mem_range, satSigmaB0_iff, satSigmaB0, beq_iff_eq,
        NumTerm.eval, NumTerm.evalLen, updateEnv_same] at hcp
      dsimp only [lrnRowCopyForm, satSigmaB0]
      simp only [List.all_eq_true, List.mem_range, satSigmaB0_iff, satSigmaB0, beq_iff_eq,
        NumTerm.eval, NumTerm.evalLen, updateEnv_same]
      intro q hq
      rw [updateEnv_ne _ _ (by omega : xStep ≠ vj),
        evalLen_updateNum_unused _ _ _ (hasNumVarTerm_of_maxVar_lt (by rw [htW_mv]; omega))]
      have hidx_tbl : (ρ xStep + 1) * NumTerm.evalLen ρ (fun X => (σ X).length) tW + q <
          ((σ X0).length + 1) * NumTerm.evalLen ρ (fun X => (σ X).length) tW := by
        have h1' : (ρ xStep + 1 + 1) * NumTerm.evalLen ρ (fun X => (σ X).length) tW ≤
            ((σ X0).length + 1) * NumTerm.evalLen ρ (fun X => (σ X).length) tW :=
          Nat.mul_le_mul_right _ (by omega)
        have h1'' := Nat.add_mul (ρ xStep + 1) 1 (NumTerm.evalLen ρ (fun X => (σ X).length) tW)
        rw [Nat.one_mul] at h1''
        have hq' : q < NumTerm.evalLen ρ (fun X => (σ X).length) tW := hq
        omega
      have hbit := hcp ((ρ xStep + 1) * NumTerm.evalLen ρ (fun X => (σ X).length) tW + q) (by
        dsimp only [tTbl, NumTerm.evalLen, NumTerm.eval]; exact hidx_tbl)
      rw [updateEnv_ne _ _ hne_ix.symm, evalLen_updateNum_unused _ _ _ (hasNumVarTerm_of_maxVar_lt
        (by rw [htW_mv]; omega))] at hbit
      rw [hbit, decide_eq_false (Nat.not_lt_of_ge (Nat.le_add_right _ _)), Bool.false_and, Bool.false_or]
      apply Bool.eq_iff_iff.mpr
      rw [List.any_eq_true]
      constructor
      · intro hlook
        refine ⟨q, List.mem_range.mpr hq, ?_⟩
        rw [updateEnv_ne _ _ hne_qx.symm, updateEnv_ne _ _ hne_ix.symm, updateEnv_ne _ _ hne_qi.symm, updateEnv_same,
          evalLen_updateNum_unused _ _ _ (hasNumVarTerm_of_maxVar_lt (by rw [htW_mv]; omega)),
          evalLen_updateNum_unused _ _ _ (hasNumVarTerm_of_maxVar_lt (by rw [htW_mv]; omega)),
          decide_eq_true rfl, Bool.true_and]
        exact hlook
      · rintro ⟨q', hq', hcond⟩
        rw [List.mem_range] at hq'
        rw [updateEnv_ne _ _ hne_qx.symm, updateEnv_ne _ _ hne_ix.symm, updateEnv_ne _ _ hne_qi.symm, updateEnv_same,
          evalLen_updateNum_unused _ _ _ (hasNumVarTerm_of_maxVar_lt (by rw [htW_mv]; omega)),
          evalLen_updateNum_unused _ _ _ (hasNumVarTerm_of_maxVar_lt (by rw [htW_mv]; omega)),
          Bool.and_eq_true, decide_eq_true_eq] at hcond
        have heq : q' = q := by
          have hq1 : q < NumTerm.evalLen ρ (fun X => (σ X).length) tW := hq
          have hq2 : q' < NumTerm.evalLen ρ (fun X => (σ X).length) tW := hq'
          have hmul : (ρ xStep + 1) * NumTerm.evalLen ρ (fun X => (σ X).length) tW + q' =
              (ρ xStep + 1) * NumTerm.evalLen ρ (fun X => (σ X).length) tW + q := hcond.1
          omega
        subst heq; exact hcond.2
  refine v1_cut1L (.s0 (.bAll vj rowBase (.iff (.mem (.var vj) ZT') (.mem (.var vj) ZT))))
    (.weaken (fun _ mg => by
        rcases List.mem_cons.mp mg with rfl | m1
        · exact List.Mem.head _
        · rcases List.mem_cons.mp m1 with rfl | m2
          · exact List.Mem.tail _ (List.Mem.head _)
          · rcases List.mem_cons.mp m2 with rfl | m3
            · exact List.Mem.tail _ (List.Mem.tail _ hLT_Γ)
            · rcases List.mem_cons.mp m3 with rfl | m4
              · exact List.Mem.tail _ (List.Mem.tail _ hYL_Γ)
              · exact False.elim (List.not_mem_nil m4))
      (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
        fun m0 => False.elim (List.not_mem_nil m0)) hpref) ?_
  refine v1_cut1L (.s0 (lrnRowCopyForm vj R0 ZT' tW .zero))
    (.weaken (fun _ mg => by
        rcases List.mem_cons.mp mg with rfl | m1
        · exact List.Mem.head _
        · rcases List.mem_cons.mp m1 with rfl | m2
          · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hR0_Γ))
          · exact False.elim (List.not_mem_nil m2))
      (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
        fun m0 => False.elim (List.not_mem_nil m0)) hr0) ?_
  refine v1_cut1L (.s0 (lrnRowCopyForm vj Rnext ZT' tW (.add (.var xStep) .one)))
    (.weaken (fun _ mg => by
        rcases List.mem_cons.mp mg with rfl | m1
        · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
        · rcases List.mem_cons.mp m1 with rfl | m2
          · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hLT_Γ)))
          · rcases List.mem_cons.mp m2 with rfl | m3
            · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hYL_Γ)))
            · rcases List.mem_cons.mp m3 with rfl | m4
              · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hRN_len)))
              · exact False.elim (List.not_mem_nil m4))
      (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
        fun m0 => False.elim (List.not_mem_nil m0)) hrn) ?_
  exact .weaken (fun _ mg => by
      rcases List.mem_cons.mp mg with rfl | m1
      · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      · rcases List.mem_cons.mp m1 with rfl | m2
        · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
        · rcases List.mem_cons.mp m2 with rfl | m3
          · exact List.Mem.tail _ (List.Mem.head _)
          · rcases List.mem_cons.mp m3 with rfl | m4
            · exact List.Mem.head _
            · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
                (List.Mem.tail _ m4)))))
    (fun _ m => m) (huse ZT' hZT')

private theorem opsNoCapture_applyOps_fresh (φ : SOForm) (ops : List SubOp)
    (hNum : ∀ x s, .inl (x, s) ∈ ops → ∃ y, s = .var y ∧ maxNumVarSO φ < y)
    (hStr : ∀ A B, .inr (A, B) ∈ ops → maxStrVarSO φ < B) :
    opsNoCapture ops φ :=
  opsNoCapture_of_fresh φ ops hNum hStr

private theorem lrnInnerRaw_tail_le_abstract (n2 s3 s4 s5 X0 : Nat) (tW : NumTerm)
    (θeq θsh θrc1 θrc2 : SigmaB0Form) (tail : SOForm) :
    maxNumVarSO tail ≤ maxNumVarSO (.bEx n2 (.len X0) (.and (.s0 θeq) (.exStr s3 (.len X0) (.and (.s0 θsh)
      (.exStr s4 tW (.and (.s0 θrc1) (.exStr s5 tW (.and (.s0 θrc2) tail)))))))) ∧
    maxStrVarSO tail ≤ maxStrVarSO (.bEx n2 (.len X0) (.and (.s0 θeq) (.exStr s3 (.len X0) (.and (.s0 θsh)
      (.exStr s4 tW (.and (.s0 θrc1) (.exStr s5 tW (.and (.s0 θrc2) tail)))))))) := by
  dsimp only [maxNumVarSO, maxStrVarSO]
  refine ⟨?_, ?_⟩
  · exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _)
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _)
            (Nat.le_max_right _ _))))))))
  · exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _)
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _)
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _)
              (Nat.le_max_right _ _))))))))))

private theorem lrnTailNoT_parts_le_abstract (s6 s7 : Nat) (tB t0 t1 : NumTerm) (θ0 θ1 θm : SigmaB0Form)
    (B0 S0 S1 : SOForm) :
    (maxNumVarSO B0 ≤ maxNumVarSO (.exStr s6 tB (.and B0 (.or (.and (.s0 θ0) (.exStr s7 t0 (.and S0 (.s0 θm))))
      (.and (.s0 θ1) (.exStr s7 t1 (.and S1 (.s0 θm))))))) ∧
     maxNumVarSO S0 ≤ maxNumVarSO (.exStr s6 tB (.and B0 (.or (.and (.s0 θ0) (.exStr s7 t0 (.and S0 (.s0 θm))))
      (.and (.s0 θ1) (.exStr s7 t1 (.and S1 (.s0 θm))))))) ∧
     maxNumVarSO S1 ≤ maxNumVarSO (.exStr s6 tB (.and B0 (.or (.and (.s0 θ0) (.exStr s7 t0 (.and S0 (.s0 θm))))
      (.and (.s0 θ1) (.exStr s7 t1 (.and S1 (.s0 θm)))))))) ∧
    (maxStrVarSO B0 ≤ maxStrVarSO (.exStr s6 tB (.and B0 (.or (.and (.s0 θ0) (.exStr s7 t0 (.and S0 (.s0 θm))))
      (.and (.s0 θ1) (.exStr s7 t1 (.and S1 (.s0 θm))))))) ∧
     maxStrVarSO S0 ≤ maxStrVarSO (.exStr s6 tB (.and B0 (.or (.and (.s0 θ0) (.exStr s7 t0 (.and S0 (.s0 θm))))
      (.and (.s0 θ1) (.exStr s7 t1 (.and S1 (.s0 θm))))))) ∧
     maxStrVarSO S1 ≤ maxStrVarSO (.exStr s6 tB (.and B0 (.or (.and (.s0 θ0) (.exStr s7 t0 (.and S0 (.s0 θm))))
      (.and (.s0 θ1) (.exStr s7 t1 (.and S1 (.s0 θm)))))))) := by
  dsimp only [maxNumVarSO, maxStrVarSO]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  · exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _)
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))))
  · exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _)
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))))
  · exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_max_right _ _))
  · exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _)
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))))))
  · exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _)
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))))))

/-- Polynomial bit-length upper bounds for `lrnInnerRaw` subterms. -/
theorem lrnInnerRaw_bounds_le {k : Nat} (base : PV1Func false k)
    (step0 step1 : PV1Func false (k + 2)) (bound : PV1Func false (k + 1))
    (iv : Fin (k + 1) → Nat) (nB sB : Nat) :
    let raw := lrnInnerRaw base step0 step1 bound iv nB sB
    let restVars : Fin k → Nat := fun j => iv j.succ
    let tail := lrnTailNoT base step0 step1 bound iv nB sB
    let ebnd := pv1FuncEval bound (Fin.cases (sB + 3) restVars) (sB + 6) (nB + 6) (sB + 8)
    let est0 := pv1FuncEval step0 (Fin.cases (sB + 3) (Fin.cases (sB + 4) restVars)) (sB + 7) (nB + 6) (sB + 8)
    let est1 := pv1FuncEval step1 (Fin.cases (sB + 3) (Fin.cases (sB + 4) restVars)) (sB + 7) (nB + 6) (sB + 8)
    (maxNumVarSO tail ≤ maxNumVarSO raw ∧ maxNumVarSO ebnd ≤ maxNumVarSO raw ∧
      maxNumVarSO est0 ≤ maxNumVarSO raw ∧ maxNumVarSO est1 ≤ maxNumVarSO raw) ∧
    (maxStrVarSO tail ≤ maxStrVarSO raw ∧ maxStrVarSO ebnd ≤ maxStrVarSO raw ∧
      maxStrVarSO est0 ≤ maxStrVarSO raw ∧ maxStrVarSO est1 ≤ maxStrVarSO raw) := by
  intro raw restVars tail ebnd est0 est1
  have ht := lrnInnerRaw_tail_le_abstract (nB + 2) (sB + 3) (sB + 4) (sB + 5) (iv 0)
    (NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) (sumInputLens iv)) .one)
    (.eq (.add (.add (.var (nB + 2)) (.var (nB + 1))) .one) (.var nB))
    (.bAll (nB + 3) (.len (iv 0))
      (.iff (.mem (.var (nB + 3)) (sB + 3)) (.mem (.add (.var (nB + 2)) (.var (nB + 3))) (iv 0))))
    (lrnRowCopyForm (nB + 3) (sB + 4) sB (.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound))
      (sumInputLens iv)) .one) (.var (nB + 1)))
    (lrnRowCopyForm (nB + 3) (sB + 5) sB (.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound))
      (sumInputLens iv)) .one) (.add (.var (nB + 1)) .one))
    tail
  have hp := lrnTailNoT_parts_le_abstract (sB + 6) (sB + 7)
    (polyBoundNumTerm (lenPoly bound) (.add (sumInputLens iv) .one))
    (polyBoundNumTerm (lenPoly step0) (.add (.add (sumInputLens iv) (NumTerm.add (polyBoundNumTerm
      (lenPoly (.lrn base step0 step1 bound)) (sumInputLens iv)) .one)) .one))
    (polyBoundNumTerm (lenPoly step1) (.add (.add (sumInputLens iv) (NumTerm.add (polyBoundNumTerm
      (lenPoly (.lrn base step0 step1 bound)) (sumInputLens iv)) .one)) .one))
    (.neg (.mem (.var (nB + 2)) (iv 0))) (.mem (.var (nB + 2)) (iv 0))
    (binMinForm (sB + 7) (sB + 6) (sB + 5) (nB + 4)) ebnd est0 est1
  exact ⟨⟨ht.1, Nat.le_trans hp.1.1 ht.1, Nat.le_trans hp.1.2.1 ht.1, Nat.le_trans hp.1.2.2 ht.1⟩,
    ⟨ht.2, Nat.le_trans hp.2.1 ht.2, Nat.le_trans hp.2.2.1 ht.2, Nat.le_trans hp.2.2.2 ht.2⟩⟩

/-- Zero-variable `NumTerm` `evalLen` depends only on string lengths. -/
theorem evalLen_congr_zero : ∀ {t : NumTerm} (_ht : t.maxVar = 0)
    (ρ₁ ρ₂ : Nat → Nat) (_h0 : ρ₁ 0 = ρ₂ 0) (L : Nat → Nat), t.evalLen ρ₁ L = t.evalLen ρ₂ L
  | .var z, ht, ρ₁, ρ₂, h0, _ => by
      dsimp only [NumTerm.maxVar] at ht; dsimp only [NumTerm.evalLen]
      rw [ht]; exact h0
  | .zero, _, _, _, _, _ | .one, _, _, _, _, _ | .len _, _, _, _, _, _ => rfl
  | .add t₁ t₂, ht, ρ₁, ρ₂, h0, L => by
      dsimp only [NumTerm.maxVar] at ht
      exact congrArg₂ (· + ·) (evalLen_congr_zero (by omega) ρ₁ ρ₂ h0 L) (evalLen_congr_zero (by omega) ρ₁ ρ₂ h0 L)
  | .mul t₁ t₂, ht, ρ₁, ρ₂, h0, L => by
      dsimp only [NumTerm.maxVar] at ht
      exact congrArg₂ (· * ·) (evalLen_congr_zero (by omega) ρ₁ ρ₂ h0 L) (evalLen_congr_zero (by omega) ρ₁ ρ₂ h0 L)

/-- `evalOps` preserves string variable `X` not targeted by any `.inr` op. -/
theorem evalOps_str_eq_of_ne : ∀ (ops : List SubOp) (ρ : Nat → Nat) (σ : Nat → List Bool) (X : Nat),
    (∀ A B, .inr (A, B) ∈ ops → A ≠ X) → (evalOps ops ρ σ).2 X = σ X
  | [], _, _, _, _ => rfl
  | .inl _ :: ops, ρ, σ, X, h => evalOps_str_eq_of_ne ops _ σ X fun A B m => h A B (List.mem_cons_of_mem _ m)
  | .inr (A, B) :: ops, ρ, σ, X, h => by
      dsimp only [evalOps]
      rw [evalOps_str_eq_of_ne ops ρ (updateEnv σ A (σ B)) X (fun A' B' m => h A' B' (List.mem_cons_of_mem _ m)),
        updateEnv_ne _ _ (Ne.symm (h A B List.mem_cons_self))]

/-- `substNumSO` preserves `hasBoundStrSO Z`. -/
theorem hasBoundStrSO_substNumSO {Z x : Nat} {s : NumTerm} : ∀ {φ : SOForm},
    hasBoundStrSO Z φ = false → hasBoundStrSO Z (substNumSO x s φ) = false
  | .s0 _, h => h
  | .and _ _, h | .or _ _, h => by
      dsimp only [hasBoundStrSO, substNumSO] at h ⊢
      rcases Bool.or_eq_false_iff.mp h with ⟨h1, h2⟩
      rw [hasBoundStrSO_substNumSO h1, hasBoundStrSO_substNumSO h2]; rfl
  | .bAll z _ φ, h | .bEx z _ φ, h => by
      dsimp only [hasBoundStrSO, substNumSO] at h ⊢
      rcases Decidable.em (z = x) with he | hne
      · simp only [he, ↓reduceIte, h]
      · simp only [hne, ↓reduceIte]; exact hasBoundStrSO_substNumSO h
  | .exStr _ _ _, h | .allStr _ _ _, h => by
      dsimp only [hasBoundStrSO, substNumSO] at h ⊢
      rcases Bool.or_eq_false_iff.mp h with ⟨h1, h2⟩
      rw [h1, hasBoundStrSO_substNumSO h2]; rfl

/-- `applyOps` preserves `hasBoundStrSO Z` when no `.inr` targets `Z`. -/
theorem hasBoundStrSO_applyOps {Z : Nat} : ∀ (ops : List SubOp) {_φ : SOForm},
    (∀ A B, .inr (A, B) ∈ ops → Z ≠ B) →
    hasBoundStrSO Z _φ = false → hasBoundStrSO Z (applyOps ops _φ) = false
  | [], _, _, h => h
  | .inl _ :: ops, _φ, hS, hφ =>
      hasBoundStrSO_substNumSO (hasBoundStrSO_applyOps ops (fun A B m => hS A B (List.mem_cons_of_mem _ m)) hφ)
  | .inr (A, B) :: ops, _φ, hS, hφ =>
      hasBoundStrSO_renameFreeStrSO_ne (hS A B List.mem_cons_self) _
        (hasBoundStrSO_applyOps ops (fun A' B' m => hS A' B' (List.mem_cons_of_mem _ m)) hφ)

private theorem substNum_term_of_hasNumVar_false {x : Nat} {s : NumTerm} :
    ∀ {t : NumTerm}, hasNumVarTerm x t = false → t.substNum x s = t
  | .var z, h => by
      dsimp only [hasNumVarTerm] at h; dsimp only [NumTerm.substNum]
      exact ite_eq_right fun e => by rw [e, decide_eq_true rfl] at h; exact Bool.noConfusion h
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .add _ _, h | .mul _ _, h => by
      dsimp only [hasNumVarTerm] at h; rcases Bool.or_eq_false_iff.mp h with ⟨h1, h2⟩
      dsimp only [NumTerm.substNum]
      rw [substNum_term_of_hasNumVar_false h1, substNum_term_of_hasNumVar_false h2]

/-- `applyOpsTerm ops t = t` when no op in `ops` occurs in `t`. -/
theorem applyOpsTerm_unused (ops : List SubOp) (t : NumTerm)
    (hNum : ∀ x s, .inl (x, s) ∈ ops → hasNumVarTerm x t = false)
    (hStr : ∀ Y Z, .inr (Y, Z) ∈ ops → t.hasStrVar Y = false) :
    applyOpsTerm ops t = t := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
      rcases op with ⟨x, s⟩ | ⟨Y, Z⟩
      · dsimp only [applyOpsTerm]
        rw [ih (fun x' s' m => hNum x' s' (List.mem_cons_of_mem _ m))
            (fun Y' Z' m => hStr Y' Z' (List.mem_cons_of_mem _ m)),
          substNum_term_of_hasNumVar_false (hNum x s List.mem_cons_self)]
      · dsimp only [applyOpsTerm]
        rw [ih (fun x' s' m => hNum x' s' (List.mem_cons_of_mem _ m))
            (fun Y' Z' m => hStr Y' Z' (List.mem_cons_of_mem _ m)),
          renameStrTerm_unused _ (hStr Y Z List.mem_cons_self)]


end PNP.RSUVIsomorphism
