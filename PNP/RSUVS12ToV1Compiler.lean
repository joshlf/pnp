/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RSUVLevel1S12Compiler

/-!
# Backward Level-1 RSUV `PV₁` Axiom Compiler (`PV1EqAx → V¹`)

This module compiles Cobham `PV₁` function-evaluation axioms (`PV1EqAx false`) into the
two-sorted `V¹` sequent calculus `V1SOProof`, forming the equational core for the backward Level-1
RSUV proof compiler (`S¹₂ → V¹`).

## Main Results

- `v1_comp_elim`: general fresh-variable elimination for `pv1FuncEval (g.comp hs)` in `V1SOProof`.
- `v1_pv1Eval_lrnStep`: open step equation for Cobham limited recursion (`PV1Func.lrn`) proved by
  step-by-step table comparison via `indSigma11b`.
- `v1_rsuv_pv1EqAx`: compiles every pure Cobham `PV₁` equation axiom (`PV1EqAx false`) into
  `V1SOProof`.
-/

namespace PNP.RSUVIsomorphism

open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderPSpaceExpArith
open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.S12FreeCutElimination

/-! ## Section 1: `PV₁` Composition/LRN Unpacking and `PV1EqAx` Compilation in `V¹` -/

/-- Semantic `Σ^B_0` validity rule from arbitrary `Σ^B_0` premises in `Γ`. -/
theorem v1_s0_from_ctx {Γ Δ : List SOForm} {pre : List SigmaB0Form} {d : SigmaB0Form}
    (hsub : ∀ g ∈ pre, SOForm.s0 g ∈ Γ)
    (hv : ∀ ρ σ, (∀ g ∈ pre, satSigmaB0 ρ σ g = true) → satSigmaB0 ρ σ d = true) :
    V1SOProof Γ (SOForm.s0 d :: Δ) :=
  V1SOProof.weaken
    (fun γ hγ => by
      simp only [List.mem_map] at hγ
      obtain ⟨g, hg, rfl⟩ := hγ
      exact hsub g hg)
    (fun δ hδ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ
      subst hδ
      exact List.mem_cons_self)
    (v1_s0_1 (Γ := pre) (d := d) hv)

/-- Semantic `Σ^B_0` contradiction rule from arbitrary `Σ^B_0` premises in `Γ`. -/
theorem v1_s0_contra_from_ctx {Γ Δ : List SOForm} {pre : List SigmaB0Form}
    (hsub : ∀ g ∈ pre, SOForm.s0 g ∈ Γ)
    (hv : ∀ ρ σ, (∀ g ∈ pre, satSigmaB0 ρ σ g = true) → False) :
    V1SOProof Γ Δ :=
  V1SOProof.weaken
    (fun γ hγ => by
      simp only [List.mem_map] at hγ
      obtain ⟨g, hg, rfl⟩ := hγ
      exact hsub g hg)
    (fun _ hδ => False.elim (List.not_mem_nil hδ))
    (v1_s0_0 (Γ := pre) hv)

/-- Semantic `Σ^B_0` multi-conclusion validity rule from arbitrary `Σ^B_0` formulas in `Γ` and `Δ`. -/
theorem v1_s0_valid_from_ctx {Γ Δ : List SOForm} {pre post : List SigmaB0Form}
    (hpre : ∀ g ∈ pre, SOForm.s0 g ∈ Γ) (hpost : ∀ d ∈ post, SOForm.s0 d ∈ Δ)
    (hv : ∀ ρ σ, (∀ g ∈ pre, satSigmaB0 ρ σ g = true) → ∃ d ∈ post, satSigmaB0 ρ σ d = true) :
    V1SOProof Γ Δ :=
  V1SOProof.weaken
    (fun γ hγ => by rcases List.mem_map.mp hγ with ⟨g, hg, rfl⟩; exact hpre g hg)
    (fun δ hδ => by rcases List.mem_map.mp hδ with ⟨d, hd, rfl⟩; exact hpost d hd)
    (v1_s0_valid pre post hv)

private theorem renameStrTerm_sumInputLens_s2v (Y Z : Nat) :
    ∀ {k : Nat} (iv : Fin k → Nat),
      renameStrTerm Y Z (sumInputLens iv) = sumInputLens (fun i => if iv i = Y then Z else iv i)
  | 0, _ => rfl
  | _ + 1, iv => by
      dsimp only [sumInputLens, renameStrTerm]
      rw [renameStrTerm_sumInputLens_s2v Y Z (fun j => iv j.succ)]

private theorem renameStr_bindPV1Term_s2v {ctx : Nat} (Y W : Nat) (t : PV1Term false ctx)
    (sMap : Fin ctx → Nat) (Zout nB sN : Nat) (body : SOForm)
    (hYZ : Y < sN ∨ sN + pv1StrSpan t.toFunc ≤ Y) (hZ : Zout ≠ Y) :
    renameFreeStrSO Y W (bindPV1Term t sMap Zout nB sN body) =
      bindPV1Term t (fun i => if sMap i = Y then W else sMap i) Zout nB sN
        (renameFreeStrSO Y W body) := by
  dsimp only [bindPV1Term, renameFreeStrSO]
  simp only [hZ, ↓reduceIte, renameFreeStrSO_pv1FuncEval Y W t.toFunc sMap Zout nB sN hYZ]
  congr 2
  · dsimp only [polyBoundNumTerm, renameStrTerm]
    have hpow : ∀ (e : Nat) (u : NumTerm),
        renameStrTerm Y W (powNumTerm u e) = powNumTerm (renameStrTerm Y W u) e := by
      intro e; induction e with
      | zero => intro _; rfl
      | succ e ih => intro u; dsimp only [powNumTerm, renameStrTerm]; rw [ih]
    have hconst : ∀ c : Nat, renameStrTerm Y W (natConstNumTerm c) = natConstNumTerm c := by
      intro c; induction c with
      | zero => rfl
      | succ c ih => dsimp only [natConstNumTerm, renameStrTerm]; rw [ih]
    rw [hconst, hpow]; dsimp only [renameStrTerm]; rw [renameStrTerm_sumInputLens_s2v]

private theorem renameStr_atomBody_s2v (pol isLe : Bool) (sB nB W₁ W₂ : Nat) (hW : W₁ ≠ sB + 1) :
    renameFreeStrSO (sB + 1) W₂ (renameFreeStrSO sB W₁
      (.s0 (if pol then (if isLe then binLeForm sB (sB + 1) nB else binEqForm sB (sB + 1) nB)
            else .neg (if isLe then binLeForm sB (sB + 1) nB else binEqForm sB (sB + 1) nB)))) =
      .s0 (if pol then (if isLe then binLeForm W₁ W₂ nB else binEqForm W₁ W₂ nB)
            else .neg (if isLe then binLeForm W₁ W₂ nB else binEqForm W₁ W₂ nB)) := by
  have h1 : sB + 1 ≠ sB := by omega
  cases pol <;> cases isLe <;>
    simp only [↓reduceIte, Bool.false_eq_true, renameFreeStrSO, renameStrS0, binLeForm, binEqForm,
      SigmaB0Form.iff, SigmaB0Form.imp, renameStrTerm, h1, hW]

/-- Constructive introduction of `rsuvAtomAux pol isLe t₁ t₂ sMap nB sB` in `V1SOProof`. -/
theorem v1_rsuvAtom_intro (pol isLe : Bool) {ctx : Nat} (t₁ t₂ : PV1Term false ctx)
    (sMap : Fin ctx → Nat) (nB sB floor : Nat) {Γ Δ : List SOForm} (hp : 0 < nB)
    (hs₁ : ∀ i, sMap i < sB + 2 ∨ sB + 2 + pv1StrSpan t₁.toFunc ≤ sMap i)
    (hs₂ : ∀ i, sMap i < sB + 2 ∨ sB + 2 + pv1StrSpan t₂.toFunc ≤ sMap i)
    (hz₀ : ∀ i, sB ≠ sMap i) (hz₁ : ∀ i, sB + 1 ≠ sMap i)
    (hbody : ∀ W₁ W₂ : Nat,
      max floor (sB + 2 + max (pv1StrSpan t₁.toFunc) (pv1StrSpan t₂.toFunc)) < W₁ → W₁ < W₂ →
      maxStrList Γ < W₁ → maxStrList Δ < W₁ →
      V1SOProof (pv1FuncEval t₁.toFunc sMap W₁ nB (sB + 2) ::
        pv1FuncEval t₂.toFunc sMap W₂ nB (sB + 2) :: Γ)
        (.s0 (if pol then (if isLe then binLeForm W₁ W₂ nB else binEqForm W₁ W₂ nB)
              else .neg (if isLe then binLeForm W₁ W₂ nB else binEqForm W₁ W₂ nB)) :: Δ)) :
    V1SOProof Γ (rsuvAtomAux pol isLe t₁ t₂ sMap nB sB :: Δ) := by
  let fl := max floor (max (sB + 2 + max (pv1StrSpan t₁.toFunc) (pv1StrSpan t₂.toFunc))
    (max (maxStrList Γ) (maxStrList Δ)))
  dsimp only [rsuvAtomAux]
  refine v1_bindPV1Term_exists_any t₁ sMap sB nB (sB + 2) _ fl hp hs₁ (by omega) hz₀ fun W₁ hW1 => ?_
  have hid0 : (fun i => if sMap i = sB then W₁ else sMap i) = sMap :=
    funext fun i => by simp only [(hz₀ i).symm, ↓reduceIte]
  rw [renameStr_bindPV1Term_s2v sB W₁ t₂ sMap (sB + 1) nB (sB + 2) _
      (Or.inl (by omega)) (by omega), hid0]
  refine v1_bindPV1Term_exists_any t₂ sMap (sB + 1) nB (sB + 2) _ (max W₁ fl) hp hs₂
    (by omega) hz₁ fun W₂ hW2 => ?_
  rw [renameStr_atomBody_s2v pol isLe sB nB W₁ W₂ (by omega)]
  have hW1_fl : fl < W₁ := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hW1
  have hW2_fl : W₁ < W₂ :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hW2
  refine V1SOProof.weaken
    (fun γ hγ => by
      rcases List.mem_cons.mp hγ with rfl | h1
      · exact List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact List.mem_cons_self
        · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ h2))))
    (fun δ hδ => hδ)
    (hbody W₁ W₂ (by omega) hW2_fl (by omega) (by omega))

/-- Constructive elimination of `rsuvAtomAux pol isLe t₁ t₂ sMap nB sB` in `V1SOProof`. -/
theorem v1_rsuvAtom_elim (pol isLe : Bool) {ctx : Nat} (t₁ t₂ : PV1Term false ctx)
    (sMap : Fin ctx → Nat) (nB sB floor : Nat) {Γ Δ : List SOForm}
    (hz₀ : ∀ i, sB ≠ sMap i) (hz₁ : ∀ i, sB + 1 ≠ sMap i)
    (hbody : ∀ W₁ W₂ : Nat,
      max floor (sB + 2 + max (pv1StrSpan t₁.toFunc) (pv1StrSpan t₂.toFunc)) < W₁ → W₁ < W₂ →
      maxStrList Γ < W₁ → maxStrList Δ < W₁ →
      V1SOProof (.s0 (if pol then (if isLe then binLeForm W₁ W₂ nB else binEqForm W₁ W₂ nB)
            else .neg (if isLe then binLeForm W₁ W₂ nB else binEqForm W₁ W₂ nB)) ::
        pv1FuncEval t₁.toFunc sMap W₁ nB (sB + 2) ::
        pv1FuncEval t₂.toFunc sMap W₂ nB (sB + 2) :: Γ) Δ) :
    V1SOProof (rsuvAtomAux pol isLe t₁ t₂ sMap nB sB :: Γ) Δ := by
  let fl := max floor (max (sB + 2 + max (pv1StrSpan t₁.toFunc) (pv1StrSpan t₂.toFunc))
    (max (maxStrList Γ) (maxStrList Δ)))
  dsimp only [rsuvAtomAux]
  refine v1_bindPV1Term_elim_any t₁ sMap sB nB (sB + 2) fl _ (by omega) hz₀ fun W₁ hW1 _ => ?_
  have hid0 : (fun i => if sMap i = sB then W₁ else sMap i) = sMap :=
    funext fun i => by simp only [(hz₀ i).symm, ↓reduceIte]
  rw [renameStr_bindPV1Term_s2v sB W₁ t₂ sMap (sB + 1) nB (sB + 2) _
      (Or.inl (by omega)) (by omega), hid0]
  refine v1_wSwapL (v1_bindPV1Term_elim_any t₂ sMap (sB + 1) nB (sB + 2) (max W₁ fl) _
    (by omega) hz₁ fun W₂ hW2 _ => ?_)
  rw [renameStr_atomBody_s2v pol isLe sB nB W₁ W₂ (by omega)]
  have hW1_fl : fl < W₁ := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hW1
  have hW2_fl : W₁ < W₂ :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hW2
  exact V1SOProof.weaken
    (fun γ hγ => by
      rcases List.mem_cons.mp hγ with rfl | h1
      · exact List.Mem.tail _ List.mem_cons_self
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact List.mem_cons_self
          · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
              (List.Mem.tail _ h3)))))
    (fun δ hδ => hδ)
    (hbody W₁ W₂ (by omega) hW2_fl (by omega) (by omega))

private theorem renameFreeStrSO_bindCompArgs {k m : Nat}
    (g : PV1Func false m) (hs : Fin m → PV1Func false k) (iv : Fin k → Nat)
    (ov nB sB : Nat) :
    ∀ (rem idx W Z : Nat) (midVars : Fin m → Nat),
      rem + idx ≤ m → W < sB + idx → (∀ i, iv i ≠ W) → ov ≠ W →
      renameFreeStrSO W Z
        (bindCompArgs m (fun i V => pv1FuncEval (hs i) iv V nB (sB + m))
          (fun i => polyBoundNumTerm (lenPoly (hs i)) (sumInputLens iv))
          (pv1FuncEval g midVars ov nB (sB + m)) sB rem idx) =
      bindCompArgs m (fun i V => pv1FuncEval (hs i) iv V nB (sB + m))
        (fun i => polyBoundNumTerm (lenPoly (hs i)) (sumInputLens iv))
        (pv1FuncEval g (fun j => if midVars j = W then Z else midVars j) ov nB (sB + m))
        sB rem idx
  | 0, idx, W, Z, midVars, _, hW, _, hov => by
      dsimp only [bindCompArgs]
      rw [renameFreeStrSO_pv1FuncEval W Z g midVars ov nB (sB + m) (Or.inl (by omega))]
      simp only [hov, ↓reduceIte]
  | rem + 1, idx, W, Z, midVars, hle, hW, hWin, hov => by
      have hlt : idx < m := by omega
      dsimp only [bindCompArgs]; simp only [hlt, ↓reduceDIte, renameFreeStrSO]
      have hne : sB + idx ≠ W := by omega
      simp only [hne, ↓reduceIte]
      have hpow : ∀ (e : Nat) (u : NumTerm),
          renameStrTerm W Z (powNumTerm u e) = powNumTerm (renameStrTerm W Z u) e := by
        intro e; induction e with
        | zero => intro _; rfl
        | succ e ih => intro u; dsimp only [powNumTerm, renameStrTerm]; rw [ih]
      have hconst : ∀ c : Nat, renameStrTerm W Z (natConstNumTerm c) = natConstNumTerm c := by
        intro c; induction c with
        | zero => rfl
        | succ c ih => dsimp only [natConstNumTerm, renameStrTerm]; rw [ih]
      have hfin : (fun j => if iv j = W then Z else iv j) = iv :=
        funext fun j => by simp only [hWin j, ↓reduceIte]
      have hlen : renameStrTerm W Z (polyBoundNumTerm (lenPoly (hs ⟨idx, hlt⟩)) (sumInputLens iv)) =
          polyBoundNumTerm (lenPoly (hs ⟨idx, hlt⟩)) (sumInputLens iv) := by
        dsimp only [polyBoundNumTerm, renameStrTerm]
        rw [hconst, hpow]; dsimp only [renameStrTerm]; rw [renameStrTerm_sumInputLens_s2v, hfin]
      rw [hlen, renameFreeStrSO_pv1FuncEval W Z (hs ⟨idx, hlt⟩) iv (sB + idx) nB (sB + m) (Or.inl (by omega)),
        hfin, renameFreeStrSO_bindCompArgs g hs iv ov nB sB rem (idx + 1) W Z midVars
          (by omega) (by omega) hWin hov]
      simp only [hne, ↓reduceIte]

private theorem v1_comp_elim_rec {m k : Nat} (g : PV1Func false m) (hs : Fin m → PV1Func false k)
    (iv : Fin k → Nat) (ov nB sB : Nat)
    (hsiv : ∀ i, iv i < sB ∨ sB + m ≤ iv i) (hso : ov < sB ∨ sB + m ≤ ov) :
    ∀ (rem idx : Nat) (mid : Fin m → Nat) (floor : Nat) (Γ Δ : List SOForm),
      rem + idx = m →
      (∀ j : Fin m, idx ≤ j.val → mid j = sB + j.val) →
      (∀ j : Fin m, j.val < idx → sB + m ≤ mid j) →
      bindCompArgs m (fun i V => pv1FuncEval (hs i) iv V nB (sB + m))
        (fun i => polyBoundNumTerm (lenPoly (hs i)) (sumInputLens iv))
        (pv1FuncEval g mid ov nB (sB + m)) sB rem idx ∈ Γ →
      (∀ (mid' : Fin m → Nat),
        (∀ j : Fin m, j.val < idx → mid' j = mid j) →
        (∀ j : Fin m, idx ≤ j.val →
          max floor (sB + m + max (pv1StrSpan g) (finMaxNat fun r => pv1StrSpan (hs r))) < mid' j) →
        (∀ i j : Fin m, idx ≤ i.val → i ≠ j → mid' i ≠ mid' j) →
        V1SOProof (pv1FuncEval g mid' ov nB (sB + m) ::
          ((List.finRange m).drop idx).map (fun j => pv1FuncEval (hs j) iv (mid' j) nB (sB + m)) ++ Γ) Δ) →
      V1SOProof Γ Δ
  | 0, idx, mid, floor, Γ, Δ, hsum, hge, _, hΓ, huse => by
      have hidx : idx = m := by omega
      subst hidx
      dsimp only [bindCompArgs] at hΓ
      rw [List.drop_of_length_le (by simp)] at huse
      exact v1_focusL (huse mid (fun _ _ => rfl) (fun j h => absurd h (Nat.not_le_of_lt j.isLt))
        (fun i _ h => absurd h (Nat.not_le_of_lt i.isLt))) hΓ
  | rem + 1, idx, mid, floor, Γ, Δ, hsum, hge, hlt, hΓ, huse => by
      have hlt_idx : idx < m := by omega
      refine v1_focusL ?_ hΓ
      dsimp only [bindCompArgs]; simp only [hlt_idx, ↓reduceDIte]
      let fl := max floor (max (finMaxNat mid)
        (sB + m + max (pv1StrSpan g) (finMaxNat fun r => pv1StrSpan (hs r))))
      refine v1_exStrL_any fl fun Z hZ _ => ?_
      have hZ_fl : fl < Z := hZ
      have hZ_floor : floor < Z := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hZ_fl
      have hZ_mid : finMaxNat mid < Z :=
        Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hZ_fl
      have hZ_span : sB + m + max (pv1StrSpan g) (finMaxNat fun r => pv1StrSpan (hs r)) < Z :=
        Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hZ_fl
      have hiv_ne : ∀ i, iv i ≠ sB + idx := fun i => by rcases hsiv i with h | h <;> omega
      have hov_ne : ov ≠ sB + idx := by rcases hso with h | h <;> omega
      have hren_ev := renameFreeStrSO_pv1FuncEval (sB + idx) Z (hs ⟨idx, hlt_idx⟩) iv (sB + idx)
        nB (sB + m) (Or.inl (by omega))
      have hin_id : (fun i => if iv i = sB + idx then Z else iv i) = iv :=
        funext fun i => by simp only [hiv_ne i, ↓reduceIte]
      rw [renameFreeStrSO_and, hren_ev, hin_id]
      simp only [↓reduceIte]
      rw [renameFreeStrSO_bindCompArgs g hs iv ov nB sB rem (idx + 1) (sB + idx) Z mid
        (by omega) (by omega) hiv_ne hov_ne]
      let mid1 : Fin m → Nat := fun j => if mid j = sB + idx then Z else mid j
      have hmid1_upd : mid1 = fun j => if j.val = idx then Z else mid j := by
        funext j
        dsimp only [mid1]
        rcases Nat.lt_or_ge j.val idx with hj_lt | hj_ge
        · have hj_m := hlt j hj_lt
          simp only [show mid j ≠ sB + idx by omega, show j.val ≠ idx by omega, ↓reduceIte]
        · rcases Nat.eq_or_lt_of_le hj_ge with rfl | hj_gt
          · rw [(hge j (Nat.le_refl _)).symm]; simp only [↓reduceIte]
          · rw [hge j (Nat.le_of_lt hj_gt)]
            simp only [show sB + j.val ≠ sB + idx by omega, show j.val ≠ idx by omega, ↓reduceIte]
      refine v1_wSwapL (.andL ?_)
      let flNext := max Z floor
      refine v1_comp_elim_rec g hs iv ov nB sB hsiv hso rem (idx + 1) mid1 flNext _ Δ
        (by omega)
        (fun j hj => by rw [hmid1_upd]; simp only [show j.val ≠ idx by omega, ↓reduceIte]; exact hge j (by omega))
        (fun j hj => by
          rw [hmid1_upd]
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | h
          · simp only [show j.val ≠ idx by omega, ↓reduceIte]; exact hlt j h
          · simp only [h, ↓reduceIte]; omega)
        (List.Mem.tail _ List.mem_cons_self)
        fun mid' hm_lt hm_ge hm_ne => ?_
      have hm_idx : mid' ⟨idx, hlt_idx⟩ = Z := by
        rw [hm_lt ⟨idx, hlt_idx⟩ (Nat.lt_succ_self idx), hmid1_upd]; simp only [↓reduceIte]
      have hdrop : (List.finRange m).drop idx = ⟨idx, hlt_idx⟩ :: (List.finRange m).drop (idx + 1) := by
        rw [← List.getElem_cons_drop (by simp [hlt_idx])]
        simp [List.getElem_finRange]
      have huse' := huse mid'
        (fun j hj => by
          have := hm_lt j (Nat.lt_succ_of_lt hj)
          rw [hmid1_upd] at this
          simpa only [show j.val ≠ idx by omega, ↓reduceIte] using this)
        (fun j hj => by
          rcases Nat.eq_or_lt_of_le hj with h | h
          · obtain rfl : j = ⟨idx, hlt_idx⟩ := Fin.ext h.symm
            rw [hm_idx]; exact Nat.max_lt.mpr ⟨hZ_floor, hZ_span⟩
          · have hg := hm_ge j (by omega)
            have hfl_lt : floor < flNext := Nat.lt_of_lt_of_le hZ_floor (Nat.le_max_left Z floor)
            exact Nat.max_lt.mpr ⟨by omega, by omega⟩)
        (fun i j hi hij => by
          rcases Nat.eq_or_lt_of_le hi with h | h
          · obtain rfl : i = ⟨idx, hlt_idx⟩ := Fin.ext h.symm
            rw [hm_idx]
            rcases Nat.lt_or_ge j.val (idx + 1) with hj_lt | hj_ge
            · have hj_lt' : j.val < idx := by
                rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj_lt) with hj | hj
                · exact hj
                · exact absurd (Fin.ext hj.symm) hij
              rw [hm_lt j (Nat.lt_succ_of_lt hj_lt'), hmid1_upd]
              simp only [show j.val ≠ idx by omega, ↓reduceIte]
              have hmj := le_finMaxNat mid j
              omega
            · have hg := hm_ge j hj_ge
              have hZ_le : Z ≤ flNext := Nat.le_max_left Z floor
              omega
          · exact hm_ne i j h hij)
      exact V1SOProof.weaken (fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h1
        · exact List.mem_cons_self
        · rcases List.mem_append.mp h1 with hmap | hrest
          · rw [hdrop, List.map_cons] at hmap
            rcases List.mem_cons.mp hmap with rfl | htail
            · rw [hm_idx]
              exact List.Mem.tail _ (List.mem_append_right _ List.mem_cons_self)
            · exact List.Mem.tail _ (List.mem_append_left _ htail)
          · exact List.Mem.tail _ (List.mem_append_right _
              (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hrest)))))
        (fun _ m => m) huse'

/-- General fresh-variable elimination for `pv1FuncEval (g.comp hs) iv ov nB sB ∈ Γ` in `V1SOProof`. -/
theorem v1_comp_elim {m k : Nat} (g : PV1Func false m) (hs : Fin m → PV1Func false k)
    (iv : Fin k → Nat) (ov nB sB floor : Nat) {Γ Δ : List SOForm}
    (hsiv : ∀ i, iv i < sB ∨ sB + m ≤ iv i) (hso : ov < sB ∨ sB + m ≤ ov)
    (hΓ : pv1FuncEval (g.comp hs) iv ov nB sB ∈ Γ)
    (huse : ∀ (mid : Fin m → Nat),
      (∀ j, max floor (sB + m + max (pv1StrSpan g) (finMaxNat fun r => pv1StrSpan (hs r))) < mid j) →
      (∀ i j, i ≠ j → mid i ≠ mid j) →
      V1SOProof (pv1FuncEval g mid ov nB (sB + m) ::
        ((List.finRange m).map fun j => pv1FuncEval (hs j) iv (mid j) nB (sB + m)) ++ Γ) Δ) :
    V1SOProof Γ Δ :=
  v1_comp_elim_rec g hs iv ov nB sB hsiv hso m 0 (fun j => sB + j.val) floor Γ Δ
    (Nat.add_zero m) (fun _ _ => rfl) (fun _ h => absurd h (Nat.not_lt_zero _)) hΓ
    fun mid' _ hm_ge hm_ne =>
      huse mid' (fun j => hm_ge j (Nat.zero_le j.val)) (fun i j hij => hm_ne i j (Nat.zero_le i.val) hij)

/-- Cut a list of provable formulas into the antecedent of a `V1SOProof` sequent. -/
theorem v1_cut_list : ∀ (xs : List SOForm) {Γ Δ : List SOForm},
    (∀ x ∈ xs, V1SOProof Γ [x]) → V1SOProof (xs ++ Γ) Δ → V1SOProof Γ Δ
  | [], _, _, _, h => h
  | x :: xs, Γ, Δ, hx, h =>
      v1_cut1L x (hx x List.mem_cons_self)
        (v1_cut_list xs
          (fun y hy => V1SOProof.weaken (fun _ m => List.mem_cons_of_mem _ m) (fun _ m => m)
            (hx y (List.mem_cons_of_mem _ hy)))
          (V1SOProof.weaken (fun γ hγ => by
            rcases List.mem_cons.mp hγ with rfl | h1
            · exact List.mem_append_right _ List.mem_cons_self
            · rcases List.mem_append.mp h1 with mL | mR
              · exact List.mem_append_left _ mL
              · exact List.mem_append_right _ (List.Mem.tail _ mR)) (fun _ m => m) h))

/-- Congruence of `pv1FuncEval f` outputs from provably bin-equal input strings in `V1SOProof`. -/
theorem v1_pv1FuncEval_unique_args {k : Nat} (f : PV1Func false k)
    (in₁ in₂ : Fin k → Nat) (out₁ out₂ nB₁ sB₁ nB₂ sB₂ vj : Nat) {Γ : List SOForm}
    (hp₁ : 0 < nB₁) (hp₂ : 0 < nB₂)
    (hIn₁ : ∀ i, in₁ i < sB₁ ∨ sB₁ + pv1StrSpan f ≤ in₁ i) (ho₁ : out₁ < sB₁ ∨ sB₁ + pv1StrSpan f ≤ out₁)
    (hIn₂ : ∀ i, in₂ i < sB₂ ∨ sB₂ + pv1StrSpan f ≤ in₂ i) (ho₂ : out₂ < sB₂ ∨ sB₂ + pv1StrSpan f ≤ out₂)
    (h1 : pv1FuncEval f in₁ out₁ nB₁ sB₁ ∈ Γ)
    (h2 : pv1FuncEval f in₂ out₂ nB₂ sB₂ ∈ Γ)
    (heq : ∀ i : Fin k, V1SOProof Γ [.s0 (binEqForm (in₁ i) (in₂ i) vj)]) :
    V1SOProof Γ [.s0 (binEqForm out₁ out₂ vj)] :=
  v1_cut_list ((List.finRange k).map fun i => .s0 (binEqForm (in₁ i) (in₂ i) vj))
    (fun x hx => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact heq i)
    (V1SOProof.weaken (fun γ hγ => by
      rcases List.mem_cons.mp hγ with rfl | hγ
      · exact List.mem_append_right _ h1
      · rcases List.mem_cons.mp hγ with rfl | hγ
        · exact List.mem_append_right _ h2
        · exact List.mem_append_left _ hγ)
      (fun _ m => m) (v1_pv1FuncEval_unique f in₁ in₂ out₁ out₂ nB₁ sB₁ nB₂ sB₂ vj
        hp₁ hp₂ hIn₁ ho₁ hIn₂ ho₂))

private theorem v1_compAx_unique {m k ctx : Nat} (g : PV1Func false m) (hs : Fin m → PV1Func false k)
    (args : Fin k → PV1Term false ctx) (sMap : Fin ctx → Nat) (W₁ W₂ nB sB : Nat)
    {Γ : List SOForm} (hp : 0 < nB)
    (hsMap : ∀ i, sMap i < sB + 2 ∨
      sB + 2 + max (pv1StrSpan (PV1Term.app (.comp g hs) args).toFunc)
        (pv1StrSpan (PV1Term.app g fun j => PV1Term.app (hs j) args).toFunc) ≤ sMap i)
    (hW₁ : sB + 2 + max (pv1StrSpan (PV1Term.app (.comp g hs) args).toFunc)
      (pv1StrSpan (PV1Term.app g fun j => PV1Term.app (hs j) args).toFunc) < W₁)
    (hW₂ : W₁ < W₂)
    (h1 : pv1FuncEval (PV1Term.app (.comp g hs) args).toFunc sMap W₁ nB (sB + 2) ∈ Γ)
    (h2 : pv1FuncEval (PV1Term.app g fun j => PV1Term.app (hs j) args).toFunc sMap W₂ nB (sB + 2) ∈ Γ) :
    V1SOProof Γ [.s0 (binEqForm W₁ W₂ nB)] := by
  change sB + 2 + max (pv1StrSpan (.comp (.comp g hs) fun r => (args r).toFunc))
      (pv1StrSpan (.comp g fun r => .comp (hs r) fun i => (args i).toFunc)) < W₁ at hW₁
  change pv1FuncEval (.comp (.comp g hs) fun r => (args r).toFunc) sMap W₁ nB (sB + 2) ∈ Γ at h1
  change pv1FuncEval (.comp g fun r => .comp (hs r) fun i => (args i).toFunc) sMap W₂ nB (sB + 2) ∈ Γ at h2
  have hsp1 : k + max (pv1StrSpan (.comp g hs)) (finMaxNat fun r => pv1StrSpan (args r).toFunc) ≤
      pv1StrSpan (.comp (.comp g hs) fun r => (args r).toFunc) := Nat.le_refl _
  have hsp2 : m + max (pv1StrSpan g)
      (finMaxNat fun r => pv1StrSpan (.comp (hs r) fun i => (args i).toFunc)) ≤
      pv1StrSpan (.comp g fun r => .comp (hs r) fun i => (args i).toFunc) := Nat.le_refl _
  have hsp3 : m + max (pv1StrSpan g) (finMaxNat fun r => pv1StrSpan (hs r)) ≤
      pv1StrSpan (.comp g hs) := Nat.le_refl _
  have hsMap' : ∀ i, sMap i < sB + 2 ∨
      sB + 2 + max (pv1StrSpan (.comp (.comp g hs) fun r => (args r).toFunc))
        (pv1StrSpan (.comp g fun r => .comp (hs r) fun i => (args i).toFunc)) ≤ sMap i := hsMap
  have hW₁' : sB + 2 + max (pv1StrSpan (.comp (.comp g hs) fun r => (args r).toFunc))
      (pv1StrSpan (.comp g fun r => .comp (hs r) fun i => (args i).toFunc)) < W₁ := hW₁
  have hmL := Nat.le_max_left (pv1StrSpan (.comp (.comp g hs) fun r => (args r).toFunc))
    (pv1StrSpan (.comp g fun r => .comp (hs r) fun i => (args i).toFunc))
  have hmR := Nat.le_max_right (pv1StrSpan (.comp (.comp g hs) fun r => (args r).toFunc))
    (pv1StrSpan (.comp g fun r => .comp (hs r) fun i => (args i).toFunc))
  refine v1_comp_elim (.comp g hs) (fun r => (args r).toFunc) sMap W₁ nB (sB + 2) W₂
    (fun i => (hsMap' i).elim Or.inl fun h => Or.inr (by omega)) (Or.inr (by omega)) h1 fun midA hmA _ => ?_
  refine v1_comp_elim g hs midA W₁ nB (sB + 2 + k) W₂
    (fun i => Or.inr (by have := hmA i; omega)) (Or.inr (by omega)) List.mem_cons_self
    fun midH₁ hmH1 _ => ?_
  refine v1_comp_elim g (fun r => .comp (hs r) fun i => (args i).toFunc) sMap W₂ nB (sB + 2) W₂
    (fun i => (hsMap' i).elim Or.inl fun h => Or.inr (by omega)) (Or.inr (by omega))
    (List.Mem.tail _ (List.mem_append_right _ (List.Mem.tail _ (List.mem_append_right _ h2))))
    fun midH₂ hmH2 _ => ?_
  refine V1SOProof.cut (.s0 (binEqForm W₁ W₂ 0)) ?_
    (v1_s0_from_ctx (pre := [binEqForm W₁ W₂ 0]) (fun _ h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; exact List.mem_cons_self)
      fun ρ σ hall => by
        have h := hall _ List.mem_cons_self; simp only [sat_binEqForm] at h ⊢; exact h)
  refine v1_wR1 (v1_pv1FuncEval_unique_args g midH₁ midH₂ W₁ W₂ nB (sB + 2 + k + m) nB (sB + 2 + m) 0 hp hp
    (fun j => Or.inr (by
      have := hmH1 j; have := Nat.le_max_left (pv1StrSpan g) (finMaxNat fun r => pv1StrSpan (hs r)); omega))
    (Or.inr (by have := Nat.le_max_left (pv1StrSpan g) (finMaxNat fun r => pv1StrSpan (hs r)); omega))
    (fun j => Or.inr (by
      have := hmH2 j
      have := Nat.le_max_left (pv1StrSpan g)
        (finMaxNat fun r => pv1StrSpan (.comp (hs r) fun i => (args i).toFunc))
      omega))
    (Or.inr (by
      have := Nat.le_max_left (pv1StrSpan g)
        (finMaxNat fun r => pv1StrSpan (.comp (hs r) fun i => (args i).toFunc))
      omega))
    (by
      apply List.Mem.tail
      exact List.mem_append_right _ List.mem_cons_self)
    List.mem_cons_self
    fun j => ?_) List.mem_cons_self
  have hj_mem : pv1FuncEval (.comp (hs j) fun i => (args i).toFunc) sMap (midH₂ j) nB (sB + 2 + m) ∈
      pv1FuncEval g midH₂ W₂ nB (sB + 2 + m) ::
        List.map (fun r => pv1FuncEval (.comp (hs r) fun i => (args i).toFunc) sMap (midH₂ r) nB (sB + 2 + m))
          (List.finRange m) ++
      (pv1FuncEval g midH₁ W₁ nB (sB + 2 + k + m) ::
        List.map (fun r => pv1FuncEval (hs r) midA (midH₁ r) nB (sB + 2 + k + m)) (List.finRange m) ++
        (pv1FuncEval (.comp g hs) midA W₁ nB (sB + 2 + k) ::
          List.map (fun r => pv1FuncEval (args r).toFunc sMap (midA r) nB (sB + 2 + k)) (List.finRange k) ++ Γ)) :=
    List.Mem.tail _ (List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))
  have hj_sp := le_finMaxNat (fun r => pv1StrSpan (.comp (hs r) fun i => (args i).toFunc)) j
  have hj_h := le_finMaxNat (fun r => pv1StrSpan (hs r)) j
  refine v1_comp_elim (hs j) (fun i => (args i).toFunc) sMap (midH₂ j) nB (sB + 2 + m) (midH₂ j)
    (fun i => (hsMap' i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by
      have hmr := Nat.le_max_right (pv1StrSpan g)
        (finMaxNat fun r => pv1StrSpan (.comp (hs r) fun i => (args i).toFunc))
      omega)))
    (Or.inr (by have := hmH2 j; omega))
    hj_mem fun midA' hmA' _ => ?_
  refine v1_pv1FuncEval_unique_args (hs j) midA midA' (midH₁ j) (midH₂ j)
    nB (sB + 2 + k + m) nB (sB + 2 + m + k) 0 hp hp
    (fun i => Or.inr (by have := hmA i; omega))
    (Or.inr (by have := hmH1 j; omega))
    (fun i => Or.inr (by
      have := hmA' i
      have h1 := Nat.le_max_left (pv1StrSpan (hs j)) (finMaxNat fun i => pv1StrSpan (args i).toFunc)
      have h2 : pv1StrSpan (hs j) + k ≤ pv1StrSpan (.comp (hs j) fun i => (args i).toFunc) := by
        dsimp [pv1StrSpan]; omega
      omega))
    (Or.inr (by
      have := hmH2 j
      have h1 := Nat.le_max_left (pv1StrSpan (hs j)) (finMaxNat fun i => pv1StrSpan (args i).toFunc)
      have h2 : pv1StrSpan (hs j) + k ≤ pv1StrSpan (.comp (hs j) fun i => (args i).toFunc) := by
        dsimp [pv1StrSpan]; omega
      omega))
    (List.Mem.tail _ (List.mem_append_right _ (List.Mem.tail _ (List.mem_append_right _
      (List.Mem.tail _ (List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)))))))
    List.mem_cons_self
    fun i => ?_
  have hi_sp := le_finMaxNat (fun r => pv1StrSpan (args r).toFunc) i
  refine v1_pv1FuncEval_unique_args (args i).toFunc sMap sMap (midA i) (midA' i)
    nB (sB + 2 + k) nB (sB + 2 + m + k) 0 hp hp
    (fun r => (hsMap' r).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by
      have hmr := Nat.le_max_right (pv1StrSpan (.comp g hs)) (finMaxNat fun r => pv1StrSpan (args r).toFunc)
      omega)))
    (Or.inr (by have := hmA i; omega))
    (fun r => (hsMap' r).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by
      have hmr1 := Nat.le_max_right (pv1StrSpan g)
        (finMaxNat fun r => pv1StrSpan (.comp (hs r) fun i => (args i).toFunc))
      have hmr2 := Nat.le_max_right (pv1StrSpan (hs j)) (finMaxNat fun i => pv1StrSpan (args i).toFunc)
      have hspj : k + max (pv1StrSpan (hs j)) (finMaxNat fun i => pv1StrSpan (args i).toFunc) ≤
          pv1StrSpan (.comp (hs j) fun i => (args i).toFunc) := Nat.le_refl _
      omega)))
    (Or.inr (by
      have := hmA' i
      have hmr2 := Nat.le_max_right (pv1StrSpan (hs j)) (finMaxNat fun i => pv1StrSpan (args i).toFunc)
      have hspj : k + max (pv1StrSpan (hs j)) (finMaxNat fun i => pv1StrSpan (args i).toFunc) ≤
          pv1StrSpan (.comp (hs j) fun i => (args i).toFunc) := Nat.le_refl _
      omega))
    (List.Mem.tail _ (List.mem_append_right _ (List.Mem.tail _ (List.mem_append_right _
      (List.Mem.tail _ (List.mem_append_right _ (List.Mem.tail _ (List.mem_append_left _
        (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)))))))))
    (List.Mem.tail _ (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)))
    fun r => v1_s0_from_ctx (pre := []) (fun _ m0 => False.elim (List.not_mem_nil m0)) fun _ _ _ => by
      simp only [sat_binEqForm, decide_eq_true_eq]

private theorem maxStrVarTerm_sumInputLens_le : ∀ {k : Nat} (iv : Fin k → Nat),
    maxStrVarTerm (sumInputLens iv) ≤ finMaxNat iv
  | 0, _ => Nat.zero_le _
  | _ + 1, iv => by
      dsimp only [sumInputLens, maxStrVarTerm, finMaxNat]
      exact max_le_max (Nat.le_refl _) (maxStrVarTerm_sumInputLens_le (fun j => iv j.succ))

private theorem maxStrVarTerm_polyBound_le (p : PolyBound) (t : NumTerm) :
    maxStrVarTerm (polyBoundNumTerm p t) ≤ maxStrVarTerm t := by
  have hpow : ∀ (e : Nat) (u : NumTerm), maxStrVarTerm (powNumTerm u e) ≤ maxStrVarTerm u := by
    intro e; induction e with
    | zero => intro _; exact Nat.zero_le _
    | succ e ih => intro u; dsimp only [powNumTerm, maxStrVarTerm]; exact max_le (ih u) (Nat.le_refl _)
  have hconst : ∀ c : Nat, maxStrVarTerm (natConstNumTerm c) = 0 := by
    intro c; induction c with
    | zero => rfl
    | succ c ih => dsimp only [natConstNumTerm, maxStrVarTerm]; rw [ih]; rfl
  dsimp only [polyBoundNumTerm, maxStrVarTerm]
  rw [hconst, Nat.zero_max]
  simpa only [maxStrVarTerm, Nat.max_zero] using hpow p.deg (t.add .one)

private theorem v1_pv1Eval_lrnStep {k : Nat} (base : PV1Func false k)
    (step0 step1 : PV1Func false (k + 2)) (bound : PV1Func false (k + 1))
    (isOdd : Bool) (iv : Fin (k + 1) → Nat) (zhx zrec zbnd zst ov1 nB sB : Nat)
    {Γ Δ : List SOForm} (hnB : 0 < nB)
    (hiv : ∀ i, iv i < sB ∨ sB + pv1StrSpan (.lrn base step0 step1 bound) ≤ iv i)
    (hov1 : ov1 < sB ∨ sB + pv1StrSpan (.lrn base step0 step1 bound) ≤ ov1)
    (hzhx : zhx < sB ∨ sB + pv1StrSpan (.lrn base step0 step1 bound) ≤ zhx)
    (hzrec : zrec < sB ∨ sB + pv1StrSpan (.lrn base step0 step1 bound) ≤ zrec)
    (hzbnd : zbnd < sB + 8 ∨ sB + 8 + pv1StrSpan bound ≤ zbnd)
    (hzst : zst < sB + 8 ∨ sB + 8 + pv1StrSpan (if isOdd then step1 else step0) ≤ zst)
    (hΓ1 : pv1FuncEval (.lrn base step0 step1 bound) iv ov1 nB sB ∈ Γ)
    (hΓ_nz : .s0 (.neg (binZeroForm (iv 0) nB)) ∈ Γ)
    (hΓ_par : .s0 (if isOdd then .mem .zero (iv 0) else .neg (.mem .zero (iv 0))) ∈ Γ)
    (hΓ_hx : pv1FuncEval .half (fun _ => iv 0) zhx nB sB ∈ Γ)
    (hΓ_rec : pv1FuncEval (.lrn base step0 step1 bound) (Fin.cases zhx fun j => iv j.succ) zrec nB sB ∈ Γ)
    (hΓ_bnd : pv1FuncEval bound iv zbnd nB (sB + 8) ∈ Γ)
    (hΓ_st : pv1FuncEval (if isOdd then step1 else step0)
      (Fin.cases (iv 0) (Fin.cases zrec fun j => iv j.succ)) zst nB (sB + 8) ∈ Γ) :
    V1SOProof Γ (.s0 (binMinForm zst zbnd ov1 nB) :: Δ) := by
  let lrnF := PV1Func.lrn base step0 step1 bound
  let span := pv1StrSpan lrnF
  have hsp_base : 8 + pv1StrSpan base ≤ span := Nat.add_le_add_left (Nat.le_max_left _ _) 8
  have hsp_bnd : 8 + pv1StrSpan bound ≤ span :=
    Nat.add_le_add_left (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) 8
  have hsp_st : 8 + pv1StrSpan (if isOdd then step1 else step0) ≤ span := by
    have h0 : pv1StrSpan (if isOdd then step1 else step0) ≤ max (pv1StrSpan step0) (pv1StrSpan step1) := by
      cases isOdd
      · exact Nat.le_max_left _ _
      · exact Nat.le_max_right _ _
    have h1 := Nat.le_trans h0 (Nat.le_max_right (pv1StrSpan bound) _)
    exact Nat.add_le_add_left (Nat.le_trans h1 (Nat.le_max_right _ _)) 8
  let tW₁ := NumTerm.add (polyBoundNumTerm (lenPoly lrnF) (sumInputLens iv)) .one
  let iv₂ : Fin (k + 1) → Nat := Fin.cases zhx fun j => iv j.succ
  let tW₂ := NumTerm.add (polyBoundNumTerm (lenPoly lrnF) (sumInputLens iv₂)) .one
  have htW₁_mv : tW₁.maxVar = 0 := by
    dsimp [tW₁, NumTerm.maxVar]; rw [maxVar_polyBoundNumTerm _ _ (maxVar_sumInputLens iv)]; rfl
  have htW₂_mv : tW₂.maxVar = 0 := by
    dsimp [tW₂, NumTerm.maxVar]; rw [maxVar_polyBoundNumTerm _ _ (maxVar_sumInputLens iv₂)]; rfl
  let eb₁ := pv1FuncEval base (fun j => iv j.succ) (sB + 1) (nB + 6) (sB + 8)
  let stB₁ := lrnStepBodyForm (iv 0) sB (sumInputLens iv) tW₁ (lenPoly bound) (lenPoly step0)
    (lenPoly step1) nB sB
    (pv1FuncEval bound (Fin.cases (sB + 3) fun j => iv j.succ) (sB + 6) (nB + 6) (sB + 8))
    (pv1FuncEval step0 (Fin.cases (sB + 3) (Fin.cases (sB + 4) fun j => iv j.succ)) (sB + 7) (nB + 6) (sB + 8))
    (pv1FuncEval step1 (Fin.cases (sB + 3) (Fin.cases (sB + 4) fun j => iv j.succ)) (sB + 7) (nB + 6) (sB + 8))
  let eb₂ := pv1FuncEval base (fun j => iv₂ j.succ) (sB + 1) (nB + 6) (sB + 8)
  let stB₂ := lrnStepBodyForm (iv₂ 0) sB (sumInputLens iv₂) tW₂ (lenPoly bound) (lenPoly step0)
    (lenPoly step1) nB sB
    (pv1FuncEval bound (Fin.cases (sB + 3) fun j => iv₂ j.succ) (sB + 6) (nB + 6) (sB + 8))
    (pv1FuncEval step0 (Fin.cases (sB + 3) (Fin.cases (sB + 4) fun j => iv₂ j.succ)) (sB + 7) (nB + 6) (sB + 8))
    (pv1FuncEval step1 (Fin.cases (sB + 3) (Fin.cases (sB + 4) fun j => iv₂ j.succ)) (sB + 7) (nB + 6) (sB + 8))
  obtain ⟨flY₁, _, hflY₁_eb, hflY₁_st, _⟩ := exists_gt4 0 (maxNumVarSO eb₁) (maxNumVarSO stB₁) 0
  obtain ⟨flZ₁, hflZ₁_iv, hflZ₁_eb, hflZ₁_st, _⟩ :=
    exists_gt4 (finMaxNat iv) (maxStrVarSO eb₁) (maxStrVarSO stB₁) 0
  refine v1_lrn_elim_open base step0 step1 bound iv ov1 nB sB flY₁ flZ₁ hnB hΓ1
    fun yL₁ ZT₁ hyL₁_f hyL₁_nB hyL₁_Γ _ hZT₁_f hZT₁_sp hZT₁_Γ _ => ?_
  let ops₁ : List SubOp := [Sum.inr (sB, ZT₁), Sum.inl (nB, NumTerm.var yL₁)]
  let fLt₁ := SOForm.s0 (.lt (.var yL₁) ((NumTerm.len (iv 0)).add .one))
  let fBl₁ := SOForm.s0 (isBinBitLenForm (iv 0) (.var yL₁) (yL₁ + 1))
  let fRow0₁ := applyOps ops₁ (.exStr (sB + 1) tW₁
    ((SOForm.s0 (lrnRowCopyForm (nB + 3) (sB + 1) sB tW₁ .zero)).and eb₁))
  let fStep₁ := applyOps ops₁ stB₁
  let fFin₁ := applyOps ops₁ (.exStr (sB + 2) tW₁
    ((SOForm.s0 (lrnRowCopyForm (nB + 3) (sB + 2) sB tW₁ (.var nB))).and (SOForm.s0 (binEqForm ov1 (sB + 2) (nB + 4)))))
  let Γ₁ := fLt₁ :: fBl₁ :: fRow0₁ :: fStep₁ :: fFin₁ :: Γ
  have hyL₁_eb : maxNumVarSO eb₁ < yL₁ := Nat.lt_trans hflY₁_eb hyL₁_f
  have hyL₁_st : maxNumVarSO stB₁ < yL₁ := Nat.lt_trans hflY₁_st hyL₁_f
  have hZT₁_eb : maxStrVarSO eb₁ < ZT₁ := Nat.lt_trans hflZ₁_eb hZT₁_f
  have hZT₁_st : maxStrVarSO stB₁ < ZT₁ := Nat.lt_trans hflZ₁_st hZT₁_f
  have hiv₂ : ∀ i, iv₂ i < sB ∨ sB + span ≤ iv₂ i := fun i => by
    cases i using Fin.cases with
    | zero => exact hzhx
    | succ j => exact hiv j.succ
  obtain ⟨flY₂, hflY₂_y1, hflY₂_eb, hflY₂_st, hflY₂_fs1⟩ :=
    exists_gt4 yL₁ (maxNumVarSO eb₂) (maxNumVarSO stB₂) (maxNumVarSO fStep₁)
  obtain ⟨flZ₂, hflZ₂_z1, hflZ₂_iv2, hflZ₂_eb, hflZ₂_st⟩ :=
    exists_gt4 ZT₁ (finMaxNat iv₂) (maxStrVarSO eb₂) (maxStrVarSO stB₂)
  refine v1_lrn_elim_open base step0 step1 bound iv₂ zrec nB sB flY₂ flZ₂ hnB
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hΓ_rec)))))
    fun yL₂ ZT₂ hyL₂_f hyL₂_nB hyL₂_Γ _ hZT₂_f hZT₂_sp hZT₂_Γ _ => ?_
  let ops₂ : List SubOp := [Sum.inr (sB, ZT₂), Sum.inl (nB, NumTerm.var yL₂)]
  let fLt₂ := SOForm.s0 (.lt (.var yL₂) ((NumTerm.len (iv₂ 0)).add .one))
  let fBl₂ := SOForm.s0 (isBinBitLenForm (iv₂ 0) (.var yL₂) (yL₂ + 1))
  let fRow0₂ := applyOps ops₂ (.exStr (sB + 1) tW₂
    ((SOForm.s0 (lrnRowCopyForm (nB + 3) (sB + 1) sB tW₂ .zero)).and eb₂))
  let fStep₂ := applyOps ops₂ stB₂
  let fFin₂ := applyOps ops₂ (.exStr (sB + 2) tW₂
    ((SOForm.s0 (lrnRowCopyForm (nB + 3) (sB + 2) sB tW₂ (.var nB))).and
      (SOForm.s0 (binEqForm zrec (sB + 2) (nB + 4)))))
  let Γ₂ := fLt₂ :: fBl₂ :: fRow0₂ :: fStep₂ :: fFin₂ :: Γ₁
  have hyL₁_lt_yL₂ : yL₁ < yL₂ := Nat.lt_trans hflY₂_y1 hyL₂_f
  have hyL₂_eb : maxNumVarSO eb₂ < yL₂ := Nat.lt_trans hflY₂_eb hyL₂_f
  have hyL₂_st : maxNumVarSO stB₂ < yL₂ := Nat.lt_trans hflY₂_st hyL₂_f
  have hZT₁_lt_ZT₂ : ZT₁ < ZT₂ := Nat.lt_trans hflZ₂_z1 hZT₂_f
  have hZT₂_eb : maxStrVarSO eb₂ < ZT₂ := Nat.lt_trans hflZ₂_eb hZT₂_f
  have hZT₂_st : maxStrVarSO stB₂ < ZT₂ := Nat.lt_trans hflZ₂_st hZT₂_f
  have hmem₁ : ∀ {φ : SOForm}, φ ∈ Γ₁ → φ ∈ Γ₂ := fun h =>
    List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ h))))
  have hmem₀ : ∀ {φ : SOForm}, φ ∈ Γ → φ ∈ Γ₂ := fun h =>
    hmem₁ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ h)))))
  have hlenEq : V1SOProof Γ₂ [.s0 (.eq (.add (.var yL₂) .one) (.var yL₁))] := by
    refine v1_s0_from_ctx (pre := [.neg (binZeroForm (iv 0) nB), isBinBitLenForm (iv 0) (.var yL₁) (yL₁ + 1),
        isBinBitLenForm (iv₂ 0) (.var yL₂) (yL₂ + 1),
        codeEqOutForm (fun _ : Fin 1 => iv 0) (.half (.cvar 0)) zhx nB]) ?_ fun ρ σ hall => ?_
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hg; · exact hmem₀ hΓ_nz
      rcases List.mem_cons.mp hg with rfl | hg; · exact hmem₁ (List.Mem.tail _ List.mem_cons_self)
      rcases List.mem_cons.mp hg with rfl | hg; · exact List.Mem.tail _ List.mem_cons_self
      rcases List.mem_cons.mp hg with rfl | hg; · exact hmem₀ hΓ_hx
      exact False.elim (List.not_mem_nil hg)
    · simp only [List.mem_cons, forall_eq_or_imp, List.not_mem_nil, false_implies] at hall
      obtain ⟨hnz, hbl1, hbl2, hhx, _⟩ := hall
      dsimp only [satSigmaB0] at hnz; rw [Bool.not_eq_true', sat_binZeroForm, decide_eq_false_iff_not] at hnz
      rw [sat_isBinBitLenForm_var (Nat.ne_of_lt (Nat.lt_succ_self yL₁)), decide_eq_true_eq] at hbl1
      rw [sat_isBinBitLenForm_var (Nat.ne_of_lt (Nat.lt_succ_self yL₂)), decide_eq_true_eq] at hbl2
      rw [sat_codeEqOutForm_pub _ _ ρ σ zhx nB hnB, decide_eq_true_eq] at hhx
      dsimp only [iv₂, Fin.cases_zero, S11Code.eval] at hbl2 hhx
      have hbl := bitLen_pos hnz
      rw [← hhx, ← hbl1, ← hbl2] at hbl
      dsimp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen]; exact decide_eq_true hbl.symm
  refine v1_cut1L (.s0 (.eq (.add (.var yL₂) .one) (.var yL₁))) hlenEq ?_
  let fEqLen := SOForm.s0 (.eq (.add (.var yL₂) .one) (.var yL₁))
  let fHx : SOForm := pv1FuncEval .half (fun _ : Fin 1 => iv 0) zhx nB sB
  let Γcore : List SOForm := [fEqLen, fRow0₁, fRow0₂, fStep₁, fStep₂, fHx]
  obtain ⟨x, hx_y1, hx_y2, hx_nb, hx_g⟩ :
      ∃ x, yL₁ < x ∧ yL₂ < x ∧ nB + 6 < x ∧ maxNumList Γcore < x :=
    ⟨max (max yL₁ yL₂) (max (nB + 6) (maxNumList Γcore)) + 1, by omega, by omega, by omega, by omega⟩
  let vj' := x + 1
  let ys := vj' + 1
  let rowsEq : SigmaB0Form :=
    .or (.lt (.var yL₂) (.var x))
      (.bAll vj' (.add tW₁ tW₂)
        (.iff (.and (.lt (.var vj') tW₁) (.mem (.add (.mul (.var x) tW₁) (.var vj')) ZT₁))
              (.and (.lt (.var vj') tW₂) (.mem (.add (.mul (.var x) tW₂) (.var vj')) ZT₂))))
  have hrowsEq_sem : ∀ (ρ : Nat → Nat) (σ : Nat → List Bool),
      satSigmaB0 ρ σ rowsEq = true ↔
        (ρ yL₂ < ρ x ∨ binWordToNat (extractRow (σ ZT₁) (tW₁.eval ρ σ) (ρ x)) =
          binWordToNat (extractRow (σ ZT₂) (tW₂.eval ρ σ) (ρ x))) := fun ρ σ => by
    dsimp only [rowsEq]
    simp only [satSigmaB0, Bool.or_eq_true, List.all_eq_true, List.mem_range, satSigmaB0_iff,
      beq_iff_eq, NumTerm.eval, NumTerm.evalLen, updateEnv_same, updateEnv_ne _ _ (show x ≠ vj' by omega)]
    apply or_congr decide_eq_true_iff
    have htb : ∀ (ZT W s j : Nat) (w : List Bool),
        (binWordToNat (extractRow w W s)).testBit j =
          (decide (j < W) && OracleCircuit.lookup w (s * W + j)) := fun _ W s j w => by
      rw [testBit_binWordToNat]; dsimp only [extractRow]; rw [lookup_tab]
    have hf1 (j) : NumTerm.evalLen (updateEnv ρ vj' j) (fun X => (σ X).length) tW₁ =
        NumTerm.evalLen ρ (fun X => (σ X).length) tW₁ := eval_update_fresh vj' j ρ σ tW₁ (by rw [htW₁_mv]; omega)
    have hf2 (j) : NumTerm.evalLen (updateEnv ρ vj' j) (fun X => (σ X).length) tW₂ =
        NumTerm.evalLen ρ (fun X => (σ X).length) tW₂ := eval_update_fresh vj' j ρ σ tW₂ (by rw [htW₂_mv]; omega)
    constructor
    · intro hall; apply Nat.eq_of_testBit_eq; intro j
      rw [htb 0 _ _ j _, htb 0 _ _ j _]
      rcases Nat.lt_or_ge j (tW₁.eval ρ σ + tW₂.eval ρ σ) with hlt | hge
      · have hj := Bool.eq_iff_iff.mp (hall j hlt); rw [hf1 j, hf2 j] at hj
        exact Bool.eq_iff_iff.mpr (by simpa only [Bool.and_eq_true, decide_eq_true_eq] using hj)
      · dsimp only [NumTerm.eval] at hge
        rw [decide_eq_false (by omega : ¬j < NumTerm.evalLen ρ (fun X => (σ X).length) tW₁),
          decide_eq_false (by omega : ¬j < NumTerm.evalLen ρ (fun X => (σ X).length) tW₂)]; rfl
    · intro heq j _; have h := congrArg (fun n => n.testBit j) heq
      rw [htb 0 _ _ j _, htb 0 _ _ j _] at h; rw [hf1 j, hf2 j]
      exact Bool.eq_iff_iff.mpr (by simpa only [Bool.and_eq_true, decide_eq_true_eq] using Bool.eq_iff_iff.mp h)
  have hiv_base : ∀ j : Fin k, iv j.succ < sB + 8 ∨ sB + 8 + pv1StrSpan base ≤ iv j.succ := fun j =>
    (hiv j.succ).elim (fun h => Or.inl (by omega))
      (fun h => Or.inr (by dsimp only [span, lrnF] at hsp_base; omega))
  have hbase : V1SOProof Γcore [substNumSO x .zero (.s0 rowsEq)] := by
    refine v1_focusL (v1_lrn_row0_elim base step0 step1 bound iv nB sB yL₁ ZT₁ hnB hyL₁_eb hZT₁_eb
      hZT₁_sp hiv fun Z0₁ hZ0₁_sp _ => ?_) (List.Mem.tail _ List.mem_cons_self)
    refine v1_focusL (v1_lrn_row0_elim base step0 step1 bound iv₂ nB sB yL₂ ZT₂ hnB hyL₂_eb hZT₂_eb
      hZT₂_sp hiv₂ fun Z0₂ hZ0₂_sp _ => ?_)
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))))
    refine v1_cut1L (.s0 (binEqForm Z0₁ Z0₂ vj'))
      (v1_pv1FuncEval_unique_args base (fun j => iv j.succ) (fun j => iv₂ j.succ) Z0₁ Z0₂ (nB + 6) (sB + 8)
        (nB + 6) (sB + 8) vj' (Nat.succ_pos _) (Nat.succ_pos _) hiv_base
        (Or.inr (by dsimp only [span, lrnF] at hsp_base; omega))
        hiv_base (Or.inr (by dsimp only [span, lrnF] at hsp_base; omega))
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ List.mem_cons_self)))))
        (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)) fun j =>
          v1_s0_from_ctx (pre := []) (fun _ m => False.elim (List.not_mem_nil m)) fun _ _ _ => by
            rw [sat_binEqForm, decide_eq_true_eq]; rfl) ?_
    exact v1_s0_from_ctx (pre := [binEqForm Z0₁ Z0₂ vj', .eq (.len Z0₁) tW₁,
        lrnRowCopyForm (nB + 3) Z0₁ ZT₁ tW₁ .zero, .eq (.len Z0₂) tW₂, lrnRowCopyForm (nB + 3) Z0₂ ZT₂ tW₂ .zero])
      (fun g hg => by
        rcases List.mem_cons.mp hg with rfl | hg; · exact List.mem_cons_self
        rcases List.mem_cons.mp hg with rfl | hg; · (iterate 4 apply List.Mem.tail); exact List.mem_cons_self
        rcases List.mem_cons.mp hg with rfl | hg; · (iterate 5 apply List.Mem.tail); exact List.mem_cons_self
        rcases List.mem_cons.mp hg with rfl | hg; · exact List.Mem.tail _ List.mem_cons_self
        rcases List.mem_cons.mp hg with rfl | hg; · (iterate 2 apply List.Mem.tail); exact List.mem_cons_self
        exact False.elim (List.not_mem_nil hg))
      fun ρ σ hall => by
        simp only [List.mem_cons, forall_eq_or_imp, List.not_mem_nil, false_implies] at hall
        obtain ⟨heq, hl1, hc1, hl2, hc2, _⟩ := hall
        rw [sat_binEqForm, decide_eq_true_eq] at heq
        dsimp only [satSigmaB0] at hl1 hl2; rw [decide_eq_true_eq] at hl1 hl2
        have hr1 := binWordToNat_eq_extractRow_of_rowCopy rfl hl1 (by rw [htW₁_mv]; exact Nat.succ_pos _) rfl hc1
        have hr2 := binWordToNat_eq_extractRow_of_rowCopy rfl hl2 (by rw [htW₂_mv]; exact Nat.succ_pos _) rfl hc2
        rw [satSigmaB0_substNum, hrowsEq_sem]; right
        rw [updateEnv_same, eval_update_fresh x _ ρ σ tW₁ (by rw [htW₁_mv]; omega),
          eval_update_fresh x _ ρ σ tW₂ (by rw [htW₂_mv]; omega)]; exact hr1.symm.trans (heq.trans hr2)
  have hstep : V1SOProof (substNumSO x (.var ys) (.s0 rowsEq) :: Γcore)
      [substNumSO x (.add (.var ys) .one) (.s0 rowsEq)] := by
    have hsp := v1_s0_valid [] [.lt (.var ys) (.var yL₂), .lt (.var yL₂) (.add (.var ys) .one)] fun ρ _ _ => by
      rcases Nat.lt_or_ge (ρ ys) (ρ yL₂) with h | h
      · exact ⟨_, List.mem_cons_self, by dsimp [satSigmaB0, NumTerm.eval, NumTerm.evalLen]; exact decide_eq_true h⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
          by dsimp [satSigmaB0, NumTerm.eval, NumTerm.evalLen]; exact decide_eq_true (by omega)⟩
    have hge_br : V1SOProof [.s0 (.lt (.var yL₂) (.add (.var ys) .one))]
        [substNumSO x (.add (.var ys) .one) (.s0 rowsEq)] :=
      v1_s0_1 (Γ := [.lt (.var yL₂) (.add (.var ys) .one)]) (d := rowsEq.substNum x (.add (.var ys) .one))
        fun ρ _ hall => by
        have h := hall _ List.mem_cons_self; dsimp only [satSigmaB0] at h; rw [decide_eq_true_eq] at h
        rw [satSigmaB0_substNum, hrowsEq_sem]; left; rw [updateEnv_same, updateEnv_ne _ _ (by omega)]; exact h
    refine .cut (.s0 (.lt (.var ys) (.var yL₂))) (.cut (.s0 (.lt (.var yL₂) (.add (.var ys) .one)))
      (.weaken (fun _ m => False.elim (List.not_mem_nil m)) (fun _ md => by
          rcases List.mem_cons.mp md with rfl | m1; · exact List.mem_cons_of_mem _ List.mem_cons_self
          rcases List.mem_cons.mp m1 with rfl | m2; · exact List.mem_cons_self
          exact False.elim (List.not_mem_nil m2)) hsp)
      (v1_wR1 (v1_wL1 hge_br List.mem_cons_self) (List.mem_cons_of_mem _ List.mem_cons_self))) ?_
    refine v1_cut1L (.s0 (.lt (.var ys) (.var yL₁))) (v1_s0_from_ctx (pre := [.lt (.var ys) (.var yL₂),
        .eq (.add (.var yL₂) .one) (.var yL₁)])
      (fun g hg => by
        rcases List.mem_cons.mp hg with rfl | hg; · exact List.mem_cons_self
        rcases List.mem_cons.mp hg with rfl | hg; · (iterate 2 (apply List.Mem.tail)); exact List.Mem.head _
        exact False.elim (List.not_mem_nil hg))
      fun ρ _ hall => by
        have a := hall _ List.mem_cons_self; have b := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
        dsimp only [satSigmaB0] at a b ⊢; rw [decide_eq_true_eq] at a b ⊢
        dsimp only [NumTerm.eval, NumTerm.evalLen] at a b ⊢; omega) ?_
    have hys_st1 : maxNumVarSO fStep₁ < ys :=
      Nat.lt_trans (Nat.lt_of_le_of_lt (maxNumVarSO_le_maxNumList (by
        dsimp only [Γcore]; (iterate 3 (apply List.Mem.tail)); exact List.Mem.head _)) hx_g) (by omega)
    have hys_st2 : maxNumVarSO fStep₂ < ys :=
      Nat.lt_trans (Nat.lt_of_le_of_lt (maxNumVarSO_le_maxNumList (by
        dsimp only [Γcore]; (iterate 4 (apply List.Mem.tail)); exact List.Mem.head _)) hx_g) (by omega)
    refine v1_focusL2 (v1_lrn_step_elim base step0 step1 bound iv nB sB yL₁ ys ZT₁ hnB hyL₁_st hys_st1
      hZT₁_st hZT₁_sp hiv fun b₁ yd₁ ZC₁ ZP₁ ZN₁ ZB₁ ZS₁ raw₁ hC1 hP1 hN1 hB1 hS1 hsem₁ => ?_)
      (by dsimp only [Γcore]; (iterate 6 (apply List.Mem.tail)); exact List.Mem.head _) List.mem_cons_self
    refine v1_focusL2 (v1_lrn_step_elim base step0 step1 bound iv₂ nB sB yL₂ ys ZT₂ hnB hyL₂_st hys_st2
      hZT₂_st hZT₂_sp hiv₂ fun b₂ yd₂ ZC₂ ZP₂ ZN₂ ZB₂ ZS₂ raw₂ hC2 hP2 hN2 hB2 hS2 hsem₂ => ?_)
      (by
        dsimp only [Γcore]
        apply List.mem_append_right; (iterate 9 (apply List.Mem.tail)); exact List.Mem.head _)
      (by apply List.mem_append_right; (iterate 3 (apply List.Mem.tail)); exact List.Mem.head _)
    have h12 : ∀ {tl : List SigmaB0Form} {ρ : Nat → Nat} {σ : Nat → List Bool},
        (∀ g ∈ raw₁ ++ raw₂ ++ tl, satSigmaB0 ρ σ g = true) →
        (ρ yd₁ + ρ ys + 1 = ρ yL₁ ∧ binWordToNat (σ ZC₁) = binWordToNat (σ (iv 0)) / 2 ^ ρ yd₁ ∧
         binWordToNat (σ ZP₁) = binWordToNat (extractRow (σ ZT₁) (tW₁.eval ρ σ) (ρ ys)) ∧
         binWordToNat (σ ZN₁) = binWordToNat (extractRow (σ ZT₁) (tW₁.eval ρ σ) (ρ ys + 1)) ∧
         (binWordToNat (σ (iv 0))).testBit (ρ yd₁) = b₁ ∧
         binWordToNat (σ ZN₁) = min (binWordToNat (σ ZS₁)) (binWordToNat (σ ZB₁))) ∧
        (ρ yd₂ + ρ ys + 1 = ρ yL₂ ∧ binWordToNat (σ ZC₂) = binWordToNat (σ zhx) / 2 ^ ρ yd₂ ∧
         binWordToNat (σ ZP₂) = binWordToNat (extractRow (σ ZT₂) (tW₂.eval ρ σ) (ρ ys)) ∧
         binWordToNat (σ ZN₂) = binWordToNat (extractRow (σ ZT₂) (tW₂.eval ρ σ) (ρ ys + 1)) ∧
         (binWordToNat (σ zhx)).testBit (ρ yd₂) = b₂ ∧
         binWordToNat (σ ZN₂) = min (binWordToNat (σ ZS₂)) (binWordToNat (σ ZB₂))) := fun hall =>
      ⟨hsem₁ _ _ fun g mg => hall g (List.mem_append_left _ (List.mem_append_left _ mg)),
       hsem₂ _ _ fun g mg => hall g (List.mem_append_left _ (List.mem_append_right _ mg))⟩
    let ctxStep : List SOForm :=
      raw₂.map SOForm.s0 ++
      pv1FuncEval bound (Fin.cases ZC₂ fun j => iv₂ j.succ) ZB₂ (nB + 6) (sB + 8) ::
      pv1FuncEval (if b₂ then step1 else step0) (Fin.cases ZC₂ (Fin.cases ZP₂ fun j => iv₂ j.succ)) ZS₂
        (nB + 6) (sB + 8) ::
      (raw₁.map SOForm.s0 ++
       pv1FuncEval bound (Fin.cases ZC₁ fun j => iv j.succ) ZB₁ (nB + 6) (sB + 8) ::
       pv1FuncEval (if b₁ then step1 else step0) (Fin.cases ZC₁ (Fin.cases ZP₁ fun j => iv j.succ)) ZS₁
         (nB + 6) (sB + 8) ::
       .s0 (.lt (.var ys) (.var yL₁)) :: .s0 (.lt (.var ys) (.var yL₂)) ::
       substNumSO x (.var ys) (.s0 rowsEq) :: Γcore)
    have hmem_raw1 : ∀ g ∈ raw₁, SOForm.s0 g ∈ ctxStep := fun g mg =>
      List.mem_append_right _ (List.Mem.tail _ (List.Mem.tail _
        (List.mem_append_left _ (List.mem_map_of_mem mg))))
    have hmem_raw2 : ∀ g ∈ raw₂, SOForm.s0 g ∈ ctxStep := fun g mg =>
      List.mem_append_left _ (List.mem_map_of_mem mg)
    have hmem_eqLen : fEqLen ∈ ctxStep :=
      List.mem_append_right _ (List.Mem.tail _ (List.Mem.tail _
        (List.mem_append_right _ (by dsimp only [Γcore]; (iterate 5 (apply List.Mem.tail)); exact List.Mem.head _))))
    have hmem_hx : fHx ∈ ctxStep :=
      List.mem_append_right _ (List.Mem.tail _ (List.Mem.tail _
        (List.mem_append_right _ (by dsimp only [Γcore]; (iterate 10 (apply List.Mem.tail)); exact List.Mem.head _))))
    rcases Decidable.em (b₁ = b₂) with rfl | hne_b
    · have hC_eq : V1SOProof _ [.s0 (binEqForm ZC₁ ZC₂ 0)] :=
        v1_s0_from_ctx (pre := raw₁ ++ raw₂ ++ [.eq (.add (.var yL₂) .one) (.var yL₁),
            codeEqOutForm (fun _ => iv 0) (.half (.cvar 0)) zhx nB])
          (fun g mg => by
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mg
            rcases mg with (m1 | m2) | rfl | rfl
            · exact hmem_raw1 g m1
            · exact hmem_raw2 g m2
            · exact hmem_eqLen
            · exact hmem_hx)
          fun ρ σ hall => by
            obtain ⟨⟨hd1, hzc1, _⟩, ⟨hd2, hzc2, _⟩⟩ := h12 hall
            have hy := hall (.eq (.add (.var yL₂) .one) (.var yL₁)) (List.mem_append_right _ List.mem_cons_self)
            have hhx := hall (codeEqOutForm (fun _ => iv 0) (.half (.cvar 0)) zhx nB)
              (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
            dsimp only [satSigmaB0] at hy; rw [decide_eq_true_eq] at hy
            dsimp only [NumTerm.eval, NumTerm.evalLen] at hy
            rw [sat_codeEqOutForm_pub _ _ ρ σ zhx nB hnB, decide_eq_true_eq] at hhx
            dsimp only [S11Code.eval] at hhx
            rw [sat_binEqForm, decide_eq_true_eq, hzc1, hzc2, hhx, Nat.div_div_eq_div_mul,
              Nat.mul_comm 2, ← Nat.pow_succ, show (ρ yd₂).succ = ρ yd₁ by omega]
      refine v1_cut1L (.s0 (binEqForm ZC₁ ZC₂ 0)) hC_eq ?_
      refine v1_cut1L (.s0 (binEqForm ZP₁ ZP₂ 0))
        (v1_s0_from_ctx (pre := raw₁ ++ raw₂ ++ [rowsEq.substNum x (.var ys), .lt (.var ys) (.var yL₂)])
          (fun g mg => by
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mg
            rcases mg with (m1 | m2) | rfl | rfl
            · exact List.Mem.tail _ (hmem_raw1 g m1)
            · exact List.Mem.tail _ (hmem_raw2 g m2)
            · exact List.Mem.tail _ (List.mem_append_right _ (List.Mem.tail _ (List.Mem.tail _
                (List.mem_append_right _ (by (iterate 4 (apply List.Mem.tail)); exact List.Mem.head _)))))
            · exact List.Mem.tail _ (List.mem_append_right _ (List.Mem.tail _ (List.Mem.tail _
                (List.mem_append_right _ (by (iterate 3 (apply List.Mem.tail)); exact List.Mem.head _))))))
          fun ρ σ hall => by
            obtain ⟨⟨_, _, hzp1, _⟩, ⟨_, _, hzp2, _⟩⟩ := h12 hall
            have hr := hall (rowsEq.substNum x (.var ys)) (List.mem_append_right _ List.mem_cons_self)
            have hlt := hall (.lt (.var ys) (.var yL₂))
              (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
            dsimp only [satSigmaB0] at hlt; rw [decide_eq_true_eq] at hlt
            dsimp only [NumTerm.eval, NumTerm.evalLen] at hlt
            rw [satSigmaB0_substNum, hrowsEq_sem, updateEnv_same, updateEnv_ne _ _ (by omega : yL₂ ≠ x),
              eval_update_fresh x _ ρ σ tW₁ (by rw [htW₁_mv]; omega),
              eval_update_fresh x _ ρ σ tW₂ (by rw [htW₂_mv]; omega)] at hr
            dsimp only [NumTerm.eval, NumTerm.evalLen] at hr
            rw [sat_binEqForm, decide_eq_true_eq, hzp1, hzp2]; exact hr.elim (fun h => absurd hlt (by omega)) id) ?_
      have hsp_b₁ : 8 + pv1StrSpan (if b₁ then step1 else step0) ≤ pv1StrSpan (.lrn base step0 step1 bound) := by
        cases b₁
        · exact Nat.add_le_add_left (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
            (Nat.le_max_right _ _)) 8
        · exact Nat.add_le_add_left (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
            (Nat.le_max_right _ _)) 8
      refine v1_cut1L (.s0 (binEqForm ZB₁ ZB₂ 0))
        (v1_pv1FuncEval_unique_args bound (Fin.cases ZC₁ fun j => iv j.succ)
          (Fin.cases ZC₂ fun j => iv₂ j.succ) ZB₁ ZB₂ (nB + 6) (sB + 8) (nB + 6) (sB + 8) 0
          (Nat.succ_pos _) (Nat.succ_pos _)
          (fun i => by
            dsimp only [span, lrnF, iv₂] at hsp_bnd ⊢
            cases i using Fin.cases with
            | zero => simp only [Fin.cases_zero]; exact Or.inr (by omega)
            | succ j =>
                simp only [Fin.cases_succ]
                exact ((hiv j.succ).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))))
          (Or.inr (by dsimp only [span, lrnF] at hsp_bnd; omega))
          (fun i => by
            dsimp only [span, lrnF, iv₂] at hsp_bnd ⊢
            cases i using Fin.cases with
            | zero => simp only [Fin.cases_zero]; exact Or.inr (by omega)
            | succ j =>
                simp only [Fin.cases_succ]
                exact ((hiv j.succ).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))))
          (Or.inr (by dsimp only [span, lrnF] at hsp_bnd; omega))
          (by (iterate 2 (apply List.Mem.tail)); apply List.mem_append_right; (iterate 2 (apply List.Mem.tail));
              apply List.mem_append_right; exact List.Mem.head _)
          (by (iterate 2 (apply List.Mem.tail)); apply List.mem_append_right; exact List.Mem.head _)
          fun i => by
            cases i using Fin.cases with
            | zero => exact .ax (List.Mem.tail _ List.mem_cons_self) List.mem_cons_self
            | succ j => exact (v1_s0_from_ctx (pre := []) (fun _ m => False.elim (List.not_mem_nil m))
                (fun _ _ _ => by rw [sat_binEqForm, decide_eq_true_eq]; rfl))) ?_
      refine v1_cut1L (.s0 (binEqForm ZS₁ ZS₂ 0))
        (V1SOProof.weaken (fun _ m => List.mem_cons_of_mem _ m) (fun _ m => m)
          (v1_pv1FuncEval_unique_args (if b₁ then step1 else step0)
            (Fin.cases ZC₁ (Fin.cases ZP₁ fun j => iv j.succ))
            (Fin.cases ZC₂ (Fin.cases ZP₂ fun j => iv₂ j.succ)) ZS₁ ZS₂ (nB + 6) (sB + 8) (nB + 6) (sB + 8) 0
            (Nat.succ_pos _) (Nat.succ_pos _)
            (fun i => by
              cases i using Fin.cases with
              | zero => simp only [Fin.cases_zero]; exact Or.inr (by omega)
              | succ i' => cases i' using Fin.cases with
                | zero => simp only [Fin.cases_succ, Fin.cases_zero]; exact Or.inr (by omega)
                | succ j =>
                    simp only [Fin.cases_succ]
                    exact ((hiv j.succ).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))))
            (Or.inr (by omega))
            (fun i => by
              dsimp only [iv₂]
              cases i using Fin.cases with
              | zero => simp only [Fin.cases_zero]; exact Or.inr (by omega)
              | succ i' => cases i' using Fin.cases with
                | zero => simp only [Fin.cases_succ, Fin.cases_zero]; exact Or.inr (by omega)
                | succ j =>
                    simp only [Fin.cases_succ]
                    exact ((hiv j.succ).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))))
            (Or.inr (by omega))
            (by (iterate 2 (apply List.Mem.tail)); apply List.mem_append_right; (iterate 2 (apply List.Mem.tail));
                apply List.mem_append_right; exact List.Mem.tail _ (List.Mem.head _))
            (by (iterate 2 (apply List.Mem.tail)); apply List.mem_append_right;
                exact List.Mem.tail _ (List.Mem.head _))
            fun i => by
              cases i using Fin.cases with
              | zero => exact .ax (List.Mem.tail _ List.mem_cons_self) List.mem_cons_self
              | succ i' => cases i' using Fin.cases with
                | zero => exact .ax List.mem_cons_self List.mem_cons_self
                | succ j => exact (v1_s0_from_ctx (pre := []) (fun _ m => False.elim (List.not_mem_nil m))
                    (fun _ _ _ => by rw [sat_binEqForm, decide_eq_true_eq]; rfl)))) ?_
      exact v1_s0_from_ctx (pre := raw₁ ++ raw₂ ++ [binEqForm ZB₁ ZB₂ 0, binEqForm ZS₁ ZS₂ 0])
        (fun g mg => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mg
          rcases mg with (m1 | m2) | rfl | rfl
          · (iterate 4 (apply List.Mem.tail)); exact hmem_raw1 g m1
          · (iterate 4 (apply List.Mem.tail)); exact hmem_raw2 g m2
          · exact List.Mem.tail _ List.mem_cons_self
          · exact List.mem_cons_self)
        fun ρ σ hall => by
          obtain ⟨⟨_, _, _, hzn1, _, hm1⟩, ⟨_, _, _, hzn2, _, hm2⟩⟩ := h12 hall
          have hzb := hall (binEqForm ZB₁ ZB₂ 0) (List.mem_append_right _ List.mem_cons_self)
          have hzs := hall (binEqForm ZS₁ ZS₂ 0) (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
          rw [sat_binEqForm, decide_eq_true_eq] at hzb hzs
          rw [satSigmaB0_substNum, hrowsEq_sem]; right
          rw [updateEnv_same, eval_update_fresh x _ ρ σ tW₁ (by rw [htW₁_mv]; omega),
            eval_update_fresh x _ ρ σ tW₂ (by rw [htW₂_mv]; omega)]
          dsimp only [tW₁, tW₂, lrnF, NumTerm.eval, NumTerm.evalLen] at hzn1 hzn2 ⊢
          rw [← hzn1, ← hzn2, hm1, hm2, hzs, hzb]
    · exact v1_s0_contra_from_ctx (pre := raw₁ ++ raw₂ ++ [.eq (.add (.var yL₂) .one) (.var yL₁),
          codeEqOutForm (fun _ => iv 0) (.half (.cvar 0)) zhx nB])
        (fun g mg => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mg
          rcases mg with (m1 | m2) | rfl | rfl
          · exact hmem_raw1 g m1
          · exact hmem_raw2 g m2
          · exact hmem_eqLen
          · exact hmem_hx)
        fun ρ σ hall => by
          obtain ⟨⟨hd1, _, _, _, hbt1, _⟩, ⟨hd2, _, _, _, hbt2, _⟩⟩ := h12 hall
          have hy := hall (.eq (.add (.var yL₂) .one) (.var yL₁)) (List.mem_append_right _ List.mem_cons_self)
          have hhx := hall (codeEqOutForm (fun _ => iv 0) (.half (.cvar 0)) zhx nB)
            (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
          dsimp only [satSigmaB0] at hy; rw [decide_eq_true_eq] at hy
          dsimp only [NumTerm.eval, NumTerm.evalLen] at hy
          rw [sat_codeEqOutForm_pub _ _ ρ σ zhx nB hnB, decide_eq_true_eq] at hhx
          dsimp only [S11Code.eval] at hhx
          rw [hhx, show binWordToNat (σ (iv 0)) / 2 = binWordToNat (σ (iv 0)) / 2 ^ 1 by rfl,
            testBit_div_two_pow, show 1 + ρ yd₂ = ρ yd₁ by omega, hbt1] at hbt2
          exact hne_b hbt2
  have hmax_r : maxNumVarSO (.s0 rowsEq) < ys := by
    dsimp only [rowsEq, SigmaB0Form.iff, SigmaB0Form.imp, maxNumVarSO, SigmaB0Form.maxVar, NumTerm.maxVar]
    rw [htW₁_mv, htW₂_mv]; omega
  have hΓcore_lt : ∀ γ ∈ Γcore, maxNumVarSO γ < ys := fun _ m =>
    Nat.lt_trans (Nat.lt_of_le_of_lt (maxNumVarSO_le_maxNumList m) hx_g) (by omega)
  have hind := V1SOProof.indSigma11b (Γ := Γcore) (Δ := []) x ys (.var yL₂) (.s0 rowsEq) rfl rfl
    ⟨hmax_r, hΓcore_lt, fun _ m => False.elim (List.not_mem_nil m)⟩ hbase hstep
  refine v1_cut1L (substNumSO x (.var yL₂) (.s0 rowsEq))
    (.weaken (fun g mg => by
        dsimp only [Γcore] at mg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mg
        rcases mg with rfl | rfl | rfl | rfl | rfl | rfl
        · exact List.Mem.head _
        · exact List.Mem.tail _ (hmem₁ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
        · (iterate 3 (apply List.Mem.tail)); exact List.Mem.head _
        · exact List.Mem.tail _ (hmem₁ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
        · (iterate 4 (apply List.Mem.tail)); exact List.Mem.head _
        · exact List.Mem.tail _ (hmem₀ hΓ_hx))
      (fun _ m => m) hind) ?_
  have hyL₂_fs1 : maxNumVarSO fStep₁ < yL₂ := Nat.lt_trans hflY₂_fs1 hyL₂_f
  refine v1_focusL (v1_lrn_rowFin_elim base step0 step1 bound iv₂ zrec nB sB yL₂ ZT₂ hnB
    (by omega) hZT₂_sp hiv₂ hzrec fun ZR₂ => ?_)
    (by (iterate 6 (apply List.Mem.tail)); exact List.Mem.head _)
  refine v1_cut1L (.s0 (.lt (.var yL₂) (.var yL₁)))
    (v1_s0_from_ctx (pre := [.eq (.add (.var yL₂) .one) (.var yL₁)])
      (fun g hg => by
        rcases List.mem_cons.mp hg with rfl | hg
        · (iterate 4 (apply List.Mem.tail)); exact List.Mem.head _
        · exact False.elim (List.not_mem_nil hg))
      fun ρ _ hall => by
        have h := hall _ List.mem_cons_self
        dsimp only [satSigmaB0] at h ⊢; rw [decide_eq_true_eq] at h ⊢
        dsimp only [NumTerm.eval, NumTerm.evalLen] at h ⊢; omega) ?_
  refine v1_focusL2 (v1_lrn_step_elim base step0 step1 bound iv nB sB yL₁ yL₂ ZT₁ hnB hyL₁_st hyL₂_fs1
    hZT₁_st hZT₁_sp hiv fun b₁ yd₁ ZC₁ ZP₁ ZN₁ ZB₁ ZS₁ raw₁ hC1 hP1 hN1 hB1 hS1 hsem₁ => ?_)
    (by (iterate 14 (apply List.Mem.tail)); exact List.Mem.head _)
    List.mem_cons_self
  let hmem_raw1 : ∀ {tl : List SOForm} (g : SigmaB0Form), g ∈ raw₁ → SOForm.s0 g ∈ raw₁.map SOForm.s0 ++ tl :=
    fun _ mg => List.mem_append_left _ (List.mem_map_of_mem mg)
  rcases Decidable.em (b₁ = isOdd) with rfl | hne_b
  · refine v1_focusL (v1_lrn_rowFin_elim base step0 step1 bound iv ov1 nB sB yL₁ ZT₁ hnB
      (by omega) hZT₁_sp hiv hov1 fun ZR₁ => ?_)
      (by apply List.mem_append_right; (iterate 17 (apply List.Mem.tail)); exact List.Mem.head _)
    refine v1_cut1L (.s0 (binEqForm ZC₁ (iv 0) 0))
      (v1_s0_from_ctx (pre := raw₁ ++ [.eq (.add (.var yL₂) .one) (.var yL₁)])
        (fun g mg => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mg
          rcases mg with m1 | rfl
          · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (hmem_raw1 g m1)))
          · (iterate 3 (apply List.Mem.tail)); apply List.mem_append_right;
            (iterate 7 (apply List.Mem.tail)); exact List.Mem.head _)
        fun ρ σ hall => by
          have h1 := hsem₁ ρ σ fun g mg => hall g (List.mem_append_left _ mg)
          have hy := hall (.eq (.add (.var yL₂) .one) (.var yL₁)) (List.mem_append_right _ List.mem_cons_self)
          dsimp only [satSigmaB0] at hy; rw [decide_eq_true_eq] at hy
          dsimp only [NumTerm.eval, NumTerm.evalLen] at hy
          have hyd0 : ρ yd₁ = 0 := by omega
          rw [sat_binEqForm, decide_eq_true_eq, h1.2.1, hyd0, Nat.pow_zero, Nat.div_one]) ?_
    refine v1_cut1L (.s0 (binEqForm ZP₁ zrec 0))
      (V1SOProof.weaken (fun _ m => List.mem_cons_of_mem _ m) (fun _ m => m)
        (v1_s0_from_ctx (pre := raw₁ ++ [rowsEq.substNum x (.var yL₂), .eq (.len ZR₂) tW₂,
            lrnRowCopyForm (nB + 3) ZR₂ ZT₂ tW₂ (.var yL₂), binEqForm zrec ZR₂ (nB + 4)])
          (fun g mg => by
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mg
            rcases mg with m1 | rfl | rfl | rfl | rfl
            · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (hmem_raw1 g m1)))
            · (iterate 3 (apply List.Mem.tail)); apply List.mem_append_right;
              (iterate 6 (apply List.Mem.tail)); exact List.Mem.head _
            · (iterate 3 (apply List.Mem.tail)); apply List.mem_append_right;
              (iterate 3 (apply List.Mem.tail)); exact List.Mem.head _
            · (iterate 3 (apply List.Mem.tail)); apply List.mem_append_right;
              (iterate 4 (apply List.Mem.tail)); exact List.Mem.head _
            · (iterate 3 (apply List.Mem.tail)); apply List.mem_append_right;
              (iterate 5 (apply List.Mem.tail)); exact List.Mem.head _)
          fun ρ σ hall => by
            have h1 := hsem₁ ρ σ fun g mg => hall g (List.mem_append_left _ mg)
            have hr := hall (rowsEq.substNum x (.var yL₂)) (List.mem_append_right _ List.mem_cons_self)
            have hl2 := hall (.eq (.len ZR₂) tW₂)
              (List.mem_append_right _ (List.Mem.tail _ List.mem_cons_self))
            have hc2 := hall (lrnRowCopyForm (nB + 3) ZR₂ ZT₂ tW₂ (.var yL₂))
              (List.mem_append_right _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
            have hb2 := hall (binEqForm zrec ZR₂ (nB + 4))
              (List.mem_append_right _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))
            dsimp only [satSigmaB0] at hl2; rw [decide_eq_true_eq] at hl2
            dsimp only [NumTerm.eval, NumTerm.evalLen] at hl2
            rw [sat_binEqForm, decide_eq_true_eq] at hb2 ⊢
            rw [satSigmaB0_substNum, hrowsEq_sem, updateEnv_same, updateEnv_ne _ _ (by omega : yL₂ ≠ x),
              eval_update_fresh x _ ρ σ tW₁ (by rw [htW₁_mv]; omega),
              eval_update_fresh x _ ρ σ tW₂ (by rw [htW₂_mv]; omega)] at hr
            have hr' := hr.elim (fun h => absurd h (Nat.lt_irrefl _)) id
            have he2 := binWordToNat_eq_extractRow_of_rowCopy rfl hl2 (by rw [htW₂_mv]; omega)
              (by simp [hasNumVarTerm]; omega) hc2
            dsimp only [tW₁, tW₂, lrnF] at hr' he2
            rw [show (NumTerm.var yL₂).eval ρ σ = ρ yL₂ from rfl] at hr' he2
            have hzp := h1.2.2.1
            rw [hzp, hr', ← he2, ← hb2])) ?_
    refine v1_cut1L (.s0 (binEqForm ZB₁ zbnd 0))
      (v1_pv1FuncEval_unique_args bound (Fin.cases ZC₁ fun j => iv j.succ) iv ZB₁ zbnd
        (nB + 6) (sB + 8) nB (sB + 8) 0 (Nat.succ_pos _) hnB
        (fun i => by
          dsimp only [span, lrnF] at hsp_bnd
          cases i using Fin.cases with
          | zero => simp only [Fin.cases_zero]; exact Or.inr (by omega)
          | succ j =>
              simp only [Fin.cases_succ]
              exact ((hiv j.succ).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))))
        (Or.inr (by dsimp only [span, lrnF] at hsp_bnd; omega))
        (fun i => (hiv i).elim (fun h => Or.inl (by omega))
          (fun h => Or.inr (by dsimp only [span, lrnF] at hsp_bnd; omega)))
        hzbnd
        (by (iterate 5 (apply List.Mem.tail)); apply List.mem_append_right; exact List.Mem.head _)
        (by (iterate 5 (apply List.Mem.tail)); apply List.mem_append_right;
            (iterate 18 (apply List.Mem.tail)); exact hΓ_bnd)
        fun i => by
          cases i using Fin.cases with
          | zero => exact .ax (List.Mem.tail _ List.mem_cons_self) List.mem_cons_self
          | succ j => exact (v1_s0_from_ctx (pre := []) (fun _ m => False.elim (List.not_mem_nil m))
              (fun _ _ _ => by rw [sat_binEqForm, decide_eq_true_eq]; rfl))) ?_
    refine v1_cut1L (.s0 (binEqForm ZS₁ zst 0))
      (V1SOProof.weaken (fun _ m => List.mem_cons_of_mem _ m) (fun _ m => m)
        (v1_pv1FuncEval_unique_args (if b₁ then step1 else step0)
          (Fin.cases ZC₁ (Fin.cases ZP₁ fun j => iv j.succ))
          (Fin.cases (iv 0) (Fin.cases zrec fun j => iv j.succ)) ZS₁ zst (nB + 6) (sB + 8) nB (sB + 8) 0
          (Nat.succ_pos _) hnB
          (fun i => by
            dsimp only [span, lrnF] at hsp_st
            cases i using Fin.cases with
            | zero => simp only [Fin.cases_zero]; exact Or.inr (by omega)
            | succ i' => cases i' using Fin.cases with
              | zero => simp only [Fin.cases_succ, Fin.cases_zero]; exact Or.inr (by omega)
              | succ j =>
                  simp only [Fin.cases_succ]
                  exact ((hiv j.succ).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))))
          (Or.inr (by dsimp only [span, lrnF] at hsp_st; omega))
          (fun i => by
            dsimp only [span, lrnF] at hsp_st
            cases i using Fin.cases with
            | zero =>
                simp only [Fin.cases_zero]
                exact ((hiv 0).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
            | succ i' => cases i' using Fin.cases with
              | zero =>
                  simp only [Fin.cases_succ, Fin.cases_zero]
                  exact (hzrec.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
              | succ j =>
                  simp only [Fin.cases_succ]
                  exact ((hiv j.succ).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))))
          hzst
          (by (iterate 5 (apply List.Mem.tail)); apply List.mem_append_right; exact List.Mem.tail _ (List.Mem.head _))
          (by (iterate 5 (apply List.Mem.tail)); apply List.mem_append_right;
              (iterate 18 (apply List.Mem.tail)); exact hΓ_st)
          fun i => by
            cases i using Fin.cases with
            | zero => exact .ax (List.Mem.tail _ List.mem_cons_self) List.mem_cons_self
            | succ i' => cases i' using Fin.cases with
              | zero => exact .ax List.mem_cons_self List.mem_cons_self
              | succ j => exact (v1_s0_from_ctx (pre := []) (fun _ m => False.elim (List.not_mem_nil m))
                  (fun _ _ _ => by rw [sat_binEqForm, decide_eq_true_eq]; rfl)))) ?_
    exact v1_s0_from_ctx (pre := raw₁ ++ [.eq (.add (.var yL₂) .one) (.var yL₁), .eq (.len ZR₁) tW₁,
        lrnRowCopyForm (nB + 3) ZR₁ ZT₁ tW₁ (.var yL₁), binEqForm ov1 ZR₁ (nB + 4),
        binEqForm ZB₁ zbnd 0, binEqForm ZS₁ zst 0])
      (fun g mg => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mg
        rcases mg with m1 | rfl | rfl | rfl | rfl | rfl | rfl
        · (iterate 7 (apply List.Mem.tail)); exact hmem_raw1 g m1
        · (iterate 7 (apply List.Mem.tail)); apply List.mem_append_right;
          (iterate 7 (apply List.Mem.tail)); exact List.Mem.head _
        · (iterate 4 (apply List.Mem.tail)); exact List.Mem.head _
        · (iterate 5 (apply List.Mem.tail)); exact List.Mem.head _
        · (iterate 6 (apply List.Mem.tail)); exact List.Mem.head _
        · exact List.Mem.tail _ (List.Mem.head _)
        · exact List.Mem.head _)
      fun ρ σ hall => by
        have h1 := hsem₁ ρ σ fun g mg => hall g (List.mem_append_left _ mg)
        have hy := hall (.eq (.add (.var yL₂) .one) (.var yL₁)) (List.mem_append_right _ List.mem_cons_self)
        have hl1 := hall (.eq (.len ZR₁) tW₁) (List.mem_append_right _ (List.Mem.tail _ List.mem_cons_self))
        have hc1 := hall (lrnRowCopyForm (nB + 3) ZR₁ ZT₁ tW₁ (.var yL₁))
          (List.mem_append_right _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
        have ho1 := hall (binEqForm ov1 ZR₁ (nB + 4))
          (List.mem_append_right _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))
        have hzb := hall (binEqForm ZB₁ zbnd 0)
          (List.mem_append_right _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ List.mem_cons_self)))))
        have hzs := hall (binEqForm ZS₁ zst 0)
          (List.mem_append_right _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))))
        dsimp only [satSigmaB0] at hy hl1; rw [decide_eq_true_eq] at hy hl1
        dsimp only [NumTerm.eval, NumTerm.evalLen] at hy hl1
        rw [sat_binEqForm, decide_eq_true_eq] at ho1 hzb hzs
        have he1 := binWordToNat_eq_extractRow_of_rowCopy rfl hl1 (by rw [htW₁_mv]; omega)
          (by simp [hasNumVarTerm]; omega) hc1
        have hzn := h1.2.2.2.1
        dsimp only [tW₁, lrnF, NumTerm.eval, NumTerm.evalLen] at he1 hzn
        rw [show ρ yL₁ = ρ yL₁ from rfl] at he1
        rw [sat_binMinForm', decide_eq_true_eq, ho1, he1, ← hy, ← hzn, h1.2.2.2.2.2, hzs, hzb]
  · exact v1_s0_contra_from_ctx (pre := raw₁ ++ [.eq (.add (.var yL₂) .one) (.var yL₁),
        if isOdd then .mem .zero (iv 0) else .neg (.mem .zero (iv 0))])
      (fun g mg => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mg
        rcases mg with m1 | rfl | rfl
        · exact hmem_raw1 g m1
        · apply List.mem_append_right; (iterate 7 (apply List.Mem.tail)); exact List.Mem.head _
        · apply List.mem_append_right; (iterate 18 (apply List.Mem.tail)); exact hΓ_par)
      fun ρ σ hall => by
        have h1 := hsem₁ ρ σ fun g mg => hall g (List.mem_append_left _ mg)
        have hy := hall (.eq (.add (.var yL₂) .one) (.var yL₁)) (List.mem_append_right _ List.mem_cons_self)
        have hpar := hall (if isOdd then .mem .zero (iv 0) else .neg (.mem .zero (iv 0)))
          (List.mem_append_right _ (List.Mem.tail _ List.mem_cons_self))
        dsimp only [satSigmaB0] at hy; rw [decide_eq_true_eq] at hy
        dsimp only [NumTerm.eval, NumTerm.evalLen] at hy
        have hyd0 : ρ yd₁ = 0 := by omega
        have hbt := h1.2.2.2.2.1; rw [hyd0] at hbt
        cases isOdd <;> simp only [Bool.false_eq_true, ↓reduceIte, satSigmaB0, NumTerm.eval, NumTerm.evalLen,
          Bool.not_eq_true', testBit_binWordToNat] at hpar hbt <;> rw [hpar] at hbt <;> exact hne_b hbt.symm

/-- Split disjointness metadata of `rsuvAtomAux` into component term spans and fresh scratch indices. -/
theorem atom_hsMap_of_span {ctx : Nat} {t₁ t₂ : PV1Term false ctx}
    {sMap : Fin ctx → Nat} {sB : Nat}
    (hs : ∀ i, sMap i < sB ∨ sB + (2 + max (pv1StrSpan t₁.toFunc) (pv1StrSpan t₂.toFunc)) ≤ sMap i) :
    (∀ i, sMap i < sB + 2 ∨ sB + 2 + pv1StrSpan t₁.toFunc ≤ sMap i) ∧
    (∀ i, sMap i < sB + 2 ∨ sB + 2 + pv1StrSpan t₂.toFunc ≤ sMap i) ∧
    (∀ i, sB ≠ sMap i) ∧ (∀ i, sB + 1 ≠ sMap i) :=
  ⟨fun i => (hs i).elim (fun h => Or.inl (by omega))
      (fun h => Or.inr (by have := Nat.le_max_left (pv1StrSpan t₁.toFunc) (pv1StrSpan t₂.toFunc); omega)),
   fun i => (hs i).elim (fun h => Or.inl (by omega))
      (fun h => Or.inr (by have := Nat.le_max_right (pv1StrSpan t₁.toFunc) (pv1StrSpan t₂.toFunc); omega)),
   fun i => by rcases hs i with h | h <;> omega,
   fun i => by rcases hs i with h | h <;> omega⟩

/-- Implication right-introduction for `rsuvBussAux` via `v1_rsuvBussAux_lem`. -/
theorem v1_rsuv_impl_intro {ctx : Nat} (φ ψ : BussForm ctx)
    (sMap : Fin ctx → Nat) (nB sB : Nat) {Γ Δ : List SOForm}
    (hp : 0 < nB) (hs : ∀ i, sMap i < sB ∨ sB + rsuvStrSpan (.impl φ ψ) ≤ sMap i)
    (h : V1SOProof (rsuvBussAux true sMap nB sB φ :: Γ) (rsuvBussAux true sMap nB sB ψ :: Δ)) :
    V1SOProof Γ (rsuvBussAux true sMap nB sB (.impl φ ψ) :: Δ) := by
  dsimp only [rsuvBussAux, ↓reduceIte]
  have hm := Nat.le_max_left (rsuvStrSpan φ) (rsuvStrSpan ψ)
  have hsφ : ∀ i, sMap i < sB ∨ sB + rsuvStrSpan φ ≤ sMap i := fun i =>
    (hs i).elim Or.inl fun hi => Or.inr (by dsimp only [rsuvStrSpan] at hi; omega)
  refine .orR (.cut (rsuvBussAux true sMap nB sB φ) ?_ ?_)
  · exact V1SOProof.weaken (fun _ m => m)
      (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self) fun m1 =>
        (List.mem_cons.mp m1).elim (· ▸ List.Mem.tail _ List.mem_cons_self) fun m0 =>
          False.elim (List.not_mem_nil m0))
      (v1_rsuvBussAux_lem φ sMap nB sB Γ hp hsφ)
  · exact V1SOProof.weaken (fun _ m => m)
      (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.Mem.tail _ List.mem_cons_self)
        fun m => List.Mem.tail _ (List.Mem.tail _ m)) h

/-- Unpack an evaluated `PV1Term.app` hypothesis in `V1SOProof` with distinct fresh intermediate slots. -/
theorem v1_pv1Eval_app_elim {m ctx : Nat} (g : PV1Func false m)
    (args : Fin m → PV1Term false ctx) (sMap : Fin ctx → Nat) (W nB sN floor : Nat)
    {Γ Δ : List SOForm}
    (hs : ∀ i, sMap i < sN ∨ sN + pv1StrSpan (PV1Term.app g args).toFunc ≤ sMap i)
    (hW : W < sN ∨ sN + pv1StrSpan (PV1Term.app g args).toFunc ≤ W)
    (hΓ : pv1FuncEval (PV1Term.app g args).toFunc sMap W nB sN ∈ Γ)
    (huse : ∀ (mid : Fin m → Nat),
      (∀ j, max floor (sN + m + max (pv1StrSpan g) (finMaxNat fun r => pv1StrSpan (args r).toFunc)) < mid j) →
      (∀ i j, i ≠ j → mid i ≠ mid j) →
      V1SOProof (pv1FuncEval g mid W nB (sN + m) ::
        ((List.finRange m).map fun j => pv1FuncEval (args j).toFunc sMap (mid j) nB (sN + m)) ++ Γ) Δ) :
    V1SOProof Γ Δ :=
  have hsp : m ≤ pv1StrSpan (.comp g fun r => (args r).toFunc) := by
    dsimp only [pv1StrSpan]; exact Nat.le_add_right m _
  v1_comp_elim g (fun r => (args r).toFunc) sMap W nB sN floor
    (fun i => (hs i).elim Or.inl fun h => Or.inr (by change sN + pv1StrSpan (.comp g _) ≤ sMap i at h; omega))
    (hW.elim Or.inl fun h => Or.inr (by change sN + pv1StrSpan (.comp g _) ≤ W at h; omega))
    (hΓ : pv1FuncEval (.comp g fun r => (args r).toFunc) sMap W nB sN ∈ Γ)
    huse

/-- Witness a fresh output variable `Z > floor` evaluating `pv1FuncEval f inVars Z` in `V1SOProof`. -/
theorem v1_pv1FuncEval_intro_fresh {k : Nat} (f : PV1Func false k)
    (inVars : Fin k → Nat) (nB sB floor : Nat) {Γ Δ : List SOForm}
    (hp : 0 < nB) (hIn : ∀ i, inVars i < sB ∨ sB + pv1StrSpan f ≤ inVars i)
    (huse : ∀ Z : Nat, max floor (max (sB + pv1StrSpan f) (finMaxNat inVars)) < Z →
      V1SOProof (pv1FuncEval f inVars Z nB sB :: Γ) Δ) :
    V1SOProof Γ Δ := by
  let Z0 := max (sB + pv1StrSpan f) (finMaxNat inVars) + 1
  have hZ0_ne : ∀ i : Fin k, Z0 ≠ inVars i := fun i => by
    have := le_finMaxNat inVars i; omega
  let tL := polyBoundNumTerm (lenPoly f) (sumInputLens inVars)
  have hex : V1SOProof Γ (.exStr Z0 tL (pv1FuncEval f inVars Z0 nB sB) :: Δ) :=
    v1_pv1FuncEval_exists_disjoint f inVars Z0 nB sB hp hIn (Or.inr (by omega)) hZ0_ne
  refine .cut (.exStr Z0 tL (pv1FuncEval f inVars Z0 nB sB)) hex ?_
  let fl := max floor (max (sB + pv1StrSpan f) (max (finMaxNat inVars) Z0))
  refine v1_exStrL_any fl fun Z hZ _ => ?_
  have hin : (fun i => if inVars i = Z0 then Z else inVars i) = inVars :=
    funext fun i => by simp only [(hZ0_ne i).symm, ↓reduceIte]
  rw [renameFreeStrSO_pv1FuncEval Z0 Z f inVars Z0 nB sB (Or.inr (by omega)), hin]
  simp only [↓reduceIte]
  exact V1SOProof.weaken
    (fun γ hγ => (List.mem_cons.mp hγ).elim (· ▸ List.Mem.tail _ List.mem_cons_self)
      fun m => List.Mem.tail _ (List.Mem.tail _ m))
    (fun _ m => m) (huse Z (by omega))

/-- Derive `binZeroForm W nB` from `pv1FuncEval zeroTerm.toFunc sMap W`. -/
theorem v1_pv1Eval_zeroTerm_s0 {ctx : Nat} (sMap : Fin ctx → Nat) (W nB sN : Nat)
    {Γ Δ : List SOForm}
    (hs : ∀ i, sMap i < sN ∨ sN + pv1StrSpan (zeroTerm (ctx := ctx)).toFunc ≤ sMap i)
    (hW : W < sN ∨ sN + pv1StrSpan (zeroTerm (ctx := ctx)).toFunc ≤ W)
    (hΓ : pv1FuncEval (zeroTerm (ctx := ctx)).toFunc sMap W nB sN ∈ Γ) :
    V1SOProof Γ (.s0 (binZeroForm W nB) :: Δ) := by
  refine v1_pv1Eval_app_elim (.zero 0) (fun i => Fin.elim0 i) sMap W nB sN 0 hs hW hΓ fun _ _ _ => ?_
  exact V1SOProof.ax List.mem_cons_self List.mem_cons_self

/-- Monotonicity of string-map disjointness under shrinking span. -/
theorem span_hsMap_mono {ctx : Nat} {sMap : Fin ctx → Nat} {sB a b : Nat}
    (hs : ∀ i, sMap i < sB ∨ sB + b ≤ sMap i) (hab : a ≤ b) :
    ∀ i, sMap i < sB ∨ sB + a ≤ sMap i :=
  fun i => (hs i).elim Or.inl fun h => Or.inr (Nat.le_trans (Nat.add_le_add_left hab sB) h)

/-- Membership of the `j`-th argument evaluation produced by `v1_pv1Eval_app_elim`. -/
theorem mem_app_arg {ctx k : Nat}
    {args : Fin k → PV1Term false ctx} {sMap : Fin ctx → Nat} {mid : Fin k → Nat}
    {nB sN : Nat} {Γ : List SOForm} (j : Fin k) :
    pv1FuncEval (args j).toFunc sMap (mid j) nB (sN + k) ∈
      List.map (fun r => pv1FuncEval (args r).toFunc sMap (mid r) nB (sN + k))
        (List.finRange k) ++ Γ :=
  List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)

private theorem v1_pv1Eval_oneTerm_s0 {ctx : Nat} (sMap : Fin ctx → Nat) (W nB sN : Nat)
    {Γ Δ : List SOForm} (hp : 0 < nB)
    (hs : ∀ i, sMap i < sN ∨ sN + pv1StrSpan (oneTerm (ctx := ctx)).toFunc ≤ sMap i)
    (hW : W < sN ∨ sN + pv1StrSpan (oneTerm (ctx := ctx)).toFunc ≤ W)
    (hΓ : pv1FuncEval (oneTerm (ctx := ctx)).toFunc sMap W nB sN ∈ Γ) :
    V1SOProof Γ (.s0 (binOneForm W nB) :: Δ) := by
  have hsp1 : 1 + max (pv1StrSpan (PV1Func.s1 (b := false)))
      (finMaxNat fun _ : Fin 1 => pv1StrSpan (zeroTerm (ctx := ctx)).toFunc) ≤
      pv1StrSpan (oneTerm (ctx := ctx)).toFunc := by
    dsimp only [oneTerm, PV1Term.toFunc, pv1StrSpan]; exact Nat.le_refl _
  have hle0 := le_finMaxNat (fun _ : Fin 1 => pv1StrSpan (zeroTerm (ctx := ctx)).toFunc) 0
  have hz_eq : pv1StrSpan (zeroTerm (ctx := ctx)).toFunc =
      pv1StrSpan (PV1Term.app (PV1Func.zero 0) fun i : Fin 0 => Fin.elim0 i).toFunc := rfl
  refine v1_pv1Eval_app_elim .s1 (fun _ => zeroTerm) sMap W nB sN 0 hs hW hΓ fun mid hm _ => ?_
  refine v1_pv1Eval_app_elim (.zero 0) (fun i => Fin.elim0 i) sMap (mid 0) nB (sN + 1) 0
    (fun i => (hs i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
    (Or.inr (by have := hm 0; omega))
    (List.Mem.tail _ (mem_app_arg (args := fun _ : Fin 1 => zeroTerm) 0))
    fun _ _ _ => ?_
  refine v1_s0_from_ctx (pre := [binZeroForm (mid 0) nB, codeEqOutForm mid (.s1 (.cvar 0)) W nB])
    (fun g mg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mg
      rcases mg with rfl | rfl
      · exact List.mem_cons_self
      · exact List.Mem.tail _ List.mem_cons_self)
    fun ρ σ hall => by
      have hz := hall _ List.mem_cons_self
      have hs1 := hall _ (List.Mem.tail _ List.mem_cons_self)
      rw [sat_binZeroForm, decide_eq_true_eq] at hz
      rw [sat_codeEqOutForm_pub _ _ _ _ _ _ hp, decide_eq_true_eq] at hs1
      dsimp only [S11Code.eval] at hs1
      rw [hz] at hs1
      rw [sat_binOneForm, decide_eq_true_eq, hs1]

private theorem v1_pv1Eval_minTerm_elim {ctx : Nat} (a b : PV1Term false ctx) (sMap : Fin ctx → Nat)
    (W nB sN floor : Nat) {Γ Δ : List SOForm} (hp : 0 < nB)
    (hs : ∀ i, sMap i < sN ∨ sN + pv1StrSpan (minTerm a b).toFunc ≤ sMap i)
    (hW : W < sN ∨ sN + pv1StrSpan (minTerm a b).toFunc ≤ W)
    (hΓ : pv1FuncEval (minTerm a b).toFunc sMap W nB sN ∈ Γ)
    (huse : ∀ Za Zb : Nat,
      max floor (sN + 5 + max (pv1StrSpan a.toFunc) (pv1StrSpan b.toFunc)) < Za →
      max floor (sN + 5 + max (pv1StrSpan a.toFunc) (pv1StrSpan b.toFunc)) < Zb →
      V1SOProof (.s0 (binMinForm Za Zb W nB) ::
        pv1FuncEval a.toFunc sMap Za nB (sN + 3) ::
        pv1FuncEval b.toFunc sMap Zb nB (sN + 3) :: Γ) Δ) :
    V1SOProof Γ Δ := by
  let fl := max floor (sN + 5 + max (pv1StrSpan a.toFunc) (pv1StrSpan b.toFunc))
  have hsp_min : 3 + max (pv1StrSpan (PV1Func.cond (b := false)))
      (finMaxNat fun r => pv1StrSpan (vec3 (PV1Term.app .leB (vec2 a b)) a b r).toFunc) ≤
      pv1StrSpan (minTerm a b).toFunc := by
    dsimp only [minTerm, condTerm, PV1Term.toFunc, pv1StrSpan]; exact Nat.le_refl _
  have hle0 := le_finMaxNat (fun r => pv1StrSpan (vec3 (PV1Term.app .leB (vec2 a b)) a b r).toFunc) 0
  have hle1 := le_finMaxNat (fun r => pv1StrSpan (vec3 (PV1Term.app .leB (vec2 a b)) a b r).toFunc) 1
  have hle2 := le_finMaxNat (fun r => pv1StrSpan (vec3 (PV1Term.app .leB (vec2 a b)) a b r).toFunc) 2
  have h0_eq : pv1StrSpan (vec3 (PV1Term.app .leB (vec2 a b)) a b 0).toFunc =
      pv1StrSpan (PV1Term.app .leB (vec2 a b)).toFunc := rfl
  have h1_eq : pv1StrSpan (vec3 (PV1Term.app .leB (vec2 a b)) a b 1).toFunc = pv1StrSpan a.toFunc := rfl
  have h2_eq : pv1StrSpan (vec3 (PV1Term.app .leB (vec2 a b)) a b 2).toFunc = pv1StrSpan b.toFunc := rfl
  have hsp_le : 2 + max (pv1StrSpan (PV1Func.leB (b := false)))
      (finMaxNat fun r => pv1StrSpan (vec2 a b r).toFunc) ≤
      pv1StrSpan (PV1Term.app .leB (vec2 a b)).toFunc := by
    dsimp only [PV1Term.toFunc, pv1StrSpan]; exact Nat.le_refl _
  have hlea := le_finMaxNat (fun r => pv1StrSpan (vec2 a b r).toFunc) 0
  have hleb := le_finMaxNat (fun r => pv1StrSpan (vec2 a b r).toFunc) 1
  have ha_eq : pv1StrSpan (vec2 a b 0).toFunc = pv1StrSpan a.toFunc := rfl
  have hb_eq : pv1StrSpan (vec2 a b 1).toFunc = pv1StrSpan b.toFunc := rfl
  have hma := Nat.le_max_left (pv1StrSpan a.toFunc) (pv1StrSpan b.toFunc)
  have hmb := Nat.le_max_right (pv1StrSpan a.toFunc) (pv1StrSpan b.toFunc)
  have hm_eq : pv1StrSpan (minTerm a b).toFunc =
      pv1StrSpan (PV1Term.app .cond (vec3 (PV1Term.app .leB (vec2 a b)) a b)).toFunc := rfl
  refine v1_pv1Eval_app_elim .cond (vec3 (.app .leB (vec2 a b)) a b) sMap W nB sN fl hs hW hΓ
    fun mid hm _ => ?_
  refine v1_pv1Eval_app_elim .leB (vec2 a b) sMap (mid 0) nB (sN + 3) (max fl (mid 0))
    (fun i => (hs i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
    (Or.inr (by have := hm 0; omega))
    (List.Mem.tail _ (mem_app_arg (args := vec3 (.app .leB (vec2 a b)) a b) 0))
    fun m2 hm2 _ => ?_
  have hmem_m1 : pv1FuncEval a.toFunc sMap (mid 1) nB (sN + 3) ∈
      pv1FuncEval .leB m2 (mid 0) nB (sN + 5) ::
        (List.map (fun r => pv1FuncEval (vec2 a b r).toFunc sMap (m2 r) nB (sN + 5)) (List.finRange 2) ++
          (pv1FuncEval .cond mid W nB (sN + 3) ::
            (List.map (fun r => pv1FuncEval (vec3 (.app .leB (vec2 a b)) a b r).toFunc sMap (mid r) nB (sN + 3))
              (List.finRange 3) ++ Γ))) :=
    List.Mem.tail _ (List.mem_append_right _ (List.Mem.tail _
      (mem_app_arg (args := vec3 (.app .leB (vec2 a b)) a b) 1)))
  have hmem_m2 : pv1FuncEval b.toFunc sMap (mid 2) nB (sN + 3) ∈
      pv1FuncEval .leB m2 (mid 0) nB (sN + 5) ::
        (List.map (fun r => pv1FuncEval (vec2 a b r).toFunc sMap (m2 r) nB (sN + 5)) (List.finRange 2) ++
          (pv1FuncEval .cond mid W nB (sN + 3) ::
            (List.map (fun r => pv1FuncEval (vec3 (.app .leB (vec2 a b)) a b r).toFunc sMap (mid r) nB (sN + 3))
              (List.finRange 3) ++ Γ))) :=
    List.Mem.tail _ (List.mem_append_right _ (List.Mem.tail _
      (mem_app_arg (args := vec3 (.app .leB (vec2 a b)) a b) 2)))
  refine v1_cut1L (.s0 (binEqForm (m2 0) (mid 1) 0))
    (v1_pv1FuncEval_unique_args a.toFunc sMap sMap (m2 0) (mid 1) nB (sN + 5) nB (sN + 3) 0 hp hp
      (fun i => (hs i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (Or.inr (by have := hm2 0; omega))
      (fun i => (hs i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (Or.inr (by have := hm 1; omega))
      (List.Mem.tail _ (mem_app_arg (args := vec2 a b) 0)) hmem_m1
      fun r => v1_s0_from_ctx (pre := []) (fun _ m0 => False.elim (List.not_mem_nil m0)) fun _ _ _ => by
        simp only [sat_binEqForm, decide_eq_true_eq]) ?_
  refine v1_cut1L (.s0 (binEqForm (m2 1) (mid 2) 0))
    (v1_pv1FuncEval_unique_args b.toFunc sMap sMap (m2 1) (mid 2) nB (sN + 5) nB (sN + 3) 0 hp hp
      (fun i => (hs i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (Or.inr (by have := hm2 1; omega))
      (fun i => (hs i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (Or.inr (by have := hm 2; omega))
      (List.Mem.tail _ (List.Mem.tail _ (mem_app_arg (args := vec2 a b) 1)))
      (List.Mem.tail _ hmem_m2)
      fun r => v1_s0_from_ctx (pre := []) (fun _ m0 => False.elim (List.not_mem_nil m0)) fun _ _ _ => by
        simp only [sat_binEqForm, decide_eq_true_eq]) ?_
  have hmin_ctx : V1SOProof
      (.s0 (binEqForm (m2 1) (mid 2) 0) :: .s0 (binEqForm (m2 0) (mid 1) 0) ::
        pv1FuncEval .leB m2 (mid 0) nB (sN + 5) ::
          (List.map (fun r => pv1FuncEval (vec2 a b r).toFunc sMap (m2 r) nB (sN + 5)) (List.finRange 2) ++
            (pv1FuncEval .cond mid W nB (sN + 3) ::
              (List.map (fun r => pv1FuncEval (vec3 (.app .leB (vec2 a b)) a b r).toFunc sMap (mid r) nB (sN + 3))
                (List.finRange 3) ++ Γ))))
      [.s0 (binMinForm (mid 1) (mid 2) W nB)] :=
    have hleb_eq : SOForm.s0 (.or (.and (binLeForm (m2 0) (m2 1) nB) (binOneForm (mid 0) nB))
        (.and (.neg (binLeForm (m2 0) (m2 1) nB)) (binZeroForm (mid 0) nB))) =
        pv1FuncEval .leB m2 (mid 0) nB (sN + 5) := rfl
    have hcond_eq : SOForm.s0 (.or (.and (binZeroForm (mid 0) nB) (binEqForm W (mid 2) nB))
        (.and (.neg (binZeroForm (mid 0) nB)) (binEqForm W (mid 1) nB))) =
        pv1FuncEval .cond mid W nB (sN + 3) := rfl
    v1_s0_from_ctx (pre := [binEqForm (m2 1) (mid 2) 0, binEqForm (m2 0) (mid 1) 0,
      .or (.and (binLeForm (m2 0) (m2 1) nB) (binOneForm (mid 0) nB))
          (.and (.neg (binLeForm (m2 0) (m2 1) nB)) (binZeroForm (mid 0) nB)),
      .or (.and (binZeroForm (mid 0) nB) (binEqForm W (mid 2) nB))
          (.and (.neg (binZeroForm (mid 0) nB)) (binEqForm W (mid 1) nB))])
      (fun g mg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mg
        rcases mg with rfl | rfl | rfl | rfl
        · exact List.mem_cons_self
        · exact List.Mem.tail _ List.mem_cons_self
        · rw [hleb_eq]; exact List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)
        · rw [hcond_eq]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.mem_append_right _ List.mem_cons_self))))
      fun ρ σ hall => by
        have hb := hall _ List.mem_cons_self
        have ha := hall _ (List.Mem.tail _ List.mem_cons_self)
        have hle := hall _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
        have hcd := hall _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
        rw [sat_binEqForm, decide_eq_true_eq] at ha hb
        simp only [satSigmaB0, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
          sat_binLeForm, sat_binOneForm, sat_binZeroForm, sat_binEqForm,
          decide_eq_true_eq, decide_eq_false_iff_not] at hle hcd
        rw [sat_binMinForm', decide_eq_true_eq]
        rcases hle with ⟨hle, h1⟩ | ⟨hnle, h0⟩ <;> rcases hcd with ⟨hc0, hw2⟩ | ⟨hc1, hw1⟩ <;> omega
  refine v1_cut1L (.s0 (binMinForm (mid 1) (mid 2) W nB)) hmin_ctx ?_
  refine V1SOProof.weaken (fun γ hγ => by
      rcases List.mem_cons.mp hγ with rfl | h1
      · exact List.mem_cons_self
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hmem_m1))
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hmem_m2))
          · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
              (List.mem_append_right _ (List.Mem.tail _ (List.mem_append_right _ h3)))))))
    (fun _ m => m) (huse (mid 1) (mid 2) (by have := hm 1; omega) (by have := hm 2; omega))

private theorem v1_pv1EqAx_predB (isLe isTrue : Bool) {ctx : Nat} (t₁ t₂ : PV1Term false ctx)
    (sMap : Fin ctx → Nat) (nB sB : Nat) {Γ Δ : List SOForm} (hp : 0 < nB)
    (hs : ∀ i, sMap i < sB ∨ sB + rsuvStrSpan (.impl (if isTrue then
      (if isLe then .le t₁ t₂ else .eq t₁ t₂) else .neg (if isLe then .le t₁ t₂ else .eq t₁ t₂))
      (.eq (.app (if isLe then .leB else .eqB) (vec2 t₁ t₂))
        (if isTrue then oneTerm else zeroTerm))) ≤ sMap i) :
    V1SOProof Γ (rsuvBussAux true sMap nB sB (.impl (if isTrue then
      (if isLe then .le t₁ t₂ else .eq t₁ t₂) else .neg (if isLe then .le t₁ t₂ else .eq t₁ t₂))
      (.eq (.app (if isLe then .leB else .eqB) (vec2 t₁ t₂))
        (if isTrue then oneTerm else zeroTerm))) :: Δ) := by
  let pArg : BussForm ctx := if isLe then .le t₁ t₂ else .eq t₁ t₂
  let prem : BussForm ctx := if isTrue then pArg else .neg pArg
  let rhs : PV1Term false ctx := if isTrue then oneTerm else zeroTerm
  let concl : BussForm ctx := .eq (.app (if isLe then .leB else .eqB) (vec2 t₁ t₂)) rhs
  refine v1_rsuv_impl_intro prem concl sMap nB sB hp hs ?_
  have hsp_imp : rsuvStrSpan (.impl prem concl) =
      max (rsuvStrSpan prem) (rsuvStrSpan concl) := rfl
  have hsp_p : rsuvStrSpan prem = 2 + max (pv1StrSpan t₁.toFunc) (pv1StrSpan t₂.toFunc) := by
    cases isTrue <;> cases isLe <;> rfl
  have hsp_c : rsuvStrSpan concl =
      2 + max (pv1StrSpan (PV1Term.app (if isLe then .leB else .eqB) (vec2 t₁ t₂)).toFunc)
        (pv1StrSpan rhs.toFunc) := rfl
  have hs_p : ∀ i, sMap i < sB ∨ sB + (2 + max (pv1StrSpan t₁.toFunc) (pv1StrSpan t₂.toFunc)) ≤ sMap i :=
    hsp_p ▸ span_hsMap_mono (hsp_imp ▸ hs) (Nat.le_max_left _ _)
  have hs_c : ∀ i, sMap i < sB ∨
      sB + (2 + max (pv1StrSpan (PV1Term.app (if isLe then .leB else .eqB) (vec2 t₁ t₂)).toFunc)
        (pv1StrSpan rhs.toFunc)) ≤ sMap i :=
    hsp_c ▸ span_hsMap_mono (hsp_imp ▸ hs) (Nat.le_max_right _ _)
  have hat1 := atom_hsMap_of_span hs_p
  have hat2 := atom_hsMap_of_span hs_c
  have hs_a1 := hat1.1; have hs_a2 := hat1.2.1; have hz10 := hat1.2.2.1; have hz11 := hat1.2.2.2
  have hs21 := hat2.1; have hs22 := hat2.2.1
  have hpol : rsuvBussAux true sMap nB sB prem = rsuvAtomAux isTrue isLe t₁ t₂ sMap nB sB := by
    cases isTrue <;> cases isLe <;> rfl
  rw [hpol]
  refine v1_rsuvAtom_elim isTrue isLe t₁ t₂ sMap nB sB 0 hz10 hz11 fun U₁ U₂ hU1 hU12 _ _ => ?_
  refine v1_rsuvAtom_intro true false (.app (if isLe then .leB else .eqB) (vec2 t₁ t₂)) rhs
    sMap nB sB U₂ hp hs21 hs22 hz10 hz11 fun W₁ W₂ hW1 hW12 _ _ => ?_
  simp only [↓reduceIte, Bool.false_eq_true]
  have hsp_op : 2 + max (pv1StrSpan (if isLe then PV1Func.leB (b := false) else .eqB))
      (finMaxNat fun r => pv1StrSpan (vec2 t₁ t₂ r).toFunc) ≤
      pv1StrSpan (PV1Term.app (if isLe then .leB else .eqB) (vec2 t₁ t₂)).toFunc := by
    cases isLe <;> exact Nat.le_refl _
  have hle0 := le_finMaxNat (fun r => pv1StrSpan (vec2 t₁ t₂ r).toFunc) 0
  have hle1 := le_finMaxNat (fun r => pv1StrSpan (vec2 t₁ t₂ r).toFunc) 1
  have h0_eq : pv1StrSpan (vec2 t₁ t₂ 0).toFunc = pv1StrSpan t₁.toFunc := rfl
  have h1_eq : pv1StrSpan (vec2 t₁ t₂ 1).toFunc = pv1StrSpan t₂.toFunc := rfl
  have hmL := Nat.le_max_left
    (pv1StrSpan (PV1Term.app (if isLe then .leB else .eqB) (vec2 t₁ t₂)).toFunc) (pv1StrSpan rhs.toFunc)
  have hmR := Nat.le_max_right
    (pv1StrSpan (PV1Term.app (if isLe then .leB else .eqB) (vec2 t₁ t₂)).toFunc) (pv1StrSpan rhs.toFunc)
  refine v1_pv1Eval_app_elim (if isLe then .leB else .eqB) (vec2 t₁ t₂) sMap W₁ nB (sB + 2) W₂
    hs21 (Or.inr (by omega)) List.mem_cons_self fun mid hm _ => ?_
  refine v1_cut1L (.s0 (if isTrue then binOneForm W₂ nB else binZeroForm W₂ nB))
    (by
      cases isTrue with
      | true =>
          have h_rhs1 : pv1StrSpan (oneTerm (ctx := ctx)).toFunc = pv1StrSpan rhs.toFunc := rfl
          exact v1_pv1Eval_oneTerm_s0 sMap W₂ nB (sB + 2) hp hs22 (Or.inr (by omega))
            (List.Mem.tail _ (List.mem_append_right _ (List.Mem.tail _ List.mem_cons_self)))
      | false =>
          have h_rhs0 : pv1StrSpan (zeroTerm (ctx := ctx)).toFunc = pv1StrSpan rhs.toFunc := rfl
          exact v1_pv1Eval_zeroTerm_s0 sMap W₂ nB (sB + 2) hs22 (Or.inr (by omega))
            (List.Mem.tail _ (List.mem_append_right _ (List.Mem.tail _ List.mem_cons_self)))) ?_
  refine v1_cut1L (.s0 (binEqForm (mid 0) U₁ 0))
    (v1_pv1FuncEval_unique_args t₁.toFunc sMap sMap (mid 0) U₁ nB (sB + 2 + 2) nB (sB + 2) 0 hp hp
      (fun i => (hs21 i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (Or.inr (by have := hm 0; omega)) hs_a1 (Or.inr (by omega))
      (List.Mem.tail _ (List.Mem.tail _ (mem_app_arg (args := vec2 t₁ t₂) 0)))
      (List.Mem.tail _ (List.Mem.tail _ (List.mem_append_right _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ List.mem_cons_self))))))
      fun _ => v1_s0_from_ctx (pre := []) (fun _ m0 => False.elim (List.not_mem_nil m0)) fun _ _ _ => by
        simp only [sat_binEqForm, decide_eq_true_eq]) ?_
  refine v1_cut1L (.s0 (binEqForm (mid 1) U₂ 0))
    (v1_pv1FuncEval_unique_args t₂.toFunc sMap sMap (mid 1) U₂ nB (sB + 2 + 2) nB (sB + 2) 0 hp hp
      (fun i => (hs21 i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (Or.inr (by have := hm 1; omega)) hs_a2 (Or.inr (by omega))
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (mem_app_arg (args := vec2 t₁ t₂) 1))))
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_append_right _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))))))
      fun _ => v1_s0_from_ctx (pre := []) (fun _ m0 => False.elim (List.not_mem_nil m0)) fun _ _ _ => by
        simp only [sat_binEqForm, decide_eq_true_eq]) ?_
  refine v1_s0_from_ctx (pre := [binEqForm (mid 1) U₂ 0, binEqForm (mid 0) U₁ 0,
      if isTrue then binOneForm W₂ nB else binZeroForm W₂ nB,
      (if isLe then .or (.and (binLeForm (mid 0) (mid 1) nB) (binOneForm W₁ nB))
                        (.and (.neg (binLeForm (mid 0) (mid 1) nB)) (binZeroForm W₁ nB))
       else .or (.and (binEqForm (mid 0) (mid 1) nB) (binOneForm W₁ nB))
                (.and (.neg (binEqForm (mid 0) (mid 1) nB)) (binZeroForm W₁ nB))),
      if isTrue then (if isLe then binLeForm U₁ U₂ nB else binEqForm U₁ U₂ nB)
      else .neg (if isLe then binLeForm U₁ U₂ nB else binEqForm U₁ U₂ nB)])
    (fun g mg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mg
      rcases mg with rfl | rfl | rfl | rfl | rfl
      · exact List.mem_cons_self
      · exact List.Mem.tail _ List.mem_cons_self
      · exact List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)
      · have hop : SOForm.s0 (if isLe then .or (.and (binLeForm (mid 0) (mid 1) nB) (binOneForm W₁ nB))
                (.and (.neg (binLeForm (mid 0) (mid 1) nB)) (binZeroForm W₁ nB))
            else .or (.and (binEqForm (mid 0) (mid 1) nB) (binOneForm W₁ nB))
                (.and (.neg (binEqForm (mid 0) (mid 1) nB)) (binZeroForm W₁ nB))) =
            pv1FuncEval (if isLe then .leB else .eqB) mid W₁ nB (sB + 2 + 2) := by
          cases isLe <;> rfl
        rw [hop]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
      · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_append_right _
          (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))))))
    fun ρ σ hall => by
      have h2 := hall _ List.mem_cons_self
      have h1 := hall _ (List.Mem.tail _ List.mem_cons_self)
      have hr := hall _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
      have hop := hall _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
      have hpm := hall _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))
      rw [sat_binEqForm, decide_eq_true_eq] at h1 h2
      rw [sat_binEqForm, decide_eq_true_eq]
      cases isTrue <;> cases isLe <;>
        simp only [↓reduceIte, Bool.false_eq_true, satSigmaB0, Bool.or_eq_true, Bool.and_eq_true,
          Bool.not_eq_true', sat_binLeForm, sat_binEqForm, sat_binOneForm, sat_binZeroForm,
          decide_eq_true_eq, decide_eq_false_iff_not] at hr hop hpm <;>
        omega

/-- Step list membership past one `head :: (prefix ++ xs)` layer without reducing `prefix`. -/
theorem mem_ca1 {α : Type*} {a : α} {p xs : List α} {x : α} (hx : x ∈ xs) :
    x ∈ a :: (p ++ xs) :=
  List.Mem.tail _ (List.mem_append_right _ hx)

/-- Step list membership past two `head :: (prefix ++ ...)` layers. -/
theorem mem_ca2 {α : Type*} {a₁ a₂ : α} {p₁ p₂ xs : List α} {x : α} (hx : x ∈ xs) :
    x ∈ a₁ :: (p₁ ++ (a₂ :: (p₂ ++ xs))) :=
  mem_ca1 (mem_ca1 hx)

/-- Step list membership past three `head :: (prefix ++ ...)` layers. -/
theorem mem_ca3 {α : Type*} {a₁ a₂ a₃ : α} {p₁ p₂ p₃ xs : List α} {x : α} (hx : x ∈ xs) :
    x ∈ a₁ :: (p₁ ++ (a₂ :: (p₂ ++ (a₃ :: (p₃ ++ xs))))) :=
  mem_ca1 (mem_ca2 hx)

/-- Step list membership past four `head :: (prefix ++ ...)` layers. -/
theorem mem_ca4 {α : Type*} {a₁ a₂ a₃ a₄ : α} {p₁ p₂ p₃ p₄ xs : List α} {x : α}
    (hx : x ∈ xs) :
    x ∈ a₁ :: (p₁ ++ (a₂ :: (p₂ ++ (a₃ :: (p₃ ++ (a₄ :: (p₄ ++ xs))))))) :=
  mem_ca1 (mem_ca3 hx)

private theorem v1_pv1EqAx_lrnStep_finish {k ctx : Nat} (base : PV1Func false k)
    (step0 step1 : PV1Func false (k + 2)) (bound : PV1Func false (k + 1))
    (stepF : PV1Func false (k + 2))
    (x : PV1Term false ctx) (ys : Fin k → PV1Term false ctx)
    (sMap : Fin ctx → Nat) (nB sB sN₁ : Nat)
    (iv₁ : Fin (k + 1) → Nat) (W₁ W₂ zhx zrec zbnd zst Za Zb : Nat)
    (ivB : Fin (k + 1) → Nat) (ivS : Fin (k + 2) → Nat)
    (ivR : Fin (k + 1) → Nat) (ivH : Fin 1 → Nat)
    {Γ Δ : List SOForm} (hp : 0 < nB)
    (hsN₁ : sN₁ = sB + 2 + (k + 1))
    (hs31 : ∀ i, sMap i < sB + 2 ∨
      sB + 2 + pv1StrSpan (PV1Term.app (.lrn base step0 step1 bound) (Fin.cases x ys)).toFunc ≤ sMap i)
    (hs32 : ∀ i, sMap i < sB + 2 ∨
      sB + 2 + pv1StrSpan (minTerm (.app stepF (Fin.cases x (Fin.cases
        (.app (.lrn base step0 step1 bound) (Fin.cases (halfTerm x) ys)) ys)))
        (.app bound (Fin.cases x ys))).toFunc ≤ sMap i)
    (hiv1 : ∀ i : Fin (k + 1), sN₁ + max (pv1StrSpan (.lrn base step0 step1 bound))
      (finMaxNat fun r : Fin (k + 1) => pv1StrSpan ((Fin.cases x ys : Fin (k + 1) → _) r).toFunc) < iv₁ i)
    (hiv1_disj : ∀ i : Fin (k + 1), iv₁ i < sN₁ ∨ sN₁ + pv1StrSpan (.lrn base step0 step1 bound) ≤ iv₁ i)
    (hivB : ∀ i : Fin (k + 1), sB + 5 + (k + 1) + max (pv1StrSpan bound)
      (finMaxNat fun r : Fin (k + 1) => pv1StrSpan ((Fin.cases x ys : Fin (k + 1) → _) r).toFunc) < ivB i)
    (hivS : ∀ i : Fin (k + 2), sB + 5 + (k + 2) + max (pv1StrSpan stepF)
      (finMaxNat fun r : Fin (k + 2) => pv1StrSpan ((Fin.cases x (Fin.cases
        (.app (.lrn base step0 step1 bound) (Fin.cases (halfTerm x) ys)) ys) : Fin (k + 2) → _) r).toFunc) < ivS i)
    (hivR : ∀ i : Fin (k + 1), sB + 5 + (k + 2) + (k + 1) + max (pv1StrSpan (.lrn base step0 step1 bound))
      (finMaxNat fun r : Fin (k + 1) =>
        pv1StrSpan ((Fin.cases (halfTerm x) ys : Fin (k + 1) → _) r).toFunc) < ivR i)
    (hivH : ∀ i : Fin 1, sB + 5 + (k + 2) + (k + 1) + 1 + max (pv1StrSpan (PV1Func.half (b := false)))
      (finMaxNat fun _ : Fin 1 => pv1StrSpan x.toFunc) < ivH i)
    (hzhx_bnd : sN₁ + pv1StrSpan (.lrn base step0 step1 bound) < zhx)
    (hzrec_bnd : sN₁ + pv1StrSpan (.lrn base step0 step1 bound) < zrec)
    (hzbnd_bnd : sN₁ + 8 + pv1StrSpan bound < zbnd)
    (hzst_bnd : sN₁ + 8 + pv1StrSpan stepF < zst)
    (hsp_step : 8 + pv1StrSpan stepF ≤ pv1StrSpan (.lrn base step0 step1 bound))
    (hsp_bnd : 8 + pv1StrSpan bound ≤ pv1StrSpan (.lrn base step0 step1 bound))
    (hZa_bnd : sB + 5 + (k + 2) + pv1StrSpan stepF < Za)
    (hZb_bnd : sB + 5 + (k + 1) + pv1StrSpan bound < Zb)
    (h_min1 : .s0 (binMinForm zst zbnd W₁ nB) ∈ Γ)
    (h_min2 : .s0 (binMinForm Za Zb W₂ nB) ∈ Γ)
    (hiv1_mem : ∀ j : Fin (k + 1),
      pv1FuncEval ((Fin.cases x ys : Fin (k + 1) → PV1Term false ctx) j).toFunc sMap (iv₁ j) nB sN₁ ∈ Γ)
    (hhx_mem : pv1FuncEval .half (fun _ => iv₁ 0) zhx nB sN₁ ∈ Γ)
    (hrec_mem : pv1FuncEval (.lrn base step0 step1 bound) (Fin.cases zhx fun j => iv₁ j.succ) zrec nB sN₁ ∈ Γ)
    (hbnd_mem : pv1FuncEval bound iv₁ zbnd nB (sN₁ + 8) ∈ Γ)
    (hst_mem : pv1FuncEval stepF (Fin.cases (iv₁ 0) (Fin.cases zrec fun j => iv₁ j.succ)) zst nB (sN₁ + 8) ∈ Γ)
    (hbnd2_mem : pv1FuncEval bound ivB Zb nB (sB + 5 + (k + 1)) ∈ Γ)
    (hivB_mem : ∀ j : Fin (k + 1),
      pv1FuncEval ((Fin.cases x ys : Fin (k + 1) → PV1Term false ctx) j).toFunc sMap (ivB j) nB (sB + 5 + (k + 1)) ∈ Γ)
    (hst2_mem : pv1FuncEval stepF ivS Za nB (sB + 5 + (k + 2)) ∈ Γ)
    (hivS_mem : ∀ j : Fin (k + 2),
      pv1FuncEval ((Fin.cases x (Fin.cases
        (.app (.lrn base step0 step1 bound) (Fin.cases (halfTerm x) ys)) ys) : Fin (k + 2) → _) j).toFunc
        sMap (ivS j) nB (sB + 5 + (k + 2)) ∈ Γ)
    (hrec2_mem : pv1FuncEval (.lrn base step0 step1 bound) ivR (ivS 1) nB (sB + 5 + (k + 2) + (k + 1)) ∈ Γ)
    (hivR_mem : ∀ j : Fin (k + 1),
      pv1FuncEval ((Fin.cases (halfTerm x) ys : Fin (k + 1) → PV1Term false ctx) j).toFunc
        sMap (ivR j) nB (sB + 5 + (k + 2) + (k + 1)) ∈ Γ)
    (hhx2_mem : pv1FuncEval .half ivH (ivR 0) nB (sB + 5 + (k + 2) + (k + 1) + 1) ∈ Γ)
    (hivH_mem : pv1FuncEval x.toFunc sMap (ivH 0) nB (sB + 5 + (k + 2) + (k + 1) + 1) ∈ Γ) :
    V1SOProof Γ (.s0 (binEqForm W₁ W₂ nB) :: Δ) := by
  let argsT1 : Fin (k + 1) → PV1Term false ctx := Fin.cases x ys
  let argsR : Fin (k + 1) → PV1Term false ctx := Fin.cases (halfTerm x) ys
  let argsS : Fin (k + 2) → PV1Term false ctx :=
    Fin.cases x (Fin.cases (.app (.lrn base step0 step1 bound) argsR) ys)
  let aT : PV1Term false ctx := .app stepF argsS
  let bT : PV1Term false ctx := .app bound argsT1
  have hm_hs : ∀ i, sMap i < sB + 2 ∨ sB + 2 + pv1StrSpan (minTerm aT bT).toFunc ≤ sMap i := hs32
  have hsp_rec1' : ∀ j : Fin (k + 1), pv1StrSpan (argsT1 j).toFunc ≤
      finMaxNat fun r : Fin (k + 1) => pv1StrSpan (argsT1 r).toFunc := fun j =>
    le_finMaxNat (fun r : Fin (k + 1) => pv1StrSpan (argsT1 r).toFunc) j
  have hsp_t1 : (k + 1) + max (pv1StrSpan (.lrn base step0 step1 bound))
      (finMaxNat fun r : Fin (k + 1) => pv1StrSpan (argsT1 r).toFunc) ≤
      pv1StrSpan (PV1Term.app (.lrn base step0 step1 bound) (Fin.cases x ys)).toFunc := Nat.le_refl _
  have h_min_eq : 3 + max (pv1StrSpan aT.toFunc) (pv1StrSpan bT.toFunc) ≤
      pv1StrSpan (minTerm aT bT).toFunc := by
    have h1 : pv1StrSpan aT.toFunc ≤
        finMaxNat fun r => pv1StrSpan (vec3 (PV1Term.app .leB (vec2 aT bT)) aT bT r).toFunc :=
      le_finMaxNat (fun r => pv1StrSpan (vec3 (PV1Term.app .leB (vec2 aT bT)) aT bT r).toFunc) 1
    have h2 : pv1StrSpan bT.toFunc ≤
        finMaxNat fun r => pv1StrSpan (vec3 (PV1Term.app .leB (vec2 aT bT)) aT bT r).toFunc :=
      le_finMaxNat (fun r => pv1StrSpan (vec3 (PV1Term.app .leB (vec2 aT bT)) aT bT r).toFunc) 2
    have h3 : pv1StrSpan (minTerm aT bT).toFunc = 3 + max 0
        (finMaxNat fun r => pv1StrSpan (vec3 (PV1Term.app .leB (vec2 aT bT)) aT bT r).toFunc) := rfl
    omega
  have hsp_a : (k + 2) + max (pv1StrSpan stepF)
      (finMaxNat fun r : Fin (k + 2) => pv1StrSpan (argsS r).toFunc) ≤ pv1StrSpan aT.toFunc :=
    Nat.le_refl _
  have hsp_b : (k + 1) + max (pv1StrSpan bound)
      (finMaxNat fun r : Fin (k + 1) => pv1StrSpan (argsT1 r).toFunc) ≤ pv1StrSpan bT.toFunc :=
    Nat.le_refl _
  have hsp_s1 : (k + 2) + pv1StrSpan (argsS 1).toFunc ≤ pv1StrSpan aT.toFunc := by
    have h1 := le_finMaxNat (fun r : Fin (k + 2) => pv1StrSpan (argsS r).toFunc) 1
    omega
  have hsp_rec1_all : (k + 1) + (finMaxNat fun r : Fin (k + 1) => pv1StrSpan (argsR r).toFunc) ≤
      pv1StrSpan (argsS 1).toFunc := by
    have hsp : pv1StrSpan (argsS 1).toFunc = (k + 1) + max (pv1StrSpan (.lrn base step0 step1 bound))
        (finMaxNat fun r : Fin (k + 1) => pv1StrSpan (argsR r).toFunc) := rfl
    omega
  have hsp_rec1 : (k + 1) + pv1StrSpan (argsR 0).toFunc ≤ pv1StrSpan (argsS 1).toFunc := by
    have h1 := le_finMaxNat (fun r : Fin (k + 1) => pv1StrSpan (argsR r).toFunc) 0
    omega
  have hsp_rec1_lrn : (k + 1) + pv1StrSpan (.lrn base step0 step1 bound) ≤ pv1StrSpan (argsS 1).toFunc := by
    have hsp : pv1StrSpan (argsS 1).toFunc = (k + 1) + max (pv1StrSpan (.lrn base step0 step1 bound))
        (finMaxNat fun r : Fin (k + 1) => pv1StrSpan (argsR r).toFunc) := rfl
    omega
  have hsp_rhx : 1 + pv1StrSpan x.toFunc ≤ pv1StrSpan (argsR 0).toFunc := by
    have h1 := le_finMaxNat (fun _ : Fin 1 => pv1StrSpan x.toFunc) 0
    have hsp : pv1StrSpan (argsR 0).toFunc =
        1 + max 0 (finMaxNat fun _ : Fin 1 => pv1StrSpan x.toFunc) := rfl
    omega
  have h_t1_x0 : pv1StrSpan (argsT1 0).toFunc = pv1StrSpan x.toFunc := rfl
  have hiv1_x0 : pv1StrSpan x.toFunc ≤
      finMaxNat fun r : Fin (k + 1) => pv1StrSpan (argsT1 r).toFunc :=
    h_t1_x0 ▸ hsp_rec1' 0
  have hiv1_span : ∀ i, sN₁ + max (pv1StrSpan (.lrn base step0 step1 bound))
      (finMaxNat fun r : Fin (k + 1) => pv1StrSpan (argsT1 r).toFunc) < iv₁ i := hiv1
  have hivB_span : ∀ i, sB + 5 + (k + 1) + max (pv1StrSpan bound)
      (finMaxNat fun r : Fin (k + 1) => pv1StrSpan (argsT1 r).toFunc) < ivB i := hivB
  have hivS_span : ∀ i, sB + 5 + (k + 2) + max (pv1StrSpan stepF)
      (finMaxNat fun r : Fin (k + 2) => pv1StrSpan (argsS r).toFunc) < ivS i := hivS
  have hivR_span : ∀ i, sB + 5 + (k + 2) + (k + 1) + max (pv1StrSpan (.lrn base step0 step1 bound))
      (finMaxNat fun r : Fin (k + 1) => pv1StrSpan (argsR r).toFunc) < ivR i := hivR
  refine v1_cut1L (.s0 (binEqForm zbnd Zb 0))
    (v1_pv1FuncEval_unique_args bound iv₁ ivB zbnd Zb nB (sN₁ + 8) nB (sB + 5 + (k + 1)) 0 hp hp
      (fun i => Or.inr (by have := hiv1_span i; omega))
      (Or.inr (Nat.le_of_lt hzbnd_bnd))
      (fun i => Or.inr (by have := hivB_span i; omega))
      (Or.inr (by omega))
      hbnd_mem hbnd2_mem
      fun j => v1_pv1FuncEval_unique_args (argsT1 j).toFunc sMap sMap (iv₁ j) (ivB j)
        nB sN₁ nB (sB + 5 + (k + 1)) 0 hp hp
        (fun i => (hs31 i).elim (fun h => Or.inl (by rw [hsN₁]; omega)) (fun h => Or.inr (by
          have := hsp_rec1' j; rw [hsN₁]; omega)))
        (Or.inr (by have := hiv1_span j; have := hsp_rec1' j; omega))
        (fun i => (hm_hs i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by
          have := hsp_rec1' j; omega)))
        (Or.inr (by have := hivB_span j; have := hsp_rec1' j; omega))
        (hiv1_mem j) (hivB_mem j)
        fun _ => v1_s0_from_ctx (pre := []) (fun _ m0 => False.elim (List.not_mem_nil m0)) fun _ _ _ => by
          simp only [sat_binEqForm, decide_eq_true_eq]) ?_
  have h_lrn_step : ∀ i : Fin (k + 1), sN₁ + 8 + pv1StrSpan stepF ≤ iv₁ i := fun i => by
    have h1 := hiv1_span i
    have h2 := Nat.le_max_left (pv1StrSpan (.lrn base step0 step1 bound))
      (finMaxNat fun r => pv1StrSpan (argsT1 r).toFunc)
    omega
  refine v1_cut1L (.s0 (binEqForm zst Za 0))
    (V1SOProof.weaken (fun _ m => List.mem_cons_of_mem _ m) (fun _ m => m)
      (v1_pv1FuncEval_unique_args stepF (Fin.cases (iv₁ 0) (Fin.cases zrec fun j => iv₁ j.succ)) ivS
        zst Za nB (sN₁ + 8) nB (sB + 5 + (k + 2)) 0 hp hp
        (fun i => by
          cases i using Fin.cases with
          | zero => exact Or.inr (by dsimp only [Fin.cases_zero]; exact h_lrn_step 0)
          | succ i' =>
              cases i' using Fin.cases with
              | zero => exact Or.inr (by dsimp only [Fin.cases_succ, Fin.cases_zero]; omega)
              | succ j => exact Or.inr (by dsimp only [Fin.cases_succ]; exact h_lrn_step j.succ))
        (Or.inr (Nat.le_of_lt hzst_bnd))
        (fun i => Or.inr (by have := hivS_span i; omega))
        (Or.inr (by omega))
        hst_mem hst2_mem
        fun i => by
          cases i using Fin.cases with
          | zero =>
              have h_s0 : pv1StrSpan (argsS 0).toFunc = pv1StrSpan x.toFunc := rfl
              exact v1_pv1FuncEval_unique_args x.toFunc sMap sMap (iv₁ 0) (ivS 0)
                nB sN₁ nB (sB + 5 + (k + 2)) 0 hp hp
                (fun r => (hs31 r).elim (fun h => Or.inl (by rw [hsN₁]; omega)) (fun h => Or.inr (by
                  rw [hsN₁]; omega)))
                (Or.inr (by have := hiv1_span 0; omega))
                (fun r => (hm_hs r).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by
                  have := le_finMaxNat (fun r => pv1StrSpan (argsS r).toFunc) 0; rw [h_s0] at this; omega)))
                (Or.inr (by
                  have := hivS_span 0
                  have := le_finMaxNat (fun r => pv1StrSpan (argsS r).toFunc) 0
                  rw [h_s0] at this; omega))
                (hiv1_mem 0) (hivS_mem 0)
                fun _ => v1_s0_from_ctx (pre := []) (fun _ m0 => False.elim (List.not_mem_nil m0)) fun _ _ _ => by
                  simp only [sat_binEqForm, decide_eq_true_eq]
          | succ i' =>
              cases i' using Fin.cases with
              | zero =>
                  refine v1_pv1FuncEval_unique_args (.lrn base step0 step1 bound)
                    (Fin.cases zhx fun j => iv₁ j.succ) ivR zrec (ivS 1)
                    nB sN₁ nB (sB + 5 + (k + 2) + (k + 1)) 0 hp hp
                    (fun i => by
                      cases i using Fin.cases with
                      | zero => exact Or.inr (by dsimp [Fin.cases_zero]; omega)
                      | succ j => exact hiv1_disj j.succ)
                    (Or.inr (Nat.le_of_lt hzrec_bnd))
                    (fun i => Or.inr (by have := hivR_span i; omega))
                    (Or.inr (by
                      have := hivS_span 1
                      have := le_finMaxNat (fun r => pv1StrSpan (argsS r).toFunc) 1
                      omega))
                    hrec_mem hrec2_mem
                    fun j => by
                      cases j using Fin.cases with
                      | zero =>
                          refine v1_pv1FuncEval_unique_args .half (fun _ => iv₁ 0) ivH zhx (ivR 0)
                            nB sN₁ nB (sB + 5 + (k + 2) + (k + 1) + 1) 0 hp hp
                            (fun _ => Or.inr (by have := hiv1_span 0; dsimp [pv1StrSpan]; omega))
                            (Or.inr (by dsimp only [pv1StrSpan]; omega))
                            (fun i => Or.inr (by have := hivH i; dsimp [pv1StrSpan]; omega))
                            (Or.inr (by
                              have := hivR_span 0
                              have := le_finMaxNat (fun r => pv1StrSpan (argsR r).toFunc) 0
                              dsimp only [pv1StrSpan]; omega))
                            hhx_mem hhx2_mem
                            fun j_in => by
                              obtain rfl := Fin.eq_zero j_in
                              exact v1_pv1FuncEval_unique_args x.toFunc sMap sMap (iv₁ 0) (ivH 0)
                                nB sN₁ nB (sB + 5 + (k + 2) + (k + 1) + 1) 0 hp hp
                                (fun i => (hs31 i).elim (fun h => Or.inl (by rw [hsN₁]; omega)) (fun h => Or.inr (by
                                  rw [hsN₁]; omega)))
                                (Or.inr (by have := hiv1_span 0; omega))
                                (fun i => (hm_hs i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
                                (Or.inr (by
                                  have := hivH 0
                                  have := le_finMaxNat (fun _ : Fin 1 => pv1StrSpan x.toFunc) 0
                                  omega))
                                (hiv1_mem 0) hivH_mem
                                fun _ => v1_s0_from_ctx (pre := []) (fun _ m0 => False.elim (List.not_mem_nil m0))
                                  fun _ _ _ => by simp only [sat_binEqForm, decide_eq_true_eq]
                      | succ j' =>
                          have h_r_succ : pv1StrSpan (argsR j'.succ).toFunc = pv1StrSpan (ys j').toFunc := rfl
                          have h_t1_succ : pv1StrSpan (argsT1 j'.succ).toFunc = pv1StrSpan (ys j').toFunc := rfl
                          exact v1_pv1FuncEval_unique_args (ys j').toFunc sMap sMap (iv₁ j'.succ) (ivR j'.succ)
                            nB sN₁ nB (sB + 5 + (k + 2) + (k + 1)) 0 hp hp
                            (fun i => (hs31 i).elim (fun h => Or.inl (by rw [hsN₁]; omega)) (fun h => Or.inr (by
                              have := hsp_rec1' j'.succ; rw [h_t1_succ] at this; rw [hsN₁]; omega)))
                            (Or.inr (by
                              have := hiv1_span j'.succ; have := hsp_rec1' j'.succ
                              rw [h_t1_succ] at this; omega))
                            (fun i => (hm_hs i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by
                              have := le_finMaxNat (fun r => pv1StrSpan (argsR r).toFunc) j'.succ
                              rw [h_r_succ] at this; omega)))
                            (Or.inr (by
                              have := hivR_span j'.succ
                              have := le_finMaxNat (fun r => pv1StrSpan (argsR r).toFunc) j'.succ
                              rw [h_r_succ] at this; omega))
                            (hiv1_mem j'.succ) (hivR_mem j'.succ)
                            fun _ => v1_s0_from_ctx (pre := []) (fun _ m0 => False.elim (List.not_mem_nil m0))
                              fun _ _ _ => by simp only [sat_binEqForm, decide_eq_true_eq]
              | succ j =>
                  have h_s_succ : pv1StrSpan (argsS j.succ.succ).toFunc = pv1StrSpan (ys j).toFunc := rfl
                  have h_t1_s : pv1StrSpan (argsT1 j.succ).toFunc = pv1StrSpan (ys j).toFunc := rfl
                  exact v1_pv1FuncEval_unique_args (ys j).toFunc sMap sMap (iv₁ j.succ) (ivS j.succ.succ)
                    nB sN₁ nB (sB + 5 + (k + 2)) 0 hp hp
                    (fun r => (hs31 r).elim (fun h => Or.inl (by rw [hsN₁]; omega)) (fun h => Or.inr (by
                      have := hsp_rec1' j.succ; rw [h_t1_s] at this; rw [hsN₁]; omega)))
                    (Or.inr (by
                      have := hiv1_span j.succ; have := hsp_rec1' j.succ
                      rw [h_t1_s] at this; omega))
                    (fun r => (hm_hs r).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by
                      have := le_finMaxNat (fun r : Fin (k + 2) => pv1StrSpan (argsS r).toFunc) j.succ.succ
                      rw [h_s_succ] at this; omega)))
                    (Or.inr (by
                      have := hivS_span j.succ.succ
                      have := le_finMaxNat (fun r : Fin (k + 2) => pv1StrSpan (argsS r).toFunc) j.succ.succ
                      rw [h_s_succ] at this; omega))
                    (hiv1_mem j.succ) (hivS_mem j.succ.succ)
                    fun _ => v1_s0_from_ctx (pre := []) (fun _ m0 => False.elim (List.not_mem_nil m0)) fun _ _ _ => by
                      simp only [sat_binEqForm, decide_eq_true_eq])) ?_
  exact v1_s0_from_ctx (pre := [binEqForm zst Za 0, binEqForm zbnd Zb 0,
      binMinForm Za Zb W₂ nB, binMinForm zst zbnd W₁ nB])
    (fun g mg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mg
      rcases mg with rfl | rfl | rfl | rfl
      · exact List.mem_cons_self
      · exact List.Mem.tail _ List.mem_cons_self
      · exact List.Mem.tail _ (List.Mem.tail _ h_min2)
      · exact List.Mem.tail _ (List.Mem.tail _ h_min1))
    fun ρ σ hall => by
      have hst := hall _ List.mem_cons_self
      have hbd := hall _ (List.Mem.tail _ List.mem_cons_self)
      have hm2 := hall _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
      have hm1 := hall _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
      rw [sat_binEqForm, decide_eq_true_eq] at hst hbd
      rw [sat_binMinForm', decide_eq_true_eq] at hm1 hm2
      rw [sat_binEqForm, decide_eq_true_eq]
      omega

private theorem v1_pv1EqAx_lrnStep_rhs {k ctx : Nat} (base : PV1Func false k)
    (step0 step1 : PV1Func false (k + 2)) (bound : PV1Func false (k + 1))
    (stepF : PV1Func false (k + 2))
    (x : PV1Term false ctx) (ys : Fin k → PV1Term false ctx)
    (sMap : Fin ctx → Nat) (nB sB sN₁ : Nat)
    (iv₁ : Fin (k + 1) → Nat) (W₁ W₂ zhx zrec zbnd zst : Nat)
    {Γ Δ : List SOForm} (hp : 0 < nB)
    (hsN₁ : sN₁ = sB + 2 + (k + 1))
    (hs31 : ∀ i, sMap i < sB + 2 ∨
      sB + 2 + pv1StrSpan (PV1Term.app (.lrn base step0 step1 bound) (Fin.cases x ys)).toFunc ≤ sMap i)
    (hs32 : ∀ i, sMap i < sB + 2 ∨
      sB + 2 + pv1StrSpan (minTerm (.app stepF (Fin.cases x (Fin.cases
        (.app (.lrn base step0 step1 bound) (Fin.cases (halfTerm x) ys)) ys)))
        (.app bound (Fin.cases x ys))).toFunc ≤ sMap i)
    (hiv1 : ∀ i : Fin (k + 1), sN₁ + max (pv1StrSpan (.lrn base step0 step1 bound))
      (finMaxNat fun r : Fin (k + 1) => pv1StrSpan ((Fin.cases x ys : Fin (k + 1) → _) r).toFunc) < iv₁ i)
    (hW1_t2 : sB + 2 + pv1StrSpan (minTerm (.app stepF (Fin.cases x (Fin.cases
      (.app (.lrn base step0 step1 bound) (Fin.cases (halfTerm x) ys)) ys)))
      (.app bound (Fin.cases x ys))).toFunc < W₁)
    (hW12 : W₁ < W₂)
    (hzhx_bnd : sN₁ + pv1StrSpan (.lrn base step0 step1 bound) < zhx)
    (hzrec_bnd : sN₁ + pv1StrSpan (.lrn base step0 step1 bound) < zrec)
    (hzbnd_bnd : sN₁ + 8 + pv1StrSpan bound < zbnd)
    (hzst_bnd : sN₁ + 8 + pv1StrSpan stepF < zst)
    (hsp_step : 8 + pv1StrSpan stepF ≤ pv1StrSpan (.lrn base step0 step1 bound))
    (hsp_bnd : 8 + pv1StrSpan bound ≤ pv1StrSpan (.lrn base step0 step1 bound))
    (h_min_mem : .s0 (binMinForm zst zbnd W₁ nB) ∈ Γ)
    (ht2_mem : pv1FuncEval (minTerm (.app stepF (Fin.cases x (Fin.cases
      (.app (.lrn base step0 step1 bound) (Fin.cases (halfTerm x) ys)) ys)))
      (.app bound (Fin.cases x ys))).toFunc sMap W₂ nB (sB + 2) ∈ Γ)
    (hiv1_mem : ∀ j : Fin (k + 1),
      pv1FuncEval ((Fin.cases x ys : Fin (k + 1) → PV1Term false ctx) j).toFunc sMap (iv₁ j) nB sN₁ ∈ Γ)
    (hhx_mem : pv1FuncEval .half (fun _ => iv₁ 0) zhx nB sN₁ ∈ Γ)
    (hrec_mem : pv1FuncEval (.lrn base step0 step1 bound) (Fin.cases zhx fun j => iv₁ j.succ) zrec nB sN₁ ∈ Γ)
    (hbnd_mem : pv1FuncEval bound iv₁ zbnd nB (sN₁ + 8) ∈ Γ)
    (hst_mem : pv1FuncEval stepF (Fin.cases (iv₁ 0) (Fin.cases zrec fun j => iv₁ j.succ)) zst nB (sN₁ + 8) ∈ Γ) :
    V1SOProof Γ (.s0 (binEqForm W₁ W₂ nB) :: Δ) := by
  let argsT1 : Fin (k + 1) → PV1Term false ctx := Fin.cases x ys
  let argsR : Fin (k + 1) → PV1Term false ctx := Fin.cases (halfTerm x) ys
  let argsS : Fin (k + 2) → PV1Term false ctx :=
    Fin.cases x (Fin.cases (.app (.lrn base step0 step1 bound) argsR) ys)
  let aT : PV1Term false ctx := .app stepF argsS
  let bT : PV1Term false ctx := .app bound argsT1
  have hsp_a : (k + 2) + max (pv1StrSpan stepF)
      (finMaxNat fun r : Fin (k + 2) => pv1StrSpan (argsS r).toFunc) ≤ pv1StrSpan aT.toFunc :=
    Nat.le_refl _
  have hsp_b : (k + 1) + max (pv1StrSpan bound)
      (finMaxNat fun r : Fin (k + 1) => pv1StrSpan (argsT1 r).toFunc) ≤ pv1StrSpan bT.toFunc :=
    Nat.le_refl _
  have hsp_a_head : pv1StrSpan stepF ≤ pv1StrSpan aT.toFunc := by
    have h0 := Nat.le_max_left (pv1StrSpan stepF)
      (finMaxNat fun r : Fin (k + 2) => pv1StrSpan (argsS r).toFunc)
    omega
  have hsp_b_head : pv1StrSpan bound ≤ pv1StrSpan bT.toFunc := by
    have h0 := Nat.le_max_left (pv1StrSpan bound)
      (finMaxNat fun r : Fin (k + 1) => pv1StrSpan (argsT1 r).toFunc)
    omega
  have hiv1_ge : ∀ i : Fin (k + 1), sN₁ + pv1StrSpan (.lrn base step0 step1 bound) ≤ iv₁ i := fun i => by
    have h0 := Nat.le_max_left (pv1StrSpan (.lrn base step0 step1 bound))
      (finMaxNat fun r : Fin (k + 1) => pv1StrSpan ((Fin.cases x ys : Fin (k + 1) → _) r).toFunc)
    have h1 := hiv1 i
    omega
  have hiv1_disj : ∀ i : Fin (k + 1),
      iv₁ i < sN₁ ∨ sN₁ + pv1StrSpan (.lrn base step0 step1 bound) ≤ iv₁ i :=
    fun i => Or.inr (hiv1_ge i)
  have hm_hs : ∀ i, sMap i < sB + 2 ∨ sB + 2 + pv1StrSpan (minTerm aT bT).toFunc ≤ sMap i := hs32
  have hW1_min : sB + 2 + pv1StrSpan (minTerm aT bT).toFunc < W₁ := hW1_t2
  have ht2_m : pv1FuncEval (minTerm aT bT).toFunc sMap W₂ nB (sB + 2) ∈ Γ := ht2_mem
  have h_min_eq : 3 + max (pv1StrSpan aT.toFunc) (pv1StrSpan bT.toFunc) ≤
      pv1StrSpan (minTerm aT bT).toFunc := by
    have h1 : pv1StrSpan aT.toFunc ≤
        finMaxNat fun r => pv1StrSpan (vec3 (PV1Term.app .leB (vec2 aT bT)) aT bT r).toFunc :=
      le_finMaxNat (fun r => pv1StrSpan (vec3 (PV1Term.app .leB (vec2 aT bT)) aT bT r).toFunc) 1
    have h2 : pv1StrSpan bT.toFunc ≤
        finMaxNat fun r => pv1StrSpan (vec3 (PV1Term.app .leB (vec2 aT bT)) aT bT r).toFunc :=
      le_finMaxNat (fun r => pv1StrSpan (vec3 (PV1Term.app .leB (vec2 aT bT)) aT bT r).toFunc) 2
    have hm : max (pv1StrSpan aT.toFunc) (pv1StrSpan bT.toFunc) ≤
        finMaxNat fun r => pv1StrSpan (vec3 (PV1Term.app .leB (vec2 aT bT)) aT bT r).toFunc :=
      Nat.max_le.mpr ⟨h1, h2⟩
    have hsp : pv1StrSpan (minTerm aT bT).toFunc = 3 + max 0
        (finMaxNat fun r => pv1StrSpan (vec3 (PV1Term.app .leB (vec2 aT bT)) aT bT r).toFunc) := rfl
    omega
  have hsp_rec1 : (k + 1) + pv1StrSpan (argsR 0).toFunc ≤ pv1StrSpan (argsS 1).toFunc := by
    have h1 := le_finMaxNat (fun r : Fin (k + 1) => pv1StrSpan (argsR r).toFunc) 0
    have hsp : pv1StrSpan (argsS 1).toFunc = (k + 1) + max (pv1StrSpan (.lrn base step0 step1 bound))
        (finMaxNat fun r : Fin (k + 1) => pv1StrSpan (argsR r).toFunc) := rfl
    omega
  have hsp_rhx : 1 + pv1StrSpan x.toFunc ≤ pv1StrSpan (argsR 0).toFunc := by
    have h1 : pv1StrSpan x.toFunc ≤ finMaxNat fun _ : Fin 1 => pv1StrSpan x.toFunc :=
      le_finMaxNat (fun _ : Fin 1 => pv1StrSpan x.toFunc) 0
    have hsp : pv1StrSpan (argsR 0).toFunc =
        1 + max 0 (finMaxNat fun _ : Fin 1 => pv1StrSpan x.toFunc) := rfl
    omega
  have hsp_s1 : (k + 2) + pv1StrSpan (argsS 1).toFunc ≤ pv1StrSpan aT.toFunc := by
    have h1 := le_finMaxNat (fun r : Fin (k + 2) => pv1StrSpan (argsS r).toFunc) 1
    have h0 := Nat.le_max_right (pv1StrSpan stepF)
      (finMaxNat fun r : Fin (k + 2) => pv1StrSpan (argsS r).toFunc)
    omega
  have h_half_sp : pv1StrSpan (PV1Func.half (b := false)) = 0 := rfl
  have h_app_s1 : pv1StrSpan (argsS 1).toFunc = (k + 1) + max (pv1StrSpan (.lrn base step0 step1 bound))
      (finMaxNat fun r : Fin (k + 1) => pv1StrSpan (argsR r).toFunc) := rfl
  have h_app_r0 : pv1StrSpan (argsR 0).toFunc =
      1 + max 0 (finMaxNat fun _ : Fin 1 => pv1StrSpan x.toFunc) := rfl
  have h_lrn_argsR : pv1StrSpan (.lrn base step0 step1 bound) ≤
      pv1StrSpan (argsS 1).toFunc := by
    have h0 := Nat.le_max_left (pv1StrSpan (.lrn base step0 step1 bound))
      (finMaxNat fun r : Fin (k + 1) => pv1StrSpan (argsR r).toFunc)
    omega
  have h_argsR_fin : (finMaxNat fun r : Fin (k + 1) => pv1StrSpan (argsR r).toFunc) ≤
      pv1StrSpan (argsS 1).toFunc := by
    have h0 := Nat.le_max_right (pv1StrSpan (.lrn base step0 step1 bound))
      (finMaxNat fun r : Fin (k + 1) => pv1StrSpan (argsR r).toFunc)
    omega
  have hm_a : pv1StrSpan aT.toFunc ≤ max (pv1StrSpan aT.toFunc) (pv1StrSpan bT.toFunc) :=
    Nat.le_max_left _ _
  have hm_b : pv1StrSpan bT.toFunc ≤ max (pv1StrSpan aT.toFunc) (pv1StrSpan bT.toFunc) :=
    Nat.le_max_right _ _
  refine v1_pv1Eval_minTerm_elim aT bT sMap W₂ nB (sB + 2) zst hp hm_hs (Or.inr (by omega))
    ht2_m fun Za Zb hZa hZb => ?_
  have hZa_b' : sB + 5 + (k + 2) + pv1StrSpan stepF < Za := by omega
  have hZb_b' : sB + 5 + (k + 1) + pv1StrSpan bound < Zb := by omega
  refine v1_pv1Eval_app_elim bound argsT1 sMap Zb nB (sB + 5) (max Za Zb)
    (fun i => (hm_hs i).elim (fun h => Or.inl (by omega))
      (fun h => Or.inr (by change sB + 5 + pv1StrSpan bT.toFunc ≤ sMap i; omega)))
    (Or.inr (by
      have := Nat.le_max_right zst (sB + 2 + 5 + max (pv1StrSpan aT.toFunc) (pv1StrSpan bT.toFunc))
      change sB + 5 + pv1StrSpan bT.toFunc ≤ Zb; omega))
    (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)) fun ivB hivB _ => ?_
  refine v1_pv1Eval_app_elim stepF argsS sMap Za nB (sB + 5) (max Za Zb)
    (fun i => (hm_hs i).elim (fun h => Or.inl (by omega))
      (fun h => Or.inr (by change sB + 5 + pv1StrSpan aT.toFunc ≤ sMap i; omega)))
    (Or.inr (by
      have := Nat.le_max_right zst (sB + 2 + 5 + max (pv1StrSpan aT.toFunc) (pv1StrSpan bT.toFunc))
      change sB + 5 + pv1StrSpan aT.toFunc ≤ Za; omega))
    (List.Mem.tail _ (List.mem_append_right _ (List.Mem.tail _ List.mem_cons_self)))
    fun ivS hivS _ => ?_
  have hs1_le_S : pv1StrSpan (argsS 1).toFunc ≤
      finMaxNat fun r : Fin (k + 2) => pv1StrSpan (argsS r).toFunc :=
    le_finMaxNat (fun r : Fin (k + 2) => pv1StrSpan (argsS r).toFunc) 1
  have hivS1_bnd : sB + 5 + (k + 2) + pv1StrSpan (argsS 1).toFunc ≤ ivS 1 := by
    have h1 := hivS 1
    have h2 := Nat.le_max_right (pv1StrSpan stepF)
      (finMaxNat fun r : Fin (k + 2) => pv1StrSpan (argsS r).toFunc)
    have h3 := Nat.le_max_right (max Za Zb)
      (sB + 5 + (k + 2) + max (pv1StrSpan stepF)
        (finMaxNat fun r : Fin (k + 2) => pv1StrSpan (argsS r).toFunc))
    omega
  refine v1_pv1Eval_app_elim (.lrn base step0 step1 bound) argsR sMap (ivS 1) nB
    (sB + 5 + (k + 2)) (ivS 1)
    (fun i => (hm_hs i).elim (fun h => Or.inl (by omega))
      (fun h => Or.inr (by change sB + 5 + (k + 2) + pv1StrSpan (argsS 1).toFunc ≤ sMap i; omega)))
    (Or.inr hivS1_bnd)
    (List.Mem.tail _ (mem_app_arg (args := argsS) (sN := sB + 5) 1))
    fun ivR hivR _ => ?_
  have hr0_le_R : pv1StrSpan (argsR 0).toFunc ≤
      finMaxNat fun r : Fin (k + 1) => pv1StrSpan (argsR r).toFunc :=
    le_finMaxNat (fun r : Fin (k + 1) => pv1StrSpan (argsR r).toFunc) 0
  have hivR0_bnd : sB + 5 + (k + 2) + (k + 1) + pv1StrSpan (argsR 0).toFunc ≤ ivR 0 := by
    have h1 := hivR 0
    have h2 := Nat.le_max_right (pv1StrSpan (.lrn base step0 step1 bound))
      (finMaxNat fun r : Fin (k + 1) => pv1StrSpan (argsR r).toFunc)
    have h3 := Nat.le_max_right (ivS 1)
      (sB + 5 + (k + 2) + (k + 1) + max (pv1StrSpan (.lrn base step0 step1 bound))
        (finMaxNat fun r : Fin (k + 1) => pv1StrSpan (argsR r).toFunc))
    omega
  refine v1_pv1Eval_app_elim .half (fun _ => x) sMap (ivR 0) nB (sB + 5 + (k + 2) + (k + 1)) (ivR 0)
    (fun i => (hm_hs i).elim (fun h => Or.inl (by omega))
      (fun h => Or.inr (by change sB + 5 + (k + 2) + (k + 1) + pv1StrSpan (argsR 0).toFunc ≤ sMap i; omega)))
    (Or.inr hivR0_bnd)
    (List.Mem.tail _ (mem_app_arg (args := argsR) (sN := sB + 5 + (k + 2)) 0))
    fun ivH hivH _ => ?_
  have hivB' : ∀ i, sB + 5 + (k + 1) + max (pv1StrSpan bound)
      (finMaxNat fun r : Fin (k + 1) => pv1StrSpan ((Fin.cases x ys : Fin (k + 1) → _) r).toFunc) < ivB i :=
    fun i => Nat.lt_of_le_of_lt (Nat.le_max_right _ _) (hivB i)
  have hivS' : ∀ i, sB + 5 + (k + 2) + max (pv1StrSpan stepF)
      (finMaxNat fun r : Fin (k + 2) => pv1StrSpan ((Fin.cases x (Fin.cases
        (.app (.lrn base step0 step1 bound) (Fin.cases (halfTerm x) ys)) ys) : Fin (k + 2) → _) r).toFunc) < ivS i :=
    fun i => Nat.lt_of_le_of_lt (Nat.le_max_right _ _) (hivS i)
  have hivR' : ∀ i, sB + 5 + (k + 2) + (k + 1) + max (pv1StrSpan (.lrn base step0 step1 bound))
      (finMaxNat fun r : Fin (k + 1) =>
        pv1StrSpan ((Fin.cases (halfTerm x) ys : Fin (k + 1) → _) r).toFunc) < ivR i :=
    fun i => Nat.lt_of_le_of_lt (Nat.le_max_right _ _) (hivR i)
  have hivH' : ∀ i : Fin 1, sB + 5 + (k + 2) + (k + 1) + 1 + max (pv1StrSpan (PV1Func.half (b := false)))
      (finMaxNat fun _ : Fin 1 => pv1StrSpan x.toFunc) < ivH i := fun i => by
    have h := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) (hivH i)
    simpa [halfTerm, PV1Term.toFunc] using h
  exact v1_pv1EqAx_lrnStep_finish base step0 step1 bound stepF x ys sMap nB sB sN₁ iv₁ W₁ W₂
    zhx zrec zbnd zst Za Zb ivB ivS ivR ivH hp hsN₁ hs31 hs32 hiv1 hiv1_disj
    hivB' hivS' hivR' hivH' hzhx_bnd hzrec_bnd hzbnd_bnd hzst_bnd hsp_step hsp_bnd hZa_b' hZb_b'
    (mem_ca4 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ h_min_mem))))
    (mem_ca4 List.mem_cons_self)
    (fun j => mem_ca4 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (hiv1_mem j)))))
    (mem_ca4 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hhx_mem))))
    (mem_ca4 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hrec_mem))))
    (mem_ca4 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hbnd_mem))))
    (mem_ca4 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hst_mem))))
    (mem_ca3 List.mem_cons_self)
    (fun j => mem_ca3 (List.Mem.tail _ (mem_app_arg (args := argsT1) (sN := sB + 5) j)))
    (mem_ca2 List.mem_cons_self)
    (fun j => mem_ca2 (List.Mem.tail _ (mem_app_arg (args := argsS) (sN := sB + 5) j)))
    (mem_ca1 List.mem_cons_self)
    (fun j => mem_ca1 (List.Mem.tail _ (mem_app_arg (args := argsR) (sN := sB + 5 + (k + 2)) j)))
    List.mem_cons_self
    (List.Mem.tail _ (mem_app_arg (args := fun _ : Fin 1 => x) (sN := sB + 5 + (k + 2) + (k + 1)) 0))

private theorem v1_pv1EqAx_lrnStep_tail {k ctx : Nat} (isOdd : Bool) (base : PV1Func false k)
    (step0 step1 : PV1Func false (k + 2)) (bound : PV1Func false (k + 1))
    (stepF : PV1Func false (k + 2)) (h_stepF : stepF = if isOdd then step1 else step0)
    (x : PV1Term false ctx) (ys : Fin k → PV1Term false ctx)
    (sMap : Fin ctx → Nat) (nB sB sN₁ : Nat) (iv₁ : Fin (k + 1) → Nat) (W₁ W₂ : Nat)
    {Γ₀ Δ : List SOForm} (hp : 0 < nB)
    (hsN₁ : sN₁ = sB + 2 + (k + 1))
    (hs31 : ∀ i, sMap i < sB + 2 ∨
      sB + 2 + pv1StrSpan (PV1Term.app (.lrn base step0 step1 bound) (Fin.cases x ys)).toFunc ≤ sMap i)
    (hs32 : ∀ i, sMap i < sB + 2 ∨
      sB + 2 + pv1StrSpan (minTerm (.app stepF (Fin.cases x (Fin.cases
        (.app (.lrn base step0 step1 bound) (Fin.cases (halfTerm x) ys)) ys)))
        (.app bound (Fin.cases x ys))).toFunc ≤ sMap i)
    (hiv1_sN₁ : ∀ i : Fin (k + 1), sN₁ + max (pv1StrSpan (.lrn base step0 step1 bound))
      (finMaxNat fun r : Fin (k + 1) => pv1StrSpan ((Fin.cases x ys : Fin (k + 1) → _) r).toFunc) < iv₁ i)
    (hW1_lrn : sN₁ + pv1StrSpan (.lrn base step0 step1 bound) ≤ W₁)
    (hW1_t2 : sB + 2 + pv1StrSpan (minTerm (.app stepF (Fin.cases x (Fin.cases
      (.app (.lrn base step0 step1 bound) (Fin.cases (halfTerm x) ys)) ys)))
      (.app bound (Fin.cases x ys))).toFunc < W₁)
    (hW12 : W₁ < W₂) (hW2_iv : W₂ < iv₁ 0)
    (hsp_step : 8 + pv1StrSpan stepF ≤ pv1StrSpan (.lrn base step0 step1 bound))
    (hsp_bnd : 8 + pv1StrSpan bound ≤ pv1StrSpan (.lrn base step0 step1 bound))
    (h_negZ : .s0 (.neg (binZeroForm (iv₁ 0) nB)) ∈ Γ₀)
    (h_par : .s0 (if isOdd then .mem .zero (iv₁ 0) else .neg (.mem .zero (iv₁ 0))) ∈ Γ₀)
    (h_lrn1 : pv1FuncEval (.lrn base step0 step1 bound) iv₁ W₁ nB sN₁ ∈ Γ₀)
    (h_t2 : pv1FuncEval (minTerm (.app stepF (Fin.cases x (Fin.cases
      (.app (.lrn base step0 step1 bound) (Fin.cases (halfTerm x) ys)) ys)))
      (.app bound (Fin.cases x ys))).toFunc sMap W₂ nB (sB + 2) ∈ Γ₀)
    (h_iv1 : ∀ j : Fin (k + 1),
      pv1FuncEval ((Fin.cases x ys : Fin (k + 1) → PV1Term false ctx) j).toFunc sMap (iv₁ j) nB sN₁ ∈ Γ₀) :
    V1SOProof Γ₀ (.s0 (binEqForm W₁ W₂ nB) :: Δ) := by
  subst h_stepF
  let argsT1 : Fin (k + 1) → PV1Term false ctx := Fin.cases x ys
  have hiv1_ge : ∀ i : Fin (k + 1), sN₁ + pv1StrSpan (.lrn base step0 step1 bound) ≤ iv₁ i := fun i => by
    have h0 := Nat.le_max_left (pv1StrSpan (.lrn base step0 step1 bound))
      (finMaxNat fun r : Fin (k + 1) => pv1StrSpan (argsT1 r).toFunc)
    have h1 := hiv1_sN₁ i
    omega
  have hiv1_disj : ∀ i : Fin (k + 1), iv₁ i < sN₁ ∨ sN₁ + pv1StrSpan (.lrn base step0 step1 bound) ≤ iv₁ i :=
    fun i => Or.inr (hiv1_ge i)
  refine v1_pv1FuncEval_intro_fresh .half (fun _ => iv₁ 0) nB sN₁
    (sN₁ + pv1StrSpan (.lrn base step0 step1 bound)) hp
    (fun _ => Or.inr (by have := hiv1_ge 0; dsimp [pv1StrSpan]; omega)) fun zhx hzhx => ?_
  have hzhx_bnd : sN₁ + pv1StrSpan (.lrn base step0 step1 bound) < zhx :=
    Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hzhx
  refine v1_pv1FuncEval_intro_fresh (.lrn base step0 step1 bound)
    (Fin.cases zhx fun j => iv₁ j.succ) nB sN₁ 0 hp
    (fun i => by
      cases i using Fin.cases with
      | zero => exact Or.inr (by dsimp [Fin.cases_zero]; exact Nat.le_of_lt hzhx_bnd)
      | succ j => exact hiv1_disj j.succ)
    fun zrec hzrec => ?_
  have hzrec_bnd : sN₁ + pv1StrSpan (.lrn base step0 step1 bound) < zrec :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right 0 _)) hzrec
  refine v1_pv1FuncEval_intro_fresh bound iv₁ nB (sN₁ + 8) 0 hp
    (fun i => Or.inr (by have := hiv1_ge i; omega))
    fun zbnd hzbnd => ?_
  have hzbnd_bnd : sN₁ + 8 + pv1StrSpan bound < zbnd :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right 0 _)) hzbnd
  refine v1_pv1FuncEval_intro_fresh (if isOdd then step1 else step0)
    (Fin.cases (iv₁ 0) (Fin.cases zrec fun j => iv₁ j.succ))
    nB (sN₁ + 8) 0 hp
    (fun i => by
      cases i using Fin.cases with
      | zero => dsimp only [Fin.cases_zero]; exact Or.inr (by have := hiv1_ge 0; omega)
      | succ i' =>
          dsimp only [Fin.cases_succ]
          cases i' using Fin.cases with
          | zero => dsimp only [Fin.cases_zero]; exact Or.inr (by omega)
          | succ j => dsimp only [Fin.cases_succ]; exact Or.inr (by have := hiv1_ge j.succ; omega))
    fun zst hzst => ?_
  have hzst_bnd : sN₁ + 8 + pv1StrSpan (if isOdd then step1 else step0) < zst :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right 0 _)) hzst
  refine v1_cut1L (.s0 (binMinForm zst zbnd W₁ nB))
    (v1_pv1Eval_lrnStep base step0 step1 bound isOdd iv₁ zhx zrec zbnd zst W₁ nB sN₁ hp
      hiv1_disj (Or.inr hW1_lrn)
      (Or.inr (Nat.le_of_lt hzhx_bnd)) (Or.inr (Nat.le_of_lt hzrec_bnd))
      (Or.inr (Nat.le_of_lt hzbnd_bnd)) (Or.inr (Nat.le_of_lt hzst_bnd))
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ h_lrn1))))
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ h_negZ))))
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ h_par))))
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
      (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
      (List.Mem.tail _ List.mem_cons_self)
      List.mem_cons_self)
    (v1_pv1EqAx_lrnStep_rhs base step0 step1 bound (if isOdd then step1 else step0) x ys sMap nB sB
      sN₁ iv₁ W₁ W₂ zhx zrec zbnd zst hp hsN₁ hs31 hs32 hiv1_sN₁ hW1_t2 hW12 hzhx_bnd hzrec_bnd
      hzbnd_bnd hzst_bnd hsp_step hsp_bnd
      List.mem_cons_self
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ h_t2)))))
      (fun j => List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (h_iv1 j))))))
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
      (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
      (List.Mem.tail _ List.mem_cons_self))

private theorem v1_pv1EqAx_lrnStep {k ctx : Nat} (isOdd : Bool) (base : PV1Func false k)
    (step0 step1 : PV1Func false (k + 2)) (bound : PV1Func false (k + 1))
    (x : PV1Term false ctx) (ys : Fin k → PV1Term false ctx)
    (sMap : Fin ctx → Nat) (nB sB : Nat) {Γ Δ : List SOForm} (hp : 0 < nB)
    (hs : ∀ i, sMap i < sB ∨ sB + rsuvStrSpan (.impl (.conj (.neg (.eq x zeroTerm))
      (if isOdd then .neg (.eq x (s0Term (halfTerm x))) else .eq x (s0Term (halfTerm x))))
      (.eq (.app (.lrn base step0 step1 bound) (Fin.cases x ys))
        (minTerm (.app (if isOdd then step1 else step0) (Fin.cases x (Fin.cases
          (.app (.lrn base step0 step1 bound) (Fin.cases (halfTerm x) ys)) ys)))
          (.app bound (Fin.cases x ys))))) ≤ sMap i) :
    V1SOProof Γ (rsuvBussAux true sMap nB sB (.impl (.conj (.neg (.eq x zeroTerm))
      (if isOdd then .neg (.eq x (s0Term (halfTerm x))) else .eq x (s0Term (halfTerm x))))
      (.eq (.app (.lrn base step0 step1 bound) (Fin.cases x ys))
        (minTerm (.app (if isOdd then step1 else step0) (Fin.cases x (Fin.cases
          (.app (.lrn base step0 step1 bound) (Fin.cases (halfTerm x) ys)) ys)))
          (.app bound (Fin.cases x ys))))) :: Δ) := by
  let stepF := if isOdd then step1 else step0
  let condP : BussForm ctx := if isOdd then .neg (.eq x (s0Term (halfTerm x))) else .eq x (s0Term (halfTerm x))
  let prem : BussForm ctx := .conj (.neg (.eq x zeroTerm)) condP
  let t₁ : PV1Term false ctx := .app (.lrn base step0 step1 bound) (Fin.cases x ys)
  let t₂ : PV1Term false ctx := minTerm (.app stepF (Fin.cases x (Fin.cases
    (.app (.lrn base step0 step1 bound) (Fin.cases (halfTerm x) ys)) ys))) (.app bound (Fin.cases x ys))
  refine v1_rsuv_impl_intro prem (.eq t₁ t₂) sMap nB sB hp hs ?_
  have hsp_imp : rsuvStrSpan (.impl prem (.eq t₁ t₂)) =
      max (rsuvStrSpan prem) (rsuvStrSpan (.eq t₁ t₂)) := rfl
  have hsp_prem : rsuvStrSpan prem =
      max (rsuvStrSpan (.neg (.eq x zeroTerm))) (rsuvStrSpan condP) := rfl
  have hsp_p1 : rsuvStrSpan (.neg (.eq x zeroTerm)) =
      2 + max (pv1StrSpan x.toFunc) (pv1StrSpan (zeroTerm (ctx := ctx)).toFunc) := rfl
  have hsp_p2 : rsuvStrSpan condP =
      2 + max (pv1StrSpan x.toFunc) (pv1StrSpan (s0Term (halfTerm x)).toFunc) := by
    cases isOdd <;> rfl
  have hsp_eq : rsuvStrSpan (.eq t₁ t₂) = 2 + max (pv1StrSpan t₁.toFunc) (pv1StrSpan t₂.toFunc) := rfl
  have hs_p1 : ∀ i, sMap i < sB ∨
      sB + (2 + max (pv1StrSpan x.toFunc) (pv1StrSpan (zeroTerm (ctx := ctx)).toFunc)) ≤ sMap i :=
    hsp_p1 ▸ span_hsMap_mono (span_hsMap_mono (hsp_imp ▸ hs) (Nat.le_max_left _ _))
      (hsp_prem ▸ Nat.le_max_left _ _)
  have hs_p2 : ∀ i, sMap i < sB ∨
      sB + (2 + max (pv1StrSpan x.toFunc) (pv1StrSpan (s0Term (halfTerm x)).toFunc)) ≤ sMap i :=
    hsp_p2 ▸ span_hsMap_mono (span_hsMap_mono (hsp_imp ▸ hs) (Nat.le_max_left _ _))
      (hsp_prem ▸ Nat.le_max_right _ _)
  have hs_eq : ∀ i, sMap i < sB ∨
      sB + (2 + max (pv1StrSpan t₁.toFunc) (pv1StrSpan t₂.toFunc)) ≤ sMap i :=
    hsp_eq ▸ span_hsMap_mono (hsp_imp ▸ hs) (Nat.le_max_right _ _)
  have hat1 := atom_hsMap_of_span hs_p1
  have hat2 := atom_hsMap_of_span hs_p2
  have hat3 := atom_hsMap_of_span hs_eq
  have hs11 := hat1.1; have hs12 := hat1.2.1; have hz10 := hat1.2.2.1; have hz11 := hat1.2.2.2
  have hs21 := hat2.1; have hs22 := hat2.2.1
  have hs31 := hat3.1; have hs32 := hat3.2.1
  dsimp only [rsuvBussAux, ↓reduceIte]
  refine .andL ?_
  refine v1_rsuvAtom_elim false false x zeroTerm sMap nB sB 0 hz10 hz11 fun U₁ U₂ hU1 hU12 _ _ => ?_
  have hpol_c : rsuvBussAux true sMap nB sB condP = rsuvAtomAux (!isOdd) false x (s0Term (halfTerm x)) sMap nB sB := by
    cases isOdd <;> rfl
  refine V1SOProof.weaken (fun _ mg => (List.mem_cons.mp mg).elim
      (· ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
      fun m => (List.mem_cons.mp m).elim (· ▸ List.mem_cons_self)
        fun m1 => (List.mem_cons.mp m1).elim (· ▸ List.Mem.tail _ List.mem_cons_self)
          fun m2 => (List.mem_cons.mp m2).elim (· ▸ List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
            fun m3 => List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ m3))))
    (fun _ m => m) ?_
  rw [hpol_c]
  refine v1_rsuvAtom_elim (!isOdd) false x (s0Term (halfTerm x)) sMap nB sB U₂ hz10 hz11
    fun V₁ V₂ hV1 hV12 _ _ => ?_
  refine v1_rsuvAtom_intro true false t₁ t₂ sMap nB sB V₂ hp hs31 hs32 hz10 hz11
    fun W₁ W₂ hW1 hW12 _ _ => ?_
  simp only [↓reduceIte, Bool.false_eq_true]
  let argsT1 : Fin (k + 1) → PV1Term false ctx := Fin.cases x ys
  have hsp_t1 : (k + 1) + max (pv1StrSpan (.lrn base step0 step1 bound))
      (finMaxNat fun r : Fin (k + 1) => pv1StrSpan (argsT1 r).toFunc) ≤ pv1StrSpan t₁.toFunc :=
    Nat.le_refl _
  have hsp_s0 : 1 + max (pv1StrSpan (PV1Func.s0 (b := false)))
      (finMaxNat fun _ : Fin 1 => pv1StrSpan (halfTerm x).toFunc) ≤
      pv1StrSpan (s0Term (halfTerm x)).toFunc := by
    dsimp only [s0Term, PV1Term.toFunc, pv1StrSpan]; exact Nat.le_refl _
  have hsp_hx : 1 + max (pv1StrSpan (PV1Func.half (b := false)))
      (finMaxNat fun _ : Fin 1 => pv1StrSpan x.toFunc) ≤
      pv1StrSpan (halfTerm x).toFunc := by
    dsimp only [halfTerm, PV1Term.toFunc, pv1StrSpan]; exact Nat.le_refl _
  have h_s0_arg : pv1StrSpan (s0Term (halfTerm x)).toFunc =
      pv1StrSpan (PV1Term.app .s0 (fun _ => halfTerm x)).toFunc := rfl
  have h_hx_arg : pv1StrSpan (halfTerm x).toFunc =
      pv1StrSpan (PV1Term.app .half (fun _ => x)).toFunc := rfl
  have h_t1_arg : pv1StrSpan t₁.toFunc =
      pv1StrSpan (PV1Term.app (.lrn base step0 step1 bound) argsT1).toFunc := rfl
  have hm_x := Nat.le_max_left (pv1StrSpan x.toFunc) (pv1StrSpan (s0Term (halfTerm x)).toFunc)
  have hm_s0 := Nat.le_max_right (pv1StrSpan x.toFunc) (pv1StrSpan (s0Term (halfTerm x)).toFunc)
  have hm_z := Nat.le_max_right (pv1StrSpan x.toFunc) (pv1StrSpan (zeroTerm (ctx := ctx)).toFunc)
  have hm_xz := Nat.le_max_left (pv1StrSpan x.toFunc) (pv1StrSpan (zeroTerm (ctx := ctx)).toFunc)
  have hm_t1 := Nat.le_max_left (pv1StrSpan t₁.toFunc) (pv1StrSpan t₂.toFunc)
  have hm_t2 := Nat.le_max_right (pv1StrSpan t₁.toFunc) (pv1StrSpan t₂.toFunc)
  refine v1_cut1L (.s0 (binZeroForm U₂ nB))
    (V1SOProof.weaken (fun _ m => m) (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
        fun m0 => False.elim (List.not_mem_nil m0))
      (v1_pv1Eval_zeroTerm_s0 sMap U₂ nB (sB + 2) hs12 (Or.inr (by omega))
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))))))) ?_
  have hm_s0_1 := le_finMaxNat (fun _ : Fin 1 => pv1StrSpan (halfTerm x).toFunc) 0
  have hm_hx_1 := le_finMaxNat (fun _ : Fin 1 => pv1StrSpan x.toFunc) 0
  refine v1_pv1Eval_app_elim .s0 (fun _ => halfTerm x) sMap V₂ nB (sB + 2) W₂
    hs22 (Or.inr (by omega))
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ List.mem_cons_self)))))
    fun midS hmS _ => ?_
  refine v1_pv1Eval_app_elim .half (fun _ => x) sMap (midS 0) nB (sB + 3) (midS 0)
    (fun i => (hs22 i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
    (Or.inr (by have := hmS 0; omega))
    (List.Mem.tail _ (mem_app_arg (args := fun _ : Fin 1 => halfTerm x) 0))
    fun midH hmH _ => ?_
  refine v1_pv1Eval_app_elim (.lrn base step0 step1 bound) argsT1 sMap W₁ nB (sB + 2) (midH 0)
    hs31 (Or.inr (by omega))
    (mem_ca2 (List.Mem.tail _ List.mem_cons_self))
    fun iv₁ hiv1 hiv1_ne => ?_
  let sN₁ := sB + 2 + (k + 1)
  have hsN₁ : sN₁ = sB + 2 + (k + 1) := rfl
  have hle_iv0 := le_finMaxNat (fun r => pv1StrSpan (argsT1 r).toFunc) 0
  have hx_eq_iv0 : (argsT1 0).toFunc = x.toFunc := rfl
  have h_x_span : pv1StrSpan x.toFunc = pv1StrSpan (argsT1 0).toFunc := rfl
  have hiv1_ge : ∀ i : Fin (k + 1), sN₁ + pv1StrSpan (.lrn base step0 step1 bound) ≤ iv₁ i :=
    fun i => by have := hiv1 i; rw [hsN₁]; omega
  have hiv1_disj : ∀ i : Fin (k + 1), iv₁ i < sN₁ ∨ sN₁ + pv1StrSpan (.lrn base step0 step1 bound) ≤ iv₁ i :=
    fun i => Or.inr (hiv1_ge i)
  refine v1_cut1L (.s0 (binEqForm U₁ (iv₁ 0) 0))
    (v1_pv1FuncEval_unique_args x.toFunc sMap sMap U₁ (iv₁ 0) nB (sB + 2) nB sN₁ 0 hp hp
      hs11 (Or.inr (by omega))
      (fun i => (hs31 i).elim (fun h => Or.inl (by rw [hsN₁]; omega)) (fun h => Or.inr (by rw [hsN₁]; omega)))
      (Or.inr (by have := hiv1 0; rw [hsN₁]; omega))
      (mem_ca3 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))))))
      (by rw [← hx_eq_iv0, hsN₁]
          exact List.Mem.tail _ (mem_app_arg (args := argsT1) (mid := iv₁) (sN := sB + 2) 0))
      fun _ => v1_s0_from_ctx (pre := []) (fun _ m0 => False.elim (List.not_mem_nil m0)) fun _ _ _ => by
        simp only [sat_binEqForm, decide_eq_true_eq]) ?_
  refine v1_cut1L (.s0 (binEqForm V₁ (iv₁ 0) 0))
    (v1_pv1FuncEval_unique_args x.toFunc sMap sMap V₁ (iv₁ 0) nB (sB + 2) nB sN₁ 0 hp hp
      hs21 (Or.inr (by omega))
      (fun i => (hs31 i).elim (fun h => Or.inl (by rw [hsN₁]; omega)) (fun h => Or.inr (by rw [hsN₁]; omega)))
      (Or.inr (by have := hiv1 0; rw [hsN₁]; omega))
      (List.Mem.tail _ (mem_ca3 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ List.mem_cons_self))))))
      (by rw [← hx_eq_iv0, hsN₁]
          exact List.Mem.tail _ (List.Mem.tail _ (mem_app_arg (args := argsT1) (mid := iv₁) (sN := sB + 2) 0)))
      fun _ => v1_s0_from_ctx (pre := []) (fun _ m0 => False.elim (List.not_mem_nil m0)) fun _ _ _ => by
        simp only [sat_binEqForm, decide_eq_true_eq]) ?_
  refine v1_cut1L (.s0 (binEqForm (midH 0) (iv₁ 0) 0))
    (v1_pv1FuncEval_unique_args x.toFunc sMap sMap (midH 0) (iv₁ 0) nB (sB + 4) nB sN₁ 0 hp hp
      (fun i => (hs22 i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (Or.inr (by have := hmH 0; omega))
      (fun i => (hs31 i).elim (fun h => Or.inl (by rw [hsN₁]; omega)) (fun h => Or.inr (by rw [hsN₁]; omega)))
      (Or.inr (by have := hiv1 0; rw [hsN₁]; omega))
      (List.Mem.tail _ (List.Mem.tail _ (mem_ca1 (List.Mem.tail _
        (mem_app_arg (args := fun _ : Fin 1 => x) (mid := midH) (sN := sB + 3) 0)))))
      (by rw [← hx_eq_iv0, hsN₁]
          exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (mem_app_arg (args := argsT1) (mid := iv₁) (sN := sB + 2) 0))))
      fun _ => v1_s0_from_ctx (pre := []) (fun _ m0 => False.elim (List.not_mem_nil m0)) fun _ _ _ => by
        simp only [sat_binEqForm, decide_eq_true_eq]) ?_
  refine v1_cut1L (.s0 (.neg (binZeroForm (iv₁ 0) nB)))
    (v1_s0_from_ctx (pre := [binEqForm U₁ (iv₁ 0) 0, binZeroForm U₂ nB, .neg (binEqForm U₁ U₂ nB)])
      (fun g mg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mg
        rcases mg with rfl | rfl | rfl
        · exact List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)
        · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (mem_ca3 List.mem_cons_self)))
        · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (mem_ca3 (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
              (List.Mem.tail _ List.mem_cons_self))))))))))
      fun ρ σ hall => by
        have heq := hall _ List.mem_cons_self
        have hz := hall _ (List.Mem.tail _ List.mem_cons_self)
        have hne := hall _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
        rw [sat_binEqForm, decide_eq_true_eq] at heq
        rw [sat_binZeroForm, decide_eq_true_eq] at hz
        simp only [satSigmaB0, sat_binEqForm, Bool.not_eq_true', decide_eq_false_iff_not] at hne
        simp only [satSigmaB0, sat_binZeroForm, Bool.not_eq_true', decide_eq_false_iff_not]
        omega) ?_
  refine v1_cut1L (.s0 (if isOdd then .mem .zero (iv₁ 0) else .neg (.mem .zero (iv₁ 0))))
    (v1_s0_from_ctx (pre := [binEqForm (midH 0) (iv₁ 0) 0, binEqForm V₁ (iv₁ 0) 0,
        codeEqOutForm midH (.half (.cvar 0)) (midS 0) nB,
        codeEqOutForm midS (.s0 (.cvar 0)) V₂ nB,
        if !isOdd then binEqForm V₁ V₂ nB else .neg (binEqForm V₁ V₂ nB)])
      (fun g mg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mg
        rcases mg with rfl | rfl | rfl | rfl | rfl
        · exact List.Mem.tail _ List.mem_cons_self
        · exact List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)
        · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (mem_ca1 List.mem_cons_self))))
        · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (mem_ca2 List.mem_cons_self))))
        · cases isOdd <;> exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (mem_ca3 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))))))
      fun ρ σ hall => by
        have hhx := hall _ List.mem_cons_self
        have hv1 := hall _ (List.Mem.tail _ List.mem_cons_self)
        have hhalf := hall _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
        have hs0 := hall _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
        have hvc := hall _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          List.mem_cons_self))))
        rw [sat_binEqForm, decide_eq_true_eq] at hhx hv1
        rw [sat_codeEqOutForm_pub _ _ _ _ _ _ hp, decide_eq_true_eq] at hhalf hs0
        dsimp only [S11Code.eval] at hhalf hs0
        have hmem_iff : OracleCircuit.lookup (σ (iv₁ 0)) 0 = (binWordToNat (σ (iv₁ 0))).testBit 0 :=
          (testBit_binWordToNat (σ (iv₁ 0)) 0).symm
        cases isOdd with
        | false =>
            simp only [Bool.not_false, ↓reduceIte, sat_binEqForm, decide_eq_true_eq] at hvc
            simp only [Bool.false_eq_true, ↓reduceIte, satSigmaB0, Bool.not_eq_true']
            change OracleCircuit.lookup (σ (iv₁ 0)) 0 = false
            have hmod : binWordToNat (σ (iv₁ 0)) % 2 = 0 := by omega
            rw [hmem_iff, Nat.testBit_zero, hmod]; decide
        | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, satSigmaB0, sat_binEqForm,
              Bool.not_eq_true', decide_eq_false_iff_not] at hvc
            simp only [↓reduceIte, satSigmaB0]
            change OracleCircuit.lookup (σ (iv₁ 0)) 0 = true
            have hmod : binWordToNat (σ (iv₁ 0)) % 2 = 1 := by omega
            rw [hmem_iff, Nat.testBit_zero, hmod]; decide) ?_
  have hsp_step : 8 + pv1StrSpan stepF ≤ pv1StrSpan (.lrn base step0 step1 bound) := by
    have h1 := Nat.le_max_left (pv1StrSpan step0) (pv1StrSpan step1)
    have h2 := Nat.le_max_right (pv1StrSpan step0) (pv1StrSpan step1)
    have h3 := Nat.le_max_right (pv1StrSpan bound) (max (pv1StrSpan step0) (pv1StrSpan step1))
    have h4 := Nat.le_max_right (pv1StrSpan base)
      (max (pv1StrSpan bound) (max (pv1StrSpan step0) (pv1StrSpan step1)))
    cases isOdd <;> dsimp [stepF, pv1StrSpan] <;> omega
  have hsp_bnd : 8 + pv1StrSpan bound ≤ pv1StrSpan (.lrn base step0 step1 bound) := by
    have h1 := Nat.le_max_left (pv1StrSpan bound) (max (pv1StrSpan step0) (pv1StrSpan step1))
    have h2 := Nat.le_max_right (pv1StrSpan base)
      (max (pv1StrSpan bound) (max (pv1StrSpan step0) (pv1StrSpan step1)))
    dsimp [pv1StrSpan]; omega
  have hiv1_sN₁ : ∀ i : Fin (k + 1), sN₁ + max (pv1StrSpan (.lrn base step0 step1 bound))
      (finMaxNat fun r : Fin (k + 1) => pv1StrSpan ((Fin.cases x ys : Fin (k + 1) → _) r).toFunc) < iv₁ i :=
    fun i => by
      have h_iv := Nat.lt_of_le_of_lt (Nat.le_max_right (midH 0) _) (hiv1 i)
      rw [hsN₁]; exact h_iv
  have hW1_t2_lt : sB + 2 + pv1StrSpan (minTerm (.app stepF (Fin.cases x (Fin.cases
      (.app (.lrn base step0 step1 bound) (Fin.cases (halfTerm x) ys)) ys)))
      (.app bound (Fin.cases x ys))).toFunc < W₁ := by
    have h_w := Nat.lt_of_le_of_lt (Nat.le_max_right V₂ _) hW1
    change sB + 2 + pv1StrSpan t₂.toFunc < W₁
    omega
  have hW1_lrn_le : sN₁ + pv1StrSpan (.lrn base step0 step1 bound) ≤ W₁ := by
    have h_w := Nat.lt_of_le_of_lt (Nat.le_max_right V₂ _) hW1
    have h_l := Nat.le_max_left (pv1StrSpan (.lrn base step0 step1 bound))
      (finMaxNat fun r : Fin (k + 1) => pv1StrSpan (argsT1 r).toFunc)
    rw [hsN₁]; omega
  have hW2_iv0 : W₂ < iv₁ 0 := by
    have h_s := Nat.lt_of_le_of_lt (Nat.le_max_left W₂ _) (hmS 0)
    have h_h := Nat.lt_of_le_of_lt (Nat.le_max_left (midS 0) _) (hmH 0)
    have h_i := Nat.lt_of_le_of_lt (Nat.le_max_left (midH 0) _) (hiv1 0)
    omega
  exact v1_pv1EqAx_lrnStep_tail isOdd base step0 step1 bound stepF rfl x ys sMap nB sB sN₁ iv₁ W₁ W₂
    hp hsN₁ hs31 hs32 hiv1_sN₁ hW1_lrn_le hW1_t2_lt hW12 hW2_iv0 hsp_step hsp_bnd
    (List.Mem.tail _ List.mem_cons_self)
    List.mem_cons_self
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ List.mem_cons_self)))))
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (mem_ca3 (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))))))
    (fun j => List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (by rw [← hsN₁]; exact List.Mem.tail _ (mem_app_arg (args := argsT1) (mid := iv₁)
        (sN := sB + 2) j)))))))

private theorem v1_pv1EqAx_projAx {k ctx : Nat} (idx : Fin k) (args : Fin k → PV1Term false ctx)
    (sMap : Fin ctx → Nat) (nB sB : Nat) {Γ Δ : List SOForm} (hp : 0 < nB)
    (hs : ∀ i, sMap i < sB ∨ sB + rsuvStrSpan (.eq (.app (.proj idx) args) (args idx)) ≤ sMap i) :
    V1SOProof Γ (rsuvBussAux true sMap nB sB (.eq (.app (.proj idx) args) (args idx)) :: Δ) := by
  dsimp only [rsuvBussAux]
  have hat := atom_hsMap_of_span (t₁ := PV1Term.app (.proj idx) args) (t₂ := args idx) hs
  refine v1_rsuvAtom_intro true false (.app (.proj idx) args) (args idx) sMap nB sB 0
    hp hat.1 hat.2.1 hat.2.2.1 hat.2.2.2 fun W₁ W₂ hW1 hW12 _ _ => ?_
  simp only [↓reduceIte, Bool.false_eq_true]
  have hm1 := Nat.le_max_left (pv1StrSpan (PV1Term.app (.proj idx) args).toFunc)
    (pv1StrSpan (args idx).toFunc)
  have hm2 := Nat.le_max_right (pv1StrSpan (PV1Term.app (.proj idx) args).toFunc)
    (pv1StrSpan (args idx).toFunc)
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le idx.val) idx.isLt
  have hsp_p : k + max (pv1StrSpan (PV1Func.proj (b := false) idx))
      (finMaxNat fun r => pv1StrSpan (args r).toFunc) ≤
      pv1StrSpan (PV1Term.app (.proj idx) args).toFunc := by
    dsimp only [PV1Term.toFunc, pv1StrSpan]; exact Nat.le_refl _
  have hle_i := le_finMaxNat (fun r => pv1StrSpan (args r).toFunc) idx
  refine v1_pv1Eval_app_elim (.proj idx) args sMap W₁ nB (sB + 2) W₂
    hat.1 (Or.inr (by omega)) List.mem_cons_self fun mid hm _ => ?_
  refine v1_cut1L (.s0 (binEqForm (mid idx) W₂ 0))
    (v1_pv1FuncEval_unique_args (args idx).toFunc sMap sMap (mid idx) W₂ nB (sB + 2 + k) nB (sB + 2) 0
      hp hp (fun i => (hat.1 i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (Or.inr (by have := hm idx; omega)) hat.2.1 (Or.inr (by omega))
      (List.Mem.tail _ (mem_app_arg (args := args) idx))
      (List.Mem.tail _ (List.mem_append_right _ (List.Mem.tail _ List.mem_cons_self)))
      fun _ => v1_s0_from_ctx (pre := []) (fun _ m0 => False.elim (List.not_mem_nil m0)) fun _ _ _ => by
        simp only [sat_binEqForm, decide_eq_true_eq]) ?_
  exact v1_s0_from_ctx (pre := [binEqForm (mid idx) W₂ 0, binEqForm W₁ (mid idx) nB])
    (fun g mg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mg
      rcases mg with rfl | rfl
      · exact List.mem_cons_self
      · exact List.Mem.tail _ List.mem_cons_self)
    fun ρ σ hall => by
      have h2 := hall _ List.mem_cons_self
      have h1 := hall _ (List.Mem.tail _ List.mem_cons_self)
      rw [sat_binEqForm, decide_eq_true_eq] at h1 h2 ⊢; exact h1.trans h2

private theorem v1_pv1EqAx_lrnBase {k ctx : Nat} (base : PV1Func false k)
    (step0 step1 : PV1Func false (k + 2)) (bound : PV1Func false (k + 1))
    (ys : Fin k → PV1Term false ctx) (sMap : Fin ctx → Nat) (nB sB : Nat) {Γ Δ : List SOForm}
    (hp : 0 < nB)
    (hs : ∀ i, sMap i < sB ∨ sB + rsuvStrSpan (.eq (.app (.lrn base step0 step1 bound)
      (Fin.cases zeroTerm ys)) (.app base ys)) ≤ sMap i) :
    V1SOProof Γ (rsuvBussAux true sMap nB sB (.eq (.app (.lrn base step0 step1 bound)
      (Fin.cases zeroTerm ys)) (.app base ys)) :: Δ) := by
  dsimp only [rsuvBussAux]
  let argsL : Fin (k + 1) → PV1Term false ctx := Fin.cases zeroTerm ys
  have hat := atom_hsMap_of_span
    (t₁ := PV1Term.app (.lrn base step0 step1 bound) argsL)
    (t₂ := PV1Term.app base ys) hs
  refine v1_rsuvAtom_intro true false (PV1Term.app (.lrn base step0 step1 bound) argsL)
    (PV1Term.app base ys) sMap nB sB 0 hp hat.1 hat.2.1 hat.2.2.1 hat.2.2.2
    fun W₁ W₂ hW1 hW12 _ _ => ?_
  simp only [↓reduceIte, Bool.false_eq_true]
  have hm1 := Nat.le_max_left (pv1StrSpan (PV1Term.app (.lrn base step0 step1 bound) argsL).toFunc)
    (pv1StrSpan (PV1Term.app base ys).toFunc)
  have hm2 := Nat.le_max_right (pv1StrSpan (PV1Term.app (.lrn base step0 step1 bound) argsL).toFunc)
    (pv1StrSpan (PV1Term.app base ys).toFunc)
  have hsp_l : (k + 1) + max (pv1StrSpan (.lrn base step0 step1 bound))
      (finMaxNat fun r : Fin (k + 1) => pv1StrSpan (argsL r).toFunc) ≤
      pv1StrSpan (PV1Term.app (.lrn base step0 step1 bound) argsL).toFunc := Nat.le_refl _
  have hsp_b : k + max (pv1StrSpan base) (finMaxNat fun r : Fin k => pv1StrSpan (ys r).toFunc) ≤
      pv1StrSpan (PV1Term.app base ys).toFunc := by
    dsimp only [PV1Term.toFunc, pv1StrSpan]; exact Nat.le_refl _
  have hle_z := le_finMaxNat (fun r : Fin (k + 1) => pv1StrSpan (argsL r).toFunc) 0
  have hz_eq : pv1StrSpan (argsL 0).toFunc = pv1StrSpan (zeroTerm (ctx := ctx)).toFunc := rfl
  refine v1_pv1Eval_app_elim (.lrn base step0 step1 bound) argsL
    sMap W₁ nB (sB + 2) W₂ hat.1 (Or.inr (by omega)) List.mem_cons_self fun mid₁ hm1' _ => ?_
  refine v1_pv1Eval_app_elim base ys sMap W₂ nB (sB + 2) W₂
    hat.2.1 (Or.inr (by omega)) (List.Mem.tail _ (List.mem_append_right _ (List.Mem.tail _ List.mem_cons_self)))
    fun mid₂ hm2' _ => ?_
  refine v1_cut1L (.s0 (binZeroForm (mid₁ 0) nB))
    (v1_pv1Eval_zeroTerm_s0 sMap (mid₁ 0) nB (sB + 2 + (k + 1))
      (fun i => (hat.1 i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (Or.inr (by have := hm1' 0; omega))
      (List.Mem.tail _ (List.mem_append_right _ (List.Mem.tail _
        (mem_app_arg (args := argsL) 0))))) ?_
  let sN₁ := sB + 2 + (k + 1)
  have hsN₁ : sN₁ = sB + 2 + (k + 1) := rfl
  have hiv1_disj : ∀ i, mid₁ i < sN₁ ∨ sN₁ + pv1StrSpan (.lrn base step0 step1 bound) ≤ mid₁ i :=
    fun i => Or.inr (by have := hm1' i; rw [hsN₁]; omega)
  let flY := maxNumVarSO (pv1FuncEval base (fun j => mid₁ j.succ) (sN₁ + 1) (nB + 6) (sN₁ + 8))
  let flZ := max W₂ (maxStrVarSO (pv1FuncEval base (fun j => mid₁ j.succ) (sN₁ + 1) (nB + 6) (sN₁ + 8)))
  refine v1_lrn_elim_open base step0 step1 bound mid₁ W₁ nB sN₁ flY flZ hp
    (by repeat (first | exact List.mem_cons_self | apply List.mem_append_right | apply List.Mem.tail))
    fun yL ZT hyL0 hyLn _ _ hZT0 hZTs _ _ => ?_
  refine v1_cut1L (.s0 (.eq (.var yL) .zero))
    (v1_s0_from_ctx (pre := [binZeroForm (mid₁ 0) nB,
        isBinBitLenForm (mid₁ 0) (.var yL) (yL + 1)])
      (fun g mg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mg
        rcases mg with rfl | rfl <;>
          repeat (first | exact List.mem_cons_self | apply List.mem_append_right | apply List.Mem.tail))
      fun ρ σ hall => by
        have hz := hall _ List.mem_cons_self
        have hb := hall _ (List.Mem.tail _ List.mem_cons_self)
        rw [sat_binZeroForm, decide_eq_true_eq] at hz
        rw [sat_isBinBitLenForm_var (by omega), decide_eq_true_eq] at hb
        dsimp only [satSigmaB0]; rw [decide_eq_true_eq]
        change ρ yL = 0
        rw [hb, hz, bitLen_zero]) ?_
  refine v1_focusL (v1_lrn_row0_elim base step0 step1 bound mid₁ nB sN₁ yL ZT hp
    hyL0 (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hZT0) hZTs hiv1_disj fun Z0 hZ0_sp hZ0_ev => ?_)
    (by repeat (first | exact List.mem_cons_self | apply List.mem_append_right | apply List.Mem.tail))
  refine v1_focusL (v1_lrn_rowFin_elim base step0 step1 bound mid₁ W₁ nB sN₁ yL ZT hp
    (by omega) hZTs hiv1_disj (Or.inr (by omega)) fun ZR => ?_)
    (by repeat (first | exact List.mem_cons_self | apply List.mem_append_right | apply List.Mem.tail))
  have hsp_b_base : 8 + pv1StrSpan base ≤ pv1StrSpan (.lrn base step0 step1 bound) :=
    Nat.add_le_add_left (Nat.le_max_left _ _) 8
  refine v1_cut1L (.s0 (binEqForm Z0 W₂ 0))
    (v1_pv1FuncEval_unique_args base (fun j => mid₁ j.succ) mid₂ Z0 W₂
      (nB + 6) (sN₁ + 8) nB (sB + 2 + k) 0 (by omega) hp
      (fun j => Or.inr (by have := hm1' j.succ; rw [hsN₁]; omega))
      (Or.inr (by omega))
      (fun j => Or.inr (by have := hm2' j; have := le_finMaxNat (fun r => pv1StrSpan (ys r).toFunc) j; omega))
      (Or.inr (by omega))
      (by repeat (first | exact List.mem_cons_self | apply List.mem_append_right | apply List.Mem.tail))
      (by repeat (first | exact List.mem_cons_self | apply List.mem_append_right | apply List.Mem.tail))
      fun j =>
        have h_ys_eq : (argsL j.succ).toFunc = (ys j).toFunc := rfl
        have h_ys_span : pv1StrSpan (argsL j.succ).toFunc = pv1StrSpan (ys j).toFunc := rfl
        v1_pv1FuncEval_unique_args (ys j).toFunc sMap sMap (mid₁ j.succ) (mid₂ j)
        nB sN₁ nB (sB + 2 + k) 0 hp hp
        (fun i => (hat.1 i).elim (fun h => Or.inl (by rw [hsN₁]; omega)) (fun h => Or.inr (by
          have := le_finMaxNat (fun r => pv1StrSpan (argsL r).toFunc) j.succ; rw [hsN₁]; omega)))
        (Or.inr (by
          have := hm1' j.succ
          have := le_finMaxNat (fun r => pv1StrSpan (argsL r).toFunc) j.succ; rw [hsN₁]; omega))
        (fun i => (hat.2.1 i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by
          have := le_finMaxNat (fun r => pv1StrSpan (ys r).toFunc) j; omega)))
        (Or.inr (by
          have := hm2' j
          have := le_finMaxNat (fun r => pv1StrSpan (ys r).toFunc) j; omega))
        (by rw [← h_ys_eq, hsN₁]
            (iterate 14 (apply List.Mem.tail))
            exact List.mem_append_right _ (List.Mem.tail _
              (mem_app_arg (args := argsL) (mid := mid₁) (sN := sB + 2) j.succ)))
        (by (iterate 14 (apply List.Mem.tail))
            exact mem_app_arg (args := ys) (mid := mid₂) (sN := sB + 2) j)
        fun _ => v1_s0_from_ctx (pre := []) (fun _ m0 => False.elim (List.not_mem_nil m0)) fun _ _ _ => by
          simp only [sat_binEqForm, decide_eq_true_eq]) ?_
  let tW := NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) (sumInputLens mid₁)) .one
  have htW_mv : tW.maxVar = 0 := by
    dsimp only [tW, NumTerm.maxVar]; rw [maxVar_polyBoundNumTerm _ _ (maxVar_sumInputLens mid₁)]; rfl
  exact v1_s0_from_ctx (pre := [binEqForm Z0 W₂ 0,
      .eq (.len ZR) tW, lrnRowCopyForm (nB + 3) ZR ZT tW (.var yL), binEqForm W₁ ZR (nB + 4),
      .eq (.len Z0) tW, lrnRowCopyForm (nB + 3) Z0 ZT tW .zero, .eq (.var yL) .zero])
    (fun g mg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mg
      rcases mg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        repeat (first | exact List.mem_cons_self | apply List.mem_append_right | apply List.Mem.tail))
    fun ρ σ hall => by
      have hz0w2 := hall _ List.mem_cons_self
      have hlenR := hall _ (List.Mem.tail _ List.mem_cons_self)
      have hrowR := hall _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
      have hw1r := hall _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
      have hlen0 := hall _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        List.mem_cons_self))))
      have hrow0 := hall _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ List.mem_cons_self)))))
      have hy0 := hall _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))))
      rw [sat_binEqForm, decide_eq_true_eq] at hz0w2 hw1r
      have hlenR' : (σ ZR).length = tW.eval ρ σ := by
        dsimp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen] at hlenR
        exact of_decide_eq_true hlenR
      have hlen0' : (σ Z0).length = tW.eval ρ σ := by
        dsimp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen] at hlen0
        exact of_decide_eq_true hlen0
      have hy0' : ρ yL = 0 := by
        dsimp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen] at hy0
        exact of_decide_eq_true hy0
      simp only [lrnRowCopyForm, satSigmaB0, List.all_eq_true, List.mem_range, satSigmaB0_iff,
        beq_iff_eq, NumTerm.eval, NumTerm.evalLen, updateEnv_same] at hrowR hrow0
      have hrow0_clean : ∀ x < tW.eval ρ σ,
          OracleCircuit.lookup (σ Z0) x = OracleCircuit.lookup (σ ZT) x := fun x hx => by
        have h := hrow0 x (by change x < tW.eval ρ σ at hx; exact hx)
        have hte : tW.evalLen (updateEnv ρ (nB + 3) x) (fun X => (σ X).length) = tW.eval ρ σ := by
          change tW.eval (updateEnv ρ (nB + 3) x) σ = tW.eval ρ σ
          exact eval_update_fresh (nB + 3) x ρ σ tW (by omega)
        rw [hte] at h; simpa [Nat.zero_mul, Nat.zero_add] using h
      have hrowR_clean : ∀ x < tW.eval ρ σ,
          OracleCircuit.lookup (σ ZR) x = OracleCircuit.lookup (σ ZT) x := fun x hx => by
        have h := hrowR x (by change x < tW.eval ρ σ at hx; exact hx)
        have hte : tW.evalLen (updateEnv ρ (nB + 3) x) (fun X => (σ X).length) = tW.eval ρ σ := by
          change tW.eval (updateEnv ρ (nB + 3) x) σ = tW.eval ρ σ
          exact eval_update_fresh (nB + 3) x ρ σ tW (by omega)
        have hyne : yL ≠ nB + 3 := by omega
        rw [hte, updateEnv_ne _ _ hyne] at h
        rw [hy0', Nat.zero_mul, Nat.zero_add] at h
        exact h
      have hz0_zr : binWordToNat (σ Z0) = binWordToNat (σ ZR) := by
        rw [binWordToNat_eq_iff_bits]
        intro i hi
        rcases Nat.lt_or_ge i (tW.eval ρ σ) with hlt | hge
        · rw [hrow0_clean i hlt, hrowR_clean i hlt]
        · have hn0 : (σ Z0).length ≤ i := by omega
          have hnR : (σ ZR).length ≤ i := by omega
          unfold OracleCircuit.lookup
          rw [List.getElem?_eq_none hn0, List.getElem?_eq_none hnR]
      rw [sat_binEqForm, decide_eq_true_eq]
      exact hw1r.trans (hz0_zr.symm.trans hz0w2)

/-- Compile every pure Cobham `PV₁` equation axiom (`PV1EqAx false ctx φ`) into `V1SOProof`. -/
theorem v1_rsuv_pv1EqAx {ctx : Nat} {φ : PV1QFFormula false ctx}
    (sMap : Fin ctx → Nat) (nB sB : Nat) {Γ Δ : List SOForm}
    (hp : 0 < nB) (hs : ∀ i, sMap i < sB ∨ sB + rsuvStrSpan (ofPV1QF φ) ≤ sMap i)
    (hax : PV1EqAx false ctx φ) :
    V1SOProof Γ (rsuvBussAux true sMap nB sB (ofPV1QF φ) :: Δ) := by
  cases hax with
  | zeroAx args =>
      dsimp only [ofPV1QF, rsuvBussAux]
      have hat := atom_hsMap_of_span (t₁ := PV1Term.app (.zero _) args) (t₂ := zeroTerm) hs
      refine v1_rsuvAtom_intro true false (.app (.zero _) args) zeroTerm sMap nB sB 0
        hp hat.1 hat.2.1 hat.2.2.1 hat.2.2.2 fun W₁ W₂ hW1 hW12 _ _ => ?_
      simp only [↓reduceIte, Bool.false_eq_true]
      have hm1 := Nat.le_max_left (pv1StrSpan (PV1Term.app (.zero _) args).toFunc)
        (pv1StrSpan (zeroTerm (ctx := ctx)).toFunc)
      have hm2 := Nat.le_max_right (pv1StrSpan (PV1Term.app (.zero _) args).toFunc)
        (pv1StrSpan (zeroTerm (ctx := ctx)).toFunc)
      refine v1_pv1Eval_app_elim (.zero _) args sMap W₁ nB (sB + 2) W₂
        hat.1 (Or.inr (by omega)) List.mem_cons_self fun _ _ _ => ?_
      refine v1_cut1L (.s0 (binZeroForm W₂ nB))
        (v1_pv1Eval_zeroTerm_s0 sMap W₂ nB (sB + 2) hat.2.1 (Or.inr (by omega))
          (List.Mem.tail _ (List.mem_append_right _ (List.Mem.tail _ List.mem_cons_self)))) ?_
      exact v1_s0_from_ctx (pre := [binZeroForm W₂ nB, binZeroForm W₁ nB])
        (fun g mg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at mg
          rcases mg with rfl | rfl
          · exact List.mem_cons_self
          · exact List.Mem.tail _ List.mem_cons_self)
        fun ρ σ hall => by
          have h2 := hall _ List.mem_cons_self
          have h1 := hall _ (List.Mem.tail _ List.mem_cons_self)
          rw [sat_binZeroForm, decide_eq_true_eq] at h1 h2
          rw [sat_binEqForm, decide_eq_true_eq]; omega
  | projAx idx args =>
      exact v1_pv1EqAx_projAx idx args sMap nB sB hp hs
  | halfS0 t =>
      dsimp only [ofPV1QF, rsuvBussAux]
      have hat := atom_hsMap_of_span (t₁ := halfTerm (s0Term t)) (t₂ := t) hs
      have hs1 := hat.1; have hs2 := hat.2.1; have hz0 := hat.2.2.1; have hz1 := hat.2.2.2
      refine v1_rsuvAtom_intro true false (halfTerm (s0Term t)) t sMap nB sB 0
        hp hs1 hs2 hz0 hz1 fun W₁ W₂ hW1 hW12 _ _ => ?_
      simp only [↓reduceIte, Bool.false_eq_true]
      have hm1 := Nat.le_max_left (pv1StrSpan (halfTerm (s0Term t)).toFunc) (pv1StrSpan t.toFunc)
      have hm2 := Nat.le_max_right (pv1StrSpan (halfTerm (s0Term t)).toFunc) (pv1StrSpan t.toFunc)
      have hsp_h : 1 + max (pv1StrSpan (PV1Func.half (b := false)))
          (finMaxNat fun _ : Fin 1 => pv1StrSpan (s0Term t).toFunc) ≤
          pv1StrSpan (halfTerm (s0Term t)).toFunc := Nat.le_refl _
      have hsp_s : 1 + max (pv1StrSpan (PV1Func.s0 (b := false)))
          (finMaxNat fun _ : Fin 1 => pv1StrSpan t.toFunc) ≤
          pv1StrSpan (s0Term t).toFunc := Nat.le_refl _
      have hmh0 := le_finMaxNat (fun _ : Fin 1 => pv1StrSpan (s0Term t).toFunc) 0
      have hms0 := le_finMaxNat (fun _ : Fin 1 => pv1StrSpan t.toFunc) 0
      have hhalf_eq : pv1StrSpan (halfTerm (s0Term t)).toFunc =
          pv1StrSpan (PV1Term.app PV1Func.half (fun _ => s0Term t)).toFunc := rfl
      have hs0_eq : pv1StrSpan (s0Term t).toFunc =
          pv1StrSpan (PV1Term.app PV1Func.s0 (fun _ => t)).toFunc := rfl
      refine v1_pv1Eval_app_elim .half (fun _ => s0Term t) sMap W₁ nB (sB + 2) W₂
        hs1 (Or.inr (by omega)) List.mem_cons_self fun mH hmH _ => ?_
      refine v1_pv1Eval_app_elim .s0 (fun _ => t) sMap (mH 0) nB (sB + 3) (mH 0)
        (fun i => (hs1 i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
        (Or.inr (by have := hmH 0; omega))
        (List.Mem.tail _ (mem_app_arg (args := fun _ : Fin 1 => s0Term t) 0))
        fun mS hmS _ => ?_
      refine v1_cut1L (.s0 (binEqForm (mS 0) W₂ 0))
        (v1_pv1FuncEval_unique_args t.toFunc sMap sMap (mS 0) W₂ nB (sB + 4) nB (sB + 2) 0 hp hp
          (fun i => (hs1 i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
          (Or.inr (by have := hmS 0; omega)) hs2 (Or.inr (by omega))
          (List.Mem.tail _ (mem_app_arg (args := fun _ : Fin 1 => t) 0))
          (List.Mem.tail _ (List.mem_append_right _ (List.Mem.tail _ (List.mem_append_right _
            (List.Mem.tail _ List.mem_cons_self)))))
          fun _ => v1_s0_from_ctx (pre := []) (fun _ m0 => False.elim (List.not_mem_nil m0)) fun _ _ _ => by
            simp only [sat_binEqForm, decide_eq_true_eq]) ?_
      exact v1_s0_from_ctx (pre := [binEqForm (mS 0) W₂ 0, codeEqOutForm mS (.s0 (.cvar 0)) (mH 0) nB,
          codeEqOutForm mH (.half (.cvar 0)) W₁ nB])
        (fun g mg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at mg
          rcases mg with rfl | rfl | rfl
          · exact List.mem_cons_self
          · exact List.Mem.tail _ List.mem_cons_self
          · exact List.Mem.tail _ (List.Mem.tail _ (List.mem_append_right _ List.mem_cons_self)))
        fun ρ σ hall => by
          have h0 := hall _ List.mem_cons_self
          have hs0 := hall _ (List.Mem.tail _ List.mem_cons_self)
          have hhf := hall _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
          rw [sat_binEqForm, decide_eq_true_eq] at h0
          rw [sat_codeEqOutForm_pub _ _ _ _ _ _ hp, decide_eq_true_eq] at hs0 hhf
          dsimp only [S11Code.eval] at hs0 hhf
          rw [sat_binEqForm, decide_eq_true_eq]; omega
  | halfS1 t =>
      dsimp only [ofPV1QF, rsuvBussAux]
      have hat := atom_hsMap_of_span (t₁ := halfTerm (s1Term t)) (t₂ := t) hs
      have hs1 := hat.1; have hs2 := hat.2.1; have hz0 := hat.2.2.1; have hz1 := hat.2.2.2
      refine v1_rsuvAtom_intro true false (halfTerm (s1Term t)) t sMap nB sB 0
        hp hs1 hs2 hz0 hz1 fun W₁ W₂ hW1 hW12 _ _ => ?_
      simp only [↓reduceIte, Bool.false_eq_true]
      have hm1 := Nat.le_max_left (pv1StrSpan (halfTerm (s1Term t)).toFunc) (pv1StrSpan t.toFunc)
      have hm2 := Nat.le_max_right (pv1StrSpan (halfTerm (s1Term t)).toFunc) (pv1StrSpan t.toFunc)
      have hsp_h : 1 + max (pv1StrSpan (PV1Func.half (b := false)))
          (finMaxNat fun _ : Fin 1 => pv1StrSpan (s1Term t).toFunc) ≤
          pv1StrSpan (halfTerm (s1Term t)).toFunc := Nat.le_refl _
      have hsp_s : 1 + max (pv1StrSpan (PV1Func.s1 (b := false)))
          (finMaxNat fun _ : Fin 1 => pv1StrSpan t.toFunc) ≤
          pv1StrSpan (s1Term t).toFunc := Nat.le_refl _
      have hmh0 := le_finMaxNat (fun _ : Fin 1 => pv1StrSpan (s1Term t).toFunc) 0
      have hms0 := le_finMaxNat (fun _ : Fin 1 => pv1StrSpan t.toFunc) 0
      have hhalf_eq : pv1StrSpan (halfTerm (s1Term t)).toFunc =
          pv1StrSpan (PV1Term.app PV1Func.half (fun _ => s1Term t)).toFunc := rfl
      have hs1_eq : pv1StrSpan (s1Term t).toFunc =
          pv1StrSpan (PV1Term.app PV1Func.s1 (fun _ => t)).toFunc := rfl
      refine v1_pv1Eval_app_elim .half (fun _ => s1Term t) sMap W₁ nB (sB + 2) W₂
        hs1 (Or.inr (by omega)) List.mem_cons_self fun mH hmH _ => ?_
      refine v1_pv1Eval_app_elim .s1 (fun _ => t) sMap (mH 0) nB (sB + 3) (mH 0)
        (fun i => (hs1 i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
        (Or.inr (by have := hmH 0; omega))
        (List.Mem.tail _ (mem_app_arg (args := fun _ : Fin 1 => s1Term t) 0))
        fun mS hmS _ => ?_
      refine v1_cut1L (.s0 (binEqForm (mS 0) W₂ 0))
        (v1_pv1FuncEval_unique_args t.toFunc sMap sMap (mS 0) W₂ nB (sB + 4) nB (sB + 2) 0 hp hp
          (fun i => (hs1 i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
          (Or.inr (by have := hmS 0; omega)) hs2 (Or.inr (by omega))
          (List.Mem.tail _ (mem_app_arg (args := fun _ : Fin 1 => t) 0))
          (List.Mem.tail _ (List.mem_append_right _ (List.Mem.tail _ (List.mem_append_right _
            (List.Mem.tail _ List.mem_cons_self)))))
          fun _ => v1_s0_from_ctx (pre := []) (fun _ m0 => False.elim (List.not_mem_nil m0)) fun _ _ _ => by
            simp only [sat_binEqForm, decide_eq_true_eq]) ?_
      exact v1_s0_from_ctx (pre := [binEqForm (mS 0) W₂ 0, codeEqOutForm mS (.s1 (.cvar 0)) (mH 0) nB,
          codeEqOutForm mH (.half (.cvar 0)) W₁ nB])
        (fun g mg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at mg
          rcases mg with rfl | rfl | rfl
          · exact List.mem_cons_self
          · exact List.Mem.tail _ List.mem_cons_self
          · exact List.Mem.tail _ (List.Mem.tail _ (List.mem_append_right _ List.mem_cons_self)))
        fun ρ σ hall => by
          have h0 := hall _ List.mem_cons_self
          have hs1 := hall _ (List.Mem.tail _ List.mem_cons_self)
          have hhf := hall _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
          rw [sat_binEqForm, decide_eq_true_eq] at h0
          rw [sat_codeEqOutForm_pub _ _ _ _ _ _ hp, decide_eq_true_eq] at hs1 hhf
          dsimp only [S11Code.eval] at hs1 hhf
          rw [sat_binEqForm, decide_eq_true_eq]; omega
  | condZero t e =>
      dsimp only [ofPV1QF, rsuvBussAux]
      have hat := atom_hsMap_of_span (t₁ := condTerm zeroTerm t e) (t₂ := e) hs
      have hs1 := hat.1; have hs2 := hat.2.1; have hz0 := hat.2.2.1; have hz1 := hat.2.2.2
      refine v1_rsuvAtom_intro true false (condTerm zeroTerm t e) e sMap nB sB 0
        hp hs1 hs2 hz0 hz1 fun W₁ W₂ hW1 hW12 _ _ => ?_
      simp only [↓reduceIte, Bool.false_eq_true]
      have hm1 := Nat.le_max_left (pv1StrSpan (condTerm zeroTerm t e).toFunc) (pv1StrSpan e.toFunc)
      have hm2 := Nat.le_max_right (pv1StrSpan (condTerm zeroTerm t e).toFunc) (pv1StrSpan e.toFunc)
      have hsp_c : 3 + max (pv1StrSpan (PV1Func.cond (b := false)))
          (finMaxNat fun r => pv1StrSpan (vec3 zeroTerm t e r).toFunc) ≤
          pv1StrSpan (condTerm zeroTerm t e).toFunc := by
        dsimp only [condTerm, PV1Term.toFunc, pv1StrSpan]; exact Nat.le_refl _
      have hle0 := le_finMaxNat (fun r => pv1StrSpan (vec3 zeroTerm t e r).toFunc) 0
      have hle2 := le_finMaxNat (fun r => pv1StrSpan (vec3 zeroTerm t e r).toFunc) 2
      have hcond_eq : pv1StrSpan (condTerm zeroTerm t e).toFunc =
          pv1StrSpan (PV1Term.app PV1Func.cond (vec3 zeroTerm t e)).toFunc := rfl
      have h0_eq : pv1StrSpan (vec3 zeroTerm t e 0).toFunc = pv1StrSpan (zeroTerm (ctx := ctx)).toFunc := rfl
      have h2_eq : pv1StrSpan (vec3 zeroTerm t e 2).toFunc = pv1StrSpan e.toFunc := rfl
      refine v1_pv1Eval_app_elim .cond (vec3 zeroTerm t e) sMap W₁ nB (sB + 2) W₂
        hs1 (Or.inr (by omega)) List.mem_cons_self fun mid hm _ => ?_
      refine v1_cut1L (.s0 (binZeroForm (mid 0) nB))
        (v1_pv1Eval_zeroTerm_s0 sMap (mid 0) nB (sB + 5)
          (fun i => (hs1 i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
          (Or.inr (by have := hm 0; omega))
          (List.Mem.tail _ (mem_app_arg (args := vec3 zeroTerm t e) 0))) ?_
      refine v1_cut1L (.s0 (binEqForm (mid 2) W₂ 0))
        (v1_pv1FuncEval_unique_args e.toFunc sMap sMap (mid 2) W₂ nB (sB + 5) nB (sB + 2) 0 hp hp
          (fun i => (hs1 i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
          (Or.inr (by have := hm 2; omega)) hs2 (Or.inr (by omega))
          (List.Mem.tail _ (List.Mem.tail _ (mem_app_arg (args := vec3 zeroTerm t e) 2)))
          (List.Mem.tail _ (List.Mem.tail _ (List.mem_append_right _ (List.Mem.tail _ List.mem_cons_self))))
          fun _ => v1_s0_from_ctx (pre := []) (fun _ m0 => False.elim (List.not_mem_nil m0)) fun _ _ _ => by
            simp only [sat_binEqForm, decide_eq_true_eq]) ?_
      exact v1_s0_from_ctx (pre := [binEqForm (mid 2) W₂ 0, binZeroForm (mid 0) nB,
          .or (.and (binZeroForm (mid 0) nB) (binEqForm W₁ (mid 2) nB))
              (.and (.neg (binZeroForm (mid 0) nB)) (binEqForm W₁ (mid 1) nB))])
        (fun g mg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at mg
          rcases mg with rfl | rfl | rfl
          · exact List.mem_cons_self
          · exact List.Mem.tail _ List.mem_cons_self
          · exact List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
        fun ρ σ hall => by
          have he := hall _ List.mem_cons_self
          have hz := hall _ (List.Mem.tail _ List.mem_cons_self)
          have hc := hall _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
          rw [sat_binEqForm, decide_eq_true_eq] at he
          rw [sat_binZeroForm, decide_eq_true_eq] at hz
          simp only [satSigmaB0, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
            sat_binZeroForm, sat_binEqForm, decide_eq_true_eq, decide_eq_false_iff_not] at hc
          rw [sat_binEqForm, decide_eq_true_eq]; omega
  | condNz c t e =>
      dsimp only [ofPV1QF]
      refine v1_rsuv_impl_intro (.neg (.eq c zeroTerm)) (.eq (condTerm c t e) t) sMap nB sB hp hs ?_
      have hsp_imp : rsuvStrSpan (.impl (.neg (.eq c zeroTerm)) (.eq (condTerm c t e) t)) =
          max (rsuvStrSpan (.neg (.eq c zeroTerm))) (rsuvStrSpan (.eq (condTerm c t e) t)) := rfl
      have hsp_p : rsuvStrSpan (.neg (.eq c zeroTerm)) =
          2 + max (pv1StrSpan c.toFunc) (pv1StrSpan (zeroTerm (ctx := ctx)).toFunc) := rfl
      have hsp_q : rsuvStrSpan (.eq (condTerm c t e) t) =
          2 + max (pv1StrSpan (condTerm c t e).toFunc) (pv1StrSpan t.toFunc) := rfl
      have hat1 := atom_hsMap_of_span (t₁ := c) (t₂ := zeroTerm)
        (hsp_p ▸ span_hsMap_mono (hsp_imp ▸ hs) (Nat.le_max_left _ _))
      have hat2 := atom_hsMap_of_span (t₁ := condTerm c t e) (t₂ := t)
        (hsp_q ▸ span_hsMap_mono (hsp_imp ▸ hs) (Nat.le_max_right _ _))
      have hs11 := hat1.1; have hs12 := hat1.2.1; have hz10 := hat1.2.2.1; have hz11 := hat1.2.2.2
      have hs21 := hat2.1; have hs22 := hat2.2.1; have hz20 := hat2.2.2.1; have hz21 := hat2.2.2.2
      dsimp only [rsuvBussAux, ↓reduceIte]
      refine v1_rsuvAtom_elim false false c zeroTerm sMap nB sB 0 hz10 hz11 fun U₁ U₂ hU1 hU12 _ _ => ?_
      refine v1_rsuvAtom_intro true false (condTerm c t e) t sMap nB sB U₂ hp hs21 hs22 hz20 hz21
        fun W₁ W₂ hW1 hW12 _ _ => ?_
      simp only [↓reduceIte, Bool.false_eq_true]
      have hmL1 := Nat.le_max_left (pv1StrSpan c.toFunc) (pv1StrSpan (zeroTerm (ctx := ctx)).toFunc)
      have hmR1 := Nat.le_max_right (pv1StrSpan c.toFunc) (pv1StrSpan (zeroTerm (ctx := ctx)).toFunc)
      have hmL2 := Nat.le_max_left (pv1StrSpan (condTerm c t e).toFunc) (pv1StrSpan t.toFunc)
      have hmR2 := Nat.le_max_right (pv1StrSpan (condTerm c t e).toFunc) (pv1StrSpan t.toFunc)
      have hsp_c : 3 + max (pv1StrSpan (PV1Func.cond (b := false)))
          (finMaxNat fun r => pv1StrSpan (vec3 c t e r).toFunc) ≤
          pv1StrSpan (condTerm c t e).toFunc := Nat.le_refl _
      have hcond_eq : pv1StrSpan (condTerm c t e).toFunc =
          pv1StrSpan (PV1Term.app .cond (vec3 c t e)).toFunc := rfl
      have h0_eq : pv1StrSpan (vec3 c t e 0).toFunc = pv1StrSpan c.toFunc := rfl
      have h1_eq : pv1StrSpan (vec3 c t e 1).toFunc = pv1StrSpan t.toFunc := rfl
      have hle0 := le_finMaxNat (fun r => pv1StrSpan (vec3 c t e r).toFunc) 0
      have hle1 := le_finMaxNat (fun r => pv1StrSpan (vec3 c t e r).toFunc) 1
      refine v1_cut1L (.s0 (binZeroForm U₂ nB))
        (v1_pv1Eval_zeroTerm_s0 sMap U₂ nB (sB + 2) hs12 (Or.inr (by omega))
          (by repeat (first | exact List.mem_cons_self | apply List.mem_append_right | apply List.Mem.tail))) ?_
      refine v1_pv1Eval_app_elim .cond (vec3 c t e) sMap W₁ nB (sB + 2) W₂ hs21 (Or.inr (by omega))
        (List.Mem.tail _ List.mem_cons_self) fun mid hm _ => ?_
      refine v1_cut1L (.s0 (binEqForm (mid 0) U₁ 0))
        (v1_pv1FuncEval_unique_args c.toFunc sMap sMap (mid 0) U₁ nB (sB + 5) nB (sB + 2) 0 hp hp
          (fun i => (hs21 i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
          (Or.inr (by have := hm 0; omega)) hs11 (Or.inr (by omega))
          (List.Mem.tail _ (mem_app_arg (args := vec3 c t e) 0))
          (by repeat (first | exact List.mem_cons_self | apply List.mem_append_right | apply List.Mem.tail))
          fun _ => v1_s0_from_ctx (pre := []) (fun _ m0 => False.elim (List.not_mem_nil m0)) fun _ _ _ => by
            simp only [sat_binEqForm, decide_eq_true_eq]) ?_
      refine v1_cut1L (.s0 (binEqForm (mid 1) W₂ 0))
        (v1_pv1FuncEval_unique_args t.toFunc sMap sMap (mid 1) W₂ nB (sB + 5) nB (sB + 2) 0 hp hp
          (fun i => (hs21 i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
          (Or.inr (by have := hm 1; omega)) hs22 (Or.inr (by omega))
          (List.Mem.tail _ (List.Mem.tail _ (mem_app_arg (args := vec3 c t e) 1)))
          (by repeat (first | exact List.mem_cons_self | apply List.mem_append_right | apply List.Mem.tail))
          fun _ => v1_s0_from_ctx (pre := []) (fun _ m0 => False.elim (List.not_mem_nil m0)) fun _ _ _ => by
            simp only [sat_binEqForm, decide_eq_true_eq]) ?_
      exact v1_s0_from_ctx (pre := [binEqForm (mid 1) W₂ 0, binEqForm (mid 0) U₁ 0,
          .or (.and (binZeroForm (mid 0) nB) (binEqForm W₁ (mid 2) nB))
              (.and (.neg (binZeroForm (mid 0) nB)) (binEqForm W₁ (mid 1) nB)),
          binZeroForm U₂ nB, .neg (binEqForm U₁ U₂ nB)])
        (fun g mg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at mg
          rcases mg with rfl | rfl | rfl | rfl | rfl <;>
            repeat (first | exact List.mem_cons_self | apply List.mem_append_right | apply List.Mem.tail))
        fun ρ σ hall => by
          have ht := hall _ List.mem_cons_self
          have hc := hall _ (List.Mem.tail _ List.mem_cons_self)
          have hcd := hall _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
          have hz := hall _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
          have hne := hall _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            List.mem_cons_self))))
          rw [sat_binEqForm, decide_eq_true_eq] at ht hc
          rw [sat_binZeroForm, decide_eq_true_eq] at hz
          simp only [satSigmaB0, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
            sat_binZeroForm, sat_binEqForm, decide_eq_true_eq, decide_eq_false_iff_not] at hcd hne
          rw [sat_binEqForm, decide_eq_true_eq]; omega
  | eqBTrue t₁ t₂ => exact v1_pv1EqAx_predB false true t₁ t₂ sMap nB sB hp hs
  | eqBFalse t₁ t₂ => exact v1_pv1EqAx_predB false false t₁ t₂ sMap nB sB hp hs
  | leBTrue t₁ t₂ => exact v1_pv1EqAx_predB true true t₁ t₂ sMap nB sB hp hs
  | leBFalse t₁ t₂ => exact v1_pv1EqAx_predB true false t₁ t₂ sMap nB sB hp hs
  | compAx g hs_args args =>
      dsimp only [ofPV1QF, rsuvBussAux]
      have hat := atom_hsMap_of_span (t₁ := PV1Term.app (.comp g hs_args) args)
        (t₂ := PV1Term.app g fun j => .app (hs_args j) args) hs
      refine v1_rsuvAtom_intro true false (.app (.comp g hs_args) args)
        (.app g fun j => .app (hs_args j) args) sMap nB sB 0 hp hat.1 hat.2.1 hat.2.2.1 hat.2.2.2
        fun W₁ W₂ hW1 hW12 _ _ => ?_
      simp only [↓reduceIte, Bool.false_eq_true]
      exact V1SOProof.weaken (fun _ m => m) (fun _ md => (List.mem_cons.mp md).elim
        (· ▸ List.mem_cons_self) fun m0 => False.elim (List.not_mem_nil m0))
        (v1_compAx_unique g hs_args args sMap W₁ W₂ nB sB hp
          (fun i => (hs i).elim (fun h => Or.inl (by omega))
            (fun h => Or.inr (by change sB + (2 + max _ _) ≤ sMap i at h; omega)))
          (by omega) hW12 List.mem_cons_self (List.Mem.tail _ List.mem_cons_self))
  | lrnBase base step0 step1 bound ys =>
      exact v1_pv1EqAx_lrnBase base step0 step1 bound ys sMap nB sB hp hs
  | lrnStepEven base step0 step1 bound x ys =>
      dsimp only [ofPV1QF]
      exact v1_pv1EqAx_lrnStep false base step0 step1 bound x ys sMap nB sB hp hs
  | lrnStepOdd base step0 step1 bound x ys =>
      dsimp only [ofPV1QF]
      exact v1_pv1EqAx_lrnStep true base step0 step1 bound x ys sMap nB sB hp hs
  | oracleFDom hb _ _ | oracleGDom hb _ _ => cases hb

end PNP.RSUVIsomorphism
