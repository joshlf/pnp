/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RSUVS12BasicAxToV1

/-!
# Backward Level-1 RSUV Proof Compiler (`S¹₂ → V¹`)

This module completes the backward direction of the Level-1 RSUV isomorphism (`S¹₂ → V¹`),
compiling bounded quantifiers, equality axioms, `Σ₁ᵇ-PIND` inferences (`S12Proof`), and
unrestricted `Σ₁ᵇ`-sequent derivations (`FullS12Proof`, via Gentzen–Buss free-cut elimination)
constructively into the two-sorted `V¹` sequent calculus `V1SOProof`.

## Main Results

- `v1_rsuv_eqRefl`, `v1_rsuv_eqSubst`: equality reflexivity and congruence in `V1SOProof`.
- `s12_to_v1_rsuv`: compiles every free-cut-free `S12Proof Γ Δ` into `V1SOProof`, simulating
  `Σ₁ᵇ-PIND` via `Σ^B_1-IND` (`indSigma11b`) on bit lengths.
- `fullS12_to_v1_rsuv`: compiles unrestricted `FullS12Proof Γ Δ` of `Σ₁ᵇ` sequents into
  `V1SOProof` via `fullS12_free_cut_elimination`.
-/

namespace PNP.RSUVIsomorphism

open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderPSpaceExpArith
open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.S12FreeCutElimination

/-! ## Section 2: Bound-Transfer Helpers, Quantifiers, and `Σ₁ᵇ-PIND → Σ^B_1-IND` Compilation -/

private theorem pv1Term_rename_eq_subst {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) :
    ∀ t : PV1Term false c₁, t.rename r = t.subst (fun i => .var (r i))
  | .var _ => rfl
  | .app g args => congrArg (PV1Term.app g) (funext fun j => pv1Term_rename_eq_subst r (args j))

private theorem liftSubst_var_ren {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) :
    liftSubst (fun i => (PV1Term.var (r i) : PV1Term false c₂)) =
      fun i => PV1Term.var (liftRen r i) := by
  funext i; cases i using Fin.cases <;> rfl

private theorem bussForm_rename_eq_subst :
    ∀ {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) (φ : BussForm c₁),
      φ.rename r = φ.subst (fun i => .var (r i))
  | _, _, _, .bot => rfl
  | _, _, _, .top => rfl
  | _, _, r, .eq t₁ t₂ =>
      congrArg₂ BussForm.eq (pv1Term_rename_eq_subst r t₁) (pv1Term_rename_eq_subst r t₂)
  | _, _, r, .le t₁ t₂ =>
      congrArg₂ BussForm.le (pv1Term_rename_eq_subst r t₁) (pv1Term_rename_eq_subst r t₂)
  | _, _, r, .neg φ => congrArg BussForm.neg (bussForm_rename_eq_subst r φ)
  | _, _, r, .conj φ ψ =>
      congrArg₂ BussForm.conj (bussForm_rename_eq_subst r φ) (bussForm_rename_eq_subst r ψ)
  | _, _, r, .disj φ ψ =>
      congrArg₂ BussForm.disj (bussForm_rename_eq_subst r φ) (bussForm_rename_eq_subst r ψ)
  | _, _, r, .impl φ ψ =>
      congrArg₂ BussForm.impl (bussForm_rename_eq_subst r φ) (bussForm_rename_eq_subst r ψ)
  | _, _, r, .exB t φ => by
      dsimp only [BussForm.rename, BussForm.subst]
      rw [pv1Term_rename_eq_subst r t, bussForm_rename_eq_subst (liftRen r) φ, liftSubst_var_ren]
  | _, _, r, .allB t φ => by
      dsimp only [BussForm.rename, BussForm.subst]
      rw [pv1Term_rename_eq_subst r t, bussForm_rename_eq_subst (liftRen r) φ, liftSubst_var_ren]
  | _, _, r, .exSharp t φ => by
      dsimp only [BussForm.rename, BussForm.subst]
      rw [pv1Term_rename_eq_subst r t, bussForm_rename_eq_subst (liftRen r) φ, liftSubst_var_ren]
  | _, _, r, .allSharp t φ => by
      dsimp only [BussForm.rename, BussForm.subst]
      rw [pv1Term_rename_eq_subst r t, bussForm_rename_eq_subst (liftRen r) φ, liftSubst_var_ren]

private theorem noCaptureSubstSO_len_of_fresh (x W : Nat) : ∀ {φ : SOForm},
    hasBoundStrSO W φ = false → noCaptureSubstSO x (.len W) φ = true
  | .s0 _, _ => rfl
  | .and _ _, h | .or _ _, h => by
      simp only [hasBoundStrSO, Bool.or_eq_false_iff] at h
      simp only [noCaptureSubstSO, Bool.and_eq_true]
      exact ⟨noCaptureSubstSO_len_of_fresh x W h.1, noCaptureSubstSO_len_of_fresh x W h.2⟩
  | .bAll z _ φ, h | .bEx z _ φ, h => by
      dsimp only [noCaptureSubstSO]
      split_ifs with hz
      · rfl
      · simp only [hasNumVarTerm, Bool.not_false, Bool.true_and]
        exact noCaptureSubstSO_len_of_fresh x W h
  | .exStr Z _ φ, h | .allStr Z _ φ, h => by
      simp only [hasBoundStrSO, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
      simp only [noCaptureSubstSO, NumTerm.hasStrVar, decide_eq_false (Ne.symm h.1),
        Bool.not_false, Bool.true_and]
      exact noCaptureSubstSO_len_of_fresh x W h.2

private theorem hasBoundStrSO_s0 (Z : Nat) (θ : SigmaB0Form) :
    hasBoundStrSO Z (.s0 θ) = false := rfl

private theorem v1_rsuvBussAux_rename_iff {ctx : Nat} (φ : BussForm ctx) (pol : Bool)
    (X : Nat) (sMap : Fin ctx → Nat) (nB₁ sB₁ nB₂ sB₂ : Nat) (Γ₀ : List SOForm)
    (hp₁ : 0 < nB₁) (hp₂ : 0 < nB₂)
    (hs₁ : ∀ j, Fin.cases X sMap j < sB₁ ∨ sB₁ + rsuvStrSpan (φ.rename Fin.succ) ≤ Fin.cases X sMap j)
    (hs₂ : ∀ i, sMap i < sB₂ ∨ sB₂ + rsuvStrSpan φ ≤ sMap i) :
    V1Iff Γ₀ (rsuvBussAux pol (Fin.cases X sMap) nB₁ sB₁ (φ.rename Fin.succ))
      (rsuvBussAux pol sMap nB₂ sB₂ φ) := by
  rw [bussForm_rename_eq_subst Fin.succ φ]
  refine v1_rsuvBussAux_subst_iff φ pol (fun i => .var (Fin.succ i))
    (Fin.cases X sMap) sMap nB₁ sB₁ nB₂ sB₂ Γ₀ hp₁ hp₂
    (by rw [← bussForm_rename_eq_subst]; exact hs₁) hs₂ fun i W nBw _ _ _ _ => ?_
  dsimp only [PV1Term.toFunc, pv1FuncEval, Fin.cases_succ]
  exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
      fun m0 => False.elim (List.not_mem_nil m0))
    (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
      fun m0 => False.elim (List.not_mem_nil m0))
    (v1_s0_1 (Γ := [binEqForm W (sMap i) nBw]) (d := binEqForm W (sMap i) 0) fun ρ σ h => by
      have ha := h _ List.mem_cons_self
      rw [sat_binEqForm, decide_eq_true_eq] at ha ⊢; exact ha)

private theorem v1_rsuvBussAux_substOne_iff {ctx : Nat} (φ : BussForm (ctx + 1)) (pol : Bool)
    (u : PV1Term false ctx) (W_u : Nat) (sMap : Fin ctx → Nat)
    (nB₁ sB₁ nB₂ sB₂ : Nat) (Γ₀ : List SOForm)
    (hp₁ : 0 < nB₁) (hp₂ : 0 < nB₂)
    (hs₁ : ∀ j, sMap j < sB₁ ∨ sB₁ + rsuvStrSpan (φ.subst (substOne u)) ≤ sMap j)
    (hs₂ : ∀ i, Fin.cases W_u sMap i < sB₂ ∨ sB₂ + rsuvStrSpan φ ≤ Fin.cases W_u sMap i)
    (hu_in : ∀ j, sMap j < sB₁ ∨ sB₁ + pv1StrSpan u.toFunc ≤ sMap j)
    (hW_u : W_u < sB₁ ∨ sB₁ + pv1StrSpan u.toFunc ≤ W_u)
    (h_eval : pv1FuncEval u.toFunc sMap W_u nB₁ sB₁ ∈ Γ₀) :
    V1Iff Γ₀ (rsuvBussAux pol sMap nB₁ sB₁ (φ.subst (substOne u)))
      (rsuvBussAux pol (Fin.cases W_u sMap) nB₂ sB₂ φ) := by
  refine v1_rsuvBussAux_subst_iff φ pol (substOne u) sMap (Fin.cases W_u sMap)
    nB₁ sB₁ nB₂ sB₂ Γ₀ hp₁ hp₂ hs₁ hs₂ fun i W nBw sBw hpw hInw hWw => ?_
  cases i using Fin.cases with
  | zero =>
      dsimp only [substOne, Fin.cases_zero]
      exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
          fun m1 => (List.mem_cons.mp m1).elim (· ▸ List.Mem.tail _ h_eval)
            fun m => List.Mem.tail _ m)
        (fun _ m => m)
        (v1_pv1Term_unique u sMap W W_u nBw sBw nB₁ sB₁ 0 hpw hp₁ hInw hWw hu_in hW_u)
  | succ j =>
      dsimp only [substOne, Fin.cases_succ, PV1Term.toFunc, pv1FuncEval]
      exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
          fun m0 => False.elim (List.not_mem_nil m0))
        (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
          fun m0 => False.elim (List.not_mem_nil m0))
        (v1_s0_1 (Γ := [binEqForm W (sMap j) nBw]) (d := binEqForm W (sMap j) 0) fun ρ σ h => by
          have ha := h _ List.mem_cons_self
          rw [sat_binEqForm, decide_eq_true_eq] at ha ⊢; exact ha)

private theorem v1_cut_allS0Valid : ∀ (L : List SigmaB0Form) {Γ Δ : List SOForm},
    (∀ g ∈ L, ∀ ρ σ, satSigmaB0 ρ σ g = true) →
    V1SOProof (L.map .s0 ++ Γ) Δ → V1SOProof Γ Δ
  | [], _, _, _, h => h
  | g :: gs, _Γ, _Δ, hval, h =>
    v1_cut1L (.s0 g)
      (.weaken (fun _ m => False.elim (List.not_mem_nil m)) (fun _ m => m)
        (v1_s0_valid [] [g] fun ρ σ _ => ⟨g, List.mem_cons_self, hval g List.mem_cons_self ρ σ⟩))
      (v1_cut_allS0Valid gs (fun x hx => hval x (List.Mem.tail _ hx))
        (.weaken (fun _ hx => (List.mem_cons.mp hx).elim
          (fun heq => heq ▸ List.mem_append_right _ List.mem_cons_self)
          fun hx' => (List.mem_append.mp hx').elim
            (fun hm => List.mem_append_left _ hm)
            fun hx'' => List.mem_append_right _ (List.Mem.tail _ hx''))
          (fun _ m => m) h))

private theorem v1_exB_term_le {ctx : Nat} (t : PV1Term false ctx) (sMap : Fin ctx → Nat)
    (W X nB sB nB' sB' : Nat) {Γ Δ : List SOForm} (hp : 0 < nB) (hp' : 0 < nB')
    (ht_in : ∀ i, sMap i < sB ∨ sB + pv1StrSpan t.toFunc ≤ sMap i)
    (ht_W : W < sB ∨ sB + pv1StrSpan t.toFunc ≤ W)
    (hs' : ∀ i : Fin (ctx + 1), Fin.cases X sMap i < sB')
    (hEval : pv1FuncEval t.toFunc sMap W nB sB ∈ Γ)
    (hLe : .s0 (binLeForm X W nB) ∈ Γ) :
    V1SOProof Γ (rsuvBussAux true (Fin.cases X sMap) nB' sB' (.le (.var 0) (t.rename Fin.succ)) :: Δ) := by
  dsimp only [rsuvBussAux]
  have hs_le : ∀ i, Fin.cases X sMap i < sB' ∨
      sB' + (2 + max (pv1StrSpan (PV1Term.var (b := false) (0 : Fin (ctx + 1))).toFunc)
        (pv1StrSpan (t.rename Fin.succ).toFunc)) ≤ Fin.cases X sMap i :=
    fun i => Or.inl (hs' i)
  have hat := atom_hsMap_of_span hs_le
  refine v1_rsuvAtom_intro true true (.var 0) (t.rename Fin.succ) (Fin.cases X sMap) nB' sB' 0
    hp' hat.1 hat.2.1 hat.2.2.1 hat.2.2.2 fun W₁ W₂ hW1 _ _ _ => ?_
  simp only [↓reduceIte]
  have hm2 := Nat.le_max_right (pv1StrSpan (PV1Term.var (b := false) (0 : Fin (ctx + 1))).toFunc)
    (pv1StrSpan (t.rename Fin.succ).toFunc)
  have hW1_f := Nat.lt_of_le_of_lt (Nat.le_max_right 0 _) hW1
  refine v1_cut1L (.s0 (binEqForm W₁ X 0))
    (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
        fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m)
      (v1_s0_1 (Γ := [binEqForm W₁ X nB']) (d := binEqForm W₁ X 0) fun ρ σ h => by
        have ha := h _ List.mem_cons_self; rw [sat_binEqForm, decide_eq_true_eq] at ha ⊢; exact ha)) ?_
  let L_eq : List SigmaB0Form := (List.finRange ctx).map fun i => binEqForm (sMap i) (sMap i) 0
  refine v1_cut1L (.s0 (binEqForm W₂ W 0))
    (v1_cut_allS0Valid L_eq (fun _ hg ρ σ => by
        rcases List.mem_map.mp hg with ⟨i, _, rfl⟩
        rw [sat_binEqForm, decide_eq_true_eq])
      (.weaken (fun _ mg => (List.mem_cons.mp mg).elim
          (· ▸ List.mem_append_right _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
          fun m1 => (List.mem_cons.mp m1).elim
            (· ▸ List.mem_append_right _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hEval))))
            fun m => List.mem_append_left _ m) (fun _ m => m)
        (v1_pv1Term_rename_unique t Fin.succ (Fin.cases X sMap) sMap W₂ W nB' (sB' + 2) nB sB 0
          hp' hp (fun j => Or.inl (Nat.lt_trans (hs' j) (by omega))) (Or.inr (by omega))
          ht_in ht_W fun i =>
            List.mem_map_of_mem (f := SOForm.s0) (List.mem_map_of_mem (List.mem_finRange i))))) ?_
  exact v1_s0_from_ctx (pre := [binEqForm W₂ W 0, binEqForm W₁ X 0, binLeForm X W nB])
    (fun g mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self) fun m1 =>
      (List.mem_cons.mp m1).elim (· ▸ List.Mem.tail _ List.mem_cons_self) fun m2 =>
        (List.mem_cons.mp m2).elim (· ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ hLe)))) fun m0 => False.elim (List.not_mem_nil m0))
    fun ρ σ hall => by
      have he2 := hall _ List.mem_cons_self
      have he1 := hall _ (List.Mem.tail _ List.mem_cons_self)
      have hle := hall _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
      rw [sat_binEqForm, decide_eq_true_eq] at he1 he2
      rw [sat_binLeForm, decide_eq_true_eq] at hle ⊢; omega

private theorem v1_exSharp_term_le {ctx : Nat} (t : PV1Term false ctx) (sMap : Fin ctx → Nat)
    (W Cw Xw vK jy nB_t sB_t nB_c nB' sB' : Nat) {Γ Δ : List SOForm}
    (hp_t : 0 < nB_t) (hp' : 0 < nB') (hWC : W ≠ Cw) (hvK_nc : vK ≠ nB_c) (hjy_nb' : jy ≠ nB')
    (ht_in : ∀ i, sMap i < sB_t ∨ sB_t + pv1StrSpan t.toFunc ≤ sMap i)
    (ht_W : W < sB_t ∨ sB_t + pv1StrSpan t.toFunc ≤ W)
    (hW_lt : W < sB')
    (hs' : ∀ i : Fin (ctx + 1), Fin.cases Xw sMap i < sB')
    (hEval : pv1FuncEval t.toFunc sMap W nB_t sB_t ∈ Γ)
    (hBitLen : .s0 (isBinBitLenForm W (.var vK) nB_c) ∈ Γ)
    (hJyLt : .s0 (.lt (.var jy) (.add (.var vK) .one)) ∈ Γ)
    (hXLen : .s0 (.eq (.len Xw) (.add (.len W) .one)) ∈ Γ)
    (hCtLen : .s0 (.eq (.len Cw) (.mul (.add (.add (.len W) .one) .one) (.add (.len W) .one))) ∈ Γ)
    (hRow : .s0 (.bAll nB' (.add (.len W) .one)
      (.iff (.mem (.var nB') Xw) (.mem (.add (.mul (.var jy) (.add (.len W) .one)) (.var nB')) Cw))) ∈ Γ)
    (hCt : .s0 (isCounterTableForm Cw W nB') ∈ Γ) :
    V1SOProof Γ (rsuvBussAux true (Fin.cases Xw sMap) nB' sB'
      (.le (.var 0) (bitLenTerm (t.rename Fin.succ))) :: Δ) := by
  dsimp only [rsuvBussAux]
  have hs_le : ∀ i, Fin.cases Xw sMap i < sB' ∨
      sB' + (2 + max (pv1StrSpan (PV1Term.var (b := false) (0 : Fin (ctx + 1))).toFunc)
        (pv1StrSpan (bitLenTerm (t.rename Fin.succ)).toFunc)) ≤ Fin.cases Xw sMap i :=
    fun i => Or.inl (hs' i)
  have hat := atom_hsMap_of_span hs_le
  refine v1_rsuvAtom_intro true true (.var 0) (bitLenTerm (t.rename Fin.succ)) (Fin.cases Xw sMap)
    nB' sB' 0 hp' hat.1 hat.2.1 hat.2.2.1 hat.2.2.2 fun W₁ W₂ hW1 _ _ _ => ?_
  simp only [↓reduceIte]
  have hW1_f := Nat.lt_of_le_of_lt (Nat.le_max_right 0 _) hW1
  have hm2 := Nat.le_max_right (pv1StrSpan (PV1Term.var (b := false) (0 : Fin (ctx + 1))).toFunc)
    (pv1StrSpan (bitLenTerm (t.rename Fin.succ)).toFunc)
  have hsp_b : 1 + max (pv1StrSpan bitLenFunc)
      (finMaxNat fun _ : Fin 1 => pv1StrSpan (t.rename Fin.succ).toFunc) ≤
      pv1StrSpan (bitLenTerm (t.rename Fin.succ)).toFunc := Nat.le_refl _
  have hle_b := Nat.le_max_left (pv1StrSpan bitLenFunc)
    (finMaxNat fun _ : Fin 1 => pv1StrSpan (t.rename Fin.succ).toFunc)
  have hle_t := le_finMaxNat (fun _ : Fin 1 => pv1StrSpan (t.rename Fin.succ).toFunc) 0
  have h_app_b : pv1StrSpan (PV1Term.app bitLenFunc fun _ => t.rename Fin.succ).toFunc =
      pv1StrSpan (bitLenTerm (t.rename Fin.succ)).toFunc := rfl
  refine v1_pv1Eval_app_elim bitLenFunc (fun _ => t.rename Fin.succ) (Fin.cases Xw sMap)
    W₂ nB' (sB' + 2) W₂ hat.2.1 (Or.inr (by rw [h_app_b]; omega))
    (List.Mem.tail _ List.mem_cons_self) fun mid hm _ => ?_
  have hm0 := Nat.lt_of_le_of_lt (Nat.le_max_right W₂ _) (hm 0)
  refine v1_pv1FuncEval_intro_fresh bitLenFunc (fun _ => W) nB' sB' 0 hp'
    (fun _ => Or.inl hW_lt) fun B' hB' => ?_
  have hB'_f := Nat.lt_of_le_of_lt (Nat.le_max_right 0 _) hB'
  have hB'_in := Nat.lt_of_le_of_lt (Nat.le_trans (le_finMaxNat (fun _ : Fin 1 => W) 0)
    (Nat.le_max_right _ _)) hB'_f
  have hB'_le : sB' + pv1StrSpan bitLenFunc ≤ B' :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hB'_f)
  let L_eq : List SigmaB0Form := (List.finRange ctx).map fun i => binEqForm (sMap i) (sMap i) 0
  refine v1_cut1L (.s0 (binEqForm B' W₂ 0))
    (v1_pv1FuncEval_unique_args bitLenFunc (fun _ => W) mid B' W₂ nB' sB' nB' (sB' + 3) 0 hp' hp'
      (fun _ => Or.inl hW_lt) (Or.inr hB'_le)
      (fun i => Or.inr (by have := hm i; omega)) (Or.inr (by omega))
      List.mem_cons_self (List.Mem.tail _ List.mem_cons_self) fun i =>
      v1_cut1L (.s0 (binEqForm (mid i) W 0))
        (v1_cut_allS0Valid L_eq (fun _ hg ρ σ => by
            rcases List.mem_map.mp hg with ⟨i, _, rfl⟩
            rw [sat_binEqForm, decide_eq_true_eq])
          (.weaken (fun _ mg => (List.mem_cons.mp mg).elim
              (· ▸ List.mem_append_right _ (List.Mem.tail _ (List.Mem.tail _ (mem_app_arg
                (args := fun _ : Fin 1 => t.rename Fin.succ) (mid := mid) (sN := sB' + 2) i))))
              fun m1 => (List.mem_cons.mp m1).elim
                (· ▸ List.mem_append_right _ (List.Mem.tail _
                  (mem_ca1 (List.Mem.tail _ (List.Mem.tail _ hEval)))))
                fun m => List.mem_append_left _ m) (fun _ m => m)
            (v1_pv1Term_rename_unique t Fin.succ (Fin.cases Xw sMap) sMap (mid i) W nB' (sB' + 3)
              nB_t sB_t 0 hp' hp_t (fun j => Or.inl (Nat.lt_trans (hs' j) (by omega)))
              (Or.inr (by have := hm i; omega)) ht_in ht_W fun i =>
                List.mem_map_of_mem (f := SOForm.s0) (List.mem_map_of_mem (List.mem_finRange i)))))
        (v1_s0_from_ctx (pre := [binEqForm (mid i) W 0])
          (fun g mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
            fun m0 => False.elim (List.not_mem_nil m0))
          fun ρ σ hall => by
            have ha := hall _ List.mem_cons_self
            rw [sat_binEqForm, decide_eq_true_eq] at ha ⊢; exact ha.symm)) ?_
  let yOut := max (nB_c + 2) (max vK (max jy nB')) + 1
  have hy_nb' : yOut ≠ nB' := by omega
  refine .cut (.bEx yOut ((NumTerm.len W).add .one)
      (.and (.s0 (isBinBitLenForm W (.var yOut) (yOut + 1)))
        (.s0 (rowEqBinForm B' Cw ((NumTerm.len W).add .one) (.var yOut) (yOut + 3)))))
    (v1_pv1Eval_bitLenFunc_withTable (fun _ => W) B' nB' sB' Cw nB' yOut (yOut + 1) (yOut + 3)
      hp' (by omega) hWC (by omega) (by omega) (by omega)
      (Or.inl hW_lt) (Or.inr hB'_le)
      (List.Mem.tail _ (List.Mem.tail _ (mem_ca1 (List.Mem.tail _ (List.Mem.tail _ hCtLen)))))
      (List.Mem.tail _ (List.Mem.tail _ (mem_ca1 (List.Mem.tail _ (List.Mem.tail _ hCt)))))
      (List.Mem.tail _ List.mem_cons_self)) ?_
  refine v1_bExL_any (max yOut 4) fun yB hyB _ => ?_
  have hyB_f : max yOut 4 < yB := hyB
  have hyB_out : yOut < yB := Nat.lt_of_le_of_lt (Nat.le_max_left yOut 4) hyB_f
  rw [substNumSO_and, substNumSO_s0, substNumSO_s0]
  refine v1_wSwapL ?_
  refine .andL ?_
  let fLtY : SigmaB0Form := .lt (.var yB) ((NumTerm.len W).add .one)
  let fBlY := (isBinBitLenForm W (.var yOut) (yOut + 1)).substNum yOut (.var yB)
  let fRowY := (rowEqBinForm B' Cw ((NumTerm.len W).add .one) (.var yOut) (yOut + 3)).substNum
    yOut (.var yB)
  let fRowX : SigmaB0Form := .bAll nB' ((NumTerm.len W).add .one)
    (.iff (.mem (.var nB') Xw) (.mem (.add (.mul (.var jy) ((NumTerm.len W).add .one)) (.var nB')) Cw))
  let fCtLen : SigmaB0Form :=
    .eq (.len Cw) (.mul (.add (.add (.len W) .one) .one) (.add (.len W) .one))
  refine v1_s0_from_ctx (pre := [fLtY, fBlY, fRowY, binEqForm B' W₂ 0, binEqForm W₁ Xw nB',
      isBinBitLenForm W (.var vK) nB_c, .lt (.var jy) (.add (.var vK) .one),
      .eq (.len Xw) (.add (.len W) .one), fCtLen, fRowX, isCounterTableForm Cw W nB'])
    (fun g mg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mg
      rcases mg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)
      · exact List.mem_cons_self
      · exact List.Mem.tail _ List.mem_cons_self
      · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
      · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (mem_ca1 List.mem_cons_self)))))
      · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (mem_ca1 (List.Mem.tail _ (List.Mem.tail _ hBitLen)))))))
      · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (mem_ca1 (List.Mem.tail _ (List.Mem.tail _ hJyLt)))))))
      · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (mem_ca1 (List.Mem.tail _ (List.Mem.tail _ hXLen)))))))
      · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (mem_ca1 (List.Mem.tail _ (List.Mem.tail _ hCtLen)))))))
      · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (mem_ca1 (List.Mem.tail _ (List.Mem.tail _ hRow)))))))
      · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (mem_ca1 (List.Mem.tail _ (List.Mem.tail _ hCt))))))))
    fun ρ σ hall => by
      simp only [List.mem_cons, forall_eq_or_imp, List.not_mem_nil, false_implies] at hall
      obtain ⟨hLt, hBlY, hRowY, hBW2, hWX, hBlV, hJy, hXL, hCL, hRX, hCT, _⟩ := hall
      dsimp only [fLtY, fBlY, fRowY, fCtLen, fRowX] at hLt hBlY hRowY hCL hRX
      rw [satSigmaB0_substNum, sat_isBinBitLenForm_var (by omega : yOut ≠ yOut + 1),
        decide_eq_true_eq, updateEnv_same] at hBlY
      dsimp only [NumTerm.eval, NumTerm.evalLen] at hBlY
      rw [sat_isBinBitLenForm_var hvK_nc, decide_eq_true_eq] at hBlV
      dsimp only [satSigmaB0] at hLt hJy hXL hCL
      rw [decide_eq_true_eq] at hLt hJy hXL hCL
      dsimp only [NumTerm.eval, NumTerm.evalLen] at hLt hJy hXL hCL
      have hCT' := sat_isCounterTableForm hWC hCL hCT
      rw [satSigmaB0_substNum, sat_rowEqBinForm (by dsimp [NumTerm.maxVar]; omega)
          (fun a => by dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by omega)])
          (by dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_same]; omega)
          (fun r hr j hj => by
            dsimp only [NumTerm.eval, NumTerm.evalLen] at hr hj; exact hCT' r hr j hj),
        decide_eq_true_eq] at hRowY
      dsimp only [NumTerm.eval, NumTerm.evalLen] at hRowY; rw [updateEnv_same] at hRowY
      rw [sat_binEqForm, decide_eq_true_eq] at hBW2 hWX
      have hJy_le_len : ρ jy ≤ (σ W).length := by
        have hbl_le : bitLen (binWordToNat (σ W)) ≤ (σ W).length := bitLen_binWordToNat_le _
        omega
      have hJy_lt_pow : ρ jy < 2 ^ ((σ W).length + 1) :=
        Nat.lt_of_le_of_lt hJy_le_len (Nat.lt_of_lt_of_le Nat.lt_two_pow_self
          (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))
      simp only [satSigmaB0, List.all_eq_true, List.mem_range, satSigmaB0_iff, beq_iff_eq,
        NumTerm.eval, NumTerm.evalLen, updateEnv_same, updateEnv_ne _ _ hjy_nb'] at hRX
      have hX_bits : ∀ i < (σ W).length + 1,
          OracleCircuit.lookup (σ Xw) i = (ρ jy).testBit i := fun i hi => by
        rw [hRX i hi, hCT' (ρ jy) (by omega) i hi]
      have hX_val : binWordToNat (σ Xw) = ρ jy := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [testBit_binWordToNat]
        rcases Nat.lt_or_ge i ((σ W).length + 1) with hi | hi
        · exact hX_bits i hi
        · have hiX : (σ Xw).length ≤ i := by omega
          have hiJ : (ρ jy).testBit i = false := Nat.testBit_lt_two_pow
            (Nat.lt_of_lt_of_le hJy_lt_pow (Nat.pow_le_pow_right (by decide) hi))
          unfold OracleCircuit.lookup; rw [List.getElem?_eq_none hiX, hiJ]; rfl
      rw [sat_binLeForm, decide_eq_true_eq]; omega

private theorem v1_witness_le_bitLen_nat {ctx : Nat} (t u : PV1Term false ctx) (sMap : Fin ctx → Nat)
    (W U nB_t sB_t nB_u sB_u : Nat) {Γ Δ : List SOForm}
    (hp_t : 0 < nB_t) (hp_u : 0 < nB_u)
    (hsMap : ∀ i, sMap i < sB_t ∨ sB_t + rsuvStrSpan (.le u (bitLenTerm t)) ≤ sMap i)
    (hu_in : ∀ i, sMap i < sB_u ∨ sB_u + pv1StrSpan u.toFunc ≤ sMap i)
    (hU : U < sB_u ∨ sB_u + pv1StrSpan u.toFunc ≤ U)
    (ht_in : ∀ i, sMap i < sB_t ∨ sB_t + pv1StrSpan t.toFunc ≤ sMap i)
    (hW : W < sB_t ∨ sB_t + pv1StrSpan t.toFunc ≤ W)
    (hEvalT : pv1FuncEval t.toFunc sMap W nB_t sB_t ∈ Γ)
    (hEvalU : pv1FuncEval u.toFunc sMap U nB_u sB_u ∈ Γ)
    (hLe : V1SOProof Γ (rsuvBussAux true sMap nB_t sB_t (.le u (bitLenTerm t)) :: Δ))
    (floorStr floorNum : Nat)
    (hcont : ∀ Cw vK jy nR : Nat,
      floorStr < Cw → W < Cw → U < Cw → maxStrList Γ < Cw → maxStrList Δ < Cw →
      floorNum < vK → vK < jy → jy + 2 < nR →
      V1SOProof
        (.s0 (.eq (.len Cw) (.mul (.add (.add (.len W) .one) .one) (.add (.len W) .one))) ::
         .s0 (isCounterTableForm Cw W nR) ::
         .s0 (isBinBitLenForm W (.var vK) nR) ::
         .s0 (.lt (.var jy) (.add (.var vK) .one)) ::
         .s0 (rowEqBinForm U Cw (.add (.len W) .one) (.var jy) nR) :: Γ) Δ) :
    V1SOProof Γ Δ := by
  have hm_u := Nat.le_max_left (pv1StrSpan u.toFunc) (pv1StrSpan (bitLenTerm t).toFunc)
  have hm_bt := Nat.le_max_right (pv1StrSpan u.toFunc) (pv1StrSpan (bitLenTerm t).toFunc)
  have hsp_b : 1 + max (pv1StrSpan bitLenFunc) (finMaxNat fun _ : Fin 1 => pv1StrSpan t.toFunc) ≤
      pv1StrSpan (bitLenTerm t).toFunc := Nat.le_refl _
  have hle_b := Nat.le_max_left (pv1StrSpan bitLenFunc) (finMaxNat fun _ : Fin 1 => pv1StrSpan t.toFunc)
  have hle_t := le_finMaxNat (fun _ : Fin 1 => pv1StrSpan t.toFunc) 0
  have h_app_b : pv1StrSpan (PV1Term.app bitLenFunc fun _ => t).toFunc =
      pv1StrSpan (bitLenTerm t).toFunc := rfl
  refine v1_pv1FuncEval_intro_fresh bitLenFunc (fun _ => W) nB_t (W + 1)
    (max floorStr (max U (maxStrList Γ))) hp_t (fun _ => Or.inl (Nat.lt_succ_self W)) fun B hB => ?_
  have hB_f := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hB
  have hB_le : W + 1 + pv1StrSpan bitLenFunc ≤ B :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hB_f)
  refine .cut (.s0 (binLeForm U B 1)) ?_ ?_
  · refine .cut (rsuvBussAux true sMap nB_t sB_t (.le u (bitLenTerm t)))
      (.weaken (fun _ m => List.Mem.tail _ m)
        (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
          fun m => List.Mem.tail _ (List.Mem.tail _ m)) hLe) ?_
    have hat := atom_hsMap_of_span hsMap
    dsimp only [rsuvBussAux]
    refine v1_rsuvAtom_elim true true u (bitLenTerm t) sMap nB_t sB_t B hat.2.2.1 hat.2.2.2
      fun W₁ W₂ hW1 _ _ _ => ?_
    simp only [↓reduceIte]
    have hW1_f := Nat.lt_of_le_of_lt (Nat.le_max_right B _) hW1
    refine v1_pv1Eval_app_elim bitLenFunc (fun _ => t) sMap W₂ nB_t (sB_t + 2) W₂
      hat.2.1 (Or.inr (by rw [h_app_b]; omega))
      (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)) fun mid hm _ => ?_
    have hm0 := Nat.lt_of_le_of_lt (Nat.le_max_right W₂ _) (hm 0)
    refine v1_cut1L (.s0 (binEqForm U W₁ 0))
      (.weaken (fun _ mg => (List.mem_cons.mp mg).elim
          (· ▸ mem_ca1 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ hEvalU)))))
          fun m1 => (List.mem_cons.mp m1).elim
            (· ▸ mem_ca1 (List.Mem.tail _ List.mem_cons_self))
            fun m => List.Mem.tail _ m) (fun _ m => m)
        (v1_pv1Term_unique u sMap U W₁ nB_u sB_u nB_t (sB_t + 2) 0 hp_u hp_t hu_in hU
          hat.1 (Or.inr (by omega)))) ?_
    refine v1_cut1L (.s0 (binEqForm B W₂ 0))
      (v1_pv1FuncEval_unique_args bitLenFunc (fun _ => W) mid B W₂ nB_t (W + 1) nB_t (sB_t + 3) 0
        hp_t hp_t (fun _ => Or.inl (Nat.lt_succ_self W)) (Or.inr hB_le)
        (fun i => Or.inr (by have := hm i; omega)) (Or.inr (by omega))
        (List.Mem.tail _ (mem_ca1 (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ List.mem_cons_self)))))
        (List.Mem.tail _ List.mem_cons_self) fun i =>
        v1_pv1Term_unique t sMap W (mid i) nB_t sB_t nB_t (sB_t + 3) 0 hp_t hp_t ht_in hW
          (fun j => (hat.2.1 j).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
          (Or.inr (by have := hm i; omega)) |>.weaken
          (fun _ mg => (List.mem_cons.mp mg).elim
            (· ▸ List.Mem.tail _ (mem_ca1 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
              (List.Mem.tail _ hEvalT))))))
            fun m1 => (List.mem_cons.mp m1).elim
              (· ▸ List.Mem.tail _ (List.Mem.tail _ (mem_app_arg (args := fun _ : Fin 1 => t) i)))
              fun m => List.Mem.tail _ m)
          (fun _ m => m)) ?_
    exact v1_s0_from_ctx (pre := [binEqForm B W₂ 0, binEqForm U W₁ 0, binLeForm W₁ W₂ nB_t])
      (fun g mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self) fun m1 =>
        (List.mem_cons.mp m1).elim (· ▸ List.Mem.tail _ List.mem_cons_self) fun m2 =>
          (List.mem_cons.mp m2).elim (· ▸ List.Mem.tail _ (List.Mem.tail _
            (mem_ca1 List.mem_cons_self))) fun m0 => False.elim (List.not_mem_nil m0))
      fun ρ σ hall => by
        have hb := hall _ List.mem_cons_self
        have hu := hall _ (List.Mem.tail _ List.mem_cons_self)
        have hle := hall _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
        rw [sat_binEqForm, decide_eq_true_eq] at hb hu
        rw [sat_binLeForm, decide_eq_true_eq] at hle ⊢; omega
  let flC := max floorStr (max B (max U (max W (max (maxStrList Γ) (maxStrList Δ))))) + 1
  let nR0 := max floorNum (max (maxNumList Γ) (maxNumList Δ)) + 10
  refine .cut (.exStr flC (.mul (.add (.add (.len W) .one) .one) (.add (.len W) .one))
      (.s0 (isCounterTableForm flC W nR0)))
    (v1_counterTable_exists W flC nR0 (by omega)) ?_
  refine v1_exStrL_any flC fun Cw hCw _ => ?_
  have hCw_fl : flC < Cw := hCw
  have hCw_neW : W ≠ Cw := by omega
  have hct_clean : V1SOProof
      (.s0 (.eq (.len Cw) (.mul (.add (.add (.len W) .one) .one) (.add (.len W) .one))) ::
       .s0 (renameStrS0 flC Cw (isCounterTableForm flC W nR0)) ::
       .s0 (binLeForm U B 1) :: pv1FuncEval bitLenFunc (fun _ => W) B nB_t (W + 1) :: Γ)
      [.s0 (isCounterTableForm Cw W nR0)] :=
    .weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.Mem.tail _ List.mem_cons_self)
        fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m)
      (v1_s0_1 (Γ := [renameStrS0 flC Cw (isCounterTableForm flC W nR0)])
        (d := isCounterTableForm Cw W nR0) fun ρ σ hall => by
          have ha := hall _ List.mem_cons_self
          have hren : renameStrS0 flC Cw (isCounterTableForm flC W nR0) =
              isCounterTableForm Cw W nR0 := by
            dsimp only [isCounterTableForm, SigmaB0Form.xorForm, SigmaB0Form.iff,
              SigmaB0Form.imp, renameStrS0, renameStrTerm]
            simp only [show W ≠ flC by omega, ↓reduceIte]
          rwa [hren] at ha)
  refine v1_cut1L (.s0 (isCounterTableForm Cw W nR0)) hct_clean ?_
  let yOut := nR0 + 4
  refine .cut (.bEx yOut ((NumTerm.len W).add .one)
      (.and (.s0 (isBinBitLenForm W (.var yOut) (yOut + 1)))
        (.s0 (rowEqBinForm B Cw ((NumTerm.len W).add .one) (.var yOut) (yOut + 3)))))
    (v1_pv1Eval_bitLenFunc_withTable (fun _ => W) B nB_t (W + 1) Cw nR0 yOut (yOut + 1) (yOut + 3)
      hp_t (by omega) hCw_neW (by omega) (by omega) (by omega)
      (Or.inl (Nat.lt_succ_self W)) (Or.inr hB_le)
      (List.Mem.tail _ List.mem_cons_self) List.mem_cons_self
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))) ?_
  refine v1_bExL_any yOut fun vK hvK _ => ?_
  have hvK_f : yOut < vK := hvK
  rw [substNumSO_and, substNumSO_s0, substNumSO_s0]
  refine v1_wSwapL ?_
  refine .andL ?_
  let fLtK : SigmaB0Form := .lt (.var vK) ((NumTerm.len W).add .one)
  let fBlK := (isBinBitLenForm W (.var yOut) (yOut + 1)).substNum yOut (.var vK)
  let fRowB := (rowEqBinForm B Cw ((NumTerm.len W).add .one) (.var yOut) (yOut + 3)).substNum
    yOut (.var vK)
  let fCtLen : SigmaB0Form :=
    .eq (.len Cw) (.mul (.add (.add (.len W) .one) .one) (.add (.len W) .one))
  let nB_r := vK + 6
  refine v1_cut1L (.s0 (rowLeBinForm U Cw ((NumTerm.len W).add .one) (.var vK) nB_r))
    (v1_s0_from_ctx (pre := [fLtK, fBlK, fRowB, fCtLen, isCounterTableForm Cw W nR0,
        binLeForm U B 1])
      (fun g mg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mg
        rcases mg with rfl | rfl | rfl | rfl | rfl | rfl
        · exact List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)
        · exact List.mem_cons_self
        · exact List.Mem.tail _ List.mem_cons_self
        · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
        · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
        · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))))
      fun ρ σ hall => by
        simp only [List.mem_cons, forall_eq_or_imp, List.not_mem_nil, false_implies] at hall
        obtain ⟨hLt, hBl, hRow, hCL, hCT, hUB, _⟩ := hall
        dsimp only [fLtK, fBlK, fRowB, fCtLen] at hLt hBl hRow hCL
        dsimp only [satSigmaB0] at hLt hCL; rw [decide_eq_true_eq] at hLt hCL
        dsimp only [NumTerm.eval, NumTerm.evalLen] at hLt hCL
        have hCT' := sat_isCounterTableForm hCw_neW hCL hCT
        rw [satSigmaB0_substNum, sat_rowEqBinForm (by dsimp [NumTerm.maxVar]; omega)
            (fun a => by dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by omega)])
            (by dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_same]; omega)
            (fun r hr j hj => by
              dsimp only [NumTerm.eval, NumTerm.evalLen] at hr hj; exact hCT' r hr j hj),
          decide_eq_true_eq] at hRow
        dsimp only [NumTerm.eval, NumTerm.evalLen] at hRow; rw [updateEnv_same] at hRow
        rw [sat_binLeForm, decide_eq_true_eq] at hUB
        rw [sat_rowLeBinForm (by dsimp [NumTerm.maxVar]; omega)
            (fun a => by dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by omega)])
            (fun a b => by
              dsimp only [NumTerm.eval, NumTerm.evalLen]
              rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)])
            (by dsimp only [NumTerm.eval, NumTerm.evalLen]; omega)
            (fun r hr j hj => by
              dsimp only [NumTerm.eval, NumTerm.evalLen] at hr hj; exact hCT' r hr j hj),
          decide_eq_true_eq]
        dsimp only [NumTerm.eval, NumTerm.evalLen]; omega) ?_
  let nJ0 := vK + 1
  refine .cut (.bEx nJ0 (.add (.var vK) .one)
      (.s0 (rowEqBinForm U Cw ((NumTerm.len W).add .one) (.var nJ0) nB_r)))
    (v1_cut1L (.s0 (.le (.var vK) ((NumTerm.len W).add .one)))
      (v1_s0_from_ctx (pre := [fLtK])
        (fun g mg => (List.mem_cons.mp mg).elim
          (· ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
          fun m0 => False.elim (List.not_mem_nil m0))
        fun ρ σ hall => by
          have ha := hall _ List.mem_cons_self
          dsimp only [fLtK, satSigmaB0] at ha ⊢; rw [decide_eq_true_eq] at ha ⊢
          dsimp only [NumTerm.eval, NumTerm.evalLen] at ha ⊢; omega)
      (v1_nat_of_binLe hCw_neW (by omega) (by omega) (by omega)
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))))
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ List.mem_cons_self)))))
        List.mem_cons_self
        (List.Mem.tail _ List.mem_cons_self))) ?_
  refine v1_bExL_any nB_r fun jy hjy _ => ?_
  have hjy_f : nB_r < jy := hjy
  let nR := jy + 4
  have h_bl_nR : V1SOProof
      (.s0 (.lt (.var jy) (.add (.var vK) .one)) ::
       .s0 ((rowEqBinForm U Cw ((NumTerm.len W).add .one) (.var nJ0) nB_r).substNum nJ0 (.var jy)) ::
       .s0 (rowLeBinForm U Cw ((NumTerm.len W).add .one) (.var vK) nB_r) ::
       .s0 fBlK :: .s0 fRowB :: .s0 fLtK :: .s0 (isCounterTableForm Cw W nR0) ::
       .s0 fCtLen :: .s0 (renameStrS0 flC Cw (isCounterTableForm flC W nR0)) ::
       .s0 (binLeForm U B 1) :: pv1FuncEval bitLenFunc (fun _ => W) B nB_t (W + 1) :: Γ)
      [.s0 (isBinBitLenForm W (.var vK) nR)] :=
    v1_s0_from_ctx (pre := [fBlK])
      (fun g mg => (List.mem_cons.mp mg).elim
        (· ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
        fun m0 => False.elim (List.not_mem_nil m0))
      fun ρ σ hall => by
        have ha := hall _ List.mem_cons_self
        dsimp only [fBlK] at ha
        rw [satSigmaB0_substNum, sat_isBinBitLenForm_var (by omega : yOut ≠ yOut + 1),
          decide_eq_true_eq, updateEnv_same] at ha
        rw [sat_isBinBitLenForm_var (by omega : vK ≠ nR), decide_eq_true_eq]; exact ha
  have h_ct_nR : V1SOProof
      (.s0 (.lt (.var jy) (.add (.var vK) .one)) ::
       .s0 ((rowEqBinForm U Cw ((NumTerm.len W).add .one) (.var nJ0) nB_r).substNum nJ0 (.var jy)) ::
       .s0 (rowLeBinForm U Cw ((NumTerm.len W).add .one) (.var vK) nB_r) ::
       .s0 fBlK :: .s0 fRowB :: .s0 fLtK :: .s0 (isCounterTableForm Cw W nR0) ::
       .s0 fCtLen :: .s0 (renameStrS0 flC Cw (isCounterTableForm flC W nR0)) ::
       .s0 (binLeForm U B 1) :: pv1FuncEval bitLenFunc (fun _ => W) B nB_t (W + 1) :: Γ)
      [.s0 (isCounterTableForm Cw W nR)] :=
    v1_s0_from_ctx (pre := [fCtLen, isCounterTableForm Cw W nR0])
      (fun g mg => (List.mem_cons.mp mg).elim
        (· ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))))))
        fun m1 => (List.mem_cons.mp m1).elim
          (· ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))))
          fun m0 => False.elim (List.not_mem_nil m0))
      fun ρ σ hall => by
        have hcl := hall _ List.mem_cons_self
        have hct := hall _ (List.Mem.tail _ List.mem_cons_self)
        dsimp only [fCtLen, satSigmaB0] at hcl; rw [decide_eq_true_eq] at hcl
        dsimp only [NumTerm.eval, NumTerm.evalLen] at hcl
        have hCT' := sat_isCounterTableForm hCw_neW hcl hct
        have hspec := counterTableWord_spec ρ σ Cw W nR hCw_neW
        have hbits := hspec.2.2 (counterTableWord ((σ W).length + 1)) hspec.1 hspec.2.1
        have heq : σ Cw = counterTableWord ((σ W).length + 1) := by
          apply List.ext_getElem (by rw [hcl, hspec.1])
          intro k hk1 hk2
          have hL : 0 < (σ W).length + 1 := Nat.succ_pos _
          have hlen_c : (σ Cw).length = ((σ W).length + 1 + 1) * ((σ W).length + 1) := hcl
          have hr : k / ((σ W).length + 1) ≤ (σ W).length + 1 :=
            Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hL).mpr (by rw [← hlen_c]; exact hk1))
          have hj : k % ((σ W).length + 1) < (σ W).length + 1 := Nat.mod_lt k hL
          have hdiv : k / ((σ W).length + 1) * ((σ W).length + 1) +
              k % ((σ W).length + 1) = k := by rw [Nat.mul_comm, Nat.div_add_mod]
          have hb1 := hCT' _ hr _ hj
          have hb2 := hbits _ hr _ hj
          rw [hdiv] at hb1 hb2
          unfold OracleCircuit.lookup at hb1 hb2
          rw [List.getElem?_eq_getElem hk1] at hb1
          rw [List.getElem?_eq_getElem hk2] at hb2
          exact by simpa using hb1.trans hb2.symm
        have hupd : updateEnv σ Cw (counterTableWord ((σ W).length + 1)) = σ := funext fun Y => by
          dsimp only [updateEnv]; split_ifs with h <;> simp [h, heq]
        have hsat := hspec.2.1
        rwa [hupd] at hsat
  have h_row_nR : V1SOProof
      (.s0 (.lt (.var jy) (.add (.var vK) .one)) ::
       .s0 ((rowEqBinForm U Cw ((NumTerm.len W).add .one) (.var nJ0) nB_r).substNum nJ0 (.var jy)) ::
       .s0 (rowLeBinForm U Cw ((NumTerm.len W).add .one) (.var vK) nB_r) ::
       .s0 fBlK :: .s0 fRowB :: .s0 fLtK :: .s0 (isCounterTableForm Cw W nR0) ::
       .s0 fCtLen :: .s0 (renameStrS0 flC Cw (isCounterTableForm flC W nR0)) ::
       .s0 (binLeForm U B 1) :: pv1FuncEval bitLenFunc (fun _ => W) B nB_t (W + 1) :: Γ)
      [.s0 (rowEqBinForm U Cw ((NumTerm.len W).add .one) (.var jy) nR)] :=
    v1_s0_from_ctx (pre := [(rowEqBinForm U Cw ((NumTerm.len W).add .one) (.var nJ0) nB_r).substNum
          nJ0 (.var jy),
        fLtK, fBlK, fCtLen, isCounterTableForm Cw W nR0,
        .lt (.var jy) (.add (.var vK) .one)])
      (fun g mg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mg
        rcases mg with rfl | rfl | rfl | rfl | rfl | rfl
        · exact List.Mem.tail _ List.mem_cons_self
        · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ List.mem_cons_self))))
        · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
        · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))))
        · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))))
        · exact List.mem_cons_self)
      fun ρ σ hall => by
        simp only [List.mem_cons, forall_eq_or_imp, List.not_mem_nil, false_implies] at hall
        obtain ⟨hrow, hlt, hbl, hcl, hct, hjy, _⟩ := hall
        dsimp only [fLtK, fBlK, fCtLen] at hlt hbl hcl
        dsimp only [satSigmaB0] at hlt hcl hjy; rw [decide_eq_true_eq] at hlt hcl hjy
        dsimp only [NumTerm.eval, NumTerm.evalLen] at hlt hcl hjy
        have hCT' := sat_isCounterTableForm hCw_neW hcl hct
        rw [satSigmaB0_substNum, sat_rowEqBinForm (by dsimp [NumTerm.maxVar]; omega)
            (fun a => by dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by omega)])
            (by dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_same]; omega)
            (fun r hr j hj => by
              dsimp only [NumTerm.eval, NumTerm.evalLen] at hr hj; exact hCT' r hr j hj),
          decide_eq_true_eq] at hrow
        dsimp only [NumTerm.eval, NumTerm.evalLen] at hrow; rw [updateEnv_same] at hrow
        rw [sat_rowEqBinForm (by dsimp [NumTerm.maxVar]; omega)
            (fun a => by dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by omega)])
            (by dsimp only [NumTerm.eval, NumTerm.evalLen]; omega)
            (fun r hr j hj => by
              dsimp only [NumTerm.eval, NumTerm.evalLen] at hr hj; exact hCT' r hr j hj),
          decide_eq_true_eq]
        exact hrow
  refine v1_cut1L (.s0 (isBinBitLenForm W (.var vK) nR)) h_bl_nR ?_
  refine v1_cut1L (.s0 (isCounterTableForm Cw W nR))
    (.weaken (fun _ m => List.Mem.tail _ m) (fun _ m => m) h_ct_nR) ?_
  refine v1_cut1L (.s0 (rowEqBinForm U Cw ((NumTerm.len W).add .one) (.var jy) nR))
    (.weaken (fun _ m => List.Mem.tail _ (List.Mem.tail _ m)) (fun _ m => m) h_row_nR) ?_
  exact .weaken (fun _ mg => by
      simp only [List.mem_cons] at mg
      rcases mg with rfl | rfl | rfl | rfl | rfl | mg'
      · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))))))))
      · exact List.Mem.tail _ List.mem_cons_self
      · exact List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)
      · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
      · exact List.mem_cons_self
      · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
              (List.Mem.tail _ (List.Mem.tail _ mg'))))))))))))))
    (fun _ m => m)
    (hcont Cw vK jy nR (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega))

private theorem v1_rsuvBussAux_substHalf_iff {ctx : Nat} (φ : BussForm (ctx + 1)) (pol : Bool)
    (H X : Nat) (sMap : Fin ctx → Nat) (nB₁ sB₁ nB₂ sB₂ nH : Nat) (Γ₀ : List SOForm)
    (hp₁ : 0 < nB₁) (hp₂ : 0 < nB₂) (hpH : 0 < nH)
    (hs₁ : ∀ j, Fin.cases X sMap j < sB₁ ∨
      sB₁ + rsuvStrSpan (φ.subst (substZeroInPlace (halfTerm (.var 0)))) ≤ Fin.cases X sMap j)
    (hs₂ : ∀ i, Fin.cases H sMap i < sB₂ ∨ sB₂ + rsuvStrSpan φ ≤ Fin.cases H sMap i)
    (h_half : .s0 (codeEqOutForm (fun _ : Fin 1 => X) (.half (.cvar 0)) H nH) ∈ Γ₀) :
    V1Iff Γ₀
      (rsuvBussAux pol (Fin.cases X sMap) nB₁ sB₁ (φ.subst (substZeroInPlace (halfTerm (.var 0)))))
      (rsuvBussAux pol (Fin.cases H sMap) nB₂ sB₂ φ) := by
  refine v1_rsuvBussAux_subst_iff φ pol (substZeroInPlace (halfTerm (.var 0)))
    (Fin.cases X sMap) (Fin.cases H sMap) nB₁ sB₁ nB₂ sB₂ Γ₀ hp₁ hp₂ hs₁ hs₂
    fun i W nBw sBw hpw hInw hWw => ?_
  cases i using Fin.cases with
  | zero =>
      dsimp only [substZeroInPlace, Fin.cases_zero, halfTerm, PV1Term.toFunc]
      refine v1_pv1Eval_app_elim .half (fun _ => .var 0) (Fin.cases X sMap) W nBw sBw W
        hInw hWw List.mem_cons_self fun mid _ _ => ?_
      refine v1_s0_from_ctx (pre := [codeEqOutForm mid (.half (.cvar 0)) W nBw,
          binEqForm (mid 0) X nBw, codeEqOutForm (fun _ : Fin 1 => X) (.half (.cvar 0)) H nH])
        (fun g mg => (List.mem_cons.mp mg).elim
          (· ▸ List.mem_cons_self) fun m1 => (List.mem_cons.mp m1).elim
          (· ▸ List.Mem.tail _ List.mem_cons_self)
          fun m2 => (List.mem_cons.mp m2).elim
            (· ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ h_half)))
            fun m0 => False.elim (List.not_mem_nil m0))
        fun ρ σ hall => by
          have hw := hall _ List.mem_cons_self
          have hm0 := hall _ (List.Mem.tail _ List.mem_cons_self)
          have hh := hall _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
          rw [sat_codeEqOutForm_pub _ _ ρ σ W nBw hpw, decide_eq_true_eq] at hw
          rw [sat_binEqForm, decide_eq_true_eq] at hm0
          rw [sat_codeEqOutForm_pub _ _ ρ σ H nH hpH, decide_eq_true_eq] at hh
          rw [sat_binEqForm, decide_eq_true_eq]
          change binWordToNat (σ W) = binWordToNat (σ (mid 0)) / 2 at hw
          change binWordToNat (σ H) = binWordToNat (σ X) / 2 at hh
          rw [hw, hm0, ← hh]
  | succ j =>
      dsimp only [substZeroInPlace, Fin.cases_succ, PV1Term.toFunc, pv1FuncEval]
      exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
          fun m0 => False.elim (List.not_mem_nil m0))
        (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
          fun m0 => False.elim (List.not_mem_nil m0))
        (v1_s0_1 (Γ := [binEqForm W (sMap j) nBw]) (d := binEqForm W (sMap j) 0) fun ρ σ h => by
          have ha := h _ List.mem_cons_self
          rw [sat_binEqForm, decide_eq_true_eq] at ha ⊢; exact ha)

private theorem numTerm_eval_update_of_gt {x v : Nat} : ∀ (t : NumTerm),
    t.maxVar < x → ∀ (ρ : Nat → Nat) (σ : Nat → List Bool),
    t.eval (updateEnv ρ x v) σ = t.eval ρ σ
  | .zero, _, _, _ | .one, _, _, _ | .len _, _, _, _ => rfl
  | .var y, h, ρ, _ => by
      dsimp only [NumTerm.maxVar] at h; dsimp only [NumTerm.eval, NumTerm.evalLen]
      exact updateEnv_ne ρ v (by omega)
  | .add a b, h, ρ, σ => by
      dsimp only [NumTerm.maxVar] at h; dsimp only [NumTerm.eval, NumTerm.evalLen]
      exact congrArg₂ (· + ·) (numTerm_eval_update_of_gt a (by omega) ρ σ)
        (numTerm_eval_update_of_gt b (by omega) ρ σ)
  | .mul a b, h, ρ, σ => by
      dsimp only [NumTerm.maxVar] at h; dsimp only [NumTerm.eval, NumTerm.evalLen]
      exact congrArg₂ (· * ·) (numTerm_eval_update_of_gt a (by omega) ρ σ)
        (numTerm_eval_update_of_gt b (by omega) ρ σ)

private def shiftedPrefixBit (Zt dVar : Nat) (tK : NumTerm) (iBit : Nat) : SigmaB0Form :=
  .or (.and (.le (.len Zt) tK) (.mem (.var iBit) Zt))
    (.and (.lt tK (.len Zt))
      (.bEx dVar (.add (.len Zt) .one)
        (.and (.eq (.add (.var dVar) tK) (.len Zt))
          (.mem (.add (.var iBit) (.var dVar)) Zt))))

private def shiftedPrefixForm (Zt X dVar iBit : Nat) (tK : NumTerm) : SigmaB0Form :=
  .bAll iBit (.len Zt) (.iff (.mem (.var iBit) X) (shiftedPrefixBit Zt dVar tK iBit))

private theorem hasStrVar_shiftedPrefixBit (Zt X dVar iBit : Nat) (tK : NumTerm)
    (hZX : Zt ≠ X) (htX : tK.hasStrVar X = false) :
    (shiftedPrefixBit Zt dVar tK iBit).hasStrVar X = false := by
  dsimp only [shiftedPrefixBit, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  simp only [htX, decide_eq_false hZX, Bool.or_false]

private theorem sat_shiftedPrefixBit {Zt dVar iBit : Nat} {tK : NumTerm}
    (hid : iBit ≠ dVar)
    (hti : ∀ v ρ σ, tK.eval (updateEnv ρ iBit v) σ = tK.eval ρ σ)
    (htd : ∀ v ρ σ, tK.eval (updateEnv ρ dVar v) σ = tK.eval ρ σ)
    (ρ : Nat → Nat) (σ : Nat → List Bool) (i : Nat) :
    satSigmaB0 (updateEnv ρ iBit i) σ (shiftedPrefixBit Zt dVar tK iBit) =
      if (σ Zt).length ≤ tK.eval ρ σ then OracleCircuit.lookup (σ Zt) i
      else OracleCircuit.lookup (σ Zt) (i + ((σ Zt).length - tK.eval ρ σ)) := by
  dsimp only [shiftedPrefixBit, satSigmaB0]
  have hkt : tK.eval (updateEnv ρ iBit i) σ = tK.eval ρ σ := hti i ρ σ
  have hkt_d : ∀ d, tK.eval (updateEnv (updateEnv ρ iBit i) dVar d) σ = tK.eval ρ σ := fun d => by
    rw [htd d (updateEnv ρ iBit i) σ, hti i ρ σ]
  by_cases hk : (σ Zt).length ≤ tK.eval ρ σ
  · have hle : satSigmaB0 (updateEnv ρ iBit i) σ (.le (.len Zt) tK) = true := by
      dsimp only [satSigmaB0]
      rw [hkt]; dsimp only [NumTerm.eval, NumTerm.evalLen]; exact decide_eq_true hk
    have hlt : satSigmaB0 (updateEnv ρ iBit i) σ (.lt tK (.len Zt)) = false := by
      dsimp only [satSigmaB0]
      rw [hkt]; dsimp only [NumTerm.eval, NumTerm.evalLen]; exact decide_eq_false (Nat.not_lt.mpr hk)
    dsimp only [satSigmaB0] at hle hlt
    rw [hle, hlt, Bool.true_and, Bool.false_and, Bool.or_false]
    simp only [hk, ↓reduceIte]
    dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_same]
  · have hlt_nat : tK.eval ρ σ < (σ Zt).length := Nat.lt_of_not_le hk
    have hle : satSigmaB0 (updateEnv ρ iBit i) σ (.le (.len Zt) tK) = false := by
      dsimp only [satSigmaB0]
      rw [hkt]; dsimp only [NumTerm.eval, NumTerm.evalLen]; exact decide_eq_false hk
    have hlt : satSigmaB0 (updateEnv ρ iBit i) σ (.lt tK (.len Zt)) = true := by
      dsimp only [satSigmaB0]
      rw [hkt]; dsimp only [NumTerm.eval, NumTerm.evalLen]; exact decide_eq_true hlt_nat
    dsimp only [satSigmaB0] at hle hlt
    rw [hle, hlt, Bool.false_and, Bool.true_and, Bool.false_or]
    simp only [hk, ↓reduceIte]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨d, _, heq, hmem⟩
      change NumTerm.eval (updateEnv (updateEnv ρ iBit i) dVar d) σ (.add (.var dVar) tK) =
        NumTerm.eval (updateEnv (updateEnv ρ iBit i) dVar d) σ (.len Zt) at heq
      change OracleCircuit.lookup (σ Zt)
        (NumTerm.eval (updateEnv (updateEnv ρ iBit i) dVar d) σ (.add (.var iBit) (.var dVar))) = true at hmem
      have hdv : NumTerm.eval (updateEnv (updateEnv ρ iBit i) dVar d) σ (.add (.var dVar) tK) =
          d + tK.eval ρ σ := by
        dsimp only [NumTerm.eval, NumTerm.evalLen]
        rw [updateEnv_same]; exact congrArg (d + ·) (hkt_d d)
      have hiv : NumTerm.eval (updateEnv (updateEnv ρ iBit i) dVar d) σ (.add (.var iBit) (.var dVar)) =
          i + d := by
        dsimp only [NumTerm.eval, NumTerm.evalLen]
        rw [updateEnv_ne _ _ hid, updateEnv_same, updateEnv_same]
      have hlz : NumTerm.eval (updateEnv (updateEnv ρ iBit i) dVar d) σ (.len Zt) =
          (σ Zt).length := rfl
      rw [hdv, hlz] at heq
      rw [hiv] at hmem
      have hd : d = (σ Zt).length - tK.eval ρ σ := by omega
      rwa [← hd]
    · intro hmem
      refine ⟨(σ Zt).length - tK.eval ρ σ, ?_, ?_, ?_⟩
      · change (σ Zt).length - tK.eval ρ σ < (σ Zt).length + 1; omega
      · have hkt_len : NumTerm.evalLen (updateEnv (updateEnv ρ iBit i) dVar
            ((σ Zt).length - NumTerm.evalLen ρ (fun X => (σ X).length) tK))
            (fun X => (σ X).length) tK =
            NumTerm.evalLen ρ (fun X => (σ X).length) tK := hkt_d _
        have hlt_len : NumTerm.evalLen ρ (fun X => (σ X).length) tK < (σ Zt).length := hlt_nat
        dsimp only [NumTerm.eval, NumTerm.evalLen]
        rw [updateEnv_same, hkt_len]; omega
      · dsimp only [NumTerm.eval, NumTerm.evalLen]
        rw [updateEnv_ne _ _ hid, updateEnv_same, updateEnv_same]; exact hmem

private theorem binWordToNat_of_shiftedPrefixForm {Zt X dVar iBit : Nat} {tK : NumTerm}
    (hid : iBit ≠ dVar)
    (hti : ∀ v ρ σ, tK.eval (updateEnv ρ iBit v) σ = tK.eval ρ σ)
    (htd : ∀ v ρ σ, tK.eval (updateEnv ρ dVar v) σ = tK.eval ρ σ)
    {ρ : Nat → Nat} {σ : Nat → List Bool}
    (hlen : (σ X).length = (σ Zt).length)
    (hsat : satSigmaB0 ρ σ (shiftedPrefixForm Zt X dVar iBit tK) = true) :
    binWordToNat (σ X) =
      if (σ Zt).length ≤ tK.eval ρ σ then binWordToNat (σ Zt)
      else binWordToNat (σ Zt) / 2 ^ ((σ Zt).length - tK.eval ρ σ) := by
  dsimp only [shiftedPrefixForm, satSigmaB0] at hsat
  simp only [List.all_eq_true, List.mem_range, satSigmaB0_iff, satSigmaB0, NumTerm.eval,
    NumTerm.evalLen, updateEnv_same, beq_iff_eq] at hsat
  split_ifs with hk
  · apply Nat.eq_of_testBit_eq; intro i
    rw [testBit_binWordToNat, testBit_binWordToNat]
    rcases Nat.lt_or_ge i (σ Zt).length with hi | hi
    · have hb := hsat i hi
      rw [sat_shiftedPrefixBit hid hti htd] at hb; simp only [hk, ↓reduceIte] at hb; exact hb
    · unfold OracleCircuit.lookup
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none hi]
  · apply Nat.eq_of_testBit_eq; intro i
    rw [testBit_binWordToNat, Nat.testBit_div_two_pow, testBit_binWordToNat]
    rcases Nat.lt_or_ge i (σ Zt).length with hi | hi
    · have hb := hsat i hi
      rw [sat_shiftedPrefixBit hid hti htd] at hb; simp only [hk, ↓reduceIte] at hb; exact hb
    · have hiX : (σ X).length ≤ i := by omega
      have hid_ge : (σ Zt).length ≤ i + ((σ Zt).length - tK.eval ρ σ) := by omega
      unfold OracleCircuit.lookup
      rw [List.getElem?_eq_none hiX, List.getElem?_eq_none hid_ge]

private theorem v1_shiftedPrefix_exists {Γ Δ : List SOForm}
    (Zt X dVar iBit : Nat) (tK : NumTerm)
    (hZX : Zt ≠ X) (htX : tK.hasStrVar X = false) (hti : 0 < iBit) :
    V1SOProof Γ (.exStr X (.len Zt) (.s0 (shiftedPrefixForm Zt X dVar iBit tK)) :: Δ) :=
  .compR X iBit (.len Zt) (shiftedPrefixBit Zt dVar tK iBit)
    (by dsimp [NumTerm.hasStrVar]; exact decide_eq_false hZX)
    (hasStrVar_shiftedPrefixBit Zt X dVar iBit tK hZX htX)
    (by dsimp [NumTerm.maxVar]; exact hti)

private theorem renameStrS0_binLeForm_right (Y W A nB : Nat) (hAY : A ≠ Y) :
    renameStrS0 Y W (binLeForm A Y nB) = binLeForm A W nB := by
  dsimp only [binLeForm, binEqForm, SigmaB0Form.imp, SigmaB0Form.iff,
    renameStrS0, renameStrTerm]
  simp only [hAY, ↓reduceIte]

private theorem renameStrS0_binLeForm_left (Y W B nB : Nat) (hBY : B ≠ Y) :
    renameStrS0 Y W (binLeForm Y B nB) = binLeForm W B nB := by
  dsimp only [binLeForm, binEqForm, SigmaB0Form.imp, SigmaB0Form.iff,
    renameStrS0, renameStrTerm]
  simp only [hBY, ↓reduceIte]

private theorem renameStrS0_isBinBitLenForm_eq (Y W nB₁ nB₂ : Nat) :
    renameStrS0 Y W (isBinBitLenForm Y (.var nB₁) nB₂) = isBinBitLenForm W (.var nB₁) nB₂ := by
  dsimp only [isBinBitLenForm, maxBitLenPredForm, SigmaB0Form.imp, renameStrS0, renameStrTerm]
  simp only [↓reduceIte]

private theorem renameFreeStrSO_bindNumToBinForm_eq (Y W yVar Zt C Xnew nB : Nat) (body : SOForm)
    (hZY : Zt ≠ Y) (hCY : C ≠ Y) (hXY : Xnew ≠ Y) :
    renameFreeStrSO Y W (bindNumToBinForm yVar Zt C Xnew nB body) =
      bindNumToBinForm yVar Zt C Xnew nB (renameFreeStrSO Y W body) := by
  dsimp only [bindNumToBinForm, renameFreeStrSO, renameStrS0, SigmaB0Form.iff, SigmaB0Form.imp, renameStrTerm]
  have hct : renameStrS0 Y W (isCounterTableForm C Zt nB) = isCounterTableForm C Zt nB := by
    dsimp only [isCounterTableForm, SigmaB0Form.xorForm, SigmaB0Form.iff, SigmaB0Form.imp,
      renameStrS0, renameStrTerm]
    simp only [hZY, hCY, ↓reduceIte]
  simp only [hZY, hCY, hXY, hct, ↓reduceIte]

private theorem v1_rsuv_exBL {ctx : Nat} (t : PV1Term false ctx) (φ : BussForm (ctx + 1))
    (sMap : Fin ctx → Nat) (nB sB : Nat) {Γ₀ Δ₀ : List SOForm}
    (hp : 0 < nB) (hs : ∀ i, sMap i < sB)
    (hbody : ∀ X sB', (∀ j, Fin.cases X sMap j < sB') →
      V1SOProof (rsuvBussAux true (Fin.cases X sMap) nB sB' (.le (.var 0) (t.rename Fin.succ)) ::
        rsuvBussAux true (Fin.cases X sMap) nB sB' φ :: Γ₀) Δ₀) :
    V1SOProof (rsuvBussAux true sMap nB sB (.exB t φ) :: Γ₀) Δ₀ := by
  dsimp only [rsuvBussAux, rsuvQuantBAux]; simp only [↓reduceIte]
  refine v1_bindPV1Term_elim_any t sMap sB nB (sB + 2) (sB + 2 + pv1StrSpan t.toFunc) _
    (by omega) (fun i => by have := hs i; omega) fun W hWs _ => ?_
  have hW_lt : sB + 2 + pv1StrSpan t.toFunc < W := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hWs
  have hFreeB : hasFreeStrSO sB (rsuvBussAux true (Fin.cases (sB + 1) sMap) nB (sB + 2) φ) = false :=
    hasFreeStrSO_rsuvBussAux _ _ _ _ _ _ fun i => by
      cases i using Fin.cases with
      | zero => exact Nat.ne_of_lt (Nat.lt_succ_self sB) |>.symm
      | succ j => exact Nat.ne_of_lt (hs j)
  have hren1 : renameFreeStrSO sB W
      (.exStr (sB + 1) (.len sB)
        (.and (.s0 (binLeForm (sB + 1) sB nB)) (rsuvBussAux true (Fin.cases (sB + 1) sMap) nB (sB + 2) φ))) =
      .exStr (sB + 1) (.len W)
        (.and (.s0 (binLeForm (sB + 1) W nB)) (rsuvBussAux true (Fin.cases (sB + 1) sMap) nB (sB + 2) φ)) := by
    dsimp only [renameFreeStrSO, renameStrTerm]
    simp only [show sB + 1 ≠ sB by omega, ↓reduceIte, renameFreeStrSO_unused hFreeB,
      renameStrS0_binLeForm_right sB W (sB + 1) nB (by omega)]
  rw [hren1]
  refine v1_wSwapL ?_
  refine v1_exStrL_any (max W (max (sB + 2 + max (pv1StrSpan t.toFunc) (rsuvStrSpan φ))
      (max (maxStrList Γ₀) (maxStrList Δ₀)))) fun X hX _ => ?_
  have hX_W : W < X := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hX
  have hX_sp : sB + 2 + max (pv1StrSpan t.toFunc) (rsuvStrSpan φ) < X :=
    Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hX)
  rw [renameFreeStrSO_and, renameFreeStrSO_s0, renameStrS0_binLeForm_left (sB + 1) X W nB (by omega)]
  have hbody_eq : renameFreeStrSO (sB + 1) X (rsuvBussAux true (Fin.cases (sB + 1) sMap) nB (sB + 2) φ) =
      rsuvBussAux true (Fin.cases X sMap) nB (sB + 2) φ := by
    rw [renameFreeStrSO_rsuvBussAux (sB + 1) X φ true (Fin.cases (sB + 1) sMap) nB (sB + 2) (Or.inl (by omega))]
    congr 1; funext i; cases i using Fin.cases with
    | zero => simp
    | succ j => have := hs j; simp [show sMap j ≠ sB + 1 by omega]
  rw [hbody_eq]
  refine v1_wSwapL ?_
  refine .andL ?_
  let sB' := X + 1
  have hs' : ∀ j : Fin (ctx + 1), Fin.cases X sMap j < sB' := fun j => by
    cases j using Fin.cases with
    | zero => exact Nat.lt_succ_self X
    | succ k => have := hs k; exact Nat.lt_trans this (by omega)
  have hα := v1_rsuvBussAux_alpha φ true (Fin.cases X sMap) nB (sB + 2) nB sB' [] hp hp
    (fun j => by
      cases j using Fin.cases with
      | zero => dsimp only [Fin.cases_zero]; exact Or.inr (by omega)
      | succ k => dsimp only [Fin.cases_succ]; have := hs k; exact Or.inl (by omega))
    (fun j => Or.inl (hs' j))
  refine v1_cut1L (rsuvBussAux true (Fin.cases X sMap) nB sB' φ)
    (.weaken (fun _ mg => (List.mem_cons.mp mg).elim
        (· ▸ List.Mem.tail _ List.mem_cons_self) fun m0 => False.elim (List.not_mem_nil m0))
      (fun _ m => m) hα.1) ?_
  refine v1_cut1L (rsuvBussAux true (Fin.cases X sMap) nB sB' (.le (.var 0) (t.rename Fin.succ)))
    (v1_exB_term_le t sMap W X nB (sB + 2) nB sB' hp hp (fun i => Or.inl (by have := hs i; omega))
      (Or.inr (by omega)) hs'
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))
      (List.Mem.tail _ List.mem_cons_self)) ?_
  exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim
      (· ▸ List.mem_cons_self) fun m1 => (List.mem_cons.mp m1).elim
        (· ▸ List.Mem.tail _ List.mem_cons_self) fun mg' =>
          List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _ mg')))))))
    (fun _ m => m) (hbody X sB' hs')

private theorem v1_rsuv_exBR {ctx : Nat} (t u : PV1Term false ctx) (φ : BussForm (ctx + 1))
    (sMap : Fin ctx → Nat) (nB sB : Nat) {Γ₀ Δ₀ : List SOForm}
    (hp : 0 < nB) (hs : ∀ i, sMap i < sB)
    (hLe : V1SOProof Γ₀ (rsuvBussAux true sMap nB sB (.le u t) :: Δ₀))
    (hBody : V1SOProof Γ₀ (rsuvBussAux true sMap nB sB (φ.subst (substOne u)) :: Δ₀)) :
    V1SOProof Γ₀ (rsuvBussAux true sMap nB sB (.exB t φ) :: Δ₀) := by
  dsimp only [rsuvBussAux, rsuvQuantBAux]; simp only [↓reduceIte]
  refine v1_pv1FuncEval_intro_fresh u.toFunc sMap nB sB
    (max (sB + 2 + max (pv1StrSpan u.toFunc) (rsuvStrSpan φ)) (max (maxStrList Γ₀) (maxStrList Δ₀)))
    hp (fun i => Or.inl (hs i)) fun U hU => ?_
  have hU_lt : max (sB + 2 + max (pv1StrSpan u.toFunc) (rsuvStrSpan φ))
      (max (maxStrList Γ₀) (maxStrList Δ₀)) < U :=
    Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hU
  refine v1_bindPV1Term_exists_any t sMap sB nB (sB + 2) _ (sB + 2 + pv1StrSpan t.toFunc) hp
    (fun i => Or.inl (by have := hs i; omega))
    (by omega) (fun i => by have := hs i; omega) fun W hW => ?_
  have hW_max : maxStrVarSO (.exStr (sB + 1) (.len sB) (.and (.s0 (binLeForm (sB + 1) sB nB))
      (rsuvBussAux true (Fin.cases (sB + 1) sMap) nB (sB + 2) φ))) < W :=
    Nat.lt_of_le_of_lt (Nat.le_max_right _ _) (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hW)
  have hW_s2 : sB + 2 + pv1StrSpan t.toFunc < W :=
    Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hW
  have hFreeB : hasFreeStrSO sB (rsuvBussAux true (Fin.cases (sB + 1) sMap) nB (sB + 2) φ) = false :=
    hasFreeStrSO_rsuvBussAux _ _ _ _ _ _ fun i => by
      cases i using Fin.cases with
      | zero => dsimp only [Fin.cases_zero]; omega
      | succ j => dsimp only [Fin.cases_succ]; have := hs j; omega
  have hren1 : renameFreeStrSO sB W
      (.exStr (sB + 1) (.len sB)
        (.and (.s0 (binLeForm (sB + 1) sB nB)) (rsuvBussAux true (Fin.cases (sB + 1) sMap) nB (sB + 2) φ))) =
      .exStr (sB + 1) (.len W)
        (.and (.s0 (binLeForm (sB + 1) W nB)) (rsuvBussAux true (Fin.cases (sB + 1) sMap) nB (sB + 2) φ)) := by
    dsimp only [renameFreeStrSO, renameStrTerm]
    simp only [show sB + 1 ≠ sB by omega, ↓reduceIte, renameFreeStrSO_unused hFreeB,
      renameStrS0_binLeForm_right sB W (sB + 1) nB (by omega)]
  rw [hren1]
  have hle_uw : V1SOProof
      (pv1FuncEval t.toFunc sMap W nB (sB + 2) ::
       .s0 (.eq (.len W) (polyBoundNumTerm (lenPoly t.toFunc) (sumInputLens sMap))) ::
       pv1FuncEval u.toFunc sMap U nB sB :: Γ₀)
      (.s0 (binLeForm U W 1) :: Δ₀) := by
    refine .cut (rsuvBussAux true sMap nB sB (.le u t))
      (.weaken (fun _ mg => List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ mg)))
        (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self) fun m => List.Mem.tail _ (List.Mem.tail _ m))
        hLe) ?_
    have hat := atom_hsMap_of_span (t₁ := u) (t₂ := t) fun i => Or.inl (hs i)
    dsimp only [rsuvBussAux]
    refine v1_rsuvAtom_elim true true u t sMap nB sB (max U W) hat.2.2.1 hat.2.2.2
      fun W₁ W₂ hW1 _ _ _ => ?_
    simp only [↓reduceIte]
    have hW1_f := Nat.lt_of_le_of_lt (Nat.le_max_right (max U W) _) hW1
    refine v1_cut1L (.s0 (binEqForm U W₁ 0))
      (.weaken (fun _ mg => (List.mem_cons.mp mg).elim
          (· ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ List.mem_cons_self)))))
          fun m1 => (List.mem_cons.mp m1).elim
            (· ▸ List.Mem.tail _ List.mem_cons_self) fun m => List.Mem.tail _ m) (fun _ m => m)
        (v1_pv1Term_unique u sMap U W₁ nB sB nB (sB + 2) 0 hp hp (fun i => Or.inl (hs i))
          (Or.inr (by omega)) hat.1 (Or.inr (by omega)))) ?_
    refine v1_cut1L (.s0 (binEqForm W W₂ 0))
      (.weaken (fun _ mg => (List.mem_cons.mp mg).elim
          (· ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))
          fun m1 => (List.mem_cons.mp m1).elim
            (· ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
            fun m => List.Mem.tail _ m) (fun _ m => m)
        (v1_pv1Term_unique t sMap W W₂ nB (sB + 2) nB (sB + 2) 0 hp hp
          (fun i => Or.inl (by have := hs i; omega)) (Or.inr (by omega)) hat.2.1 (Or.inr (by omega)))) ?_
    exact v1_s0_from_ctx (pre := [binEqForm W W₂ 0, binEqForm U W₁ 0, binLeForm W₁ W₂ nB])
      (fun g mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self) fun m1 =>
        (List.mem_cons.mp m1).elim (· ▸ List.Mem.tail _ List.mem_cons_self) fun m2 =>
          (List.mem_cons.mp m2).elim (· ▸ List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
            fun m0 => False.elim (List.not_mem_nil m0))
      fun ρ σ hall => by
        have hw := hall _ List.mem_cons_self
        have hu := hall _ (List.Mem.tail _ List.mem_cons_self)
        have hle := hall _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
        rw [sat_binEqForm, decide_eq_true_eq] at hw hu
        rw [sat_binLeForm, decide_eq_true_eq] at hle ⊢; omega
  refine .cut (.s0 (binLeForm U W 1))
    (.weaken (fun _ m => m) (fun _ md => (List.mem_cons.mp md).elim
        (· ▸ List.mem_cons_self) fun m => List.Mem.tail _ (List.Mem.tail _ m)) hle_uw) ?_
  let Γ_pre : List SOForm :=
    .s0 (binLeForm U W 1) ::
    pv1FuncEval t.toFunc sMap W nB (sB + 2) ::
    .s0 (.eq (.len W) (polyBoundNumTerm (lenPoly t.toFunc) (sumInputLens sMap))) ::
    pv1FuncEval u.toFunc sMap U nB sB :: Γ₀
  let Δ_post : List SOForm :=
    .exStr (sB + 1) (.len W)
      (.and (.s0 (binLeForm (sB + 1) W nB)) (rsuvBussAux true (Fin.cases (sB + 1) sMap) nB (sB + 2) φ)) :: Δ₀
  let X := max U (max W (max (sB + 2 + rsuvStrSpan φ)
    (max (maxStrList Γ_pre) (maxStrList Δ_post)))) + 10
  refine v1_trunc_word_exists X (by omega) (by omega)
    (by dsimp only [X, Γ_pre]; omega) (by dsimp only [X, Δ_post]; omega) List.mem_cons_self ?_
  have hFreeB2 : hasBoundStrSO X (.and (.s0 (binLeForm (sB + 1) W nB))
      (rsuvBussAux true (Fin.cases (sB + 1) sMap) nB (sB + 2) φ)) = false := by
    dsimp only [hasBoundStrSO]
    exact (Bool.false_or _).trans (hasBoundStrSO_rsuvBussAux _ _ _ _ _ _ (Or.inr (by omega)))
  refine .exStrR X hFreeB2 (.ax List.mem_cons_self List.mem_cons_self) ?_
  rw [renameFreeStrSO_and, renameFreeStrSO_s0, renameStrS0_binLeForm_left (sB + 1) X W nB (by omega)]
  have hbody_eq : renameFreeStrSO (sB + 1) X (rsuvBussAux true (Fin.cases (sB + 1) sMap) nB (sB + 2) φ) =
      rsuvBussAux true (Fin.cases X sMap) nB (sB + 2) φ := by
    rw [renameFreeStrSO_rsuvBussAux (sB + 1) X φ true (Fin.cases (sB + 1) sMap) nB (sB + 2) (Or.inl (by omega))]
    congr 1; funext i; cases i using Fin.cases with
    | zero => simp
    | succ j => have := hs j; simp [show sMap j ≠ sB + 1 by omega]
  rw [hbody_eq]
  refine .andR ?_ ?_
  · exact v1_s0_from_ctx (pre := [binEqForm X U 1, binLeForm U W 1])
      (fun g mg => (List.mem_cons.mp mg).elim
        (· ▸ List.Mem.tail _ List.mem_cons_self)
        fun m1 => (List.mem_cons.mp m1).elim
          (· ▸ List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
          fun m0 => False.elim (List.not_mem_nil m0))
      fun ρ σ hall => by
        have hx := hall _ List.mem_cons_self
        have hle := hall _ (List.Mem.tail _ List.mem_cons_self)
        rw [sat_binEqForm, decide_eq_true_eq] at hx
        rw [sat_binLeForm, decide_eq_true_eq] at hle ⊢; omega
  · have hsub1 := v1_rsuvBussAux_substOne_iff φ true u U sMap nB sB nB (sB + 2)
      (.s0 (.eq (.len X) (.len W)) :: .s0 (binEqForm X U 1) :: Γ_pre) hp hp
      (fun j => Or.inl (hs j))
      (fun i => by
        cases i using Fin.cases with
        | zero => dsimp only [Fin.cases_zero]; exact Or.inr (by omega)
        | succ k => dsimp only [Fin.cases_succ]; have := hs k; exact Or.inl (by omega))
      (fun j => Or.inl (hs j)) (Or.inr (by omega))
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))))
    have hcong := v1_rsuvBussAux_strCongr φ true (Fin.cases U sMap) (Fin.cases X sMap)
      nB (sB + 2) nB (sB + 2) (.s0 (.eq (.len X) (.len W)) :: .s0 (binEqForm X U 1) :: Γ_pre) hp hp
      (fun i => by
        cases i using Fin.cases with
        | zero => dsimp only [Fin.cases_zero]; exact Or.inr (by omega)
        | succ k => dsimp only [Fin.cases_succ]; have := hs k; exact Or.inl (by omega))
      (fun i => by
        cases i using Fin.cases with
        | zero => dsimp only [Fin.cases_zero]; exact Or.inr (by omega)
        | succ k => dsimp only [Fin.cases_succ]; have := hs k; exact Or.inl (by omega))
      fun i => by
        cases i using Fin.cases with
        | zero =>
            dsimp only [Fin.cases_zero]
            exact v1_s0_from_ctx (pre := [binEqForm X U 1])
              (fun g mg => (List.mem_cons.mp mg).elim
                (· ▸ List.Mem.tail _ List.mem_cons_self) fun m0 => False.elim (List.not_mem_nil m0))
              fun ρ σ hall => by
                have hx := hall _ List.mem_cons_self
                rw [sat_binEqForm, decide_eq_true_eq] at hx ⊢; exact hx.symm
        | succ k =>
            dsimp only [Fin.cases_succ]
            exact v1_s0_from_ctx (pre := [])
              (fun _ m0 => False.elim (List.not_mem_nil m0))
              fun ρ σ _ => by rw [sat_binEqForm, decide_eq_true_eq]
    refine .cut (rsuvBussAux true sMap nB sB (φ.subst (substOne u)))
      (.weaken (fun _ m => List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ m))))))
        (fun _ md => (List.mem_cons.mp md).elim
          (· ▸ List.mem_cons_self) fun m' => List.Mem.tail _ (List.Mem.tail _ m'))
        hBody) ?_
    refine .cut (rsuvBussAux true (Fin.cases U sMap) nB (sB + 2) φ)
      (.weaken (fun _ m => m)
        (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
          fun m0 => False.elim (List.not_mem_nil m0))
        hsub1.1) ?_
    exact .weaken (fun _ m => (List.mem_cons.mp m).elim
        (· ▸ List.mem_cons_self) fun m' => List.Mem.tail _ (List.Mem.tail _ m'))
      (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
        fun m0 => False.elim (List.not_mem_nil m0))
      hcong.1

private theorem rsuvQuantSharp_rename_W (useEx : Bool) (nB sB W : Nat) (B : SOForm)
    (_hW : sB + 2 < W) (hFB : hasFreeStrSO sB B = false) :
    renameFreeStrSO sB W (.bEx nB (.add (.len sB) .one)
      (.and (.s0 (isBinBitLenForm sB (.var nB) (nB + 2)))
        (if useEx then .bEx (nB + 1) (.add (.var nB) .one)
            (bindNumToBinForm (nB + 1) sB (sB + 1) (sB + 2) (nB + 2) B)
         else .bAll (nB + 1) (.add (.var nB) .one)
            (bindNumToBinForm (nB + 1) sB (sB + 1) (sB + 2) (nB + 2) B)))) =
    .bEx nB (.add (.len W) .one)
      (.and (.s0 (isBinBitLenForm W (.var nB) (nB + 2)))
        (if useEx then .bEx (nB + 1) (.add (.var nB) .one)
            (bindNumToBinForm (nB + 1) W (sB + 1) (sB + 2) (nB + 2) B)
         else .bAll (nB + 1) (.add (.var nB) .one)
            (bindNumToBinForm (nB + 1) W (sB + 1) (sB + 2) (nB + 2) B))) := by
  have hbl := renameStrS0_isBinBitLenForm_eq sB W nB (nB + 2)
  have hbn := renameFreeStrSO_bindNumToBinForm_base (Zt := sB) (W := W) (C := sB + 1)
    (Xnew := sB + 2) (yVar := nB + 1) (nRec := nB + 2) B (by omega) (by omega) hFB
  cases useEx <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
    dsimp only [renameFreeStrSO, renameStrTerm] <;>
    simp only [↓reduceIte, hbl, hbn]

private theorem rsuvQuantSharp_rename_W_ex (nB sB W : Nat) (B : SOForm)
    (hW : sB + 2 < W) (hFB : hasFreeStrSO sB B = false) :
    renameFreeStrSO sB W (.bEx nB (.add (.len sB) .one)
      (.and (.s0 (isBinBitLenForm sB (.var nB) (nB + 2)))
        (.bEx (nB + 1) (.add (.var nB) .one)
          (bindNumToBinForm (nB + 1) sB (sB + 1) (sB + 2) (nB + 2) B)))) =
    .bEx nB (.add (.len W) .one)
      (.and (.s0 (isBinBitLenForm W (.var nB) (nB + 2)))
        (.bEx (nB + 1) (.add (.var nB) .one)
          (bindNumToBinForm (nB + 1) W (sB + 1) (sB + 2) (nB + 2) B))) := by
  simpa using rsuvQuantSharp_rename_W true nB sB W B hW hFB

private theorem rsuvQuantSharp_rename_W_all (nB sB W : Nat) (B : SOForm)
    (hW : sB + 2 < W) (hFB : hasFreeStrSO sB B = false) :
    renameFreeStrSO sB W (.bEx nB (.add (.len sB) .one)
      (.and (.s0 (isBinBitLenForm sB (.var nB) (nB + 2)))
        (.bAll (nB + 1) (.add (.var nB) .one)
          (bindNumToBinForm (nB + 1) sB (sB + 1) (sB + 2) (nB + 2) B)))) =
    .bEx nB (.add (.len W) .one)
      (.and (.s0 (isBinBitLenForm W (.var nB) (nB + 2)))
        (.bAll (nB + 1) (.add (.var nB) .one)
          (bindNumToBinForm (nB + 1) W (sB + 1) (sB + 2) (nB + 2) B))) := by
  simpa using rsuvQuantSharp_rename_W false nB sB W B hW hFB

private theorem v1_bindNumToBin_drop_quant (useEx : Bool) (nB W sB1 sB2 vK : Nat)
    (body : SOForm) (hb : maxNumVarSO body < vK) (hnb : nB + 4 < vK)
    (hFreeK : hasFreeNumSO nB body = false) :
    V1Iff []
      (if useEx then
        .bEx (nB + 1) (.add (.var vK) .one)
          (substNumSO nB (.var vK) (bindNumToBinForm (nB + 1) W sB1 sB2 (nB + 2) body))
       else
        .bAll (nB + 1) (.add (.var vK) .one)
          (substNumSO nB (.var vK) (bindNumToBinForm (nB + 1) W sB1 sB2 (nB + 2) body)))
      (if useEx then
        .bEx (nB + 1) (.add (.var vK) .one) (bindNumToBinForm (nB + 1) W sB1 sB2 (nB + 2) body)
       else
        .bAll (nB + 1) (.add (.var vK) .one) (bindNumToBinForm (nB + 1) W sB1 sB2 (nB + 2) body)) := by
  cases useEx <;> simp only [↓reduceIte, Bool.false_eq_true]
  · refine v1_bAll_congr 0 (v1_s0_from_ctx (pre := []) (fun _ m0 => False.elim (List.not_mem_nil m0))
        fun _ _ _ => by dsimp [satSigmaB0]; exact decide_eq_true rfl)
      fun y _ _ _ _ _ _ => ?_
    have hd := v1_subst2_bindNumToBinForm_drop (z := nB) (y := nB + 1) (Zt := W)
      (C := sB1) (Xnew := sB2) (nRec := nB + 2) (k := vK) (j := y) (body := body)
      (by omega) hFreeK (by
        have hm := maxNumVarSO_bindNumToBinForm (nB + 1) W sB1 sB2 (nB + 2) body; omega)
    exact ⟨.weaken (fun _ m => (List.mem_cons.mp m).elim (· ▸ List.mem_cons_self) fun m0 =>
        False.elim (List.not_mem_nil m0)) (fun _ m => m) hd.1,
      .weaken (fun _ m => (List.mem_cons.mp m).elim (· ▸ List.mem_cons_self) fun m0 =>
        False.elim (List.not_mem_nil m0)) (fun _ m => m) hd.2⟩
  · refine v1_bEx_congr 0 (v1_s0_from_ctx (pre := []) (fun _ m0 => False.elim (List.not_mem_nil m0))
        fun _ _ _ => by dsimp [satSigmaB0]; exact decide_eq_true rfl)
      fun y _ _ _ _ _ _ => ?_
    have hd := v1_subst2_bindNumToBinForm_drop (z := nB) (y := nB + 1) (Zt := W)
      (C := sB1) (Xnew := sB2) (nRec := nB + 2) (k := vK) (j := y) (body := body)
      (by omega) hFreeK (by
        have hm := maxNumVarSO_bindNumToBinForm (nB + 1) W sB1 sB2 (nB + 2) body; omega)
    exact ⟨.weaken (fun _ m => (List.mem_cons.mp m).elim (· ▸ List.mem_cons_self) fun m0 =>
        False.elim (List.not_mem_nil m0)) (fun _ m => m) hd.1,
      .weaken (fun _ m => (List.mem_cons.mp m).elim (· ▸ List.mem_cons_self) fun m0 =>
        False.elim (List.not_mem_nil m0)) (fun _ m => m) hd.2⟩

private theorem v1_rowEq_from_bindNumToBin (Z Cw1 Cw2 Xw U vK jy nB1 nB2 : Nat)
    {Γ : List SOForm} (hZC1 : Z ≠ Cw1) (hZC2 : Z ≠ Cw2) (hnB1 : 0 < nB1) (hvK1 : vK ≠ nB1)
    (hjy1 : jy ≠ nB1) (hjy2 : jy ≠ nB2)
    (hXL : .s0 (.eq (.len Xw) (.add (.len Z) .one)) ∈ Γ)
    (hRowX : .s0 (.bAll nB2 (.add (.len Z) .one) (.iff (.mem (.var nB2) Xw)
      (.mem (.add (.mul (.var jy) (.add (.len Z) .one)) (.var nB2)) Cw2))) ∈ Γ)
    (hCL2 : .s0 (.eq (.len Cw2) (.mul (.add (.add (.len Z) .one) .one) (.add (.len Z) .one))) ∈ Γ)
    (hCT2 : .s0 (isCounterTableForm Cw2 Z nB2) ∈ Γ)
    (hCL1 : .s0 (.eq (.len Cw1) (.mul (.add (.add (.len Z) .one) .one) (.add (.len Z) .one))) ∈ Γ)
    (hCT1 : .s0 (isCounterTableForm Cw1 Z nB1) ∈ Γ)
    (hBl : .s0 (isBinBitLenForm Z (.var vK) nB1) ∈ Γ)
    (hJy : .s0 (.lt (.var jy) (.add (.var vK) .one)) ∈ Γ)
    (hRowU : .s0 (rowEqBinForm U Cw1 (.add (.len Z) .one) (.var jy) nB1) ∈ Γ) :
    V1SOProof Γ [.s0 (binEqForm Xw U 0)] := by
  let fXL : SigmaB0Form := .eq (.len Xw) (.add (.len Z) .one)
  let fRX : SigmaB0Form := .bAll nB2 (.add (.len Z) .one) (.iff (.mem (.var nB2) Xw)
    (.mem (.add (.mul (.var jy) (.add (.len Z) .one)) (.var nB2)) Cw2))
  let fCL2 : SigmaB0Form :=
    .eq (.len Cw2) (.mul (.add (.add (.len Z) .one) .one) (.add (.len Z) .one))
  let fCL1 : SigmaB0Form :=
    .eq (.len Cw1) (.mul (.add (.add (.len Z) .one) .one) (.add (.len Z) .one))
  refine v1_s0_from_ctx (pre := [fXL, fRX, fCL2, isCounterTableForm Cw2 Z nB2,
      fCL1, isCounterTableForm Cw1 Z nB1, isBinBitLenForm Z (.var vK) nB1,
      .lt (.var jy) (.add (.var vK) .one),
      rowEqBinForm U Cw1 (.add (.len Z) .one) (.var jy) nB1])
    (fun g mg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mg
      rcases mg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hXL
      · exact hRowX
      · exact hCL2
      · exact hCT2
      · exact hCL1
      · exact hCT1
      · exact hBl
      · exact hJy
      · exact hRowU)
    fun ρ σ hall => by
      simp only [List.mem_cons, forall_eq_or_imp, List.not_mem_nil, false_implies] at hall
      obtain ⟨hxl, hrx, hcl2, hct2, hcl1, hct1, hbl, hjy, hru, _⟩ := hall
      dsimp only [fXL, fCL2, fCL1, satSigmaB0] at hxl hcl2 hcl1
      rw [decide_eq_true_eq] at hxl hcl2 hcl1
      dsimp only [NumTerm.eval, NumTerm.evalLen] at hxl hcl2 hcl1
      rw [sat_isBinBitLenForm_var hvK1, decide_eq_true_eq] at hbl
      dsimp only [satSigmaB0] at hjy; rw [decide_eq_true_eq] at hjy
      dsimp only [NumTerm.eval, NumTerm.evalLen] at hjy
      have hct1' := sat_isCounterTableForm hZC1 hcl1 hct1
      have hct2' := sat_isCounterTableForm hZC2 hcl2 hct2
      have hbl_le := bitLen_binWordToNat_le (σ Z)
      have hjy_le : ρ jy ≤ (σ Z).length := by omega
      have hjy_pow : ρ jy < 2 ^ ((σ Z).length + 1) :=
        Nat.lt_of_le_of_lt hjy_le (Nat.lt_of_lt_of_le Nat.lt_two_pow_self
          (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))
      rw [sat_rowEqBinForm (by dsimp [NumTerm.maxVar]; omega)
          (fun _ => by dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_ne _ _ hjy1])
          (by dsimp only [NumTerm.eval, NumTerm.evalLen]; omega)
          (fun r hr j hj => by
            dsimp only [NumTerm.eval, NumTerm.evalLen] at hr hj; exact hct1' r hr j hj),
        decide_eq_true_eq] at hru
      dsimp only [NumTerm.eval, NumTerm.evalLen] at hru
      dsimp only [fRX, satSigmaB0] at hrx
      simp only [List.all_eq_true, List.mem_range, satSigmaB0_iff, satSigmaB0, beq_iff_eq,
        NumTerm.eval, NumTerm.evalLen, updateEnv_same, updateEnv_ne _ _ hjy2] at hrx
      have hX_val : binWordToNat (σ Xw) = ρ jy := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [testBit_binWordToNat]
        rcases Nat.lt_or_ge i ((σ Z).length + 1) with hi | hi
        · rw [hrx i hi, hct2' (ρ jy) (by omega) i hi]
        · have hiX : (σ Xw).length ≤ i := by omega
          have hiJ : (ρ jy).testBit i = false := Nat.testBit_lt_two_pow
            (Nat.lt_of_lt_of_le hjy_pow (Nat.pow_le_pow_right (by decide) hi))
          unfold OracleCircuit.lookup; rw [List.getElem?_eq_none hiX, hiJ]; rfl
      rw [sat_binEqForm, decide_eq_true_eq, hX_val, hru]

private theorem v1_rsuv_exSharpL {ctx : Nat} (t : PV1Term false ctx) (φ : BussForm (ctx + 1))
    (sMap : Fin ctx → Nat) (nB sB : Nat) {Γ₀ Δ₀ : List SOForm}
    (hp : 0 < nB) (hs : ∀ i, sMap i < sB)
    (hbody : ∀ X nB' sB', 0 < nB' → (∀ j, Fin.cases X sMap j < sB') →
      V1SOProof (rsuvBussAux true (Fin.cases X sMap) nB' sB'
          (.le (.var 0) (bitLenTerm (t.rename Fin.succ))) ::
        rsuvBussAux true (Fin.cases X sMap) nB' sB' φ :: Γ₀) Δ₀) :
    V1SOProof (rsuvBussAux true sMap nB sB (.exSharp t φ) :: Γ₀) Δ₀ := by
  dsimp only [rsuvBussAux, rsuvQuantSharpAux]; simp only [↓reduceIte]
  refine v1_bindPV1Term_elim_any t sMap sB (nB + 2) (sB + 3) (sB + 3 + pv1StrSpan t.toFunc) _
    (by omega) (fun i => by have := hs i; omega) fun W hWs _ => ?_
  have hW_lt : sB + 3 + pv1StrSpan t.toFunc < W := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hWs
  have hFreeB : hasFreeStrSO sB (rsuvBussAux true (Fin.cases (sB + 2) sMap) (nB + 2) (sB + 3) φ) = false :=
    hasFreeStrSO_rsuvBussAux _ _ _ _ _ _ fun i => by
      cases i using Fin.cases with
      | zero => dsimp only [Fin.cases_zero]; omega
      | succ j => dsimp only [Fin.cases_succ]; have := hs j; omega
  rw [rsuvQuantSharp_rename_W_ex nB sB W _ (by omega) hFreeB]
  refine v1_wSwapL ?_
  let body := rsuvBussAux true (Fin.cases (sB + 2) sMap) (nB + 2) (sB + 3) φ
  have hFreeC : hasFreeStrSO (sB + 1) body = false :=
    hasFreeStrSO_rsuvBussAux _ _ _ _ _ _ fun i => by
      cases i using Fin.cases with
      | zero => dsimp only [Fin.cases_zero]; omega
      | succ j => dsimp only [Fin.cases_succ]; have := hs j; omega
  have hNumK : hasFreeNumSO nB body = false := hasFreeNumSO_rsuvBussAux _ _ _ _ _ _
  have hNumJ : hasFreeNumSO (nB + 1) body = false := hasFreeNumSO_rsuvBussAux _ _ _ _ _ _
  obtain ⟨flK, hflK_nb, hflK_bnd⟩ :
      ∃ fl : Nat, nB + 6 < fl ∧ maxNumVarSO body < fl :=
    ⟨nB + 6 + (maxNumVarSO body + 10),
      Nat.lt_add_of_pos_right (Nat.add_pos_right (maxNumVarSO body) (Nat.succ_pos 9)),
      Nat.lt_of_le_of_lt (Nat.le_add_right (maxNumVarSO body) 10)
        (Nat.lt_add_of_pos_left (Nat.succ_pos (nB + 5)))⟩
  refine v1_bExL_any flK fun vK hvK_lt _ => ?_
  have hvK_nb : nB + 6 < vK := Nat.lt_trans hflK_nb hvK_lt
  have hvK_bnd : maxNumVarSO body < vK := Nat.lt_trans hflK_bnd hvK_lt
  rw [substNumSO_and, substNumSO_s0]
  refine v1_wSwapL ?_
  refine .andL ?_
  refine v1_cut1L (.s0 (isBinBitLenForm W (.var vK) (nB + 2)))
    (v1_s0_from_ctx (pre := [(isBinBitLenForm W (.var nB) (nB + 2)).substNum nB (.var vK)])
      (fun g mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
        fun m0 => False.elim (List.not_mem_nil m0))
      fun ρ σ hall => by
        have ha := hall _ List.mem_cons_self
        rw [satSigmaB0_substNum, sat_isBinBitLenForm_var (by omega : nB ≠ nB + 2),
          decide_eq_true_eq, updateEnv_same] at ha
        rw [sat_isBinBitLenForm_var (by omega : vK ≠ nB + 2), decide_eq_true_eq]; exact ha) ?_
  have hmax_ex : maxNumVarSO (.bEx (nB + 1) (.add (.var nB) .one)
      (bindNumToBinForm (nB + 1) W (sB + 1) (sB + 2) (nB + 2) body)) < vK := by
    have hm := maxNumVarSO_bindNumToBinForm (nB + 1) W (sB + 1) (sB + 2) (nB + 2) body
    dsimp only [maxNumVarSO, NumTerm.maxVar]; omega
  refine v1_focusL (A := substNumSO nB (.var vK) (.bEx (nB + 1) (.add (.var nB) .one)
      (bindNumToBinForm (nB + 1) W (sB + 1) (sB + 2) (nB + 2) body))) ?_
    (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
  dsimp only [substNumSO, NumTerm.substNum]
  simp only [show nB + 1 ≠ nB by omega, ↓reduceIte]
  refine v1_bExL_any (max flK vK) fun jy hjy _ => ?_
  have hjy_lt : max flK vK < jy := hjy
  have hvK_jy : vK < jy := Nat.lt_of_le_of_lt (Nat.le_max_right flK vK) hjy_lt
  have hflK_jy : flK < jy := Nat.lt_of_le_of_lt (Nat.le_max_left flK vK) hjy_lt
  have hjy_bnd : maxNumVarSO body < jy := Nat.lt_trans hflK_bnd hflK_jy
  have hd1 := v1_subst2_bindNumToBinForm_drop (z := nB) (y := nB + 1) (Zt := W)
    (C := sB + 1) (Xnew := sB + 2) (nRec := nB + 2) (k := vK) (j := jy) (body := body)
    (by omega) hNumK (Nat.lt_of_le_of_lt (maxNumVarSO_bindNumToBinForm _ _ _ _ _ _) (by omega))
  have hs1 := v1_substNumSO_bindNumToBinForm (yVar := nB + 1) (Z := W) (C := sB + 1)
    (Xnew := sB + 2) (nRec := nB + 2) (vJ := jy) (body := body)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hNumJ
    (noCaptureSubstSO_var_of_gt (by omega))
  have he1 := V1Iff.trans hd1 hs1
  refine v1_cut1L (bindNumToBinForm jy W (sB + 1) (sB + 2) (nB + 2) body)
    (.weaken (fun _ mg => (List.mem_cons.mp mg).elim
        (· ▸ List.Mem.tail _ List.mem_cons_self) fun m0 => False.elim (List.not_mem_nil m0))
      (fun _ m => m) he1.1) ?_
  refine v1_bindNumToBin_elim jy W (sB + 1) (sB + 2) (nB + 2) body
    (max W (sB + 3 + max (pv1StrSpan t.toFunc) (rsuvStrSpan φ)))
    (by omega) (by omega) (by omega) fun Cw Xw hCw hXw => ?_
  have hCw_W : W < Cw :=
    Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hCw)
  have hCw_sp : sB + 3 + max (pv1StrSpan t.toFunc) (rsuvStrSpan φ) < Cw :=
    Nat.lt_of_le_of_lt (Nat.le_max_right _ _) (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hCw)
  have hXw_W : W < Xw := Nat.lt_trans hCw_W hXw
  have hXw_sp : sB + 3 + max (pv1StrSpan t.toFunc) (rsuvStrSpan φ) < Xw := Nat.lt_trans hCw_sp hXw
  have hXw_sb2 : sB + 2 < Xw :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (sB + 2))
      (Nat.le_trans (Nat.le_add_right (sB + 3) _) (Nat.le_of_lt hXw_sp))
  rw [renameFreeStrSO_unused hFreeC]
  have hbody_eq : renameFreeStrSO (sB + 2) Xw body =
      rsuvBussAux true (Fin.cases Xw sMap) (nB + 2) (sB + 3) φ := by
    dsimp only [body]
    rw [renameFreeStrSO_rsuvBussAux (sB + 2) Xw φ true (Fin.cases (sB + 2) sMap) (nB + 2) (sB + 3)
      (Or.inl (Nat.lt_succ_self (sB + 2)))]
    congr 1; funext i; cases i using Fin.cases with
    | zero => simp
    | succ j =>
        have hlt := Nat.lt_of_lt_of_le (hs j) (Nat.le_add_right sB 2)
        simp [Nat.ne_of_lt hlt]
  rw [hbody_eq]
  let nB' := nB + 2
  let sB' := Xw + 1
  have hXw_rsuv : sB + 3 + rsuvStrSpan φ ≤ Xw :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_max_right _ _) _) hXw_sp)
  have hs3_lt_sB' : sB + 3 < sB' :=
    Nat.lt_of_le_of_lt (Nat.le_add_right (sB + 3) _) (Nat.lt_trans hXw_sp (Nat.lt_succ_self Xw))
  have hs' : ∀ j : Fin (ctx + 1), Fin.cases Xw sMap j < sB' := fun j => by
    cases j using Fin.cases with
    | zero => exact Nat.lt_succ_self Xw
    | succ k => exact Nat.lt_trans (hs k) (Nat.lt_of_le_of_lt (Nat.le_add_right sB 3) hs3_lt_sB')
  have hα := v1_rsuvBussAux_alpha φ true (Fin.cases Xw sMap) nB' (sB + 3) nB' sB' [] (by omega) (by omega)
    (fun j => by
      cases j using Fin.cases with
      | zero => dsimp only [Fin.cases_zero]; exact Or.inr hXw_rsuv
      | succ k => dsimp only [Fin.cases_succ]; exact Or.inl (Nat.lt_of_lt_of_le (hs k) (Nat.le_add_right sB 3)))
    (fun j => Or.inl (hs' j))
  refine v1_cut1L (rsuvBussAux true (Fin.cases Xw sMap) nB' sB' φ)
    (.weaken (fun _ mg => (List.mem_cons.mp mg).elim
        (· ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))
        fun m0 => False.elim (List.not_mem_nil m0))
      (fun _ m => m) hα.1) ?_
  refine v1_cut1L (rsuvBussAux true (Fin.cases Xw sMap) nB' sB'
      (.le (.var 0) (bitLenTerm (t.rename Fin.succ))))
    (v1_exSharp_term_le t sMap W Cw Xw vK jy (nB + 2) (sB + 3) (nB + 2) nB' sB'
      (by omega) (by omega) (Nat.ne_of_lt hCw_W) (by omega) (by omega)
      (fun i => Or.inl (Nat.lt_of_lt_of_le (hs i) (Nat.le_add_right sB 3)))
      (Or.inr (Nat.le_of_lt hW_lt)) (Nat.lt_trans hXw_W (Nat.lt_succ_self Xw)) hs'
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))))))))))
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))))))
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ List.mem_cons_self))))))
      (List.Mem.tail _ List.mem_cons_self)
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
      (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))) ?_
  exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim
      (· ▸ List.mem_cons_self) fun m1 => (List.mem_cons.mp m1).elim
        (· ▸ List.Mem.tail _ List.mem_cons_self) fun mg' =>
          List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
              (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
                (List.Mem.tail _ mg')))))))))))))))
    (fun _ m => m) (hbody Xw nB' sB' (by omega) hs')

private theorem v1_rsuv_exSharpR {ctx : Nat} (t u : PV1Term false ctx) (φ : BussForm (ctx + 1))
    (sMap : Fin ctx → Nat) (nB sB : Nat) {Γ₀ Δ₀ : List SOForm}
    (hp : 0 < nB) (hs : ∀ i, sMap i < sB)
    (hLe : V1SOProof Γ₀ (rsuvBussAux true sMap nB sB (.le u (bitLenTerm t)) :: Δ₀))
    (hBody : V1SOProof Γ₀ (rsuvBussAux true sMap nB sB (φ.subst (substOne u)) :: Δ₀)) :
    V1SOProof Γ₀ (rsuvBussAux true sMap nB sB (.exSharp t φ) :: Δ₀) := by
  dsimp only [rsuvBussAux, rsuvQuantSharpAux]; simp only [↓reduceIte]
  refine v1_pv1FuncEval_intro_fresh u.toFunc sMap nB sB
    (max (sB + 3 + max (pv1StrSpan u.toFunc) (rsuvStrSpan φ)) (max (maxStrList Γ₀) (maxStrList Δ₀)))
    hp (fun i => Or.inl (hs i)) fun U hU => ?_
  have hU_lt : max (sB + 3 + max (pv1StrSpan u.toFunc) (rsuvStrSpan φ))
      (max (maxStrList Γ₀) (maxStrList Δ₀)) < U := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hU
  refine v1_bindPV1Term_exists_any t sMap sB (nB + 2) (sB + 3) _
    (max U (sB + 3 + pv1StrSpan t.toFunc)) (by omega)
    (fun i => Or.inl (by have := hs i; omega)) (by omega) (fun i => by have := hs i; omega)
    fun W hW => ?_
  have hW_u : U < W :=
    Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hW)
  have hW_sp : sB + 3 + pv1StrSpan t.toFunc < W :=
    Nat.lt_of_le_of_lt (Nat.le_max_right _ _) (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hW)
  have hFreeB : hasFreeStrSO sB (rsuvBussAux true (Fin.cases (sB + 2) sMap) (nB + 2) (sB + 3) φ) = false :=
    hasFreeStrSO_rsuvBussAux _ _ _ _ _ _ fun i => by
      cases i using Fin.cases with
      | zero => dsimp only [Fin.cases_zero]; omega
      | succ j => dsimp only [Fin.cases_succ]; have := hs j; omega
  rw [rsuvQuantSharp_rename_W_ex nB sB W _ (by omega) hFreeB]
  let body := rsuvBussAux true (Fin.cases (sB + 2) sMap) (nB + 2) (sB + 3) φ
  have hFreeC : hasFreeStrSO (sB + 1) body = false :=
    hasFreeStrSO_rsuvBussAux _ _ _ _ _ _ fun i => by
      cases i using Fin.cases with
      | zero => dsimp only [Fin.cases_zero]; omega
      | succ j => dsimp only [Fin.cases_succ]; have := hs j; omega
  have hNumK : hasFreeNumSO nB body = false := hasFreeNumSO_rsuvBussAux _ _ _ _ _ _
  have hNumJ : hasFreeNumSO (nB + 1) body = false := hasFreeNumSO_rsuvBussAux _ _ _ _ _ _
  have hU_rsuv : sB + 3 + rsuvStrSpan φ ≤ U :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right (pv1StrSpan u.toFunc) (rsuvStrSpan φ)) (sB + 3))
        (Nat.le_max_left _ _))
      hU_lt)
  have hU_pv1 : sB + 3 + pv1StrSpan u.toFunc ≤ U :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left (pv1StrSpan u.toFunc) (rsuvStrSpan φ)) (sB + 3))
        (Nat.le_max_left _ _))
      hU_lt)
  have hsb3_le_U : sB + 3 ≤ U := Nat.le_trans (Nat.le_add_right _ _) hU_rsuv
  let Γ_w : List SOForm :=
    pv1FuncEval t.toFunc sMap W (nB + 2) (sB + 3) ::
    .s0 (.eq (.len W) (polyBoundNumTerm (lenPoly t.toFunc) (sumInputLens sMap))) ::
    pv1FuncEval u.toFunc sMap U nB sB :: Γ₀
  obtain ⟨flStr, hflStr_U, hflStr_W⟩ : ∃ fs : Nat, U < fs ∧ W < fs :=
    ⟨U + W + 5, Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_add_of_pos_right (Nat.succ_pos _)),
      Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_add_of_pos_right (Nat.succ_pos _))⟩
  obtain ⟨flNum, hflNum_nb, hflNum_bnd⟩ :
      ∃ fn : Nat, nB + 6 < fn ∧ maxNumVarSO body < fn :=
    ⟨nB + 6 + (maxNumVarSO body + 5),
      Nat.lt_add_of_pos_right (Nat.add_pos_right (maxNumVarSO body) (Nat.succ_pos 4)),
      Nat.lt_of_le_of_lt (Nat.le_add_right (maxNumVarSO body) 5)
        (Nat.lt_add_of_pos_left (Nat.succ_pos (nB + 5)))⟩
  refine v1_witness_le_bitLen_nat t u sMap W U (nB + 2) (sB + 3) nB sB (by omega) hp
    (fun i => Or.inl (Nat.lt_of_lt_of_le (hs i) (Nat.le_add_right sB 3)))
    (fun i => Or.inl (hs i)) (Or.inr (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right sB 3) _) hU_pv1))
    (fun i => Or.inl (Nat.lt_of_lt_of_le (hs i) (Nat.le_add_right sB 3)))
    (Or.inr (Nat.le_of_lt hW_sp))
    List.mem_cons_self (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
    (.cut (rsuvBussAux true sMap nB sB (.le u (bitLenTerm t)))
      (.weaken (fun _ m => List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ m)))
        (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
          fun m => List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ m))) hLe)
      (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
          fun m0 => False.elim (List.not_mem_nil m0))
        (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
          fun m0 => False.elim (List.not_mem_nil m0))
        (v1_rsuvBussAux_alpha (.le u (bitLenTerm t)) true sMap nB sB (nB + 2) (sB + 3) []
          hp (by omega) (fun i => Or.inl (hs i))
          (fun i => Or.inl (Nat.lt_of_lt_of_le (hs i) (Nat.le_add_right sB 3)))).1))
    flStr flNum fun Cw vK jy nR hCw hCW hCU hCΓ hCΔ hvK hjy hjnR => ?_
  have hvK_nb : nB + 6 < vK := Nat.lt_trans hflNum_nb hvK
  have hvK_bnd : maxNumVarSO body < vK := Nat.lt_trans hflNum_bnd hvK
  have hjy_bnd : maxNumVarSO body < jy := Nat.lt_trans hvK_bnd hjy
  have hmax_inner : maxNumVarSO (.bEx (nB + 1) (.add (.var nB) .one)
      (bindNumToBinForm (nB + 1) W (sB + 1) (sB + 2) (nB + 2) body)) < vK := by
    have hm := maxNumVarSO_bindNumToBinForm (nB + 1) W (sB + 1) (sB + 2) (nB + 2) body
    dsimp only [maxNumVarSO, NumTerm.maxVar]; omega
  refine .bExR (.var vK)
    (by dsimp only [noCaptureSubstSO]; rw [Bool.true_and]; exact noCaptureSubstSO_var_of_gt hmax_inner)
    (v1_s0_from_ctx (pre := [isBinBitLenForm W (.var vK) nR])
      (fun g mg => (List.mem_cons.mp mg).elim
        (· ▸ List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
        fun m0 => False.elim (List.not_mem_nil m0))
      fun ρ σ hall => by
        have hbl := hall _ List.mem_cons_self
        rw [sat_isBinBitLenForm_var (by omega : vK ≠ nR), decide_eq_true_eq] at hbl
        dsimp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen]
        exact decide_eq_true (by have := bitLen_binWordToNat_le (σ W); omega)) ?_
  rw [substNumSO_and, substNumSO_s0]
  refine .andR
    (v1_s0_from_ctx (pre := [isBinBitLenForm W (.var vK) nR])
      (fun g mg => (List.mem_cons.mp mg).elim
        (· ▸ List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
        fun m0 => False.elim (List.not_mem_nil m0))
      fun ρ σ hall => by
        have hbl := hall _ List.mem_cons_self
        rw [sat_isBinBitLenForm_var (by omega : vK ≠ nR), decide_eq_true_eq] at hbl
        rw [satSigmaB0_substNum, sat_isBinBitLenForm_var (by omega : nB ≠ nB + 2),
          decide_eq_true_eq, updateEnv_same]
        exact hbl) ?_
  dsimp only [substNumSO, NumTerm.substNum]
  simp only [show nB + 1 ≠ nB by omega, ↓reduceIte]
  have hdrop := v1_bindNumToBin_drop_quant true nB W (sB + 1) (sB + 2) vK body
    (by omega) (by omega) hNumK
  simp only [↓reduceIte] at hdrop
  refine v1_cut1R (A := .bEx (nB + 1) (.add (.var vK) .one)
      (bindNumToBinForm (nB + 1) W (sB + 1) (sB + 2) (nB + 2) body)) ?_
    (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
        fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m) hdrop.2)
  have hm_bn := maxNumVarSO_bindNumToBinForm (nB + 1) W (sB + 1) (sB + 2) (nB + 2) body
  refine .bExR (.var jy) (noCaptureSubstSO_var_of_gt (by omega))
    (.ax (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))) List.mem_cons_self) ?_
  have hs_bn := v1_substNumSO_bindNumToBinForm (yVar := nB + 1) (Z := W) (C := sB + 1)
    (Xnew := sB + 2) (nRec := nB + 2) (vJ := jy) (body := body)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hNumJ
    (noCaptureSubstSO_var_of_gt (by omega))
  refine v1_cut1R (A := bindNumToBinForm jy W (sB + 1) (sB + 2) (nB + 2) body) ?_
    (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
        fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m) hs_bn.2)
  refine v1_bindNumToBin_exists jy W (sB + 1) (sB + 2) (nB + 2) body
    (Nat.succ_pos (nB + 1))
    (Nat.ne_of_gt (Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_add_right (sB + 1) 2) (Nat.le_add_right (sB + 3) (pv1StrSpan t.toFunc))) hW_sp))
    (Nat.ne_of_gt (Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_succ (sB + 2)) (Nat.le_add_right (sB + 3) (pv1StrSpan t.toFunc))) hW_sp))
    (Nat.ne_of_lt (Nat.lt_succ_self (sB + 1))) fun Cw2 Xw2 hCw2 hXw2 _ _ => ?_
  have hXw2_rsuv : sB + 3 + rsuvStrSpan φ ≤ Xw2 :=
    Nat.le_trans hU_rsuv (Nat.le_of_lt (Nat.lt_trans hW_u (Nat.lt_trans hCw2 hXw2)))
  rw [renameFreeStrSO_unused hFreeC]
  have hbody_eq : renameFreeStrSO (sB + 2) Xw2 body =
      rsuvBussAux true (Fin.cases Xw2 sMap) (nB + 2) (sB + 3) φ := by
    dsimp only [body]
    rw [renameFreeStrSO_rsuvBussAux (sB + 2) Xw2 φ true (Fin.cases (sB + 2) sMap) (nB + 2) (sB + 3)
      (Or.inl (Nat.lt_succ_self (sB + 2)))]
    congr 1; funext i; cases i using Fin.cases with
    | zero => simp
    | succ j =>
        have hlt := Nat.lt_of_lt_of_le (hs j) (Nat.le_add_right sB 2)
        simp [Nat.ne_of_lt hlt]
  rw [hbody_eq]
  refine v1_cut1L (.s0 (binEqForm Xw2 U 0))
    (v1_rowEq_from_bindNumToBin W Cw Cw2 Xw2 U vK jy nR (nB + 2)
      (Nat.ne_of_lt hCW)
      (Nat.ne_of_lt hCw2)
      (by omega) (by omega) (by omega) (by omega)
      List.mem_cons_self
      (List.Mem.tail _ List.mem_cons_self)
      (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        List.mem_cons_self)))))
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ List.mem_cons_self))))))
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))))))
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))))))) ?_
  let Γ_cur :=
    .s0 (binEqForm Xw2 U 0) ::
    .s0 (.eq (.len Xw2) (.add (.len W) .one)) ::
    .s0 (.bAll (nB + 2) ((NumTerm.len W).add .one) (.iff (.mem (.var (nB + 2)) Xw2)
      (.mem (.add (.mul (.var jy) ((NumTerm.len W).add .one)) (.var (nB + 2))) Cw2))) ::
    .s0 (.eq (.len Cw2) (.mul (.add (.add (.len W) .one) .one) ((NumTerm.len W).add .one))) ::
    .s0 (isCounterTableForm Cw2 W (nB + 2)) ::
    .s0 (.eq (.len Cw) (.mul (.add (.add (.len W) .one) .one) (.add (.len W) .one))) ::
    .s0 (isCounterTableForm Cw W nR) ::
    .s0 (isBinBitLenForm W (.var vK) nR) ::
    .s0 (.lt (.var jy) (.add (.var vK) .one)) ::
    .s0 (rowEqBinForm U Cw ((NumTerm.len W).add .one) (.var jy) nR) :: Γ_w
  have hsub1 := v1_rsuvBussAux_substOne_iff φ true u U sMap nB sB (nB + 2) (sB + 3) Γ_cur
    hp (by omega) (fun j => Or.inl (hs j))
    (fun i => by
      cases i using Fin.cases with
      | zero => dsimp only [Fin.cases_zero]; exact Or.inr hU_rsuv
      | succ k => dsimp only [Fin.cases_succ]; exact Or.inl (Nat.lt_of_lt_of_le (hs k) (Nat.le_add_right sB 3)))
    (fun j => Or.inl (hs j)) (Or.inr (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right sB 3) _) hU_pv1))
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))))))))))
  have hcong := v1_rsuvBussAux_strCongr φ true (Fin.cases U sMap) (Fin.cases Xw2 sMap)
    (nB + 2) (sB + 3) (nB + 2) (sB + 3) Γ_cur (by omega) (by omega)
    (fun i => by
      cases i using Fin.cases with
      | zero => dsimp only [Fin.cases_zero]; exact Or.inr hU_rsuv
      | succ k => dsimp only [Fin.cases_succ]; exact Or.inl (Nat.lt_of_lt_of_le (hs k) (Nat.le_add_right sB 3)))
    (fun i => by
      cases i using Fin.cases with
      | zero => dsimp only [Fin.cases_zero]; exact Or.inr hXw2_rsuv
      | succ k => dsimp only [Fin.cases_succ]; exact Or.inl (Nat.lt_of_lt_of_le (hs k) (Nat.le_add_right sB 3)))
    fun i => by
      cases i using Fin.cases with
      | zero =>
          dsimp only [Fin.cases_zero]
          exact v1_s0_from_ctx (pre := [binEqForm Xw2 U 0])
            (fun g mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
              fun m0 => False.elim (List.not_mem_nil m0))
            fun ρ σ hall => by
              have hx := hall _ List.mem_cons_self
              rw [sat_binEqForm, decide_eq_true_eq] at hx ⊢; exact hx.symm
      | succ k =>
          dsimp only [Fin.cases_succ]
          exact v1_s0_from_ctx (pre := []) (fun _ m0 => False.elim (List.not_mem_nil m0))
            fun ρ σ _ => by rw [sat_binEqForm, decide_eq_true_eq]
  refine .cut (rsuvBussAux true sMap nB sB (φ.subst (substOne u)))
    (.weaken (fun _ m => List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ m)))))))))))))
      (fun _ md => (List.mem_cons.mp md).elim
        (· ▸ List.mem_cons_self) fun m' => List.Mem.tail _ (List.Mem.tail _ m'))
      hBody) ?_
  refine .cut (rsuvBussAux true (Fin.cases U sMap) (nB + 2) (sB + 3) φ)
    (.weaken (fun _ m => m)
      (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
        fun m0 => False.elim (List.not_mem_nil m0))
      hsub1.1) ?_
  exact .weaken (fun _ m => (List.mem_cons.mp m).elim
      (· ▸ List.mem_cons_self) fun m' => List.Mem.tail _ (List.Mem.tail _ m'))
    (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
      fun m0 => False.elim (List.not_mem_nil m0))
    hcong.1

private theorem v1_rsuv_allSharpL {ctx : Nat} (t u : PV1Term false ctx) (φ : BussForm (ctx + 1))
    (sMap : Fin ctx → Nat) (nB sB : Nat) {Γ₀ Δ₀ : List SOForm}
    (hp : 0 < nB) (hs : ∀ i, sMap i < sB)
    (hLe : V1SOProof Γ₀ (rsuvBussAux true sMap nB sB (.le u (bitLenTerm t)) :: Δ₀))
    (hBody : V1SOProof (rsuvBussAux true sMap nB sB (φ.subst (substOne u)) :: Γ₀) Δ₀) :
    V1SOProof (rsuvBussAux true sMap nB sB (.allSharp t φ) :: Γ₀) Δ₀ := by
  dsimp only [rsuvBussAux, rsuvQuantSharpAux]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine v1_bindPV1Term_elim_any t sMap sB (nB + 2) (sB + 3) (sB + 3 + pv1StrSpan t.toFunc) _
    (by omega) (fun i => by have := hs i; omega) fun W hWs _ => ?_
  have hW_lt : sB + 3 + pv1StrSpan t.toFunc < W := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hWs
  have hFreeB : hasFreeStrSO sB (rsuvBussAux true (Fin.cases (sB + 2) sMap) (nB + 2) (sB + 3) φ) = false :=
    hasFreeStrSO_rsuvBussAux _ _ _ _ _ _ fun i => by
      cases i using Fin.cases with
      | zero => dsimp only [Fin.cases_zero]; omega
      | succ j => dsimp only [Fin.cases_succ]; have := hs j; omega
  rw [rsuvQuantSharp_rename_W_all nB sB W _ (by omega) hFreeB]
  let body := rsuvBussAux true (Fin.cases (sB + 2) sMap) (nB + 2) (sB + 3) φ
  have hFreeC : hasFreeStrSO (sB + 1) body = false :=
    hasFreeStrSO_rsuvBussAux _ _ _ _ _ _ fun i => by
      cases i using Fin.cases with
      | zero => dsimp only [Fin.cases_zero]; omega
      | succ j => dsimp only [Fin.cases_succ]; have := hs j; omega
  have hNumK : hasFreeNumSO nB body = false := hasFreeNumSO_rsuvBussAux _ _ _ _ _ _
  have hNumJ : hasFreeNumSO (nB + 1) body = false := hasFreeNumSO_rsuvBussAux _ _ _ _ _ _
  refine v1_pv1FuncEval_intro_fresh u.toFunc sMap nB sB
    (max W (max (sB + 3 + max (pv1StrSpan u.toFunc) (rsuvStrSpan φ))
      (max (maxStrList Γ₀) (maxStrList Δ₀))))
    hp (fun i => Or.inl (hs i)) fun U hU => ?_
  have hU_w : W < U := Nat.lt_of_le_of_lt (Nat.le_max_left _ _)
    (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hU)
  have hU_sp : sB + 3 + max (pv1StrSpan u.toFunc) (rsuvStrSpan φ) < U :=
    Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (Nat.lt_of_le_of_lt (Nat.le_max_right _ _)
      (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hU))
  let Γ_w : List SOForm :=
    pv1FuncEval u.toFunc sMap U nB sB ::
    pv1FuncEval t.toFunc sMap W (nB + 2) (sB + 3) ::
    .bEx nB (.add (.len W) .one)
      (.and (.s0 (isBinBitLenForm W (.var nB) (nB + 2)))
        (.bAll (nB + 1) (.add (.var nB) .one)
          (bindNumToBinForm (nB + 1) W (sB + 1) (sB + 2) (nB + 2) body))) ::
    .s0 (.eq (.len W) (polyBoundNumTerm (lenPoly t.toFunc) (sumInputLens sMap))) :: Γ₀
  have hU_rsuv : sB + 3 + rsuvStrSpan φ ≤ U :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_max_right _ _) _) hU_sp)
  have hU_pv1 : sB + 3 + pv1StrSpan u.toFunc ≤ U :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_max_left _ _) _) hU_sp)
  have hsb3_le_U : sB + 3 ≤ U := Nat.le_trans (Nat.le_add_right _ _) hU_rsuv
  obtain ⟨flStr, hflStr_U⟩ : ∃ fs : Nat, U < fs := ⟨U + 5, Nat.lt_add_of_pos_right (Nat.succ_pos _)⟩
  obtain ⟨flNum, hflNum_nb, hflNum_bnd⟩ :
      ∃ fn : Nat, nB + 6 < fn ∧ maxNumVarSO body < fn :=
    ⟨nB + 6 + (maxNumVarSO body + 5),
      Nat.lt_add_of_pos_right (Nat.add_pos_right (maxNumVarSO body) (Nat.succ_pos 4)),
      Nat.lt_of_le_of_lt (Nat.le_add_right (maxNumVarSO body) 5)
        (Nat.lt_add_of_pos_left (Nat.succ_pos (nB + 5)))⟩
  refine v1_witness_le_bitLen_nat t u sMap W U (nB + 2) (sB + 3) nB sB (by omega) hp
    (fun i => Or.inl (Nat.lt_of_lt_of_le (hs i) (Nat.le_add_right sB 3)))
    (fun i => Or.inl (hs i)) (Or.inr (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right sB 3) _) hU_pv1))
    (fun i => Or.inl (Nat.lt_of_lt_of_le (hs i) (Nat.le_add_right sB 3)))
    (Or.inr (Nat.le_of_lt hW_lt))
    (List.Mem.tail _ List.mem_cons_self) List.mem_cons_self
    (.cut (rsuvBussAux true sMap nB sB (.le u (bitLenTerm t)))
      (.weaken (fun _ m => List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ m))))
        (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
          fun m => List.Mem.tail _ (List.Mem.tail _ m)) hLe)
      (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
          fun m0 => False.elim (List.not_mem_nil m0))
        (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
          fun m0 => False.elim (List.not_mem_nil m0))
        (v1_rsuvBussAux_alpha (.le u (bitLenTerm t)) true sMap nB sB (nB + 2) (sB + 3) []
          hp (by omega) (fun i => Or.inl (hs i))
          (fun i => Or.inl (Nat.lt_of_lt_of_le (hs i) (Nat.le_add_right sB 3)))).1))
    flStr flNum fun Cw vK jy nR hCw hCW hCU hCΓ hCΔ hvK hjy hjnR => ?_
  have hvK_bnd : maxNumVarSO body < vK := Nat.lt_trans hflNum_bnd hvK
  have hjy_bnd : maxNumVarSO body < jy := Nat.lt_trans hvK_bnd hjy
  refine v1_focusL (A := .bEx nB (.add (.len W) .one) _) ?_
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))))))
  refine v1_bExL_any (max flNum jy) fun vK' hvK'_lt _ => ?_
  have hvK'_nb : nB + 6 < vK' := Nat.lt_trans hflNum_nb (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hvK'_lt)
  have hvK'_bnd : maxNumVarSO body < vK' := Nat.lt_trans hflNum_bnd (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hvK'_lt)
  have hjy_vK' : jy < vK' := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hvK'_lt
  rw [substNumSO_and, substNumSO_s0]
  refine v1_wSwapL ?_
  refine .andL ?_
  dsimp only [substNumSO, NumTerm.substNum]
  simp only [show nB + 1 ≠ nB by omega, ↓reduceIte]
  have hdrop := v1_bindNumToBin_drop_quant false nB W (sB + 1) (sB + 2) vK' body
    hvK'_bnd (by omega) hNumK
  simp only [Bool.false_eq_true, ↓reduceIte] at hdrop
  refine v1_cut1L (.bAll (nB + 1) (.add (.var vK') .one)
      (bindNumToBinForm (nB + 1) W (sB + 1) (sB + 2) (nB + 2) body))
    (.weaken (fun _ mg => (List.mem_cons.mp mg).elim
        (· ▸ List.Mem.tail _ List.mem_cons_self) fun m0 => False.elim (List.not_mem_nil m0))
      (fun _ m => m) hdrop.1) ?_
  have hlt_jy_vk' : V1SOProof
      (.s0 ((isBinBitLenForm W (.var nB) (nB + 2)).substNum nB (.var vK')) ::
        .bAll (nB + 1) (.add (.var vK') .one)
          (substNumSO nB (.var vK') (bindNumToBinForm (nB + 1) W (sB + 1) (sB + 2) (nB + 2) body)) ::
        .s0 (.lt (.var vK') (.add (.len W) .one)) ::
        .s0 (.eq (.len Cw) (.mul (.add (.add (.len W) .one) .one) (.add (.len W) .one))) ::
        .s0 (isCounterTableForm Cw W nR) ::
        .s0 (isBinBitLenForm W (.var vK) nR) ::
        .s0 (.lt (.var jy) (.add (.var vK) .one)) ::
        .s0 (rowEqBinForm U Cw ((NumTerm.len W).add .one) (.var jy) nR) :: Γ_w)
      (.s0 (.lt (.var jy) (.add (.var vK') .one)) :: Δ₀) :=
    v1_s0_from_ctx (pre := [(isBinBitLenForm W (.var nB) (nB + 2)).substNum nB (.var vK'),
        isBinBitLenForm W (.var vK) nR, .lt (.var jy) (.add (.var vK) .one)])
      (fun g mg => (List.mem_cons.mp mg).elim
        (· ▸ List.mem_cons_self) fun m1 => (List.mem_cons.mp m1).elim
        (· ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          List.mem_cons_self)))))
        fun m2 => (List.mem_cons.mp m2).elim
          (· ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ List.mem_cons_self))))))
          fun m0 => False.elim (List.not_mem_nil m0))
      fun ρ σ hall => by
        have hbl' := hall _ List.mem_cons_self
        have hbl := hall _ (List.Mem.tail _ List.mem_cons_self)
        have hj := hall _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
        rw [satSigmaB0_substNum, sat_isBinBitLenForm_var (by omega : nB ≠ nB + 2),
          decide_eq_true_eq, updateEnv_same] at hbl'
        rw [sat_isBinBitLenForm_var (by omega : vK ≠ nR), decide_eq_true_eq] at hbl
        dsimp only [satSigmaB0] at hj ⊢; rw [decide_eq_true_eq] at hj ⊢
        dsimp only [NumTerm.eval, NumTerm.evalLen] at hbl' hj ⊢; omega
  have hm_bn := maxNumVarSO_bindNumToBinForm (nB + 1) W (sB + 1) (sB + 2) (nB + 2) body
  refine .bAllL (.var jy) (noCaptureSubstSO_var_of_gt (by omega)) hlt_jy_vk' ?_
  have hs_bn := v1_substNumSO_bindNumToBinForm (yVar := nB + 1) (Z := W) (C := sB + 1)
    (Xnew := sB + 2) (nRec := nB + 2) (vJ := jy) (body := body)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hNumJ
    (noCaptureSubstSO_var_of_gt (by omega))
  refine v1_cut1L (bindNumToBinForm jy W (sB + 1) (sB + 2) (nB + 2) body)
    (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
        fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m) hs_bn.1) ?_
  refine v1_bindNumToBin_elim jy W (sB + 1) (sB + 2) (nB + 2) body (max Cw U)
    (Nat.ne_of_gt (Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_add_right (sB + 1) 2) (Nat.le_add_right (sB + 3) (pv1StrSpan t.toFunc))) hW_lt))
    (Nat.ne_of_gt (Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_succ (sB + 2)) (Nat.le_add_right (sB + 3) (pv1StrSpan t.toFunc))) hW_lt))
    (Nat.ne_of_lt (Nat.lt_succ_self (sB + 1))) fun Cw2 Xw2 hCw2 hXw2 => ?_
  have hCw_Cw2 : Cw < Cw2 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left Cw U) (Nat.le_max_left _ _)) hCw2
  have hU_Cw2 : U < Cw2 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right Cw U) (Nat.le_max_left _ _)) hCw2
  have hW_Cw2 : W < Cw2 := Nat.lt_trans hCW hCw_Cw2
  have hXw2_rsuv : sB + 3 + rsuvStrSpan φ ≤ Xw2 :=
    Nat.le_trans hU_rsuv (Nat.le_of_lt (Nat.lt_trans hU_Cw2 hXw2))
  rw [renameFreeStrSO_unused hFreeC]
  have hbody_eq : renameFreeStrSO (sB + 2) Xw2 body =
      rsuvBussAux true (Fin.cases Xw2 sMap) (nB + 2) (sB + 3) φ := by
    dsimp only [body]
    rw [renameFreeStrSO_rsuvBussAux (sB + 2) Xw2 φ true (Fin.cases (sB + 2) sMap) (nB + 2) (sB + 3)
      (Or.inl (Nat.lt_succ_self (sB + 2)))]
    congr 1; funext i; cases i using Fin.cases with
    | zero => simp
    | succ j =>
        have hlt := Nat.lt_of_lt_of_le (hs j) (Nat.le_add_right sB 2)
        simp [Nat.ne_of_lt hlt]
  rw [hbody_eq]
  refine v1_cut1L (.s0 (binEqForm Xw2 U 0))
    (v1_rowEq_from_bindNumToBin W Cw Cw2 Xw2 U vK jy nR (nB + 2)
      (Nat.ne_of_lt hCW) (Nat.ne_of_lt hW_Cw2)
      (by omega) (by omega) (by omega) (by omega)
      List.mem_cons_self
      (List.Mem.tail _ List.mem_cons_self)
      (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          List.mem_cons_self)))))))))
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          List.mem_cons_self))))))))))
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ List.mem_cons_self)))))))))))
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))))))))))
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))))))))))))) ?_
  let Γ_cur :=
    .s0 (binEqForm Xw2 U 0) ::
    .s0 (.eq (.len Xw2) (.add (.len W) .one)) ::
    .s0 (.bAll (nB + 2) ((NumTerm.len W).add .one) (.iff (.mem (.var (nB + 2)) Xw2)
      (.mem (.add (.mul (.var jy) ((NumTerm.len W).add .one)) (.var (nB + 2))) Cw2))) ::
    .s0 (.eq (.len Cw2) (.mul (.add (.add (.len W) .one) .one) ((NumTerm.len W).add .one))) ::
    .s0 (isCounterTableForm Cw2 W (nB + 2)) ::
    rsuvBussAux true (Fin.cases Xw2 sMap) (nB + 2) (sB + 3) φ ::
    substNumSO (nB + 1) (.var jy) (bindNumToBinForm (nB + 1) W (sB + 1) (sB + 2) (nB + 2) body) ::
    .s0 ((isBinBitLenForm W (.var nB) (nB + 2)).substNum nB (.var vK')) ::
    .bAll (nB + 1) (.add (.var vK') .one)
      (substNumSO nB (.var vK') (bindNumToBinForm (nB + 1) W (sB + 1) (sB + 2) (nB + 2) body)) ::
    .s0 (.lt (.var vK') (.add (.len W) .one)) ::
    .s0 (.eq (.len Cw) (.mul (.add (.add (.len W) .one) .one) (.add (.len W) .one))) ::
    .s0 (isCounterTableForm Cw W nR) ::
    .s0 (isBinBitLenForm W (.var vK) nR) ::
    .s0 (.lt (.var jy) (.add (.var vK) .one)) ::
    .s0 (rowEqBinForm U Cw ((NumTerm.len W).add .one) (.var jy) nR) :: Γ_w
  have hsub1 := v1_rsuvBussAux_substOne_iff φ true u U sMap nB sB (nB + 2) (sB + 3) Γ_cur
    hp (by omega) (fun j => Or.inl (hs j))
    (fun i => by
      cases i using Fin.cases with
      | zero => dsimp only [Fin.cases_zero]; exact Or.inr hU_rsuv
      | succ k => dsimp only [Fin.cases_succ]; exact Or.inl (Nat.lt_of_lt_of_le (hs k) (Nat.le_add_right sB 3)))
    (fun j => Or.inl (hs j)) (Or.inr (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right sB 3) _) hU_pv1))
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          List.mem_cons_self)))))))))))))))
  have hcong := v1_rsuvBussAux_strCongr φ true (Fin.cases U sMap) (Fin.cases Xw2 sMap)
    (nB + 2) (sB + 3) (nB + 2) (sB + 3) Γ_cur (by omega) (by omega)
    (fun i => by
      cases i using Fin.cases with
      | zero => dsimp only [Fin.cases_zero]; exact Or.inr hU_rsuv
      | succ k => dsimp only [Fin.cases_succ]; exact Or.inl (Nat.lt_of_lt_of_le (hs k) (Nat.le_add_right sB 3)))
    (fun i => by
      cases i using Fin.cases with
      | zero => dsimp only [Fin.cases_zero]; exact Or.inr hXw2_rsuv
      | succ k => dsimp only [Fin.cases_succ]; exact Or.inl (Nat.lt_of_lt_of_le (hs k) (Nat.le_add_right sB 3)))
    fun i => by
      cases i using Fin.cases with
      | zero =>
          dsimp only [Fin.cases_zero]
          exact v1_s0_from_ctx (pre := [binEqForm Xw2 U 0])
            (fun g mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
              fun m0 => False.elim (List.not_mem_nil m0))
            fun ρ σ hall => by
              have hx := hall _ List.mem_cons_self
              rw [sat_binEqForm, decide_eq_true_eq] at hx ⊢; exact hx.symm
      | succ k =>
          dsimp only [Fin.cases_succ]
          exact v1_s0_from_ctx (pre := []) (fun _ m0 => False.elim (List.not_mem_nil m0))
            fun ρ σ _ => by rw [sat_binEqForm, decide_eq_true_eq]
  refine .cut (rsuvBussAux true sMap nB sB (φ.subst (substOne u))) ?_ ?_
  · refine .cut (rsuvBussAux true (Fin.cases U sMap) (nB + 2) (sB + 3) φ) ?_ ?_
    · refine .weaken (fun _ mg => (List.mem_cons.mp mg).elim
          (· ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ List.mem_cons_self)))))
          fun m => m)
        (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
          fun m0 => False.elim (List.not_mem_nil m0))
        hcong.2
    · exact .weaken (fun _ m => m)
        (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
          fun m0 => False.elim (List.not_mem_nil m0))
        hsub1.2
  · exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
        fun mg' => List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
              (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
                (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
                  mg'))))))))))))))))))))
      (fun _ m => m) hBody

private theorem v1_rsuv_allSharpR {ctx : Nat} (t : PV1Term false ctx) (φ : BussForm (ctx + 1))
    (sMap : Fin ctx → Nat) (nB sB : Nat) {Γ₀ Δ₀ : List SOForm}
    (hp : 0 < nB) (hs : ∀ i, sMap i < sB)
    (hbody : ∀ X nB' sB', 0 < nB' → (∀ j, Fin.cases X sMap j < sB') →
      V1SOProof (rsuvBussAux true (Fin.cases X sMap) nB' sB'
          (.le (.var 0) (bitLenTerm (t.rename Fin.succ))) :: Γ₀)
        (rsuvBussAux true (Fin.cases X sMap) nB' sB' φ :: Δ₀)) :
    V1SOProof Γ₀ (rsuvBussAux true sMap nB sB (.allSharp t φ) :: Δ₀) := by
  dsimp only [rsuvBussAux, rsuvQuantSharpAux]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine v1_bindPV1Term_exists_any t sMap sB (nB + 2) (sB + 3) _
    (max (sB + 3 + rsuvStrSpan φ) (sB + 3 + pv1StrSpan t.toFunc))
    (by omega) (fun i => Or.inl (by have := hs i; omega)) (by omega) (fun i => by have := hs i; omega)
    fun W hW => ?_
  have hW_max := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hW
  have hW_phi : sB + 3 + rsuvStrSpan φ < W :=
    Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hW_max
  have hW_sp : sB + 3 + pv1StrSpan t.toFunc < W :=
    Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hW_max
  have hFreeB : hasFreeStrSO sB (rsuvBussAux true (Fin.cases (sB + 2) sMap) (nB + 2) (sB + 3) φ) = false :=
    hasFreeStrSO_rsuvBussAux _ _ _ _ _ _ fun i => by
      cases i using Fin.cases with
      | zero => dsimp only [Fin.cases_zero]; omega
      | succ j => dsimp only [Fin.cases_succ]; have := hs j; omega
  rw [rsuvQuantSharp_rename_W_all nB sB W _ (by omega) hFreeB]
  let body := rsuvBussAux true (Fin.cases (sB + 2) sMap) (nB + 2) (sB + 3) φ
  have hFreeC : hasFreeStrSO (sB + 1) body = false :=
    hasFreeStrSO_rsuvBussAux _ _ _ _ _ _ fun i => by
      cases i using Fin.cases with
      | zero => dsimp only [Fin.cases_zero]; omega
      | succ j => dsimp only [Fin.cases_succ]; have := hs j; omega
  have hNumK : hasFreeNumSO nB body = false := hasFreeNumSO_rsuvBussAux _ _ _ _ _ _
  have hNumJ : hasFreeNumSO (nB + 1) body = false := hasFreeNumSO_rsuvBussAux _ _ _ _ _ _
  obtain ⟨flK, hflK_nb, hflK_bnd⟩ :
      ∃ fl : Nat, nB + 6 < fl ∧ maxNumVarSO body < fl :=
    ⟨nB + 6 + (maxNumVarSO body + 10),
      Nat.lt_add_of_pos_right (Nat.add_pos_right (maxNumVarSO body) (Nat.succ_pos 9)),
      Nat.lt_of_le_of_lt (Nat.le_add_right (maxNumVarSO body) 10)
        (Nat.lt_add_of_pos_left (Nat.succ_pos (nB + 5)))⟩
  refine .cut (.bEx flK (.add (.len W) .one) (.s0 (isBinBitLenForm W (.var flK) (nB + 2))))
    (v1_bitLen_exists W flK (nB + 2) (by omega)) ?_
  refine v1_bExL_any flK fun vK hvK_lt _ => ?_
  have hvK_nb : nB + 6 < vK := Nat.lt_trans hflK_nb hvK_lt
  have hvK_bnd : maxNumVarSO body < vK := Nat.lt_trans hflK_bnd hvK_lt
  have hmax_inner : maxNumVarSO (.bAll (nB + 1) (.add (.var nB) .one)
      (bindNumToBinForm (nB + 1) W (sB + 1) (sB + 2) (nB + 2) body)) < vK := by
    have hm := maxNumVarSO_bindNumToBinForm (nB + 1) W (sB + 1) (sB + 2) (nB + 2) body
    dsimp only [maxNumVarSO, NumTerm.maxVar]; omega
  refine .bExR (.var vK)
    (by dsimp only [noCaptureSubstSO]; rw [Bool.true_and]; exact noCaptureSubstSO_var_of_gt hmax_inner)
    (.ax List.mem_cons_self List.mem_cons_self) ?_
  rw [substNumSO_and, substNumSO_s0]
  refine .andR
    (v1_s0_from_ctx (pre := [(isBinBitLenForm W (.var flK) (nB + 2)).substNum flK (.var vK)])
      (fun g mg => (List.mem_cons.mp mg).elim
        (· ▸ List.Mem.tail _ List.mem_cons_self) fun m0 => False.elim (List.not_mem_nil m0))
      fun ρ σ hall => by
        have hbl := hall _ List.mem_cons_self
        rw [satSigmaB0_substNum, sat_isBinBitLenForm_var (by omega : flK ≠ nB + 2),
          decide_eq_true_eq, updateEnv_same] at hbl
        rw [satSigmaB0_substNum, sat_isBinBitLenForm_var (by omega : nB ≠ nB + 2),
          decide_eq_true_eq, updateEnv_same]
        exact hbl) ?_
  dsimp only [substNumSO, NumTerm.substNum]
  simp only [show nB + 1 ≠ nB by omega, ↓reduceIte]
  have hdrop := v1_bindNumToBin_drop_quant false nB W (sB + 1) (sB + 2) vK body
    (by omega) (by omega) hNumK
  simp only [Bool.false_eq_true, ↓reduceIte] at hdrop
  refine v1_cut1R (A := .bAll (nB + 1) (.add (.var vK) .one)
      (bindNumToBinForm (nB + 1) W (sB + 1) (sB + 2) (nB + 2) body)) ?_
    (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
        fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m) hdrop.2)
  refine v1_bAllR_any (max flK vK) fun jy hjy_lt _ => ?_
  have hvK_jy : vK < jy := Nat.lt_of_le_of_lt (Nat.le_max_right flK vK) hjy_lt
  have hjy_bnd : maxNumVarSO body < jy := Nat.lt_trans hflK_bnd (Nat.lt_of_le_of_lt (Nat.le_max_left flK vK) hjy_lt)
  have hs_bn := v1_substNumSO_bindNumToBinForm (yVar := nB + 1) (Z := W) (C := sB + 1)
    (Xnew := sB + 2) (nRec := nB + 2) (vJ := jy) (body := body)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hNumJ
    (noCaptureSubstSO_var_of_gt (by omega))
  refine v1_cut1R (A := bindNumToBinForm jy W (sB + 1) (sB + 2) (nB + 2) body) ?_
    (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
        fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m) hs_bn.2)
  refine v1_bindNumToBin_exists jy W (sB + 1) (sB + 2) (nB + 2) body
    (by omega) (by omega) (by omega) (by omega) fun Cw Xw hCw hXw _ _ => ?_
  have hXw_phi : sB + 3 + rsuvStrSpan φ ≤ Xw :=
    Nat.le_of_lt (Nat.lt_trans hW_phi (Nat.lt_trans hCw hXw))
  have hXw_sb2 : sB + 2 < Xw :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (sB + 2))
      (Nat.le_trans (Nat.le_add_right (sB + 3) (rsuvStrSpan φ))
        (Nat.le_of_lt (Nat.lt_trans hW_phi (Nat.lt_trans hCw hXw))))
  rw [renameFreeStrSO_unused hFreeC]
  have hbody_eq : renameFreeStrSO (sB + 2) Xw body =
      rsuvBussAux true (Fin.cases Xw sMap) (nB + 2) (sB + 3) φ := by
    dsimp only [body]
    rw [renameFreeStrSO_rsuvBussAux (sB + 2) Xw φ true (Fin.cases (sB + 2) sMap) (nB + 2) (sB + 3)
      (Or.inl (Nat.lt_succ_self (sB + 2)))]
    congr 1; funext i; cases i using Fin.cases with
    | zero => simp
    | succ j =>
        have hlt := Nat.lt_of_lt_of_le (hs j) (Nat.le_add_right sB 2)
        simp [Nat.ne_of_lt hlt]
  rw [hbody_eq]
  let nB' := nB + 2
  let sB' := Xw + 1
  have hs' : ∀ j : Fin (ctx + 1), Fin.cases Xw sMap j < sB' := fun j => by
    cases j using Fin.cases with
    | zero => exact Nat.lt_succ_self Xw
    | succ k =>
        exact Nat.lt_trans (hs k) (Nat.lt_trans (Nat.lt_succ_self sB |>.trans (Nat.lt_succ_self _))
          (Nat.lt_trans hXw_sb2 (Nat.lt_succ_self Xw)))
  have hα := v1_rsuvBussAux_alpha φ true (Fin.cases Xw sMap) nB' sB' nB' (sB + 3) [] (by omega) (by omega)
    (fun j => Or.inl (hs' j))
    (fun j => by
      cases j using Fin.cases with
      | zero => dsimp only [Fin.cases_zero]; exact Or.inr hXw_phi
      | succ k => dsimp only [Fin.cases_succ]; exact Or.inl (Nat.lt_of_lt_of_le (hs k) (Nat.le_add_right sB 3)))
  refine .cut (rsuvBussAux true (Fin.cases Xw sMap) nB' sB' φ) ?_
    (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
        fun m0 => False.elim (List.not_mem_nil m0))
      (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
        fun m0 => False.elim (List.not_mem_nil m0)) hα.1)
  refine v1_cut1L (.s0 (isBinBitLenForm W (.var vK) (nB + 2)))
    (v1_s0_from_ctx (pre := [(isBinBitLenForm W (.var flK) (nB + 2)).substNum flK (.var vK)])
      (fun g mg => (List.mem_cons.mp mg).elim
        (· ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ List.mem_cons_self))))))
        fun m0 => False.elim (List.not_mem_nil m0))
      fun ρ σ hall => by
        have hbl := hall _ List.mem_cons_self
        rw [satSigmaB0_substNum, sat_isBinBitLenForm_var (by omega : flK ≠ nB + 2),
          decide_eq_true_eq, updateEnv_same] at hbl
        rw [sat_isBinBitLenForm_var (by omega : vK ≠ nB + 2), decide_eq_true_eq]
        exact hbl) ?_
  refine v1_cut1L (rsuvBussAux true (Fin.cases Xw sMap) nB' sB'
      (.le (.var 0) (bitLenTerm (t.rename Fin.succ))))
    (v1_exSharp_term_le t sMap W Cw Xw vK jy (nB + 2) (sB + 3) (nB + 2) nB' sB'
      (by omega) (by omega) (Nat.ne_of_lt hCw) (by omega) (by omega)
      (fun i => Or.inl (Nat.lt_of_lt_of_le (hs i) (Nat.le_add_right sB 3)))
      (Or.inr (Nat.le_of_lt hW_sp)) (Nat.lt_trans (Nat.lt_trans hCw hXw) (Nat.lt_succ_self Xw)) hs'
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))))))
      List.mem_cons_self
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))))
      (List.Mem.tail _ List.mem_cons_self)
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
      (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))) ?_
  exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
        fun mg' => List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ mg')))))))))))
    (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
      fun m' => List.Mem.tail _ (List.Mem.tail _ m'))
    (hbody Xw nB' sB' (by omega) hs')

/-- Apply `V1Iff` pointwise to a mapped list prefix in the antecedent of `V1SOProof`. -/
theorem v1_iff_mapL {α : Type*} (f₁ f₂ : α → SOForm) :
    ∀ (xs : List α) (post Δ : List SOForm),
      (∀ a ∈ xs, V1Iff [] (f₁ a) (f₂ a)) →
      V1SOProof (xs.map f₂ ++ post) Δ →
      V1SOProof (xs.map f₁ ++ post) Δ
  | [], _, _, _, h => h
  | a :: rest, post, Δ, hiff, h => by
      have ha : V1Iff [] (f₁ a) (f₂ a) := hiff a List.mem_cons_self
      have h1 : V1SOProof (f₁ a :: (rest.map f₂ ++ post)) Δ :=
        .cut (f₂ a)
          (.weaken (fun _ m => (List.mem_cons.mp m).elim (· ▸ List.mem_cons_self)
              fun m0 => False.elim (List.not_mem_nil m0))
            (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
              fun m0 => False.elim (List.not_mem_nil m0)) ha.1)
          (.weaken (fun _ m => (List.mem_cons.mp m).elim (· ▸ List.mem_cons_self)
              fun m' => List.Mem.tail _ (List.Mem.tail _ m'))
            (fun _ m => m) h)
      have h2 := v1_iff_mapL f₁ f₂ rest (f₁ a :: post) Δ
        (fun b hb => hiff b (List.Mem.tail _ hb))
        (.weaken (fun _ m =>
            (List.mem_cons.mp m).elim
              (· ▸ List.mem_append_right _ List.mem_cons_self)
              fun m1 => (List.mem_append.mp m1).elim
                (List.mem_append_left _)
                fun m2 => List.mem_append_right _ (List.Mem.tail _ m2))
          (fun _ m => m) h1)
      exact .weaken (fun _ m =>
          (List.mem_append.mp m).elim
            (fun m1 => List.Mem.tail _ (List.mem_append_left _ m1))
            fun m2 => (List.mem_cons.mp m2).elim (· ▸ List.mem_cons_self)
              fun m3 => List.Mem.tail _ (List.mem_append_right _ m3))
        (fun _ m => m) h2

/-- Apply `V1Iff` pointwise to a mapped list prefix in the succedent of `V1SOProof`. -/
theorem v1_iff_mapR {α : Type*} (f₁ f₂ : α → SOForm) :
    ∀ (xs : List α) (Γ post : List SOForm),
      (∀ a ∈ xs, V1Iff [] (f₁ a) (f₂ a)) →
      V1SOProof Γ (xs.map f₁ ++ post) →
      V1SOProof Γ (xs.map f₂ ++ post)
  | [], _, _, _, h => h
  | a :: rest, Γ, post, hiff, h => by
      have ha : V1Iff [] (f₁ a) (f₂ a) := hiff a List.mem_cons_self
      have h1 : V1SOProof Γ (f₂ a :: (rest.map f₁ ++ post)) :=
        .cut (f₁ a)
          (.weaken (fun _ m => m)
            (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
              fun m' => List.Mem.tail _ (List.Mem.tail _ m')) h)
          (.weaken (fun _ m => (List.mem_cons.mp m).elim (· ▸ List.mem_cons_self)
              fun m0 => False.elim (List.not_mem_nil m0))
            (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
              fun m0 => False.elim (List.not_mem_nil m0)) ha.1)
      have h2 := v1_iff_mapR f₁ f₂ rest Γ (f₂ a :: post)
        (fun b hb => hiff b (List.Mem.tail _ hb))
        (.weaken (fun _ m => m) (fun _ md =>
            (List.mem_cons.mp md).elim
              (· ▸ List.mem_append_right _ List.mem_cons_self)
              fun m1 => (List.mem_append.mp m1).elim
                (List.mem_append_left _)
                fun m2 => List.mem_append_right _ (List.Mem.tail _ m2)) h1)
      exact .weaken (fun _ m => m) (fun _ md =>
          (List.mem_append.mp md).elim
            (fun m1 => List.Mem.tail _ (List.mem_append_left _ m1))
            fun m2 => (List.mem_cons.mp m2).elim (· ▸ List.mem_cons_self)
              fun m3 => List.Mem.tail _ (List.mem_append_right _ m3)) h2

/-- Reflexivity of `PV1Term` equality under the `rsuvBussAux` translation in `V1SOProof`. -/
theorem v1_rsuv_eqRefl {ctx : Nat} (t : PV1Term false ctx)
    (sMap : Fin ctx → Nat) (nB sB : Nat) {Γ₀ Δ₀ : List SOForm}
    (hp : 0 < nB) (hs : ∀ i, sMap i < sB) :
    V1SOProof Γ₀ (rsuvBussAux true sMap nB sB (.eq t t) :: Δ₀) := by
  dsimp only [rsuvBussAux]
  have hat := atom_hsMap_of_span (t₁ := t) (t₂ := t) (fun i => Or.inl (hs i))
  refine v1_rsuvAtom_intro true false t t sMap nB sB 0 hp hat.1 hat.2.1 hat.2.2.1 hat.2.2.2
    fun W₁ W₂ hW1 _ _ _ => ?_
  simp only [↓reduceIte]
  have hsp : sB + 2 + pv1StrSpan t.toFunc < W₁ :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left _ _) _) (Nat.le_max_right _ _)) hW1
  exact .weaken (fun _ m => m)
    (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self) fun m0 => False.elim (List.not_mem_nil m0))
    (v1_pv1Term_unique t sMap W₁ W₂ nB (sB + 2) nB (sB + 2) nB hp hp
      hat.1 (Or.inr (by omega)) hat.2.1 (Or.inr (by omega)))

/-- Equality substitution `t₁ = t₂, φ[t₁/0] ⊢ φ[t₂/0]` under `rsuvBussAux` in `V1SOProof`. -/
theorem v1_rsuv_eqSubst {ctx : Nat} (t₁ t₂ : PV1Term false ctx)
    (φ : BussForm (ctx + 1)) (sMap : Fin ctx → Nat) (nB sB : Nat) {Γ₀ Δ₀ : List SOForm}
    (hp : 0 < nB) (hs : ∀ i, sMap i < sB) :
    V1SOProof
      (rsuvBussAux true sMap nB sB (.eq t₁ t₂) ::
        rsuvBussAux true sMap nB sB (φ.subst (substOne t₁)) :: Γ₀)
      (rsuvBussAux true sMap nB sB (φ.subst (substOne t₂)) :: Δ₀) := by
  obtain ⟨flS, hflS1, hflS2, hflS_phi⟩ :
      ∃ fs : Nat, sB + 3 + pv1StrSpan t₁.toFunc < fs ∧
        sB + 3 + pv1StrSpan t₂.toFunc < fs ∧ sB + 3 + rsuvStrSpan φ < fs :=
    ⟨sB + 3 + pv1StrSpan t₁.toFunc + pv1StrSpan t₂.toFunc + rsuvStrSpan φ + 5,
      by omega, by omega, by omega⟩
  refine v1_pv1FuncEval_intro_fresh t₁.toFunc sMap nB sB flS hp (fun i => Or.inl (hs i))
    fun W₁ hW1 => ?_
  have hW1_fl : flS < W₁ := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hW1
  refine v1_pv1FuncEval_intro_fresh t₂.toFunc sMap nB sB W₁ hp (fun i => Or.inl (hs i))
    fun W₂ hW2 => ?_
  have hW2_W1 : W₁ < W₂ := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hW2
  refine v1_focusL (A := rsuvBussAux true sMap nB sB (.eq t₁ t₂)) ?_
    (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
  dsimp only [rsuvBussAux]
  refine v1_rsuvAtom_elim true false t₁ t₂ sMap nB sB W₂
    (fun i => Nat.ne_of_gt (hs i)) (fun i => Nat.ne_of_gt (Nat.lt_succ_of_lt (hs i)))
    fun U₁ U₂ hU1 hU2 _ _ => ?_
  simp only [↓reduceIte]
  have hU1_W2 : W₂ < U₁ := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hU1
  have hU1_sp : sB + 2 + max (pv1StrSpan t₁.toFunc) (pv1StrSpan t₂.toFunc) < U₁ :=
    Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hU1
  let Γ₁ : List SOForm :=
    .s0 (binEqForm U₁ U₂ nB) ::
    pv1FuncEval t₁.toFunc sMap U₁ nB (sB + 2) ::
    pv1FuncEval t₂.toFunc sMap U₂ nB (sB + 2) ::
    pv1FuncEval t₂.toFunc sMap W₂ nB sB ::
    pv1FuncEval t₁.toFunc sMap W₁ nB sB ::
    rsuvBussAux true sMap nB sB (.eq t₁ t₂) ::
    rsuvBussAux true sMap nB sB (φ.subst (substOne t₁)) :: Γ₀
  have hU1_W1 : V1SOProof Γ₁ [.s0 (binEqForm U₁ W₁ 0)] :=
    .weaken (fun _ mg => (List.mem_cons.mp mg).elim
        (· ▸ List.Mem.tail _ List.mem_cons_self)
        fun m1 => (List.mem_cons.mp m1).elim
          (· ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))
          fun m0 => False.elim (List.not_mem_nil m0))
      (fun _ m => m)
      (v1_pv1Term_unique t₁ sMap U₁ W₁ nB (sB + 2) nB sB 0 hp hp
        (fun i => Or.inl (Nat.lt_of_lt_of_le (hs i) (Nat.le_add_right sB 2)))
        (Or.inr (by omega)) (fun i => Or.inl (hs i)) (Or.inr (by omega)))
  have hU2_W2 : V1SOProof Γ₁ [.s0 (binEqForm U₂ W₂ 0)] :=
    .weaken (fun _ mg => (List.mem_cons.mp mg).elim
        (· ▸ List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
        fun m1 => (List.mem_cons.mp m1).elim
          (· ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
          fun m0 => False.elim (List.not_mem_nil m0))
      (fun _ m => m)
      (v1_pv1Term_unique t₂ sMap U₂ W₂ nB (sB + 2) nB sB 0 hp hp
        (fun i => Or.inl (Nat.lt_of_lt_of_le (hs i) (Nat.le_add_right sB 2)))
        (Or.inr (by omega)) (fun i => Or.inl (hs i)) (Or.inr (by omega)))
  refine v1_cut1L (.s0 (binEqForm U₁ W₁ 0)) hU1_W1 ?_
  refine v1_cut1L (.s0 (binEqForm U₂ W₂ 0))
    (.weaken (fun _ m => List.Mem.tail _ m) (fun _ m => m) hU2_W2) ?_
  refine v1_cut1L (.s0 (binEqForm W₁ W₂ 0))
    (v1_s0_from_ctx (pre := [binEqForm U₂ W₂ 0, binEqForm U₁ W₁ 0, binEqForm U₁ U₂ nB])
      (fun g mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
        fun m1 => (List.mem_cons.mp m1).elim (· ▸ List.Mem.tail _ List.mem_cons_self)
          fun m2 => (List.mem_cons.mp m2).elim (· ▸ List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
            fun m0 => False.elim (List.not_mem_nil m0))
      fun ρ σ hall => by
        have h2 := hall _ List.mem_cons_self
        have h1 := hall _ (List.Mem.tail _ List.mem_cons_self)
        have h0 := hall _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
        rw [sat_binEqForm, decide_eq_true_eq] at h0 h1 h2 ⊢; omega) ?_
  have hW1_phi : sB + 3 + rsuvStrSpan φ ≤ W₁ := Nat.le_of_lt (Nat.lt_trans hflS_phi hW1_fl)
  have hW1_t1 : sB + pv1StrSpan t₁.toFunc ≤ W₁ :=
    Nat.le_of_lt (Nat.lt_trans (by omega : sB + pv1StrSpan t₁.toFunc < sB + 3 + pv1StrSpan t₁.toFunc)
      (Nat.lt_trans hflS1 hW1_fl))
  have hW2_phi : sB + 3 + rsuvStrSpan φ ≤ W₂ := Nat.le_of_lt (Nat.lt_trans (Nat.lt_trans hflS_phi hW1_fl) hW2_W1)
  have hW2_t2 : sB + pv1StrSpan t₂.toFunc ≤ W₂ :=
    Nat.le_of_lt (Nat.lt_trans (by omega : sB + pv1StrSpan t₂.toFunc < sB + 3 + pv1StrSpan t₂.toFunc)
      (Nat.lt_trans (Nat.lt_trans hflS2 hW1_fl) hW2_W1))
  let Γ₂ := .s0 (binEqForm W₁ W₂ 0) :: .s0 (binEqForm U₂ W₂ 0) :: .s0 (binEqForm U₁ W₁ 0) :: Γ₁
  have h1 := v1_rsuvBussAux_substOne_iff φ true t₁ W₁ sMap nB sB (nB + 2) (sB + 3) Γ₂
    hp (Nat.succ_pos (nB + 1)) (fun i => Or.inl (hs i))
    (fun i => by
      cases i using Fin.cases with
      | zero => dsimp only [Fin.cases_zero]; exact Or.inr hW1_phi
      | succ k => dsimp only [Fin.cases_succ]; exact Or.inl (Nat.lt_of_lt_of_le (hs k) (Nat.le_add_right sB 3)))
    (fun i => Or.inl (hs i)) (Or.inr hW1_t1)
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))))))
  have hc := v1_rsuvBussAux_strCongr φ true (Fin.cases W₁ sMap) (Fin.cases W₂ sMap)
    (nB + 2) (sB + 3) (nB + 2) (sB + 3) Γ₂ (Nat.succ_pos (nB + 1)) (Nat.succ_pos (nB + 1))
    (fun i => by
      cases i using Fin.cases with
      | zero => dsimp only [Fin.cases_zero]; exact Or.inr hW1_phi
      | succ k => dsimp only [Fin.cases_succ]; exact Or.inl (Nat.lt_of_lt_of_le (hs k) (Nat.le_add_right sB 3)))
    (fun i => by
      cases i using Fin.cases with
      | zero => dsimp only [Fin.cases_zero]; exact Or.inr hW2_phi
      | succ k => dsimp only [Fin.cases_succ]; exact Or.inl (Nat.lt_of_lt_of_le (hs k) (Nat.le_add_right sB 3)))
    fun i => by
      cases i using Fin.cases with
      | zero => exact .ax List.mem_cons_self List.mem_cons_self
      | succ k =>
          exact v1_s0_from_ctx (pre := []) (fun _ m0 => False.elim (List.not_mem_nil m0))
            fun _ _ _ => by rw [sat_binEqForm, decide_eq_true_eq]; dsimp only [Fin.cases_succ]
  have h2 := v1_rsuvBussAux_substOne_iff φ true t₂ W₂ sMap nB sB (nB + 2) (sB + 3) Γ₂
    hp (Nat.succ_pos (nB + 1)) (fun i => Or.inl (hs i))
    (fun i => by
      cases i using Fin.cases with
      | zero => dsimp only [Fin.cases_zero]; exact Or.inr hW2_phi
      | succ k => dsimp only [Fin.cases_succ]; exact Or.inl (Nat.lt_of_lt_of_le (hs k) (Nat.le_add_right sB 3)))
    (fun i => Or.inl (hs i)) (Or.inr hW2_t2)
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ List.mem_cons_self))))))
  refine .cut (rsuvBussAux true (Fin.cases W₁ sMap) (nB + 2) (sB + 3) φ)
    (.weaken (fun _ mg => (List.mem_cons.mp mg).elim
        (· ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))))))))
        fun m => m)
      (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
        fun m0 => False.elim (List.not_mem_nil m0)) h1.1) ?_
  refine .cut (rsuvBussAux true (Fin.cases W₂ sMap) (nB + 2) (sB + 3) φ)
    (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self) fun m => List.Mem.tail _ m)
      (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
        fun m0 => False.elim (List.not_mem_nil m0)) hc.1) ?_
  exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
      fun m => List.Mem.tail _ (List.Mem.tail _ m))
    (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
      fun m0 => False.elim (List.not_mem_nil m0)) h2.2

private theorem opsNoCapture_cons_str_of_hasBound {Y Z : Nat} :
    ∀ {ops : List SubOp} {φ : SOForm},
      hasBoundStrSO Z φ = false → opsNoCapture ops φ → opsNoCapture (.inr (Y, Z) :: ops) φ
  | _, .s0 _, _, _ => trivial
  | _, .and _ _, hZ, ⟨h1, h2⟩ | _, .or _ _, hZ, ⟨h1, h2⟩ => by
      simp only [hasBoundStrSO, Bool.or_eq_false_iff] at hZ
      exact ⟨opsNoCapture_cons_str_of_hasBound hZ.1 h1, opsNoCapture_cons_str_of_hasBound hZ.2 h2⟩
  | _, .bAll _ _ _, hZ, ⟨hz, hφ⟩ | _, .bEx _ _ _, hZ, ⟨hz, hφ⟩ =>
      ⟨hz, opsNoCapture_cons_str_of_hasBound hZ hφ⟩
  | _, .exStr X _ _, hZ, ⟨hX, hφ⟩ | _, .allStr X _ _, hZ, ⟨hX, hφ⟩ => by
      simp only [hasBoundStrSO, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hZ
      refine ⟨⟨fun _ => Ne.symm hZ.1, hX⟩, ?_⟩
      dsimp only [filterStrOps]
      rcases Decidable.em (X = Y) with rfl | hXY
      · simp only [↓reduceIte]; exact hφ
      · simp only [hXY, ↓reduceIte]; exact opsNoCapture_cons_str_of_hasBound hZ.2 hφ

private theorem v1_renameFreeStrSO_substNumSO_unused {Y Z x : Nat} {s : NumTerm} {φ : SOForm}
    (hfree : hasFreeNumSO x φ = false) (hcap : noCaptureSubstSO x s φ = true)
    (hZ : hasBoundStrSO Z φ = false) :
    V1Iff [] (renameFreeStrSO Y Z (substNumSO x s φ)) (renameFreeStrSO Y Z φ) :=
  v1_applyOps_congr φ [.inr (Y, Z), .inl (x, s)] [.inr (Y, Z)]
    (opsNoCapture_cons_str_of_hasBound hZ (opsNoCapture_single_num hcap))
    (opsNoCapture_single_str hZ) fun ρ _ =>
    ⟨fun z hz => by
        dsimp only [evalOps]
        have hzx : z ≠ x := fun e => by rw [e, hfree] at hz; exact Bool.noConfusion hz
        exact updateEnv_ne _ _ hzx,
      fun _ _ => rfl⟩

private theorem v1_s0_caseSplit {Γ Δ : List SOForm} (A B : SigmaB0Form)
    (hAB : ∀ (ρ : Nat → Nat) (σ : Nat → ParisWilkieAC0FregeIndependence.Word),
      satSigmaB0 ρ σ A = true ∨ satSigmaB0 ρ σ B = true)
    (hA : V1SOProof (.s0 A :: Γ) Δ) (hB : V1SOProof (.s0 B :: Γ) Δ) : V1SOProof Γ Δ :=
  have hSp : V1SOProof Γ [.s0 A, .s0 B] :=
    v1_s0_valid_from_ctx (pre := []) (post := [A, B])
      (fun _ m0 => False.elim (List.not_mem_nil m0))
      (fun _ hd => (List.mem_cons.mp hd).elim (· ▸ List.mem_cons_self)
        fun m1 => (List.mem_cons.mp m1).elim (· ▸ List.Mem.tail _ List.mem_cons_self)
          fun m0 => False.elim (List.not_mem_nil m0))
      fun ρ σ _ => (hAB ρ σ).elim (fun h => ⟨A, List.mem_cons_self, h⟩)
        fun h => ⟨B, List.Mem.tail _ List.mem_cons_self, h⟩
  .cut (.s0 A)
    (.cut (.s0 B)
      (.weaken (fun _ m => m)
        (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.Mem.tail _ List.mem_cons_self)
          fun m1 => (List.mem_cons.mp m1).elim (· ▸ List.mem_cons_self)
            fun m0 => False.elim (List.not_mem_nil m0)) hSp)
      (.weaken (fun _ m => m) (fun _ md => List.Mem.tail _ md) hB))
    hA

private theorem numTerm_eval_updateStr_unused (A : Nat) (w : ParisWilkieAC0FregeIndependence.Word)
    (ρ : Nat → Nat) (σ : Nat → ParisWilkieAC0FregeIndependence.Word) :
    ∀ (t : NumTerm), t.hasStrVar A = false → t.eval ρ (updateEnv σ A w) = t.eval ρ σ
  | .zero, _ | .one, _ | .var _, _ => rfl
  | .len X, h => by
      dsimp only [NumTerm.hasStrVar] at h; rw [decide_eq_false_iff_not] at h
      dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_ne _ _ h]
  | .add a b, h | .mul a b, h => by
      simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at h
      have ha := numTerm_eval_updateStr_unused A w ρ σ a h.1
      have hb := numTerm_eval_updateStr_unused A w ρ σ b h.2
      dsimp only [NumTerm.eval, NumTerm.evalLen] at ha hb ⊢
      rw [ha, hb]

private theorem sat_renameStrS0_shiftedPrefixForm {Zt A X dVar iBit : Nat} {tK : NumTerm}
    (hAZ : A ≠ Zt) (hid : iBit ≠ dVar)
    (hti : ∀ v ρ σ, tK.eval (updateEnv ρ iBit v) σ = tK.eval ρ σ)
    (htd : ∀ v ρ σ, tK.eval (updateEnv ρ dVar v) σ = tK.eval ρ σ)
    (htA : tK.hasStrVar A = false) (ρ : Nat → Nat) (σ : Nat → ParisWilkieAC0FregeIndependence.Word) :
    satSigmaB0 ρ σ (renameStrS0 A X (shiftedPrefixForm Zt A dVar iBit tK)) = true ↔
      (∀ i < (σ Zt).length, OracleCircuit.lookup (σ X) i =
        if (σ Zt).length ≤ tK.eval ρ σ then OracleCircuit.lookup (σ Zt) i
        else OracleCircuit.lookup (σ Zt) (i + ((σ Zt).length - tK.eval ρ σ))) := by
  rw [satSigmaB0_renameStrS0']
  have hZl : (updateEnv σ A (σ X) Zt).length = (σ Zt).length :=
    congrArg List.length (updateEnv_ne _ _ (Ne.symm hAZ))
  have hev : tK.eval ρ (updateEnv σ A (σ X)) = tK.eval ρ σ :=
    numTerm_eval_updateStr_unused A (σ X) ρ σ tK htA
  dsimp only [shiftedPrefixForm, satSigmaB0]
  have hlen : NumTerm.eval ρ (updateEnv σ A (σ X)) (.len Zt) = (σ Zt).length := hZl
  rw [hlen]
  simp only [List.all_eq_true, List.mem_range, satSigmaB0_iff, satSigmaB0, beq_iff_eq]
  refine forall_congr' fun i => imp_congr Iff.rfl ?_
  have hmem : OracleCircuit.lookup (updateEnv σ A (σ X) A)
      (NumTerm.eval (updateEnv ρ iBit i) (updateEnv σ A (σ X)) (.var iBit)) =
      OracleCircuit.lookup (σ X) i := by
    dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
  rw [hmem, sat_shiftedPrefixBit hid hti htd, hev, updateEnv_ne _ _ (Ne.symm hAZ)]

private theorem v1_pv1Eval_halfVar0_s0 {ctx : Nat} (X : Nat) (sMap : Fin ctx → Nat) (H nB sN : Nat)
    {Γ Δ : List SOForm} (hp : 0 < nB)
    (hs : ∀ i, Fin.cases X sMap i < sN ∨
      sN + pv1StrSpan (halfTerm (.var (0 : Fin (ctx + 1)) : PV1Term false (ctx + 1))).toFunc ≤ Fin.cases X sMap i)
    (hH : H < sN ∨
      sN + pv1StrSpan (halfTerm (.var (0 : Fin (ctx + 1)) : PV1Term false (ctx + 1))).toFunc ≤ H)
    (hMem : pv1FuncEval (halfTerm (.var (0 : Fin (ctx + 1)) : PV1Term false (ctx + 1))).toFunc
        (Fin.cases X sMap) H nB sN ∈ Γ) :
    V1SOProof Γ (.s0 (codeEqOutForm (fun _ : Fin 1 => X) (.half (.cvar 0)) H nB) :: Δ) := by
  dsimp only [halfTerm] at hs hH hMem
  refine v1_pv1Eval_app_elim (m := 1) (ctx := ctx + 1)
    .half (fun _ => (.var (0 : Fin (ctx + 1)))) (fun i => Fin.cases X sMap i) H nB sN (max X H)
    hs hH hMem fun mid _ _ => ?_
  refine v1_s0_from_ctx
    (pre := [codeEqOutForm mid (.half (.cvar 0)) H nB,
      codeEqOutForm (fun i => Fin.cases X sMap i) (.cvar (0 : Fin (ctx + 1))) (mid 0) nB])
    (fun g hg => (List.mem_cons.mp hg).elim (· ▸ List.mem_cons_self)
      fun m1 => (List.mem_cons.mp m1).elim (· ▸ List.Mem.tail _ List.mem_cons_self)
        fun m0 => False.elim (List.not_mem_nil m0))
    fun ρ σ hall => ?_
  have h1 := hall _ List.mem_cons_self
  have h2 := hall _ (List.Mem.tail _ List.mem_cons_self)
  rw [sat_codeEqOutForm_pub _ _ ρ σ H nB hp, decide_eq_true_eq] at h1
  rw [sat_codeEqOutForm_pub _ _ ρ σ (mid 0) nB hp, decide_eq_true_eq] at h2
  rw [sat_codeEqOutForm_pub _ _ ρ σ H nB hp, decide_eq_true_eq]
  dsimp only [S11Code.eval, Fin.cases_zero] at h1 h2 ⊢; rw [h1, h2]

private theorem v1_rsuv_pind {ctx : Nat} (φ : BussForm (ctx + 1)) (t : PV1Term false ctx)
    (sMap : Fin ctx → Nat) (nB sB : Nat) {Γ₀ Δ₀ : List SOForm}
    (hp : 0 < nB) (hs : ∀ i, sMap i < sB) (hφ : IsSigma1b φ = true)
    (hBase : V1SOProof Γ₀ (rsuvBussAux true sMap nB sB (φ.subst (substOne zeroTerm)) :: Δ₀))
    (hStep : ∀ X nB' sB', 0 < nB' → (∀ j, Fin.cases X sMap j < sB') →
      V1SOProof (rsuvBussAux true (Fin.cases X sMap) nB' sB'
          (φ.subst (substZeroInPlace (halfTerm (.var 0)))) :: Γ₀)
        (rsuvBussAux true (Fin.cases X sMap) nB' sB' φ :: Δ₀)) :
    V1SOProof Γ₀ (rsuvBussAux true sMap nB sB (φ.subst (substOne t)) :: Δ₀) := by
  obtain ⟨flT, hflT_phi, hflT_G, hflT_D⟩ :
      ∃ ft : Nat, sB + 12 + rsuvStrSpan φ < ft ∧ maxStrList Γ₀ < ft ∧ maxStrList Δ₀ < ft :=
    ⟨sB + 12 + rsuvStrSpan φ + maxStrList Γ₀ + maxStrList Δ₀ + 5, by omega, by omega, by omega⟩
  refine v1_pv1FuncEval_intro_fresh t.toFunc sMap nB sB flT hp (fun i => Or.inl (hs i)) fun Zt hZt => ?_
  have hZt_fl : flT < Zt := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hZt
  have hZt_sp : sB + pv1StrSpan t.toFunc < Zt :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hZt
  have hZt_phi : sB + 12 + rsuvStrSpan φ < Zt := Nat.lt_trans hflT_phi hZt_fl
  let X_b := sB + rsuvStrSpan φ + 5
  have hXb_le : sB + rsuvStrSpan φ ≤ X_b := Nat.le_add_right _ 5
  have hXb_lt_Zt : X_b < Zt := by omega
  let body := rsuvBussAux true (Fin.cases X_b sMap) nB sB φ
  have hbody_sig : IsSigma11b body = true := isSigma1b_imp_isSigma11b_rsuvBussAux φ _ _ _ hφ
  have hbody_freeZ : hasFreeStrSO Zt body = false :=
    hasFreeStrSO_rsuvBussAux φ true (Fin.cases X_b sMap) nB sB Zt fun i => by
      cases i using Fin.cases with
      | zero => exact Nat.ne_of_lt hXb_lt_Zt
      | succ j => exact Nat.ne_of_lt (Nat.lt_trans (hs j) (by omega))
  have hbody_bndZ : hasBoundStrSO Zt body = false :=
    hasBoundStrSO_rsuvBussAux φ true (Fin.cases X_b sMap) nB sB Zt (Or.inr (Nat.le_of_lt (by omega)))
  have hbody_bndXb : hasBoundStrSO X_b body = false :=
    hasBoundStrSO_rsuvBussAux φ true (Fin.cases X_b sMap) nB sB X_b (Or.inr hXb_le)
  obtain ⟨kVar, hk_nb, hk_body, hk_eval, hk_Γ, hk_Δ⟩ :
      ∃ k : Nat, nB < k ∧ maxNumVarSO body < k ∧
        maxNumVarSO (pv1FuncEval t.toFunc sMap Zt nB sB) < k ∧ maxNumList Γ₀ < k ∧ maxNumList Δ₀ < k :=
    ⟨nB + maxNumVarSO body + maxNumVarSO (pv1FuncEval t.toFunc sMap Zt nB sB) +
        maxNumList Γ₀ + maxNumList Δ₀ + 10,
      by omega, by omega, by omega, by omega, by omega⟩
  let iBit := kVar + 1
  let dVar := kVar + 2
  let yInd := kVar + 5
  let Ψ : SOForm := .exStr X_b (.len Zt) (.and (.s0 (shiftedPrefixForm Zt X_b dVar iBit (.var kVar))) body)
  have hsp_max : maxNumVarSO (.s0 (shiftedPrefixForm Zt X_b dVar iBit (.var kVar))) ≤ dVar := by
    dsimp only [shiftedPrefixForm, shiftedPrefixBit, maxNumVarSO, SigmaB0Form.maxVar,
      SigmaB0Form.iff, SigmaB0Form.imp, NumTerm.maxVar]
    omega
  have hΨ_max : maxNumVarSO Ψ < yInd := by
    dsimp only [Ψ, maxNumVarSO, NumTerm.maxVar]
    exact Nat.max_lt.mpr ⟨Nat.zero_lt_succ _,
      Nat.max_lt.mpr ⟨Nat.lt_of_le_of_lt hsp_max (by omega), Nat.lt_trans hk_body (by omega)⟩⟩
  have hΨ_sig : IsSigma11b Ψ = true := hbody_sig
  have hΨ_cap : noCaptureSubstSO kVar (.len Zt) Ψ = true :=
    noCaptureSubstSO_len_of_fresh kVar Zt (by
      dsimp only [Ψ, hasBoundStrSO, NumTerm.hasStrVar, Bool.false_or]
      rw [decide_eq_false (Nat.ne_of_lt hXb_lt_Zt), Bool.false_or]; exact hbody_bndZ)
  have hbody_freeK : hasFreeNumSO kVar body = false := hasFreeNumSO_rsuvBussAux _ _ _ _ _ _
  have hHalfSp : pv1StrSpan (halfTerm (.var (0 : Fin (ctx + 1)) : PV1Term false (ctx + 1))).toFunc ≤ 1 := by
    dsimp only [halfTerm, PV1Term.toFunc, pv1StrSpan]; simp only [finMaxNat]; exact Nat.le_refl 1
  have hren_gen : ∀ W, sB + rsuvStrSpan φ ≤ W →
      renameFreeStrSO X_b W body = rsuvBussAux true (Fin.cases W sMap) nB sB φ := fun W _ => by
    dsimp only [body]
    rw [renameFreeStrSO_rsuvBussAux X_b W φ true (Fin.cases X_b sMap) nB sB (Or.inr hXb_le)]
    congr 1; funext i; cases i using Fin.cases with
    | zero => simp [Fin.cases_zero]
    | succ j => simp [Fin.cases_succ, show sMap j ≠ X_b by exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (hs j) (by omega))]
  have hind : V1SOProof (pv1FuncEval t.toFunc sMap Zt nB sB :: Γ₀) (substNumSO kVar (.len Zt) Ψ :: Δ₀) := by
    refine .indSigma11b kVar yInd (.len Zt) Ψ hΨ_sig hΨ_cap
      ⟨hΨ_max, fun γ hγ => (List.mem_cons.mp hγ).elim (· ▸ Nat.lt_trans hk_eval (by omega))
          (fun m => Nat.lt_of_le_of_lt (maxNumVarSO_le_maxNumList m) (Nat.lt_trans hk_Γ (by omega))),
        fun δ hδ => Nat.lt_of_le_of_lt (maxNumVarSO_le_maxNumList hδ) (Nat.lt_trans hk_Δ (by omega))⟩ ?_ ?_
    · dsimp only [Ψ]; rw [substNumSO_exStr, substNumSO_and, substNumSO_s0]
      refine v1_pv1FuncEval_intro_fresh zeroTerm.toFunc sMap nB sB (Zt + 5) hp (fun i => Or.inl (hs i))
        fun W₀ hW0 => ?_
      have hW0_Zt : Zt + 5 < W₀ := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hW0
      refine v1_cut1L (.s0 (binZeroForm W₀ nB))
        (v1_pv1Eval_zeroTerm_s0 sMap W₀ nB sB (fun i => Or.inl (hs i)) (Or.inr (by omega)) List.mem_cons_self) ?_
      refine .cut (.exStr (W₀ + 1) (.len Zt) (.s0 (shiftedPrefixForm Zt (W₀ + 1) dVar iBit .zero)))
        (v1_shiftedPrefix_exists Zt (W₀ + 1) dVar iBit .zero (by omega) rfl (by omega)) ?_
      refine v1_exStrL_any (W₀ + 5) fun X0 hX0 _ => ?_
      have hX0_W0 : W₀ + 5 < X0 := hX0
      have hX0_bnd : hasBoundStrSO X0 body = false :=
        hasBoundStrSO_rsuvBussAux φ true (Fin.cases X_b sMap) nB sB X0 (Or.inr (by omega))
      have hX0_bnd0 : hasBoundStrSO X0 (substNumSO kVar .zero body) = false :=
        hasBoundStrSO_substNumSO hX0_bnd
      let Γ₁ := .s0 (.eq (.len X0) (.len Zt)) ::
        .s0 (renameStrS0 (W₀ + 1) X0 (shiftedPrefixForm Zt (W₀ + 1) dVar iBit .zero)) ::
        .s0 (binZeroForm W₀ nB) :: pv1FuncEval zeroTerm.toFunc sMap W₀ nB sB ::
        pv1FuncEval t.toFunc sMap Zt nB sB :: Γ₀
      have hEqW0 : V1SOProof Γ₁ [.s0 (binEqForm W₀ X0 0)] :=
        v1_s0_from_ctx
          (pre := [.eq (.len X0) (.len Zt),
            renameStrS0 (W₀ + 1) X0 (shiftedPrefixForm Zt (W₀ + 1) dVar iBit .zero),
            binZeroForm W₀ nB])
          (fun g hg => (List.mem_cons.mp hg).elim (· ▸ List.mem_cons_self)
            fun m1 => (List.mem_cons.mp m1).elim (· ▸ List.Mem.tail _ List.mem_cons_self)
              fun m2 => (List.mem_cons.mp m2).elim (· ▸ List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
                fun m0 => False.elim (List.not_mem_nil m0))
          fun ρ σ hall => by
            have hl := hall _ List.mem_cons_self
            have hpr := hall _ (List.Mem.tail _ List.mem_cons_self)
            have hz := hall _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
            dsimp only [satSigmaB0] at hl
            rw [decide_eq_true_eq] at hl
            dsimp only [NumTerm.eval, NumTerm.evalLen] at hl
            rw [satSigmaB0_renameStrS0'] at hpr
            have hbx := binWordToNat_of_shiftedPrefixForm (by omega : iBit ≠ dVar)
              (fun _ _ _ => rfl) (fun _ _ _ => rfl)
              (by rw [updateEnv_same, updateEnv_ne _ _ (by omega : Zt ≠ W₀ + 1)]; exact hl) hpr
            rw [updateEnv_same, updateEnv_ne _ _ (by omega : Zt ≠ W₀ + 1)] at hbx
            have hz0 : NumTerm.eval ρ (updateEnv σ (W₀ + 1) (σ X0)) .zero = 0 := rfl
            rw [hz0] at hbx
            rw [sat_binZeroForm, decide_eq_true_eq] at hz
            rw [sat_binEqForm, decide_eq_true_eq, hz, hbx]
            split_ifs with hL
            · obtain hL0 : (σ Zt).length = 0 := by omega
              dsimp [binWordToNat]; rw [hL0]; rfl
            · exact (Nat.div_eq_of_lt (binWordToNat_lt_two_pow _)).symm
      have hsubW0 := v1_rsuvBussAux_substOne_iff φ true zeroTerm W₀ sMap nB sB (nB + 2) (sB + 3) Γ₁
        hp (by omega) (fun i => Or.inl (hs i))
        (fun i => by cases i using Fin.cases with
          | zero => dsimp only [Fin.cases_zero]; exact Or.inr (by omega)
          | succ j => dsimp only [Fin.cases_succ]; exact Or.inl (Nat.lt_trans (hs j) (by omega)))
        (fun i => Or.inl (hs i)) (Or.inr (by omega))
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
      have hcW0 := v1_rsuvBussAux_strCongr φ true (Fin.cases W₀ sMap) (Fin.cases X0 sMap)
        (nB + 2) (sB + 3) nB sB Γ₁ (by omega) hp
        (fun i => by cases i using Fin.cases with
          | zero => dsimp only [Fin.cases_zero]; exact Or.inr (by omega)
          | succ j => dsimp only [Fin.cases_succ]; exact Or.inl (Nat.lt_trans (hs j) (by omega)))
        (fun i => by cases i using Fin.cases with
          | zero => dsimp only [Fin.cases_zero]; exact Or.inr (by omega)
          | succ j => dsimp only [Fin.cases_succ]; exact Or.inl (hs j))
        fun i => by
          cases i using Fin.cases with
          | zero => exact hEqW0
          | succ j =>
              exact (v1_s0_from_ctx (pre := []) (fun _ m0 => False.elim (List.not_mem_nil m0))
                fun _ _ _ => by rw [sat_binEqForm, decide_eq_true_eq]; dsimp only [Fin.cases_succ])
      have hcap0 : noCaptureSubstSO kVar .zero body = true :=
        noCaptureSubstSO_of_gt (y := yInd) (fun _ h => Bool.noConfusion h) (fun _ => rfl) (by omega)
      have hiff0 := v1_renameFreeStrSO_substNumSO_unused (Y := X_b) (Z := X0) hbody_freeK hcap0 hX0_bnd
      have hBody0 : V1SOProof Γ₁ (renameFreeStrSO X_b X0 (substNumSO kVar .zero body) :: Δ₀) := by
        refine .cut (rsuvBussAux true sMap nB sB (φ.subst (substOne zeroTerm)))
          (.weaken (fun _ m => List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
              (List.Mem.tail _ m)))))
            (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
              fun m' => List.Mem.tail _ (List.Mem.tail _ m'))
            hBase) ?_
        refine .cut (rsuvBussAux true (Fin.cases W₀ sMap) (nB + 2) (sB + 3) φ)
          (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self) fun m => List.Mem.tail _ m)
            (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
              fun m0 => False.elim (List.not_mem_nil m0)) hsubW0.1) ?_
        refine .cut (renameFreeStrSO X_b X0 body)
          (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
              fun m => List.Mem.tail _ (List.Mem.tail _ m))
            (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
              fun m0 => False.elim (List.not_mem_nil m0))
            (by rw [hren_gen X0 (by omega)]; exact hcW0.1)) ?_
        exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
            fun m0 => False.elim (List.not_mem_nil m0))
          (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
            fun m0 => False.elim (List.not_mem_nil m0))
          hiff0.2
      have hPr0 : V1SOProof Γ₁
          (.s0 (renameStrS0 X_b X0 ((shiftedPrefixForm Zt X_b dVar iBit (.var kVar)).substNum kVar .zero)) ::
            Δ₀) :=
        v1_s0_from_ctx
          (pre := [renameStrS0 (W₀ + 1) X0 (shiftedPrefixForm Zt (W₀ + 1) dVar iBit .zero)])
          (fun _ m => (List.mem_cons.mp m).elim (· ▸ List.Mem.tail _ List.mem_cons_self)
            fun m0 => False.elim (List.not_mem_nil m0))
          fun ρ σ hall => by
            have h1 := hall _ List.mem_cons_self
            rw [sat_renameStrS0_shiftedPrefixForm (by omega) (by omega)
              (fun _ _ _ => rfl) (fun _ _ _ => rfl) rfl] at h1
            have hzv : NumTerm.eval ρ (updateEnv σ X_b (σ X0)) .zero = 0 := rfl
            rw [satSigmaB0_renameStrS0', satSigmaB0_substNum, hzv, ← satSigmaB0_renameStrS0']
            rw [sat_renameStrS0_shiftedPrefixForm (Nat.ne_of_lt hXb_lt_Zt) (by omega)
              (fun _ _ _ => by dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by omega)])
              (fun _ _ _ => by dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by omega)]) rfl]
            intro i hi
            have hev0 : NumTerm.eval (updateEnv ρ kVar 0) σ (.var kVar) = 0 := by
              dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_same]
            have hz0 : NumTerm.eval ρ σ .zero = 0 := rfl
            have h1i := h1 i hi
            rw [hz0] at h1i; rw [hev0, h1i]
      exact .exStrR X0 (by dsimp only [hasBoundStrSO, NumTerm.hasStrVar, Bool.false_or]; exact hX0_bnd0)
        (.ax List.mem_cons_self List.mem_cons_self) (.andR hPr0 hBody0)
    · dsimp only [Ψ]; rw [substNumSO_exStr, substNumSO_and, substNumSO_s0]
      rw [substNumSO_exStr, substNumSO_and, substNumSO_s0]
      refine v1_exStrL_any (Zt + 5) fun X_y hXy _ => ?_
      have hXy_Zt : Zt + 5 < X_y := hXy
      have hXy_bnd : hasBoundStrSO X_y body = false :=
        hasBoundStrSO_rsuvBussAux φ true (Fin.cases X_b sMap) nB sB X_y (Or.inr (by omega))
      have hXy_bnd1 : hasBoundStrSO X_y (substNumSO kVar ((NumTerm.var yInd).add .one) body) = false :=
        hasBoundStrSO_substNumSO hXy_bnd
      refine v1_wSwapL ?_
      dsimp only [renameFreeStrSO, NumTerm.substNum]
      refine .andL ?_
      let Γy := .s0 (renameStrS0 X_b X_y
          ((shiftedPrefixForm Zt X_b dVar iBit (.var kVar)).substNum kVar (.var yInd))) ::
        renameFreeStrSO X_b X_y (substNumSO kVar (.var yInd) body) ::
        .s0 (.eq (.len X_y) (.len Zt)) :: pv1FuncEval t.toFunc sMap Zt nB sB :: Γ₀
      refine v1_s0_caseSplit (.le (.len Zt) (.var yInd)) (.lt (.var yInd) (.len Zt))
        (fun ρ σ => by
          dsimp only [satSigmaB0]
          rw [decide_eq_true_eq, decide_eq_true_eq]
          dsimp only [NumTerm.eval, NumTerm.evalLen]
          exact (Nat.lt_or_ge (ρ yInd) (σ Zt).length).symm) ?_ ?_
      · have hPrA : V1SOProof (.s0 (.le (.len Zt) (.var yInd)) :: Γy)
            (.s0 (renameStrS0 X_b X_y
              ((shiftedPrefixForm Zt X_b dVar iBit (.var kVar)).substNum kVar ((NumTerm.var yInd).add .one))) ::
              Δ₀) :=
          v1_s0_from_ctx
            (pre := [.le (.len Zt) (.var yInd),
              renameStrS0 X_b X_y ((shiftedPrefixForm Zt X_b dVar iBit (.var kVar)).substNum kVar (.var yInd))])
            (fun g hg => (List.mem_cons.mp hg).elim (· ▸ List.mem_cons_self)
              fun m1 => (List.mem_cons.mp m1).elim (· ▸ List.Mem.tail _ List.mem_cons_self)
                fun m0 => False.elim (List.not_mem_nil m0))
            fun ρ σ hall => by
              have hle := hall _ List.mem_cons_self
              have hpr := hall _ (List.Mem.tail _ List.mem_cons_self)
              dsimp only [satSigmaB0] at hle
              rw [decide_eq_true_eq] at hle
              dsimp only [NumTerm.eval, NumTerm.evalLen] at hle
              have hyv : NumTerm.eval ρ (updateEnv σ X_b (σ X_y)) (.var yInd) = ρ yInd := rfl
              have hy1v : NumTerm.eval ρ (updateEnv σ X_b (σ X_y)) ((NumTerm.var yInd).add .one) = ρ yInd + 1 := rfl
              rw [satSigmaB0_renameStrS0', satSigmaB0_substNum, hyv, ← satSigmaB0_renameStrS0'] at hpr
              rw [satSigmaB0_renameStrS0', satSigmaB0_substNum, hy1v, ← satSigmaB0_renameStrS0']
              rw [sat_renameStrS0_shiftedPrefixForm (Nat.ne_of_lt hXb_lt_Zt) (by omega)
                (fun _ _ _ => by dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by omega)])
                (fun _ _ _ => by dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by omega)])
                rfl] at hpr ⊢
              intro i hi
              have hpri := hpr i hi
              have hk0 : NumTerm.eval (updateEnv ρ kVar (ρ yInd)) σ (.var kVar) = ρ yInd := by
                dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_same]
              have hk1 : NumTerm.eval (updateEnv ρ kVar (ρ yInd + 1)) σ (.var kVar) = ρ yInd + 1 := by
                dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_same]
              rw [hk0] at hpri
              rw [hk1]
              simp only [hle, show (σ Zt).length ≤ ρ yInd + 1 by omega, ↓reduceIte] at hpri ⊢
              exact hpri
        have hcapY := noCaptureSubstSO_var_of_gt (x := kVar) (by omega : maxNumVarSO body < yInd)
        have hcap1 := noCaptureSubstSO_add1_of_gt (x := kVar) (by omega : maxNumVarSO body < yInd)
        have hiffY := v1_renameFreeStrSO_substNumSO_unused (Y := X_b) (Z := X_y) hbody_freeK hcapY hXy_bnd
        have hiff1 := v1_renameFreeStrSO_substNumSO_unused (Y := X_b) (Z := X_y) hbody_freeK hcap1 hXy_bnd
        have hBodyA : V1SOProof (.s0 (.le (.len Zt) (.var yInd)) :: Γy)
            (renameFreeStrSO X_b X_y (substNumSO kVar ((NumTerm.var yInd).add .one) body) :: Δ₀) :=
          v1_cut1L (renameFreeStrSO X_b X_y body)
            (.weaken (fun _ mg => (List.mem_cons.mp mg).elim
                (· ▸ List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
                fun m0 => False.elim (List.not_mem_nil m0))
              (fun _ m => m) hiffY.1)
            (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
                fun m0 => False.elim (List.not_mem_nil m0))
              (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
                fun m0 => False.elim (List.not_mem_nil m0)) hiff1.2)
        exact .exStrR X_y (by dsimp only [hasBoundStrSO, NumTerm.hasStrVar, Bool.false_or]; exact hXy_bnd1)
          (.ax (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))) List.mem_cons_self)
          (.andR hPrA hBodyA)
      · refine .cut (.exStr (X_y + 1) (.len Zt)
            (.s0 (shiftedPrefixForm Zt (X_y + 1) dVar iBit ((NumTerm.var yInd).add .one))))
          (v1_shiftedPrefix_exists Zt (X_y + 1) dVar iBit ((NumTerm.var yInd).add .one) (by omega) rfl (by omega)) ?_
        refine v1_exStrL_any (X_y + 5) fun X_next hXn _ => ?_
        have hXn_Xy : X_y + 5 < X_next := hXn
        have hXn_bnd : hasBoundStrSO X_next body = false :=
          hasBoundStrSO_rsuvBussAux φ true (Fin.cases X_b sMap) nB sB X_next (Or.inr (by omega))
        have hXn_bnd1 : hasBoundStrSO X_next (substNumSO kVar ((NumTerm.var yInd).add .one) body) = false :=
          hasBoundStrSO_substNumSO hXn_bnd
        let Γn := .s0 (.eq (.len X_next) (.len Zt)) ::
          .s0 (renameStrS0 (X_y + 1) X_next
            (shiftedPrefixForm Zt (X_y + 1) dVar iBit ((NumTerm.var yInd).add .one))) ::
          .s0 (.lt (.var yInd) (.len Zt)) :: Γy
        refine v1_pv1FuncEval_intro_fresh (halfTerm (.var (0 : Fin (ctx + 1))) : PV1Term false (ctx + 1)).toFunc
          (Fin.cases X_next sMap) nB (X_next + 1) (X_next + 5 + rsuvStrSpan φ) hp
          (fun i => by cases i using Fin.cases with
            | zero => dsimp only [Fin.cases_zero]; exact Or.inl (Nat.lt_succ_self X_next)
            | succ j => dsimp only [Fin.cases_succ]; exact Or.inl (Nat.lt_trans (hs j) (by omega)))
          fun H hH => ?_
        have hH_Xn : X_next + 5 + rsuvStrSpan φ < H := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hH
        let Γh := pv1FuncEval (halfTerm (.var (0 : Fin (ctx + 1))) : PV1Term false (ctx + 1)).toFunc
          (Fin.cases X_next sMap) H nB (X_next + 1) :: Γn
        have hHalfS0 : V1SOProof Γh [.s0 (codeEqOutForm (fun _ : Fin 1 => X_next) (.half (.cvar 0)) H nB)] :=
          v1_pv1Eval_halfVar0_s0 X_next sMap H nB (X_next + 1) hp
            (fun i => by cases i using Fin.cases with
              | zero => dsimp only [Fin.cases_zero]; exact Or.inl (Nat.lt_succ_self X_next)
              | succ j => dsimp only [Fin.cases_succ]; exact Or.inl (Nat.lt_trans (hs j) (by omega)))
            (Or.inr (by omega)) List.mem_cons_self
        refine v1_cut1L (.s0 (codeEqOutForm (fun _ : Fin 1 => X_next) (.half (.cvar 0)) H nB)) hHalfS0 ?_
        let Γh2 := .s0 (codeEqOutForm (fun _ : Fin 1 => X_next) (.half (.cvar 0)) H nB) :: Γh
        have hEqXyH : V1SOProof Γh2 [.s0 (binEqForm X_y H 0)] :=
          v1_s0_from_ctx
            (pre := [codeEqOutForm (fun _ : Fin 1 => X_next) (.half (.cvar 0)) H nB,
              .eq (.len X_next) (.len Zt),
              renameStrS0 (X_y + 1) X_next
                (shiftedPrefixForm Zt (X_y + 1) dVar iBit ((NumTerm.var yInd).add .one)),
              .lt (.var yInd) (.len Zt),
              renameStrS0 X_b X_y ((shiftedPrefixForm Zt X_b dVar iBit (.var kVar)).substNum kVar (.var yInd)),
              .eq (.len X_y) (.len Zt)])
            (fun g hg => by
              rcases List.mem_cons.mp hg with rfl | hg; · exact List.mem_cons_self
              rcases List.mem_cons.mp hg with rfl | hg; · exact List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)
              rcases List.mem_cons.mp hg with rfl | hg
              · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
              rcases List.mem_cons.mp hg with rfl | hg
              · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
              rcases List.mem_cons.mp hg with rfl | hg
              · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
                  List.mem_cons_self))))
              rcases List.mem_cons.mp hg with rfl | hg
              · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
                  (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))))
              exact False.elim (List.not_mem_nil hg))
            fun ρ σ hall => by
              obtain ⟨hhalf, hln, hpn, hlt, hpy, hly, _⟩ :=
                show satSigmaB0 ρ σ (codeEqOutForm (fun _ : Fin 1 => X_next) (.half (.cvar 0)) H nB) = true ∧
                  satSigmaB0 ρ σ (.eq (.len X_next) (.len Zt)) = true ∧
                  satSigmaB0 ρ σ (renameStrS0 (X_y + 1) X_next
                    (shiftedPrefixForm Zt (X_y + 1) dVar iBit ((NumTerm.var yInd).add .one))) = true ∧
                  satSigmaB0 ρ σ (.lt (.var yInd) (.len Zt)) = true ∧
                  satSigmaB0 ρ σ (renameStrS0 X_b X_y
                    ((shiftedPrefixForm Zt X_b dVar iBit (.var kVar)).substNum kVar (.var yInd))) = true ∧
                  satSigmaB0 ρ σ (.eq (.len X_y) (.len Zt)) = true ∧ True from
                ⟨hall _ List.mem_cons_self,
                  hall _ (List.Mem.tail _ List.mem_cons_self),
                  hall _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)),
                  hall _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))),
                  hall _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))),
                  hall _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
                    List.mem_cons_self))))), trivial⟩
              rw [sat_codeEqOutForm_pub _ _ ρ σ H nB hp, decide_eq_true_eq] at hhalf
              dsimp only [S11Code.eval, Fin.cases_zero] at hhalf
              dsimp only [satSigmaB0] at hln hlt hly
              rw [decide_eq_true_eq] at hln hlt hly
              dsimp only [NumTerm.eval, NumTerm.evalLen] at hln hlt hly
              rw [satSigmaB0_renameStrS0'] at hpn
              have hbn := binWordToNat_of_shiftedPrefixForm (by omega : iBit ≠ dVar)
                (fun _ _ _ => by dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by omega)])
                (fun _ _ _ => by dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by omega)])
                (by rw [updateEnv_same, updateEnv_ne _ _ (by omega : Zt ≠ X_y + 1)]; exact hln) hpn
              rw [updateEnv_same, updateEnv_ne _ _ (by omega : Zt ≠ X_y + 1)] at hbn
              have hyv : NumTerm.eval ρ (updateEnv σ X_b (σ X_y)) (.var yInd) = ρ yInd := rfl
              rw [satSigmaB0_renameStrS0', satSigmaB0_substNum, hyv] at hpy
              have hby := binWordToNat_of_shiftedPrefixForm (by omega : iBit ≠ dVar)
                (fun _ _ _ => by dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by omega)])
                (fun _ _ _ => by dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by omega)])
                (by rw [updateEnv_same, updateEnv_ne _ _ (by omega : Zt ≠ X_b)]; exact hly) hpy
              rw [updateEnv_same, updateEnv_ne _ _ (by omega : Zt ≠ X_b)] at hby
              have hky : NumTerm.eval (updateEnv ρ kVar (ρ yInd))
                  (updateEnv σ X_b (σ X_y)) (.var kVar) = ρ yInd := by
                dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_same]
              have hy1v : NumTerm.eval ρ (updateEnv σ (X_y + 1) (σ X_next))
                  ((NumTerm.var yInd).add .one) = ρ yInd + 1 := rfl
              rw [hky] at hby
              rw [hy1v] at hbn
              have hby' : binWordToNat (σ X_y) = binWordToNat (σ Zt) / 2 ^ ((σ Zt).length - ρ yInd) := by
                rw [hby]; split_ifs with hc <;> [omega; rfl]
              have hbn' : binWordToNat (σ X_next) =
                  binWordToNat (σ Zt) / 2 ^ ((σ Zt).length - (ρ yInd + 1)) := by
                rw [hbn]
                split_ifs with hL
                · have h0 : (σ Zt).length - (ρ yInd + 1) = 0 := by omega
                  rw [h0, Nat.pow_zero, Nat.div_one]
                · rfl
              rw [sat_binEqForm, decide_eq_true_eq, hby', hhalf, hbn',
                show (σ Zt).length - ρ yInd = ((σ Zt).length - (ρ yInd + 1)) + 1 by omega,
                Nat.pow_succ, Nat.div_div_eq_div_mul]
        have hcapY := noCaptureSubstSO_var_of_gt (x := kVar) (by omega : maxNumVarSO body < yInd)
        have hcap1 := noCaptureSubstSO_add1_of_gt (x := kVar) (by omega : maxNumVarSO body < yInd)
        have hiffY := v1_renameFreeStrSO_substNumSO_unused (Y := X_b) (Z := X_y) hbody_freeK hcapY hXy_bnd
        have hiff1 := v1_renameFreeStrSO_substNumSO_unused (Y := X_b) (Z := X_next) hbody_freeK hcap1 hXn_bnd
        have hcongH := v1_rsuvBussAux_strCongr φ true (Fin.cases X_y sMap) (Fin.cases H sMap)
          nB sB (nB + 2) (X_next + 3) Γh2 hp (by omega)
          (fun i => by cases i using Fin.cases with
            | zero => dsimp only [Fin.cases_zero]; exact Or.inr (by omega)
            | succ j => dsimp only [Fin.cases_succ]; exact Or.inl (hs j))
          (fun i => by cases i using Fin.cases with
            | zero => dsimp only [Fin.cases_zero]; exact Or.inr (by omega)
            | succ j => dsimp only [Fin.cases_succ]; exact Or.inl (Nat.lt_trans (hs j) (by omega)))
          fun i => by
            cases i using Fin.cases with
            | zero => exact hEqXyH
            | succ j =>
                exact (v1_s0_from_ctx (pre := []) (fun _ m0 => False.elim (List.not_mem_nil m0))
                  fun _ _ _ => by rw [sat_binEqForm, decide_eq_true_eq]; dsimp only [Fin.cases_succ])
        have hsubH := v1_rsuvBussAux_substHalf_iff φ true H X_next sMap nB (X_next + 1) (nB + 2) (X_next + 3) nB Γh2
          hp (by omega) hp
          (fun i => by cases i using Fin.cases with
            | zero => dsimp only [Fin.cases_zero]; exact Or.inl (Nat.lt_succ_self X_next)
            | succ j => dsimp only [Fin.cases_succ]; exact Or.inl (Nat.lt_trans (hs j) (by omega)))
          (fun i => by cases i using Fin.cases with
            | zero => dsimp only [Fin.cases_zero]; exact Or.inr (by omega)
            | succ j => dsimp only [Fin.cases_succ]; exact Or.inl (Nat.lt_trans (hs j) (by omega)))
          List.mem_cons_self
        have hαN := v1_rsuvBussAux_alpha φ true (Fin.cases X_next sMap) nB (X_next + 1) nB sB [] hp hp
          (fun i => by cases i using Fin.cases with
            | zero => dsimp only [Fin.cases_zero]; exact Or.inl (Nat.lt_succ_self X_next)
            | succ j => dsimp only [Fin.cases_succ]; exact Or.inl (Nat.lt_trans (hs j) (by omega)))
          (fun i => by cases i using Fin.cases with
            | zero => dsimp only [Fin.cases_zero]; exact Or.inr (by omega)
            | succ j => dsimp only [Fin.cases_succ]; exact Or.inl (hs j))
        have hSt := hStep X_next nB (X_next + 1) hp fun j => by
          cases j using Fin.cases with
          | zero => dsimp only [Fin.cases_zero]; exact Nat.lt_succ_self X_next
          | succ k => dsimp only [Fin.cases_succ]; exact Nat.lt_trans (hs k) (by omega)
        have hBodyB : V1SOProof Γh2
            (renameFreeStrSO X_b X_next (substNumSO kVar ((NumTerm.var yInd).add .one) body) :: Δ₀) := by
          refine .cut (renameFreeStrSO X_b X_y body)
            (.weaken (fun _ mg => (List.mem_cons.mp mg).elim
                (· ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
                  (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))))
                fun m0 => False.elim (List.not_mem_nil m0))
              (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
                fun m0 => False.elim (List.not_mem_nil m0))
              hiffY.1) ?_
          refine .cut (rsuvBussAux true (Fin.cases H sMap) (nB + 2) (X_next + 3) φ)
            (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self) fun m => List.Mem.tail _ m)
              (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
                fun m0 => False.elim (List.not_mem_nil m0))
              (by rw [hren_gen X_y (by omega)]; exact hcongH.1)) ?_
          refine .cut (rsuvBussAux true (Fin.cases X_next sMap) nB (X_next + 1)
              (φ.subst (substZeroInPlace (halfTerm (.var (0 : Fin (ctx + 1)))))))
            (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
                fun m => List.Mem.tail _ (List.Mem.tail _ m))
              (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
                fun m0 => False.elim (List.not_mem_nil m0)) hsubH.2) ?_
          refine .cut (rsuvBussAux true (Fin.cases X_next sMap) nB (X_next + 1) φ)
            (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
                fun m => List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
                  (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
                    (List.Mem.tail _ (List.Mem.tail _ m))))))))))))
              (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
                fun m' => List.Mem.tail _ (List.Mem.tail _ m'))
              hSt) ?_
          refine .cut (renameFreeStrSO X_b X_next body)
            (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
                fun m0 => False.elim (List.not_mem_nil m0))
              (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
                fun m0 => False.elim (List.not_mem_nil m0))
              (by rw [hren_gen X_next (by omega)]; exact hαN.1)) ?_
          exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
              fun m0 => False.elim (List.not_mem_nil m0))
            (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
              fun m0 => False.elim (List.not_mem_nil m0))
            hiff1.2
        have hPrB : V1SOProof Γh2
            (.s0 (renameStrS0 X_b X_next
              ((shiftedPrefixForm Zt X_b dVar iBit (.var kVar)).substNum kVar ((NumTerm.var yInd).add .one))) ::
              Δ₀) :=
          v1_s0_from_ctx
            (pre := [renameStrS0 (X_y + 1) X_next
              (shiftedPrefixForm Zt (X_y + 1) dVar iBit ((NumTerm.var yInd).add .one))])
            (fun _ m => (List.mem_cons.mp m).elim
                (· ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
              fun m0 => False.elim (List.not_mem_nil m0))
            fun ρ σ hall => by
              have h1 := hall _ List.mem_cons_self
              rw [sat_renameStrS0_shiftedPrefixForm (by omega) (by omega)
                (fun _ _ _ => by dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by omega)])
                (fun _ _ _ => by dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by omega)])
                rfl] at h1
              have hy1v : NumTerm.eval ρ (updateEnv σ X_b (σ X_next)) ((NumTerm.var yInd).add .one) = ρ yInd + 1 :=
                rfl
              rw [satSigmaB0_renameStrS0', satSigmaB0_substNum, hy1v, ← satSigmaB0_renameStrS0']
              rw [sat_renameStrS0_shiftedPrefixForm (Nat.ne_of_lt hXb_lt_Zt) (by omega)
                (fun _ _ _ => by dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by omega)])
                (fun _ _ _ => by dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by omega)])
                rfl]
              intro i hi
              have h1i := h1 i hi
              have hk1 : NumTerm.eval (updateEnv ρ kVar (ρ yInd + 1)) σ (.var kVar) = ρ yInd + 1 := by
                dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_same]
              have hy1s : NumTerm.eval ρ σ ((NumTerm.var yInd).add .one) = ρ yInd + 1 := rfl
              rw [hy1s] at h1i; rw [hk1, h1i]
        exact .exStrR X_next (by dsimp only [hasBoundStrSO, NumTerm.hasStrVar, Bool.false_or]; exact hXn_bnd1)
          (.ax (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)) List.mem_cons_self) (.andR hPrB hBodyB)
  refine .cut (substNumSO kVar (.len Zt) Ψ)
    (.weaken (fun _ m => m) (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
        fun m' => List.Mem.tail _ (List.Mem.tail _ m')) hind) ?_
  dsimp only [Ψ]; rw [substNumSO_exStr, substNumSO_and, substNumSO_s0]
  refine v1_exStrL_any (Zt + 5) fun X_end hXend _ => ?_
  have hXe_Zt : Zt + 5 < X_end := hXend
  refine v1_wSwapL ?_
  dsimp only [renameFreeStrSO, NumTerm.substNum]
  refine .andL ?_
  let Γe := .s0 (renameStrS0 X_b X_end ((shiftedPrefixForm Zt X_b dVar iBit (.var kVar)).substNum kVar (.len Zt))) ::
    renameFreeStrSO X_b X_end (substNumSO kVar (.len Zt) body) ::
    .s0 (.eq (.len X_end) (.len Zt)) :: pv1FuncEval t.toFunc sMap Zt nB sB :: Γ₀
  have hEqEnd : V1SOProof Γe [.s0 (binEqForm X_end Zt 0)] :=
    v1_s0_from_ctx
      (pre := [renameStrS0 X_b X_end ((shiftedPrefixForm Zt X_b dVar iBit (.var kVar)).substNum kVar (.len Zt)),
        .eq (.len X_end) (.len Zt)])
      (fun g hg => (List.mem_cons.mp hg).elim (· ▸ List.mem_cons_self)
        fun m1 => (List.mem_cons.mp m1).elim (· ▸ List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
          fun m0 => False.elim (List.not_mem_nil m0))
      fun ρ σ hall => by
        have hpr := hall _ List.mem_cons_self
        have hl := hall _ (List.Mem.tail _ List.mem_cons_self)
        dsimp only [satSigmaB0] at hl
        rw [decide_eq_true_eq] at hl
        dsimp only [NumTerm.eval, NumTerm.evalLen] at hl
        have hlenv : NumTerm.eval ρ (updateEnv σ X_b (σ X_end)) (.len Zt) = (σ Zt).length :=
          congrArg List.length (updateEnv_ne _ _ (by omega : Zt ≠ X_b))
        rw [satSigmaB0_renameStrS0', satSigmaB0_substNum, hlenv] at hpr
        have hbx := binWordToNat_of_shiftedPrefixForm (by omega : iBit ≠ dVar)
          (fun _ _ _ => by dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by omega)])
          (fun _ _ _ => by dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by omega)])
          (by rw [updateEnv_same, updateEnv_ne _ _ (by omega : Zt ≠ X_b)]; exact hl) hpr
        rw [updateEnv_same, updateEnv_ne _ _ (by omega : Zt ≠ X_b)] at hbx
        have hk_len : NumTerm.eval (updateEnv ρ kVar (σ Zt).length)
            (updateEnv σ X_b (σ X_end)) (.var kVar) = (σ Zt).length := by
          dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_same]
        rw [hk_len] at hbx
        simp only [Nat.le_refl, ↓reduceIte] at hbx
        rw [sat_binEqForm, decide_eq_true_eq, hbx]
  have hXe_bnd : hasBoundStrSO X_end body = false :=
    hasBoundStrSO_rsuvBussAux φ true (Fin.cases X_b sMap) nB sB X_end (Or.inr (by omega))
  have hcapEnd : noCaptureSubstSO kVar (.len Zt) body = true := noCaptureSubstSO_len_of_fresh kVar Zt hbody_bndZ
  have hiffEnd := v1_renameFreeStrSO_substNumSO_unused (Y := X_b) (Z := X_end) hbody_freeK hcapEnd hXe_bnd
  have hcongEnd := v1_rsuvBussAux_strCongr φ true (Fin.cases X_end sMap) (Fin.cases Zt sMap)
    nB sB nB sB Γe hp hp
    (fun i => by cases i using Fin.cases with
      | zero => dsimp only [Fin.cases_zero]; exact Or.inr (by omega)
      | succ j => dsimp only [Fin.cases_succ]; exact Or.inl (hs j))
    (fun i => by cases i using Fin.cases with
      | zero => dsimp only [Fin.cases_zero]; exact Or.inr (by omega)
      | succ j => dsimp only [Fin.cases_succ]; exact Or.inl (hs j))
    fun i => by
      cases i using Fin.cases with
      | zero => exact hEqEnd
      | succ j =>
          exact (v1_s0_from_ctx (pre := []) (fun _ m0 => False.elim (List.not_mem_nil m0))
            fun _ _ _ => by rw [sat_binEqForm, decide_eq_true_eq]; dsimp only [Fin.cases_succ])
  have hsubEnd := v1_rsuvBussAux_substOne_iff φ true t Zt sMap nB sB nB sB Γe
    hp hp (fun i => Or.inl (hs i))
    (fun i => by cases i using Fin.cases with
      | zero => dsimp only [Fin.cases_zero]; exact Or.inr (by omega)
      | succ j => dsimp only [Fin.cases_succ]; exact Or.inl (hs j))
    (fun i => Or.inl (hs i)) (Or.inr (by omega))
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
  refine .cut (renameFreeStrSO X_b X_end body)
    (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.Mem.tail _ List.mem_cons_self)
        fun m0 => False.elim (List.not_mem_nil m0))
      (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
        fun m0 => False.elim (List.not_mem_nil m0))
      hiffEnd.1) ?_
  refine .cut (rsuvBussAux true (Fin.cases Zt sMap) nB sB φ)
    (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self) fun m => List.Mem.tail _ m)
      (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
        fun m0 => False.elim (List.not_mem_nil m0))
      (by rw [hren_gen X_end (by omega)]; exact hcongEnd.1)) ?_
  exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
      fun m => List.Mem.tail _ (List.Mem.tail _ m))
    (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
      fun m0 => False.elim (List.not_mem_nil m0))
    hsubEnd.2

private theorem v1_rsuv_rename_ctx {ctx : Nat} (X : Nat) (sMap : Fin ctx → Nat)
    (nB sB nB' sB' : Nat) (pre₁ pre₂ : List SOForm) (Γ Δ : List (BussForm ctx))
    (hp : 0 < nB) (hp' : 0 < nB') (hs : ∀ i, sMap i < sB) (hX : ∀ j, Fin.cases X sMap j < sB')
    (h : V1SOProof
        (pre₁ ++ Γ.map (fun γ => rsuvBussAux true (fun i => Fin.cases X sMap i) nB' sB' (BussForm.rename Fin.succ γ)))
        (pre₂ ++
          Δ.map (fun δ => rsuvBussAux true (fun i => Fin.cases X sMap i) nB' sB' (BussForm.rename Fin.succ δ)))) :
    V1SOProof (pre₁ ++ Γ.map (rsuvBussAux true sMap nB sB))
      (pre₂ ++ Δ.map (rsuvBussAux true sMap nB sB)) := by
  have hIff : ∀ (φ : BussForm ctx),
      V1Iff [] (rsuvBussAux true (Fin.cases X sMap) nB' sB' (φ.rename Fin.succ))
        (rsuvBussAux true sMap nB sB φ) := fun φ =>
    v1_rsuvBussAux_rename_iff φ true X sMap nB' sB' nB sB [] hp' hp
      (fun j => Or.inl (hX j)) (fun i => Or.inl (hs i))
  have hL := v1_iff_mapL (rsuvBussAux true sMap nB sB)
    (fun γ => rsuvBussAux true (Fin.cases X sMap) nB' sB' (γ.rename Fin.succ)) Γ pre₁
    (pre₂ ++ Δ.map (rsuvBussAux true sMap nB sB)) (fun γ _ => (hIff γ).symm)
  have hR := v1_iff_mapR (fun δ => rsuvBussAux true (Fin.cases X sMap) nB' sB' (δ.rename Fin.succ))
    (rsuvBussAux true sMap nB sB) Δ
    (Γ.map (fun γ => rsuvBussAux true (Fin.cases X sMap) nB' sB' (γ.rename Fin.succ)) ++ pre₁) pre₂
    (fun δ _ => hIff δ)
  refine .weaken (fun _ mg => (List.mem_append.mp mg).elim
      (fun hm => List.mem_append_right _ hm) (fun hm => List.mem_append_left _ hm))
    (fun _ m => m)
    (hL (.weaken (fun _ m => m)
      (fun _ md => (List.mem_append.mp md).elim
        (fun hm => List.mem_append_right _ hm) (fun hm => List.mem_append_left _ hm))
      (hR (.weaken (fun _ mg => (List.mem_append.mp mg).elim
          (fun hm => List.mem_append_right _ hm) (fun hm => List.mem_append_left _ hm))
        (fun _ md => (List.mem_append.mp md).elim
          (fun hm => List.mem_append_right _ hm) (fun hm => List.mem_append_left _ hm)) h))))

/-- **Bounded Free-Cut-Free Backward RSUV Proof Compiler (`S¹₂ → V¹`):**
Compiles every `S12Proof Γ Δ` into `V1SOProof` at any positive unary base `nB > 0` and
string-variable assignment `sMap` bounded below `sB`. -/
theorem s12_to_v1_rsuv_bounded {ctx : Nat} {Γ Δ : List (BussForm ctx)} (h : S12Proof Γ Δ) :
    ∀ (sMap : Fin ctx → Nat) (nB sB : Nat),
      0 < nB → (∀ i, sMap i < sB) →
      V1SOProof (Γ.map (rsuvBussAux true sMap nB sB)) (Δ.map (rsuvBussAux true sMap nB sB)) := by
  induction h with
  | ax hΓ hΔ _ =>
      intro sMap nB sB _ _
      exact .ax (List.mem_map_of_mem hΓ) (List.mem_map_of_mem hΔ)
  | basicAx hB hΔ =>
      intro sMap nB sB hp hs
      exact .weaken (fun _ m => m)
        (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_map_of_mem hΔ)
          fun m0 => False.elim (List.not_mem_nil m0))
        (v1_rsuv_bussBasicAx sMap nB sB hp (fun i => Or.inl (hs i)) hB)
  | botL hΓ =>
      intro sMap nB sB _ _
      exact v1_s0_contra_from_ctx (pre := [.const false])
        (fun _ m => (List.mem_cons.mp m).elim (· ▸ List.mem_map_of_mem hΓ)
          fun m0 => False.elim (List.not_mem_nil m0))
        fun _ _ hall => Bool.noConfusion (hall _ List.mem_cons_self)
  | topR hΔ =>
      intro sMap nB sB _ _
      exact v1_s0_from_ctx (pre := []) (fun _ m0 => False.elim (List.not_mem_nil m0))
        (fun _ _ _ => rfl)
        |> .weaken (fun _ m => m)
          (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_map_of_mem hΔ)
            fun m0 => False.elim (List.not_mem_nil m0))
  | weaken hΓ hΔ _ _ ih =>
      intro sMap nB sB hp hs
      exact .weaken
        (fun _ mg => let ⟨a, ha, e⟩ := List.mem_map.mp mg; e ▸ List.mem_map_of_mem (hΓ a ha))
        (fun _ md => let ⟨a, ha, e⟩ := List.mem_map.mp md; e ▸ List.mem_map_of_mem (hΔ a ha))
        (ih sMap nB sB hp hs)
  | eqRefl t hΔ =>
      intro sMap nB sB hp hs
      exact .weaken (fun _ m => m)
        (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_map_of_mem hΔ)
          fun m0 => False.elim (List.not_mem_nil m0))
        (v1_rsuv_eqRefl t sMap nB sB hp hs)
  | eqSubst t₁ t₂ φ _ =>
      intro sMap nB sB hp hs
      exact v1_rsuv_eqSubst t₁ t₂ φ sMap nB sB hp hs
  | @negL _ Γ₀ Δ₀ φ₀ _ _ ih =>
      intro sMap nB sB hp hs
      change V1SOProof (rsuvBussAux false sMap nB sB φ₀ :: Γ₀.map (rsuvBussAux true sMap nB sB))
        (Δ₀.map (rsuvBussAux true sMap nB sB))
      exact .cut (rsuvBussAux true sMap nB sB φ₀)
        (.weaken (fun _ m => List.Mem.tail _ m) (fun _ md => md) (ih sMap nB sB hp hs))
        (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
            fun m => (List.mem_cons.mp m).elim (· ▸ List.Mem.tail _ List.mem_cons_self)
              fun m' => List.Mem.tail _ (List.Mem.tail _ m'))
          (fun _ m0 => False.elim (List.not_mem_nil m0))
          (v1_rsuvBussAux_contra φ₀ sMap nB sB (Γ₀.map (rsuvBussAux true sMap nB sB)) hp
            fun i => Or.inl (hs i)))
  | @negR _ Γ₀ Δ₀ φ₀ _ _ ih =>
      intro sMap nB sB hp hs
      change V1SOProof (Γ₀.map (rsuvBussAux true sMap nB sB))
        (rsuvBussAux false sMap nB sB φ₀ :: Δ₀.map (rsuvBussAux true sMap nB sB))
      exact .cut (rsuvBussAux true sMap nB sB φ₀)
        (.weaken (fun _ m => m)
          (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
            fun m => (List.mem_cons.mp m).elim (· ▸ List.Mem.tail _ List.mem_cons_self)
              fun m0 => False.elim (List.not_mem_nil m0))
          (v1_rsuvBussAux_lem φ₀ sMap nB sB (Γ₀.map (rsuvBussAux true sMap nB sB)) hp
            fun i => Or.inl (hs i)))
        (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self) fun m => List.Mem.tail _ m)
          (fun _ md => List.Mem.tail _ md) (ih sMap nB sB hp hs))
  | conjL _ ih =>
      intro sMap nB sB hp hs
      exact .andL (ih sMap nB sB hp hs)
  | conjR _ _ _ ih1 ih2 =>
      intro sMap nB sB hp hs
      exact .andR (ih1 sMap nB sB hp hs) (ih2 sMap nB sB hp hs)
  | disjL _ _ _ _ ih1 ih2 =>
      intro sMap nB sB hp hs
      exact .orL (ih1 sMap nB sB hp hs) (ih2 sMap nB sB hp hs)
  | disjR _ ih =>
      intro sMap nB sB hp hs
      exact .orR (ih sMap nB sB hp hs)
  | @implL _ Γ₀ Δ₀ φ₀ ψ₀ _ _ _ ih1 ih2 =>
      intro sMap nB sB hp hs
      change V1SOProof (.or (rsuvBussAux false sMap nB sB φ₀) (rsuvBussAux true sMap nB sB ψ₀) ::
          Γ₀.map (rsuvBussAux true sMap nB sB))
        (Δ₀.map (rsuvBussAux true sMap nB sB))
      refine .orL ?_ (ih2 sMap nB sB hp hs)
      exact .cut (rsuvBussAux true sMap nB sB φ₀)
        (.weaken (fun _ m => List.Mem.tail _ m) (fun _ md => md) (ih1 sMap nB sB hp hs))
        (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
            fun m => (List.mem_cons.mp m).elim (· ▸ List.Mem.tail _ List.mem_cons_self)
              fun m' => List.Mem.tail _ (List.Mem.tail _ m'))
          (fun _ m0 => False.elim (List.not_mem_nil m0))
          (v1_rsuvBussAux_contra φ₀ sMap nB sB (Γ₀.map (rsuvBussAux true sMap nB sB)) hp
            fun i => Or.inl (hs i)))
  | @implR _ Γ₀ Δ₀ φ₀ ψ₀ _ _ ih =>
      intro sMap nB sB hp hs
      exact v1_rsuv_impl_intro φ₀ ψ₀ sMap nB sB hp (fun i => Or.inl (hs i)) (ih sMap nB sB hp hs)
  | cut A _ _ _ ih1 ih2 =>
      intro sMap nB sB hp hs
      exact .cut (rsuvBussAux true sMap nB sB A) (ih1 sMap nB sB hp hs) (ih2 sMap nB sB hp hs)
  | @exBL _ Γ₀ Δ₀ t φ _ ih =>
      intro sMap nB sB hp hs
      refine v1_rsuv_exBL t φ sMap nB sB hp hs fun X sB' hX => ?_
      have h1 := ih (Fin.cases X sMap) nB sB' hp hX
      simp only [List.map_cons, List.map_map, Function.comp_def] at h1
      simpa only [List.cons_append, List.nil_append] using v1_rsuv_rename_ctx X sMap nB sB nB sB'
        [rsuvBussAux true (Fin.cases X sMap) nB sB' (.le (.var 0) (t.rename Fin.succ)),
          rsuvBussAux true (Fin.cases X sMap) nB sB' φ] [] Γ₀ Δ₀ hp hp hs hX
        (by simpa only [List.cons_append, List.nil_append] using h1)
  | exBR u _ _ _ ih1 ih2 =>
      intro sMap nB sB hp hs
      exact v1_rsuv_exBR _ u _ sMap nB sB hp hs (ih1 sMap nB sB hp hs) (ih2 sMap nB sB hp hs)
  | @exSharpL _ Γ₀ Δ₀ t φ _ ih =>
      intro sMap nB sB hp hs
      refine v1_rsuv_exSharpL t φ sMap nB sB hp hs fun X nB' sB' hp' hX => ?_
      have h1 := ih (Fin.cases X sMap) nB' sB' hp' hX
      simp only [List.map_cons, List.map_map, Function.comp_def] at h1
      simpa only [List.cons_append, List.nil_append] using v1_rsuv_rename_ctx X sMap nB sB nB' sB'
        [rsuvBussAux true (Fin.cases X sMap) nB' sB' (.le (.var 0) (bitLenTerm (t.rename Fin.succ))),
          rsuvBussAux true (Fin.cases X sMap) nB' sB' φ] [] Γ₀ Δ₀ hp hp' hs hX
        (by simpa only [List.cons_append, List.nil_append] using h1)
  | exSharpR u _ _ _ ih1 ih2 =>
      intro sMap nB sB hp hs
      exact v1_rsuv_exSharpR _ u _ sMap nB sB hp hs (ih1 sMap nB sB hp hs) (ih2 sMap nB sB hp hs)
  | allSharpL u _ _ _ ih1 ih2 =>
      intro sMap nB sB hp hs
      exact v1_rsuv_allSharpL _ u _ sMap nB sB hp hs (ih1 sMap nB sB hp hs) (ih2 sMap nB sB hp hs)
  | @allSharpR _ Γ₀ Δ₀ t φ _ _ _ ih =>
      intro sMap nB sB hp hs
      refine v1_rsuv_allSharpR t φ sMap nB sB hp hs fun X nB' sB' hp' hX => ?_
      have h1 := ih (Fin.cases X sMap) nB' sB' hp' hX
      simp only [List.map_cons, List.map_map, Function.comp_def] at h1
      simpa only [List.cons_append, List.nil_append] using v1_rsuv_rename_ctx X sMap nB sB nB' sB'
        [rsuvBussAux true (Fin.cases X sMap) nB' sB' (.le (.var 0) (bitLenTerm (t.rename Fin.succ)))]
        [rsuvBussAux true (Fin.cases X sMap) nB' sB' φ] Γ₀ Δ₀ hp hp' hs hX
        (by simpa only [List.cons_append, List.nil_append] using h1)
  | @pind _ Γ₀ Δ₀ φ t hφ _ _ _ ih1 ih2 =>
      intro sMap nB sB hp hs
      refine v1_rsuv_pind φ t sMap nB sB hp hs hφ (ih1 sMap nB sB hp hs) fun X nB' sB' hp' hX => ?_
      have h2 := ih2 (Fin.cases X sMap) nB' sB' hp' hX
      simp only [List.map_cons, List.map_map, Function.comp_def] at h2
      simpa only [List.cons_append, List.nil_append] using v1_rsuv_rename_ctx X sMap nB sB nB' sB'
        [rsuvBussAux true (Fin.cases X sMap) nB' sB' (φ.subst (substZeroInPlace (halfTerm (.var 0))))]
        [rsuvBussAux true (Fin.cases X sMap) nB' sB' φ] Γ₀ Δ₀ hp hp' hs hX
        (by simpa only [List.cons_append, List.nil_append] using h2)

/-- **Free-Cut-Free Backward RSUV Proof Compiler (`S¹₂ → V¹`):**
Compiles every `S12Proof Γ Δ` into `V1SOProof (Γ.map rsuvToTwoSorted) (Δ.map rsuvToTwoSorted)`. -/
theorem s12_to_v1_rsuv {ctx : Nat} {Γ Δ : List (BussForm ctx)} (h : S12Proof Γ Δ) :
    V1SOProof (Γ.map rsuvToTwoSorted) (Δ.map rsuvToTwoSorted) :=
  s12_to_v1_rsuv_bounded h Fin.val 1 ctx Nat.one_pos fun i => i.isLt

/-- **Full Backward RSUV Proof Compiler (`FullS12Proof → V¹`):**
Compiles every unrestricted `FullS12Proof Γ Δ` of `Σ₁ᵇ` sequents into
`V1SOProof (Γ.map rsuvToTwoSorted) (Δ.map rsuvToTwoSorted)` via `fullS12_free_cut_elimination`. -/
theorem fullS12_to_v1_rsuv {ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (hΓ : AllSigma1b Γ) (hΔ : AllSigma1b Δ) (h : FullS12Proof Γ Δ) :
    V1SOProof (Γ.map rsuvToTwoSorted) (Δ.map rsuvToTwoSorted) :=
  s12_to_v1_rsuv (fullS12_free_cut_elimination hΓ hΔ h)

end PNP.RSUVIsomorphism
