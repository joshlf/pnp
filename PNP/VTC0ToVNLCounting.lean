/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VNLLayeredDagCore

/-!
# Cook–Nguyen Counting Inside `VNL` (`VTC⁰ ⊆ VNL`)

This module formalizes the direct syntactic inclusion `VTC⁰ ⊆ VNL` from Cook and Nguyen
(2010, Chapter IX, §3, *Logical Foundations of Proof Complexity*, Cambridge University Press)
over the general layered-DAG recursion framework of `PNP.VNLLayeredDagCore`:

1. **Layered Counting DAG & Unary Prefix Counts (`unaryCountForm`, `vnl_proves_unary_count`):**
   Instantiates layered-DAG recursion on `(i, c)` (`0 ≤ i ≤ n`, `0 ≤ c ≤ n`) to derive the exact
   unary prefix-count table `C(i, c) ↔ c = #{j < i | X[j]}` in `VNL`, with existence and
   uniqueness `∀ i ≤ n, ∃! c ≤ i, C(i, c)` proved in `V⁰` (`v0_unaryCount_unique`).
2. **Simultaneous Binary-Halving DAG (`halvingForm`, `vnl_proves_halving`):**
   Instantiates layered-DAG recursion on `root = 0` plus `(k, c, m)` (`0 ≤ k ≤ w`,
   `0 ≤ c, m ≤ n`) with `root → (0, c, c)` and `(k, c, m) → (k + 1, c, ⌊m / 2⌋)` via the pure
   `Σ^B_0` halving relation `m = 2m' ∨ m = 2m' + 1`, proving existence, uniqueness, and the
   carry-propagation successor invariant in `V⁰` by `Σ^B_0`-induction on `k`.
3. **Syntactic Derivation of `NUMONES` & Inclusion `VTC⁰ ⊆ VNL` (`vnl_derives_numOnes`,
   `vtc0_sub_vnl`):**
   Extracts `Y[i * w + k] ↔ ∃ c ≤ n, C(i, c) ∧ ∃ m ≤ n, H(k, c, m) ∧ Odd(m)` via `cnCompCut`,
   proves `numOnesForm X Y nTerm wTerm` in `V⁰`, and lifts structurally over `VTC0Proof` to
   obtain `vtc0_sub_vnl : VTC0Proof L Γ Δ → VNLProof L Γ Δ`.

All definitions and proof constructors are computable.
-/

namespace PNP.VLVNLSecondOrder

open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith

/-! ## Section 3: Layered Counting DAG & Unary Prefix Counts (`VNL`) -/

/-- Quantifier-free transition predicate of the Cook–Nguyen unary counting DAG: from `(i, p)` to
`(i + 1, c)`, advance `c = p` when `¬X[i]` and `c = p + 1` when `X[i]`. -/
def countStepForm (X : Nat) (iTerm pTerm cTerm : NumTerm) : SigmaB0Form :=
  .or (.and (.neg (.mem iTerm X)) (.eq cTerm pTerm)) (.and (.mem iTerm X) (.eq cTerm (.add pTerm .one)))

/-- Layered-DAG specification for unary prefix counting on `X[0..n)` (`n + 1` layers of width
`n + 1`). -/
def countDagSpec (X : Nat) (nTerm : NumTerm) : LayeredDagSpec where
  layersTerm := nTerm
  widthTerm := .add nTerm .one
  baseVar := nTerm.maxVar
  layers_le := Nat.le_refl _
  width_le := by dsimp only [NumTerm.maxVar]; omega
  step := countStepForm X
  step_shape _ _ _ _ _ _ _ _ _ _ hl hp hq :=
    ⟨⟨⟨rfl, hl⟩, fun ρ L hC => by simp only [hq ρ L hC, hp ρ L hC]⟩,
     ⟨⟨rfl, hl⟩, fun ρ L hC => by simp only [evalSub_add_eq, evalSub_one_eq, hq ρ L hC, hp ρ L hC]⟩⟩
  maxStrVar := max X (numTermMaxStrVar nTerm)
  layers_str_le := Nat.le_max_right _ _
  width_str_le := by dsimp only [numTermMaxStrVar]; omega
  step_str_le l p q hl hp hq := by
    dsimp only [countStepForm, sigmaB0MaxStrVar, numTermMaxStrVar]; omega

/-- Flat cell index `i * (n + 1) + c` of the `(n + 1) × (n + 1)` unary prefix-count table. -/
def unaryCountIdx (nTerm iTerm cTerm : NumTerm) : NumTerm :=
  .add (.mul iTerm (.add nTerm .one)) cTerm

/-- Pure `Σ^B_0` specification `unaryCountForm X C nTerm`: `C` is the `(n + 1) × (n + 1)` unary
prefix-count table for `X[0..n)`. -/
def unaryCountForm (X C : Nat) (nTerm : NumTerm) : SigmaB0Form :=
  layeredDagForm (countDagSpec X nTerm) C

/-- Renaming `C` to `C'` inside `unaryCountForm X C nTerm` yields `unaryCountForm X C' nTerm`
whenever `C ≠ X` and `C` does not occur in `nTerm`. -/
theorem sigmaB0RenameStr_unaryCountForm (X C C' : Nat) (nTerm : NumTerm) (hCX : C ≠ X) (hCn : nTerm.hasStrVar C =
  false) :
    sigmaB0RenameStr C C' (unaryCountForm X C nTerm) = unaryCountForm X C' nTerm := by
  have hn := numTermRenameStr_unused C C' nTerm hCn
  dsimp only [unaryCountForm, layeredDagForm, countDagSpec, countStepForm, LayeredDagSpec.nodeIdx, SigmaB0Form.iff,
    SigmaB0Form.imp, sigmaB0RenameStr, numTermRenameStr]
  simp [hn, Ne.symm hCX]

/-- `VNL` unconditionally proves the existence of the `(n + 1) × (n + 1)` unary prefix-count table
`C` satisfying `unaryCountForm X C nTerm`. -/
def vnl_proves_unary_count (X C : Nat) (nTerm : NumTerm) (hC_X : C ≠ X) (hC_n : nTerm.hasStrVar C = false) :
  VNLProof [] [] [.bExStr C (.mul (.add nTerm .one) (.add nTerm .one))
      (unaryCountForm X C nTerm)] :=
  vnl_layered_dag_any (countDagSpec X nTerm) C fun C' _ => sigmaB0RenameStr_unaryCountForm X C C' nTerm hC_X hC_n

/-- Base-row instantiation for `unaryCountForm X C nTerm`: `C[c] ↔ c = 0` for `c < n + 1`. -/
def v0_unaryCount_base (X C : Nat) (nTerm cTerm : NumTerm) : V0ExtProof [unaryCountForm X C nTerm, .lt cTerm (.add
  nTerm .one)]
      [(SigmaB0Form.mem cTerm C).iff (.eq cTerm .zero)] :=
  v0_layeredDag_base (countDagSpec X nTerm) C cTerm

/-- `V⁰` derives `C(0, 0)` from `unaryCountForm X C nTerm`. -/
def v0_unaryCount_zero (X C : Nat) (nTerm : NumTerm) :
    V0ExtProof [unaryCountForm X C nTerm] [.mem (unaryCountIdx nTerm .zero .zero) C] := by
  refine v0Cut1 (.lt .zero (.add nTerm .one))
    (v0ATrue (.lt .zero (.add nTerm .one)) rfl fun _ _ => by simp [satArithAtomP]) ?_
  refine v0Cut1 (.mem .zero C) (ldIffMPR (.mem .zero C) (.eq .zero .zero)
    (v0W (v0_unaryCount_base X C nTerm .zero) (by v0m) (by v0m)) (v0ATrue (.eq .zero .zero) rfl fun _ _ => rfl)) ?_
  exact v0MemTransfer C .zero (unaryCountIdx nTerm .zero .zero)
    (v0ATrue (.eq .zero (unaryCountIdx nTerm .zero .zero)) rfl fun _ _ => by
      simp [satArithAtomP, unaryCountIdx])
    (v0W (.ax (.mem .zero C)) (by v0m) (by v0m))

/-- Forward step of `unaryCountForm` when `¬X[i]`: `C(i, c) ⇒ C(i + 1, c)`. -/
def v0_unaryCount_fwd_zero (X C : Nat) (nTerm iTerm cTerm : NumTerm) : V0ExtProof [unaryCountForm X C nTerm, .lt
  iTerm nTerm, .lt cTerm (.add nTerm .one), .neg (.mem iTerm X), .mem (unaryCountIdx nTerm iTerm cTerm) C]
      [.mem (unaryCountIdx nTerm (.add iTerm .one) cTerm) C] := by
  let pV := max nTerm.maxVar (max iTerm.maxVar cTerm.maxVar) + 1
  let lhs := SigmaB0Form.mem (unaryCountIdx nTerm (.add iTerm .one) cTerm) C
  let rhs := SigmaB0Form.bEx pV (.add nTerm .one) (.and (.mem (unaryCountIdx nTerm iTerm (.var pV)) C)
    (countStepForm X iTerm (.var pV) cTerm))
  refine ldIffMPR lhs rhs (v0W (v0_layeredDag_step (countDagSpec X nTerm) C iTerm cTerm pV
    (by dsimp +zetaDelta only [countDagSpec]; omega) ) (by dsimp only [unaryCountForm, countDagSpec]; v0m)
    (by dsimp only [lhs, rhs, unaryCountIdx, countDagSpec, LayeredDagSpec.nodeIdx]; v0m) ) ?_
  refine v0BExWit pV (.add nTerm .one) cTerm (.and (.mem (unaryCountIdx nTerm iTerm (.var pV)) C) (countStepForm X
    iTerm (.var pV) cTerm)) (.and (.mem (unaryCountIdx nTerm iTerm cTerm) C) (countStepForm X iTerm cTerm cTerm))
    ⟨⟨rfl, fun ρ L _ => by
      have hn := evalSub_upd1_fresh pV (t := nTerm) (by dsimp +zetaDelta only []; omega) cTerm ρ L
      have hi := evalSub_upd1_fresh pV (t := iTerm) (by dsimp +zetaDelta only []; omega) cTerm ρ L
      dsimp only [unaryCountIdx, evalSub, NumTerm.evalLen] at hn hi ⊢
      rw [hn, hi, updateEnv_same]⟩,
     ⟨⟨⟨rfl, fun ρ L _ => evalSub_upd1_fresh pV (t := iTerm) (by dsimp +zetaDelta only []; omega) cTerm ρ L⟩,
       fun ρ L _ => by
         have hc := evalSub_upd1_fresh pV (t := cTerm) (by dsimp +zetaDelta only []; omega) cTerm ρ L
         dsimp only [evalSub, NumTerm.evalLen] at hc ⊢; rw [hc, updateEnv_same]⟩,
      ⟨⟨rfl, fun ρ L _ => evalSub_upd1_fresh pV (t := iTerm) (by dsimp +zetaDelta only []; omega) cTerm ρ L⟩,
       fun ρ L _ => by
         have hc := evalSub_upd1_fresh pV (t := cTerm) (by dsimp +zetaDelta only []; omega) cTerm ρ L
         dsimp only [evalSub, NumTerm.evalLen] at hc ⊢; rw [hc, updateEnv_same]⟩⟩⟩
    (v0W (.ax (.lt cTerm (.add nTerm .one))) (by v0m) (by v0m))
    (.andR _ _ (v0W (.ax (.mem (unaryCountIdx nTerm iTerm cTerm) C)) (by v0m) (by v0m)) (.orR₁ _ _ (.andR _ _
      (v0W (.ax (.neg (.mem iTerm X))) (by v0m) (by v0m)) (v0ATrue (.eq cTerm cTerm) rfl fun _ _ => rfl))))

/-- Forward step of `unaryCountForm` when `X[i]` and `c < n`: `C(i, c) ⇒ C(i + 1, c + 1)`. -/
def v0_unaryCount_fwd_one (X C : Nat) (nTerm iTerm cTerm : NumTerm) : V0ExtProof [unaryCountForm X C nTerm, .lt
  iTerm nTerm, .lt cTerm nTerm, .mem iTerm X, .mem (unaryCountIdx nTerm iTerm cTerm) C]
      [.mem (unaryCountIdx nTerm (.add iTerm .one) (.add cTerm .one)) C] := by
  let c1 := NumTerm.add cTerm .one; let pV := max nTerm.maxVar (max iTerm.maxVar c1.maxVar) + 1
  let lhs := SigmaB0Form.mem (unaryCountIdx nTerm (.add iTerm .one) c1) C
  let rhs := SigmaB0Form.bEx pV (.add nTerm .one) (.and (.mem (unaryCountIdx nTerm iTerm (.var pV)) C)
    (countStepForm X iTerm (.var pV) c1))
  refine v0Cut1 (.lt cTerm (.add nTerm .one))
    (v0A1 (.lt cTerm nTerm) (.lt cTerm (.add nTerm .one)) rfl rfl fun _ _ h => by
      dsimp only [satArithAtomP, NumTerm.evalLen] at h ⊢; omega) ?_
  refine v0Cut1 (.lt c1 (.add nTerm .one))
    (v0A1 (.lt cTerm nTerm) (.lt c1 (.add nTerm .one)) rfl rfl fun _ _ h => by
      dsimp only [satArithAtomP, c1, NumTerm.evalLen] at h ⊢; omega) ?_
  refine ldIffMPR lhs rhs (v0W (v0_layeredDag_step (countDagSpec X nTerm) C iTerm c1 pV
    (by dsimp +zetaDelta only [countDagSpec]; omega) ) (by dsimp only [unaryCountForm, countDagSpec]; v0m)
    (by dsimp only [lhs, rhs, unaryCountIdx, countDagSpec, LayeredDagSpec.nodeIdx]; v0m) ) ?_
  refine v0BExWit pV (.add nTerm .one) cTerm (.and (.mem (unaryCountIdx nTerm iTerm (.var pV)) C) (countStepForm X
    iTerm (.var pV) c1)) (.and (.mem (unaryCountIdx nTerm iTerm cTerm) C) (countStepForm X iTerm cTerm c1))
    ⟨⟨rfl, fun ρ L _ => by
      have hn := evalSub_upd1_fresh pV (t := nTerm) (by dsimp +zetaDelta only []; omega) cTerm ρ L
      have hi := evalSub_upd1_fresh pV (t := iTerm) (by dsimp +zetaDelta only []; omega) cTerm ρ L
      dsimp only [unaryCountIdx, evalSub, NumTerm.evalLen] at hn hi ⊢
      rw [hn, hi, updateEnv_same]⟩,
     ⟨⟨⟨rfl, fun ρ L _ => evalSub_upd1_fresh pV (t := iTerm) (by dsimp +zetaDelta only []; omega) cTerm ρ L⟩,
       fun ρ L _ => by
         have hc := evalSub_upd1_fresh pV (t := c1) (by dsimp +zetaDelta only []; omega) cTerm ρ L
         dsimp only [evalSub, NumTerm.evalLen] at hc ⊢; rw [hc, updateEnv_same]⟩,
      ⟨⟨rfl, fun ρ L _ => evalSub_upd1_fresh pV (t := iTerm) (by dsimp +zetaDelta only []; omega) cTerm ρ L⟩,
       fun ρ L _ => by
         have hc := evalSub_upd1_fresh pV (t := c1) (by dsimp +zetaDelta only []; omega) cTerm ρ L
         dsimp only [evalSub, NumTerm.evalLen] at hc ⊢; rw [hc, updateEnv_same]⟩⟩⟩
    (v0W (.ax (.lt cTerm (.add nTerm .one))) (by v0m) (by v0m))
    (.andR _ _ (v0W (.ax (.mem (unaryCountIdx nTerm iTerm cTerm) C)) (by v0m) (by v0m)) (.orR₂ _ _ (.andR _ _
      (v0W (.ax (.mem iTerm X)) (by v0m) (by v0m)) (v0ATrue (.eq c1 c1) rfl fun _ _ => rfl))))

private def v0_unaryCount_elim {Γ Δ : List SigmaB0Form} (X C : Nat) (nTerm iTerm cTerm : NumTerm) (bound : Nat) (hU
  : unaryCountForm X C nTerm ∈ Γ) (hi : .lt iTerm nTerm ∈ Γ) (hc : .lt cTerm (.add nTerm .one) ∈ Γ) (hm : .mem
  (unaryCountIdx nTerm (.add iTerm .one) cTerm) C ∈ Γ) (hbody : ∀ p : Nat, bound < p → V0ExtProof (.lt (.var p)
  (.add nTerm .one) :: .mem (unaryCountIdx nTerm iTerm (.var p)) C :: countStepForm X iTerm (.var p) cTerm :: Γ) Δ)
  :
    V0ExtProof Γ Δ := by
  let pV := max bound (max nTerm.maxVar (max iTerm.maxVar cTerm.maxVar)) + 1
  let lhs := SigmaB0Form.mem (unaryCountIdx nTerm (.add iTerm .one) cTerm) C
  let rhs := SigmaB0Form.bEx pV (.add nTerm .one) (.and (.mem (unaryCountIdx nTerm iTerm (.var pV)) C)
    (countStepForm X iTerm (.var pV) cTerm))
  refine v0Cut1 rhs (ldIffMP lhs rhs (v0W (v0_layeredDag_step (countDagSpec X nTerm) C iTerm cTerm pV
    (by dsimp +zetaDelta only [countDagSpec]; omega) )
        (fun ψ hψ => by
          rcases List.mem_cons.mp hψ with rfl | h1
          · exact hU
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact hi
            · rcases List.mem_singleton.mp h2 with rfl; exact hc)
        (by dsimp only [lhs, rhs, unaryCountIdx, countDagSpec, LayeredDagSpec.nodeIdx]; v0m))
      (v0W (.ax lhs) (fun ψ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact hm) (by v0m) )) ?_
  refine ldBExElimBnd pV (.add nTerm .one) (.and (.mem (unaryCountIdx nTerm iTerm (.var pV)) C) (countStepForm X
    iTerm (.var pV) cTerm)) pV (fun p => .and (.mem (unaryCountIdx nTerm iTerm (.var p)) C) (countStepForm X iTerm
    (.var p) cTerm))
    (fun p _ =>
      ⟨⟨rfl, fun ρ L _ => by
        have hn := evalSub_upd1_fresh pV (t := nTerm) (by dsimp +zetaDelta only []; omega) (.var p) ρ L
        have hi' := evalSub_upd1_fresh pV (t := iTerm) (by dsimp +zetaDelta only []; omega) (.var p) ρ L
        dsimp only [unaryCountIdx, evalSub, NumTerm.evalLen] at hn hi' ⊢
        rw [hn, hi', updateEnv_same]; rfl⟩,
       ⟨⟨⟨rfl, fun ρ L _ => evalSub_upd1_fresh pV (t := iTerm) (by dsimp +zetaDelta only []; omega) (.var p) ρ L⟩,
         fun ρ L _ => by
           have hc' := evalSub_upd1_fresh pV (t := cTerm) (by dsimp +zetaDelta only []; omega) (.var p) ρ L
           dsimp only [evalSub, NumTerm.evalLen] at hc' ⊢; rw [hc', updateEnv_same]; rfl⟩,
        ⟨⟨rfl, fun ρ L _ => evalSub_upd1_fresh pV (t := iTerm) (by dsimp +zetaDelta only []; omega) (.var p) ρ L⟩,
         fun ρ L _ => by
           have hc' := evalSub_upd1_fresh pV (t := cTerm) (by dsimp +zetaDelta only []; omega) (.var p) ρ L
           dsimp only [evalSub, NumTerm.evalLen] at hc' ⊢; rw [hc', updateEnv_same]; rfl⟩⟩⟩)
    fun p hp => v0SwapL _ _ (v0AndL _ _ (ldWL (hbody p (by dsimp +zetaDelta only [] at hp; omega))
      (fun ψ hψ => by
        rcases List.mem_cons.mp hψ with rfl | h1
        · exact v0InTail (v0InTail v0InHead)
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact v0InHead
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact v0InTail v0InHead
            · exact v0InTail (v0InTail (v0InTail h3)))))

private def v0_countStep_det (X : Nat) (iTerm p1 p2 a b : NumTerm) : V0ExtProof [countStepForm X iTerm p1 a,
  countStepForm X iTerm p2 b, .eq p1 p2]
      [.eq a b] := by
  dsimp only [countStepForm]; refine .orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ ?_)
  · refine ldWL (Γ := [.or (.and (.neg (.mem iTerm X)) (.eq b p2)) (.and (.mem iTerm X) (.eq b (.add p2 .one))),
      .neg (.mem iTerm X), .eq a p1, .eq p1 p2]) (.orL _ _ ?_ ?_) (by v0m)
    · exact v0AndL _ _ (v0A3 (.eq a p1) (.eq b p2) (.eq p1 p2) (.eq a b) rfl rfl rfl rfl
        fun _ _ h1 h2 h3 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢; omega)
    · exact v0AndL _ _ (v0W (buildV0ExtTT (v0EnvOf [.mem iTerm X]) 1 [.atom 0, .neg (.atom 0)] [] rfl) (by v0m)
        (by v0m) )
  · refine ldWL (Γ := [.or (.and (.neg (.mem iTerm X)) (.eq b p2)) (.and (.mem iTerm X) (.eq b (.add p2 .one))),
      .mem iTerm X, .eq a (.add p1 .one), .eq p1 p2]) (.orL _ _ ?_ ?_) (by v0m)
    · exact v0AndL _ _ (v0W (buildV0ExtTT (v0EnvOf [.mem iTerm X]) 1 [.atom 0, .neg (.atom 0)] [] rfl) (by v0m)
        (by v0m) )
    · exact v0AndL _ _ (v0A3 (.eq a (.add p1 .one)) (.eq b (.add p2 .one)) (.eq p1 p2) (.eq a b)
        rfl rfl rfl rfl fun _ _ h1 h2 h3 => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢; omega)

private def unaryCountExForm (C : Nat) (nTerm iTerm : NumTerm) : SigmaB0Form :=
  let cv := max nTerm.maxVar iTerm.maxVar + 1
  .bEx cv (.add iTerm .one) (.mem (unaryCountIdx nTerm iTerm (.var cv)) C)

private def unaryCountUniqAtForm (C : Nat) (nTerm iTerm : NumTerm) : SigmaB0Form :=
  let c1 := max nTerm.maxVar iTerm.maxVar + 1; let c2 := c1 + 1; let n1 := NumTerm.add nTerm .one
  .bAll c1 n1 (.bAll c2 n1 (.imp (.mem (unaryCountIdx nTerm iTerm (.var c1)) C) (.imp (.mem (unaryCountIdx nTerm
    iTerm (.var c2)) C) (.eq (.var c1) (.var c2)))))

private def unaryCountInvPred (C : Nat) (nTerm : NumTerm) : TermPredForm where
  boundVar := nTerm.maxVar + 2
  pred iTerm := .imp (.le iTerm nTerm) (.and (unaryCountExForm C nTerm iTerm) (unaryCountUniqAtForm C nTerm iTerm))
  pred_maxVar iTerm := by
    dsimp only [unaryCountExForm, unaryCountUniqAtForm, unaryCountIdx, SigmaB0Form.imp, SigmaB0Form.maxVar,
      NumTerm.maxVar]; omega
  pred_shape D s₁ s₂ t₁ t₂ hf ht := by
    have hn : ∀ ρ L, satArithList D ρ L → evalSub s₁ ρ L nTerm = evalSub s₂ ρ L nTerm :=
      fun ρ L hD => evalSub_maxVar_ld s₁ s₂ ρ L nTerm fun y hy => hf y (by omega) ρ L hD
    refine sameShape_imp (fun ρ L hD => by simp only [ht ρ L hD, hn ρ L hD]) ⟨?_, ?_⟩
    · set cv1 := max nTerm.maxVar t₁.maxVar + 1; set cv2 := max nTerm.maxVar t₂.maxVar + 1
      refine ⟨fun ρ L hD => by simp only [evalSub_add_eq, evalSub_one_eq, ht ρ L hD], fun sc => ?_⟩
      refine ⟨rfl, fun ρ L hD => ?_⟩
      have hn1 := evalSub_maxVar_ld (updateEnv s₁ cv1 sc) s₁ ρ L nTerm fun y hy => by
        rw [updateEnv_ne _ _ (by dsimp only [cv1]; omega)]
      have hn2 := evalSub_maxVar_ld (updateEnv s₂ cv2 sc) s₂ ρ L nTerm fun y hy => by
        rw [updateEnv_ne _ _ (by dsimp only [cv2]; omega)]
      have ht1 := evalSub_maxVar_ld (updateEnv s₁ cv1 sc) s₁ ρ L t₁ fun y hy => by
        rw [updateEnv_ne _ _ (by dsimp only [cv1]; omega)]
      have ht2 := evalSub_maxVar_ld (updateEnv s₂ cv2 sc) s₂ ρ L t₂ fun y hy => by
        rw [updateEnv_ne _ _ (by dsimp only [cv2]; omega)]
      have hn0 := hn ρ L hD; have ht0 := ht ρ L hD
      dsimp only [unaryCountIdx, evalSub, NumTerm.evalLen] at hn1 hn2 ht1 ht2 hn0 ht0 ⊢
      rw [hn1, hn2, ht1, ht2, hn0, ht0, updateEnv_same, updateEnv_same]
    · dsimp only [unaryCountUniqAtForm]; set c1a := max nTerm.maxVar t₁.maxVar + 1
      set c1b := max nTerm.maxVar t₂.maxVar + 1
      refine ⟨fun ρ L hD => by simp only [evalSub_add_eq, evalSub_one_eq, hn ρ L hD], fun u1 => ?_⟩
      refine ⟨fun ρ L hD => by
        have hn1 := evalSub_maxVar_ld (updateEnv s₁ c1a u1) s₁ ρ L nTerm fun y hy => by
          rw [updateEnv_ne _ _ (by dsimp only [c1a]; omega)]
        have hn2 := evalSub_maxVar_ld (updateEnv s₂ c1b u1) s₂ ρ L nTerm fun y hy => by
          rw [updateEnv_ne _ _ (by dsimp only [c1b]; omega)]
        simp only [evalSub_add_eq, evalSub_one_eq]; rw [hn1, hn2, hn ρ L hD], fun u2 => ?_⟩
      set e1 := updateEnv (updateEnv s₁ c1a u1) (c1a + 1) u2; set e2 := updateEnv (updateEnv s₂ c1b u1) (c1b + 1) u2
      have hne1 : ∀ ρ L, evalSub e1 ρ L nTerm = evalSub s₁ ρ L nTerm := fun ρ L =>
        evalSub_maxVar_ld e1 s₁ ρ L nTerm fun y hy => by
          dsimp only [e1]
          rw [updateEnv_ne _ _ (by dsimp only [c1a]; omega), updateEnv_ne _ _ (by dsimp only [c1a]; omega) ]
      have hne2 : ∀ ρ L, evalSub e2 ρ L nTerm = evalSub s₂ ρ L nTerm := fun ρ L =>
        evalSub_maxVar_ld e2 s₂ ρ L nTerm fun y hy => by
          dsimp only [e2]
          rw [updateEnv_ne _ _ (by dsimp only [c1b]; omega), updateEnv_ne _ _ (by dsimp only [c1b]; omega) ]
      have hte1 : ∀ ρ L, evalSub e1 ρ L t₁ = evalSub s₁ ρ L t₁ := fun ρ L =>
        evalSub_maxVar_ld e1 s₁ ρ L t₁ fun y hy => by
          dsimp only [e1]
          rw [updateEnv_ne _ _ (by dsimp only [c1a]; omega), updateEnv_ne _ _ (by dsimp only [c1a]; omega) ]
      have hte2 : ∀ ρ L, evalSub e2 ρ L t₂ = evalSub s₂ ρ L t₂ := fun ρ L =>
        evalSub_maxVar_ld e2 s₂ ρ L t₂ fun y hy => by
          dsimp only [e2]
          rw [updateEnv_ne _ _ (by dsimp only [c1b]; omega), updateEnv_ne _ _ (by dsimp only [c1b]; omega) ]
      refine sameShape_imp ⟨rfl, fun ρ L hD => ?_⟩ (sameShape_imp ⟨rfl, fun ρ L hD => ?_⟩
        (fun ρ L _ => by
          dsimp only [e1, e2, evalSub, NumTerm.evalLen]
          simp only [updateEnv_same, updateEnv_ne _ _ (show c1a ≠ c1a + 1 by omega), updateEnv_ne _ _
            (show c1b ≠ c1b + 1 by omega) ]))
      · have a1 := hne1 ρ L; have a2 := hne2 ρ L; have b1 := hte1 ρ L; have b2 := hte2 ρ L
        have hn0 := hn ρ L hD; have ht0 := ht ρ L hD
        dsimp only [unaryCountIdx, e1, e2, evalSub, NumTerm.evalLen] at a1 a2 b1 b2 hn0 ht0 ⊢
        simp only [a1, a2, b1, b2, hn0, ht0, updateEnv_same, updateEnv_ne _ _ (show c1a ≠ c1a + 1 by omega) ,
          updateEnv_ne _ _ (show c1b ≠ c1b + 1 by omega) ]
      · have a1 := hne1 ρ L; have a2 := hne2 ρ L; have b1 := hte1 ρ L; have b2 := hte2 ρ L
        have hn0 := hn ρ L hD; have ht0 := ht ρ L hD
        dsimp only [unaryCountIdx, e1, e2, evalSub, NumTerm.evalLen] at a1 a2 b1 b2 hn0 ht0 ⊢
        simp only [a1, a2, b1, b2, hn0, ht0, updateEnv_same]

private def v0_unaryCount_use_uniq (C : Nat) (nTerm iTerm aTerm bTerm : NumTerm) : V0ExtProof [unaryCountUniqAtForm
  C nTerm iTerm, .lt aTerm (.add nTerm .one), .lt bTerm (.add nTerm .one), .mem (unaryCountIdx nTerm iTerm aTerm) C,
  .mem (unaryCountIdx nTerm iTerm bTerm) C]
      [.eq aTerm bTerm] := by
  let n1 := NumTerm.add nTerm .one; let c1 := max nTerm.maxVar iTerm.maxVar + 1; let c2 := c1 + 1
  let cf := max c2 (max aTerm.maxVar bTerm.maxVar) + 1
  let midBody := SigmaB0Form.imp (.mem (unaryCountIdx nTerm iTerm aTerm) C) (.imp (.mem (unaryCountIdx nTerm iTerm
    (.var cf)) C) (.eq aTerm (.var cf)))
  let goal := SigmaB0Form.imp (.mem (unaryCountIdx nTerm iTerm aTerm) C) (.imp (.mem (unaryCountIdx nTerm iTerm
    bTerm) C) (.eq aTerm bTerm))
  refine v0BAllUse c1 n1 aTerm (.bAll c2 n1 (.imp (.mem (unaryCountIdx nTerm iTerm (.var c1)) C) (.imp (.mem
    (unaryCountIdx nTerm iTerm (.var c2)) C) (.eq (.var c1) (.var c2))))) (.bAll cf n1 midBody) ?_
    (v0W (.ax (.lt aTerm n1)) (by v0m) (by v0m)) ?_
  · refine ⟨fun ρ L _ => ?_, fun u2 => ?_⟩
    · have hn := evalSub_upd1_fresh c1 (t := nTerm) (by dsimp +zetaDelta only []; omega) aTerm ρ L
      simp only [n1, evalSub_add_eq, evalSub_one_eq, hn]; rfl
    · set s1 := updateEnv (updateEnv NumTerm.var c1 aTerm) c2 u2; set s2 := updateEnv NumTerm.var cf u2
      have hn1 : ∀ ρ L, evalSub s1 ρ L nTerm = nTerm.evalLen ρ L := fun ρ L => evalSub_upd2_fresh_id c1 c2
        (by dsimp +zetaDelta only []; omega) (by dsimp +zetaDelta only []; omega) aTerm u2 ρ L
      have hn2 : ∀ ρ L, evalSub s2 ρ L nTerm = nTerm.evalLen ρ L := fun ρ L => evalSub_upd1_fresh cf
        (by dsimp +zetaDelta only []; omega) u2 ρ L
      have hi1 : ∀ ρ L, evalSub s1 ρ L iTerm = iTerm.evalLen ρ L := fun ρ L => evalSub_upd2_fresh_id c1 c2
        (by dsimp +zetaDelta only []; omega) (by dsimp +zetaDelta only []; omega) aTerm u2 ρ L
      have hi2 : ∀ ρ L, evalSub s2 ρ L iTerm = iTerm.evalLen ρ L := fun ρ L => evalSub_upd1_fresh cf
        (by dsimp +zetaDelta only []; omega) u2 ρ L
      have ha2 : ∀ ρ L, evalSub s2 ρ L aTerm = aTerm.evalLen ρ L := fun ρ L => evalSub_upd1_fresh cf
        (by dsimp +zetaDelta only []; omega) u2 ρ L
      refine sameShape_imp ⟨rfl, fun ρ L _ => ?_⟩ (sameShape_imp ⟨rfl, fun ρ L _ => ?_⟩
        (fun ρ L _ => by
          have ha := ha2 ρ L; dsimp only [s1, s2, evalSub, NumTerm.evalLen] at ha ⊢
          simp only [ha, updateEnv_same, updateEnv_ne _ _ (show c1 ≠ c2 by dsimp +zetaDelta only []; omega) ]))
      · have a := hn1 ρ L; have b := hn2 ρ L; have c := hi1 ρ L; have d := hi2 ρ L; have e := ha2 ρ L
        dsimp only [unaryCountIdx, s1, s2, evalSub, NumTerm.evalLen] at a b c d e ⊢
        simp only [a, b, c, d, e, updateEnv_same, updateEnv_ne _ _ (show c1 ≠ c2 by dsimp +zetaDelta only []; omega)
          ]
      · have a := hn1 ρ L; have b := hn2 ρ L; have c := hi1 ρ L; have d := hi2 ρ L
        dsimp only [unaryCountIdx, s1, s2, evalSub, NumTerm.evalLen] at a b c d ⊢
        simp only [a, b, c, d, updateEnv_same]
  · refine v0BAllUse cf n1 bTerm midBody goal ?_ (v0W (.ax (.lt bTerm n1)) (by v0m) (by v0m)) ?_
    · refine sameShape_imp ⟨rfl, fun ρ L _ => ?_⟩ (sameShape_imp ⟨rfl, fun ρ L _ => ?_⟩
        (fun ρ L _ => by
          have ha := evalSub_upd1_fresh cf (t := aTerm) (by dsimp +zetaDelta only []; omega) bTerm ρ L
          dsimp only [evalSub, NumTerm.evalLen] at ha ⊢; rw [ha, updateEnv_same]))
      · have hn := evalSub_upd1_fresh cf (t := nTerm) (by dsimp +zetaDelta only []; omega) bTerm ρ L
        have hi := evalSub_upd1_fresh cf (t := iTerm) (by dsimp +zetaDelta only []; omega) bTerm ρ L
        have ha := evalSub_upd1_fresh cf (t := aTerm) (by dsimp +zetaDelta only []; omega) bTerm ρ L
        dsimp only [unaryCountIdx, evalSub, NumTerm.evalLen] at hn hi ha ⊢; rw [hn, hi, ha]
      · have hn := evalSub_upd1_fresh cf (t := nTerm) (by dsimp +zetaDelta only []; omega) bTerm ρ L
        have hi := evalSub_upd1_fresh cf (t := iTerm) (by dsimp +zetaDelta only []; omega) bTerm ρ L
        dsimp only [unaryCountIdx, evalSub, NumTerm.evalLen] at hn hi ⊢; rw [hn, hi, updateEnv_same]
    · exact v0ImpElim (.mem (unaryCountIdx nTerm iTerm bTerm) C) (.eq aTerm bTerm) (v0ImpElim (.mem (unaryCountIdx
        nTerm iTerm aTerm) C) _ (v0W (.ax goal) (by v0m) (by v0m))
        (v0W (.ax (.mem (unaryCountIdx nTerm iTerm aTerm) C)) (by v0m) (by v0m)) )
        (v0W (.ax (.mem (unaryCountIdx nTerm iTerm bTerm) C)) (by v0m) (by v0m))

/-- `V⁰` proves existence and uniqueness of the unary prefix count `C(i, c)` at any `iTerm ≤ nTerm`. -/
def v0_unaryCount_inv (X C : Nat) (nTerm iTerm : NumTerm) :
    V0ExtProof [unaryCountForm X C nTerm] [(unaryCountInvPred C nTerm).pred iTerm] := by
  let n1 := NumTerm.add nTerm .one
  refine v0IndPred (unaryCountInvPred C nTerm) [unaryCountForm X C nTerm] [] iTerm ?_ ?_
  · -- Base i = 0
    refine v0ImpR _ _ (.andR _ _ ?_ ?_)
    · let cv := max nTerm.maxVar NumTerm.zero.maxVar + 1
      exact v0BExWit cv (.add .zero .one) .zero (.mem (unaryCountIdx nTerm .zero (.var cv)) C) (.mem (unaryCountIdx
        nTerm .zero .zero) C)
        ⟨rfl, fun ρ L _ => by
          have hn := evalSub_upd1_fresh cv (t := nTerm) (by dsimp +zetaDelta only []; omega) .zero ρ L
          dsimp only [unaryCountIdx, evalSub, NumTerm.evalLen] at hn ⊢
          rw [hn, updateEnv_same]; rfl⟩
        (v0ATrue (.lt .zero (.add .zero .one)) rfl fun _ _ => by simp [satArithAtomP])
        (v0W (v0_unaryCount_zero X C nTerm) (by v0m) (by v0m))
    · let c1 := max nTerm.maxVar NumTerm.zero.maxVar + 1; let c2 := c1 + 1
      refine ldBAllIntroBnd c1 n1 (.bAll c2 n1 (.imp (.mem (unaryCountIdx nTerm .zero (.var c1)) C) (.imp (.mem
        (unaryCountIdx nTerm .zero (.var c2)) C) (.eq (.var c1) (.var c2))))) c2 (fun a => .bAll c2 n1 (.imp (.mem
        (unaryCountIdx nTerm .zero (.var a)) C) (.imp (.mem (unaryCountIdx nTerm .zero (.var c2)) C) (.eq (.var a)
        (.var c2)))))
        (fun a ha => ⟨fun ρ L _ => by
            have hn := evalSub_upd1_fresh c1 (t := nTerm) (by dsimp +zetaDelta only []; omega) (.var a) ρ L
            simp only [n1, evalSub_add_eq, evalSub_one_eq, hn]; rfl,
          fun u2 => by
            set s1 := updateEnv (updateEnv NumTerm.var c1 (.var a)) c2 u2; set s2 := updateEnv NumTerm.var c2 u2
            have hn1 : ∀ ρ L, evalSub s1 ρ L nTerm = nTerm.evalLen ρ L := fun ρ L => evalSub_upd2_fresh_id c1 c2
              (by dsimp +zetaDelta only []; omega) (by dsimp +zetaDelta only []; omega) (.var a) u2 ρ L
            have hn2 : ∀ ρ L, evalSub s2 ρ L nTerm = nTerm.evalLen ρ L := fun ρ L => evalSub_upd1_fresh c2
              (by dsimp +zetaDelta only []; omega) u2 ρ L
            refine sameShape_imp ⟨rfl, fun ρ L _ => ?_⟩ (sameShape_imp ⟨rfl, fun ρ L _ => ?_⟩
              (fun ρ L _ => by
                dsimp only [s1, s2, evalSub, NumTerm.evalLen]
                simp only [updateEnv_same, updateEnv_ne _ _ (show c1 ≠ c2 by dsimp +zetaDelta only []; omega) ,
                  updateEnv_ne _ _ (Nat.ne_of_gt ha)]))
            · have x1 := hn1 ρ L; have x2 := hn2 ρ L
              dsimp only [unaryCountIdx, s1, s2, evalSub, NumTerm.evalLen] at x1 x2 ⊢
              simp only [x1, x2, updateEnv_same, updateEnv_ne _ _ (show c1 ≠ c2 by dsimp +zetaDelta only []; omega)
                , updateEnv_ne _ _ (Nat.ne_of_gt ha)]
            · have x1 := hn1 ρ L; have x2 := hn2 ρ L
              dsimp only [unaryCountIdx, s1, s2, evalSub, NumTerm.evalLen] at x1 x2 ⊢
              simp only [x1, x2, updateEnv_same]⟩)
        fun a ha => ldBAllIntroBnd c2 n1 (.imp (.mem (unaryCountIdx nTerm .zero (.var a)) C) (.imp (.mem
          (unaryCountIdx nTerm .zero (.var c2)) C) (.eq (.var a) (.var c2)))) a (fun b => .imp (.mem (unaryCountIdx
          nTerm .zero (.var a)) C) (.imp (.mem (unaryCountIdx nTerm .zero (.var b)) C) (.eq (.var a) (.var b))))
          (fun b _ => sameShape_imp
            ⟨rfl, fun ρ L _ => by
              have hn := evalSub_upd1_fresh c2 (t := nTerm) (by dsimp +zetaDelta only []; omega) (.var b) ρ L
              dsimp only [unaryCountIdx, evalSub, NumTerm.evalLen] at hn ⊢
              rw [hn, updateEnv_ne _ _ (Nat.ne_of_gt ha)]; rfl⟩
            (sameShape_imp
              ⟨rfl, fun ρ L _ => by
                have hn := evalSub_upd1_fresh c2 (t := nTerm) (by dsimp +zetaDelta only []; omega) (.var b) ρ L
                dsimp only [unaryCountIdx, evalSub, NumTerm.evalLen] at hn ⊢
                rw [hn, updateEnv_same]; rfl⟩
              (fun _ _ _ => by
                dsimp only [evalSub, NumTerm.evalLen]
                rw [updateEnv_ne _ _ (Nat.ne_of_gt ha), updateEnv_same]; rfl)))
          fun b _ => v0ImpR _ _ (v0ImpR _ _ ?_)
      refine v0Cut1 (.mem (.var a) C) (v0MemTransfer C (unaryCountIdx nTerm .zero (.var a)) (.var a)
          (v0ATrue (.eq (unaryCountIdx nTerm .zero (.var a)) (.var a)) rfl fun _ _ => by
            simp [satArithAtomP, unaryCountIdx])
          (v0W (.ax (.mem (unaryCountIdx nTerm .zero (.var a)) C)) (by v0m) (by v0m))) ?_
      refine v0Cut1 (.mem (.var b) C) (v0MemTransfer C (unaryCountIdx nTerm .zero (.var b)) (.var b)
          (v0ATrue (.eq (unaryCountIdx nTerm .zero (.var b)) (.var b)) rfl fun _ _ => by
            simp [satArithAtomP, unaryCountIdx])
          (v0W (.ax (.mem (unaryCountIdx nTerm .zero (.var b)) C)) (by v0m) (by v0m))) ?_
      refine v0Cut1 (.eq (.var a) .zero) (ldIffMP _ _
        (v0W (v0_unaryCount_base X C nTerm (.var a)) (by v0m) (by v0m))
        (v0W (.ax (.mem (.var a) C)) (by v0m) (by v0m)) ) ?_
      refine v0Cut1 (.eq (.var b) .zero) (ldIffMP _ _
        (v0W (v0_unaryCount_base X C nTerm (.var b)) (by v0m) (by v0m))
        (v0W (.ax (.mem (.var b) C)) (by v0m) (by v0m)) ) ?_
      exact v0A2 (.eq (.var a) .zero) (.eq (.var b) .zero) (.eq (.var a) (.var b))
        rfl rfl rfl fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega
  · -- Step z → z + 1
    intro z hz; let z1 := NumTerm.add (.var z) .one; refine v0ImpR _ _ ?_; refine v0Cut1 (.lt (.var z) nTerm)
      (v0A1 (.le z1 nTerm) (.lt (.var z) nTerm) rfl rfl fun _ _ h => by
        dsimp only [satArithAtomP, z1, NumTerm.evalLen] at h ⊢; omega) ?_
    refine v0Cut1 (.le (.var z) nTerm)
      (v0A1 (.lt (.var z) nTerm) (.le (.var z) nTerm) rfl rfl fun _ _ h => by
        dsimp only [satArithAtomP, NumTerm.evalLen] at h ⊢; omega) ?_
    refine v0Cut1 (.and (unaryCountExForm C nTerm (.var z)) (unaryCountUniqAtForm C nTerm (.var z))) (v0ImpElim (.le
      (.var z) nTerm) _ (v0W (.ax ((unaryCountInvPred C nTerm).pred (.var z)))
      (by dsimp only [unaryCountInvPred]; v0m) (by dsimp only [unaryCountInvPred]; v0m) )
      (v0W (.ax (.le (.var z) nTerm)) (by v0m) (by v0m)) ) ?_
    refine v0AndL _ _ (.andR _ _ ?_ ?_)
    · -- Existence at z + 1
      let cv0 := max nTerm.maxVar (NumTerm.var z).maxVar + 1; let cv1 := max nTerm.maxVar z1.maxVar + 1
      refine ldBExElimBnd cv0 z1 (.mem (unaryCountIdx nTerm (.var z) (.var cv0)) C) cv1 (fun c => .mem
        (unaryCountIdx nTerm (.var z) (.var c)) C)
        (fun c _ => ⟨rfl, fun ρ L _ => by
          have hn := evalSub_upd1_fresh cv0 (t := nTerm) (by dsimp +zetaDelta only []; omega) (.var c) ρ L
          dsimp only [unaryCountIdx, evalSub, NumTerm.evalLen] at hn ⊢
          rw [hn, updateEnv_ne _ _ (by dsimp +zetaDelta only [NumTerm.maxVar]; omega), updateEnv_same]; rfl⟩)
        fun c hc => ?_
      refine v0Cut1 (.lt (.var c) nTerm)
        (v0A2 (.lt (.var c) z1) (.lt (.var z) nTerm) (.lt (.var c) nTerm) rfl rfl rfl fun _ _ h1 h2 => by
          dsimp only [satArithAtomP, z1, NumTerm.evalLen] at h1 h2 ⊢; omega) ?_
      refine v0Cut1 (.lt (.var c) n1)
        (v0A1 (.lt (.var c) nTerm) (.lt (.var c) n1) rfl rfl fun _ _ h => by
          dsimp only [satArithAtomP, n1, NumTerm.evalLen] at h ⊢; omega) ?_
      refine v0Cut1 (.or (.mem (.var z) X) (.neg (.mem (.var z) X))) (v0W (buildV0ExtTT (v0EnvOf [.mem (.var z) X])
        1 [] [.or (.atom 0) (.neg (.atom 0))] rfl) (by v0m) (by v0m) ) ?_
      refine .orL _ _ ?_ ?_
      · exact v0BExWit cv1 (.add z1 .one) (.add (.var c) .one) (.mem (unaryCountIdx nTerm z1 (.var cv1)) C) (.mem
          (unaryCountIdx nTerm z1 (.add (.var c) .one)) C)
          ⟨rfl, fun ρ L _ => by
            have hn := evalSub_upd1_fresh cv1 (t := nTerm) (by dsimp +zetaDelta only []; omega) (.add (.var c) .one)
              ρ L
            have hz' := evalSub_upd1_fresh cv1 (t := z1) (by dsimp +zetaDelta only []; omega) (.add (.var c) .one) ρ
              L
            dsimp only [unaryCountIdx, evalSub, NumTerm.evalLen] at hn hz' ⊢
            rw [hn, hz', updateEnv_same]; rfl⟩
          (v0A1 (.lt (.var c) z1) (.lt (.add (.var c) .one) (.add z1 .one)) rfl rfl fun _ _ h => by
            dsimp only [satArithAtomP, NumTerm.evalLen] at h ⊢; omega)
          (v0W (v0_unaryCount_fwd_one X C nTerm (.var z) (.var c)) (by v0m) (by v0m))
      · exact v0BExWit cv1 (.add z1 .one) (.var c) (.mem (unaryCountIdx nTerm z1 (.var cv1)) C) (.mem (unaryCountIdx
          nTerm z1 (.var c)) C)
          ⟨rfl, fun ρ L _ => by
            have hn := evalSub_upd1_fresh cv1 (t := nTerm) (by dsimp +zetaDelta only []; omega) (.var c) ρ L
            have hz' := evalSub_upd1_fresh cv1 (t := z1) (by dsimp +zetaDelta only []; omega) (.var c) ρ L
            dsimp only [unaryCountIdx, evalSub, NumTerm.evalLen] at hn hz' ⊢
            rw [hn, hz', updateEnv_same]; rfl⟩
          (v0A1 (.lt (.var c) z1) (.lt (.var c) (.add z1 .one)) rfl rfl fun _ _ h => by
            dsimp only [satArithAtomP, NumTerm.evalLen] at h ⊢; omega)
          (v0W (v0_unaryCount_fwd_zero X C nTerm (.var z) (.var c)) (by v0m) (by v0m))
    · -- Uniqueness at z + 1
      let c1 := max nTerm.maxVar z1.maxVar + 1; let c2 := c1 + 1
      refine ldBAllIntroBnd c1 n1 (.bAll c2 n1 (.imp (.mem (unaryCountIdx nTerm z1 (.var c1)) C) (.imp (.mem
        (unaryCountIdx nTerm z1 (.var c2)) C) (.eq (.var c1) (.var c2))))) c2 (fun a => .bAll c2 n1 (.imp (.mem
        (unaryCountIdx nTerm z1 (.var a)) C) (.imp (.mem (unaryCountIdx nTerm z1 (.var c2)) C) (.eq (.var a) (.var
        c2)))))
        (fun a ha => ⟨fun ρ L _ => by
            have hn := evalSub_upd1_fresh c1 (t := nTerm) (by dsimp +zetaDelta only []; omega) (.var a) ρ L
            simp only [n1, evalSub_add_eq, evalSub_one_eq, hn]; rfl,
          fun u2 => by
            set s1 := updateEnv (updateEnv NumTerm.var c1 (.var a)) c2 u2; set s2 := updateEnv NumTerm.var c2 u2
            have hn1 : ∀ ρ L, evalSub s1 ρ L nTerm = nTerm.evalLen ρ L := fun ρ L => evalSub_upd2_fresh_id c1 c2
              (by dsimp +zetaDelta only []; omega) (by dsimp +zetaDelta only []; omega) (.var a) u2 ρ L
            have hn2 : ∀ ρ L, evalSub s2 ρ L nTerm = nTerm.evalLen ρ L := fun ρ L => evalSub_upd1_fresh c2
              (by dsimp +zetaDelta only []; omega) u2 ρ L
            have hz1 : ∀ ρ L, evalSub s1 ρ L z1 = z1.evalLen ρ L := fun ρ L => evalSub_upd2_fresh_id c1 c2
              (by dsimp +zetaDelta only []; omega) (by dsimp +zetaDelta only []; omega) (.var a) u2 ρ L
            have hz2 : ∀ ρ L, evalSub s2 ρ L z1 = z1.evalLen ρ L := fun ρ L => evalSub_upd1_fresh c2
              (by dsimp +zetaDelta only []; omega) u2 ρ L
            refine sameShape_imp ⟨rfl, fun ρ L _ => ?_⟩ (sameShape_imp ⟨rfl, fun ρ L _ => ?_⟩
              (fun ρ L _ => by
                dsimp only [s1, s2, evalSub, NumTerm.evalLen]
                simp only [updateEnv_same, updateEnv_ne _ _ (show c1 ≠ c2 by dsimp +zetaDelta only []; omega) ,
                  updateEnv_ne _ _ (Nat.ne_of_gt ha)]))
            · have x1 := hn1 ρ L; have x2 := hn2 ρ L; have y1 := hz1 ρ L; have y2 := hz2 ρ L
              dsimp only [unaryCountIdx, s1, s2, evalSub, NumTerm.evalLen] at x1 x2 y1 y2 ⊢
              simp only [x1, x2, y1, y2, updateEnv_same, updateEnv_ne _ _
                (show c1 ≠ c2 by dsimp +zetaDelta only []; omega) , updateEnv_ne _ _ (Nat.ne_of_gt ha)]
            · have x1 := hn1 ρ L; have x2 := hn2 ρ L; have y1 := hz1 ρ L; have y2 := hz2 ρ L
              dsimp only [unaryCountIdx, s1, s2, evalSub, NumTerm.evalLen] at x1 x2 y1 y2 ⊢
              simp only [x1, x2, y1, y2, updateEnv_same]⟩)
        fun a ha => ldBAllIntroBnd c2 n1 (.imp (.mem (unaryCountIdx nTerm z1 (.var a)) C) (.imp (.mem (unaryCountIdx
          nTerm z1 (.var c2)) C) (.eq (.var a) (.var c2)))) a (fun b => .imp (.mem (unaryCountIdx nTerm z1 (.var a))
          C) (.imp (.mem (unaryCountIdx nTerm z1 (.var b)) C) (.eq (.var a) (.var b)))) (fun b _ => sameShape_imp
            ⟨rfl, fun ρ L _ => by
              have hn := evalSub_upd1_fresh c2 (t := nTerm) (by dsimp +zetaDelta only []; omega) (.var b) ρ L
              have hz' := evalSub_upd1_fresh c2 (t := z1) (by dsimp +zetaDelta only []; omega) (.var b) ρ L
              dsimp only [unaryCountIdx, evalSub, NumTerm.evalLen] at hn hz' ⊢
              rw [hn, hz', updateEnv_ne _ _ (Nat.ne_of_gt ha)]; rfl⟩
            (sameShape_imp
              ⟨rfl, fun ρ L _ => by
                have hn := evalSub_upd1_fresh c2 (t := nTerm) (by dsimp +zetaDelta only []; omega) (.var b) ρ L
                have hz' := evalSub_upd1_fresh c2 (t := z1) (by dsimp +zetaDelta only []; omega) (.var b) ρ L
                dsimp only [unaryCountIdx, evalSub, NumTerm.evalLen] at hn hz' ⊢
                rw [hn, hz', updateEnv_same]; rfl⟩
              (fun _ _ _ => by
                dsimp only [evalSub, NumTerm.evalLen]
                rw [updateEnv_ne _ _ (Nat.ne_of_gt ha), updateEnv_same]; rfl)))
          fun b hb => v0ImpR _ _ (v0ImpR _ _ ?_)
      refine v0_unaryCount_elim X C nTerm (.var z) (.var a) b (by v0m) (by v0m) (by v0m) (by v0m) fun p1 hp1 => ?_
      refine v0_unaryCount_elim X C nTerm (.var z) (.var b) p1 (by v0m) (by v0m) (by v0m) (by v0m) fun p2 _ => ?_
      refine v0Cut1 (.eq (.var p1) (.var p2))
        (v0W (v0_unaryCount_use_uniq C nTerm (.var z) (.var p1) (.var p2)) (by v0m) (by v0m)) ?_
      exact v0W (v0_countStep_det X (.var z) (.var p1) (.var p2) (.var a) (.var b)) (by v0m) (by v0m)

/-- Pure `Σ^B_0` formula asserting `∀ i ≤ n, (∃ c ≤ i, C(i, c)) ∧ (∀ c₁, c₂ ≤ n, C(i, c₁) → C(i, c₂) → c₁ = c₂)`. -/
def unaryCountUniqueForm (C : Nat) (nTerm : NumTerm) : SigmaB0Form :=
  let iv := nTerm.maxVar + 3
  .bAll iv (.add nTerm .one) (.and (unaryCountExForm C nTerm (.var iv)) (unaryCountUniqAtForm C nTerm (.var iv)))

/-- `V⁰` proves uniform existence and uniqueness `unaryCountUniqueForm C nTerm` from
`unaryCountForm X C nTerm`. -/
def v0_unaryCount_unique (X C : Nat) (nTerm : NumTerm) :
    V0ExtProof [unaryCountForm X C nTerm] [unaryCountUniqueForm C nTerm] := by
  let iv := nTerm.maxVar + 3
  refine ldBAllIntroBnd iv (.add nTerm .one) (.and (unaryCountExForm C nTerm (.var iv)) (unaryCountUniqAtForm C
    nTerm (.var iv))) iv (fun i => .and (unaryCountExForm C nTerm (.var i)) (unaryCountUniqAtForm C nTerm (.var i)))
    (fun i _ => by
      have h := (unaryCountInvPred C nTerm).pred_shape [] (updateEnv NumTerm.var iv (.var i)) NumTerm.var (.var iv)
        (.var i) (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [iv, unaryCountInvPred] at hy ⊢; omega)])
        (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)
      exact h.2)
    fun i _ => ?_
  refine v0Cut1 (.le (.var i) nTerm)
    (v0A1 (.lt (.var i) (.add nTerm .one)) (.le (.var i) nTerm) rfl rfl fun _ _ h => by
      dsimp only [satArithAtomP, NumTerm.evalLen] at h ⊢; omega) ?_
  exact v0ImpElim (.le (.var i) nTerm) (.and (unaryCountExForm C nTerm (.var i)) (unaryCountUniqAtForm C nTerm (.var
    i))) (v0W (v0_unaryCount_inv X C nTerm (.var i)) (by v0m) (by dsimp only [unaryCountInvPred]; v0m) )
    (v0W (.ax (.le (.var i) nTerm)) (by v0m) (by v0m))

/-- Standard-model characterization of `unaryCountForm`: every witness `w` of length `(n + 1)²`
satisfying `unaryCountForm X C nTerm` has `w[i * (n + 1) + c] = decide (c = countOnesPrefix (σ X) i)`
for all `0 ≤ i, c ≤ n`. -/
theorem sat_unaryCountForm_lookup (X C : Nat) (nTerm : NumTerm) (ρ : Nat → Nat) (σ : Nat → Word) (w : Word) (hCX : C
  ≠ X) (hCn : nTerm.hasStrVar C = false) (hsat : satSigmaB0 ρ (updateEnv σ C w) (unaryCountForm X C nTerm) = true) :
  ∀ i ≤ nTerm.eval ρ σ, ∀ c ≤ nTerm.eval ρ σ, OracleCircuit.lookup w (i * (nTerm.eval ρ σ + 1) + c) =
        decide (c = countOnesPrefix (σ X) i) := by
  let n := nTerm.eval ρ σ
  have hn_eval : ∀ ρ', (∀ y ≤ nTerm.maxVar, ρ' y = ρ y) → nTerm.eval ρ' (updateEnv σ C w) = n :=
    fun ρ' hρ => by
      rw [show nTerm.eval ρ' (updateEnv σ C w) = nTerm.eval ρ' σ from numTerm_eval_updateStr_unused' C w ρ' σ nTerm
        hCn]
      dsimp only [NumTerm.eval]
      exact evalSub_maxVar_ld (fun y => .var (ρ' y)) (fun y => .var (ρ y)) id (fun Y => (σ Y).length) nTerm fun y
        hy => hρ y hy
  have hn0 : nTerm.eval ρ (updateEnv σ C w) = n := hn_eval ρ fun _ _ => rfl
  dsimp only [unaryCountForm, layeredDagForm, countDagSpec, LayeredDagSpec.lVar, LayeredDagSpec.pVar,
    LayeredDagSpec.qVar, LayeredDagSpec.nodeIdx] at hsat
  simp only [satSigmaB0, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hsat
  rcases hsat with ⟨hbase, hstep⟩; intro i
  induction i with
  | zero =>
      intro _ c hc; have hb := hbase c (by dsimp only [NumTerm.eval, NumTerm.evalLen] at hn0 ⊢; omega)
      simp only [satSigmaB0_iff, beq_iff_eq, satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv_same] at hb
      rw [Nat.zero_mul, Nat.zero_add, hb]; exact decide_eq_decide.mpr (by simp [countOnesPrefix])
  | succ i ih =>
      intro hi1 c hc
      have hi : i < n := by omega
      have hn_i : nTerm.eval (updateEnv ρ (nTerm.maxVar + 1) i) (updateEnv σ C w) = n :=
        hn_eval _ fun y hy => updateEnv_ne _ _ (by omega)
      have hs := hstep i (hn0.symm ▸ hi) c (by dsimp only [NumTerm.eval, NumTerm.evalLen] at hn_i ⊢; omega)
      simp only [satSigmaB0_iff, beq_iff_eq, satSigmaB0] at hs
      have hne1 : nTerm.eval (updateEnv (updateEnv ρ (nTerm.maxVar + 1) i) (nTerm.maxVar + 3) c)
          (updateEnv σ C w) = n :=
        hn_eval _ fun y hy => by rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
      simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same, updateEnv_ne _ _
        (show nTerm.maxVar + 1 ≠ nTerm.maxVar + 3 by omega) ] at hne1 hs
      rw [hne1] at hs; have hcnt_le : countOnesPrefix (σ X) i ≤ i := countOnesPrefix_le (σ X) i
      have hpEval : ∀ p, nTerm.eval (updateEnv (updateEnv (updateEnv ρ (nTerm.maxVar + 1) i)
          (nTerm.maxVar + 3) c) (nTerm.maxVar + 2) p) (updateEnv σ C w) = n := fun p =>
        hn_eval _ fun y hy => by
          rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
      cases hbit : OracleCircuit.lookup w ((i + 1) * (n + 1) + c) with
      | true =>
          obtain ⟨p, hp0, hbody⟩ := List.any_eq_true.mp (hs.symm.trans hbit); have hp := List.mem_range.mp hp0
          have hpN := hpEval p; dsimp only [NumTerm.eval] at hpN
          simp only [countStepForm, satSigmaB0, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', NumTerm.eval,
            NumTerm.evalLen, updateEnv_same, updateEnv_ne _ _ (show nTerm.maxVar + 1 ≠ nTerm.maxVar + 2 by omega) ,
            updateEnv_ne _ _ (show nTerm.maxVar + 1 ≠ nTerm.maxVar + 3 by omega) , updateEnv_ne _ _
            (show nTerm.maxVar + 3 ≠ nTerm.maxVar + 2 by omega) , updateEnv_ne σ w (Ne.symm hCX), hpN,
            decide_eq_true_eq] at hbody
          have hp_eq : p = countOnesPrefix (σ X) i :=
            of_decide_eq_true ((ih (by omega) p (by omega)).symm.trans hbody.1)
          subst hp_eq; dsimp only [countOnesPrefix]; rcases hbody.2 with ⟨h0, rfl⟩ | ⟨h1, rfl⟩
          · simp [h0]
          · simp [h1]
      | false =>
          by_cases hc_eq : c = countOnesPrefix (σ X) (i + 1)
          · exfalso
            let p0 := countOnesPrefix (σ X) i
            have htrue : OracleCircuit.lookup w ((i + 1) * (n + 1) + c) = true := by
              rw [hs]; refine List.any_eq_true.mpr ⟨p0, List.mem_range.mpr (by omega), ?_⟩; have hpN := hpEval p0
              dsimp only [NumTerm.eval] at hpN
              simp only [countStepForm, satSigmaB0, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
                NumTerm.eval, NumTerm.evalLen, updateEnv_same, updateEnv_ne _ _
                (show nTerm.maxVar + 1 ≠ nTerm.maxVar + 2 by omega) , updateEnv_ne _ _
                (show nTerm.maxVar + 1 ≠ nTerm.maxVar + 3 by omega) , updateEnv_ne _ _
                (show nTerm.maxVar + 3 ≠ nTerm.maxVar + 2 by omega) , updateEnv_ne σ w (Ne.symm hCX), hpN,
                decide_eq_true_eq]
              refine ⟨by rw [ih (by omega) p0 (by omega)]; simp [p0], ?_⟩
              dsimp only [countOnesPrefix] at hc_eq
              cases hXi : OracleCircuit.lookup (σ X) i
              · left; simp [hXi] at hc_eq; exact ⟨rfl, hc_eq⟩
              · right; simp [hXi] at hc_eq; exact ⟨rfl, hc_eq⟩
            rw [hbit] at htrue; cases htrue
          · simp [hc_eq]

/-! ## Section 4: Simultaneous Binary-Halving DAG (`VNL`) -/

/-- Evaluating `evalSub NumTerm.var` coincides with `NumTerm.evalLen`. -/
@[simp] theorem evalSub_id_eq (ρ L : Nat → Nat) : ∀ t : NumTerm, evalSub NumTerm.var ρ L t = t.evalLen ρ L
  | .zero | .one | .len _ | .var _ => rfl
  | .add a b => congrArg₂ (· + ·) (evalSub_id_eq ρ L a) (evalSub_id_eq ρ L b)
  | .mul a b => congrArg₂ (· * ·) (evalSub_id_eq ρ L a) (evalSub_id_eq ρ L b)

/-- Updating a numeric substitution at `x > t.maxVar` preserves `evalSub` on `t`. -/
theorem evalSub_upd1_congr (s : Nat → NumTerm) (x : Nat) (v t : NumTerm) (hx : t.maxVar < x)
    (ρ L : Nat → Nat) : evalSub (updateEnv s x v) ρ L t = evalSub s ρ L t :=
  evalSub_maxVar_ld _ _ ρ L t fun y hy =>
    congrArg (NumTerm.evalLen ρ L) (updateEnv_ne s v (by omega))

/-- Band uniqueness: if `r < n1` and `c' * n1 ≤ c * n1 + r < c' * n1 + n1`, then `c' = c`. -/
theorem quo_eq_of_band {n1 c c' r : Nat} (hr : r < n1)
    (hle : c' * n1 ≤ c * n1 + r) (hlt : c * n1 + r < c' * n1 + n1) : c' = c := by
  by_cases h1 : c' < c
  · have hm := Nat.mul_le_mul_right n1 (show c' + 1 ≤ c by omega); rw [Nat.add_mul, Nat.one_mul] at hm; omega
  · by_cases h2 : c < c'
    · have hm := Nat.mul_le_mul_right n1 (show c + 1 ≤ c' by omega); rw [Nat.add_mul, Nat.one_mul] at hm; omega
    · omega

/-- Flat 2D index bound: `c < n1` and `m < n1` imply `c * n1 + m < n1 * n1`. -/
theorem pair_lt_sq {n1 c m : Nat} (hc : c < n1) (hm : m < n1) : c * n1 + m < n1 * n1 := by
  have h := Nat.mul_le_mul_right n1 (show c + 1 ≤ n1 by omega); rw [Nat.add_mul, Nat.one_mul] at h; omega

/-- Quantifier-free matrix of `halvingStepForm` for a fixed candidate initial count `c`. -/
def halvingStepBody (nTerm l p q c : NumTerm) : SigmaB0Form :=
  let n1 := NumTerm.add nTerm .one; let base := NumTerm.mul c n1
  .or (.and (.eq l .zero) (.eq q (.add base c)))
    (.and (.lt .zero l) (.and (.le base p) (.and (.lt p (.add base n1))
      (.and (.le base q) (.and (.lt q (.add base n1))
        (.or (.eq (.add q q) (.add base p)) (.eq (.add (.add q q) .one) (.add base p))))))))

private theorem halvingStepBody_shape {C : List SigmaB0Form} (s₁ s₂ : Nat → NumTerm)
    (n₁ n₂ l₁ l₂ p₁ p₂ q₁ q₂ c₁ c₂ : NumTerm)
    (hn : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L n₁ = evalSub s₂ ρ L n₂)
    (hl : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L l₁ = evalSub s₂ ρ L l₂)
    (hp : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L p₁ = evalSub s₂ ρ L p₂)
    (hq : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L q₁ = evalSub s₂ ρ L q₂)
    (hc : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L c₁ = evalSub s₂ ρ L c₂) :
    SameArithShapeEnv C s₁ s₂ (halvingStepBody n₁ l₁ p₁ q₁ c₁) (halvingStepBody n₂ l₂ p₂ q₂ c₂) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ?_⟩⟩⟩⟩⟩⟩⟩ <;>
    exact fun ρ L hC => by
      simp only [evalSub_add_eq, evalSub_mul_eq, evalSub_one_eq, evalSub_zero_eq,
        hn ρ L hC, hl ρ L hC, hp ρ L hC, hq ρ L hC, hc ρ L hC]

/-- Pure `Σ^B_0` transition predicate of the simultaneous binary-halving DAG: layer `0` maps
`root = 0` to `(c, c)` (`0 ≤ c ≤ n`), and layer `l > 0` maps `(c, m)` to `(c, ⌊m / 2⌋)`. -/
def halvingStepForm (nTerm l p q : NumTerm) : SigmaB0Form :=
  let cv := max nTerm.maxVar (max l.maxVar (max p.maxVar q.maxVar)) + 1
  .bEx cv (.add nTerm .one) (halvingStepBody nTerm l p q (.var cv))

/-- Layered-DAG specification for simultaneous binary halving on `0 ≤ k ≤ w`, `0 ≤ c, m ≤ n`. -/
def halvingDagSpec (nTerm wTerm : NumTerm) : LayeredDagSpec where
  layersTerm := .add wTerm .one
  widthTerm := .mul (.add nTerm .one) (.add nTerm .one)
  baseVar := max nTerm.maxVar wTerm.maxVar
  layers_le := by dsimp only [NumTerm.maxVar]; omega
  width_le := by dsimp only [NumTerm.maxVar]; omega
  step := halvingStepForm nTerm
  step_shape C s₁ s₂ l₁ l₂ p₁ p₂ q₁ q₂ hB hl hp hq := by
    dsimp only [halvingStepForm]
    have hn : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L nTerm = evalSub s₂ ρ L nTerm := fun ρ L hC =>
      evalSub_maxVar_ld s₁ s₂ ρ L nTerm fun y hy => hB y (Nat.le_trans hy (Nat.le_max_left _ _)) ρ L hC
    refine ⟨fun ρ L hC => by simp only [evalSub_add_eq, evalSub_one_eq, hn ρ L hC], fun sc => ?_⟩
    let cv1 := max nTerm.maxVar (max l₁.maxVar (max p₁.maxVar q₁.maxVar)) + 1
    let cv2 := max nTerm.maxVar (max l₂.maxVar (max p₂.maxVar q₂.maxVar)) + 1
    exact halvingStepBody_shape (updateEnv s₁ cv1 sc) (updateEnv s₂ cv2 sc) nTerm nTerm l₁ l₂ p₁ p₂ q₁ q₂
      (.var cv1) (.var cv2)
      (fun ρ L hC => by
        rw [evalSub_upd1_congr s₁ cv1 sc nTerm (by dsimp +zetaDelta only []; omega),
            evalSub_upd1_congr s₂ cv2 sc nTerm (by dsimp +zetaDelta only []; omega)]; exact hn ρ L hC)
      (fun ρ L hC => by
        rw [evalSub_upd1_congr s₁ cv1 sc l₁ (by dsimp +zetaDelta only []; omega),
            evalSub_upd1_congr s₂ cv2 sc l₂ (by dsimp +zetaDelta only []; omega)]; exact hl ρ L hC)
      (fun ρ L hC => by
        rw [evalSub_upd1_congr s₁ cv1 sc p₁ (by dsimp +zetaDelta only []; omega),
            evalSub_upd1_congr s₂ cv2 sc p₂ (by dsimp +zetaDelta only []; omega)]; exact hp ρ L hC)
      (fun ρ L hC => by
        rw [evalSub_upd1_congr s₁ cv1 sc q₁ (by dsimp +zetaDelta only []; omega),
            evalSub_upd1_congr s₂ cv2 sc q₂ (by dsimp +zetaDelta only []; omega)]; exact hq ρ L hC)
      (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])
  maxStrVar := max (numTermMaxStrVar nTerm) (numTermMaxStrVar wTerm)
  layers_str_le := by dsimp only [numTermMaxStrVar]; omega
  width_str_le := by dsimp only [numTermMaxStrVar]; omega
  step_str_le l p q hl hp hq := by
    dsimp only [halvingStepForm, halvingStepBody, sigmaB0MaxStrVar, numTermMaxStrVar]; omega

/-- Flat cell index `(k + 1) * (n + 1)² + (c * (n + 1) + m)` inside the binary-halving DAG table. -/
def halvingIdx (nTerm kTerm cTerm mTerm : NumTerm) : NumTerm :=
  let n1 := NumTerm.add nTerm .one
  .add (.mul (.add kTerm .one) (.mul n1 n1)) (.add (.mul cTerm n1) mTerm)

/-- Pure `Σ^B_0` specification `halvingForm H nTerm wTerm`: `H` is the `(w + 2) × (n + 1)²`
simultaneous binary-halving table for `0 ≤ k ≤ w`, `0 ≤ c, m ≤ n`. -/
def halvingForm (H : Nat) (nTerm wTerm : NumTerm) : SigmaB0Form :=
  layeredDagForm (halvingDagSpec nTerm wTerm) H

/-- Renaming `H` to `H'` inside `halvingForm H nTerm wTerm` yields `halvingForm H' nTerm wTerm`
whenever `H` does not occur in `nTerm` or `wTerm`. -/
theorem sigmaB0RenameStr_halvingForm (H H' : Nat) (nTerm wTerm : NumTerm)
    (hHn : nTerm.hasStrVar H = false) (hHw : wTerm.hasStrVar H = false) :
    sigmaB0RenameStr H H' (halvingForm H nTerm wTerm) = halvingForm H' nTerm wTerm := by
  have hn := numTermRenameStr_unused H H' nTerm hHn; have hw := numTermRenameStr_unused H H' wTerm hHw
  dsimp only [halvingForm, layeredDagForm, halvingDagSpec, halvingStepForm, halvingStepBody,
    LayeredDagSpec.nodeIdx, SigmaB0Form.iff, SigmaB0Form.imp, sigmaB0RenameStr, numTermRenameStr]
  simp [hn, hw]

/-- `VNL` unconditionally proves the existence of the simultaneous binary-halving table `H`
satisfying `halvingForm H nTerm wTerm`. -/
def vnl_proves_halving (H : Nat) (nTerm wTerm : NumTerm)
    (hHn : nTerm.hasStrVar H = false) (hHw : wTerm.hasStrVar H = false) :
    VNLProof [] [] [.bExStr H
      (.mul (.add (.add wTerm .one) .one) (.mul (.add nTerm .one) (.add nTerm .one)))
      (halvingForm H nTerm wTerm)] :=
  vnl_layered_dag_any (halvingDagSpec nTerm wTerm) H fun H' _ =>
    sigmaB0RenameStr_halvingForm H H' nTerm wTerm hHn hHw

/-- `V⁰` derives the shift-`0` characterization `H(0, c, m) ↔ m = c` for `c, m < n + 1`. -/
def v0_halving_base (H : Nat) (nTerm wTerm cTerm mTerm : NumTerm) :
    V0ExtProof [halvingForm H nTerm wTerm, .lt cTerm (.add nTerm .one), .lt mTerm (.add nTerm .one)]
      [(SigmaB0Form.mem (halvingIdx nTerm .zero cTerm mTerm) H).iff (.eq mTerm cTerm)] := by
  let n1 := NumTerm.add nTerm .one; let W := NumTerm.mul n1 n1
  let q := NumTerm.add (.mul cTerm n1) mTerm
  let pV := max (max nTerm.maxVar wTerm.maxVar) q.maxVar + 1
  let lhs := SigmaB0Form.mem (halvingIdx nTerm .zero cTerm mTerm) H
  let rhs := SigmaB0Form.bEx pV W (.and (.mem (.add (.mul .zero W) (.var pV)) H)
    (halvingStepForm nTerm .zero (.var pV) q))
  refine v0Cut1 (.lt .zero (.add wTerm .one))
    (v0ATrue (.lt .zero (.add wTerm .one)) rfl fun _ _ => by simp [satArithAtomP]) ?_
  refine v0Cut1 (.lt q W) (v0A2 (.lt cTerm n1) (.lt mTerm n1) (.lt q W) rfl rfl rfl
    fun _ _ h1 h2 => pair_lt_sq h1 h2) ?_
  refine v0Cut1 (lhs.iff rhs)
    (v0W (v0_layeredDag_step (halvingDagSpec nTerm wTerm) H .zero q pV
      (by dsimp +zetaDelta only [halvingDagSpec, NumTerm.maxVar]; omega))
      (by dsimp only [halvingForm, halvingDagSpec]; v0m)
      (by dsimp only [lhs, rhs, halvingIdx, halvingDagSpec, LayeredDagSpec.nodeIdx]; v0m)) ?_
  refine v0IffR _ _ ?_ ?_
  · refine v0Cut1 rhs (ldIffMP lhs rhs (v0W (.ax (lhs.iff rhs)) (by v0m) (by v0m))
      (v0W (.ax lhs) (by v0m) (by v0m))) ?_
    refine ldBExElimBnd pV W _ pV
      (fun p => .and (.mem (.add (.mul .zero W) (.var p)) H) (halvingStepForm nTerm .zero (.var p) q))
      (fun p _ => ⟨⟨rfl, fun ρ L _ => by
          have hW := evalSub_upd1_fresh pV (t := W)
            (by dsimp +zetaDelta only [NumTerm.maxVar]; omega) (.var p) ρ L
          have hW2 := evalSub_id_eq ρ L W
          dsimp only [evalSub, NumTerm.evalLen] at hW hW2 ⊢; rw [hW, hW2, updateEnv_same]; rfl⟩,
        (halvingDagSpec nTerm .zero).step_shape [] (updateEnv NumTerm.var pV (.var p)) NumTerm.var
          .zero .zero (.var pV) (.var p) q q
          (fun y hy ρ L _ => congrArg (NumTerm.evalLen ρ L)
            (updateEnv_ne NumTerm.var (.var p)
              (by dsimp +zetaDelta only [halvingDagSpec, NumTerm.maxVar] at hy ⊢; omega)))
          (fun _ _ _ => rfl)
          (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)
          (fun ρ L _ => by
            rw [evalSub_upd1_fresh pV (t := q) (by dsimp +zetaDelta only []; omega) (.var p) ρ L,
                evalSub_id_eq])⟩)
      fun p hp => v0SwapL _ _ (v0AndL _ _ ?_)
    let cv := max nTerm.maxVar (max NumTerm.zero.maxVar (max (NumTerm.var p).maxVar q.maxVar)) + 1
    refine v0SwapL _ _ (ldBExElimBnd cv n1 (halvingStepBody nTerm .zero (.var p) q (.var cv)) cv
      (fun c' => halvingStepBody nTerm .zero (.var p) q (.var c'))
      (fun c' _ => halvingStepBody_shape (updateEnv NumTerm.var cv (.var c')) NumTerm.var nTerm nTerm
        .zero .zero (.var p) (.var p) q q (.var cv) (.var c')
        (fun ρ L _ => by rw [evalSub_upd1_fresh cv (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
        (fun _ _ _ => rfl)
        (fun _ _ _ => by
          dsimp only [evalSub, NumTerm.evalLen]
          rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [NumTerm.maxVar]; omega)]; rfl)
        (fun ρ L _ => by rw [evalSub_upd1_fresh cv (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
        (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl))
      fun c' _ => v0SwapL _ _ (.orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ ?_)))
    · exact v0A3 (.eq q (.add (.mul (.var c') n1) (.var c'))) (.lt mTerm n1) (.lt (.var c') n1)
        (.eq mTerm cTerm) rfl rfl rfl rfl fun ρ L h1 h2 h3 => by
          dsimp only [satArithAtomP, q, n1, NumTerm.evalLen] at h1 h2 h3 ⊢
          have hc_eq : ρ c' = cTerm.evalLen ρ L := quo_eq_of_band h2 (by omega) (by omega)
          rw [hc_eq] at h1; omega
    · exact v0ABot1 (.lt .zero .zero) rfl fun _ _ h => by simp [satArithAtomP] at h
  · refine ldIffMPR lhs rhs (v0W (.ax (lhs.iff rhs)) (by v0m) (by v0m)) ?_
    refine v0Cut1 (.lt .zero W) (v0ATrue (.lt .zero W) rfl fun _ _ => by
      dsimp only [satArithAtomP, W, n1, NumTerm.evalLen]; exact Nat.mul_pos (by omega) (by omega)) ?_
    refine v0Cut1 (.mem .zero H)
      (ldIffMPR (.mem .zero H) (.eq .zero .zero)
        (v0W (v0_layeredDag_base (halvingDagSpec nTerm wTerm) H .zero)
          (by dsimp only [halvingForm, halvingDagSpec]; v0m) (by v0m))
        (v0ATrue (.eq .zero .zero) rfl fun _ _ => rfl)) ?_
    refine v0Cut1 (.mem (.add (.mul .zero W) .zero) H)
      (v0MemTransfer H .zero (.add (.mul .zero W) .zero)
        (v0ATrue (.eq .zero (.add (.mul .zero W) .zero)) rfl fun _ _ => by simp [satArithAtomP])
        (v0W (.ax (.mem .zero H)) (by v0m) (by v0m))) ?_
    refine v0BExWit pV W .zero _
      (.and (.mem (.add (.mul .zero W) .zero) H) (halvingStepForm nTerm .zero .zero q))
      ⟨⟨rfl, fun ρ L _ => by
          have hW := evalSub_upd1_fresh pV (t := W)
            (by dsimp +zetaDelta only [NumTerm.maxVar]; omega) .zero ρ L
          have hW2 := evalSub_id_eq ρ L W
          dsimp only [evalSub, NumTerm.evalLen] at hW hW2 ⊢; rw [hW, hW2, updateEnv_same]; rfl⟩,
        (halvingDagSpec nTerm .zero).step_shape [] (updateEnv NumTerm.var pV .zero) NumTerm.var
          .zero .zero (.var pV) .zero q q
          (fun y hy ρ L _ => congrArg (NumTerm.evalLen ρ L)
            (updateEnv_ne NumTerm.var .zero
              (by dsimp +zetaDelta only [halvingDagSpec, NumTerm.maxVar] at hy ⊢; omega)))
          (fun _ _ _ => rfl) (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)
          (fun ρ L _ => by
            rw [evalSub_upd1_fresh pV (t := q) (by dsimp +zetaDelta only []; omega) .zero ρ L,
                evalSub_id_eq])⟩
      (v0W (.ax (.lt .zero W)) (by v0m) (by v0m))
      (.andR _ _ (v0W (.ax (.mem (.add (.mul .zero W) .zero) H)) (by v0m) (by v0m)) ?_)
    let cv := max nTerm.maxVar (max NumTerm.zero.maxVar (max NumTerm.zero.maxVar q.maxVar)) + 1
    refine v0BExWit cv n1 cTerm (halvingStepBody nTerm .zero .zero q (.var cv))
      (halvingStepBody nTerm .zero .zero q cTerm)
      (halvingStepBody_shape (updateEnv NumTerm.var cv cTerm) NumTerm.var nTerm nTerm
        .zero .zero .zero .zero q q (.var cv) cTerm
        (fun ρ L _ => by rw [evalSub_upd1_fresh cv (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
        (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        (fun ρ L _ => by rw [evalSub_upd1_fresh cv (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
        (fun ρ L _ => by
          have hc2 := evalSub_id_eq ρ L cTerm
          dsimp only [evalSub, NumTerm.evalLen] at hc2 ⊢; rw [updateEnv_same, hc2]))
      (v0W (.ax (.lt cTerm n1)) (by v0m) (by v0m))
      (.orR₁ _ _ (.andR _ _ (v0ATrue (.eq .zero .zero) rfl fun _ _ => rfl)
        (v0A1 (.eq mTerm cTerm) (.eq q (.add (.mul cTerm n1) cTerm)) rfl rfl fun _ _ h => by
          dsimp only [satArithAtomP, q, NumTerm.evalLen] at h ⊢; rw [h])))

/-- Forward step of `halvingForm`: `H(k, c, m)` and `(2m' = m ∨ 2m' + 1 = m)` imply `H(k + 1, c, m')`. -/
def v0_halving_step_fwd (H : Nat) (nTerm wTerm kTerm cTerm mTerm m2Term : NumTerm) :
    V0ExtProof [halvingForm H nTerm wTerm, .lt kTerm wTerm,
      .lt cTerm (.add nTerm .one), .lt mTerm (.add nTerm .one), .lt m2Term (.add nTerm .one),
      .mem (halvingIdx nTerm kTerm cTerm mTerm) H,
      .or (.eq (.add m2Term m2Term) mTerm) (.eq (.add (.add m2Term m2Term) .one) mTerm)]
      [.mem (halvingIdx nTerm (.add kTerm .one) cTerm m2Term) H] := by
  let n1 := NumTerm.add nTerm .one; let W := NumTerm.mul n1 n1; let k1 := NumTerm.add kTerm .one
  let p := NumTerm.add (.mul cTerm n1) mTerm; let q := NumTerm.add (.mul cTerm n1) m2Term
  let pV := max (max nTerm.maxVar wTerm.maxVar) (max k1.maxVar (max p.maxVar q.maxVar)) + 1
  let lhs := SigmaB0Form.mem (halvingIdx nTerm k1 cTerm m2Term) H
  let rhsRaw := SigmaB0Form.bEx pV W (.and (.mem (.add (.mul k1 W) (.var pV)) H)
    (halvingStepForm nTerm k1 (.var pV) q))
  refine v0Cut1 (.lt k1 (.add wTerm .one)) (v0A1 (.lt kTerm wTerm) (.lt k1 (.add wTerm .one))
    rfl rfl fun _ _ h => by dsimp only [satArithAtomP, k1, NumTerm.evalLen] at h ⊢; omega) ?_
  refine v0Cut1 (.lt p W) (v0A2 (.lt cTerm n1) (.lt mTerm n1) (.lt p W) rfl rfl rfl fun _ _ => pair_lt_sq) ?_
  refine v0Cut1 (.lt q W) (v0A2 (.lt cTerm n1) (.lt m2Term n1) (.lt q W) rfl rfl rfl fun _ _ => pair_lt_sq) ?_
  refine ldIffMPR lhs rhsRaw
    (v0W (v0_layeredDag_step (halvingDagSpec nTerm wTerm) H k1 q pV
      (by dsimp +zetaDelta only [halvingDagSpec]; omega))
      (by dsimp only [halvingForm, halvingDagSpec]; v0m)
      (by dsimp only [lhs, rhsRaw, halvingIdx, halvingDagSpec, LayeredDagSpec.nodeIdx]; v0m)) ?_
  refine v0BExWit pV W p _
    (.and (.mem (.add (.mul k1 W) p) H) (halvingStepForm nTerm k1 p q))
    ⟨⟨rfl, fun ρ L _ => by
        have hk := evalSub_upd1_fresh pV (t := k1) (by dsimp +zetaDelta only []; omega) p ρ L
        have hW := evalSub_upd1_fresh pV (t := W)
          (by dsimp +zetaDelta only [NumTerm.maxVar]; omega) p ρ L
        have hk2 := evalSub_id_eq ρ L k1; have hW2 := evalSub_id_eq ρ L W; have hp2 := evalSub_id_eq ρ L p
        dsimp only [evalSub, NumTerm.evalLen] at hk hW hk2 hW2 hp2 ⊢
        rw [hk, hW, hk2, hW2, updateEnv_same, hp2]⟩,
      (halvingDagSpec nTerm .zero).step_shape [] (updateEnv NumTerm.var pV p) NumTerm.var
        k1 k1 (.var pV) p q q
        (fun y hy ρ L _ => congrArg (NumTerm.evalLen ρ L)
          (updateEnv_ne NumTerm.var p
            (by dsimp +zetaDelta only [halvingDagSpec, NumTerm.maxVar] at hy ⊢; omega)))
        (fun ρ L _ => by
          rw [evalSub_upd1_fresh pV (t := k1) (by dsimp +zetaDelta only []; omega) p ρ L,
              evalSub_id_eq])
        (fun ρ L _ => by
          have hp2 := evalSub_id_eq ρ L p
          dsimp only [evalSub, NumTerm.evalLen] at hp2 ⊢; rw [updateEnv_same, hp2])
        (fun ρ L _ => by
          rw [evalSub_upd1_fresh pV (t := q) (by dsimp +zetaDelta only []; omega) p ρ L,
              evalSub_id_eq])⟩
    (v0W (.ax (.lt p W)) (by v0m) (by v0m))
    (.andR _ _ (v0W (.ax (.mem (halvingIdx nTerm kTerm cTerm mTerm) H))
      (by v0m) (by dsimp only [halvingIdx, k1, W, p, n1]; v0m)) ?_)
  let cv := max nTerm.maxVar (max k1.maxVar (max p.maxVar q.maxVar)) + 1
  let baseC := NumTerm.mul cTerm n1
  refine v0BExWit cv n1 cTerm (halvingStepBody nTerm k1 p q (.var cv))
    (halvingStepBody nTerm k1 p q cTerm)
    (halvingStepBody_shape (updateEnv NumTerm.var cv cTerm) NumTerm.var nTerm nTerm
      k1 k1 p p q q (.var cv) cTerm
      (fun ρ L _ => by rw [evalSub_upd1_fresh cv (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
      (fun ρ L _ => by rw [evalSub_upd1_fresh cv (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
      (fun ρ L _ => by rw [evalSub_upd1_fresh cv (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
      (fun ρ L _ => by rw [evalSub_upd1_fresh cv (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
      (fun ρ L _ => by
        have hc2 := evalSub_id_eq ρ L cTerm
        dsimp only [evalSub, NumTerm.evalLen] at hc2 ⊢; rw [updateEnv_same, hc2]))
    (v0W (.ax (.lt cTerm n1)) (by v0m) (by v0m))
    (.orR₂ _ _ (.andR _ _
      (v0ATrue (.lt .zero k1) rfl fun _ _ => by dsimp only [satArithAtomP, k1, NumTerm.evalLen]; omega)
      (.andR _ _
        (v0ATrue (.le baseC p) rfl fun _ _ => by dsimp only [satArithAtomP, baseC, p, NumTerm.evalLen]; omega)
        (.andR _ _
          (v0A1 (.lt mTerm n1) (.lt p (.add baseC n1)) rfl rfl fun _ _ h => by
            dsimp only [satArithAtomP, baseC, p, NumTerm.evalLen] at h ⊢; omega)
          (.andR _ _
            (v0ATrue (.le baseC q) rfl fun _ _ => by dsimp only [satArithAtomP, baseC, q, NumTerm.evalLen]; omega)
            (.andR _ _
              (v0A1 (.lt m2Term n1) (.lt q (.add baseC n1)) rfl rfl fun _ _ h => by
                dsimp only [satArithAtomP, baseC, q, NumTerm.evalLen] at h ⊢; omega)
              (ldWL (Γ := [.or (.eq (.add m2Term m2Term) mTerm)
                  (.eq (.add (.add m2Term m2Term) .one) mTerm)])
                (.orL _ _
                  (.orR₁ _ _ (v0A1 (.eq (.add m2Term m2Term) mTerm) (.eq (.add q q) (.add baseC p))
                    rfl rfl fun _ _ h => by
                      dsimp only [satArithAtomP, baseC, p, q, NumTerm.evalLen] at h ⊢; omega))
                  (.orR₂ _ _ (v0A1 (.eq (.add (.add m2Term m2Term) .one) mTerm)
                    (.eq (.add (.add q q) .one) (.add baseC p)) rfl rfl fun _ _ h => by
                      dsimp only [satArithAtomP, baseC, p, q, NumTerm.evalLen] at h ⊢; omega)))
                (by v0m))))))))

private def v0_halving_step_elim {Γ Δ : List SigmaB0Form} (H : Nat)
    (nTerm wTerm kTerm cTerm m2Term : NumTerm) (bound : Nat)
    (hH : halvingForm H nTerm wTerm ∈ Γ) (hk : .lt kTerm wTerm ∈ Γ)
    (hc : .lt cTerm (.add nTerm .one) ∈ Γ) (hm2 : .lt m2Term (.add nTerm .one) ∈ Γ)
    (hmem : .mem (halvingIdx nTerm (.add kTerm .one) cTerm m2Term) H ∈ Γ)
    (hbody : ∀ m : Nat, bound < m →
      V0ExtProof (.lt (.var m) (.add nTerm .one) ::
        .mem (halvingIdx nTerm kTerm cTerm (.var m)) H ::
        .or (.eq (.add m2Term m2Term) (.var m)) (.eq (.add (.add m2Term m2Term) .one) (.var m)) :: Γ) Δ) :
    V0ExtProof Γ Δ := by
  let n1 := NumTerm.add nTerm .one; let W := NumTerm.mul n1 n1
  let k1 := NumTerm.add kTerm .one; let q := NumTerm.add (.mul cTerm n1) m2Term
  let pV := max bound (max (max nTerm.maxVar wTerm.maxVar) (max k1.maxVar q.maxVar)) + 1
  let lhs := SigmaB0Form.mem (halvingIdx nTerm k1 cTerm m2Term) H
  let rhs := SigmaB0Form.bEx pV W (.and (.mem (.add (.mul k1 W) (.var pV)) H)
    (halvingStepForm nTerm k1 (.var pV) q))
  refine v0Cut1 (.lt k1 (.add wTerm .one)) (v0A1 (.lt kTerm wTerm) (.lt k1 (.add wTerm .one)) rfl rfl
    (fun _ _ h => by dsimp only [satArithAtomP, k1, NumTerm.evalLen] at h ⊢; omega) hk (by v0m)) ?_
  refine v0Cut1 (.lt q W) (v0A2 (.lt cTerm n1) (.lt m2Term n1) (.lt q W) rfl rfl rfl
    (fun _ _ => pair_lt_sq) (v0InTail hc) (v0InTail hm2) (by v0m)) ?_
  refine v0Cut1 rhs
    (ldIffMP lhs rhs
      (v0W (v0_layeredDag_step (halvingDagSpec nTerm wTerm) H k1 q pV
        (by dsimp +zetaDelta only [halvingDagSpec]; omega))
        (fun ψ hψ => by
          rcases List.mem_cons.mp hψ with rfl | h1
          · exact v0InTail (v0InTail hH)
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact v0InTail v0InHead
            · rcases List.mem_singleton.mp h2 with rfl; exact v0InHead)
        (by dsimp only [lhs, rhs, halvingIdx, halvingDagSpec, LayeredDagSpec.nodeIdx]; v0m))
      (v0W (.ax lhs) (fun ψ hψ => by
        rcases List.mem_singleton.mp hψ with rfl; exact v0InTail (v0InTail hmem)) (by v0m))) ?_
  refine ldBExElimBnd pV W _ pV
    (fun p => .and (.mem (.add (.mul k1 W) (.var p)) H) (halvingStepForm nTerm k1 (.var p) q))
    (fun p _ => ⟨⟨rfl, fun ρ L _ => by
        have hk' := evalSub_upd1_fresh pV (t := k1) (by dsimp +zetaDelta only []; omega) (.var p) ρ L
        have hW := evalSub_upd1_fresh pV (t := W)
          (by dsimp +zetaDelta only [NumTerm.maxVar]; omega) (.var p) ρ L
        have hk2 := evalSub_id_eq ρ L k1; have hW2 := evalSub_id_eq ρ L W
        dsimp only [evalSub, NumTerm.evalLen] at hk' hW hk2 hW2 ⊢
        rw [hk', hW, hk2, hW2, updateEnv_same]; rfl⟩,
      (halvingDagSpec nTerm .zero).step_shape [] (updateEnv NumTerm.var pV (.var p)) NumTerm.var
        k1 k1 (.var pV) (.var p) q q
        (fun y hy ρ L _ => congrArg (NumTerm.evalLen ρ L)
          (updateEnv_ne NumTerm.var (.var p)
            (by dsimp +zetaDelta only [halvingDagSpec, NumTerm.maxVar] at hy ⊢; omega)))
        (fun ρ L _ => by
          rw [evalSub_upd1_fresh pV (t := k1) (by dsimp +zetaDelta only []; omega) (.var p) ρ L,
              evalSub_id_eq])
        (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)
        (fun ρ L _ => by
          rw [evalSub_upd1_fresh pV (t := q) (by dsimp +zetaDelta only []; omega) (.var p) ρ L,
              evalSub_id_eq])⟩)
    fun p hp => v0SwapL _ _ (v0AndL _ _ ?_)
  let cv := max nTerm.maxVar (max k1.maxVar (max (NumTerm.var p).maxVar q.maxVar)) + 1
  refine v0SwapL _ _ (ldBExElimBnd cv n1 (halvingStepBody nTerm k1 (.var p) q (.var cv)) (max p cv)
    (fun c' => halvingStepBody nTerm k1 (.var p) q (.var c'))
    (fun c' _ => halvingStepBody_shape (updateEnv NumTerm.var cv (.var c')) NumTerm.var nTerm nTerm
      k1 k1 (.var p) (.var p) q q (.var cv) (.var c')
      (fun ρ L _ => by rw [evalSub_upd1_fresh cv (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
      (fun ρ L _ => by rw [evalSub_upd1_fresh cv (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
      (fun _ _ _ => by
        dsimp only [evalSub, NumTerm.evalLen]
        rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [NumTerm.maxVar]; omega)]; rfl)
      (fun ρ L _ => by rw [evalSub_upd1_fresh cv (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
      (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl))
    fun c' hc' => v0SwapL _ _ (.orL _ _ (v0AndL _ _ ?_)
      (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _
        (v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_)))))))))))
  · exact v0ABot1 (.eq k1 .zero) rfl fun _ _ h => by dsimp only [satArithAtomP, k1, NumTerm.evalLen] at h; omega
  · have hm2G : .lt m2Term n1 ∈
        .lt q (.add (.mul (.var c') n1) n1) ::
        .or (.eq (.add q q) (.add (.mul (.var c') n1) (.var p)))
            (.eq (.add (.add q q) .one) (.add (.mul (.var c') n1) (.var p))) ::
        .le (.mul (.var c') n1) q :: .lt (.var p) (.add (.mul (.var c') n1) n1) ::
        .le (.mul (.var c') n1) (.var p) :: .lt .zero k1 :: .lt (.var c') n1 ::
        .mem (.add (.mul k1 W) (.var p)) H :: .lt (.var p) W :: .lt q W :: .lt k1 (.add wTerm .one) :: Γ :=
      v0InTail (v0InTail (v0InTail (v0InTail (v0InTail (v0InTail (v0InTail (v0InTail (v0InTail
        (v0InTail (v0InTail hm2))))))))))
    refine v0Cut1 (.eq (.var c') cTerm)
      (v0A3 (.le (.mul (.var c') n1) q) (.lt q (.add (.mul (.var c') n1) n1)) (.lt m2Term n1)
        (.eq (.var c') cTerm) rfl rfl rfl rfl (fun _ _ h1 h2 h3 => quo_eq_of_band h3 h1 h2)
        (by v0m) (by v0m) hm2G (by v0m)) ?_
    refine v0SubElim (.mul cTerm n1) (.var p) (max bound c')
      (v0A2 (.le (.mul (.var c') n1) (.var p)) (.eq (.var c') cTerm) (.le (.mul cTerm n1) (.var p))
        rfl rfl rfl fun _ _ h1 h2 => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; rw [← h2]; exact h1)
      fun m hm => ?_
    refine v0Cut1 (.lt (.var m) n1)
      (v0A3 (.eq (.var p) (.add (.mul cTerm n1) (.var m)))
        (.lt (.var p) (.add (.mul (.var c') n1) n1)) (.eq (.var c') cTerm) (.lt (.var m) n1)
        rfl rfl rfl rfl fun _ _ h1 h2 h3 => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢; rw [h3, h1] at h2; omega) ?_
    refine v0Cut1 (.mem (halvingIdx nTerm kTerm cTerm (.var m)) H)
      (v0MemTransfer H (.add (.mul k1 W) (.var p)) (halvingIdx nTerm kTerm cTerm (.var m))
        (v0A1 (.eq (.var p) (.add (.mul cTerm n1) (.var m)))
          (.eq (.add (.mul k1 W) (.var p)) (halvingIdx nTerm kTerm cTerm (.var m))) rfl rfl
          fun _ _ h1 => by dsimp only [satArithAtomP, halvingIdx, k1, W, n1, NumTerm.evalLen] at h1 ⊢; rw [h1])
        (v0W (.ax (.mem (.add (.mul k1 W) (.var p)) H)) (by v0m) (by v0m))) ?_
    refine v0Cut1 (.or (.eq (.add m2Term m2Term) (.var m)) (.eq (.add (.add m2Term m2Term) .one) (.var m)))
      (ldWL (Γ := [.or (.eq (.add q q) (.add (.mul (.var c') n1) (.var p)))
          (.eq (.add (.add q q) .one) (.add (.mul (.var c') n1) (.var p))),
        .eq (.var p) (.add (.mul cTerm n1) (.var m)), .eq (.var c') cTerm])
        (.orL _ _
          (.orR₁ _ _ (v0A3 (.eq (.add q q) (.add (.mul (.var c') n1) (.var p)))
            (.eq (.var p) (.add (.mul cTerm n1) (.var m))) (.eq (.var c') cTerm)
            (.eq (.add m2Term m2Term) (.var m)) rfl rfl rfl rfl fun _ _ h1 h2 h3 => by
              dsimp only [satArithAtomP, q, NumTerm.evalLen] at h1 h2 h3 ⊢; rw [h3, h2] at h1; omega))
          (.orR₂ _ _ (v0A3 (.eq (.add (.add q q) .one) (.add (.mul (.var c') n1) (.var p)))
            (.eq (.var p) (.add (.mul cTerm n1) (.var m))) (.eq (.var c') cTerm)
            (.eq (.add (.add m2Term m2Term) .one) (.var m)) rfl rfl rfl rfl fun _ _ h1 h2 h3 => by
              dsimp only [satArithAtomP, q, NumTerm.evalLen] at h1 h2 h3 ⊢; rw [h3, h2] at h1; omega)))
        (by v0m)) ?_
    exact ldWL (hbody m (by omega)) fun ψ hψ => by
      rcases List.mem_cons.mp hψ with rfl | h1
      · exact v0InTail (v0InTail v0InHead)
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact v0InTail v0InHead
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact v0InHead
          · repeat exact v0InTail (v0InTail (v0InTail (v0InTail (v0InTail (v0InTail (v0InTail
              (v0InTail (v0InTail (v0InTail (v0InTail (v0InTail (v0InTail (v0InTail
                (v0InTail (v0InTail (v0InTail h3))))))))))))))))


private theorem halvingIdx_evalSub (s₁ s₂ : Nat → NumTerm)
    (n₁ n₂ k₁ k₂ c₁ c₂ m₁ m₂ : NumTerm) (ρ L : Nat → Nat)
    (hn : evalSub s₁ ρ L n₁ = evalSub s₂ ρ L n₂) (hk : evalSub s₁ ρ L k₁ = evalSub s₂ ρ L k₂)
    (hc : evalSub s₁ ρ L c₁ = evalSub s₂ ρ L c₂) (hm : evalSub s₁ ρ L m₁ = evalSub s₂ ρ L m₂) :
    evalSub s₁ ρ L (halvingIdx n₁ k₁ c₁ m₁) = evalSub s₂ ρ L (halvingIdx n₂ k₂ c₂ m₂) := by
  dsimp only [halvingIdx]; simp only [evalSub_add_eq, evalSub_mul_eq, evalSub_one_eq, hn, hk, hc, hm]

private theorem halvingIdx_maxVar (n k c m : NumTerm) :
    (halvingIdx n k c m).maxVar ≤ max n.maxVar (max k.maxVar (max c.maxVar m.maxVar)) := by
  dsimp only [halvingIdx, NumTerm.maxVar]; omega

private def halvingExAtForm (H : Nat) (nTerm kTerm cTerm : NumTerm) : SigmaB0Form :=
  let mv := max nTerm.maxVar (max kTerm.maxVar cTerm.maxVar) + 1
  .bEx mv (.add nTerm .one) (.mem (halvingIdx nTerm kTerm cTerm (.var mv)) H)

private theorem halvingExAtForm_maxVar (H : Nat) (nTerm kTerm cTerm : NumTerm) :
    (halvingExAtForm H nTerm kTerm cTerm).maxVar ≤
      max nTerm.maxVar (max kTerm.maxVar cTerm.maxVar) + 1 := by
  let mv := max nTerm.maxVar (max kTerm.maxVar cTerm.maxVar) + 1
  change (SigmaB0Form.bEx mv (.add nTerm .one) (.mem (halvingIdx nTerm kTerm cTerm (.var mv)) H)).maxVar ≤ mv
  have h := halvingIdx_maxVar nTerm kTerm cTerm (.var mv)
  dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar] at h ⊢; omega

private def halvingUniqAtForm (H : Nat) (nTerm kTerm cTerm : NumTerm) : SigmaB0Form :=
  let m1 := max nTerm.maxVar (max kTerm.maxVar cTerm.maxVar) + 1
  let m2 := m1 + 1; let n1 := NumTerm.add nTerm .one
  .bAll m1 n1 (.bAll m2 n1 (.imp (.mem (halvingIdx nTerm kTerm cTerm (.var m1)) H)
    (.imp (.mem (halvingIdx nTerm kTerm cTerm (.var m2)) H) (.eq (.var m1) (.var m2)))))

private theorem halvingUniqAtForm_maxVar (H : Nat) (nTerm kTerm cTerm : NumTerm) :
    (halvingUniqAtForm H nTerm kTerm cTerm).maxVar ≤
      max nTerm.maxVar (max kTerm.maxVar cTerm.maxVar) + 2 := by
  let m1 := max nTerm.maxVar (max kTerm.maxVar cTerm.maxVar) + 1
  let m2 := m1 + 1; let n1 := NumTerm.add nTerm .one
  change (SigmaB0Form.bAll m1 n1 (.bAll m2 n1 (.imp (.mem (halvingIdx nTerm kTerm cTerm (.var m1)) H)
    (.imp (.mem (halvingIdx nTerm kTerm cTerm (.var m2)) H) (.eq (.var m1) (.var m2)))))).maxVar ≤ m1 + 1
  have h1 := halvingIdx_maxVar nTerm kTerm cTerm (.var m1)
  have h2 := halvingIdx_maxVar nTerm kTerm cTerm (.var m2)
  have hn1 : n1.maxVar = nTerm.maxVar := by dsimp only [n1, NumTerm.maxVar]; omega
  dsimp only [SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar] at h1 h2 ⊢
  rw [hn1]; dsimp only [m2, m1] at h1 h2 ⊢; omega

private theorem halvingExUniq_shape {D : List SigmaB0Form} (H : Nat) (s₁ s₂ : Nat → NumTerm)
    (n₁ n₂ k₁ k₂ c₁ c₂ : NumTerm)
    (hn : ∀ ρ L, satArithList D ρ L → evalSub s₁ ρ L n₁ = evalSub s₂ ρ L n₂)
    (hk : ∀ ρ L, satArithList D ρ L → evalSub s₁ ρ L k₁ = evalSub s₂ ρ L k₂)
    (hc : ∀ ρ L, satArithList D ρ L → evalSub s₁ ρ L c₁ = evalSub s₂ ρ L c₂) :
    SameArithShapeEnv D s₁ s₂
      (.and (halvingExAtForm H n₁ k₁ c₁) (halvingUniqAtForm H n₁ k₁ c₁))
      (.and (halvingExAtForm H n₂ k₂ c₂) (halvingUniqAtForm H n₂ k₂ c₂)) := by
  refine ⟨?_, ?_⟩
  · dsimp only [halvingExAtForm]
    let m1a := max n₁.maxVar (max k₁.maxVar c₁.maxVar) + 1
    let m1b := max n₂.maxVar (max k₂.maxVar c₂.maxVar) + 1
    refine ⟨fun ρ L hD => by simp only [evalSub_add_eq, evalSub_one_eq, hn ρ L hD],
      fun sm => ⟨rfl, fun ρ L hD => ?_⟩⟩
    exact halvingIdx_evalSub _ _ _ _ _ _ _ _ _ _ ρ L
      (by rw [evalSub_upd1_congr s₁ m1a sm n₁ (by dsimp +zetaDelta only []; omega),
              evalSub_upd1_congr s₂ m1b sm n₂ (by dsimp +zetaDelta only []; omega)]; exact hn ρ L hD)
      (by rw [evalSub_upd1_congr s₁ m1a sm k₁ (by dsimp +zetaDelta only []; omega),
              evalSub_upd1_congr s₂ m1b sm k₂ (by dsimp +zetaDelta only []; omega)]; exact hk ρ L hD)
      (by rw [evalSub_upd1_congr s₁ m1a sm c₁ (by dsimp +zetaDelta only []; omega),
              evalSub_upd1_congr s₂ m1b sm c₂ (by dsimp +zetaDelta only []; omega)]; exact hc ρ L hD)
      (by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])
  · dsimp only [halvingUniqAtForm]
    let m1a := max n₁.maxVar (max k₁.maxVar c₁.maxVar) + 1
    let m1b := max n₂.maxVar (max k₂.maxVar c₂.maxVar) + 1
    refine ⟨fun ρ L hD => by simp only [evalSub_add_eq, evalSub_one_eq, hn ρ L hD], fun u1 => ?_⟩
    refine ⟨fun ρ L hD => by
      simp only [evalSub_add_eq, evalSub_one_eq]
      rw [evalSub_upd1_congr s₁ m1a u1 n₁ (by dsimp +zetaDelta only []; omega),
          evalSub_upd1_congr s₂ m1b u1 n₂ (by dsimp +zetaDelta only []; omega), hn ρ L hD], fun u2 => ?_⟩
    set e1 := updateEnv (updateEnv s₁ m1a u1) (m1a + 1) u2
    set e2 := updateEnv (updateEnv s₂ m1b u1) (m1b + 1) u2
    have hne : ∀ ρ L, satArithList D ρ L → evalSub e1 ρ L n₁ = evalSub e2 ρ L n₂ := fun ρ L hD => by
      rw [evalSub_upd1_congr _ (m1a + 1) u2 n₁ (by dsimp +zetaDelta only []; omega),
          evalSub_upd1_congr s₁ m1a u1 n₁ (by dsimp +zetaDelta only []; omega),
          evalSub_upd1_congr _ (m1b + 1) u2 n₂ (by dsimp +zetaDelta only []; omega),
          evalSub_upd1_congr s₂ m1b u1 n₂ (by dsimp +zetaDelta only []; omega)]; exact hn ρ L hD
    have hke : ∀ ρ L, satArithList D ρ L → evalSub e1 ρ L k₁ = evalSub e2 ρ L k₂ := fun ρ L hD => by
      rw [evalSub_upd1_congr _ (m1a + 1) u2 k₁ (by dsimp +zetaDelta only []; omega),
          evalSub_upd1_congr s₁ m1a u1 k₁ (by dsimp +zetaDelta only []; omega),
          evalSub_upd1_congr _ (m1b + 1) u2 k₂ (by dsimp +zetaDelta only []; omega),
          evalSub_upd1_congr s₂ m1b u1 k₂ (by dsimp +zetaDelta only []; omega)]; exact hk ρ L hD
    have hce : ∀ ρ L, satArithList D ρ L → evalSub e1 ρ L c₁ = evalSub e2 ρ L c₂ := fun ρ L hD => by
      rw [evalSub_upd1_congr _ (m1a + 1) u2 c₁ (by dsimp +zetaDelta only []; omega),
          evalSub_upd1_congr s₁ m1a u1 c₁ (by dsimp +zetaDelta only []; omega),
          evalSub_upd1_congr _ (m1b + 1) u2 c₂ (by dsimp +zetaDelta only []; omega),
          evalSub_upd1_congr s₂ m1b u1 c₂ (by dsimp +zetaDelta only []; omega)]; exact hc ρ L hD
    have hu1 : ∀ ρ L, evalSub e1 ρ L (.var m1a) = evalSub e2 ρ L (.var m1b) := fun ρ L => by
      dsimp only [e1, e2, evalSub, NumTerm.evalLen]
      simp only [updateEnv_same, updateEnv_ne _ _ (show m1a ≠ m1a + 1 by omega),
        updateEnv_ne _ _ (show m1b ≠ m1b + 1 by omega)]
    have hu2 : ∀ ρ L, evalSub e1 ρ L (.var (m1a + 1)) = evalSub e2 ρ L (.var (m1b + 1)) := fun ρ L => by
      dsimp only [e1, e2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
    exact sameShape_imp ⟨rfl, fun ρ L hD => halvingIdx_evalSub _ _ _ _ _ _ _ _ _ _ ρ L
        (hne ρ L hD) (hke ρ L hD) (hce ρ L hD) (hu1 ρ L)⟩
      (sameShape_imp ⟨rfl, fun ρ L hD => halvingIdx_evalSub _ _ _ _ _ _ _ _ _ _ ρ L
          (hne ρ L hD) (hke ρ L hD) (hce ρ L hD) (hu2 ρ L)⟩
        (fun ρ L _ => by rw [hu1 ρ L, hu2 ρ L]))

private def halvingInvPred (H : Nat) (nTerm wTerm cTerm : NumTerm) : TermPredForm where
  boundVar := max nTerm.maxVar (max wTerm.maxVar cTerm.maxVar) + 2
  pred kTerm := .imp (.le kTerm wTerm)
    (.and (halvingExAtForm H nTerm kTerm cTerm) (halvingUniqAtForm H nTerm kTerm cTerm))
  pred_maxVar kTerm := by
    have h1 := halvingExAtForm_maxVar H nTerm kTerm cTerm
    have h2 := halvingUniqAtForm_maxVar H nTerm kTerm cTerm
    dsimp only [SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar]; omega
  pred_shape D s₁ s₂ t₁ t₂ hf ht := by
    have hn : ∀ ρ L, satArithList D ρ L → evalSub s₁ ρ L nTerm = evalSub s₂ ρ L nTerm :=
      fun ρ L hD => evalSub_maxVar_ld s₁ s₂ ρ L nTerm fun y hy => hf y (by omega) ρ L hD
    have hw : ∀ ρ L, satArithList D ρ L → evalSub s₁ ρ L wTerm = evalSub s₂ ρ L wTerm :=
      fun ρ L hD => evalSub_maxVar_ld s₁ s₂ ρ L wTerm fun y hy => hf y (by omega) ρ L hD
    have hc : ∀ ρ L, satArithList D ρ L → evalSub s₁ ρ L cTerm = evalSub s₂ ρ L cTerm :=
      fun ρ L hD => evalSub_maxVar_ld s₁ s₂ ρ L cTerm fun y hy => hf y (by omega) ρ L hD
    exact sameShape_imp (fun ρ L hD => by rw [ht ρ L hD, hw ρ L hD])
      (halvingExUniq_shape H s₁ s₂ nTerm nTerm t₁ t₂ cTerm cTerm hn ht hc)

private def v0_halving_use_uniq (H : Nat) (nTerm kTerm cTerm aTerm bTerm : NumTerm) :
    V0ExtProof [halvingUniqAtForm H nTerm kTerm cTerm,
      .lt aTerm (.add nTerm .one), .lt bTerm (.add nTerm .one),
      .mem (halvingIdx nTerm kTerm cTerm aTerm) H, .mem (halvingIdx nTerm kTerm cTerm bTerm) H]
      [.eq aTerm bTerm] := by
  let n1 := NumTerm.add nTerm .one
  let m1 := max nTerm.maxVar (max kTerm.maxVar cTerm.maxVar) + 1; let m2 := m1 + 1
  let mf := max m2 (max aTerm.maxVar bTerm.maxVar) + 1
  let midBody := SigmaB0Form.imp (.mem (halvingIdx nTerm kTerm cTerm aTerm) H)
    (.imp (.mem (halvingIdx nTerm kTerm cTerm (.var mf)) H) (.eq aTerm (.var mf)))
  let goal := SigmaB0Form.imp (.mem (halvingIdx nTerm kTerm cTerm aTerm) H)
    (.imp (.mem (halvingIdx nTerm kTerm cTerm bTerm) H) (.eq aTerm bTerm))
  refine v0BAllUse m1 n1 aTerm
    (.bAll m2 n1 (.imp (.mem (halvingIdx nTerm kTerm cTerm (.var m1)) H)
      (.imp (.mem (halvingIdx nTerm kTerm cTerm (.var m2)) H) (.eq (.var m1) (.var m2)))))
    (.bAll mf n1 midBody) ?_ (v0W (.ax (.lt aTerm n1)) (by v0m) (by v0m)) ?_
  · refine ⟨fun ρ L _ => by
      simp only [n1, evalSub_add_eq, evalSub_one_eq,
        evalSub_upd1_fresh m1 (t := nTerm) (by dsimp +zetaDelta only []; omega) aTerm ρ L, evalSub_id_eq],
      fun u2 => ?_⟩
    set s1 := updateEnv (updateEnv NumTerm.var m1 aTerm) m2 u2; set s2 := updateEnv NumTerm.var mf u2
    have hn : ∀ ρ L, evalSub s1 ρ L nTerm = evalSub s2 ρ L nTerm := fun ρ L => by
      rw [evalSub_upd2_fresh_id m1 m2 (by dsimp +zetaDelta only []; omega)
            (by dsimp +zetaDelta only []; omega),
          evalSub_upd1_fresh mf (by dsimp +zetaDelta only []; omega)]
    have hk : ∀ ρ L, evalSub s1 ρ L kTerm = evalSub s2 ρ L kTerm := fun ρ L => by
      rw [evalSub_upd2_fresh_id m1 m2 (by dsimp +zetaDelta only []; omega)
            (by dsimp +zetaDelta only []; omega),
          evalSub_upd1_fresh mf (by dsimp +zetaDelta only []; omega)]
    have hc : ∀ ρ L, evalSub s1 ρ L cTerm = evalSub s2 ρ L cTerm := fun ρ L => by
      rw [evalSub_upd2_fresh_id m1 m2 (by dsimp +zetaDelta only []; omega)
            (by dsimp +zetaDelta only []; omega),
          evalSub_upd1_fresh mf (by dsimp +zetaDelta only []; omega)]
    have ha : ∀ ρ L, evalSub s1 ρ L (.var m1) = evalSub s2 ρ L aTerm := fun ρ L => by
      rw [evalSub_upd1_fresh mf (t := aTerm) (by dsimp +zetaDelta only []; omega)]
      dsimp only [s1, evalSub, NumTerm.evalLen]
      rw [updateEnv_ne _ _ (show m1 ≠ m2 by dsimp +zetaDelta only []; omega), updateEnv_same]
    have hu : ∀ ρ L, evalSub s1 ρ L (.var m2) = evalSub s2 ρ L (.var mf) := fun ρ L => by
      dsimp only [s1, s2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
    exact sameShape_imp ⟨rfl, fun ρ L _ => halvingIdx_evalSub _ _ _ _ _ _ _ _ _ _ ρ L
        (hn ρ L) (hk ρ L) (hc ρ L) (ha ρ L)⟩
      (sameShape_imp ⟨rfl, fun ρ L _ => halvingIdx_evalSub _ _ _ _ _ _ _ _ _ _ ρ L
          (hn ρ L) (hk ρ L) (hc ρ L) (hu ρ L)⟩
        (fun ρ L _ => by rw [ha ρ L, hu ρ L]))
  · refine v0BAllUse mf n1 bTerm midBody goal ?_ (v0W (.ax (.lt bTerm n1)) (by v0m) (by v0m)) ?_
    · set s1 := updateEnv NumTerm.var mf bTerm
      have hn : ∀ ρ L, evalSub s1 ρ L nTerm = evalSub NumTerm.var ρ L nTerm := fun ρ L => by
        rw [evalSub_upd1_fresh mf (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
      have hk : ∀ ρ L, evalSub s1 ρ L kTerm = evalSub NumTerm.var ρ L kTerm := fun ρ L => by
        rw [evalSub_upd1_fresh mf (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
      have hc : ∀ ρ L, evalSub s1 ρ L cTerm = evalSub NumTerm.var ρ L cTerm := fun ρ L => by
        rw [evalSub_upd1_fresh mf (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
      have ha : ∀ ρ L, evalSub s1 ρ L aTerm = evalSub NumTerm.var ρ L aTerm := fun ρ L => by
        rw [evalSub_upd1_fresh mf (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
      have hb : ∀ ρ L, evalSub s1 ρ L (.var mf) = evalSub NumTerm.var ρ L bTerm := fun ρ L => by
        rw [evalSub_id_eq]; dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]
      exact sameShape_imp ⟨rfl, fun ρ L _ => halvingIdx_evalSub _ _ _ _ _ _ _ _ _ _ ρ L
          (hn ρ L) (hk ρ L) (hc ρ L) (ha ρ L)⟩
        (sameShape_imp ⟨rfl, fun ρ L _ => halvingIdx_evalSub _ _ _ _ _ _ _ _ _ _ ρ L
            (hn ρ L) (hk ρ L) (hc ρ L) (hb ρ L)⟩
          (fun ρ L _ => by rw [ha ρ L, hb ρ L]))
    · exact v0ImpElim (.mem (halvingIdx nTerm kTerm cTerm bTerm) H) (.eq aTerm bTerm)
        (v0ImpElim (.mem (halvingIdx nTerm kTerm cTerm aTerm) H) _
          (v0W (.ax goal) (by v0m) (by v0m))
          (v0W (.ax (.mem (halvingIdx nTerm kTerm cTerm aTerm) H)) (by v0m) (by v0m)))
        (v0W (.ax (.mem (halvingIdx nTerm kTerm cTerm bTerm) H)) (by v0m) (by v0m))

private def v0_half_det (a b m1 m2 : NumTerm) :
    V0ExtProof [.or (.eq (.add a a) m1) (.eq (.add (.add a a) .one) m1),
      .or (.eq (.add b b) m2) (.eq (.add (.add b b) .one) m2), .eq m1 m2] [.eq a b] := by
  refine .orL _ _ ?_ ?_
  · refine ldWL (Γ := [.or (.eq (.add b b) m2) (.eq (.add (.add b b) .one) m2),
      .eq (.add a a) m1, .eq m1 m2]) (.orL _ _ ?_ ?_) (by v0m)
    · exact v0A3 (.eq (.add a a) m1) (.eq (.add b b) m2) (.eq m1 m2) (.eq a b)
        rfl rfl rfl rfl fun _ _ h1 h2 h3 => by dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega
    · exact v0ABot3 (.eq (.add a a) m1) (.eq (.add (.add b b) .one) m2) (.eq m1 m2)
        rfl rfl rfl fun _ _ h1 h2 h3 => by dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega
  · refine ldWL (Γ := [.or (.eq (.add b b) m2) (.eq (.add (.add b b) .one) m2),
      .eq (.add (.add a a) .one) m1, .eq m1 m2]) (.orL _ _ ?_ ?_) (by v0m)
    · exact v0ABot3 (.eq (.add (.add a a) .one) m1) (.eq (.add b b) m2) (.eq m1 m2)
        rfl rfl rfl fun _ _ h1 h2 h3 => by dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega
    · exact v0A3 (.eq (.add (.add a a) .one) m1) (.eq (.add (.add b b) .one) m2) (.eq m1 m2) (.eq a b)
        rfl rfl rfl rfl fun _ _ h1 h2 h3 => by dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega

private def v0_halving_uniq_intro {Γ Δ : List SigmaB0Form} (H : Nat) (nTerm kTerm cTerm : NumTerm)
    (bound : Nat)
    (hbody : ∀ a b : Nat, bound < a → a < b →
      V0ExtProof (.mem (halvingIdx nTerm kTerm cTerm (.var b)) H ::
        .mem (halvingIdx nTerm kTerm cTerm (.var a)) H ::
        .lt (.var b) (.add nTerm .one) :: .lt (.var a) (.add nTerm .one) :: Γ) [.eq (.var a) (.var b)]) :
    V0ExtProof Γ (halvingUniqAtForm H nTerm kTerm cTerm :: Δ) := by
  let n1 := NumTerm.add nTerm .one
  let m1 := max nTerm.maxVar (max kTerm.maxVar cTerm.maxVar) + 1; let m2 := m1 + 1
  refine ldBAllIntroBnd m1 n1
    (.bAll m2 n1 (.imp (.mem (halvingIdx nTerm kTerm cTerm (.var m1)) H)
      (.imp (.mem (halvingIdx nTerm kTerm cTerm (.var m2)) H) (.eq (.var m1) (.var m2)))))
    (max bound m2)
    (fun a => .bAll m2 n1 (.imp (.mem (halvingIdx nTerm kTerm cTerm (.var a)) H)
      (.imp (.mem (halvingIdx nTerm kTerm cTerm (.var m2)) H) (.eq (.var a) (.var m2)))))
    (fun a ha => ⟨fun ρ L _ => by
        simp only [n1, evalSub_add_eq, evalSub_one_eq,
          evalSub_upd1_fresh m1 (t := nTerm) (by dsimp +zetaDelta only []; omega) (.var a) ρ L,
          evalSub_id_eq],
      fun u2 => by
        set s1 := updateEnv (updateEnv NumTerm.var m1 (.var a)) m2 u2; set s2 := updateEnv NumTerm.var m2 u2
        have hn : ∀ ρ L, evalSub s1 ρ L nTerm = evalSub s2 ρ L nTerm := fun ρ L => by
          rw [evalSub_upd2_fresh_id m1 m2 (by dsimp +zetaDelta only []; omega)
                (by dsimp +zetaDelta only []; omega),
              evalSub_upd1_fresh m2 (by dsimp +zetaDelta only []; omega)]
        have hk : ∀ ρ L, evalSub s1 ρ L kTerm = evalSub s2 ρ L kTerm := fun ρ L => by
          rw [evalSub_upd2_fresh_id m1 m2 (by dsimp +zetaDelta only []; omega)
                (by dsimp +zetaDelta only []; omega),
              evalSub_upd1_fresh m2 (by dsimp +zetaDelta only []; omega)]
        have hc : ∀ ρ L, evalSub s1 ρ L cTerm = evalSub s2 ρ L cTerm := fun ρ L => by
          rw [evalSub_upd2_fresh_id m1 m2 (by dsimp +zetaDelta only []; omega)
                (by dsimp +zetaDelta only []; omega),
              evalSub_upd1_fresh m2 (by dsimp +zetaDelta only []; omega)]
        have ha' : ∀ ρ L, evalSub s1 ρ L (.var m1) = evalSub s2 ρ L (.var a) := fun ρ L => by
          dsimp only [s1, s2, evalSub, NumTerm.evalLen]
          rw [updateEnv_ne _ _ (show m1 ≠ m2 by dsimp +zetaDelta only []; omega), updateEnv_same,
              updateEnv_ne _ _ (by omega)]
        have hu : ∀ ρ L, evalSub s1 ρ L (.var m2) = evalSub s2 ρ L (.var m2) := fun _ _ => by
          dsimp only [s1, s2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
        exact sameShape_imp ⟨rfl, fun ρ L _ => halvingIdx_evalSub _ _ _ _ _ _ _ _ _ _ ρ L
            (hn ρ L) (hk ρ L) (hc ρ L) (ha' ρ L)⟩
          (sameShape_imp ⟨rfl, fun ρ L _ => halvingIdx_evalSub _ _ _ _ _ _ _ _ _ _ ρ L
              (hn ρ L) (hk ρ L) (hc ρ L) (hu ρ L)⟩
            (fun ρ L _ => by rw [ha' ρ L, hu ρ L]))⟩)
    fun a ha => ldBAllIntroBnd m2 n1
      (.imp (.mem (halvingIdx nTerm kTerm cTerm (.var a)) H)
        (.imp (.mem (halvingIdx nTerm kTerm cTerm (.var m2)) H) (.eq (.var a) (.var m2))))
      a
      (fun b => .imp (.mem (halvingIdx nTerm kTerm cTerm (.var a)) H)
        (.imp (.mem (halvingIdx nTerm kTerm cTerm (.var b)) H) (.eq (.var a) (.var b))))
      (fun b _ => by
        set s1 := updateEnv NumTerm.var m2 (.var b)
        have hn : ∀ ρ L, evalSub s1 ρ L nTerm = evalSub NumTerm.var ρ L nTerm := fun ρ L => by
          rw [evalSub_upd1_fresh m2 (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
        have hk : ∀ ρ L, evalSub s1 ρ L kTerm = evalSub NumTerm.var ρ L kTerm := fun ρ L => by
          rw [evalSub_upd1_fresh m2 (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
        have hc : ∀ ρ L, evalSub s1 ρ L cTerm = evalSub NumTerm.var ρ L cTerm := fun ρ L => by
          rw [evalSub_upd1_fresh m2 (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
        have ha' : ∀ ρ L, evalSub s1 ρ L (.var a) = evalSub NumTerm.var ρ L (.var a) := fun _ _ => by
          dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by omega)]; rfl
        have hb' : ∀ ρ L, evalSub s1 ρ L (.var m2) = evalSub NumTerm.var ρ L (.var b) := fun _ _ => by
          dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl
        exact sameShape_imp ⟨rfl, fun ρ L _ => halvingIdx_evalSub _ _ _ _ _ _ _ _ _ _ ρ L
            (hn ρ L) (hk ρ L) (hc ρ L) (ha' ρ L)⟩
          (sameShape_imp ⟨rfl, fun ρ L _ => halvingIdx_evalSub _ _ _ _ _ _ _ _ _ _ ρ L
              (hn ρ L) (hk ρ L) (hc ρ L) (hb' ρ L)⟩
            (fun ρ L _ => by rw [ha' ρ L, hb' ρ L])))
      fun b hb => v0ImpR _ _ (v0ImpR _ _
        (v0W (hbody a b (by omega) hb) (fun _ h => h)
          (fun ψ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact List.mem_cons_self)))

/-- `V⁰` proves existence and uniqueness of `H(k, c, m)` at any `kTerm ≤ wTerm` and `cTerm ≤ nTerm`. -/
def v0_halving_inv (H : Nat) (nTerm wTerm kTerm cTerm : NumTerm) :
    V0ExtProof [halvingForm H nTerm wTerm, .lt cTerm (.add nTerm .one)]
      [(halvingInvPred H nTerm wTerm cTerm).pred kTerm] := by
  let n1 := NumTerm.add nTerm .one
  refine v0IndPred (halvingInvPred H nTerm wTerm cTerm)
    [halvingForm H nTerm wTerm, .lt cTerm n1] [] kTerm ?_ ?_
  · refine v0ImpR _ _ (.andR _ _ ?_ ?_)
    · let mv := max nTerm.maxVar (max NumTerm.zero.maxVar cTerm.maxVar) + 1
      refine v0Cut1 (.mem (halvingIdx nTerm .zero cTerm cTerm) H)
        (ldIffMPR _ _ (v0W (v0_halving_base H nTerm wTerm cTerm cTerm) (by v0m) (by v0m))
          (v0ATrue (.eq cTerm cTerm) rfl fun _ _ => rfl)) ?_
      exact v0BExWit mv n1 cTerm (.mem (halvingIdx nTerm .zero cTerm (.var mv)) H)
        (.mem (halvingIdx nTerm .zero cTerm cTerm) H)
        ⟨rfl, fun ρ L _ => halvingIdx_evalSub _ _ _ _ _ _ _ _ _ _ ρ L
          (by rw [evalSub_upd1_fresh mv (by dsimp +zetaDelta only []; omega), evalSub_id_eq]) rfl
          (by rw [evalSub_upd1_fresh mv (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
          (by rw [evalSub_id_eq]; dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same])⟩
        (v0W (.ax (.lt cTerm n1)) (by v0m) (by v0m))
        (v0W (.ax (.mem (halvingIdx nTerm .zero cTerm cTerm) H)) (by v0m) (by v0m))
    · refine v0_halving_uniq_intro H nTerm .zero cTerm 0 fun a b _ _ => ?_
      refine v0Cut1 (.eq (.var a) cTerm)
        (ldIffMP _ _ (v0W (v0_halving_base H nTerm wTerm cTerm (.var a)) (by v0m) (by v0m))
          (v0W (.ax (.mem (halvingIdx nTerm .zero cTerm (.var a)) H)) (by v0m) (by v0m))) ?_
      refine v0Cut1 (.eq (.var b) cTerm)
        (ldIffMP _ _ (v0W (v0_halving_base H nTerm wTerm cTerm (.var b)) (by v0m) (by v0m))
          (v0W (.ax (.mem (halvingIdx nTerm .zero cTerm (.var b)) H)) (by v0m) (by v0m))) ?_
      exact v0A2 (.eq (.var a) cTerm) (.eq (.var b) cTerm) (.eq (.var a) (.var b))
        rfl rfl rfl fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega
  · intro z hz; let z1 := NumTerm.add (.var z) .one
    refine v0ImpR _ _ ?_
    refine v0Cut1 (.lt (.var z) wTerm) (v0A1 (.le z1 wTerm) (.lt (.var z) wTerm) rfl rfl fun _ _ h => by
      dsimp only [satArithAtomP, z1, NumTerm.evalLen] at *; omega) ?_
    refine v0Cut1 (.le (.var z) wTerm) (v0A1 (.lt (.var z) wTerm) (.le (.var z) wTerm) rfl rfl fun _ _ h => by
      dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega) ?_
    refine v0Cut1 (.and (halvingExAtForm H nTerm (.var z) cTerm) (halvingUniqAtForm H nTerm (.var z) cTerm))
      (v0ImpElim (.le (.var z) wTerm) _
        (v0W (.ax ((halvingInvPred H nTerm wTerm cTerm).pred (.var z)))
          (by dsimp only [halvingInvPred]; v0m) (by dsimp only [halvingInvPred]; v0m))
        (v0W (.ax (.le (.var z) wTerm)) (by v0m) (by v0m))) ?_
    refine v0AndL _ _ (.andR _ _ ?_ ?_)
    · let mv0 := max nTerm.maxVar (max (NumTerm.var z).maxVar cTerm.maxVar) + 1
      let mv1 := max nTerm.maxVar (max z1.maxVar cTerm.maxVar) + 1
      refine ldBExElimBnd mv0 n1 (.mem (halvingIdx nTerm (.var z) cTerm (.var mv0)) H) mv1
        (fun m => .mem (halvingIdx nTerm (.var z) cTerm (.var m)) H)
        (fun m _ => ⟨rfl, fun ρ L _ => halvingIdx_evalSub _ _ _ _ _ _ _ _ _ _ ρ L
          (by rw [evalSub_upd1_fresh mv0 (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
          (by
            dsimp only [evalSub, NumTerm.evalLen]
            rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [NumTerm.maxVar]; omega)]; rfl)
          (by rw [evalSub_upd1_fresh mv0 (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
          (by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)⟩)
        fun m hm => ?_
      refine v0Cut1 _ (v0W (v0_div2_exists (.var m)) (by v0m) (by v0m)) ?_
      refine ldBExElimBnd ((NumTerm.var m).maxVar + 1) (.add (.var m) .one) _ (max mv1 (m + 1))
        (fun q => .or (.eq (.add (.var q) (.var q)) (.var m))
                      (.eq (.add (.add (.var q) (.var q)) .one) (.var m)))
        (fun q _ => ⟨fun _ _ _ => by
            dsimp only [evalSub, NumTerm.evalLen]
            rw [updateEnv_same, updateEnv_ne _ _ (by dsimp only [NumTerm.maxVar]; omega)]; rfl,
          fun _ _ _ => by
            dsimp only [evalSub, NumTerm.evalLen]
            rw [updateEnv_same, updateEnv_ne _ _ (by dsimp only [NumTerm.maxVar]; omega)]; rfl⟩)
        fun q _ => v0SwapL _ _ ?_
      refine v0Cut1 (.lt (.var q) n1) (v0A2 (.lt (.var q) (.add (.var m) .one)) (.lt (.var m) n1)
        (.lt (.var q) n1) rfl rfl rfl fun _ _ h1 h2 => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega) ?_
      exact v0BExWit mv1 n1 (.var q) (.mem (halvingIdx nTerm z1 cTerm (.var mv1)) H)
        (.mem (halvingIdx nTerm z1 cTerm (.var q)) H)
        ⟨rfl, fun ρ L _ => halvingIdx_evalSub _ _ _ _ _ _ _ _ _ _ ρ L
          (by rw [evalSub_upd1_fresh mv1 (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
          (by rw [evalSub_upd1_fresh mv1 (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
          (by rw [evalSub_upd1_fresh mv1 (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
          (by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)⟩
        (v0W (.ax (.lt (.var q) n1)) (by v0m) (by v0m))
        (v0W (v0_halving_step_fwd H nTerm wTerm (.var z) cTerm (.var m) (.var q)) (by v0m) (by v0m))
    · refine v0_halving_uniq_intro H nTerm z1 cTerm z fun a b _ hb => ?_
      refine v0_halving_step_elim H nTerm wTerm (.var z) cTerm (.var a) b
        (by v0m) (by v0m) (by v0m) (by v0m) (by v0m) fun m1 hm1 => ?_
      refine v0_halving_step_elim H nTerm wTerm (.var z) cTerm (.var b) m1
        (by v0m) (by v0m) (by v0m) (by v0m) (by v0m) fun m2 _ => ?_
      refine v0Cut1 (.eq (.var m1) (.var m2))
        (v0W (v0_halving_use_uniq H nTerm (.var z) cTerm (.var m1) (.var m2)) (by v0m) (by v0m)) ?_
      exact v0W (v0_half_det (.var a) (.var b) (.var m1) (.var m2)) (by v0m) (by v0m)

/-- Pure `Σ^B_0` formula asserting `∀ k ≤ w, ∀ c ≤ n, ∃! m ≤ n, H(k, c, m)`. -/
def halvingUniqueForm (H : Nat) (nTerm wTerm : NumTerm) : SigmaB0Form :=
  let kv := max nTerm.maxVar wTerm.maxVar + 4; let cv := kv + 1
  .bAll kv (.add wTerm .one) (.bAll cv (.add nTerm .one)
    (.and (halvingExAtForm H nTerm (.var kv) (.var cv))
      (halvingUniqAtForm H nTerm (.var kv) (.var cv))))

/-- `V⁰` proves uniform existence and uniqueness `halvingUniqueForm H nTerm wTerm` from
`halvingForm H nTerm wTerm`. -/
def v0_halving_unique (H : Nat) (nTerm wTerm : NumTerm) :
    V0ExtProof [halvingForm H nTerm wTerm] [halvingUniqueForm H nTerm wTerm] := by
  let kv := max nTerm.maxVar wTerm.maxVar + 4; let cv := kv + 1; let n1 := NumTerm.add nTerm .one
  refine ldBAllIntroBnd kv (.add wTerm .one)
    (.bAll cv n1 (.and (halvingExAtForm H nTerm (.var kv) (.var cv))
      (halvingUniqAtForm H nTerm (.var kv) (.var cv))))
    cv
    (fun k => .bAll cv n1 (.and (halvingExAtForm H nTerm (.var k) (.var cv))
      (halvingUniqAtForm H nTerm (.var k) (.var cv))))
    (fun k hk => ⟨fun ρ L _ => by
        simp only [n1, evalSub_add_eq, evalSub_one_eq,
          evalSub_upd1_fresh kv (t := nTerm) (by dsimp +zetaDelta only []; omega) (.var k) ρ L,
          evalSub_id_eq],
      fun sc => halvingExUniq_shape H (updateEnv (updateEnv NumTerm.var kv (.var k)) cv sc)
        (updateEnv NumTerm.var cv sc) nTerm nTerm (.var kv) (.var k) (.var cv) (.var cv)
        (fun ρ L _ => by
          rw [evalSub_upd2_fresh_id kv cv (by dsimp +zetaDelta only []; omega)
                (by dsimp +zetaDelta only []; omega),
              evalSub_upd1_fresh cv (by dsimp +zetaDelta only []; omega)])
        (fun _ _ _ => by
          dsimp only [evalSub, NumTerm.evalLen]
          rw [updateEnv_ne _ _ (show kv ≠ cv by dsimp +zetaDelta only []; omega), updateEnv_same,
              updateEnv_ne _ _ (Nat.ne_of_gt hk)])
        (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])⟩)
    fun k _ => ldBAllIntroBnd cv n1
      (.and (halvingExAtForm H nTerm (.var k) (.var cv)) (halvingUniqAtForm H nTerm (.var k) (.var cv)))
      k
      (fun c => .and (halvingExAtForm H nTerm (.var k) (.var c)) (halvingUniqAtForm H nTerm (.var k) (.var c)))
      (fun c _ => halvingExUniq_shape H (updateEnv NumTerm.var cv (.var c)) NumTerm.var
        nTerm nTerm (.var k) (.var k) (.var cv) (.var c)
        (fun ρ L _ => by rw [evalSub_upd1_fresh cv (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
        (fun _ _ _ => by
          dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by omega)]; rfl)
        (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl))
      fun c _ => ?_
  refine v0Cut1 (.le (.var k) wTerm) (v0A1 (.lt (.var k) (.add wTerm .one)) (.le (.var k) wTerm)
    rfl rfl fun _ _ h => by dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega) ?_
  exact v0ImpElim (.le (.var k) wTerm)
    (.and (halvingExAtForm H nTerm (.var k) (.var c)) (halvingUniqAtForm H nTerm (.var k) (.var c)))
    (v0W (v0_halving_inv H nTerm wTerm (.var k) (.var c))
      (by v0m) (by dsimp only [halvingInvPred]; v0m))
    (v0W (.ax (.le (.var k) wTerm)) (by v0m) (by v0m))

/-- `V⁰` proves determinism of `H`: `halvingForm H nTerm wTerm`, `k ≤ w`, `c ≤ n`, `a ≤ n`,
`b ≤ n`, `H(k, c, a)`, and `H(k, c, b)` imply `a = b`. -/
def v0_halving_det (H : Nat) (nTerm wTerm kTerm cTerm aTerm bTerm : NumTerm) :
    V0ExtProof [halvingForm H nTerm wTerm, .le kTerm wTerm, .lt cTerm (.add nTerm .one),
      .lt aTerm (.add nTerm .one), .lt bTerm (.add nTerm .one),
      .mem (halvingIdx nTerm kTerm cTerm aTerm) H, .mem (halvingIdx nTerm kTerm cTerm bTerm) H]
      [.eq aTerm bTerm] := by
  refine v0Cut1 (.and (halvingExAtForm H nTerm kTerm cTerm) (halvingUniqAtForm H nTerm kTerm cTerm))
    (v0ImpElim (.le kTerm wTerm) _
      (v0W (v0_halving_inv H nTerm wTerm kTerm cTerm)
        (by v0m) (by dsimp only [halvingInvPred]; v0m))
      (v0W (.ax (.le kTerm wTerm)) (by v0m) (by v0m))) ?_
  exact .andL₂ _ _ (v0W (v0_halving_use_uniq H nTerm kTerm cTerm aTerm bTerm) (by v0m) (by v0m))

/-- Standard-model characterization of `halvingForm`: every witness `w` satisfying
`halvingForm H nTerm wTerm` has `w[(k + 1) * (n + 1)² + (c * (n + 1) + m)] = decide (m = c / 2 ^ k)`
for all `0 ≤ k ≤ w` and `0 ≤ c, m ≤ n`. -/
theorem sat_halvingForm_lookup (H : Nat) (nTerm wTerm : NumTerm) (ρ : Nat → Nat) (σ : Nat → Word)
    (w : Word) (hHn : nTerm.hasStrVar H = false) (hHw : wTerm.hasStrVar H = false)
    (hsat : satSigmaB0 ρ (updateEnv σ H w) (halvingForm H nTerm wTerm) = true) :
    ∀ k ≤ wTerm.eval ρ σ, ∀ c ≤ nTerm.eval ρ σ, ∀ m ≤ nTerm.eval ρ σ,
      OracleCircuit.lookup w
        ((k + 1) * ((nTerm.eval ρ σ + 1) * (nTerm.eval ρ σ + 1)) +
          (c * (nTerm.eval ρ σ + 1) + m)) = decide (m = c / 2 ^ k) := by
  let n := nTerm.eval ρ σ
  let wv := wTerm.eval ρ σ
  let σ' := updateEnv σ H w
  let base := max (halvingForm H nTerm wTerm).maxVar (max nTerm.maxVar wTerm.maxVar) + 1
  let kv := base; let cv := base + 1; let mv := base + 2; let qv := base + 3
  have hn_eval : ∀ ρ', (∀ y < base, ρ' y = ρ y) → nTerm.eval ρ' σ' = n := fun ρ' hρ => by
    rw [numTerm_eval_updateStr_unused' H w ρ' σ nTerm hHn]
    exact evalSub_maxVar_ld (fun y => .var (ρ' y)) (fun y => .var (ρ y)) id
      (fun Y => (σ Y).length) nTerm fun y hy => hρ y (by dsimp only [base]; omega)
  have hw_eval : ∀ ρ', (∀ y < base, ρ' y = ρ y) → wTerm.eval ρ' σ' = wv := fun ρ' hρ => by
    rw [numTerm_eval_updateStr_unused' H w ρ' σ wTerm hHw]
    exact evalSub_maxVar_ld (fun y => .var (ρ' y)) (fun y => .var (ρ y)) id
      (fun Y => (σ Y).length) wTerm fun y hy => hρ y (by dsimp only [base]; omega)
  have hsat_env : ∀ ρ', (∀ y < base, ρ' y = ρ y) →
      satSigmaB0 ρ' σ' (halvingForm H nTerm wTerm) = true := fun ρ' hρ => by
    rw [satSigmaB0_congr_env σ' _ ρ' ρ fun y hy => hρ y (by dsimp only [base]; omega)]
    exact hsat
  have hexact : ∀ k ≤ wv, ∀ c ≤ n,
      OracleCircuit.lookup w ((k + 1) * ((n + 1) * (n + 1)) + (c * (n + 1) + c / 2 ^ k)) = true := by
    intro k; induction k with
    | zero =>
        intro _ c hc
        let ρ' := updateEnv ρ cv c
        have hfr : ∀ y < base, ρ' y = ρ y := fun y hy => updateEnv_ne _ _ (by dsimp only [cv]; omega)
        have ⟨δ, hδ, hok⟩ := v0ExtProof_sound (v0_halving_base H nTerm wTerm (.var cv) (.var cv))
          ρ' σ' fun γ hγ => by
            rcases List.mem_cons.mp hγ with rfl | h1
            · exact hsat_env ρ' hfr
            · rcases List.mem_cons.mp h1 with rfl | h2
              · simp only [satSigmaB0, decide_eq_true_eq]
                change ρ' cv < nTerm.eval ρ' σ' + 1
                dsimp only [ρ']; rw [updateEnv_same, hn_eval ρ' hfr]; omega
              · rcases List.mem_singleton.mp h2 with rfl
                simp only [satSigmaB0, decide_eq_true_eq]
                change ρ' cv < nTerm.eval ρ' σ' + 1
                dsimp only [ρ']; rw [updateEnv_same, hn_eval ρ' hfr]; omega
        rcases List.mem_singleton.mp hδ with rfl
        rw [satSigmaB0_iff] at hok
        have heq := beq_iff_eq.mp hok
        have hidx : (halvingIdx nTerm .zero (.var cv) (.var cv)).eval ρ' σ' =
            1 * ((n + 1) * (n + 1)) + (c * (n + 1) + c) := by
          show (0 + 1) * ((nTerm.eval ρ' σ' + 1) * (nTerm.eval ρ' σ' + 1)) +
            (ρ' cv * (nTerm.eval ρ' σ' + 1) + ρ' cv) = _
          dsimp only [ρ']; rw [updateEnv_same, hn_eval ρ' hfr]
        have hrhs : satSigmaB0 ρ' σ' (.eq (.var cv) (.var cv)) = true := by
          simp [satSigmaB0, NumTerm.eval, NumTerm.evalLen]
        rw [hrhs] at heq; dsimp only [satSigmaB0] at heq
        rw [hidx] at heq; dsimp only [σ'] at heq; rw [updateEnv_same] at heq
        simpa only [Nat.zero_add, Nat.pow_zero, Nat.div_one] using heq
    | succ k ih =>
        intro hk1 c hc
        let m0 := c / 2 ^ k; let q0 := m0 / 2
        have hm0 : m0 ≤ n := Nat.le_trans (Nat.div_le_self _ _) hc
        have hq0 : q0 ≤ n := Nat.le_trans (Nat.div_le_self _ _) hm0
        have hdiv : c / 2 ^ (k + 1) = q0 := by rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
        rw [hdiv]
        let ρ' := updateEnv (updateEnv (updateEnv (updateEnv ρ kv k) cv c) mv m0) qv q0
        have hfr : ∀ y < base, ρ' y = ρ y := fun y hy => by
          dsimp only [ρ']
          rw [updateEnv_ne _ _ (by dsimp only [qv]; omega),
              updateEnv_ne _ _ (by dsimp only [mv]; omega),
              updateEnv_ne _ _ (by dsimp only [cv]; omega),
              updateEnv_ne _ _ (by dsimp only [kv]; omega)]
        have hkv : ρ' kv = k := by
          dsimp only [ρ']
          rw [updateEnv_ne _ _ (by dsimp only [qv, kv]; omega),
              updateEnv_ne _ _ (by dsimp only [mv, kv]; omega),
              updateEnv_ne _ _ (by dsimp only [cv, kv]; omega), updateEnv_same]
        have hcv : ρ' cv = c := by
          dsimp only [ρ']
          rw [updateEnv_ne _ _ (by dsimp only [qv, cv]; omega),
              updateEnv_ne _ _ (by dsimp only [mv, cv]; omega), updateEnv_same]
        have hmv : ρ' mv = m0 := by
          dsimp only [ρ']; rw [updateEnv_ne _ _ (by dsimp only [qv, mv]; omega), updateEnv_same]
        have hqv : ρ' qv = q0 := updateEnv_same _ _ _
        have ⟨δ, hδ, hok⟩ := v0ExtProof_sound
          (v0_halving_step_fwd H nTerm wTerm (.var kv) (.var cv) (.var mv) (.var qv)) ρ' σ'
          fun γ hγ => by
            rcases List.mem_cons.mp hγ with rfl | h1; · exact hsat_env ρ' hfr
            rcases List.mem_cons.mp h1 with rfl | h2
            · simp only [satSigmaB0, decide_eq_true_eq]
              change ρ' kv < wTerm.eval ρ' σ'; rw [hkv, hw_eval ρ' hfr]; omega
            rcases List.mem_cons.mp h2 with rfl | h3
            · simp only [satSigmaB0, decide_eq_true_eq]
              change ρ' cv < nTerm.eval ρ' σ' + 1; rw [hcv, hn_eval ρ' hfr]; omega
            rcases List.mem_cons.mp h3 with rfl | h4
            · simp only [satSigmaB0, decide_eq_true_eq]
              change ρ' mv < nTerm.eval ρ' σ' + 1; rw [hmv, hn_eval ρ' hfr]; omega
            rcases List.mem_cons.mp h4 with rfl | h5
            · simp only [satSigmaB0, decide_eq_true_eq]
              change ρ' qv < nTerm.eval ρ' σ' + 1; rw [hqv, hn_eval ρ' hfr]; omega
            rcases List.mem_cons.mp h5 with rfl | h6
            · dsimp only [satSigmaB0]
              have hidx : (halvingIdx nTerm (.var kv) (.var cv) (.var mv)).eval ρ' σ' =
                  (k + 1) * ((n + 1) * (n + 1)) + (c * (n + 1) + m0) := by
                show (ρ' kv + 1) * ((nTerm.eval ρ' σ' + 1) * (nTerm.eval ρ' σ' + 1)) +
                  (ρ' cv * (nTerm.eval ρ' σ' + 1) + ρ' mv) = _
                rw [hkv, hcv, hmv, hn_eval ρ' hfr]
              rw [hidx]; dsimp only [σ']; rw [updateEnv_same]
              exact ih (by omega) c hc
            · rcases List.mem_singleton.mp h6 with rfl
              simp only [satSigmaB0, Bool.or_eq_true, decide_eq_true_eq]
              change (ρ' qv + ρ' qv = ρ' mv) ∨ (ρ' qv + ρ' qv + 1 = ρ' mv)
              rw [hqv, hmv]; dsimp only [q0]; omega
        rcases List.mem_singleton.mp hδ with rfl
        dsimp only [satSigmaB0] at hok
        have hidx : (halvingIdx nTerm (.add (.var kv) .one) (.var cv) (.var qv)).eval ρ' σ' =
            (k + 1 + 1) * ((n + 1) * (n + 1)) + (c * (n + 1) + q0) := by
          show (ρ' kv + 1 + 1) * ((nTerm.eval ρ' σ' + 1) * (nTerm.eval ρ' σ' + 1)) +
            (ρ' cv * (nTerm.eval ρ' σ' + 1) + ρ' qv) = _
          rw [hkv, hcv, hqv, hn_eval ρ' hfr]
        rw [hidx] at hok; dsimp only [σ'] at hok; rw [updateEnv_same] at hok; exact hok
  intro k hk c hc m hm
  by_cases hmeq : m = c / 2 ^ k
  · rw [hmeq, decide_eq_true rfl]; exact hexact k hk c hc
  · rw [decide_eq_false hmeq]
    cases hbit : OracleCircuit.lookup w ((k + 1) * ((n + 1) * (n + 1)) + (c * (n + 1) + m)) with
    | false => rfl
    | true =>
        let m0 := c / 2 ^ k
        have hm0 : m0 ≤ n := Nat.le_trans (Nat.div_le_self _ _) hc
        let ρ' := updateEnv (updateEnv (updateEnv (updateEnv ρ kv k) cv c) mv m) qv m0
        have hfr : ∀ y < base, ρ' y = ρ y := fun y hy => by
          dsimp only [ρ']
          rw [updateEnv_ne _ _ (by dsimp only [qv]; omega),
              updateEnv_ne _ _ (by dsimp only [mv]; omega),
              updateEnv_ne _ _ (by dsimp only [cv]; omega),
              updateEnv_ne _ _ (by dsimp only [kv]; omega)]
        have hkv : ρ' kv = k := by
          dsimp only [ρ']
          rw [updateEnv_ne _ _ (by dsimp only [qv, kv]; omega),
              updateEnv_ne _ _ (by dsimp only [mv, kv]; omega),
              updateEnv_ne _ _ (by dsimp only [cv, kv]; omega), updateEnv_same]
        have hcv : ρ' cv = c := by
          dsimp only [ρ']
          rw [updateEnv_ne _ _ (by dsimp only [qv, cv]; omega),
              updateEnv_ne _ _ (by dsimp only [mv, cv]; omega), updateEnv_same]
        have hmv : ρ' mv = m := by
          dsimp only [ρ']; rw [updateEnv_ne _ _ (by dsimp only [qv, mv]; omega), updateEnv_same]
        have hqv : ρ' qv = m0 := updateEnv_same _ _ _
        have ⟨δ, hδ, hok⟩ := v0ExtProof_sound
          (v0_halving_det H nTerm wTerm (.var kv) (.var cv) (.var mv) (.var qv)) ρ' σ'
          fun γ hγ => by
            rcases List.mem_cons.mp hγ with rfl | h1; · exact hsat_env ρ' hfr
            rcases List.mem_cons.mp h1 with rfl | h2
            · simp only [satSigmaB0, decide_eq_true_eq]
              change ρ' kv ≤ wTerm.eval ρ' σ'; rw [hkv, hw_eval ρ' hfr]; exact hk
            rcases List.mem_cons.mp h2 with rfl | h3
            · simp only [satSigmaB0, decide_eq_true_eq]
              change ρ' cv < nTerm.eval ρ' σ' + 1; rw [hcv, hn_eval ρ' hfr]; omega
            rcases List.mem_cons.mp h3 with rfl | h4
            · simp only [satSigmaB0, decide_eq_true_eq]
              change ρ' mv < nTerm.eval ρ' σ' + 1; rw [hmv, hn_eval ρ' hfr]; omega
            rcases List.mem_cons.mp h4 with rfl | h5
            · simp only [satSigmaB0, decide_eq_true_eq]
              change ρ' qv < nTerm.eval ρ' σ' + 1; rw [hqv, hn_eval ρ' hfr]; omega
            rcases List.mem_cons.mp h5 with rfl | h6
            · dsimp only [satSigmaB0]
              have hidx : (halvingIdx nTerm (.var kv) (.var cv) (.var mv)).eval ρ' σ' =
                  (k + 1) * ((n + 1) * (n + 1)) + (c * (n + 1) + m) := by
                show (ρ' kv + 1) * ((nTerm.eval ρ' σ' + 1) * (nTerm.eval ρ' σ' + 1)) +
                  (ρ' cv * (nTerm.eval ρ' σ' + 1) + ρ' mv) = _
                rw [hkv, hcv, hmv, hn_eval ρ' hfr]
              rw [hidx]; dsimp only [σ']; rw [updateEnv_same]; exact hbit
            · rcases List.mem_singleton.mp h6 with rfl
              dsimp only [satSigmaB0]
              have hidx : (halvingIdx nTerm (.var kv) (.var cv) (.var qv)).eval ρ' σ' =
                  (k + 1) * ((n + 1) * (n + 1)) + (c * (n + 1) + m0) := by
                show (ρ' kv + 1) * ((nTerm.eval ρ' σ' + 1) * (nTerm.eval ρ' σ' + 1)) +
                  (ρ' cv * (nTerm.eval ρ' σ' + 1) + ρ' qv) = _
                rw [hkv, hcv, hqv, hn_eval ρ' hfr]
              rw [hidx]; dsimp only [σ']; rw [updateEnv_same]; exact hexact k hk c hc
        rcases List.mem_singleton.mp hδ with rfl
        simp only [satSigmaB0, decide_eq_true_eq] at hok
        change ρ' mv = ρ' qv at hok; rw [hmv, hqv] at hok
        exact absurd hok hmeq

/-! ## Section 5: Syntactic Derivation of `NUMONES` & Inclusion `VTC⁰ ⊆ VNL` -/

/-- `V⁰` proves determinism of `C`: `unaryCountForm X C nTerm`, `i ≤ n`, `a ≤ n`, `b ≤ n`,
`C(i, a)`, and `C(i, b)` imply `a = b`. -/
def v0_unaryCount_det (X C : Nat) (nTerm iTerm aTerm bTerm : NumTerm) :
    V0ExtProof [unaryCountForm X C nTerm, .le iTerm nTerm,
      .lt aTerm (.add nTerm .one), .lt bTerm (.add nTerm .one),
      .mem (unaryCountIdx nTerm iTerm aTerm) C, .mem (unaryCountIdx nTerm iTerm bTerm) C]
      [.eq aTerm bTerm] := by
  refine v0Cut1 (.and (unaryCountExForm C nTerm iTerm) (unaryCountUniqAtForm C nTerm iTerm))
    (v0ImpElim (.le iTerm nTerm) _
      (v0W (v0_unaryCount_inv X C nTerm iTerm)
        (by v0m) (by dsimp only [unaryCountInvPred]; v0m))
      (v0W (.ax (.le iTerm nTerm)) (by v0m) (by v0m))) ?_
  exact .andL₂ _ _ (v0W (v0_unaryCount_use_uniq C nTerm iTerm aTerm bTerm) (by v0m) (by v0m))

/-- Pure `Σ^B_0` predicate asserting `∃ m ≤ n, H(k, c, m) ∧ ∃ q ≤ n, 2 * q + 1 = m` (bit `k` of `c`
is `1`). -/
def halvingOddAtForm (H : Nat) (nTerm kTerm cTerm : NumTerm) : SigmaB0Form :=
  let mv := max nTerm.maxVar (max kTerm.maxVar cTerm.maxVar) + 1
  let qv := mv + 1
  let n1 := NumTerm.add nTerm .one
  .bEx mv n1 (.and (.mem (halvingIdx nTerm kTerm cTerm (.var mv)) H)
    (.bEx qv n1 (.eq (.add (.add (.var qv) (.var qv)) .one) (.var mv))))

private theorem halvingOddAtForm_maxVar (H : Nat) (nTerm kTerm cTerm : NumTerm) :
    (halvingOddAtForm H nTerm kTerm cTerm).maxVar ≤
      max nTerm.maxVar (max kTerm.maxVar cTerm.maxVar) + 2 := by
  let mv := max nTerm.maxVar (max kTerm.maxVar cTerm.maxVar) + 1
  let qv := mv + 1; let n1 := NumTerm.add nTerm .one
  change (SigmaB0Form.bEx mv n1 (.and (.mem (halvingIdx nTerm kTerm cTerm (.var mv)) H)
    (.bEx qv n1 (.eq (.add (.add (.var qv) (.var qv)) .one) (.var mv))))).maxVar ≤ mv + 1
  have h := halvingIdx_maxVar nTerm kTerm cTerm (.var mv)
  have hn1 : n1.maxVar = nTerm.maxVar := by dsimp only [n1, NumTerm.maxVar]; omega
  dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar] at h ⊢
  rw [hn1]; dsimp only [qv, mv] at h ⊢; omega

private theorem halvingOddAtForm_shape {D : List SigmaB0Form} (H : Nat) (s₁ s₂ : Nat → NumTerm)
    (n₁ n₂ k₁ k₂ c₁ c₂ : NumTerm)
    (hn : ∀ ρ L, satArithList D ρ L → evalSub s₁ ρ L n₁ = evalSub s₂ ρ L n₂)
    (hk : ∀ ρ L, satArithList D ρ L → evalSub s₁ ρ L k₁ = evalSub s₂ ρ L k₂)
    (hc : ∀ ρ L, satArithList D ρ L → evalSub s₁ ρ L c₁ = evalSub s₂ ρ L c₂) :
    SameArithShapeEnv D s₁ s₂
      (halvingOddAtForm H n₁ k₁ c₁) (halvingOddAtForm H n₂ k₂ c₂) := by
  dsimp only [halvingOddAtForm]
  let mv1 := max n₁.maxVar (max k₁.maxVar c₁.maxVar) + 1
  let mv2 := max n₂.maxVar (max k₂.maxVar c₂.maxVar) + 1
  refine ⟨fun ρ L hD => by simp only [evalSub_add_eq, evalSub_one_eq, hn ρ L hD], fun sm => ?_⟩
  set e1 := updateEnv s₁ mv1 sm; set e2 := updateEnv s₂ mv2 sm
  have hne : ∀ ρ L, satArithList D ρ L → evalSub e1 ρ L n₁ = evalSub e2 ρ L n₂ := fun ρ L hD => by
    rw [evalSub_upd1_congr s₁ mv1 sm n₁ (by dsimp +zetaDelta only []; omega),
        evalSub_upd1_congr s₂ mv2 sm n₂ (by dsimp +zetaDelta only []; omega)]; exact hn ρ L hD
  have hke : ∀ ρ L, satArithList D ρ L → evalSub e1 ρ L k₁ = evalSub e2 ρ L k₂ := fun ρ L hD => by
    rw [evalSub_upd1_congr s₁ mv1 sm k₁ (by dsimp +zetaDelta only []; omega),
        evalSub_upd1_congr s₂ mv2 sm k₂ (by dsimp +zetaDelta only []; omega)]; exact hk ρ L hD
  have hce : ∀ ρ L, satArithList D ρ L → evalSub e1 ρ L c₁ = evalSub e2 ρ L c₂ := fun ρ L hD => by
    rw [evalSub_upd1_congr s₁ mv1 sm c₁ (by dsimp +zetaDelta only []; omega),
        evalSub_upd1_congr s₂ mv2 sm c₂ (by dsimp +zetaDelta only []; omega)]; exact hc ρ L hD
  have hsm : ∀ ρ L, evalSub e1 ρ L (.var mv1) = evalSub e2 ρ L (.var mv2) := fun _ _ => by
    dsimp only [e1, e2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
  refine ⟨⟨rfl, fun ρ L hD => halvingIdx_evalSub _ _ _ _ _ _ _ _ _ _ ρ L
      (hne ρ L hD) (hke ρ L hD) (hce ρ L hD) (hsm ρ L)⟩, ?_⟩
  refine ⟨fun ρ L hD => by simp only [evalSub_add_eq, evalSub_one_eq, hne ρ L hD], fun sq => ?_⟩
  intro ρ L _
  simp only [evalSub_add_eq, evalSub_one_eq]
  have hq : evalSub (updateEnv e1 (mv1 + 1) sq) ρ L (.var (mv1 + 1)) =
      evalSub (updateEnv e2 (mv2 + 1) sq) ρ L (.var (mv2 + 1)) := by
    dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
  have hm : evalSub (updateEnv e1 (mv1 + 1) sq) ρ L (.var mv1) =
      evalSub (updateEnv e2 (mv2 + 1) sq) ρ L (.var mv2) := by
    dsimp only [evalSub, NumTerm.evalLen]
    rw [updateEnv_ne _ _ (show mv1 ≠ mv1 + 1 by omega),
        updateEnv_ne _ _ (show mv2 ≠ mv2 + 1 by omega)]
    exact hsm ρ L
  rw [hq, hm]

/-- Comprehension bit predicate for `NUMONES` output `W` of length `(n + 1) * w`: index `idxVar`
encodes `(i, k)` (`i ≤ n`, `k < w`, `idxVar = i * w + k`) and extracts the `k`-th bit of the unique
unary count `c` with `C(i, c)`. -/
def numOnesCompPsi (C H : Nat) (nTerm wTerm : NumTerm) (idxVar : Nat) : SigmaB0Form :=
  let iv := max idxVar (max nTerm.maxVar wTerm.maxVar) + 1
  let kv := iv + 1; let cv := kv + 1; let n1 := NumTerm.add nTerm .one
  .bEx iv n1 (.bEx kv wTerm (.and (.eq (.var idxVar) (.add (.mul (.var iv) wTerm) (.var kv)))
    (.bEx cv n1 (.and (.mem (unaryCountIdx nTerm (.var iv) (.var cv)) C)
      (halvingOddAtForm H nTerm (.var kv) (.var cv))))))

/-- Full `Σ^B_0`-comprehension formula `∀ idx < (n + 1) * w, W[idx] ↔ numOnesCompPsi C H n w idx`. -/
def numOnesCompForm (C H W : Nat) (nTerm wTerm : NumTerm) (idxVar : Nat) : SigmaB0Form :=
  let outLen := NumTerm.mul (.add nTerm .one) wTerm
  .bAll idxVar outLen (.iff (.mem (.var idxVar) W) (numOnesCompPsi C H nTerm wTerm idxVar))

private def v0_halvingOdd_of_even (H : Nat) (nTerm wTerm kTerm cTerm mTerm qTerm : NumTerm) :
    V0ExtProof [halvingForm H nTerm wTerm, .le kTerm wTerm, .lt cTerm (.add nTerm .one),
      .lt mTerm (.add nTerm .one), .mem (halvingIdx nTerm kTerm cTerm mTerm) H,
      .eq (.add qTerm qTerm) mTerm, halvingOddAtForm H nTerm kTerm cTerm] [] := by
  let n1 := NumTerm.add nTerm .one
  let mv := max nTerm.maxVar (max kTerm.maxVar cTerm.maxVar) + 1; let qv := mv + 1
  let bnd := max qv (max wTerm.maxVar (max mTerm.maxVar qTerm.maxVar))
  refine ldWL (Γ := [halvingOddAtForm H nTerm kTerm cTerm, halvingForm H nTerm wTerm,
    .le kTerm wTerm, .lt cTerm n1, .lt mTerm n1,
    .mem (halvingIdx nTerm kTerm cTerm mTerm) H, .eq (.add qTerm qTerm) mTerm]) ?_ (by v0m)
  refine ldBExElimBnd mv n1
    (.and (.mem (halvingIdx nTerm kTerm cTerm (.var mv)) H)
      (.bEx qv n1 (.eq (.add (.add (.var qv) (.var qv)) .one) (.var mv))))
    bnd
    (fun m => .and (.mem (halvingIdx nTerm kTerm cTerm (.var m)) H)
      (.bEx qv n1 (.eq (.add (.add (.var qv) (.var qv)) .one) (.var m))))
    (fun m hm => ⟨⟨rfl, fun ρ L _ => halvingIdx_evalSub _ _ _ _ _ _ _ _ _ _ ρ L
        (by rw [evalSub_upd1_fresh mv (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
        (by rw [evalSub_upd1_fresh mv (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
        (by rw [evalSub_upd1_fresh mv (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
        (by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)⟩,
      ⟨fun ρ L _ => by
        simp only [n1, evalSub_add_eq, evalSub_one_eq,
          evalSub_upd1_fresh mv (t := nTerm) (by dsimp +zetaDelta only []; omega) (.var m) ρ L,
          evalSub_id_eq],
      fun sq ρ L _ => by
        simp only [evalSub_add_eq, evalSub_one_eq]
        have hq : evalSub (updateEnv (updateEnv NumTerm.var mv (.var m)) qv sq) ρ L (.var qv) =
            evalSub (updateEnv NumTerm.var qv sq) ρ L (.var qv) := by
          dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
        have hm' : evalSub (updateEnv (updateEnv NumTerm.var mv (.var m)) qv sq) ρ L (.var mv) =
            evalSub (updateEnv NumTerm.var qv sq) ρ L (.var m) := by
          dsimp only [evalSub, NumTerm.evalLen]
          rw [updateEnv_ne _ _ (show mv ≠ qv by dsimp +zetaDelta only []; omega), updateEnv_same,
              updateEnv_ne _ _ (by dsimp +zetaDelta only [bnd] at hm; omega)]
        rw [hq, hm']⟩⟩)
    fun m hm => v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ ?_))
  refine ldBExElimBnd qv n1 (.eq (.add (.add (.var qv) (.var qv)) .one) (.var m)) m
    (fun q => .eq (.add (.add (.var q) (.var q)) .one) (.var m))
    (fun q _ _ _ _ => by
      simp only [evalSub_add_eq, evalSub_one_eq]
      dsimp only [evalSub, NumTerm.evalLen]
      rw [updateEnv_same, updateEnv_ne _ _ (by dsimp +zetaDelta only [bnd] at hm; omega)]; rfl)
    fun q _ => ?_
  refine v0Cut1 (.eq (.var m) mTerm)
    (v0W (v0_halving_det H nTerm wTerm kTerm cTerm (.var m) mTerm) (by v0m) (by v0m)) ?_
  exact v0ABot3 (.eq (.var m) mTerm) (.eq (.add qTerm qTerm) mTerm)
    (.eq (.add (.add (.var q) (.var q)) .one) (.var m)) rfl rfl rfl
    fun _ _ h1 h2 h3 => by dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega

private def v0_halvingOdd_of_odd (H : Nat) (nTerm kTerm cTerm mTerm qTerm : NumTerm) :
    V0ExtProof [.lt mTerm (.add nTerm .one), .lt qTerm (.add nTerm .one),
      .mem (halvingIdx nTerm kTerm cTerm mTerm) H, .eq (.add (.add qTerm qTerm) .one) mTerm]
      [halvingOddAtForm H nTerm kTerm cTerm] := by
  let n1 := NumTerm.add nTerm .one
  let mv := max nTerm.maxVar (max kTerm.maxVar cTerm.maxVar) + 1; let qv := mv + 1
  let qf := max qv (max mTerm.maxVar qTerm.maxVar) + 1
  let inner := SigmaB0Form.bEx qf n1 (.eq (.add (.add (.var qf) (.var qf)) .one) mTerm)
  refine v0Cut1 inner
    (v0BExWit qf n1 qTerm (.eq (.add (.add (.var qf) (.var qf)) .one) mTerm)
      (.eq (.add (.add qTerm qTerm) .one) mTerm)
      (fun ρ L _ => by
        simp only [evalSub_add_eq, evalSub_one_eq]
        rw [evalSub_upd1_fresh qf (t := mTerm) (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
        dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same])
      (v0W (.ax (.lt qTerm n1)) (by v0m) (by v0m))
      (v0W (.ax (.eq (.add (.add qTerm qTerm) .one) mTerm)) (by v0m) (by v0m))) ?_
  exact v0BExWit mv n1 mTerm
    (.and (.mem (halvingIdx nTerm kTerm cTerm (.var mv)) H)
      (.bEx qv n1 (.eq (.add (.add (.var qv) (.var qv)) .one) (.var mv))))
    (.and (.mem (halvingIdx nTerm kTerm cTerm mTerm) H) inner)
    ⟨⟨rfl, fun ρ L _ => halvingIdx_evalSub _ _ _ _ _ _ _ _ _ _ ρ L
        (by rw [evalSub_upd1_fresh mv (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
        (by rw [evalSub_upd1_fresh mv (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
        (by rw [evalSub_upd1_fresh mv (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
        (by rw [evalSub_id_eq]; dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same])⟩,
      ⟨fun ρ L _ => by
        simp only [n1, evalSub_add_eq, evalSub_one_eq,
          evalSub_upd1_fresh mv (t := nTerm) (by dsimp +zetaDelta only []; omega) mTerm ρ L,
          evalSub_id_eq],
      fun sq ρ L _ => by
        simp only [evalSub_add_eq, evalSub_one_eq]
        have hq : evalSub (updateEnv (updateEnv NumTerm.var mv mTerm) qv sq) ρ L (.var qv) =
            evalSub (updateEnv NumTerm.var qf sq) ρ L (.var qf) := by
          dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
        have hm : evalSub (updateEnv (updateEnv NumTerm.var mv mTerm) qv sq) ρ L (.var mv) =
            evalSub (updateEnv NumTerm.var qf sq) ρ L mTerm := by
          rw [evalSub_upd1_fresh qf (t := mTerm) (by dsimp +zetaDelta only []; omega)]
          dsimp only [evalSub, NumTerm.evalLen]
          rw [updateEnv_ne _ _ (show mv ≠ qv by dsimp +zetaDelta only []; omega), updateEnv_same]
        rw [hq, hm]⟩⟩
    (v0W (.ax (.lt mTerm n1)) (by v0m) (by v0m))
    (.andR _ _
      (v0W (.ax (.mem (halvingIdx nTerm kTerm cTerm mTerm) H)) (by v0m) (by v0m))
      (v0W (.ax inner) (by v0m) (by v0m)))

/-- `V⁰` proves `(TermPredForm.allOnes A).pred .zero` vacuously. -/
def v0_allOnes_zero (A : BitVecForm) : V0ExtProof [] [(TermPredForm.allOnes A).pred .zero] :=
  v0Cut1 _ (v0_carry_one_allOnes A .zero)
    (v0Cut1 (oneBV.bitAt .zero)
      (v0ATrue (.eq .zero .zero) rfl (fun _ _ => rfl) List.mem_cons_self)
      (v0CutR (carryForm A oneBV .zero) (v0W (v0_carry_zero A oneBV) (by v0m) (by v0m))
        (v0W (buildV0ExtTT
          (v0EnvOf [oneBV.bitAt .zero, carryForm A oneBV .zero, (TermPredForm.allOnes A).pred .zero]) 3
          [.atom 0, .and (.neg (.and (.atom 0) (.atom 1))) (.iff (.xorS (.atom 0) (.atom 1)) (.atom 2))]
          [.atom 1, .atom 2] rfl) (by v0m) (by v0m))))

/-- `V⁰` proves the step equivalence `allOnes A (k + 1) ↔ allOnes A k ∧ A[k]`. -/
def v0_allOnes_succ (A : BitVecForm) (kTerm : NumTerm) :
    V0ExtProof []
      [((TermPredForm.allOnes A).pred (.add kTerm .one)).iff
        (.and ((TermPredForm.allOnes A).pred kTerm) (A.bitAt kTerm))] := by
  let k1 := NumTerm.add kTerm .one
  exact v0Cut1 _ (v0_carry_one_allOnes A kTerm)
    (v0Cut1 _ (v0W (v0_carry_one_allOnes A k1) (by v0m) (by v0m))
      (v0Cut1 _ (v0W (v0_carry_succ A oneBV kTerm) (by v0m) (by v0m))
        (v0CutR (oneBV.bitAt k1)
          (v0W (v0ArithFalse (.eq k1 .zero) rfl fun _ _ => by simp [satArithAtom, k1, NumTerm.evalLen])
            (by dsimp only [oneBV]; v0m) (by v0m))
          (v0W (buildV0ExtTT
            (v0EnvOf [A.bitAt kTerm, oneBV.bitAt kTerm, carryForm A oneBV kTerm,
              (TermPredForm.allOnes A).pred kTerm, oneBV.bitAt k1, carryForm A oneBV k1,
              (TermPredForm.allOnes A).pred k1]) 7
            [.and (.neg (.and (.atom 1) (.atom 2))) (.iff (.xorS (.atom 1) (.atom 2)) (.atom 3)),
             .and (.neg (.and (.atom 4) (.atom 5))) (.iff (.xorS (.atom 4) (.atom 5)) (.atom 6)),
             .iff (.atom 5) (.majS (.atom 0) (.atom 1) (.atom 2))]
            [.atom 4, .iff (.atom 6) (.and (.atom 3) (.atom 0))] rfl) (by v0m) (by v0m)))))

/-- Introduce `binSuccForm A B wTerm` directly from a bitwise proof of
`B[z] ↔ (A[z] ⊕ allOnes A z)` for fresh `z < wTerm`. -/
def v0_binSucc_intro (A B : BitVecForm) (wTerm : NumTerm) (Γ Δ : List SigmaB0Form)
    (hbit : ∀ z : Nat,
      max (max A.boundVar B.boundVar) (max wTerm.maxVar (max (listMaxVar Γ) (listMaxVar Δ))) < z →
      V0ExtProof (.lt (.var z) wTerm :: Γ)
        (((B.bitAt (.var z)).iff ((A.bitAt (.var z)).xorForm ((TermPredForm.allOnes A).pred (.var z)))) :: Δ)) :
    V0ExtProof Γ (binSuccForm A B wTerm :: Δ) := by
  let kS := max (max A.boundVar B.boundVar) wTerm.maxVar + 1
  let jS := kS + 1
  let bodyS := (B.bitAt (.var kS)).iff
    ((A.bitAt (.var kS)).xorForm (.bAll jS (.var kS) (A.bitAt (.var jS))))
  exact ldBAllIntroBnd kS wTerm bodyS
    (max (max A.boundVar B.boundVar) (max wTerm.maxVar (max (listMaxVar Γ) (listMaxVar Δ))))
    (fun z => (B.bitAt (.var z)).iff ((A.bitAt (.var z)).xorForm ((TermPredForm.allOnes A).pred (.var z))))
    (fun z hz => by
      have hB := B.bitAt_shape [] (updateEnv NumTerm.var kS (.var z)) NumTerm.var (.var kS) (.var z)
        (fun y _ _ _ _ => by simp [updateEnv, show y ≠ kS by dsimp only [kS]; omega])
        (fun _ _ _ => by simp [evalSub, NumTerm.evalLen])
      have hA := A.bitAt_shape [] (updateEnv NumTerm.var kS (.var z)) NumTerm.var (.var kS) (.var z)
        (fun y _ _ _ _ => by simp [updateEnv, show y ≠ kS by dsimp only [kS]; omega])
        (fun _ _ _ => by simp [evalSub, NumTerm.evalLen])
      have hAll : SameArithShapeEnv [] (updateEnv NumTerm.var kS (.var z)) NumTerm.var
          (.bAll jS (.var kS) (A.bitAt (.var jS))) ((TermPredForm.allOnes A).pred (.var z)) :=
        ⟨fun _ _ _ => by simp [evalSub, NumTerm.evalLen], fun u =>
          A.bitAt_shape [] _ _ _ _
            (fun y hy _ _ _ => by
              have h1 : y ≠ kS := by dsimp only [kS]; omega
              have h2 : y ≠ jS := by dsimp only [jS, kS]; omega
              have h3 : y ≠ max A.boundVar (NumTerm.var z).maxVar + 1 := by
                dsimp only [NumTerm.maxVar]; omega
              simp [updateEnv, h1, h2, h3])
            (fun _ _ _ => by simp [evalSub, NumTerm.evalLen])⟩
      exact ⟨⟨hB, ⟨⟨hA, hAll⟩, ⟨hA, hAll⟩⟩⟩, ⟨⟨⟨hA, hAll⟩, ⟨hA, hAll⟩⟩, hB⟩⟩)
    fun z hz => hbit z hz

private def v0_numOnesComp_bit (X C H W : Nat) (nTerm wTerm iTerm kTerm cTerm : NumTerm)
    (idxVar : Nat) (hidx : max nTerm.maxVar wTerm.maxVar < idxVar) :
    V0ExtProof [unaryCountForm X C nTerm, numOnesCompForm C H W nTerm wTerm idxVar,
      .lt iTerm (.add nTerm .one), .lt kTerm wTerm, .lt cTerm (.add nTerm .one),
      .mem (unaryCountIdx nTerm iTerm cTerm) C]
      [((rowBV W iTerm wTerm).bitAt kTerm).iff (halvingOddAtForm H nTerm kTerm cTerm)] := by
  let n1 := NumTerm.add nTerm .one
  let outLen := NumTerm.mul n1 wTerm
  let pos := NumTerm.add (.mul iTerm wTerm) kTerm
  let iv := max idxVar (max nTerm.maxVar wTerm.maxVar) + 1; let kv := iv + 1; let cv := kv + 1
  let iv' := max cv (max pos.maxVar cTerm.maxVar) + 1; let kv' := iv' + 1; let cv' := kv' + 1
  let rhsInst := SigmaB0Form.bEx iv' n1 (.bEx kv' wTerm (.and
    (.eq pos (.add (.mul (.var iv') wTerm) (.var kv')))
    (.bEx cv' n1 (.and (.mem (unaryCountIdx nTerm (.var iv') (.var cv')) C)
      (halvingOddAtForm H nTerm (.var kv') (.var cv'))))))
  have hpos_lt : V0ExtProof [.lt iTerm n1, .lt kTerm wTerm] [.lt pos outLen] :=
    v0A2 (.lt iTerm n1) (.lt kTerm wTerm) (.lt pos outLen) rfl rfl rfl
      fun ρ L h1 h2 => by
        dsimp only [satArithAtomP, pos, outLen, n1, NumTerm.evalLen] at *
        have hm := Nat.mul_le_mul_right (wTerm.evalLen ρ L)
          (show iTerm.evalLen ρ L + 1 ≤ nTerm.evalLen ρ L + 1 by omega)
        rw [Nat.add_mul, Nat.one_mul] at hm; omega
  refine v0Cut1 (.lt pos outLen) (v0W hpos_lt (by v0m) (by v0m)) ?_
  refine v0Cut1 ((SigmaB0Form.mem pos W).iff rhsInst)
    (ldWL (Γ := [numOnesCompForm C H W nTerm wTerm idxVar, .lt pos outLen])
      (v0BAllUse idxVar outLen pos
        ((SigmaB0Form.mem (.var idxVar) W).iff (numOnesCompPsi C H nTerm wTerm idxVar))
        ((SigmaB0Form.mem pos W).iff rhsInst)
        (by
          have hmem : SameArithShapeEnv [] (updateEnv NumTerm.var idxVar pos) NumTerm.var
              (.mem (.var idxVar) W) (.mem pos W) :=
            ⟨rfl, fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]⟩
          have hpsi : SameArithShapeEnv [] (updateEnv NumTerm.var idxVar pos) NumTerm.var
              (numOnesCompPsi C H nTerm wTerm idxVar) rhsInst := by
            set s0 := updateEnv NumTerm.var idxVar pos
            change SameArithShapeEnv [] s0 NumTerm.var
              (.bEx iv n1 (.bEx kv wTerm (.and (.eq (.var idxVar) (.add (.mul (.var iv) wTerm) (.var kv)))
                (.bEx cv n1 (.and (.mem (unaryCountIdx nTerm (.var iv) (.var cv)) C)
                  (halvingOddAtForm H nTerm (.var kv) (.var cv)))))))
              rhsInst
            have hn0 : ∀ ρ L, evalSub s0 ρ L nTerm = evalSub NumTerm.var ρ L nTerm := fun ρ L => by
              rw [evalSub_upd1_fresh idxVar (by omega), evalSub_id_eq]
            have hw0 : ∀ ρ L, evalSub s0 ρ L wTerm = evalSub NumTerm.var ρ L wTerm := fun ρ L => by
              rw [evalSub_upd1_fresh idxVar (by omega), evalSub_id_eq]
            refine ⟨fun ρ L _ => by simp only [n1, evalSub_add_eq, evalSub_one_eq, hn0 ρ L], fun si => ?_⟩
            set s1 := updateEnv s0 iv si; set t1 := updateEnv NumTerm.var iv' si
            have hw1 : ∀ ρ L, evalSub s1 ρ L wTerm = evalSub t1 ρ L wTerm := fun ρ L => by
              rw [evalSub_upd1_congr s0 iv si wTerm (by dsimp +zetaDelta only [NumTerm.maxVar]; omega),
                  evalSub_upd1_congr NumTerm.var iv' si wTerm (by dsimp +zetaDelta only [NumTerm.maxVar]; omega),
                  hw0 ρ L]
            have hn1' : ∀ ρ L, evalSub s1 ρ L nTerm = evalSub t1 ρ L nTerm := fun ρ L => by
              rw [evalSub_upd1_congr s0 iv si nTerm (by dsimp +zetaDelta only []; omega),
                  evalSub_upd1_congr NumTerm.var iv' si nTerm (by dsimp +zetaDelta only []; omega),
                  hn0 ρ L]
            refine ⟨fun ρ L _ => hw1 ρ L, fun sk => ?_⟩
            set s2 := updateEnv s1 kv sk; set t2 := updateEnv t1 kv' sk
            have hw2 : ∀ ρ L, evalSub s2 ρ L wTerm = evalSub t2 ρ L wTerm := fun ρ L => by
              rw [evalSub_upd1_congr s1 kv sk wTerm (by dsimp +zetaDelta only [NumTerm.maxVar]; omega),
                  evalSub_upd1_congr t1 kv' sk wTerm (by dsimp +zetaDelta only [NumTerm.maxVar]; omega),
                  hw1 ρ L]
            have hn2 : ∀ ρ L, evalSub s2 ρ L nTerm = evalSub t2 ρ L nTerm := fun ρ L => by
              rw [evalSub_upd1_congr s1 kv sk nTerm (by dsimp +zetaDelta only []; omega),
                  evalSub_upd1_congr t1 kv' sk nTerm (by dsimp +zetaDelta only []; omega),
                  hn1' ρ L]
            have hsi2 : ∀ ρ L, evalSub s2 ρ L (.var iv) = evalSub t2 ρ L (.var iv') := fun _ _ => by
              dsimp only [s2, t2, s1, t1, evalSub, NumTerm.evalLen]
              rw [updateEnv_ne _ _ (show iv ≠ kv by dsimp +zetaDelta only []; omega),
                  updateEnv_ne _ _ (show iv' ≠ kv' by dsimp +zetaDelta only []; omega),
                  updateEnv_same, updateEnv_same]
            have hsk2 : ∀ ρ L, evalSub s2 ρ L (.var kv) = evalSub t2 ρ L (.var kv') := fun _ _ => by
              dsimp only [s2, t2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
            have hpos2 : ∀ ρ L, evalSub s2 ρ L (.var idxVar) = evalSub t2 ρ L pos := fun ρ L => by
              rw [evalSub_upd1_congr t1 kv' sk pos (by dsimp +zetaDelta only []; omega),
                  evalSub_upd1_congr NumTerm.var iv' si pos (by dsimp +zetaDelta only []; omega),
                  evalSub_id_eq]
              dsimp only [s2, s1, s0, evalSub, NumTerm.evalLen]
              rw [updateEnv_ne _ _ (show idxVar ≠ kv by dsimp +zetaDelta only []; omega),
                  updateEnv_ne _ _ (show idxVar ≠ iv by dsimp +zetaDelta only []; omega),
                  updateEnv_same]
            refine ⟨fun ρ L _ => by
                simp only [evalSub_add_eq, evalSub_mul_eq, hpos2 ρ L, hsi2 ρ L, hw2 ρ L, hsk2 ρ L],
              ⟨fun ρ L _ => by simp only [n1, evalSub_add_eq, evalSub_one_eq, hn2 ρ L], fun sc => ?_⟩⟩
            set s3 := updateEnv s2 cv sc; set t3 := updateEnv t2 cv' sc
            have hn3 : ∀ ρ L, evalSub s3 ρ L nTerm = evalSub t3 ρ L nTerm := fun ρ L => by
              rw [evalSub_upd1_congr s2 cv sc nTerm (by dsimp +zetaDelta only []; omega),
                  evalSub_upd1_congr t2 cv' sc nTerm (by dsimp +zetaDelta only []; omega),
                  hn2 ρ L]
            have hsi3 : ∀ ρ L, evalSub s3 ρ L (.var iv) = evalSub t3 ρ L (.var iv') := fun ρ L => by
              dsimp only [s3, t3, evalSub, NumTerm.evalLen]
              rw [updateEnv_ne _ _ (show iv ≠ cv by dsimp +zetaDelta only []; omega),
                  updateEnv_ne _ _ (show iv' ≠ cv' by dsimp +zetaDelta only []; omega)]
              exact hsi2 ρ L
            have hsk3 : ∀ ρ L, evalSub s3 ρ L (.var kv) = evalSub t3 ρ L (.var kv') := fun ρ L => by
              dsimp only [s3, t3, evalSub, NumTerm.evalLen]
              rw [updateEnv_ne _ _ (show kv ≠ cv by dsimp +zetaDelta only []; omega),
                  updateEnv_ne _ _ (show kv' ≠ cv' by dsimp +zetaDelta only []; omega)]
              exact hsk2 ρ L
            have hsc3 : ∀ ρ L, evalSub s3 ρ L (.var cv) = evalSub t3 ρ L (.var cv') := fun _ _ => by
              dsimp only [s3, t3, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
            refine ⟨⟨rfl, fun ρ L _ => by
                dsimp only [unaryCountIdx]
                simp only [evalSub_add_eq, evalSub_mul_eq, evalSub_one_eq,
                  hn3 ρ L, hsi3 ρ L, hsc3 ρ L]⟩,
              halvingOddAtForm_shape H s3 t3 nTerm nTerm (.var kv) (.var kv') (.var cv) (.var cv')
                (fun ρ L _ => hn3 ρ L) (fun ρ L _ => hsk3 ρ L) (fun ρ L _ => hsc3 ρ L)⟩
          exact sameShape_iff hmem hpsi)
        (v0W (.ax (.lt pos outLen)) (by v0m) (by v0m))
        (v0W (.ax ((SigmaB0Form.mem pos W).iff rhsInst)) (by v0m) (by v0m)))
      (by dsimp only [numOnesCompForm]; v0m)) ?_
  have hrhs_iff : V0ExtProof
      [unaryCountForm X C nTerm, .lt iTerm n1, .lt kTerm wTerm, .lt cTerm n1,
       .mem (unaryCountIdx nTerm iTerm cTerm) C]
      [rhsInst.iff (halvingOddAtForm H nTerm kTerm cTerm)] := by
    refine v0IffR _ _ ?_ ?_
    · refine ldBExElimBnd iv' n1 _ cv'
        (fun i => .bEx kv' wTerm (.and (.eq pos (.add (.mul (.var i) wTerm) (.var kv')))
          (.bEx cv' n1 (.and (.mem (unaryCountIdx nTerm (.var i) (.var cv')) C)
            (halvingOddAtForm H nTerm (.var kv') (.var cv'))))))
        (fun i hi => ⟨fun ρ L _ => by
            rw [evalSub_upd1_fresh iv' (t := wTerm) (by dsimp +zetaDelta only [NumTerm.maxVar]; omega),
                evalSub_id_eq],
          fun sk => ⟨fun ρ L _ => by
              simp only [evalSub_add_eq, evalSub_mul_eq]
              have hp : evalSub (updateEnv (updateEnv NumTerm.var iv' (.var i)) kv' sk) ρ L pos =
                  evalSub (updateEnv NumTerm.var kv' sk) ρ L pos := by
                rw [evalSub_upd1_congr _ kv' sk pos (by dsimp +zetaDelta only []; omega),
                    evalSub_upd1_congr _ iv' (.var i) pos (by dsimp +zetaDelta only []; omega),
                    evalSub_upd1_congr _ kv' sk pos (by dsimp +zetaDelta only []; omega)]
              have hw : evalSub (updateEnv (updateEnv NumTerm.var iv' (.var i)) kv' sk) ρ L wTerm =
                  evalSub (updateEnv NumTerm.var kv' sk) ρ L wTerm := by
                rw [evalSub_upd1_congr _ kv' sk wTerm (by dsimp +zetaDelta only [NumTerm.maxVar]; omega),
                    evalSub_upd1_congr _ iv' (.var i) wTerm (by dsimp +zetaDelta only [NumTerm.maxVar]; omega),
                    evalSub_upd1_congr _ kv' sk wTerm (by dsimp +zetaDelta only [NumTerm.maxVar]; omega)]
              have hi' : evalSub (updateEnv (updateEnv NumTerm.var iv' (.var i)) kv' sk) ρ L (.var iv') =
                  evalSub (updateEnv NumTerm.var kv' sk) ρ L (.var i) := by
                dsimp only [evalSub, NumTerm.evalLen]
                rw [updateEnv_ne _ _ (show iv' ≠ kv' by dsimp +zetaDelta only []; omega), updateEnv_same,
                    updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hi ⊢; omega)]
              have hk' : evalSub (updateEnv (updateEnv NumTerm.var iv' (.var i)) kv' sk) ρ L (.var kv') =
                  evalSub (updateEnv NumTerm.var kv' sk) ρ L (.var kv') := by
                dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
              rw [hp, hw, hi', hk'],
            ⟨fun ρ L _ => by
              simp only [n1, evalSub_add_eq, evalSub_one_eq]
              rw [evalSub_upd1_congr _ kv' sk nTerm (by dsimp +zetaDelta only []; omega),
                  evalSub_upd1_congr _ iv' (.var i) nTerm (by dsimp +zetaDelta only []; omega),
                  evalSub_upd1_congr _ kv' sk nTerm (by dsimp +zetaDelta only []; omega)],
            fun sc => ⟨⟨rfl, fun ρ L _ => by
                dsimp only [unaryCountIdx]
                simp only [evalSub_add_eq, evalSub_mul_eq, evalSub_one_eq]
                have hn : evalSub (updateEnv (updateEnv (updateEnv NumTerm.var iv' (.var i)) kv' sk) cv' sc) ρ L nTerm =
                    evalSub (updateEnv (updateEnv NumTerm.var kv' sk) cv' sc) ρ L nTerm := by
                  rw [evalSub_upd1_congr _ cv' sc nTerm (by dsimp +zetaDelta only []; omega),
                      evalSub_upd1_congr _ kv' sk nTerm (by dsimp +zetaDelta only []; omega),
                      evalSub_upd1_congr _ iv' (.var i) nTerm (by dsimp +zetaDelta only []; omega),
                      evalSub_upd1_congr _ cv' sc nTerm (by dsimp +zetaDelta only []; omega),
                      evalSub_upd1_congr _ kv' sk nTerm (by dsimp +zetaDelta only []; omega)]
                have hi' :
                    evalSub (updateEnv (updateEnv (updateEnv NumTerm.var iv' (.var i)) kv' sk) cv' sc) ρ L (.var iv') =
                    evalSub (updateEnv (updateEnv NumTerm.var kv' sk) cv' sc) ρ L (.var i) := by
                  dsimp only [evalSub, NumTerm.evalLen]
                  rw [updateEnv_ne _ _ (show iv' ≠ cv' by dsimp +zetaDelta only []; omega),
                      updateEnv_ne _ _ (show iv' ≠ kv' by dsimp +zetaDelta only []; omega), updateEnv_same,
                      updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hi ⊢; omega),
                      updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hi ⊢; omega)]
                have hc' :
                    evalSub (updateEnv (updateEnv (updateEnv NumTerm.var iv' (.var i)) kv' sk) cv' sc) ρ L (.var cv') =
                    evalSub (updateEnv (updateEnv NumTerm.var kv' sk) cv' sc) ρ L (.var cv') := by
                  dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
                rw [hn, hi', hc']⟩,
              halvingOddAtForm_shape H _ _ nTerm nTerm (.var kv') (.var kv') (.var cv') (.var cv')
                (fun ρ L _ => by
                  rw [evalSub_upd1_congr _ cv' sc nTerm (by dsimp +zetaDelta only []; omega),
                      evalSub_upd1_congr _ kv' sk nTerm (by dsimp +zetaDelta only []; omega),
                      evalSub_upd1_congr _ iv' (.var i) nTerm (by dsimp +zetaDelta only []; omega),
                      evalSub_upd1_congr _ cv' sc nTerm (by dsimp +zetaDelta only []; omega),
                      evalSub_upd1_congr _ kv' sk nTerm (by dsimp +zetaDelta only []; omega)])
                (fun _ _ _ => by
                  dsimp only [evalSub, NumTerm.evalLen]
                  rw [updateEnv_ne _ _ (show kv' ≠ cv' by dsimp +zetaDelta only []; omega),
                      updateEnv_ne _ _ (show kv' ≠ cv' by dsimp +zetaDelta only []; omega),
                      updateEnv_same, updateEnv_same])
                (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])⟩⟩⟩⟩)
        fun i hi => v0SwapL _ _ ?_
      refine ldBExElimBnd kv' wTerm _ i
        (fun k => .and (.eq pos (.add (.mul (.var i) wTerm) (.var k)))
          (.bEx cv' n1 (.and (.mem (unaryCountIdx nTerm (.var i) (.var cv')) C)
            (halvingOddAtForm H nTerm (.var k) (.var cv')))))
        (fun k hk => ⟨fun ρ L _ => by
            simp only [evalSub_add_eq, evalSub_mul_eq]
            rw [evalSub_upd1_fresh kv' (t := pos) (by dsimp +zetaDelta only []; omega),
                evalSub_upd1_fresh kv' (t := wTerm) (by dsimp +zetaDelta only [NumTerm.maxVar]; omega),
                evalSub_id_eq, evalSub_id_eq]
            dsimp only [evalSub, NumTerm.evalLen]
            rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hi ⊢; omega), updateEnv_same]; rfl,
          ⟨fun ρ L _ => by
            simp only [n1, evalSub_add_eq, evalSub_one_eq,
              evalSub_upd1_fresh kv' (t := nTerm) (by dsimp +zetaDelta only []; omega) (.var k) ρ L,
              evalSub_id_eq],
          fun sc => ⟨⟨rfl, fun ρ L _ => by
              dsimp only [unaryCountIdx]
              simp only [evalSub_add_eq, evalSub_mul_eq, evalSub_one_eq]
              rw [evalSub_upd1_congr _ cv' sc nTerm (by dsimp +zetaDelta only []; omega),
                  evalSub_upd1_congr _ kv' (.var k) nTerm (by dsimp +zetaDelta only []; omega),
                  evalSub_upd1_congr _ cv' sc nTerm (by dsimp +zetaDelta only []; omega)]
              dsimp only [evalSub, NumTerm.evalLen]
              rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hi ⊢; omega),
                  updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hi ⊢; omega),
                  updateEnv_same,
                  updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hi ⊢; omega),
                  updateEnv_same]⟩,
            halvingOddAtForm_shape H _ _ nTerm nTerm (.var kv') (.var k) (.var cv') (.var cv')
              (fun ρ L _ => by
                rw [evalSub_upd1_congr _ cv' sc nTerm (by dsimp +zetaDelta only []; omega),
                    evalSub_upd1_congr _ kv' (.var k) nTerm (by dsimp +zetaDelta only []; omega),
                    evalSub_upd1_congr _ cv' sc nTerm (by dsimp +zetaDelta only []; omega)])
              (fun _ _ _ => by
                dsimp only [evalSub, NumTerm.evalLen]
                rw [updateEnv_ne _ _ (show kv' ≠ cv' by dsimp +zetaDelta only []; omega), updateEnv_same,
                    updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hi hk ⊢; omega)])
              (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])⟩⟩⟩)
        fun k hk => v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ ?_))
      refine ldBExElimBnd cv' n1 _ k
        (fun c => .and (.mem (unaryCountIdx nTerm (.var i) (.var c)) C)
          (halvingOddAtForm H nTerm (.var k) (.var c)))
        (fun c _ => ⟨⟨rfl, fun ρ L _ => by
            dsimp only [unaryCountIdx]
            simp only [evalSub_add_eq, evalSub_mul_eq, evalSub_one_eq]
            rw [evalSub_upd1_fresh cv' (t := nTerm) (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
            dsimp only [evalSub, NumTerm.evalLen]
            rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hi ⊢; omega), updateEnv_same]; rfl⟩,
          halvingOddAtForm_shape H _ _ nTerm nTerm (.var k) (.var k) (.var cv') (.var c)
            (fun ρ L _ => by rw [evalSub_upd1_fresh cv' (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
            (fun _ _ _ => by
              dsimp only [evalSub, NumTerm.evalLen]
              rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hi hk ⊢; omega)]; rfl)
            (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)⟩)
        fun c _ => v0SwapL _ _ (v0AndL _ _ ?_)
      have hieq : V0ExtProof
          [.lt kTerm wTerm, .lt (.var k) wTerm, .eq pos (.add (.mul (.var i) wTerm) (.var k))]
          [.eq (.var i) iTerm] :=
        v0A3 (.lt kTerm wTerm) (.lt (.var k) wTerm) (.eq pos (.add (.mul (.var i) wTerm) (.var k)))
          (.eq (.var i) iTerm) rfl rfl rfl rfl fun ρ L h1 h2 h3 => by
            dsimp only [satArithAtomP, pos, NumTerm.evalLen] at *
            exact quo_eq_of_band h1 (by omega) (by omega)
      have hkeq : V0ExtProof
          [.eq (.var i) iTerm, .eq pos (.add (.mul (.var i) wTerm) (.var k))]
          [.eq (.var k) kTerm] :=
        v0A2 (.eq (.var i) iTerm) (.eq pos (.add (.mul (.var i) wTerm) (.var k))) (.eq (.var k) kTerm)
          rfl rfl rfl fun ρ L h1 h2 => by
            dsimp only [satArithAtomP, pos, NumTerm.evalLen] at *; rw [h1] at h2; omega
      refine v0Cut1 (.eq (.var i) iTerm) (v0W hieq (by v0m) (by v0m)) ?_
      refine v0Cut1 (.eq (.var k) kTerm) (v0W hkeq (by v0m) (by v0m)) ?_
      refine v0Cut1 (.mem (unaryCountIdx nTerm iTerm (.var c)) C)
        (v0MemTransfer C (unaryCountIdx nTerm (.var i) (.var c)) (unaryCountIdx nTerm iTerm (.var c))
          (v0A1 (.eq (.var i) iTerm)
            (.eq (unaryCountIdx nTerm (.var i) (.var c)) (unaryCountIdx nTerm iTerm (.var c)))
            rfl rfl fun _ _ h => by dsimp only [satArithAtomP, unaryCountIdx, NumTerm.evalLen] at *; rw [h])
          (v0W (.ax (.mem (unaryCountIdx nTerm (.var i) (.var c)) C)) (by v0m) (by v0m))) ?_
      refine v0Cut1 (.le iTerm nTerm)
        (v0A1 (.lt iTerm n1) (.le iTerm nTerm) rfl rfl fun _ _ h => by
          dsimp only [satArithAtomP, n1, NumTerm.evalLen] at *; omega) ?_
      refine v0Cut1 (.eq (.var c) cTerm)
        (v0W (v0_unaryCount_det X C nTerm iTerm (.var c) cTerm) (by v0m) (by v0m)) ?_
      exact v0W ((v0ShapeEqCond [.eq (.var k) kTerm, .eq (.var c) cTerm]
        (fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | h1; · rfl
          rcases List.mem_singleton.mp h1 with rfl; rfl)
        (halvingOddAtForm H nTerm (.var k) (.var c)) (halvingOddAtForm H nTerm kTerm cTerm)
        (halvingOddAtForm_shape H NumTerm.var NumTerm.var nTerm nTerm (.var k) kTerm (.var c) cTerm
          (fun _ _ _ => rfl)
          (fun ρ L hA => by
            simpa [evalSub, NumTerm.evalLen] using of_decide_eq_true (hA _ List.mem_cons_self))
          (fun ρ L hA => by
            simpa [evalSub, NumTerm.evalLen] using
              of_decide_eq_true (hA _ (List.mem_cons_of_mem _ List.mem_cons_self))))).1)
        (by v0m) (by v0m)
    · let cEx := SigmaB0Form.bEx cv' n1 (.and (.mem (unaryCountIdx nTerm iTerm (.var cv')) C)
        (halvingOddAtForm H nTerm kTerm (.var cv')))
      let kEx := SigmaB0Form.bEx kv' wTerm (.and (.eq pos (.add (.mul iTerm wTerm) (.var kv')))
        (.bEx cv' n1 (.and (.mem (unaryCountIdx nTerm iTerm (.var cv')) C)
          (halvingOddAtForm H nTerm (.var kv') (.var cv')))))
      refine v0Cut1 cEx
        (v0BExWit cv' n1 cTerm
          (.and (.mem (unaryCountIdx nTerm iTerm (.var cv')) C) (halvingOddAtForm H nTerm kTerm (.var cv')))
          (.and (.mem (unaryCountIdx nTerm iTerm cTerm) C) (halvingOddAtForm H nTerm kTerm cTerm))
          ⟨⟨rfl, fun ρ L _ => by
              dsimp only [unaryCountIdx]
              simp only [evalSub_add_eq, evalSub_mul_eq, evalSub_one_eq]
              rw [evalSub_upd1_fresh cv' (t := nTerm) (by dsimp +zetaDelta only []; omega),
                  evalSub_upd1_fresh cv' (t := iTerm) (by dsimp +zetaDelta only [NumTerm.maxVar]; omega),
                  evalSub_id_eq, evalSub_id_eq, evalSub_id_eq]
              dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]⟩,
            halvingOddAtForm_shape H _ _ nTerm nTerm kTerm kTerm (.var cv') cTerm
              (fun ρ L _ => by rw [evalSub_upd1_fresh cv' (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
              (fun ρ L _ => by
                rw [evalSub_upd1_fresh cv' (by dsimp +zetaDelta only [NumTerm.maxVar]; omega), evalSub_id_eq])
              (fun ρ L _ => by rw [evalSub_id_eq]; dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same])⟩
          (v0W (.ax (.lt cTerm n1)) (by v0m) (by v0m))
          (.andR _ _
            (v0W (.ax (.mem (unaryCountIdx nTerm iTerm cTerm) C)) (by v0m) (by v0m))
            (v0W (.ax (halvingOddAtForm H nTerm kTerm cTerm)) (by v0m) (by v0m)))) ?_
      refine v0Cut1 kEx
        (v0BExWit kv' wTerm kTerm
          (.and (.eq pos (.add (.mul iTerm wTerm) (.var kv')))
            (.bEx cv' n1 (.and (.mem (unaryCountIdx nTerm iTerm (.var cv')) C)
              (halvingOddAtForm H nTerm (.var kv') (.var cv')))))
          (.and (.eq pos pos) cEx)
          ⟨fun ρ L _ => by
              simp only [pos, evalSub_add_eq, evalSub_mul_eq, evalSub_id_eq]
              rw [evalSub_upd1_fresh kv' (t := iTerm) (by dsimp +zetaDelta only [NumTerm.maxVar]; omega),
                  evalSub_upd1_fresh kv' (t := wTerm) (by dsimp +zetaDelta only [NumTerm.maxVar]; omega),
                  evalSub_upd1_fresh kv' (t := kTerm) (by dsimp +zetaDelta only [NumTerm.maxVar]; omega)]
              dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; exact iff_of_true rfl trivial,
            ⟨fun ρ L _ => by
              simp only [n1, evalSub_add_eq, evalSub_one_eq,
                evalSub_upd1_fresh kv' (t := nTerm) (by dsimp +zetaDelta only []; omega) kTerm ρ L,
                evalSub_id_eq],
            fun sc => ⟨⟨rfl, fun ρ L _ => by
                dsimp only [unaryCountIdx]
                simp only [evalSub_add_eq, evalSub_mul_eq, evalSub_one_eq]
                rw [evalSub_upd1_congr _ cv' sc nTerm (by dsimp +zetaDelta only []; omega),
                    evalSub_upd1_congr _ kv' kTerm nTerm (by dsimp +zetaDelta only []; omega),
                    evalSub_upd1_congr _ cv' sc nTerm (by dsimp +zetaDelta only []; omega),
                    evalSub_upd1_congr _ cv' sc iTerm (by dsimp +zetaDelta only [NumTerm.maxVar]; omega),
                    evalSub_upd1_congr _ kv' kTerm iTerm (by dsimp +zetaDelta only [NumTerm.maxVar]; omega),
                    evalSub_upd1_congr _ cv' sc iTerm (by dsimp +zetaDelta only [NumTerm.maxVar]; omega)]
                dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]⟩,
              halvingOddAtForm_shape H _ _ nTerm nTerm (.var kv') kTerm (.var cv') (.var cv')
                (fun ρ L _ => by
                  rw [evalSub_upd1_congr _ cv' sc nTerm (by dsimp +zetaDelta only []; omega),
                      evalSub_upd1_congr _ kv' kTerm nTerm (by dsimp +zetaDelta only []; omega),
                      evalSub_upd1_congr _ cv' sc nTerm (by dsimp +zetaDelta only []; omega)])
                (fun ρ L _ => by
                  rw [evalSub_upd1_congr _ cv' sc kTerm (by dsimp +zetaDelta only [NumTerm.maxVar]; omega),
                      evalSub_id_eq]
                  dsimp only [evalSub, NumTerm.evalLen]
                  rw [updateEnv_ne _ _ (show kv' ≠ cv' by dsimp +zetaDelta only []; omega), updateEnv_same])
                (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])⟩⟩⟩
          (v0W (.ax (.lt kTerm wTerm)) (by v0m) (by v0m))
          (.andR _ _ (v0ATrue (.eq pos pos) rfl fun _ _ => rfl) (v0W (.ax cEx) (by v0m) (by v0m)))) ?_
      exact v0BExWit iv' n1 iTerm
        (.bEx kv' wTerm (.and (.eq pos (.add (.mul (.var iv') wTerm) (.var kv')))
          (.bEx cv' n1 (.and (.mem (unaryCountIdx nTerm (.var iv') (.var cv')) C)
            (halvingOddAtForm H nTerm (.var kv') (.var cv'))))))
        kEx
        ⟨fun ρ L _ => by
            rw [evalSub_upd1_fresh iv' (t := wTerm) (by dsimp +zetaDelta only [NumTerm.maxVar]; omega),
                evalSub_id_eq],
          fun sk => ⟨fun ρ L _ => by
              simp only [evalSub_add_eq, evalSub_mul_eq]
              rw [evalSub_upd1_congr _ kv' sk pos (by dsimp +zetaDelta only []; omega),
                  evalSub_upd1_congr _ iv' iTerm pos (by dsimp +zetaDelta only []; omega),
                  evalSub_upd1_congr _ kv' sk pos (by dsimp +zetaDelta only []; omega),
                  evalSub_upd1_congr _ kv' sk wTerm (by dsimp +zetaDelta only [NumTerm.maxVar]; omega),
                  evalSub_upd1_congr _ iv' iTerm wTerm (by dsimp +zetaDelta only [NumTerm.maxVar]; omega),
                  evalSub_upd1_congr _ kv' sk wTerm (by dsimp +zetaDelta only [NumTerm.maxVar]; omega),
                  evalSub_upd1_congr _ kv' sk iTerm (by dsimp +zetaDelta only [NumTerm.maxVar]; omega),
                  evalSub_id_eq]
              dsimp only [evalSub, NumTerm.evalLen]
              rw [updateEnv_ne _ _ (show iv' ≠ kv' by dsimp +zetaDelta only []; omega), updateEnv_same,
                  updateEnv_same, updateEnv_same],
            ⟨fun ρ L _ => by
              simp only [n1, evalSub_add_eq, evalSub_one_eq]
              rw [evalSub_upd1_congr _ kv' sk nTerm (by dsimp +zetaDelta only []; omega),
                  evalSub_upd1_congr _ iv' iTerm nTerm (by dsimp +zetaDelta only []; omega),
                  evalSub_upd1_congr _ kv' sk nTerm (by dsimp +zetaDelta only []; omega)],
            fun sc => ⟨⟨rfl, fun ρ L _ => by
                dsimp only [unaryCountIdx]
                simp only [evalSub_add_eq, evalSub_mul_eq, evalSub_one_eq]
                rw [evalSub_upd1_congr _ cv' sc nTerm (by dsimp +zetaDelta only []; omega),
                    evalSub_upd1_congr _ kv' sk nTerm (by dsimp +zetaDelta only []; omega),
                    evalSub_upd1_congr _ iv' iTerm nTerm (by dsimp +zetaDelta only []; omega),
                    evalSub_upd1_congr _ cv' sc nTerm (by dsimp +zetaDelta only []; omega),
                    evalSub_upd1_congr _ kv' sk nTerm (by dsimp +zetaDelta only []; omega),
                    evalSub_upd1_congr _ cv' sc iTerm (by dsimp +zetaDelta only [NumTerm.maxVar]; omega),
                    evalSub_upd1_congr _ kv' sk iTerm (by dsimp +zetaDelta only [NumTerm.maxVar]; omega),
                    evalSub_id_eq]
                dsimp only [evalSub, NumTerm.evalLen]
                rw [updateEnv_ne _ _ (show iv' ≠ cv' by dsimp +zetaDelta only []; omega),
                    updateEnv_ne _ _ (show iv' ≠ kv' by dsimp +zetaDelta only []; omega), updateEnv_same,
                    updateEnv_same, updateEnv_same]⟩,
              halvingOddAtForm_shape H _ _ nTerm nTerm (.var kv') (.var kv') (.var cv') (.var cv')
                (fun ρ L _ => by
                  rw [evalSub_upd1_congr _ cv' sc nTerm (by dsimp +zetaDelta only []; omega),
                      evalSub_upd1_congr _ kv' sk nTerm (by dsimp +zetaDelta only []; omega),
                      evalSub_upd1_congr _ iv' iTerm nTerm (by dsimp +zetaDelta only []; omega),
                      evalSub_upd1_congr _ cv' sc nTerm (by dsimp +zetaDelta only []; omega),
                      evalSub_upd1_congr _ kv' sk nTerm (by dsimp +zetaDelta only []; omega)])
                (fun _ _ _ => by
                  dsimp only [evalSub, NumTerm.evalLen]
                  rw [updateEnv_ne _ _ (show kv' ≠ cv' by dsimp +zetaDelta only []; omega),
                      updateEnv_ne _ _ (show kv' ≠ cv' by dsimp +zetaDelta only []; omega),
                      updateEnv_same, updateEnv_same])
                (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])⟩⟩⟩⟩
        (v0W (.ax (.lt iTerm n1)) (by v0m) (by v0m))
        (v0W (.ax kEx) (by v0m) (by v0m))
  refine v0Cut1 (rhsInst.iff (halvingOddAtForm H nTerm kTerm cTerm)) (v0W hrhs_iff (by v0m) (by v0m)) ?_
  exact v0W (buildV0ExtTT
    (v0EnvOf [(rowBV W iTerm wTerm).bitAt kTerm, rhsInst, halvingOddAtForm H nTerm kTerm cTerm]) 3
    [.iff (.atom 0) (.atom 1), .iff (.atom 1) (.atom 2)] [.iff (.atom 0) (.atom 2)] rfl)
    (by dsimp only [rowBV, pos]; v0m) (by v0m)

private def zeroHalvingPred (H : Nat) (nTerm wTerm : NumTerm) : TermPredForm where
  boundVar := max nTerm.maxVar wTerm.maxVar
  pred kTerm := .imp (.le kTerm wTerm) (.mem (halvingIdx nTerm kTerm .zero .zero) H)
  pred_maxVar kTerm := by
    have h := halvingIdx_maxVar nTerm kTerm .zero .zero
    dsimp only [SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar] at h ⊢; omega
  pred_shape D s₁ s₂ t₁ t₂ hf ht := by
    have hn : ∀ ρ L, satArithList D ρ L → evalSub s₁ ρ L nTerm = evalSub s₂ ρ L nTerm :=
      fun ρ L hD => evalSub_maxVar_ld s₁ s₂ ρ L nTerm fun y hy => hf y (by omega) ρ L hD
    have hw : ∀ ρ L, satArithList D ρ L → evalSub s₁ ρ L wTerm = evalSub s₂ ρ L wTerm :=
      fun ρ L hD => evalSub_maxVar_ld s₁ s₂ ρ L wTerm fun y hy => hf y (by omega) ρ L hD
    exact sameShape_imp (fun ρ L hD => by rw [ht ρ L hD, hw ρ L hD])
      ⟨rfl, fun ρ L hD => halvingIdx_evalSub s₁ s₂ nTerm nTerm t₁ t₂ .zero .zero .zero .zero ρ L
        (hn ρ L hD) (ht ρ L hD) rfl rfl⟩

private def v0_halving_zero_at (H : Nat) (nTerm wTerm kTerm : NumTerm) :
    V0ExtProof [halvingForm H nTerm wTerm, .le kTerm wTerm]
      [.mem (halvingIdx nTerm kTerm .zero .zero) H] := by
  have hind : V0ExtProof [halvingForm H nTerm wTerm] [(zeroHalvingPred H nTerm wTerm).pred kTerm] := by
    refine v0IndPred (zeroHalvingPred H nTerm wTerm) [halvingForm H nTerm wTerm] [] kTerm ?_ ?_
    · refine v0ImpR _ _ ?_
      refine v0Cut1 (.lt .zero (.add nTerm .one))
        (v0ATrue (.lt .zero (.add nTerm .one)) rfl fun _ _ => by simp [satArithAtomP]) ?_
      exact ldIffMPR _ _ (v0W (v0_halving_base H nTerm wTerm .zero .zero) (by v0m) (by v0m))
        (v0ATrue (.eq .zero .zero) rfl fun _ _ => rfl)
    · intro z _
      let z1 := NumTerm.add (.var z) .one
      refine v0ImpR _ _ ?_
      refine v0Cut1 (.lt (.var z) wTerm)
        (v0A1 (.le z1 wTerm) (.lt (.var z) wTerm) rfl rfl fun _ _ h => by
          dsimp only [satArithAtomP, z1, NumTerm.evalLen] at *; omega) ?_
      refine v0Cut1 (.le (.var z) wTerm)
        (v0A1 (.lt (.var z) wTerm) (.le (.var z) wTerm) rfl rfl fun _ _ h => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega) ?_
      refine v0Cut1 (.mem (halvingIdx nTerm (.var z) .zero .zero) H)
        (v0ImpElim (.le (.var z) wTerm) _
          (v0W (.ax ((zeroHalvingPred H nTerm wTerm).pred (.var z)))
            (by dsimp only [zeroHalvingPred]; v0m) (by dsimp only [zeroHalvingPred]; v0m))
          (v0W (.ax (.le (.var z) wTerm)) (by v0m) (by v0m))) ?_
      refine v0Cut1 (.lt .zero (.add nTerm .one))
        (v0ATrue (.lt .zero (.add nTerm .one)) rfl fun _ _ => by simp [satArithAtomP]) ?_
      refine v0Cut1 (.or (.eq (.add .zero .zero) .zero) (.eq (.add (.add .zero .zero) .one) .zero))
        (.orR₁ _ _ (v0ATrue (.eq (.add .zero .zero) .zero) rfl (fun _ _ => rfl) List.mem_cons_self)) ?_
      exact v0W (v0_halving_step_fwd H nTerm wTerm (.var z) .zero .zero .zero) (by v0m) (by v0m)
  exact v0ImpElim (.le kTerm wTerm) _
    (v0W hind (by v0m) (by dsimp only [zeroHalvingPred]; v0m))
    (v0W (.ax (.le kTerm wTerm)) (by v0m) (by v0m))

private def v0_numOnes_base (X C H W : Nat) (nTerm wTerm : NumTerm)
    (idxVar : Nat) (hidx : max nTerm.maxVar wTerm.maxVar < idxVar) :
    V0ExtProof [unaryCountForm X C nTerm, halvingForm H nTerm wTerm,
      numOnesCompForm C H W nTerm wTerm idxVar]
      [binEqForm (rowBV W .zero wTerm) zeroBV wTerm] := by
  refine v0_binEq_intro (rowBV W .zero wTerm) zeroBV wTerm _ [] fun z _ => ?_
  refine v0Cut1 (.lt .zero (.add nTerm .one))
    (v0ATrue (.lt .zero (.add nTerm .one)) rfl (fun _ _ => by simp [satArithAtomP]) List.mem_cons_self) ?_
  refine v0Cut1 (.le (.var z) wTerm)
    (v0A1 (.lt (.var z) wTerm) (.le (.var z) wTerm) rfl rfl fun _ _ h => by
      dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega) ?_
  refine v0Cut1 (.mem (unaryCountIdx nTerm .zero .zero) C)
    (v0W (v0_unaryCount_zero X C nTerm) (by v0m) (by v0m)) ?_
  refine v0Cut1 (((rowBV W .zero wTerm).bitAt (.var z)).iff (halvingOddAtForm H nTerm (.var z) .zero))
    (v0W (v0_numOnesComp_bit X C H W nTerm wTerm .zero (.var z) .zero idxVar hidx) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.mem (halvingIdx nTerm (.var z) .zero .zero) H)
    (v0W (v0_halving_zero_at H nTerm wTerm (.var z)) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.eq (.add .zero .zero) .zero)
    (v0ATrue (.eq (.add .zero .zero) .zero) rfl (fun _ _ => rfl) List.mem_cons_self) ?_
  refine v0Cut1 (.neg (halvingOddAtForm H nTerm (.var z) .zero))
    (.negR _ (v0W (v0_halvingOdd_of_even H nTerm wTerm (.var z) .zero .zero .zero) (by v0m) (by v0m))) ?_
  exact v0W (buildV0ExtTT
    (v0EnvOf [(rowBV W .zero wTerm).bitAt (.var z), halvingOddAtForm H nTerm (.var z) .zero]) 2
    [.iff (.atom 0) (.atom 1), .neg (.atom 1)] [.iff (.atom 0) (.const false)] rfl)
    (by v0m) (by dsimp only [zeroBV]; v0m)

private def halvingShift : Bool → NumTerm → NumTerm
  | true, t => .add t .one
  | false, t => t

private theorem halvingShift_maxVar (shift : Bool) (t : NumTerm) :
    (halvingShift shift t).maxVar = t.maxVar := by
  cases shift
  · rfl
  · dsimp only [halvingShift, NumTerm.maxVar]; omega

private theorem halvingShift_evalSub (shift : Bool) (s₁ s₂ : Nat → NumTerm) (t₁ t₂ : NumTerm)
    (ρ L : Nat → Nat) (h : evalSub s₁ ρ L t₁ = evalSub s₂ ρ L t₂) :
    evalSub s₁ ρ L (halvingShift shift t₁) = evalSub s₂ ρ L (halvingShift shift t₂) := by
  cases shift
  · exact h
  · dsimp only [halvingShift]; simp only [evalSub_add_eq, evalSub_one_eq, h]

private def halvingPairForm (H : Nat) (nTerm kTerm cTerm : NumTerm) (shift : Bool) : SigmaB0Form :=
  let mv := max nTerm.maxVar (max kTerm.maxVar cTerm.maxVar) + 1
  .bEx mv nTerm (.and (.mem (halvingIdx nTerm kTerm cTerm (.var mv)) H)
    (.mem (halvingIdx nTerm kTerm (.add cTerm .one) (halvingShift shift (.var mv))) H))

private theorem halvingPairForm_maxVar (H : Nat) (nTerm kTerm cTerm : NumTerm) (shift : Bool) :
    (halvingPairForm H nTerm kTerm cTerm shift).maxVar ≤
      max nTerm.maxVar (max kTerm.maxVar cTerm.maxVar) + 1 := by
  let mv := max nTerm.maxVar (max kTerm.maxVar cTerm.maxVar) + 1
  change (SigmaB0Form.bEx mv nTerm (.and (.mem (halvingIdx nTerm kTerm cTerm (.var mv)) H)
    (.mem (halvingIdx nTerm kTerm (.add cTerm .one) (halvingShift shift (.var mv))) H))).maxVar ≤ mv
  have h1 := halvingIdx_maxVar nTerm kTerm cTerm (.var mv)
  have h2 := halvingIdx_maxVar nTerm kTerm (.add cTerm .one) (halvingShift shift (.var mv))
  rw [halvingShift_maxVar] at h2
  dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar] at h1 h2 ⊢; omega

private theorem halvingPairForm_shape {D : List SigmaB0Form} (H : Nat) (shift : Bool)
    (s₁ s₂ : Nat → NumTerm) (n₁ n₂ k₁ k₂ c₁ c₂ : NumTerm)
    (hn : ∀ ρ L, satArithList D ρ L → evalSub s₁ ρ L n₁ = evalSub s₂ ρ L n₂)
    (hk : ∀ ρ L, satArithList D ρ L → evalSub s₁ ρ L k₁ = evalSub s₂ ρ L k₂)
    (hc : ∀ ρ L, satArithList D ρ L → evalSub s₁ ρ L c₁ = evalSub s₂ ρ L c₂) :
    SameArithShapeEnv D s₁ s₂
      (halvingPairForm H n₁ k₁ c₁ shift) (halvingPairForm H n₂ k₂ c₂ shift) := by
  let mv1 := max n₁.maxVar (max k₁.maxVar c₁.maxVar) + 1
  let mv2 := max n₂.maxVar (max k₂.maxVar c₂.maxVar) + 1
  change SameArithShapeEnv D s₁ s₂
    (.bEx mv1 n₁ (.and (.mem (halvingIdx n₁ k₁ c₁ (.var mv1)) H)
      (.mem (halvingIdx n₁ k₁ (.add c₁ .one) (halvingShift shift (.var mv1))) H)))
    (.bEx mv2 n₂ (.and (.mem (halvingIdx n₂ k₂ c₂ (.var mv2)) H)
      (.mem (halvingIdx n₂ k₂ (.add c₂ .one) (halvingShift shift (.var mv2))) H)))
  refine ⟨hn, fun sm => ?_⟩
  set e1 := updateEnv s₁ mv1 sm; set e2 := updateEnv s₂ mv2 sm
  have hne : ∀ ρ L, satArithList D ρ L → evalSub e1 ρ L n₁ = evalSub e2 ρ L n₂ := fun ρ L hD => by
    rw [evalSub_upd1_congr s₁ mv1 sm n₁ (by dsimp +zetaDelta only []; omega),
        evalSub_upd1_congr s₂ mv2 sm n₂ (by dsimp +zetaDelta only []; omega)]; exact hn ρ L hD
  have hke : ∀ ρ L, satArithList D ρ L → evalSub e1 ρ L k₁ = evalSub e2 ρ L k₂ := fun ρ L hD => by
    rw [evalSub_upd1_congr s₁ mv1 sm k₁ (by dsimp +zetaDelta only []; omega),
        evalSub_upd1_congr s₂ mv2 sm k₂ (by dsimp +zetaDelta only []; omega)]; exact hk ρ L hD
  have hce : ∀ ρ L, satArithList D ρ L → evalSub e1 ρ L c₁ = evalSub e2 ρ L c₂ := fun ρ L hD => by
    rw [evalSub_upd1_congr s₁ mv1 sm c₁ (by dsimp +zetaDelta only []; omega),
        evalSub_upd1_congr s₂ mv2 sm c₂ (by dsimp +zetaDelta only []; omega)]; exact hc ρ L hD
  have hsm : ∀ ρ L, evalSub e1 ρ L (.var mv1) = evalSub e2 ρ L (.var mv2) := fun _ _ => by
    dsimp only [e1, e2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
  exact ⟨⟨rfl, fun ρ L hD => halvingIdx_evalSub _ _ _ _ _ _ _ _ _ _ ρ L
      (hne ρ L hD) (hke ρ L hD) (hce ρ L hD) (hsm ρ L)⟩,
    ⟨rfl, fun ρ L hD => halvingIdx_evalSub _ _ _ _ _ _ _ _ _ _ ρ L
      (hne ρ L hD) (hke ρ L hD)
      (by simp only [evalSub_add_eq, evalSub_one_eq, hce ρ L hD])
      (halvingShift_evalSub shift _ _ _ _ ρ L (hsm ρ L))⟩⟩

private def halvingPairPred (H : Nat) (nTerm cTerm : NumTerm) (shift : Bool) : TermPredForm where
  boundVar := max nTerm.maxVar cTerm.maxVar + 1
  pred kTerm := halvingPairForm H nTerm kTerm cTerm shift
  pred_maxVar kTerm := by
    have h := halvingPairForm_maxVar H nTerm kTerm cTerm shift; omega
  pred_shape D s₁ s₂ t₁ t₂ hf ht :=
    halvingPairForm_shape H shift s₁ s₂ nTerm nTerm t₁ t₂ cTerm cTerm
      (fun ρ L hD => evalSub_maxVar_ld s₁ s₂ ρ L nTerm fun y hy => hf y (by omega) ρ L hD)
      ht
      (fun ρ L hD => evalSub_maxVar_ld s₁ s₂ ρ L cTerm fun y hy => hf y (by omega) ρ L hD)

private def leBoundPred (wTerm : NumTerm) : TermPredForm where
  boundVar := wTerm.maxVar
  pred kTerm := .le kTerm wTerm
  pred_maxVar kTerm := by dsimp only [SigmaB0Form.maxVar]; omega
  pred_shape D s₁ s₂ t₁ t₂ hf ht ρ L hD := by
    rw [ht ρ L hD, evalSub_maxVar_ld s₁ s₂ ρ L wTerm fun y hy => hf y hy ρ L hD]

private def v0_halvingPair_intro (H : Nat) (nTerm kTerm cTerm mTerm : NumTerm) (shift : Bool) :
    V0ExtProof [.lt mTerm nTerm, .mem (halvingIdx nTerm kTerm cTerm mTerm) H,
      .mem (halvingIdx nTerm kTerm (.add cTerm .one) (halvingShift shift mTerm)) H]
      [halvingPairForm H nTerm kTerm cTerm shift] := by
  let mv := max nTerm.maxVar (max kTerm.maxVar cTerm.maxVar) + 1
  exact v0BExWit mv nTerm mTerm
    (.and (.mem (halvingIdx nTerm kTerm cTerm (.var mv)) H)
      (.mem (halvingIdx nTerm kTerm (.add cTerm .one) (halvingShift shift (.var mv))) H))
    (.and (.mem (halvingIdx nTerm kTerm cTerm mTerm) H)
      (.mem (halvingIdx nTerm kTerm (.add cTerm .one) (halvingShift shift mTerm)) H))
    ⟨⟨rfl, fun ρ L _ => halvingIdx_evalSub _ _ _ _ _ _ _ _ _ _ ρ L
        (by rw [evalSub_upd1_fresh mv (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
        (by rw [evalSub_upd1_fresh mv (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
        (by rw [evalSub_upd1_fresh mv (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
        (by rw [evalSub_id_eq]; dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same])⟩,
      ⟨rfl, fun ρ L _ => halvingIdx_evalSub _ _ _ _ _ _ _ _ _ _ ρ L
        (by rw [evalSub_upd1_fresh mv (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
        (by rw [evalSub_upd1_fresh mv (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
        (by
          simp only [evalSub_add_eq, evalSub_one_eq,
            evalSub_upd1_fresh mv (t := cTerm) (by dsimp +zetaDelta only []; omega) mTerm ρ L,
            evalSub_id_eq])
        (halvingShift_evalSub shift _ _ _ _ ρ L
          (by rw [evalSub_id_eq]; dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]))⟩⟩
    (v0W (.ax (.lt mTerm nTerm)) (by v0m) (by v0m))
    (.andR _ _
      (v0W (.ax (.mem (halvingIdx nTerm kTerm cTerm mTerm) H)) (by v0m) (by v0m))
      (v0W (.ax (.mem (halvingIdx nTerm kTerm (.add cTerm .one) (halvingShift shift mTerm)) H))
        (by v0m) (by v0m)))

private def v0_halvingPair_elim {Γ Δ : List SigmaB0Form} (H : Nat)
    (nTerm kTerm cTerm : NumTerm) (shift : Bool) (bound : Nat)
    (hp : halvingPairForm H nTerm kTerm cTerm shift ∈ Γ)
    (hbody : ∀ m : Nat, bound < m →
      V0ExtProof (.lt (.var m) nTerm ::
        .mem (halvingIdx nTerm kTerm cTerm (.var m)) H ::
        .mem (halvingIdx nTerm kTerm (.add cTerm .one) (halvingShift shift (.var m))) H :: Γ) Δ) :
    V0ExtProof Γ Δ := by
  let mv := max nTerm.maxVar (max kTerm.maxVar cTerm.maxVar) + 1
  refine ldWL (Γ := halvingPairForm H nTerm kTerm cTerm shift :: Γ) ?_
    (fun φ hφ => match φ, hφ with | _, .head _ => hp | _, .tail _ h1 => h1)
  refine ldBExElimBnd mv nTerm
    (.and (.mem (halvingIdx nTerm kTerm cTerm (.var mv)) H)
      (.mem (halvingIdx nTerm kTerm (.add cTerm .one) (halvingShift shift (.var mv))) H))
    bound
    (fun m => .and (.mem (halvingIdx nTerm kTerm cTerm (.var m)) H)
      (.mem (halvingIdx nTerm kTerm (.add cTerm .one) (halvingShift shift (.var m))) H))
    (fun m _ => ⟨⟨rfl, fun ρ L _ => halvingIdx_evalSub _ _ _ _ _ _ _ _ _ _ ρ L
        (by rw [evalSub_upd1_fresh mv (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
        (by rw [evalSub_upd1_fresh mv (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
        (by rw [evalSub_upd1_fresh mv (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
        (by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)⟩,
      ⟨rfl, fun ρ L _ => halvingIdx_evalSub _ _ _ _ _ _ _ _ _ _ ρ L
        (by rw [evalSub_upd1_fresh mv (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
        (by rw [evalSub_upd1_fresh mv (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
        (by
          simp only [evalSub_add_eq, evalSub_one_eq,
            evalSub_upd1_fresh mv (t := cTerm) (by dsimp +zetaDelta only []; omega) (.var m) ρ L,
            evalSub_id_eq])
        (halvingShift_evalSub shift _ _ _ _ ρ L
          (by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl))⟩⟩)
    fun m hm => v0SwapL _ _ (v0AndL _ _
      (v0W (hbody m hm)
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | h1
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          rcases List.mem_cons.mp h1 with rfl | h2; · exact List.mem_cons_self
          rcases List.mem_cons.mp h2 with rfl | h3; · exact List.mem_cons_of_mem _ List.mem_cons_self
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h3)))
        (fun _ h => h)))

private def carryHalvingInvPred (H W : Nat) (nTerm wTerm iTerm cTerm : NumTerm) : TermPredForm :=
  let all1 := TermPredForm.allOnes (rowBV W iTerm wTerm)
  (leBoundPred wTerm).imp
    ((all1.imp (halvingPairPred H nTerm cTerm true)).and
      (all1.neg.imp (halvingPairPred H nTerm cTerm false)))

private def v0_halving_carry_inv (X C H W : Nat) (nTerm wTerm iTerm cTerm kTerm : NumTerm)
    (idxVar : Nat) (hidx : max nTerm.maxVar wTerm.maxVar < idxVar) :
    V0ExtProof [unaryCountForm X C nTerm, halvingForm H nTerm wTerm,
      numOnesCompForm C H W nTerm wTerm idxVar, .lt iTerm nTerm, .lt cTerm nTerm,
      .mem (unaryCountIdx nTerm iTerm cTerm) C, .le kTerm wTerm]
      [.and
        (.imp ((TermPredForm.allOnes (rowBV W iTerm wTerm)).pred kTerm)
          (halvingPairForm H nTerm kTerm cTerm true))
        (.imp (.neg ((TermPredForm.allOnes (rowBV W iTerm wTerm)).pred kTerm))
          (halvingPairForm H nTerm kTerm cTerm false))] := by
  let A := rowBV W iTerm wTerm
  let all1 := TermPredForm.allOnes A
  let n1 := NumTerm.add nTerm .one
  let c1 := NumTerm.add cTerm .one
  let P := carryHalvingInvPred H W nTerm wTerm iTerm cTerm
  have hci : V0ExtProof [.lt iTerm nTerm] [.lt iTerm n1] :=
    v0A1 (.lt iTerm nTerm) (.lt iTerm n1) rfl rfl fun _ _ h => by
      dsimp only [satArithAtomP, n1, NumTerm.evalLen] at *; omega
  have hcc : V0ExtProof [.lt cTerm nTerm] [.lt cTerm n1] :=
    v0A1 (.lt cTerm nTerm) (.lt cTerm n1) rfl rfl fun _ _ h => by
      dsimp only [satArithAtomP, n1, NumTerm.evalLen] at *; omega
  have hcc1 : V0ExtProof [.lt cTerm nTerm] [.lt c1 n1] :=
    v0A1 (.lt cTerm nTerm) (.lt c1 n1) rfl rfl fun _ _ h => by
      dsimp only [satArithAtomP, c1, n1, NumTerm.evalLen] at *; omega
  have hind : V0ExtProof [unaryCountForm X C nTerm, halvingForm H nTerm wTerm,
      numOnesCompForm C H W nTerm wTerm idxVar, .lt iTerm nTerm, .lt cTerm nTerm,
      .mem (unaryCountIdx nTerm iTerm cTerm) C] [P.pred kTerm] := by
    refine v0IndPred P _ [] kTerm ?_ ?_
    · change V0ExtProof _ [.imp (.le .zero wTerm)
        (.and (.imp (all1.pred .zero) (halvingPairForm H nTerm .zero cTerm true))
          (.imp (.neg (all1.pred .zero)) (halvingPairForm H nTerm .zero cTerm false)))]
      refine v0ImpR _ _ ?_
      refine v0Cut1 (.lt cTerm n1) (v0W hcc (by v0m) (by v0m)) ?_
      refine v0Cut1 (.lt c1 n1) (v0W hcc1 (by v0m) (by v0m)) ?_
      refine v0Cut1 (.mem (halvingIdx nTerm .zero cTerm cTerm) H)
        (ldIffMPR _ _ (v0W (v0_halving_base H nTerm wTerm cTerm cTerm) (by v0m) (by v0m))
          (v0ATrue (.eq cTerm cTerm) rfl (fun _ _ => rfl) List.mem_cons_self)) ?_
      refine v0Cut1 (.mem (halvingIdx nTerm .zero c1 c1) H)
        (ldIffMPR _ _ (v0W (v0_halving_base H nTerm wTerm c1 c1) (by v0m) (by v0m))
          (v0ATrue (.eq c1 c1) rfl (fun _ _ => rfl) List.mem_cons_self)) ?_
      refine v0Cut1 (halvingPairForm H nTerm .zero cTerm true)
        (v0W (v0_halvingPair_intro H nTerm .zero cTerm cTerm true)
          (by dsimp only [halvingShift, c1]; v0m) (by v0m)) ?_
      refine v0Cut1 (all1.pred .zero) (v0W (v0_allOnes_zero A) (by v0m) (by v0m)) ?_
      exact v0W (buildV0ExtTT
        (v0EnvOf [all1.pred .zero, halvingPairForm H nTerm .zero cTerm true,
          halvingPairForm H nTerm .zero cTerm false]) 3
        [.atom 0, .atom 1]
        [.and (.imp (.atom 0) (.atom 1)) (.imp (.neg (.atom 0)) (.atom 2))] rfl) (by v0m) (by v0m)
    · intro z hz
      let z1 := NumTerm.add (.var z) .one
      change V0ExtProof _ [.imp (.le z1 wTerm)
        (.and (.imp (all1.pred z1) (halvingPairForm H nTerm z1 cTerm true))
          (.imp (.neg (all1.pred z1)) (halvingPairForm H nTerm z1 cTerm false)))]
      refine v0ImpR _ _ ?_
      refine v0Cut1 (.lt iTerm n1) (v0W hci (by v0m) (by v0m)) ?_
      refine v0Cut1 (.lt cTerm n1) (v0W hcc (by v0m) (by v0m)) ?_
      refine v0Cut1 (.lt c1 n1) (v0W hcc1 (by v0m) (by v0m)) ?_
      refine v0Cut1 (.lt (.var z) wTerm)
        (v0A1 (.le z1 wTerm) (.lt (.var z) wTerm) rfl rfl fun _ _ h => by
          dsimp only [satArithAtomP, z1, NumTerm.evalLen] at *; omega) ?_
      refine v0Cut1 (.le (.var z) wTerm)
        (v0A1 (.lt (.var z) wTerm) (.le (.var z) wTerm) rfl rfl fun _ _ h => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega) ?_
      refine v0Cut1 (.and (.imp (all1.pred (.var z)) (halvingPairForm H nTerm (.var z) cTerm true))
          (.imp (.neg (all1.pred (.var z))) (halvingPairForm H nTerm (.var z) cTerm false)))
        (v0ImpElim (.le (.var z) wTerm) _
          (v0W (.ax (P.pred (.var z)))
            (by v0m)
            (by
              dsimp only [P, carryHalvingInvPred, leBoundPred, halvingPairPred,
                TermPredForm.imp, TermPredForm.and, TermPredForm.or, TermPredForm.neg]
              v0m))
          (v0W (.ax (.le (.var z) wTerm)) (by v0m) (by v0m))) ?_
      refine v0AndL _ _ ?_
      refine v0Cut1 ((all1.pred z1).iff (.and (all1.pred (.var z)) (A.bitAt (.var z))))
        (v0W (v0_allOnes_succ A (.var z)) (by v0m) (by v0m)) ?_
      refine v0Cut1 ((A.bitAt (.var z)).iff (halvingOddAtForm H nTerm (.var z) cTerm))
        (v0W (v0_numOnesComp_bit X C H W nTerm wTerm iTerm (.var z) cTerm idxVar hidx)
          (by v0m) (by v0m)) ?_
      refine v0Cut1 (.or (all1.pred (.var z)) (.neg (all1.pred (.var z))))
        (v0W (buildV0ExtTT (v0EnvOf [all1.pred (.var z)]) 1 [] [.or (.atom 0) (.neg (.atom 0))] rfl)
          (by v0m) (by v0m)) ?_
      refine .orL _ _ ?_ ?_
      · -- Case all1.pred z holds
        refine v0Cut1 (halvingPairForm H nTerm (.var z) cTerm true)
          (v0ImpElim (all1.pred (.var z)) _
            (v0W (.ax (.imp (all1.pred (.var z)) (halvingPairForm H nTerm (.var z) cTerm true)))
              (by v0m) (by v0m))
            (v0W (.ax (all1.pred (.var z))) (by v0m) (by v0m))) ?_
        refine v0_halvingPair_elim H nTerm (.var z) cTerm true
          (max z (max idxVar (max nTerm.maxVar (max wTerm.maxVar (max iTerm.maxVar cTerm.maxVar)))))
          List.mem_cons_self fun m hm => ?_
        dsimp only [halvingShift]
        refine v0Cut1 _ (v0W (v0_div2_exists (.var m)) (by v0m) (by v0m)) ?_
        refine ldBExElimBnd ((NumTerm.var m).maxVar + 1) (.add (.var m) .one) _ (m + 1)
          (fun q => .or (.eq (.add (.var q) (.var q)) (.var m))
                        (.eq (.add (.add (.var q) (.var q)) .one) (.var m)))
          (fun q _ => ⟨fun _ _ _ => by
              dsimp only [evalSub, NumTerm.evalLen]
              rw [updateEnv_same, updateEnv_ne _ _ (by dsimp only [NumTerm.maxVar]; omega)]; rfl,
            fun _ _ _ => by
              dsimp only [evalSub, NumTerm.evalLen]
              rw [updateEnv_same, updateEnv_ne _ _ (by dsimp only [NumTerm.maxVar]; omega)]; rfl⟩)
          fun q _ => v0SwapL _ _ ?_
        refine v0Cut1 (.lt (.var m) n1)
          (v0A1 (.lt (.var m) nTerm) (.lt (.var m) n1) rfl rfl fun _ _ h => by
            dsimp only [satArithAtomP, n1, NumTerm.evalLen] at *; omega) ?_
        refine v0Cut1 (.lt (.add (.var m) .one) n1)
          (v0A1 (.lt (.var m) nTerm) (.lt (.add (.var m) .one) n1) rfl rfl fun _ _ h => by
            dsimp only [satArithAtomP, n1, NumTerm.evalLen] at *; omega) ?_
        refine v0Cut1 (.lt (.var q) nTerm)
          (v0A2 (.lt (.var q) (.add (.var m) .one)) (.lt (.var m) nTerm) (.lt (.var q) nTerm)
            rfl rfl rfl fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega) ?_
        refine v0Cut1 (.lt (.var q) n1)
          (v0A1 (.lt (.var q) nTerm) (.lt (.var q) n1) rfl rfl fun _ _ h => by
            dsimp only [satArithAtomP, n1, NumTerm.evalLen] at *; omega) ?_
        refine v0Cut1 (.lt (.add (.var q) .one) n1)
          (v0A1 (.lt (.var q) nTerm) (.lt (.add (.var q) .one) n1) rfl rfl fun _ _ h => by
            dsimp only [satArithAtomP, n1, NumTerm.evalLen] at *; omega) ?_
        refine v0Cut1 (.mem (halvingIdx nTerm z1 cTerm (.var q)) H)
          (v0W (v0_halving_step_fwd H nTerm wTerm (.var z) cTerm (.var m) (.var q)) (by v0m) (by v0m)) ?_
        refine ldWL (Γ := [.or (.eq (.add (.var q) (.var q)) (.var m))
            (.eq (.add (.add (.var q) (.var q)) .one) (.var m)),
          halvingForm H nTerm wTerm, .lt (.var z) wTerm, .le (.var z) wTerm, .lt cTerm n1, .lt c1 n1,
          .lt (.var m) n1, .lt (.add (.var m) .one) n1, .lt (.var q) nTerm, .lt (.var q) n1,
          .lt (.add (.var q) .one) n1,
          .mem (halvingIdx nTerm (.var z) cTerm (.var m)) H,
          .mem (halvingIdx nTerm (.var z) c1 (.add (.var m) .one)) H,
          .mem (halvingIdx nTerm z1 cTerm (.var q)) H,
          all1.pred (.var z),
          (all1.pred z1).iff (.and (all1.pred (.var z)) (A.bitAt (.var z))),
          (A.bitAt (.var z)).iff (halvingOddAtForm H nTerm (.var z) cTerm)])
          (.orL _ _ ?_ ?_) (by v0m)
        · -- Subcase 2q = m
          refine v0Cut1 (.or (.eq (.add (.var q) (.var q)) (.add (.var m) .one))
              (.eq (.add (.add (.var q) (.var q)) .one) (.add (.var m) .one)))
            (.orR₂ _ _ (v0A1 (.eq (.add (.var q) (.var q)) (.var m))
              (.eq (.add (.add (.var q) (.var q)) .one) (.add (.var m) .one))
              rfl rfl fun _ _ h => by dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega)) ?_
          refine v0Cut1 (.mem (halvingIdx nTerm z1 c1 (.var q)) H)
            (v0W (v0_halving_step_fwd H nTerm wTerm (.var z) c1 (.add (.var m) .one) (.var q))
              (by v0m) (by v0m)) ?_
          refine v0Cut1 (halvingPairForm H nTerm z1 cTerm false)
            (v0W (v0_halvingPair_intro H nTerm z1 cTerm (.var q) false)
              (by dsimp only [halvingShift, c1]; v0m) (by v0m)) ?_
          refine v0Cut1 (.neg (halvingOddAtForm H nTerm (.var z) cTerm))
            (.negR _ (v0W (v0_halvingOdd_of_even H nTerm wTerm (.var z) cTerm (.var m) (.var q))
              (by v0m) (by v0m))) ?_
          exact v0W (buildV0ExtTT
            (v0EnvOf [all1.pred (.var z), all1.pred z1, A.bitAt (.var z),
              halvingOddAtForm H nTerm (.var z) cTerm,
              halvingPairForm H nTerm z1 cTerm true, halvingPairForm H nTerm z1 cTerm false]) 6
            [.iff (.atom 1) (.and (.atom 0) (.atom 2)), .iff (.atom 2) (.atom 3),
             .neg (.atom 3), .atom 5]
            [.and (.imp (.atom 1) (.atom 4)) (.imp (.neg (.atom 1)) (.atom 5))] rfl)
            (by v0m) (by v0m)
        · -- Subcase 2q + 1 = m
          let q1 := NumTerm.add (.var q) .one
          refine v0Cut1 (.or (.eq (.add q1 q1) (.add (.var m) .one))
              (.eq (.add (.add q1 q1) .one) (.add (.var m) .one)))
            (.orR₁ _ _ (v0A1 (.eq (.add (.add (.var q) (.var q)) .one) (.var m))
              (.eq (.add q1 q1) (.add (.var m) .one))
              rfl rfl fun _ _ h => by dsimp only [satArithAtomP, q1, NumTerm.evalLen] at *; omega)) ?_
          refine v0Cut1 (.mem (halvingIdx nTerm z1 c1 q1) H)
            (v0W (v0_halving_step_fwd H nTerm wTerm (.var z) c1 (.add (.var m) .one) q1)
              (by v0m) (by v0m)) ?_
          refine v0Cut1 (halvingPairForm H nTerm z1 cTerm true)
            (v0W (v0_halvingPair_intro H nTerm z1 cTerm (.var q) true)
              (by dsimp only [halvingShift, c1, q1]; v0m) (by v0m)) ?_
          refine v0Cut1 (halvingOddAtForm H nTerm (.var z) cTerm)
            (v0W (v0_halvingOdd_of_odd H nTerm (.var z) cTerm (.var m) (.var q)) (by v0m) (by v0m)) ?_
          exact v0W (buildV0ExtTT
            (v0EnvOf [all1.pred (.var z), all1.pred z1, A.bitAt (.var z),
              halvingOddAtForm H nTerm (.var z) cTerm,
              halvingPairForm H nTerm z1 cTerm true, halvingPairForm H nTerm z1 cTerm false]) 6
            [.atom 0, .iff (.atom 1) (.and (.atom 0) (.atom 2)), .iff (.atom 2) (.atom 3),
             .atom 3, .atom 4]
            [.and (.imp (.atom 1) (.atom 4)) (.imp (.neg (.atom 1)) (.atom 5))] rfl)
            (by v0m) (by v0m)
      · -- Case ¬all1.pred z holds
        refine v0Cut1 (halvingPairForm H nTerm (.var z) cTerm false)
          (v0ImpElim (.neg (all1.pred (.var z))) _
            (v0W (.ax (.imp (.neg (all1.pred (.var z))) (halvingPairForm H nTerm (.var z) cTerm false)))
              (by v0m) (by v0m))
            (v0W (.ax (.neg (all1.pred (.var z)))) (by v0m) (by v0m))) ?_
        refine v0_halvingPair_elim H nTerm (.var z) cTerm false
          (max z (max idxVar (max nTerm.maxVar (max wTerm.maxVar (max iTerm.maxVar cTerm.maxVar)))))
          List.mem_cons_self fun m _ => ?_
        dsimp only [halvingShift]; change V0ExtProof (_ :: _ :: .mem (halvingIdx nTerm (.var z) c1 (.var m)) H :: _) _
        refine v0Cut1 _ (v0W (v0_div2_exists (.var m)) (by v0m) (by v0m)) ?_
        refine ldBExElimBnd ((NumTerm.var m).maxVar + 1) (.add (.var m) .one) _ (m + 1)
          (fun q => .or (.eq (.add (.var q) (.var q)) (.var m))
                        (.eq (.add (.add (.var q) (.var q)) .one) (.var m)))
          (fun q _ => ⟨fun _ _ _ => by
              dsimp only [evalSub, NumTerm.evalLen]
              rw [updateEnv_same, updateEnv_ne _ _ (by dsimp only [NumTerm.maxVar]; omega)]; rfl,
            fun _ _ _ => by
              dsimp only [evalSub, NumTerm.evalLen]
              rw [updateEnv_same, updateEnv_ne _ _ (by dsimp only [NumTerm.maxVar]; omega)]; rfl⟩)
          fun q _ => v0SwapL _ _ ?_
        refine v0Cut1 (.lt (.var m) n1)
          (v0A1 (.lt (.var m) nTerm) (.lt (.var m) n1) rfl rfl fun _ _ h => by
            dsimp only [satArithAtomP, n1, NumTerm.evalLen] at *; omega) ?_
        refine v0Cut1 (.lt (.var q) nTerm)
          (v0A2 (.lt (.var q) (.add (.var m) .one)) (.lt (.var m) nTerm) (.lt (.var q) nTerm)
            rfl rfl rfl fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega) ?_
        refine v0Cut1 (.lt (.var q) n1)
          (v0A1 (.lt (.var q) nTerm) (.lt (.var q) n1) rfl rfl fun _ _ h => by
            dsimp only [satArithAtomP, n1, NumTerm.evalLen] at *; omega) ?_
        refine v0Cut1 (.mem (halvingIdx nTerm z1 cTerm (.var q)) H)
          (v0W (v0_halving_step_fwd H nTerm wTerm (.var z) cTerm (.var m) (.var q)) (by v0m) (by v0m)) ?_
        refine v0Cut1 (.mem (halvingIdx nTerm z1 c1 (.var q)) H)
          (v0W (v0_halving_step_fwd H nTerm wTerm (.var z) c1 (.var m) (.var q)) (by v0m) (by v0m)) ?_
        refine v0Cut1 (halvingPairForm H nTerm z1 cTerm false)
          (v0W (v0_halvingPair_intro H nTerm z1 cTerm (.var q) false)
            (by dsimp only [halvingShift, c1]; v0m) (by v0m)) ?_
        exact v0W (buildV0ExtTT
          (v0EnvOf [all1.pred (.var z), all1.pred z1, A.bitAt (.var z),
            halvingPairForm H nTerm z1 cTerm true, halvingPairForm H nTerm z1 cTerm false]) 5
          [.neg (.atom 0), .iff (.atom 1) (.and (.atom 0) (.atom 2)), .atom 4]
          [.and (.imp (.atom 1) (.atom 3)) (.imp (.neg (.atom 1)) (.atom 4))] rfl)
          (by v0m) (by v0m)
  exact v0ImpElim (.le kTerm wTerm) _
    (v0W hind (by v0m)
      (by
        dsimp only [P, carryHalvingInvPred, leBoundPred, halvingPairPred,
          TermPredForm.imp, TermPredForm.and, TermPredForm.or, TermPredForm.neg]
        v0m))
    (v0W (.ax (.le kTerm wTerm)) (by v0m) (by v0m))

/-- `V⁰` derives `numOnesForm X W nTerm wTerm` from `unaryCountForm X C nTerm`,
`halvingForm H nTerm wTerm`, and `numOnesCompForm C H W nTerm wTerm idxVar`. -/
def v0_extract_numOnes (X C H W : Nat) (nTerm wTerm : NumTerm)
    (idxVar : Nat) (hidx : max nTerm.maxVar wTerm.maxVar < idxVar) :
    V0ExtProof [unaryCountForm X C nTerm, halvingForm H nTerm wTerm,
      numOnesCompForm C H W nTerm wTerm idxVar]
      [numOnesForm X W nTerm wTerm] := by
  let iv := max nTerm.maxVar wTerm.maxVar + 1
  let n1 := NumTerm.add nTerm .one
  refine .andR _ _ (v0_numOnes_base X C H W nTerm wTerm idxVar hidx) ?_
  refine ldBAllIntroBnd iv nTerm
    (.and
      (.imp (.neg (.mem (.var iv) X))
        (binEqForm (rowBV W (.add (.var iv) .one) wTerm) (rowBV W (.var iv) wTerm) wTerm))
      (.imp (.mem (.var iv) X)
        (binSuccForm (rowBV W (.var iv) wTerm) (rowBV W (.add (.var iv) .one) wTerm) wTerm)))
    (max idxVar (max nTerm.maxVar wTerm.maxVar) + 4)
    (fun i => .and
      (.imp (.neg (.mem (.var i) X))
        (binEqForm (rowBV W (.add (.var i) .one) wTerm) (rowBV W (.var i) wTerm) wTerm))
      (.imp (.mem (.var i) X)
        (binSuccForm (rowBV W (.var i) wTerm) (rowBV W (.add (.var i) .one) wTerm) wTerm)))
    (fun i hi => by
      let s0 := updateEnv NumTerm.var iv (.var i)
      have hw0 : ∀ ρ L, evalSub s0 ρ L wTerm = evalSub NumTerm.var ρ L wTerm := fun ρ L => by
        rw [evalSub_upd1_fresh iv (t := wTerm) (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
      have hi0 : ∀ ρ L, evalSub s0 ρ L (.var iv) = evalSub NumTerm.var ρ L (.var i) := fun _ _ => by
        dsimp only [s0, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl
      have hbeq : SameArithShapeEnv [] s0 NumTerm.var
          (binEqForm (rowBV W (.add (.var iv) .one) wTerm) (rowBV W (.var iv) wTerm) wTerm)
          (binEqForm (rowBV W (.add (.var i) .one) wTerm) (rowBV W (.var i) wTerm) wTerm) := by
        let k1 := max (max (max (NumTerm.add (.var iv) .one).maxVar wTerm.maxVar)
          (max (NumTerm.var iv).maxVar wTerm.maxVar)) wTerm.maxVar + 1
        let k2 := max (max (max (NumTerm.add (.var i) .one).maxVar wTerm.maxVar)
          (max (NumTerm.var i).maxVar wTerm.maxVar)) wTerm.maxVar + 1
        change SameArithShapeEnv [] s0 NumTerm.var
          (.bAll k1 wTerm (.iff (.mem (.add (.mul (.add (.var iv) .one) wTerm) (.var k1)) W)
            (.mem (.add (.mul (.var iv) wTerm) (.var k1)) W)))
          (.bAll k2 wTerm (.iff (.mem (.add (.mul (.add (.var i) .one) wTerm) (.var k2)) W)
            (.mem (.add (.mul (.var i) wTerm) (.var k2)) W)))
        refine ⟨fun ρ L _ => hw0 ρ L, fun sk => ?_⟩
        set e1 := updateEnv s0 k1 sk; set e2 := updateEnv NumTerm.var k2 sk
        have hw1 : ∀ ρ L, evalSub e1 ρ L wTerm = evalSub e2 ρ L wTerm := fun ρ L => by
          rw [evalSub_upd1_congr s0 k1 sk wTerm (by dsimp +zetaDelta only []; omega),
              evalSub_upd1_congr NumTerm.var k2 sk wTerm (by dsimp +zetaDelta only []; omega), hw0 ρ L]
        have hi1 : ∀ ρ L, evalSub e1 ρ L (.var iv) = evalSub e2 ρ L (.var i) := fun _ _ => by
          dsimp only [e1, e2, s0, evalSub, NumTerm.evalLen]
          rw [updateEnv_ne _ _ (show iv ≠ k1 by dsimp +zetaDelta only [NumTerm.maxVar]; omega),
              updateEnv_same,
              updateEnv_ne _ _ (show i ≠ k2 by dsimp +zetaDelta only [NumTerm.maxVar]; omega)]
        have hk1 : ∀ ρ L, evalSub e1 ρ L (.var k1) = evalSub e2 ρ L (.var k2) := fun _ _ => by
          dsimp only [e1, e2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
        exact sameShape_iff
          ⟨rfl, fun ρ L _ => by simp only [evalSub_add_eq, evalSub_mul_eq, evalSub_one_eq, hi1 ρ L, hw1 ρ L, hk1 ρ L]⟩
          ⟨rfl, fun ρ L _ => by simp only [evalSub_add_eq, evalSub_mul_eq, hi1 ρ L, hw1 ρ L, hk1 ρ L]⟩
      have hbsucc : SameArithShapeEnv [] s0 NumTerm.var
          (binSuccForm (rowBV W (.var iv) wTerm) (rowBV W (.add (.var iv) .one) wTerm) wTerm)
          (binSuccForm (rowBV W (.var i) wTerm) (rowBV W (.add (.var i) .one) wTerm) wTerm) := by
        let k1 := max (max (max (NumTerm.var iv).maxVar wTerm.maxVar)
          (max (NumTerm.add (.var iv) .one).maxVar wTerm.maxVar)) wTerm.maxVar + 1
        let k2 := max (max (max (NumTerm.var i).maxVar wTerm.maxVar)
          (max (NumTerm.add (.var i) .one).maxVar wTerm.maxVar)) wTerm.maxVar + 1
        change SameArithShapeEnv [] s0 NumTerm.var
          (.bAll k1 wTerm (.iff (.mem (.add (.mul (.add (.var iv) .one) wTerm) (.var k1)) W)
            ((SigmaB0Form.mem (.add (.mul (.var iv) wTerm) (.var k1)) W).xorForm
              (.bAll (k1 + 1) (.var k1) (.mem (.add (.mul (.var iv) wTerm) (.var (k1 + 1))) W)))))
          (.bAll k2 wTerm (.iff (.mem (.add (.mul (.add (.var i) .one) wTerm) (.var k2)) W)
            ((SigmaB0Form.mem (.add (.mul (.var i) wTerm) (.var k2)) W).xorForm
              (.bAll (k2 + 1) (.var k2) (.mem (.add (.mul (.var i) wTerm) (.var (k2 + 1))) W)))))
        refine ⟨fun ρ L _ => hw0 ρ L, fun sk => ?_⟩
        set e1 := updateEnv s0 k1 sk; set e2 := updateEnv NumTerm.var k2 sk
        have hw1 : ∀ ρ L, evalSub e1 ρ L wTerm = evalSub e2 ρ L wTerm := fun ρ L => by
          rw [evalSub_upd1_congr s0 k1 sk wTerm (by dsimp +zetaDelta only []; omega),
              evalSub_upd1_congr NumTerm.var k2 sk wTerm (by dsimp +zetaDelta only []; omega), hw0 ρ L]
        have hi1 : ∀ ρ L, evalSub e1 ρ L (.var iv) = evalSub e2 ρ L (.var i) := fun _ _ => by
          dsimp only [e1, e2, s0, evalSub, NumTerm.evalLen]
          rw [updateEnv_ne _ _ (show iv ≠ k1 by dsimp +zetaDelta only [NumTerm.maxVar]; omega),
              updateEnv_same,
              updateEnv_ne _ _ (show i ≠ k2 by dsimp +zetaDelta only [NumTerm.maxVar]; omega)]
        have hk1 : ∀ ρ L, evalSub e1 ρ L (.var k1) = evalSub e2 ρ L (.var k2) := fun _ _ => by
          dsimp only [e1, e2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
        have hB : SameArithShapeEnv [] e1 e2
            (.mem (.add (.mul (.add (.var iv) .one) wTerm) (.var k1)) W)
            (.mem (.add (.mul (.add (.var i) .one) wTerm) (.var k2)) W) :=
          ⟨rfl, fun ρ L _ => by simp only [evalSub_add_eq, evalSub_mul_eq, evalSub_one_eq, hi1 ρ L, hw1 ρ L, hk1 ρ L]⟩
        have hA : SameArithShapeEnv [] e1 e2
            (.mem (.add (.mul (.var iv) wTerm) (.var k1)) W)
            (.mem (.add (.mul (.var i) wTerm) (.var k2)) W) :=
          ⟨rfl, fun ρ L _ => by simp only [evalSub_add_eq, evalSub_mul_eq, hi1 ρ L, hw1 ρ L, hk1 ρ L]⟩
        have hAll : SameArithShapeEnv [] e1 e2
            (.bAll (k1 + 1) (.var k1) (.mem (.add (.mul (.var iv) wTerm) (.var (k1 + 1))) W))
            (.bAll (k2 + 1) (.var k2) (.mem (.add (.mul (.var i) wTerm) (.var (k2 + 1))) W)) :=
          ⟨fun ρ L _ => hk1 ρ L, fun sj => ⟨rfl, fun ρ L _ => by
            simp only [evalSub_add_eq, evalSub_mul_eq]
            have hw2 : evalSub (updateEnv e1 (k1 + 1) sj) ρ L wTerm =
                evalSub (updateEnv e2 (k2 + 1) sj) ρ L wTerm := by
              rw [evalSub_upd1_congr e1 (k1 + 1) sj wTerm (by dsimp +zetaDelta only []; omega),
                  evalSub_upd1_congr e2 (k2 + 1) sj wTerm (by dsimp +zetaDelta only []; omega), hw1 ρ L]
            have hi2 : evalSub (updateEnv e1 (k1 + 1) sj) ρ L (.var iv) =
                evalSub (updateEnv e2 (k2 + 1) sj) ρ L (.var i) := by
              dsimp only [evalSub, NumTerm.evalLen]
              rw [updateEnv_ne _ _ (show iv ≠ k1 + 1 by dsimp +zetaDelta only [NumTerm.maxVar]; omega),
                  updateEnv_ne _ _ (show i ≠ k2 + 1 by dsimp +zetaDelta only [NumTerm.maxVar]; omega)]
              exact hi1 ρ L
            have hj2 : evalSub (updateEnv e1 (k1 + 1) sj) ρ L (.var (k1 + 1)) =
                evalSub (updateEnv e2 (k2 + 1) sj) ρ L (.var (k2 + 1)) := by
              dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
            rw [hi2, hw2, hj2]⟩⟩
        exact sameShape_iff hB ⟨⟨hA, hAll⟩, ⟨hA, hAll⟩⟩
      exact ⟨sameShape_imp ⟨rfl, fun ρ L _ => hi0 ρ L⟩ hbeq,
        sameShape_imp ⟨rfl, fun ρ L _ => hi0 ρ L⟩ hbsucc⟩)
    fun i hi => ?_
  let iTerm := NumTerm.var i
  let i1 := NumTerm.add iTerm .one
  refine v0Cut1 (.le iTerm nTerm)
    (v0A1 (.lt iTerm nTerm) (.le iTerm nTerm) rfl rfl fun _ _ h => by
      dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega) ?_
  refine v0Cut1 (.lt iTerm n1)
    (v0A1 (.lt iTerm nTerm) (.lt iTerm n1) rfl rfl fun _ _ h => by
      dsimp only [satArithAtomP, n1, NumTerm.evalLen] at *; omega) ?_
  refine v0Cut1 (.lt i1 n1)
    (v0A1 (.lt iTerm nTerm) (.lt i1 n1) rfl rfl fun _ _ h => by
      dsimp only [satArithAtomP, i1, n1, NumTerm.evalLen] at *; omega) ?_
  refine v0Cut1 (.and (unaryCountExForm C nTerm iTerm) (unaryCountUniqAtForm C nTerm iTerm))
    (v0ImpElim (.le iTerm nTerm) _
      (v0W (v0_unaryCount_inv X C nTerm iTerm) (by v0m) (by dsimp only [unaryCountInvPred]; v0m))
      (v0W (.ax (.le iTerm nTerm)) (by v0m) (by v0m))) ?_
  refine v0AndL _ _ ?_
  let cv0 := max nTerm.maxVar iTerm.maxVar + 1
  refine ldBExElimBnd cv0 i1 (.mem (unaryCountIdx nTerm iTerm (.var cv0)) C)
    (max i (max idxVar (max nTerm.maxVar wTerm.maxVar)) + 2)
    (fun c => .mem (unaryCountIdx nTerm iTerm (.var c)) C)
    (fun c hc => ⟨rfl, fun ρ L _ => by
      dsimp only [unaryCountIdx]
      simp only [evalSub_add_eq, evalSub_mul_eq, evalSub_one_eq]
      rw [evalSub_upd1_fresh cv0 (t := nTerm) (by dsimp +zetaDelta only []; omega),
          evalSub_upd1_fresh cv0 (t := iTerm) (by dsimp +zetaDelta only [NumTerm.maxVar]; omega),
          evalSub_id_eq, evalSub_id_eq]
      dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl⟩)
    fun c hc => v0SwapL _ _ ?_
  let cTerm := NumTerm.var c
  let c1 := NumTerm.add cTerm .one
  refine v0Cut1 (.lt cTerm nTerm)
    (v0A2 (.lt cTerm i1) (.lt iTerm nTerm) (.lt cTerm nTerm) rfl rfl rfl fun _ _ h1 h2 => by
      dsimp only [satArithAtomP, i1, NumTerm.evalLen] at *; omega) ?_
  refine v0Cut1 (.lt cTerm n1)
    (v0A1 (.lt cTerm nTerm) (.lt cTerm n1) rfl rfl fun _ _ h => by
      dsimp only [satArithAtomP, n1, NumTerm.evalLen] at *; omega) ?_
  refine v0Cut1 (.lt c1 n1)
    (v0A1 (.lt cTerm nTerm) (.lt c1 n1) rfl rfl fun _ _ h => by
      dsimp only [satArithAtomP, c1, n1, NumTerm.evalLen] at *; omega) ?_
  refine .andR _ _ ?_ ?_
  · -- Branch ¬X[i]
    refine v0ImpR _ _ ?_
    refine v0Cut1 (.mem (unaryCountIdx nTerm i1 cTerm) C)
      (v0W (v0_unaryCount_fwd_zero X C nTerm iTerm cTerm) (by v0m) (by v0m)) ?_
    refine v0_binEq_intro (rowBV W i1 wTerm) (rowBV W iTerm wTerm) wTerm _ [] fun z _ => ?_
    refine v0Cut1 (((rowBV W iTerm wTerm).bitAt (.var z)).iff (halvingOddAtForm H nTerm (.var z) cTerm))
      (v0W (v0_numOnesComp_bit X C H W nTerm wTerm iTerm (.var z) cTerm idxVar hidx) (by v0m) (by v0m)) ?_
    refine v0Cut1 (((rowBV W i1 wTerm).bitAt (.var z)).iff (halvingOddAtForm H nTerm (.var z) cTerm))
      (v0W (v0_numOnesComp_bit X C H W nTerm wTerm i1 (.var z) cTerm idxVar hidx) (by v0m) (by v0m)) ?_
    exact v0W (buildV0ExtTT
      (v0EnvOf [(rowBV W i1 wTerm).bitAt (.var z), (rowBV W iTerm wTerm).bitAt (.var z),
        halvingOddAtForm H nTerm (.var z) cTerm]) 3
      [.iff (.atom 0) (.atom 2), .iff (.atom 1) (.atom 2)] [.iff (.atom 0) (.atom 1)] rfl)
      (by v0m) (by v0m)
  · -- Branch X[i]
    refine v0ImpR _ _ ?_
    refine v0Cut1 (.mem (unaryCountIdx nTerm i1 c1) C)
      (v0W (v0_unaryCount_fwd_one X C nTerm iTerm cTerm) (by v0m) (by v0m)) ?_
    let A := rowBV W iTerm wTerm
    let B := rowBV W i1 wTerm
    let all1 := TermPredForm.allOnes A
    refine v0_binSucc_intro A B wTerm _ [] fun z hz => ?_
    refine v0Cut1 (.le (.var z) wTerm)
      (v0A1 (.lt (.var z) wTerm) (.le (.var z) wTerm) rfl rfl fun _ _ h => by
        dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega) ?_
    refine v0Cut1 ((A.bitAt (.var z)).iff (halvingOddAtForm H nTerm (.var z) cTerm))
      (v0W (v0_numOnesComp_bit X C H W nTerm wTerm iTerm (.var z) cTerm idxVar hidx) (by v0m) (by v0m)) ?_
    refine v0Cut1 ((B.bitAt (.var z)).iff (halvingOddAtForm H nTerm (.var z) c1))
      (v0W (v0_numOnesComp_bit X C H W nTerm wTerm i1 (.var z) c1 idxVar hidx) (by v0m) (by v0m)) ?_
    refine v0Cut1 (.and (.imp (all1.pred (.var z)) (halvingPairForm H nTerm (.var z) cTerm true))
        (.imp (.neg (all1.pred (.var z))) (halvingPairForm H nTerm (.var z) cTerm false)))
      (v0W (v0_halving_carry_inv X C H W nTerm wTerm iTerm cTerm (.var z) idxVar hidx)
        (by v0m) (by v0m)) ?_
    refine v0AndL _ _ ?_
    refine v0Cut1 (.or (all1.pred (.var z)) (.neg (all1.pred (.var z))))
      (v0W (buildV0ExtTT (v0EnvOf [all1.pred (.var z)]) 1 [] [.or (.atom 0) (.neg (.atom 0))] rfl)
        (by v0m) (by v0m)) ?_
    refine .orL _ _ ?_ ?_
    · -- all1.pred z holds: B[z] ↔ ¬A[z]
      refine v0Cut1 (halvingPairForm H nTerm (.var z) cTerm true)
        (v0ImpElim (all1.pred (.var z)) _
          (v0W (.ax (.imp (all1.pred (.var z)) (halvingPairForm H nTerm (.var z) cTerm true)))
            (by v0m) (by v0m))
          (v0W (.ax (all1.pred (.var z))) (by v0m) (by v0m))) ?_
      refine v0_halvingPair_elim H nTerm (.var z) cTerm true
        (max z (max c (max i (max idxVar (max nTerm.maxVar wTerm.maxVar)))))
        List.mem_cons_self fun m _ => ?_
      dsimp only [halvingShift, ↓reduceIte]
      refine v0Cut1 _ (v0W (v0_div2_exists (.var m)) (by v0m) (by v0m)) ?_
      refine ldBExElimBnd ((NumTerm.var m).maxVar + 1) (.add (.var m) .one) _ (m + 1)
        (fun q => .or (.eq (.add (.var q) (.var q)) (.var m))
                      (.eq (.add (.add (.var q) (.var q)) .one) (.var m)))
        (fun q _ => ⟨fun _ _ _ => by
            dsimp only [evalSub, NumTerm.evalLen]
            rw [updateEnv_same, updateEnv_ne _ _ (by dsimp only [NumTerm.maxVar]; omega)]; rfl,
          fun _ _ _ => by
            dsimp only [evalSub, NumTerm.evalLen]
            rw [updateEnv_same, updateEnv_ne _ _ (by dsimp only [NumTerm.maxVar]; omega)]; rfl⟩)
        fun q _ => v0SwapL _ _ ?_
      refine v0Cut1 (.lt (.var m) n1)
        (v0A1 (.lt (.var m) nTerm) (.lt (.var m) n1) rfl rfl fun _ _ h => by
          dsimp only [satArithAtomP, n1, NumTerm.evalLen] at *; omega) ?_
      refine v0Cut1 (.lt (.add (.var m) .one) n1)
        (v0A1 (.lt (.var m) nTerm) (.lt (.add (.var m) .one) n1) rfl rfl fun _ _ h => by
          dsimp only [satArithAtomP, n1, NumTerm.evalLen] at *; omega) ?_
      refine v0Cut1 (.lt (.var q) nTerm)
        (v0A2 (.lt (.var q) (.add (.var m) .one)) (.lt (.var m) nTerm) (.lt (.var q) nTerm)
          rfl rfl rfl fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega) ?_
      refine v0Cut1 (.lt (.var q) n1)
        (v0A1 (.lt (.var q) nTerm) (.lt (.var q) n1) rfl rfl fun _ _ h => by
          dsimp only [satArithAtomP, n1, NumTerm.evalLen] at *; omega) ?_
      refine ldWL (Γ := [.or (.eq (.add (.var q) (.var q)) (.var m))
          (.eq (.add (.add (.var q) (.var q)) .one) (.var m)),
        halvingForm H nTerm wTerm, .le (.var z) wTerm, .lt cTerm n1, .lt c1 n1,
        .lt (.var m) n1, .lt (.add (.var m) .one) n1, .lt (.var q) nTerm, .lt (.var q) n1,
        .mem (halvingIdx nTerm (.var z) cTerm (.var m)) H,
        .mem (halvingIdx nTerm (.var z) c1 (.add (.var m) .one)) H,
        all1.pred (.var z),
        (A.bitAt (.var z)).iff (halvingOddAtForm H nTerm (.var z) cTerm),
        (B.bitAt (.var z)).iff (halvingOddAtForm H nTerm (.var z) c1)])
        (.orL _ _ ?_ ?_) (by v0m; try exact v0InHead)
      · refine v0Cut1 (.eq (.add (.add (.var q) (.var q)) .one) (.add (.var m) .one))
          (v0A1 (.eq (.add (.var q) (.var q)) (.var m))
            (.eq (.add (.add (.var q) (.var q)) .one) (.add (.var m) .one))
            rfl rfl fun _ _ h => by dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega) ?_
        refine v0Cut1 (.neg (halvingOddAtForm H nTerm (.var z) cTerm))
          (.negR _ (v0W (v0_halvingOdd_of_even H nTerm wTerm (.var z) cTerm (.var m) (.var q))
            (by v0m) (by v0m))) ?_
        refine v0Cut1 (halvingOddAtForm H nTerm (.var z) c1)
          (v0W (v0_halvingOdd_of_odd H nTerm (.var z) c1 (.add (.var m) .one) (.var q))
            (by v0m) (by v0m)) ?_
        exact v0W (buildV0ExtTT
          (v0EnvOf [A.bitAt (.var z), B.bitAt (.var z), all1.pred (.var z),
            halvingOddAtForm H nTerm (.var z) cTerm, halvingOddAtForm H nTerm (.var z) c1]) 5
          [.atom 2, .iff (.atom 0) (.atom 3), .iff (.atom 1) (.atom 4), .neg (.atom 3), .atom 4]
          [.iff (.atom 1) (.xorS (.atom 0) (.atom 2))] rfl) (by v0m) (by v0m)
      · let q1 := NumTerm.add (.var q) .one
        refine v0Cut1 (.eq (.add q1 q1) (.add (.var m) .one))
          (v0A1 (.eq (.add (.add (.var q) (.var q)) .one) (.var m))
            (.eq (.add q1 q1) (.add (.var m) .one))
            rfl rfl fun _ _ h => by dsimp only [satArithAtomP, q1, NumTerm.evalLen] at *; omega) ?_
        refine v0Cut1 (halvingOddAtForm H nTerm (.var z) cTerm)
          (v0W (v0_halvingOdd_of_odd H nTerm (.var z) cTerm (.var m) (.var q)) (by v0m) (by v0m)) ?_
        refine v0Cut1 (.neg (halvingOddAtForm H nTerm (.var z) c1))
          (.negR _ (v0W (v0_halvingOdd_of_even H nTerm wTerm (.var z) c1 (.add (.var m) .one) q1)
            (by v0m) (by v0m))) ?_
        exact v0W (buildV0ExtTT
          (v0EnvOf [A.bitAt (.var z), B.bitAt (.var z), all1.pred (.var z),
            halvingOddAtForm H nTerm (.var z) cTerm, halvingOddAtForm H nTerm (.var z) c1]) 5
          [.atom 2, .iff (.atom 0) (.atom 3), .iff (.atom 1) (.atom 4), .atom 3, .neg (.atom 4)]
          [.iff (.atom 1) (.xorS (.atom 0) (.atom 2))] rfl) (by v0m) (by v0m)
    · -- ¬all1.pred z holds: B[z] ↔ A[z]
      refine v0Cut1 (halvingPairForm H nTerm (.var z) cTerm false)
        (v0ImpElim (.neg (all1.pred (.var z))) _
          (v0W (.ax (.imp (.neg (all1.pred (.var z))) (halvingPairForm H nTerm (.var z) cTerm false)))
            (by v0m) (by v0m))
          (v0W (.ax (.neg (all1.pred (.var z)))) (by v0m) (by v0m))) ?_
      refine v0_halvingPair_elim H nTerm (.var z) cTerm false
        (max z (max c (max i (max idxVar (max nTerm.maxVar wTerm.maxVar)))))
        List.mem_cons_self fun m _ => ?_
      dsimp only [halvingShift]; change V0ExtProof (_ :: _ :: .mem (halvingIdx nTerm (.var z) c1 (.var m)) H :: _) _
      refine v0Cut1 _ (v0W (v0_div2_exists (.var m)) (by v0m) (by v0m)) ?_
      refine ldBExElimBnd ((NumTerm.var m).maxVar + 1) (.add (.var m) .one) _ (m + 1)
        (fun q => .or (.eq (.add (.var q) (.var q)) (.var m))
                      (.eq (.add (.add (.var q) (.var q)) .one) (.var m)))
        (fun q _ => ⟨fun _ _ _ => by
            dsimp only [evalSub, NumTerm.evalLen]
            rw [updateEnv_same, updateEnv_ne _ _ (by dsimp only [NumTerm.maxVar]; omega)]; rfl,
          fun _ _ _ => by
            dsimp only [evalSub, NumTerm.evalLen]
            rw [updateEnv_same, updateEnv_ne _ _ (by dsimp only [NumTerm.maxVar]; omega)]; rfl⟩)
        fun q _ => v0SwapL _ _ ?_
      refine v0Cut1 (.lt (.var m) n1)
        (v0A1 (.lt (.var m) nTerm) (.lt (.var m) n1) rfl rfl fun _ _ h => by
          dsimp only [satArithAtomP, n1, NumTerm.evalLen] at *; omega) ?_
      refine v0Cut1 (.lt (.var q) n1)
        (v0A2 (.lt (.var q) (.add (.var m) .one)) (.lt (.var m) nTerm) (.lt (.var q) n1)
          rfl rfl rfl fun _ _ h1 h2 => by
            dsimp only [satArithAtomP, n1, NumTerm.evalLen] at *; omega) ?_
      refine ldWL (Γ := [.or (.eq (.add (.var q) (.var q)) (.var m))
          (.eq (.add (.add (.var q) (.var q)) .one) (.var m)),
        halvingForm H nTerm wTerm, .le (.var z) wTerm, .lt cTerm n1, .lt c1 n1,
        .lt (.var m) n1, .lt (.var q) n1,
        .mem (halvingIdx nTerm (.var z) cTerm (.var m)) H,
        .mem (halvingIdx nTerm (.var z) c1 (.var m)) H,
        .neg (all1.pred (.var z)),
        (A.bitAt (.var z)).iff (halvingOddAtForm H nTerm (.var z) cTerm),
        (B.bitAt (.var z)).iff (halvingOddAtForm H nTerm (.var z) c1)])
        (.orL _ _ ?_ ?_) (by v0m; try exact v0InHead)
      · refine v0Cut1 (.neg (halvingOddAtForm H nTerm (.var z) cTerm))
          (.negR _ (v0W (v0_halvingOdd_of_even H nTerm wTerm (.var z) cTerm (.var m) (.var q))
            (by v0m) (by v0m))) ?_
        refine v0Cut1 (.neg (halvingOddAtForm H nTerm (.var z) c1))
          (.negR _ (v0W (v0_halvingOdd_of_even H nTerm wTerm (.var z) c1 (.var m) (.var q))
            (by v0m) (by v0m))) ?_
        exact v0W (buildV0ExtTT
          (v0EnvOf [A.bitAt (.var z), B.bitAt (.var z), all1.pred (.var z),
            halvingOddAtForm H nTerm (.var z) cTerm, halvingOddAtForm H nTerm (.var z) c1]) 5
          [.neg (.atom 2), .iff (.atom 0) (.atom 3), .iff (.atom 1) (.atom 4), .neg (.atom 3), .neg (.atom 4)]
          [.iff (.atom 1) (.xorS (.atom 0) (.atom 2))] rfl) (by v0m) (by v0m)
      · refine v0Cut1 (halvingOddAtForm H nTerm (.var z) cTerm)
          (v0W (v0_halvingOdd_of_odd H nTerm (.var z) cTerm (.var m) (.var q)) (by v0m) (by v0m)) ?_
        refine v0Cut1 (halvingOddAtForm H nTerm (.var z) c1)
          (v0W (v0_halvingOdd_of_odd H nTerm (.var z) c1 (.var m) (.var q)) (by v0m) (by v0m)) ?_
        exact v0W (buildV0ExtTT
          (v0EnvOf [A.bitAt (.var z), B.bitAt (.var z), all1.pred (.var z),
            halvingOddAtForm H nTerm (.var z) cTerm, halvingOddAtForm H nTerm (.var z) c1]) 5
          [.neg (.atom 2), .iff (.atom 0) (.atom 3), .iff (.atom 1) (.atom 4), .atom 3, .atom 4]
          [.iff (.atom 1) (.xorS (.atom 0) (.atom 2))] rfl) (by v0m) (by v0m)

/-- Renaming the output string variable `Y` to `W` inside `numOnesForm X Y nTerm wTerm` yields
`numOnesForm X W nTerm wTerm` whenever `Y ≠ X` and `Y` does not occur in `nTerm` or `wTerm`. -/
theorem sigmaB0RenameStr_numOnesForm_local (X Y W : Nat) (nTerm wTerm : NumTerm)
    (hYX : Y ≠ X) (hYn : nTerm.hasStrVar Y = false) (hYw : wTerm.hasStrVar Y = false) :
    sigmaB0RenameStr Y W (numOnesForm X Y nTerm wTerm) = numOnesForm X W nTerm wTerm := by
  have h1 : sigmaB0RenameStr Y W (binEqForm (rowBV Y .zero wTerm) zeroBV wTerm) =
      binEqForm (rowBV W .zero wTerm) zeroBV wTerm := by
    dsimp only [binEqForm, rowBV, zeroBV, SigmaB0Form.iff, SigmaB0Form.imp,
      sigmaB0RenameStr, numTermRenameStr]
    rw [numTermRenameStr_unused Y W wTerm hYw]; simp
  have h2 : sigmaB0RenameStr Y W
      (binEqForm (rowBV Y (.add (.var (max nTerm.maxVar wTerm.maxVar + 1)) .one) wTerm)
        (rowBV Y (.var (max nTerm.maxVar wTerm.maxVar + 1)) wTerm) wTerm) =
      binEqForm (rowBV W (.add (.var (max nTerm.maxVar wTerm.maxVar + 1)) .one) wTerm)
        (rowBV W (.var (max nTerm.maxVar wTerm.maxVar + 1)) wTerm) wTerm := by
    dsimp only [binEqForm, rowBV, SigmaB0Form.iff, SigmaB0Form.imp,
      sigmaB0RenameStr, numTermRenameStr]
    rw [numTermRenameStr_unused Y W wTerm hYw]; simp
  have h3 : sigmaB0RenameStr Y W
      (binSuccForm (rowBV Y (.var (max nTerm.maxVar wTerm.maxVar + 1)) wTerm)
        (rowBV Y (.add (.var (max nTerm.maxVar wTerm.maxVar + 1)) .one) wTerm) wTerm) =
      binSuccForm (rowBV W (.var (max nTerm.maxVar wTerm.maxVar + 1)) wTerm)
        (rowBV W (.add (.var (max nTerm.maxVar wTerm.maxVar + 1)) .one) wTerm) wTerm := by
    dsimp only [binSuccForm, rowBV, SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.xorForm,
      sigmaB0RenameStr, numTermRenameStr]
    rw [numTermRenameStr_unused Y W wTerm hYw]; simp
  dsimp only [numOnesForm, SigmaB0Form.imp, sigmaB0RenameStr, numTermRenameStr]
  rw [h1, numTermRenameStr_unused Y W nTerm hYn, h2, h3]
  simp [Ne.symm hYX]

private theorem unaryCountForm_hasStrVar (X C Z : Nat) (nTerm : NumTerm)
    (hZX : Z ≠ X) (hZC : Z ≠ C) (hZn : nTerm.hasStrVar Z = false) :
    (unaryCountForm X C nTerm).hasStrVar Z = false := by
  dsimp only [unaryCountForm, layeredDagForm, countDagSpec, countStepForm, LayeredDagSpec.nodeIdx,
    SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  simp [hZn, Ne.symm hZX, Ne.symm hZC]

private theorem halvingForm_hasStrVar (H Z : Nat) (nTerm wTerm : NumTerm)
    (hZH : Z ≠ H) (hZn : nTerm.hasStrVar Z = false) (hZw : wTerm.hasStrVar Z = false) :
    (halvingForm H nTerm wTerm).hasStrVar Z = false := by
  dsimp only [halvingForm, layeredDagForm, halvingDagSpec, halvingStepForm, halvingStepBody,
    LayeredDagSpec.nodeIdx, SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  simp [hZn, hZw, Ne.symm hZH]

private theorem numOnesForm_hasStrVar (X Y Z : Nat) (nTerm wTerm : NumTerm)
    (hZX : Z ≠ X) (hZY : Z ≠ Y) (hZn : nTerm.hasStrVar Z = false) (hZw : wTerm.hasStrVar Z = false) :
    (numOnesForm X Y nTerm wTerm).hasStrVar Z = false := by
  dsimp only [numOnesForm, binEqForm, binSuccForm, rowBV, zeroBV,
    SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.xorForm, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  simp [hZn, hZw, Ne.symm hZX, Ne.symm hZY]

private theorem numOnesCompPsi_hasStrVar (C H Z : Nat) (nTerm wTerm : NumTerm) (idxVar : Nat)
    (hZC : Z ≠ C) (hZH : Z ≠ H) (hZn : nTerm.hasStrVar Z = false) (hZw : wTerm.hasStrVar Z = false) :
    (numOnesCompPsi C H nTerm wTerm idxVar).hasStrVar Z = false := by
  dsimp only [numOnesCompPsi, halvingOddAtForm, unaryCountIdx, halvingIdx,
    SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  simp [hZn, hZw, Ne.symm hZC, Ne.symm hZH]

/-- **Syntactic Derivation of `NUMONES` inside `VNL` (`Cook–Nguyen 2010, Ch. IX, §3`):**
Every instance of the `VTC⁰` `NUMONES` axiom is syntactically derivable in `VNL` by combining the
layered unary-counting DAG (`vnl_proves_unary_count`), the simultaneous binary-halving DAG
(`vnl_proves_halving`), and `Σ^B_0`-comprehension (`cnCompCut`). -/
def vnl_derives_numOnes (X Y : Nat) (nTerm wTerm : NumTerm)
    (hY_X : Y ≠ X) (hY_n : nTerm.hasStrVar Y = false) (hY_w : wTerm.hasStrVar Y = false) :
    VNLProof [] [] [.bExStr Y (.mul (.add nTerm .one) wTerm) (numOnesForm X Y nTerm wTerm)] := by
  set outLen := NumTerm.mul (.add nTerm .one) wTerm
  set cLen := NumTerm.mul (.add nTerm .one) (.add nTerm .one)
  set hLen := NumTerm.mul (.add (.add wTerm .one) .one) (.mul (.add nTerm .one) (.add nTerm .one))
  set target := numOnesForm X Y nTerm wTerm
  set idxVar := max nTerm.maxVar wTerm.maxVar + 1
  set C := max (max X Y) (max (numTermMaxStrVar nTerm) (numTermMaxStrVar wTerm)) + 1
  set H := C + 1
  set W := H + 1
  have hCn : nTerm.hasStrVar C = false := numTerm_hasStrVar_of_gt nTerm (by omega)
  have hCw : wTerm.hasStrVar C = false := numTerm_hasStrVar_of_gt wTerm (by omega)
  have hHn : nTerm.hasStrVar H = false := numTerm_hasStrVar_of_gt nTerm (by omega)
  have hHw : wTerm.hasStrVar H = false := numTerm_hasStrVar_of_gt wTerm (by omega)
  have hWn : nTerm.hasStrVar W = false := numTerm_hasStrVar_of_gt nTerm (by omega)
  have hWw : wTerm.hasStrVar W = false := numTerm_hasStrVar_of_gt wTerm (by omega)
  have hCcLen : cLen.hasStrVar C = false := by dsimp only [cLen, NumTerm.hasStrVar]; simp [hCn]
  have hHcLen : cLen.hasStrVar H = false := by dsimp only [cLen, NumTerm.hasStrVar]; simp [hHn]
  have hWcLen : cLen.hasStrVar W = false := by dsimp only [cLen, NumTerm.hasStrVar]; simp [hWn]
  have hHhLen : hLen.hasStrVar H = false := by dsimp only [hLen, NumTerm.hasStrVar]; simp [hHn, hHw]
  have hWhLen : hLen.hasStrVar W = false := by dsimp only [hLen, NumTerm.hasStrVar]; simp [hWn, hWw]
  have hCoutLen : outLen.hasStrVar C = false := by dsimp only [outLen, NumTerm.hasStrVar]; simp [hCn, hCw]
  have hHoutLen : outLen.hasStrVar H = false := by dsimp only [outLen, NumTerm.hasStrVar]; simp [hHn, hHw]
  have hWoutLen : outLen.hasStrVar W = false := by dsimp only [outLen, NumTerm.hasStrVar]; simp [hWn, hWw]
  refine .cutSigmaB1 C C cLen (unaryCountForm X C nTerm)
    (fun _ h => (List.not_mem_nil h).elim) hCcLen
    (fun _ h => (List.not_mem_nil h).elim)
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      exact Bool.or_eq_false_iff.mpr
        ⟨Bool.or_eq_false_iff.mpr ⟨decide_eq_false (by omega), hCoutLen⟩,
          numOnesForm_hasStrVar X Y C nTerm wTerm (by omega) (by omega) hCn hCw⟩)
    (Or.inl rfl)
    (cnLiftSingleton _ _ _ (vnl_proves_unary_count X C nTerm (by omega) hCn)) ?_
  rw [sigmaB0RenameStr_self]
  refine .cutSigmaB1 H H hLen (halvingForm H nTerm wTerm)
    (fun p hp => by rcases List.mem_singleton.mp hp with rfl; exact ⟨by omega, hHcLen⟩)
    hHhLen
    (fun γ hγ => by
      rcases List.mem_singleton.mp hγ with rfl
      exact unaryCountForm_hasStrVar X C H nTerm (by omega) (by omega) hHn)
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      exact Bool.or_eq_false_iff.mpr
        ⟨Bool.or_eq_false_iff.mpr ⟨decide_eq_false (by omega), hHoutLen⟩,
          numOnesForm_hasStrVar X Y H nTerm wTerm (by omega) (by omega) hHn hHw⟩)
    (Or.inl rfl)
    (cnLiftSingleton _ _ _ (vnl_proves_halving H nTerm wTerm hHn hHw)) ?_
  rw [sigmaB0RenameStr_self]
  refine cnCompCut W outLen (numOnesCompPsi C H nTerm wTerm idxVar) idxVar
    (by dsimp only [outLen, idxVar, NumTerm.maxVar]; omega)
    hWoutLen
    (numOnesCompPsi_hasStrVar C H W nTerm wTerm idxVar (by omega) (by omega) hWn hWw)
    (fun p hp => by
      rcases List.mem_cons.mp hp with rfl | h1
      · exact ⟨by omega, hWhLen⟩
      · rcases List.mem_singleton.mp h1 with rfl
        exact ⟨by omega, hWcLen⟩)
    (fun γ hγ => by
      rcases List.mem_cons.mp hγ with rfl | h1
      · exact halvingForm_hasStrVar H W nTerm wTerm (by omega) hWn hWw
      · rcases List.mem_singleton.mp h1 with rfl
        exact unaryCountForm_hasStrVar X C W nTerm (by omega) (by omega) hWn)
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      exact Bool.or_eq_false_iff.mpr
        ⟨Bool.or_eq_false_iff.mpr ⟨decide_eq_false (by omega), hWoutLen⟩,
          numOnesForm_hasStrVar X Y W nTerm wTerm (by omega) (by omega) hWn hWw⟩)
    ?_
  refine .exStrRename Y W outLen target List.mem_cons_self ?_
  dsimp only [target]
  rw [sigmaB0RenameStr_numOnesForm_local X Y W nTerm wTerm hY_X hY_n hY_w]
  exact cnV0ExtSingle (v0W (Δ' := [numOnesForm X W nTerm wTerm])
    (v0_extract_numOnes X C H W nTerm wTerm idxVar (by omega))
    (by dsimp only [numOnesCompForm, outLen]; v0m) (by v0m))

/-- **Direct Syntactic Inclusion `VTC⁰ ⊆ VNL` (`CookNguyenProof` formulation):**
Every `CookNguyenProof .vtc0` translates syntactically into a `VNLProof` of the identical sequent
by replacing each `NUMONES` axiom instance with `vnl_derives_numOnes`. -/
def vtc0_cn_sub_vnl {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form} :
    CookNguyenProof .vtc0 L Γ Δ → VNLProof L Γ Δ
  | .ofV0 π => .ofV0 π
  | .ofV0Ext π => .ofV0Ext π
  | .lenAx X t hL => .lenAx X t hL
  | .weakLen p π => .weakLen p (vtc0_cn_sub_vnl π)
  | .weakL φ π => .weakL φ (vtc0_cn_sub_vnl π)
  | .weakR δ π => .weakR δ (vtc0_cn_sub_vnl π)
  | .contrL φ π => .contrL φ (vtc0_cn_sub_vnl π)
  | .contrR δ π => .contrR δ (vtc0_cn_sub_vnl π)
  | .exchL φ ψ π => .exchL φ ψ (vtc0_cn_sub_vnl π)
  | .exchR δ₁ δ₂ π => .exchR δ₁ δ₂ (vtc0_cn_sub_vnl π)
  | .exStrR Y t φ F hlen π => .exStrR Y t φ F hlen (vtc0_cn_sub_vnl π)
  | .exStrRename Y Z t φ hL π => .exStrRename Y Z t φ hL (vtc0_cn_sub_vnl π)
  | .comp Y t ψ x hx hYt hYψ => .comp Y t ψ x hx hYt hYψ
  | .cutSigmaB0 φ p1 p2 => .cutSigmaB0 φ (vtc0_cn_sub_vnl p1) (vtc0_cn_sub_vnl p2)
  | .cutSigmaB1 Y Z t φ hZL hZt hZΓ hZΔ hZφ p1 p2 =>
      .cutSigmaB1 Y Z t φ hZL hZt hZΓ hZΔ hZφ (vtc0_cn_sub_vnl p1) (vtc0_cn_sub_vnl p2)
  | .numOnesAx _ X Y nTerm wTerm hY_X hY_n hY_w =>
      cnLiftSingleton _ _ _ (vnl_derives_numOnes X Y nTerm wTerm hY_X hY_n hY_w)
  | .bfvAx hT .. => by cases hT
  | .pathAx hT .. => by cases hT
  | .connAx hT .. => by cases hT
  | .matPowAx hT .. => by cases hT
  | .indSigmaB1 hT .. => by cases hT

/-- **Direct Syntactic Inclusion `VTC⁰ ⊆ VNL` (`Cook–Nguyen 2010, Ch. IX, §3`):**
Every `VTC0Proof` (`SecondOrderProof .vtc0`) translates syntactically into a `VNLProof`
(`CookNguyenProof .vnl`) of the identical sequent. -/
def vtc0_sub_vnl {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form}
    (π : VTC0Proof L Γ Δ) : VNLProof L Γ Δ :=
  vtc0_cn_sub_vnl (secondOrderProof_to_cookNguyen π)

/-- Every `VTC⁰`-provably-defined Boolean language is `VNL`-provably-defined. -/
theorem vtc0_provablyDefinesLang_to_vnl {L : Word → Bool}
    (h : ProvablyDefinesLang .vtc0 L) : ProvablyDefinesLangCN .vnl L := by
  obtain ⟨l, o, φ, h1, h2, h3, h4, ⟨π⟩, hc⟩ := (provablyDefinesLang_iff_cn .vtc0 L).mp h
  exact ⟨l, o, φ, h1, h2, h3, h4, ⟨vtc0_cn_sub_vnl π⟩, hc⟩

end PNP.VLVNLSecondOrder
