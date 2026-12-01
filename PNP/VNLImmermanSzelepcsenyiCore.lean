/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VTC0ToVNLCounting

/-!
# Immerman–Szelepcsényi Inductive Counting Inside `VNL` (`coSTCONN` & Complement Closure)

This module mechanizes the Immerman (1988) and Szelepcsényi (1988) inductive-counting theorem inside
the two-sorted bounded-arithmetic theory `VNL = V⁰ + CONN` following Cook and Nguyen (2010,
Chapter IX, §3, *Logical Foundations of Proof Complexity*, Cambridge University Press).

**Prior-art context:** In first-order descriptive complexity, `PierreSenellart/descriptive-complexity`
(`ImmermanSzelepcsenyi.lean`) mechanizes the Immerman–Szelepcsényi theorem for first-order
transitive-closure logic `FO(TC)`. The present module instead formalizes Cook and Nguyen's
proof-theoretic counterpart inside the two-sorted sequent calculus `VNL` (`VNLProof`) over `V⁰`:

1. **Arbitrary-Source Layered BFS Reachability (`bfsReachForm`, `vnl_proves_bfs_reach`):**
   Derives inside `VNL` (under `sTerm < aTerm`) the `(a + 1) × a` BFS reachability matrix `R(d, v)`
   starting from arbitrary source `sTerm < aTerm`, with `V⁰` base, step, and monotone-persistence
   rules.
2. **Batched Inductive Counting (`indCountForm`, `vnl_proves_ind_count`):**
   Derives inside `VNL` the `(a + 1) × (a + 1) × (a + 1)` inductive counting table `N(d, i, c)`
   certifying `N_d = |{v < a | R(d, v)}|` across all depths `0 ≤ d ≤ a` simultaneously via a single
   layered-DAG `CONN` evaluation.
3. **`V⁰` Pigeonhole & Fixed-Point Closure (`v0_immerman_szelepcsenyi_pigeonhole`,
   `v0_bfsReach_fixedPoint`):**
   Proves inside `V⁰` that `N_0 = 1`, `N_d ≤ N_{d+1}`, `N_d = N_{d+1} → R(d + 1, ·) = R(d, ·)`, and
   `N_a ≤ a`, whence `∃ d < a, N_d = N_{d+1}` by bounded `Σ^B_0`-induction pigeonhole, yielding
   explicit edge-closure `∀ u < a, ∀ v < a, R(a, u) → E(u, v) → R(a, v)`.

Certificate packaging (`reachCertForm`, `nonReachCertForm`), `V⁰` arbitrary-length path refutation,
`vnl_proves_immerman_szelepcsenyi`, and negation closure of `ProvablyDefinesLangCN` follow in
`PNP.VNLImmermanSzelepcsenyi`.

All definitions and proof constructors are computable.
-/

namespace PNP.VLVNLSecondOrder

open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith

/-! ## Section 1: Arbitrary-Source Layered BFS Reachability (`VNL`) -/

/-- Row-shift index identity `d * W + v + W = (d + 1) * W + v`. -/
theorem shift_row_idx (d W v : Nat) : d * W + v + W = (d + 1) * W + v := by
  rw [Nat.add_mul, Nat.one_mul]; omega

/-- Rectangular flat-index bound: `d < L` and `v < W` imply `d * W + v < L * W`. -/
theorem rect_idx_lt {d L v W : Nat} (hd : d < L) (hv : v < W) : d * W + v < L * W := by
  have hm := Nat.mul_le_mul_right W (show d + 1 ≤ L by omega)
  rw [Nat.add_mul, Nat.one_mul] at hm; omega

/-- Flat `(d, v)` index `d * a + v` inside an `(a + 1) × a` BFS reachability table. -/
def bfsReachIdx (aTerm dTerm vTerm : NumTerm) : NumTerm :=
  .add (.mul dTerm aTerm) vTerm

/-- Pure `Σ^B_0` specification `bfsReachForm E R aTerm sTerm`: string `R` of length `(a + 1) * a`
stores the layered BFS reachability matrix from source `sTerm` in graph `E` on `[0, aTerm)`. -/
def bfsReachForm (E R : Nat) (aTerm sTerm : NumTerm) : SigmaB0Form :=
  let d := max aTerm.maxVar sTerm.maxVar + 1
  let v := d + 1
  let u := v + 1
  .and
    (.bAll v aTerm (.iff (.mem (.var v) R) (.eq (.var v) sTerm)))
    (.bAll d aTerm (.bAll v aTerm
      (.iff (.mem (bfsReachIdx aTerm (.add (.var d) .one) (.var v)) R)
        (.or (.mem (bfsReachIdx aTerm (.var d) (.var v)) R)
          (.bEx u aTerm
            (.and (.mem (bfsReachIdx aTerm (.var d) (.var u)) R)
              (.mem (bfsReachIdx aTerm (.var u) (.var v)) E)))))))

/-- Renaming `R` to `R'` in `bfsReachForm E R aTerm sTerm` yields `bfsReachForm E R' aTerm sTerm`
whenever `R ≠ E` and `R` is absent from `aTerm` and `sTerm`. -/
theorem sigmaB0RenameStr_bfsReachForm (E R R' : Nat) (aTerm sTerm : NumTerm)
    (hRE : R ≠ E) (hRa : aTerm.hasStrVar R = false) (hRs : sTerm.hasStrVar R = false) :
    sigmaB0RenameStr R R' (bfsReachForm E R aTerm sTerm) = bfsReachForm E R' aTerm sTerm := by
  have ha := numTermRenameStr_unused R R' aTerm hRa
  have hs := numTermRenameStr_unused R R' sTerm hRs
  dsimp only [bfsReachForm, bfsReachIdx, SigmaB0Form.iff, SigmaB0Form.imp,
    sigmaB0RenameStr, numTermRenameStr]
  simp [ha, hs, Ne.symm hRE]

/-- `bfsReachForm` mentions no string variable `Z` distinct from `E` and `R` and absent from
`aTerm` and `sTerm`. -/
theorem bfsReachForm_hasStrVar (E R Z : Nat) (aTerm sTerm : NumTerm)
    (hZE : Z ≠ E) (hZR : Z ≠ R) (hZa : aTerm.hasStrVar Z = false) (hZs : sTerm.hasStrVar Z = false) :
    (bfsReachForm E R aTerm sTerm).hasStrVar Z = false := by
  dsimp only [bfsReachForm, bfsReachIdx, SigmaB0Form.iff, SigmaB0Form.imp,
    SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  simp [hZa, hZs, Ne.symm hZE, Ne.symm hZR]

/-- Quantifier-free transition predicate of the arbitrary-source BFS layered DAG: layer `0` maps
root `0` to `sTerm`, and layer `l > 0` maps `p` to `q` iff `q = p ∨ E(p, q)`. -/
def bfsStepForm (E : Nat) (aTerm sTerm l p q : NumTerm) : SigmaB0Form :=
  .or (.and (.eq l .zero) (.eq q sTerm))
    (.and (.lt .zero l) (.or (.eq q p) (.mem (bfsReachIdx aTerm p q) E)))

/-- Layered-DAG specification for arbitrary-source BFS on `(a + 2)` layers of width `a`. -/
def bfsDagSpec (E : Nat) (aTerm sTerm : NumTerm) : LayeredDagSpec where
  layersTerm := .add aTerm .one
  widthTerm := aTerm
  baseVar := max aTerm.maxVar sTerm.maxVar
  layers_le := by dsimp only [NumTerm.maxVar]; omega
  width_le := Nat.le_max_left _ _
  step := bfsStepForm E aTerm sTerm
  step_shape C s₁ s₂ l₁ l₂ p₁ p₂ q₁ q₂ hB hl hp hq := by
    have ha : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L aTerm = evalSub s₂ ρ L aTerm :=
      fun ρ L hC => evalSub_maxVar_ld s₁ s₂ ρ L aTerm fun y hy =>
        hB y (Nat.le_trans hy (Nat.le_max_left _ _)) ρ L hC
    have hs : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L sTerm = evalSub s₂ ρ L sTerm :=
      fun ρ L hC => evalSub_maxVar_ld s₁ s₂ ρ L sTerm fun y hy =>
        hB y (Nat.le_trans hy (Nat.le_max_right _ _)) ρ L hC
    exact ⟨⟨fun ρ L hC => by simp only [evalSub_zero_eq, hl ρ L hC],
        fun ρ L hC => by simp only [hq ρ L hC, hs ρ L hC]⟩,
      ⟨fun ρ L hC => by simp only [evalSub_zero_eq, hl ρ L hC],
        ⟨fun ρ L hC => by simp only [hq ρ L hC, hp ρ L hC],
          ⟨rfl, fun ρ L hC => by
            dsimp only [bfsReachIdx]
            simp only [evalSub_add_eq, evalSub_mul_eq, hp ρ L hC, ha ρ L hC, hq ρ L hC]⟩⟩⟩⟩
  maxStrVar := max E (max (numTermMaxStrVar aTerm) (numTermMaxStrVar sTerm))
  layers_str_le := by dsimp only [numTermMaxStrVar]; omega
  width_str_le := by omega
  step_str_le l p q hl hp hq := by
    dsimp only [bfsStepForm, bfsReachIdx, sigmaB0MaxStrVar, numTermMaxStrVar]
    rw [hl, hp, hq]; omega

private def bfsShiftCompForm (Rraw R : Nat) (aTerm : NumTerm) (idxVar : Nat) : SigmaB0Form :=
  let outLen := NumTerm.mul (.add aTerm .one) aTerm
  .bAll idxVar outLen (.iff (.mem (.var idxVar) R) (.mem (.add (.var idxVar) aTerm) Rraw))

private def v0_bfsShift_lookup (Rraw R : Nat) (aTerm dTerm vTerm : NumTerm)
    (idxVar : Nat) (hidx : aTerm.maxVar < idxVar) :
    V0ExtProof [bfsShiftCompForm Rraw R aTerm idxVar,
      .lt dTerm (.add aTerm .one), .lt vTerm aTerm]
      [((SigmaB0Form.mem (bfsReachIdx aTerm dTerm vTerm) R)).iff
        (.mem (bfsReachIdx aTerm (.add dTerm .one) vTerm) Rraw)] := by
  let outLen := NumTerm.mul (.add aTerm .one) aTerm
  let pos := bfsReachIdx aTerm dTerm vTerm
  let posShift := bfsReachIdx aTerm (.add dTerm .one) vTerm
  have hlt : V0ExtProof [.lt dTerm (.add aTerm .one), .lt vTerm aTerm] [.lt pos outLen] :=
    v0A2 (.lt dTerm (.add aTerm .one)) (.lt vTerm aTerm) (.lt pos outLen) rfl rfl rfl
      fun _ _ h1 h2 => by
        dsimp only [satArithAtomP, pos, bfsReachIdx, outLen, NumTerm.evalLen] at *
        exact rect_idx_lt h1 h2
  refine v0Cut1 (.lt pos outLen) (v0W hlt (by v0m) (by v0m)) ?_
  refine v0Cut1 ((SigmaB0Form.mem pos R).iff (.mem (.add pos aTerm) Rraw))
    (ldWL (Γ := [bfsShiftCompForm Rraw R aTerm idxVar, .lt pos outLen])
      (v0BAllUse idxVar outLen pos
        ((SigmaB0Form.mem (.var idxVar) R).iff (.mem (.add (.var idxVar) aTerm) Rraw))
        ((SigmaB0Form.mem pos R).iff (.mem (.add pos aTerm) Rraw))
        (sameShape_iff
          ⟨rfl, fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]⟩
          ⟨rfl, fun ρ L _ => by
            simp only [evalSub_add_eq, evalSub_id_eq]
            rw [evalSub_upd1_fresh idxVar (t := aTerm) hidx pos ρ L]
            dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]⟩)
        (v0W (.ax (.lt pos outLen)) (by v0m) (by v0m))
        (v0W (.ax ((SigmaB0Form.mem pos R).iff (.mem (.add pos aTerm) Rraw))) (by v0m) (by v0m)))
      (by dsimp only [bfsShiftCompForm]; v0m)) ?_
  have heq : V0ExtProof [] [.eq (.add pos aTerm) posShift] :=
    v0ATrue (.eq (.add pos aTerm) posShift) rfl
      (fun _ _ => by dsimp only [satArithAtomP, pos, posShift, bfsReachIdx, NumTerm.evalLen]; exact shift_row_idx _ _ _)
      List.mem_cons_self
  refine v0Cut1 (.eq (.add pos aTerm) posShift) (v0W heq (by v0m) (by v0m)) ?_
  refine v0IffR _ _ ?_ ?_
  · refine v0Cut1 (.mem (.add pos aTerm) Rraw)
      (ldIffMP _ _ (v0W (.ax ((SigmaB0Form.mem pos R).iff (.mem (.add pos aTerm) Rraw))) (by v0m) (by v0m))
        (v0W (.ax (.mem pos R)) (by v0m) (by v0m))) ?_
    exact v0MemTransfer Rraw (.add pos aTerm) posShift
      (v0W (.ax (.eq (.add pos aTerm) posShift)) (by v0m) (by v0m))
      (v0W (.ax (.mem (.add pos aTerm) Rraw)) (by v0m) (by v0m))
  · refine v0Cut1 (.eq posShift (.add pos aTerm))
      (v0A1 (.eq (.add pos aTerm) posShift) (.eq posShift (.add pos aTerm)) rfl rfl fun _ _ h => h.symm) ?_
    refine v0Cut1 (.mem (.add pos aTerm) Rraw)
      (v0MemTransfer Rraw posShift (.add pos aTerm)
        (v0W (.ax (.eq posShift (.add pos aTerm))) (by v0m) (by v0m))
        (v0W (.ax (.mem posShift Rraw)) (by v0m) (by v0m))) ?_
    exact ldIffMPR _ _
      (v0W (.ax ((SigmaB0Form.mem pos R).iff (.mem (.add pos aTerm) Rraw))) (by v0m) (by v0m))
      (v0W (.ax (.mem (.add pos aTerm) Rraw)) (by v0m) (by v0m))

private def v0_bfsDag_base (E Rraw : Nat) (aTerm sTerm qTerm : NumTerm) :
    V0ExtProof [layeredDagForm (bfsDagSpec E aTerm sTerm) Rraw, .lt qTerm aTerm]
      [(SigmaB0Form.mem qTerm Rraw).iff (.eq qTerm .zero)] :=
  v0_layeredDag_base (bfsDagSpec E aTerm sTerm) Rraw qTerm

private def v0_bfsDag_step (E Rraw : Nat) (aTerm sTerm lTerm qTerm : NumTerm)
    (pVar : Nat) (hp : max (max aTerm.maxVar sTerm.maxVar) (max lTerm.maxVar qTerm.maxVar) < pVar) :
    V0ExtProof [layeredDagForm (bfsDagSpec E aTerm sTerm) Rraw,
      .lt lTerm (.add aTerm .one), .lt qTerm aTerm]
      [(SigmaB0Form.mem (bfsReachIdx aTerm (.add lTerm .one) qTerm) Rraw).iff
        (.bEx pVar aTerm (.and (.mem (bfsReachIdx aTerm lTerm (.var pVar)) Rraw)
          (bfsStepForm E aTerm sTerm lTerm (.var pVar) qTerm)))] :=
  v0_layeredDag_step (bfsDagSpec E aTerm sTerm) Rraw lTerm qTerm pVar hp

private def v0_bfs_extract (E Rraw R : Nat) (aTerm sTerm : NumTerm)
    (idxVar : Nat) (hidx : aTerm.maxVar < idxVar) :
    V0ExtProof [.lt sTerm aTerm, layeredDagForm (bfsDagSpec E aTerm sTerm) Rraw,
      bfsShiftCompForm Rraw R aTerm idxVar]
      [bfsReachForm E R aTerm sTerm] := by
  let spec := bfsDagSpec E aTerm sTerm
  let a1 := NumTerm.add aTerm .one
  let dv := max aTerm.maxVar sTerm.maxVar + 1
  let vv := dv + 1
  let uv := vv + 1
  refine .andR _ _ ?_ ?_
  · -- Base clause: ∀ v < a, R[v] ↔ v = s
    refine ldBAllIntroBnd vv aTerm
      ((SigmaB0Form.mem (.var vv) R).iff (.eq (.var vv) sTerm))
      (max idxVar uv)
      (fun v => (SigmaB0Form.mem (.var v) R).iff (.eq (.var v) sTerm))
      (fun v _ => sameShape_iff
        ⟨rfl, fun _ _ _ => by dsimp +zetaDelta only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl⟩
        (fun ρ L _ => by
          rw [evalSub_upd1_fresh vv (t := sTerm) (by dsimp +zetaDelta only []; omega)]
          dsimp +zetaDelta only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl))
      fun v hv => ?_
    let vTerm := NumTerm.var v
    refine v0Cut1 (.lt .zero a1)
      (v0ATrue (.lt .zero a1) rfl (fun _ _ => by simp [satArithAtomP, a1]) List.mem_cons_self) ?_
    refine v0Cut1 (.lt .zero aTerm)
      (v0A1 (.lt sTerm aTerm) (.lt .zero aTerm) rfl rfl fun _ _ h => by
        dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega) ?_
    let shiftIff0 := (SigmaB0Form.mem (bfsReachIdx aTerm .zero vTerm) R).iff
      (.mem (bfsReachIdx aTerm (.add .zero .one) vTerm) Rraw)
    refine v0Cut1 shiftIff0
      (v0W (v0_bfsShift_lookup Rraw R aTerm .zero vTerm idxVar hidx) (by v0m) (by v0m)) ?_
    let pV := v + 1
    let ex0 := SigmaB0Form.bEx pV aTerm (.and (.mem (bfsReachIdx aTerm .zero (.var pV)) Rraw)
      (bfsStepForm E aTerm sTerm .zero (.var pV) vTerm))
    let stepIff0 := (SigmaB0Form.mem (bfsReachIdx aTerm (.add .zero .one) vTerm) Rraw).iff ex0
    refine v0Cut1 stepIff0
      (v0W (v0_bfsDag_step E Rraw aTerm sTerm .zero vTerm pV
        (by dsimp +zetaDelta only [NumTerm.maxVar] at hv ⊢; omega)) (by v0m) (by v0m)) ?_
    refine v0IffR _ _ ?_ ?_
    · refine v0Cut1 (.mem (bfsReachIdx aTerm .zero vTerm) R)
        (v0MemTransfer R vTerm (bfsReachIdx aTerm .zero vTerm)
          (v0ATrue (.eq vTerm (bfsReachIdx aTerm .zero vTerm)) rfl
            (fun _ _ => by simp [satArithAtomP, bfsReachIdx]) List.mem_cons_self)
          (v0W (.ax (.mem vTerm R)) (by v0m) (by v0m))) ?_
      refine v0Cut1 (.mem (bfsReachIdx aTerm (.add .zero .one) vTerm) Rraw)
        (ldIffMP _ _ (v0W (.ax shiftIff0) (by v0m) (by v0m))
          (v0W (.ax (.mem (bfsReachIdx aTerm .zero vTerm) R)) (by v0m) (by v0m))) ?_
      refine v0Cut1 ex0
        (ldIffMP _ _ (v0W (.ax stepIff0) (by v0m) (by v0m))
          (v0W (.ax (.mem (bfsReachIdx aTerm (.add .zero .one) vTerm) Rraw)) (by v0m) (by v0m))) ?_
      refine ldBExElimBnd pV aTerm _ pV
        (fun p => .and (.mem (bfsReachIdx aTerm .zero (.var p)) Rraw)
          (bfsStepForm E aTerm sTerm .zero (.var p) vTerm))
        (fun p _ => ⟨⟨rfl, fun ρ L _ => by
            dsimp only [bfsReachIdx]
            simp only [evalSub_add_eq, evalSub_mul_eq, evalSub_zero_eq, evalSub_id_eq, Nat.zero_mul]
            dsimp +zetaDelta only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl⟩,
          spec.step_shape [] (updateEnv NumTerm.var pV (.var p)) NumTerm.var
            .zero .zero (.var pV) (.var p) vTerm vTerm
            (fun y hy _ _ _ => by
              dsimp only [spec, bfsDagSpec] at hy
              rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hy hv ⊢; omega)])
            (fun _ _ _ => rfl)
            (fun _ _ _ => by dsimp +zetaDelta only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)
            (fun _ _ _ => by
              dsimp +zetaDelta only [evalSub, NumTerm.evalLen]
              rw [updateEnv_ne _ _ (by omega)]; rfl)⟩)
        fun p _ => v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ ?_))
      refine .orL _ _ ?_ ?_
      · exact v0AndL _ _ (v0W (.ax (.eq vTerm sTerm)) (by v0m) (by v0m))
      · exact v0AndL _ _ (v0ABot1 (.lt .zero .zero) rfl (fun _ _ h => by cases h))
    · refine v0Cut1 ((SigmaB0Form.mem .zero Rraw).iff (.eq .zero .zero))
        (v0W (v0_bfsDag_base E Rraw aTerm sTerm .zero) (by v0m) (by v0m)) ?_
      refine v0Cut1 (.mem (bfsReachIdx aTerm .zero .zero) Rraw)
        (v0MemTransfer Rraw .zero (bfsReachIdx aTerm .zero .zero)
          (v0ATrue (.eq .zero (bfsReachIdx aTerm .zero .zero)) rfl
            (fun _ _ => by simp [satArithAtomP, bfsReachIdx]) List.mem_cons_self)
          (ldIffMPR _ _ (v0W (.ax ((SigmaB0Form.mem .zero Rraw).iff (.eq .zero .zero))) (by v0m) (by v0m))
            (v0ATrue (.eq .zero .zero) rfl (fun _ _ => rfl) List.mem_cons_self))) ?_
      refine v0Cut1 (bfsStepForm E aTerm sTerm .zero .zero vTerm)
        (.orR₁ _ _ (.andR _ _
          (v0ATrue (.eq .zero .zero) rfl (fun _ _ => rfl) List.mem_cons_self)
          (v0W (.ax (.eq vTerm sTerm)) (by v0m) (by v0m)))) ?_
      refine v0Cut1 ex0
        (v0BExWit pV aTerm .zero
          (.and (.mem (bfsReachIdx aTerm .zero (.var pV)) Rraw) (bfsStepForm E aTerm sTerm .zero (.var pV) vTerm))
          (.and (.mem (bfsReachIdx aTerm .zero .zero) Rraw) (bfsStepForm E aTerm sTerm .zero .zero vTerm))
          ⟨⟨rfl, fun ρ L _ => by
              dsimp only [bfsReachIdx]
              simp only [evalSub_add_eq, evalSub_mul_eq, evalSub_zero_eq, evalSub_id_eq, Nat.zero_mul]
              dsimp +zetaDelta only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl⟩,
            spec.step_shape [] (updateEnv NumTerm.var pV .zero) NumTerm.var
              .zero .zero (.var pV) .zero vTerm vTerm
              (fun y hy _ _ _ => by
                dsimp only [spec, bfsDagSpec] at hy
                rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hy hv ⊢; omega)])
              (fun _ _ _ => rfl)
              (fun _ _ _ => by dsimp +zetaDelta only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)
              (fun _ _ _ => by
                dsimp +zetaDelta only [evalSub, NumTerm.evalLen]
                rw [updateEnv_ne _ _ (by omega)]; rfl)⟩
          (v0W (.ax (.lt .zero aTerm)) (by v0m) (by v0m))
          (.andR _ _
            (v0W (.ax (.mem (bfsReachIdx aTerm .zero .zero) Rraw)) (by v0m) (by v0m))
            (v0W (.ax (bfsStepForm E aTerm sTerm .zero .zero vTerm)) (by v0m) (by v0m)))) ?_
      refine v0Cut1 (.mem (bfsReachIdx aTerm (.add .zero .one) vTerm) Rraw)
        (ldIffMPR _ _ (v0W (.ax stepIff0) (by v0m) (by v0m)) (v0W (.ax ex0) (by v0m) (by v0m))) ?_
      refine v0Cut1 (.mem (bfsReachIdx aTerm .zero vTerm) R)
        (ldIffMPR _ _ (v0W (.ax shiftIff0) (by v0m) (by v0m))
          (v0W (.ax (.mem (bfsReachIdx aTerm (.add .zero .one) vTerm) Rraw)) (by v0m) (by v0m))) ?_
      exact v0MemTransfer R (bfsReachIdx aTerm .zero vTerm) vTerm
        (v0ATrue (.eq (bfsReachIdx aTerm .zero vTerm) vTerm) rfl
          (fun _ _ => by simp [satArithAtomP, bfsReachIdx]) List.mem_cons_self)
        (v0W (.ax (.mem (bfsReachIdx aTerm .zero vTerm) R)) (by v0m) (by v0m))
  · -- Step clause: ∀ d < a, ∀ v < a, R(d + 1, v) ↔ R(d, v) ∨ ∃ u < a, R(d, u) ∧ E(u, v)
    refine ldBAllIntroBnd dv aTerm
      (.bAll vv aTerm
        (.iff (.mem (bfsReachIdx aTerm (.add (.var dv) .one) (.var vv)) R)
          (.or (.mem (bfsReachIdx aTerm (.var dv) (.var vv)) R)
            (.bEx uv aTerm
              (.and (.mem (bfsReachIdx aTerm (.var dv) (.var uv)) R)
                (.mem (bfsReachIdx aTerm (.var uv) (.var vv)) E))))))
      (max idxVar uv)
      (fun d => .bAll vv aTerm
        (.iff (.mem (bfsReachIdx aTerm (.add (.var d) .one) (.var vv)) R)
          (.or (.mem (bfsReachIdx aTerm (.var d) (.var vv)) R)
            (.bEx uv aTerm
              (.and (.mem (bfsReachIdx aTerm (.var d) (.var uv)) R)
                (.mem (bfsReachIdx aTerm (.var uv) (.var vv)) E))))))
      (fun d hd => ⟨fun ρ L _ => by
          rw [evalSub_upd1_fresh dv (t := aTerm) (by dsimp +zetaDelta only []; omega), evalSub_id_eq],
        fun sv => by
          set e1 := updateEnv (updateEnv NumTerm.var dv (.var d)) vv sv
          set e2 := updateEnv NumTerm.var vv sv
          have ha1 : ∀ ρ L, evalSub e1 ρ L aTerm = evalSub e2 ρ L aTerm := fun ρ L => by
            rw [evalSub_upd2_fresh_id dv vv (by dsimp +zetaDelta only []; omega)
                  (by dsimp +zetaDelta only []; omega),
                evalSub_upd1_fresh vv (by dsimp +zetaDelta only []; omega)]
          have hd1 : ∀ ρ L, evalSub e1 ρ L (.var dv) = evalSub e2 ρ L (.var d) := fun _ _ => by
            dsimp only [e1, e2, evalSub, NumTerm.evalLen]
            rw [updateEnv_ne _ _ (show dv ≠ vv by dsimp +zetaDelta only []; omega), updateEnv_same,
                updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd ⊢; omega)]
          have hv1 : ∀ ρ L, evalSub e1 ρ L (.var vv) = evalSub e2 ρ L (.var vv) := fun _ _ => by
            dsimp only [e1, e2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
          exact sameShape_iff
            ⟨rfl, fun ρ L _ => by
              dsimp only [bfsReachIdx]
              simp only [evalSub_add_eq, evalSub_mul_eq, evalSub_one_eq, hd1 ρ L, ha1 ρ L, hv1 ρ L]⟩
            ⟨⟨rfl, fun ρ L _ => by
                dsimp only [bfsReachIdx]
                simp only [evalSub_add_eq, evalSub_mul_eq, hd1 ρ L, ha1 ρ L, hv1 ρ L]⟩,
              ⟨fun ρ L _ => ha1 ρ L, fun su => ⟨⟨rfl, fun ρ L _ => by
                  dsimp only [bfsReachIdx]
                  simp only [evalSub_add_eq, evalSub_mul_eq]
                  have ha2 : evalSub (updateEnv e1 uv su) ρ L aTerm =
                      evalSub (updateEnv e2 uv su) ρ L aTerm := by
                    rw [evalSub_upd1_congr e1 uv su aTerm (by dsimp +zetaDelta only []; omega),
                        evalSub_upd1_congr e2 uv su aTerm (by dsimp +zetaDelta only []; omega), ha1 ρ L]
                  have hd2 : evalSub (updateEnv e1 uv su) ρ L (.var dv) =
                      evalSub (updateEnv e2 uv su) ρ L (.var d) := by
                    dsimp only [evalSub, NumTerm.evalLen]
                    rw [updateEnv_ne _ _ (show dv ≠ uv by dsimp +zetaDelta only []; omega),
                        updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd ⊢; omega)]
                    exact hd1 ρ L
                  have hu2 : evalSub (updateEnv e1 uv su) ρ L (.var uv) =
                      evalSub (updateEnv e2 uv su) ρ L (.var uv) := by
                    dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
                  rw [hd2, ha2, hu2]⟩,
                ⟨rfl, fun ρ L _ => by
                  dsimp only [bfsReachIdx]
                  simp only [evalSub_add_eq, evalSub_mul_eq]
                  have ha2 : evalSub (updateEnv e1 uv su) ρ L aTerm =
                      evalSub (updateEnv e2 uv su) ρ L aTerm := by
                    rw [evalSub_upd1_congr e1 uv su aTerm (by dsimp +zetaDelta only []; omega),
                        evalSub_upd1_congr e2 uv su aTerm (by dsimp +zetaDelta only []; omega), ha1 ρ L]
                  have hu2 : evalSub (updateEnv e1 uv su) ρ L (.var uv) =
                      evalSub (updateEnv e2 uv su) ρ L (.var uv) := by
                    dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
                  have hv2 : evalSub (updateEnv e1 uv su) ρ L (.var vv) =
                      evalSub (updateEnv e2 uv su) ρ L (.var vv) := by
                    dsimp only [evalSub, NumTerm.evalLen]
                    rw [updateEnv_ne _ _ (show vv ≠ uv by dsimp +zetaDelta only []; omega),
                        updateEnv_ne _ _ (show vv ≠ uv by dsimp +zetaDelta only []; omega)]
                    exact hv1 ρ L
                  rw [hu2, ha2, hv2]⟩⟩⟩⟩⟩)
      fun d hd => ldBAllIntroBnd vv aTerm
        (.iff (.mem (bfsReachIdx aTerm (.add (.var d) .one) (.var vv)) R)
          (.or (.mem (bfsReachIdx aTerm (.var d) (.var vv)) R)
            (.bEx uv aTerm
              (.and (.mem (bfsReachIdx aTerm (.var d) (.var uv)) R)
                (.mem (bfsReachIdx aTerm (.var uv) (.var vv)) E)))))
        d
        (fun v => .iff (.mem (bfsReachIdx aTerm (.add (.var d) .one) (.var v)) R)
          (.or (.mem (bfsReachIdx aTerm (.var d) (.var v)) R)
            (.bEx uv aTerm
              (.and (.mem (bfsReachIdx aTerm (.var d) (.var uv)) R)
                (.mem (bfsReachIdx aTerm (.var uv) (.var v)) E)))))
        (fun v hv => by
          set e1 := updateEnv NumTerm.var vv (.var v)
          have ha1 : ∀ ρ L, evalSub e1 ρ L aTerm = evalSub NumTerm.var ρ L aTerm := fun ρ L => by
            rw [evalSub_upd1_fresh vv (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
          have hd1 : ∀ ρ L, evalSub e1 ρ L (.var d) = evalSub NumTerm.var ρ L (.var d) := fun _ _ => by
            dsimp only [e1, evalSub, NumTerm.evalLen]
            rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd ⊢; omega)]; rfl
          have hv1 : ∀ ρ L, evalSub e1 ρ L (.var vv) = evalSub NumTerm.var ρ L (.var v) := fun _ _ => by
            dsimp only [e1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl
          exact sameShape_iff
            ⟨rfl, fun ρ L _ => by
              dsimp only [bfsReachIdx]
              simp only [evalSub_add_eq, evalSub_mul_eq, evalSub_one_eq, hd1 ρ L, ha1 ρ L, hv1 ρ L]⟩
            ⟨⟨rfl, fun ρ L _ => by
                dsimp only [bfsReachIdx]
                simp only [evalSub_add_eq, evalSub_mul_eq, hd1 ρ L, ha1 ρ L, hv1 ρ L]⟩,
              ⟨fun ρ L _ => ha1 ρ L, fun su => ⟨⟨rfl, fun ρ L _ => by
                  dsimp only [bfsReachIdx]
                  simp only [evalSub_add_eq, evalSub_mul_eq]
                  rw [evalSub_upd1_congr e1 uv su aTerm (by dsimp +zetaDelta only []; omega),
                      evalSub_upd1_congr NumTerm.var uv su aTerm (by dsimp +zetaDelta only []; omega), ha1 ρ L]
                  dsimp only [e1, evalSub, NumTerm.evalLen]
                  rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd ⊢; omega),
                      updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd ⊢; omega),
                      updateEnv_same,
                      updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd ⊢; omega),
                      updateEnv_same]⟩,
                ⟨rfl, fun ρ L _ => by
                  dsimp only [bfsReachIdx]
                  simp only [evalSub_add_eq, evalSub_mul_eq]
                  rw [evalSub_upd1_congr e1 uv su aTerm (by dsimp +zetaDelta only []; omega),
                      evalSub_upd1_congr NumTerm.var uv su aTerm (by dsimp +zetaDelta only []; omega), ha1 ρ L]
                  dsimp only [e1, evalSub, NumTerm.evalLen]
                  rw [updateEnv_same, updateEnv_same,
                      updateEnv_ne _ _ (show vv ≠ uv by dsimp +zetaDelta only []; omega),
                      updateEnv_same,
                      updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd hv ⊢; omega)]⟩⟩⟩⟩)
        fun v hv => ?_
    let dTerm := NumTerm.var d; let d1 := NumTerm.add dTerm .one; let vTerm := NumTerm.var v
    refine v0Cut1 (.lt dTerm a1)
      (v0A1 (.lt dTerm aTerm) (.lt dTerm a1) rfl rfl fun _ _ h => by
        dsimp only [satArithAtomP, a1, NumTerm.evalLen] at *; omega) ?_
    refine v0Cut1 (.lt d1 a1)
      (v0A1 (.lt dTerm aTerm) (.lt d1 a1) rfl rfl fun _ _ h => by
        dsimp only [satArithAtomP, d1, a1, NumTerm.evalLen] at *; omega) ?_
    let shiftIffD := (SigmaB0Form.mem (bfsReachIdx aTerm d1 vTerm) R).iff
      (.mem (bfsReachIdx aTerm (.add d1 .one) vTerm) Rraw)
    refine v0Cut1 shiftIffD
      (v0W (v0_bfsShift_lookup Rraw R aTerm d1 vTerm idxVar hidx) (by v0m) (by v0m)) ?_
    let pV := v + 1
    let exD := SigmaB0Form.bEx pV aTerm (.and (.mem (bfsReachIdx aTerm d1 (.var pV)) Rraw)
      (bfsStepForm E aTerm sTerm d1 (.var pV) vTerm))
    let stepIffD := (SigmaB0Form.mem (bfsReachIdx aTerm (.add d1 .one) vTerm) Rraw).iff exD
    refine v0Cut1 stepIffD
      (v0W (v0_bfsDag_step E Rraw aTerm sTerm d1 vTerm pV
        (by dsimp +zetaDelta only [NumTerm.maxVar] at hd hv ⊢; omega)) (by v0m) (by v0m)) ?_
    refine v0IffR _ _ ?_ ?_
    · refine v0Cut1 (.mem (bfsReachIdx aTerm (.add d1 .one) vTerm) Rraw)
        (ldIffMP _ _ (v0W (.ax shiftIffD) (by v0m) (by v0m))
          (v0W (.ax (.mem (bfsReachIdx aTerm d1 vTerm) R)) (by v0m) (by v0m))) ?_
      refine v0Cut1 exD
        (ldIffMP _ _ (v0W (.ax stepIffD) (by v0m) (by v0m))
          (v0W (.ax (.mem (bfsReachIdx aTerm (.add d1 .one) vTerm) Rraw)) (by v0m) (by v0m))) ?_
      refine ldBExElimBnd pV aTerm _ pV
        (fun u => .and (.mem (bfsReachIdx aTerm d1 (.var u)) Rraw)
          (bfsStepForm E aTerm sTerm d1 (.var u) vTerm))
        (fun u _ => ⟨⟨rfl, fun ρ L _ => by
            dsimp only [bfsReachIdx]
            simp only [d1, evalSub_add_eq, evalSub_mul_eq, evalSub_one_eq]
            rw [evalSub_upd1_fresh pV (t := aTerm) (by dsimp +zetaDelta only [] at hd hv ⊢; omega),
                evalSub_id_eq, evalSub_id_eq]
            dsimp +zetaDelta only [evalSub, NumTerm.evalLen]
            rw [updateEnv_ne _ _ (by omega), updateEnv_same]; rfl⟩,
          spec.step_shape [] (updateEnv NumTerm.var pV (.var u)) NumTerm.var
            d1 d1 (.var pV) (.var u) vTerm vTerm
            (fun y hy _ _ _ => by
              dsimp only [spec, bfsDagSpec] at hy
              rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hy hd hv ⊢; omega)])
            (fun _ _ _ => by
              simp only [d1, evalSub_add_eq, evalSub_one_eq]
              dsimp +zetaDelta only [evalSub, NumTerm.evalLen]
              rw [updateEnv_ne _ _ (by omega)]; rfl)
            (fun _ _ _ => by dsimp +zetaDelta only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)
            (fun _ _ _ => by
              dsimp +zetaDelta only [evalSub, NumTerm.evalLen]
              rw [updateEnv_ne _ _ (by omega)]; rfl)⟩)
        fun u hu => v0SwapL _ _ (v0AndL _ _ ?_)
      let uTerm := NumTerm.var u
      let shiftIffU := (SigmaB0Form.mem (bfsReachIdx aTerm dTerm uTerm) R).iff
        (.mem (bfsReachIdx aTerm d1 uTerm) Rraw)
      refine v0Cut1 shiftIffU
        (v0W (v0_bfsShift_lookup Rraw R aTerm dTerm uTerm idxVar hidx) (by v0m) (by v0m)) ?_
      refine v0Cut1 (.mem (bfsReachIdx aTerm dTerm uTerm) R)
        (ldIffMPR _ _ (v0W (.ax shiftIffU) (by v0m) (by v0m))
          (v0W (.ax (.mem (bfsReachIdx aTerm d1 uTerm) Rraw)) (by v0m) (by v0m))) ?_
      refine ldWL (Γ := [bfsStepForm E aTerm sTerm d1 uTerm vTerm, .lt uTerm aTerm,
          .mem (bfsReachIdx aTerm dTerm uTerm) R]) (.orL _ _ ?_ ?_) (by v0m)
      · exact v0AndL _ _ (v0ABot1 (.eq d1 .zero) rfl fun _ _ h => by
          dsimp only [satArithAtomP, d1, NumTerm.evalLen] at *; omega)
      · refine v0AndL _ _ (v0SwapL _ _ (.orL _ _ ?_ ?_))
        · refine .orR₁ _ _ ?_
          refine v0Cut1 (.eq uTerm vTerm)
            (v0A1 (.eq vTerm uTerm) (.eq uTerm vTerm) rfl rfl fun _ _ h => h.symm) ?_
          exact v0MemTransfer R (bfsReachIdx aTerm dTerm uTerm) (bfsReachIdx aTerm dTerm vTerm)
            (v0A1 (.eq uTerm vTerm)
              (.eq (bfsReachIdx aTerm dTerm uTerm) (bfsReachIdx aTerm dTerm vTerm))
              rfl rfl fun _ _ h => by dsimp only [satArithAtomP, bfsReachIdx, NumTerm.evalLen] at *; rw [h])
            (v0W (.ax (.mem (bfsReachIdx aTerm dTerm uTerm) R)) (by v0m) (by v0m))
        · refine .orR₂ _ _ ?_
          exact v0BExWit uv aTerm uTerm
            (.and (.mem (bfsReachIdx aTerm dTerm (.var uv)) R)
              (.mem (bfsReachIdx aTerm (.var uv) vTerm) E))
            (.and (.mem (bfsReachIdx aTerm dTerm uTerm) R)
              (.mem (bfsReachIdx aTerm uTerm vTerm) E))
            ⟨⟨rfl, fun ρ L _ => by
                dsimp only [bfsReachIdx]
                simp only [evalSub_add_eq, evalSub_mul_eq]
                rw [evalSub_upd1_fresh uv (t := aTerm) (by dsimp +zetaDelta only []; omega),
                    evalSub_id_eq, evalSub_id_eq]
                dsimp +zetaDelta only [evalSub, NumTerm.evalLen]
                rw [updateEnv_ne _ _ (by omega), updateEnv_same]; rfl⟩,
              ⟨rfl, fun ρ L _ => by
                dsimp only [bfsReachIdx]
                simp only [evalSub_add_eq, evalSub_mul_eq]
                rw [evalSub_upd1_fresh uv (t := aTerm) (by dsimp +zetaDelta only []; omega),
                    evalSub_id_eq, evalSub_id_eq]
                dsimp +zetaDelta only [evalSub, NumTerm.evalLen]
                rw [updateEnv_same, updateEnv_ne _ _ (by omega)]; rfl⟩⟩
            (v0W (.ax (.lt uTerm aTerm)) (by v0m) (by v0m))
            (.andR _ _
              (v0W (.ax (.mem (bfsReachIdx aTerm dTerm uTerm) R)) (by v0m) (by v0m))
              (v0W (.ax (.mem (bfsReachIdx aTerm uTerm vTerm) E)) (by v0m) (by v0m)))
    · refine .orL _ _ ?_ ?_
      · -- From R(d, v), witness pV := v
        let shiftIffV := (SigmaB0Form.mem (bfsReachIdx aTerm dTerm vTerm) R).iff
          (.mem (bfsReachIdx aTerm d1 vTerm) Rraw)
        refine v0Cut1 shiftIffV
          (v0W (v0_bfsShift_lookup Rraw R aTerm dTerm vTerm idxVar hidx) (by v0m) (by v0m)) ?_
        refine v0Cut1 (.mem (bfsReachIdx aTerm d1 vTerm) Rraw)
          (ldIffMP _ _ (v0W (.ax shiftIffV) (by v0m) (by v0m))
            (v0W (.ax (.mem (bfsReachIdx aTerm dTerm vTerm) R)) (by v0m) (by v0m))) ?_
        refine v0Cut1 (bfsStepForm E aTerm sTerm d1 vTerm vTerm)
          (.orR₂ _ _ (.andR _ _
            (v0ATrue (.lt .zero d1) rfl (fun _ _ => by simp [satArithAtomP, d1, NumTerm.evalLen]) List.mem_cons_self)
            (.orR₁ _ _ (v0ATrue (.eq vTerm vTerm) rfl (fun _ _ => rfl) List.mem_cons_self)))) ?_
        refine v0Cut1 exD
          (v0BExWit pV aTerm vTerm
            (.and (.mem (bfsReachIdx aTerm d1 (.var pV)) Rraw) (bfsStepForm E aTerm sTerm d1 (.var pV) vTerm))
            (.and (.mem (bfsReachIdx aTerm d1 vTerm) Rraw) (bfsStepForm E aTerm sTerm d1 vTerm vTerm))
            ⟨⟨rfl, fun ρ L _ => by
                dsimp only [bfsReachIdx]
                simp only [d1, evalSub_add_eq, evalSub_mul_eq, evalSub_one_eq]
                rw [evalSub_upd1_fresh pV (t := aTerm) (by dsimp +zetaDelta only [] at hd hv ⊢; omega),
                    evalSub_id_eq, evalSub_id_eq]
                dsimp +zetaDelta only [evalSub, NumTerm.evalLen]
                rw [updateEnv_ne _ _ (by omega), updateEnv_same]; rfl⟩,
              spec.step_shape [] (updateEnv NumTerm.var pV vTerm) NumTerm.var
                d1 d1 (.var pV) vTerm vTerm vTerm
                (fun y hy _ _ _ => by
                  dsimp only [spec, bfsDagSpec] at hy
                  rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hy hd hv ⊢; omega)])
                (fun _ _ _ => by
                  simp only [d1, evalSub_add_eq, evalSub_one_eq]
                  dsimp +zetaDelta only [evalSub, NumTerm.evalLen]
                  rw [updateEnv_ne _ _ (by omega)]; rfl)
                (fun _ _ _ => by dsimp +zetaDelta only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)
                (fun _ _ _ => by
                  dsimp +zetaDelta only [evalSub, NumTerm.evalLen]
                  rw [updateEnv_ne _ _ (by omega)]; rfl)⟩
            (v0W (.ax (.lt vTerm aTerm)) (by v0m) (by v0m))
            (.andR _ _
              (v0W (.ax (.mem (bfsReachIdx aTerm d1 vTerm) Rraw)) (by v0m) (by v0m))
              (v0W (.ax (bfsStepForm E aTerm sTerm d1 vTerm vTerm)) (by v0m) (by v0m)))) ?_
        refine v0Cut1 (.mem (bfsReachIdx aTerm (.add d1 .one) vTerm) Rraw)
          (ldIffMPR _ _ (v0W (.ax stepIffD) (by v0m) (by v0m)) (v0W (.ax exD) (by v0m) (by v0m))) ?_
        exact ldIffMPR _ _ (v0W (.ax shiftIffD) (by v0m) (by v0m))
          (v0W (.ax (.mem (bfsReachIdx aTerm (.add d1 .one) vTerm) Rraw)) (by v0m) (by v0m))
      · -- From ∃ u < a, R(d, u) ∧ E(u, v), witness pV := u
        refine ldBExElimBnd uv aTerm _ pV
          (fun u => .and (.mem (bfsReachIdx aTerm dTerm (.var u)) R)
            (.mem (bfsReachIdx aTerm (.var u) vTerm) E))
          (fun u _ => ⟨⟨rfl, fun ρ L _ => by
              dsimp only [bfsReachIdx]
              simp only [evalSub_add_eq, evalSub_mul_eq]
              rw [evalSub_upd1_fresh uv (t := aTerm) (by dsimp +zetaDelta only []; omega),
                  evalSub_id_eq, evalSub_id_eq]
              dsimp +zetaDelta only [evalSub, NumTerm.evalLen]
              rw [updateEnv_ne _ _ (by omega), updateEnv_same]; rfl⟩,
            ⟨rfl, fun ρ L _ => by
              dsimp only [bfsReachIdx]
              simp only [evalSub_add_eq, evalSub_mul_eq]
              rw [evalSub_upd1_fresh uv (t := aTerm) (by dsimp +zetaDelta only []; omega),
                  evalSub_id_eq, evalSub_id_eq]
              dsimp +zetaDelta only [evalSub, NumTerm.evalLen]
              rw [updateEnv_same, updateEnv_ne _ _ (by omega)]; rfl⟩⟩)
          fun u hu => v0SwapL _ _ (v0AndL _ _ ?_)
        let uTerm := NumTerm.var u
        let shiftIffU2 := (SigmaB0Form.mem (bfsReachIdx aTerm dTerm uTerm) R).iff
          (.mem (bfsReachIdx aTerm d1 uTerm) Rraw)
        refine v0Cut1 shiftIffU2
          (v0W (v0_bfsShift_lookup Rraw R aTerm dTerm uTerm idxVar hidx) (by v0m) (by v0m)) ?_
        refine v0Cut1 (.mem (bfsReachIdx aTerm d1 uTerm) Rraw)
          (ldIffMP _ _ (v0W (.ax shiftIffU2) (by v0m) (by v0m))
            (v0W (.ax (.mem (bfsReachIdx aTerm dTerm uTerm) R)) (by v0m) (by v0m))) ?_
        refine v0Cut1 (bfsStepForm E aTerm sTerm d1 uTerm vTerm)
          (.orR₂ _ _ (.andR _ _
            (v0ATrue (.lt .zero d1) rfl (fun _ _ => by simp [satArithAtomP, d1, NumTerm.evalLen]) List.mem_cons_self)
            (.orR₂ _ _ (v0W (.ax (.mem (bfsReachIdx aTerm uTerm vTerm) E)) (by v0m) (by v0m))))) ?_
        refine v0Cut1 exD
          (v0BExWit pV aTerm uTerm
            (.and (.mem (bfsReachIdx aTerm d1 (.var pV)) Rraw) (bfsStepForm E aTerm sTerm d1 (.var pV) vTerm))
            (.and (.mem (bfsReachIdx aTerm d1 uTerm) Rraw) (bfsStepForm E aTerm sTerm d1 uTerm vTerm))
            ⟨⟨rfl, fun ρ L _ => by
                dsimp only [bfsReachIdx]
                simp only [d1, evalSub_add_eq, evalSub_mul_eq, evalSub_one_eq]
                rw [evalSub_upd1_fresh pV (t := aTerm) (by dsimp +zetaDelta only [] at hd hv ⊢; omega),
                    evalSub_id_eq, evalSub_id_eq]
                dsimp +zetaDelta only [evalSub, NumTerm.evalLen]
                rw [updateEnv_ne _ _ (by omega), updateEnv_same]; rfl⟩,
              spec.step_shape [] (updateEnv NumTerm.var pV uTerm) NumTerm.var
                d1 d1 (.var pV) uTerm vTerm vTerm
                (fun y hy _ _ _ => by
                  dsimp only [spec, bfsDagSpec] at hy
                  rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hy hd hv ⊢; omega)])
                (fun _ _ _ => by
                  simp only [d1, evalSub_add_eq, evalSub_one_eq]
                  dsimp +zetaDelta only [evalSub, NumTerm.evalLen]
                  rw [updateEnv_ne _ _ (by omega)]; rfl)
                (fun _ _ _ => by dsimp +zetaDelta only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)
                (fun _ _ _ => by
                  dsimp +zetaDelta only [evalSub, NumTerm.evalLen]
                  rw [updateEnv_ne _ _ (by omega)]; rfl)⟩
            (v0W (.ax (.lt uTerm aTerm)) (by v0m) (by v0m))
            (.andR _ _
              (v0W (.ax (.mem (bfsReachIdx aTerm d1 uTerm) Rraw)) (by v0m) (by v0m))
              (v0W (.ax (bfsStepForm E aTerm sTerm d1 uTerm vTerm)) (by v0m) (by v0m)))) ?_
        refine v0Cut1 (.mem (bfsReachIdx aTerm (.add d1 .one) vTerm) Rraw)
          (ldIffMPR _ _ (v0W (.ax stepIffD) (by v0m) (by v0m)) (v0W (.ax exD) (by v0m) (by v0m))) ?_
        exact ldIffMPR _ _ (v0W (.ax shiftIffD) (by v0m) (by v0m))
          (v0W (.ax (.mem (bfsReachIdx aTerm (.add d1 .one) vTerm) Rraw)) (by v0m) (by v0m))

/-- `VNL` proves the existence of the `(a + 1) × a` BFS reachability matrix `R` from arbitrary
source `sTerm < aTerm`. -/
def vnl_proves_bfs_reach (E R : Nat) (aTerm sTerm : NumTerm)
    (hRE : R ≠ E) (hRa : aTerm.hasStrVar R = false) (hRs : sTerm.hasStrVar R = false) :
    VNLProof [] [.lt sTerm aTerm]
      [.bExStr R (.mul (.add aTerm .one) aTerm) (bfsReachForm E R aTerm sTerm)] := by
  set spec := bfsDagSpec E aTerm sTerm
  set rawLen := spec.lenTerm
  set outLen := NumTerm.mul (.add aTerm .one) aTerm
  set idxVar := aTerm.maxVar + 1
  set Rraw := max (max E R) (max (numTermMaxStrVar aTerm) (numTermMaxStrVar sTerm)) + 1
  set Rtmp := Rraw + 1
  have hRaw_a : aTerm.hasStrVar Rraw = false := numTerm_hasStrVar_of_gt aTerm (by omega)
  have hRaw_s : sTerm.hasStrVar Rraw = false := numTerm_hasStrVar_of_gt sTerm (by omega)
  have hTmp_a : aTerm.hasStrVar Rtmp = false := numTerm_hasStrVar_of_gt aTerm (by omega)
  have hTmp_s : sTerm.hasStrVar Rtmp = false := numTerm_hasStrVar_of_gt sTerm (by omega)
  have hRaw_rawLen : rawLen.hasStrVar Rraw = false := by
    dsimp only [rawLen, spec, bfsDagSpec, LayeredDagSpec.lenTerm, NumTerm.hasStrVar]; simp [hRaw_a]
  have hTmp_rawLen : rawLen.hasStrVar Rtmp = false := by
    dsimp only [rawLen, spec, bfsDagSpec, LayeredDagSpec.lenTerm, NumTerm.hasStrVar]; simp [hTmp_a]
  have hRaw_outLen : outLen.hasStrVar Rraw = false := by
    dsimp only [outLen, NumTerm.hasStrVar]; simp [hRaw_a]
  have hTmp_outLen : outLen.hasStrVar Rtmp = false := by
    dsimp only [outLen, NumTerm.hasStrVar]; simp [hTmp_a]
  have hRaw_lt : (SigmaB0Form.lt sTerm aTerm).hasStrVar Rraw = false := by
    dsimp only [SigmaB0Form.hasStrVar]; simp [hRaw_s, hRaw_a]
  have hTmp_lt : (SigmaB0Form.lt sTerm aTerm).hasStrVar Rtmp = false := by
    dsimp only [SigmaB0Form.hasStrVar]; simp [hTmp_s, hTmp_a]
  refine .cutSigmaB1 Rraw Rraw rawLen (layeredDagForm spec Rraw)
    (fun _ h => (List.not_mem_nil h).elim) hRaw_rawLen
    (fun γ hγ => by rcases List.mem_singleton.mp hγ with rfl; exact hRaw_lt)
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      exact Bool.or_eq_false_iff.mpr
        ⟨Bool.or_eq_false_iff.mpr ⟨decide_eq_false (by omega), hRaw_outLen⟩,
          bfsReachForm_hasStrVar E R Rraw aTerm sTerm (by omega) (by omega) hRaw_a hRaw_s⟩)
    (Or.inl rfl)
    (cnLiftSingleton _ _ _
      (vnl_layered_dag_any spec Rraw fun T' _ =>
        sigmaB0RenameStr_layeredDagForm spec Rraw T' (by dsimp only [spec, bfsDagSpec]; omega))) ?_
  rw [sigmaB0RenameStr_self]
  refine cnCompCut Rtmp outLen (.mem (.add (.var idxVar) aTerm) Rraw) idxVar
    (by dsimp only [outLen, idxVar, NumTerm.maxVar]; omega)
    hTmp_outLen
    (by dsimp only [SigmaB0Form.hasStrVar, NumTerm.hasStrVar]; simp [hTmp_a, show Rraw ≠ Rtmp by omega])
    (fun p hp => by rcases List.mem_singleton.mp hp with rfl; exact ⟨by omega, hTmp_rawLen⟩)
    (fun γ hγ => by
      rcases List.mem_cons.mp hγ with rfl | h1
      · dsimp only [layeredDagForm, spec, bfsDagSpec, bfsStepForm, bfsReachIdx,
          LayeredDagSpec.nodeIdx, SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
        simp [hTmp_a, hTmp_s, show Rraw ≠ Rtmp by omega, show E ≠ Rtmp by omega]
      · rcases List.mem_singleton.mp h1 with rfl; exact hTmp_lt)
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      exact Bool.or_eq_false_iff.mpr
        ⟨Bool.or_eq_false_iff.mpr ⟨decide_eq_false (by omega), hTmp_outLen⟩,
          bfsReachForm_hasStrVar E R Rtmp aTerm sTerm (by omega) (by omega) hTmp_a hTmp_s⟩) ?_
  refine .exStrRename R Rtmp outLen (bfsReachForm E R aTerm sTerm) List.mem_cons_self ?_
  rw [sigmaB0RenameStr_bfsReachForm E R Rtmp aTerm sTerm hRE hRa hRs]
  exact cnV0ExtSingle (v0W (Δ' := [bfsReachForm E Rtmp aTerm sTerm])
    (v0_bfs_extract E Rraw Rtmp aTerm sTerm idxVar (by omega))
    (by dsimp only [bfsShiftCompForm, outLen, spec]; v0m) (by v0m))

/-- Base clause of `bfsReachForm E R aTerm sTerm` at any `vTerm < aTerm`: `R[vTerm] ↔ vTerm = sTerm`. -/
def v0_bfsReach_base (E R : Nat) (aTerm sTerm vTerm : NumTerm) :
    V0ExtProof [bfsReachForm E R aTerm sTerm, .lt vTerm aTerm]
      [(SigmaB0Form.mem vTerm R).iff (.eq vTerm sTerm)] := by
  let d := max aTerm.maxVar sTerm.maxVar + 1; let v := d + 1
  let goal := (SigmaB0Form.mem vTerm R).iff (.eq vTerm sTerm)
  exact v0AndL _ _ (v0W (v0BAllUse v aTerm vTerm (Γ := [.lt vTerm aTerm]) (Δ := [goal])
      ((SigmaB0Form.mem (.var v) R).iff (.eq (.var v) sTerm)) goal
      (sameShape_iff
        ⟨rfl, fun _ _ _ => by rw [evalSub_id_eq]; dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]⟩
        (fun ρ L _ => by
          rw [evalSub_upd1_fresh v (t := sTerm) (by dsimp +zetaDelta only []; omega), evalSub_id_eq, evalSub_id_eq]
          dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]))
      (v0W (.ax (.lt vTerm aTerm)) (by v0m) (by v0m))
      (v0W (.ax goal) (by v0m) (by v0m))) (by v0m) (by v0m))

/-- Step clause of `bfsReachForm E R aTerm sTerm` at `dTerm < aTerm` and `vTerm < aTerm`, with
caller-chosen existential variable `uVar` strictly above `aTerm`, `dTerm`, and `vTerm`. -/
def v0_bfsReach_step (E R : Nat) (aTerm sTerm dTerm vTerm : NumTerm)
    (uVar : Nat) (hu : max aTerm.maxVar (max dTerm.maxVar vTerm.maxVar) < uVar) :
    V0ExtProof [bfsReachForm E R aTerm sTerm, .lt dTerm aTerm, .lt vTerm aTerm]
      [(SigmaB0Form.mem (bfsReachIdx aTerm (.add dTerm .one) vTerm) R).iff
        (.or (.mem (bfsReachIdx aTerm dTerm vTerm) R)
          (.bEx uVar aTerm (.and (.mem (bfsReachIdx aTerm dTerm (.var uVar)) R)
            (.mem (bfsReachIdx aTerm (.var uVar) vTerm) E))))] := by
  let d := max aTerm.maxVar sTerm.maxVar + 1; let v := d + 1; let u := v + 1
  let lhs0 := SigmaB0Form.mem (bfsReachIdx aTerm (.add (.var d) .one) (.var v)) R
  let rhs0 := SigmaB0Form.or (.mem (bfsReachIdx aTerm (.var d) (.var v)) R)
    (.bEx u aTerm (.and (.mem (bfsReachIdx aTerm (.var d) (.var u)) R)
      (.mem (bfsReachIdx aTerm (.var u) (.var v)) E)))
  let vFresh := max aTerm.maxVar (max dTerm.maxVar (max vTerm.maxVar uVar)) + 1
  let lhsD := SigmaB0Form.mem (bfsReachIdx aTerm (.add dTerm .one) (.var vFresh)) R
  let rhsD := SigmaB0Form.or (.mem (bfsReachIdx aTerm dTerm (.var vFresh)) R)
    (.bEx uVar aTerm (.and (.mem (bfsReachIdx aTerm dTerm (.var uVar)) R)
      (.mem (bfsReachIdx aTerm (.var uVar) (.var vFresh)) E)))
  let lhsDV := SigmaB0Form.mem (bfsReachIdx aTerm (.add dTerm .one) vTerm) R
  let rhsDV := SigmaB0Form.or (.mem (bfsReachIdx aTerm dTerm vTerm) R)
    (.bEx uVar aTerm (.and (.mem (bfsReachIdx aTerm dTerm (.var uVar)) R)
      (.mem (bfsReachIdx aTerm (.var uVar) vTerm) E)))
  refine v0AndL _ _ (v0SwapL _ _ ?_)
  refine ldWL (Γ := [.bAll d aTerm (.bAll v aTerm (lhs0.iff rhs0)), .lt dTerm aTerm, .lt vTerm aTerm]) ?_ (by v0m)
  refine v0BAllUse d aTerm dTerm (.bAll v aTerm (lhs0.iff rhs0)) (.bAll vFresh aTerm (lhsD.iff rhsD))
    ⟨fun ρ L _ => by rw [evalSub_upd1_fresh d (by dsimp +zetaDelta only []; omega), evalSub_id_eq],
      fun sv => by
        set e1 := updateEnv (updateEnv NumTerm.var d dTerm) v sv
        set e2 := updateEnv NumTerm.var vFresh sv
        have ha1 : ∀ ρ L, evalSub e1 ρ L aTerm = evalSub e2 ρ L aTerm := fun ρ L => by
          rw [evalSub_upd2_fresh_id d v (by dsimp +zetaDelta only []; omega) (by dsimp +zetaDelta only []; omega),
              evalSub_upd1_fresh vFresh (by dsimp +zetaDelta only []; omega)]
        have hd1 : ∀ ρ L, evalSub e1 ρ L (.var d) = evalSub e2 ρ L dTerm := fun ρ L => by
          rw [evalSub_upd1_fresh vFresh (t := dTerm) (by dsimp +zetaDelta only []; omega)]
          dsimp only [e1, evalSub, NumTerm.evalLen]
          rw [updateEnv_ne _ _ (show d ≠ v by dsimp +zetaDelta only []; omega), updateEnv_same]
        have hv1 : ∀ ρ L, evalSub e1 ρ L (.var v) = evalSub e2 ρ L (.var vFresh) := fun _ _ => by
          dsimp only [e1, e2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
        exact sameShape_iff
          ⟨rfl, fun ρ L _ => by
            dsimp only [bfsReachIdx]
            simp only [evalSub_add_eq, evalSub_mul_eq, evalSub_one_eq, hd1 ρ L, ha1 ρ L, hv1 ρ L]⟩
          ⟨⟨rfl, fun ρ L _ => by
              dsimp only [bfsReachIdx]
              simp only [evalSub_add_eq, evalSub_mul_eq, hd1 ρ L, ha1 ρ L, hv1 ρ L]⟩,
            ⟨fun ρ L _ => ha1 ρ L, fun su => ⟨⟨rfl, fun ρ L _ => by
                dsimp only [bfsReachIdx]
                simp only [evalSub_add_eq, evalSub_mul_eq]
                rw [evalSub_upd1_congr e1 u su aTerm (by dsimp +zetaDelta only []; omega),
                    evalSub_upd1_congr e2 uVar su aTerm (by omega), ha1 ρ L,
                    evalSub_upd1_congr e2 uVar su dTerm (by omega),
                    evalSub_upd1_fresh vFresh (t := dTerm) (by dsimp +zetaDelta only []; omega)]
                dsimp only [e1, evalSub, NumTerm.evalLen]
                rw [updateEnv_ne _ _ (show d ≠ u by dsimp +zetaDelta only []; omega),
                    updateEnv_ne _ _ (show d ≠ v by dsimp +zetaDelta only []; omega), updateEnv_same,
                    updateEnv_same, updateEnv_same]⟩,
              ⟨rfl, fun ρ L _ => by
                dsimp only [bfsReachIdx]
                simp only [evalSub_add_eq, evalSub_mul_eq]
                rw [evalSub_upd1_congr e1 u su aTerm (by dsimp +zetaDelta only []; omega),
                    evalSub_upd1_congr e2 uVar su aTerm (by omega), ha1 ρ L]
                dsimp only [e1, e2, evalSub, NumTerm.evalLen]
                rw [updateEnv_same, updateEnv_same,
                    updateEnv_ne _ _ (show v ≠ u by dsimp +zetaDelta only []; omega), updateEnv_same,
                    updateEnv_ne _ _ (show vFresh ≠ uVar by dsimp +zetaDelta only []; omega),
                    updateEnv_same]⟩⟩⟩⟩⟩
    (v0W (.ax (.lt dTerm aTerm)) (by v0m) (by v0m)) ?_
  exact v0BAllUse vFresh aTerm vTerm (lhsD.iff rhsD) (lhsDV.iff rhsDV)
    (by
      set e1 := updateEnv NumTerm.var vFresh vTerm
      have ha1 : ∀ ρ L, evalSub e1 ρ L aTerm = evalSub NumTerm.var ρ L aTerm := fun ρ L => by
        rw [evalSub_upd1_fresh vFresh (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
      have hd1 : ∀ ρ L, evalSub e1 ρ L dTerm = evalSub NumTerm.var ρ L dTerm := fun ρ L => by
        rw [evalSub_upd1_fresh vFresh (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
      have hv1 : ∀ ρ L, evalSub e1 ρ L (.var vFresh) = evalSub NumTerm.var ρ L vTerm := fun _ _ => by
        rw [evalSub_id_eq]; dsimp only [e1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]
      exact sameShape_iff
        ⟨rfl, fun ρ L _ => by
          dsimp only [bfsReachIdx]
          simp only [evalSub_add_eq, evalSub_mul_eq, evalSub_one_eq, hd1 ρ L, ha1 ρ L, hv1 ρ L]⟩
        ⟨⟨rfl, fun ρ L _ => by
            dsimp only [bfsReachIdx]
            simp only [evalSub_add_eq, evalSub_mul_eq, hd1 ρ L, ha1 ρ L, hv1 ρ L]⟩,
          ⟨fun ρ L _ => ha1 ρ L, fun su => ⟨⟨rfl, fun ρ L _ => by
              dsimp only [bfsReachIdx]
              simp only [evalSub_add_eq, evalSub_mul_eq]
              rw [evalSub_upd1_congr e1 uVar su aTerm (by omega),
                  evalSub_upd1_congr NumTerm.var uVar su aTerm (by omega), ha1 ρ L,
                  evalSub_upd1_congr e1 uVar su dTerm (by omega),
                  evalSub_upd1_congr NumTerm.var uVar su dTerm (by omega), hd1 ρ L]
              dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]⟩,
            ⟨rfl, fun ρ L _ => by
              dsimp only [bfsReachIdx]
              simp only [evalSub_add_eq, evalSub_mul_eq]
              rw [evalSub_upd1_congr e1 uVar su aTerm (by omega),
                  evalSub_upd1_congr NumTerm.var uVar su aTerm (by omega), ha1 ρ L,
                  evalSub_upd1_congr NumTerm.var uVar su vTerm (by omega), evalSub_id_eq]
              dsimp only [e1, evalSub, NumTerm.evalLen]
              rw [updateEnv_same, updateEnv_same,
                  updateEnv_ne _ _ (show vFresh ≠ uVar by dsimp +zetaDelta only []; omega),
                  updateEnv_same]⟩⟩⟩⟩)
    (v0W (.ax (.lt vTerm aTerm)) (by v0m) (by v0m))
    (v0W (.ax (lhsDV.iff rhsDV)) (by v0m) (by v0m))

/-- Monotone step persistence of BFS reachability in `V⁰`: `R(d, v) → R(d + 1, v)` for `d, v < a`. -/
def v0_bfsReach_mono_step (E R : Nat) (aTerm sTerm dTerm vTerm : NumTerm) :
    V0ExtProof [bfsReachForm E R aTerm sTerm, .lt dTerm aTerm, .lt vTerm aTerm,
      .mem (bfsReachIdx aTerm dTerm vTerm) R]
      [.mem (bfsReachIdx aTerm (.add dTerm .one) vTerm) R] := by
  let uVar := max aTerm.maxVar (max dTerm.maxVar vTerm.maxVar) + 1
  exact ldIffMPR _ _
    (v0W (v0_bfsReach_step E R aTerm sTerm dTerm vTerm uVar (by dsimp only [uVar]; omega))
      (by v0m) (by v0m))
    (.orR₁ _ _ (v0W (.ax (.mem (bfsReachIdx aTerm dTerm vTerm) R)) (by v0m) (by v0m)))

/-- Edge-extension step of BFS reachability in `V⁰`: `R(d, u) ∧ E(u, v) → R(d + 1, v)`. -/
def v0_bfsReach_edge_step (E R : Nat) (aTerm sTerm dTerm uTerm vTerm : NumTerm) :
    V0ExtProof [bfsReachForm E R aTerm sTerm, .lt dTerm aTerm, .lt uTerm aTerm, .lt vTerm aTerm,
      .mem (bfsReachIdx aTerm dTerm uTerm) R, .mem (bfsReachIdx aTerm uTerm vTerm) E]
      [.mem (bfsReachIdx aTerm (.add dTerm .one) vTerm) R] := by
  let uVar := max aTerm.maxVar (max dTerm.maxVar (max uTerm.maxVar vTerm.maxVar)) + 1
  refine ldIffMPR _ _
    (v0W (v0_bfsReach_step E R aTerm sTerm dTerm vTerm uVar (by dsimp only [uVar]; omega))
      (by v0m) (by v0m)) (.orR₂ _ _ ?_)
  exact v0BExWit uVar aTerm uTerm
    (.and (.mem (bfsReachIdx aTerm dTerm (.var uVar)) R) (.mem (bfsReachIdx aTerm (.var uVar) vTerm) E))
    (.and (.mem (bfsReachIdx aTerm dTerm uTerm) R) (.mem (bfsReachIdx aTerm uTerm vTerm) E))
    ⟨⟨rfl, fun ρ L _ => by
        dsimp only [bfsReachIdx]
        simp only [evalSub_add_eq, evalSub_mul_eq, evalSub_id_eq]
        rw [evalSub_upd1_fresh uVar (t := aTerm) (by dsimp +zetaDelta only []; omega),
            evalSub_upd1_fresh uVar (t := dTerm) (by dsimp +zetaDelta only []; omega)]
        dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]⟩,
      ⟨rfl, fun ρ L _ => by
        dsimp only [bfsReachIdx]
        simp only [evalSub_add_eq, evalSub_mul_eq, evalSub_id_eq]
        rw [evalSub_upd1_fresh uVar (t := aTerm) (by dsimp +zetaDelta only []; omega),
            evalSub_upd1_fresh uVar (t := vTerm) (by dsimp +zetaDelta only []; omega)]
        dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]⟩⟩
    (v0W (.ax (.lt uTerm aTerm)) (by v0m) (by v0m))
    (.andR _ _
      (v0W (.ax (.mem (bfsReachIdx aTerm dTerm uTerm) R)) (by v0m) (by v0m))
      (v0W (.ax (.mem (bfsReachIdx aTerm uTerm vTerm) E)) (by v0m) (by v0m)))

private def bfsSourcePred (R : Nat) (aTerm sTerm : NumTerm) : TermPredForm where
  boundVar := max aTerm.maxVar sTerm.maxVar
  pred dTerm := .imp (.le dTerm aTerm) (.mem (bfsReachIdx aTerm dTerm sTerm) R)
  pred_maxVar dTerm := by
    dsimp only [bfsReachIdx, SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar]; omega
  pred_shape D s₁ s₂ t₁ t₂ hf ht := by
    have ha : ∀ ρ L, satArithList D ρ L → evalSub s₁ ρ L aTerm = evalSub s₂ ρ L aTerm :=
      fun ρ L hD => evalSub_maxVar_ld s₁ s₂ ρ L aTerm fun y hy => hf y (by omega) ρ L hD
    have hs : ∀ ρ L, satArithList D ρ L → evalSub s₁ ρ L sTerm = evalSub s₂ ρ L sTerm :=
      fun ρ L hD => evalSub_maxVar_ld s₁ s₂ ρ L sTerm fun y hy => hf y (by omega) ρ L hD
    exact sameShape_imp (fun ρ L hD => by rw [ht ρ L hD, ha ρ L hD])
      ⟨rfl, fun ρ L hD => by
        dsimp only [bfsReachIdx]
        simp only [evalSub_add_eq, evalSub_mul_eq, ht ρ L hD, ha ρ L hD, hs ρ L hD]⟩

/-- `V⁰` proves `R(d, s)` at every depth `d ≤ a` when `s < a`. -/
def v0_bfsReach_source_at (E R : Nat) (aTerm sTerm dTerm : NumTerm) :
    V0ExtProof [bfsReachForm E R aTerm sTerm, .lt sTerm aTerm, .le dTerm aTerm]
      [.mem (bfsReachIdx aTerm dTerm sTerm) R] := by
  have hind : V0ExtProof [bfsReachForm E R aTerm sTerm, .lt sTerm aTerm]
      [(bfsSourcePred R aTerm sTerm).pred dTerm] := by
    refine v0IndPred (bfsSourcePred R aTerm sTerm) _ [] dTerm ?_ ?_
    · refine v0ImpR _ _ ?_
      refine v0Cut1 (.mem sTerm R)
        (ldIffMPR _ _ (v0W (v0_bfsReach_base E R aTerm sTerm sTerm) (by v0m) (by v0m))
          (v0ATrue (.eq sTerm sTerm) rfl (fun _ _ => rfl) List.mem_cons_self)) ?_
      exact v0MemTransfer R sTerm (bfsReachIdx aTerm .zero sTerm)
        (v0ATrue (.eq sTerm (bfsReachIdx aTerm .zero sTerm)) rfl
          (fun _ _ => by simp [satArithAtomP, bfsReachIdx]) List.mem_cons_self)
        (v0W (.ax (.mem sTerm R)) (by v0m) (by v0m))
    · intro z _
      let z1 := NumTerm.add (.var z) .one
      refine v0ImpR _ _ ?_
      refine v0Cut1 (.lt (.var z) aTerm)
        (v0A1 (.le z1 aTerm) (.lt (.var z) aTerm) rfl rfl fun _ _ h => by
          dsimp only [satArithAtomP, z1, NumTerm.evalLen] at *; omega) ?_
      refine v0Cut1 (.le (.var z) aTerm)
        (v0A1 (.lt (.var z) aTerm) (.le (.var z) aTerm) rfl rfl fun _ _ h => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega) ?_
      refine v0Cut1 (.mem (bfsReachIdx aTerm (.var z) sTerm) R)
        (v0ImpElim (.le (.var z) aTerm) _
          (v0W (.ax ((bfsSourcePred R aTerm sTerm).pred (.var z)))
            (by dsimp only [bfsSourcePred]; v0m) (by dsimp only [bfsSourcePred]; v0m))
          (v0W (.ax (.le (.var z) aTerm)) (by v0m) (by v0m))) ?_
      exact v0W (v0_bfsReach_mono_step E R aTerm sTerm (.var z) sTerm) (by v0m) (by v0m)
  exact v0ImpElim (.le dTerm aTerm) _
    (v0W hind (by v0m) (by dsimp only [bfsSourcePred]; v0m))
    (v0W (.ax (.le dTerm aTerm)) (by v0m) (by v0m))

/-! ## Section 2: Batched Inductive Counting Table (`VNL`) -/

/-- Inner quantifier-free matrix of the positive-layer transition in `indCountStepForm`. -/
def indCountPosBody (R : Nat) (aTerm l p q d i : NumTerm) : SigmaB0Form :=
  let a1 := NumTerm.add aTerm .one
  let base := NumTerm.mul d a1
  .and (.eq (.add i .one) l)
    (.and (.le base p) (.and (.lt p (.add base a1))
      (.and (.le base q) (.and (.lt q (.add base a1))
        (countStepForm R (bfsReachIdx aTerm d i) p q)))))

private theorem indCountPosBody_shape {C : List SigmaB0Form} (R : Nat) (s₁ s₂ : Nat → NumTerm)
    (a₁ a₂ l₁ l₂ p₁ p₂ q₁ q₂ d₁ d₂ i₁ i₂ : NumTerm)
    (ha : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L a₁ = evalSub s₂ ρ L a₂)
    (hl : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L l₁ = evalSub s₂ ρ L l₂)
    (hp : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L p₁ = evalSub s₂ ρ L p₂)
    (hq : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L q₁ = evalSub s₂ ρ L q₂)
    (hd : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L d₁ = evalSub s₂ ρ L d₂)
    (hi : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L i₁ = evalSub s₂ ρ L i₂) :
    SameArithShapeEnv C s₁ s₂
      (indCountPosBody R a₁ l₁ p₁ q₁ d₁ i₁) (indCountPosBody R a₂ l₂ p₂ q₂ d₂ i₂) := by
  have hidx : ∀ ρ L, satArithList C ρ L →
      evalSub s₁ ρ L (bfsReachIdx a₁ d₁ i₁) = evalSub s₂ ρ L (bfsReachIdx a₂ d₂ i₂) := fun ρ L hC => by
    dsimp only [bfsReachIdx]
    simp only [evalSub_add_eq, evalSub_mul_eq, hd ρ L hC, ha ρ L hC, hi ρ L hC]
  exact ⟨fun ρ L hC => by simp only [evalSub_add_eq, evalSub_one_eq, hi ρ L hC, hl ρ L hC],
    ⟨fun ρ L hC => by simp only [evalSub_mul_eq, evalSub_add_eq, evalSub_one_eq, hd ρ L hC, ha ρ L hC, hp ρ L hC],
      ⟨fun ρ L hC => by simp only [evalSub_mul_eq, evalSub_add_eq, evalSub_one_eq, hp ρ L hC, hd ρ L hC, ha ρ L hC],
        ⟨fun ρ L hC => by simp only [evalSub_mul_eq, evalSub_add_eq, evalSub_one_eq, hd ρ L hC, ha ρ L hC, hq ρ L hC],
          ⟨fun ρ L hC => by simp only [evalSub_mul_eq, evalSub_add_eq, evalSub_one_eq, hq ρ L hC, hd ρ L hC, ha ρ L hC],
            ⟨⟨⟨rfl, hidx⟩, fun ρ L hC => by simp only [hq ρ L hC, hp ρ L hC]⟩,
              ⟨⟨rfl, hidx⟩, fun ρ L hC => by simp only [evalSub_add_eq, evalSub_one_eq, hq ρ L hC, hp ρ L hC]⟩⟩⟩⟩⟩⟩⟩

/-- Pure `Σ^B_0` transition predicate of the batched inductive-counting DAG: layer `0` maps
root `0` to `(d, 0)` for all `0 ≤ d ≤ a`, and layer `l = i + 1` (`0 ≤ i < a`) advances `(d, p)` to
`(d, c)` according to `R(d, i)`. -/
def indCountStepForm (R : Nat) (aTerm l p q : NumTerm) : SigmaB0Form :=
  let dv := max aTerm.maxVar (max l.maxVar (max p.maxVar q.maxVar)) + 1
  let iv := dv + 1
  let a1 := NumTerm.add aTerm .one
  .or (.and (.eq l .zero) (.bEx dv a1 (.eq q (.mul (.var dv) a1))))
    (.bEx dv a1 (.bEx iv aTerm (indCountPosBody R aTerm l p q (.var dv) (.var iv))))

/-- Layered-DAG specification for batched inductive counting across all `0 ≤ d ≤ a` simultaneously
(`a + 2` layers of width `(a + 1)²`). -/
def indCountDagSpec (R : Nat) (aTerm : NumTerm) : LayeredDagSpec where
  layersTerm := .add aTerm .one
  widthTerm := .mul (.add aTerm .one) (.add aTerm .one)
  baseVar := aTerm.maxVar
  layers_le := by dsimp only [NumTerm.maxVar]; omega
  width_le := by dsimp only [NumTerm.maxVar]; omega
  step := indCountStepForm R aTerm
  step_shape C s₁ s₂ l₁ l₂ p₁ p₂ q₁ q₂ hB hl hp hq := by
    have ha : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L aTerm = evalSub s₂ ρ L aTerm :=
      fun ρ L hC => evalSub_maxVar_ld s₁ s₂ ρ L aTerm fun y hy => hB y hy ρ L hC
    let dv1 := max aTerm.maxVar (max l₁.maxVar (max p₁.maxVar q₁.maxVar)) + 1
    let dv2 := max aTerm.maxVar (max l₂.maxVar (max p₂.maxVar q₂.maxVar)) + 1
    change SameArithShapeEnv C s₁ s₂
      (.or (.and (.eq l₁ .zero) (.bEx dv1 (.add aTerm .one) (.eq q₁ (.mul (.var dv1) (.add aTerm .one)))))
        (.bEx dv1 (.add aTerm .one) (.bEx (dv1 + 1) aTerm
          (indCountPosBody R aTerm l₁ p₁ q₁ (.var dv1) (.var (dv1 + 1))))))
      (.or (.and (.eq l₂ .zero) (.bEx dv2 (.add aTerm .one) (.eq q₂ (.mul (.var dv2) (.add aTerm .one)))))
        (.bEx dv2 (.add aTerm .one) (.bEx (dv2 + 1) aTerm
          (indCountPosBody R aTerm l₂ p₂ q₂ (.var dv2) (.var (dv2 + 1))))))
    refine ⟨⟨fun ρ L hC => by simp only [evalSub_zero_eq, hl ρ L hC],
        ⟨fun ρ L hC => by simp only [evalSub_add_eq, evalSub_one_eq, ha ρ L hC], fun sd ρ L hC => by
          simp only [evalSub_mul_eq, evalSub_add_eq, evalSub_one_eq]
          rw [evalSub_upd1_congr s₁ dv1 sd q₁ (by dsimp +zetaDelta only []; omega),
              evalSub_upd1_congr s₂ dv2 sd q₂ (by dsimp +zetaDelta only []; omega), hq ρ L hC,
              evalSub_upd1_congr s₁ dv1 sd aTerm (by dsimp +zetaDelta only []; omega),
              evalSub_upd1_congr s₂ dv2 sd aTerm (by dsimp +zetaDelta only []; omega), ha ρ L hC]
          dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]⟩⟩,
      ⟨fun ρ L hC => by simp only [evalSub_add_eq, evalSub_one_eq, ha ρ L hC], fun sd => ?_⟩⟩
    set e1 := updateEnv s₁ dv1 sd; set e2 := updateEnv s₂ dv2 sd
    have ha1 : ∀ ρ L, satArithList C ρ L → evalSub e1 ρ L aTerm = evalSub e2 ρ L aTerm := fun ρ L hC => by
      rw [evalSub_upd1_congr s₁ dv1 sd aTerm (by dsimp +zetaDelta only []; omega),
          evalSub_upd1_congr s₂ dv2 sd aTerm (by dsimp +zetaDelta only []; omega)]; exact ha ρ L hC
    refine ⟨ha1, fun si => ?_⟩
    set f1 := updateEnv e1 (dv1 + 1) si; set f2 := updateEnv e2 (dv2 + 1) si
    exact indCountPosBody_shape R f1 f2 aTerm aTerm l₁ l₂ p₁ p₂ q₁ q₂
      (.var dv1) (.var dv2) (.var (dv1 + 1)) (.var (dv2 + 1))
      (fun ρ L hC => by
        rw [evalSub_upd1_congr e1 (dv1 + 1) si aTerm (by dsimp +zetaDelta only []; omega),
            evalSub_upd1_congr e2 (dv2 + 1) si aTerm (by dsimp +zetaDelta only []; omega)]
        exact ha1 ρ L hC)
      (fun ρ L hC => by
        rw [evalSub_upd1_congr e1 (dv1 + 1) si l₁ (by dsimp +zetaDelta only []; omega),
            evalSub_upd1_congr s₁ dv1 sd l₁ (by dsimp +zetaDelta only []; omega),
            evalSub_upd1_congr e2 (dv2 + 1) si l₂ (by dsimp +zetaDelta only []; omega),
            evalSub_upd1_congr s₂ dv2 sd l₂ (by dsimp +zetaDelta only []; omega)]
        exact hl ρ L hC)
      (fun ρ L hC => by
        rw [evalSub_upd1_congr e1 (dv1 + 1) si p₁ (by dsimp +zetaDelta only []; omega),
            evalSub_upd1_congr s₁ dv1 sd p₁ (by dsimp +zetaDelta only []; omega),
            evalSub_upd1_congr e2 (dv2 + 1) si p₂ (by dsimp +zetaDelta only []; omega),
            evalSub_upd1_congr s₂ dv2 sd p₂ (by dsimp +zetaDelta only []; omega)]
        exact hp ρ L hC)
      (fun ρ L hC => by
        rw [evalSub_upd1_congr e1 (dv1 + 1) si q₁ (by dsimp +zetaDelta only []; omega),
            evalSub_upd1_congr s₁ dv1 sd q₁ (by dsimp +zetaDelta only []; omega),
            evalSub_upd1_congr e2 (dv2 + 1) si q₂ (by dsimp +zetaDelta only []; omega),
            evalSub_upd1_congr s₂ dv2 sd q₂ (by dsimp +zetaDelta only []; omega)]
        exact hq ρ L hC)
      (fun _ _ _ => by
        dsimp only [f1, f2, e1, e2, evalSub, NumTerm.evalLen]
        rw [updateEnv_ne _ _ (show dv1 ≠ dv1 + 1 by omega),
            updateEnv_ne _ _ (show dv2 ≠ dv2 + 1 by omega),
            updateEnv_same, updateEnv_same])
      (fun _ _ _ => by dsimp only [f1, f2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])
  maxStrVar := max R (numTermMaxStrVar aTerm)
  layers_str_le := by dsimp only [numTermMaxStrVar]; omega
  width_str_le := by dsimp only [numTermMaxStrVar, Nat.max_zero]; omega
  step_str_le l p q hl hp hq := by
    dsimp only [indCountStepForm, indCountPosBody, countStepForm, bfsReachIdx,
      sigmaB0MaxStrVar, numTermMaxStrVar]
    rw [hl, hp, hq]; omega

/-- Flat bit index `(i + 1) * (a + 1)² + (d * (a + 1) + c)` inside the batched inductive-counting
table `N`. -/
def indCountIdx (aTerm dTerm iTerm cTerm : NumTerm) : NumTerm :=
  let a1 := NumTerm.add aTerm .one
  .add (.mul (.add iTerm .one) (.mul a1 a1)) (.add (.mul dTerm a1) cTerm)

/-- Pure `Σ^B_0` specification `indCountForm R N aTerm`: `N` is the `(a + 2) × (a + 1)²` batched
inductive-counting table for `R` across `0 ≤ d, i, c ≤ a`. -/
def indCountForm (R N : Nat) (aTerm : NumTerm) : SigmaB0Form :=
  layeredDagForm (indCountDagSpec R aTerm) N

/-- Renaming `N` to `N'` in `indCountForm R N aTerm` yields `indCountForm R N' aTerm` whenever
`N ≠ R` and `N` is absent from `aTerm`. -/
theorem sigmaB0RenameStr_indCountForm (R N N' : Nat) (aTerm : NumTerm)
    (hNR : N ≠ R) (hNa : aTerm.hasStrVar N = false) :
    sigmaB0RenameStr N N' (indCountForm R N aTerm) = indCountForm R N' aTerm := by
  have ha := numTermRenameStr_unused N N' aTerm hNa
  dsimp only [indCountForm, layeredDagForm, indCountDagSpec, indCountStepForm, indCountPosBody,
    countStepForm, bfsReachIdx, LayeredDagSpec.nodeIdx, SigmaB0Form.iff, SigmaB0Form.imp,
    sigmaB0RenameStr, numTermRenameStr]
  simp [ha, Ne.symm hNR]

/-- `indCountForm` mentions no string variable `Z` distinct from `R` and `N` and absent from `aTerm`. -/
theorem indCountForm_hasStrVar (R N Z : Nat) (aTerm : NumTerm)
    (hZR : Z ≠ R) (hZN : Z ≠ N) (hZa : aTerm.hasStrVar Z = false) :
    (indCountForm R N aTerm).hasStrVar Z = false := by
  dsimp only [indCountForm, layeredDagForm, indCountDagSpec, indCountStepForm, indCountPosBody,
    countStepForm, bfsReachIdx, LayeredDagSpec.nodeIdx, SigmaB0Form.iff, SigmaB0Form.imp,
    SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  simp [hZa, Ne.symm hZR, Ne.symm hZN]

/-- `VNL` unconditionally proves the existence of the batched inductive-counting table `N`
satisfying `indCountForm R N aTerm`. -/
def vnl_proves_ind_count (R N : Nat) (aTerm : NumTerm)
    (hNR : N ≠ R) (hNa : aTerm.hasStrVar N = false) :
    VNLProof [] [] [.bExStr N
      (.mul (.add (.add aTerm .one) .one) (.mul (.add aTerm .one) (.add aTerm .one)))
      (indCountForm R N aTerm)] :=
  vnl_layered_dag_any (indCountDagSpec R aTerm) N fun N' _ =>
    sigmaB0RenameStr_indCountForm R N N' aTerm hNR hNa

private def v0_indDag_base (R N : Nat) (aTerm qTerm : NumTerm) :
    V0ExtProof [indCountForm R N aTerm, .lt qTerm (.mul (.add aTerm .one) (.add aTerm .one))]
      [(SigmaB0Form.mem qTerm N).iff (.eq qTerm .zero)] :=
  v0_layeredDag_base (indCountDagSpec R aTerm) N qTerm

private def v0_indDag_step (R N : Nat) (aTerm lTerm qTerm : NumTerm)
    (pVar : Nat) (hp : max aTerm.maxVar (max lTerm.maxVar qTerm.maxVar) < pVar) :
    V0ExtProof [indCountForm R N aTerm, .lt lTerm (.add aTerm .one),
      .lt qTerm (.mul (.add aTerm .one) (.add aTerm .one))]
      [(SigmaB0Form.mem (.add (.mul (.add lTerm .one) (.mul (.add aTerm .one) (.add aTerm .one))) qTerm) N).iff
        (.bEx pVar (.mul (.add aTerm .one) (.add aTerm .one))
          (.and (.mem (.add (.mul lTerm (.mul (.add aTerm .one) (.add aTerm .one))) (.var pVar)) N)
            (indCountStepForm R aTerm lTerm (.var pVar) qTerm)))] :=
  v0_layeredDag_step (indCountDagSpec R aTerm) N lTerm qTerm pVar hp

/-- `V⁰` derives the `i = 0` initialization `N(d, 0, c) ↔ c = 0` for `d, c < a + 1`. -/
def v0_indCount_base (R N : Nat) (aTerm dTerm cTerm : NumTerm) :
    V0ExtProof [indCountForm R N aTerm, .lt dTerm (.add aTerm .one), .lt cTerm (.add aTerm .one)]
      [(SigmaB0Form.mem (indCountIdx aTerm dTerm .zero cTerm) N).iff (.eq cTerm .zero)] := by
  let spec := indCountDagSpec R aTerm
  let a1 := NumTerm.add aTerm .one
  let W := NumTerm.mul a1 a1
  let q := NumTerm.add (.mul dTerm a1) cTerm
  let pV := max aTerm.maxVar q.maxVar + 1
  have hqW : V0ExtProof [.lt dTerm a1, .lt cTerm a1] [.lt q W] :=
    v0A2 (.lt dTerm a1) (.lt cTerm a1) (.lt q W) rfl rfl rfl fun _ _ h1 h2 => pair_lt_sq h1 h2
  have hl0 : V0ExtProof [] [.lt .zero (.add aTerm .one)] :=
    v0ATrue (.lt .zero (.add aTerm .one)) rfl (fun _ _ => by simp [satArithAtomP]) List.mem_cons_self
  refine v0Cut1 (.lt q W) (v0W hqW (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt .zero (.add aTerm .one)) (v0W hl0 (by v0m) (by v0m)) ?_
  let exN := SigmaB0Form.bEx pV W (.and (.mem (.add (.mul .zero W) (.var pV)) N)
    (indCountStepForm R aTerm .zero (.var pV) q))
  let stepIffN := (SigmaB0Form.mem (indCountIdx aTerm dTerm .zero cTerm) N).iff exN
  refine v0Cut1 stepIffN
    (v0W (v0_indDag_step R N aTerm .zero q pV (by dsimp +zetaDelta only [NumTerm.maxVar]; omega))
      (by dsimp only [W, a1]; v0m)
      (by dsimp only [stepIffN, exN, indCountIdx, W, q, a1]; v0m)) ?_
  refine v0IffR _ _ ?_ ?_
  · refine v0Cut1 exN
      (ldIffMP _ _ (v0W (.ax stepIffN) (by v0m) (by v0m))
        (v0W (.ax (.mem (indCountIdx aTerm dTerm .zero cTerm) N)) (by v0m) (by v0m))) ?_
    refine ldBExElimBnd pV W _ pV
      (fun p => .and (.mem (.add (.mul .zero W) (.var p)) N)
        (indCountStepForm R aTerm .zero (.var p) q))
      (fun p _ => by
        have hstep := spec.step_shape [] (updateEnv NumTerm.var pV (.var p)) NumTerm.var
          .zero .zero (.var pV) (.var p) q q
          (fun y hy _ _ _ => by
            dsimp only [spec, indCountDagSpec] at hy
            rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hy ⊢; omega)])
          (fun _ _ _ => rfl)
          (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)
          (fun ρ L _ => by
            rw [evalSub_upd1_fresh pV (t := q) (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
        exact ⟨⟨rfl, fun ρ L _ => by
          simp only [W, a1, evalSub_add_eq, evalSub_mul_eq, evalSub_zero_eq, evalSub_id_eq, Nat.zero_mul]
          dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl⟩, hstep⟩)
      fun p _ => v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ ?_))
    let dv := max aTerm.maxVar (max NumTerm.zero.maxVar (max (NumTerm.var p).maxVar q.maxVar)) + 1
    let iv := dv + 1
    change V0ExtProof (.or (.and (.eq .zero .zero) (.bEx dv a1 (.eq q (.mul (.var dv) a1))))
        (.bEx dv a1 (.bEx iv aTerm (indCountPosBody R aTerm .zero (.var p) q (.var dv) (.var iv)))) :: _) _
    refine .orL _ _ ?_ ?_
    · refine v0AndL _ _ (v0SwapL _ _ ?_)
      refine ldBExElimBnd dv a1 (.eq q (.mul (.var dv) a1)) dv
        (fun d0 => .eq q (.mul (.var d0) a1))
        (fun d0 _ ρ L _ => by
          simp only [a1, evalSub_mul_eq, evalSub_add_eq, evalSub_one_eq, evalSub_id_eq]
          rw [evalSub_upd1_fresh dv (t := q) (by dsimp +zetaDelta only []; omega),
              evalSub_upd1_fresh dv (t := aTerm) (by dsimp +zetaDelta only []; omega)]
          dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)
        fun d0 _ => ?_
      exact v0A2 (.lt cTerm a1) (.eq q (.mul (.var d0) a1)) (.eq cTerm .zero) rfl rfl rfl
        fun ρ L h1 h2 => by
          dsimp only [satArithAtomP, q, a1, NumTerm.evalLen] at *
          have hd_eq : ρ d0 = dTerm.evalLen ρ L := quo_eq_of_band h1 (by omega) (by omega)
          rw [hd_eq] at h2; omega
    · refine ldBExElimBnd dv a1 _ iv
        (fun d0 => .bEx iv aTerm (indCountPosBody R aTerm .zero (.var p) q (.var d0) (.var iv)))
        (fun d0 hd0 => ⟨fun ρ L _ => by
            rw [evalSub_upd1_fresh dv (t := aTerm) (by dsimp +zetaDelta only []; omega), evalSub_id_eq],
          fun si => indCountPosBody_shape R
            (updateEnv (updateEnv NumTerm.var dv (.var d0)) iv si) (updateEnv NumTerm.var iv si)
            aTerm aTerm .zero .zero (.var p) (.var p) q q (.var dv) (.var d0) (.var iv) (.var iv)
            (fun ρ L _ => by
              rw [evalSub_upd2_fresh_id dv iv (by dsimp +zetaDelta only []; omega) (by dsimp +zetaDelta only []; omega),
                  evalSub_upd1_fresh iv (by dsimp +zetaDelta only []; omega)])
            (fun _ _ _ => rfl)
            (fun _ _ _ => by
              dsimp only [evalSub, NumTerm.evalLen]
              rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [NumTerm.maxVar]; omega),
                  updateEnv_ne _ _ (by dsimp +zetaDelta only [NumTerm.maxVar]; omega),
                  updateEnv_ne _ _ (by dsimp +zetaDelta only [NumTerm.maxVar]; omega)])
            (fun ρ L _ => by
              rw [evalSub_upd2_fresh_id dv iv (by dsimp +zetaDelta only []; omega) (by dsimp +zetaDelta only []; omega),
                  evalSub_upd1_fresh iv (by dsimp +zetaDelta only []; omega)])
            (fun _ _ _ => by
              dsimp only [evalSub, NumTerm.evalLen]
              rw [updateEnv_ne _ _ (show dv ≠ iv by dsimp +zetaDelta only []; omega), updateEnv_same,
                  updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd0 ⊢; omega)])
            (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])⟩)
        fun d0 hd0 => v0SwapL _ _ ?_
      refine ldBExElimBnd iv aTerm _ d0
        (fun i0 => indCountPosBody R aTerm .zero (.var p) q (.var d0) (.var i0))
        (fun i0 _ => indCountPosBody_shape R (updateEnv NumTerm.var iv (.var i0)) NumTerm.var
          aTerm aTerm .zero .zero (.var p) (.var p) q q (.var d0) (.var d0) (.var iv) (.var i0)
          (fun ρ L _ => by rw [evalSub_upd1_fresh iv (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
          (fun _ _ _ => rfl)
          (fun _ _ _ => by
            dsimp only [evalSub, NumTerm.evalLen]
            rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [NumTerm.maxVar]; omega)]; rfl)
          (fun ρ L _ => by rw [evalSub_upd1_fresh iv (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
          (fun _ _ _ => by
            dsimp only [evalSub, NumTerm.evalLen]
            rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd0 ⊢; omega)]; rfl)
          (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl))
        fun i0 _ => v0SwapL _ _ (v0AndL _ _ ?_)
      exact v0ABot1 (.eq (.add (.var i0) .one) .zero) rfl fun _ _ h => by
        dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega
  · have h0W : V0ExtProof [] [.lt .zero W] :=
      v0ATrue (.lt .zero W) rfl
        (fun _ _ => by dsimp only [satArithAtomP, W, a1, NumTerm.evalLen]; exact Nat.mul_pos (by omega) (by omega))
        List.mem_cons_self
    refine v0Cut1 (.lt .zero W) (v0W h0W (by v0m) (by v0m)) ?_
    refine v0Cut1 ((SigmaB0Form.mem .zero N).iff (.eq .zero .zero))
      (v0W (v0_indDag_base R N aTerm .zero) (by v0m) (by v0m)) ?_
    refine v0Cut1 (.mem (.add (.mul .zero W) .zero) N)
      (v0MemTransfer N .zero (.add (.mul .zero W) .zero)
        (v0ATrue (.eq .zero (.add (.mul .zero W) .zero)) rfl
          (fun _ _ => by simp [satArithAtomP]) List.mem_cons_self)
        (ldIffMPR _ _ (v0W (.ax ((SigmaB0Form.mem .zero N).iff (.eq .zero .zero))) (by v0m) (by v0m))
          (v0ATrue (.eq .zero .zero) rfl (fun _ _ => rfl) List.mem_cons_self))) ?_
    let dv0 := max aTerm.maxVar (max NumTerm.zero.maxVar (max NumTerm.zero.maxVar q.maxVar)) + 1
    have hstep0 : V0ExtProof [.lt dTerm a1, .eq cTerm .zero]
        [indCountStepForm R aTerm .zero .zero q] := by
      refine .orR₁ _ _ (.andR _ _
        (v0ATrue (.eq .zero .zero) rfl (fun _ _ => rfl) List.mem_cons_self) ?_)
      refine v0Cut1 (.eq q (.mul dTerm a1))
        (v0A1 (.eq cTerm .zero) (.eq q (.mul dTerm a1)) rfl rfl fun _ _ h => by
          dsimp only [satArithAtomP, q, a1, NumTerm.evalLen] at *; omega) ?_
      exact v0BExWit dv0 a1 dTerm (.eq q (.mul (.var dv0) a1)) (.eq q (.mul dTerm a1))
        (fun ρ L _ => by
          simp only [a1, evalSub_mul_eq, evalSub_add_eq, evalSub_one_eq, evalSub_id_eq]
          rw [evalSub_upd1_fresh dv0 (t := q) (by dsimp +zetaDelta only []; omega),
              evalSub_upd1_fresh dv0 (t := aTerm) (by dsimp +zetaDelta only []; omega)]
          dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same])
        (v0W (.ax (.lt dTerm a1)) (by v0m) (by v0m))
        (v0W (.ax (.eq q (.mul dTerm a1))) (by v0m) (by v0m))
    refine v0Cut1 (indCountStepForm R aTerm .zero .zero q) (v0W hstep0 (by v0m) (by v0m)) ?_
    refine v0Cut1 exN
      (v0BExWit pV W .zero
        (.and (.mem (.add (.mul .zero W) (.var pV)) N) (indCountStepForm R aTerm .zero (.var pV) q))
        (.and (.mem (.add (.mul .zero W) .zero) N) (indCountStepForm R aTerm .zero .zero q))
        (by
          have hst := spec.step_shape [] (updateEnv NumTerm.var pV .zero) NumTerm.var
            .zero .zero (.var pV) .zero q q
            (fun y hy _ _ _ => by
              dsimp only [spec, indCountDagSpec] at hy
              rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hy ⊢; omega)])
            (fun _ _ _ => rfl)
            (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)
            (fun ρ L _ => by
              rw [evalSub_upd1_fresh pV (t := q) (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
          exact ⟨⟨rfl, fun _ _ _ => by
            simp only [W, a1, evalSub_add_eq, evalSub_mul_eq, evalSub_zero_eq, evalSub_id_eq, Nat.zero_mul]
            dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl⟩, hst⟩)
        (v0W (.ax (.lt .zero W)) (by v0m) (by v0m))
        (.andR _ _
          (v0W (.ax (.mem (.add (.mul .zero W) .zero) N)) (by v0m) (by v0m))
          (v0W (.ax (indCountStepForm R aTerm .zero .zero q)) (by v0m) (by v0m)))) ?_
    exact ldIffMPR _ _ (v0W (.ax stepIffN) (by v0m) (by v0m)) (v0W (.ax exN) (by v0m) (by v0m))

/-- `V⁰` forward step rule for `indCountForm`: `N(d, i, p)` and `countStepForm R (d * a + i) p c`
imply `N(d, i + 1, c)` for `d, p, c < a + 1` and `i < a`. -/
def v0_indCount_step_fwd (R N : Nat) (aTerm dTerm iTerm pTerm cTerm : NumTerm) :
    V0ExtProof [indCountForm R N aTerm, .lt dTerm (.add aTerm .one), .lt iTerm aTerm,
      .lt pTerm (.add aTerm .one), .lt cTerm (.add aTerm .one),
      .mem (indCountIdx aTerm dTerm iTerm pTerm) N,
      countStepForm R (bfsReachIdx aTerm dTerm iTerm) pTerm cTerm]
      [.mem (indCountIdx aTerm dTerm (.add iTerm .one) cTerm) N] := by
  let spec := indCountDagSpec R aTerm
  let a1 := NumTerm.add aTerm .one
  let W := NumTerm.mul a1 a1
  let base := NumTerm.mul dTerm a1
  let p0 := NumTerm.add base pTerm
  let q0 := NumTerm.add base cTerm
  let i1 := NumTerm.add iTerm .one
  let pV := max aTerm.maxVar (max i1.maxVar (max p0.maxVar q0.maxVar)) + 1
  have hpW : V0ExtProof [.lt dTerm a1, .lt pTerm a1] [.lt p0 W] :=
    v0A2 (.lt dTerm a1) (.lt pTerm a1) (.lt p0 W) rfl rfl rfl fun _ _ h1 h2 => pair_lt_sq h1 h2
  have hqW : V0ExtProof [.lt dTerm a1, .lt cTerm a1] [.lt q0 W] :=
    v0A2 (.lt dTerm a1) (.lt cTerm a1) (.lt q0 W) rfl rfl rfl fun _ _ h1 h2 => pair_lt_sq h1 h2
  have hi1 : V0ExtProof [.lt iTerm aTerm] [.lt i1 a1] :=
    v0A1 (.lt iTerm aTerm) (.lt i1 a1) rfl rfl fun _ _ h => by
      dsimp only [satArithAtomP, i1, a1, NumTerm.evalLen] at *; omega
  refine v0Cut1 (.lt p0 W) (v0W hpW (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt q0 W) (v0W hqW (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt i1 a1) (v0W hi1 (by v0m) (by v0m)) ?_
  let exN := SigmaB0Form.bEx pV W (.and (.mem (.add (.mul i1 W) (.var pV)) N)
    (indCountStepForm R aTerm i1 (.var pV) q0))
  let stepIffN := (SigmaB0Form.mem (indCountIdx aTerm dTerm i1 cTerm) N).iff exN
  refine v0Cut1 stepIffN
    (v0W (v0_indDag_step R N aTerm i1 q0 pV (by dsimp +zetaDelta only [NumTerm.maxVar]; omega))
      (by dsimp only [W, a1]; v0m)
      (by dsimp only [stepIffN, exN, indCountIdx, i1, W, q0, base, a1]; v0m)) ?_
  have hcsShift : V0ExtProof [countStepForm R (bfsReachIdx aTerm dTerm iTerm) pTerm cTerm]
      [countStepForm R (bfsReachIdx aTerm dTerm iTerm) p0 q0] := by
    refine .orL _ _ ?_ ?_
    · exact v0AndL _ _ (.orR₁ _ _ (.andR _ _
        (v0W (.ax (.neg (.mem (bfsReachIdx aTerm dTerm iTerm) R))) (by v0m) (by v0m))
        (v0A1 (.eq cTerm pTerm) (.eq q0 p0) rfl rfl fun _ _ h => by
          dsimp only [satArithAtomP, p0, q0, NumTerm.evalLen] at *; omega)))
    · exact v0AndL _ _ (.orR₂ _ _ (.andR _ _
        (v0W (.ax (.mem (bfsReachIdx aTerm dTerm iTerm) R)) (by v0m) (by v0m))
        (v0A1 (.eq cTerm (.add pTerm .one)) (.eq q0 (.add p0 .one)) rfl rfl fun _ _ h => by
          dsimp only [satArithAtomP, p0, q0, NumTerm.evalLen] at *; omega)))
  refine v0Cut1 (countStepForm R (bfsReachIdx aTerm dTerm iTerm) p0 q0) (v0W hcsShift (by v0m) (by v0m)) ?_
  let dv := max aTerm.maxVar (max i1.maxVar (max p0.maxVar q0.maxVar)) + 1
  let iv := dv + 1
  let ivf := max iv (max dTerm.maxVar iTerm.maxVar) + 1
  have hposBody : V0ExtProof [.lt pTerm a1, .lt cTerm a1, countStepForm R (bfsReachIdx aTerm dTerm iTerm) p0 q0]
      [indCountPosBody R aTerm i1 p0 q0 dTerm iTerm] :=
    .andR _ _ (v0ATrue (.eq i1 i1) rfl (fun _ _ => rfl) List.mem_cons_self)
      (.andR _ _ (v0ATrue (.le base p0) rfl (fun _ _ => by dsimp only [satArithAtomP, p0, NumTerm.evalLen]; omega)
          List.mem_cons_self)
        (.andR _ _ (v0A1 (.lt pTerm a1) (.lt p0 (.add base a1)) rfl rfl fun _ _ h => by
            dsimp only [satArithAtomP, p0, NumTerm.evalLen] at *; omega)
          (.andR _ _ (v0ATrue (.le base q0) rfl (fun _ _ => by dsimp only [satArithAtomP, q0, NumTerm.evalLen]; omega)
              List.mem_cons_self)
            (.andR _ _ (v0A1 (.lt cTerm a1) (.lt q0 (.add base a1)) rfl rfl fun _ _ h => by
                dsimp only [satArithAtomP, q0, NumTerm.evalLen] at *; omega)
              (v0W (.ax (countStepForm R (bfsReachIdx aTerm dTerm iTerm) p0 q0)) (by v0m) (by v0m))))))
  refine v0Cut1 (indCountPosBody R aTerm i1 p0 q0 dTerm iTerm) (v0W hposBody (by v0m) (by v0m)) ?_
  let innerEx := SigmaB0Form.bEx ivf aTerm (indCountPosBody R aTerm i1 p0 q0 dTerm (.var ivf))
  refine v0Cut1 innerEx
    (v0BExWit ivf aTerm iTerm (indCountPosBody R aTerm i1 p0 q0 dTerm (.var ivf))
      (indCountPosBody R aTerm i1 p0 q0 dTerm iTerm)
      (indCountPosBody_shape R (updateEnv NumTerm.var ivf iTerm) NumTerm.var
        aTerm aTerm i1 i1 p0 p0 q0 q0 dTerm dTerm (.var ivf) iTerm
        (fun ρ L _ => by rw [evalSub_upd1_fresh ivf (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
        (fun ρ L _ => by
          rw [evalSub_upd1_fresh ivf (by dsimp +zetaDelta only [i1, NumTerm.maxVar]; omega),
              evalSub_id_eq])
        (fun ρ L _ => by
          rw [evalSub_upd1_fresh ivf (by dsimp +zetaDelta only [p0, base, a1, NumTerm.maxVar]; omega),
              evalSub_id_eq])
        (fun ρ L _ => by
          rw [evalSub_upd1_fresh ivf (by dsimp +zetaDelta only [q0, base, a1, NumTerm.maxVar]; omega),
              evalSub_id_eq])
        (fun ρ L _ => by rw [evalSub_upd1_fresh ivf (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
        (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]))
      (v0W (.ax (.lt iTerm aTerm)) (by v0m) (by v0m))
      (v0W (.ax (indCountPosBody R aTerm i1 p0 q0 dTerm iTerm)) (by v0m) (by v0m))) ?_
  refine v0Cut1 (indCountStepForm R aTerm i1 p0 q0)
    (.orR₂ _ _ (v0BExWit dv a1 dTerm
      (.bEx iv aTerm (indCountPosBody R aTerm i1 p0 q0 (.var dv) (.var iv)))
      innerEx
      ⟨fun ρ L _ => by
        rw [evalSub_upd1_fresh dv (by dsimp +zetaDelta only [a1, NumTerm.maxVar]; omega), evalSub_id_eq],
        fun si => indCountPosBody_shape R
          (updateEnv (updateEnv NumTerm.var dv dTerm) iv si) (updateEnv NumTerm.var ivf si)
          aTerm aTerm i1 i1 p0 p0 q0 q0 (.var dv) dTerm (.var iv) (.var ivf)
          (fun ρ L _ => by
            rw [evalSub_upd2_fresh_id dv iv (by dsimp +zetaDelta only []; omega) (by dsimp +zetaDelta only []; omega),
                evalSub_upd1_fresh ivf (by dsimp +zetaDelta only []; omega)])
          (fun ρ L _ => by
            rw [evalSub_upd2_fresh_id dv iv (by dsimp +zetaDelta only []; omega) (by dsimp +zetaDelta only []; omega),
                evalSub_upd1_fresh ivf (by dsimp +zetaDelta only [i1, NumTerm.maxVar]; omega)])
          (fun ρ L _ => by
            rw [evalSub_upd2_fresh_id dv iv (by dsimp +zetaDelta only []; omega) (by dsimp +zetaDelta only []; omega),
                evalSub_upd1_fresh ivf (by dsimp +zetaDelta only [p0, base, a1, NumTerm.maxVar]; omega)])
          (fun ρ L _ => by
            rw [evalSub_upd2_fresh_id dv iv (by dsimp +zetaDelta only []; omega) (by dsimp +zetaDelta only []; omega),
                evalSub_upd1_fresh ivf (by dsimp +zetaDelta only [q0, base, a1, NumTerm.maxVar]; omega)])
          (fun ρ L _ => by
            rw [evalSub_upd1_fresh ivf (t := dTerm) (by dsimp +zetaDelta only []; omega)]
            dsimp only [evalSub, NumTerm.evalLen]
            rw [updateEnv_ne _ _ (show dv ≠ iv by dsimp +zetaDelta only []; omega), updateEnv_same])
          (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])⟩
      (v0W (.ax (.lt dTerm a1)) (by v0m) (by v0m))
      (v0W (.ax innerEx) (by v0m) (by v0m)))) ?_
  refine v0Cut1 exN
    (v0BExWit pV W p0
      (.and (.mem (.add (.mul i1 W) (.var pV)) N) (indCountStepForm R aTerm i1 (.var pV) q0))
      (.and (.mem (.add (.mul i1 W) p0) N) (indCountStepForm R aTerm i1 p0 q0))
      (by
        have hst := spec.step_shape [] (updateEnv NumTerm.var pV p0) NumTerm.var
          i1 i1 (.var pV) p0 q0 q0
          (fun y hy _ _ _ => by
            dsimp only [spec, indCountDagSpec] at hy
            rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hy ⊢; omega)])
          (fun ρ L _ => by rw [evalSub_upd1_fresh pV (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
          (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same])
          (fun ρ L _ => by rw [evalSub_upd1_fresh pV (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
        exact ⟨⟨rfl, fun ρ L _ => by
          simp only [i1, W, a1, evalSub_add_eq, evalSub_mul_eq, evalSub_one_eq, evalSub_id_eq]
          rw [evalSub_upd1_fresh pV (t := iTerm) (by dsimp +zetaDelta only [i1, NumTerm.maxVar]; omega),
              evalSub_upd1_fresh pV (t := aTerm) (by dsimp +zetaDelta only []; omega)]
          dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]⟩, hst⟩)
      (v0W (.ax (.lt p0 W)) (by v0m) (by v0m))
      (.andR _ _
        (v0W (.ax (.mem (indCountIdx aTerm dTerm iTerm pTerm) N))
          (by v0m) (by dsimp only [indCountIdx, i1, W, p0, base, a1]; v0m))
        (v0W (.ax (indCountStepForm R aTerm i1 p0 q0)) (by v0m) (by v0m)))) ?_
  exact ldIffMPR _ _ (v0W (.ax stepIffN) (by v0m) (by v0m)) (v0W (.ax exN) (by v0m) (by v0m))


/-- Single-premise disjunctive arithmetic deduction rule `a ⊢ b ∨ c` in `V0ExtProof`. -/
def v0A1Or (a b c : SigmaB0Form)
    (ha : a.isArithAtom = true) (hb : b.isArithAtom = true) (hc : c.isArithAtom = true)
    (h : ∀ ρ L, satArithAtomP ρ L a → satArithAtomP ρ L b ∨ satArithAtomP ρ L c) :
    V0ExtProof [a] [.or b c] := by
  have hbase : V0ExtProof [a] [b, c] :=
    V0ExtProof.basicArith (Γ := [a]) (Δ := [b, c])
      (fun _ hx => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> assumption)
      fun ρ L hall => by
        have ha' : satArithAtomP ρ L a := by
          have h0 := hall a List.mem_cons_self
          cases a <;> simp [satArithAtom, satArithAtomP] at h0 ⊢ <;> exact h0
        rcases h ρ L ha' with hb' | hc'
        · refine ⟨b, List.mem_cons_self, ?_⟩
          cases b <;> simp [satArithAtom, satArithAtomP] at hb' ⊢ <;> exact hb'
        · refine ⟨c, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
          cases c <;> simp [satArithAtom, satArithAtomP] at hc' ⊢ <;> exact hc'
  exact .cut c
    (.cut b (v0W hbase (by v0m) (by v0m)) (v0W (.orR₁ b c (.ax b)) (by v0m) (by v0m)))
    (v0W (.orR₂ b c (.ax c)) (by v0m) (by v0m))

/-- Congruence of `evalSub` across `bfsReachIdx`. -/
theorem bfsReachIdx_evalSub {s₁ s₂ : Nat → NumTerm}
    {a₁ a₂ d₁ d₂ v₁ v₂ : NumTerm} {ρ L : Nat → Nat}
    (ha : evalSub s₁ ρ L a₁ = evalSub s₂ ρ L a₂)
    (hd : evalSub s₁ ρ L d₁ = evalSub s₂ ρ L d₂)
    (hv : evalSub s₁ ρ L v₁ = evalSub s₂ ρ L v₂) :
    evalSub s₁ ρ L (bfsReachIdx a₁ d₁ v₁) = evalSub s₂ ρ L (bfsReachIdx a₂ d₂ v₂) := by
  dsimp only [bfsReachIdx]; simp only [evalSub_add_eq, evalSub_mul_eq, ha, hd, hv]

/-- First-order `maxVar` bound for `bfsReachIdx`. -/
theorem bfsReachIdx_maxVar (a d v : NumTerm) :
    (bfsReachIdx a d v).maxVar ≤ max a.maxVar (max d.maxVar v.maxVar) := by
  dsimp only [bfsReachIdx, NumTerm.maxVar]; omega

/-- Congruence of `evalSub` across `indCountIdx`. -/
theorem indCountIdx_evalSub {s₁ s₂ : Nat → NumTerm}
    {a₁ a₂ d₁ d₂ i₁ i₂ c₁ c₂ : NumTerm} {ρ L : Nat → Nat}
    (ha : evalSub s₁ ρ L a₁ = evalSub s₂ ρ L a₂)
    (hd : evalSub s₁ ρ L d₁ = evalSub s₂ ρ L d₂)
    (hi : evalSub s₁ ρ L i₁ = evalSub s₂ ρ L i₂)
    (hc : evalSub s₁ ρ L c₁ = evalSub s₂ ρ L c₂) :
    evalSub s₁ ρ L (indCountIdx a₁ d₁ i₁ c₁) = evalSub s₂ ρ L (indCountIdx a₂ d₂ i₂ c₂) := by
  dsimp only [indCountIdx]
  simp only [evalSub_add_eq, evalSub_mul_eq, evalSub_one_eq, ha, hd, hi, hc]

/-- First-order `maxVar` bound for `indCountIdx`. -/
theorem indCountIdx_maxVar (a d i c : NumTerm) :
    (indCountIdx a d i c).maxVar ≤ max a.maxVar (max d.maxVar (max i.maxVar c.maxVar)) := by
  dsimp only [indCountIdx, NumTerm.maxVar]; omega

private theorem indCountBackBody_shape (R N : Nat) (aTerm dTerm iTerm cTerm : NumTerm)
    (pVar m : Nat) (hp : max aTerm.maxVar (max dTerm.maxVar (max iTerm.maxVar cTerm.maxVar)) < pVar) :
    SameArithShapeEnv [] (updateEnv NumTerm.var pVar (.var m)) NumTerm.var
      (.and (.mem (indCountIdx aTerm dTerm iTerm (.var pVar)) N)
        (countStepForm R (bfsReachIdx aTerm dTerm iTerm) (.var pVar) cTerm))
      (.and (.mem (indCountIdx aTerm dTerm iTerm (.var m)) N)
        (countStepForm R (bfsReachIdx aTerm dTerm iTerm) (.var m) cTerm)) := by
  set s1 := updateEnv NumTerm.var pVar (.var m)
  have ha : ∀ ρ L, evalSub s1 ρ L aTerm = evalSub NumTerm.var ρ L aTerm := fun ρ L => by
    rw [evalSub_upd1_fresh pVar (by omega), evalSub_id_eq]
  have hd : ∀ ρ L, evalSub s1 ρ L dTerm = evalSub NumTerm.var ρ L dTerm := fun ρ L => by
    rw [evalSub_upd1_fresh pVar (by omega), evalSub_id_eq]
  have hi : ∀ ρ L, evalSub s1 ρ L iTerm = evalSub NumTerm.var ρ L iTerm := fun ρ L => by
    rw [evalSub_upd1_fresh pVar (by omega), evalSub_id_eq]
  have hc : ∀ ρ L, evalSub s1 ρ L cTerm = evalSub NumTerm.var ρ L cTerm := fun ρ L => by
    rw [evalSub_upd1_fresh pVar (by omega), evalSub_id_eq]
  have hpv : ∀ ρ L, evalSub s1 ρ L (.var pVar) = evalSub NumTerm.var ρ L (.var m) := fun _ _ => by
    dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl
  exact ⟨⟨rfl, fun ρ L _ => indCountIdx_evalSub (ha ρ L) (hd ρ L) (hi ρ L) (hpv ρ L)⟩,
    ⟨⟨⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha ρ L) (hd ρ L) (hi ρ L)⟩,
      fun ρ L _ => by rw [hc ρ L, hpv ρ L]⟩,
     ⟨⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha ρ L) (hd ρ L) (hi ρ L)⟩,
      fun ρ L _ => by simp only [evalSub_add_eq, evalSub_one_eq, hc ρ L, hpv ρ L]⟩⟩⟩

/-- `V⁰` backward step elimination for `indCountForm`: from `N(d, i + 1, c)` (`d, c < a + 1`,
`i < a`), derives `∃ p < a + 1, N(d, i, p) ∧ countStepForm R (bfsReachIdx a d i) p c`. -/
def v0_indCount_step_back (R N : Nat) (aTerm dTerm iTerm cTerm : NumTerm)
    (pVar : Nat) (hp : max aTerm.maxVar (max dTerm.maxVar (max iTerm.maxVar cTerm.maxVar)) < pVar) :
    V0ExtProof [indCountForm R N aTerm, .lt dTerm (.add aTerm .one), .lt iTerm aTerm,
      .lt cTerm (.add aTerm .one), .mem (indCountIdx aTerm dTerm (.add iTerm .one) cTerm) N]
      [.bEx pVar (.add aTerm .one)
        (.and (.mem (indCountIdx aTerm dTerm iTerm (.var pVar)) N)
          (countStepForm R (bfsReachIdx aTerm dTerm iTerm) (.var pVar) cTerm))] := by
  let spec := indCountDagSpec R aTerm
  let a1 := NumTerm.add aTerm .one
  let W := NumTerm.mul a1 a1
  let i1 := NumTerm.add iTerm .one
  let base := NumTerm.mul dTerm a1
  let q0 := NumTerm.add base cTerm
  let rawPV := max pVar (max aTerm.maxVar (max i1.maxVar q0.maxVar)) + 1
  refine v0Cut1 (.lt i1 a1)
    (v0A1 (.lt iTerm aTerm) (.lt i1 a1) rfl rfl fun _ _ h => by
      dsimp only [satArithAtomP, i1, a1, NumTerm.evalLen] at *; omega) ?_
  refine v0Cut1 (.lt q0 W)
    (v0A2 (.lt dTerm a1) (.lt cTerm a1) (.lt q0 W) rfl rfl rfl fun _ _ => pair_lt_sq) ?_
  let exN := SigmaB0Form.bEx rawPV W
    (.and (.mem (.add (.mul i1 W) (.var rawPV)) N) (indCountStepForm R aTerm i1 (.var rawPV) q0))
  let stepIffN := (SigmaB0Form.mem (.add (.mul (.add i1 .one) W) q0) N).iff exN
  refine v0Cut1 stepIffN
    (v0W (v0_indDag_step R N aTerm i1 q0 rawPV (by dsimp +zetaDelta only []; omega))
      (by v0m) (by v0m)) ?_
  refine v0Cut1 exN
    (ldIffMP _ _ (v0W (.ax stepIffN) (by v0m) (by v0m))
      (v0W (.ax (.mem (indCountIdx aTerm dTerm i1 cTerm) N))
        (by v0m) (by dsimp only [indCountIdx, i1, W, q0, base, a1]; v0m))) ?_
  refine ldBExElimBnd rawPV W _ rawPV
    (fun p => .and (.mem (.add (.mul i1 W) (.var p)) N) (indCountStepForm R aTerm i1 (.var p) q0))
    (fun p _ => ⟨⟨rfl, fun ρ L _ => by
        simp only [i1, W, a1, evalSub_add_eq, evalSub_mul_eq, evalSub_one_eq]
        rw [evalSub_upd1_fresh rawPV (t := iTerm)
              (by dsimp +zetaDelta only [i1, NumTerm.maxVar]; omega),
            evalSub_upd1_fresh rawPV (t := aTerm) (by dsimp +zetaDelta only []; omega),
            evalSub_id_eq, evalSub_id_eq]
        dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl⟩,
      spec.step_shape [] (updateEnv NumTerm.var rawPV (.var p)) NumTerm.var
        i1 i1 (.var rawPV) (.var p) q0 q0
        (fun y hy _ _ _ => by
          dsimp only [spec, indCountDagSpec] at hy
          rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hy ⊢; omega)])
        (fun ρ L _ => by
          rw [evalSub_upd1_fresh rawPV (t := i1) (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
        (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)
        (fun ρ L _ => by
          rw [evalSub_upd1_fresh rawPV (t := q0) (by dsimp +zetaDelta only []; omega), evalSub_id_eq])⟩)
    fun p hp0 => v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ ?_))
  refine .orL _ _
    (v0AndL _ _ (v0ABot1 (.eq i1 .zero) rfl fun _ _ h => by
      dsimp only [satArithAtomP, i1, NumTerm.evalLen] at *; omega)) ?_
  let dv := max aTerm.maxVar (max i1.maxVar (max (NumTerm.var p).maxVar q0.maxVar)) + 1
  let iv := dv + 1
  refine ldBExElimBnd dv a1 (.bEx iv aTerm (indCountPosBody R aTerm i1 (.var p) q0 (.var dv) (.var iv)))
    (max p iv)
    (fun d' => .bEx iv aTerm (indCountPosBody R aTerm i1 (.var p) q0 (.var d') (.var iv)))
    (fun d' hd' => ⟨fun ρ L _ => by
        rw [evalSub_upd1_fresh dv (t := aTerm)
              (by dsimp +zetaDelta only []; omega), evalSub_id_eq],
      fun si => by
        set e1 := updateEnv (updateEnv NumTerm.var dv (.var d')) iv si
        set e2 := updateEnv NumTerm.var iv si
        exact indCountPosBody_shape R e1 e2 aTerm aTerm i1 i1 (.var p) (.var p) q0 q0
          (.var dv) (.var d') (.var iv) (.var iv)
          (fun ρ L _ => by
            rw [evalSub_upd2_fresh_id dv iv (by dsimp +zetaDelta only []; omega)
                  (by dsimp +zetaDelta only []; omega),
                evalSub_upd1_fresh iv (by dsimp +zetaDelta only []; omega)])
          (fun ρ L _ => by
            rw [evalSub_upd2_fresh_id dv iv (by dsimp +zetaDelta only []; omega)
                  (by dsimp +zetaDelta only []; omega),
                evalSub_upd1_fresh iv (by dsimp +zetaDelta only []; omega)])
          (fun _ _ _ => by
            dsimp only [e1, e2, evalSub, NumTerm.evalLen]
            rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [NumTerm.maxVar]; omega),
                updateEnv_ne _ _ (by dsimp +zetaDelta only [NumTerm.maxVar]; omega),
                updateEnv_ne _ _ (by dsimp +zetaDelta only [NumTerm.maxVar]; omega)])
          (fun ρ L _ => by
            rw [evalSub_upd2_fresh_id dv iv (by dsimp +zetaDelta only []; omega)
                  (by dsimp +zetaDelta only []; omega),
                evalSub_upd1_fresh iv (by dsimp +zetaDelta only []; omega)])
          (fun _ _ _ => by
            dsimp only [e1, e2, evalSub, NumTerm.evalLen]
            rw [updateEnv_ne _ _ (show dv ≠ iv by dsimp +zetaDelta only []; omega), updateEnv_same,
                updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd' ⊢; omega)])
          (fun _ _ _ => by dsimp only [e1, e2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])⟩)
    fun d' hd' => v0SwapL _ _ ?_
  refine ldBExElimBnd iv aTerm (indCountPosBody R aTerm i1 (.var p) q0 (.var d') (.var iv)) d'
    (fun i' => indCountPosBody R aTerm i1 (.var p) q0 (.var d') (.var i'))
    (fun i' _ => indCountPosBody_shape R (updateEnv NumTerm.var iv (.var i')) NumTerm.var
      aTerm aTerm i1 i1 (.var p) (.var p) q0 q0 (.var d') (.var d') (.var iv) (.var i')
      (fun ρ L _ => by rw [evalSub_upd1_fresh iv (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
      (fun ρ L _ => by rw [evalSub_upd1_fresh iv (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
      (fun _ _ _ => by
        dsimp only [evalSub, NumTerm.evalLen]
        rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [NumTerm.maxVar]; omega)]; rfl)
      (fun ρ L _ => by rw [evalSub_upd1_fresh iv (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
      (fun _ _ _ => by
        dsimp only [evalSub, NumTerm.evalLen]
        rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd' ⊢; omega)]; rfl)
      (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl))
    fun i' hi' => v0SwapL _ _ ?_
  refine v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _
    (v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_))))))))
  refine v0Cut1 (.eq (.var i') iTerm)
    (v0A1 (.eq (.add (.var i') .one) i1) (.eq (.var i') iTerm) rfl rfl fun _ _ h => by
      dsimp only [satArithAtomP, i1, NumTerm.evalLen] at *; omega) ?_
  refine v0Cut1 (.eq (.var d') dTerm)
    (v0A3 (.le (.mul (.var d') a1) q0) (.lt q0 (.add (.mul (.var d') a1) a1)) (.lt cTerm a1)
      (.eq (.var d') dTerm) rfl rfl rfl rfl fun _ _ h1 h2 h3 => quo_eq_of_band h3 h1 h2) ?_
  refine v0SubElim base (.var p) (max pVar i')
    (v0A2 (.le (.mul (.var d') a1) (.var p)) (.eq (.var d') dTerm) (.le base (.var p))
      rfl rfl rfl fun _ _ h1 h2 => by
        dsimp only [satArithAtomP, base, NumTerm.evalLen] at *; rw [← h2]; exact h1)
    fun m hm => ?_
  refine v0Cut1 (.lt (.var m) a1)
    (v0A3 (.eq (.var p) (.add base (.var m))) (.lt (.var p) (.add (.mul (.var d') a1) a1))
      (.eq (.var d') dTerm) (.lt (.var m) a1) rfl rfl rfl rfl fun _ _ h1 h2 h3 => by
        dsimp only [satArithAtomP, base, NumTerm.evalLen] at *; rw [h3, h1] at h2; omega) ?_
  refine v0Cut1 (.mem (indCountIdx aTerm dTerm iTerm (.var m)) N)
    (v0MemTransfer N (.add (.mul i1 W) (.var p)) (indCountIdx aTerm dTerm iTerm (.var m))
      (v0A1 (.eq (.var p) (.add base (.var m)))
        (.eq (.add (.mul i1 W) (.var p)) (indCountIdx aTerm dTerm iTerm (.var m))) rfl rfl
        fun _ _ h => by dsimp only [satArithAtomP, indCountIdx, i1, W, base, a1, NumTerm.evalLen] at *; rw [h])
      (v0W (.ax (.mem (.add (.mul i1 W) (.var p)) N)) (by v0m) (by v0m))) ?_
  let bitOld := bfsReachIdx aTerm (.var d') (.var i')
  let bitNew := bfsReachIdx aTerm dTerm iTerm
  refine v0Cut1 (.eq bitOld bitNew)
    (v0A2 (.eq (.var d') dTerm) (.eq (.var i') iTerm) (.eq bitOld bitNew) rfl rfl rfl
      fun _ _ h1 h2 => by dsimp only [satArithAtomP, bitOld, bitNew, bfsReachIdx, NumTerm.evalLen] at *; rw [h1, h2]) ?_
  refine v0Cut1 (countStepForm R bitNew (.var m) cTerm)
    (ldWL (Γ := [countStepForm R bitOld (.var p) q0, .eq bitOld bitNew, .eq (.var p) (.add base (.var m))])
      (.orL _ _
        (v0AndL _ _ (.orR₁ _ _ (.andR _ _
          (.negR _ (v0SwapL _ _ (.negL _ (v0MemTransfer R bitNew bitOld
            (v0A1 (.eq bitOld bitNew) (.eq bitNew bitOld) rfl rfl fun _ _ h => h.symm)
            (v0W (.ax (.mem bitNew R)) (by v0m) (by v0m))))))
          (v0A2 (.eq q0 (.var p)) (.eq (.var p) (.add base (.var m))) (.eq cTerm (.var m))
            rfl rfl rfl fun _ _ h1 h2 => by
              dsimp only [satArithAtomP, q0, base, NumTerm.evalLen] at *; omega))))
        (v0AndL _ _ (.orR₂ _ _ (.andR _ _
          (v0MemTransfer R bitOld bitNew (v0W (.ax (.eq bitOld bitNew)) (by v0m) (by v0m))
            (v0W (.ax (.mem bitOld R)) (by v0m) (by v0m)))
          (v0A2 (.eq q0 (.add (.var p) .one)) (.eq (.var p) (.add base (.var m)))
            (.eq cTerm (.add (.var m) .one)) rfl rfl rfl fun _ _ h1 h2 => by
              dsimp only [satArithAtomP, q0, base, NumTerm.evalLen] at *; omega)))))
      (by v0m)) ?_
  exact v0BExWit pVar a1 (.var m)
    (.and (.mem (indCountIdx aTerm dTerm iTerm (.var pVar)) N)
      (countStepForm R bitNew (.var pVar) cTerm))
    (.and (.mem (indCountIdx aTerm dTerm iTerm (.var m)) N)
      (countStepForm R bitNew (.var m) cTerm))
    (indCountBackBody_shape R N aTerm dTerm iTerm cTerm pVar m hp)
    (v0W (.ax (.lt (.var m) a1)) (by v0m) (by v0m))
    (.andR _ _
      (v0W (.ax (.mem (indCountIdx aTerm dTerm iTerm (.var m)) N)) (by v0m) (by v0m))
      (v0W (.ax (countStepForm R bitNew (.var m) cTerm)) (by v0m) (by v0m)))

/-- Pointwise uniqueness formula `∀ c₁, c₂ < a + 1, N(d, i, c₁) → N(d, i, c₂) → c₁ = c₂`. -/
def indCountUniqAtForm (N : Nat) (aTerm dTerm iTerm : NumTerm) : SigmaB0Form :=
  let c1 := max aTerm.maxVar (max dTerm.maxVar iTerm.maxVar) + 1
  let c2 := c1 + 1
  let a1 := NumTerm.add aTerm .one
  .bAll c1 a1 (.bAll c2 a1
    (.imp (.mem (indCountIdx aTerm dTerm iTerm (.var c1)) N)
      (.imp (.mem (indCountIdx aTerm dTerm iTerm (.var c2)) N) (.eq (.var c1) (.var c2)))))

private theorem indCountUniqAtForm_maxVar (N : Nat) (aTerm dTerm iTerm : NumTerm) :
    (indCountUniqAtForm N aTerm dTerm iTerm).maxVar ≤
      max aTerm.maxVar (max dTerm.maxVar iTerm.maxVar) + 2 := by
  let c1 := max aTerm.maxVar (max dTerm.maxVar iTerm.maxVar) + 1
  let c2 := c1 + 1
  let a1 := NumTerm.add aTerm .one
  change (SigmaB0Form.bAll c1 a1 (.bAll c2 a1
    (.imp (.mem (indCountIdx aTerm dTerm iTerm (.var c1)) N)
      (.imp (.mem (indCountIdx aTerm dTerm iTerm (.var c2)) N)
        (.eq (.var c1) (.var c2)))))).maxVar ≤ c1 + 1
  have h1 := indCountIdx_maxVar aTerm dTerm iTerm (.var c1)
  have h2 := indCountIdx_maxVar aTerm dTerm iTerm (.var c2)
  have ha1 : a1.maxVar = aTerm.maxVar := by dsimp only [a1, NumTerm.maxVar]; omega
  dsimp only [SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar] at h1 h2 ⊢
  rw [ha1]; dsimp only [c2, c1] at h1 h2 ⊢; omega

private theorem indCountUniqAtForm_shape {D : List SigmaB0Form} (N : Nat) (s₁ s₂ : Nat → NumTerm)
    (a₁ a₂ d₁ d₂ i₁ i₂ : NumTerm)
    (ha : ∀ ρ L, satArithList D ρ L → evalSub s₁ ρ L a₁ = evalSub s₂ ρ L a₂)
    (hd : ∀ ρ L, satArithList D ρ L → evalSub s₁ ρ L d₁ = evalSub s₂ ρ L d₂)
    (hi : ∀ ρ L, satArithList D ρ L → evalSub s₁ ρ L i₁ = evalSub s₂ ρ L i₂) :
    SameArithShapeEnv D s₁ s₂
      (indCountUniqAtForm N a₁ d₁ i₁) (indCountUniqAtForm N a₂ d₂ i₂) := by
  dsimp only [indCountUniqAtForm]
  let c1a := max a₁.maxVar (max d₁.maxVar i₁.maxVar) + 1
  let c1b := max a₂.maxVar (max d₂.maxVar i₂.maxVar) + 1
  refine ⟨fun ρ L hD => by simp only [evalSub_add_eq, evalSub_one_eq, ha ρ L hD], fun u1 => ?_⟩
  refine ⟨fun ρ L hD => by
    simp only [evalSub_add_eq, evalSub_one_eq]
    rw [evalSub_upd1_congr s₁ c1a u1 a₁ (by dsimp +zetaDelta only []; omega),
        evalSub_upd1_congr s₂ c1b u1 a₂ (by dsimp +zetaDelta only []; omega), ha ρ L hD], fun u2 => ?_⟩
  set e1 := updateEnv (updateEnv s₁ c1a u1) (c1a + 1) u2
  set e2 := updateEnv (updateEnv s₂ c1b u1) (c1b + 1) u2
  have hae : ∀ ρ L, satArithList D ρ L → evalSub e1 ρ L a₁ = evalSub e2 ρ L a₂ := fun ρ L hD => by
    rw [evalSub_upd1_congr _ (c1a + 1) u2 a₁ (by dsimp +zetaDelta only []; omega),
        evalSub_upd1_congr s₁ c1a u1 a₁ (by dsimp +zetaDelta only []; omega),
        evalSub_upd1_congr _ (c1b + 1) u2 a₂ (by dsimp +zetaDelta only []; omega),
        evalSub_upd1_congr s₂ c1b u1 a₂ (by dsimp +zetaDelta only []; omega)]; exact ha ρ L hD
  have hde : ∀ ρ L, satArithList D ρ L → evalSub e1 ρ L d₁ = evalSub e2 ρ L d₂ := fun ρ L hD => by
    rw [evalSub_upd1_congr _ (c1a + 1) u2 d₁ (by dsimp +zetaDelta only []; omega),
        evalSub_upd1_congr s₁ c1a u1 d₁ (by dsimp +zetaDelta only []; omega),
        evalSub_upd1_congr _ (c1b + 1) u2 d₂ (by dsimp +zetaDelta only []; omega),
        evalSub_upd1_congr s₂ c1b u1 d₂ (by dsimp +zetaDelta only []; omega)]; exact hd ρ L hD
  have hie : ∀ ρ L, satArithList D ρ L → evalSub e1 ρ L i₁ = evalSub e2 ρ L i₂ := fun ρ L hD => by
    rw [evalSub_upd1_congr _ (c1a + 1) u2 i₁ (by dsimp +zetaDelta only []; omega),
        evalSub_upd1_congr s₁ c1a u1 i₁ (by dsimp +zetaDelta only []; omega),
        evalSub_upd1_congr _ (c1b + 1) u2 i₂ (by dsimp +zetaDelta only []; omega),
        evalSub_upd1_congr s₂ c1b u1 i₂ (by dsimp +zetaDelta only []; omega)]; exact hi ρ L hD
  have hu1 : ∀ ρ L, evalSub e1 ρ L (.var c1a) = evalSub e2 ρ L (.var c1b) := fun ρ L => by
    dsimp only [e1, e2, evalSub, NumTerm.evalLen]
    simp only [updateEnv_same, updateEnv_ne _ _ (show c1a ≠ c1a + 1 by omega),
      updateEnv_ne _ _ (show c1b ≠ c1b + 1 by omega)]
  have hu2 : ∀ ρ L, evalSub e1 ρ L (.var (c1a + 1)) = evalSub e2 ρ L (.var (c1b + 1)) := fun ρ L => by
    dsimp only [e1, e2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
  exact sameShape_imp
    ⟨rfl, fun ρ L hD => indCountIdx_evalSub
      (hae ρ L hD) (hde ρ L hD) (hie ρ L hD) (hu1 ρ L)⟩
    (sameShape_imp
      ⟨rfl, fun ρ L hD => indCountIdx_evalSub
        (hae ρ L hD) (hde ρ L hD) (hie ρ L hD) (hu2 ρ L)⟩
      (fun ρ L _ => by rw [hu1 ρ L, hu2 ρ L]))

private def v0_indCount_use_uniq (N : Nat) (aTerm dTerm iTerm c1Term c2Term : NumTerm) :
    V0ExtProof [indCountUniqAtForm N aTerm dTerm iTerm,
      .lt c1Term (.add aTerm .one), .lt c2Term (.add aTerm .one),
      .mem (indCountIdx aTerm dTerm iTerm c1Term) N, .mem (indCountIdx aTerm dTerm iTerm c2Term) N]
      [.eq c1Term c2Term] := by
  let a1 := NumTerm.add aTerm .one
  let m1 := max aTerm.maxVar (max dTerm.maxVar iTerm.maxVar) + 1; let m2 := m1 + 1
  let mf := max m2 (max c1Term.maxVar c2Term.maxVar) + 1
  let midBody := SigmaB0Form.imp (.mem (indCountIdx aTerm dTerm iTerm c1Term) N)
    (.imp (.mem (indCountIdx aTerm dTerm iTerm (.var mf)) N) (.eq c1Term (.var mf)))
  let goal := SigmaB0Form.imp (.mem (indCountIdx aTerm dTerm iTerm c1Term) N)
    (.imp (.mem (indCountIdx aTerm dTerm iTerm c2Term) N) (.eq c1Term c2Term))
  refine v0BAllUse m1 a1 c1Term
    (.bAll m2 a1 (.imp (.mem (indCountIdx aTerm dTerm iTerm (.var m1)) N)
      (.imp (.mem (indCountIdx aTerm dTerm iTerm (.var m2)) N) (.eq (.var m1) (.var m2)))))
    (.bAll mf a1 midBody) ?_ (v0W (.ax (.lt c1Term a1)) (by v0m) (by v0m)) ?_
  · refine ⟨fun ρ L _ => by
      simp only [a1, evalSub_add_eq, evalSub_one_eq,
        evalSub_upd1_fresh m1 (t := aTerm) (by dsimp +zetaDelta only []; omega) c1Term ρ L, evalSub_id_eq],
      fun u2 => ?_⟩
    set s1 := updateEnv (updateEnv NumTerm.var m1 c1Term) m2 u2; set s2 := updateEnv NumTerm.var mf u2
    have ha : ∀ ρ L, evalSub s1 ρ L aTerm = evalSub s2 ρ L aTerm := fun ρ L => by
      rw [evalSub_upd2_fresh_id m1 m2 (by dsimp +zetaDelta only []; omega)
            (by dsimp +zetaDelta only []; omega),
          evalSub_upd1_fresh mf (by dsimp +zetaDelta only []; omega)]
    have hd : ∀ ρ L, evalSub s1 ρ L dTerm = evalSub s2 ρ L dTerm := fun ρ L => by
      rw [evalSub_upd2_fresh_id m1 m2 (by dsimp +zetaDelta only []; omega)
            (by dsimp +zetaDelta only []; omega),
          evalSub_upd1_fresh mf (by dsimp +zetaDelta only []; omega)]
    have hi : ∀ ρ L, evalSub s1 ρ L iTerm = evalSub s2 ρ L iTerm := fun ρ L => by
      rw [evalSub_upd2_fresh_id m1 m2 (by dsimp +zetaDelta only []; omega)
            (by dsimp +zetaDelta only []; omega),
          evalSub_upd1_fresh mf (by dsimp +zetaDelta only []; omega)]
    have hc1 : ∀ ρ L, evalSub s1 ρ L (.var m1) = evalSub s2 ρ L c1Term := fun ρ L => by
      rw [evalSub_upd1_fresh mf (t := c1Term) (by dsimp +zetaDelta only []; omega)]
      dsimp only [s1, evalSub, NumTerm.evalLen]
      rw [updateEnv_ne _ _ (show m1 ≠ m2 by dsimp +zetaDelta only []; omega), updateEnv_same]
    have hu : ∀ ρ L, evalSub s1 ρ L (.var m2) = evalSub s2 ρ L (.var mf) := fun ρ L => by
      dsimp only [s1, s2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
    exact sameShape_imp ⟨rfl, fun ρ L _ => indCountIdx_evalSub
        (ha ρ L) (hd ρ L) (hi ρ L) (hc1 ρ L)⟩
      (sameShape_imp ⟨rfl, fun ρ L _ => indCountIdx_evalSub
          (ha ρ L) (hd ρ L) (hi ρ L) (hu ρ L)⟩
        (fun ρ L _ => by rw [hc1 ρ L, hu ρ L]))
  · refine v0BAllUse mf a1 c2Term midBody goal ?_ (v0W (.ax (.lt c2Term a1)) (by v0m) (by v0m)) ?_
    · set s1 := updateEnv NumTerm.var mf c2Term
      have ha : ∀ ρ L, evalSub s1 ρ L aTerm = evalSub NumTerm.var ρ L aTerm := fun ρ L => by
        rw [evalSub_upd1_fresh mf (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
      have hd : ∀ ρ L, evalSub s1 ρ L dTerm = evalSub NumTerm.var ρ L dTerm := fun ρ L => by
        rw [evalSub_upd1_fresh mf (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
      have hi : ∀ ρ L, evalSub s1 ρ L iTerm = evalSub NumTerm.var ρ L iTerm := fun ρ L => by
        rw [evalSub_upd1_fresh mf (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
      have hc1 : ∀ ρ L, evalSub s1 ρ L c1Term = evalSub NumTerm.var ρ L c1Term := fun ρ L => by
        rw [evalSub_upd1_fresh mf (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
      have hc2 : ∀ ρ L, evalSub s1 ρ L (.var mf) = evalSub NumTerm.var ρ L c2Term := fun ρ L => by
        rw [evalSub_id_eq]; dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]
      exact sameShape_imp ⟨rfl, fun ρ L _ => indCountIdx_evalSub
          (ha ρ L) (hd ρ L) (hi ρ L) (hc1 ρ L)⟩
        (sameShape_imp ⟨rfl, fun ρ L _ => indCountIdx_evalSub
            (ha ρ L) (hd ρ L) (hi ρ L) (hc2 ρ L)⟩
          (fun ρ L _ => by rw [hc1 ρ L, hc2 ρ L]))
    · exact v0ImpElim (.mem (indCountIdx aTerm dTerm iTerm c2Term) N) (.eq c1Term c2Term)
        (v0ImpElim (.mem (indCountIdx aTerm dTerm iTerm c1Term) N) _
          (v0W (.ax goal) (by v0m) (by v0m))
          (v0W (.ax (.mem (indCountIdx aTerm dTerm iTerm c1Term) N)) (by v0m) (by v0m)))
        (v0W (.ax (.mem (indCountIdx aTerm dTerm iTerm c2Term) N)) (by v0m) (by v0m))

private def indCountUniqPred (N : Nat) (aTerm dTerm : NumTerm) : TermPredForm where
  boundVar := max aTerm.maxVar dTerm.maxVar + 2
  pred iTerm := .imp (.le iTerm aTerm) (indCountUniqAtForm N aTerm dTerm iTerm)
  pred_maxVar iTerm := by
    have h := indCountUniqAtForm_maxVar N aTerm dTerm iTerm
    dsimp only [SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar]; omega
  pred_shape D s₁ s₂ t₁ t₂ hf ht := by
    have ha : ∀ ρ L, satArithList D ρ L → evalSub s₁ ρ L aTerm = evalSub s₂ ρ L aTerm :=
      fun ρ L hD => evalSub_maxVar_ld s₁ s₂ ρ L aTerm fun y hy => hf y (by omega) ρ L hD
    have hd : ∀ ρ L, satArithList D ρ L → evalSub s₁ ρ L dTerm = evalSub s₂ ρ L dTerm :=
      fun ρ L hD => evalSub_maxVar_ld s₁ s₂ ρ L dTerm fun y hy => hf y (by omega) ρ L hD
    exact sameShape_imp (fun ρ L hD => by rw [ht ρ L hD, ha ρ L hD])
      (indCountUniqAtForm_shape N s₁ s₂ aTerm aTerm dTerm dTerm t₁ t₂ ha hd ht)

private def v0_indCount_uniq_intro (N : Nat) (aTerm dTerm iTerm : NumTerm) (Γ : List SigmaB0Form)
    (bound : Nat)
    (hbody : ∀ ca cb : Nat, max bound (max aTerm.maxVar (max dTerm.maxVar iTerm.maxVar)) < ca →
      ca < cb →
      V0ExtProof (.mem (indCountIdx aTerm dTerm iTerm (.var cb)) N ::
        .mem (indCountIdx aTerm dTerm iTerm (.var ca)) N ::
        .lt (.var cb) (.add aTerm .one) :: .lt (.var ca) (.add aTerm .one) :: Γ)
        [.eq (.var ca) (.var cb)]) :
    V0ExtProof Γ [indCountUniqAtForm N aTerm dTerm iTerm] := by
  let c1 := max aTerm.maxVar (max dTerm.maxVar iTerm.maxVar) + 1
  let c2 := c1 + 1
  let a1 := NumTerm.add aTerm .one
  refine ldBAllIntroBnd c1 a1
    (.bAll c2 a1 (.imp (.mem (indCountIdx aTerm dTerm iTerm (.var c1)) N)
      (.imp (.mem (indCountIdx aTerm dTerm iTerm (.var c2)) N) (.eq (.var c1) (.var c2)))))
    (max bound c2)
    (fun ca => .bAll c2 a1 (.imp (.mem (indCountIdx aTerm dTerm iTerm (.var ca)) N)
      (.imp (.mem (indCountIdx aTerm dTerm iTerm (.var c2)) N) (.eq (.var ca) (.var c2)))))
    (fun ca hca => ⟨fun ρ L _ => by
        simp only [a1, evalSub_add_eq, evalSub_one_eq,
          evalSub_upd1_fresh c1 (t := aTerm) (by dsimp +zetaDelta only []; omega) (.var ca) ρ L, evalSub_id_eq],
      fun u2 => by
        set s1 := updateEnv (updateEnv NumTerm.var c1 (.var ca)) c2 u2
        set s2 := updateEnv NumTerm.var c2 u2
        have ha : ∀ ρ L, evalSub s1 ρ L aTerm = evalSub s2 ρ L aTerm := fun ρ L => by
          rw [evalSub_upd2_fresh_id c1 c2 (by dsimp +zetaDelta only []; omega)
                (by dsimp +zetaDelta only []; omega),
              evalSub_upd1_fresh c2 (by dsimp +zetaDelta only []; omega)]
        have hd : ∀ ρ L, evalSub s1 ρ L dTerm = evalSub s2 ρ L dTerm := fun ρ L => by
          rw [evalSub_upd2_fresh_id c1 c2 (by dsimp +zetaDelta only []; omega)
                (by dsimp +zetaDelta only []; omega),
              evalSub_upd1_fresh c2 (by dsimp +zetaDelta only []; omega)]
        have hi : ∀ ρ L, evalSub s1 ρ L iTerm = evalSub s2 ρ L iTerm := fun ρ L => by
          rw [evalSub_upd2_fresh_id c1 c2 (by dsimp +zetaDelta only []; omega)
                (by dsimp +zetaDelta only []; omega),
              evalSub_upd1_fresh c2 (by dsimp +zetaDelta only []; omega)]
        have hca' : ∀ ρ L, evalSub s1 ρ L (.var c1) = evalSub s2 ρ L (.var ca) := fun ρ L => by
          dsimp only [s1, s2, evalSub, NumTerm.evalLen]
          rw [updateEnv_ne _ _ (show c1 ≠ c2 by dsimp +zetaDelta only []; omega), updateEnv_same,
              updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hca ⊢; omega)]
        have hu2 : ∀ ρ L, evalSub s1 ρ L (.var c2) = evalSub s2 ρ L (.var c2) := fun ρ L => by
          dsimp only [s1, s2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
        exact sameShape_imp ⟨rfl, fun ρ L _ => indCountIdx_evalSub
            (ha ρ L) (hd ρ L) (hi ρ L) (hca' ρ L)⟩
          (sameShape_imp ⟨rfl, fun ρ L _ => indCountIdx_evalSub
              (ha ρ L) (hd ρ L) (hi ρ L) (hu2 ρ L)⟩
            (fun ρ L _ => by rw [hca' ρ L, hu2 ρ L]))⟩)
    fun ca hca => ldBAllIntroBnd c2 a1
      (.imp (.mem (indCountIdx aTerm dTerm iTerm (.var ca)) N)
        (.imp (.mem (indCountIdx aTerm dTerm iTerm (.var c2)) N) (.eq (.var ca) (.var c2))))
      ca
      (fun cb => .imp (.mem (indCountIdx aTerm dTerm iTerm (.var ca)) N)
        (.imp (.mem (indCountIdx aTerm dTerm iTerm (.var cb)) N) (.eq (.var ca) (.var cb))))
      (fun cb hcb => by
        set s1 := updateEnv NumTerm.var c2 (.var cb)
        have ha : ∀ ρ L, evalSub s1 ρ L aTerm = evalSub NumTerm.var ρ L aTerm := fun ρ L => by
          rw [evalSub_upd1_fresh c2 (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
        have hd : ∀ ρ L, evalSub s1 ρ L dTerm = evalSub NumTerm.var ρ L dTerm := fun ρ L => by
          rw [evalSub_upd1_fresh c2 (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
        have hi : ∀ ρ L, evalSub s1 ρ L iTerm = evalSub NumTerm.var ρ L iTerm := fun ρ L => by
          rw [evalSub_upd1_fresh c2 (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
        have hca' : ∀ ρ L, evalSub s1 ρ L (.var ca) = evalSub NumTerm.var ρ L (.var ca) := fun ρ L => by
          dsimp only [s1, evalSub, NumTerm.evalLen]
          rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hca ⊢; omega)]; rfl
        have hcb' : ∀ ρ L, evalSub s1 ρ L (.var c2) = evalSub NumTerm.var ρ L (.var cb) := fun ρ L => by
          dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl
        exact sameShape_imp ⟨rfl, fun ρ L _ => indCountIdx_evalSub
            (ha ρ L) (hd ρ L) (hi ρ L) (hca' ρ L)⟩
          (sameShape_imp ⟨rfl, fun ρ L _ => indCountIdx_evalSub
              (ha ρ L) (hd ρ L) (hi ρ L) (hcb' ρ L)⟩
            (fun ρ L _ => by rw [hca' ρ L, hcb' ρ L])))
      fun cb hcb => v0ImpR _ _ (v0ImpR _ _ (hbody ca cb (by dsimp +zetaDelta only [] at hca; omega) hcb))

/-- `V⁰` proves pointwise uniqueness of `N(d, i, ·)` for all `d < a + 1` and `i ≤ a`. -/
def v0_indCount_uniq_at (R N : Nat) (aTerm dTerm iTerm : NumTerm) :
    V0ExtProof [indCountForm R N aTerm, .lt dTerm (.add aTerm .one), .le iTerm aTerm]
      [indCountUniqAtForm N aTerm dTerm iTerm] := by
  let a1 := NumTerm.add aTerm .one
  have hind : V0ExtProof [indCountForm R N aTerm, .lt dTerm a1]
      [(indCountUniqPred N aTerm dTerm).pred iTerm] := by
    refine v0IndPred (indCountUniqPred N aTerm dTerm) _ [] iTerm ?_ ?_
    · refine v0ImpR _ _ (v0_indCount_uniq_intro N aTerm dTerm .zero _ 0 fun ca cb _ _ => ?_)
      refine v0Cut1 (.eq (.var ca) .zero)
        (ldIffMP _ _ (v0W (v0_indCount_base R N aTerm dTerm (.var ca)) (by v0m) (by v0m))
          (v0W (.ax (.mem (indCountIdx aTerm dTerm .zero (.var ca)) N)) (by v0m) (by v0m))) ?_
      refine v0Cut1 (.eq (.var cb) .zero)
        (ldIffMP _ _ (v0W (v0_indCount_base R N aTerm dTerm (.var cb)) (by v0m) (by v0m))
          (v0W (.ax (.mem (indCountIdx aTerm dTerm .zero (.var cb)) N)) (by v0m) (by v0m))) ?_
      exact v0A2 (.eq (.var ca) .zero) (.eq (.var cb) .zero) (.eq (.var ca) (.var cb))
        rfl rfl rfl fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega
    · intro z _
      let z1 := NumTerm.add (.var z) .one
      refine v0ImpR _ _ ?_
      refine v0Cut1 (.lt (.var z) aTerm)
        (v0A1 (.le z1 aTerm) (.lt (.var z) aTerm) rfl rfl fun _ _ h => by
          dsimp only [satArithAtomP, z1, NumTerm.evalLen] at *; omega) ?_
      refine v0Cut1 (.le (.var z) aTerm)
        (v0A1 (.lt (.var z) aTerm) (.le (.var z) aTerm) rfl rfl fun _ _ h => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega) ?_
      refine v0Cut1 (indCountUniqAtForm N aTerm dTerm (.var z))
        (v0ImpElim (.le (.var z) aTerm) _
          (v0W (.ax ((indCountUniqPred N aTerm dTerm).pred (.var z)))
            (by dsimp only [indCountUniqPred]; v0m) (by dsimp only [indCountUniqPred]; v0m))
          (v0W (.ax (.le (.var z) aTerm)) (by v0m) (by v0m))) ?_
      refine v0_indCount_uniq_intro N aTerm dTerm z1 _ z fun ca cb hca hcb => ?_
      let bit := bfsReachIdx aTerm dTerm (.var z)
      let pV1 := cb + 1
      let ex1 := SigmaB0Form.bEx pV1 a1
        (.and (.mem (indCountIdx aTerm dTerm (.var z) (.var pV1)) N)
          (countStepForm R bit (.var pV1) (.var ca)))
      refine v0Cut1 ex1
        (v0W (v0_indCount_step_back R N aTerm dTerm (.var z) (.var ca) pV1
          (by dsimp +zetaDelta only [NumTerm.maxVar] at hca hcb ⊢; omega)) (by v0m) (by v0m)) ?_
      refine ldBExElimBnd pV1 a1 _ pV1
        (fun p1 => .and (.mem (indCountIdx aTerm dTerm (.var z) (.var p1)) N)
          (countStepForm R bit (.var p1) (.var ca)))
        (fun p1 _ => ⟨⟨rfl, fun ρ L _ => indCountIdx_evalSub
            (by rw [evalSub_upd1_fresh pV1 (by dsimp +zetaDelta only [] at hca hcb ⊢; omega), evalSub_id_eq])
            (by rw [evalSub_upd1_fresh pV1 (by dsimp +zetaDelta only [] at hca hcb ⊢; omega), evalSub_id_eq])
            (by rw [evalSub_upd1_fresh pV1 (by dsimp +zetaDelta only [NumTerm.maxVar] at hca hcb ⊢; omega),
                    evalSub_id_eq])
            (by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)⟩,
          ⟨⟨⟨rfl, fun ρ L _ => bfsReachIdx_evalSub
              (by rw [evalSub_upd1_fresh pV1 (by dsimp +zetaDelta only [] at hca hcb ⊢; omega), evalSub_id_eq])
              (by rw [evalSub_upd1_fresh pV1 (by dsimp +zetaDelta only [] at hca hcb ⊢; omega), evalSub_id_eq])
              (by rw [evalSub_upd1_fresh pV1 (by dsimp +zetaDelta only [NumTerm.maxVar] at hca hcb ⊢; omega),
                      evalSub_id_eq])⟩,
            fun _ _ _ => by
              dsimp only [evalSub, NumTerm.evalLen]
              rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hcb ⊢; omega), updateEnv_same]; rfl⟩,
           ⟨⟨rfl, fun ρ L _ => bfsReachIdx_evalSub
              (by rw [evalSub_upd1_fresh pV1 (by dsimp +zetaDelta only [] at hca hcb ⊢; omega), evalSub_id_eq])
              (by rw [evalSub_upd1_fresh pV1 (by dsimp +zetaDelta only [] at hca hcb ⊢; omega), evalSub_id_eq])
              (by rw [evalSub_upd1_fresh pV1 (by dsimp +zetaDelta only [NumTerm.maxVar] at hca hcb ⊢; omega),
                      evalSub_id_eq])⟩,
            fun _ _ _ => by
              simp only [evalSub_add_eq, evalSub_one_eq]; dsimp only [evalSub, NumTerm.evalLen]
              rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hcb ⊢; omega), updateEnv_same]; rfl⟩⟩⟩)
        fun p1 hp1 => v0SwapL _ _ (v0AndL _ _ ?_)
      let pV2 := p1 + 1
      let ex2 := SigmaB0Form.bEx pV2 a1
        (.and (.mem (indCountIdx aTerm dTerm (.var z) (.var pV2)) N)
          (countStepForm R bit (.var pV2) (.var cb)))
      refine v0Cut1 ex2
        (v0W (v0_indCount_step_back R N aTerm dTerm (.var z) (.var cb) pV2
          (by dsimp +zetaDelta only [NumTerm.maxVar] at hca hcb hp1 ⊢; omega)) (by v0m) (by v0m)) ?_
      refine ldBExElimBnd pV2 a1 _ pV2
        (fun p2 => .and (.mem (indCountIdx aTerm dTerm (.var z) (.var p2)) N)
          (countStepForm R bit (.var p2) (.var cb)))
        (fun p2 _ => ⟨⟨rfl, fun ρ L _ => indCountIdx_evalSub
            (by rw [evalSub_upd1_fresh pV2 (by dsimp +zetaDelta only [] at hca hcb hp1 ⊢; omega), evalSub_id_eq])
            (by rw [evalSub_upd1_fresh pV2 (by dsimp +zetaDelta only [] at hca hcb hp1 ⊢; omega), evalSub_id_eq])
            (by rw [evalSub_upd1_fresh pV2 (by dsimp +zetaDelta only [NumTerm.maxVar] at hca hcb hp1 ⊢; omega),
                    evalSub_id_eq])
            (by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)⟩,
          ⟨⟨⟨rfl, fun ρ L _ => bfsReachIdx_evalSub
              (by rw [evalSub_upd1_fresh pV2 (by dsimp +zetaDelta only [] at hca hcb hp1 ⊢; omega), evalSub_id_eq])
              (by rw [evalSub_upd1_fresh pV2 (by dsimp +zetaDelta only [] at hca hcb hp1 ⊢; omega), evalSub_id_eq])
              (by rw [evalSub_upd1_fresh pV2 (by dsimp +zetaDelta only [NumTerm.maxVar] at hca hcb hp1 ⊢; omega),
                      evalSub_id_eq])⟩,
            fun _ _ _ => by
              dsimp only [evalSub, NumTerm.evalLen]
              rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hp1 ⊢; omega), updateEnv_same]; rfl⟩,
           ⟨⟨rfl, fun ρ L _ => bfsReachIdx_evalSub
              (by rw [evalSub_upd1_fresh pV2 (by dsimp +zetaDelta only [] at hca hcb hp1 ⊢; omega), evalSub_id_eq])
              (by rw [evalSub_upd1_fresh pV2 (by dsimp +zetaDelta only [] at hca hcb hp1 ⊢; omega), evalSub_id_eq])
              (by rw [evalSub_upd1_fresh pV2 (by dsimp +zetaDelta only [NumTerm.maxVar] at hca hcb hp1 ⊢; omega),
                      evalSub_id_eq])⟩,
            fun _ _ _ => by
              simp only [evalSub_add_eq, evalSub_one_eq]; dsimp only [evalSub, NumTerm.evalLen]
              rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hp1 ⊢; omega), updateEnv_same]; rfl⟩⟩⟩)
        fun p2 hp2 => v0SwapL _ _ (v0AndL _ _ ?_)
      refine v0Cut1 (.eq (.var p1) (.var p2))
        (v0W (v0_indCount_use_uniq N aTerm dTerm (.var z) (.var p1) (.var p2)) (by v0m) (by v0m)) ?_
      refine ldWL (Γ := [countStepForm R bit (.var p1) (.var ca), countStepForm R bit (.var p2) (.var cb),
          .eq (.var p1) (.var p2)])
        (.orL _ _
          (v0AndL _ _ (ldWL (Γ := [countStepForm R bit (.var p2) (.var cb), .neg (.mem bit R),
              .eq (.var ca) (.var p1), .eq (.var p1) (.var p2)])
            (.orL _ _
              (v0AndL _ _ (v0A3 (.eq (.var ca) (.var p1)) (.eq (.var cb) (.var p2)) (.eq (.var p1) (.var p2))
                (.eq (.var ca) (.var cb)) rfl rfl rfl rfl
                fun _ _ h1 h2 h3 => by dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega))
              (v0AndL _ _ (v0W (buildV0ExtTT (v0EnvOf [.mem bit R]) 1 [.atom 0, .neg (.atom 0)] [] rfl)
                (by v0m) (by v0m)))) (by v0m)))
          (v0AndL _ _ (ldWL (Γ := [countStepForm R bit (.var p2) (.var cb), .mem bit R,
              .eq (.var ca) (.add (.var p1) .one), .eq (.var p1) (.var p2)])
            (.orL _ _
              (v0AndL _ _ (v0W (buildV0ExtTT (v0EnvOf [.mem bit R]) 1 [.atom 0, .neg (.atom 0)] [] rfl)
                (by v0m) (by v0m)))
              (v0AndL _ _ (v0A3 (.eq (.var ca) (.add (.var p1) .one)) (.eq (.var cb) (.add (.var p2) .one))
                (.eq (.var p1) (.var p2)) (.eq (.var ca) (.var cb)) rfl rfl rfl rfl
                fun _ _ h1 h2 h3 => by dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega))) (by v0m))))
        (by v0m)
  exact v0ImpElim (.le iTerm aTerm) _
    (v0W hind (by v0m) (by dsimp only [indCountUniqPred]; v0m))
    (v0W (.ax (.le iTerm aTerm)) (by v0m) (by v0m))

/-- `V⁰` determinism of `indCountForm`: `N(d, i, c₁) ∧ N(d, i, c₂) → c₁ = c₂` for `d < a + 1`,
`i ≤ a`, and `c₁, c₂ < a + 1`. -/
def v0_indCount_det (R N : Nat) (aTerm dTerm iTerm c1Term c2Term : NumTerm) :
    V0ExtProof [indCountForm R N aTerm, .lt dTerm (.add aTerm .one), .le iTerm aTerm,
      .lt c1Term (.add aTerm .one), .lt c2Term (.add aTerm .one),
      .mem (indCountIdx aTerm dTerm iTerm c1Term) N, .mem (indCountIdx aTerm dTerm iTerm c2Term) N]
      [.eq c1Term c2Term] :=
  v0Cut1 (indCountUniqAtForm N aTerm dTerm iTerm)
    (v0W (v0_indCount_uniq_at R N aTerm dTerm iTerm) (by v0m) (by v0m))
    (v0W (v0_indCount_use_uniq N aTerm dTerm iTerm c1Term c2Term) (by v0m) (by v0m))

/-! ## Section 3: `V⁰` Immerman–Szelepcsényi Pigeonhole & Fixed-Point Closure -/

private def depthZeroPred (N : Nat) (aTerm sTerm : NumTerm) : TermPredForm where
  boundVar := max aTerm.maxVar sTerm.maxVar
  pred iTerm := .imp (.le iTerm aTerm)
    (.or (.and (.le iTerm sTerm) (.mem (indCountIdx aTerm .zero iTerm .zero) N))
      (.and (.lt sTerm iTerm) (.mem (indCountIdx aTerm .zero iTerm .one) N)))
  pred_maxVar iTerm := by
    have h1 := indCountIdx_maxVar aTerm .zero iTerm .zero
    have h2 := indCountIdx_maxVar aTerm .zero iTerm .one
    dsimp only [SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar] at h1 h2 ⊢; omega
  pred_shape D s₁ s₂ t₁ t₂ hf ht := by
    have ha : ∀ ρ L, satArithList D ρ L → evalSub s₁ ρ L aTerm = evalSub s₂ ρ L aTerm :=
      fun ρ L hD => evalSub_maxVar_ld s₁ s₂ ρ L aTerm fun y hy => hf y (by omega) ρ L hD
    have hs : ∀ ρ L, satArithList D ρ L → evalSub s₁ ρ L sTerm = evalSub s₂ ρ L sTerm :=
      fun ρ L hD => evalSub_maxVar_ld s₁ s₂ ρ L sTerm fun y hy => hf y (by omega) ρ L hD
    exact sameShape_imp (fun ρ L hD => by rw [ht ρ L hD, ha ρ L hD])
      ⟨⟨fun ρ L hD => by rw [ht ρ L hD, hs ρ L hD],
        ⟨rfl, fun ρ L hD => indCountIdx_evalSub
          (ha ρ L hD) rfl (ht ρ L hD) rfl⟩⟩,
       ⟨fun ρ L hD => by rw [hs ρ L hD, ht ρ L hD],
        ⟨rfl, fun ρ L hD => indCountIdx_evalSub
          (ha ρ L hD) rfl (ht ρ L hD) rfl⟩⟩⟩

/-- `V⁰` proves that at depth `0`, the total number of reachable vertices is `1` (`N(0, a, 1)`)
whenever `sTerm < aTerm`. -/
def v0_indCount_depth_zero (E R N : Nat) (aTerm sTerm : NumTerm) :
    V0ExtProof [bfsReachForm E R aTerm sTerm, indCountForm R N aTerm, .lt sTerm aTerm]
      [.mem (indCountIdx aTerm .zero aTerm .one) N] := by
  let a1 := NumTerm.add aTerm .one
  have hind : V0ExtProof [bfsReachForm E R aTerm sTerm, indCountForm R N aTerm, .lt sTerm aTerm]
      [(depthZeroPred N aTerm sTerm).pred aTerm] := by
    refine v0IndPred (depthZeroPred N aTerm sTerm) _ [] aTerm ?_ ?_
    · refine v0ImpR _ _ ?_
      refine v0Cut1 (.lt .zero a1)
        (v0ATrue (.lt .zero a1) rfl (fun _ _ => by simp [satArithAtomP, a1]) List.mem_cons_self) ?_
      refine .orR₁ _ _ (.andR _ _
        (v0ATrue (.le .zero sTerm) rfl (fun _ _ => by simp [satArithAtomP]) List.mem_cons_self) ?_)
      exact ldIffMPR _ _ (v0W (v0_indCount_base R N aTerm .zero .zero) (by v0m) (by v0m))
        (v0ATrue (.eq .zero .zero) rfl (fun _ _ => rfl) List.mem_cons_self)
    · intro z _
      let zTerm := NumTerm.var z
      let z1 := NumTerm.add zTerm .one
      let bitZ := bfsReachIdx aTerm .zero zTerm
      refine v0ImpR _ _ ?_
      refine v0Cut1 (.lt zTerm aTerm)
        (v0A1 (.le z1 aTerm) (.lt zTerm aTerm) rfl rfl fun _ _ h => by
          dsimp only [satArithAtomP, z1, NumTerm.evalLen] at *; omega) ?_
      refine v0Cut1 (.le zTerm aTerm)
        (v0A1 (.lt zTerm aTerm) (.le zTerm aTerm) rfl rfl fun _ _ h => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega) ?_
      refine v0Cut1 (.lt .zero a1)
        (v0ATrue (.lt .zero a1) rfl (fun _ _ => by simp [satArithAtomP, a1]) List.mem_cons_self) ?_
      refine v0Cut1 (.lt .one a1)
        (v0A1 (.lt sTerm aTerm) (.lt .one a1) rfl rfl fun _ _ h => by
          dsimp only [satArithAtomP, a1, NumTerm.evalLen] at *; omega) ?_
      refine v0Cut1 ((SigmaB0Form.mem zTerm R).iff (.eq zTerm sTerm))
        (v0W (v0_bfsReach_base E R aTerm sTerm zTerm) (by v0m) (by v0m)) ?_
      have hNotBitOfNe : ∀ {Γ' : List SigmaB0Form},
          (SigmaB0Form.mem zTerm R).iff (.eq zTerm sTerm) ∈ Γ' →
          .neg (.eq zTerm sTerm) ∈ Γ' →
          V0ExtProof Γ' [.neg (.mem bitZ R)] := fun hiff hne => by
        refine v0Cut1 (.neg (.mem zTerm R))
          (v0W (buildV0ExtTT (v0EnvOf [.mem zTerm R, .eq zTerm sTerm]) 2
            [.iff (.atom 0) (.atom 1), .neg (.atom 1)] [.neg (.atom 0)] rfl)
            (fun ψ hψ => by
              rcases List.mem_cons.mp hψ with rfl | h1
              · exact hiff
              · rcases List.mem_singleton.mp h1 with rfl; exact hne)
            (by v0m)) ?_
        exact .negR _ (v0SwapL _ _ (.negL _
          (v0MemTransfer R bitZ zTerm
            (v0ATrue (.eq bitZ zTerm) rfl (fun _ _ => by simp [satArithAtomP, bitZ, bfsReachIdx]) List.mem_cons_self)
            (v0W (.ax (.mem bitZ R)) (by v0m) (by v0m)))))
      refine v0Cut1 (.or (.and (.le zTerm sTerm) (.mem (indCountIdx aTerm .zero zTerm .zero) N))
          (.and (.lt sTerm zTerm) (.mem (indCountIdx aTerm .zero zTerm .one) N)))
        (v0ImpElim (.le zTerm aTerm) _
          (v0W (.ax ((depthZeroPred N aTerm sTerm).pred zTerm))
            (by dsimp only [depthZeroPred]; v0m) (by dsimp only [depthZeroPred]; v0m))
          (v0W (.ax (.le zTerm aTerm)) (by v0m) (by v0m))) ?_
      refine .orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ ?_)
      · refine v0Cut1 (.or (.lt zTerm sTerm) (.eq zTerm sTerm))
          (v0W (v0A1Or (.le zTerm sTerm) (.lt zTerm sTerm) (.eq zTerm sTerm) rfl rfl rfl
            fun _ _ h => by dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega) (by v0m) (by v0m)) ?_
        refine .orL _ _ ?_ ?_
        · refine v0Cut1 (.neg (.eq zTerm sTerm))
            (.negR _ (v0ABot2 (.lt zTerm sTerm) (.eq zTerm sTerm) rfl rfl
              fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega)) ?_
          refine v0Cut1 (.neg (.mem bitZ R)) (hNotBitOfNe (by v0m) (by v0m)) ?_
          refine v0Cut1 (countStepForm R bitZ .zero .zero)
            (.orR₁ _ _ (.andR _ _
              (v0W (.ax (.neg (.mem bitZ R))) (by v0m) (by v0m))
              (v0ATrue (.eq .zero .zero) rfl (fun _ _ => rfl) List.mem_cons_self))) ?_
          refine .orR₁ _ _ (.andR _ _
            (v0A1 (.lt zTerm sTerm) (.le z1 sTerm) rfl rfl fun _ _ h => by
              dsimp only [satArithAtomP, z1, NumTerm.evalLen] at *; omega) ?_)
          exact v0W (v0_indCount_step_fwd R N aTerm .zero zTerm .zero .zero) (by v0m) (by v0m)
        · refine v0Cut1 (.mem zTerm R)
            (ldIffMPR _ _ (v0W (.ax ((SigmaB0Form.mem zTerm R).iff (.eq zTerm sTerm))) (by v0m) (by v0m))
              (v0W (.ax (.eq zTerm sTerm)) (by v0m) (by v0m))) ?_
          refine v0Cut1 (.mem bitZ R)
            (v0MemTransfer R zTerm bitZ
              (v0ATrue (.eq zTerm bitZ) rfl (fun _ _ => by simp [satArithAtomP, bitZ, bfsReachIdx]) List.mem_cons_self)
              (v0W (.ax (.mem zTerm R)) (by v0m) (by v0m))) ?_
          refine v0Cut1 (countStepForm R bitZ .zero .one)
            (.orR₂ _ _ (.andR _ _
              (v0W (.ax (.mem bitZ R)) (by v0m) (by v0m))
              (v0ATrue (.eq .one (.add .zero .one)) rfl (fun _ _ => rfl) List.mem_cons_self))) ?_
          refine .orR₂ _ _ (.andR _ _
            (v0A1 (.eq zTerm sTerm) (.lt sTerm z1) rfl rfl fun _ _ h => by
              dsimp only [satArithAtomP, z1, NumTerm.evalLen] at *; omega) ?_)
          exact v0W (v0_indCount_step_fwd R N aTerm .zero zTerm .zero .one) (by v0m) (by v0m)
      · refine v0Cut1 (.neg (.eq zTerm sTerm))
          (.negR _ (v0ABot2 (.lt sTerm zTerm) (.eq zTerm sTerm) rfl rfl
            fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega)) ?_
        refine v0Cut1 (.neg (.mem bitZ R)) (hNotBitOfNe (by v0m) (by v0m)) ?_
        refine v0Cut1 (countStepForm R bitZ .one .one)
          (.orR₁ _ _ (.andR _ _
            (v0W (.ax (.neg (.mem bitZ R))) (by v0m) (by v0m))
            (v0ATrue (.eq .one .one) rfl (fun _ _ => rfl) List.mem_cons_self))) ?_
        refine .orR₂ _ _ (.andR _ _
          (v0A1 (.lt sTerm zTerm) (.lt sTerm z1) rfl rfl fun _ _ h => by
            dsimp only [satArithAtomP, z1, NumTerm.evalLen] at *; omega) ?_)
        exact v0W (v0_indCount_step_fwd R N aTerm .zero zTerm .one .one) (by v0m) (by v0m)
  refine v0Cut1 (.or (.and (.le aTerm sTerm) (.mem (indCountIdx aTerm .zero aTerm .zero) N))
      (.and (.lt sTerm aTerm) (.mem (indCountIdx aTerm .zero aTerm .one) N)))
    (v0ImpElim (.le aTerm aTerm) _
      (v0W hind (by v0m) (by dsimp only [depthZeroPred]; v0m))
      (v0ATrue (.le aTerm aTerm) rfl (fun _ _ => Nat.le_refl _) List.mem_cons_self)) ?_
  exact .orL _ _
    (v0AndL _ _ (v0ABot2 (.le aTerm sTerm) (.lt sTerm aTerm) rfl rfl
      fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega))
    (v0AndL _ _ (v0W (.ax (.mem (indCountIdx aTerm .zero aTerm .one) N)) (by v0m) (by v0m)))

/-- Prefix inclusion `∀ v < iTerm, R(dTerm + 1, v) → R(dTerm, v)` up to vertex `iTerm`. -/
def bfsPrefixSubForm (R : Nat) (aTerm dTerm iTerm : NumTerm) : SigmaB0Form :=
  let vv := max aTerm.maxVar (max dTerm.maxVar iTerm.maxVar) + 1
  .bAll vv iTerm
    (.imp (.mem (bfsReachIdx aTerm (.add dTerm .one) (.var vv)) R)
      (.mem (bfsReachIdx aTerm dTerm (.var vv)) R))

private theorem bfsPrefixSubForm_maxVar (R : Nat) (aTerm dTerm iTerm : NumTerm) :
    (bfsPrefixSubForm R aTerm dTerm iTerm).maxVar ≤
      max aTerm.maxVar (max dTerm.maxVar iTerm.maxVar) + 1 := by
  let vv := max aTerm.maxVar (max dTerm.maxVar iTerm.maxVar) + 1
  change (SigmaB0Form.bAll vv iTerm
    (.imp (.mem (bfsReachIdx aTerm (.add dTerm .one) (.var vv)) R)
      (.mem (bfsReachIdx aTerm dTerm (.var vv)) R))).maxVar ≤ vv
  have h1 := bfsReachIdx_maxVar aTerm (.add dTerm .one) (.var vv)
  have h2 := bfsReachIdx_maxVar aTerm dTerm (.var vv)
  dsimp only [SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar] at h1 h2 ⊢
  dsimp only [vv] at h1 h2 ⊢; omega

private theorem bfsPrefixSubForm_shape {D : List SigmaB0Form} (R : Nat) (s₁ s₂ : Nat → NumTerm)
    (a₁ a₂ d₁ d₂ i₁ i₂ : NumTerm)
    (ha : ∀ ρ L, satArithList D ρ L → evalSub s₁ ρ L a₁ = evalSub s₂ ρ L a₂)
    (hd : ∀ ρ L, satArithList D ρ L → evalSub s₁ ρ L d₁ = evalSub s₂ ρ L d₂)
    (hi : ∀ ρ L, satArithList D ρ L → evalSub s₁ ρ L i₁ = evalSub s₂ ρ L i₂) :
    SameArithShapeEnv D s₁ s₂
      (bfsPrefixSubForm R a₁ d₁ i₁) (bfsPrefixSubForm R a₂ d₂ i₂) := by
  dsimp only [bfsPrefixSubForm]
  let v1 := max a₁.maxVar (max d₁.maxVar i₁.maxVar) + 1
  let v2 := max a₂.maxVar (max d₂.maxVar i₂.maxVar) + 1
  refine ⟨hi, fun sv => ?_⟩
  set e1 := updateEnv s₁ v1 sv; set e2 := updateEnv s₂ v2 sv
  have hae : ∀ ρ L, satArithList D ρ L → evalSub e1 ρ L a₁ = evalSub e2 ρ L a₂ := fun ρ L hD => by
    rw [evalSub_upd1_congr s₁ v1 sv a₁ (by dsimp +zetaDelta only []; omega),
        evalSub_upd1_congr s₂ v2 sv a₂ (by dsimp +zetaDelta only []; omega)]; exact ha ρ L hD
  have hde : ∀ ρ L, satArithList D ρ L → evalSub e1 ρ L d₁ = evalSub e2 ρ L d₂ := fun ρ L hD => by
    rw [evalSub_upd1_congr s₁ v1 sv d₁ (by dsimp +zetaDelta only []; omega),
        evalSub_upd1_congr s₂ v2 sv d₂ (by dsimp +zetaDelta only []; omega)]; exact hd ρ L hD
  have hve : ∀ ρ L, evalSub e1 ρ L (.var v1) = evalSub e2 ρ L (.var v2) := fun _ _ => by
    dsimp only [e1, e2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
  exact sameShape_imp
    ⟨rfl, fun ρ L hD => bfsReachIdx_evalSub
      (hae ρ L hD) (by simp only [evalSub_add_eq, evalSub_one_eq, hde ρ L hD]) (hve ρ L)⟩
    ⟨rfl, fun ρ L hD => bfsReachIdx_evalSub (hae ρ L hD) (hde ρ L hD) (hve ρ L)⟩

private def v0_bfsPrefixSub_use (R : Nat) (aTerm dTerm iTerm vTerm : NumTerm) :
    V0ExtProof [bfsPrefixSubForm R aTerm dTerm iTerm, .lt vTerm iTerm,
      .mem (bfsReachIdx aTerm (.add dTerm .one) vTerm) R]
      [.mem (bfsReachIdx aTerm dTerm vTerm) R] := by
  let vv := max aTerm.maxVar (max dTerm.maxVar iTerm.maxVar) + 1
  let goal := SigmaB0Form.imp (.mem (bfsReachIdx aTerm (.add dTerm .one) vTerm) R)
    (.mem (bfsReachIdx aTerm dTerm vTerm) R)
  exact v0BAllUse vv iTerm vTerm
    (.imp (.mem (bfsReachIdx aTerm (.add dTerm .one) (.var vv)) R)
      (.mem (bfsReachIdx aTerm dTerm (.var vv)) R))
    goal
    (by
      set s1 := updateEnv NumTerm.var vv vTerm
      have ha : ∀ ρ L, evalSub s1 ρ L aTerm = evalSub NumTerm.var ρ L aTerm := fun ρ L => by
        rw [evalSub_upd1_fresh vv (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
      have hd : ∀ ρ L, evalSub s1 ρ L dTerm = evalSub NumTerm.var ρ L dTerm := fun ρ L => by
        rw [evalSub_upd1_fresh vv (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
      have hv : ∀ ρ L, evalSub s1 ρ L (.var vv) = evalSub NumTerm.var ρ L vTerm := fun ρ L => by
        rw [evalSub_id_eq]; dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]
      exact sameShape_imp
        ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub
          (ha ρ L) (by simp only [evalSub_add_eq, evalSub_one_eq, hd ρ L]) (hv ρ L)⟩
        ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha ρ L) (hd ρ L) (hv ρ L)⟩)
    (v0W (.ax (.lt vTerm iTerm)) (by v0m) (by v0m))
    (v0ImpElim (.mem (bfsReachIdx aTerm (.add dTerm .one) vTerm) R) _
      (v0W (.ax goal) (by v0m) (by v0m))
      (v0W (.ax (.mem (bfsReachIdx aTerm (.add dTerm .one) vTerm) R)) (by v0m) (by v0m)))

private def v0_bfsPrefixSub_intro (R : Nat) (aTerm dTerm iTerm : NumTerm) (Γ : List SigmaB0Form)
    (bound : Nat)
    (hbody : ∀ v : Nat, max bound (max aTerm.maxVar (max dTerm.maxVar iTerm.maxVar)) < v →
      V0ExtProof (.mem (bfsReachIdx aTerm (.add dTerm .one) (.var v)) R :: .lt (.var v) iTerm :: Γ)
        [.mem (bfsReachIdx aTerm dTerm (.var v)) R]) :
    V0ExtProof Γ [bfsPrefixSubForm R aTerm dTerm iTerm] := by
  let vv := max aTerm.maxVar (max dTerm.maxVar iTerm.maxVar) + 1
  exact ldBAllIntroBnd vv iTerm
    (.imp (.mem (bfsReachIdx aTerm (.add dTerm .one) (.var vv)) R)
      (.mem (bfsReachIdx aTerm dTerm (.var vv)) R))
    (max bound vv)
    (fun v => .imp (.mem (bfsReachIdx aTerm (.add dTerm .one) (.var v)) R)
      (.mem (bfsReachIdx aTerm dTerm (.var v)) R))
    (fun v _ => by
      set s1 := updateEnv NumTerm.var vv (.var v)
      have ha : ∀ ρ L, evalSub s1 ρ L aTerm = evalSub NumTerm.var ρ L aTerm := fun ρ L => by
        rw [evalSub_upd1_fresh vv (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
      have hd : ∀ ρ L, evalSub s1 ρ L dTerm = evalSub NumTerm.var ρ L dTerm := fun ρ L => by
        rw [evalSub_upd1_fresh vv (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
      have hv : ∀ ρ L, evalSub s1 ρ L (.var vv) = evalSub NumTerm.var ρ L (.var v) := fun _ _ => by
        dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl
      exact sameShape_imp
        ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub
          (ha ρ L) (by simp only [evalSub_add_eq, evalSub_one_eq, hd ρ L]) (hv ρ L)⟩
        ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha ρ L) (hd ρ L) (hv ρ L)⟩)
    fun v hv => v0ImpR _ _ (hbody v (by dsimp +zetaDelta only [] at hv; omega))

private def v0_bfsPrefixSub_zero (R : Nat) (aTerm dTerm : NumTerm) :
    V0ExtProof [] [bfsPrefixSubForm R aTerm dTerm .zero] :=
  v0_bfsPrefixSub_intro R aTerm dTerm .zero [] 0 fun v _ =>
    v0ABot1 (.lt (.var v) .zero) rfl fun _ _ h => by cases h

private def v0_bfsPrefixSub_step_true (R : Nat) (aTerm dTerm iTerm : NumTerm) :
    V0ExtProof [bfsPrefixSubForm R aTerm dTerm iTerm, .mem (bfsReachIdx aTerm dTerm iTerm) R]
      [bfsPrefixSubForm R aTerm dTerm (.add iTerm .one)] :=
  v0_bfsPrefixSub_intro R aTerm dTerm (.add iTerm .one) _ 0 fun v _ => by
    refine v0Cut1 (.or (.lt (.var v) iTerm) (.eq (.var v) iTerm))
      (v0W (v0A1Or (.lt (.var v) (.add iTerm .one)) (.lt (.var v) iTerm) (.eq (.var v) iTerm)
        rfl rfl rfl fun _ _ h => by dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega) (by v0m) (by v0m)) ?_
    refine .orL _ _ ?_ ?_
    · exact v0W (v0_bfsPrefixSub_use R aTerm dTerm iTerm (.var v)) (by v0m) (by v0m)
    · exact v0MemTransfer R (bfsReachIdx aTerm dTerm iTerm) (bfsReachIdx aTerm dTerm (.var v))
        (v0A1 (.eq (.var v) iTerm) (.eq (bfsReachIdx aTerm dTerm iTerm) (bfsReachIdx aTerm dTerm (.var v)))
          rfl rfl fun _ _ h => by dsimp only [satArithAtomP, bfsReachIdx, NumTerm.evalLen] at *; rw [h])
        (v0W (.ax (.mem (bfsReachIdx aTerm dTerm iTerm) R)) (by v0m) (by v0m))

private def v0_bfsPrefixSub_step_false (R : Nat) (aTerm dTerm iTerm : NumTerm) :
    V0ExtProof [bfsPrefixSubForm R aTerm dTerm iTerm,
      .neg (.mem (bfsReachIdx aTerm (.add dTerm .one) iTerm) R)]
      [bfsPrefixSubForm R aTerm dTerm (.add iTerm .one)] :=
  v0_bfsPrefixSub_intro R aTerm dTerm (.add iTerm .one) _ 0 fun v _ => by
    refine v0Cut1 (.or (.lt (.var v) iTerm) (.eq (.var v) iTerm))
      (v0W (v0A1Or (.lt (.var v) (.add iTerm .one)) (.lt (.var v) iTerm) (.eq (.var v) iTerm)
        rfl rfl rfl fun _ _ h => by dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega) (by v0m) (by v0m)) ?_
    refine .orL _ _ ?_ ?_
    · exact v0W (v0_bfsPrefixSub_use R aTerm dTerm iTerm (.var v)) (by v0m) (by v0m)
    · refine v0Cut1 (.mem (bfsReachIdx aTerm (.add dTerm .one) iTerm) R)
        (v0MemTransfer R (bfsReachIdx aTerm (.add dTerm .one) (.var v))
          (bfsReachIdx aTerm (.add dTerm .one) iTerm)
          (v0A1 (.eq (.var v) iTerm)
            (.eq (bfsReachIdx aTerm (.add dTerm .one) (.var v)) (bfsReachIdx aTerm (.add dTerm .one) iTerm))
            rfl rfl fun _ _ h => by dsimp only [satArithAtomP, bfsReachIdx, NumTerm.evalLen] at *; rw [h])
          (v0W (.ax (.mem (bfsReachIdx aTerm (.add dTerm .one) (.var v)) R)) (by v0m) (by v0m))) ?_
      exact v0W (buildV0ExtTT (v0EnvOf [.mem (bfsReachIdx aTerm (.add dTerm .one) iTerm) R]) 1
        [.atom 0, .neg (.atom 0)] [] rfl) (by v0m) (by v0m)

/-- Monotonicity-and-stabilization invariant at `(dTerm, iTerm)` for inductive counting:
there exist `c₁, c₂ < iTerm + 1` with `N(d, i, c₁)`, `N(d + 1, i, c₂)`, `c₁ ≤ c₂`, and
`(c₁ = c₂ → bfsPrefixSubForm R aTerm dTerm iTerm)`. -/
def indCountMonoAtForm (R N : Nat) (aTerm dTerm iTerm : NumTerm) : SigmaB0Form :=
  let c1 := max aTerm.maxVar (max dTerm.maxVar iTerm.maxVar) + 2
  let c2 := c1 + 1
  let i1 := NumTerm.add iTerm .one
  .bEx c1 i1 (.bEx c2 i1
    (.and (.mem (indCountIdx aTerm dTerm iTerm (.var c1)) N)
      (.and (.mem (indCountIdx aTerm (.add dTerm .one) iTerm (.var c2)) N)
        (.and (.le (.var c1) (.var c2))
          (.imp (.eq (.var c1) (.var c2)) (bfsPrefixSubForm R aTerm dTerm iTerm))))))

private theorem indCountMonoAtForm_maxVar (R N : Nat) (aTerm dTerm iTerm : NumTerm) :
    (indCountMonoAtForm R N aTerm dTerm iTerm).maxVar ≤
      max aTerm.maxVar (max dTerm.maxVar iTerm.maxVar) + 3 := by
  let c1 := max aTerm.maxVar (max dTerm.maxVar iTerm.maxVar) + 2
  let c2 := c1 + 1; let i1 := NumTerm.add iTerm .one
  change (SigmaB0Form.bEx c1 i1 (.bEx c2 i1
    (.and (.mem (indCountIdx aTerm dTerm iTerm (.var c1)) N)
      (.and (.mem (indCountIdx aTerm (.add dTerm .one) iTerm (.var c2)) N)
        (.and (.le (.var c1) (.var c2))
          (.imp (.eq (.var c1) (.var c2)) (bfsPrefixSubForm R aTerm dTerm iTerm))))))).maxVar ≤ c1 + 1
  have h1 := indCountIdx_maxVar aTerm dTerm iTerm (.var c1)
  have h2 := indCountIdx_maxVar aTerm (.add dTerm .one) iTerm (.var c2)
  have h3 := bfsPrefixSubForm_maxVar R aTerm dTerm iTerm
  have hi1 : i1.maxVar = iTerm.maxVar := by dsimp only [i1, NumTerm.maxVar]; omega
  dsimp only [SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar] at h1 h2 h3 ⊢
  rw [hi1]; dsimp only [c2, c1] at h1 h2 h3 ⊢; omega

private theorem indCountMonoAtForm_shape {D : List SigmaB0Form} (R N : Nat) (s₁ s₂ : Nat → NumTerm)
    (a₁ a₂ d₁ d₂ i₁ i₂ : NumTerm)
    (ha : ∀ ρ L, satArithList D ρ L → evalSub s₁ ρ L a₁ = evalSub s₂ ρ L a₂)
    (hd : ∀ ρ L, satArithList D ρ L → evalSub s₁ ρ L d₁ = evalSub s₂ ρ L d₂)
    (hi : ∀ ρ L, satArithList D ρ L → evalSub s₁ ρ L i₁ = evalSub s₂ ρ L i₂) :
    SameArithShapeEnv D s₁ s₂
      (indCountMonoAtForm R N a₁ d₁ i₁) (indCountMonoAtForm R N a₂ d₂ i₂) := by
  dsimp only [indCountMonoAtForm]
  let c1a := max a₁.maxVar (max d₁.maxVar i₁.maxVar) + 2
  let c1b := max a₂.maxVar (max d₂.maxVar i₂.maxVar) + 2
  refine ⟨fun ρ L hD => by simp only [evalSub_add_eq, evalSub_one_eq, hi ρ L hD], fun u1 => ?_⟩
  refine ⟨fun ρ L hD => by
    simp only [evalSub_add_eq, evalSub_one_eq]
    rw [evalSub_upd1_congr s₁ c1a u1 i₁ (by dsimp +zetaDelta only []; omega),
        evalSub_upd1_congr s₂ c1b u1 i₂ (by dsimp +zetaDelta only []; omega), hi ρ L hD], fun u2 => ?_⟩
  set e1 := updateEnv (updateEnv s₁ c1a u1) (c1a + 1) u2
  set e2 := updateEnv (updateEnv s₂ c1b u1) (c1b + 1) u2
  have hae : ∀ ρ L, satArithList D ρ L → evalSub e1 ρ L a₁ = evalSub e2 ρ L a₂ := fun ρ L hD => by
    rw [evalSub_upd1_congr _ (c1a + 1) u2 a₁ (by dsimp +zetaDelta only []; omega),
        evalSub_upd1_congr s₁ c1a u1 a₁ (by dsimp +zetaDelta only []; omega),
        evalSub_upd1_congr _ (c1b + 1) u2 a₂ (by dsimp +zetaDelta only []; omega),
        evalSub_upd1_congr s₂ c1b u1 a₂ (by dsimp +zetaDelta only []; omega)]; exact ha ρ L hD
  have hde : ∀ ρ L, satArithList D ρ L → evalSub e1 ρ L d₁ = evalSub e2 ρ L d₂ := fun ρ L hD => by
    rw [evalSub_upd1_congr _ (c1a + 1) u2 d₁ (by dsimp +zetaDelta only []; omega),
        evalSub_upd1_congr s₁ c1a u1 d₁ (by dsimp +zetaDelta only []; omega),
        evalSub_upd1_congr _ (c1b + 1) u2 d₂ (by dsimp +zetaDelta only []; omega),
        evalSub_upd1_congr s₂ c1b u1 d₂ (by dsimp +zetaDelta only []; omega)]; exact hd ρ L hD
  have hie : ∀ ρ L, satArithList D ρ L → evalSub e1 ρ L i₁ = evalSub e2 ρ L i₂ := fun ρ L hD => by
    rw [evalSub_upd1_congr _ (c1a + 1) u2 i₁ (by dsimp +zetaDelta only []; omega),
        evalSub_upd1_congr s₁ c1a u1 i₁ (by dsimp +zetaDelta only []; omega),
        evalSub_upd1_congr _ (c1b + 1) u2 i₂ (by dsimp +zetaDelta only []; omega),
        evalSub_upd1_congr s₂ c1b u1 i₂ (by dsimp +zetaDelta only []; omega)]; exact hi ρ L hD
  have hu1 : ∀ ρ L, evalSub e1 ρ L (.var c1a) = evalSub e2 ρ L (.var c1b) := fun _ _ => by
    dsimp only [e1, e2, evalSub, NumTerm.evalLen]
    simp only [updateEnv_same, updateEnv_ne _ _ (show c1a ≠ c1a + 1 by omega),
      updateEnv_ne _ _ (show c1b ≠ c1b + 1 by omega)]
  have hu2 : ∀ ρ L, evalSub e1 ρ L (.var (c1a + 1)) = evalSub e2 ρ L (.var (c1b + 1)) := fun _ _ => by
    dsimp only [e1, e2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
  exact ⟨⟨rfl, fun ρ L hD => indCountIdx_evalSub
      (hae ρ L hD) (hde ρ L hD) (hie ρ L hD) (hu1 ρ L)⟩,
    ⟨⟨rfl, fun ρ L hD => indCountIdx_evalSub
        (hae ρ L hD) (by simp only [evalSub_add_eq, evalSub_one_eq, hde ρ L hD]) (hie ρ L hD) (hu2 ρ L)⟩,
      ⟨fun ρ L _ => by rw [hu1 ρ L, hu2 ρ L],
        sameShape_imp (fun ρ L _ => by rw [hu1 ρ L, hu2 ρ L])
          (bfsPrefixSubForm_shape R e1 e2 a₁ a₂ d₁ d₂ i₁ i₂ hae hde hie)⟩⟩⟩

private def v0_indCount_mono_wit (R N : Nat) (aTerm dTerm iTerm c1Term c2Term : NumTerm) :
    V0ExtProof [.lt c1Term (.add iTerm .one), .lt c2Term (.add iTerm .one),
      .mem (indCountIdx aTerm dTerm iTerm c1Term) N,
      .mem (indCountIdx aTerm (.add dTerm .one) iTerm c2Term) N,
      .le c1Term c2Term,
      .imp (.eq c1Term c2Term) (bfsPrefixSubForm R aTerm dTerm iTerm)]
      [indCountMonoAtForm R N aTerm dTerm iTerm] := by
  let c1 := max aTerm.maxVar (max dTerm.maxVar iTerm.maxVar) + 2
  let c2 := c1 + 1
  let cf := max c2 (max c1Term.maxVar c2Term.maxVar) + 1
  let i1 := NumTerm.add iTerm .one
  let sub := bfsPrefixSubForm R aTerm dTerm iTerm
  let inner := SigmaB0Form.bEx cf i1
    (.and (.mem (indCountIdx aTerm dTerm iTerm c1Term) N)
      (.and (.mem (indCountIdx aTerm (.add dTerm .one) iTerm (.var cf)) N)
        (.and (.le c1Term (.var cf)) (.imp (.eq c1Term (.var cf)) sub))))
  refine v0Cut1 inner
    (v0BExWit cf i1 c2Term
      (.and (.mem (indCountIdx aTerm dTerm iTerm c1Term) N)
        (.and (.mem (indCountIdx aTerm (.add dTerm .one) iTerm (.var cf)) N)
          (.and (.le c1Term (.var cf)) (.imp (.eq c1Term (.var cf)) sub))))
      (.and (.mem (indCountIdx aTerm dTerm iTerm c1Term) N)
        (.and (.mem (indCountIdx aTerm (.add dTerm .one) iTerm c2Term) N)
          (.and (.le c1Term c2Term) (.imp (.eq c1Term c2Term) sub))))
      (by
        set s1 := updateEnv NumTerm.var cf c2Term
        have ha : ∀ ρ L, evalSub s1 ρ L aTerm = evalSub NumTerm.var ρ L aTerm := fun ρ L => by
          rw [evalSub_upd1_fresh cf (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
        have hd : ∀ ρ L, evalSub s1 ρ L dTerm = evalSub NumTerm.var ρ L dTerm := fun ρ L => by
          rw [evalSub_upd1_fresh cf (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
        have hi : ∀ ρ L, evalSub s1 ρ L iTerm = evalSub NumTerm.var ρ L iTerm := fun ρ L => by
          rw [evalSub_upd1_fresh cf (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
        have hc1 : ∀ ρ L, evalSub s1 ρ L c1Term = evalSub NumTerm.var ρ L c1Term := fun ρ L => by
          rw [evalSub_upd1_fresh cf (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
        have hc2 : ∀ ρ L, evalSub s1 ρ L (.var cf) = evalSub NumTerm.var ρ L c2Term := fun ρ L => by
          rw [evalSub_id_eq]; dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]
        exact ⟨⟨rfl, fun ρ L _ => indCountIdx_evalSub
            (ha ρ L) (hd ρ L) (hi ρ L) (hc1 ρ L)⟩,
          ⟨⟨rfl, fun ρ L _ => indCountIdx_evalSub
              (ha ρ L) (by simp only [evalSub_add_eq, evalSub_one_eq, hd ρ L]) (hi ρ L) (hc2 ρ L)⟩,
            ⟨fun ρ L _ => by rw [hc1 ρ L, hc2 ρ L],
              sameShape_imp (fun ρ L _ => by rw [hc1 ρ L, hc2 ρ L])
                (bfsPrefixSubForm_shape R s1 NumTerm.var aTerm aTerm dTerm dTerm iTerm iTerm
                  (fun ρ L _ => ha ρ L) (fun ρ L _ => hd ρ L) (fun ρ L _ => hi ρ L))⟩⟩⟩)
      (v0W (.ax (.lt c2Term i1)) (by v0m) (by v0m))
      (.andR _ _ (v0W (.ax (.mem (indCountIdx aTerm dTerm iTerm c1Term) N)) (by v0m) (by v0m))
        (.andR _ _ (v0W (.ax (.mem (indCountIdx aTerm (.add dTerm .one) iTerm c2Term) N)) (by v0m) (by v0m))
          (.andR _ _ (v0W (.ax (.le c1Term c2Term)) (by v0m) (by v0m))
            (v0W (.ax (.imp (.eq c1Term c2Term) sub)) (by v0m) (by v0m)))))) ?_
  exact v0BExWit c1 i1 c1Term
    (.bEx c2 i1
      (.and (.mem (indCountIdx aTerm dTerm iTerm (.var c1)) N)
        (.and (.mem (indCountIdx aTerm (.add dTerm .one) iTerm (.var c2)) N)
          (.and (.le (.var c1) (.var c2)) (.imp (.eq (.var c1) (.var c2)) sub)))))
    inner
    ⟨fun ρ L _ => by
        simp only [i1, evalSub_add_eq, evalSub_one_eq,
          evalSub_upd1_fresh c1 (t := iTerm) (by dsimp +zetaDelta only []; omega) c1Term ρ L, evalSub_id_eq],
      fun u2 => by
        set s1 := updateEnv (updateEnv NumTerm.var c1 c1Term) c2 u2
        set s2 := updateEnv NumTerm.var cf u2
        have ha : ∀ ρ L, evalSub s1 ρ L aTerm = evalSub s2 ρ L aTerm := fun ρ L => by
          rw [evalSub_upd2_fresh_id c1 c2 (by dsimp +zetaDelta only []; omega)
                (by dsimp +zetaDelta only []; omega),
              evalSub_upd1_fresh cf (by dsimp +zetaDelta only []; omega)]
        have hd : ∀ ρ L, evalSub s1 ρ L dTerm = evalSub s2 ρ L dTerm := fun ρ L => by
          rw [evalSub_upd2_fresh_id c1 c2 (by dsimp +zetaDelta only []; omega)
                (by dsimp +zetaDelta only []; omega),
              evalSub_upd1_fresh cf (by dsimp +zetaDelta only []; omega)]
        have hi : ∀ ρ L, evalSub s1 ρ L iTerm = evalSub s2 ρ L iTerm := fun ρ L => by
          rw [evalSub_upd2_fresh_id c1 c2 (by dsimp +zetaDelta only []; omega)
                (by dsimp +zetaDelta only []; omega),
              evalSub_upd1_fresh cf (by dsimp +zetaDelta only []; omega)]
        have hc1 : ∀ ρ L, evalSub s1 ρ L (.var c1) = evalSub s2 ρ L c1Term := fun ρ L => by
          rw [evalSub_upd1_fresh cf (t := c1Term) (by dsimp +zetaDelta only []; omega)]
          dsimp only [s1, evalSub, NumTerm.evalLen]
          rw [updateEnv_ne _ _ (show c1 ≠ c2 by dsimp +zetaDelta only []; omega), updateEnv_same]
        have hu : ∀ ρ L, evalSub s1 ρ L (.var c2) = evalSub s2 ρ L (.var cf) := fun _ _ => by
          dsimp only [s1, s2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
        exact ⟨⟨rfl, fun ρ L _ => indCountIdx_evalSub
            (ha ρ L) (hd ρ L) (hi ρ L) (hc1 ρ L)⟩,
          ⟨⟨rfl, fun ρ L _ => indCountIdx_evalSub
              (ha ρ L) (by simp only [evalSub_add_eq, evalSub_one_eq, hd ρ L]) (hi ρ L) (hu ρ L)⟩,
            ⟨fun ρ L _ => by rw [hc1 ρ L, hu ρ L],
              sameShape_imp (fun ρ L _ => by rw [hc1 ρ L, hu ρ L])
                (bfsPrefixSubForm_shape R s1 s2 aTerm aTerm dTerm dTerm iTerm iTerm
                  (fun ρ L _ => ha ρ L) (fun ρ L _ => hd ρ L) (fun ρ L _ => hi ρ L))⟩⟩⟩⟩
    (v0W (.ax (.lt c1Term i1)) (by v0m) (by v0m))
    (v0W (.ax inner) (by v0m) (by v0m))

private def v0_indCount_mono_elim {Γ Δ : List SigmaB0Form} (R N : Nat) (aTerm dTerm iTerm : NumTerm)
    (bound : Nat)
    (hbody : ∀ c1v c2v : Nat, max bound (max aTerm.maxVar (max dTerm.maxVar iTerm.maxVar)) < c1v →
      c1v < c2v →
      V0ExtProof (.imp (.eq (.var c1v) (.var c2v)) (bfsPrefixSubForm R aTerm dTerm iTerm) ::
        .le (.var c1v) (.var c2v) ::
        .mem (indCountIdx aTerm (.add dTerm .one) iTerm (.var c2v)) N ::
        .mem (indCountIdx aTerm dTerm iTerm (.var c1v)) N ::
        .lt (.var c2v) (.add iTerm .one) ::
        .lt (.var c1v) (.add iTerm .one) :: Γ) Δ) :
    V0ExtProof (indCountMonoAtForm R N aTerm dTerm iTerm :: Γ) Δ := by
  let c1 := max aTerm.maxVar (max dTerm.maxVar iTerm.maxVar) + 2
  let c2 := c1 + 1; let i1 := NumTerm.add iTerm .one
  let sub := bfsPrefixSubForm R aTerm dTerm iTerm
  refine ldBExElimBnd c1 i1 _ (max bound c2)
    (fun c1v => .bEx c2 i1
      (.and (.mem (indCountIdx aTerm dTerm iTerm (.var c1v)) N)
        (.and (.mem (indCountIdx aTerm (.add dTerm .one) iTerm (.var c2)) N)
          (.and (.le (.var c1v) (.var c2)) (.imp (.eq (.var c1v) (.var c2)) sub)))))
    (fun c1v hc1v => ⟨fun ρ L _ => by
        simp only [i1, evalSub_add_eq, evalSub_one_eq,
          evalSub_upd1_fresh c1 (t := iTerm) (by dsimp +zetaDelta only []; omega) (.var c1v) ρ L, evalSub_id_eq],
      fun u2 => by
        set s1 := updateEnv (updateEnv NumTerm.var c1 (.var c1v)) c2 u2
        set s2 := updateEnv NumTerm.var c2 u2
        have ha : ∀ ρ L, evalSub s1 ρ L aTerm = evalSub s2 ρ L aTerm := fun ρ L => by
          rw [evalSub_upd2_fresh_id c1 c2 (by dsimp +zetaDelta only []; omega)
                (by dsimp +zetaDelta only []; omega),
              evalSub_upd1_fresh c2 (by dsimp +zetaDelta only []; omega)]
        have hd : ∀ ρ L, evalSub s1 ρ L dTerm = evalSub s2 ρ L dTerm := fun ρ L => by
          rw [evalSub_upd2_fresh_id c1 c2 (by dsimp +zetaDelta only []; omega)
                (by dsimp +zetaDelta only []; omega),
              evalSub_upd1_fresh c2 (by dsimp +zetaDelta only []; omega)]
        have hi : ∀ ρ L, evalSub s1 ρ L iTerm = evalSub s2 ρ L iTerm := fun ρ L => by
          rw [evalSub_upd2_fresh_id c1 c2 (by dsimp +zetaDelta only []; omega)
                (by dsimp +zetaDelta only []; omega),
              evalSub_upd1_fresh c2 (by dsimp +zetaDelta only []; omega)]
        have hc1' : ∀ ρ L, evalSub s1 ρ L (.var c1) = evalSub s2 ρ L (.var c1v) := fun _ _ => by
          dsimp only [s1, s2, evalSub, NumTerm.evalLen]
          rw [updateEnv_ne _ _ (show c1 ≠ c2 by dsimp +zetaDelta only []; omega), updateEnv_same,
              updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hc1v ⊢; omega)]
        have hu2 : ∀ ρ L, evalSub s1 ρ L (.var c2) = evalSub s2 ρ L (.var c2) := fun _ _ => by
          dsimp only [s1, s2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
        exact ⟨⟨rfl, fun ρ L _ => indCountIdx_evalSub
            (ha ρ L) (hd ρ L) (hi ρ L) (hc1' ρ L)⟩,
          ⟨⟨rfl, fun ρ L _ => indCountIdx_evalSub
              (ha ρ L) (by simp only [evalSub_add_eq, evalSub_one_eq, hd ρ L]) (hi ρ L) (hu2 ρ L)⟩,
            ⟨fun ρ L _ => by rw [hc1' ρ L, hu2 ρ L],
              sameShape_imp (fun ρ L _ => by rw [hc1' ρ L, hu2 ρ L])
                (bfsPrefixSubForm_shape R s1 s2 aTerm aTerm dTerm dTerm iTerm iTerm
                  (fun ρ L _ => ha ρ L) (fun ρ L _ => hd ρ L) (fun ρ L _ => hi ρ L))⟩⟩⟩⟩)
    fun c1v hc1v => v0SwapL _ _ ?_
  exact ldBExElimBnd c2 i1 _ c1v
    (fun c2v => .and (.mem (indCountIdx aTerm dTerm iTerm (.var c1v)) N)
      (.and (.mem (indCountIdx aTerm (.add dTerm .one) iTerm (.var c2v)) N)
        (.and (.le (.var c1v) (.var c2v)) (.imp (.eq (.var c1v) (.var c2v)) sub))))
    (fun c2v _ => by
      set s1 := updateEnv NumTerm.var c2 (.var c2v)
      have ha : ∀ ρ L, evalSub s1 ρ L aTerm = evalSub NumTerm.var ρ L aTerm := fun ρ L => by
        rw [evalSub_upd1_fresh c2 (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
      have hd : ∀ ρ L, evalSub s1 ρ L dTerm = evalSub NumTerm.var ρ L dTerm := fun ρ L => by
        rw [evalSub_upd1_fresh c2 (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
      have hi : ∀ ρ L, evalSub s1 ρ L iTerm = evalSub NumTerm.var ρ L iTerm := fun ρ L => by
        rw [evalSub_upd1_fresh c2 (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
      have hc1' : ∀ ρ L, evalSub s1 ρ L (.var c1v) = evalSub NumTerm.var ρ L (.var c1v) := fun _ _ => by
        dsimp only [s1, evalSub, NumTerm.evalLen]
        rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hc1v ⊢; omega)]; rfl
      have hc2' : ∀ ρ L, evalSub s1 ρ L (.var c2) = evalSub NumTerm.var ρ L (.var c2v) := fun _ _ => by
        dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl
      exact ⟨⟨rfl, fun ρ L _ => indCountIdx_evalSub
          (ha ρ L) (hd ρ L) (hi ρ L) (hc1' ρ L)⟩,
        ⟨⟨rfl, fun ρ L _ => indCountIdx_evalSub
            (ha ρ L) (by simp only [evalSub_add_eq, evalSub_one_eq, hd ρ L]) (hi ρ L) (hc2' ρ L)⟩,
          ⟨fun ρ L _ => by rw [hc1' ρ L, hc2' ρ L],
            sameShape_imp (fun ρ L _ => by rw [hc1' ρ L, hc2' ρ L])
              (bfsPrefixSubForm_shape R s1 NumTerm.var aTerm aTerm dTerm dTerm iTerm iTerm
                (fun ρ L _ => ha ρ L) (fun ρ L _ => hd ρ L) (fun ρ L _ => hi ρ L))⟩⟩⟩)
    fun c2v hc2v => v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _
      (v0SwapL _ _ (ldWL (hbody c1v c2v (by dsimp +zetaDelta only [] at hc1v; omega) hc2v) fun ψ hψ => by
        rcases List.mem_cons.mp hψ with rfl | h1; · exact v0InHead
        rcases List.mem_cons.mp h1 with rfl | h2; · exact v0InTail v0InHead
        rcases List.mem_cons.mp h2 with rfl | h3; · exact v0InTail (v0InTail v0InHead)
        rcases List.mem_cons.mp h3 with rfl | h4; · exact v0InTail (v0InTail (v0InTail v0InHead))
        rcases List.mem_cons.mp h4 with rfl | h5; · exact v0InTail (v0InTail (v0InTail (v0InTail v0InHead)))
        rcases List.mem_cons.mp h5 with rfl | h6
        · exact v0InTail (v0InTail (v0InTail (v0InTail (v0InTail v0InHead))))
        · exact v0InTail (v0InTail (v0InTail (v0InTail (v0InTail (v0InTail h6))))))))))))

private def indCountMonoPred (R N : Nat) (aTerm dTerm : NumTerm) : TermPredForm where
  boundVar := max aTerm.maxVar dTerm.maxVar + 3
  pred iTerm := .imp (.le iTerm aTerm) (indCountMonoAtForm R N aTerm dTerm iTerm)
  pred_maxVar iTerm := by
    have h := indCountMonoAtForm_maxVar R N aTerm dTerm iTerm
    dsimp only [SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar]; omega
  pred_shape D s₁ s₂ t₁ t₂ hf ht := by
    have ha : ∀ ρ L, satArithList D ρ L → evalSub s₁ ρ L aTerm = evalSub s₂ ρ L aTerm :=
      fun ρ L hD => evalSub_maxVar_ld s₁ s₂ ρ L aTerm fun y hy => hf y (by omega) ρ L hD
    have hd : ∀ ρ L, satArithList D ρ L → evalSub s₁ ρ L dTerm = evalSub s₂ ρ L dTerm :=
      fun ρ L hD => evalSub_maxVar_ld s₁ s₂ ρ L dTerm fun y hy => hf y (by omega) ρ L hD
    exact sameShape_imp (fun ρ L hD => by rw [ht ρ L hD, ha ρ L hD])
      (indCountMonoAtForm_shape R N s₁ s₂ aTerm aTerm dTerm dTerm t₁ t₂ ha hd ht)

/-- `V⁰` proves `indCountMonoAtForm R N aTerm dTerm iTerm` for all `dTerm < aTerm` and `iTerm ≤ aTerm`. -/
def v0_indCount_mono_ex (E R N : Nat) (aTerm sTerm dTerm iTerm : NumTerm) :
    V0ExtProof [bfsReachForm E R aTerm sTerm, indCountForm R N aTerm, .lt dTerm aTerm, .le iTerm aTerm]
      [indCountMonoAtForm R N aTerm dTerm iTerm] := by
  let a1 := NumTerm.add aTerm .one
  let d1 := NumTerm.add dTerm .one
  have hind : V0ExtProof [bfsReachForm E R aTerm sTerm, indCountForm R N aTerm, .lt dTerm aTerm]
      [(indCountMonoPred R N aTerm dTerm).pred iTerm] := by
    refine v0IndPred (indCountMonoPred R N aTerm dTerm) _ [] iTerm ?_ ?_
    · refine v0ImpR _ _ ?_
      refine v0Cut1 (.lt dTerm a1)
        (v0A1 (.lt dTerm aTerm) (.lt dTerm a1) rfl rfl fun _ _ h => by
          dsimp only [satArithAtomP, a1, NumTerm.evalLen] at *; omega) ?_
      refine v0Cut1 (.lt d1 a1)
        (v0A1 (.lt dTerm aTerm) (.lt d1 a1) rfl rfl fun _ _ h => by
          dsimp only [satArithAtomP, d1, a1, NumTerm.evalLen] at *; omega) ?_
      refine v0Cut1 (.lt .zero a1)
        (v0ATrue (.lt .zero a1) rfl (fun _ _ => by simp [satArithAtomP, a1]) List.mem_cons_self) ?_
      refine v0Cut1 (.mem (indCountIdx aTerm dTerm .zero .zero) N)
        (ldIffMPR _ _ (v0W (v0_indCount_base R N aTerm dTerm .zero) (by v0m) (by v0m))
          (v0ATrue (.eq .zero .zero) rfl (fun _ _ => rfl) List.mem_cons_self)) ?_
      refine v0Cut1 (.mem (indCountIdx aTerm d1 .zero .zero) N)
        (ldIffMPR _ _ (v0W (v0_indCount_base R N aTerm d1 .zero) (by v0m) (by v0m))
          (v0ATrue (.eq .zero .zero) rfl (fun _ _ => rfl) List.mem_cons_self)) ?_
      refine v0Cut1 (.lt .zero (.add .zero .one))
        (v0ATrue (.lt .zero (.add .zero .one)) rfl (fun _ _ => by simp [satArithAtomP]) List.mem_cons_self) ?_
      refine v0Cut1 (.le .zero .zero)
        (v0ATrue (.le .zero .zero) rfl (fun _ _ => Nat.le_refl 0) List.mem_cons_self) ?_
      refine v0Cut1 (.imp (.eq .zero .zero) (bfsPrefixSubForm R aTerm dTerm .zero))
        (v0ImpR _ _ (v0W (v0_bfsPrefixSub_zero R aTerm dTerm) (by v0m) (by v0m))) ?_
      exact v0W (v0_indCount_mono_wit R N aTerm dTerm .zero .zero .zero) (by v0m) (by v0m)
    · intro z _
      let zTerm := NumTerm.var z
      let z1 := NumTerm.add zTerm .one
      let z2 := NumTerm.add z1 .one
      refine v0ImpR _ _ ?_
      refine v0Cut1 (.lt zTerm aTerm)
        (v0A1 (.le z1 aTerm) (.lt zTerm aTerm) rfl rfl fun _ _ h => by
          dsimp only [satArithAtomP, z1, NumTerm.evalLen] at *; omega) ?_
      refine v0Cut1 (.le zTerm aTerm)
        (v0A1 (.lt zTerm aTerm) (.le zTerm aTerm) rfl rfl fun _ _ h => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega) ?_
      refine v0Cut1 (.lt dTerm a1)
        (v0A1 (.lt dTerm aTerm) (.lt dTerm a1) rfl rfl fun _ _ h => by
          dsimp only [satArithAtomP, a1, NumTerm.evalLen] at *; omega) ?_
      refine v0Cut1 (.lt d1 a1)
        (v0A1 (.lt dTerm aTerm) (.lt d1 a1) rfl rfl fun _ _ h => by
          dsimp only [satArithAtomP, d1, a1, NumTerm.evalLen] at *; omega) ?_
      refine v0Cut1 (indCountMonoAtForm R N aTerm dTerm zTerm)
        (v0ImpElim (.le zTerm aTerm) _
          (v0W (.ax ((indCountMonoPred R N aTerm dTerm).pred zTerm))
            (by dsimp only [indCountMonoPred]; v0m) (by dsimp only [indCountMonoPred]; v0m))
          (v0W (.ax (.le zTerm aTerm)) (by v0m) (by v0m))) ?_
      refine v0_indCount_mono_elim R N aTerm dTerm zTerm z fun c1v c2v _ _ => ?_
      let c1T := NumTerm.var c1v; let c2T := NumTerm.var c2v
      let c1S := NumTerm.add c1T .one; let c2S := NumTerm.add c2T .one
      let bitD := bfsReachIdx aTerm dTerm zTerm
      let bitD1 := bfsReachIdx aTerm d1 zTerm
      refine v0Cut1 (.lt c1T a1)
        (v0A2 (.lt c1T z1) (.lt zTerm aTerm) (.lt c1T a1) rfl rfl rfl fun _ _ h1 h2 => by
          dsimp only [satArithAtomP, z1, a1, NumTerm.evalLen] at *; omega) ?_
      refine v0Cut1 (.lt c2T a1)
        (v0A2 (.lt c2T z1) (.lt zTerm aTerm) (.lt c2T a1) rfl rfl rfl fun _ _ h1 h2 => by
          dsimp only [satArithAtomP, z1, a1, NumTerm.evalLen] at *; omega) ?_
      refine v0Cut1 (.lt c1S a1)
        (v0A2 (.lt c1T z1) (.lt zTerm aTerm) (.lt c1S a1) rfl rfl rfl fun _ _ h1 h2 => by
          dsimp only [satArithAtomP, c1S, z1, a1, NumTerm.evalLen] at *; omega) ?_
      refine v0Cut1 (.lt c2S a1)
        (v0A2 (.lt c2T z1) (.lt zTerm aTerm) (.lt c2S a1) rfl rfl rfl fun _ _ h1 h2 => by
          dsimp only [satArithAtomP, c2S, z1, a1, NumTerm.evalLen] at *; omega) ?_
      refine v0Cut1 (.lt c1T z2)
        (v0A1 (.lt c1T z1) (.lt c1T z2) rfl rfl fun _ _ h => by
          dsimp only [satArithAtomP, z2, z1, NumTerm.evalLen] at *; omega) ?_
      refine v0Cut1 (.lt c2T z2)
        (v0A1 (.lt c2T z1) (.lt c2T z2) rfl rfl fun _ _ h => by
          dsimp only [satArithAtomP, z2, z1, NumTerm.evalLen] at *; omega) ?_
      refine v0Cut1 (.lt c1S z2)
        (v0A1 (.lt c1T z1) (.lt c1S z2) rfl rfl fun _ _ h => by
          dsimp only [satArithAtomP, c1S, z2, z1, NumTerm.evalLen] at *; omega) ?_
      refine v0Cut1 (.lt c2S z2)
        (v0A1 (.lt c2T z1) (.lt c2S z2) rfl rfl fun _ _ h => by
          dsimp only [satArithAtomP, c2S, z2, z1, NumTerm.evalLen] at *; omega) ?_
      refine v0Cut1 (.or (.mem bitD R) (.neg (.mem bitD R)))
        (v0W (buildV0ExtTT (v0EnvOf [.mem bitD R]) 1 [] [.or (.atom 0) (.neg (.atom 0))] rfl)
          (by v0m) (by v0m)) ?_
      refine .orL _ _ ?_ ?_
      · -- Branch 1: R(d, z) holds, so R(d + 1, z) also holds
        refine v0Cut1 (.mem bitD1 R)
          (v0W (v0_bfsReach_mono_step E R aTerm sTerm dTerm zTerm) (by v0m) (by v0m)) ?_
        refine v0Cut1 (countStepForm R bitD c1T c1S)
          (.orR₂ _ _ (.andR _ _ (v0W (.ax (.mem bitD R)) (by v0m) (by v0m))
            (v0ATrue (.eq c1S c1S) rfl (fun _ _ => rfl) List.mem_cons_self))) ?_
        refine v0Cut1 (countStepForm R bitD1 c2T c2S)
          (.orR₂ _ _ (.andR _ _ (v0W (.ax (.mem bitD1 R)) (by v0m) (by v0m))
            (v0ATrue (.eq c2S c2S) rfl (fun _ _ => rfl) List.mem_cons_self))) ?_
        refine v0Cut1 (.mem (indCountIdx aTerm dTerm z1 c1S) N)
          (v0W (v0_indCount_step_fwd R N aTerm dTerm zTerm c1T c1S) (by v0m) (by v0m)) ?_
        refine v0Cut1 (.mem (indCountIdx aTerm d1 z1 c2S) N)
          (v0W (v0_indCount_step_fwd R N aTerm d1 zTerm c2T c2S) (by v0m) (by v0m)) ?_
        refine v0Cut1 (.le c1S c2S)
          (v0A1 (.le c1T c2T) (.le c1S c2S) rfl rfl fun _ _ h => by
            dsimp only [satArithAtomP, c1S, c2S, NumTerm.evalLen] at *; omega) ?_
        refine v0Cut1 (.imp (.eq c1S c2S) (bfsPrefixSubForm R aTerm dTerm z1))
          (v0ImpR _ _
            (v0Cut1 (.eq c1T c2T)
              (v0A1 (.eq c1S c2S) (.eq c1T c2T) rfl rfl fun _ _ h => by
                dsimp only [satArithAtomP, c1S, c2S, NumTerm.evalLen] at *; omega)
              (v0Cut1 (bfsPrefixSubForm R aTerm dTerm zTerm)
                (v0ImpElim (.eq c1T c2T) _
                  (v0W (.ax (.imp (.eq c1T c2T) (bfsPrefixSubForm R aTerm dTerm zTerm))) (by v0m) (by v0m))
                  (v0W (.ax (.eq c1T c2T)) (by v0m) (by v0m)))
                (v0W (v0_bfsPrefixSub_step_true R aTerm dTerm zTerm) (by v0m) (by v0m))))) ?_
        exact v0W (v0_indCount_mono_wit R N aTerm dTerm z1 c1S c2S) (by v0m) (by v0m)
      · -- ¬R(d, z): split on R(d + 1, z)
        refine v0Cut1 (countStepForm R bitD c1T c1T)
          (.orR₁ _ _ (.andR _ _ (v0W (.ax (.neg (.mem bitD R))) (by v0m) (by v0m))
            (v0ATrue (.eq c1T c1T) rfl (fun _ _ => rfl) List.mem_cons_self))) ?_
        refine v0Cut1 (.mem (indCountIdx aTerm dTerm z1 c1T) N)
          (v0W (v0_indCount_step_fwd R N aTerm dTerm zTerm c1T c1T) (by v0m) (by v0m)) ?_
        refine v0Cut1 (.or (.mem bitD1 R) (.neg (.mem bitD1 R)))
          (v0W (buildV0ExtTT (v0EnvOf [.mem bitD1 R]) 1 [] [.or (.atom 0) (.neg (.atom 0))] rfl)
            (by v0m) (by v0m)) ?_
        refine .orL _ _ ?_ ?_
        · -- Branch 2: ¬R(d, z) ∧ R(d + 1, z), so c1' = c1T < c2T + 1 = c2'
          refine v0Cut1 (countStepForm R bitD1 c2T c2S)
            (.orR₂ _ _ (.andR _ _ (v0W (.ax (.mem bitD1 R)) (by v0m) (by v0m))
              (v0ATrue (.eq c2S c2S) rfl (fun _ _ => rfl) List.mem_cons_self))) ?_
          refine v0Cut1 (.mem (indCountIdx aTerm d1 z1 c2S) N)
            (v0W (v0_indCount_step_fwd R N aTerm d1 zTerm c2T c2S) (by v0m) (by v0m)) ?_
          refine v0Cut1 (.le c1T c2S)
            (v0A1 (.le c1T c2T) (.le c1T c2S) rfl rfl fun _ _ h => by
              dsimp only [satArithAtomP, c2S, NumTerm.evalLen] at *; omega) ?_
          refine v0Cut1 (.imp (.eq c1T c2S) (bfsPrefixSubForm R aTerm dTerm z1))
            (v0ImpR _ _ (v0ABot2 (.le c1T c2T) (.eq c1T c2S) rfl rfl fun _ _ h1 h2 => by
              dsimp only [satArithAtomP, c2S, NumTerm.evalLen] at *; omega)) ?_
          exact v0W (v0_indCount_mono_wit R N aTerm dTerm z1 c1T c2S) (by v0m) (by v0m)
        · -- Branch 3: ¬R(d, z) ∧ ¬R(d + 1, z)
          refine v0Cut1 (countStepForm R bitD1 c2T c2T)
            (.orR₁ _ _ (.andR _ _ (v0W (.ax (.neg (.mem bitD1 R))) (by v0m) (by v0m))
              (v0ATrue (.eq c2T c2T) rfl (fun _ _ => rfl) List.mem_cons_self))) ?_
          refine v0Cut1 (.mem (indCountIdx aTerm d1 z1 c2T) N)
            (v0W (v0_indCount_step_fwd R N aTerm d1 zTerm c2T c2T) (by v0m) (by v0m)) ?_
          refine v0Cut1 (.imp (.eq c1T c2T) (bfsPrefixSubForm R aTerm dTerm z1))
            (v0ImpR _ _
              (v0Cut1 (bfsPrefixSubForm R aTerm dTerm zTerm)
                (v0ImpElim (.eq c1T c2T) _
                  (v0W (.ax (.imp (.eq c1T c2T) (bfsPrefixSubForm R aTerm dTerm zTerm))) (by v0m) (by v0m))
                  (v0W (.ax (.eq c1T c2T)) (by v0m) (by v0m)))
                (v0W (v0_bfsPrefixSub_step_false R aTerm dTerm zTerm) (by v0m) (by v0m)))) ?_
          exact v0W (v0_indCount_mono_wit R N aTerm dTerm z1 c1T c2T) (by v0m) (by v0m)
  exact v0ImpElim (.le iTerm aTerm) _
    (v0W hind (by v0m) (by dsimp only [indCountMonoPred]; v0m))
    (v0W (.ax (.le iTerm aTerm)) (by v0m) (by v0m))

/-- Pigeonhole collision formula `∃ d < a, ∃ c < a + 1, N(d, a, c) ∧ N(d + 1, a, c)`. -/
def isPigeonholeForm (N : Nat) (aTerm : NumTerm) : SigmaB0Form :=
  let dv := aTerm.maxVar + 1
  let cv := dv + 1
  let a1 := NumTerm.add aTerm .one
  .bEx dv aTerm (.bEx cv a1
    (.and (.mem (indCountIdx aTerm (.var dv) aTerm (.var cv)) N)
      (.mem (indCountIdx aTerm (.add (.var dv) .one) aTerm (.var cv)) N)))

private theorem isPigeonholeForm_maxVar (N : Nat) (aTerm : NumTerm) :
    (isPigeonholeForm N aTerm).maxVar ≤ aTerm.maxVar + 2 := by
  let dv := aTerm.maxVar + 1; let cv := dv + 1; let a1 := NumTerm.add aTerm .one
  change (SigmaB0Form.bEx dv aTerm (.bEx cv a1
    (.and (.mem (indCountIdx aTerm (.var dv) aTerm (.var cv)) N)
      (.mem (indCountIdx aTerm (.add (.var dv) .one) aTerm (.var cv)) N)))).maxVar ≤ dv + 1
  have h1 := indCountIdx_maxVar aTerm (.var dv) aTerm (.var cv)
  have h2 := indCountIdx_maxVar aTerm (.add (.var dv) .one) aTerm (.var cv)
  have ha1 : a1.maxVar = aTerm.maxVar := by dsimp only [a1, NumTerm.maxVar]; omega
  dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar] at h1 h2 ⊢
  rw [ha1]; dsimp only [cv, dv] at h1 h2 ⊢; omega

private theorem isPigeonholeForm_shape {D : List SigmaB0Form} (N : Nat) (s₁ s₂ : Nat → NumTerm)
    (aTerm : NumTerm)
    (hf : ∀ y ≤ aTerm.maxVar + 2, ∀ ρ L, satArithList D ρ L → (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L) :
    SameArithShapeEnv D s₁ s₂ (isPigeonholeForm N aTerm) (isPigeonholeForm N aTerm) := by
  have ha : ∀ ρ L, satArithList D ρ L → evalSub s₁ ρ L aTerm = evalSub s₂ ρ L aTerm :=
    fun ρ L hD => evalSub_maxVar_ld s₁ s₂ ρ L aTerm fun y hy => hf y (by omega) ρ L hD
  dsimp only [isPigeonholeForm]
  let dv := aTerm.maxVar + 1; let cv := dv + 1
  refine ⟨ha, fun sd => ⟨fun ρ L hD => by
    simp only [evalSub_add_eq, evalSub_one_eq]
    rw [evalSub_upd1_congr s₁ dv sd aTerm (by dsimp +zetaDelta only []; omega),
        evalSub_upd1_congr s₂ dv sd aTerm (by dsimp +zetaDelta only []; omega), ha ρ L hD], fun sc => ?_⟩⟩
  set e1 := updateEnv (updateEnv s₁ dv sd) cv sc
  set e2 := updateEnv (updateEnv s₂ dv sd) cv sc
  have hae : ∀ ρ L, satArithList D ρ L → evalSub e1 ρ L aTerm = evalSub e2 ρ L aTerm := fun ρ L hD => by
    rw [evalSub_upd1_congr _ cv sc aTerm (by dsimp +zetaDelta only []; omega),
        evalSub_upd1_congr s₁ dv sd aTerm (by dsimp +zetaDelta only []; omega),
        evalSub_upd1_congr _ cv sc aTerm (by dsimp +zetaDelta only []; omega),
        evalSub_upd1_congr s₂ dv sd aTerm (by dsimp +zetaDelta only []; omega)]; exact ha ρ L hD
  have hde : ∀ ρ L, evalSub e1 ρ L (.var dv) = evalSub e2 ρ L (.var dv) := fun _ _ => by
    dsimp only [e1, e2, evalSub, NumTerm.evalLen]
    rw [updateEnv_ne _ _ (show dv ≠ cv by dsimp +zetaDelta only []; omega),
        updateEnv_ne _ _ (show dv ≠ cv by dsimp +zetaDelta only []; omega), updateEnv_same, updateEnv_same]
  have hce : ∀ ρ L, evalSub e1 ρ L (.var cv) = evalSub e2 ρ L (.var cv) := fun _ _ => by
    dsimp only [e1, e2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
  exact ⟨⟨rfl, fun ρ L hD => indCountIdx_evalSub
      (hae ρ L hD) (hde ρ L) (hae ρ L hD) (hce ρ L)⟩,
    ⟨rfl, fun ρ L hD => indCountIdx_evalSub
      (hae ρ L hD) (by simp only [evalSub_add_eq, evalSub_one_eq]; rw [hde ρ L]) (hae ρ L hD) (hce ρ L)⟩⟩

private def v0_pigeonhole_wit (N : Nat) (aTerm dTerm cTerm : NumTerm) :
    V0ExtProof [.lt dTerm aTerm, .lt cTerm (.add aTerm .one),
      .mem (indCountIdx aTerm dTerm aTerm cTerm) N,
      .mem (indCountIdx aTerm (.add dTerm .one) aTerm cTerm) N]
      [isPigeonholeForm N aTerm] := by
  let dv := aTerm.maxVar + 1; let cv := dv + 1
  let cf := max cv (max dTerm.maxVar cTerm.maxVar) + 1
  let a1 := NumTerm.add aTerm .one
  let inner := SigmaB0Form.bEx cf a1
    (.and (.mem (indCountIdx aTerm dTerm aTerm (.var cf)) N)
      (.mem (indCountIdx aTerm (.add dTerm .one) aTerm (.var cf)) N))
  refine v0Cut1 inner
    (v0BExWit cf a1 cTerm
      (.and (.mem (indCountIdx aTerm dTerm aTerm (.var cf)) N)
        (.mem (indCountIdx aTerm (.add dTerm .one) aTerm (.var cf)) N))
      (.and (.mem (indCountIdx aTerm dTerm aTerm cTerm) N)
        (.mem (indCountIdx aTerm (.add dTerm .one) aTerm cTerm) N))
      (by
        set s1 := updateEnv NumTerm.var cf cTerm
        have ha : ∀ ρ L, evalSub s1 ρ L aTerm = evalSub NumTerm.var ρ L aTerm := fun ρ L => by
          rw [evalSub_upd1_fresh cf (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
        have hd : ∀ ρ L, evalSub s1 ρ L dTerm = evalSub NumTerm.var ρ L dTerm := fun ρ L => by
          rw [evalSub_upd1_fresh cf (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
        have hc : ∀ ρ L, evalSub s1 ρ L (.var cf) = evalSub NumTerm.var ρ L cTerm := fun ρ L => by
          rw [evalSub_id_eq]; dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]
        exact ⟨⟨rfl, fun ρ L _ => indCountIdx_evalSub
            (ha ρ L) (hd ρ L) (ha ρ L) (hc ρ L)⟩,
          ⟨rfl, fun ρ L _ => indCountIdx_evalSub
            (ha ρ L) (by simp only [evalSub_add_eq, evalSub_one_eq, hd ρ L]) (ha ρ L) (hc ρ L)⟩⟩)
      (v0W (.ax (.lt cTerm a1)) (by v0m) (by v0m))
      (.andR _ _
        (v0W (.ax (.mem (indCountIdx aTerm dTerm aTerm cTerm) N)) (by v0m) (by v0m))
        (v0W (.ax (.mem (indCountIdx aTerm (.add dTerm .one) aTerm cTerm) N)) (by v0m) (by v0m)))) ?_
  exact v0BExWit dv aTerm dTerm
    (.bEx cv a1
      (.and (.mem (indCountIdx aTerm (.var dv) aTerm (.var cv)) N)
        (.mem (indCountIdx aTerm (.add (.var dv) .one) aTerm (.var cv)) N)))
    inner
    ⟨fun ρ L _ => by
        rw [evalSub_upd1_fresh dv (by dsimp +zetaDelta only [a1, NumTerm.maxVar]; omega), evalSub_id_eq],
      fun sc => by
        set s1 := updateEnv (updateEnv NumTerm.var dv dTerm) cv sc
        set s2 := updateEnv NumTerm.var cf sc
        have ha : ∀ ρ L, evalSub s1 ρ L aTerm = evalSub s2 ρ L aTerm := fun ρ L => by
          rw [evalSub_upd2_fresh_id dv cv (by dsimp +zetaDelta only []; omega)
                (by dsimp +zetaDelta only []; omega),
              evalSub_upd1_fresh cf (by dsimp +zetaDelta only []; omega)]
        have hd : ∀ ρ L, evalSub s1 ρ L (.var dv) = evalSub s2 ρ L dTerm := fun ρ L => by
          rw [evalSub_upd1_fresh cf (t := dTerm) (by dsimp +zetaDelta only []; omega)]
          dsimp only [s1, evalSub, NumTerm.evalLen]
          rw [updateEnv_ne _ _ (show dv ≠ cv by dsimp +zetaDelta only []; omega), updateEnv_same]
        have hc : ∀ ρ L, evalSub s1 ρ L (.var cv) = evalSub s2 ρ L (.var cf) := fun _ _ => by
          dsimp only [s1, s2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
        exact ⟨⟨rfl, fun ρ L _ => indCountIdx_evalSub
            (ha ρ L) (hd ρ L) (ha ρ L) (hc ρ L)⟩,
          ⟨rfl, fun ρ L _ => indCountIdx_evalSub
            (ha ρ L) (by simp only [evalSub_add_eq, evalSub_one_eq, hd ρ L]) (ha ρ L) (hc ρ L)⟩⟩⟩
    (v0W (.ax (.lt dTerm aTerm)) (by v0m) (by v0m))
    (v0W (.ax inner) (by v0m) (by v0m))

private def pigeonholeClimbAtForm (N : Nat) (aTerm dTerm : NumTerm) : SigmaB0Form :=
  let cv := max aTerm.maxVar dTerm.maxVar + 1
  let a1 := NumTerm.add aTerm .one
  .bEx cv a1 (.and (.mem (indCountIdx aTerm dTerm aTerm (.var cv)) N) (.le (.add dTerm .one) (.var cv)))

private theorem pigeonholeClimbAtForm_maxVar (N : Nat) (aTerm dTerm : NumTerm) :
    (pigeonholeClimbAtForm N aTerm dTerm).maxVar ≤ max aTerm.maxVar dTerm.maxVar + 1 := by
  let cv := max aTerm.maxVar dTerm.maxVar + 1; let a1 := NumTerm.add aTerm .one
  change (SigmaB0Form.bEx cv a1
    (.and (.mem (indCountIdx aTerm dTerm aTerm (.var cv)) N)
      (.le (.add dTerm .one) (.var cv)))).maxVar ≤ cv
  have h1 := indCountIdx_maxVar aTerm dTerm aTerm (.var cv)
  have ha1 : a1.maxVar = aTerm.maxVar := by dsimp only [a1, NumTerm.maxVar]; omega
  dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar] at h1 ⊢
  rw [ha1]; dsimp only [cv] at h1 ⊢; omega

private theorem pigeonholeClimbAtForm_shape {D : List SigmaB0Form} (N : Nat) (s₁ s₂ : Nat → NumTerm)
    (a₁ a₂ d₁ d₂ : NumTerm)
    (ha : ∀ ρ L, satArithList D ρ L → evalSub s₁ ρ L a₁ = evalSub s₂ ρ L a₂)
    (hd : ∀ ρ L, satArithList D ρ L → evalSub s₁ ρ L d₁ = evalSub s₂ ρ L d₂) :
    SameArithShapeEnv D s₁ s₂
      (pigeonholeClimbAtForm N a₁ d₁) (pigeonholeClimbAtForm N a₂ d₂) := by
  dsimp only [pigeonholeClimbAtForm]
  let c1 := max a₁.maxVar d₁.maxVar + 1; let c2 := max a₂.maxVar d₂.maxVar + 1
  refine ⟨fun ρ L hD => by simp only [evalSub_add_eq, evalSub_one_eq, ha ρ L hD], fun sc => ?_⟩
  set e1 := updateEnv s₁ c1 sc; set e2 := updateEnv s₂ c2 sc
  have hae : ∀ ρ L, satArithList D ρ L → evalSub e1 ρ L a₁ = evalSub e2 ρ L a₂ := fun ρ L hD => by
    rw [evalSub_upd1_congr s₁ c1 sc a₁ (by dsimp +zetaDelta only []; omega),
        evalSub_upd1_congr s₂ c2 sc a₂ (by dsimp +zetaDelta only []; omega)]; exact ha ρ L hD
  have hde : ∀ ρ L, satArithList D ρ L → evalSub e1 ρ L d₁ = evalSub e2 ρ L d₂ := fun ρ L hD => by
    rw [evalSub_upd1_congr s₁ c1 sc d₁ (by dsimp +zetaDelta only []; omega),
        evalSub_upd1_congr s₂ c2 sc d₂ (by dsimp +zetaDelta only []; omega)]; exact hd ρ L hD
  have hce : ∀ ρ L, evalSub e1 ρ L (.var c1) = evalSub e2 ρ L (.var c2) := fun _ _ => by
    dsimp only [e1, e2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
  exact ⟨⟨rfl, fun ρ L hD => indCountIdx_evalSub
      (hae ρ L hD) (hde ρ L hD) (hae ρ L hD) (hce ρ L)⟩,
    fun ρ L hD => by simp only [evalSub_add_eq, evalSub_one_eq, hde ρ L hD]; rw [hce ρ L]⟩

private def pigeonholePred (N : Nat) (aTerm : NumTerm) : TermPredForm where
  boundVar := aTerm.maxVar + 2
  pred dTerm := .imp (.le dTerm aTerm)
    (.or (isPigeonholeForm N aTerm) (pigeonholeClimbAtForm N aTerm dTerm))
  pred_maxVar dTerm := by
    have h1 := isPigeonholeForm_maxVar N aTerm
    have h2 := pigeonholeClimbAtForm_maxVar N aTerm dTerm
    dsimp only [SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar]; omega
  pred_shape D s₁ s₂ t₁ t₂ hf ht := by
    have ha : ∀ ρ L, satArithList D ρ L → evalSub s₁ ρ L aTerm = evalSub s₂ ρ L aTerm :=
      fun ρ L hD => evalSub_maxVar_ld s₁ s₂ ρ L aTerm fun y hy => hf y (by omega) ρ L hD
    exact sameShape_imp (fun ρ L hD => by rw [ht ρ L hD, ha ρ L hD])
      ⟨isPigeonholeForm_shape N s₁ s₂ aTerm hf,
        pigeonholeClimbAtForm_shape N s₁ s₂ aTerm aTerm t₁ t₂ ha ht⟩

/-- `V⁰` Immerman–Szelepcsényi pigeonhole stabilization: since `1 ≤ N(0, a) ≤ N(1, a) ≤ … ≤ N(a, a) ≤ a`,
there exist `d < a` and `c < a + 1` with `N(d, a, c) ∧ N(d + 1, a, c)`. -/
def v0_immerman_szelepcsenyi_pigeonhole (E R N : Nat) (aTerm sTerm : NumTerm) :
    V0ExtProof [bfsReachForm E R aTerm sTerm, indCountForm R N aTerm, .lt sTerm aTerm]
      [isPigeonholeForm N aTerm] := by
  let a1 := NumTerm.add aTerm .one
  have hind : V0ExtProof [bfsReachForm E R aTerm sTerm, indCountForm R N aTerm, .lt sTerm aTerm]
      [(pigeonholePred N aTerm).pred aTerm] := by
    refine v0IndPred (pigeonholePred N aTerm) _ [] aTerm ?_ ?_
    · refine v0ImpR _ _ ?_
      refine v0Cut1 (.mem (indCountIdx aTerm .zero aTerm .one) N)
        (v0W (v0_indCount_depth_zero E R N aTerm sTerm) (by v0m) (by v0m)) ?_
      refine v0Cut1 (.lt .one a1)
        (v0A1 (.lt sTerm aTerm) (.lt .one a1) rfl rfl fun _ _ h => by
          dsimp only [satArithAtomP, a1, NumTerm.evalLen] at *; omega) ?_
      let cv0 := max aTerm.maxVar NumTerm.zero.maxVar + 1
      refine .orR₂ _ _ (v0BExWit cv0 a1 .one
        (.and (.mem (indCountIdx aTerm .zero aTerm (.var cv0)) N) (.le (.add .zero .one) (.var cv0)))
        (.and (.mem (indCountIdx aTerm .zero aTerm .one) N) (.le (.add .zero .one) .one))
        ⟨⟨rfl, fun ρ L _ => indCountIdx_evalSub
            (by rw [evalSub_upd1_fresh cv0 (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
            rfl
            (by rw [evalSub_upd1_fresh cv0 (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
            (by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)⟩,
          fun _ _ _ => by
            simp only [evalSub_add_eq, evalSub_zero_eq, evalSub_one_eq]
            dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl⟩
        (v0W (.ax (.lt .one a1)) (by v0m) (by v0m))
        (.andR _ _
          (v0W (.ax (.mem (indCountIdx aTerm .zero aTerm .one) N)) (by v0m) (by v0m))
          (v0ATrue (.le (.add .zero .one) .one) rfl (fun _ _ => by simp [satArithAtomP]) List.mem_cons_self)))
    · intro z _
      let zTerm := NumTerm.var z
      let z1 := NumTerm.add zTerm .one
      refine v0ImpR _ _ ?_
      refine v0Cut1 (.lt zTerm aTerm)
        (v0A1 (.le z1 aTerm) (.lt zTerm aTerm) rfl rfl fun _ _ h => by
          dsimp only [satArithAtomP, z1, NumTerm.evalLen] at *; omega) ?_
      refine v0Cut1 (.le zTerm aTerm)
        (v0A1 (.lt zTerm aTerm) (.le zTerm aTerm) rfl rfl fun _ _ h => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega) ?_
      refine v0Cut1 (.lt zTerm a1)
        (v0A1 (.lt zTerm aTerm) (.lt zTerm a1) rfl rfl fun _ _ h => by
          dsimp only [satArithAtomP, a1, NumTerm.evalLen] at *; omega) ?_
      refine v0Cut1 (.le aTerm aTerm)
        (v0ATrue (.le aTerm aTerm) rfl (fun _ _ => Nat.le_refl _) List.mem_cons_self) ?_
      refine v0Cut1 (.or (isPigeonholeForm N aTerm) (pigeonholeClimbAtForm N aTerm zTerm))
        (v0ImpElim (.le zTerm aTerm) _
          (v0W (.ax ((pigeonholePred N aTerm).pred zTerm))
            (by dsimp only [pigeonholePred]; v0m) (by dsimp only [pigeonholePred]; v0m))
          (v0W (.ax (.le zTerm aTerm)) (by v0m) (by v0m))) ?_
      refine .orL _ _ (.orR₁ _ _ (v0W (.ax (isPigeonholeForm N aTerm)) (by v0m) (by v0m))) ?_
      let cvZ := max aTerm.maxVar zTerm.maxVar + 1
      refine ldBExElimBnd cvZ a1
        (.and (.mem (indCountIdx aTerm zTerm aTerm (.var cvZ)) N) (.le z1 (.var cvZ)))
        (max z cvZ)
        (fun c => .and (.mem (indCountIdx aTerm zTerm aTerm (.var c)) N) (.le z1 (.var c)))
        (fun c _ => ⟨⟨rfl, fun ρ L _ => indCountIdx_evalSub
            (by rw [evalSub_upd1_fresh cvZ (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
            (by rw [evalSub_upd1_fresh cvZ (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
            (by rw [evalSub_upd1_fresh cvZ (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
            (by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)⟩,
          fun _ _ _ => by
            simp only [z1, zTerm, evalSub_add_eq, evalSub_one_eq]; dsimp only [evalSub, NumTerm.evalLen]
            rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [NumTerm.maxVar]; omega), updateEnv_same]; rfl⟩)
        fun c hc => v0SwapL _ _ (v0AndL _ _ ?_)
      refine v0Cut1 (indCountMonoAtForm R N aTerm zTerm aTerm)
        (v0W (v0_indCount_mono_ex E R N aTerm sTerm zTerm aTerm) (by v0m) (by v0m)) ?_
      refine v0_indCount_mono_elim R N aTerm zTerm aTerm c fun c1v c2v _ _ => ?_
      refine v0Cut1 (.eq (.var c) (.var c1v))
        (v0W (v0_indCount_det R N aTerm zTerm aTerm (.var c) (.var c1v)) (by v0m) (by v0m)) ?_
      refine v0Cut1 (.or (.lt (.var c1v) (.var c2v)) (.eq (.var c1v) (.var c2v)))
        (v0W (v0A1Or (.le (.var c1v) (.var c2v)) (.lt (.var c1v) (.var c2v)) (.eq (.var c1v) (.var c2v))
          rfl rfl rfl fun _ _ h => by dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega) (by v0m) (by v0m)) ?_
      refine .orL _ _ ?_ ?_
      · refine v0Cut1 (.le (.add z1 .one) (.var c2v))
          (v0A3 (.le z1 (.var c)) (.eq (.var c) (.var c1v)) (.lt (.var c1v) (.var c2v))
            (.le (.add z1 .one) (.var c2v)) rfl rfl rfl rfl
            fun _ _ h1 h2 h3 => by dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega) ?_
        let cvZ1 := max aTerm.maxVar z1.maxVar + 1
        exact .orR₂ _ _ (v0BExWit cvZ1 a1 (.var c2v)
          (.and (.mem (indCountIdx aTerm z1 aTerm (.var cvZ1)) N) (.le (.add z1 .one) (.var cvZ1)))
          (.and (.mem (indCountIdx aTerm z1 aTerm (.var c2v)) N) (.le (.add z1 .one) (.var c2v)))
          ⟨⟨rfl, fun ρ L _ => indCountIdx_evalSub
              (by rw [evalSub_upd1_fresh cvZ1 (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
              (by rw [evalSub_upd1_fresh cvZ1 (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
              (by rw [evalSub_upd1_fresh cvZ1 (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
              (by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)⟩,
            fun ρ L _ => by
              simp only [evalSub_add_eq, evalSub_one_eq]
              rw [evalSub_upd1_fresh cvZ1 (t := z1) (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
              dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl⟩
          (v0W (.ax (.lt (.var c2v) a1)) (by v0m) (by v0m))
          (.andR _ _
            (v0W (.ax (.mem (indCountIdx aTerm z1 aTerm (.var c2v)) N)) (by v0m) (by v0m))
            (v0W (.ax (.le (.add z1 .one) (.var c2v))) (by v0m) (by v0m))))
      · refine v0Cut1 (.mem (indCountIdx aTerm z1 aTerm (.var c1v)) N)
          (v0MemTransfer N (indCountIdx aTerm z1 aTerm (.var c2v)) (indCountIdx aTerm z1 aTerm (.var c1v))
            (v0A1 (.eq (.var c1v) (.var c2v))
              (.eq (indCountIdx aTerm z1 aTerm (.var c2v)) (indCountIdx aTerm z1 aTerm (.var c1v)))
              rfl rfl fun _ _ h => by dsimp only [satArithAtomP, indCountIdx, NumTerm.evalLen] at *; rw [h])
            (v0W (.ax (.mem (indCountIdx aTerm z1 aTerm (.var c2v)) N)) (by v0m) (by v0m))) ?_
        exact .orR₁ _ _ (v0W (v0_pigeonhole_wit N aTerm zTerm (.var c1v)) (by v0m) (by v0m))
  refine v0Cut1 (.or (isPigeonholeForm N aTerm) (pigeonholeClimbAtForm N aTerm aTerm))
    (v0ImpElim (.le aTerm aTerm) _
      (v0W hind (by v0m) (by dsimp only [pigeonholePred]; v0m))
      (v0ATrue (.le aTerm aTerm) rfl (fun _ _ => Nat.le_refl _) List.mem_cons_self)) ?_
  refine .orL _ _ (v0W (.ax (isPigeonholeForm N aTerm)) (by v0m) (by v0m)) ?_
  let cvA := max aTerm.maxVar aTerm.maxVar + 1
  exact ldBExElimBnd cvA a1
    (.and (.mem (indCountIdx aTerm aTerm aTerm (.var cvA)) N) (.le a1 (.var cvA))) cvA
    (fun c => .and (.mem (indCountIdx aTerm aTerm aTerm (.var c)) N) (.le a1 (.var c)))
    (fun c _ => ⟨⟨rfl, fun ρ L _ => indCountIdx_evalSub
        (by rw [evalSub_upd1_fresh cvA (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
        (by rw [evalSub_upd1_fresh cvA (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
        (by rw [evalSub_upd1_fresh cvA (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
        (by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)⟩,
      fun ρ L _ => by
        simp only [a1, evalSub_add_eq, evalSub_one_eq]
        rw [evalSub_upd1_fresh cvA (t := aTerm) (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
        dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl⟩)
    fun c _ => v0SwapL _ _ (v0AndL _ _
      (v0ABot2 (.lt (.var c) a1) (.le a1 (.var c)) rfl rfl
        fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega))

private def bfsMonoLePred (R : Nat) (aTerm d1Term vTerm : NumTerm) : TermPredForm where
  boundVar := max aTerm.maxVar (max d1Term.maxVar vTerm.maxVar)
  pred d2Term := .imp (.le d2Term aTerm) (.imp (.le d1Term d2Term) (.mem (bfsReachIdx aTerm d2Term vTerm) R))
  pred_maxVar d2Term := by
    have h := bfsReachIdx_maxVar aTerm d2Term vTerm
    dsimp only [SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar] at h ⊢; omega
  pred_shape D s₁ s₂ t₁ t₂ hf ht := by
    have ha : ∀ ρ L, satArithList D ρ L → evalSub s₁ ρ L aTerm = evalSub s₂ ρ L aTerm :=
      fun ρ L hD => evalSub_maxVar_ld s₁ s₂ ρ L aTerm fun y hy => hf y (by omega) ρ L hD
    have hd1 : ∀ ρ L, satArithList D ρ L → evalSub s₁ ρ L d1Term = evalSub s₂ ρ L d1Term :=
      fun ρ L hD => evalSub_maxVar_ld s₁ s₂ ρ L d1Term fun y hy => hf y (by omega) ρ L hD
    have hv : ∀ ρ L, satArithList D ρ L → evalSub s₁ ρ L vTerm = evalSub s₂ ρ L vTerm :=
      fun ρ L hD => evalSub_maxVar_ld s₁ s₂ ρ L vTerm fun y hy => hf y (by omega) ρ L hD
    exact sameShape_imp (fun ρ L hD => by rw [ht ρ L hD, ha ρ L hD])
      (sameShape_imp (fun ρ L hD => by rw [hd1 ρ L hD, ht ρ L hD])
        ⟨rfl, fun ρ L hD => bfsReachIdx_evalSub (ha ρ L hD) (ht ρ L hD) (hv ρ L hD)⟩)

/-- Multi-step depth monotonicity of BFS reachability in `V⁰`:
`d₁ ≤ d₂ ≤ a ∧ R(d₁, v) → R(d₂, v)` for `v < a`. -/
def v0_bfsReach_mono_le (E R : Nat) (aTerm sTerm d1Term d2Term vTerm : NumTerm) :
    V0ExtProof [bfsReachForm E R aTerm sTerm, .le d1Term d2Term, .le d2Term aTerm, .lt vTerm aTerm,
      .mem (bfsReachIdx aTerm d1Term vTerm) R]
      [.mem (bfsReachIdx aTerm d2Term vTerm) R] := by
  have hind : V0ExtProof [bfsReachForm E R aTerm sTerm, .lt vTerm aTerm,
      .mem (bfsReachIdx aTerm d1Term vTerm) R]
      [(bfsMonoLePred R aTerm d1Term vTerm).pred d2Term] := by
    refine v0IndPred (bfsMonoLePred R aTerm d1Term vTerm) _ [] d2Term ?_ ?_
    · refine v0ImpR _ _ (v0ImpR _ _ ?_)
      exact v0MemTransfer R (bfsReachIdx aTerm d1Term vTerm) (bfsReachIdx aTerm .zero vTerm)
        (v0A1 (.le d1Term .zero)
          (.eq (bfsReachIdx aTerm d1Term vTerm) (bfsReachIdx aTerm .zero vTerm)) rfl rfl
          fun _ _ h => by
            dsimp only [satArithAtomP, bfsReachIdx, NumTerm.evalLen] at *
            rw [Nat.eq_zero_of_le_zero h, Nat.zero_mul])
        (v0W (.ax (.mem (bfsReachIdx aTerm d1Term vTerm) R)) (by v0m) (by v0m))
    · intro z _
      let zTerm := NumTerm.var z
      let z1 := NumTerm.add zTerm .one
      refine v0ImpR _ _ (v0ImpR _ _ ?_)
      refine v0Cut1 (.lt zTerm aTerm)
        (v0A1 (.le z1 aTerm) (.lt zTerm aTerm) rfl rfl fun _ _ h => by
          dsimp only [satArithAtomP, z1, NumTerm.evalLen] at *; omega) ?_
      refine v0Cut1 (.le zTerm aTerm)
        (v0A1 (.lt zTerm aTerm) (.le zTerm aTerm) rfl rfl fun _ _ h => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega) ?_
      refine v0Cut1 (.or (.le d1Term zTerm) (.eq d1Term z1))
        (v0W (v0A1Or (.le d1Term z1) (.le d1Term zTerm) (.eq d1Term z1) rfl rfl rfl
          fun _ _ h => by dsimp only [satArithAtomP, z1, NumTerm.evalLen] at *; omega) (by v0m) (by v0m)) ?_
      refine .orL _ _ ?_ ?_
      · refine v0Cut1 (.mem (bfsReachIdx aTerm zTerm vTerm) R)
          (v0ImpElim (.le d1Term zTerm) _
            (v0ImpElim (.le zTerm aTerm) _
              (v0W (.ax ((bfsMonoLePred R aTerm d1Term vTerm).pred zTerm))
                (by dsimp only [bfsMonoLePred]; v0m) (by dsimp only [bfsMonoLePred]; v0m))
              (v0W (.ax (.le zTerm aTerm)) (by v0m) (by v0m)))
            (v0W (.ax (.le d1Term zTerm)) (by v0m) (by v0m))) ?_
        exact v0W (v0_bfsReach_mono_step E R aTerm sTerm zTerm vTerm) (by v0m) (by v0m)
      · exact v0MemTransfer R (bfsReachIdx aTerm d1Term vTerm) (bfsReachIdx aTerm z1 vTerm)
          (v0A1 (.eq d1Term z1)
            (.eq (bfsReachIdx aTerm d1Term vTerm) (bfsReachIdx aTerm z1 vTerm)) rfl rfl
            fun _ _ h => by dsimp only [satArithAtomP, bfsReachIdx, NumTerm.evalLen] at *; rw [h])
          (v0W (.ax (.mem (bfsReachIdx aTerm d1Term vTerm) R)) (by v0m) (by v0m))
  exact v0ImpElim (.le d1Term d2Term) _
    (v0ImpElim (.le d2Term aTerm) _
      (v0W hind (by v0m) (by dsimp only [bfsMonoLePred]; v0m))
      (v0W (.ax (.le d2Term aTerm)) (by v0m) (by v0m)))
    (v0W (.ax (.le d1Term d2Term)) (by v0m) (by v0m))

private def bfsCollapseAtForm (R : Nat) (aTerm d0Term kTerm : NumTerm) : SigmaB0Form :=
  let uv := max aTerm.maxVar (max d0Term.maxVar kTerm.maxVar) + 1
  .bAll uv aTerm
    (.imp (.mem (bfsReachIdx aTerm kTerm (.var uv)) R)
      (.mem (bfsReachIdx aTerm d0Term (.var uv)) R))

private theorem bfsCollapseAtForm_maxVar (R : Nat) (aTerm d0Term kTerm : NumTerm) :
    (bfsCollapseAtForm R aTerm d0Term kTerm).maxVar ≤
      max aTerm.maxVar (max d0Term.maxVar kTerm.maxVar) + 1 := by
  let uv := max aTerm.maxVar (max d0Term.maxVar kTerm.maxVar) + 1
  change (SigmaB0Form.bAll uv aTerm
    (.imp (.mem (bfsReachIdx aTerm kTerm (.var uv)) R)
      (.mem (bfsReachIdx aTerm d0Term (.var uv)) R))).maxVar ≤ uv
  have h1 := bfsReachIdx_maxVar aTerm kTerm (.var uv)
  have h2 := bfsReachIdx_maxVar aTerm d0Term (.var uv)
  dsimp only [SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar] at h1 h2 ⊢
  dsimp only [uv] at h1 h2 ⊢; omega

private theorem bfsCollapseAtForm_shape {D : List SigmaB0Form} (R : Nat) (s₁ s₂ : Nat → NumTerm)
    (a₁ a₂ d₁ d₂ k₁ k₂ : NumTerm)
    (ha : ∀ ρ L, satArithList D ρ L → evalSub s₁ ρ L a₁ = evalSub s₂ ρ L a₂)
    (hd : ∀ ρ L, satArithList D ρ L → evalSub s₁ ρ L d₁ = evalSub s₂ ρ L d₂)
    (hk : ∀ ρ L, satArithList D ρ L → evalSub s₁ ρ L k₁ = evalSub s₂ ρ L k₂) :
    SameArithShapeEnv D s₁ s₂
      (bfsCollapseAtForm R a₁ d₁ k₁) (bfsCollapseAtForm R a₂ d₂ k₂) := by
  dsimp only [bfsCollapseAtForm]
  let u1 := max a₁.maxVar (max d₁.maxVar k₁.maxVar) + 1
  let u2 := max a₂.maxVar (max d₂.maxVar k₂.maxVar) + 1
  refine ⟨ha, fun su => ?_⟩
  set e1 := updateEnv s₁ u1 su; set e2 := updateEnv s₂ u2 su
  have hae : ∀ ρ L, satArithList D ρ L → evalSub e1 ρ L a₁ = evalSub e2 ρ L a₂ := fun ρ L hD => by
    rw [evalSub_upd1_congr s₁ u1 su a₁ (by dsimp +zetaDelta only []; omega),
        evalSub_upd1_congr s₂ u2 su a₂ (by dsimp +zetaDelta only []; omega)]; exact ha ρ L hD
  have hde : ∀ ρ L, satArithList D ρ L → evalSub e1 ρ L d₁ = evalSub e2 ρ L d₂ := fun ρ L hD => by
    rw [evalSub_upd1_congr s₁ u1 su d₁ (by dsimp +zetaDelta only []; omega),
        evalSub_upd1_congr s₂ u2 su d₂ (by dsimp +zetaDelta only []; omega)]; exact hd ρ L hD
  have hke : ∀ ρ L, satArithList D ρ L → evalSub e1 ρ L k₁ = evalSub e2 ρ L k₂ := fun ρ L hD => by
    rw [evalSub_upd1_congr s₁ u1 su k₁ (by dsimp +zetaDelta only []; omega),
        evalSub_upd1_congr s₂ u2 su k₂ (by dsimp +zetaDelta only []; omega)]; exact hk ρ L hD
  have hue : ∀ ρ L, evalSub e1 ρ L (.var u1) = evalSub e2 ρ L (.var u2) := fun _ _ => by
    dsimp only [e1, e2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
  exact sameShape_imp
    ⟨rfl, fun ρ L hD => bfsReachIdx_evalSub (hae ρ L hD) (hke ρ L hD) (hue ρ L)⟩
    ⟨rfl, fun ρ L hD => bfsReachIdx_evalSub (hae ρ L hD) (hde ρ L hD) (hue ρ L)⟩

private def v0_bfsCollapseAt_use (R : Nat) (aTerm d0Term kTerm uTerm : NumTerm) :
    V0ExtProof [bfsCollapseAtForm R aTerm d0Term kTerm, .lt uTerm aTerm,
      .mem (bfsReachIdx aTerm kTerm uTerm) R]
      [.mem (bfsReachIdx aTerm d0Term uTerm) R] := by
  let uv := max aTerm.maxVar (max d0Term.maxVar kTerm.maxVar) + 1
  let goal := SigmaB0Form.imp (.mem (bfsReachIdx aTerm kTerm uTerm) R)
    (.mem (bfsReachIdx aTerm d0Term uTerm) R)
  exact v0BAllUse uv aTerm uTerm
    (.imp (.mem (bfsReachIdx aTerm kTerm (.var uv)) R) (.mem (bfsReachIdx aTerm d0Term (.var uv)) R))
    goal
    (by
      set s1 := updateEnv NumTerm.var uv uTerm
      have ha : ∀ ρ L, evalSub s1 ρ L aTerm = evalSub NumTerm.var ρ L aTerm := fun ρ L => by
        rw [evalSub_upd1_fresh uv (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
      have hd : ∀ ρ L, evalSub s1 ρ L d0Term = evalSub NumTerm.var ρ L d0Term := fun ρ L => by
        rw [evalSub_upd1_fresh uv (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
      have hk : ∀ ρ L, evalSub s1 ρ L kTerm = evalSub NumTerm.var ρ L kTerm := fun ρ L => by
        rw [evalSub_upd1_fresh uv (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
      have hu : ∀ ρ L, evalSub s1 ρ L (.var uv) = evalSub NumTerm.var ρ L uTerm := fun ρ L => by
        rw [evalSub_id_eq]; dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]
      exact sameShape_imp
        ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha ρ L) (hk ρ L) (hu ρ L)⟩
        ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha ρ L) (hd ρ L) (hu ρ L)⟩)
    (v0W (.ax (.lt uTerm aTerm)) (by v0m) (by v0m))
    (v0ImpElim (.mem (bfsReachIdx aTerm kTerm uTerm) R) _
      (v0W (.ax goal) (by v0m) (by v0m))
      (v0W (.ax (.mem (bfsReachIdx aTerm kTerm uTerm) R)) (by v0m) (by v0m)))

private def bfsCollapsePred (R : Nat) (aTerm d0Term : NumTerm) : TermPredForm where
  boundVar := max aTerm.maxVar d0Term.maxVar + 1
  pred kTerm := .imp (.le kTerm aTerm) (.imp (.le d0Term kTerm) (bfsCollapseAtForm R aTerm d0Term kTerm))
  pred_maxVar kTerm := by
    have h := bfsCollapseAtForm_maxVar R aTerm d0Term kTerm
    dsimp only [SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar]; omega
  pred_shape D s₁ s₂ t₁ t₂ hf ht := by
    have ha : ∀ ρ L, satArithList D ρ L → evalSub s₁ ρ L aTerm = evalSub s₂ ρ L aTerm :=
      fun ρ L hD => evalSub_maxVar_ld s₁ s₂ ρ L aTerm fun y hy => hf y (by omega) ρ L hD
    have hd : ∀ ρ L, satArithList D ρ L → evalSub s₁ ρ L d0Term = evalSub s₂ ρ L d0Term :=
      fun ρ L hD => evalSub_maxVar_ld s₁ s₂ ρ L d0Term fun y hy => hf y (by omega) ρ L hD
    exact sameShape_imp (fun ρ L hD => by rw [ht ρ L hD, ha ρ L hD])
      (sameShape_imp (fun ρ L hD => by rw [hd ρ L hD, ht ρ L hD])
        (bfsCollapseAtForm_shape R s₁ s₂ aTerm aTerm d0Term d0Term t₁ t₂ ha hd ht))

private def v0_bfsReach_collapse_above (E R : Nat) (aTerm sTerm d0Term kTerm uTerm : NumTerm) :
    V0ExtProof [bfsReachForm E R aTerm sTerm, .lt d0Term aTerm,
      bfsPrefixSubForm R aTerm d0Term aTerm, .le d0Term kTerm, .le kTerm aTerm, .lt uTerm aTerm,
      .mem (bfsReachIdx aTerm kTerm uTerm) R]
      [.mem (bfsReachIdx aTerm d0Term uTerm) R] := by
  have hind : V0ExtProof [bfsReachForm E R aTerm sTerm, .lt d0Term aTerm,
      bfsPrefixSubForm R aTerm d0Term aTerm]
      [(bfsCollapsePred R aTerm d0Term).pred kTerm] := by
    refine v0IndPred (bfsCollapsePred R aTerm d0Term) _ [] kTerm ?_ ?_
    · refine v0ImpR _ _ (v0ImpR _ _ ?_)
      let uv0 := max aTerm.maxVar (max d0Term.maxVar NumTerm.zero.maxVar) + 1
      refine ldBAllIntroBnd uv0 aTerm
        (.imp (.mem (bfsReachIdx aTerm .zero (.var uv0)) R)
          (.mem (bfsReachIdx aTerm d0Term (.var uv0)) R))
        uv0
        (fun v => .imp (.mem (bfsReachIdx aTerm .zero (.var v)) R)
          (.mem (bfsReachIdx aTerm d0Term (.var v)) R))
        (fun v _ => by
          set s1 := updateEnv NumTerm.var uv0 (.var v)
          have ha : ∀ ρ L, evalSub s1 ρ L aTerm = evalSub NumTerm.var ρ L aTerm := fun ρ L => by
            rw [evalSub_upd1_fresh uv0 (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
          have hd : ∀ ρ L, evalSub s1 ρ L d0Term = evalSub NumTerm.var ρ L d0Term := fun ρ L => by
            rw [evalSub_upd1_fresh uv0 (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
          have hv : ∀ ρ L, evalSub s1 ρ L (.var uv0) = evalSub NumTerm.var ρ L (.var v) := fun _ _ => by
            dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl
          exact sameShape_imp
            ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha ρ L) rfl (hv ρ L)⟩
            ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha ρ L) (hd ρ L) (hv ρ L)⟩)
        fun v _ => v0ImpR _ _ ?_
      exact v0MemTransfer R (bfsReachIdx aTerm .zero (.var v)) (bfsReachIdx aTerm d0Term (.var v))
        (v0A1 (.le d0Term .zero)
          (.eq (bfsReachIdx aTerm .zero (.var v)) (bfsReachIdx aTerm d0Term (.var v))) rfl rfl
          fun _ _ h => by
            dsimp only [satArithAtomP, bfsReachIdx, NumTerm.evalLen] at *
            rw [Nat.eq_zero_of_le_zero h])
        (v0W (.ax (.mem (bfsReachIdx aTerm .zero (.var v)) R)) (by v0m) (by v0m))
    · intro z _
      let zTerm := NumTerm.var z
      let z1 := NumTerm.add zTerm .one
      refine v0ImpR _ _ (v0ImpR _ _ ?_)
      refine v0Cut1 (.lt zTerm aTerm)
        (v0A1 (.le z1 aTerm) (.lt zTerm aTerm) rfl rfl fun _ _ h => by
          dsimp only [satArithAtomP, z1, NumTerm.evalLen] at *; omega) ?_
      refine v0Cut1 (.le zTerm aTerm)
        (v0A1 (.lt zTerm aTerm) (.le zTerm aTerm) rfl rfl fun _ _ h => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega) ?_
      refine v0Cut1 (.or (.le d0Term zTerm) (.eq d0Term z1))
        (v0W (v0A1Or (.le d0Term z1) (.le d0Term zTerm) (.eq d0Term z1) rfl rfl rfl
          fun _ _ h => by dsimp only [satArithAtomP, z1, NumTerm.evalLen] at *; omega) (by v0m) (by v0m)) ?_
      let uvZ1 := max aTerm.maxVar (max d0Term.maxVar z1.maxVar) + 1
      have hIntro : ∀ {Γ' : List SigmaB0Form},
          (∀ v : Nat, max z uvZ1 < v →
            V0ExtProof (.mem (bfsReachIdx aTerm z1 (.var v)) R :: .lt (.var v) aTerm :: Γ')
              [.mem (bfsReachIdx aTerm d0Term (.var v)) R]) →
          V0ExtProof Γ' [bfsCollapseAtForm R aTerm d0Term z1] := fun hbody =>
        ldBAllIntroBnd uvZ1 aTerm
          (.imp (.mem (bfsReachIdx aTerm z1 (.var uvZ1)) R)
            (.mem (bfsReachIdx aTerm d0Term (.var uvZ1)) R))
          (max z uvZ1)
          (fun v => .imp (.mem (bfsReachIdx aTerm z1 (.var v)) R)
            (.mem (bfsReachIdx aTerm d0Term (.var v)) R))
          (fun v _ => by
            set s1 := updateEnv NumTerm.var uvZ1 (.var v)
            have ha : ∀ ρ L, evalSub s1 ρ L aTerm = evalSub NumTerm.var ρ L aTerm := fun ρ L => by
              rw [evalSub_upd1_fresh uvZ1 (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
            have hd : ∀ ρ L, evalSub s1 ρ L d0Term = evalSub NumTerm.var ρ L d0Term := fun ρ L => by
              rw [evalSub_upd1_fresh uvZ1 (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
            have hz' : ∀ ρ L, evalSub s1 ρ L z1 = evalSub NumTerm.var ρ L z1 := fun ρ L => by
              rw [evalSub_upd1_fresh uvZ1 (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
            have hv : ∀ ρ L, evalSub s1 ρ L (.var uvZ1) = evalSub NumTerm.var ρ L (.var v) := fun _ _ => by
              dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl
            exact sameShape_imp
              ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha ρ L) (hz' ρ L) (hv ρ L)⟩
              ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha ρ L) (hd ρ L) (hv ρ L)⟩)
          fun v hv => v0ImpR _ _ (hbody v hv)
      refine .orL _ _ ?_ ?_
      · refine v0Cut1 (bfsCollapseAtForm R aTerm d0Term zTerm)
          (v0ImpElim (.le d0Term zTerm) _
            (v0ImpElim (.le zTerm aTerm) _
              (v0W (.ax ((bfsCollapsePred R aTerm d0Term).pred zTerm))
                (by dsimp only [bfsCollapsePred]; v0m) (by dsimp only [bfsCollapsePred]; v0m))
              (v0W (.ax (.le zTerm aTerm)) (by v0m) (by v0m)))
            (v0W (.ax (.le d0Term zTerm)) (by v0m) (by v0m))) ?_
        refine hIntro fun v hv => ?_
        let wV := v + 1
        let stepRhs := SigmaB0Form.or (.mem (bfsReachIdx aTerm zTerm (.var v)) R)
          (.bEx wV aTerm (.and (.mem (bfsReachIdx aTerm zTerm (.var wV)) R)
            (.mem (bfsReachIdx aTerm (.var wV) (.var v)) E)))
        refine v0Cut1 stepRhs
          (ldIffMP _ _ (v0W (v0_bfsReach_step E R aTerm sTerm zTerm (.var v) wV
              (by dsimp +zetaDelta only [NumTerm.maxVar] at hv ⊢; omega)) (by v0m) (by v0m))
            (v0W (.ax (.mem (bfsReachIdx aTerm z1 (.var v)) R)) (by v0m) (by v0m))) ?_
        refine .orL _ _ ?_ ?_
        · exact v0W (v0_bfsCollapseAt_use R aTerm d0Term zTerm (.var v)) (by v0m) (by v0m)
        · refine ldBExElimBnd wV aTerm _ wV
            (fun w => .and (.mem (bfsReachIdx aTerm zTerm (.var w)) R)
              (.mem (bfsReachIdx aTerm (.var w) (.var v)) E))
            (fun w _ => ⟨⟨rfl, fun ρ L _ => bfsReachIdx_evalSub
                (by rw [evalSub_upd1_fresh wV (by dsimp +zetaDelta only [] at hv ⊢; omega), evalSub_id_eq])
                (by rw [evalSub_upd1_fresh wV (by dsimp +zetaDelta only [NumTerm.maxVar] at hv ⊢; omega),
                        evalSub_id_eq])
                (by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)⟩,
              ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub
                (by rw [evalSub_upd1_fresh wV (by dsimp +zetaDelta only [] at hv ⊢; omega), evalSub_id_eq])
                (by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)
                (by
                  dsimp only [evalSub, NumTerm.evalLen]
                  rw [updateEnv_ne _ _ (show v ≠ wV by dsimp +zetaDelta only []; omega)]; rfl)⟩⟩)
            fun w _ => v0SwapL _ _ (v0AndL _ _ ?_)
          refine v0Cut1 (.mem (bfsReachIdx aTerm d0Term (.var w)) R)
            (v0W (v0_bfsCollapseAt_use R aTerm d0Term zTerm (.var w)) (by v0m) (by v0m)) ?_
          refine v0Cut1 (.mem (bfsReachIdx aTerm (.add d0Term .one) (.var v)) R)
            (v0W (v0_bfsReach_edge_step E R aTerm sTerm d0Term (.var w) (.var v)) (by v0m) (by v0m)) ?_
          exact v0W (v0_bfsPrefixSub_use R aTerm d0Term aTerm (.var v)) (by v0m) (by v0m)
      · refine hIntro fun v _ => ?_
        exact v0MemTransfer R (bfsReachIdx aTerm z1 (.var v)) (bfsReachIdx aTerm d0Term (.var v))
          (v0A1 (.eq d0Term z1)
            (.eq (bfsReachIdx aTerm z1 (.var v)) (bfsReachIdx aTerm d0Term (.var v))) rfl rfl
            fun _ _ h => by dsimp only [satArithAtomP, bfsReachIdx, NumTerm.evalLen] at *; rw [h])
          (v0W (.ax (.mem (bfsReachIdx aTerm z1 (.var v)) R)) (by v0m) (by v0m))
  refine v0Cut1 (bfsCollapseAtForm R aTerm d0Term kTerm)
    (v0ImpElim (.le d0Term kTerm) _
      (v0ImpElim (.le kTerm aTerm) _
        (v0W hind (by v0m) (by dsimp only [bfsCollapsePred]; v0m))
        (v0W (.ax (.le kTerm aTerm)) (by v0m) (by v0m)))
      (v0W (.ax (.le d0Term kTerm)) (by v0m) (by v0m))) ?_
  exact v0W (v0_bfsCollapseAt_use R aTerm d0Term kTerm uTerm) (by v0m) (by v0m)

/-- `V⁰` Immerman–Szelepcsényi fixed-point edge closure at depth `a`:
`R(a, u) ∧ E(u, v) → R(a, v)` for all `u, v < a` whenever `sTerm < aTerm`. -/
def v0_bfsReach_fixedPoint (E R N : Nat) (aTerm sTerm uTerm vTerm : NumTerm) :
    V0ExtProof [bfsReachForm E R aTerm sTerm, indCountForm R N aTerm, .lt sTerm aTerm,
      .lt uTerm aTerm, .lt vTerm aTerm,
      .mem (bfsReachIdx aTerm aTerm uTerm) R, .mem (bfsReachIdx aTerm uTerm vTerm) E]
      [.mem (bfsReachIdx aTerm aTerm vTerm) R] := by
  let a1 := NumTerm.add aTerm .one
  let dv := aTerm.maxVar + 1; let cv := dv + 1
  let bnd := max cv (max sTerm.maxVar (max uTerm.maxVar vTerm.maxVar))
  refine v0Cut1 (isPigeonholeForm N aTerm)
    (v0W (v0_immerman_szelepcsenyi_pigeonhole E R N aTerm sTerm) (by v0m) (by v0m)) ?_
  refine ldBExElimBnd dv aTerm _ bnd
    (fun d0 => .bEx cv a1
      (.and (.mem (indCountIdx aTerm (.var d0) aTerm (.var cv)) N)
        (.mem (indCountIdx aTerm (.add (.var d0) .one) aTerm (.var cv)) N)))
    (fun d0 hd0 => ⟨fun ρ L _ => by
        simp only [a1, evalSub_add_eq, evalSub_one_eq,
          evalSub_upd1_fresh dv (t := aTerm) (by dsimp +zetaDelta only []; omega) (.var d0) ρ L, evalSub_id_eq],
      fun sc => by
        set s1 := updateEnv (updateEnv NumTerm.var dv (.var d0)) cv sc
        set s2 := updateEnv NumTerm.var cv sc
        have ha : ∀ ρ L, evalSub s1 ρ L aTerm = evalSub s2 ρ L aTerm := fun ρ L => by
          rw [evalSub_upd2_fresh_id dv cv (by dsimp +zetaDelta only []; omega)
                (by dsimp +zetaDelta only []; omega),
              evalSub_upd1_fresh cv (by dsimp +zetaDelta only []; omega)]
        have hd : ∀ ρ L, evalSub s1 ρ L (.var dv) = evalSub s2 ρ L (.var d0) := fun _ _ => by
          dsimp only [s1, s2, evalSub, NumTerm.evalLen]
          rw [updateEnv_ne _ _ (show dv ≠ cv by dsimp +zetaDelta only []; omega), updateEnv_same,
              updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd0 ⊢; omega)]
        have hc : ∀ ρ L, evalSub s1 ρ L (.var cv) = evalSub s2 ρ L (.var cv) := fun _ _ => by
          dsimp only [s1, s2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
        exact ⟨⟨rfl, fun ρ L _ => indCountIdx_evalSub
            (ha ρ L) (hd ρ L) (ha ρ L) (hc ρ L)⟩,
          ⟨rfl, fun ρ L _ => indCountIdx_evalSub
            (ha ρ L) (by simp only [evalSub_add_eq, evalSub_one_eq]; rw [hd ρ L]) (ha ρ L) (hc ρ L)⟩⟩⟩)
    fun d0 hd0 => v0SwapL _ _ ?_
  refine ldBExElimBnd cv a1 _ d0
    (fun c0 => .and (.mem (indCountIdx aTerm (.var d0) aTerm (.var c0)) N)
      (.mem (indCountIdx aTerm (.add (.var d0) .one) aTerm (.var c0)) N))
    (fun c0 _ => by
      set s1 := updateEnv NumTerm.var cv (.var c0)
      have ha : ∀ ρ L, evalSub s1 ρ L aTerm = evalSub NumTerm.var ρ L aTerm := fun ρ L => by
        rw [evalSub_upd1_fresh cv (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
      have hd : ∀ ρ L, evalSub s1 ρ L (.var d0) = evalSub NumTerm.var ρ L (.var d0) := fun _ _ => by
        dsimp only [s1, evalSub, NumTerm.evalLen]
        rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd0 ⊢; omega)]; rfl
      have hc : ∀ ρ L, evalSub s1 ρ L (.var cv) = evalSub NumTerm.var ρ L (.var c0) := fun _ _ => by
        dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl
      exact ⟨⟨rfl, fun ρ L _ => indCountIdx_evalSub
          (ha ρ L) (hd ρ L) (ha ρ L) (hc ρ L)⟩,
        ⟨rfl, fun ρ L _ => indCountIdx_evalSub
          (ha ρ L) (by simp only [evalSub_add_eq, evalSub_one_eq, hd ρ L]) (ha ρ L) (hc ρ L)⟩⟩)
    fun c0 hc0 => v0SwapL _ _ (v0AndL _ _ ?_)
  let d0T := NumTerm.var d0; let d0S := NumTerm.add d0T .one; let c0T := NumTerm.var c0
  refine v0Cut1 (.le aTerm aTerm)
    (v0ATrue (.le aTerm aTerm) rfl (fun _ _ => Nat.le_refl _) List.mem_cons_self) ?_
  refine v0Cut1 (.lt d0T a1)
    (v0A1 (.lt d0T aTerm) (.lt d0T a1) rfl rfl fun _ _ h => by
      dsimp only [satArithAtomP, a1, NumTerm.evalLen] at *; omega) ?_
  refine v0Cut1 (.lt d0S a1)
    (v0A1 (.lt d0T aTerm) (.lt d0S a1) rfl rfl fun _ _ h => by
      dsimp only [satArithAtomP, d0S, a1, NumTerm.evalLen] at *; omega) ?_
  refine v0Cut1 (indCountMonoAtForm R N aTerm d0T aTerm)
    (v0W (v0_indCount_mono_ex E R N aTerm sTerm d0T aTerm) (by v0m) (by v0m)) ?_
  refine v0_indCount_mono_elim R N aTerm d0T aTerm c0 fun c1v c2v _ _ => ?_
  refine v0Cut1 (.eq (.var c1v) c0T)
    (v0W (v0_indCount_det R N aTerm d0T aTerm (.var c1v) c0T) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.eq (.var c2v) c0T)
    (v0W (v0_indCount_det R N aTerm d0S aTerm (.var c2v) c0T) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.eq (.var c1v) (.var c2v))
    (v0A2 (.eq (.var c1v) c0T) (.eq (.var c2v) c0T) (.eq (.var c1v) (.var c2v)) rfl rfl rfl
      fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega) ?_
  refine v0Cut1 (bfsPrefixSubForm R aTerm d0T aTerm)
    (v0ImpElim (.eq (.var c1v) (.var c2v)) _
      (v0W (.ax (.imp (.eq (.var c1v) (.var c2v)) (bfsPrefixSubForm R aTerm d0T aTerm))) (by v0m) (by v0m))
      (v0W (.ax (.eq (.var c1v) (.var c2v))) (by v0m) (by v0m))) ?_
  refine v0Cut1 (.le d0T aTerm)
    (v0A1 (.lt d0T aTerm) (.le d0T aTerm) rfl rfl fun _ _ h => by
      dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega) ?_
  refine v0Cut1 (.mem (bfsReachIdx aTerm d0T uTerm) R)
    (v0W (v0_bfsReach_collapse_above E R aTerm sTerm d0T aTerm uTerm) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.mem (bfsReachIdx aTerm d0S vTerm) R)
    (v0W (v0_bfsReach_edge_step E R aTerm sTerm d0T uTerm vTerm) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.le d0S aTerm)
    (v0A1 (.lt d0T aTerm) (.le d0S aTerm) rfl rfl fun _ _ h => by
      dsimp only [satArithAtomP, d0S, NumTerm.evalLen] at *; omega) ?_
  exact v0W (v0_bfsReach_mono_le E R aTerm sTerm d0S aTerm vTerm) (by v0m) (by v0m)

end PNP.VLVNLSecondOrder
