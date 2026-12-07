/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VNLImmermanSzelepcsenyiCore
import PNP.VLAndVNLWitnessingBase

/-!
# Immerman–Szelepcsényi Certificates, `coSTCONN` Reflection, & `VNL` Negation Closure

This module completes the mechanization of the Immerman (1988) and Szelepcsényi (1988) theorem
inside Cook and Nguyen's two-sorted bounded-arithmetic theory `VNL = V⁰ + CONN` (Cook and Nguyen
2010, Chapter IX, §3–4, *Logical Foundations of Proof Complexity*, Cambridge University Press),
building directly on the `VNL` inductive-counting and `V⁰` pigeonhole fixed-point library in
`PNP.VNLImmermanSzelepcsenyiCore`.

**Prior-art context:** In first-order descriptive complexity, `PierreSenellart/descriptive-complexity`
(`ImmermanSzelepcsenyi.lean`) mechanizes the model-theoretic Immerman–Szelepcsényi theorem for
first-order transitive-closure logic `FO(TC)`. Here we establish the proof-theoretic consequences
inside `VNL` (`VNLProof`) and `V⁰` (`V0ExtProof`):

1. **Directed Path & `coSTCONN` Certificate Specifications (`Section 1`):**
   Defines general arbitrary-length directed path traces `isPathForm`, length-`a` reachability
   certificates `isShortPathForm` / `reachCertForm`, and inductive-counting non-reachability
   certificates `nonReachCertForm` packing the BFS table, inductive-counting recurrence, depth-`a`
   edge closure, and `¬R(a, t)` in a single string of length `certLenTerm aTerm`.
2. **`V⁰` Arbitrary-Length Path Refutation (`Section 2`):**
   Proves constructively in `V⁰` (`v0_nonReachCert_refutes_any_path`) by 1-step `Σ^B_0`-induction
   on `i ≤ lTerm` that `nonReachCertForm` refutes `isPathForm` for **every** path string `P` and
   **every** path length `lTerm`, yielding disjointness `v0_reachCert_and_nonReachCert_disjoint`.
3. **Immerman–Szelepcsényi & `coSTCONN` Reflection Inside `VNL` (`Section 3`):**
   Proves `vnl_proves_immerman_szelepcsenyi`, the dual-certificate theorem
   `vnl_proves_stconn_or_nonreach`, standard-model `SOForm` validity
   `immermanSzelepcsenyiUniversalSOForm_valid`, and `Π^B_1` non-reachability reflection
   `vnl_proves_coSTCONN_reflection` / `coSTCONN_reflection_sound`.
4. **Complement Closure of `VNL`-Definable Languages (`Section 4`):**
   Proves `cnProvablyDefinesLang_closed_under_negation`,
   `vnl_provablyDefinesLang_closed_under_negation` (`vnl_sigmaB1_closed_under_negation`), `VNL`
   provable definability of `stconnQueryLang` and `coStconnQueryLang`, and exports `inNL_eq_coNL`.

All definitions and proof constructors are computable.
-/

namespace PNP.VLVNLSecondOrder

open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith
open PNP.SecondOrderPSpaceExpArith (SOForm SOSat)

/-! ## Section 1: Directed Path & `coSTCONN` Certificate Specifications -/

/-- Bit length `(a + 1) * a` of the BFS reachability slice of a packed certificate. -/
def rLenTerm (aTerm : NumTerm) : NumTerm :=
  .mul (.add aTerm .one) aTerm

/-- Bit length `(a + 2) * (a + 1)²` of the inductive-counting slice of a packed certificate. -/
def nLenTerm (aTerm : NumTerm) : NumTerm :=
  .mul (.add (.add aTerm .one) .one) (.mul (.add aTerm .one) (.add aTerm .one))

/-- Total bit length `(a + 1) * a + (a + 2) * (a + 1)²` of a packed `VNL` certificate `W`. -/
def certLenTerm (aTerm : NumTerm) : NumTerm :=
  .add (rLenTerm aTerm) (nLenTerm aTerm)

/-- Shifted flat index `(a + 1) * a + indCountIdx a d i c` of inductive-counting entry `(d, i, c)`
inside a packed certificate `W`. -/
def certCountIdx (aTerm dTerm iTerm cTerm : NumTerm) : NumTerm :=
  .add (rLenTerm aTerm) (indCountIdx aTerm dTerm iTerm cTerm)

/-- Congruence of `evalSub` across `certCountIdx`. -/
theorem certCountIdx_evalSub {s₁ s₂ : Nat → NumTerm}
    {a₁ a₂ d₁ d₂ i₁ i₂ c₁ c₂ : NumTerm} {ρ L : Nat → Nat}
    (ha : evalSub s₁ ρ L a₁ = evalSub s₂ ρ L a₂)
    (hd : evalSub s₁ ρ L d₁ = evalSub s₂ ρ L d₂)
    (hi : evalSub s₁ ρ L i₁ = evalSub s₂ ρ L i₂)
    (hc : evalSub s₁ ρ L c₁ = evalSub s₂ ρ L c₂) :
    evalSub s₁ ρ L (certCountIdx a₁ d₁ i₁ c₁) = evalSub s₂ ρ L (certCountIdx a₂ d₂ i₂ c₂) := by
  dsimp only [certCountIdx, rLenTerm]
  simp only [evalSub_add_eq, evalSub_mul_eq, evalSub_one_eq, ha, indCountIdx_evalSub ha hd hi hc]

/-- Pure `Σ^B_0` directed-walk specification `isPathForm E P aTerm lTerm sTerm tTerm`: string `P`
witnesses reachability from `sTerm` to `tTerm` in at most `lTerm` directed `E`-edges on `[0, aTerm)`,
with step `0` initialized to `{sTerm}`, each step `i + 1` (`i < lTerm`) advancing from step `i`
along `E` (or stuttering), and step `lTerm` containing `tTerm`. -/
def isPathForm (E P : Nat) (aTerm lTerm sTerm tTerm : NumTerm) : SigmaB0Form :=
  let iv := max aTerm.maxVar (max lTerm.maxVar (max sTerm.maxVar tTerm.maxVar)) + 1
  let vv := iv + 1
  let uv := vv + 1
  .and (.bAll vv aTerm (.iff (.mem (.var vv) P) (.eq (.var vv) sTerm)))
    (.and (.bAll iv lTerm (.bAll vv aTerm
        (.imp (.mem (bfsReachIdx aTerm (.add (.var iv) .one) (.var vv)) P)
          (.or (.mem (bfsReachIdx aTerm (.var iv) (.var vv)) P)
            (.bEx uv aTerm
              (.and (.mem (bfsReachIdx aTerm (.var iv) (.var uv)) P)
                (.mem (bfsReachIdx aTerm (.var uv) (.var vv)) E)))))))
      (.mem (bfsReachIdx aTerm lTerm tTerm) P))

/-- Length-`aTerm` directed-walk specification `isShortPathForm E P aTerm sTerm tTerm`. -/
def isShortPathForm (E P : Nat) (aTerm sTerm tTerm : NumTerm) : SigmaB0Form :=
  isPathForm E P aTerm aTerm sTerm tTerm

/-- Positive `STCONN` reachability certificate `reachCertForm E W aTerm sTerm tTerm`. -/
def reachCertForm (E W : Nat) (aTerm sTerm tTerm : NumTerm) : SigmaB0Form :=
  isShortPathForm E W aTerm sTerm tTerm

/-- Pure `Σ^B_0` inductive-counting recurrence on the shifted slice `[rLenTerm aTerm, certLenTerm aTerm)`
of a packed certificate `W` relative to `W`'s BFS slice `[0, rLenTerm aTerm)`. -/
def certIndCountForm (W : Nat) (aTerm : NumTerm) : SigmaB0Form :=
  let dv := aTerm.maxVar + 1
  let iv := dv + 1
  let cv := iv + 1
  let pv := cv + 1
  let a1 := NumTerm.add aTerm .one
  .and
    (.bAll dv a1 (.bAll cv a1
      (.iff (.mem (certCountIdx aTerm (.var dv) .zero (.var cv)) W) (.eq (.var cv) .zero))))
    (.bAll dv a1 (.bAll iv aTerm (.bAll cv a1
      (.iff (.mem (certCountIdx aTerm (.var dv) (.add (.var iv) .one) (.var cv)) W)
        (.bEx pv a1
          (.and (.mem (certCountIdx aTerm (.var dv) (.var iv) (.var pv)) W)
            (countStepForm W (bfsReachIdx aTerm (.var dv) (.var iv)) (.var pv) (.var cv))))))))

/-- Pure `Σ^B_0` depth-`a` fixed-point edge closure `∀ u, v < a, R(a, u) → E(u, v) → R(a, v)` on `W`. -/
def certFixedPointForm (E W : Nat) (aTerm : NumTerm) : SigmaB0Form :=
  let uv := aTerm.maxVar + 1
  let vv := uv + 1
  .bAll uv aTerm (.bAll vv aTerm
    (.imp (.mem (bfsReachIdx aTerm aTerm (.var uv)) W)
      (.imp (.mem (bfsReachIdx aTerm (.var uv) (.var vv)) E)
        (.mem (bfsReachIdx aTerm aTerm (.var vv)) W))))

/-- Genuine `Σ^B_0` Immerman–Szelepcsényi `coSTCONN` certificate `nonReachCertForm E W aTerm sTerm tTerm`:
packs the full `(a + 1) × a` BFS table from `sTerm`, the `(a + 2) × (a + 1)²` inductive-counting
table `certIndCountForm`, explicit depth-`a` edge closure `certFixedPointForm`, and `¬R(a, tTerm)`. -/
def nonReachCertForm (E W : Nat) (aTerm sTerm tTerm : NumTerm) : SigmaB0Form :=
  .and (bfsReachForm E W aTerm sTerm)
    (.and (certIndCountForm W aTerm)
      (.and (certFixedPointForm E W aTerm)
        (.neg (.mem (bfsReachIdx aTerm aTerm tTerm) W))))

/-- Renaming `W` to `W'` in `reachCertForm` when `W ≠ E` and `W` is absent from `aTerm, sTerm, tTerm`. -/
theorem sigmaB0RenameStr_reachCertForm (E W W' : Nat) (aTerm sTerm tTerm : NumTerm)
    (hWE : W ≠ E) (hWa : aTerm.hasStrVar W = false)
    (hWs : sTerm.hasStrVar W = false) (hWt : tTerm.hasStrVar W = false) :
    sigmaB0RenameStr W W' (reachCertForm E W aTerm sTerm tTerm) =
      reachCertForm E W' aTerm sTerm tTerm := by
  have ha := numTermRenameStr_unused W W' aTerm hWa
  have hs := numTermRenameStr_unused W W' sTerm hWs
  have ht := numTermRenameStr_unused W W' tTerm hWt
  dsimp only [reachCertForm, isShortPathForm, isPathForm, bfsReachIdx,
    SigmaB0Form.iff, SigmaB0Form.imp, sigmaB0RenameStr, numTermRenameStr]
  simp [ha, hs, ht, Ne.symm hWE]

/-- `reachCertForm` mentions no string variable `Z` distinct from `E, W` and absent from `a, s, t`. -/
theorem reachCertForm_hasStrVar (E W Z : Nat) (aTerm sTerm tTerm : NumTerm)
    (hZE : Z ≠ E) (hZW : Z ≠ W) (hZa : aTerm.hasStrVar Z = false)
    (hZs : sTerm.hasStrVar Z = false) (hZt : tTerm.hasStrVar Z = false) :
    (reachCertForm E W aTerm sTerm tTerm).hasStrVar Z = false := by
  dsimp only [reachCertForm, isShortPathForm, isPathForm, bfsReachIdx,
    SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  simp [hZa, hZs, hZt, Ne.symm hZE, Ne.symm hZW]

/-- Renaming `W` to `W'` in `nonReachCertForm` when `W ≠ E` and `W` is absent from `aTerm, sTerm, tTerm`. -/
theorem sigmaB0RenameStr_nonReachCertForm (E W W' : Nat) (aTerm sTerm tTerm : NumTerm)
    (hWE : W ≠ E) (hWa : aTerm.hasStrVar W = false)
    (hWs : sTerm.hasStrVar W = false) (hWt : tTerm.hasStrVar W = false) :
    sigmaB0RenameStr W W' (nonReachCertForm E W aTerm sTerm tTerm) =
      nonReachCertForm E W' aTerm sTerm tTerm := by
  have hbfs := sigmaB0RenameStr_bfsReachForm E W W' aTerm sTerm hWE hWa hWs
  have ha := numTermRenameStr_unused W W' aTerm hWa
  have ht := numTermRenameStr_unused W W' tTerm hWt
  dsimp only [nonReachCertForm, sigmaB0RenameStr]
  rw [hbfs]
  dsimp only [certIndCountForm, certFixedPointForm, certCountIdx, rLenTerm, indCountIdx,
    countStepForm, bfsReachIdx, SigmaB0Form.iff, SigmaB0Form.imp, sigmaB0RenameStr, numTermRenameStr]
  simp [ha, ht, Ne.symm hWE]

/-- `nonReachCertForm` mentions no string variable `Z` distinct from `E, W` and absent from `a, s, t`. -/
theorem nonReachCertForm_hasStrVar (E W Z : Nat) (aTerm sTerm tTerm : NumTerm)
    (hZE : Z ≠ E) (hZW : Z ≠ W) (hZa : aTerm.hasStrVar Z = false)
    (hZs : sTerm.hasStrVar Z = false) (hZt : tTerm.hasStrVar Z = false) :
    (nonReachCertForm E W aTerm sTerm tTerm).hasStrVar Z = false := by
  have hbfs := bfsReachForm_hasStrVar E W Z aTerm sTerm hZE hZW hZa hZs
  dsimp only [nonReachCertForm, SigmaB0Form.hasStrVar]
  rw [hbfs, Bool.false_or]
  dsimp only [certIndCountForm, certFixedPointForm, certCountIdx, rLenTerm, indCountIdx,
    countStepForm, bfsReachIdx, SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  simp [hZa, hZt, Ne.symm hZE, Ne.symm hZW]

/-! ## Section 2: `V⁰` Arbitrary-Length Path Refutation -/

/-- `V⁰` extracts a positive reachability certificate `reachCertForm E W aTerm sTerm tTerm`
directly from `bfsReachForm E W aTerm sTerm` and `W[bfsReachIdx aTerm aTerm tTerm]`. -/
def v0_bfsReach_to_reachCert (E W : Nat) (aTerm sTerm tTerm : NumTerm) :
    V0ExtProof [bfsReachForm E W aTerm sTerm, .mem (bfsReachIdx aTerm aTerm tTerm) W]
      [reachCertForm E W aTerm sTerm tTerm] := by
  let iv := max aTerm.maxVar (max aTerm.maxVar (max sTerm.maxVar tTerm.maxVar)) + 1
  let vv := iv + 1; let uv := vv + 1
  refine .andR _ _ ?_ (.andR _ _ ?_ (v0W (.ax (.mem (bfsReachIdx aTerm aTerm tTerm) W)) (by v0m) (by v0m)))
  · refine ldBAllIntroBnd vv aTerm ((SigmaB0Form.mem (.var vv) W).iff (.eq (.var vv) sTerm)) uv
      (fun v => (SigmaB0Form.mem (.var v) W).iff (.eq (.var v) sTerm))
      (fun v _ => sameShape_iff
        ⟨rfl, fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl⟩
        (fun ρ L _ => by
          rw [evalSub_upd1_fresh vv (t := sTerm) (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
          dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl))
      fun v _ => v0W (v0_bfsReach_base E W aTerm sTerm (.var v)) (by v0m) (by v0m)
  · refine ldBAllIntroBnd iv aTerm
      (.bAll vv aTerm
        (.imp (.mem (bfsReachIdx aTerm (.add (.var iv) .one) (.var vv)) W)
          (.or (.mem (bfsReachIdx aTerm (.var iv) (.var vv)) W)
            (.bEx uv aTerm
              (.and (.mem (bfsReachIdx aTerm (.var iv) (.var uv)) W)
                (.mem (bfsReachIdx aTerm (.var uv) (.var vv)) E))))))
      uv
      (fun i => .bAll vv aTerm
        (.imp (.mem (bfsReachIdx aTerm (.add (.var i) .one) (.var vv)) W)
          (.or (.mem (bfsReachIdx aTerm (.var i) (.var vv)) W)
            (.bEx uv aTerm
              (.and (.mem (bfsReachIdx aTerm (.var i) (.var uv)) W)
                (.mem (bfsReachIdx aTerm (.var uv) (.var vv)) E))))))
      (fun i hi => ⟨fun ρ L _ => by
          rw [evalSub_upd1_fresh iv (t := aTerm) (by dsimp +zetaDelta only []; omega), evalSub_id_eq],
        fun sv => by
          set e1 := updateEnv (updateEnv NumTerm.var iv (.var i)) vv sv
          set e2 := updateEnv NumTerm.var vv sv
          have ha1 : ∀ ρ L, evalSub e1 ρ L aTerm = evalSub e2 ρ L aTerm := fun ρ L => by
            rw [evalSub_upd2_fresh_id iv vv (by dsimp +zetaDelta only []; omega)
                  (by dsimp +zetaDelta only []; omega),
                evalSub_upd1_fresh vv (by dsimp +zetaDelta only []; omega)]
          have hi1 : ∀ ρ L, evalSub e1 ρ L (.var iv) = evalSub e2 ρ L (.var i) := fun _ _ => by
            dsimp only [e1, e2, evalSub, NumTerm.evalLen]
            rw [updateEnv_ne _ _ (show iv ≠ vv by dsimp +zetaDelta only []; omega), updateEnv_same,
                updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hi ⊢; omega)]
          have hv1 : ∀ ρ L, evalSub e1 ρ L (.var vv) = evalSub e2 ρ L (.var vv) := fun _ _ => by
            dsimp only [e1, e2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
          exact sameShape_imp
            ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha1 ρ L)
              (by simp only [evalSub_add_eq, evalSub_one_eq]; rw [hi1 ρ L]) (hv1 ρ L)⟩
            ⟨⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha1 ρ L) (hi1 ρ L) (hv1 ρ L)⟩,
              ⟨fun ρ L _ => ha1 ρ L, fun su => ⟨⟨rfl, fun ρ L _ => bfsReachIdx_evalSub
                  (by rw [evalSub_upd1_congr e1 uv su aTerm (by dsimp +zetaDelta only []; omega),
                          evalSub_upd1_congr e2 uv su aTerm (by dsimp +zetaDelta only []; omega), ha1 ρ L])
                  (by dsimp only [evalSub, NumTerm.evalLen]
                      rw [updateEnv_ne _ _ (show iv ≠ uv by dsimp +zetaDelta only []; omega),
                          updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hi ⊢; omega)]; exact hi1 ρ L)
                  (by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])⟩,
                ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub
                  (by rw [evalSub_upd1_congr e1 uv su aTerm (by dsimp +zetaDelta only []; omega),
                          evalSub_upd1_congr e2 uv su aTerm (by dsimp +zetaDelta only []; omega), ha1 ρ L])
                  (by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])
                  (by dsimp only [evalSub, NumTerm.evalLen]
                      rw [updateEnv_ne _ _ (show vv ≠ uv by dsimp +zetaDelta only []; omega),
                          updateEnv_ne _ _ (show vv ≠ uv by dsimp +zetaDelta only []; omega)]; exact hv1 ρ L)⟩⟩⟩⟩⟩)
      fun i hi => ldBAllIntroBnd vv aTerm
        (.imp (.mem (bfsReachIdx aTerm (.add (.var i) .one) (.var vv)) W)
          (.or (.mem (bfsReachIdx aTerm (.var i) (.var vv)) W)
            (.bEx uv aTerm
              (.and (.mem (bfsReachIdx aTerm (.var i) (.var uv)) W)
                (.mem (bfsReachIdx aTerm (.var uv) (.var vv)) E)))))
        i
        (fun v => .imp (.mem (bfsReachIdx aTerm (.add (.var i) .one) (.var v)) W)
          (.or (.mem (bfsReachIdx aTerm (.var i) (.var v)) W)
            (.bEx uv aTerm
              (.and (.mem (bfsReachIdx aTerm (.var i) (.var uv)) W)
                (.mem (bfsReachIdx aTerm (.var uv) (.var v)) E)))))
        (fun v hv => by
          set e1 := updateEnv NumTerm.var vv (.var v)
          have ha1 : ∀ ρ L, evalSub e1 ρ L aTerm = evalSub NumTerm.var ρ L aTerm := fun ρ L => by
            rw [evalSub_upd1_fresh vv (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
          have hi1 : ∀ ρ L, evalSub e1 ρ L (.var i) = evalSub NumTerm.var ρ L (.var i) := fun _ _ => by
            dsimp only [e1, evalSub, NumTerm.evalLen]
            rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hi ⊢; omega)]; rfl
          have hv1 : ∀ ρ L, evalSub e1 ρ L (.var vv) = evalSub NumTerm.var ρ L (.var v) := fun _ _ => by
            dsimp only [e1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl
          exact sameShape_imp
            ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha1 ρ L)
              (by simp only [evalSub_add_eq, evalSub_one_eq]; rw [hi1 ρ L]) (hv1 ρ L)⟩
            ⟨⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha1 ρ L) (hi1 ρ L) (hv1 ρ L)⟩,
              ⟨fun ρ L _ => ha1 ρ L, fun su => ⟨⟨rfl, fun ρ L _ => bfsReachIdx_evalSub
                  (by rw [evalSub_upd1_congr e1 uv su aTerm (by dsimp +zetaDelta only []; omega),
                          evalSub_upd1_congr NumTerm.var uv su aTerm (by dsimp +zetaDelta only []; omega), ha1 ρ L])
                  (by dsimp only [e1, evalSub, NumTerm.evalLen]
                      rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hi ⊢; omega),
                          updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hi ⊢; omega),
                          updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hi ⊢; omega)])
                  (by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])⟩,
                ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub
                  (by rw [evalSub_upd1_congr e1 uv su aTerm (by dsimp +zetaDelta only []; omega),
                          evalSub_upd1_congr NumTerm.var uv su aTerm (by dsimp +zetaDelta only []; omega), ha1 ρ L])
                  (by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])
                  (by dsimp only [e1, evalSub, NumTerm.evalLen]
                      rw [updateEnv_ne _ _ (show vv ≠ uv by dsimp +zetaDelta only []; omega), updateEnv_same,
                          updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hi hv ⊢; omega)])⟩⟩⟩⟩)
        fun v hv => v0ImpR _ _ ?_
    let uF := v + 1
    let rhsU := SigmaB0Form.or (.mem (bfsReachIdx aTerm (.var i) (.var v)) W)
      (.bEx uF aTerm
        (.and (.mem (bfsReachIdx aTerm (.var i) (.var uF)) W)
          (.mem (bfsReachIdx aTerm (.var uF) (.var v)) E)))
    refine v0Cut1 rhsU
      (ldIffMP _ _
        (v0W (v0_bfsReach_step E W aTerm sTerm (.var i) (.var v) uF
          (by dsimp +zetaDelta only [NumTerm.maxVar] at hi hv ⊢; omega)) (by v0m) (by v0m))
        (v0W (.ax (.mem (bfsReachIdx aTerm (.add (.var i) .one) (.var v)) W)) (by v0m) (by v0m))) ?_
    refine .orL _ _ (.orR₁ _ _ (v0W (.ax (.mem (bfsReachIdx aTerm (.var i) (.var v)) W)) (by v0m) (by v0m))) ?_
    refine ldBExElimBnd uF aTerm _ uF
      (fun u => .and (.mem (bfsReachIdx aTerm (.var i) (.var u)) W)
        (.mem (bfsReachIdx aTerm (.var u) (.var v)) E))
      (fun u _ => ⟨⟨rfl, fun ρ L _ => bfsReachIdx_evalSub
          (by rw [evalSub_upd1_fresh uF (t := aTerm) (by dsimp +zetaDelta only [] at hi hv ⊢; omega),
                  evalSub_id_eq])
          (by dsimp only [evalSub, NumTerm.evalLen]
              rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hi hv ⊢; omega)]; rfl)
          (by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)⟩,
        ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub
          (by rw [evalSub_upd1_fresh uF (t := aTerm) (by dsimp +zetaDelta only [] at hi hv ⊢; omega),
                  evalSub_id_eq])
          (by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)
          (by dsimp only [evalSub, NumTerm.evalLen]
              rw [updateEnv_ne _ _ (by dsimp +zetaDelta only []; omega)]; rfl)⟩⟩)
      fun u _ => v0SwapL _ _ (v0AndL _ _ (.orR₂ _ _ ?_))
    exact v0BExWit uv aTerm (.var u)
      (.and (.mem (bfsReachIdx aTerm (.var i) (.var uv)) W)
        (.mem (bfsReachIdx aTerm (.var uv) (.var v)) E))
      (.and (.mem (bfsReachIdx aTerm (.var i) (.var u)) W)
        (.mem (bfsReachIdx aTerm (.var u) (.var v)) E))
      ⟨⟨rfl, fun ρ L _ => bfsReachIdx_evalSub
          (by rw [evalSub_upd1_fresh uv (t := aTerm) (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
          (by dsimp only [evalSub, NumTerm.evalLen]
              rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hi ⊢; omega)]; rfl)
          (by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)⟩,
       ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub
          (by rw [evalSub_upd1_fresh uv (t := aTerm) (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
          (by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)
          (by dsimp only [evalSub, NumTerm.evalLen]
              rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hi hv ⊢; omega)]; rfl)⟩⟩
      (v0W (.ax (.lt (.var u) aTerm)) (by v0m) (by v0m))
      (.andR _ _
        (v0W (.ax (.mem (bfsReachIdx aTerm (.var i) (.var u)) W)) (by v0m) (by v0m))
        (v0W (.ax (.mem (bfsReachIdx aTerm (.var u) (.var v)) E)) (by v0m) (by v0m)))

private def v0_certFixedPoint_use (E W : Nat) (aTerm uTerm vTerm : NumTerm) :
    V0ExtProof [certFixedPointForm E W aTerm, .lt uTerm aTerm, .lt vTerm aTerm,
      .mem (bfsReachIdx aTerm aTerm uTerm) W, .mem (bfsReachIdx aTerm uTerm vTerm) E]
      [.mem (bfsReachIdx aTerm aTerm vTerm) W] := by
  let uv := aTerm.maxVar + 1; let vv := uv + 1
  let vf := max vv (max uTerm.maxVar vTerm.maxVar) + 1
  let midBody := SigmaB0Form.imp (.mem (bfsReachIdx aTerm aTerm uTerm) W)
    (.imp (.mem (bfsReachIdx aTerm uTerm (.var vf)) E) (.mem (bfsReachIdx aTerm aTerm (.var vf)) W))
  let goal := SigmaB0Form.imp (.mem (bfsReachIdx aTerm aTerm uTerm) W)
    (.imp (.mem (bfsReachIdx aTerm uTerm vTerm) E) (.mem (bfsReachIdx aTerm aTerm vTerm) W))
  refine v0BAllUse uv aTerm uTerm
    (.bAll vv aTerm
      (.imp (.mem (bfsReachIdx aTerm aTerm (.var uv)) W)
        (.imp (.mem (bfsReachIdx aTerm (.var uv) (.var vv)) E)
          (.mem (bfsReachIdx aTerm aTerm (.var vv)) W))))
    (.bAll vf aTerm midBody) ?_ (v0W (.ax (.lt uTerm aTerm)) (by v0m) (by v0m)) ?_
  · refine ⟨fun ρ L _ => by rw [evalSub_upd1_fresh uv (by dsimp +zetaDelta only []; omega), evalSub_id_eq],
      fun sv => ?_⟩
    set s1 := updateEnv (updateEnv NumTerm.var uv uTerm) vv sv
    set s2 := updateEnv NumTerm.var vf sv
    have ha : ∀ ρ L, evalSub s1 ρ L aTerm = evalSub s2 ρ L aTerm := fun ρ L => by
      rw [evalSub_upd2_fresh_id uv vv (by dsimp +zetaDelta only []; omega)
            (by dsimp +zetaDelta only []; omega),
          evalSub_upd1_fresh vf (by dsimp +zetaDelta only []; omega)]
    have hu : ∀ ρ L, evalSub s1 ρ L (.var uv) = evalSub s2 ρ L uTerm := fun ρ L => by
      rw [evalSub_upd1_fresh vf (t := uTerm) (by dsimp +zetaDelta only []; omega)]
      dsimp only [s1, evalSub, NumTerm.evalLen]
      rw [updateEnv_ne _ _ (show uv ≠ vv by dsimp +zetaDelta only []; omega), updateEnv_same]
    have hv : ∀ ρ L, evalSub s1 ρ L (.var vv) = evalSub s2 ρ L (.var vf) := fun _ _ => by
      dsimp only [s1, s2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
    exact sameShape_imp ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha ρ L) (ha ρ L) (hu ρ L)⟩
      (sameShape_imp ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha ρ L) (hu ρ L) (hv ρ L)⟩
        ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha ρ L) (ha ρ L) (hv ρ L)⟩)
  · refine v0BAllUse vf aTerm vTerm midBody goal ?_ (v0W (.ax (.lt vTerm aTerm)) (by v0m) (by v0m)) ?_
    · set s1 := updateEnv NumTerm.var vf vTerm
      have ha : ∀ ρ L, evalSub s1 ρ L aTerm = evalSub NumTerm.var ρ L aTerm := fun ρ L => by
        rw [evalSub_upd1_fresh vf (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
      have hu : ∀ ρ L, evalSub s1 ρ L uTerm = evalSub NumTerm.var ρ L uTerm := fun ρ L => by
        rw [evalSub_upd1_fresh vf (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
      have hv : ∀ ρ L, evalSub s1 ρ L (.var vf) = evalSub NumTerm.var ρ L vTerm := fun ρ L => by
        rw [evalSub_id_eq]; dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]
      exact sameShape_imp ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha ρ L) (ha ρ L) (hu ρ L)⟩
        (sameShape_imp ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha ρ L) (hu ρ L) (hv ρ L)⟩
          ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha ρ L) (ha ρ L) (hv ρ L)⟩)
    · exact v0ImpElim (.mem (bfsReachIdx aTerm uTerm vTerm) E) _
        (v0ImpElim (.mem (bfsReachIdx aTerm aTerm uTerm) W) _
          (v0W (.ax goal) (by v0m) (by v0m))
          (v0W (.ax (.mem (bfsReachIdx aTerm aTerm uTerm) W)) (by v0m) (by v0m)))
        (v0W (.ax (.mem (bfsReachIdx aTerm uTerm vTerm) E)) (by v0m) (by v0m))

private def v0_isPath_base_use (E P : Nat) (aTerm lTerm sTerm tTerm vTerm : NumTerm) :
    V0ExtProof [isPathForm E P aTerm lTerm sTerm tTerm, .lt vTerm aTerm, .mem vTerm P]
      [.eq vTerm sTerm] := by
  let iv := max aTerm.maxVar (max lTerm.maxVar (max sTerm.maxVar tTerm.maxVar)) + 1
  let vv := iv + 1
  let goal := (SigmaB0Form.mem vTerm P).iff (.eq vTerm sTerm)
  refine v0AndL _ _ ?_
  refine ldWL (Γ := [.bAll vv aTerm ((SigmaB0Form.mem (.var vv) P).iff (.eq (.var vv) sTerm)),
      .lt vTerm aTerm, .mem vTerm P]) ?_ (by v0m)
  exact v0BAllUse vv aTerm vTerm
    ((SigmaB0Form.mem (.var vv) P).iff (.eq (.var vv) sTerm)) goal
    (sameShape_iff
      ⟨rfl, fun _ _ _ => by rw [evalSub_id_eq]; dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]⟩
      (fun ρ L _ => by
        rw [evalSub_upd1_fresh vv (t := sTerm) (by dsimp +zetaDelta only []; omega),
            evalSub_id_eq, evalSub_id_eq]
        dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]))
    (v0W (.ax (.lt vTerm aTerm)) (by v0m) (by v0m))
    (ldIffMP _ _ (v0W (.ax goal) (by v0m) (by v0m)) (v0W (.ax (.mem vTerm P)) (by v0m) (by v0m)))

private def v0_isPath_step_use (E P : Nat) (aTerm lTerm sTerm tTerm iTerm vTerm : NumTerm)
    (uVar : Nat) (hu : max aTerm.maxVar (max iTerm.maxVar vTerm.maxVar) < uVar) :
    V0ExtProof [isPathForm E P aTerm lTerm sTerm tTerm, .lt iTerm lTerm, .lt vTerm aTerm,
      .mem (bfsReachIdx aTerm (.add iTerm .one) vTerm) P]
      [.or (.mem (bfsReachIdx aTerm iTerm vTerm) P)
        (.bEx uVar aTerm (.and (.mem (bfsReachIdx aTerm iTerm (.var uVar)) P)
          (.mem (bfsReachIdx aTerm (.var uVar) vTerm) E)))] := by
  let iv := max aTerm.maxVar (max lTerm.maxVar (max sTerm.maxVar tTerm.maxVar)) + 1
  let vv := iv + 1; let uv := vv + 1
  let lhs0 := SigmaB0Form.mem (bfsReachIdx aTerm (.add (.var iv) .one) (.var vv)) P
  let rhs0 := SigmaB0Form.or (.mem (bfsReachIdx aTerm (.var iv) (.var vv)) P)
    (.bEx uv aTerm (.and (.mem (bfsReachIdx aTerm (.var iv) (.var uv)) P)
      (.mem (bfsReachIdx aTerm (.var uv) (.var vv)) E)))
  let vF := max aTerm.maxVar (max iTerm.maxVar (max vTerm.maxVar uVar)) + 1
  let lhsI := SigmaB0Form.mem (bfsReachIdx aTerm (.add iTerm .one) (.var vF)) P
  let rhsI := SigmaB0Form.or (.mem (bfsReachIdx aTerm iTerm (.var vF)) P)
    (.bEx uVar aTerm (.and (.mem (bfsReachIdx aTerm iTerm (.var uVar)) P)
      (.mem (bfsReachIdx aTerm (.var uVar) (.var vF)) E)))
  let lhsIV := SigmaB0Form.mem (bfsReachIdx aTerm (.add iTerm .one) vTerm) P
  let rhsIV := SigmaB0Form.or (.mem (bfsReachIdx aTerm iTerm vTerm) P)
    (.bEx uVar aTerm (.and (.mem (bfsReachIdx aTerm iTerm (.var uVar)) P)
      (.mem (bfsReachIdx aTerm (.var uVar) vTerm) E)))
  refine v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_))
  refine ldWL (Γ := [.bAll iv lTerm (.bAll vv aTerm (.imp lhs0 rhs0)),
      .lt iTerm lTerm, .lt vTerm aTerm, lhsIV]) ?_ (by v0m)
  refine v0BAllUse iv lTerm iTerm (.bAll vv aTerm (.imp lhs0 rhs0)) (.bAll vF aTerm (.imp lhsI rhsI))
    ⟨fun ρ L _ => by rw [evalSub_upd1_fresh iv (by dsimp +zetaDelta only []; omega), evalSub_id_eq],
      fun sv => by
        set e1 := updateEnv (updateEnv NumTerm.var iv iTerm) vv sv
        set e2 := updateEnv NumTerm.var vF sv
        have ha1 : ∀ ρ L, evalSub e1 ρ L aTerm = evalSub e2 ρ L aTerm := fun ρ L => by
          rw [evalSub_upd2_fresh_id iv vv (by dsimp +zetaDelta only []; omega)
                (by dsimp +zetaDelta only []; omega),
              evalSub_upd1_fresh vF (by dsimp +zetaDelta only []; omega)]
        have hi1 : ∀ ρ L, evalSub e1 ρ L (.var iv) = evalSub e2 ρ L iTerm := fun ρ L => by
          rw [evalSub_upd1_fresh vF (t := iTerm) (by dsimp +zetaDelta only []; omega)]
          dsimp only [e1, evalSub, NumTerm.evalLen]
          rw [updateEnv_ne _ _ (show iv ≠ vv by dsimp +zetaDelta only []; omega), updateEnv_same]
        have hv1 : ∀ ρ L, evalSub e1 ρ L (.var vv) = evalSub e2 ρ L (.var vF) := fun _ _ => by
          dsimp only [e1, e2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
        exact sameShape_imp
          ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha1 ρ L)
            (by simp only [evalSub_add_eq, evalSub_one_eq]; rw [hi1 ρ L]) (hv1 ρ L)⟩
          ⟨⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha1 ρ L) (hi1 ρ L) (hv1 ρ L)⟩,
            ⟨fun ρ L _ => ha1 ρ L, fun su => ⟨⟨rfl, fun ρ L _ => bfsReachIdx_evalSub
                (by rw [evalSub_upd1_congr e1 uv su aTerm (by dsimp +zetaDelta only []; omega),
                        evalSub_upd1_congr e2 uVar su aTerm (by omega), ha1 ρ L])
                (by rw [evalSub_upd1_congr e2 uVar su iTerm (by omega),
                        evalSub_upd1_fresh vF (t := iTerm) (by dsimp +zetaDelta only []; omega)]
                    dsimp only [e1, evalSub, NumTerm.evalLen]
                    rw [updateEnv_ne _ _ (show iv ≠ uv by dsimp +zetaDelta only []; omega),
                        updateEnv_ne _ _ (show iv ≠ vv by dsimp +zetaDelta only []; omega), updateEnv_same])
                (by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])⟩,
              ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub
                (by rw [evalSub_upd1_congr e1 uv su aTerm (by dsimp +zetaDelta only []; omega),
                        evalSub_upd1_congr e2 uVar su aTerm (by omega), ha1 ρ L])
                (by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])
                (by dsimp only [e1, e2, evalSub, NumTerm.evalLen]
                    rw [updateEnv_ne _ _ (show vv ≠ uv by dsimp +zetaDelta only []; omega), updateEnv_same,
                        updateEnv_ne _ _ (show vF ≠ uVar by dsimp +zetaDelta only []; omega), updateEnv_same])⟩⟩⟩⟩⟩
    (v0W (.ax (.lt iTerm lTerm)) (by v0m) (by v0m)) ?_
  exact v0BAllUse vF aTerm vTerm (.imp lhsI rhsI) (.imp lhsIV rhsIV)
    (by
      set e1 := updateEnv NumTerm.var vF vTerm
      have ha1 : ∀ ρ L, evalSub e1 ρ L aTerm = evalSub NumTerm.var ρ L aTerm := fun ρ L => by
        rw [evalSub_upd1_fresh vF (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
      have hi1 : ∀ ρ L, evalSub e1 ρ L iTerm = evalSub NumTerm.var ρ L iTerm := fun ρ L => by
        rw [evalSub_upd1_fresh vF (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
      have hv1 : ∀ ρ L, evalSub e1 ρ L (.var vF) = evalSub NumTerm.var ρ L vTerm := fun _ _ => by
        rw [evalSub_id_eq]; dsimp only [e1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]
      exact sameShape_imp
        ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha1 ρ L)
          (by simp only [evalSub_add_eq, evalSub_one_eq, hi1 ρ L]) (hv1 ρ L)⟩
        ⟨⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha1 ρ L) (hi1 ρ L) (hv1 ρ L)⟩,
          ⟨fun ρ L _ => ha1 ρ L, fun su => ⟨⟨rfl, fun ρ L _ => bfsReachIdx_evalSub
              (by rw [evalSub_upd1_congr e1 uVar su aTerm (by omega),
                      evalSub_upd1_congr NumTerm.var uVar su aTerm (by omega), ha1 ρ L])
              (by rw [evalSub_upd1_congr e1 uVar su iTerm (by omega),
                      evalSub_upd1_congr NumTerm.var uVar su iTerm (by omega), hi1 ρ L])
              (by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])⟩,
            ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub
              (by rw [evalSub_upd1_congr e1 uVar su aTerm (by omega),
                      evalSub_upd1_congr NumTerm.var uVar su aTerm (by omega), ha1 ρ L])
              (by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])
              (by rw [evalSub_upd1_congr NumTerm.var uVar su vTerm (by omega), evalSub_id_eq]
                  dsimp only [e1, evalSub, NumTerm.evalLen]
                  rw [updateEnv_ne _ _ (show vF ≠ uVar by dsimp +zetaDelta only []; omega),
                      updateEnv_same])⟩⟩⟩⟩)
    (v0W (.ax (.lt vTerm aTerm)) (by v0m) (by v0m))
    (v0ImpElim lhsIV rhsIV (v0W (.ax (.imp lhsIV rhsIV)) (by v0m) (by v0m))
      (v0W (.ax lhsIV) (by v0m) (by v0m)))

private def pathTrapAtForm (P W : Nat) (aTerm iTerm : NumTerm) : SigmaB0Form :=
  let vv := max aTerm.maxVar iTerm.maxVar + 1
  .bAll vv aTerm
    (.imp (.mem (bfsReachIdx aTerm iTerm (.var vv)) P)
      (.mem (bfsReachIdx aTerm aTerm (.var vv)) W))

private theorem pathTrapAtForm_maxVar (P W : Nat) (aTerm iTerm : NumTerm) :
    (pathTrapAtForm P W aTerm iTerm).maxVar ≤ max aTerm.maxVar iTerm.maxVar + 1 := by
  let vv := max aTerm.maxVar iTerm.maxVar + 1
  change (SigmaB0Form.bAll vv aTerm
    (.imp (.mem (bfsReachIdx aTerm iTerm (.var vv)) P)
      (.mem (bfsReachIdx aTerm aTerm (.var vv)) W))).maxVar ≤ vv
  have h1 := bfsReachIdx_maxVar aTerm iTerm (.var vv)
  have h2 := bfsReachIdx_maxVar aTerm aTerm (.var vv)
  dsimp only [SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar] at h1 h2 ⊢
  dsimp only [vv] at h1 h2 ⊢; omega

private theorem pathTrapAtForm_shape {D : List SigmaB0Form} (P W : Nat) (s₁ s₂ : Nat → NumTerm)
    (a₁ a₂ i₁ i₂ : NumTerm)
    (ha : ∀ ρ L, satArithList D ρ L → evalSub s₁ ρ L a₁ = evalSub s₂ ρ L a₂)
    (hi : ∀ ρ L, satArithList D ρ L → evalSub s₁ ρ L i₁ = evalSub s₂ ρ L i₂) :
    SameArithShapeEnv D s₁ s₂ (pathTrapAtForm P W a₁ i₁) (pathTrapAtForm P W a₂ i₂) := by
  dsimp only [pathTrapAtForm]
  let v1 := max a₁.maxVar i₁.maxVar + 1; let v2 := max a₂.maxVar i₂.maxVar + 1
  refine ⟨ha, fun sv => ?_⟩
  set e1 := updateEnv s₁ v1 sv; set e2 := updateEnv s₂ v2 sv
  have hae : ∀ ρ L, satArithList D ρ L → evalSub e1 ρ L a₁ = evalSub e2 ρ L a₂ := fun ρ L hD => by
    rw [evalSub_upd1_congr s₁ v1 sv a₁ (by dsimp +zetaDelta only []; omega),
        evalSub_upd1_congr s₂ v2 sv a₂ (by dsimp +zetaDelta only []; omega)]; exact ha ρ L hD
  have hie : ∀ ρ L, satArithList D ρ L → evalSub e1 ρ L i₁ = evalSub e2 ρ L i₂ := fun ρ L hD => by
    rw [evalSub_upd1_congr s₁ v1 sv i₁ (by dsimp +zetaDelta only []; omega),
        evalSub_upd1_congr s₂ v2 sv i₂ (by dsimp +zetaDelta only []; omega)]; exact hi ρ L hD
  have hve : ∀ ρ L, evalSub e1 ρ L (.var v1) = evalSub e2 ρ L (.var v2) := fun _ _ => by
    dsimp only [e1, e2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
  exact sameShape_imp
    ⟨rfl, fun ρ L hD => bfsReachIdx_evalSub (hae ρ L hD) (hie ρ L hD) (hve ρ L)⟩
    ⟨rfl, fun ρ L hD => bfsReachIdx_evalSub (hae ρ L hD) (hae ρ L hD) (hve ρ L)⟩

private def v0_pathTrapAt_use (P W : Nat) (aTerm iTerm vTerm : NumTerm) :
    V0ExtProof [pathTrapAtForm P W aTerm iTerm, .lt vTerm aTerm,
      .mem (bfsReachIdx aTerm iTerm vTerm) P]
      [.mem (bfsReachIdx aTerm aTerm vTerm) W] := by
  let vv := max aTerm.maxVar iTerm.maxVar + 1
  let goal := SigmaB0Form.imp (.mem (bfsReachIdx aTerm iTerm vTerm) P)
    (.mem (bfsReachIdx aTerm aTerm vTerm) W)
  exact v0BAllUse vv aTerm vTerm
    (.imp (.mem (bfsReachIdx aTerm iTerm (.var vv)) P) (.mem (bfsReachIdx aTerm aTerm (.var vv)) W))
    goal
    (by
      set s1 := updateEnv NumTerm.var vv vTerm
      have ha : ∀ ρ L, evalSub s1 ρ L aTerm = evalSub NumTerm.var ρ L aTerm := fun ρ L => by
        rw [evalSub_upd1_fresh vv (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
      have hi : ∀ ρ L, evalSub s1 ρ L iTerm = evalSub NumTerm.var ρ L iTerm := fun ρ L => by
        rw [evalSub_upd1_fresh vv (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
      have hv : ∀ ρ L, evalSub s1 ρ L (.var vv) = evalSub NumTerm.var ρ L vTerm := fun _ _ => by
        rw [evalSub_id_eq]; dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]
      exact sameShape_imp
        ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha ρ L) (hi ρ L) (hv ρ L)⟩
        ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha ρ L) (ha ρ L) (hv ρ L)⟩)
    (v0W (.ax (.lt vTerm aTerm)) (by v0m) (by v0m))
    (v0ImpElim (.mem (bfsReachIdx aTerm iTerm vTerm) P) _
      (v0W (.ax goal) (by v0m) (by v0m))
      (v0W (.ax (.mem (bfsReachIdx aTerm iTerm vTerm) P)) (by v0m) (by v0m)))

private def pathTrapPred (P W : Nat) (aTerm lTerm : NumTerm) : TermPredForm where
  boundVar := max aTerm.maxVar lTerm.maxVar + 1
  pred iTerm := .imp (.le iTerm lTerm) (pathTrapAtForm P W aTerm iTerm)
  pred_maxVar iTerm := by
    have h := pathTrapAtForm_maxVar P W aTerm iTerm
    dsimp only [SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar]; omega
  pred_shape D s₁ s₂ t₁ t₂ hf ht := by
    have ha : ∀ ρ L, satArithList D ρ L → evalSub s₁ ρ L aTerm = evalSub s₂ ρ L aTerm :=
      fun ρ L hD => evalSub_maxVar_ld s₁ s₂ ρ L aTerm fun y hy => hf y (by omega) ρ L hD
    have hl : ∀ ρ L, satArithList D ρ L → evalSub s₁ ρ L lTerm = evalSub s₂ ρ L lTerm :=
      fun ρ L hD => evalSub_maxVar_ld s₁ s₂ ρ L lTerm fun y hy => hf y (by omega) ρ L hD
    exact sameShape_imp (fun ρ L hD => by rw [ht ρ L hD, hl ρ L hD])
      (pathTrapAtForm_shape P W s₁ s₂ aTerm aTerm t₁ t₂ ha ht)

/-- **`V⁰` Arbitrary-Length Path Refutation:**
Inside `V⁰` (`V0ExtProof`), `nonReachCertForm E W aTerm sTerm tTerm` refutes
`isPathForm E P aTerm lTerm sTerm tTerm` for **every** path string `P` and **every** length term
`lTerm` (even when `lTerm` vastly exceeds `aTerm`), by 1-step `Σ^B_0`-induction on `i ≤ lTerm`
showing `∀ v < aTerm, P(i, v) → R(aTerm, v)`. -/
def v0_nonReachCert_refutes_any_path (E W P : Nat) (aTerm lTerm sTerm tTerm : NumTerm) :
    V0ExtProof [nonReachCertForm E W aTerm sTerm tTerm, .lt sTerm aTerm, .lt tTerm aTerm,
      isPathForm E P aTerm lTerm sTerm tTerm] [] := by
  refine v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_))))
  refine v0Cut1 (.le aTerm aTerm)
    (v0ATrue (.le aTerm aTerm) rfl (fun _ _ => Nat.le_refl _) List.mem_cons_self) ?_
  refine v0Cut1 (.mem (bfsReachIdx aTerm aTerm sTerm) W)
    (v0W (v0_bfsReach_source_at E W aTerm sTerm aTerm) (by v0m) (by v0m)) ?_
  have hind : V0ExtProof [bfsReachForm E W aTerm sTerm, certFixedPointForm E W aTerm,
      .mem (bfsReachIdx aTerm aTerm sTerm) W, isPathForm E P aTerm lTerm sTerm tTerm]
      [(pathTrapPred P W aTerm lTerm).pred lTerm] := by
    refine v0IndPred (pathTrapPred P W aTerm lTerm) _ [] lTerm ?_ ?_
    · refine v0ImpR _ _ ?_
      let vv0 := max aTerm.maxVar NumTerm.zero.maxVar + 1
      refine ldBAllIntroBnd vv0 aTerm
        (.imp (.mem (bfsReachIdx aTerm .zero (.var vv0)) P)
          (.mem (bfsReachIdx aTerm aTerm (.var vv0)) W))
        vv0
        (fun v => .imp (.mem (bfsReachIdx aTerm .zero (.var v)) P)
          (.mem (bfsReachIdx aTerm aTerm (.var v)) W))
        (fun v _ => by
          set s1 := updateEnv NumTerm.var vv0 (.var v)
          have ha : ∀ ρ L, evalSub s1 ρ L aTerm = evalSub NumTerm.var ρ L aTerm := fun ρ L => by
            rw [evalSub_upd1_fresh vv0 (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
          have hv : ∀ ρ L, evalSub s1 ρ L (.var vv0) = evalSub NumTerm.var ρ L (.var v) := fun _ _ => by
            dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl
          exact sameShape_imp
            ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha ρ L) rfl (hv ρ L)⟩
            ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha ρ L) (ha ρ L) (hv ρ L)⟩)
        fun v _ => v0ImpR _ _ ?_
      refine v0Cut1 (.mem (.var v) P)
        (v0MemTransfer P (bfsReachIdx aTerm .zero (.var v)) (.var v)
          (v0ATrue (.eq (bfsReachIdx aTerm .zero (.var v)) (.var v)) rfl
            (fun _ _ => by simp [satArithAtomP, bfsReachIdx]) List.mem_cons_self)
          (v0W (.ax (.mem (bfsReachIdx aTerm .zero (.var v)) P)) (by v0m) (by v0m))) ?_
      refine v0Cut1 (.eq (.var v) sTerm)
        (v0W (v0_isPath_base_use E P aTerm lTerm sTerm tTerm (.var v)) (by v0m) (by v0m)) ?_
      exact v0MemTransfer W (bfsReachIdx aTerm aTerm sTerm) (bfsReachIdx aTerm aTerm (.var v))
        (v0A1 (.eq (.var v) sTerm)
          (.eq (bfsReachIdx aTerm aTerm sTerm) (bfsReachIdx aTerm aTerm (.var v))) rfl rfl
          fun _ _ h => by dsimp only [satArithAtomP, bfsReachIdx, NumTerm.evalLen] at *; rw [h])
        (v0W (.ax (.mem (bfsReachIdx aTerm aTerm sTerm) W)) (by v0m) (by v0m))
    · intro z _
      let zTerm := NumTerm.var z
      let z1 := NumTerm.add zTerm .one
      refine v0ImpR _ _ ?_
      refine v0Cut1 (.lt zTerm lTerm)
        (v0A1 (.le z1 lTerm) (.lt zTerm lTerm) rfl rfl fun _ _ h => by
          dsimp only [satArithAtomP, z1, NumTerm.evalLen] at *; omega) ?_
      refine v0Cut1 (.le zTerm lTerm)
        (v0A1 (.lt zTerm lTerm) (.le zTerm lTerm) rfl rfl fun _ _ h => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega) ?_
      refine v0Cut1 (pathTrapAtForm P W aTerm zTerm)
        (v0ImpElim (.le zTerm lTerm) _
          (v0W (.ax ((pathTrapPred P W aTerm lTerm).pred zTerm))
            (by dsimp only [pathTrapPred]; v0m) (by dsimp only [pathTrapPred]; v0m))
          (v0W (.ax (.le zTerm lTerm)) (by v0m) (by v0m))) ?_
      let vvZ1 := max aTerm.maxVar z1.maxVar + 1
      refine ldBAllIntroBnd vvZ1 aTerm
        (.imp (.mem (bfsReachIdx aTerm z1 (.var vvZ1)) P)
          (.mem (bfsReachIdx aTerm aTerm (.var vvZ1)) W))
        (max z vvZ1)
        (fun v => .imp (.mem (bfsReachIdx aTerm z1 (.var v)) P)
          (.mem (bfsReachIdx aTerm aTerm (.var v)) W))
        (fun v _ => by
          set s1 := updateEnv NumTerm.var vvZ1 (.var v)
          have ha : ∀ ρ L, evalSub s1 ρ L aTerm = evalSub NumTerm.var ρ L aTerm := fun ρ L => by
            rw [evalSub_upd1_fresh vvZ1 (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
          have hz' : ∀ ρ L, evalSub s1 ρ L z1 = evalSub NumTerm.var ρ L z1 := fun ρ L => by
            rw [evalSub_upd1_fresh vvZ1 (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
          have hv : ∀ ρ L, evalSub s1 ρ L (.var vvZ1) = evalSub NumTerm.var ρ L (.var v) := fun _ _ => by
            dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl
          exact sameShape_imp
            ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha ρ L) (hz' ρ L) (hv ρ L)⟩
            ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha ρ L) (ha ρ L) (hv ρ L)⟩)
        fun v hv => v0ImpR _ _ ?_
      let uV := v + 1
      let stepDisj := SigmaB0Form.or (.mem (bfsReachIdx aTerm zTerm (.var v)) P)
        (.bEx uV aTerm (.and (.mem (bfsReachIdx aTerm zTerm (.var uV)) P)
          (.mem (bfsReachIdx aTerm (.var uV) (.var v)) E)))
      refine v0Cut1 stepDisj
        (v0W (v0_isPath_step_use E P aTerm lTerm sTerm tTerm zTerm (.var v) uV
          (by dsimp +zetaDelta only [NumTerm.maxVar] at hv ⊢; omega)) (by v0m) (by v0m)) ?_
      refine .orL _ _ ?_ ?_
      · exact v0W (v0_pathTrapAt_use P W aTerm zTerm (.var v)) (by v0m) (by v0m)
      · refine ldBExElimBnd uV aTerm _ uV
          (fun u => .and (.mem (bfsReachIdx aTerm zTerm (.var u)) P)
            (.mem (bfsReachIdx aTerm (.var u) (.var v)) E))
          (fun u _ => ⟨⟨rfl, fun ρ L _ => bfsReachIdx_evalSub
              (by rw [evalSub_upd1_fresh uV (t := aTerm) (by dsimp +zetaDelta only [] at hv ⊢; omega),
                      evalSub_id_eq])
              (by rw [evalSub_upd1_fresh uV (t := zTerm)
                      (by dsimp +zetaDelta only [zTerm, NumTerm.maxVar] at hv ⊢; omega), evalSub_id_eq])
              (by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)⟩,
            ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub
              (by rw [evalSub_upd1_fresh uV (t := aTerm) (by dsimp +zetaDelta only [] at hv ⊢; omega),
                      evalSub_id_eq])
              (by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)
              (by dsimp only [evalSub, NumTerm.evalLen]
                  rw [updateEnv_ne _ _ (by dsimp +zetaDelta only []; omega)]; rfl)⟩⟩)
          fun u _ => v0SwapL _ _ (v0AndL _ _ ?_)
        refine v0Cut1 (.mem (bfsReachIdx aTerm aTerm (.var u)) W)
          (v0W (v0_pathTrapAt_use P W aTerm zTerm (.var u)) (by v0m) (by v0m)) ?_
        exact v0W (v0_certFixedPoint_use E W aTerm (.var u) (.var v)) (by v0m) (by v0m)
  refine v0Cut1 (pathTrapAtForm P W aTerm lTerm)
    (v0ImpElim (.le lTerm lTerm) _
      (v0W hind (by v0m) (by dsimp only [pathTrapPred]; v0m))
      (v0ATrue (.le lTerm lTerm) rfl (fun _ _ => Nat.le_refl _) List.mem_cons_self)) ?_
  refine v0Cut1 (.mem (bfsReachIdx aTerm lTerm tTerm) P)
    (ldWL (Γ := [isPathForm E P aTerm lTerm sTerm tTerm])
      (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ (v0W (.ax (.mem (bfsReachIdx aTerm lTerm tTerm) P))
        (by v0m) (by v0m))))) (by v0m)) ?_
  refine v0Cut1 (.mem (bfsReachIdx aTerm aTerm tTerm) W)
    (v0W (v0_pathTrapAt_use P W aTerm lTerm tTerm) (by v0m) (by v0m)) ?_
  exact v0W (buildV0ExtTT (v0EnvOf [.mem (bfsReachIdx aTerm aTerm tTerm) W]) 1
    [.atom 0, .neg (.atom 0)] [] rfl) (by v0m) (by v0m)

/-- `V⁰` proves mutual exclusivity of `reachCertForm` and `nonReachCertForm` (even across distinct
certificate strings `W₁` and `W₂`). -/
def v0_reachCert_and_nonReachCert_disjoint (E W₁ W₂ : Nat) (aTerm sTerm tTerm : NumTerm) :
    V0ExtProof [reachCertForm E W₁ aTerm sTerm tTerm, nonReachCertForm E W₂ aTerm sTerm tTerm,
      .lt sTerm aTerm, .lt tTerm aTerm] [] :=
  ldWL (v0_nonReachCert_refutes_any_path E W₂ W₁ aTerm aTerm sTerm tTerm)
    (by dsimp only [reachCertForm, isShortPathForm]; v0m)


/-! ## Section 3: Immerman–Szelepcsényi & `coSTCONN` Reflection Inside `VNL` -/

/-- Comprehension bit predicate packing `(R, N)` into a single certificate string `W` of length
`certLenTerm aTerm = rLenTerm aTerm + nLenTerm aTerm`. -/
def packCertPsi (R N : Nat) (aTerm : NumTerm) (idxVar : Nat) : SigmaB0Form :=
  let kv := max idxVar aTerm.maxVar + 1
  .or (.and (.lt (.var idxVar) (rLenTerm aTerm)) (.mem (.var idxVar) R))
    (.bEx kv (nLenTerm aTerm)
      (.and (.eq (.var idxVar) (.add (rLenTerm aTerm) (.var kv))) (.mem (.var kv) N)))

/-- Full `Σ^B_0`-comprehension formula `∀ idx < certLenTerm aTerm, W[idx] ↔ packCertPsi R N aTerm idx`. -/
def packCertCompForm (R N W : Nat) (aTerm : NumTerm) (idxVar : Nat) : SigmaB0Form :=
  .bAll idxVar (certLenTerm aTerm) (.iff (.mem (.var idxVar) W) (packCertPsi R N aTerm idxVar))

private def v0_packCert_left (R N W : Nat) (aTerm jTerm : NumTerm)
    (idxVar : Nat) (hidx : aTerm.maxVar < idxVar) :
    V0ExtProof [packCertCompForm R N W aTerm idxVar, .lt jTerm (rLenTerm aTerm)]
      [(SigmaB0Form.mem jTerm W).iff (.mem jTerm R)] := by
  let kv := max idxVar aTerm.maxVar + 1
  let kf := max kv jTerm.maxVar + 1
  let inst := (SigmaB0Form.mem jTerm W).iff
    (.or (.and (.lt jTerm (rLenTerm aTerm)) (.mem jTerm R))
      (.bEx kf (nLenTerm aTerm)
        (.and (.eq jTerm (.add (rLenTerm aTerm) (.var kf))) (.mem (.var kf) N))))
  refine v0Cut1 (.lt jTerm (certLenTerm aTerm))
    (v0A1 (.lt jTerm (rLenTerm aTerm)) (.lt jTerm (certLenTerm aTerm)) rfl rfl
      fun _ _ h => by dsimp only [satArithAtomP, certLenTerm, NumTerm.evalLen] at *; omega) ?_
  refine v0SwapL _ _ (v0BAllUse idxVar (certLenTerm aTerm) jTerm
    ((SigmaB0Form.mem (.var idxVar) W).iff (packCertPsi R N aTerm idxVar)) inst
    (by
      set s1 := updateEnv NumTerm.var idxVar jTerm
      have ha : ∀ ρ L, evalSub s1 ρ L aTerm = evalSub NumTerm.var ρ L aTerm := fun ρ L => by
        rw [evalSub_upd1_fresh idxVar (by omega), evalSub_id_eq]
      have hj : ∀ ρ L, evalSub s1 ρ L (.var idxVar) = evalSub NumTerm.var ρ L jTerm := fun _ _ => by
        rw [evalSub_id_eq]; dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]
      refine sameShape_iff ⟨rfl, fun ρ L _ => hj ρ L⟩
        ⟨⟨fun ρ L _ => by
            dsimp only [rLenTerm]
            simp only [evalSub_mul_eq, evalSub_add_eq, evalSub_one_eq, hj ρ L, ha ρ L],
          ⟨rfl, fun ρ L _ => hj ρ L⟩⟩,
         ⟨fun ρ L _ => by
            dsimp only [nLenTerm]
            simp only [evalSub_mul_eq, evalSub_add_eq, evalSub_one_eq, ha ρ L],
          fun sk => ?_⟩⟩
      set e1 := updateEnv s1 kv sk; set e2 := updateEnv NumTerm.var kf sk
      have hae : ∀ ρ L, evalSub e1 ρ L aTerm = evalSub e2 ρ L aTerm := fun ρ L => by
        rw [evalSub_upd2_fresh_id idxVar kv hidx (by dsimp +zetaDelta only []; omega),
            evalSub_upd1_fresh kf (by dsimp +zetaDelta only []; omega)]
      have hje : ∀ ρ L, evalSub e1 ρ L (.var idxVar) = evalSub e2 ρ L jTerm := fun ρ L => by
        rw [evalSub_upd1_fresh kf (t := jTerm) (by dsimp +zetaDelta only []; omega)]
        dsimp only [e1, s1, evalSub, NumTerm.evalLen]
        rw [updateEnv_ne _ _ (show idxVar ≠ kv by dsimp +zetaDelta only []; omega), updateEnv_same]
      have hke : ∀ ρ L, evalSub e1 ρ L (.var kv) = evalSub e2 ρ L (.var kf) := fun _ _ => by
        dsimp only [e1, e2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
      exact ⟨fun ρ L _ => by
          dsimp only [rLenTerm]
          simp only [evalSub_add_eq, evalSub_mul_eq, evalSub_one_eq, hje ρ L, hae ρ L]; rw [hke ρ L],
        ⟨rfl, fun ρ L _ => hke ρ L⟩⟩)
    (v0W (.ax (.lt jTerm (certLenTerm aTerm))) (by v0m) (by v0m)) ?_)
  refine v0IffR _ _ ?_ ?_
  · refine v0Cut1 (.or (.and (.lt jTerm (rLenTerm aTerm)) (.mem jTerm R))
        (.bEx kf (nLenTerm aTerm)
          (.and (.eq jTerm (.add (rLenTerm aTerm) (.var kf))) (.mem (.var kf) N))))
      (ldIffMP _ _ (v0W (.ax inst) (by v0m) (by v0m))
        (v0W (.ax (.mem jTerm W)) (by v0m) (by v0m))) ?_
    refine .orL _ _ (v0AndL _ _ (v0W (.ax (.mem jTerm R)) (by v0m) (by v0m))) ?_
    exact ldBExElimBnd kf (nLenTerm aTerm) _ kf
      (fun k => .and (.eq jTerm (.add (rLenTerm aTerm) (.var k))) (.mem (.var k) N))
      (fun k _ => ⟨fun ρ L _ => by
          dsimp only [rLenTerm]
          simp only [evalSub_add_eq, evalSub_mul_eq, evalSub_one_eq]
          rw [evalSub_upd1_fresh kf (t := jTerm) (by dsimp +zetaDelta only []; omega),
              evalSub_upd1_fresh kf (t := aTerm) (by dsimp +zetaDelta only []; omega),
              evalSub_id_eq, evalSub_id_eq]
          dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl,
        ⟨rfl, fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl⟩⟩)
      fun k _ => v0SwapL _ _ (v0AndL _ _
        (v0ABot2 (.lt jTerm (rLenTerm aTerm)) (.eq jTerm (.add (rLenTerm aTerm) (.var k))) rfl rfl
          fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega))
  · exact ldIffMPR _ _ (v0W (.ax inst) (by v0m) (by v0m))
      (.orR₁ _ _ (.andR _ _
        (v0W (.ax (.lt jTerm (rLenTerm aTerm))) (by v0m) (by v0m))
        (v0W (.ax (.mem jTerm R)) (by v0m) (by v0m))))

private def v0_packCert_right (R N W : Nat) (aTerm kTerm : NumTerm)
    (idxVar : Nat) (hidx : aTerm.maxVar < idxVar) :
    V0ExtProof [packCertCompForm R N W aTerm idxVar, .lt kTerm (nLenTerm aTerm)]
      [(SigmaB0Form.mem (.add (rLenTerm aTerm) kTerm) W).iff (.mem kTerm N)] := by
  let jTerm := NumTerm.add (rLenTerm aTerm) kTerm
  let kv := max idxVar aTerm.maxVar + 1
  let kf := max kv jTerm.maxVar + 1
  let inst := (SigmaB0Form.mem jTerm W).iff
    (.or (.and (.lt jTerm (rLenTerm aTerm)) (.mem jTerm R))
      (.bEx kf (nLenTerm aTerm)
        (.and (.eq jTerm (.add (rLenTerm aTerm) (.var kf))) (.mem (.var kf) N))))
  refine v0Cut1 (.lt jTerm (certLenTerm aTerm))
    (v0A1 (.lt kTerm (nLenTerm aTerm)) (.lt jTerm (certLenTerm aTerm)) rfl rfl
      fun _ _ h => by dsimp only [satArithAtomP, jTerm, certLenTerm, NumTerm.evalLen] at *; omega) ?_
  refine v0SwapL _ _ (v0BAllUse idxVar (certLenTerm aTerm) jTerm
    ((SigmaB0Form.mem (.var idxVar) W).iff (packCertPsi R N aTerm idxVar)) inst
    (by
      set s1 := updateEnv NumTerm.var idxVar jTerm
      have ha : ∀ ρ L, evalSub s1 ρ L aTerm = evalSub NumTerm.var ρ L aTerm := fun ρ L => by
        rw [evalSub_upd1_fresh idxVar (by omega), evalSub_id_eq]
      have hj : ∀ ρ L, evalSub s1 ρ L (.var idxVar) = evalSub NumTerm.var ρ L jTerm := fun _ _ => by
        rw [evalSub_id_eq]; dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]
      refine sameShape_iff ⟨rfl, fun ρ L _ => hj ρ L⟩
        ⟨⟨fun ρ L _ => by
            dsimp only [rLenTerm]
            simp only [evalSub_mul_eq, evalSub_add_eq, evalSub_one_eq, hj ρ L, ha ρ L],
          ⟨rfl, fun ρ L _ => hj ρ L⟩⟩,
         ⟨fun ρ L _ => by
            dsimp only [nLenTerm]
            simp only [evalSub_mul_eq, evalSub_add_eq, evalSub_one_eq, ha ρ L],
          fun sk => ?_⟩⟩
      set e1 := updateEnv s1 kv sk; set e2 := updateEnv NumTerm.var kf sk
      have hae : ∀ ρ L, evalSub e1 ρ L aTerm = evalSub e2 ρ L aTerm := fun ρ L => by
        rw [evalSub_upd2_fresh_id idxVar kv hidx (by dsimp +zetaDelta only []; omega),
            evalSub_upd1_fresh kf (by dsimp +zetaDelta only []; omega)]
      have hje : ∀ ρ L, evalSub e1 ρ L (.var idxVar) = evalSub e2 ρ L jTerm := fun ρ L => by
        rw [evalSub_upd1_fresh kf (t := jTerm) (by dsimp +zetaDelta only []; omega)]
        dsimp only [e1, s1, evalSub, NumTerm.evalLen]
        rw [updateEnv_ne _ _ (show idxVar ≠ kv by dsimp +zetaDelta only []; omega), updateEnv_same]
      have hke : ∀ ρ L, evalSub e1 ρ L (.var kv) = evalSub e2 ρ L (.var kf) := fun _ _ => by
        dsimp only [e1, e2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
      exact ⟨fun ρ L _ => by
          dsimp only [rLenTerm]
          simp only [evalSub_add_eq, evalSub_mul_eq, evalSub_one_eq, hje ρ L, hae ρ L]; rw [hke ρ L],
        ⟨rfl, fun ρ L _ => hke ρ L⟩⟩)
    (v0W (.ax (.lt jTerm (certLenTerm aTerm))) (by v0m) (by v0m)) ?_)
  refine v0IffR _ _ ?_ ?_
  · refine v0Cut1 (.or (.and (.lt jTerm (rLenTerm aTerm)) (.mem jTerm R))
        (.bEx kf (nLenTerm aTerm)
          (.and (.eq jTerm (.add (rLenTerm aTerm) (.var kf))) (.mem (.var kf) N))))
      (ldIffMP _ _ (v0W (.ax inst) (by v0m) (by v0m))
        (v0W (.ax (.mem jTerm W)) (by v0m) (by v0m))) ?_
    refine .orL _ _
      (v0AndL _ _ (v0ABot1 (.lt jTerm (rLenTerm aTerm)) rfl
        fun _ _ h => by dsimp only [satArithAtomP, jTerm, NumTerm.evalLen] at *; omega)) ?_
    refine ldBExElimBnd kf (nLenTerm aTerm) _ kf
      (fun k => .and (.eq jTerm (.add (rLenTerm aTerm) (.var k))) (.mem (.var k) N))
      (fun k _ => ⟨fun ρ L _ => by
          dsimp only [rLenTerm]
          simp only [evalSub_add_eq, evalSub_mul_eq, evalSub_one_eq]
          rw [evalSub_upd1_fresh kf (t := jTerm) (by dsimp +zetaDelta only []; omega),
              evalSub_upd1_fresh kf (t := aTerm) (by dsimp +zetaDelta only []; omega),
              evalSub_id_eq, evalSub_id_eq]
          dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl,
        ⟨rfl, fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl⟩⟩)
      fun k _ => v0SwapL _ _ (v0AndL _ _ ?_)
    exact v0MemTransfer N (.var k) kTerm
      (v0A1 (.eq jTerm (.add (rLenTerm aTerm) (.var k))) (.eq (.var k) kTerm) rfl rfl
        fun _ _ h => by dsimp only [satArithAtomP, jTerm, NumTerm.evalLen] at *; omega)
      (v0W (.ax (.mem (.var k) N)) (by v0m) (by v0m))
  · refine v0Cut1 (.bEx kf (nLenTerm aTerm)
        (.and (.eq jTerm (.add (rLenTerm aTerm) (.var kf))) (.mem (.var kf) N)))
      (v0BExWit kf (nLenTerm aTerm) kTerm
        (.and (.eq jTerm (.add (rLenTerm aTerm) (.var kf))) (.mem (.var kf) N))
        (.and (.eq jTerm jTerm) (.mem kTerm N))
        ⟨fun ρ L _ => by
            dsimp only [jTerm, rLenTerm]
            simp only [evalSub_add_eq, evalSub_mul_eq, evalSub_one_eq]
            rw [evalSub_upd1_fresh kf (t := aTerm) (by dsimp +zetaDelta only []; omega),
                evalSub_upd1_fresh kf (t := kTerm)
                  (by dsimp +zetaDelta only [jTerm, NumTerm.maxVar]; omega)]
            dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]
            exact iff_of_true rfl trivial,
          ⟨rfl, fun _ _ _ => by
            rw [evalSub_id_eq]; dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]⟩⟩
        (v0W (.ax (.lt kTerm (nLenTerm aTerm))) (by v0m) (by v0m))
        (.andR _ _
          (v0ATrue (.eq jTerm jTerm) rfl (fun _ _ => rfl) List.mem_cons_self)
          (v0W (.ax (.mem kTerm N)) (by v0m) (by v0m)))) ?_
    exact ldIffMPR _ _ (v0W (.ax inst) (by v0m) (by v0m))
      (.orR₂ _ _ (v0W (.ax (.bEx kf (nLenTerm aTerm)
        (.and (.eq jTerm (.add (rLenTerm aTerm) (.var kf))) (.mem (.var kf) N)))) (by v0m) (by v0m)))

private def v0_packCert_bfsReach (E R N W : Nat) (aTerm sTerm : NumTerm)
    (idxVar : Nat) (hidx : aTerm.maxVar < idxVar) :
    V0ExtProof [bfsReachForm E R aTerm sTerm, packCertCompForm R N W aTerm idxVar]
      [bfsReachForm E W aTerm sTerm] := by
  let dv := max aTerm.maxVar sTerm.maxVar + 1
  let vv := dv + 1; let uv := vv + 1
  refine .andR _ _ ?_ ?_
  · refine ldBAllIntroBnd vv aTerm ((SigmaB0Form.mem (.var vv) W).iff (.eq (.var vv) sTerm))
      (max idxVar uv)
      (fun v => (SigmaB0Form.mem (.var v) W).iff (.eq (.var v) sTerm))
      (fun v _ => sameShape_iff
        ⟨rfl, fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl⟩
        (fun ρ L _ => by
          rw [evalSub_upd1_fresh vv (t := sTerm) (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
          dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl))
      fun v _ => ?_
    refine v0Cut1 (.lt (.var v) (rLenTerm aTerm))
      (v0A1 (.lt (.var v) aTerm) (.lt (.var v) (rLenTerm aTerm)) rfl rfl fun ρ L h => by
        dsimp only [satArithAtomP, rLenTerm, NumTerm.evalLen] at *
        have h0 := rect_idx_lt (d := 0) (L := aTerm.evalLen ρ L + 1) (by omega) h
        omega) ?_
    refine v0Cut1 ((SigmaB0Form.mem (.var v) W).iff (.mem (.var v) R))
      (v0W (v0_packCert_left R N W aTerm (.var v) idxVar hidx) (by v0m) (by v0m)) ?_
    refine v0Cut1 ((SigmaB0Form.mem (.var v) R).iff (.eq (.var v) sTerm))
      (v0W (v0_bfsReach_base E R aTerm sTerm (.var v)) (by v0m) (by v0m)) ?_
    exact v0W (buildV0ExtTT (v0EnvOf [.mem (.var v) W, .mem (.var v) R, .eq (.var v) sTerm]) 3
      [.iff (.atom 0) (.atom 1), .iff (.atom 1) (.atom 2)] [.iff (.atom 0) (.atom 2)] rfl)
      (by v0m) (by v0m)
  · refine ldBAllIntroBnd dv aTerm
      (.bAll vv aTerm
        (.iff (.mem (bfsReachIdx aTerm (.add (.var dv) .one) (.var vv)) W)
          (.or (.mem (bfsReachIdx aTerm (.var dv) (.var vv)) W)
            (.bEx uv aTerm
              (.and (.mem (bfsReachIdx aTerm (.var dv) (.var uv)) W)
                (.mem (bfsReachIdx aTerm (.var uv) (.var vv)) E))))))
      (max idxVar uv)
      (fun d => .bAll vv aTerm
        (.iff (.mem (bfsReachIdx aTerm (.add (.var d) .one) (.var vv)) W)
          (.or (.mem (bfsReachIdx aTerm (.var d) (.var vv)) W)
            (.bEx uv aTerm
              (.and (.mem (bfsReachIdx aTerm (.var d) (.var uv)) W)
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
            ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha1 ρ L)
              (by simp only [evalSub_add_eq, evalSub_one_eq]; rw [hd1 ρ L]) (hv1 ρ L)⟩
            ⟨⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha1 ρ L) (hd1 ρ L) (hv1 ρ L)⟩,
              ⟨fun ρ L _ => ha1 ρ L, fun su => ⟨⟨rfl, fun ρ L _ => bfsReachIdx_evalSub
                  (by rw [evalSub_upd1_congr e1 uv su aTerm (by dsimp +zetaDelta only []; omega),
                          evalSub_upd1_congr e2 uv su aTerm (by dsimp +zetaDelta only []; omega), ha1 ρ L])
                  (by dsimp only [evalSub, NumTerm.evalLen]
                      rw [updateEnv_ne _ _ (show dv ≠ uv by dsimp +zetaDelta only []; omega),
                          updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd ⊢; omega)]; exact hd1 ρ L)
                  (by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])⟩,
                ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub
                  (by rw [evalSub_upd1_congr e1 uv su aTerm (by dsimp +zetaDelta only []; omega),
                          evalSub_upd1_congr e2 uv su aTerm (by dsimp +zetaDelta only []; omega), ha1 ρ L])
                  (by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])
                  (by dsimp only [evalSub, NumTerm.evalLen]
                      rw [updateEnv_ne _ _ (show vv ≠ uv by dsimp +zetaDelta only []; omega),
                          updateEnv_ne _ _ (show vv ≠ uv by dsimp +zetaDelta only []; omega)]; exact hv1 ρ L)⟩⟩⟩⟩⟩)
      fun d hd => ldBAllIntroBnd vv aTerm
        (.iff (.mem (bfsReachIdx aTerm (.add (.var d) .one) (.var vv)) W)
          (.or (.mem (bfsReachIdx aTerm (.var d) (.var vv)) W)
            (.bEx uv aTerm
              (.and (.mem (bfsReachIdx aTerm (.var d) (.var uv)) W)
                (.mem (bfsReachIdx aTerm (.var uv) (.var vv)) E)))))
        d
        (fun v => .iff (.mem (bfsReachIdx aTerm (.add (.var d) .one) (.var v)) W)
          (.or (.mem (bfsReachIdx aTerm (.var d) (.var v)) W)
            (.bEx uv aTerm
              (.and (.mem (bfsReachIdx aTerm (.var d) (.var uv)) W)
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
            ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha1 ρ L)
              (by simp only [evalSub_add_eq, evalSub_one_eq]; rw [hd1 ρ L]) (hv1 ρ L)⟩
            ⟨⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha1 ρ L) (hd1 ρ L) (hv1 ρ L)⟩,
              ⟨fun ρ L _ => ha1 ρ L, fun su => ⟨⟨rfl, fun ρ L _ => bfsReachIdx_evalSub
                  (by rw [evalSub_upd1_congr e1 uv su aTerm (by dsimp +zetaDelta only []; omega),
                          evalSub_upd1_congr NumTerm.var uv su aTerm (by dsimp +zetaDelta only []; omega), ha1 ρ L])
                  (by dsimp only [e1, evalSub, NumTerm.evalLen]
                      rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd ⊢; omega),
                          updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd ⊢; omega),
                          updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd ⊢; omega)])
                  (by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])⟩,
                ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub
                  (by rw [evalSub_upd1_congr e1 uv su aTerm (by dsimp +zetaDelta only []; omega),
                          evalSub_upd1_congr NumTerm.var uv su aTerm (by dsimp +zetaDelta only []; omega), ha1 ρ L])
                  (by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])
                  (by dsimp only [e1, evalSub, NumTerm.evalLen]
                      rw [updateEnv_ne _ _ (show vv ≠ uv by dsimp +zetaDelta only []; omega), updateEnv_same,
                          updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd hv ⊢; omega)])⟩⟩⟩⟩)
        fun v hv => ?_
    let dT := NumTerm.var d; let d1 := NumTerm.add dT .one; let vT := NumTerm.var v
    let idx1 := bfsReachIdx aTerm d1 vT; let idx0 := bfsReachIdx aTerm dT vT
    refine v0Cut1 (.lt idx1 (rLenTerm aTerm))
      (v0A2 (.lt dT aTerm) (.lt vT aTerm) (.lt idx1 (rLenTerm aTerm)) rfl rfl rfl
        fun _ _ h1 h2 => rect_idx_lt (by dsimp only [satArithAtomP, d1, NumTerm.evalLen] at *; omega) h2) ?_
    refine v0Cut1 (.lt idx0 (rLenTerm aTerm))
      (v0A2 (.lt dT aTerm) (.lt vT aTerm) (.lt idx0 (rLenTerm aTerm)) rfl rfl rfl
        fun _ _ h1 h2 => rect_idx_lt (by dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega) h2) ?_
    refine v0Cut1 ((SigmaB0Form.mem idx1 W).iff (.mem idx1 R))
      (v0W (v0_packCert_left R N W aTerm idx1 idxVar hidx) (by v0m) (by v0m)) ?_
    refine v0Cut1 ((SigmaB0Form.mem idx0 W).iff (.mem idx0 R))
      (v0W (v0_packCert_left R N W aTerm idx0 idxVar hidx) (by v0m) (by v0m)) ?_
    let uF := v + 1
    let stepR := (SigmaB0Form.mem idx1 R).iff
      (.or (.mem idx0 R)
        (.bEx uF aTerm (.and (.mem (bfsReachIdx aTerm dT (.var uF)) R)
          (.mem (bfsReachIdx aTerm (.var uF) vT) E))))
    refine v0Cut1 stepR
      (v0W (v0_bfsReach_step E R aTerm sTerm dT vT uF
        (by dsimp +zetaDelta only [NumTerm.maxVar] at hd hv ⊢; omega)) (by v0m) (by v0m)) ?_
    refine v0IffR _ _ ?_ ?_
    · refine v0Cut1 (.mem idx1 R)
        (ldIffMP _ _ (v0W (.ax ((SigmaB0Form.mem idx1 W).iff (.mem idx1 R))) (by v0m) (by v0m))
          (v0W (.ax (.mem idx1 W)) (by v0m) (by v0m))) ?_
      refine v0Cut1 (.or (.mem idx0 R)
          (.bEx uF aTerm (.and (.mem (bfsReachIdx aTerm dT (.var uF)) R)
            (.mem (bfsReachIdx aTerm (.var uF) vT) E))))
        (ldIffMP _ _ (v0W (.ax stepR) (by v0m) (by v0m)) (v0W (.ax (.mem idx1 R)) (by v0m) (by v0m))) ?_
      refine .orL _ _
        (.orR₁ _ _ (ldIffMPR _ _
          (v0W (.ax ((SigmaB0Form.mem idx0 W).iff (.mem idx0 R))) (by v0m) (by v0m))
          (v0W (.ax (.mem idx0 R)) (by v0m) (by v0m)))) ?_
      refine ldBExElimBnd uF aTerm _ uF
        (fun u => .and (.mem (bfsReachIdx aTerm dT (.var u)) R)
          (.mem (bfsReachIdx aTerm (.var u) vT) E))
        (fun u _ => ⟨⟨rfl, fun ρ L _ => bfsReachIdx_evalSub
            (by rw [evalSub_upd1_fresh uF (t := aTerm) (by dsimp +zetaDelta only [] at hd hv ⊢; omega),
                    evalSub_id_eq])
            (by dsimp only [dT, evalSub, NumTerm.evalLen]
                rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd hv ⊢; omega)]; rfl)
            (by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)⟩,
          ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub
            (by rw [evalSub_upd1_fresh uF (t := aTerm) (by dsimp +zetaDelta only [] at hd hv ⊢; omega),
                    evalSub_id_eq])
            (by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)
            (by dsimp only [vT, evalSub, NumTerm.evalLen]
                rw [updateEnv_ne _ _ (by dsimp +zetaDelta only []; omega)]; rfl)⟩⟩)
        fun u _ => v0SwapL _ _ (v0AndL _ _ (.orR₂ _ _ ?_))
      let idxU := bfsReachIdx aTerm dT (.var u)
      refine v0Cut1 (.lt idxU (rLenTerm aTerm))
        (v0A2 (.lt dT aTerm) (.lt (.var u) aTerm) (.lt idxU (rLenTerm aTerm)) rfl rfl rfl
          fun _ _ h1 h2 => rect_idx_lt (by dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega) h2) ?_
      refine v0Cut1 ((SigmaB0Form.mem idxU W).iff (.mem idxU R))
        (v0W (v0_packCert_left R N W aTerm idxU idxVar hidx) (by v0m) (by v0m)) ?_
      refine v0Cut1 (.mem idxU W)
        (ldIffMPR _ _ (v0W (.ax ((SigmaB0Form.mem idxU W).iff (.mem idxU R))) (by v0m) (by v0m))
          (v0W (.ax (.mem idxU R)) (by v0m) (by v0m))) ?_
      exact v0BExWit uv aTerm (.var u)
        (.and (.mem (bfsReachIdx aTerm dT (.var uv)) W) (.mem (bfsReachIdx aTerm (.var uv) vT) E))
        (.and (.mem idxU W) (.mem (bfsReachIdx aTerm (.var u) vT) E))
        ⟨⟨rfl, fun ρ L _ => bfsReachIdx_evalSub
            (by rw [evalSub_upd1_fresh uv (t := aTerm) (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
            (by dsimp only [dT, evalSub, NumTerm.evalLen]
                rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd ⊢; omega)]; rfl)
            (by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)⟩,
         ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub
            (by rw [evalSub_upd1_fresh uv (t := aTerm) (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
            (by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)
            (by dsimp only [vT, evalSub, NumTerm.evalLen]
                rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd hv ⊢; omega)]; rfl)⟩⟩
        (v0W (.ax (.lt (.var u) aTerm)) (by v0m) (by v0m))
        (.andR _ _ (v0W (.ax (.mem idxU W)) (by v0m) (by v0m))
          (v0W (.ax (.mem (bfsReachIdx aTerm (.var u) vT) E)) (by v0m) (by v0m)))
    · refine .orL _ _ ?_ ?_
      · refine v0Cut1 (.mem idx0 R)
          (ldIffMP _ _ (v0W (.ax ((SigmaB0Form.mem idx0 W).iff (.mem idx0 R))) (by v0m) (by v0m))
            (v0W (.ax (.mem idx0 W)) (by v0m) (by v0m))) ?_
        refine v0Cut1 (.mem idx1 R)
          (ldIffMPR _ _ (v0W (.ax stepR) (by v0m) (by v0m))
            (.orR₁ _ _ (v0W (.ax (.mem idx0 R)) (by v0m) (by v0m)))) ?_
        exact ldIffMPR _ _ (v0W (.ax ((SigmaB0Form.mem idx1 W).iff (.mem idx1 R))) (by v0m) (by v0m))
          (v0W (.ax (.mem idx1 R)) (by v0m) (by v0m))
      · refine ldBExElimBnd uv aTerm _ uF
          (fun u => .and (.mem (bfsReachIdx aTerm dT (.var u)) W)
            (.mem (bfsReachIdx aTerm (.var u) vT) E))
          (fun u _ => ⟨⟨rfl, fun ρ L _ => bfsReachIdx_evalSub
              (by rw [evalSub_upd1_fresh uv (t := aTerm) (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
              (by dsimp only [dT, evalSub, NumTerm.evalLen]
                  rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd ⊢; omega)]; rfl)
              (by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)⟩,
            ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub
              (by rw [evalSub_upd1_fresh uv (t := aTerm) (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
              (by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)
              (by dsimp only [vT, evalSub, NumTerm.evalLen]
                  rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd hv ⊢; omega)]; rfl)⟩⟩)
          fun u hu => v0SwapL _ _ (v0AndL _ _ ?_)
        let idxU := bfsReachIdx aTerm dT (.var u)
        refine v0Cut1 (.lt idxU (rLenTerm aTerm))
          (v0A2 (.lt dT aTerm) (.lt (.var u) aTerm) (.lt idxU (rLenTerm aTerm)) rfl rfl rfl
            fun _ _ h1 h2 => rect_idx_lt (by dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega) h2) ?_
        refine v0Cut1 ((SigmaB0Form.mem idxU W).iff (.mem idxU R))
          (v0W (v0_packCert_left R N W aTerm idxU idxVar hidx) (by v0m) (by v0m)) ?_
        refine v0Cut1 (.mem idxU R)
          (ldIffMP _ _ (v0W (.ax ((SigmaB0Form.mem idxU W).iff (.mem idxU R))) (by v0m) (by v0m))
            (v0W (.ax (.mem idxU W)) (by v0m) (by v0m))) ?_
        refine v0Cut1 (.mem idx1 R)
          (ldIffMPR _ _ (v0W (.ax stepR) (by v0m) (by v0m))
            (.orR₂ _ _ (v0BExWit uF aTerm (.var u)
              (.and (.mem (bfsReachIdx aTerm dT (.var uF)) R) (.mem (bfsReachIdx aTerm (.var uF) vT) E))
              (.and (.mem idxU R) (.mem (bfsReachIdx aTerm (.var u) vT) E))
              ⟨⟨rfl, fun ρ L _ => bfsReachIdx_evalSub
                  (by rw [evalSub_upd1_fresh uF (t := aTerm) (by dsimp +zetaDelta only [] at hd hv ⊢; omega),
                          evalSub_id_eq])
                  (by dsimp only [dT, evalSub, NumTerm.evalLen]
                      rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd hv ⊢; omega)]; rfl)
                  (by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)⟩,
               ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub
                  (by rw [evalSub_upd1_fresh uF (t := aTerm) (by dsimp +zetaDelta only [] at hd hv ⊢; omega),
                          evalSub_id_eq])
                  (by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)
                  (by dsimp only [vT, evalSub, NumTerm.evalLen]
                      rw [updateEnv_ne _ _ (by dsimp +zetaDelta only []; omega)]; rfl)⟩⟩
              (v0W (.ax (.lt (.var u) aTerm)) (by v0m) (by v0m))
              (.andR _ _ (v0W (.ax (.mem idxU R)) (by v0m) (by v0m))
                (v0W (.ax (.mem (bfsReachIdx aTerm (.var u) vT) E)) (by v0m) (by v0m)))))) ?_
        exact ldIffMPR _ _ (v0W (.ax ((SigmaB0Form.mem idx1 W).iff (.mem idx1 R))) (by v0m) (by v0m))
          (v0W (.ax (.mem idx1 R)) (by v0m) (by v0m))

private def v0_packCert_certIndCount (R N W : Nat) (aTerm : NumTerm)
    (idxVar : Nat) (hidx : aTerm.maxVar < idxVar) :
    V0ExtProof [indCountForm R N aTerm, packCertCompForm R N W aTerm idxVar]
      [certIndCountForm W aTerm] := by
  let dv := aTerm.maxVar + 1; let iv := dv + 1; let cv := iv + 1; let pv := cv + 1
  let a1 := NumTerm.add aTerm .one
  refine .andR _ _ ?_ ?_
  · refine ldBAllIntroBnd dv a1
      (.bAll cv a1 (.iff (.mem (certCountIdx aTerm (.var dv) .zero (.var cv)) W) (.eq (.var cv) .zero)))
      (max idxVar pv)
      (fun d => .bAll cv a1
        (.iff (.mem (certCountIdx aTerm (.var d) .zero (.var cv)) W) (.eq (.var cv) .zero)))
      (fun d hd => ⟨fun ρ L _ => by
          simp only [a1, evalSub_add_eq, evalSub_one_eq,
            evalSub_upd1_fresh dv (t := aTerm) (by dsimp +zetaDelta only []; omega) (.var d) ρ L, evalSub_id_eq],
        fun sc => by
          set e1 := updateEnv (updateEnv NumTerm.var dv (.var d)) cv sc
          set e2 := updateEnv NumTerm.var cv sc
          have ha1 : ∀ ρ L, evalSub e1 ρ L aTerm = evalSub e2 ρ L aTerm := fun ρ L => by
            rw [evalSub_upd2_fresh_id dv cv (by dsimp +zetaDelta only []; omega)
                  (by dsimp +zetaDelta only []; omega),
                evalSub_upd1_fresh cv (by dsimp +zetaDelta only []; omega)]
          have hd1 : ∀ ρ L, evalSub e1 ρ L (.var dv) = evalSub e2 ρ L (.var d) := fun _ _ => by
            dsimp only [e1, e2, evalSub, NumTerm.evalLen]
            rw [updateEnv_ne _ _ (show dv ≠ cv by dsimp +zetaDelta only []; omega), updateEnv_same,
                updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd ⊢; omega)]
          have hc1 : ∀ ρ L, evalSub e1 ρ L (.var cv) = evalSub e2 ρ L (.var cv) := fun _ _ => by
            dsimp only [e1, e2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
          exact sameShape_iff
            ⟨rfl, fun ρ L _ => certCountIdx_evalSub (ha1 ρ L) (hd1 ρ L) rfl (hc1 ρ L)⟩
            (fun ρ L _ => by simp only [evalSub_zero_eq, hc1 ρ L])⟩)
      fun d hd => ldBAllIntroBnd cv a1
        (.iff (.mem (certCountIdx aTerm (.var d) .zero (.var cv)) W) (.eq (.var cv) .zero))
        d
        (fun c => .iff (.mem (certCountIdx aTerm (.var d) .zero (.var c)) W) (.eq (.var c) .zero))
        (fun c _ => by
          set s1 := updateEnv NumTerm.var cv (.var c)
          have ha : ∀ ρ L, evalSub s1 ρ L aTerm = evalSub NumTerm.var ρ L aTerm := fun ρ L => by
            rw [evalSub_upd1_fresh cv (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
          have hd' : ∀ ρ L, evalSub s1 ρ L (.var d) = evalSub NumTerm.var ρ L (.var d) := fun _ _ => by
            dsimp only [s1, evalSub, NumTerm.evalLen]
            rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd ⊢; omega)]; rfl
          have hc' : ∀ ρ L, evalSub s1 ρ L (.var cv) = evalSub NumTerm.var ρ L (.var c) := fun _ _ => by
            dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl
          exact sameShape_iff
            ⟨rfl, fun ρ L _ => certCountIdx_evalSub (ha ρ L) (hd' ρ L) rfl (hc' ρ L)⟩
            (fun ρ L _ => by simp only [evalSub_zero_eq, hc' ρ L]))
        fun c _ => ?_
    let k0 := indCountIdx aTerm (.var d) .zero (.var c)
    refine v0Cut1 (.lt k0 (nLenTerm aTerm))
      (v0A2 (.lt (.var d) a1) (.lt (.var c) a1) (.lt k0 (nLenTerm aTerm)) rfl rfl rfl
        fun _ _ h1 h2 => by
          dsimp only [satArithAtomP, k0, indCountIdx, nLenTerm, a1, NumTerm.evalLen] at *
          exact rect_idx_lt (by omega) (pair_lt_sq h1 h2)) ?_
    refine v0Cut1 ((SigmaB0Form.mem (certCountIdx aTerm (.var d) .zero (.var c)) W).iff (.mem k0 N))
      (v0W (v0_packCert_right R N W aTerm k0 idxVar hidx) (by v0m) (by dsimp only [certCountIdx]; v0m)) ?_
    refine v0Cut1 ((SigmaB0Form.mem k0 N).iff (.eq (.var c) .zero))
      (v0W (v0_indCount_base R N aTerm (.var d) (.var c)) (by v0m) (by v0m)) ?_
    exact v0W (buildV0ExtTT
      (v0EnvOf [.mem (certCountIdx aTerm (.var d) .zero (.var c)) W, .mem k0 N, .eq (.var c) .zero]) 3
      [.iff (.atom 0) (.atom 1), .iff (.atom 1) (.atom 2)] [.iff (.atom 0) (.atom 2)] rfl)
      (by v0m) (by v0m)
  · refine ldBAllIntroBnd dv a1
      (.bAll iv aTerm (.bAll cv a1
        (.iff (.mem (certCountIdx aTerm (.var dv) (.add (.var iv) .one) (.var cv)) W)
          (.bEx pv a1
            (.and (.mem (certCountIdx aTerm (.var dv) (.var iv) (.var pv)) W)
              (countStepForm W (bfsReachIdx aTerm (.var dv) (.var iv)) (.var pv) (.var cv)))))))
      (max idxVar pv)
      (fun d => .bAll iv aTerm (.bAll cv a1
        (.iff (.mem (certCountIdx aTerm (.var d) (.add (.var iv) .one) (.var cv)) W)
          (.bEx pv a1
            (.and (.mem (certCountIdx aTerm (.var d) (.var iv) (.var pv)) W)
              (countStepForm W (bfsReachIdx aTerm (.var d) (.var iv)) (.var pv) (.var cv)))))))
      (fun d hd => ⟨fun ρ L _ => by
          rw [evalSub_upd1_fresh dv (t := aTerm) (by dsimp +zetaDelta only []; omega), evalSub_id_eq],
        fun si => ⟨fun ρ L _ => by
            simp only [a1, evalSub_add_eq, evalSub_one_eq]
            rw [evalSub_upd2_fresh_id dv iv (by dsimp +zetaDelta only []; omega)
                  (by dsimp +zetaDelta only []; omega),
                evalSub_upd1_fresh iv (by dsimp +zetaDelta only []; omega)],
          fun sc => by
            set e1 := updateEnv (updateEnv (updateEnv NumTerm.var dv (.var d)) iv si) cv sc
            set e2 := updateEnv (updateEnv NumTerm.var iv si) cv sc
            have ha1 : ∀ ρ L, evalSub e1 ρ L aTerm = evalSub e2 ρ L aTerm := fun ρ L => by
              rw [evalSub_upd3_fresh_id dv iv cv (by dsimp +zetaDelta only []; omega)
                    (by dsimp +zetaDelta only []; omega) (by dsimp +zetaDelta only []; omega),
                  evalSub_upd2_fresh_id iv cv (by dsimp +zetaDelta only []; omega)
                    (by dsimp +zetaDelta only []; omega)]
            have hd1 : ∀ ρ L, evalSub e1 ρ L (.var dv) = evalSub e2 ρ L (.var d) := fun _ _ => by
              dsimp only [e1, e2, evalSub, NumTerm.evalLen]
              rw [updateEnv_ne _ _ (show dv ≠ cv by dsimp +zetaDelta only []; omega),
                  updateEnv_ne _ _ (show dv ≠ iv by dsimp +zetaDelta only []; omega), updateEnv_same,
                  updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd ⊢; omega),
                  updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd ⊢; omega)]
            have hi1 : ∀ ρ L, evalSub e1 ρ L (.var iv) = evalSub e2 ρ L (.var iv) := fun _ _ => by
              dsimp only [e1, e2, evalSub, NumTerm.evalLen]
              rw [updateEnv_ne _ _ (show iv ≠ cv by dsimp +zetaDelta only []; omega),
                  updateEnv_ne _ _ (show iv ≠ cv by dsimp +zetaDelta only []; omega),
                  updateEnv_same, updateEnv_same]
            have hc1 : ∀ ρ L, evalSub e1 ρ L (.var cv) = evalSub e2 ρ L (.var cv) := fun _ _ => by
              dsimp only [e1, e2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
            refine sameShape_iff
              ⟨rfl, fun ρ L _ => certCountIdx_evalSub (ha1 ρ L) (hd1 ρ L)
                (by simp only [evalSub_add_eq, evalSub_one_eq]; rw [hi1 ρ L]) (hc1 ρ L)⟩
              ⟨fun ρ L _ => by simp only [a1, evalSub_add_eq, evalSub_one_eq, ha1 ρ L], fun sp => ?_⟩
            set f1 := updateEnv e1 pv sp; set f2 := updateEnv e2 pv sp
            have ha2 : ∀ ρ L, evalSub f1 ρ L aTerm = evalSub f2 ρ L aTerm := fun ρ L => by
              rw [evalSub_upd1_congr e1 pv sp aTerm (by dsimp +zetaDelta only []; omega),
                  evalSub_upd1_congr e2 pv sp aTerm (by dsimp +zetaDelta only []; omega), ha1 ρ L]
            have hd2 : ∀ ρ L, evalSub f1 ρ L (.var dv) = evalSub f2 ρ L (.var d) := fun ρ L => by
              dsimp only [f1, f2, evalSub, NumTerm.evalLen]
              rw [updateEnv_ne _ _ (show dv ≠ pv by dsimp +zetaDelta only []; omega),
                  updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd ⊢; omega)]; exact hd1 ρ L
            have hi2 : ∀ ρ L, evalSub f1 ρ L (.var iv) = evalSub f2 ρ L (.var iv) := fun ρ L => by
              dsimp only [f1, f2, evalSub, NumTerm.evalLen]
              rw [updateEnv_ne _ _ (show iv ≠ pv by dsimp +zetaDelta only []; omega),
                  updateEnv_ne _ _ (show iv ≠ pv by dsimp +zetaDelta only []; omega)]; exact hi1 ρ L
            have hc2 : ∀ ρ L, evalSub f1 ρ L (.var cv) = evalSub f2 ρ L (.var cv) := fun ρ L => by
              dsimp only [f1, f2, evalSub, NumTerm.evalLen]
              rw [updateEnv_ne _ _ (show cv ≠ pv by dsimp +zetaDelta only []; omega),
                  updateEnv_ne _ _ (show cv ≠ pv by dsimp +zetaDelta only []; omega)]; exact hc1 ρ L
            have hp2 : ∀ ρ L, evalSub f1 ρ L (.var pv) = evalSub f2 ρ L (.var pv) := fun _ _ => by
              dsimp only [f1, f2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
            exact ⟨⟨rfl, fun ρ L _ => certCountIdx_evalSub (ha2 ρ L) (hd2 ρ L) (hi2 ρ L) (hp2 ρ L)⟩,
              ⟨⟨⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha2 ρ L) (hd2 ρ L) (hi2 ρ L)⟩,
                fun ρ L _ => by rw [hc2 ρ L, hp2 ρ L]⟩,
               ⟨⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha2 ρ L) (hd2 ρ L) (hi2 ρ L)⟩,
                fun ρ L _ => by simp only [evalSub_add_eq, evalSub_one_eq]; rw [hc2 ρ L, hp2 ρ L]⟩⟩⟩⟩⟩)
      fun d hd => ldBAllIntroBnd iv aTerm
        (.bAll cv a1
          (.iff (.mem (certCountIdx aTerm (.var d) (.add (.var iv) .one) (.var cv)) W)
            (.bEx pv a1
              (.and (.mem (certCountIdx aTerm (.var d) (.var iv) (.var pv)) W)
                (countStepForm W (bfsReachIdx aTerm (.var d) (.var iv)) (.var pv) (.var cv))))))
        d
        (fun i => .bAll cv a1
          (.iff (.mem (certCountIdx aTerm (.var d) (.add (.var i) .one) (.var cv)) W)
            (.bEx pv a1
              (.and (.mem (certCountIdx aTerm (.var d) (.var i) (.var pv)) W)
                (countStepForm W (bfsReachIdx aTerm (.var d) (.var i)) (.var pv) (.var cv))))))
        (fun i hi => ⟨fun ρ L _ => by
            simp only [a1, evalSub_add_eq, evalSub_one_eq,
              evalSub_upd1_fresh iv (t := aTerm) (by dsimp +zetaDelta only []; omega) (.var i) ρ L, evalSub_id_eq],
          fun sc => by
            set e1 := updateEnv (updateEnv NumTerm.var iv (.var i)) cv sc
            set e2 := updateEnv NumTerm.var cv sc
            have ha1 : ∀ ρ L, evalSub e1 ρ L aTerm = evalSub e2 ρ L aTerm := fun ρ L => by
              rw [evalSub_upd2_fresh_id iv cv (by dsimp +zetaDelta only []; omega)
                    (by dsimp +zetaDelta only []; omega),
                  evalSub_upd1_fresh cv (by dsimp +zetaDelta only []; omega)]
            have hd1 : ∀ ρ L, evalSub e1 ρ L (.var d) = evalSub e2 ρ L (.var d) := fun _ _ => by
              dsimp only [e1, e2, evalSub, NumTerm.evalLen]
              rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd ⊢; omega),
                  updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd ⊢; omega),
                  updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd ⊢; omega)]
            have hi1 : ∀ ρ L, evalSub e1 ρ L (.var iv) = evalSub e2 ρ L (.var i) := fun _ _ => by
              dsimp only [e1, e2, evalSub, NumTerm.evalLen]
              rw [updateEnv_ne _ _ (show iv ≠ cv by dsimp +zetaDelta only []; omega), updateEnv_same,
                  updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd hi ⊢; omega)]
            have hc1 : ∀ ρ L, evalSub e1 ρ L (.var cv) = evalSub e2 ρ L (.var cv) := fun _ _ => by
              dsimp only [e1, e2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
            refine sameShape_iff
              ⟨rfl, fun ρ L _ => certCountIdx_evalSub (ha1 ρ L) (hd1 ρ L)
                (by simp only [evalSub_add_eq, evalSub_one_eq]; rw [hi1 ρ L]) (hc1 ρ L)⟩
              ⟨fun ρ L _ => by simp only [a1, evalSub_add_eq, evalSub_one_eq, ha1 ρ L], fun sp => ?_⟩
            set f1 := updateEnv e1 pv sp; set f2 := updateEnv e2 pv sp
            have ha2 : ∀ ρ L, evalSub f1 ρ L aTerm = evalSub f2 ρ L aTerm := fun ρ L => by
              rw [evalSub_upd1_congr e1 pv sp aTerm (by dsimp +zetaDelta only []; omega),
                  evalSub_upd1_congr e2 pv sp aTerm (by dsimp +zetaDelta only []; omega), ha1 ρ L]
            have hd2 : ∀ ρ L, evalSub f1 ρ L (.var d) = evalSub f2 ρ L (.var d) := fun ρ L => by
              dsimp only [f1, f2, evalSub, NumTerm.evalLen]
              rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd ⊢; omega),
                  updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd ⊢; omega)]; exact hd1 ρ L
            have hi2 : ∀ ρ L, evalSub f1 ρ L (.var iv) = evalSub f2 ρ L (.var i) := fun ρ L => by
              dsimp only [f1, f2, evalSub, NumTerm.evalLen]
              rw [updateEnv_ne _ _ (show iv ≠ pv by dsimp +zetaDelta only []; omega),
                  updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd hi ⊢; omega)]; exact hi1 ρ L
            have hc2 : ∀ ρ L, evalSub f1 ρ L (.var cv) = evalSub f2 ρ L (.var cv) := fun ρ L => by
              dsimp only [f1, f2, evalSub, NumTerm.evalLen]
              rw [updateEnv_ne _ _ (show cv ≠ pv by dsimp +zetaDelta only []; omega),
                  updateEnv_ne _ _ (show cv ≠ pv by dsimp +zetaDelta only []; omega)]; exact hc1 ρ L
            have hp2 : ∀ ρ L, evalSub f1 ρ L (.var pv) = evalSub f2 ρ L (.var pv) := fun _ _ => by
              dsimp only [f1, f2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
            exact ⟨⟨rfl, fun ρ L _ => certCountIdx_evalSub (ha2 ρ L) (hd2 ρ L) (hi2 ρ L) (hp2 ρ L)⟩,
              ⟨⟨⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha2 ρ L) (hd2 ρ L) (hi2 ρ L)⟩,
                fun ρ L _ => by rw [hc2 ρ L, hp2 ρ L]⟩,
               ⟨⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha2 ρ L) (hd2 ρ L) (hi2 ρ L)⟩,
                fun ρ L _ => by simp only [evalSub_add_eq, evalSub_one_eq]; rw [hc2 ρ L, hp2 ρ L]⟩⟩⟩⟩)
        fun i hi => ldBAllIntroBnd cv a1
          (.iff (.mem (certCountIdx aTerm (.var d) (.add (.var i) .one) (.var cv)) W)
            (.bEx pv a1
              (.and (.mem (certCountIdx aTerm (.var d) (.var i) (.var pv)) W)
                (countStepForm W (bfsReachIdx aTerm (.var d) (.var i)) (.var pv) (.var cv)))))
          i
          (fun c => .iff (.mem (certCountIdx aTerm (.var d) (.add (.var i) .one) (.var c)) W)
            (.bEx pv a1
              (.and (.mem (certCountIdx aTerm (.var d) (.var i) (.var pv)) W)
                (countStepForm W (bfsReachIdx aTerm (.var d) (.var i)) (.var pv) (.var c)))))
          (fun c hc => by
            set e1 := updateEnv NumTerm.var cv (.var c)
            have ha1 : ∀ ρ L, evalSub e1 ρ L aTerm = evalSub NumTerm.var ρ L aTerm := fun ρ L => by
              rw [evalSub_upd1_fresh cv (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
            have hd1 : ∀ ρ L, evalSub e1 ρ L (.var d) = evalSub NumTerm.var ρ L (.var d) := fun _ _ => by
              dsimp only [e1, evalSub, NumTerm.evalLen]
              rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd ⊢; omega)]; rfl
            have hi1 : ∀ ρ L, evalSub e1 ρ L (.var i) = evalSub NumTerm.var ρ L (.var i) := fun _ _ => by
              dsimp only [e1, evalSub, NumTerm.evalLen]
              rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd hi ⊢; omega)]; rfl
            have hc1 : ∀ ρ L, evalSub e1 ρ L (.var cv) = evalSub NumTerm.var ρ L (.var c) := fun _ _ => by
              dsimp only [e1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl
            refine sameShape_iff
              ⟨rfl, fun ρ L _ => certCountIdx_evalSub (ha1 ρ L) (hd1 ρ L)
                (by simp only [evalSub_add_eq, evalSub_one_eq]; rw [hi1 ρ L]) (hc1 ρ L)⟩
              ⟨fun ρ L _ => by simp only [a1, evalSub_add_eq, evalSub_one_eq, ha1 ρ L], fun sp => ?_⟩
            set f1 := updateEnv e1 pv sp; set f2 := updateEnv NumTerm.var pv sp
            have ha2 : ∀ ρ L, evalSub f1 ρ L aTerm = evalSub f2 ρ L aTerm := fun ρ L => by
              rw [evalSub_upd1_congr e1 pv sp aTerm (by dsimp +zetaDelta only []; omega),
                  evalSub_upd1_congr NumTerm.var pv sp aTerm (by dsimp +zetaDelta only []; omega), ha1 ρ L]
            have hd2 : ∀ ρ L, evalSub f1 ρ L (.var d) = evalSub f2 ρ L (.var d) := fun _ _ => by
              dsimp only [f1, f2, e1, evalSub, NumTerm.evalLen]
              rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd ⊢; omega),
                  updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd ⊢; omega),
                  updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd ⊢; omega)]
            have hi2 : ∀ ρ L, evalSub f1 ρ L (.var i) = evalSub f2 ρ L (.var i) := fun _ _ => by
              dsimp only [f1, f2, e1, evalSub, NumTerm.evalLen]
              rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd hi ⊢; omega),
                  updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd hi ⊢; omega),
                  updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd hi ⊢; omega)]
            have hc2 : ∀ ρ L, evalSub f1 ρ L (.var cv) = evalSub f2 ρ L (.var c) := fun _ _ => by
              dsimp only [f1, f2, e1, evalSub, NumTerm.evalLen]
              rw [updateEnv_ne _ _ (show cv ≠ pv by dsimp +zetaDelta only []; omega), updateEnv_same,
                  updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd hi hc ⊢; omega)]
            have hp2 : ∀ ρ L, evalSub f1 ρ L (.var pv) = evalSub f2 ρ L (.var pv) := fun _ _ => by
              dsimp only [f1, f2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
            exact ⟨⟨rfl, fun ρ L _ => certCountIdx_evalSub (ha2 ρ L) (hd2 ρ L) (hi2 ρ L) (hp2 ρ L)⟩,
              ⟨⟨⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha2 ρ L) (hd2 ρ L) (hi2 ρ L)⟩,
                fun ρ L _ => by rw [hc2 ρ L, hp2 ρ L]⟩,
               ⟨⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha2 ρ L) (hd2 ρ L) (hi2 ρ L)⟩,
                fun ρ L _ => by simp only [evalSub_add_eq, evalSub_one_eq]; rw [hc2 ρ L, hp2 ρ L]⟩⟩⟩)
          fun c hc => ?_
    let dT := NumTerm.var d; let iT := NumTerm.var i; let cT := NumTerm.var c
    let i1 := NumTerm.add iT .one
    let k1 := indCountIdx aTerm dT i1 cT
    let bit := bfsReachIdx aTerm dT iT
    refine v0Cut1 (.lt k1 (nLenTerm aTerm))
      (v0A3 (.lt dT a1) (.lt iT aTerm) (.lt cT a1) (.lt k1 (nLenTerm aTerm)) rfl rfl rfl rfl
        fun _ _ h1 h2 h3 => by
          dsimp only [satArithAtomP, k1, i1, indCountIdx, nLenTerm, a1, NumTerm.evalLen] at *
          exact rect_idx_lt (by omega) (pair_lt_sq h1 h3)) ?_
    refine v0Cut1 ((SigmaB0Form.mem (certCountIdx aTerm dT i1 cT) W).iff (.mem k1 N))
      (v0W (v0_packCert_right R N W aTerm k1 idxVar hidx) (by v0m) (by dsimp only [certCountIdx]; v0m)) ?_
    refine v0Cut1 (.lt bit (rLenTerm aTerm))
      (v0A2 (.lt dT a1) (.lt iT aTerm) (.lt bit (rLenTerm aTerm)) rfl rfl rfl
        fun _ _ h1 h2 => rect_idx_lt h1 h2) ?_
    refine v0Cut1 ((SigmaB0Form.mem bit W).iff (.mem bit R))
      (v0W (v0_packCert_left R N W aTerm bit idxVar hidx) (by v0m) (by v0m)) ?_
    let pF := c + 1
    refine v0IffR _ _ ?_ ?_
    · refine v0Cut1 (.mem k1 N)
        (ldIffMP _ _ (v0W (.ax ((SigmaB0Form.mem (certCountIdx aTerm dT i1 cT) W).iff (.mem k1 N)))
          (by v0m) (by v0m))
          (v0W (.ax (.mem (certCountIdx aTerm dT i1 cT) W)) (by v0m) (by v0m))) ?_
      let exBack := SigmaB0Form.bEx pF a1
        (.and (.mem (indCountIdx aTerm dT iT (.var pF)) N) (countStepForm R bit (.var pF) cT))
      refine v0Cut1 exBack
        (v0W (v0_indCount_step_back R N aTerm dT iT cT pF
          (by dsimp +zetaDelta only [NumTerm.maxVar] at hd hi hc ⊢; omega)) (by v0m) (by v0m)) ?_
      refine ldBExElimBnd pF a1 _ pF
        (fun p => .and (.mem (indCountIdx aTerm dT iT (.var p)) N) (countStepForm R bit (.var p) cT))
        (fun p _ => ⟨⟨rfl, fun ρ L _ => indCountIdx_evalSub
            (by rw [evalSub_upd1_fresh pF (t := aTerm) (by dsimp +zetaDelta only [] at hd hi hc ⊢; omega),
                    evalSub_id_eq])
            (by dsimp only [dT, evalSub, NumTerm.evalLen]
                rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd hi hc ⊢; omega)]; rfl)
            (by dsimp only [iT, evalSub, NumTerm.evalLen]
                rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd hi hc ⊢; omega)]; rfl)
            (by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)⟩,
          ⟨⟨⟨rfl, fun ρ L _ => bfsReachIdx_evalSub
              (by rw [evalSub_upd1_fresh pF (t := aTerm) (by dsimp +zetaDelta only [] at hd hi hc ⊢; omega),
                      evalSub_id_eq])
              (by dsimp only [dT, evalSub, NumTerm.evalLen]
                  rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd hi hc ⊢; omega)]; rfl)
              (by dsimp only [iT, evalSub, NumTerm.evalLen]
                  rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd hi hc ⊢; omega)]; rfl)⟩,
            fun _ _ _ => by
              dsimp only [cT, evalSub, NumTerm.evalLen]
              rw [updateEnv_ne _ _ (by dsimp +zetaDelta only []; omega), updateEnv_same]; rfl⟩,
           ⟨⟨rfl, fun ρ L _ => bfsReachIdx_evalSub
              (by rw [evalSub_upd1_fresh pF (t := aTerm) (by dsimp +zetaDelta only [] at hd hi hc ⊢; omega),
                      evalSub_id_eq])
              (by dsimp only [dT, evalSub, NumTerm.evalLen]
                  rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd hi hc ⊢; omega)]; rfl)
              (by dsimp only [iT, evalSub, NumTerm.evalLen]
                  rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd hi hc ⊢; omega)]; rfl)⟩,
            fun _ _ _ => by
              simp only [evalSub_add_eq, evalSub_one_eq]; dsimp only [cT, evalSub, NumTerm.evalLen]
              rw [updateEnv_ne _ _ (by dsimp +zetaDelta only []; omega), updateEnv_same]; rfl⟩⟩⟩)
        fun p _ => v0SwapL _ _ (v0AndL _ _ ?_)
      let kp := indCountIdx aTerm dT iT (.var p)
      refine v0Cut1 (.lt kp (nLenTerm aTerm))
        (v0A3 (.lt dT a1) (.lt iT aTerm) (.lt (.var p) a1) (.lt kp (nLenTerm aTerm)) rfl rfl rfl rfl
          fun _ _ h1 h2 h3 => by
            dsimp only [satArithAtomP, kp, indCountIdx, nLenTerm, a1, NumTerm.evalLen] at *
            exact rect_idx_lt (by omega) (pair_lt_sq h1 h3)) ?_
      refine v0Cut1 ((SigmaB0Form.mem (certCountIdx aTerm dT iT (.var p)) W).iff (.mem kp N))
        (v0W (v0_packCert_right R N W aTerm kp idxVar hidx) (by v0m) (by dsimp only [certCountIdx]; v0m)) ?_
      refine v0Cut1 (.mem (certCountIdx aTerm dT iT (.var p)) W)
        (ldIffMPR _ _ (v0W (.ax ((SigmaB0Form.mem (certCountIdx aTerm dT iT (.var p)) W).iff (.mem kp N)))
          (by v0m) (by v0m)) (v0W (.ax (.mem kp N)) (by v0m) (by v0m))) ?_
      refine v0Cut1 (countStepForm W bit (.var p) cT)
        (v0W (buildV0ExtTT
          (v0EnvOf [.mem bit W, .mem bit R, .eq cT (.var p), .eq cT (.add (.var p) .one)]) 4
          [.iff (.atom 0) (.atom 1),
           .or (.and (.neg (.atom 1)) (.atom 2)) (.and (.atom 1) (.atom 3))]
          [.or (.and (.neg (.atom 0)) (.atom 2)) (.and (.atom 0) (.atom 3))] rfl)
          (by dsimp only [countStepForm]; v0m) (by dsimp only [countStepForm]; v0m)) ?_
      exact v0BExWit pv a1 (.var p)
        (.and (.mem (certCountIdx aTerm dT iT (.var pv)) W) (countStepForm W bit (.var pv) cT))
        (.and (.mem (certCountIdx aTerm dT iT (.var p)) W) (countStepForm W bit (.var p) cT))
        ⟨⟨rfl, fun ρ L _ => certCountIdx_evalSub
            (by rw [evalSub_upd1_fresh pv (t := aTerm) (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
            (by dsimp only [dT, evalSub, NumTerm.evalLen]
                rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd ⊢; omega)]; rfl)
            (by dsimp only [iT, evalSub, NumTerm.evalLen]
                rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd hi ⊢; omega)]; rfl)
            (by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)⟩,
          ⟨⟨⟨rfl, fun ρ L _ => bfsReachIdx_evalSub
              (by rw [evalSub_upd1_fresh pv (t := aTerm) (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
              (by dsimp only [dT, evalSub, NumTerm.evalLen]
                  rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd ⊢; omega)]; rfl)
              (by dsimp only [iT, evalSub, NumTerm.evalLen]
                  rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd hi ⊢; omega)]; rfl)⟩,
            fun _ _ _ => by
              dsimp only [cT, evalSub, NumTerm.evalLen]
              rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd hi hc ⊢; omega), updateEnv_same]; rfl⟩,
           ⟨⟨rfl, fun ρ L _ => bfsReachIdx_evalSub
              (by rw [evalSub_upd1_fresh pv (t := aTerm) (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
              (by dsimp only [dT, evalSub, NumTerm.evalLen]
                  rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd ⊢; omega)]; rfl)
              (by dsimp only [iT, evalSub, NumTerm.evalLen]
                  rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd hi ⊢; omega)]; rfl)⟩,
            fun _ _ _ => by
              simp only [evalSub_add_eq, evalSub_one_eq]; dsimp only [cT, evalSub, NumTerm.evalLen]
              rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd hi hc ⊢; omega), updateEnv_same]; rfl⟩⟩⟩
        (v0W (.ax (.lt (.var p) a1)) (by v0m) (by v0m))
        (.andR _ _ (v0W (.ax (.mem (certCountIdx aTerm dT iT (.var p)) W)) (by v0m) (by v0m))
          (v0W (.ax (countStepForm W bit (.var p) cT)) (by v0m) (by v0m)))
    · refine ldBExElimBnd pv a1 _ pF
        (fun p => .and (.mem (certCountIdx aTerm dT iT (.var p)) W) (countStepForm W bit (.var p) cT))
        (fun p _ => ⟨⟨rfl, fun ρ L _ => certCountIdx_evalSub
            (by rw [evalSub_upd1_fresh pv (t := aTerm) (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
            (by dsimp only [dT, evalSub, NumTerm.evalLen]
                rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd ⊢; omega)]; rfl)
            (by dsimp only [iT, evalSub, NumTerm.evalLen]
                rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd hi ⊢; omega)]; rfl)
            (by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)⟩,
          ⟨⟨⟨rfl, fun ρ L _ => bfsReachIdx_evalSub
              (by rw [evalSub_upd1_fresh pv (t := aTerm) (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
              (by dsimp only [dT, evalSub, NumTerm.evalLen]
                  rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd ⊢; omega)]; rfl)
              (by dsimp only [iT, evalSub, NumTerm.evalLen]
                  rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd hi ⊢; omega)]; rfl)⟩,
            fun _ _ _ => by
              dsimp only [cT, evalSub, NumTerm.evalLen]
              rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd hi hc ⊢; omega), updateEnv_same]; rfl⟩,
           ⟨⟨rfl, fun ρ L _ => bfsReachIdx_evalSub
              (by rw [evalSub_upd1_fresh pv (t := aTerm) (by dsimp +zetaDelta only []; omega), evalSub_id_eq])
              (by dsimp only [dT, evalSub, NumTerm.evalLen]
                  rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd ⊢; omega)]; rfl)
              (by dsimp only [iT, evalSub, NumTerm.evalLen]
                  rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd hi ⊢; omega)]; rfl)⟩,
            fun _ _ _ => by
              simp only [evalSub_add_eq, evalSub_one_eq]; dsimp only [cT, evalSub, NumTerm.evalLen]
              rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hd hi hc ⊢; omega), updateEnv_same]; rfl⟩⟩⟩)
        fun p _ => v0SwapL _ _ (v0AndL _ _ ?_)
      let kp := indCountIdx aTerm dT iT (.var p)
      refine v0Cut1 (.lt kp (nLenTerm aTerm))
        (v0A3 (.lt dT a1) (.lt iT aTerm) (.lt (.var p) a1) (.lt kp (nLenTerm aTerm)) rfl rfl rfl rfl
          fun _ _ h1 h2 h3 => by
            dsimp only [satArithAtomP, kp, indCountIdx, nLenTerm, a1, NumTerm.evalLen] at *
            exact rect_idx_lt (by omega) (pair_lt_sq h1 h3)) ?_
      refine v0Cut1 ((SigmaB0Form.mem (certCountIdx aTerm dT iT (.var p)) W).iff (.mem kp N))
        (v0W (v0_packCert_right R N W aTerm kp idxVar hidx) (by v0m) (by dsimp only [certCountIdx]; v0m)) ?_
      refine v0Cut1 (.mem kp N)
        (ldIffMP _ _ (v0W (.ax ((SigmaB0Form.mem (certCountIdx aTerm dT iT (.var p)) W).iff (.mem kp N)))
          (by v0m) (by v0m)) (v0W (.ax (.mem (certCountIdx aTerm dT iT (.var p)) W)) (by v0m) (by v0m))) ?_
      refine v0Cut1 (countStepForm R bit (.var p) cT)
        (v0W (buildV0ExtTT
          (v0EnvOf [.mem bit W, .mem bit R, .eq cT (.var p), .eq cT (.add (.var p) .one)]) 4
          [.iff (.atom 0) (.atom 1),
           .or (.and (.neg (.atom 0)) (.atom 2)) (.and (.atom 0) (.atom 3))]
          [.or (.and (.neg (.atom 1)) (.atom 2)) (.and (.atom 1) (.atom 3))] rfl)
          (by dsimp only [countStepForm]; v0m) (by dsimp only [countStepForm]; v0m)) ?_
      refine v0Cut1 (.mem k1 N)
        (v0W (v0_indCount_step_fwd R N aTerm dT iT (.var p) cT) (by v0m) (by v0m)) ?_
      exact ldIffMPR _ _ (v0W (.ax ((SigmaB0Form.mem (certCountIdx aTerm dT i1 cT) W).iff (.mem k1 N)))
        (by v0m) (by v0m)) (v0W (.ax (.mem k1 N)) (by v0m) (by v0m))

private def v0_packCert_fixedPoint (E R N W : Nat) (aTerm sTerm : NumTerm)
    (idxVar : Nat) (hidx : aTerm.maxVar < idxVar) :
    V0ExtProof [bfsReachForm E R aTerm sTerm, indCountForm R N aTerm, .lt sTerm aTerm,
      packCertCompForm R N W aTerm idxVar]
      [certFixedPointForm E W aTerm] := by
  let uv := aTerm.maxVar + 1; let vv := uv + 1
  refine ldBAllIntroBnd uv aTerm
    (.bAll vv aTerm
      (.imp (.mem (bfsReachIdx aTerm aTerm (.var uv)) W)
        (.imp (.mem (bfsReachIdx aTerm (.var uv) (.var vv)) E)
          (.mem (bfsReachIdx aTerm aTerm (.var vv)) W))))
    (max idxVar (max vv sTerm.maxVar))
    (fun u => .bAll vv aTerm
      (.imp (.mem (bfsReachIdx aTerm aTerm (.var u)) W)
        (.imp (.mem (bfsReachIdx aTerm (.var u) (.var vv)) E)
          (.mem (bfsReachIdx aTerm aTerm (.var vv)) W))))
    (fun u hu => ⟨fun ρ L _ => by
        rw [evalSub_upd1_fresh uv (t := aTerm) (by dsimp +zetaDelta only []; omega), evalSub_id_eq],
      fun sv => by
        set e1 := updateEnv (updateEnv NumTerm.var uv (.var u)) vv sv
        set e2 := updateEnv NumTerm.var vv sv
        have ha : ∀ ρ L, evalSub e1 ρ L aTerm = evalSub e2 ρ L aTerm := fun ρ L => by
          rw [evalSub_upd2_fresh_id uv vv (by dsimp +zetaDelta only []; omega)
                (by dsimp +zetaDelta only []; omega),
              evalSub_upd1_fresh vv (by dsimp +zetaDelta only []; omega)]
        have hu' : ∀ ρ L, evalSub e1 ρ L (.var uv) = evalSub e2 ρ L (.var u) := fun _ _ => by
          dsimp only [e1, e2, evalSub, NumTerm.evalLen]
          rw [updateEnv_ne _ _ (show uv ≠ vv by dsimp +zetaDelta only []; omega), updateEnv_same,
              updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hu ⊢; omega)]
        have hv' : ∀ ρ L, evalSub e1 ρ L (.var vv) = evalSub e2 ρ L (.var vv) := fun _ _ => by
          dsimp only [e1, e2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
        exact sameShape_imp ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha ρ L) (ha ρ L) (hu' ρ L)⟩
          (sameShape_imp ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha ρ L) (hu' ρ L) (hv' ρ L)⟩
            ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha ρ L) (ha ρ L) (hv' ρ L)⟩)⟩)
    fun u hu => ldBAllIntroBnd vv aTerm
      (.imp (.mem (bfsReachIdx aTerm aTerm (.var u)) W)
        (.imp (.mem (bfsReachIdx aTerm (.var u) (.var vv)) E)
          (.mem (bfsReachIdx aTerm aTerm (.var vv)) W)))
      u
      (fun v => .imp (.mem (bfsReachIdx aTerm aTerm (.var u)) W)
        (.imp (.mem (bfsReachIdx aTerm (.var u) (.var v)) E)
          (.mem (bfsReachIdx aTerm aTerm (.var v)) W)))
      (fun v _ => by
        set s1 := updateEnv NumTerm.var vv (.var v)
        have ha : ∀ ρ L, evalSub s1 ρ L aTerm = evalSub NumTerm.var ρ L aTerm := fun ρ L => by
          rw [evalSub_upd1_fresh vv (by dsimp +zetaDelta only []; omega), evalSub_id_eq]
        have hu' : ∀ ρ L, evalSub s1 ρ L (.var u) = evalSub NumTerm.var ρ L (.var u) := fun _ _ => by
          dsimp only [s1, evalSub, NumTerm.evalLen]
          rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hu ⊢; omega)]; rfl
        have hv' : ∀ ρ L, evalSub s1 ρ L (.var vv) = evalSub NumTerm.var ρ L (.var v) := fun _ _ => by
          dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl
        exact sameShape_imp ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha ρ L) (ha ρ L) (hu' ρ L)⟩
          (sameShape_imp ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha ρ L) (hu' ρ L) (hv' ρ L)⟩
            ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha ρ L) (ha ρ L) (hv' ρ L)⟩))
      fun v _ => v0ImpR _ _ (v0ImpR _ _ ?_)
  let idxU := bfsReachIdx aTerm aTerm (.var u)
  let idxV := bfsReachIdx aTerm aTerm (.var v)
  refine v0Cut1 (.lt idxU (rLenTerm aTerm))
    (v0A1 (.lt (.var u) aTerm) (.lt idxU (rLenTerm aTerm)) rfl rfl
      fun _ _ h => by
        dsimp only [satArithAtomP, idxU, bfsReachIdx, rLenTerm, NumTerm.evalLen] at *
        exact rect_idx_lt (by omega) h) ?_
  refine v0Cut1 (.lt idxV (rLenTerm aTerm))
    (v0A1 (.lt (.var v) aTerm) (.lt idxV (rLenTerm aTerm)) rfl rfl
      fun _ _ h => by
        dsimp only [satArithAtomP, idxV, bfsReachIdx, rLenTerm, NumTerm.evalLen] at *
        exact rect_idx_lt (by omega) h) ?_
  refine v0Cut1 ((SigmaB0Form.mem idxU W).iff (.mem idxU R))
    (v0W (v0_packCert_left R N W aTerm idxU idxVar hidx) (by v0m) (by v0m)) ?_
  refine v0Cut1 ((SigmaB0Form.mem idxV W).iff (.mem idxV R))
    (v0W (v0_packCert_left R N W aTerm idxV idxVar hidx) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.mem idxU R)
    (ldIffMP _ _ (v0W (.ax ((SigmaB0Form.mem idxU W).iff (.mem idxU R))) (by v0m) (by v0m))
      (v0W (.ax (.mem idxU W)) (by v0m) (by v0m))) ?_
  refine v0Cut1 (.mem idxV R)
    (v0W (v0_bfsReach_fixedPoint E R N aTerm sTerm (.var u) (.var v)) (by v0m) (by v0m)) ?_
  exact ldIffMPR _ _ (v0W (.ax ((SigmaB0Form.mem idxV W).iff (.mem idxV R))) (by v0m) (by v0m))
    (v0W (.ax (.mem idxV R)) (by v0m) (by v0m))

private def v0_packCert_either (E R N W : Nat) (aTerm sTerm tTerm : NumTerm)
    (idxVar : Nat) (hidx : aTerm.maxVar < idxVar) :
    V0ExtProof [bfsReachForm E R aTerm sTerm, indCountForm R N aTerm,
      packCertCompForm R N W aTerm idxVar, .lt sTerm aTerm, .lt tTerm aTerm]
      [.or (reachCertForm E W aTerm sTerm tTerm) (nonReachCertForm E W aTerm sTerm tTerm)] := by
  refine v0Cut1 (bfsReachForm E W aTerm sTerm)
    (v0W (v0_packCert_bfsReach E R N W aTerm sTerm idxVar hidx) (by v0m) (by v0m)) ?_
  refine v0Cut1 (certIndCountForm W aTerm)
    (v0W (v0_packCert_certIndCount R N W aTerm idxVar hidx) (by v0m) (by v0m)) ?_
  refine v0Cut1 (certFixedPointForm E W aTerm)
    (v0W (v0_packCert_fixedPoint E R N W aTerm sTerm idxVar hidx) (by v0m) (by v0m)) ?_
  let bitT := bfsReachIdx aTerm aTerm tTerm
  refine v0Cut1 (.or (.mem bitT W) (.neg (.mem bitT W)))
    (v0W (buildV0ExtTT (v0EnvOf [.mem bitT W]) 1 [] [.or (.atom 0) (.neg (.atom 0))] rfl)
      (by v0m) (by v0m)) ?_
  refine .orL _ _ ?_ ?_
  · exact .orR₁ _ _ (v0W (v0_bfsReach_to_reachCert E W aTerm sTerm tTerm) (by v0m) (by v0m))
  · exact .orR₂ _ _ (.andR _ _ (v0W (.ax (bfsReachForm E W aTerm sTerm)) (by v0m) (by v0m))
      (.andR _ _ (v0W (.ax (certIndCountForm W aTerm)) (by v0m) (by v0m))
        (.andR _ _ (v0W (.ax (certFixedPointForm E W aTerm)) (by v0m) (by v0m))
          (v0W (.ax (.neg (.mem bitT W))) (by v0m) (by v0m)))))

/-- **Immerman–Szelepcsényi Theorem Inside `VNL` (`Cook–Nguyen 2010, Ch. IX, §3–4`):**
Under `sTerm < aTerm` and `tTerm < aTerm`, `VNL` proves the existence of a packed certificate
string `W` of length `certLenTerm aTerm` satisfying either the positive reachability certificate
`reachCertForm E W aTerm sTerm tTerm` or the inductive-counting non-reachability certificate
`nonReachCertForm E W aTerm sTerm tTerm`. -/
def vnl_proves_immerman_szelepcsenyi (E W : Nat) (aTerm sTerm tTerm : NumTerm)
    (hWE : W ≠ E) (hWa : aTerm.hasStrVar W = false)
    (hWs : sTerm.hasStrVar W = false) (hWt : tTerm.hasStrVar W = false) :
    VNLProof [] [.lt sTerm aTerm, .lt tTerm aTerm]
      [.bExStr W (certLenTerm aTerm)
        (.or (reachCertForm E W aTerm sTerm tTerm) (nonReachCertForm E W aTerm sTerm tTerm))] := by
  let R := max E (max W (max (numTermMaxStrVar aTerm)
    (max (numTermMaxStrVar sTerm) (numTermMaxStrVar tTerm)))) + 1
  let N := R + 1
  let Wtmp := N + 1
  let idxVar := (certLenTerm aTerm).maxVar + 1
  let target := SigmaB0Form.or
    (reachCertForm E W aTerm sTerm tTerm) (nonReachCertForm E W aTerm sTerm tTerm)
  have hRa : aTerm.hasStrVar R = false := numTerm_hasStrVar_of_gt aTerm (by omega)
  have hRs : sTerm.hasStrVar R = false := numTerm_hasStrVar_of_gt sTerm (by omega)
  have hRt : tTerm.hasStrVar R = false := numTerm_hasStrVar_of_gt tTerm (by omega)
  have hNa : aTerm.hasStrVar N = false := numTerm_hasStrVar_of_gt aTerm (by omega)
  have hNs : sTerm.hasStrVar N = false := numTerm_hasStrVar_of_gt sTerm (by omega)
  have hNt : tTerm.hasStrVar N = false := numTerm_hasStrVar_of_gt tTerm (by omega)
  have hTa : aTerm.hasStrVar Wtmp = false := numTerm_hasStrVar_of_gt aTerm (by omega)
  have hTs : sTerm.hasStrVar Wtmp = false := numTerm_hasStrVar_of_gt sTerm (by omega)
  have hTt : tTerm.hasStrVar Wtmp = false := numTerm_hasStrVar_of_gt tTerm (by omega)
  have hRrLen : (rLenTerm aTerm).hasStrVar R = false := by
    dsimp only [rLenTerm, NumTerm.hasStrVar]; simp [hRa]
  have hNrLen : (rLenTerm aTerm).hasStrVar N = false := by
    dsimp only [rLenTerm, NumTerm.hasStrVar]; simp [hNa]
  have hTrLen : (rLenTerm aTerm).hasStrVar Wtmp = false := by
    dsimp only [rLenTerm, NumTerm.hasStrVar]; simp [hTa]
  have hNnLen : (nLenTerm aTerm).hasStrVar N = false := by
    dsimp only [nLenTerm, NumTerm.hasStrVar]; simp [hNa]
  have hTnLen : (nLenTerm aTerm).hasStrVar Wtmp = false := by
    dsimp only [nLenTerm, NumTerm.hasStrVar]; simp [hTa]
  have hRcLen : (certLenTerm aTerm).hasStrVar R = false := by
    dsimp only [certLenTerm, rLenTerm, nLenTerm, NumTerm.hasStrVar]; simp [hRa]
  have hNcLen : (certLenTerm aTerm).hasStrVar N = false := by
    dsimp only [certLenTerm, rLenTerm, nLenTerm, NumTerm.hasStrVar]; simp [hNa]
  have hTcLen : (certLenTerm aTerm).hasStrVar Wtmp = false := by
    dsimp only [certLenTerm, rLenTerm, nLenTerm, NumTerm.hasStrVar]; simp [hTa]
  refine .cutSigmaB1 R R (rLenTerm aTerm) (bfsReachForm E R aTerm sTerm)
    (fun _ h => (List.not_mem_nil h).elim) hRrLen
    (fun γ hγ => by
      rcases List.mem_cons.mp hγ with rfl | h1
      · exact Bool.or_eq_false_iff.mpr ⟨hRs, hRa⟩
      · rcases List.mem_singleton.mp h1 with rfl
        exact Bool.or_eq_false_iff.mpr ⟨hRt, hRa⟩)
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      exact Bool.or_eq_false_iff.mpr
        ⟨Bool.or_eq_false_iff.mpr ⟨decide_eq_false (by omega), hRcLen⟩,
          Bool.or_eq_false_iff.mpr
            ⟨reachCertForm_hasStrVar E W R aTerm sTerm tTerm (by omega) (by omega) hRa hRs hRt,
             nonReachCertForm_hasStrVar E W R aTerm sTerm tTerm (by omega) (by omega) hRa hRs hRt⟩⟩)
    (Or.inl rfl)
    (by
      have hbfs0 := vnl_proves_bfs_reach E R aTerm sTerm (by omega) hRa hRs
      exact .exchL (Γ₁ := []) (.lt tTerm aTerm) (.lt sTerm aTerm)
        (.weakL (.lt tTerm aTerm)
          (.exchR (Δ₁ := []) (.bExStr W (certLenTerm aTerm) target)
            (.bExStr R (rLenTerm aTerm) (bfsReachForm E R aTerm sTerm))
            (.weakR (.bExStr W (certLenTerm aTerm) target) hbfs0)))) ?_
  rw [sigmaB0RenameStr_self]
  refine .cutSigmaB1 N N (nLenTerm aTerm) (indCountForm R N aTerm)
    (fun p hp => by rcases List.mem_singleton.mp hp with rfl; exact ⟨by omega, hNrLen⟩)
    hNnLen
    (fun γ hγ => by
      rcases List.mem_cons.mp hγ with rfl | h1
      · exact bfsReachForm_hasStrVar E R N aTerm sTerm (by omega) (by omega) hNa hNs
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact Bool.or_eq_false_iff.mpr ⟨hNs, hNa⟩
        · rcases List.mem_singleton.mp h2 with rfl
          exact Bool.or_eq_false_iff.mpr ⟨hNt, hNa⟩)
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      exact Bool.or_eq_false_iff.mpr
        ⟨Bool.or_eq_false_iff.mpr ⟨decide_eq_false (by omega), hNcLen⟩,
          Bool.or_eq_false_iff.mpr
            ⟨reachCertForm_hasStrVar E W N aTerm sTerm tTerm (by omega) (by omega) hNa hNs hNt,
             nonReachCertForm_hasStrVar E W N aTerm sTerm tTerm (by omega) (by omega) hNa hNs hNt⟩⟩)
    (Or.inl rfl)
    (cnLiftSingleton _ _ _ (vnl_proves_ind_count R N aTerm (by omega) hNa)) ?_
  rw [sigmaB0RenameStr_self]
  refine cnCompCut Wtmp (certLenTerm aTerm) (packCertPsi R N aTerm idxVar) idxVar
    (by dsimp only [idxVar]; omega)
    hTcLen
    (by
      dsimp only [packCertPsi, rLenTerm, nLenTerm, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
      simp [hTa, show R ≠ Wtmp by omega, show N ≠ Wtmp by omega])
    (fun p hp => by
      rcases List.mem_cons.mp hp with rfl | h1
      · exact ⟨by omega, hTnLen⟩
      · rcases List.mem_singleton.mp h1 with rfl
        exact ⟨by omega, hTrLen⟩)
    (fun γ hγ => by
      rcases List.mem_cons.mp hγ with rfl | h1
      · exact indCountForm_hasStrVar R N Wtmp aTerm (by omega) (by omega) hTa
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact bfsReachForm_hasStrVar E R Wtmp aTerm sTerm (by omega) (by omega) hTa hTs
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact Bool.or_eq_false_iff.mpr ⟨hTs, hTa⟩
          · rcases List.mem_singleton.mp h3 with rfl
            exact Bool.or_eq_false_iff.mpr ⟨hTt, hTa⟩)
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      exact Bool.or_eq_false_iff.mpr
        ⟨Bool.or_eq_false_iff.mpr ⟨decide_eq_false (by omega), hTcLen⟩,
          Bool.or_eq_false_iff.mpr
            ⟨reachCertForm_hasStrVar E W Wtmp aTerm sTerm tTerm (by omega) (by omega) hTa hTs hTt,
             nonReachCertForm_hasStrVar E W Wtmp aTerm sTerm tTerm (by omega) (by omega) hTa hTs hTt⟩⟩) ?_
  refine .exStrRename W Wtmp (certLenTerm aTerm) target List.mem_cons_self ?_
  have hren : sigmaB0RenameStr W Wtmp target =
      .or (reachCertForm E Wtmp aTerm sTerm tTerm) (nonReachCertForm E Wtmp aTerm sTerm tTerm) := by
    dsimp only [target, sigmaB0RenameStr]
    rw [sigmaB0RenameStr_reachCertForm E W Wtmp aTerm sTerm tTerm hWE hWa hWs hWt,
        sigmaB0RenameStr_nonReachCertForm E W Wtmp aTerm sTerm tTerm hWE hWa hWs hWt]
  rw [hren]
  exact cnV0ExtSingle (v0W
    (v0_packCert_either E R N Wtmp aTerm sTerm tTerm idxVar
      (by dsimp only [idxVar, certLenTerm, rLenTerm, nLenTerm, NumTerm.maxVar]; omega))
    (by dsimp only [packCertCompForm]; v0m) (by v0m))

/-- **Two-Succedent `STCONN` / `coSTCONN` Dichotomy Inside `VNL`:**
Under `sTerm < aTerm` and `tTerm < aTerm`, `VNL` proves the two-succedent `Σ^B_1` sequent
`(∃ W₁ ≤ certLen(a), reachCertForm E W₁ a s t), (∃ W₂ ≤ certLen(a), nonReachCertForm E W₂ a s t)`. -/
def vnl_proves_stconn_or_nonreach (E W₁ W₂ : Nat) (aTerm sTerm tTerm : NumTerm)
    (hW1E : W₁ ≠ E) (hW1a : aTerm.hasStrVar W₁ = false)
    (hW1s : sTerm.hasStrVar W₁ = false) (hW1t : tTerm.hasStrVar W₁ = false)
    (hW2E : W₂ ≠ E) (hW2a : aTerm.hasStrVar W₂ = false)
    (hW2s : sTerm.hasStrVar W₂ = false) (hW2t : tTerm.hasStrVar W₂ = false) :
    VNLProof [] [.lt sTerm aTerm, .lt tTerm aTerm]
      [.bExStr W₁ (certLenTerm aTerm) (reachCertForm E W₁ aTerm sTerm tTerm),
       .bExStr W₂ (certLenTerm aTerm) (nonReachCertForm E W₂ aTerm sTerm tTerm)] := by
  let Wtmp := max E (max W₁ (max W₂ (max (numTermMaxStrVar aTerm)
    (max (numTermMaxStrVar sTerm) (numTermMaxStrVar tTerm))))) + 1
  have hTa : aTerm.hasStrVar Wtmp = false := numTerm_hasStrVar_of_gt aTerm (by omega)
  have hTs : sTerm.hasStrVar Wtmp = false := numTerm_hasStrVar_of_gt sTerm (by omega)
  have hTt : tTerm.hasStrVar Wtmp = false := numTerm_hasStrVar_of_gt tTerm (by omega)
  have hTcLen : (certLenTerm aTerm).hasStrVar Wtmp = false := by
    dsimp only [certLenTerm, rLenTerm, nLenTerm, NumTerm.hasStrVar]; simp [hTa]
  let disj := SigmaB0Form.or
    (reachCertForm E Wtmp aTerm sTerm tTerm) (nonReachCertForm E Wtmp aTerm sTerm tTerm)
  refine .cutSigmaB1 Wtmp Wtmp (certLenTerm aTerm) disj
    (fun _ h => (List.not_mem_nil h).elim) hTcLen
    (fun γ hγ => by
      rcases List.mem_cons.mp hγ with rfl | h1
      · exact Bool.or_eq_false_iff.mpr ⟨hTs, hTa⟩
      · rcases List.mem_singleton.mp h1 with rfl
        exact Bool.or_eq_false_iff.mpr ⟨hTt, hTa⟩)
    (fun δ hδ => by
      rcases List.mem_cons.mp hδ with rfl | h1
      · exact Bool.or_eq_false_iff.mpr
          ⟨Bool.or_eq_false_iff.mpr ⟨decide_eq_false (by omega), hTcLen⟩,
            reachCertForm_hasStrVar E W₁ Wtmp aTerm sTerm tTerm (by omega) (by omega) hTa hTs hTt⟩
      · rcases List.mem_singleton.mp h1 with rfl
        exact Bool.or_eq_false_iff.mpr
          ⟨Bool.or_eq_false_iff.mpr ⟨decide_eq_false (by omega), hTcLen⟩,
            nonReachCertForm_hasStrVar E W₂ Wtmp aTerm sTerm tTerm (by omega) (by omega) hTa hTs hTt⟩)
    (Or.inl rfl)
    (by
      have his := vnl_proves_immerman_szelepcsenyi E Wtmp aTerm sTerm tTerm (by omega) hTa hTs hTt
      exact .exchR (Δ₁ := [])
        (.bExStr W₁ (certLenTerm aTerm) (reachCertForm E W₁ aTerm sTerm tTerm))
        (.bExStr Wtmp (certLenTerm aTerm) disj)
        (.exchR (Δ₁ := [.bExStr W₁ (certLenTerm aTerm) (reachCertForm E W₁ aTerm sTerm tTerm)])
          (.bExStr W₂ (certLenTerm aTerm) (nonReachCertForm E W₂ aTerm sTerm tTerm))
          (.bExStr Wtmp (certLenTerm aTerm) disj)
          (.weakR (.bExStr W₁ (certLenTerm aTerm) (reachCertForm E W₁ aTerm sTerm tTerm))
            (.weakR (.bExStr W₂ (certLenTerm aTerm) (nonReachCertForm E W₂ aTerm sTerm tTerm)) his)))) ?_
  rw [sigmaB0RenameStr_self]
  refine cnCaseSplit (reachCertForm E Wtmp aTerm sTerm tTerm) ?_ ?_
  · refine .exStrRename W₁ Wtmp (certLenTerm aTerm) (reachCertForm E W₁ aTerm sTerm tTerm)
      List.mem_cons_self ?_
    rw [sigmaB0RenameStr_reachCertForm E W₁ Wtmp aTerm sTerm tTerm hW1E hW1a hW1s hW1t]
    exact cnV0ExtSingle (v0W (.ax (reachCertForm E Wtmp aTerm sTerm tTerm)) (by v0m) (by v0m))
  · refine .exchR (Δ₁ := [])
      (.bExStr W₂ (certLenTerm aTerm) (nonReachCertForm E W₂ aTerm sTerm tTerm))
      (.bExStr W₁ (certLenTerm aTerm) (reachCertForm E W₁ aTerm sTerm tTerm)) ?_
    refine .exStrRename W₂ Wtmp (certLenTerm aTerm) (nonReachCertForm E W₂ aTerm sTerm tTerm)
      List.mem_cons_self ?_
    rw [sigmaB0RenameStr_nonReachCertForm E W₂ Wtmp aTerm sTerm tTerm hW2E hW2a hW2s hW2t]
    exact cnV0ExtSingle (v0W (buildV0ExtTT
      (v0EnvOf [reachCertForm E Wtmp aTerm sTerm tTerm, nonReachCertForm E Wtmp aTerm sTerm tTerm]) 2
      [.neg (.atom 0), .or (.atom 0) (.atom 1)] [.atom 1] rfl)
      (by dsimp only [disj]; v0m) (by v0m))

/-- Closed universally-quantified `SOForm` sentence expressing Immerman–Szelepcsényi dichotomy
for all `a < B`, `s < a`, `t < a`, and graphs `E` of length `a²`. -/
def immermanSzelepcsenyiUniversalSOForm (B : NumTerm) : SOForm :=
  let aV := B.maxVar + 1
  let sV := aV + 1
  let tV := sV + 1
  .bAll aV B (.bAll sV (.var aV) (.bAll tV (.var aV)
    (.allStr 0 (.mul (.var aV) (.var aV))
      (.exStr 1 (certLenTerm (.var aV))
        (.s0 (.or (reachCertForm 0 1 (.var aV) (.var sV) (.var tV))
          (nonReachCertForm 0 1 (.var aV) (.var sV) (.var tV))))))))

/-- Standard-model validity of `immermanSzelepcsenyiUniversalSOForm B`. -/
theorem immermanSzelepcsenyiUniversalSOForm_valid (B : NumTerm) (ρ : Nat → Nat) (σ : Nat → Word) :
    SOSat ρ σ (immermanSzelepcsenyiUniversalSOForm B) := by
  let aV := B.maxVar + 1; let sV := aV + 1; let tV := sV + 1
  intro a _ s hs t ht e _
  let ρ' := updateEnv (updateEnv (updateEnv ρ aV a) sV s) tV t
  let σ' := updateEnv σ 0 e
  dsimp only [NumTerm.eval, NumTerm.evalLen] at hs ht
  rw [updateEnv_same] at hs
  rw [updateEnv_ne _ _ (show aV ≠ sV by dsimp only [aV, sV]; omega), updateEnv_same] at ht
  have ha_ev : (NumTerm.var aV).eval ρ' σ' = a := by
    dsimp only [NumTerm.eval, NumTerm.evalLen, ρ']
    rw [updateEnv_ne _ _ (show aV ≠ tV by dsimp only [aV, sV, tV]; omega),
        updateEnv_ne _ _ (show aV ≠ sV by dsimp only [aV, sV]; omega), updateEnv_same]
  have hs_ev : (NumTerm.var sV).eval ρ' σ' = s := by
    dsimp only [NumTerm.eval, NumTerm.evalLen, ρ']
    rw [updateEnv_ne _ _ (show sV ≠ tV by dsimp only [sV, tV]; omega), updateEnv_same]
  have ht_ev : (NumTerm.var tV).eval ρ' σ' = t := by
    dsimp only [NumTerm.eval, NumTerm.evalLen, ρ']; rw [updateEnv_same]
  have hsound := vnl_sound
    (vnl_proves_immerman_szelepcsenyi 0 1 (.var aV) (.var sV) (.var tV)
      (by decide) rfl rfl rfl) ρ' σ' (fun _ h => nomatch h)
  have hΓ : ∀ γ ∈ [SigmaB0Form.lt (.var sV) (.var aV), .lt (.var tV) (.var aV)],
      satSigmaB0 ρ' σ' γ = true := by
    intro γ hγ
    rcases List.mem_cons.mp hγ with rfl | h1
    · dsimp only [satSigmaB0]; rw [hs_ev, ha_ev]; exact decide_eq_true hs
    · rcases List.mem_singleton.mp h1 with rfl
      dsimp only [satSigmaB0]; rw [ht_ev, ha_ev]; exact decide_eq_true ht
  obtain ⟨δ, hδ, hsat⟩ := hsound hΓ
  rcases List.mem_singleton.mp hδ with rfl
  exact hsat

/-- **`coSTCONN` Arbitrary-Length Reflection Inside `VNL`:**
Inside `VNL`, `nonReachCertForm E W aTerm sTerm tTerm` syntactically refutes
`isPathForm E P aTerm lTerm sTerm tTerm` for every path variable `P` and length term `lTerm`. -/
def vnl_proves_coSTCONN_reflection (E W P : Nat) (aTerm lTerm sTerm tTerm : NumTerm) :
    VNLProof [] [nonReachCertForm E W aTerm sTerm tTerm, .lt sTerm aTerm, .lt tTerm aTerm,
      isPathForm E P aTerm lTerm sTerm tTerm] [] :=
  cnV0ExtFalse (v0_nonReachCert_refutes_any_path E W P aTerm lTerm sTerm tTerm)

/-- Negated-succedent formulation of `coSTCONN` reflection inside `VNL`. -/
def vnl_proves_coSTCONN_neg_path (E W P : Nat) (aTerm lTerm sTerm tTerm : NumTerm) :
    VNLProof [] [nonReachCertForm E W aTerm sTerm tTerm, .lt sTerm aTerm, .lt tTerm aTerm]
      [.s0 (.neg (isPathForm E P aTerm lTerm sTerm tTerm))] :=
  cnV0ExtSingle (.negR _ (ldWL (v0_nonReachCert_refutes_any_path E W P aTerm lTerm sTerm tTerm)
    (by v0m)))

/-- Standard-model soundness of `coSTCONN` reflection: any `W` satisfying `nonReachCertForm`
falsifies `isPathForm` across all path words `p : Word` and all `P`-free length terms `lTerm`. -/
theorem coSTCONN_reflection_sound (E W P : Nat) (aTerm lTerm sTerm tTerm : NumTerm)
    (hPW : P ≠ W) (hPE : P ≠ E)
    (hPa : aTerm.hasStrVar P = false)
    (hPs : sTerm.hasStrVar P = false) (hPt : tTerm.hasStrVar P = false)
    (ρ : Nat → Nat) (σ : Nat → Word)
    (hs : sTerm.eval ρ σ < aTerm.eval ρ σ) (ht : tTerm.eval ρ σ < aTerm.eval ρ σ)
    (hcert : satSigmaB0 ρ σ (nonReachCertForm E W aTerm sTerm tTerm) = true) :
    ∀ p : Word,
      satSigmaB0 ρ (updateEnv σ P p) (isPathForm E P aTerm lTerm sTerm tTerm) = false := by
  intro p
  cases hval : satSigmaB0 ρ (updateEnv σ P p) (isPathForm E P aTerm lTerm sTerm tTerm) with
  | false => rfl
  | true =>
      exfalso
      let σ' := updateEnv σ P p
      have hncP : (nonReachCertForm E W aTerm sTerm tTerm).hasStrVar P = false :=
        nonReachCertForm_hasStrVar E W P aTerm sTerm tTerm hPE hPW hPa hPs hPt
      have hlt_s : satSigmaB0 ρ σ' (.lt sTerm aTerm) = true := by
        rw [satSigmaB0_updateStr_unused P p σ (.lt sTerm aTerm) ρ
          (Bool.or_eq_false_iff.mpr ⟨hPs, hPa⟩)]
        exact decide_eq_true hs
      have hlt_t : satSigmaB0 ρ σ' (.lt tTerm aTerm) = true := by
        rw [satSigmaB0_updateStr_unused P p σ (.lt tTerm aTerm) ρ
          (Bool.or_eq_false_iff.mpr ⟨hPt, hPa⟩)]
        exact decide_eq_true ht
      have hnc' : satSigmaB0 ρ σ' (nonReachCertForm E W aTerm sTerm tTerm) = true := by
        rw [satSigmaB0_updateStr_unused P p σ _ ρ hncP]; exact hcert
      have hsound := vnl_sound
        (vnl_proves_coSTCONN_reflection E W P aTerm lTerm sTerm tTerm)
        ρ σ' (fun _ h => nomatch h)
      obtain ⟨δ, hδ, _⟩ := hsound fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h1
        · exact hnc'
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hlt_s
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact hlt_t
            · rcases List.mem_singleton.mp h3 with rfl; exact hval
      cases hδ


/-! ## Section 4: Complement Closure of `ProvablyDefinesLangCN` & `VNL` `STCONN`/`coSTCONN` -/

/-- `Σ^B_0`-definable prefix projection taking the first `lenTerm` bits of string `1`. -/
def takePrefixDef (lenTerm : NumTerm) : SigmaB0StrDef where
  lenTerm := lenTerm
  bitVar := 1
  bitForm := .mem (.var 1) 1

/-- Guarded replacement of string variable `1` inside `φ : SigmaB0Form` when embedding a witness
`Z` of length `lenTerm` as the `[0, lenTerm)` prefix of a longer witness `1`. -/
def guardStr1 (lenTerm : NumTerm) : SigmaB0Form → SigmaB0Form
  | .eq t₁ t₂ => .eq (t₁.substStrLen 1 lenTerm) (t₂.substStrLen 1 lenTerm)
  | .le t₁ t₂ => .le (t₁.substStrLen 1 lenTerm) (t₂.substStrLen 1 lenTerm)
  | .lt t₁ t₂ => .lt (t₁.substStrLen 1 lenTerm) (t₂.substStrLen 1 lenTerm)
  | .mem t U =>
      let t' := t.substStrLen 1 lenTerm
      if U = 1 then .and (.lt t' lenTerm) (.mem t' 1) else .mem t' U
  | .const b => .const b
  | .neg φ => .neg (guardStr1 lenTerm φ)
  | .and φ ψ => .and (guardStr1 lenTerm φ) (guardStr1 lenTerm ψ)
  | .or φ ψ => .or (guardStr1 lenTerm φ) (guardStr1 lenTerm ψ)
  | .bAll x b φ => .bAll x (b.substStrLen 1 lenTerm) (guardStr1 lenTerm φ)
  | .bEx x b φ => .bEx x (b.substStrLen 1 lenTerm) (guardStr1 lenTerm φ)

private theorem guardStr1_eq_substStrRaw (lenTerm : NumTerm) :
    ∀ ψ : SigmaB0Form, guardStr1 lenTerm ψ = ψ.substStrRaw 1 (takePrefixDef lenTerm)
  | .eq _ _ | .le _ _ | .lt _ _ | .const _ => rfl
  | .mem t U => by
      dsimp only [guardStr1, SigmaB0Form.substStrRaw, takePrefixDef]
      by_cases hU : U = 1
      · subst hU
        simp only [↓reduceIte]
        rfl
      · simp only [hU, ↓reduceIte]
  | .neg φ => congrArg SigmaB0Form.neg (guardStr1_eq_substStrRaw lenTerm φ)
  | .and φ ψ =>
      congrArg₂ SigmaB0Form.and (guardStr1_eq_substStrRaw lenTerm φ) (guardStr1_eq_substStrRaw lenTerm ψ)
  | .or φ ψ =>
      congrArg₂ SigmaB0Form.or (guardStr1_eq_substStrRaw lenTerm φ) (guardStr1_eq_substStrRaw lenTerm ψ)
  | .bAll _ _ φ => congrArg (SigmaB0Form.bAll _ _) (guardStr1_eq_substStrRaw lenTerm φ)
  | .bEx _ _ φ => congrArg (SigmaB0Form.bEx _ _) (guardStr1_eq_substStrRaw lenTerm φ)

private theorem takePrefixDef_eval_take (lenTerm : NumTerm) (ρ : Nat → Nat)
    (σ : Nat → Word) (w : Word)
    (hlen_s1 : lenTerm.hasStrVar 1 = false) (hw : lenTerm.eval ρ σ ≤ w.length) :
    (takePrefixDef lenTerm).eval ρ (updateEnv σ 1 w) = w.take (lenTerm.eval ρ σ) := by
  dsimp only [SigmaB0StrDef.eval, takePrefixDef]
  rw [numTerm_eval_updateStr_unused' 1 w ρ σ lenTerm hlen_s1]
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, List.length_take, Nat.min_eq_left hw]
  · intro i h1 h2
    rw [List.length_map, List.length_range] at h1
    rw [List.getElem_map, List.getElem_range, List.getElem_take]
    dsimp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen, OracleCircuit.lookup]
    rw [updateEnv_same, updateEnv_same, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le h1 hw),
      Option.getD_some]

private theorem lookup_take_eq (w : Word) (n k : Nat) :
    OracleCircuit.lookup (w.take n) k = (decide (k < n) && OracleCircuit.lookup w k) := by
  dsimp only [OracleCircuit.lookup]
  by_cases hk : k < n
  · rw [decide_eq_true hk, Bool.true_and, List.getElem?_take_of_lt hk]
  · rw [decide_eq_false hk, Bool.false_and, List.getElem?_eq_none (by rw [List.length_take]; omega)]; rfl

/-- Comprehension bit predicate appending one trailing bit `lastBit` at index `lenTerm` after a
string `Z` of length `lenTerm`. -/
def packBitPsi (Z : Nat) (lenTerm : NumTerm) (lastBit : SigmaB0Form) (idxVar : Nat) : SigmaB0Form :=
  .or (.and (.lt (.var idxVar) lenTerm) (.mem (.var idxVar) Z))
    (.and (.eq (.var idxVar) lenTerm) lastBit)

/-- Full `Σ^B_0`-comprehension formula `∀ idx < lenTerm + 1, W[idx] ↔ packBitPsi Z lenTerm lastBit idx`. -/
def packBitCompForm (Z W : Nat) (lenTerm : NumTerm) (lastBit : SigmaB0Form) (idxVar : Nat) :
    SigmaB0Form :=
  .bAll idxVar (.add lenTerm .one) (.iff (.mem (.var idxVar) W) (packBitPsi Z lenTerm lastBit idxVar))

private theorem sameShape_id_upd_fresh (idxVar : Nat) (jTerm : NumTerm) :
    ∀ φ : SigmaB0Form, φ.maxVar < idxVar →
      SameArithShapeEnv [] (updateEnv NumTerm.var idxVar jTerm) NumTerm.var φ φ := fun φ hφ =>
  sameArithShapeEnv_self [] φ (updateEnv NumTerm.var idxVar jTerm) NumTerm.var fun y hy _ _ _ => by
    rw [updateEnv_ne _ _ (by omega)]

private def v0_packBit_left (Z W : Nat) (lenTerm jTerm : NumTerm) (lastBit : SigmaB0Form)
    (idxVar : Nat) (hidx : max lenTerm.maxVar lastBit.maxVar < idxVar) :
    V0ExtProof [packBitCompForm Z W lenTerm lastBit idxVar, .lt jTerm lenTerm]
      [(SigmaB0Form.mem jTerm W).iff (.mem jTerm Z)] := by
  let inst := (SigmaB0Form.mem jTerm W).iff
    (.or (.and (.lt jTerm lenTerm) (.mem jTerm Z)) (.and (.eq jTerm lenTerm) lastBit))
  refine v0Cut1 (.lt jTerm (.add lenTerm .one))
    (v0A1 (.lt jTerm lenTerm) (.lt jTerm (.add lenTerm .one)) rfl rfl
      fun _ _ h => by dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega) ?_
  refine v0SwapL _ _ (v0BAllUse idxVar (.add lenTerm .one) jTerm
    ((SigmaB0Form.mem (.var idxVar) W).iff (packBitPsi Z lenTerm lastBit idxVar)) inst
    (by
      set s1 := updateEnv NumTerm.var idxVar jTerm
      have hl : ∀ ρ L, evalSub s1 ρ L lenTerm = evalSub NumTerm.var ρ L lenTerm := fun ρ L => by
        rw [evalSub_upd1_fresh idxVar (by omega), evalSub_id_eq]
      have hj : ∀ ρ L, evalSub s1 ρ L (.var idxVar) = evalSub NumTerm.var ρ L jTerm := fun _ _ => by
        rw [evalSub_id_eq]; dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]
      exact sameShape_iff ⟨rfl, fun ρ L _ => hj ρ L⟩
        ⟨⟨fun ρ L _ => by rw [hj ρ L, hl ρ L], ⟨rfl, fun ρ L _ => hj ρ L⟩⟩,
         ⟨fun ρ L _ => by rw [hj ρ L, hl ρ L],
          sameShape_id_upd_fresh idxVar jTerm lastBit (by omega)⟩⟩)
    (v0W (.ax (.lt jTerm (.add lenTerm .one))) (by v0m) (by v0m)) ?_)
  refine v0IffR _ _ ?_ ?_
  · refine v0Cut1 (.or (.and (.lt jTerm lenTerm) (.mem jTerm Z)) (.and (.eq jTerm lenTerm) lastBit))
      (ldIffMP _ _ (v0W (.ax inst) (by v0m) (by v0m)) (v0W (.ax (.mem jTerm W)) (by v0m) (by v0m))) ?_
    exact .orL _ _
      (v0AndL _ _ (v0W (.ax (.mem jTerm Z)) (by v0m) (by v0m)))
      (v0AndL _ _ (v0ABot2 (.lt jTerm lenTerm) (.eq jTerm lenTerm) rfl rfl
        fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega))
  · exact ldIffMPR _ _ (v0W (.ax inst) (by v0m) (by v0m))
      (.orR₁ _ _ (.andR _ _
        (v0W (.ax (.lt jTerm lenTerm)) (by v0m) (by v0m))
        (v0W (.ax (.mem jTerm Z)) (by v0m) (by v0m))))

private def v0_packBit_last (Z W : Nat) (lenTerm : NumTerm) (lastBit : SigmaB0Form)
    (idxVar : Nat) (hidx : max lenTerm.maxVar lastBit.maxVar < idxVar) :
    V0ExtProof [packBitCompForm Z W lenTerm lastBit idxVar]
      [(SigmaB0Form.mem lenTerm W).iff lastBit] := by
  let inst := (SigmaB0Form.mem lenTerm W).iff
    (.or (.and (.lt lenTerm lenTerm) (.mem lenTerm Z)) (.and (.eq lenTerm lenTerm) lastBit))
  refine v0Cut1 (.lt lenTerm (.add lenTerm .one))
    (v0ATrue (.lt lenTerm (.add lenTerm .one)) rfl
      (fun _ _ => by dsimp only [satArithAtomP, NumTerm.evalLen]; omega) List.mem_cons_self) ?_
  refine v0SwapL _ _ (v0BAllUse idxVar (.add lenTerm .one) lenTerm
    ((SigmaB0Form.mem (.var idxVar) W).iff (packBitPsi Z lenTerm lastBit idxVar)) inst
    (by
      set s1 := updateEnv NumTerm.var idxVar lenTerm
      have hl : ∀ ρ L, evalSub s1 ρ L lenTerm = evalSub NumTerm.var ρ L lenTerm := fun ρ L => by
        rw [evalSub_upd1_fresh idxVar (by omega), evalSub_id_eq]
      have hj : ∀ ρ L, evalSub s1 ρ L (.var idxVar) = evalSub NumTerm.var ρ L lenTerm := fun _ _ => by
        rw [evalSub_id_eq]; dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]
      exact sameShape_iff ⟨rfl, fun ρ L _ => hj ρ L⟩
        ⟨⟨fun ρ L _ => by rw [hj ρ L, hl ρ L], ⟨rfl, fun ρ L _ => hj ρ L⟩⟩,
         ⟨fun ρ L _ => by rw [hj ρ L, hl ρ L],
          sameShape_id_upd_fresh idxVar lenTerm lastBit (by omega)⟩⟩)
    (v0W (.ax (.lt lenTerm (.add lenTerm .one))) (by v0m) (by v0m)) ?_)
  refine v0IffR _ _ ?_ ?_
  · refine v0Cut1 (.or (.and (.lt lenTerm lenTerm) (.mem lenTerm Z)) (.and (.eq lenTerm lenTerm) lastBit))
      (ldIffMP _ _ (v0W (.ax inst) (by v0m) (by v0m)) (v0W (.ax (.mem lenTerm W)) (by v0m) (by v0m))) ?_
    exact .orL _ _
      (v0AndL _ _ (v0ABot1 (.lt lenTerm lenTerm) rfl
        fun _ _ h => by dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega))
      (v0AndL _ _ (v0W (.ax lastBit) (by v0m) (by v0m)))
  · exact ldIffMPR _ _ (v0W (.ax inst) (by v0m) (by v0m))
      (.orR₂ _ _ (.andR _ _
        (v0ATrue (.eq lenTerm lenTerm) rfl (fun _ _ => rfl) List.mem_cons_self)
        (v0W (.ax lastBit) (by v0m) (by v0m))))

private def sigmaB0Size : SigmaB0Form → Nat
  | .eq _ _ | .le _ _ | .lt _ _ | .mem _ _ | .const _ => 1
  | .neg φ => sigmaB0Size φ + 1
  | .and φ ψ | .or φ ψ => sigmaB0Size φ + sigmaB0Size ψ + 1
  | .bAll _ _ φ | .bEx _ _ φ => sigmaB0Size φ + 1

private theorem sigmaB0Size_substNumRaw (x : Nat) (s : NumTerm) :
    ∀ φ : SigmaB0Form, sigmaB0Size (φ.substNumRaw x s) = sigmaB0Size φ
  | .eq _ _ | .le _ _ | .lt _ _ | .mem _ _ | .const _ => rfl
  | .neg φ => congrArg (· + 1) (sigmaB0Size_substNumRaw x s φ)
  | .and φ ψ | .or φ ψ => by
      dsimp only [SigmaB0Form.substNumRaw, sigmaB0Size]
      rw [sigmaB0Size_substNumRaw x s φ, sigmaB0Size_substNumRaw x s ψ]
  | .bAll y _ φ | .bEx y _ φ => by
      dsimp only [SigmaB0Form.substNumRaw, sigmaB0Size]
      split_ifs <;> simp [sigmaB0Size_substNumRaw x s φ]

private theorem boundVarsGe_substNumRaw (x lo : Nat) (s : NumTerm) :
    ∀ φ : SigmaB0Form, φ.boundVarsGe lo → (φ.substNumRaw x s).boundVarsGe lo
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .mem _ _, _ | .const _, _ => trivial
  | .neg φ, h => boundVarsGe_substNumRaw x lo s φ h
  | .and φ ψ, h | .or φ ψ, h =>
      ⟨boundVarsGe_substNumRaw x lo s φ h.1, boundVarsGe_substNumRaw x lo s ψ h.2⟩
  | .bAll y _ φ, h | .bEx y _ φ, h => by
      dsimp only [SigmaB0Form.substNumRaw, SigmaB0Form.boundVarsGe]
      refine ⟨h.1, ?_⟩
      split_ifs
      · exact h.2
      · exact boundVarsGe_substNumRaw x lo s φ h.2

private theorem numTerm_substNum_unused (x : Nat) (s : NumTerm) :
    ∀ t : NumTerm, t.maxVar < x → t.substNum x s = t
  | .var y, hy => by
      dsimp only [NumTerm.maxVar] at hy
      simp [NumTerm.substNum, show y ≠ x by omega]
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .add t₁ t₂, h | .mul t₁ t₂, h => by
      dsimp only [NumTerm.maxVar] at h; dsimp only [NumTerm.substNum]
      rw [numTerm_substNum_unused x s t₁ (by omega), numTerm_substNum_unused x s t₂ (by omega)]

private theorem substStrLen_comm_substNum (x Y : Nat) (lenTerm s : NumTerm)
    (hlen : lenTerm.maxVar < x) :
    ∀ t : NumTerm, (t.substNum x s).substStrLen Y lenTerm =
      (t.substStrLen Y lenTerm).substNum x (s.substStrLen Y lenTerm)
  | .var y => by dsimp only [NumTerm.substNum, NumTerm.substStrLen]; split_ifs <;> rfl
  | .zero | .one => rfl
  | .len U => by
      dsimp only [NumTerm.substNum, NumTerm.substStrLen]
      split_ifs
      · exact (numTerm_substNum_unused x _ lenTerm hlen).symm
      · rfl
  | .add t₁ t₂ | .mul t₁ t₂ => by
      dsimp only [NumTerm.substNum, NumTerm.substStrLen]
      rw [substStrLen_comm_substNum x Y lenTerm s hlen t₁,
          substStrLen_comm_substNum x Y lenTerm s hlen t₂]

private theorem renameStr_comm_substNum (Y Z x : Nat) (s : NumTerm) :
    ∀ t : NumTerm, (numTermRenameStr Y Z t).substNum x (numTermRenameStr Y Z s) =
      numTermRenameStr Y Z (t.substNum x s)
  | .var y => by dsimp only [numTermRenameStr, NumTerm.substNum]; split_ifs <;> rfl
  | .zero | .one => rfl
  | .len U => by dsimp only [numTermRenameStr]; cases U == Y <;> rfl
  | .add t₁ t₂ | .mul t₁ t₂ => by
      dsimp only [numTermRenameStr, NumTerm.substNum]
      rw [renameStr_comm_substNum Y Z x s t₁, renameStr_comm_substNum Y Z x s t₂]

private theorem sigmaB0RenameStr_comm_substNumRaw (Y Z x z : Nat) :
    ∀ φ : SigmaB0Form,
      (sigmaB0RenameStr Y Z φ).substNumRaw x (.var z) =
        sigmaB0RenameStr Y Z (φ.substNumRaw x (.var z))
  | .eq a b | .le a b | .lt a b => by
      dsimp only [sigmaB0RenameStr, SigmaB0Form.substNumRaw]
      rw [← renameStr_comm_substNum Y Z x (.var z) a, ← renameStr_comm_substNum Y Z x (.var z) b]
      rfl
  | .mem t U => by
      dsimp only [sigmaB0RenameStr, SigmaB0Form.substNumRaw]
      rw [← renameStr_comm_substNum Y Z x (.var z) t]; rfl
  | .const _ => rfl
  | .neg φ => congrArg SigmaB0Form.neg (sigmaB0RenameStr_comm_substNumRaw Y Z x z φ)
  | .and φ ψ =>
      congrArg₂ SigmaB0Form.and
        (sigmaB0RenameStr_comm_substNumRaw Y Z x z φ) (sigmaB0RenameStr_comm_substNumRaw Y Z x z ψ)
  | .or φ ψ =>
      congrArg₂ SigmaB0Form.or
        (sigmaB0RenameStr_comm_substNumRaw Y Z x z φ) (sigmaB0RenameStr_comm_substNumRaw Y Z x z ψ)
  | .bAll y b φ | .bEx y b φ => by
      dsimp only [sigmaB0RenameStr, SigmaB0Form.substNumRaw]
      rw [← renameStr_comm_substNum Y Z x (.var z) b]
      split_ifs <;> simp [sigmaB0RenameStr_comm_substNumRaw Y Z x z φ, numTermRenameStr]

private theorem guardStr1_comm_substNumRaw (lenTerm : NumTerm) (x z : Nat)
    (hlen : lenTerm.maxVar < x) :
    ∀ φ : SigmaB0Form,
      (guardStr1 lenTerm φ).substNumRaw x (.var z) =
        guardStr1 lenTerm (φ.substNumRaw x (.var z))
  | .eq a b | .le a b | .lt a b => by
      dsimp only [guardStr1, SigmaB0Form.substNumRaw]
      rw [substStrLen_comm_substNum x 1 lenTerm (.var z) hlen a,
          substStrLen_comm_substNum x 1 lenTerm (.var z) hlen b]; rfl
  | .mem t U => by
      dsimp only [guardStr1, SigmaB0Form.substNumRaw]
      have ht := substStrLen_comm_substNum x 1 lenTerm (.var z) hlen t
      dsimp only [NumTerm.substStrLen] at ht
      split_ifs
      · dsimp only [SigmaB0Form.substNumRaw]
        rw [ht, numTerm_substNum_unused x (.var z) lenTerm hlen]
      · dsimp only [SigmaB0Form.substNumRaw]; rw [ht]
  | .const _ => rfl
  | .neg φ => congrArg SigmaB0Form.neg (guardStr1_comm_substNumRaw lenTerm x z hlen φ)
  | .and φ ψ =>
      congrArg₂ SigmaB0Form.and
        (guardStr1_comm_substNumRaw lenTerm x z hlen φ)
        (guardStr1_comm_substNumRaw lenTerm x z hlen ψ)
  | .or φ ψ =>
      congrArg₂ SigmaB0Form.or
        (guardStr1_comm_substNumRaw lenTerm x z hlen φ)
        (guardStr1_comm_substNumRaw lenTerm x z hlen ψ)
  | .bAll y b φ | .bEx y b φ => by
      dsimp only [guardStr1, SigmaB0Form.substNumRaw]
      rw [substStrLen_comm_substNum x 1 lenTerm (.var z) hlen b]
      split_ifs <;> simp [guardStr1_comm_substNumRaw lenTerm x z hlen φ, NumTerm.substStrLen]

private theorem evalSub_substNum_var (s₁ s₂ : Nat → NumTerm) (x z : Nat) (ρ L : Nat → Nat)
    (hz : s₂ z = .var z) :
    ∀ t : NumTerm,
      (∀ y ≤ t.maxVar, (s₁ y).evalLen ρ L =
        (if y = x then NumTerm.var z else s₂ y).evalLen ρ L) →
      evalSub s₁ ρ L t = evalSub s₂ ρ L (t.substNum x (.var z))
  | .var y, h => by
      have hy := h y (Nat.le_refl y)
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte] at hy
        simp only [NumTerm.substNum, ↓reduceIte]
        dsimp only [evalSub, NumTerm.evalLen]
        rw [hz]; exact hy
      · simp only [hyx, ↓reduceIte] at hy
        simp only [NumTerm.substNum, hyx, ↓reduceIte]
        exact hy
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .add t₁ t₂, h | .mul t₁ t₂, h => by
      dsimp only [NumTerm.substNum, NumTerm.maxVar] at h ⊢
      simp only [evalSub_add_eq, evalSub_mul_eq,
        evalSub_substNum_var s₁ s₂ x z ρ L hz t₁ (fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _))),
        evalSub_substNum_var s₁ s₂ x z ρ L hz t₂ (fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))]

private theorem sameShape_substNumRaw_env :
    ∀ (θ : SigmaB0Form) (x z : Nat) (s₁ s₂ : Nat → NumTerm),
      θ.maxVar < z → s₂ z = .var z →
      (∀ y ≤ θ.maxVar, ∀ ρ L, (s₁ y).evalLen ρ L =
        (if y = x then NumTerm.var z else s₂ y).evalLen ρ L) →
      SameArithShapeEnv [] s₁ s₂ θ (θ.substNumRaw x (.var z))
  | .eq a b, x, z, s₁, s₂, _, hz, h | .le a b, x, z, s₁, s₂, _, hz, h | .lt a b, x, z, s₁, s₂, _, hz, h =>
      fun ρ L _ => by
        dsimp only [SigmaB0Form.maxVar] at h
        rw [evalSub_substNum_var s₁ s₂ x z ρ L hz a (fun y hy => h y (by omega) ρ L),
            evalSub_substNum_var s₁ s₂ x z ρ L hz b (fun y hy => h y (by omega) ρ L)]
  | .mem t _, x, z, s₁, s₂, _, hz, h =>
      ⟨rfl, fun ρ L _ => evalSub_substNum_var s₁ s₂ x z ρ L hz t (fun y hy => h y hy ρ L)⟩
  | .const _, _, _, _, _, _, _, _ => rfl
  | .neg α, x, z, s₁, s₂, hmax, hz, h =>
      sameShape_substNumRaw_env α x z s₁ s₂ hmax hz h
  | .and α β, x, z, s₁, s₂, hmax, hz, h =>
      ⟨sameShape_substNumRaw_env α x z s₁ s₂ (by dsimp only [SigmaB0Form.maxVar] at hmax; omega) hz
         (fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _))),
       sameShape_substNumRaw_env β x z s₁ s₂ (by dsimp only [SigmaB0Form.maxVar] at hmax; omega) hz
         (fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))⟩
  | .or α β, x, z, s₁, s₂, hmax, hz, h =>
      ⟨sameShape_substNumRaw_env α x z s₁ s₂ (by dsimp only [SigmaB0Form.maxVar] at hmax; omega) hz
         (fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _))),
       sameShape_substNumRaw_env β x z s₁ s₂ (by dsimp only [SigmaB0Form.maxVar] at hmax; omega) hz
         (fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))⟩
  | .bAll y b α, x, z, s₁, s₂, hmax, hz, h | .bEx y b α, x, z, s₁, s₂, hmax, hz, h => by
      dsimp only [SigmaB0Form.maxVar] at hmax
      refine ⟨fun ρ L _ => evalSub_substNum_var s₁ s₂ x z ρ L hz b
        (fun w hw => h w (by dsimp only [SigmaB0Form.maxVar]; omega) ρ L), fun u => ?_⟩
      by_cases hyx : y = x
      · subst hyx; simp only [↓reduceIte]
        exact sameArithShapeEnv_self [] α (updateEnv s₁ y u) (updateEnv s₂ y u) fun w hw ρ L _ => by
          by_cases hwy : w = y
          · subst hwy; rw [updateEnv_same, updateEnv_same]
          · rw [updateEnv_ne _ _ hwy, updateEnv_ne _ _ hwy]
            have hw0 := h w (by dsimp only [SigmaB0Form.maxVar]; omega) ρ L
            simp only [hwy, ↓reduceIte] at hw0; exact hw0
      · simp only [hyx, ↓reduceIte]
        refine sameShape_substNumRaw_env α x z (updateEnv s₁ y u) (updateEnv s₂ y u) (by omega)
          (by rw [updateEnv_ne _ _ (show z ≠ y by omega)]; exact hz) fun w hw ρ L => ?_
        by_cases hwy : w = y
        · subst hwy; simp only [hyx, ↓reduceIte, updateEnv_same]
        · rw [updateEnv_ne _ _ hwy]
          by_cases hwx : w = x
          · subst hwx; simp only [↓reduceIte]
            have hw0 := h w (by dsimp only [SigmaB0Form.maxVar]; omega) ρ L
            simp only [↓reduceIte] at hw0; exact hw0
          · simp only [hwx, ↓reduceIte, updateEnv_ne _ _ hwy]
            have hw0 := h w (by dsimp only [SigmaB0Form.maxVar]; omega) ρ L
            simp only [hwx, ↓reduceIte] at hw0; exact hw0

private theorem sameShape_to_substNumRaw (θ : SigmaB0Form) (x z : Nat) (hz : θ.maxVar < z) :
    SameArithShapeEnv [] (updateEnv NumTerm.var x (.var z)) NumTerm.var θ (θ.substNumRaw x (.var z)) :=
  sameShape_substNumRaw_env θ x z (updateEnv NumTerm.var x (.var z)) NumTerm.var hz rfl
    fun y _ _ _ => by by_cases hyx : y = x <;> simp [updateEnv, hyx]

private theorem evalSub_renameStr_mapVar (Z : Nat) (ren : Nat → Nat) (s₁ s₂ : Nat → NumTerm) :
    ∀ (t : NumTerm),
      (∀ x ≤ t.maxVar, ∀ ρ L, (s₁ x).evalLen ρ L = (s₂ (ren x)).evalLen ρ L) →
      ∀ ρ L, evalSub s₁ ρ L (numTermRenameStr 1 Z t) =
        evalSub s₂ ρ L (numTermRenameStr 1 Z (t.mapVar ren))
  | .var x, ht, ρ, L => ht x (Nat.le_refl x) ρ L
  | .zero, _, _, _ | .one, _, _, _ => rfl
  | .len U, _, _, _ => by dsimp only [NumTerm.mapVar, numTermRenameStr]; cases U == 1 <;> rfl
  | .add t₁ t₂, ht, ρ, L | .mul t₁ t₂, ht, ρ, L => by
      dsimp only [NumTerm.maxVar] at ht
      dsimp only [NumTerm.mapVar, numTermRenameStr]
      simp only [evalSub_add_eq, evalSub_mul_eq,
        evalSub_renameStr_mapVar Z ren s₁ s₂ t₁ (fun x hx => ht x (by omega)) ρ L,
        evalSub_renameStr_mapVar Z ren s₁ s₂ t₂ (fun x hx => ht x (by omega)) ρ L]

private theorem sameShape_renameStr_freshen (Z : Nat) :
    ∀ (φ : SigmaB0Form) (ren : Nat → Nat) (next : Nat) (s₁ s₂ : Nat → NumTerm),
      (∀ x ≤ φ.maxVar, ren x < next) →
      (∀ x ≤ φ.maxVar, ∀ ρ L, (s₁ x).evalLen ρ L = (s₂ (ren x)).evalLen ρ L) →
      SameArithShapeEnv [] s₁ s₂ (sigmaB0RenameStr 1 Z φ) (sigmaB0RenameStr 1 Z (φ.freshen ren next).1)
  | .eq a b, ren, _, s₁, s₂, _, h | .le a b, ren, _, s₁, s₂, _, h | .lt a b, ren, _, s₁, s₂, _, h => by
      intro ρ L _; dsimp only [SigmaB0Form.maxVar] at h
      rw [evalSub_renameStr_mapVar Z ren s₁ s₂ a (fun x hx => h x (by omega)) ρ L,
          evalSub_renameStr_mapVar Z ren s₁ s₂ b (fun x hx => h x (by omega)) ρ L]
  | .mem t _, ren, _, s₁, s₂, _, h =>
      ⟨rfl, fun ρ L _ => evalSub_renameStr_mapVar Z ren s₁ s₂ t h ρ L⟩
  | .const _, _, _, _, _, _, _ => rfl
  | .neg φ, ren, next, s₁, s₂, hlt, h =>
      sameShape_renameStr_freshen Z φ ren next s₁ s₂ hlt h
  | .and φ ψ, ren, next, s₁, s₂, hlt, h =>
      ⟨sameShape_renameStr_freshen Z φ ren next s₁ s₂
         (fun x hx => hlt x (Nat.le_trans hx (Nat.le_max_left _ _)))
         (fun x hx => h x (Nat.le_trans hx (Nat.le_max_left _ _))),
       sameShape_renameStr_freshen Z ψ ren (φ.freshen ren next).2 s₁ s₂
         (fun x hx => Nat.lt_of_lt_of_le (hlt x (Nat.le_trans hx (Nat.le_max_right _ _)))
           (φ.freshen_le_snd ren next))
         (fun x hx => h x (Nat.le_trans hx (Nat.le_max_right _ _)))⟩
  | .or φ ψ, ren, next, s₁, s₂, hlt, h =>
      ⟨sameShape_renameStr_freshen Z φ ren next s₁ s₂
         (fun x hx => hlt x (Nat.le_trans hx (Nat.le_max_left _ _)))
         (fun x hx => h x (Nat.le_trans hx (Nat.le_max_left _ _))),
       sameShape_renameStr_freshen Z ψ ren (φ.freshen ren next).2 s₁ s₂
         (fun x hx => Nat.lt_of_lt_of_le (hlt x (Nat.le_trans hx (Nat.le_max_right _ _)))
           (φ.freshen_le_snd ren next))
         (fun x hx => h x (Nat.le_trans hx (Nat.le_max_right _ _)))⟩
  | .bAll x b φ, ren, next, s₁, s₂, hlt, h | .bEx x b φ, ren, next, s₁, s₂, hlt, h =>
      ⟨fun ρ L _ => evalSub_renameStr_mapVar Z ren s₁ s₂ b
         (fun y hy ρ' L' => h y (by dsimp only [SigmaB0Form.maxVar]; omega) ρ' L') ρ L,
        fun u => sameShape_renameStr_freshen Z φ (updateEnv ren x next) (next + 1)
          (updateEnv s₁ x u) (updateEnv s₂ next u)
          (fun y hy => by
            by_cases hyx : y = x
            · subst hyx; rw [updateEnv_same]; exact Nat.lt_succ_self next
            · rw [updateEnv_ne _ _ hyx]
              exact Nat.lt_succ_of_lt (hlt y (by dsimp only [SigmaB0Form.maxVar]; omega)))
          (fun y hy ρ L => by
            by_cases hyx : y = x
            · subst hyx; rw [updateEnv_same, updateEnv_same, updateEnv_same]
            · have hne : ren y ≠ next :=
                Nat.ne_of_lt (hlt y (by dsimp only [SigmaB0Form.maxVar]; omega))
              rw [updateEnv_ne _ _ hyx, updateEnv_ne _ _ hyx, updateEnv_ne _ _ hne]
              exact h y (by dsimp only [SigmaB0Form.maxVar]; omega) ρ L)⟩

private theorem evalLen_renameStr_eq_substStrLen (Z W : Nat) (lenTerm : NumTerm) (ρ L : Nat → Nat)
    (hZ1 : Z ≠ 1) (hWlen : lenTerm.hasStrVar 1 = false)
    (hLZ : L Z = lenTerm.evalLen ρ L) :
    ∀ t : NumTerm,
      (numTermRenameStr 1 Z t).evalLen ρ L =
        (numTermRenameStr 1 W (t.substStrLen 1 lenTerm)).evalLen ρ L
  | .var _ | .zero | .one => rfl
  | .len U => by
      dsimp only [numTermRenameStr, NumTerm.substStrLen]
      by_cases hU : U = 1
      · subst hU
        simp only [↓reduceIte, numTermRenameStr_unused 1 W lenTerm hWlen,
          NumTerm.evalLen, hLZ]
      · simp only [hU, ↓reduceIte, numTermRenameStr]
  | .add t₁ t₂ | .mul t₁ t₂ => by
      dsimp only [numTermRenameStr, NumTerm.substStrLen, NumTerm.evalLen]
      rw [evalLen_renameStr_eq_substStrLen Z W lenTerm ρ L hZ1 hWlen hLZ t₁,
          evalLen_renameStr_eq_substStrLen Z W lenTerm ρ L hZ1 hWlen hLZ t₂]

private def v0_guardStr1_iff (Z W : Nat) (lenTerm : NumTerm) (lastBit : SigmaB0Form)
    (idxVar : Nat) (hZ1 : Z ≠ 1) (hW1 : W ≠ 1)
    (hlen_mv : lenTerm.maxVar = 0) (hlen_s1 : lenTerm.hasStrVar 1 = false)
    (hidx : max lenTerm.maxVar lastBit.maxVar < idxVar) :
    ∀ (n : Nat) (ψ : SigmaB0Form), sigmaB0Size ψ ≤ n → ψ.boundVarsGe 1 →
      V0ExtProof [.eq (.len Z) lenTerm, packBitCompForm Z W lenTerm lastBit idxVar]
        [(sigmaB0RenameStr 1 Z ψ).iff (sigmaB0RenameStr 1 W (guardStr1 lenTerm ψ))]
  | 0, ψ, hsz, _ => by cases ψ <;> simp [sigmaB0Size] at hsz
  | n + 1, .eq a b, _, _ => by
      dsimp only [sigmaB0RenameStr, guardStr1]
      refine v0IffR _ _ ?_ ?_
      · exact v0A2 (.eq (.len Z) lenTerm)
          (.eq (numTermRenameStr 1 Z a) (numTermRenameStr 1 Z b))
          (.eq (numTermRenameStr 1 W (a.substStrLen 1 lenTerm))
               (numTermRenameStr 1 W (b.substStrLen 1 lenTerm)))
          rfl rfl rfl fun ρ L hLZ h => by
            dsimp only [satArithAtomP, NumTerm.evalLen] at hLZ h ⊢
            rw [← evalLen_renameStr_eq_substStrLen Z W lenTerm ρ L hZ1 hlen_s1 hLZ a,
                ← evalLen_renameStr_eq_substStrLen Z W lenTerm ρ L hZ1 hlen_s1 hLZ b]; exact h
      · exact v0A2 (.eq (.len Z) lenTerm)
          (.eq (numTermRenameStr 1 W (a.substStrLen 1 lenTerm))
               (numTermRenameStr 1 W (b.substStrLen 1 lenTerm)))
          (.eq (numTermRenameStr 1 Z a) (numTermRenameStr 1 Z b))
          rfl rfl rfl fun ρ L hLZ h => by
            dsimp only [satArithAtomP, NumTerm.evalLen] at hLZ h ⊢
            rw [evalLen_renameStr_eq_substStrLen Z W lenTerm ρ L hZ1 hlen_s1 hLZ a,
                evalLen_renameStr_eq_substStrLen Z W lenTerm ρ L hZ1 hlen_s1 hLZ b]; exact h
  | n + 1, .le a b, _, _ => by
      dsimp only [sigmaB0RenameStr, guardStr1]
      refine v0IffR _ _ ?_ ?_
      · exact v0A2 (.eq (.len Z) lenTerm)
          (.le (numTermRenameStr 1 Z a) (numTermRenameStr 1 Z b))
          (.le (numTermRenameStr 1 W (a.substStrLen 1 lenTerm))
               (numTermRenameStr 1 W (b.substStrLen 1 lenTerm)))
          rfl rfl rfl fun ρ L hLZ h => by
            dsimp only [satArithAtomP, NumTerm.evalLen] at hLZ h ⊢
            rw [← evalLen_renameStr_eq_substStrLen Z W lenTerm ρ L hZ1 hlen_s1 hLZ a,
                ← evalLen_renameStr_eq_substStrLen Z W lenTerm ρ L hZ1 hlen_s1 hLZ b]; exact h
      · exact v0A2 (.eq (.len Z) lenTerm)
          (.le (numTermRenameStr 1 W (a.substStrLen 1 lenTerm))
               (numTermRenameStr 1 W (b.substStrLen 1 lenTerm)))
          (.le (numTermRenameStr 1 Z a) (numTermRenameStr 1 Z b))
          rfl rfl rfl fun ρ L hLZ h => by
            dsimp only [satArithAtomP, NumTerm.evalLen] at hLZ h ⊢
            rw [evalLen_renameStr_eq_substStrLen Z W lenTerm ρ L hZ1 hlen_s1 hLZ a,
                evalLen_renameStr_eq_substStrLen Z W lenTerm ρ L hZ1 hlen_s1 hLZ b]; exact h
  | n + 1, .lt a b, _, _ => by
      dsimp only [sigmaB0RenameStr, guardStr1]
      refine v0IffR _ _ ?_ ?_
      · exact v0A2 (.eq (.len Z) lenTerm)
          (.lt (numTermRenameStr 1 Z a) (numTermRenameStr 1 Z b))
          (.lt (numTermRenameStr 1 W (a.substStrLen 1 lenTerm))
               (numTermRenameStr 1 W (b.substStrLen 1 lenTerm)))
          rfl rfl rfl fun ρ L hLZ h => by
            dsimp only [satArithAtomP, NumTerm.evalLen] at hLZ h ⊢
            rw [← evalLen_renameStr_eq_substStrLen Z W lenTerm ρ L hZ1 hlen_s1 hLZ a,
                ← evalLen_renameStr_eq_substStrLen Z W lenTerm ρ L hZ1 hlen_s1 hLZ b]; exact h
      · exact v0A2 (.eq (.len Z) lenTerm)
          (.lt (numTermRenameStr 1 W (a.substStrLen 1 lenTerm))
               (numTermRenameStr 1 W (b.substStrLen 1 lenTerm)))
          (.lt (numTermRenameStr 1 Z a) (numTermRenameStr 1 Z b))
          rfl rfl rfl fun ρ L hLZ h => by
            dsimp only [satArithAtomP, NumTerm.evalLen] at hLZ h ⊢
            rw [evalLen_renameStr_eq_substStrLen Z W lenTerm ρ L hZ1 hlen_s1 hLZ a,
                evalLen_renameStr_eq_substStrLen Z W lenTerm ρ L hZ1 hlen_s1 hLZ b]; exact h
  | n + 1, .mem t U, _, _ => by
      let tZ := numTermRenameStr 1 Z t
      let tW := numTermRenameStr 1 W (t.substStrLen 1 lenTerm)
      have ht_eq : V0ExtProof [.eq (.len Z) lenTerm] [.eq tZ tW] :=
        v0A1 (.eq (.len Z) lenTerm) (.eq tZ tW) rfl rfl fun ρ L hLZ =>
          evalLen_renameStr_eq_substStrLen Z W lenTerm ρ L hZ1 hlen_s1 hLZ t
      by_cases hU : U = 1
      · subst hU
        change V0ExtProof _ [(SigmaB0Form.mem tZ Z).iff
          (.and (.lt tW (numTermRenameStr 1 W lenTerm)) (.mem tW W))]
        rw [numTermRenameStr_unused 1 W lenTerm hlen_s1]
        refine v0Cut1 (.eq tZ tW) (v0W ht_eq (by v0m) (by v0m)) (v0IffR _ _ ?_ (v0AndL _ _ ?_))
        · refine v0Cut1 (.lt tZ (.len Z))
            (v0W (V0ExtProof.basicMemLtLen tZ Z) (by v0m) (by v0m)) ?_
          refine v0Cut1 (.lt tW lenTerm)
            (v0A3 (.lt tZ (.len Z)) (.eq (.len Z) lenTerm) (.eq tZ tW) (.lt tW lenTerm)
              rfl rfl rfl rfl fun _ _ h1 h2 h3 => by
                dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega) ?_
          refine v0Cut1 (.mem tW Z)
            (v0MemTransfer Z tZ tW (v0W (.ax (.eq tZ tW)) (by v0m) (by v0m))
              (v0W (.ax (.mem tZ Z)) (by v0m) (by v0m))) ?_
          refine v0Cut1 ((SigmaB0Form.mem tW W).iff (.mem tW Z))
            (v0W (v0_packBit_left Z W lenTerm tW lastBit idxVar hidx) (by v0m) (by v0m)) ?_
          exact .andR _ _ (v0W (.ax (.lt tW lenTerm)) (by v0m) (by v0m))
            (ldIffMPR _ _ (v0W (.ax ((SigmaB0Form.mem tW W).iff (.mem tW Z))) (by v0m) (by v0m))
              (v0W (.ax (.mem tW Z)) (by v0m) (by v0m)))
        · refine v0Cut1 ((SigmaB0Form.mem tW W).iff (.mem tW Z))
            (v0W (v0_packBit_left Z W lenTerm tW lastBit idxVar hidx) (by v0m) (by v0m)) ?_
          refine v0Cut1 (.mem tW Z)
            (ldIffMP _ _ (v0W (.ax ((SigmaB0Form.mem tW W).iff (.mem tW Z))) (by v0m) (by v0m))
              (v0W (.ax (.mem tW W)) (by v0m) (by v0m))) ?_
          exact v0MemTransfer Z tW tZ
            (v0A1 (.eq tZ tW) (.eq tW tZ) rfl rfl fun _ _ h => h.symm)
            (v0W (.ax (.mem tW Z)) (by v0m) (by v0m))
      · dsimp only [sigmaB0RenameStr, guardStr1]
        simp only [hU, ↓reduceIte, sigmaB0RenameStr]
        change V0ExtProof _ [(SigmaB0Form.mem tZ U).iff (.mem tW U)]
        refine v0Cut1 (.eq tZ tW) (v0W ht_eq (by v0m) (by v0m)) (v0IffR _ _ ?_ ?_)
        · exact v0MemTransfer U tZ tW (v0W (.ax (.eq tZ tW)) (by v0m) (by v0m))
            (v0W (.ax (.mem tZ U)) (by v0m) (by v0m))
        · exact v0MemTransfer U tW tZ
            (v0A1 (.eq tZ tW) (.eq tW tZ) rfl rfl fun _ _ h => h.symm)
            (v0W (.ax (.mem tW U)) (by v0m) (by v0m))
  | _ + 1, .const b, _, _ => by
      dsimp only [sigmaB0RenameStr, guardStr1]
      exact v0IffR (.const b) (.const b)
        (v0W (.ax (.const b)) (by v0m) (by v0m))
        (v0W (.ax (.const b)) (by v0m) (by v0m))
  | n + 1, .neg α, hsz, hbv => by
      dsimp only [sigmaB0Size] at hsz
      let aZ := sigmaB0RenameStr 1 Z α
      let aW := sigmaB0RenameStr 1 W (guardStr1 lenTerm α)
      change V0ExtProof _ [(aZ.neg).iff (aW.neg)]
      exact v0Cut1 (aZ.iff aW)
        (v0_guardStr1_iff Z W lenTerm lastBit idxVar hZ1 hW1 hlen_mv hlen_s1 hidx n α (by omega) hbv)
        (v0W (buildV0ExtTT (v0EnvOf [aZ, aW]) 2 [.iff (.atom 0) (.atom 1)]
          [.iff (.neg (.atom 0)) (.neg (.atom 1))] rfl) (by v0m) (by v0m))
  | n + 1, .and α β, hsz, hbv => by
      dsimp only [sigmaB0Size] at hsz
      let aZ := sigmaB0RenameStr 1 Z α; let aW := sigmaB0RenameStr 1 W (guardStr1 lenTerm α)
      let bZ := sigmaB0RenameStr 1 Z β; let bW := sigmaB0RenameStr 1 W (guardStr1 lenTerm β)
      change V0ExtProof _ [(aZ.and bZ).iff (aW.and bW)]
      refine v0Cut1 (aZ.iff aW)
        (v0_guardStr1_iff Z W lenTerm lastBit idxVar hZ1 hW1 hlen_mv hlen_s1 hidx n α (by omega) hbv.1) ?_
      refine v0Cut1 (bZ.iff bW)
        (v0W (v0_guardStr1_iff Z W lenTerm lastBit idxVar hZ1 hW1 hlen_mv hlen_s1 hidx n β (by omega) hbv.2)
          (by v0m) (by v0m)) ?_
      exact v0W (buildV0ExtTT (v0EnvOf [aZ, aW, bZ, bW]) 4
        [.iff (.atom 0) (.atom 1), .iff (.atom 2) (.atom 3)]
        [.iff (.and (.atom 0) (.atom 2)) (.and (.atom 1) (.atom 3))] rfl) (by v0m) (by v0m)
  | n + 1, .or α β, hsz, hbv => by
      dsimp only [sigmaB0Size] at hsz
      let aZ := sigmaB0RenameStr 1 Z α; let aW := sigmaB0RenameStr 1 W (guardStr1 lenTerm α)
      let bZ := sigmaB0RenameStr 1 Z β; let bW := sigmaB0RenameStr 1 W (guardStr1 lenTerm β)
      change V0ExtProof _ [(aZ.or bZ).iff (aW.or bW)]
      refine v0Cut1 (aZ.iff aW)
        (v0_guardStr1_iff Z W lenTerm lastBit idxVar hZ1 hW1 hlen_mv hlen_s1 hidx n α (by omega) hbv.1) ?_
      refine v0Cut1 (bZ.iff bW)
        (v0W (v0_guardStr1_iff Z W lenTerm lastBit idxVar hZ1 hW1 hlen_mv hlen_s1 hidx n β (by omega) hbv.2)
          (by v0m) (by v0m)) ?_
      exact v0W (buildV0ExtTT (v0EnvOf [aZ, aW, bZ, bW]) 4
        [.iff (.atom 0) (.atom 1), .iff (.atom 2) (.atom 3)]
        [.iff (.or (.atom 0) (.atom 2)) (.or (.atom 1) (.atom 3))] rfl) (by v0m) (by v0m)
  | n + 1, .bAll x b α, hsz, hbv => by
      dsimp only [sigmaB0Size] at hsz
      let bZ := numTermRenameStr 1 Z b
      let bW := numTermRenameStr 1 W (b.substStrLen 1 lenTerm)
      let aZ := sigmaB0RenameStr 1 Z α
      let aW := sigmaB0RenameStr 1 W (guardStr1 lenTerm α)
      let bnd := max aZ.maxVar (max aW.maxVar (max bZ.maxVar bW.maxVar)) + 1
      have hlen_lt_x : lenTerm.maxVar < x := by have := hbv.1; omega
      change V0ExtProof _ [(SigmaB0Form.bAll x bZ aZ).iff (.bAll x bW aW)]
      refine v0Cut1 (.eq bZ bW)
        (v0A1 (.eq (.len Z) lenTerm) (.eq bZ bW) rfl rfl fun ρ L hLZ =>
          evalLen_renameStr_eq_substStrLen Z W lenTerm ρ L hZ1 hlen_s1 hLZ b) ?_
      refine v0IffR _ _ ?_ ?_
      · refine ldBAllIntroBnd x bW aW bnd (fun z => aW.substNumRaw x (.var z))
          (fun z hz => sameShape_to_substNumRaw aW x z (by dsimp only [bnd] at hz; omega))
          fun z hz => ?_
        refine v0Cut1 (.lt (.var z) bZ)
          (v0A2 (.lt (.var z) bW) (.eq bZ bW) (.lt (.var z) bZ) rfl rfl rfl
            fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega) ?_
        refine ldWL (Γ := [.bAll x bZ aZ, .lt (.var z) bZ, .eq (.len Z) lenTerm,
            packBitCompForm Z W lenTerm lastBit idxVar])
          (v0BAllUse x bZ (.var z) aZ (aZ.substNumRaw x (.var z))
            (sameShape_to_substNumRaw aZ x z (by dsimp only [bnd] at hz; omega))
            (v0W (.ax (.lt (.var z) bZ)) (by v0m) (by v0m)) ?_) (by v0m)
        have hsubZ := sigmaB0RenameStr_comm_substNumRaw 1 Z x z α
        have hsubW : aW.substNumRaw x (.var z) =
            sigmaB0RenameStr 1 W (guardStr1 lenTerm (α.substNumRaw x (.var z))) := by
          dsimp only [aW]
          rw [sigmaB0RenameStr_comm_substNumRaw 1 W x z, guardStr1_comm_substNumRaw lenTerm x z hlen_lt_x]
        rw [hsubZ, hsubW]
        exact ldIffMP _ _
          (v0W (v0_guardStr1_iff Z W lenTerm lastBit idxVar hZ1 hW1 hlen_mv hlen_s1 hidx n
            (α.substNumRaw x (.var z)) (by rw [sigmaB0Size_substNumRaw]; omega)
            (boundVarsGe_substNumRaw x 1 (.var z) α hbv.2)) (by v0m) (by v0m))
          (v0W (.ax (sigmaB0RenameStr 1 Z (α.substNumRaw x (.var z)))) (by v0m) (by v0m))
      · refine ldBAllIntroBnd x bZ aZ bnd (fun z => aZ.substNumRaw x (.var z))
          (fun z hz => sameShape_to_substNumRaw aZ x z (by dsimp only [bnd] at hz; omega))
          fun z hz => ?_
        refine v0Cut1 (.lt (.var z) bW)
          (v0A2 (.lt (.var z) bZ) (.eq bZ bW) (.lt (.var z) bW) rfl rfl rfl
            fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega) ?_
        refine ldWL (Γ := [.bAll x bW aW, .lt (.var z) bW, .eq (.len Z) lenTerm,
            packBitCompForm Z W lenTerm lastBit idxVar])
          (v0BAllUse x bW (.var z) aW (aW.substNumRaw x (.var z))
            (sameShape_to_substNumRaw aW x z (by dsimp only [bnd] at hz; omega))
            (v0W (.ax (.lt (.var z) bW)) (by v0m) (by v0m)) ?_) (by v0m)
        have hsubZ := sigmaB0RenameStr_comm_substNumRaw 1 Z x z α
        have hsubW : aW.substNumRaw x (.var z) =
            sigmaB0RenameStr 1 W (guardStr1 lenTerm (α.substNumRaw x (.var z))) := by
          dsimp only [aW]
          rw [sigmaB0RenameStr_comm_substNumRaw 1 W x z, guardStr1_comm_substNumRaw lenTerm x z hlen_lt_x]
        rw [hsubZ, hsubW]
        exact ldIffMPR _ _
          (v0W (v0_guardStr1_iff Z W lenTerm lastBit idxVar hZ1 hW1 hlen_mv hlen_s1 hidx n
            (α.substNumRaw x (.var z)) (by rw [sigmaB0Size_substNumRaw]; omega)
            (boundVarsGe_substNumRaw x 1 (.var z) α hbv.2)) (by v0m) (by v0m))
          (v0W (.ax (sigmaB0RenameStr 1 W (guardStr1 lenTerm (α.substNumRaw x (.var z))))) (by v0m) (by v0m))
  | n + 1, .bEx x b α, hsz, hbv => by
      dsimp only [sigmaB0Size] at hsz
      let bZ := numTermRenameStr 1 Z b
      let bW := numTermRenameStr 1 W (b.substStrLen 1 lenTerm)
      let aZ := sigmaB0RenameStr 1 Z α
      let aW := sigmaB0RenameStr 1 W (guardStr1 lenTerm α)
      let bnd := max aZ.maxVar (max aW.maxVar (max bZ.maxVar bW.maxVar)) + 1
      have hlen_lt_x : lenTerm.maxVar < x := by have := hbv.1; omega
      change V0ExtProof _ [(SigmaB0Form.bEx x bZ aZ).iff (.bEx x bW aW)]
      refine v0Cut1 (.eq bZ bW)
        (v0A1 (.eq (.len Z) lenTerm) (.eq bZ bW) rfl rfl fun ρ L hLZ =>
          evalLen_renameStr_eq_substStrLen Z W lenTerm ρ L hZ1 hlen_s1 hLZ b) ?_
      refine v0IffR _ _ ?_ ?_
      · refine ldBExElimBnd x bZ aZ bnd (fun z => aZ.substNumRaw x (.var z))
          (fun z hz => sameShape_to_substNumRaw aZ x z (by dsimp only [bnd] at hz; omega))
          fun z hz => v0SwapL _ _ ?_
        refine v0Cut1 (.lt (.var z) bW)
          (v0A2 (.lt (.var z) bZ) (.eq bZ bW) (.lt (.var z) bW) rfl rfl rfl
            fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega) ?_
        refine v0BExWit x bW (.var z) aW (aW.substNumRaw x (.var z))
          (sameShape_to_substNumRaw aW x z (by dsimp only [bnd] at hz; omega))
          (v0W (.ax (.lt (.var z) bW)) (by v0m) (by v0m)) ?_
        have hsubZ := sigmaB0RenameStr_comm_substNumRaw 1 Z x z α
        have hsubW : aW.substNumRaw x (.var z) =
            sigmaB0RenameStr 1 W (guardStr1 lenTerm (α.substNumRaw x (.var z))) := by
          dsimp only [aW]
          rw [sigmaB0RenameStr_comm_substNumRaw 1 W x z, guardStr1_comm_substNumRaw lenTerm x z hlen_lt_x]
        rw [hsubW]
        exact ldIffMP _ _
          (v0W (v0_guardStr1_iff Z W lenTerm lastBit idxVar hZ1 hW1 hlen_mv hlen_s1 hidx n
            (α.substNumRaw x (.var z)) (by rw [sigmaB0Size_substNumRaw]; omega)
            (boundVarsGe_substNumRaw x 1 (.var z) α hbv.2)) (by v0m) (by v0m))
          (v0W (.ax (aZ.substNumRaw x (.var z))) (by v0m) (by rw [hsubZ]; v0m))
      · refine ldBExElimBnd x bW aW bnd (fun z => aW.substNumRaw x (.var z))
          (fun z hz => sameShape_to_substNumRaw aW x z (by dsimp only [bnd] at hz; omega))
          fun z hz => v0SwapL _ _ ?_
        refine v0Cut1 (.lt (.var z) bZ)
          (v0A2 (.lt (.var z) bW) (.eq bZ bW) (.lt (.var z) bZ) rfl rfl rfl
            fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega) ?_
        refine v0BExWit x bZ (.var z) aZ (aZ.substNumRaw x (.var z))
          (sameShape_to_substNumRaw aZ x z (by dsimp only [bnd] at hz; omega))
          (v0W (.ax (.lt (.var z) bZ)) (by v0m) (by v0m)) ?_
        have hsubZ := sigmaB0RenameStr_comm_substNumRaw 1 Z x z α
        have hsubW : aW.substNumRaw x (.var z) =
            sigmaB0RenameStr 1 W (guardStr1 lenTerm (α.substNumRaw x (.var z))) := by
          dsimp only [aW]
          rw [sigmaB0RenameStr_comm_substNumRaw 1 W x z, guardStr1_comm_substNumRaw lenTerm x z hlen_lt_x]
        rw [hsubZ]
        exact ldIffMPR _ _
          (v0W (v0_guardStr1_iff Z W lenTerm lastBit idxVar hZ1 hW1 hlen_mv hlen_s1 hidx n
            (α.substNumRaw x (.var z)) (by rw [sigmaB0Size_substNumRaw]; omega)
            (boundVarsGe_substNumRaw x 1 (.var z) α hbv.2)) (by v0m) (by v0m))
          (v0W (.ax (aW.substNumRaw x (.var z))) (by v0m) (by rw [hsubW]; v0m))

private theorem substStrLen_hasStrVar_false (Y Z : Nat) (lenTerm : NumTerm)
    (hZ : lenTerm.hasStrVar Z = false) :
    ∀ t : NumTerm, t.hasStrVar Z = false → (t.substStrLen Y lenTerm).hasStrVar Z = false
  | .var _, _ | .zero, _ | .one, _ => rfl
  | .len U, h => by
      dsimp only [NumTerm.substStrLen]
      split_ifs
      · exact hZ
      · exact h
  | .add t₁ t₂, h | .mul t₁ t₂, h => by
      obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h
      exact Bool.or_eq_false_iff.mpr
        ⟨substStrLen_hasStrVar_false Y Z lenTerm hZ t₁ h1,
         substStrLen_hasStrVar_false Y Z lenTerm hZ t₂ h2⟩

private theorem guardStr1_hasStrVar_false (Z : Nat) (lenTerm : NumTerm)
    (hZ1 : Z ≠ 1) (hZlen : lenTerm.hasStrVar Z = false) :
    ∀ φ : SigmaB0Form, φ.hasStrVar Z = false → (guardStr1 lenTerm φ).hasStrVar Z = false
  | .eq a b, h | .le a b, h | .lt a b, h => by
      obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h
      exact Bool.or_eq_false_iff.mpr
        ⟨substStrLen_hasStrVar_false 1 Z lenTerm hZlen a h1,
         substStrLen_hasStrVar_false 1 Z lenTerm hZlen b h2⟩
  | .mem t U, h => by
      obtain ⟨ht, hU⟩ := Bool.or_eq_false_iff.mp h
      have ht' := substStrLen_hasStrVar_false 1 Z lenTerm hZlen t ht
      dsimp only [guardStr1]
      split_ifs
      · dsimp only [SigmaB0Form.hasStrVar]; simp [ht', hZlen, Ne.symm hZ1]
      · exact Bool.or_eq_false_iff.mpr ⟨ht', hU⟩
  | .const _, _ => rfl
  | .neg φ, h => guardStr1_hasStrVar_false Z lenTerm hZ1 hZlen φ h
  | .and φ ψ, h | .or φ ψ, h => by
      obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h
      exact Bool.or_eq_false_iff.mpr
        ⟨guardStr1_hasStrVar_false Z lenTerm hZ1 hZlen φ h1,
         guardStr1_hasStrVar_false Z lenTerm hZ1 hZlen ψ h2⟩
  | .bAll _ b φ, h | .bEx _ b φ, h => by
      obtain ⟨hb, hφ⟩ := Bool.or_eq_false_iff.mp h
      exact Bool.or_eq_false_iff.mpr
        ⟨substStrLen_hasStrVar_false 1 Z lenTerm hZlen b hb,
         guardStr1_hasStrVar_false Z lenTerm hZ1 hZlen φ hφ⟩

private theorem mapVar_hasStrVar_false (Z : Nat) (ren : Nat → Nat) :
    ∀ t : NumTerm, t.hasStrVar Z = false → (t.mapVar ren).hasStrVar Z = false
  | .var _, _ | .zero, _ | .one, _ => rfl
  | .len _, h => h
  | .add t₁ t₂, h | .mul t₁ t₂, h => by
      obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h
      exact Bool.or_eq_false_iff.mpr
        ⟨mapVar_hasStrVar_false Z ren t₁ h1, mapVar_hasStrVar_false Z ren t₂ h2⟩

private theorem freshen_hasStrVar_false (Z : Nat) :
    ∀ (φ : SigmaB0Form) (ren : Nat → Nat) (next : Nat),
      φ.hasStrVar Z = false → (φ.freshen ren next).1.hasStrVar Z = false
  | .eq a b, ren, _, h | .le a b, ren, _, h | .lt a b, ren, _, h => by
      obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h
      exact Bool.or_eq_false_iff.mpr
        ⟨mapVar_hasStrVar_false Z ren a h1, mapVar_hasStrVar_false Z ren b h2⟩
  | .mem t _, ren, _, h => by
      obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h
      exact Bool.or_eq_false_iff.mpr ⟨mapVar_hasStrVar_false Z ren t h1, h2⟩
  | .const _, _, _, _ => rfl
  | .neg φ, ren, next, h => freshen_hasStrVar_false Z φ ren next h
  | .and φ ψ, ren, next, h | .or φ ψ, ren, next, h => by
      obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h
      exact Bool.or_eq_false_iff.mpr
        ⟨freshen_hasStrVar_false Z φ ren next h1, freshen_hasStrVar_false Z ψ ren _ h2⟩
  | .bAll x b φ, ren, next, h | .bEx x b φ, ren, next, h => by
      obtain ⟨hb, hφ⟩ := Bool.or_eq_false_iff.mp h
      exact Bool.or_eq_false_iff.mpr
        ⟨mapVar_hasStrVar_false Z ren b hb,
         freshen_hasStrVar_false Z φ (updateEnv ren x next) (next + 1) hφ⟩

private theorem numTermRenameStr_hasStrVar_false (Y Z W : Nat) (hZW : Z ≠ W) :
    ∀ t : NumTerm, t.hasStrVar W = false → (numTermRenameStr Y Z t).hasStrVar W = false
  | .var _, _ | .zero, _ | .one, _ => rfl
  | .len U, h => by
      dsimp only [numTermRenameStr]
      split_ifs
      · dsimp only [NumTerm.hasStrVar]; simp [hZW]
      · exact h
  | .add t₁ t₂, h | .mul t₁ t₂, h => by
      obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h
      exact Bool.or_eq_false_iff.mpr
        ⟨numTermRenameStr_hasStrVar_false Y Z W hZW t₁ h1,
         numTermRenameStr_hasStrVar_false Y Z W hZW t₂ h2⟩

private theorem sigmaB0RenameStr_hasStrVar_false (Y Z W : Nat) (hZW : Z ≠ W) :
    ∀ φ : SigmaB0Form, φ.hasStrVar W = false → (sigmaB0RenameStr Y Z φ).hasStrVar W = false
  | .eq a b, h | .le a b, h | .lt a b, h => by
      obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h
      exact Bool.or_eq_false_iff.mpr
        ⟨numTermRenameStr_hasStrVar_false Y Z W hZW a h1,
         numTermRenameStr_hasStrVar_false Y Z W hZW b h2⟩
  | .mem t U, h => by
      obtain ⟨ht, hU⟩ := Bool.or_eq_false_iff.mp h
      have ht' := numTermRenameStr_hasStrVar_false Y Z W hZW t ht
      dsimp only [sigmaB0RenameStr]
      split_ifs
      · dsimp only [SigmaB0Form.hasStrVar]; simp [ht', hZW]
      · exact Bool.or_eq_false_iff.mpr ⟨ht', hU⟩
  | .const _, _ => rfl
  | .neg φ, h => sigmaB0RenameStr_hasStrVar_false Y Z W hZW φ h
  | .and φ ψ, h | .or φ ψ, h => by
      obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h
      exact Bool.or_eq_false_iff.mpr
        ⟨sigmaB0RenameStr_hasStrVar_false Y Z W hZW φ h1,
         sigmaB0RenameStr_hasStrVar_false Y Z W hZW ψ h2⟩
  | .bAll _ b φ, h | .bEx _ b φ, h => by
      obtain ⟨hb, hφ⟩ := Bool.or_eq_false_iff.mp h
      exact Bool.or_eq_false_iff.mpr
        ⟨numTermRenameStr_hasStrVar_false Y Z W hZW b hb,
         sigmaB0RenameStr_hasStrVar_false Y Z W hZW φ hφ⟩

/-- **Negation Closure of `ProvablyDefinesLangCN T`:**
Every language `L` provably defined in any Cook–Nguyen theory `T` (`ProvablyDefinesLangCN T L`)
has its Boolean complement `fun x => !L x` provably defined in `T`. -/
theorem cnProvablyDefinesLang_closed_under_negation (T : CookNguyenTheory) {L : Word → Bool}
    (h : ProvablyDefinesLangCN T L) : ProvablyDefinesLangCN T (fun x => !L x) := by
  obtain ⟨lenTerm, outTerm, φ, hlen_mv, hlen_str, hout_mv, hout_str, ⟨π⟩, hc⟩ := h
  let lenTerm' := NumTerm.add lenTerm .one
  let next := max φ.maxVar (takePrefixDef lenTerm).maxVar + 1
  let ψ := (φ.freshen id next).1
  let φ' := SigmaB0Form.and (guardStr1 lenTerm ψ)
    ((SigmaB0Form.mem lenTerm 1).iff (.neg (.and (.lt outTerm lenTerm) (.mem outTerm 1))))
  have hlen1 : lenTerm.hasStrVar 1 = false := hlen_str 1 (by decide)
  have hout1 : outTerm.hasStrVar 1 = false := hout_str 1 (by decide)
  refine ⟨lenTerm', lenTerm, φ',
    by dsimp only [lenTerm', NumTerm.maxVar]; omega,
    fun U hU => by dsimp only [lenTerm', NumTerm.hasStrVar]; simp [hlen_str U hU],
    hlen_mv, hlen_str, ⟨?_⟩, ?_⟩
  · let Z := max 1 (sigmaB0MaxStrVar φ) + 1
    let W := Z + 1
    let lastBit := SigmaB0Form.neg (.mem outTerm Z)
    let idxVar := max lenTerm.maxVar lastBit.maxVar + 1
    have hZ0 : Z ≠ 0 := by omega
    have hZ1 : Z ≠ 1 := by omega
    have hW0 : W ≠ 0 := by omega
    have hW1 : W ≠ 1 := by omega
    have hZlen : lenTerm.hasStrVar Z = false := hlen_str Z hZ0
    have hZout : outTerm.hasStrVar Z = false := hout_str Z hZ0
    have hWlen : lenTerm.hasStrVar W = false := hlen_str W hW0
    have hWout : outTerm.hasStrVar W = false := hout_str W hW0
    have hZlen' : lenTerm'.hasStrVar Z = false := by
      dsimp only [lenTerm', NumTerm.hasStrVar]; simp [hZlen]
    have hWlen' : lenTerm'.hasStrVar W = false := by
      dsimp only [lenTerm', NumTerm.hasStrVar]; simp [hWlen]
    have hZφ : φ.hasStrVar Z = false := sigmaB0_hasStrVar_of_gt φ (by omega)
    have hWφ : φ.hasStrVar W = false := sigmaB0_hasStrVar_of_gt φ (by omega)
    have hZφ' : φ'.hasStrVar Z = false := by
      have hg := guardStr1_hasStrVar_false Z lenTerm hZ1 hZlen ψ
        (freshen_hasStrVar_false Z φ id next hZφ)
      dsimp only [φ', SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.hasStrVar]
      simp [hg, hZlen, hZout, Ne.symm hZ1]
    have hWφ' : φ'.hasStrVar W = false := by
      have hg := guardStr1_hasStrVar_false W lenTerm hW1 hWlen ψ
        (freshen_hasStrVar_false W φ id next hWφ)
      dsimp only [φ', SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.hasStrVar]
      simp [hg, hWlen, hWout, Ne.symm hW1]
    refine .cutSigmaB1 1 Z lenTerm φ
      (fun _ h => (List.not_mem_nil h).elim) hZlen
      (fun _ h => (List.not_mem_nil h).elim)
      (fun δ hδ => by
        rcases List.mem_singleton.mp hδ with rfl
        exact Bool.or_eq_false_iff.mpr
          ⟨Bool.or_eq_false_iff.mpr ⟨decide_eq_false (Ne.symm hZ1), hZlen'⟩, hZφ'⟩)
      (Or.inr hZφ)
      (cnLiftSingleton _ _ _ π) ?_
    refine .cutSigmaB0 (.eq (.len Z) lenTerm)
      (.lenAx Z lenTerm List.mem_cons_self) ?_
    refine cnCompCut W lenTerm' (packBitPsi Z lenTerm lastBit idxVar) idxVar
      (by dsimp only [lenTerm', idxVar, NumTerm.maxVar]; omega)
      hWlen'
      (by
        dsimp only [packBitPsi, lastBit, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
        simp [hWlen, hWout, show Z ≠ W by omega])
      (fun p hp => by rcases List.mem_singleton.mp hp with rfl; exact ⟨by omega, hWlen⟩)
      (fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h1
        · dsimp only [SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
          simp [hWlen, show Z ≠ W by omega]
        · rcases List.mem_singleton.mp h1 with rfl
          exact sigmaB0RenameStr_hasStrVar_false 1 Z W (by omega) φ hWφ)
      (fun δ hδ => by
        rcases List.mem_singleton.mp hδ with rfl
        exact Bool.or_eq_false_iff.mpr
          ⟨Bool.or_eq_false_iff.mpr ⟨decide_eq_false (Ne.symm hW1), hWlen'⟩, hWφ'⟩) ?_
    refine .exStrRename 1 W lenTerm' φ' List.mem_cons_self ?_
    have hrenφ' : sigmaB0RenameStr 1 W φ' =
        .and (sigmaB0RenameStr 1 W (guardStr1 lenTerm ψ))
          ((SigmaB0Form.mem lenTerm W).iff (.neg (.and (.lt outTerm lenTerm) (.mem outTerm W)))) := by
      dsimp only [φ', SigmaB0Form.iff, SigmaB0Form.imp, sigmaB0RenameStr]
      simp [numTermRenameStr_unused 1 W lenTerm hlen1, numTermRenameStr_unused 1 W outTerm hout1]
    rw [hrenφ']
    refine cnV0ExtSingle ?_
    have hfresh_imp : V0ExtProof [sigmaB0RenameStr 1 Z φ] [sigmaB0RenameStr 1 Z ψ] :=
      (v0ShapeEq _ _ (sameShape_renameStr_freshen Z φ id next NumTerm.var NumTerm.var
        (fun x hx => by dsimp only [id, next]; omega) (fun _ _ _ _ => rfl))).1
    have hbv : ψ.boundVarsGe 1 :=
      boundVarsGe_mono (by dsimp only [next]; omega) _ (φ.freshen_boundVarsGe id next)
    refine .andR _ _ ?_ ?_
    · refine v0Cut1 (sigmaB0RenameStr 1 Z ψ) (v0W hfresh_imp (by v0m) (by v0m)) ?_
      exact ldIffMP _ _
        (v0W (v0_guardStr1_iff Z W lenTerm lastBit idxVar hZ1 hW1 hlen_mv hlen1
          (by dsimp only [idxVar]; omega) (sigmaB0Size ψ) ψ (Nat.le_refl _) hbv)
          (by dsimp only [packBitCompForm, lenTerm']; v0m) (by v0m))
        (v0W (.ax (sigmaB0RenameStr 1 Z ψ)) (by v0m) (by v0m))
    · refine v0Cut1 ((SigmaB0Form.mem lenTerm W).iff lastBit)
        (v0W (v0_packBit_last Z W lenTerm lastBit idxVar (by dsimp only [idxVar]; omega))
          (by dsimp only [packBitCompForm, lenTerm']; v0m) (by v0m)) ?_
      refine v0Cut1 ((SigmaB0Form.mem outTerm Z).iff (.and (.lt outTerm lenTerm) (.mem outTerm W)))
        (v0IffR _ _
          (v0Cut1 (.lt outTerm (.len Z))
            (v0W (V0ExtProof.basicMemLtLen outTerm Z) (by v0m) (by v0m))
            (v0Cut1 (.lt outTerm lenTerm)
              (v0A2 (.lt outTerm (.len Z)) (.eq (.len Z) lenTerm) (.lt outTerm lenTerm)
                rfl rfl rfl fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega)
              (v0Cut1 ((SigmaB0Form.mem outTerm W).iff (.mem outTerm Z))
                (v0W (v0_packBit_left Z W lenTerm outTerm lastBit idxVar (by dsimp only [idxVar]; omega))
                  (by dsimp only [packBitCompForm, lenTerm']; v0m) (by v0m))
                (.andR _ _ (v0W (.ax (.lt outTerm lenTerm)) (by v0m) (by v0m))
                  (ldIffMPR _ _ (v0W (.ax ((SigmaB0Form.mem outTerm W).iff (.mem outTerm Z))) (by v0m) (by v0m))
                    (v0W (.ax (.mem outTerm Z)) (by v0m) (by v0m)))))))
          (v0AndL _ _
            (v0Cut1 ((SigmaB0Form.mem outTerm W).iff (.mem outTerm Z))
              (v0W (v0_packBit_left Z W lenTerm outTerm lastBit idxVar (by dsimp only [idxVar]; omega))
                (by dsimp only [packBitCompForm, lenTerm']; v0m) (by v0m))
              (ldIffMP _ _ (v0W (.ax ((SigmaB0Form.mem outTerm W).iff (.mem outTerm Z))) (by v0m) (by v0m))
                (v0W (.ax (.mem outTerm W)) (by v0m) (by v0m)))))) ?_
      exact v0W (buildV0ExtTT
        (v0EnvOf [.mem lenTerm W, .mem outTerm Z, .and (.lt outTerm lenTerm) (.mem outTerm W)]) 3
        [.iff (.atom 0) (.neg (.atom 1)), .iff (.atom 1) (.atom 2)]
        [.iff (.atom 0) (.neg (.atom 2))] rfl)
        (by dsimp only [lastBit]; v0m) (by v0m)
  · intro x y' hy'len hsat
    let ρ₀ : Nat → Nat := fun _ => 0
    let σ₀ := singleStr x
    let nVal := lenTerm.eval ρ₀ σ₀
    let oVal := outTerm.eval ρ₀ σ₀
    have hy'len_eq : y'.length = nVal + 1 := hy'len
    dsimp only [φ', satSigmaB0] at hsat
    rw [Bool.and_eq_true] at hsat
    obtain ⟨hsat1, hsat2⟩ := hsat
    have hsubst_eq : guardStr1 lenTerm ψ = φ.substStr 1 (takePrefixDef lenTerm) :=
      guardStr1_eq_substStrRaw lenTerm ψ
    have hupd : updateEnv (updateEnv σ₀ 1 y') 1 (y'.take nVal) = updateEnv σ₀ 1 (y'.take nVal) := by
      funext U; by_cases hU : U = 1 <;> simp [updateEnv, hU]
    rw [hsubst_eq, satSigmaB0_substStr,
      takePrefixDef_eval_take lenTerm ρ₀ σ₀ y' hlen1 (by omega)] at hsat1
    change satSigmaB0 ρ₀ (updateEnv (updateEnv σ₀ 1 y') 1 (y'.take nVal)) φ = true at hsat1
    rw [hupd] at hsat1
    have hy_take_len : (y'.take nVal).length = nVal := by
      rw [List.length_take, Nat.min_eq_left (by omega)]
    have hL_eq : OracleCircuit.lookup (y'.take nVal) oVal = L x := hc x (y'.take nVal) hy_take_len hsat1
    rw [lookup_take_eq] at hL_eq
    rw [satSigmaB0_iff] at hsat2
    dsimp only [satSigmaB0] at hsat2
    rw [numTerm_eval_updateStr_unused' 1 y' ρ₀ σ₀ lenTerm hlen1,
        numTerm_eval_updateStr_unused' 1 y' ρ₀ σ₀ outTerm hout1,
        updateEnv_same] at hsat2
    have hsat2_eq : OracleCircuit.lookup y' nVal =
        !(decide (oVal < nVal) && OracleCircuit.lookup y' oVal) := beq_iff_eq.mp hsat2
    change OracleCircuit.lookup y' nVal = !L x
    rw [hsat2_eq, hL_eq]

/-- **Complement Closure of `VNL`-Definable Languages (`VNL` Negation Closure):**
Every language `L` provably defined in `VNL` (`ProvablyDefinesLangCN .vnl L`) has its Boolean
complement `fun x => !L x` provably defined in `VNL`. -/
theorem vnl_provablyDefinesLang_closed_under_negation {L : Word → Bool}
    (h : ProvablyDefinesLangCN .vnl L) : ProvablyDefinesLangCN .vnl (fun x => !L x) :=
  cnProvablyDefinesLang_closed_under_negation .vnl h

/-- Computable depth-`d` BFS reachability row from source `s` in directed graph `e` on `[0, a)`. -/
def evalBfsReachRow (e : Word) (a s : Nat) : Nat → Word
  | 0 => (List.range a).map fun v => decide (v = s)
  | d + 1 =>
      let prev := evalBfsReachRow e a s d
      (List.range a).map fun v =>
        OracleCircuit.lookup prev v ||
          (List.range a).any fun u =>
            OracleCircuit.lookup prev u && OracleCircuit.lookup e (u * a + v)

/-- Parametric `STCONN` Boolean language over input word `x`: tests whether `sTerm < aTerm`,
`tTerm < aTerm`, and `tTerm` is reachable from `sTerm` in `x` on `[0, aTerm)`. -/
def stconnQueryLang (aTerm sTerm tTerm : NumTerm) (x : Word) : Bool :=
  let ρ₀ : Nat → Nat := fun _ => 0
  let σ₀ := singleStr x
  let a := aTerm.eval ρ₀ σ₀
  let s := sTerm.eval ρ₀ σ₀
  let t := tTerm.eval ρ₀ σ₀
  decide (s < a) && decide (t < a) && OracleCircuit.lookup (evalBfsReachRow x a s a) t

/-- Parametric `coSTCONN` Boolean language over input word `x`. -/
def coStconnQueryLang (aTerm sTerm tTerm : NumTerm) (x : Word) : Bool :=
  !stconnQueryLang aTerm sTerm tTerm x

private theorem lookup_evalBfsReachRow_zero (e : Word) (a s v : Nat) (hv : v < a) :
    OracleCircuit.lookup (evalBfsReachRow e a s 0) v = decide (v = s) := by
  let row := (List.range a).map fun u => decide (u = s)
  change row[v]?.getD false = decide (v = s)
  rw [List.getElem?_eq_getElem (by dsimp only [row]; rw [List.length_map, List.length_range]; exact hv),
    Option.getD_some]
  dsimp only [row]
  rw [List.getElem_map, List.getElem_range]

private theorem lookup_evalBfsReachRow_succ (e : Word) (a s d v : Nat) (hv : v < a) :
    OracleCircuit.lookup (evalBfsReachRow e a s (d + 1)) v =
      (OracleCircuit.lookup (evalBfsReachRow e a s d) v ||
        (List.range a).any fun u =>
          OracleCircuit.lookup (evalBfsReachRow e a s d) u &&
            OracleCircuit.lookup e (u * a + v)) := by
  let row := (List.range a).map fun w =>
    OracleCircuit.lookup (evalBfsReachRow e a s d) w ||
      (List.range a).any fun u =>
        OracleCircuit.lookup (evalBfsReachRow e a s d) u &&
          OracleCircuit.lookup e (u * a + w)
  change row[v]?.getD false = _
  rw [List.getElem?_eq_getElem (by dsimp only [row]; rw [List.length_map, List.length_range]; exact hv),
    Option.getD_some]
  dsimp only [row]
  rw [List.getElem_map, List.getElem_range]

private theorem sat_bfsReachForm_lookup (e w : Word) (aTerm sTerm : NumTerm)
    (ρ : Nat → Nat) (σ : Nat → Word)
    (h0 : σ 0 = e) (h1 : σ 1 = w)
    (hsat : satSigmaB0 ρ σ (bfsReachForm 0 1 aTerm sTerm) = true) :
    ∀ d ≤ aTerm.eval ρ σ, ∀ v < aTerm.eval ρ σ,
      OracleCircuit.lookup w (d * aTerm.eval ρ σ + v) =
        OracleCircuit.lookup (evalBfsReachRow e (aTerm.eval ρ σ) (sTerm.eval ρ σ) d) v := by
  let a := aTerm.eval ρ σ; let s := sTerm.eval ρ σ
  let dv := max aTerm.maxVar sTerm.maxVar + 1
  let vv := dv + 1; let uv := vv + 1
  dsimp only [bfsReachForm, satSigmaB0] at hsat
  rw [Bool.and_eq_true] at hsat
  obtain ⟨hbase, hstep⟩ := hsat
  intro d hd
  induction d with
  | zero =>
      intro v hv
      simp only [List.all_eq_true, List.mem_range] at hbase
      have hv0 := beq_iff_eq.mp ((satSigmaB0_iff _ _ _ _).symm.trans (hbase v hv))
      have hvv_ev : (NumTerm.var vv).eval (updateEnv ρ vv v) σ = v := updateEnv_same ρ vv v
      have hs_ev : sTerm.eval (updateEnv ρ vv v) σ = s :=
        numTerm_eval_update_gt vv v ρ σ sTerm (by dsimp only [vv, dv]; omega)
      dsimp only [satSigmaB0] at hv0
      rw [hvv_ev, hs_ev, h1] at hv0
      simp only [Nat.zero_mul, Nat.zero_add]
      rw [hv0, lookup_evalBfsReachRow_zero e a s v hv]
  | succ d ih =>
      intro v hv
      have hda : d < a := by omega
      simp only [List.all_eq_true, List.mem_range] at hstep
      have hd0 := hstep d hda
      rw [numTerm_eval_update_gt dv d ρ σ aTerm (by dsimp only [dv]; omega)] at hd0
      have hv0 := beq_iff_eq.mp ((satSigmaB0_iff _ _ _ _).symm.trans (hd0 v hv))
      set ρ₁ := updateEnv (updateEnv ρ dv d) vv v
      have ha₁ : aTerm.eval ρ₁ σ = a := by
        rw [numTerm_eval_update_gt vv v _ σ aTerm (by dsimp only [vv, dv]; omega),
            numTerm_eval_update_gt dv d ρ σ aTerm (by dsimp only [dv]; omega)]
      have hd₁ : ρ₁ dv = d := by
        dsimp only [ρ₁]; rw [updateEnv_ne _ _ (show dv ≠ vv by dsimp only [vv]; omega), updateEnv_same]
      have hv₁ : ρ₁ vv = v := updateEnv_same _ _ _
      have hlhs : satSigmaB0 ρ₁ σ (.mem (bfsReachIdx aTerm (.add (.var dv) .one) (.var vv)) 1) =
          OracleCircuit.lookup w ((d + 1) * a + v) := by
        dsimp only [satSigmaB0, bfsReachIdx]
        have hidx : (NumTerm.add (.mul (.add (.var dv) .one) aTerm) (.var vv)).eval ρ₁ σ =
            (d + 1) * a + v := by
          show (ρ₁ dv + 1) * aTerm.eval ρ₁ σ + ρ₁ vv = _; rw [hd₁, ha₁, hv₁]
        rw [hidx, h1]
      have hrhs : satSigmaB0 ρ₁ σ
          (.or (.mem (bfsReachIdx aTerm (.var dv) (.var vv)) 1)
            (.bEx uv aTerm (.and (.mem (bfsReachIdx aTerm (.var dv) (.var uv)) 1)
              (.mem (bfsReachIdx aTerm (.var uv) (.var vv)) 0)))) =
          OracleCircuit.lookup (evalBfsReachRow e a s (d + 1)) v := by
        rw [lookup_evalBfsReachRow_succ e a s d v hv]
        dsimp only [satSigmaB0, bfsReachIdx]
        have h1idx : (NumTerm.add (.mul (.var dv) aTerm) (.var vv)).eval ρ₁ σ = d * a + v := by
          show ρ₁ dv * aTerm.eval ρ₁ σ + ρ₁ vv = _; rw [hd₁, ha₁, hv₁]
        rw [h1idx, h1, ih (Nat.le_of_lt hda) v hv, ha₁]
        have hbody : ∀ u < a,
            (OracleCircuit.lookup w
                (NumTerm.eval (updateEnv ρ₁ uv u) σ
                  (NumTerm.add (.mul (.var dv) aTerm) (.var uv))) &&
              OracleCircuit.lookup (σ 0)
                (NumTerm.eval (updateEnv ρ₁ uv u) σ
                  (NumTerm.add (.mul (.var uv) aTerm) (.var vv)))) =
              (OracleCircuit.lookup (evalBfsReachRow e a s d) u &&
                OracleCircuit.lookup e (u * a + v)) := by
          intro u hu_lt
          set ρ₂ := updateEnv ρ₁ uv u
          have ha₂ : aTerm.eval ρ₂ σ = a := by
            rw [numTerm_eval_update_gt uv u ρ₁ σ aTerm (by dsimp only [uv, vv, dv]; omega), ha₁]
          have hd₂ : ρ₂ dv = d := by
            dsimp only [ρ₂]; rw [updateEnv_ne _ _ (show dv ≠ uv by dsimp only [uv, vv]; omega), hd₁]
          have hv₂ : ρ₂ vv = v := by
            dsimp only [ρ₂]; rw [updateEnv_ne _ _ (show vv ≠ uv by dsimp only [uv]; omega), hv₁]
          have hu₂ : ρ₂ uv = u := updateEnv_same _ _ _
          have hi1 : (NumTerm.add (.mul (.var dv) aTerm) (.var uv)).eval ρ₂ σ = d * a + u := by
            show ρ₂ dv * aTerm.eval ρ₂ σ + ρ₂ uv = _; rw [hd₂, ha₂, hu₂]
          have hi2 : (NumTerm.add (.mul (.var uv) aTerm) (.var vv)).eval ρ₂ σ = u * a + v := by
            show ρ₂ uv * aTerm.eval ρ₂ σ + ρ₂ vv = _; rw [hu₂, ha₂, hv₂]
          rw [hi1, hi2, h0, ih (Nat.le_of_lt hda) u hu_lt]
        congr 1
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, List.mem_range]
        exact ⟨fun ⟨u, hu, h⟩ => ⟨u, hu, hbody u hu ▸ h⟩,
          fun ⟨u, hu, h⟩ => ⟨u, hu, (hbody u hu).symm ▸ h⟩⟩
      rw [hlhs, hrhs] at hv0; exact hv0

private theorem sat_isPathForm_imp_bfsReach (e p : Word) (aTerm sTerm tTerm : NumTerm)
    (ρ : Nat → Nat) (σ : Nat → Word)
    (h0 : σ 0 = e) (h1 : σ 1 = p)
    (_hs : sTerm.eval ρ σ < aTerm.eval ρ σ) (ht : tTerm.eval ρ σ < aTerm.eval ρ σ)
    (hp : satSigmaB0 ρ σ (reachCertForm 0 1 aTerm sTerm tTerm) = true) :
    OracleCircuit.lookup (evalBfsReachRow e (aTerm.eval ρ σ) (sTerm.eval ρ σ) (aTerm.eval ρ σ))
      (tTerm.eval ρ σ) = true := by
  let a := aTerm.eval ρ σ; let s := sTerm.eval ρ σ; let t := tTerm.eval ρ σ
  let iv := max aTerm.maxVar (max aTerm.maxVar (max sTerm.maxVar tTerm.maxVar)) + 1
  let vv := iv + 1; let uv := vv + 1
  dsimp only [reachCertForm, isShortPathForm, isPathForm, satSigmaB0] at hp
  rw [Bool.and_eq_true, Bool.and_eq_true] at hp
  obtain ⟨hbase, hstep, ht_mem⟩ := hp
  have hinv : ∀ d ≤ a, ∀ v < a,
      OracleCircuit.lookup p (d * a + v) = true →
        OracleCircuit.lookup (evalBfsReachRow e a s d) v = true := by
    intro d hd
    induction d with
    | zero =>
        intro v hv hpv
        simp only [List.all_eq_true, List.mem_range] at hbase
        have hv0 := beq_iff_eq.mp ((satSigmaB0_iff _ _ _ _).symm.trans (hbase v hv))
        have hvv_ev : (NumTerm.var vv).eval (updateEnv ρ vv v) σ = v := updateEnv_same ρ vv v
        have hs_ev : sTerm.eval (updateEnv ρ vv v) σ = s :=
          numTerm_eval_update_gt vv v ρ σ sTerm (by dsimp only [vv, iv]; omega)
        dsimp only [satSigmaB0] at hv0
        rw [hvv_ev, hs_ev, h1] at hv0
        simp only [Nat.zero_mul, Nat.zero_add] at hpv
        rw [lookup_evalBfsReachRow_zero e a s v hv, ← hv0, hpv]
    | succ d ih =>
        intro v hv hpv
        have hda : d < a := by omega
        simp only [List.all_eq_true, List.mem_range] at hstep
        have hd0 := hstep d hda
        rw [numTerm_eval_update_gt iv d ρ σ aTerm (by dsimp only [iv]; omega)] at hd0
        have hv0 := hd0 v hv
        rw [satSigmaB0_imp] at hv0
        set ρ₁ := updateEnv (updateEnv ρ iv d) vv v
        have ha₁ : aTerm.eval ρ₁ σ = a := by
          rw [numTerm_eval_update_gt vv v _ σ aTerm (by dsimp only [vv, iv]; omega),
              numTerm_eval_update_gt iv d ρ σ aTerm (by dsimp only [iv]; omega)]
        have hd₁ : ρ₁ iv = d := by
          dsimp only [ρ₁]; rw [updateEnv_ne _ _ (show iv ≠ vv by dsimp only [vv]; omega), updateEnv_same]
        have hv₁ : ρ₁ vv = v := updateEnv_same _ _ _
        have hlhs : satSigmaB0 ρ₁ σ (.mem (bfsReachIdx aTerm (.add (.var iv) .one) (.var vv)) 1) = true := by
          dsimp only [satSigmaB0, bfsReachIdx]
          have hidx : (NumTerm.add (.mul (.add (.var iv) .one) aTerm) (.var vv)).eval ρ₁ σ =
              (d + 1) * a + v := by
            show (ρ₁ iv + 1) * aTerm.eval ρ₁ σ + ρ₁ vv = _; rw [hd₁, ha₁, hv₁]
          rw [hidx, h1]; exact hpv
        have hrhs : satSigmaB0 ρ₁ σ (.or (.mem (bfsReachIdx aTerm (.var iv) (.var vv)) 1)
            (.bEx uv aTerm (.and (.mem (bfsReachIdx aTerm (.var iv) (.var uv)) 1)
              (.mem (bfsReachIdx aTerm (.var uv) (.var vv)) 0)))) = true := by
          rw [hlhs] at hv0; exact hv0
        dsimp only [satSigmaB0, bfsReachIdx] at hrhs
        rw [Bool.or_eq_true] at hrhs
        rw [lookup_evalBfsReachRow_succ e a s d v hv, Bool.or_eq_true]
        rcases hrhs with hstut | hex
        · left
          have h1idx : (NumTerm.add (.mul (.var iv) aTerm) (.var vv)).eval ρ₁ σ = d * a + v := by
            show ρ₁ iv * aTerm.eval ρ₁ σ + ρ₁ vv = _; rw [hd₁, ha₁, hv₁]
          rw [h1idx, h1] at hstut
          exact ih (Nat.le_of_lt hda) v hv hstut
        · right
          rw [ha₁, List.any_eq_true] at hex
          obtain ⟨u, hu, hconj⟩ := hex
          rw [List.mem_range] at hu
          rw [Bool.and_eq_true] at hconj
          set ρ₂ := updateEnv ρ₁ uv u
          have ha₂ : aTerm.eval ρ₂ σ = a := by
            rw [numTerm_eval_update_gt uv u ρ₁ σ aTerm (by dsimp only [uv, vv, iv]; omega), ha₁]
          have hd₂ : ρ₂ iv = d := by
            dsimp only [ρ₂]; rw [updateEnv_ne _ _ (show iv ≠ uv by dsimp only [uv, vv]; omega), hd₁]
          have hv₂ : ρ₂ vv = v := by
            dsimp only [ρ₂]; rw [updateEnv_ne _ _ (show vv ≠ uv by dsimp only [uv]; omega), hv₁]
          have hu₂ : ρ₂ uv = u := updateEnv_same _ _ _
          have hi1 : (NumTerm.add (.mul (.var iv) aTerm) (.var uv)).eval ρ₂ σ = d * a + u := by
            show ρ₂ iv * aTerm.eval ρ₂ σ + ρ₂ uv = _; rw [hd₂, ha₂, hu₂]
          have hi2 : (NumTerm.add (.mul (.var uv) aTerm) (.var vv)).eval ρ₂ σ = u * a + v := by
            show ρ₂ uv * aTerm.eval ρ₂ σ + ρ₂ vv = _; rw [hu₂, ha₂, hv₂]
          rw [hi1, h1] at hconj; rw [hi2, h0] at hconj
          rw [List.any_eq_true]
          refine ⟨u, List.mem_range.mpr hu, ?_⟩
          rw [Bool.and_eq_true]
          exact ⟨ih (Nat.le_of_lt hda) u hu hconj.1, hconj.2⟩
  dsimp only [bfsReachIdx] at ht_mem
  have ht_idx : (NumTerm.add (.mul aTerm aTerm) tTerm).eval ρ σ = a * a + t := rfl
  rw [ht_idx, h1] at ht_mem
  exact hinv a (Nat.le_refl a) t ht ht_mem

/-- **`STCONN` Is Provably Defined in `VNL` (`ProvablyDefinesLangCN .vnl`):**
Using `vnl_proves_immerman_szelepcsenyi` to supply total positive/negative reachability
certificates, `stconnQueryLang aTerm sTerm tTerm` belongs to `ProvablyDefinesLangCN .vnl`. -/
theorem vnl_provablyDefinesLang_stconnQuery (aTerm sTerm tTerm : NumTerm)
    (ha_mv : aTerm.maxVar = 0) (ha_str : ∀ U, U ≠ 0 → aTerm.hasStrVar U = false)
    (_hs_mv : sTerm.maxVar = 0) (hs_str : ∀ U, U ≠ 0 → sTerm.hasStrVar U = false)
    (_ht_mv : tTerm.maxVar = 0) (ht_str : ∀ U, U ≠ 0 → tTerm.hasStrVar U = false) :
    ProvablyDefinesLangCN .vnl (stconnQueryLang aTerm sTerm tTerm) := by
  let cLen := certLenTerm aTerm
  let outLen := NumTerm.add cLen .one
  let fR := reachCertForm 0 1 aTerm sTerm tTerm
  let fN := nonReachCertForm 0 1 aTerm sTerm tTerm
  let nextR := max fR.maxVar (takePrefixDef cLen).maxVar + 1
  let nextN := max fN.maxVar (takePrefixDef cLen).maxVar + 1
  let ψR := (fR.freshen id nextR).1
  let ψN := (fN.freshen id nextN).1
  let inBnd := SigmaB0Form.and (.lt sTerm aTerm) (.lt tTerm aTerm)
  let φ := SigmaB0Form.and
    (.imp inBnd (.or (guardStr1 cLen ψR) (guardStr1 cLen ψN)))
    ((SigmaB0Form.mem cLen 1).iff (.and inBnd (guardStr1 cLen ψR)))
  have hcLen_mv : cLen.maxVar = 0 := by
    dsimp only [cLen, certLenTerm, rLenTerm, nLenTerm, NumTerm.maxVar]; omega
  have hcLen_str : ∀ U, U ≠ 0 → cLen.hasStrVar U = false := fun U hU => by
    dsimp only [cLen, certLenTerm, rLenTerm, nLenTerm, NumTerm.hasStrVar]; simp [ha_str U hU]
  have hcLen1 : cLen.hasStrVar 1 = false := hcLen_str 1 (by decide)
  refine ⟨outLen, cLen, φ,
    by dsimp only [outLen, NumTerm.maxVar]; omega,
    fun U hU => by dsimp only [outLen, NumTerm.hasStrVar]; simp [hcLen_str U hU],
    hcLen_mv, hcLen_str, ⟨?_⟩, ?_⟩
  · refine cnCaseSplit inBnd ?_ ?_
    · -- In-bounds branch: cut certificate Z from vnl_proves_immerman_szelepcsenyi
      let Z := 2
      let W := 3
      let lastBit := SigmaB0Form.and inBnd (reachCertForm 0 Z aTerm sTerm tTerm)
      let idxVar := max cLen.maxVar lastBit.maxVar + 1
      have hZa : aTerm.hasStrVar Z = false := ha_str Z (by decide)
      have hZs : sTerm.hasStrVar Z = false := hs_str Z (by decide)
      have hZt : tTerm.hasStrVar Z = false := ht_str Z (by decide)
      have hWa : aTerm.hasStrVar W = false := ha_str W (by decide)
      have hWs : sTerm.hasStrVar W = false := hs_str W (by decide)
      have hWt : tTerm.hasStrVar W = false := ht_str W (by decide)
      have hZcLen : cLen.hasStrVar Z = false := hcLen_str Z (by decide)
      have hWcLen : cLen.hasStrVar W = false := hcLen_str W (by decide)
      have hZoutLen : outLen.hasStrVar Z = false := by
        dsimp only [outLen, NumTerm.hasStrVar]; simp [hZcLen]
      have hWoutLen : outLen.hasStrVar W = false := by
        dsimp only [outLen, NumTerm.hasStrVar]; simp [hWcLen]
      have hZφ : φ.hasStrVar Z = false := by
        have hgR := guardStr1_hasStrVar_false Z cLen (by decide) hZcLen ψR
          (freshen_hasStrVar_false Z fR id nextR
            (reachCertForm_hasStrVar 0 1 Z aTerm sTerm tTerm (by decide) (by decide) hZa hZs hZt))
        have hgN := guardStr1_hasStrVar_false Z cLen (by decide) hZcLen ψN
          (freshen_hasStrVar_false Z fN id nextN
            (nonReachCertForm_hasStrVar 0 1 Z aTerm sTerm tTerm (by decide) (by decide) hZa hZs hZt))
        dsimp only [φ, inBnd, SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.hasStrVar]
        simp [hgR, hgN, hZa, hZs, hZt, hZcLen, show 1 ≠ Z by decide]
      have hWφ : φ.hasStrVar W = false := by
        have hgR := guardStr1_hasStrVar_false W cLen (by decide) hWcLen ψR
          (freshen_hasStrVar_false W fR id nextR
            (reachCertForm_hasStrVar 0 1 W aTerm sTerm tTerm (by decide) (by decide) hWa hWs hWt))
        have hgN := guardStr1_hasStrVar_false W cLen (by decide) hWcLen ψN
          (freshen_hasStrVar_false W fN id nextN
            (nonReachCertForm_hasStrVar 0 1 W aTerm sTerm tTerm (by decide) (by decide) hWa hWs hWt))
        dsimp only [φ, inBnd, SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.hasStrVar]
        simp [hgR, hgN, hWa, hWs, hWt, hWcLen, show 1 ≠ W by decide]
      have his0 : VNLProof [] [inBnd]
          [.bExStr Z cLen (.or (reachCertForm 0 Z aTerm sTerm tTerm)
            (nonReachCertForm 0 Z aTerm sTerm tTerm))] := by
        have h1 := vnl_proves_immerman_szelepcsenyi 0 Z aTerm sTerm tTerm (by decide) hZa hZs hZt
        have hlt1 : V0ExtProof [inBnd] [.lt sTerm aTerm] :=
          v0AndL _ _ (v0W (.ax (.lt sTerm aTerm)) (by v0m) (by v0m))
        have hlt2 : V0ExtProof [inBnd] [.lt tTerm aTerm] :=
          v0AndL _ _ (v0W (.ax (.lt tTerm aTerm)) (by v0m) (by v0m))
        exact .cutSigmaB0 (.lt sTerm aTerm) (cnV0ExtSingle hlt1)
          (.cutSigmaB0 (.lt tTerm aTerm)
            (cnV0ExtSingle (v0W hlt2 (by v0m) (by v0m)))
            (.exchL (Γ₁ := [.lt tTerm aTerm]) inBnd (.lt sTerm aTerm)
              (.exchL (Γ₁ := []) inBnd (.lt tTerm aTerm)
                (.weakL inBnd
                  (.exchL (Γ₁ := []) (.lt sTerm aTerm) (.lt tTerm aTerm) h1)))))
      refine .cutSigmaB1 Z Z cLen
        (.or (reachCertForm 0 Z aTerm sTerm tTerm) (nonReachCertForm 0 Z aTerm sTerm tTerm))
        (fun _ h => (List.not_mem_nil h).elim) hZcLen
        (fun γ hγ => by
          rcases List.mem_singleton.mp hγ with rfl
          dsimp only [inBnd, SigmaB0Form.hasStrVar]; simp [hZa, hZs, hZt])
        (fun δ hδ => by
          rcases List.mem_singleton.mp hδ with rfl
          exact Bool.or_eq_false_iff.mpr
            ⟨Bool.or_eq_false_iff.mpr ⟨by decide, hZoutLen⟩, hZφ⟩)
        (Or.inl rfl)
        (.exchR (Δ₁ := []) (.bExStr 1 outLen φ) _ (.weakR (.bExStr 1 outLen φ) his0)) ?_
      rw [sigmaB0RenameStr_self]
      refine .cutSigmaB0 (.eq (.len Z) cLen) (.lenAx Z cLen List.mem_cons_self) ?_
      refine cnCompCut W outLen (packBitPsi Z cLen lastBit idxVar) idxVar
        (by dsimp only [outLen, idxVar, NumTerm.maxVar]; omega)
        hWoutLen
        (by
          have hrW := reachCertForm_hasStrVar 0 Z W aTerm sTerm tTerm
            (by decide) (by decide) hWa hWs hWt
          dsimp only [packBitPsi, lastBit, inBnd, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
          simp [hWcLen, hWa, hWs, hWt, hrW, show Z ≠ W by decide])
        (fun p hp => by rcases List.mem_singleton.mp hp with rfl; exact ⟨by dsimp only [Z, W]; omega, hWcLen⟩)
        (fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | h1
          · dsimp only [SigmaB0Form.hasStrVar, NumTerm.hasStrVar]; simp [hWcLen, show Z ≠ W by decide]
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact Bool.or_eq_false_iff.mpr
                ⟨reachCertForm_hasStrVar 0 Z W aTerm sTerm tTerm (by decide) (by decide) hWa hWs hWt,
                 nonReachCertForm_hasStrVar 0 Z W aTerm sTerm tTerm (by decide) (by decide) hWa hWs hWt⟩
            · rcases List.mem_singleton.mp h2 with rfl
              dsimp only [inBnd, SigmaB0Form.hasStrVar]; simp [hWa, hWs, hWt])
        (fun δ hδ => by
          rcases List.mem_singleton.mp hδ with rfl
          exact Bool.or_eq_false_iff.mpr
            ⟨Bool.or_eq_false_iff.mpr ⟨by decide, hWoutLen⟩, hWφ⟩) ?_
      refine .exStrRename 1 W outLen φ List.mem_cons_self ?_
      have hrenφ : sigmaB0RenameStr 1 W φ =
          .and (.imp inBnd (.or (sigmaB0RenameStr 1 W (guardStr1 cLen ψR))
              (sigmaB0RenameStr 1 W (guardStr1 cLen ψN))))
            ((SigmaB0Form.mem cLen W).iff
              (.and inBnd (sigmaB0RenameStr 1 W (guardStr1 cLen ψR)))) := by
        have hin : sigmaB0RenameStr 1 W inBnd = inBnd := by
          dsimp only [inBnd, sigmaB0RenameStr]
          simp [numTermRenameStr_unused 1 W sTerm (hs_str 1 (by decide)),
            numTermRenameStr_unused 1 W tTerm (ht_str 1 (by decide)),
            numTermRenameStr_unused 1 W aTerm (ha_str 1 (by decide))]
        dsimp only [φ, SigmaB0Form.iff, SigmaB0Form.imp, sigmaB0RenameStr]
        simp [hin, numTermRenameStr_unused 1 W cLen hcLen1]
      rw [hrenφ]
      refine cnV0ExtSingle ?_
      have hfR_eq : reachCertForm 0 Z aTerm sTerm tTerm = sigmaB0RenameStr 1 Z fR :=
        (sigmaB0RenameStr_reachCertForm 0 1 Z aTerm sTerm tTerm
          (by decide) (ha_str 1 (by decide)) (hs_str 1 (by decide)) (ht_str 1 (by decide))).symm
      have hfN_eq : nonReachCertForm 0 Z aTerm sTerm tTerm = sigmaB0RenameStr 1 Z fN :=
        (sigmaB0RenameStr_nonReachCertForm 0 1 Z aTerm sTerm tTerm
          (by decide) (ha_str 1 (by decide)) (hs_str 1 (by decide)) (ht_str 1 (by decide))).symm
      have hshR := v0ShapeEq (sigmaB0RenameStr 1 Z fR) (sigmaB0RenameStr 1 Z ψR)
        (sameShape_renameStr_freshen Z fR id nextR NumTerm.var NumTerm.var
          (fun x hx => by dsimp only [id, nextR]; omega) (fun _ _ _ _ => rfl))
      have hshN := v0ShapeEq (sigmaB0RenameStr 1 Z fN) (sigmaB0RenameStr 1 Z ψN)
        (sameShape_renameStr_freshen Z fN id nextN NumTerm.var NumTerm.var
          (fun x hx => by dsimp only [id, nextN]; omega) (fun _ _ _ _ => rfl))
      have hbvR : ψR.boundVarsGe 1 :=
        boundVarsGe_mono (by dsimp only [nextR]; omega) _ (fR.freshen_boundVarsGe id nextR)
      have hbvN : ψN.boundVarsGe 1 :=
        boundVarsGe_mono (by dsimp only [nextN]; omega) _ (fN.freshen_boundVarsGe id nextN)
      refine v0Cut1 ((sigmaB0RenameStr 1 Z ψR).iff (sigmaB0RenameStr 1 W (guardStr1 cLen ψR)))
        (v0W (v0_guardStr1_iff Z W cLen lastBit idxVar (by decide) (by decide) hcLen_mv hcLen1
          (by dsimp only [idxVar]; omega) (sigmaB0Size ψR) ψR (Nat.le_refl _) hbvR)
          (by dsimp only [packBitCompForm, outLen]; v0m) (by v0m)) ?_
      refine v0Cut1 ((sigmaB0RenameStr 1 Z ψN).iff (sigmaB0RenameStr 1 W (guardStr1 cLen ψN)))
        (v0W (v0_guardStr1_iff Z W cLen lastBit idxVar (by decide) (by decide) hcLen_mv hcLen1
          (by dsimp only [idxVar]; omega) (sigmaB0Size ψN) ψN (Nat.le_refl _) hbvN)
          (by dsimp only [packBitCompForm, outLen]; v0m) (by v0m)) ?_
      refine v0Cut1 ((reachCertForm 0 Z aTerm sTerm tTerm).iff
          (sigmaB0RenameStr 1 W (guardStr1 cLen ψR)))
        (v0IffR _ _
          (v0Cut1 (sigmaB0RenameStr 1 Z ψR)
            (v0W hshR.1 (by rw [← hfR_eq]; v0m) (by v0m))
            (ldIffMP _ _ (v0W (.ax ((sigmaB0RenameStr 1 Z ψR).iff
              (sigmaB0RenameStr 1 W (guardStr1 cLen ψR)))) (by v0m) (by v0m))
              (v0W (.ax (sigmaB0RenameStr 1 Z ψR)) (by v0m) (by v0m))))
          (v0Cut1 (sigmaB0RenameStr 1 Z ψR)
            (ldIffMPR _ _ (v0W (.ax ((sigmaB0RenameStr 1 Z ψR).iff
              (sigmaB0RenameStr 1 W (guardStr1 cLen ψR)))) (by v0m) (by v0m))
              (v0W (.ax (sigmaB0RenameStr 1 W (guardStr1 cLen ψR))) (by v0m) (by v0m)))
            (v0W hshR.2 (by v0m) (by rw [← hfR_eq]; v0m)))) ?_
      refine v0Cut1 ((nonReachCertForm 0 Z aTerm sTerm tTerm).iff
          (sigmaB0RenameStr 1 W (guardStr1 cLen ψN)))
        (v0IffR _ _
          (v0Cut1 (sigmaB0RenameStr 1 Z ψN)
            (v0W hshN.1 (by rw [← hfN_eq]; v0m) (by v0m))
            (ldIffMP _ _ (v0W (.ax ((sigmaB0RenameStr 1 Z ψN).iff
              (sigmaB0RenameStr 1 W (guardStr1 cLen ψN)))) (by v0m) (by v0m))
              (v0W (.ax (sigmaB0RenameStr 1 Z ψN)) (by v0m) (by v0m))))
          (v0Cut1 (sigmaB0RenameStr 1 Z ψN)
            (ldIffMPR _ _ (v0W (.ax ((sigmaB0RenameStr 1 Z ψN).iff
              (sigmaB0RenameStr 1 W (guardStr1 cLen ψN)))) (by v0m) (by v0m))
              (v0W (.ax (sigmaB0RenameStr 1 W (guardStr1 cLen ψN))) (by v0m) (by v0m)))
            (v0W hshN.2 (by v0m) (by rw [← hfN_eq]; v0m)))) ?_
      refine v0Cut1 ((SigmaB0Form.mem cLen W).iff lastBit)
        (v0W (v0_packBit_last Z W cLen lastBit idxVar (by dsimp only [idxVar]; omega))
          (by dsimp only [packBitCompForm, outLen]; v0m) (by v0m)) ?_
      exact v0W (buildV0ExtTT
        (v0EnvOf [inBnd, reachCertForm 0 Z aTerm sTerm tTerm, nonReachCertForm 0 Z aTerm sTerm tTerm,
          sigmaB0RenameStr 1 W (guardStr1 cLen ψR), sigmaB0RenameStr 1 W (guardStr1 cLen ψN),
          .mem cLen W]) 6
        [.atom 0, .or (.atom 1) (.atom 2), .iff (.atom 1) (.atom 3), .iff (.atom 2) (.atom 4),
         .iff (.atom 5) (.and (.atom 0) (.atom 1))]
        [.and (.imp (.atom 0) (.or (.atom 3) (.atom 4)))
          (.iff (.atom 5) (.and (.atom 0) (.atom 3)))] rfl)
        (by dsimp only [lastBit]; v0m) (by v0m)
    · -- Out-of-bounds branch: ¬inBnd, witness all-false string W of length outLen
      let W := 2
      let idxVar := outLen.maxVar + 1
      have hWa : aTerm.hasStrVar W = false := ha_str W (by decide)
      have hWs : sTerm.hasStrVar W = false := hs_str W (by decide)
      have hWt : tTerm.hasStrVar W = false := ht_str W (by decide)
      have hWcLen : cLen.hasStrVar W = false := hcLen_str W (by decide)
      have hWoutLen : outLen.hasStrVar W = false := by
        dsimp only [outLen, NumTerm.hasStrVar]; simp [hWcLen]
      have hWφ : φ.hasStrVar W = false := by
        have hgR := guardStr1_hasStrVar_false W cLen (by decide) hWcLen ψR
          (freshen_hasStrVar_false W fR id nextR
            (reachCertForm_hasStrVar 0 1 W aTerm sTerm tTerm (by decide) (by decide) hWa hWs hWt))
        have hgN := guardStr1_hasStrVar_false W cLen (by decide) hWcLen ψN
          (freshen_hasStrVar_false W fN id nextN
            (nonReachCertForm_hasStrVar 0 1 W aTerm sTerm tTerm (by decide) (by decide) hWa hWs hWt))
        dsimp only [φ, inBnd, SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.hasStrVar]
        simp [hgR, hgN, hWa, hWs, hWt, hWcLen, show 1 ≠ W by decide]
      refine cnCompCut W outLen (.const false) idxVar
        (by dsimp only [idxVar]; omega) hWoutLen rfl
        (fun _ h => (List.not_mem_nil h).elim)
        (fun γ hγ => by
          rcases List.mem_singleton.mp hγ with rfl
          dsimp only [inBnd, SigmaB0Form.hasStrVar]; simp [hWa, hWs, hWt])
        (fun δ hδ => by
          rcases List.mem_singleton.mp hδ with rfl
          exact Bool.or_eq_false_iff.mpr
            ⟨Bool.or_eq_false_iff.mpr ⟨by decide, hWoutLen⟩, hWφ⟩) ?_
      refine .exStrRename 1 W outLen φ List.mem_cons_self ?_
      have hrenφ : sigmaB0RenameStr 1 W φ =
          .and (.imp inBnd (.or (sigmaB0RenameStr 1 W (guardStr1 cLen ψR))
              (sigmaB0RenameStr 1 W (guardStr1 cLen ψN))))
            ((SigmaB0Form.mem cLen W).iff
              (.and inBnd (sigmaB0RenameStr 1 W (guardStr1 cLen ψR)))) := by
        have hin : sigmaB0RenameStr 1 W inBnd = inBnd := by
          dsimp only [inBnd, sigmaB0RenameStr]
          simp [numTermRenameStr_unused 1 W sTerm (hs_str 1 (by decide)),
            numTermRenameStr_unused 1 W tTerm (ht_str 1 (by decide)),
            numTermRenameStr_unused 1 W aTerm (ha_str 1 (by decide))]
        dsimp only [φ, SigmaB0Form.iff, SigmaB0Form.imp, sigmaB0RenameStr]
        simp [hin, numTermRenameStr_unused 1 W cLen hcLen1]
      rw [hrenφ]
      refine cnV0ExtSingle ?_
      refine v0Cut1 (.lt cLen outLen)
        (v0ATrue (.lt cLen outLen) rfl
          (fun _ _ => by dsimp only [satArithAtomP, outLen, NumTerm.evalLen]; omega)
          List.mem_cons_self) ?_
      refine v0SwapL _ _ (v0BAllUse idxVar outLen cLen
        ((SigmaB0Form.mem (.var idxVar) W).iff (.const false))
        ((SigmaB0Form.mem cLen W).iff (.const false))
        (sameShape_iff ⟨rfl, fun _ _ _ => by
          rw [evalSub_id_eq]; dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]⟩ rfl)
        (v0W (.ax (.lt cLen outLen)) (by v0m) (by v0m)) ?_)
      exact v0W (buildV0ExtTT
        (v0EnvOf [inBnd, .mem cLen W, sigmaB0RenameStr 1 W (guardStr1 cLen ψR),
          sigmaB0RenameStr 1 W (guardStr1 cLen ψN)]) 4
        [.neg (.atom 0), .iff (.atom 1) (.const false)]
        [.and (.imp (.atom 0) (.or (.atom 2) (.atom 3)))
          (.iff (.atom 1) (.and (.atom 0) (.atom 2)))] rfl)
        (by v0m) (by v0m)
  · intro x y hy_len hsat
    let ρ₀ : Nat → Nat := fun _ => 0
    let σ₀ := singleStr x
    let a := aTerm.eval ρ₀ σ₀
    let s := sTerm.eval ρ₀ σ₀
    let t := tTerm.eval ρ₀ σ₀
    let cVal := cLen.eval ρ₀ σ₀
    have hy_len_eq : y.length = cVal + 1 := hy_len
    dsimp only [φ, satSigmaB0] at hsat
    rw [Bool.and_eq_true] at hsat
    obtain ⟨himp, hout_iff⟩ := hsat
    rw [satSigmaB0_imp] at himp
    rw [satSigmaB0_iff] at hout_iff
    have hin_eq : satSigmaB0 ρ₀ (updateEnv σ₀ 1 y) inBnd = (decide (s < a) && decide (t < a)) := by
      rw [satSigmaB0_updateStr_unused 1 y σ₀ inBnd ρ₀
        (by dsimp only [inBnd, SigmaB0Form.hasStrVar]
            simp [hs_str 1 (by decide), ht_str 1 (by decide), ha_str 1 (by decide)])]
      rfl
    have hmem_c : satSigmaB0 ρ₀ (updateEnv σ₀ 1 y) (.mem cLen 1) = OracleCircuit.lookup y cVal := by
      dsimp only [satSigmaB0]
      rw [numTerm_eval_updateStr_unused' 1 y ρ₀ σ₀ cLen hcLen1, updateEnv_same]
    rw [hmem_c] at hout_iff
    dsimp only [satSigmaB0] at hout_iff
    rw [hin_eq] at hout_iff himp
    have hout_eq : OracleCircuit.lookup y cVal =
        ((decide (s < a) && decide (t < a)) &&
          satSigmaB0 ρ₀ (updateEnv σ₀ 1 y) (guardStr1 cLen ψR)) :=
      beq_iff_eq.mp hout_iff
    dsimp only [stconnQueryLang]
    change OracleCircuit.lookup y cVal = (decide (s < a) && decide (t < a) &&
      OracleCircuit.lookup (evalBfsReachRow x a s a) t)
    cases hbnd : (decide (s < a) && decide (t < a)) with
    | false =>
        rw [hbnd, Bool.false_and] at hout_eq
        simp only [Bool.false_and]
        exact hout_eq
    | true =>
        rw [hbnd, Bool.true_and] at hout_eq
        simp only [Bool.true_and]
        have hor : satSigmaB0 ρ₀ (updateEnv σ₀ 1 y)
            (.or (guardStr1 cLen ψR) (guardStr1 cLen ψN)) = true := by
          rw [hbnd] at himp; exact himp
        rw [Bool.and_eq_true] at hbnd
        obtain ⟨hsa, hta⟩ := hbnd
        have hs_lt : s < a := of_decide_eq_true hsa
        have ht_lt : t < a := of_decide_eq_true hta
        dsimp only [satSigmaB0] at hor
        have hupd_w : updateEnv (updateEnv σ₀ 1 y) 1 (y.take cVal) =
            updateEnv σ₀ 1 (y.take cVal) := by
          funext U; by_cases hU : U = 1 <;> simp [updateEnv, hU]
        have hsubR : guardStr1 cLen ψR = fR.substStr 1 (takePrefixDef cLen) :=
          guardStr1_eq_substStrRaw cLen ψR
        have hsubN : guardStr1 cLen ψN = fN.substStr 1 (takePrefixDef cLen) :=
          guardStr1_eq_substStrRaw cLen ψN
        rw [hsubR, satSigmaB0_substStr,
          takePrefixDef_eval_take cLen ρ₀ σ₀ y hcLen1 (by omega)] at hout_eq hor
        rw [hsubN, satSigmaB0_substStr,
          takePrefixDef_eval_take cLen ρ₀ σ₀ y hcLen1 (by omega)] at hor
        set w := y.take cVal
        set σw := updateEnv σ₀ 1 w
        change OracleCircuit.lookup y cVal =
          satSigmaB0 ρ₀ (updateEnv (updateEnv σ₀ 1 y) 1 w) fR at hout_eq
        change (satSigmaB0 ρ₀ (updateEnv (updateEnv σ₀ 1 y) 1 w) fR ||
          satSigmaB0 ρ₀ (updateEnv (updateEnv σ₀ 1 y) 1 w) fN) = true at hor
        rw [hupd_w] at hout_eq hor
        have ha_w : aTerm.eval ρ₀ σw = a :=
          numTerm_eval_updateStr_unused' 1 w ρ₀ σ₀ aTerm (ha_str 1 (by decide))
        have hs_w : sTerm.eval ρ₀ σw = s :=
          numTerm_eval_updateStr_unused' 1 w ρ₀ σ₀ sTerm (hs_str 1 (by decide))
        have ht_w : tTerm.eval ρ₀ σw = t :=
          numTerm_eval_updateStr_unused' 1 w ρ₀ σ₀ tTerm (ht_str 1 (by decide))
        have h0_w : σw 0 = x := updateEnv_ne σ₀ w (by decide)
        have h1_w : σw 1 = w := updateEnv_same σ₀ 1 w
        rw [hout_eq]
        cases hr : satSigmaB0 ρ₀ σw fR with
        | true =>
            have hreach := sat_isPathForm_imp_bfsReach x w aTerm sTerm tTerm ρ₀ σw h0_w
              h1_w (by rw [hs_w, ha_w]; exact hs_lt)
              (by rw [ht_w, ha_w]; exact ht_lt) hr
            rw [ha_w, hs_w, ht_w] at hreach
            exact hreach.symm
        | false =>
            rw [hr, Bool.false_or] at hor
            dsimp only [fN, nonReachCertForm, satSigmaB0] at hor
            rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hor
            obtain ⟨hbfs, _, _, hnot_t⟩ := hor
            have hlu := sat_bfsReachForm_lookup x w aTerm sTerm ρ₀ σw h0_w
              h1_w hbfs a (by rw [ha_w]) t (by rw [ha_w]; exact ht_lt)
            rw [ha_w, hs_w] at hlu
            dsimp only [bfsReachIdx] at hnot_t
            have ht_idx : (NumTerm.add (.mul aTerm aTerm) tTerm).eval ρ₀ σw = a * a + t := by
              show aTerm.eval ρ₀ σw * aTerm.eval ρ₀ σw + tTerm.eval ρ₀ σw = _
              rw [ha_w, ht_w]
            rw [ht_idx, h1_w, Bool.not_eq_true'] at hnot_t
            rw [← hlu, hnot_t]

/-- **`coSTCONN` Is Provably Defined in `VNL` (`ProvablyDefinesLangCN .vnl`):**
Immediate corollary of `vnl_provablyDefinesLang_stconnQuery` and
`vnl_provablyDefinesLang_closed_under_negation`. -/
theorem vnl_provablyDefinesLang_coStconnQuery (aTerm sTerm tTerm : NumTerm)
    (ha_mv : aTerm.maxVar = 0) (ha_str : ∀ U, U ≠ 0 → aTerm.hasStrVar U = false)
    (hs_mv : sTerm.maxVar = 0) (hs_str : ∀ U, U ≠ 0 → sTerm.hasStrVar U = false)
    (ht_mv : tTerm.maxVar = 0) (ht_str : ∀ U, U ≠ 0 → tTerm.hasStrVar U = false) :
    ProvablyDefinesLangCN .vnl (coStconnQueryLang aTerm sTerm tTerm) :=
  vnl_provablyDefinesLang_closed_under_negation
    (vnl_provablyDefinesLang_stconnQuery aTerm sTerm tTerm
      ha_mv ha_str hs_mv hs_str ht_mv ht_str)

/-- **Alias for `VNL` `Σ^B_1` Complement Closure (`vnl_sigmaB1_closed_under_negation`):**
Boolean complement closure of `ProvablyDefinesLangCN .vnl`. -/
theorem vnl_sigmaB1_closed_under_negation {L : Word → Bool}
    (h : ProvablyDefinesLangCN .vnl L) : ProvablyDefinesLangCN .vnl (fun x => !L x) :=
  vnl_provablyDefinesLang_closed_under_negation h

/-- **Immerman–Szelepcsényi Synthesis (`VTC⁰ ⊆ VNL`, `VNL ⊢ coSTCONN`, `NL = coNL`):**
Unites `vtc0_sub_vnl`, `vnl_proves_immerman_szelepcsenyi`, `vnl_sigmaB1_closed_under_negation`,
and `inNL_eq_coNL`. -/
theorem vnl_immerman_szelepcsenyi_synthesis :
    (∀ L Γ Δ, Nonempty (VTC0Proof L Γ Δ) → Nonempty (VNLProof L Γ Δ)) ∧
    (∀ E W a s t, W ≠ E → a.hasStrVar W = false → s.hasStrVar W = false → t.hasStrVar W = false →
      Nonempty (VNLProof [] [.lt s a, .lt t a] [.bExStr W (certLenTerm a)
        (.or (reachCertForm E W a s t) (nonReachCertForm E W a s t))])) ∧
    (∀ L, ProvablyDefinesLangCN .vnl L → ProvablyDefinesLangCN .vnl (fun x => !L x)) ∧
    (∀ L : Word → Bool, InNL L ↔ InNL (fun x => !L x)) :=
  ⟨fun _ _ _ => Nonempty.map vtc0_sub_vnl,
   fun E W a s t h1 h2 h3 h4 => ⟨vnl_proves_immerman_szelepcsenyi E W a s t h1 h2 h3 h4⟩,
   fun _ => vnl_sigmaB1_closed_under_negation, inNL_eq_coNL⟩

end PNP.VLVNLSecondOrder
