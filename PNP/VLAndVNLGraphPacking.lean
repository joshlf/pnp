/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VLVNLSecondOrderCore

/-!
# Generic Packed `(E, W, out)` Graph Builders for `VL` and `VNL`

Given a closed polynomial vertex-count term `aTerm` (`maxVar = 0`), a `Σ^B_0` edge predicate
`edgeAt`, and a `Σ^B_0` accepting-vertex predicate `acceptAt`, this module packs the `a²`-bit
edge graph `E`, the `(a + 1) * a`-bit `PATH` / `CONN` witness table `W`, and the final output bit
into a single string witness `Y` of length `a² + (a + 1) * a + 1` inside `VLProof`
(`vl_pack_path_proof`) and `VNLProof` (`vnl_pack_conn_proof`).

All definitions and proofs use only Lean's standard axioms (`[propext, Quot.sound, Classical.choice]`).
-/

namespace PNP.VLVNLSecondOrder

open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith

private theorem v0MemNil {P : SigmaB0Form → Prop} : ∀ φ ∈ ([] : List SigmaB0Form), P φ :=
  fun _ h => nomatch h
private theorem v0MemCons {a : SigmaB0Form} {l : List SigmaB0Form} {P : SigmaB0Form → Prop}
    (ha : P a) (hl : ∀ φ ∈ l, P φ) : ∀ φ ∈ a :: l, P φ :=
  fun _ h => match h with | .head _ => ha | .tail _ h' => hl _ h'
private theorem v0InHead {a : SigmaB0Form} {l : List SigmaB0Form} : a ∈ a :: l := .head l
private theorem v0InTail {x b : SigmaB0Form} {l : List SigmaB0Form} (h : x ∈ l) : x ∈ b :: l :=
  .tail b h

local macro "v0step" : tactic => `(tactic| (first
  | rfl
  | exact v0InHead
  | assumption
  | refine v0InTail ?_))
local macro "v0lhs1" : tactic => `(tactic| first | exact v0MemNil | refine v0MemCons ?_ ?_)
local macro "v0lhs6" : tactic => `(tactic| (
  all_goals try v0lhs1
  all_goals try v0lhs1
  all_goals try v0lhs1
  all_goals try v0lhs1
  all_goals try v0lhs1
  all_goals try v0lhs1))
local macro "v0step6" : tactic => `(tactic| (
  all_goals try v0step
  all_goals try v0step
  all_goals try v0step
  all_goals try v0step
  all_goals try v0step
  all_goals try v0step))
local macro "v0m" : tactic => `(tactic| (
  v0lhs6; v0lhs6; v0lhs6; v0lhs6
  all_goals (try intro _ _)
  v0step6; v0step6; v0step6; v0step6; v0step6; v0step6))


private def v0BExElimBndChar {Γ Δ : List SigmaB0Form} (x : Nat) (b : NumTerm) (φ : SigmaB0Form)
    (bound : Nat) (mkBody : Nat → SigmaB0Form)
    (hshape : ∀ z, bound < z →
      SameArithShapeEnv [] (updateEnv NumTerm.var x (.var z)) NumTerm.var φ (mkBody z))
    (hbody : ∀ z, bound < z → V0ExtProof (.lt (.var z) b :: mkBody z :: Γ) Δ) :
    V0ExtProof (.bEx x b φ :: Γ) Δ :=
  v0BExElimBnd x b φ bound mkBody hshape hbody

private def v0BAllIntroBndChar {Γ Δ : List SigmaB0Form} (x : Nat) (b : NumTerm) (φ : SigmaB0Form)
    (bound : Nat) (mkBody : Nat → SigmaB0Form)
    (hshape : ∀ z, bound < z →
      SameArithShapeEnv [] (updateEnv NumTerm.var x (.var z)) NumTerm.var φ (mkBody z))
    (hbody : ∀ z, bound < z → V0ExtProof (.lt (.var z) b :: Γ) (mkBody z :: Δ)) :
    V0ExtProof Γ (.bAll x b φ :: Δ) :=
  v0BAllIntroBnd x b φ bound mkBody hshape hbody

private def v0MemCongChar (t₁ t₂ : NumTerm) (U : Nat) :
    V0ExtProof [.eq t₁ t₂] [.iff (.mem t₁ U) (.mem t₂ U)] :=
  have h := v0ShapeEqCond [.eq t₁ t₂]
    (fun γ hγ => by rcases List.mem_singleton.mp hγ with rfl; rfl)
    (.mem t₁ U) (.mem t₂ U)
    ⟨rfl, fun _ _ hs => of_decide_eq_true (hs _ (.head _))⟩
  v0IffR _ _ (v0WL h.1 (by v0m)) (v0WL h.2 (by v0m))

private theorem satArithAtom_iff_P_char (ρ L : Nat → Nat) (φ : SigmaB0Form) :
    satArithAtom ρ L φ = true ↔ satArithAtomP ρ L φ := by
  cases φ <;> simp [satArithAtom, satArithAtomP]

private def v0ArithTrueChar (φ : SigmaB0Form) (h : φ.isArithAtom = true)
    (hv : ∀ ρ L, satArithAtomP ρ L φ) : V0ExtProof [] [φ] :=
  v0ArithTrue φ h fun ρ L => (satArithAtom_iff_P_char ρ L φ).mpr (hv ρ L)

private def v0Arith1Char {Γ Δ : List SigmaB0Form} (a c : SigmaB0Form)
    (ha : a.isArithAtom = true) (hc : c.isArithAtom = true)
    (himp : ∀ ρ L, satArithAtomP ρ L a → satArithAtomP ρ L c)
    (hIn : a ∈ Γ) (hOut : c ∈ Δ) : V0ExtProof Γ Δ :=
  v0Arith1 a c ha hc himp hIn hOut

private def v0Arith2Char {Γ Δ : List SigmaB0Form} (a b c : SigmaB0Form)
    (ha : a.isArithAtom = true) (hb : b.isArithAtom = true) (hc : c.isArithAtom = true)
    (himp : ∀ ρ L, satArithAtomP ρ L a → satArithAtomP ρ L b → satArithAtomP ρ L c)
    (hA : a ∈ Γ) (hB : b ∈ Γ) (hC : c ∈ Δ) : V0ExtProof Γ Δ :=
  v0Arith2 a b c ha hb hc himp hA hB hC

private def v0ArithBot2Char {Γ Δ : List SigmaB0Form} (a b : SigmaB0Form)
    (ha : a.isArithAtom = true) (hb : b.isArithAtom = true)
    (hbot : ∀ ρ L, satArithAtomP ρ L a → satArithAtomP ρ L b → False)
    (hA : a ∈ Γ) (hB : b ∈ Γ) : V0ExtProof Γ Δ :=
  v0ArithBot2 a b ha hb hbot hA hB

/-! ## Section 1: Generic Packed `(E, W, out)` Builders for `VL` and `VNL` -/

/-- Packed witness bit length `a² + (a + 1) * a + 1` storing the `a²`-bit graph `E`, the
`(a + 1) * a`-bit `PATH`/`CONN` table `W`, and the final output bit. -/
def packTriLenTerm (aTerm : NumTerm) : NumTerm :=
  .add (.add (.mul aTerm aTerm) (pathLenTerm aTerm aTerm)) .one

/-- Output bit index `a² + (a + 1) * a` inside a packed `(E, W, out)` witness string. -/
def packTriOutIdx (aTerm : NumTerm) : NumTerm :=
  .add (.mul aTerm aTerm) (pathLenTerm aTerm aTerm)

/-- Comprehension predicate packing `E` on `[0, eLen)`, `W` on `[eLen, eLen + wLen)`, and
`outF` at `eLen + wLen`. -/
def packTriPsi (E W : Nat) (eLen wLen : NumTerm) (outF : SigmaB0Form) (idxT : NumTerm) :
    SigmaB0Form :=
  let jV := max (max eLen.maxVar wLen.maxVar) (max outF.maxVar idxT.maxVar) + 1
  .or (.and (.lt idxT eLen) (.mem idxT E))
    (.or (.and (.le eLen idxT) (.and (.lt idxT (.add eLen wLen))
          (.bEx jV wLen (.and (.eq idxT (.add eLen (.var jV))) (.mem (.var jV) W)))))
      (.and (.eq idxT (.add eLen wLen)) outF))

/-- `packTriPsi` preserves absence of string variable `Z`. -/
theorem packTriPsi_hasStrVar (E W Z : Nat) (eLen wLen : NumTerm) (outF : SigmaB0Form)
    (idxT : NumTerm) (hZE : Z ≠ E) (hZW : Z ≠ W)
    (he : eLen.hasStrVar Z = false) (hw : wLen.hasStrVar Z = false)
    (ho : outF.hasStrVar Z = false) (hi : idxT.hasStrVar Z = false) :
    (packTriPsi E W eLen wLen outF idxT).hasStrVar Z = false := by
  dsimp only [packTriPsi, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  simp [he, hw, ho, hi, Ne.symm hZE, Ne.symm hZW]

/-- Comprehension axiom form for packed witness string `Y`. -/
def packTriCompForm (E W Y : Nat) (eLen wLen : NumTerm) (outF : SigmaB0Form) (kV : Nat) :
    SigmaB0Form :=
  .bAll kV (.add (.add eLen wLen) .one)
    (.iff (.mem (.var kV) Y) (packTriPsi E W eLen wLen outF (.var kV)))

private theorem sameShape_packTriPsi_inst (E W : Nat) (eLen wLen : NumTerm) (outF : SigmaB0Form)
    (kV : Nat) (tT : NumTerm)
    (he : eLen.maxVar < kV) (hw : wLen.maxVar < kV) (ho : outF.maxVar < kV) :
    SameArithShapeEnv [] (updateEnv NumTerm.var kV tT) NumTerm.var
      (packTriPsi E W eLen wLen outF (.var kV))
      (packTriPsi E W eLen wLen outF tT) := by
  let jV := max (max eLen.maxVar wLen.maxVar) (max outF.maxVar kV) + 1
  let j2 := max (max eLen.maxVar wLen.maxVar) (max outF.maxVar tT.maxVar) + 1
  have heEq : ∀ ρ L, evalSub (updateEnv NumTerm.var kV tT) ρ L eLen = eLen.evalLen ρ L :=
    fun ρ L => evalSub_upd_fresh kV he tT ρ L
  have hwEq : ∀ ρ L, evalSub (updateEnv NumTerm.var kV tT) ρ L wLen = wLen.evalLen ρ L :=
    fun ρ L => evalSub_upd_fresh kV hw tT ρ L
  dsimp only [packTriPsi]
  refine ⟨⟨fun ρ L _ => by
      show (updateEnv NumTerm.var kV tT kV).evalLen ρ L < evalSub (updateEnv NumTerm.var kV tT) ρ L eLen ↔ _
      rw [updateEnv_same, heEq]; rfl,
    ⟨rfl, fun ρ L _ => by simp [evalSub, NumTerm.evalLen, updateEnv_same]⟩⟩,
    ⟨⟨fun ρ L _ => by
        show evalSub (updateEnv NumTerm.var kV tT) ρ L eLen ≤ (updateEnv NumTerm.var kV tT kV).evalLen ρ L ↔ _
        rw [updateEnv_same, heEq]; rfl,
      ⟨fun ρ L _ => by
          show (updateEnv NumTerm.var kV tT kV).evalLen ρ L <
              evalSub (updateEnv NumTerm.var kV tT) ρ L eLen + evalSub (updateEnv NumTerm.var kV tT) ρ L wLen ↔ _
          rw [updateEnv_same, heEq, hwEq]; rfl,
        ⟨fun ρ L _ => hwEq ρ L, fun sj =>
          ⟨fun ρ L _ => by
            have he2 : evalSub (updateEnv (updateEnv NumTerm.var kV tT) jV sj) ρ L eLen =
                evalSub (updateEnv NumTerm.var j2 sj) ρ L eLen :=
              evalSub_congr_maxVar _ _ ρ L eLen fun y hy => by
                rw [updateEnv_ne _ _ (by dsimp [jV]; omega), updateEnv_ne _ _ (by omega),
                    updateEnv_ne _ _ (by dsimp [j2]; omega)]
            have ht2 : evalSub (updateEnv NumTerm.var j2 sj) ρ L tT = tT.evalLen ρ L :=
              evalSub_upd_fresh j2 (by dsimp [j2]; omega) sj ρ L
            show (updateEnv (updateEnv NumTerm.var kV tT) jV sj kV).evalLen ρ L =
                evalSub (updateEnv (updateEnv NumTerm.var kV tT) jV sj) ρ L eLen +
                (updateEnv (updateEnv NumTerm.var kV tT) jV sj jV).evalLen ρ L ↔
              evalSub (updateEnv NumTerm.var j2 sj) ρ L tT =
                evalSub (updateEnv NumTerm.var j2 sj) ρ L eLen +
                (updateEnv NumTerm.var j2 sj j2).evalLen ρ L
            rw [updateEnv_ne _ _ (by dsimp [jV]; omega), updateEnv_same, updateEnv_same,
                updateEnv_same, he2, ht2],
          ⟨rfl, fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv_same]⟩⟩⟩⟩⟩,
     ⟨fun ρ L _ => by
        show (updateEnv NumTerm.var kV tT kV).evalLen ρ L =
            evalSub (updateEnv NumTerm.var kV tT) ρ L eLen + evalSub (updateEnv NumTerm.var kV tT) ρ L wLen ↔ _
        rw [updateEnv_same, heEq, hwEq]; rfl,
      sameArithShapeEnv_self [] outF _ _ fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by omega)]⟩⟩⟩

private def v0_packTri_inst (E W Y : Nat) (eLen wLen : NumTerm) (outF : SigmaB0Form)
    (kV : Nat) (tT : NumTerm)
    (he : eLen.maxVar < kV) (hw : wLen.maxVar < kV) (ho : outF.maxVar < kV) :
    V0ExtProof [packTriCompForm E W Y eLen wLen outF kV, .lt tT (.add (.add eLen wLen) .one)]
      [.iff (.mem tT Y) (packTriPsi E W eLen wLen outF tT)] := by
  dsimp only [packTriCompForm]
  exact v0BAllUse kV (.add (.add eLen wLen) .one) tT _
    (.iff (.mem tT Y) (packTriPsi E W eLen wLen outF tT))
    (sameArithShapeEnv_iff
      ⟨rfl, fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv_same]⟩
      (sameShape_packTriPsi_inst E W eLen wLen outF kV tT he hw ho))
    (v0W (.ax (.lt tT (.add (.add eLen wLen) .one))) (by v0m) (by v0m))
    (v0W (.ax (.iff (.mem tT Y) (packTriPsi E W eLen wLen outF tT))) (by v0m) (by v0m))

private def v0_packTri_lo (E W Y : Nat) (eLen wLen : NumTerm) (outF : SigmaB0Form)
    (kV : Nat) (tT : NumTerm)
    (he : eLen.maxVar < kV) (hw : wLen.maxVar < kV) (ho : outF.maxVar < kV) :
    V0ExtProof [packTriCompForm E W Y eLen wLen outF kV, .lt tT eLen]
      [.iff (.mem tT Y) (.mem tT E)] := by
  refine v0Cut1 (.lt tT (.add (.add eLen wLen) .one))
    (v0Arith1Char (.lt tT eLen) (.lt tT (.add (.add eLen wLen) .one)) rfl rfl
      (fun _ _ h => by dsimp only [satArithAtomP, NumTerm.evalLen] at h ⊢; omega) (by v0m) (by v0m)) ?_
  refine v0CutW (.iff (.mem tT Y) (packTriPsi E W eLen wLen outF tT))
    (v0_packTri_inst E W Y eLen wLen outF kV tT he hw ho) (by v0m) ?_
  have hEq : V0ExtProof [.lt tT eLen] [.iff (packTriPsi E W eLen wLen outF tT) (.mem tT E)] := by
    dsimp only [packTriPsi]
    refine v0IffR _ _ ?_ ?_
    · refine .orL _ _ (v0AndL _ _ (v0W (.ax (.mem tT E)) (by v0m) (by v0m)))
        (.orL _ _ (v0AndL _ _ (v0ArithBot2Char (.lt tT eLen) (.le eLen tT) rfl rfl
            (fun _ _ h1 h2 => by dsimp only [satArithAtomP] at h1 h2; omega) (by v0m) (by v0m)))
          (v0AndL _ _ (v0ArithBot2Char (.lt tT eLen) (.eq tT (.add eLen wLen)) rfl rfl
            (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
            (by v0m) (by v0m))))
    · exact .orR₁ _ _ (.andR _ _ (v0W (.ax (.lt tT eLen)) (by v0m) (by v0m))
        (v0W (.ax (.mem tT E)) (by v0m) (by v0m)))
  refine v0CutW (.iff (packTriPsi E W eLen wLen outF tT) (.mem tT E)) hEq (by v0m) ?_
  exact v0W (buildV0ExtTT (v0EnvOf [.mem tT Y, packTriPsi E W eLen wLen outF tT, .mem tT E]) 3
    [.iff (.atom 0) (.atom 1), .iff (.atom 1) (.atom 2)] [.iff (.atom 0) (.atom 2)] rfl)
    (by v0m) (by v0m)

private def v0_packTri_hi (E W Y : Nat) (eLen wLen : NumTerm) (outF : SigmaB0Form)
    (kV : Nat) (jT : NumTerm)
    (he : eLen.maxVar < kV) (hw : wLen.maxVar < kV) (ho : outF.maxVar < kV) :
    V0ExtProof [packTriCompForm E W Y eLen wLen outF kV, .lt jT wLen]
      [.iff (.mem (.add eLen jT) Y) (.mem jT W)] := by
  let idx := NumTerm.add eLen jT
  refine v0Cut1 (.lt idx (.add (.add eLen wLen) .one))
    (v0Arith1Char (.lt jT wLen) (.lt idx (.add (.add eLen wLen) .one)) rfl rfl
      (fun _ _ h => by dsimp only [satArithAtomP, idx, NumTerm.evalLen] at h ⊢; omega)
      (by v0m) (by v0m)) ?_
  refine v0CutW (.iff (.mem idx Y) (packTriPsi E W eLen wLen outF idx))
    (v0_packTri_inst E W Y eLen wLen outF kV idx he hw ho) (by v0m) ?_
  have hEq : V0ExtProof [.lt jT wLen] [.iff (packTriPsi E W eLen wLen outF idx) (.mem jT W)] := by
    let jV := max (max eLen.maxVar wLen.maxVar) (max outF.maxVar idx.maxVar) + 1
    dsimp only [packTriPsi]
    refine v0IffR _ _ ?_ ?_
    · refine .orL _ _
        (v0AndL _ _ (v0ArithBot2Char (.lt idx eLen) (.lt jT wLen) rfl rfl
          (fun _ _ h1 _ => by dsimp only [satArithAtomP, idx, NumTerm.evalLen] at h1; omega)
          (by v0m) (by v0m)))
        (.orL _ _
          (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ ?_))))
          (v0AndL _ _ (v0ArithBot2Char (.eq idx (.add eLen wLen)) (.lt jT wLen) rfl rfl
            (fun _ _ h1 h2 => by dsimp only [satArithAtomP, idx, NumTerm.evalLen] at h1 h2; omega)
            (by v0m) (by v0m))))
      refine v0BExElimBndChar jV wLen _ jV
        (fun z => .and (.eq idx (.add eLen (.var z))) (.mem (.var z) W))
        (fun z _ => ⟨fun ρ L _ => by
            have h1 := evalSub_upd_fresh jV (t := idx) (by dsimp [jV]; omega) (.var z) ρ L
            have h2 := evalSub_upd_fresh jV (t := eLen) (by dsimp [jV]; omega) (.var z) ρ L
            show evalSub (updateEnv NumTerm.var jV (.var z)) ρ L idx =
                evalSub (updateEnv NumTerm.var jV (.var z)) ρ L eLen +
                (updateEnv NumTerm.var jV (.var z) jV).evalLen ρ L ↔ _
            rw [h1, h2, updateEnv_same]; rfl,
          ⟨rfl, fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl⟩⟩)
        fun z _ => v0SwapL _ _ (v0AndL _ _ ?_)
      refine v0Cut1 (.eq (.var z) jT)
        (v0Arith1Char (.eq idx (.add eLen (.var z))) (.eq (.var z) jT) rfl rfl
          (fun _ _ h => by dsimp only [satArithAtomP, idx, NumTerm.evalLen] at h ⊢; omega)
          (by v0m) (by v0m)) ?_
      refine v0CutW (.iff (.mem (.var z) W) (.mem jT W)) (v0MemCongChar (.var z) jT W) (by v0m) ?_
      exact v0W (buildV0ExtTT (v0EnvOf [.mem (.var z) W, .mem jT W]) 2
        [.iff (.atom 0) (.atom 1), .atom 0] [.atom 1] rfl) (by v0m) (by v0m)
    · refine .orR₂ _ _ (.orR₁ _ _ (.andR _ _
        (v0WL (v0ArithTrueChar (.le eLen idx) rfl fun _ _ => by
          dsimp only [satArithAtomP, idx, NumTerm.evalLen]; omega) v0MemNil)
        (.andR _ _
          (v0Arith1Char (.lt jT wLen) (.lt idx (.add eLen wLen)) rfl rfl
            (fun _ _ h => by dsimp only [satArithAtomP, idx, NumTerm.evalLen] at h ⊢; omega)
            (by v0m) (by v0m))
          (v0BExWit jV wLen jT _ (.and (.eq idx (.add eLen jT)) (.mem jT W))
            ⟨fun ρ L _ => by
              have h1 := evalSub_upd_fresh jV (t := idx) (by dsimp [jV]; omega) jT ρ L
              have h2 := evalSub_upd_fresh jV (t := eLen) (by dsimp [jV]; omega) jT ρ L
              show evalSub (updateEnv NumTerm.var jV jT) ρ L idx =
                  evalSub (updateEnv NumTerm.var jV jT) ρ L eLen +
                  (updateEnv NumTerm.var jV jT jV).evalLen ρ L ↔ _
              rw [h1, h2, updateEnv_same]; rfl,
             ⟨rfl, fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]⟩⟩
            (v0W (.ax (.lt jT wLen)) (by v0m) (by v0m))
            (.andR _ _
              (v0WL (v0ArithTrueChar (.eq idx (.add eLen jT)) rfl fun _ _ => rfl) v0MemNil)
              (v0W (.ax (.mem jT W)) (by v0m) (by v0m)))))))
  refine v0CutW (.iff (packTriPsi E W eLen wLen outF idx) (.mem jT W)) hEq (by v0m) ?_
  exact v0W (buildV0ExtTT (v0EnvOf [.mem idx Y, packTriPsi E W eLen wLen outF idx, .mem jT W]) 3
    [.iff (.atom 0) (.atom 1), .iff (.atom 1) (.atom 2)] [.iff (.atom 0) (.atom 2)] rfl)
    (by v0m) (by v0m)

private def v0_packTri_out (E W Y : Nat) (eLen wLen : NumTerm) (outF : SigmaB0Form)
    (kV : Nat) (he : eLen.maxVar < kV) (hw : wLen.maxVar < kV) (ho : outF.maxVar < kV) :
    V0ExtProof [packTriCompForm E W Y eLen wLen outF kV]
      [.iff (.mem (.add eLen wLen) Y) outF] := by
  let idx := NumTerm.add eLen wLen
  refine v0Cut1 (.lt idx (.add idx .one))
    (v0WL (v0ArithTrueChar (.lt idx (.add idx .one)) rfl fun _ _ => by
      dsimp only [satArithAtomP, NumTerm.evalLen]; omega) v0MemNil) ?_
  refine v0CutW (.iff (.mem idx Y) (packTriPsi E W eLen wLen outF idx))
    (v0_packTri_inst E W Y eLen wLen outF kV idx he hw ho) (by v0m) ?_
  have hEq : V0ExtProof [] [.iff (packTriPsi E W eLen wLen outF idx) outF] := by
    dsimp only [packTriPsi]
    refine v0IffR _ _ ?_ ?_
    · refine .orL _ _
        (v0AndL _ _ (v0ArithBot2Char (.lt idx eLen) (.lt idx eLen) rfl rfl
          (fun _ _ h1 _ => by dsimp only [satArithAtomP, idx, NumTerm.evalLen] at h1; omega)
          (by v0m) (by v0m)))
        (.orL _ _
          (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ (v0ArithBot2Char (.lt idx idx) (.lt idx idx) rfl rfl
            (fun _ _ h1 _ => by dsimp only [satArithAtomP] at h1; omega) (by v0m) (by v0m)))))
          (v0AndL _ _ (v0W (.ax outF) (by v0m) (by v0m))))
    · exact .orR₂ _ _ (.orR₂ _ _ (.andR _ _
        (v0WL (v0ArithTrueChar (.eq idx idx) rfl fun _ _ => rfl) v0MemNil)
        (v0W (.ax outF) (by v0m) (by v0m))))
  refine v0CutW (.iff (packTriPsi E W eLen wLen outF idx) outF) hEq v0MemNil ?_
  exact v0W (buildV0ExtTT (v0EnvOf [.mem idx Y, packTriPsi E W eLen wLen outF idx, outF]) 3
    [.iff (.atom 0) (.atom 1), .iff (.atom 1) (.atom 2)] [.iff (.atom 0) (.atom 2)] rfl)
    (by v0m) (by v0m)

/-- Shifted `PATH` witness formula inside packed string `Y` (`E` on `[0, a²)`, `P` on
`[a², a² + (a + 1) * a)`). -/
def pathFormShifted (Y : Nat) (aTerm : NumTerm) : SigmaB0Form :=
  let eLen := NumTerm.mul aTerm aTerm
  let t := aTerm.maxVar + 1
  let v := t + 1
  let u := v + 1
  .and
    (.bAll v aTerm (.iff (.mem (.add eLen (.var v)) Y) (.eq (.var v) .zero)))
    (.bAll t aTerm (.bAll v aTerm
      (.iff (.mem (.add eLen (.add (.mul (.add (.var t) .one) aTerm) (.var v))) Y)
        (.bEx u aTerm
          (.and (.mem (.add eLen (.add (.mul (.var t) aTerm) (.var u))) Y)
            (detEdgeForm Y aTerm (.var u) (.var v)))))))

/-- Shifted `CONN` witness formula inside packed string `Y` (`E` on `[0, a²)`, `R` on
`[a², a² + (a + 1) * a)`). -/
def connFormShifted (Y : Nat) (aTerm : NumTerm) : SigmaB0Form :=
  let eLen := NumTerm.mul aTerm aTerm
  let d := aTerm.maxVar + 1
  let v := d + 1
  let u := v + 1
  .and
    (.bAll v aTerm (.iff (.mem (.add eLen (.var v)) Y) (.eq (.var v) .zero)))
    (.bAll d aTerm (.bAll v aTerm
      (.iff (.mem (.add eLen (.add (.mul (.add (.var d) .one) aTerm) (.var v))) Y)
        (.or (.mem (.add eLen (.add (.mul (.var d) aTerm) (.var v))) Y)
          (.bEx u aTerm
            (.and (.mem (.add eLen (.add (.mul (.var d) aTerm) (.var u))) Y)
              (.mem (.add (.mul (.var u) aTerm) (.var v)) Y)))))))

/-- `pathFormShifted` preserves absence of string variable `Z ≠ Y` absent from `aTerm`. -/
theorem pathFormShifted_hasStrVar (Y Z : Nat) (aTerm : NumTerm) (hZY : Z ≠ Y)
    (hZa : aTerm.hasStrVar Z = false) : (pathFormShifted Y aTerm).hasStrVar Z = false := by
  dsimp only [pathFormShifted, detEdgeForm, SigmaB0Form.iff, SigmaB0Form.imp,
    SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  simp [hZa, Ne.symm hZY]

/-- `connFormShifted` preserves absence of string variable `Z ≠ Y` absent from `aTerm`. -/
theorem connFormShifted_hasStrVar (Y Z : Nat) (aTerm : NumTerm) (hZY : Z ≠ Y)
    (hZa : aTerm.hasStrVar Z = false) : (connFormShifted Y aTerm).hasStrVar Z = false := by
  dsimp only [connFormShifted, SigmaB0Form.iff, SigmaB0Form.imp,
    SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  simp [hZa, Ne.symm hZY]

/-- Renaming string variable `Y ↦ Z` in `pathFormShifted`. -/
theorem sigmaB0RenameStr_pathFormShifted (Y Z : Nat) (aTerm : NumTerm)
    (hYa : aTerm.hasStrVar Y = false) :
    sigmaB0RenameStr Y Z (pathFormShifted Y aTerm) = pathFormShifted Z aTerm := by
  have h1 := numTermRenameStr_unused Y Z aTerm hYa
  dsimp only [pathFormShifted, detEdgeForm, SigmaB0Form.iff, SigmaB0Form.imp,
    sigmaB0RenameStr, numTermRenameStr]
  simp [h1]

/-- Renaming string variable `Y ↦ Z` in `connFormShifted`. -/
theorem sigmaB0RenameStr_connFormShifted (Y Z : Nat) (aTerm : NumTerm)
    (hYa : aTerm.hasStrVar Y = false) :
    sigmaB0RenameStr Y Z (connFormShifted Y aTerm) = connFormShifted Z aTerm := by
  have h1 := numTermRenameStr_unused Y Z aTerm hYa
  dsimp only [connFormShifted, SigmaB0Form.iff, SigmaB0Form.imp,
    sigmaB0RenameStr, numTermRenameStr]
  simp [h1]

private theorem v0_mul_add_lt_char (t v a b : Nat) (ht : t < b) (hv : v < a) :
    t * a + v < b * a := by
  have h1 : (t + 1) * a ≤ b * a := Nat.mul_le_mul_right a ht
  rw [Nat.add_mul, Nat.one_mul] at h1; omega

private def v0_transfer_detEdge (E W Y : Nat) (aTerm : NumTerm) (outF : SigmaB0Form)
    (kV u0 v0 : Nat) (ha : aTerm.maxVar = 0) (ho : outF.maxVar < kV) :
    V0ExtProof [packTriCompForm E W Y (.mul aTerm aTerm) (pathLenTerm aTerm aTerm) outF kV,
      .lt (.var u0) aTerm, .lt (.var v0) aTerm]
      [.iff (detEdgeForm E aTerm (.var u0) (.var v0))
            (detEdgeForm Y aTerm (.var u0) (.var v0))] := by
  have he : (NumTerm.mul aTerm aTerm).maxVar < kV := by
    dsimp only [NumTerm.maxVar]; omega
  have hw : (pathLenTerm aTerm aTerm).maxVar < kV := by
    dsimp only [pathLenTerm, NumTerm.maxVar]; omega
  let eLen := NumTerm.mul aTerm aTerm
  let wLen := pathLenTerm aTerm aTerm
  let wV := max aTerm.maxVar (max u0 v0) + 1
  have hEdgeIff : ∀ xT : NumTerm,
      V0ExtProof [packTriCompForm E W Y eLen wLen outF kV, .lt (.var u0) aTerm, .lt xT aTerm]
        [.iff (.mem (.add (.mul (.var u0) aTerm) xT) E)
              (.mem (.add (.mul (.var u0) aTerm) xT) Y)] := fun xT => by
    refine v0Cut1 (.lt (.add (.mul (.var u0) aTerm) xT) eLen)
      (v0Arith2Char (.lt (.var u0) aTerm) (.lt xT aTerm)
        (.lt (.add (.mul (.var u0) aTerm) xT) eLen) rfl rfl rfl
        (fun _ _ h1 h2 => by
          dsimp only [satArithAtomP, eLen, NumTerm.evalLen] at h1 h2 ⊢
          exact v0_mul_add_lt_char _ _ _ _ h1 h2) (by v0m) (by v0m) (by v0m)) ?_
    refine v0CutW (.iff (.mem (.add (.mul (.var u0) aTerm) xT) Y)
        (.mem (.add (.mul (.var u0) aTerm) xT) E))
      (v0_packTri_lo E W Y eLen wLen outF kV (.add (.mul (.var u0) aTerm) xT) he hw ho) (by v0m) ?_
    exact v0W (buildV0ExtTT (v0EnvOf [.mem (.add (.mul (.var u0) aTerm) xT) Y,
        .mem (.add (.mul (.var u0) aTerm) xT) E]) 2
      [.iff (.atom 0) (.atom 1)] [.iff (.atom 1) (.atom 0)] rfl) (by v0m) (by v0m)
  have hBAllIff : ∀ (bnd : NumTerm) (hbnd : bnd.maxVar ≤ max u0 v0)
      (hle : V0ExtProof [.lt (.var v0) aTerm] [.le bnd aTerm]),
      V0ExtProof [packTriCompForm E W Y eLen wLen outF kV, .lt (.var u0) aTerm, .lt (.var v0) aTerm]
        [.iff (.bAll wV bnd (.neg (.mem (.add (.mul (.var u0) aTerm) (.var wV)) E)))
              (.bAll wV bnd (.neg (.mem (.add (.mul (.var u0) aTerm) (.var wV)) Y)))] :=
    fun bnd hbnd hle => by
      have hSide (S₁ S₂ : Nat)
          (hStep : ∀ z : Nat, V0ExtProof [packTriCompForm E W Y eLen wLen outF kV,
              .lt (.var u0) aTerm, .lt (.var z) aTerm]
            [.iff (.mem (.add (.mul (.var u0) aTerm) (.var z)) S₁)
                  (.mem (.add (.mul (.var u0) aTerm) (.var z)) S₂)]) :
          V0ExtProof [.bAll wV bnd (.neg (.mem (.add (.mul (.var u0) aTerm) (.var wV)) S₁)),
            packTriCompForm E W Y eLen wLen outF kV, .lt (.var u0) aTerm, .lt (.var v0) aTerm]
            [.bAll wV bnd (.neg (.mem (.add (.mul (.var u0) aTerm) (.var wV)) S₂))] := by
        refine v0BAllIntroBndChar wV bnd _ (max wV kV)
          (fun z => .neg (.mem (.add (.mul (.var u0) aTerm) (.var z)) S₂))
          (fun z _ => ⟨rfl, fun ρ L _ => by
            have ha1 := evalSub_upd_fresh wV (t := aTerm) (by dsimp [wV]; omega) (.var z) ρ L
            dsimp only [evalSub, NumTerm.evalLen] at ha1 ⊢
            rw [updateEnv_ne _ _ (by dsimp [wV]; omega), updateEnv_same, ha1]; rfl⟩)
          fun z _ => ?_
        refine v0CutW (.le bnd aTerm) hle (by v0m) ?_
        refine v0Cut1 (.lt (.var z) aTerm)
          (v0Arith2Char (.lt (.var z) bnd) (.le bnd aTerm) (.lt (.var z) aTerm) rfl rfl rfl
            (fun _ _ h1 h2 => by dsimp only [satArithAtomP] at h1 h2 ⊢; omega)
            (by v0m) (by v0m) (by v0m)) ?_
        refine v0CutW (.iff (.mem (.add (.mul (.var u0) aTerm) (.var z)) S₁)
            (.mem (.add (.mul (.var u0) aTerm) (.var z)) S₂)) (hStep z) (by v0m) ?_
        refine v0WL (Γ := [.bAll wV bnd (.neg (.mem (.add (.mul (.var u0) aTerm) (.var wV)) S₁)),
            .lt (.var z) bnd,
            .iff (.mem (.add (.mul (.var u0) aTerm) (.var z)) S₁)
                 (.mem (.add (.mul (.var u0) aTerm) (.var z)) S₂)]) ?_ (by v0m)
        refine v0BAllUse wV bnd (.var z) _
          (.neg (.mem (.add (.mul (.var u0) aTerm) (.var z)) S₁))
          ⟨rfl, fun ρ L _ => by
            have ha1 := evalSub_upd_fresh wV (t := aTerm) (by dsimp [wV]; omega) (.var z) ρ L
            dsimp only [evalSub, NumTerm.evalLen] at ha1 ⊢
            rw [updateEnv_ne _ _ (by dsimp [wV]; omega), updateEnv_same, ha1]; rfl⟩
          (v0W (.ax (.lt (.var z) bnd)) (by v0m) (by v0m)) ?_
        exact v0W (buildV0ExtTT (v0EnvOf [.mem (.add (.mul (.var u0) aTerm) (.var z)) S₁,
            .mem (.add (.mul (.var u0) aTerm) (.var z)) S₂]) 2
          [.neg (.atom 0), .iff (.atom 0) (.atom 1)] [.neg (.atom 1)] rfl) (by v0m) (by v0m)
      exact v0IffR _ _
        (hSide E Y fun z => hEdgeIff (.var z))
        (hSide Y E fun z => v0CutW _ (hEdgeIff (.var z)) (by v0m)
          (v0W (buildV0ExtTT (v0EnvOf [.mem (.add (.mul (.var u0) aTerm) (.var z)) E,
              .mem (.add (.mul (.var u0) aTerm) (.var z)) Y]) 2
            [.iff (.atom 0) (.atom 1)] [.iff (.atom 1) (.atom 0)] rfl) (by v0m) (by v0m)))
  have h1 := hEdgeIff (.var v0)
  have h2 := hBAllIff (.var v0) (by dsimp [NumTerm.maxVar]; omega)
    (v0Arith1Char (.lt (.var v0) aTerm) (.le (.var v0) aTerm) rfl rfl
      (fun _ _ h => by dsimp only [satArithAtomP] at h ⊢; omega) (by v0m) (by v0m))
  have h3 := hBAllIff aTerm (by omega)
    (v0WL (v0ArithTrueChar (.le aTerm aTerm) rfl fun _ _ => Nat.le_refl _) v0MemNil)
  dsimp only [detEdgeForm]
  refine v0CutW _ h1 (by v0m) (v0CutW _ h2 (by v0m) (v0CutW _ h3 (by v0m) ?_))
  exact v0W (buildV0ExtTT
    (v0EnvOf [.mem (.add (.mul (.var u0) aTerm) (.var v0)) E,
      .mem (.add (.mul (.var u0) aTerm) (.var v0)) Y,
      .bAll wV (.var v0) (.neg (.mem (.add (.mul (.var u0) aTerm) (.var wV)) E)),
      .bAll wV (.var v0) (.neg (.mem (.add (.mul (.var u0) aTerm) (.var wV)) Y)),
      .bAll wV aTerm (.neg (.mem (.add (.mul (.var u0) aTerm) (.var wV)) E)),
      .bAll wV aTerm (.neg (.mem (.add (.mul (.var u0) aTerm) (.var wV)) Y)),
      .eq (.var v0) (.var u0)]) 7
    [.iff (.atom 0) (.atom 1), .iff (.atom 2) (.atom 3), .iff (.atom 4) (.atom 5)]
    [.iff (.or (.and (.atom 0) (.atom 2)) (.and (.atom 4) (.atom 6)))
          (.or (.and (.atom 1) (.atom 3)) (.and (.atom 5) (.atom 6)))] rfl)
    (by v0m) (by v0m)

private theorem sameShape_detEdgeForm_gen (S : Nat) (aTerm : NumTerm) (u₁ v₁ u₂ v₂ : Nat)
    (s₁ s₂ : Nat → NumTerm)
    (ha : ∀ y ≤ aTerm.maxVar, s₁ y = s₂ y)
    (hu : s₁ u₁ = s₂ u₂) (hv : s₁ v₁ = s₂ v₂) :
    SameArithShapeEnv [] s₁ s₂
      (detEdgeForm S aTerm (.var u₁) (.var v₁))
      (detEdgeForm S aTerm (.var u₂) (.var v₂)) := by
  dsimp only [detEdgeForm]
  let w1 := max aTerm.maxVar (max u₁ v₁) + 1
  let w2 := max aTerm.maxVar (max u₂ v₂) + 1
  have haE : ∀ ρ L, evalSub s₁ ρ L aTerm = evalSub s₂ ρ L aTerm := fun ρ L =>
    evalSub_congr_maxVar s₁ s₂ ρ L aTerm fun y hy => by rw [ha y hy]
  refine ⟨⟨⟨rfl, fun ρ L _ => by
      show (s₁ u₁).evalLen ρ L * evalSub s₁ ρ L aTerm + (s₁ v₁).evalLen ρ L =
        (s₂ u₂).evalLen ρ L * evalSub s₂ ρ L aTerm + (s₂ v₂).evalLen ρ L
      rw [haE, hu, hv]⟩,
    ⟨fun _ _ _ => by show (s₁ v₁).evalLen _ _ = (s₂ v₂).evalLen _ _; rw [hv],
     fun sw => ⟨rfl, fun ρ L _ => by
      have ha2 := evalSub_congr_maxVar (updateEnv s₁ w1 sw) (updateEnv s₂ w2 sw) ρ L aTerm
        fun y hy => by rw [updateEnv_ne _ _ (by dsimp [w1]; omega),
          updateEnv_ne _ _ (by dsimp [w2]; omega), ha y hy]
      show (updateEnv s₁ w1 sw u₁).evalLen ρ L * evalSub (updateEnv s₁ w1 sw) ρ L aTerm +
          (updateEnv s₁ w1 sw w1).evalLen ρ L =
        (updateEnv s₂ w2 sw u₂).evalLen ρ L * evalSub (updateEnv s₂ w2 sw) ρ L aTerm +
          (updateEnv s₂ w2 sw w2).evalLen ρ L
      rw [ha2, updateEnv_ne _ _ (by dsimp [w1]; omega), updateEnv_same,
          updateEnv_ne _ _ (by dsimp [w2]; omega), updateEnv_same, hu]⟩⟩⟩,
    ⟨⟨fun ρ L _ => haE ρ L, fun sw => ⟨rfl, fun ρ L _ => by
      have ha2 := evalSub_congr_maxVar (updateEnv s₁ w1 sw) (updateEnv s₂ w2 sw) ρ L aTerm
        fun y hy => by rw [updateEnv_ne _ _ (by dsimp [w1]; omega),
          updateEnv_ne _ _ (by dsimp [w2]; omega), ha y hy]
      show (updateEnv s₁ w1 sw u₁).evalLen ρ L * evalSub (updateEnv s₁ w1 sw) ρ L aTerm +
          (updateEnv s₁ w1 sw w1).evalLen ρ L =
        (updateEnv s₂ w2 sw u₂).evalLen ρ L * evalSub (updateEnv s₂ w2 sw) ρ L aTerm +
          (updateEnv s₂ w2 sw w2).evalLen ρ L
      rw [ha2, updateEnv_ne _ _ (by dsimp [w1]; omega), updateEnv_same,
          updateEnv_ne _ _ (by dsimp [w2]; omega), updateEnv_same, hu]⟩⟩,
     fun _ _ _ => by
       show (s₁ v₁).evalLen _ _ = (s₁ u₁).evalLen _ _ ↔
         (s₂ v₂).evalLen _ _ = (s₂ u₂).evalLen _ _
       rw [hu, hv]⟩⟩

private def v0_transfer_pathForm (E W Y : Nat) (aTerm : NumTerm) (outF : SigmaB0Form)
    (kV : Nat) (ha : aTerm.maxVar = 0) (ho : outF.maxVar < kV) :
    V0ExtProof [packTriCompForm E W Y (.mul aTerm aTerm) (pathLenTerm aTerm aTerm) outF kV,
      pathForm E W aTerm aTerm]
      [pathFormShifted Y aTerm] := by
  let eLen := NumTerm.mul aTerm aTerm
  let wLen := pathLenTerm aTerm aTerm
  have he : eLen.maxVar < kV := by dsimp only [eLen, NumTerm.maxVar]; omega
  have hw : wLen.maxVar < kV := by dsimp only [wLen, pathLenTerm, NumTerm.maxVar]; omega
  have h1m : (max aTerm.maxVar aTerm.maxVar) = 0 := by omega
  let tV := aTerm.maxVar + 1; let vV := tV + 1; let uV := vV + 1
  dsimp only [pathForm, pathFormShifted]
  refine v0SwapL _ _ (v0AndL _ _ (.andR _ _ ?_ ?_))
  · -- Base row `t = 0`: `∀ v < a, Y[eLen + v] ↔ v = 0`
    refine v0BAllIntroBndChar vV aTerm _ (max uV kV)
      (fun v0 => .iff (.mem (.add eLen (.var v0)) Y) (.eq (.var v0) .zero))
      (fun v0 _ => sameArithShapeEnv_iff
        ⟨rfl, fun ρ L _ => by
          have he1 := evalSub_upd_fresh vV (t := eLen) (by dsimp [eLen, vV, tV, NumTerm.maxVar]; omega) (.var v0) ρ L
          show evalSub (updateEnv NumTerm.var vV (.var v0)) ρ L eLen +
              (updateEnv NumTerm.var vV (.var v0) vV).evalLen ρ L = _
          rw [he1, updateEnv_same]; rfl⟩
        (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl))
      fun v0 _ => ?_
    refine v0Cut1 (.lt (.var v0) wLen)
      (v0Arith1Char (.lt (.var v0) aTerm) (.lt (.var v0) wLen) rfl rfl
        (fun ρ L h => by
          dsimp only [satArithAtomP, wLen, pathLenTerm, NumTerm.evalLen] at h ⊢
          rw [Nat.add_mul, Nat.one_mul]; omega) (by v0m) (by v0m)) ?_
    refine v0CutW (.iff (.mem (.add eLen (.var v0)) Y) (.mem (.var v0) W))
      (v0_packTri_hi E W Y eLen wLen outF kV (.var v0) he hw ho) (by v0m) ?_
    refine v0WL (Γ := [.bAll (max aTerm.maxVar aTerm.maxVar + 1 + 1) aTerm
        (.iff (.mem (.var (max aTerm.maxVar aTerm.maxVar + 1 + 1)) W)
          (.eq (.var (max aTerm.maxVar aTerm.maxVar + 1 + 1)) .zero)),
        .lt (.var v0) aTerm, .iff (.mem (.add eLen (.var v0)) Y) (.mem (.var v0) W)]) ?_ (by v0m)
    refine v0BAllUse (max aTerm.maxVar aTerm.maxVar + 1 + 1) aTerm (.var v0) _
      (.iff (.mem (.var v0) W) (.eq (.var v0) .zero))
      (sameArithShapeEnv_iff
        ⟨rfl, fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv_same]⟩
        (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl))
      (v0W (.ax (.lt (.var v0) aTerm)) (by v0m) (by v0m)) ?_
    exact v0W (buildV0ExtTT (v0EnvOf [.mem (.add eLen (.var v0)) Y, .mem (.var v0) W, .eq (.var v0) .zero]) 3
      [.iff (.atom 0) (.atom 1), .iff (.atom 1) (.atom 2)] [.iff (.atom 0) (.atom 2)] rfl)
      (by v0m) (by v0m)
  · -- Step row `t -> t + 1`
    refine v0BAllIntroBndChar tV aTerm _ (max uV kV)
      (fun t0 => .bAll vV aTerm
        (.iff (.mem (.add eLen (.add (.mul (.add (.var t0) .one) aTerm) (.var vV))) Y)
          (.bEx uV aTerm (.and (.mem (.add eLen (.add (.mul (.var t0) aTerm) (.var uV))) Y)
            (detEdgeForm Y aTerm (.var uV) (.var vV))))))
      (fun t0 ht0 => ⟨fun ρ L _ => evalSub_upd_fresh tV (by dsimp [tV]; omega) (.var t0) ρ L,
        fun sv => sameArithShapeEnv_iff
          ⟨rfl, fun ρ L _ => by
            have ha1 := evalSub_congr_maxVar (updateEnv (updateEnv NumTerm.var tV (.var t0)) vV sv)
              (updateEnv NumTerm.var vV sv) ρ L aTerm fun y hy => by
              rw [updateEnv_ne _ _ (by dsimp [vV, tV]; omega), updateEnv_ne _ _ (by dsimp [tV]; omega),
                  updateEnv_ne _ _ (by dsimp [vV, tV]; omega)]
            show (evalSub _ ρ L aTerm * evalSub _ ρ L aTerm) +
                (((updateEnv (updateEnv NumTerm.var tV (.var t0)) vV sv tV).evalLen ρ L + 1) *
                  evalSub _ ρ L aTerm + (updateEnv (updateEnv NumTerm.var tV (.var t0)) vV sv vV).evalLen ρ L) =
                (evalSub _ ρ L aTerm * evalSub _ ρ L aTerm) +
                (((updateEnv NumTerm.var vV sv t0).evalLen ρ L + 1) *
                  evalSub _ ρ L aTerm + (updateEnv NumTerm.var vV sv vV).evalLen ρ L)
            rw [ha1, updateEnv_ne _ _ (by dsimp [vV, tV]; omega), updateEnv_same, updateEnv_same,
                updateEnv_ne _ _ (by dsimp [uV, vV, tV] at ht0 ⊢; omega), updateEnv_same]⟩
          ⟨fun ρ L _ => evalSub_congr_maxVar _ _ ρ L aTerm fun y hy => by
              rw [updateEnv_ne _ _ (by dsimp [vV, tV]; omega), updateEnv_ne _ _ (by dsimp [tV]; omega),
                  updateEnv_ne _ _ (by dsimp [vV, tV]; omega)],
           fun su => ⟨⟨rfl, fun ρ L _ => by
              have ha1 := evalSub_congr_maxVar
                (updateEnv (updateEnv (updateEnv NumTerm.var tV (.var t0)) vV sv) uV su)
                (updateEnv (updateEnv NumTerm.var vV sv) uV su) ρ L aTerm fun y hy => by
                rw [updateEnv_ne _ _ (by dsimp [uV, vV, tV]; omega),
                    updateEnv_ne _ _ (by dsimp [vV, tV]; omega),
                    updateEnv_ne _ _ (by dsimp [tV]; omega),
                    updateEnv_ne _ _ (by dsimp [uV, vV, tV]; omega),
                    updateEnv_ne _ _ (by dsimp [vV, tV]; omega)]
              show (evalSub _ ρ L aTerm * evalSub _ ρ L aTerm) +
                  ((updateEnv (updateEnv (updateEnv NumTerm.var tV (.var t0)) vV sv) uV su tV).evalLen ρ L *
                    evalSub _ ρ L aTerm +
                   (updateEnv (updateEnv (updateEnv NumTerm.var tV (.var t0)) vV sv) uV su uV).evalLen ρ L) =
                  (evalSub _ ρ L aTerm * evalSub _ ρ L aTerm) +
                  ((updateEnv (updateEnv NumTerm.var vV sv) uV su t0).evalLen ρ L *
                    evalSub _ ρ L aTerm +
                   (updateEnv (updateEnv NumTerm.var vV sv) uV su uV).evalLen ρ L)
              rw [ha1, updateEnv_ne _ _ (by dsimp [uV, vV, tV]; omega),
                  updateEnv_ne _ _ (by dsimp [vV, tV]; omega), updateEnv_same, updateEnv_same,
                  updateEnv_ne _ _ (by dsimp [uV, vV, tV] at ht0 ⊢; omega),
                  updateEnv_ne _ _ (by dsimp [uV, vV, tV] at ht0 ⊢; omega),
                  updateEnv_same]⟩,
            sameShape_detEdgeForm_gen Y aTerm uV vV uV vV _ _
              (fun y hy => by
                rw [updateEnv_ne _ _ (by dsimp [uV, vV, tV]; omega),
                    updateEnv_ne _ _ (by dsimp [vV, tV]; omega),
                    updateEnv_ne _ _ (by dsimp [tV]; omega),
                    updateEnv_ne _ _ (by dsimp [uV, vV, tV]; omega),
                    updateEnv_ne _ _ (by dsimp [vV, tV]; omega)])
              (by rw [updateEnv_same, updateEnv_same])
              (by rw [updateEnv_ne _ _ (by dsimp [uV, vV, tV]; omega), updateEnv_same,
                      updateEnv_ne _ _ (by dsimp [uV, vV, tV]; omega), updateEnv_same])⟩⟩⟩)
      fun t0 ht0 => ?_
    refine v0BAllIntroBndChar vV aTerm _ t0
      (fun v0 => .iff (.mem (.add eLen (.add (.mul (.add (.var t0) .one) aTerm) (.var v0))) Y)
        (.bEx uV aTerm (.and (.mem (.add eLen (.add (.mul (.var t0) aTerm) (.var uV))) Y)
          (detEdgeForm Y aTerm (.var uV) (.var v0)))))
      (fun v0 hv0 => sameArithShapeEnv_iff
        ⟨rfl, fun ρ L _ => by
          have ha1 := evalSub_upd_fresh vV (t := aTerm) (by dsimp [vV, tV]; omega) (.var v0) ρ L
          show (evalSub _ ρ L aTerm * evalSub _ ρ L aTerm) +
              (((updateEnv NumTerm.var vV (.var v0) t0).evalLen ρ L + 1) * evalSub _ ρ L aTerm +
               (updateEnv NumTerm.var vV (.var v0) vV).evalLen ρ L) = _
          rw [ha1, updateEnv_ne _ _ (by dsimp [uV, vV, tV] at ht0 ⊢; omega), updateEnv_same]; rfl⟩
        ⟨fun ρ L _ => evalSub_upd_fresh vV (by dsimp [vV, tV]; omega) (.var v0) ρ L,
         fun su => ⟨⟨rfl, fun ρ L _ => by
            have ha1 := evalSub_congr_maxVar (updateEnv (updateEnv NumTerm.var vV (.var v0)) uV su)
              (updateEnv NumTerm.var uV su) ρ L aTerm fun y hy => by
              rw [updateEnv_ne _ _ (by dsimp [uV, vV, tV]; omega),
                  updateEnv_ne _ _ (by dsimp [vV, tV]; omega),
                  updateEnv_ne _ _ (by dsimp [uV, vV, tV]; omega)]
            show (evalSub _ ρ L aTerm * evalSub _ ρ L aTerm) +
                ((updateEnv (updateEnv NumTerm.var vV (.var v0)) uV su t0).evalLen ρ L *
                  evalSub _ ρ L aTerm +
                 (updateEnv (updateEnv NumTerm.var vV (.var v0)) uV su uV).evalLen ρ L) =
                (evalSub _ ρ L aTerm * evalSub _ ρ L aTerm) +
                ((updateEnv NumTerm.var uV su t0).evalLen ρ L * evalSub _ ρ L aTerm +
                 (updateEnv NumTerm.var uV su uV).evalLen ρ L)
            rw [ha1, updateEnv_ne _ _ (by dsimp [uV, vV, tV] at ht0 ⊢; omega),
                updateEnv_ne _ _ (by dsimp [uV, vV, tV] at ht0 ⊢; omega), updateEnv_same,
                updateEnv_ne _ _ (by dsimp [uV, vV, tV] at ht0 ⊢; omega),
                updateEnv_same]⟩,
            sameShape_detEdgeForm_gen Y aTerm uV vV uV v0 _ _
              (fun y hy => by rw [updateEnv_ne _ _ (by dsimp [uV, vV, tV]; omega),
                updateEnv_ne _ _ (by dsimp [vV, tV]; omega), updateEnv_ne _ _ (by dsimp [uV, vV, tV]; omega)])
              (by rw [updateEnv_same, updateEnv_same])
              (by rw [updateEnv_ne _ _ (by dsimp [uV, vV, tV]; omega), updateEnv_same,
                updateEnv_ne _ _ (by dsimp [uV, vV, tV] at ht0 hv0 ⊢; omega)])⟩⟩)
      fun v0 hv0 => ?_
    -- Instantiate `pathForm` step at `(t0, v0)`
    let tP := max aTerm.maxVar aTerm.maxVar + 1
    let vP := tP + 1
    let uP := vP + 1
    have htEq : tP = tV := by dsimp [tP, tV]; omega
    have hvEq : vP = vV := by dsimp [vP, vV, tP, tV]; omega
    have huEq : uP = uV := by dsimp [uP, uV, vP, vV, tP, tV]; omega
    refine v0Cut1 (.lt (.add (.mul (.add (.var t0) .one) aTerm) (.var v0)) wLen)
      (v0Arith2Char (.lt (.var t0) aTerm) (.lt (.var v0) aTerm)
        (.lt (.add (.mul (.add (.var t0) .one) aTerm) (.var v0)) wLen) rfl rfl rfl
        (fun _ _ h1 h2 => by
          dsimp only [satArithAtomP, wLen, pathLenTerm, NumTerm.evalLen] at h1 h2 ⊢
          exact v0_mul_add_lt_char _ _ _ _ (by omega) h2) (by v0m) (by v0m) (by v0m)) ?_
    refine v0CutW (.iff (.mem (.add eLen (.add (.mul (.add (.var t0) .one) aTerm) (.var v0))) Y)
        (.mem (.add (.mul (.add (.var t0) .one) aTerm) (.var v0)) W))
      (v0_packTri_hi E W Y eLen wLen outF kV (.add (.mul (.add (.var t0) .one) aTerm) (.var v0)) he hw ho)
      (by v0m) ?_
    -- Instantiate `pathForm`'s step quantifier at `t0`, then `v0`
    have hStepW : V0ExtProof
        [.bAll tP aTerm (.bAll vP aTerm
          (.iff (.mem (.add (.mul (.add (.var tP) .one) aTerm) (.var vP)) W)
            (.bEx uP aTerm (.and (.mem (.add (.mul (.var tP) aTerm) (.var uP)) W)
              (detEdgeForm E aTerm (.var uP) (.var vP)))))),
         .lt (.var t0) aTerm, .lt (.var v0) aTerm]
        [.iff (.mem (.add (.mul (.add (.var t0) .one) aTerm) (.var v0)) W)
          (.bEx uP aTerm (.and (.mem (.add (.mul (.var t0) aTerm) (.var uP)) W)
            (detEdgeForm E aTerm (.var uP) (.var v0))))] := by
      refine v0BAllUse tP aTerm (.var t0) _
        (.bAll vP aTerm (.iff (.mem (.add (.mul (.add (.var t0) .one) aTerm) (.var vP)) W)
          (.bEx uP aTerm (.and (.mem (.add (.mul (.var t0) aTerm) (.var uP)) W)
            (detEdgeForm E aTerm (.var uP) (.var vP))))))
        ⟨fun ρ L _ => evalSub_upd_fresh tP (by dsimp [tP]; omega) (.var t0) ρ L,
         fun sv => sameArithShapeEnv_iff
           ⟨rfl, fun ρ L _ => by
             have ha1 := evalSub_congr_maxVar (updateEnv (updateEnv NumTerm.var tP (.var t0)) vP sv)
               (updateEnv NumTerm.var vP sv) ρ L aTerm fun y hy => by
               rw [updateEnv_ne _ _ (by dsimp [vP, tP]; omega), updateEnv_ne _ _ (by dsimp [tP]; omega),
                   updateEnv_ne _ _ (by dsimp [vP, tP]; omega)]
             show ((updateEnv (updateEnv NumTerm.var tP (.var t0)) vP sv tP).evalLen ρ L + 1) *
                 evalSub _ ρ L aTerm + (updateEnv (updateEnv NumTerm.var tP (.var t0)) vP sv vP).evalLen ρ L =
               ((updateEnv NumTerm.var vP sv t0).evalLen ρ L + 1) * evalSub _ ρ L aTerm +
                 (updateEnv NumTerm.var vP sv vP).evalLen ρ L
             rw [ha1, updateEnv_ne _ _ (by dsimp [vP, tP]; omega), updateEnv_same, updateEnv_same,
                 updateEnv_ne _ _ (by dsimp [vP, tP, uV, vV, tV] at ht0 ⊢; omega),
                 updateEnv_same]⟩
           ⟨fun ρ L _ => evalSub_congr_maxVar _ _ ρ L aTerm fun y hy => by
               rw [updateEnv_ne _ _ (by dsimp [vP, tP]; omega), updateEnv_ne _ _ (by dsimp [tP]; omega),
                   updateEnv_ne _ _ (by dsimp [vP, tP]; omega)],
            fun su => ⟨⟨rfl, fun ρ L _ => by
               have ha1 := evalSub_congr_maxVar
                 (updateEnv (updateEnv (updateEnv NumTerm.var tP (.var t0)) vP sv) uP su)
                 (updateEnv (updateEnv NumTerm.var vP sv) uP su) ρ L aTerm fun y hy => by
                 rw [updateEnv_ne _ _ (by dsimp [uP, vP, tP]; omega),
                     updateEnv_ne _ _ (by dsimp [vP, tP]; omega),
                     updateEnv_ne _ _ (by dsimp [tP]; omega),
                     updateEnv_ne _ _ (by dsimp [uP, vP, tP]; omega),
                     updateEnv_ne _ _ (by dsimp [vP, tP]; omega)]
               show (updateEnv (updateEnv (updateEnv NumTerm.var tP (.var t0)) vP sv) uP su tP).evalLen ρ L *
                   evalSub _ ρ L aTerm +
                 (updateEnv (updateEnv (updateEnv NumTerm.var tP (.var t0)) vP sv) uP su uP).evalLen ρ L =
                 (updateEnv (updateEnv NumTerm.var vP sv) uP su t0).evalLen ρ L * evalSub _ ρ L aTerm +
                 (updateEnv (updateEnv NumTerm.var vP sv) uP su uP).evalLen ρ L
               rw [ha1, updateEnv_ne _ _ (by dsimp [uP, vP, tP]; omega),
                   updateEnv_ne _ _ (by dsimp [vP, tP]; omega), updateEnv_same, updateEnv_same,
                   updateEnv_ne _ _ (by dsimp [uP, vP, tP, uV, vV, tV] at ht0 ⊢; omega),
                   updateEnv_ne _ _ (by dsimp [vP, tP, uV, vV, tV] at ht0 ⊢; omega),
                   updateEnv_same]⟩,
             sameShape_detEdgeForm_gen E aTerm uP vP uP vP _ _
               (fun y hy => by
                 rw [updateEnv_ne _ _ (by dsimp [uP, vP, tP]; omega),
                     updateEnv_ne _ _ (by dsimp [vP, tP]; omega),
                     updateEnv_ne _ _ (by dsimp [tP]; omega),
                     updateEnv_ne _ _ (by dsimp [uP, vP, tP]; omega),
                     updateEnv_ne _ _ (by dsimp [vP, tP]; omega)])
               (by rw [updateEnv_same, updateEnv_same])
               (by rw [updateEnv_ne _ _ (by dsimp [uP, vP, tP]; omega), updateEnv_same,
                       updateEnv_ne _ _ (by dsimp [uP, vP, tP]; omega), updateEnv_same])⟩⟩⟩
        (v0W (.ax (.lt (.var t0) aTerm)) (by v0m) (by v0m)) ?_
      refine v0BAllUse vP aTerm (.var v0) _
        (.iff (.mem (.add (.mul (.add (.var t0) .one) aTerm) (.var v0)) W)
          (.bEx uP aTerm (.and (.mem (.add (.mul (.var t0) aTerm) (.var uP)) W)
            (detEdgeForm E aTerm (.var uP) (.var v0)))))
        (sameArithShapeEnv_iff
          ⟨rfl, fun ρ L _ => by
            have ha1 := evalSub_upd_fresh vP (t := aTerm) (by dsimp [vP, tP]; omega) (.var v0) ρ L
            show ((updateEnv NumTerm.var vP (.var v0) t0).evalLen ρ L + 1) * evalSub _ ρ L aTerm +
                (updateEnv NumTerm.var vP (.var v0) vP).evalLen ρ L = _
            rw [ha1, updateEnv_ne _ _ (by dsimp [vP, tP, uV, vV, tV] at ht0 ⊢; omega), updateEnv_same]; rfl⟩
          ⟨fun ρ L _ => evalSub_upd_fresh vP (by dsimp [vP, tP]; omega) (.var v0) ρ L,
           fun su => ⟨⟨rfl, fun ρ L _ => by
              have ha1 := evalSub_congr_maxVar (updateEnv (updateEnv NumTerm.var vP (.var v0)) uP su)
                (updateEnv NumTerm.var uP su) ρ L aTerm fun y hy => by
                rw [updateEnv_ne _ _ (by dsimp [uP, vP, tP]; omega),
                    updateEnv_ne _ _ (by dsimp [vP, tP]; omega),
                    updateEnv_ne _ _ (by dsimp [uP, vP, tP]; omega)]
              show (updateEnv (updateEnv NumTerm.var vP (.var v0)) uP su t0).evalLen ρ L * evalSub _ ρ L aTerm +
                  (updateEnv (updateEnv NumTerm.var vP (.var v0)) uP su uP).evalLen ρ L =
                (updateEnv NumTerm.var uP su t0).evalLen ρ L * evalSub _ ρ L aTerm +
                  (updateEnv NumTerm.var uP su uP).evalLen ρ L
              rw [ha1, updateEnv_ne _ _ (by dsimp [uP, vP, tP, uV, vV, tV] at ht0 ⊢; omega),
                  updateEnv_ne _ _ (by dsimp [vP, tP, uV, vV, tV] at ht0 ⊢; omega), updateEnv_same,
                  updateEnv_ne _ _ (by dsimp [uP, vP, tP, uV, vV, tV] at ht0 ⊢; omega),
                  updateEnv_same]⟩,
              sameShape_detEdgeForm_gen E aTerm uP vP uP v0 _ _
                (fun y hy => by rw [updateEnv_ne _ _ (by dsimp [uP, vP, tP]; omega),
                  updateEnv_ne _ _ (by dsimp [vP, tP]; omega), updateEnv_ne _ _ (by dsimp [uP, vP, tP]; omega)])
                (by rw [updateEnv_same, updateEnv_same])
                (by rw [updateEnv_ne _ _ (by dsimp [uP, vP, tP]; omega), updateEnv_same,
                  updateEnv_ne _ _ (by dsimp [uP, vP, tP, uV, vV, tV] at ht0 hv0 ⊢; omega)])⟩⟩)
        (v0W (.ax (.lt (.var v0) aTerm)) (by v0m) (by v0m))
        (v0W (.ax (.iff (.mem (.add (.mul (.add (.var t0) .one) aTerm) (.var v0)) W)
          (.bEx uP aTerm (.and (.mem (.add (.mul (.var t0) aTerm) (.var uP)) W)
            (detEdgeForm E aTerm (.var uP) (.var v0)))))) (by v0m) (by v0m))
    refine v0CutW _ hStepW (by v0m) ?_
    -- Show the two `∃ u < a` RHS formulas are equivalent!
    have hExIff : V0ExtProof [packTriCompForm E W Y eLen wLen outF kV,
        .lt (.var t0) aTerm, .lt (.var v0) aTerm]
        [.iff (.bEx uP aTerm (.and (.mem (.add (.mul (.var t0) aTerm) (.var uP)) W)
            (detEdgeForm E aTerm (.var uP) (.var v0))))
          (.bEx uV aTerm (.and (.mem (.add eLen (.add (.mul (.var t0) aTerm) (.var uV))) Y)
            (detEdgeForm Y aTerm (.var uV) (.var v0))))] := by
      have hDetShape (S : Nat) (x : Nat) (u0 : Nat) (hxA : aTerm.maxVar < x) (hxv : x ≠ v0) :
          SameArithShapeEnv [] (updateEnv NumTerm.var x (.var u0)) NumTerm.var
            (detEdgeForm S aTerm (.var x) (.var v0))
            (detEdgeForm S aTerm (.var u0) (.var v0)) :=
        sameShape_detEdgeForm_gen S aTerm x v0 u0 v0 _ _
          (fun y hy => updateEnv_ne _ _ (by omega))
          (updateEnv_same _ _ _)
          (updateEnv_ne _ _ (Ne.symm hxv))
      have hMemShapeW (u0 : Nat) (hu0 : max uP (max t0 v0) < u0) :
          SameArithShapeEnv [] (updateEnv NumTerm.var uP (.var u0)) NumTerm.var
            (.mem (.add (.mul (.var t0) aTerm) (.var uP)) W)
            (.mem (.add (.mul (.var t0) aTerm) (.var u0)) W) :=
        ⟨rfl, fun ρ L _ => by
          have ha1 := evalSub_upd_fresh uP (t := aTerm) (by dsimp [uP, vP, tP]; omega) (.var u0) ρ L
          show (updateEnv NumTerm.var uP (.var u0) t0).evalLen ρ L * evalSub _ ρ L aTerm +
              (updateEnv NumTerm.var uP (.var u0) uP).evalLen ρ L = _
          rw [ha1, updateEnv_ne _ _ (by dsimp [uP, vP, tP, uV, vV, tV] at ht0 ⊢; omega),
              updateEnv_same]; rfl⟩
      have hMemShapeY (u0 : Nat) (hu0 : max uV (max t0 v0) < u0) :
          SameArithShapeEnv [] (updateEnv NumTerm.var uV (.var u0)) NumTerm.var
            (.mem (.add eLen (.add (.mul (.var t0) aTerm) (.var uV))) Y)
            (.mem (.add eLen (.add (.mul (.var t0) aTerm) (.var u0))) Y) :=
        ⟨rfl, fun ρ L _ => by
          have ha1 := evalSub_upd_fresh uV (t := aTerm) (by dsimp [uV, vV, tV]; omega) (.var u0) ρ L
          show (evalSub _ ρ L aTerm * evalSub _ ρ L aTerm) +
              ((updateEnv NumTerm.var uV (.var u0) t0).evalLen ρ L * evalSub _ ρ L aTerm +
               (updateEnv NumTerm.var uV (.var u0) uV).evalLen ρ L) = _
          rw [ha1, updateEnv_ne _ _ (by dsimp [uV, vV, tV] at ht0 ⊢; omega),
              updateEnv_same]; rfl⟩
      refine v0IffR _ _ ?_ ?_
      · refine v0BExElimBndChar uP aTerm _ (max uP (max t0 v0))
          (fun u0 => .and (.mem (.add (.mul (.var t0) aTerm) (.var u0)) W)
            (detEdgeForm E aTerm (.var u0) (.var v0)))
          (fun u0 hu0 => ⟨hMemShapeW u0 hu0,
            hDetShape E uP u0 (by dsimp [uP, vP, tP]; omega)
              (by dsimp [uP, vP, tP, uV, vV, tV] at ht0 hv0 ⊢; omega)⟩)
          fun u0 hu0 => v0SwapL _ _ (v0AndL _ _ ?_)
        refine v0Cut1 (.lt (.add (.mul (.var t0) aTerm) (.var u0)) wLen)
          (v0Arith2Char (.lt (.var t0) aTerm) (.lt (.var u0) aTerm)
            (.lt (.add (.mul (.var t0) aTerm) (.var u0)) wLen) rfl rfl rfl
            (fun _ _ h1 h2 => by
              dsimp only [satArithAtomP, wLen, pathLenTerm, NumTerm.evalLen] at h1 h2 ⊢
              exact v0_mul_add_lt_char _ _ _ _ (by omega) h2) (by v0m) (by v0m) (by v0m)) ?_
        refine v0CutW _ (v0_packTri_hi E W Y eLen wLen outF kV (.add (.mul (.var t0) aTerm) (.var u0)) he hw ho)
          (by v0m) ?_
        refine v0CutW _ (v0_transfer_detEdge E W Y aTerm outF kV u0 v0 ha ho) (by v0m) ?_
        exact v0BExWit uV aTerm (.var u0) _
          (.and (.mem (.add eLen (.add (.mul (.var t0) aTerm) (.var u0))) Y)
            (detEdgeForm Y aTerm (.var u0) (.var v0)))
          ⟨hMemShapeY u0 (by omega),
            hDetShape Y uV u0 (by dsimp [uV, vV, tV]; omega)
              (by dsimp [uV, vV, tV] at ht0 hv0 ⊢; omega)⟩
          (v0W (.ax (.lt (.var u0) aTerm)) (by v0m) (by v0m))
          (.andR _ _
            (v0W (buildV0ExtTT (v0EnvOf [.mem (.add eLen (.add (.mul (.var t0) aTerm) (.var u0))) Y,
                .mem (.add (.mul (.var t0) aTerm) (.var u0)) W]) 2
              [.iff (.atom 0) (.atom 1), .atom 1] [.atom 0] rfl) (by v0m) (by v0m))
            (v0W (buildV0ExtTT (v0EnvOf [detEdgeForm E aTerm (.var u0) (.var v0),
                detEdgeForm Y aTerm (.var u0) (.var v0)]) 2
              [.iff (.atom 0) (.atom 1), .atom 0] [.atom 1] rfl) (by v0m) (by v0m)))
      · refine v0BExElimBndChar uV aTerm _ (max uV (max t0 v0))
          (fun u0 => .and (.mem (.add eLen (.add (.mul (.var t0) aTerm) (.var u0))) Y)
            (detEdgeForm Y aTerm (.var u0) (.var v0)))
          (fun u0 hu0 => ⟨hMemShapeY u0 hu0,
            hDetShape Y uV u0 (by dsimp [uV, vV, tV]; omega)
              (by dsimp [uV, vV, tV] at ht0 hv0 ⊢; omega)⟩)
          fun u0 hu0 => v0SwapL _ _ (v0AndL _ _ ?_)
        refine v0Cut1 (.lt (.add (.mul (.var t0) aTerm) (.var u0)) wLen)
          (v0Arith2Char (.lt (.var t0) aTerm) (.lt (.var u0) aTerm)
            (.lt (.add (.mul (.var t0) aTerm) (.var u0)) wLen) rfl rfl rfl
            (fun _ _ h1 h2 => by
              dsimp only [satArithAtomP, wLen, pathLenTerm, NumTerm.evalLen] at h1 h2 ⊢
              exact v0_mul_add_lt_char _ _ _ _ (by omega) h2) (by v0m) (by v0m) (by v0m)) ?_
        refine v0CutW _ (v0_packTri_hi E W Y eLen wLen outF kV (.add (.mul (.var t0) aTerm) (.var u0)) he hw ho)
          (by v0m) ?_
        refine v0CutW _ (v0_transfer_detEdge E W Y aTerm outF kV u0 v0 ha ho) (by v0m) ?_
        exact v0BExWit uP aTerm (.var u0) _
          (.and (.mem (.add (.mul (.var t0) aTerm) (.var u0)) W)
            (detEdgeForm E aTerm (.var u0) (.var v0)))
          ⟨hMemShapeW u0 (by omega),
            hDetShape E uP u0 (by dsimp [uP, vP, tP]; omega)
              (by dsimp [uP, vP, tP, uV, vV, tV] at ht0 hv0 ⊢; omega)⟩
          (v0W (.ax (.lt (.var u0) aTerm)) (by v0m) (by v0m))
          (.andR _ _
            (v0W (buildV0ExtTT (v0EnvOf [.mem (.add eLen (.add (.mul (.var t0) aTerm) (.var u0))) Y,
                .mem (.add (.mul (.var t0) aTerm) (.var u0)) W]) 2
              [.iff (.atom 0) (.atom 1), .atom 0] [.atom 1] rfl) (by v0m) (by v0m))
            (v0W (buildV0ExtTT (v0EnvOf [detEdgeForm E aTerm (.var u0) (.var v0),
                detEdgeForm Y aTerm (.var u0) (.var v0)]) 2
              [.iff (.atom 0) (.atom 1), .atom 1] [.atom 0] rfl) (by v0m) (by v0m)))
    refine v0CutW _ hExIff (by v0m) ?_
    exact v0W (buildV0ExtTT
      (v0EnvOf [.mem (.add eLen (.add (.mul (.add (.var t0) .one) aTerm) (.var v0))) Y,
        .mem (.add (.mul (.add (.var t0) .one) aTerm) (.var v0)) W,
        .bEx uP aTerm (.and (.mem (.add (.mul (.var t0) aTerm) (.var uP)) W)
          (detEdgeForm E aTerm (.var uP) (.var v0))),
        .bEx uV aTerm (.and (.mem (.add eLen (.add (.mul (.var t0) aTerm) (.var uV))) Y)
          (detEdgeForm Y aTerm (.var uV) (.var v0)))]) 4
      [.iff (.atom 0) (.atom 1), .iff (.atom 1) (.atom 2), .iff (.atom 2) (.atom 3)]
      [.iff (.atom 0) (.atom 3)] rfl) (by v0m) (by v0m)

private def v0_transfer_connForm (E W Y : Nat) (aTerm : NumTerm) (outF : SigmaB0Form)
    (kV : Nat) (ha : aTerm.maxVar = 0) (ho : outF.maxVar < kV) :
    V0ExtProof [packTriCompForm E W Y (.mul aTerm aTerm) (pathLenTerm aTerm aTerm) outF kV,
      connForm E W aTerm aTerm]
      [connFormShifted Y aTerm] := by
  let eLen := NumTerm.mul aTerm aTerm
  let wLen := pathLenTerm aTerm aTerm
  have he : eLen.maxVar < kV := by dsimp only [eLen, NumTerm.maxVar]; omega
  have hw : wLen.maxVar < kV := by dsimp only [wLen, pathLenTerm, NumTerm.maxVar]; omega
  let dV := aTerm.maxVar + 1; let vV := dV + 1; let uV := vV + 1
  dsimp only [connForm, connFormShifted]
  refine v0SwapL _ _ (v0AndL _ _ (.andR _ _ ?_ ?_))
  · refine v0BAllIntroBndChar vV aTerm _ (max uV kV)
      (fun v0 => .iff (.mem (.add eLen (.var v0)) Y) (.eq (.var v0) .zero))
      (fun v0 _ => sameArithShapeEnv_iff
        ⟨rfl, fun ρ L _ => by
          have he1 := evalSub_upd_fresh vV (t := eLen) (by dsimp [eLen, vV, dV, NumTerm.maxVar]; omega) (.var v0) ρ L
          show evalSub (updateEnv NumTerm.var vV (.var v0)) ρ L eLen +
              (updateEnv NumTerm.var vV (.var v0) vV).evalLen ρ L = _
          rw [he1, updateEnv_same]; rfl⟩
        (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl))
      fun v0 _ => ?_
    refine v0Cut1 (.lt (.var v0) wLen)
      (v0Arith1Char (.lt (.var v0) aTerm) (.lt (.var v0) wLen) rfl rfl
        (fun ρ L h => by
          dsimp only [satArithAtomP, wLen, pathLenTerm, NumTerm.evalLen] at h ⊢
          rw [Nat.add_mul, Nat.one_mul]; omega) (by v0m) (by v0m)) ?_
    refine v0CutW (.iff (.mem (.add eLen (.var v0)) Y) (.mem (.var v0) W))
      (v0_packTri_hi E W Y eLen wLen outF kV (.var v0) he hw ho) (by v0m) ?_
    refine v0WL (Γ := [.bAll (max aTerm.maxVar aTerm.maxVar + 1 + 1) aTerm
        (.iff (.mem (.var (max aTerm.maxVar aTerm.maxVar + 1 + 1)) W)
          (.eq (.var (max aTerm.maxVar aTerm.maxVar + 1 + 1)) .zero)),
        .lt (.var v0) aTerm, .iff (.mem (.add eLen (.var v0)) Y) (.mem (.var v0) W)]) ?_ (by v0m)
    refine v0BAllUse (max aTerm.maxVar aTerm.maxVar + 1 + 1) aTerm (.var v0) _
      (.iff (.mem (.var v0) W) (.eq (.var v0) .zero))
      (sameArithShapeEnv_iff
        ⟨rfl, fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv_same]⟩
        (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl))
      (v0W (.ax (.lt (.var v0) aTerm)) (by v0m) (by v0m)) ?_
    exact v0W (buildV0ExtTT (v0EnvOf [.mem (.add eLen (.var v0)) Y, .mem (.var v0) W, .eq (.var v0) .zero]) 3
      [.iff (.atom 0) (.atom 1), .iff (.atom 1) (.atom 2)] [.iff (.atom 0) (.atom 2)] rfl)
      (by v0m) (by v0m)
  · refine v0BAllIntroBndChar dV aTerm _ (max uV kV)
      (fun d0 => .bAll vV aTerm
        (.iff (.mem (.add eLen (.add (.mul (.add (.var d0) .one) aTerm) (.var vV))) Y)
          (.or (.mem (.add eLen (.add (.mul (.var d0) aTerm) (.var vV))) Y)
            (.bEx uV aTerm (.and (.mem (.add eLen (.add (.mul (.var d0) aTerm) (.var uV))) Y)
              (.mem (.add (.mul (.var uV) aTerm) (.var vV)) Y))))))
      (fun d0 hd0 => ⟨fun ρ L _ => evalSub_upd_fresh dV (by dsimp [dV]; omega) (.var d0) ρ L,
        fun sv => sameArithShapeEnv_iff
          ⟨rfl, fun ρ L _ => by
            have ha1 := evalSub_congr_maxVar (updateEnv (updateEnv NumTerm.var dV (.var d0)) vV sv)
              (updateEnv NumTerm.var vV sv) ρ L aTerm fun y hy => by
              rw [updateEnv_ne _ _ (by dsimp [vV, dV]; omega), updateEnv_ne _ _ (by dsimp [dV]; omega),
                  updateEnv_ne _ _ (by dsimp [vV, dV]; omega)]
            show (evalSub _ ρ L aTerm * evalSub _ ρ L aTerm) +
                (((updateEnv (updateEnv NumTerm.var dV (.var d0)) vV sv dV).evalLen ρ L + 1) *
                  evalSub _ ρ L aTerm + (updateEnv (updateEnv NumTerm.var dV (.var d0)) vV sv vV).evalLen ρ L) =
                (evalSub _ ρ L aTerm * evalSub _ ρ L aTerm) +
                (((updateEnv NumTerm.var vV sv d0).evalLen ρ L + 1) *
                  evalSub _ ρ L aTerm + (updateEnv NumTerm.var vV sv vV).evalLen ρ L)
            rw [ha1, updateEnv_ne _ _ (by dsimp [vV, dV]; omega), updateEnv_same, updateEnv_same,
                updateEnv_ne _ _ (by dsimp [uV, vV, dV] at hd0 ⊢; omega), updateEnv_same]⟩
          ⟨⟨rfl, fun ρ L _ => by
            have ha1 := evalSub_congr_maxVar (updateEnv (updateEnv NumTerm.var dV (.var d0)) vV sv)
              (updateEnv NumTerm.var vV sv) ρ L aTerm fun y hy => by
              rw [updateEnv_ne _ _ (by dsimp [vV, dV]; omega), updateEnv_ne _ _ (by dsimp [dV]; omega),
                  updateEnv_ne _ _ (by dsimp [vV, dV]; omega)]
            show (evalSub _ ρ L aTerm * evalSub _ ρ L aTerm) +
                ((updateEnv (updateEnv NumTerm.var dV (.var d0)) vV sv dV).evalLen ρ L * evalSub _ ρ L aTerm +
                 (updateEnv (updateEnv NumTerm.var dV (.var d0)) vV sv vV).evalLen ρ L) =
                (evalSub _ ρ L aTerm * evalSub _ ρ L aTerm) +
                ((updateEnv NumTerm.var vV sv d0).evalLen ρ L * evalSub _ ρ L aTerm +
                 (updateEnv NumTerm.var vV sv vV).evalLen ρ L)
            rw [ha1, updateEnv_ne _ _ (by dsimp [vV, dV]; omega), updateEnv_same, updateEnv_same,
                updateEnv_ne _ _ (by dsimp [uV, vV, dV] at hd0 ⊢; omega), updateEnv_same]⟩,
           ⟨fun ρ L _ => evalSub_congr_maxVar _ _ ρ L aTerm fun y hy => by
              rw [updateEnv_ne _ _ (by dsimp [vV, dV]; omega), updateEnv_ne _ _ (by dsimp [dV]; omega),
                  updateEnv_ne _ _ (by dsimp [vV, dV]; omega)],
            fun su => ⟨⟨rfl, fun ρ L _ => by
              have ha1 := evalSub_congr_maxVar
                (updateEnv (updateEnv (updateEnv NumTerm.var dV (.var d0)) vV sv) uV su)
                (updateEnv (updateEnv NumTerm.var vV sv) uV su) ρ L aTerm fun y hy => by
                rw [updateEnv_ne _ _ (by dsimp [uV, vV, dV]; omega),
                    updateEnv_ne _ _ (by dsimp [vV, dV]; omega),
                    updateEnv_ne _ _ (by dsimp [dV]; omega),
                    updateEnv_ne _ _ (by dsimp [uV, vV, dV]; omega),
                    updateEnv_ne _ _ (by dsimp [vV, dV]; omega)]
              show (evalSub _ ρ L aTerm * evalSub _ ρ L aTerm) +
                  ((updateEnv (updateEnv (updateEnv NumTerm.var dV (.var d0)) vV sv) uV su dV).evalLen ρ L *
                    evalSub _ ρ L aTerm +
                   (updateEnv (updateEnv (updateEnv NumTerm.var dV (.var d0)) vV sv) uV su uV).evalLen ρ L) =
                  (evalSub _ ρ L aTerm * evalSub _ ρ L aTerm) +
                  ((updateEnv (updateEnv NumTerm.var vV sv) uV su d0).evalLen ρ L * evalSub _ ρ L aTerm +
                   (updateEnv (updateEnv NumTerm.var vV sv) uV su uV).evalLen ρ L)
              rw [ha1, updateEnv_ne _ _ (by dsimp [uV, vV, dV]; omega),
                  updateEnv_ne _ _ (by dsimp [vV, dV]; omega), updateEnv_same, updateEnv_same,
                  updateEnv_ne _ _ (by dsimp [uV, vV, dV] at hd0 ⊢; omega),
                  updateEnv_ne _ _ (by dsimp [uV, vV, dV] at hd0 ⊢; omega),
                  updateEnv_same]⟩,
             ⟨rfl, fun ρ L _ => by
              have ha1 := evalSub_congr_maxVar
                (updateEnv (updateEnv (updateEnv NumTerm.var dV (.var d0)) vV sv) uV su)
                (updateEnv (updateEnv NumTerm.var vV sv) uV su) ρ L aTerm fun y hy => by
                rw [updateEnv_ne _ _ (by dsimp [uV, vV, dV]; omega),
                    updateEnv_ne _ _ (by dsimp [vV, dV]; omega),
                    updateEnv_ne _ _ (by dsimp [dV]; omega),
                    updateEnv_ne _ _ (by dsimp [uV, vV, dV]; omega),
                    updateEnv_ne _ _ (by dsimp [vV, dV]; omega)]
              show (updateEnv (updateEnv (updateEnv NumTerm.var dV (.var d0)) vV sv) uV su uV).evalLen ρ L *
                  evalSub _ ρ L aTerm +
                (updateEnv (updateEnv (updateEnv NumTerm.var dV (.var d0)) vV sv) uV su vV).evalLen ρ L =
                (updateEnv (updateEnv NumTerm.var vV sv) uV su uV).evalLen ρ L * evalSub _ ρ L aTerm +
                (updateEnv (updateEnv NumTerm.var vV sv) uV su vV).evalLen ρ L
              rw [ha1, updateEnv_same, updateEnv_ne _ _ (by dsimp [uV, vV, dV]; omega),
                  updateEnv_same, updateEnv_same,
                  updateEnv_ne _ _ (by dsimp [uV, vV, dV]; omega),
                  updateEnv_same]⟩⟩⟩⟩⟩)
      fun d0 hd0 => ?_
    refine v0BAllIntroBndChar vV aTerm _ d0
      (fun v0 => .iff (.mem (.add eLen (.add (.mul (.add (.var d0) .one) aTerm) (.var v0))) Y)
        (.or (.mem (.add eLen (.add (.mul (.var d0) aTerm) (.var v0))) Y)
          (.bEx uV aTerm (.and (.mem (.add eLen (.add (.mul (.var d0) aTerm) (.var uV))) Y)
            (.mem (.add (.mul (.var uV) aTerm) (.var v0)) Y)))))
      (fun v0 hv0 => sameArithShapeEnv_iff
        ⟨rfl, fun ρ L _ => by
          have ha1 := evalSub_upd_fresh vV (t := aTerm) (by dsimp [vV, dV]; omega) (.var v0) ρ L
          show (evalSub _ ρ L aTerm * evalSub _ ρ L aTerm) +
              (((updateEnv NumTerm.var vV (.var v0) d0).evalLen ρ L + 1) * evalSub _ ρ L aTerm +
               (updateEnv NumTerm.var vV (.var v0) vV).evalLen ρ L) = _
          rw [ha1, updateEnv_ne _ _ (by dsimp [uV, vV, dV] at hd0 ⊢; omega), updateEnv_same]; rfl⟩
        ⟨⟨rfl, fun ρ L _ => by
          have ha1 := evalSub_upd_fresh vV (t := aTerm) (by dsimp [vV, dV]; omega) (.var v0) ρ L
          show (evalSub _ ρ L aTerm * evalSub _ ρ L aTerm) +
              ((updateEnv NumTerm.var vV (.var v0) d0).evalLen ρ L * evalSub _ ρ L aTerm +
               (updateEnv NumTerm.var vV (.var v0) vV).evalLen ρ L) = _
          rw [ha1, updateEnv_ne _ _ (by dsimp [uV, vV, dV] at hd0 ⊢; omega), updateEnv_same]; rfl⟩,
         ⟨fun ρ L _ => evalSub_upd_fresh vV (by dsimp [vV, dV]; omega) (.var v0) ρ L,
          fun su => ⟨⟨rfl, fun ρ L _ => by
            have ha1 := evalSub_congr_maxVar (updateEnv (updateEnv NumTerm.var vV (.var v0)) uV su)
              (updateEnv NumTerm.var uV su) ρ L aTerm fun y hy => by
              rw [updateEnv_ne _ _ (by dsimp [uV, vV, dV]; omega),
                  updateEnv_ne _ _ (by dsimp [vV, dV]; omega),
                  updateEnv_ne _ _ (by dsimp [uV, vV, dV]; omega)]
            show (evalSub _ ρ L aTerm * evalSub _ ρ L aTerm) +
                ((updateEnv (updateEnv NumTerm.var vV (.var v0)) uV su d0).evalLen ρ L * evalSub _ ρ L aTerm +
                 (updateEnv (updateEnv NumTerm.var vV (.var v0)) uV su uV).evalLen ρ L) =
                (evalSub _ ρ L aTerm * evalSub _ ρ L aTerm) +
                ((updateEnv NumTerm.var uV su d0).evalLen ρ L * evalSub _ ρ L aTerm +
                 (updateEnv NumTerm.var uV su uV).evalLen ρ L)
            rw [ha1, updateEnv_ne _ _ (by dsimp [uV, vV, dV] at hd0 ⊢; omega),
                updateEnv_ne _ _ (by dsimp [uV, vV, dV] at hd0 ⊢; omega), updateEnv_same,
                updateEnv_ne _ _ (by dsimp [uV, vV, dV] at hd0 ⊢; omega),
                updateEnv_same]⟩,
           ⟨rfl, fun ρ L _ => by
            have ha1 := evalSub_congr_maxVar (updateEnv (updateEnv NumTerm.var vV (.var v0)) uV su)
              (updateEnv NumTerm.var uV su) ρ L aTerm fun y hy => by
              rw [updateEnv_ne _ _ (by dsimp [uV, vV, dV]; omega),
                  updateEnv_ne _ _ (by dsimp [vV, dV]; omega),
                  updateEnv_ne _ _ (by dsimp [uV, vV, dV]; omega)]
            show (updateEnv (updateEnv NumTerm.var vV (.var v0)) uV su uV).evalLen ρ L * evalSub _ ρ L aTerm +
                (updateEnv (updateEnv NumTerm.var vV (.var v0)) uV su vV).evalLen ρ L =
                (updateEnv NumTerm.var uV su uV).evalLen ρ L * evalSub _ ρ L aTerm +
                (updateEnv NumTerm.var uV su v0).evalLen ρ L
            rw [ha1, updateEnv_same, updateEnv_same,
                updateEnv_ne _ _ (by dsimp [uV, vV, dV]; omega), updateEnv_same,
                updateEnv_ne _ _ (by dsimp [uV, vV, dV] at hd0 hv0 ⊢; omega)]⟩⟩⟩⟩)
      fun v0 hv0 => ?_
    let dP := max aTerm.maxVar aTerm.maxVar + 1
    let vP := dP + 1
    let uP := vP + 1
    refine v0Cut1 (.lt (.add (.mul (.add (.var d0) .one) aTerm) (.var v0)) wLen)
      (v0Arith2Char (.lt (.var d0) aTerm) (.lt (.var v0) aTerm)
        (.lt (.add (.mul (.add (.var d0) .one) aTerm) (.var v0)) wLen) rfl rfl rfl
        (fun _ _ h1 h2 => by
          dsimp only [satArithAtomP, wLen, pathLenTerm, NumTerm.evalLen] at h1 h2 ⊢
          exact v0_mul_add_lt_char _ _ _ _ (by omega) h2) (by v0m) (by v0m) (by v0m)) ?_
    refine v0CutW _ (v0_packTri_hi E W Y eLen wLen outF kV
      (.add (.mul (.add (.var d0) .one) aTerm) (.var v0)) he hw ho) (by v0m) ?_
    refine v0Cut1 (.lt (.add (.mul (.var d0) aTerm) (.var v0)) wLen)
      (v0Arith2Char (.lt (.var d0) aTerm) (.lt (.var v0) aTerm)
        (.lt (.add (.mul (.var d0) aTerm) (.var v0)) wLen) rfl rfl rfl
        (fun _ _ h1 h2 => by
          dsimp only [satArithAtomP, wLen, pathLenTerm, NumTerm.evalLen] at h1 h2 ⊢
          exact v0_mul_add_lt_char _ _ _ _ (by omega) h2) (by v0m) (by v0m) (by v0m)) ?_
    refine v0CutW _ (v0_packTri_hi E W Y eLen wLen outF kV
      (.add (.mul (.var d0) aTerm) (.var v0)) he hw ho) (by v0m) ?_
    -- Instantiate `connForm` step at `(d0, v0)`
    have hStepW : V0ExtProof
        [.bAll dP aTerm (.bAll vP aTerm
          (.iff (.mem (.add (.mul (.add (.var dP) .one) aTerm) (.var vP)) W)
            (.or (.mem (.add (.mul (.var dP) aTerm) (.var vP)) W)
              (.bEx uP aTerm (.and (.mem (.add (.mul (.var dP) aTerm) (.var uP)) W)
                (.mem (.add (.mul (.var uP) aTerm) (.var vP)) E)))))),
         .lt (.var d0) aTerm, .lt (.var v0) aTerm]
        [.iff (.mem (.add (.mul (.add (.var d0) .one) aTerm) (.var v0)) W)
          (.or (.mem (.add (.mul (.var d0) aTerm) (.var v0)) W)
            (.bEx uP aTerm (.and (.mem (.add (.mul (.var d0) aTerm) (.var uP)) W)
              (.mem (.add (.mul (.var uP) aTerm) (.var v0)) E))))] := by
      refine v0BAllUse dP aTerm (.var d0) _
        (.bAll vP aTerm (.iff (.mem (.add (.mul (.add (.var d0) .one) aTerm) (.var vP)) W)
          (.or (.mem (.add (.mul (.var d0) aTerm) (.var vP)) W)
            (.bEx uP aTerm (.and (.mem (.add (.mul (.var d0) aTerm) (.var uP)) W)
              (.mem (.add (.mul (.var uP) aTerm) (.var vP)) E))))))
        ⟨fun ρ L _ => evalSub_upd_fresh dP (by dsimp [dP]; omega) (.var d0) ρ L,
         fun sv => sameArithShapeEnv_iff
           ⟨rfl, fun ρ L _ => by
             have ha1 := evalSub_congr_maxVar (updateEnv (updateEnv NumTerm.var dP (.var d0)) vP sv)
               (updateEnv NumTerm.var vP sv) ρ L aTerm fun y hy => by
               rw [updateEnv_ne _ _ (by dsimp [vP, dP]; omega), updateEnv_ne _ _ (by dsimp [dP]; omega),
                   updateEnv_ne _ _ (by dsimp [vP, dP]; omega)]
             show ((updateEnv (updateEnv NumTerm.var dP (.var d0)) vP sv dP).evalLen ρ L + 1) *
                 evalSub _ ρ L aTerm + (updateEnv (updateEnv NumTerm.var dP (.var d0)) vP sv vP).evalLen ρ L =
               ((updateEnv NumTerm.var vP sv d0).evalLen ρ L + 1) * evalSub _ ρ L aTerm +
                 (updateEnv NumTerm.var vP sv vP).evalLen ρ L
             rw [ha1, updateEnv_ne _ _ (by dsimp [vP, dP]; omega), updateEnv_same, updateEnv_same,
                 updateEnv_ne _ _ (by dsimp [vP, dP, uV, vV, dV] at hd0 ⊢; omega),
                 updateEnv_same]⟩
           ⟨⟨rfl, fun ρ L _ => by
             have ha1 := evalSub_congr_maxVar (updateEnv (updateEnv NumTerm.var dP (.var d0)) vP sv)
               (updateEnv NumTerm.var vP sv) ρ L aTerm fun y hy => by
               rw [updateEnv_ne _ _ (by dsimp [vP, dP]; omega), updateEnv_ne _ _ (by dsimp [dP]; omega),
                   updateEnv_ne _ _ (by dsimp [vP, dP]; omega)]
             show (updateEnv (updateEnv NumTerm.var dP (.var d0)) vP sv dP).evalLen ρ L * evalSub _ ρ L aTerm +
                 (updateEnv (updateEnv NumTerm.var dP (.var d0)) vP sv vP).evalLen ρ L =
               (updateEnv NumTerm.var vP sv d0).evalLen ρ L * evalSub _ ρ L aTerm +
                 (updateEnv NumTerm.var vP sv vP).evalLen ρ L
             rw [ha1, updateEnv_ne _ _ (by dsimp [vP, dP]; omega), updateEnv_same, updateEnv_same,
                 updateEnv_ne _ _ (by dsimp [vP, dP, uV, vV, dV] at hd0 ⊢; omega),
                 updateEnv_same]⟩,
            ⟨fun ρ L _ => evalSub_congr_maxVar _ _ ρ L aTerm fun y hy => by
               rw [updateEnv_ne _ _ (by dsimp [vP, dP]; omega), updateEnv_ne _ _ (by dsimp [dP]; omega),
                   updateEnv_ne _ _ (by dsimp [vP, dP]; omega)],
             fun su => ⟨⟨rfl, fun ρ L _ => by
               have ha1 := evalSub_congr_maxVar
                 (updateEnv (updateEnv (updateEnv NumTerm.var dP (.var d0)) vP sv) uP su)
                 (updateEnv (updateEnv NumTerm.var vP sv) uP su) ρ L aTerm fun y hy => by
                 rw [updateEnv_ne _ _ (by dsimp [uP, vP, dP]; omega),
                     updateEnv_ne _ _ (by dsimp [vP, dP]; omega),
                     updateEnv_ne _ _ (by dsimp [dP]; omega),
                     updateEnv_ne _ _ (by dsimp [uP, vP, dP]; omega),
                     updateEnv_ne _ _ (by dsimp [vP, dP]; omega)]
               show (updateEnv (updateEnv (updateEnv NumTerm.var dP (.var d0)) vP sv) uP su dP).evalLen ρ L *
                   evalSub _ ρ L aTerm +
                 (updateEnv (updateEnv (updateEnv NumTerm.var dP (.var d0)) vP sv) uP su uP).evalLen ρ L =
                 (updateEnv (updateEnv NumTerm.var vP sv) uP su d0).evalLen ρ L * evalSub _ ρ L aTerm +
                 (updateEnv (updateEnv NumTerm.var vP sv) uP su uP).evalLen ρ L
               rw [ha1, updateEnv_ne _ _ (by dsimp [uP, vP, dP]; omega),
                   updateEnv_ne _ _ (by dsimp [vP, dP]; omega), updateEnv_same, updateEnv_same,
                   updateEnv_ne _ _ (by dsimp [uP, vP, dP, uV, vV, dV] at hd0 ⊢; omega),
                   updateEnv_ne _ _ (by dsimp [vP, dP, uV, vV, dV] at hd0 ⊢; omega),
                   updateEnv_same]⟩,
              ⟨rfl, fun ρ L _ => by
               have ha1 := evalSub_congr_maxVar
                 (updateEnv (updateEnv (updateEnv NumTerm.var dP (.var d0)) vP sv) uP su)
                 (updateEnv (updateEnv NumTerm.var vP sv) uP su) ρ L aTerm fun y hy => by
                 rw [updateEnv_ne _ _ (by dsimp [uP, vP, dP]; omega),
                     updateEnv_ne _ _ (by dsimp [vP, dP]; omega),
                     updateEnv_ne _ _ (by dsimp [dP]; omega),
                     updateEnv_ne _ _ (by dsimp [uP, vP, dP]; omega),
                     updateEnv_ne _ _ (by dsimp [vP, dP]; omega)]
               show (updateEnv (updateEnv (updateEnv NumTerm.var dP (.var d0)) vP sv) uP su uP).evalLen ρ L *
                   evalSub _ ρ L aTerm +
                 (updateEnv (updateEnv (updateEnv NumTerm.var dP (.var d0)) vP sv) uP su vP).evalLen ρ L =
                 (updateEnv (updateEnv NumTerm.var vP sv) uP su uP).evalLen ρ L * evalSub _ ρ L aTerm +
                 (updateEnv (updateEnv NumTerm.var vP sv) uP su vP).evalLen ρ L
               rw [ha1, updateEnv_same, updateEnv_ne _ _ (by dsimp [uP, vP, dP]; omega),
                   updateEnv_same, updateEnv_same,
                   updateEnv_ne _ _ (by dsimp [uP, vP, dP]; omega),
                   updateEnv_same]⟩⟩⟩⟩⟩
        (v0W (.ax (.lt (.var d0) aTerm)) (by v0m) (by v0m)) ?_
      refine v0BAllUse vP aTerm (.var v0) _
        (.iff (.mem (.add (.mul (.add (.var d0) .one) aTerm) (.var v0)) W)
          (.or (.mem (.add (.mul (.var d0) aTerm) (.var v0)) W)
            (.bEx uP aTerm (.and (.mem (.add (.mul (.var d0) aTerm) (.var uP)) W)
              (.mem (.add (.mul (.var uP) aTerm) (.var v0)) E)))))
        (sameArithShapeEnv_iff
          ⟨rfl, fun ρ L _ => by
            have ha1 := evalSub_upd_fresh vP (t := aTerm) (by dsimp [vP, dP]; omega) (.var v0) ρ L
            show ((updateEnv NumTerm.var vP (.var v0) d0).evalLen ρ L + 1) * evalSub _ ρ L aTerm +
                (updateEnv NumTerm.var vP (.var v0) vP).evalLen ρ L = _
            rw [ha1, updateEnv_ne _ _ (by dsimp [vP, dP, uV, vV, dV] at hd0 ⊢; omega), updateEnv_same]; rfl⟩
          ⟨⟨rfl, fun ρ L _ => by
            have ha1 := evalSub_upd_fresh vP (t := aTerm) (by dsimp [vP, dP]; omega) (.var v0) ρ L
            show (updateEnv NumTerm.var vP (.var v0) d0).evalLen ρ L * evalSub _ ρ L aTerm +
                (updateEnv NumTerm.var vP (.var v0) vP).evalLen ρ L = _
            rw [ha1, updateEnv_ne _ _ (by dsimp [vP, dP, uV, vV, dV] at hd0 ⊢; omega), updateEnv_same]; rfl⟩,
           ⟨fun ρ L _ => evalSub_upd_fresh vP (by dsimp [vP, dP]; omega) (.var v0) ρ L,
            fun su => ⟨⟨rfl, fun ρ L _ => by
              have ha1 := evalSub_congr_maxVar (updateEnv (updateEnv NumTerm.var vP (.var v0)) uP su)
                (updateEnv NumTerm.var uP su) ρ L aTerm fun y hy => by
                rw [updateEnv_ne _ _ (by dsimp [uP, vP, dP]; omega),
                    updateEnv_ne _ _ (by dsimp [vP, dP]; omega),
                    updateEnv_ne _ _ (by dsimp [uP, vP, dP]; omega)]
              show (updateEnv (updateEnv NumTerm.var vP (.var v0)) uP su d0).evalLen ρ L * evalSub _ ρ L aTerm +
                  (updateEnv (updateEnv NumTerm.var vP (.var v0)) uP su uP).evalLen ρ L =
                (updateEnv NumTerm.var uP su d0).evalLen ρ L * evalSub _ ρ L aTerm +
                  (updateEnv NumTerm.var uP su uP).evalLen ρ L
              rw [ha1, updateEnv_ne _ _ (by dsimp [uP, vP, dP, uV, vV, dV] at hd0 ⊢; omega),
                  updateEnv_ne _ _ (by dsimp [vP, dP, uV, vV, dV] at hd0 ⊢; omega), updateEnv_same,
                  updateEnv_ne _ _ (by dsimp [uP, vP, dP, uV, vV, dV] at hd0 ⊢; omega),
                  updateEnv_same]⟩,
             ⟨rfl, fun ρ L _ => by
              have ha1 := evalSub_congr_maxVar (updateEnv (updateEnv NumTerm.var vP (.var v0)) uP su)
                (updateEnv NumTerm.var uP su) ρ L aTerm fun y hy => by
                rw [updateEnv_ne _ _ (by dsimp [uP, vP, dP]; omega),
                    updateEnv_ne _ _ (by dsimp [vP, dP]; omega),
                    updateEnv_ne _ _ (by dsimp [uP, vP, dP]; omega)]
              show (updateEnv (updateEnv NumTerm.var vP (.var v0)) uP su uP).evalLen ρ L * evalSub _ ρ L aTerm +
                  (updateEnv (updateEnv NumTerm.var vP (.var v0)) uP su vP).evalLen ρ L =
                (updateEnv NumTerm.var uP su uP).evalLen ρ L * evalSub _ ρ L aTerm +
                  (updateEnv NumTerm.var uP su v0).evalLen ρ L
              rw [ha1, updateEnv_same, updateEnv_ne _ _ (by dsimp [uP, vP, dP]; omega),
                  updateEnv_same, updateEnv_same,
                  updateEnv_ne _ _ (by dsimp [uP, vP, dP, uV, vV, dV] at hd0 hv0 ⊢; omega)]⟩⟩⟩⟩)
        (v0W (.ax (.lt (.var v0) aTerm)) (by v0m) (by v0m))
        (v0W (.ax (.iff (.mem (.add (.mul (.add (.var d0) .one) aTerm) (.var v0)) W)
          (.or (.mem (.add (.mul (.var d0) aTerm) (.var v0)) W)
            (.bEx uP aTerm (.and (.mem (.add (.mul (.var d0) aTerm) (.var uP)) W)
              (.mem (.add (.mul (.var uP) aTerm) (.var v0)) E)))))) (by v0m) (by v0m))
    refine v0CutW _ hStepW (by v0m) ?_
    have hExIff : V0ExtProof [packTriCompForm E W Y eLen wLen outF kV,
        .lt (.var d0) aTerm, .lt (.var v0) aTerm]
        [.iff (.bEx uP aTerm (.and (.mem (.add (.mul (.var d0) aTerm) (.var uP)) W)
            (.mem (.add (.mul (.var uP) aTerm) (.var v0)) E)))
          (.bEx uV aTerm (.and (.mem (.add eLen (.add (.mul (.var d0) aTerm) (.var uV))) Y)
            (.mem (.add (.mul (.var uV) aTerm) (.var v0)) Y)))] := by
      have hShW (u0 : Nat) (hu0 : max uP (max d0 v0) < u0) :
          SameArithShapeEnv [] (updateEnv NumTerm.var uP (.var u0)) NumTerm.var
            (.and (.mem (.add (.mul (.var d0) aTerm) (.var uP)) W)
                  (.mem (.add (.mul (.var uP) aTerm) (.var v0)) E))
            (.and (.mem (.add (.mul (.var d0) aTerm) (.var u0)) W)
                  (.mem (.add (.mul (.var u0) aTerm) (.var v0)) E)) :=
        ⟨⟨rfl, fun ρ L _ => by
          have ha1 := evalSub_upd_fresh uP (t := aTerm) (by dsimp [uP, vP, dP]; omega) (.var u0) ρ L
          show (updateEnv NumTerm.var uP (.var u0) d0).evalLen ρ L * evalSub _ ρ L aTerm +
              (updateEnv NumTerm.var uP (.var u0) uP).evalLen ρ L = _
          rw [ha1, updateEnv_ne _ _ (by dsimp [uP, vP, dP, uV, vV, dV] at hd0 ⊢; omega),
              updateEnv_same]; rfl⟩,
         ⟨rfl, fun ρ L _ => by
          have ha1 := evalSub_upd_fresh uP (t := aTerm) (by dsimp [uP, vP, dP]; omega) (.var u0) ρ L
          show (updateEnv NumTerm.var uP (.var u0) uP).evalLen ρ L * evalSub _ ρ L aTerm +
              (updateEnv NumTerm.var uP (.var u0) v0).evalLen ρ L = _
          rw [ha1, updateEnv_same,
              updateEnv_ne _ _ (by dsimp [uP, vP, dP, uV, vV, dV] at hd0 hv0 ⊢; omega)]; rfl⟩⟩
      have hShY (u0 : Nat) (hu0 : max uV (max d0 v0) < u0) :
          SameArithShapeEnv [] (updateEnv NumTerm.var uV (.var u0)) NumTerm.var
            (.and (.mem (.add eLen (.add (.mul (.var d0) aTerm) (.var uV))) Y)
                  (.mem (.add (.mul (.var uV) aTerm) (.var v0)) Y))
            (.and (.mem (.add eLen (.add (.mul (.var d0) aTerm) (.var u0))) Y)
                  (.mem (.add (.mul (.var u0) aTerm) (.var v0)) Y)) :=
        ⟨⟨rfl, fun ρ L _ => by
          have ha1 := evalSub_upd_fresh uV (t := aTerm) (by dsimp [uV, vV, dV]; omega) (.var u0) ρ L
          show (evalSub _ ρ L aTerm * evalSub _ ρ L aTerm) +
              ((updateEnv NumTerm.var uV (.var u0) d0).evalLen ρ L * evalSub _ ρ L aTerm +
               (updateEnv NumTerm.var uV (.var u0) uV).evalLen ρ L) = _
          rw [ha1, updateEnv_ne _ _ (by dsimp [uV, vV, dV] at hd0 ⊢; omega),
              updateEnv_same]; rfl⟩,
         ⟨rfl, fun ρ L _ => by
          have ha1 := evalSub_upd_fresh uV (t := aTerm) (by dsimp [uV, vV, dV]; omega) (.var u0) ρ L
          show (updateEnv NumTerm.var uV (.var u0) uV).evalLen ρ L * evalSub _ ρ L aTerm +
              (updateEnv NumTerm.var uV (.var u0) v0).evalLen ρ L = _
          rw [ha1, updateEnv_same,
              updateEnv_ne _ _ (by dsimp [uV, vV, dV] at hd0 hv0 ⊢; omega)]; rfl⟩⟩
      refine v0IffR _ _ ?_ ?_
      · refine v0BExElimBndChar uP aTerm _ (max uP (max d0 v0)) _ (fun u0 hu0 => hShW u0 hu0)
          fun u0 hu0 => v0SwapL _ _ (v0AndL _ _ ?_)
        refine v0Cut1 (.lt (.add (.mul (.var d0) aTerm) (.var u0)) wLen)
          (v0Arith2Char (.lt (.var d0) aTerm) (.lt (.var u0) aTerm)
            (.lt (.add (.mul (.var d0) aTerm) (.var u0)) wLen) rfl rfl rfl
            (fun _ _ h1 h2 => by
              dsimp only [satArithAtomP, wLen, pathLenTerm, NumTerm.evalLen] at h1 h2 ⊢
              exact v0_mul_add_lt_char _ _ _ _ (by omega) h2) (by v0m) (by v0m) (by v0m)) ?_
        refine v0Cut1 (.lt (.add (.mul (.var u0) aTerm) (.var v0)) eLen)
          (v0Arith2Char (.lt (.var u0) aTerm) (.lt (.var v0) aTerm)
            (.lt (.add (.mul (.var u0) aTerm) (.var v0)) eLen) rfl rfl rfl
            (fun _ _ h1 h2 => by
              dsimp only [satArithAtomP, eLen, NumTerm.evalLen] at h1 h2 ⊢
              exact v0_mul_add_lt_char _ _ _ _ h1 h2) (by v0m) (by v0m) (by v0m)) ?_
        refine v0CutW _ (v0_packTri_hi E W Y eLen wLen outF kV (.add (.mul (.var d0) aTerm) (.var u0)) he hw ho)
          (by v0m) ?_
        refine v0CutW _ (v0_packTri_lo E W Y eLen wLen outF kV (.add (.mul (.var u0) aTerm) (.var v0)) he hw ho)
          (by v0m) ?_
        exact v0BExWit uV aTerm (.var u0) _ _ (hShY u0 (by omega))
          (v0W (.ax (.lt (.var u0) aTerm)) (by v0m) (by v0m))
          (.andR _ _
            (v0W (buildV0ExtTT (v0EnvOf [.mem (.add eLen (.add (.mul (.var d0) aTerm) (.var u0))) Y,
                .mem (.add (.mul (.var d0) aTerm) (.var u0)) W]) 2
              [.iff (.atom 0) (.atom 1), .atom 1] [.atom 0] rfl) (by v0m) (by v0m))
            (v0W (buildV0ExtTT (v0EnvOf [.mem (.add (.mul (.var u0) aTerm) (.var v0)) Y,
                .mem (.add (.mul (.var u0) aTerm) (.var v0)) E]) 2
              [.iff (.atom 0) (.atom 1), .atom 1] [.atom 0] rfl) (by v0m) (by v0m)))
      · refine v0BExElimBndChar uV aTerm _ (max uV (max d0 v0)) _ (fun u0 hu0 => hShY u0 hu0)
          fun u0 hu0 => v0SwapL _ _ (v0AndL _ _ ?_)
        refine v0Cut1 (.lt (.add (.mul (.var d0) aTerm) (.var u0)) wLen)
          (v0Arith2Char (.lt (.var d0) aTerm) (.lt (.var u0) aTerm)
            (.lt (.add (.mul (.var d0) aTerm) (.var u0)) wLen) rfl rfl rfl
            (fun _ _ h1 h2 => by
              dsimp only [satArithAtomP, wLen, pathLenTerm, NumTerm.evalLen] at h1 h2 ⊢
              exact v0_mul_add_lt_char _ _ _ _ (by omega) h2) (by v0m) (by v0m) (by v0m)) ?_
        refine v0Cut1 (.lt (.add (.mul (.var u0) aTerm) (.var v0)) eLen)
          (v0Arith2Char (.lt (.var u0) aTerm) (.lt (.var v0) aTerm)
            (.lt (.add (.mul (.var u0) aTerm) (.var v0)) eLen) rfl rfl rfl
            (fun _ _ h1 h2 => by
              dsimp only [satArithAtomP, eLen, NumTerm.evalLen] at h1 h2 ⊢
              exact v0_mul_add_lt_char _ _ _ _ h1 h2) (by v0m) (by v0m) (by v0m)) ?_
        refine v0CutW _ (v0_packTri_hi E W Y eLen wLen outF kV (.add (.mul (.var d0) aTerm) (.var u0)) he hw ho)
          (by v0m) ?_
        refine v0CutW _ (v0_packTri_lo E W Y eLen wLen outF kV (.add (.mul (.var u0) aTerm) (.var v0)) he hw ho)
          (by v0m) ?_
        exact v0BExWit uP aTerm (.var u0) _ _ (hShW u0 (by omega))
          (v0W (.ax (.lt (.var u0) aTerm)) (by v0m) (by v0m))
          (.andR _ _
            (v0W (buildV0ExtTT (v0EnvOf [.mem (.add eLen (.add (.mul (.var d0) aTerm) (.var u0))) Y,
                .mem (.add (.mul (.var d0) aTerm) (.var u0)) W]) 2
              [.iff (.atom 0) (.atom 1), .atom 0] [.atom 1] rfl) (by v0m) (by v0m))
            (v0W (buildV0ExtTT (v0EnvOf [.mem (.add (.mul (.var u0) aTerm) (.var v0)) Y,
                .mem (.add (.mul (.var u0) aTerm) (.var v0)) E]) 2
              [.iff (.atom 0) (.atom 1), .atom 0] [.atom 1] rfl) (by v0m) (by v0m)))
    refine v0CutW _ hExIff (by v0m) ?_
    exact v0W (buildV0ExtTT
      (v0EnvOf [.mem (.add eLen (.add (.mul (.add (.var d0) .one) aTerm) (.var v0))) Y,
        .mem (.add (.mul (.add (.var d0) .one) aTerm) (.var v0)) W,
        .mem (.add eLen (.add (.mul (.var d0) aTerm) (.var v0))) Y,
        .mem (.add (.mul (.var d0) aTerm) (.var v0)) W,
        .bEx uP aTerm (.and (.mem (.add (.mul (.var d0) aTerm) (.var uP)) W)
          (.mem (.add (.mul (.var uP) aTerm) (.var v0)) E)),
        .bEx uV aTerm (.and (.mem (.add eLen (.add (.mul (.var d0) aTerm) (.var uV))) Y)
          (.mem (.add (.mul (.var uV) aTerm) (.var v0)) Y))]) 6
      [.iff (.atom 0) (.atom 1), .iff (.atom 2) (.atom 3),
       .iff (.atom 1) (.or (.atom 3) (.atom 4)), .iff (.atom 4) (.atom 5)]
      [.iff (.atom 0) (.or (.atom 2) (.atom 5))] rfl) (by v0m) (by v0m)

/-- Generic packed `(E, W, out)` `Σ^B_0` specification on witness string `Y` with table predicate
`tableForm Y` (`pathFormShifted Y aTerm` or `connFormShifted Y aTerm`). -/
def packedGraphSpec (Y : Nat) (aTerm : NumTerm) (edgeAt acceptAt : NumTerm → SigmaB0Form)
    (tableForm : Nat → SigmaB0Form) : SigmaB0Form :=
  let eLen := NumTerm.mul aTerm aTerm
  let outIdx := packTriOutIdx aTerm
  .and (.bAll 1 eLen (.iff (.mem (.var 1) Y) (edgeAt (.var 1))))
    (.and (tableForm Y)
      (.iff (.mem outIdx Y)
        (.bEx 1 aTerm (.and (.mem (.add eLen (.add (.mul aTerm aTerm) (.var 1))) Y)
          (acceptAt (.var 1))))))

private def v0_transfer_edgeAndOut (E W Y : Nat) (aTerm : NumTerm)
    (edgeAt acceptAt : NumTerm → SigmaB0Form) (kV : Nat)
    (ha : aTerm.maxVar = 0)
    (hEdgeShape : ∀ z, 1 < z →
      SameArithShapeEnv [] (updateEnv NumTerm.var 1 (.var z)) NumTerm.var
        (edgeAt (.var 1)) (edgeAt (.var z)))
    (hAccShape : ∀ z, 1 < z →
      SameArithShapeEnv [] (updateEnv NumTerm.var 1 (.var z)) NumTerm.var
        (acceptAt (.var 1)) (acceptAt (.var z)))
    (hk : (SigmaB0Form.bEx 1 aTerm (.and (.mem (.add (.mul aTerm aTerm) (.var 1)) W)
      (acceptAt (.var 1)))).maxVar < kV) :
    let eLen := NumTerm.mul aTerm aTerm
    let wLen := pathLenTerm aTerm aTerm
    let outF := SigmaB0Form.bEx 1 aTerm (.and (.mem (.add (.mul aTerm aTerm) (.var 1)) W)
      (acceptAt (.var 1)))
    V0ExtProof [packTriCompForm E W Y eLen wLen outF kV,
      .bAll 1 eLen (.iff (.mem (.var 1) E) (edgeAt (.var 1)))]
      [.and (.bAll 1 eLen (.iff (.mem (.var 1) Y) (edgeAt (.var 1))))
        (.iff (.mem (packTriOutIdx aTerm) Y)
          (.bEx 1 aTerm (.and (.mem (.add eLen (.add (.mul aTerm aTerm) (.var 1))) Y)
            (acceptAt (.var 1)))))] := by
  let eLen := NumTerm.mul aTerm aTerm
  let wLen := pathLenTerm aTerm aTerm
  let outF := SigmaB0Form.bEx 1 aTerm (.and (.mem (.add (.mul aTerm aTerm) (.var 1)) W)
    (acceptAt (.var 1)))
  have he : eLen.maxVar < kV := by dsimp only [eLen, NumTerm.maxVar]; omega
  have hw : wLen.maxVar < kV := by dsimp only [wLen, pathLenTerm, NumTerm.maxVar]; omega
  refine .andR _ _ ?_ ?_
  · refine v0BAllIntroBndChar 1 eLen _ kV (fun z => .iff (.mem (.var z) Y) (edgeAt (.var z)))
      (fun z hz => sameArithShapeEnv_iff
        ⟨rfl, fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv_same]⟩
        (hEdgeShape z (by omega)))
      fun z hz => ?_
    refine v0CutW (.iff (.mem (.var z) Y) (.mem (.var z) E))
      (v0_packTri_lo E W Y eLen wLen outF kV (.var z) he hw hk) (by v0m) ?_
    refine v0WL (Γ := [.bAll 1 eLen (.iff (.mem (.var 1) E) (edgeAt (.var 1))),
        .lt (.var z) eLen, .iff (.mem (.var z) Y) (.mem (.var z) E)]) ?_ (by v0m)
    refine v0BAllUse 1 eLen (.var z) _ (.iff (.mem (.var z) E) (edgeAt (.var z)))
      (sameArithShapeEnv_iff
        ⟨rfl, fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv_same]⟩
        (hEdgeShape z (by omega)))
      (v0W (.ax (.lt (.var z) eLen)) (by v0m) (by v0m)) ?_
    exact v0W (buildV0ExtTT (v0EnvOf [.mem (.var z) Y, .mem (.var z) E, edgeAt (.var z)]) 3
      [.iff (.atom 0) (.atom 1), .iff (.atom 1) (.atom 2)] [.iff (.atom 0) (.atom 2)] rfl)
      (by v0m) (by v0m)
  · refine v0CutW (.iff (.mem (packTriOutIdx aTerm) Y) outF)
      (v0_packTri_out E W Y eLen wLen outF kV he hw hk) (by v0m) ?_
    have hOutEq : V0ExtProof [packTriCompForm E W Y eLen wLen outF kV]
        [.iff outF (.bEx 1 aTerm (.and (.mem (.add eLen (.add (.mul aTerm aTerm) (.var 1))) Y)
          (acceptAt (.var 1))))] := by
      have hShW (z : Nat) (hz : 1 < z) :
          SameArithShapeEnv [] (updateEnv NumTerm.var 1 (.var z)) NumTerm.var
            (.and (.mem (.add (.mul aTerm aTerm) (.var 1)) W) (acceptAt (.var 1)))
            (.and (.mem (.add (.mul aTerm aTerm) (.var z)) W) (acceptAt (.var z))) :=
        ⟨⟨rfl, fun ρ L _ => by
            have ha1 := evalSub_upd_fresh 1 (t := aTerm) (by omega) (.var z) ρ L
            show evalSub _ ρ L aTerm * evalSub _ ρ L aTerm + (updateEnv NumTerm.var 1 (.var z) 1).evalLen ρ L = _
            rw [ha1, updateEnv_same]; rfl⟩,
         hAccShape z hz⟩
      have hShY (z : Nat) (hz : 1 < z) :
          SameArithShapeEnv [] (updateEnv NumTerm.var 1 (.var z)) NumTerm.var
            (.and (.mem (.add eLen (.add (.mul aTerm aTerm) (.var 1))) Y) (acceptAt (.var 1)))
            (.and (.mem (.add eLen (.add (.mul aTerm aTerm) (.var z))) Y) (acceptAt (.var z))) :=
        ⟨⟨rfl, fun ρ L _ => by
            have ha1 := evalSub_upd_fresh 1 (t := aTerm) (by omega) (.var z) ρ L
            show evalSub _ ρ L aTerm * evalSub _ ρ L aTerm +
                (evalSub _ ρ L aTerm * evalSub _ ρ L aTerm + (updateEnv NumTerm.var 1 (.var z) 1).evalLen ρ L) = _
            rw [ha1, updateEnv_same]; rfl⟩,
         hAccShape z hz⟩
      dsimp only [outF]
      refine v0IffR _ _ ?_ ?_
      · refine v0BExElimBndChar 1 aTerm _ kV _ (fun z hz => hShW z (by omega))
          fun z hz => v0SwapL _ _ (v0AndL _ _ ?_)
        refine v0Cut1 (.lt (.add (.mul aTerm aTerm) (.var z)) wLen)
          (v0Arith1Char (.lt (.var z) aTerm) (.lt (.add (.mul aTerm aTerm) (.var z)) wLen) rfl rfl
            (fun _ _ h => by
              dsimp only [satArithAtomP, wLen, pathLenTerm, NumTerm.evalLen] at h ⊢
              rw [Nat.add_mul, Nat.one_mul]; omega) (by v0m) (by v0m)) ?_
        refine v0CutW _ (v0_packTri_hi E W Y eLen wLen outF kV (.add (.mul aTerm aTerm) (.var z)) he hw hk)
          (by v0m) ?_
        exact v0BExWit 1 aTerm (.var z) _ _ (hShY z (by omega))
          (v0W (.ax (.lt (.var z) aTerm)) (by v0m) (by v0m))
          (.andR _ _
            (v0W (buildV0ExtTT (v0EnvOf [.mem (.add eLen (.add (.mul aTerm aTerm) (.var z))) Y,
                .mem (.add (.mul aTerm aTerm) (.var z)) W]) 2
              [.iff (.atom 0) (.atom 1), .atom 1] [.atom 0] rfl) (by v0m) (by v0m))
            (v0W (.ax (acceptAt (.var z))) (by v0m) (by v0m)))
      · refine v0BExElimBndChar 1 aTerm _ kV _ (fun z hz => hShY z (by omega))
          fun z hz => v0SwapL _ _ (v0AndL _ _ ?_)
        refine v0Cut1 (.lt (.add (.mul aTerm aTerm) (.var z)) wLen)
          (v0Arith1Char (.lt (.var z) aTerm) (.lt (.add (.mul aTerm aTerm) (.var z)) wLen) rfl rfl
            (fun _ _ h => by
              dsimp only [satArithAtomP, wLen, pathLenTerm, NumTerm.evalLen] at h ⊢
              rw [Nat.add_mul, Nat.one_mul]; omega) (by v0m) (by v0m)) ?_
        refine v0CutW _ (v0_packTri_hi E W Y eLen wLen outF kV (.add (.mul aTerm aTerm) (.var z)) he hw hk)
          (by v0m) ?_
        exact v0BExWit 1 aTerm (.var z) _ _ (hShW z (by omega))
          (v0W (.ax (.lt (.var z) aTerm)) (by v0m) (by v0m))
          (.andR _ _
            (v0W (buildV0ExtTT (v0EnvOf [.mem (.add eLen (.add (.mul aTerm aTerm) (.var z))) Y,
                .mem (.add (.mul aTerm aTerm) (.var z)) W]) 2
              [.iff (.atom 0) (.atom 1), .atom 0] [.atom 1] rfl) (by v0m) (by v0m))
            (v0W (.ax (acceptAt (.var z))) (by v0m) (by v0m)))
    refine v0CutW _ hOutEq (by v0m) ?_
    exact v0W (buildV0ExtTT
      (v0EnvOf [.mem (packTriOutIdx aTerm) Y, outF,
        .bEx 1 aTerm (.and (.mem (.add eLen (.add (.mul aTerm aTerm) (.var 1))) Y) (acceptAt (.var 1)))]) 3
      [.iff (.atom 0) (.atom 1), .iff (.atom 1) (.atom 2)] [.iff (.atom 0) (.atom 2)] rfl)
      (by v0m) (by v0m)

/-- Generic `VLProof` builder packing an edge graph `edgeAt`, its `PATH` witness table, and
acceptance bit `acceptAt` into witness string `1` of length `packTriLenTerm aTerm`. -/
def vl_pack_path_proof (aTerm : NumTerm) (edgeAt acceptAt : NumTerm → SigmaB0Form)
    (ha_mv : aTerm.maxVar = 0) (ha_str : ∀ U, U ≠ 0 → aTerm.hasStrVar U = false)
    (he_str : ∀ U, U ≠ 0 → (edgeAt (.var 1)).hasStrVar U = false)
    (hacc_str : ∀ U, U ≠ 0 → (acceptAt (.var 1)).hasStrVar U = false)
    (hEdgeShape : ∀ z, 1 < z →
      SameArithShapeEnv [] (updateEnv NumTerm.var 1 (.var z)) NumTerm.var
        (edgeAt (.var 1)) (edgeAt (.var z)))
    (hAccShape : ∀ z, 1 < z →
      SameArithShapeEnv [] (updateEnv NumTerm.var 1 (.var z)) NumTerm.var
        (acceptAt (.var 1)) (acceptAt (.var z))) :
    VLProof [] [] [.bExStr 1 (packTriLenTerm aTerm)
      (packedGraphSpec 1 aTerm edgeAt acceptAt (fun Y => pathFormShifted Y aTerm))] := by
  let eLen := NumTerm.mul aTerm aTerm
  let wLen := pathLenTerm aTerm aTerm
  let totLen := packTriLenTerm aTerm
  let E := 2; let W := 3; let Y := 4
  let outF := SigmaB0Form.bEx 1 aTerm (.and (.mem (.add (.mul aTerm aTerm) (.var 1)) W) (acceptAt (.var 1)))
  let kV := max 10 (outF.maxVar + 1)
  have hStr : ∀ U, U ≠ 0 → (NumTerm.mul aTerm aTerm).hasStrVar U = false ∧
      (pathLenTerm aTerm aTerm).hasStrVar U = false ∧
      (packTriLenTerm aTerm).hasStrVar U = false := fun U hU => by
    have h := ha_str U hU
    dsimp only [eLen, wLen, totLen, packTriLenTerm, pathLenTerm, NumTerm.hasStrVar]
    exact ⟨by simp [h], by simp [h], by simp [h]⟩
  have hSpecStr : ∀ U, U ≠ 0 → U ≠ 1 →
      (packedGraphSpec 1 aTerm edgeAt acceptAt (fun Z => pathFormShifted Z aTerm)).hasStrVar U = false :=
    fun U hU0 hU1 => by
      have hs := hStr U hU0
      have hp := pathFormShifted_hasStrVar 1 U aTerm hU1 (ha_str U hU0)
      dsimp only [packedGraphSpec, packTriOutIdx, SigmaB0Form.iff, SigmaB0Form.imp,
        SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
      simp [hs.2.1, ha_str U hU0, he_str U hU0, hacc_str U hU0, hp, hU1.symm]
  refine cnCompCut E eLen (edgeAt (.var 1)) 1
    (by dsimp only [eLen, NumTerm.maxVar]; omega)
    (hStr E (by decide)).1 (he_str E (by decide))
    (fun _ h => nomatch h) (fun _ h => nomatch h)
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      dsimp only [SigmaB1Form.hasStrVar]
      simp [(hStr E (by decide)).2.2, hSpecStr E (by decide) (by decide), show (1 : Nat) ≠ E by decide]) ?_
  refine .cutSigmaB1 W W wLen (pathForm E W aTerm aTerm)
    (fun p hp => by rcases List.mem_singleton.mp hp with rfl; exact ⟨by dsimp only; decide, (hStr W (by decide)).1⟩)
    (hStr W (by decide)).2.1
    (fun γ hγ => by
      rcases List.mem_singleton.mp hγ with rfl
      dsimp only [eLen, SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
      simp [ha_str W (by decide), he_str W (by decide), show E ≠ W by decide])
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      dsimp only [SigmaB1Form.hasStrVar]
      simp [(hStr W (by decide)).2.2, hSpecStr W (by decide) (by decide), show (1 : Nat) ≠ W by decide])
    (Or.inl rfl)
    (cnLiftSingleton _ _ _ (.pathAx rfl E W aTerm aTerm (by decide) (ha_str W (by decide)) (ha_str W (by decide)))) ?_
  rw [sigmaB0RenameStr_self]
  refine cnCompCut Y totLen (packTriPsi E W eLen wLen outF (.var kV)) kV
    (by dsimp only [totLen, packTriLenTerm, pathLenTerm, NumTerm.maxVar, kV]; omega)
    (hStr Y (by decide)).2.2
    (packTriPsi_hasStrVar E W Y eLen wLen outF (.var kV) (by decide) (by decide)
      (hStr Y (by decide)).1 (hStr Y (by decide)).2.1
      (by
        dsimp only [outF, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
        simp [ha_str Y (by decide), hacc_str Y (by decide), show W ≠ Y by decide]) rfl)
    (fun p hp => by
      rcases List.mem_cons.mp hp with rfl | h1
      · exact ⟨by dsimp only; decide, (hStr Y (by decide)).2.1⟩
      · rcases List.mem_singleton.mp h1 with rfl; exact ⟨by dsimp only; decide, (hStr Y (by decide)).1⟩)
    (fun γ hγ => by
      rcases List.mem_cons.mp hγ with rfl | h1
      · exact pathForm_hasStrVar E W Y aTerm aTerm (by decide) (by decide)
          (ha_str Y (by decide)) (ha_str Y (by decide))
      · rcases List.mem_singleton.mp h1 with rfl
        dsimp only [eLen, SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
        simp [ha_str Y (by decide), he_str Y (by decide), show E ≠ Y by decide])
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      dsimp only [SigmaB1Form.hasStrVar]
      simp [(hStr Y (by decide)).2.2, hSpecStr Y (by decide) (by decide), show (1 : Nat) ≠ Y by decide]) ?_
  refine .exStrRename 1 Y totLen _ List.mem_cons_self ?_
  have hRen : sigmaB0RenameStr 1 Y
      (packedGraphSpec 1 aTerm edgeAt acceptAt (fun Z => pathFormShifted Z aTerm)) =
      packedGraphSpec Y aTerm edgeAt acceptAt (fun Z => pathFormShifted Z aTerm) := by
    have h1 := numTermRenameStr_unused 1 Y aTerm (ha_str 1 (by decide))
    have h2 := sigmaB0RenameStr_unused 1 Y (edgeAt (.var 1)) (he_str 1 (by decide))
    have h3 := sigmaB0RenameStr_unused 1 Y (acceptAt (.var 1)) (hacc_str 1 (by decide))
    have h4 := sigmaB0RenameStr_pathFormShifted 1 Y aTerm (ha_str 1 (by decide))
    dsimp only [packedGraphSpec, packTriOutIdx, pathLenTerm, SigmaB0Form.iff, SigmaB0Form.imp,
      sigmaB0RenameStr, numTermRenameStr] at h4 ⊢
    simp [h1, h2, h3, h4]
  rw [hRen]
  refine cnV0ExtSingle ?_
  dsimp only [packedGraphSpec]
  have hEO := v0_transfer_edgeAndOut E W Y aTerm edgeAt acceptAt kV ha_mv hEdgeShape hAccShape
    (by dsimp [kV, outF]; omega)
  have hPF := v0_transfer_pathForm E W Y aTerm outF kV ha_mv (by dsimp [kV, outF]; omega)
  refine v0CutW _ hEO (by v0m) (v0AndL _ _ ?_)
  refine v0CutW (pathFormShifted Y aTerm) hPF (by v0m) ?_
  exact .andR _ _
    (v0W (.ax (.bAll 1 eLen (.iff (.mem (.var 1) Y) (edgeAt (.var 1))))) (by v0m) (by v0m))
    (.andR _ _ (v0W (.ax (pathFormShifted Y aTerm)) (by v0m) (by v0m))
      (v0W (.ax (.iff (.mem (packTriOutIdx aTerm) Y)
        (.bEx 1 aTerm (.and (.mem (.add eLen (.add (.mul aTerm aTerm) (.var 1))) Y)
          (acceptAt (.var 1)))))) (by v0m) (by v0m)))

/-- Generic `VNLProof` builder packing an edge graph `edgeAt`, its `CONN` witness table, and
acceptance bit `acceptAt` into witness string `1` of length `packTriLenTerm aTerm`. -/
def vnl_pack_conn_proof (aTerm : NumTerm) (edgeAt acceptAt : NumTerm → SigmaB0Form)
    (ha_mv : aTerm.maxVar = 0) (ha_str : ∀ U, U ≠ 0 → aTerm.hasStrVar U = false)
    (he_str : ∀ U, U ≠ 0 → (edgeAt (.var 1)).hasStrVar U = false)
    (hacc_str : ∀ U, U ≠ 0 → (acceptAt (.var 1)).hasStrVar U = false)
    (hEdgeShape : ∀ z, 1 < z →
      SameArithShapeEnv [] (updateEnv NumTerm.var 1 (.var z)) NumTerm.var
        (edgeAt (.var 1)) (edgeAt (.var z)))
    (hAccShape : ∀ z, 1 < z →
      SameArithShapeEnv [] (updateEnv NumTerm.var 1 (.var z)) NumTerm.var
        (acceptAt (.var 1)) (acceptAt (.var z))) :
    VNLProof [] [] [.bExStr 1 (packTriLenTerm aTerm)
      (packedGraphSpec 1 aTerm edgeAt acceptAt (fun Y => connFormShifted Y aTerm))] := by
  let eLen := NumTerm.mul aTerm aTerm
  let wLen := pathLenTerm aTerm aTerm
  let totLen := packTriLenTerm aTerm
  let E := 2; let W := 3; let Y := 4
  let outF := SigmaB0Form.bEx 1 aTerm (.and (.mem (.add (.mul aTerm aTerm) (.var 1)) W) (acceptAt (.var 1)))
  let kV := max 10 (outF.maxVar + 1)
  have hStr : ∀ U, U ≠ 0 → (NumTerm.mul aTerm aTerm).hasStrVar U = false ∧
      (pathLenTerm aTerm aTerm).hasStrVar U = false ∧
      (packTriLenTerm aTerm).hasStrVar U = false := fun U hU => by
    have h := ha_str U hU
    dsimp only [eLen, wLen, totLen, packTriLenTerm, pathLenTerm, NumTerm.hasStrVar]
    exact ⟨by simp [h], by simp [h], by simp [h]⟩
  have hSpecStr : ∀ U, U ≠ 0 → U ≠ 1 →
      (packedGraphSpec 1 aTerm edgeAt acceptAt (fun Z => connFormShifted Z aTerm)).hasStrVar U = false :=
    fun U hU0 hU1 => by
      have hs := hStr U hU0
      have hc := connFormShifted_hasStrVar 1 U aTerm hU1 (ha_str U hU0)
      dsimp only [packedGraphSpec, packTriOutIdx, SigmaB0Form.iff, SigmaB0Form.imp,
        SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
      simp [hs.2.1, ha_str U hU0, he_str U hU0, hacc_str U hU0, hc, hU1.symm]
  refine cnCompCut E eLen (edgeAt (.var 1)) 1
    (by dsimp only [eLen, NumTerm.maxVar]; omega)
    (hStr E (by decide)).1 (he_str E (by decide))
    (fun _ h => nomatch h) (fun _ h => nomatch h)
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      dsimp only [SigmaB1Form.hasStrVar]
      simp [(hStr E (by decide)).2.2, hSpecStr E (by decide) (by decide), show (1 : Nat) ≠ E by decide]) ?_
  refine .cutSigmaB1 W W wLen (connForm E W aTerm aTerm)
    (fun p hp => by rcases List.mem_singleton.mp hp with rfl; exact ⟨by dsimp only; decide, (hStr W (by decide)).1⟩)
    (hStr W (by decide)).2.1
    (fun γ hγ => by
      rcases List.mem_singleton.mp hγ with rfl
      dsimp only [eLen, SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
      simp [ha_str W (by decide), he_str W (by decide), show E ≠ W by decide])
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      dsimp only [SigmaB1Form.hasStrVar]
      simp [(hStr W (by decide)).2.2, hSpecStr W (by decide) (by decide), show (1 : Nat) ≠ W by decide])
    (Or.inl rfl)
    (cnLiftSingleton _ _ _ (.connAx rfl E W aTerm aTerm (by decide) (ha_str W (by decide)) (ha_str W (by decide)))) ?_
  rw [sigmaB0RenameStr_self]
  refine cnCompCut Y totLen (packTriPsi E W eLen wLen outF (.var kV)) kV
    (by dsimp only [totLen, packTriLenTerm, pathLenTerm, NumTerm.maxVar, kV]; omega)
    (hStr Y (by decide)).2.2
    (packTriPsi_hasStrVar E W Y eLen wLen outF (.var kV) (by decide) (by decide)
      (hStr Y (by decide)).1 (hStr Y (by decide)).2.1
      (by
        dsimp only [outF, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
        simp [ha_str Y (by decide), hacc_str Y (by decide), show W ≠ Y by decide]) rfl)
    (fun p hp => by
      rcases List.mem_cons.mp hp with rfl | h1
      · exact ⟨by dsimp only; decide, (hStr Y (by decide)).2.1⟩
      · rcases List.mem_singleton.mp h1 with rfl; exact ⟨by dsimp only; decide, (hStr Y (by decide)).1⟩)
    (fun γ hγ => by
      rcases List.mem_cons.mp hγ with rfl | h1
      · exact connForm_hasStrVar E W Y aTerm aTerm (by decide) (by decide)
          (ha_str Y (by decide)) (ha_str Y (by decide))
      · rcases List.mem_singleton.mp h1 with rfl
        dsimp only [eLen, SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
        simp [ha_str Y (by decide), he_str Y (by decide), show E ≠ Y by decide])
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      dsimp only [SigmaB1Form.hasStrVar]
      simp [(hStr Y (by decide)).2.2, hSpecStr Y (by decide) (by decide), show (1 : Nat) ≠ Y by decide]) ?_
  refine .exStrRename 1 Y totLen _ List.mem_cons_self ?_
  have hRen : sigmaB0RenameStr 1 Y
      (packedGraphSpec 1 aTerm edgeAt acceptAt (fun Z => connFormShifted Z aTerm)) =
      packedGraphSpec Y aTerm edgeAt acceptAt (fun Z => connFormShifted Z aTerm) := by
    have h1 := numTermRenameStr_unused 1 Y aTerm (ha_str 1 (by decide))
    have h2 := sigmaB0RenameStr_unused 1 Y (edgeAt (.var 1)) (he_str 1 (by decide))
    have h3 := sigmaB0RenameStr_unused 1 Y (acceptAt (.var 1)) (hacc_str 1 (by decide))
    have h4 := sigmaB0RenameStr_connFormShifted 1 Y aTerm (ha_str 1 (by decide))
    dsimp only [packedGraphSpec, packTriOutIdx, pathLenTerm, SigmaB0Form.iff, SigmaB0Form.imp,
      sigmaB0RenameStr, numTermRenameStr] at h4 ⊢
    simp [h1, h2, h3, h4]
  rw [hRen]
  refine cnV0ExtSingle ?_
  dsimp only [packedGraphSpec]
  have hEO := v0_transfer_edgeAndOut E W Y aTerm edgeAt acceptAt kV ha_mv hEdgeShape hAccShape
    (by dsimp [kV, outF]; omega)
  have hCF := v0_transfer_connForm E W Y aTerm outF kV ha_mv (by dsimp [kV, outF]; omega)
  refine v0CutW _ hEO (by v0m) (v0AndL _ _ ?_)
  refine v0CutW (connFormShifted Y aTerm) hCF (by v0m) ?_
  exact .andR _ _
    (v0W (.ax (.bAll 1 eLen (.iff (.mem (.var 1) Y) (edgeAt (.var 1))))) (by v0m) (by v0m))
    (.andR _ _ (v0W (.ax (connFormShifted Y aTerm)) (by v0m) (by v0m))
      (v0W (.ax (.iff (.mem (packTriOutIdx aTerm) Y)
        (.bEx 1 aTerm (.and (.mem (.add eLen (.add (.mul aTerm aTerm) (.var 1))) Y)
          (acceptAt (.var 1)))))) (by v0m) (by v0m)))


end PNP.VLVNLSecondOrder
