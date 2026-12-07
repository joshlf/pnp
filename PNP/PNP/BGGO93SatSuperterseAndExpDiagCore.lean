/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BGGO93ExpDiagAndCnfCore

/-!
# `SAT` Superterseness Collapse (`P = NP`) via Bit-Indexed OR-Compression

This module completes the flagship polynomial-time collapse theorem of Richard Beigel, William I.
Gasarch, John Gill, and James C. Owings Jr., *Terse, Superterse, and Verbose Sets* (*Information
and Computation* 103(1):68–85, 1993, doi:10.1006/inco.1993.1014):

Given any constant `n ≥ 1` and any oracle-free polynomial-time `(n, 2 ^ n - 1)`-enumerator for
`CNF_SAT` (in particular, from `¬ IsPSuperterse CNF_SAT` via
`bggo93_not_superterse_implies_lt_two_pow_enum`), iterating variable self-reduction while pruning
every `2 ^ n`-formula frontier via `n` bit-indexed Tseitin-style disjunctions (`orDisjBitProg`,
`encodeCnfProg`, `pruneFrontierProg`) maintains a frontier of size strictly below `2 ^ n` at every
level, deciding `CNF_SAT` in pure `InP` (`bggo93_sat_enum_implies_inP`,
`bggo93_sat_not_superterse_implies_sat_inP`). Under `NP`-completeness of `CNF_SAT`, this yields
`bggo93_sat_not_superterse_implies_P_eq_NP` and its contrapositive
`bggo93_P_ne_NP_implies_sat_superterse`.
-/

namespace PNP.BGGO93SatSuperterseAndExpDiagCore

open PNP.BGGO93TerseSuperterseEnumCore
open PNP.BGGO93ExpDiagAndCnfCore

/-! ### Bounded Oracle-Free Evaluation Combinators (`EvalB`) & CNF `OracleProg` Primitives -/

private def EvalB (env : List Val) (p : OracleProg) (v : Val) (B : Nat) : Prop :=
  ∃ s, s ≤ B ∧ EvalTo none [] env p v s 0 []

private theorem EvalB.mono {env p v B₁ B₂} (h : EvalB env p v B₁) (hle : B₁ ≤ B₂) :
    EvalB env p v B₂ := let ⟨s, hs, he⟩ := h; ⟨s, le_trans hs hle, he⟩

private theorem EvalB.cast {env p v₁ v₂ B₁ B₂} (h : EvalB env p v₁ B₁) (hv : v₁ = v₂)
    (hb : B₁ ≤ B₂) : EvalB env p v₂ B₂ := hv ▸ h.mono hb

private theorem EvalB.nil {env} : EvalB env .nil .nil 1 := ⟨1, le_refl _, EvalTo.nil⟩

private theorem EvalB.bit {env b} : EvalB env (.bit b) (.bit b) 1 := ⟨1, le_refl _, EvalTo.bit⟩

private theorem EvalB.var {env i v} (heq : env.getD i .nil = v) :
    EvalB env (.var i) v (1 + v.size) := ⟨1 + v.size, le_refl _, by rw [← heq]; exact EvalTo.var⟩

private theorem EvalB.unOp {env op e v B1} (he : EvalB env e v B1) :
    EvalB env (.unOp op e) (op.apply v) (1 + B1 + (op.apply v).size) :=
  let ⟨_, hs, hev⟩ := he; ⟨_, by omega, EvalTo.unOp hev⟩

private theorem EvalB.binOp {env op a b va vb B1 B2} (ha : EvalB env a va B1)
    (hb : EvalB env b vb B2) :
    EvalB env (.binOp op a b) (op.apply va vb) (1 + B1 + B2 + (op.apply va vb).size) :=
  let ⟨s1, h1, hae⟩ := ha; let ⟨s2, h2, hbe⟩ := hb
  ⟨1 + s1 + s2 + (op.apply va vb).size, by omega, by
    simpa only [Nat.add_zero] using EvalTo.binOp (op := op) hae hbe⟩

private theorem EvalB.pair {env a b va vb B1 B2} (ha : EvalB env a va B1)
    (hb : EvalB env b vb B2) :
    EvalB env (.pair a b) (Val.pair va vb) (1 + B1 + B2 + (Val.pair va vb).size) :=
  EvalB.binOp (op := .pair) ha hb

private theorem EvalB.letIn {env r b vr vb B1 B2} (hr : EvalB env r vr B1)
    (hb : EvalB (vr :: env) b vb B2) : EvalB env (.letIn r b) vb (1 + B1 + B2) :=
  let ⟨s1, h1, hre⟩ := hr; let ⟨s2, h2, hbe⟩ := hb
  ⟨1 + s1 + s2, by omega, by simpa only [Nat.add_zero] using EvalTo.letIn hre hbe⟩

private theorem EvalB.condT {env c t fBr vc vb B1 B2} (hc : EvalB env c vc B1)
    (hT : vc.isTrue = true) (hb : EvalB env t vb B2) :
    EvalB env (.cond c t fBr) vb (1 + B1 + B2) :=
  let ⟨s1, h1, hce⟩ := hc; let ⟨s2, h2, hbe⟩ := hb
  ⟨1 + s1 + s2, by omega, by
    simpa only [Nat.add_zero] using EvalTo.cond (fBr := fBr) hce (by simpa [hT] using hbe)⟩

private theorem EvalB.condF {env c t fBr vc vb B1 B2} (hc : EvalB env c vc B1)
    (hF : vc.isTrue = false) (hb : EvalB env fBr vb B2) :
    EvalB env (.cond c t fBr) vb (1 + B1 + B2) :=
  let ⟨s1, h1, hce⟩ := hc; let ⟨s2, h2, hbe⟩ := hb
  ⟨1 + s1 + s2, by omega, by
    simpa only [Nat.add_zero] using EvalTo.cond (t := t) hce (by simpa [hF] using hbe)⟩

private theorem EvalB.constNat {env k} :
    EvalB env (OracleProg.constNat k) (natToVal k) (constValSteps (natToVal k)) :=
  ⟨_, le_refl _, EvalTo.constNat k⟩

private theorem EvalB.foldList_inv {α β : Type} {env : List Val} {xs init step : OracleProg}
    {encA : α → Val} {encB : β → Val} {f : β → α → β} {Inv : List α → β → Prop} {S Bxs Bi B : Nat}
    {es : List α} {a0 : β}
    (hxs : EvalB env xs (listToVal (es.map encA)) Bxs) (hi : EvalB env init (encB a0) Bi)
    (hinv0 : Inv es a0)
    (hinv : ∀ hd tl acc, Inv (hd :: tl) acc → Inv tl (f acc hd))
    (hstep : ∀ hd tl acc, Inv (hd :: tl) acc →
      EvalB (encA hd :: encB acc :: env) step (encB (f acc hd)) S)
    (hB : 1 + Bxs + Bi + es.length * (S + 1) ≤ B) :
    EvalB env (.foldList xs init step) (encB (es.foldl f a0)) B := by
  have hloop : ∀ (ls : List α) (acc : β), Inv ls acc →
      ∃ s, s ≤ ls.length * (S + 1) ∧
        FoldListTo none [] env step (ls.map encA) (encB acc) (encB (ls.foldl f acc)) s 0 [] := by
    intro ls; induction ls with
    | nil => intro acc _; exact ⟨0, by simp, FoldListTo.nil⟩
    | cons hd tl ih =>
      intro acc hia
      obtain ⟨s1, hs1, h1⟩ := hstep hd tl acc hia
      obtain ⟨s2, hs2, h2⟩ := ih (f acc hd) (hinv hd tl acc hia)
      have hd1 : (tl.length + 1) * (S + 1) = tl.length * (S + 1) + (S + 1) := by ring
      exact ⟨1 + s1 + s2, by simp only [List.length_cons] at hd1 ⊢; omega,
        by simpa only [List.foldl_cons, List.map_cons, Nat.add_zero] using FoldListTo.cons h1 h2⟩
  obtain ⟨sxs, hsxs, hxev⟩ := hxs; obtain ⟨si, hsi, hiev⟩ := hi
  obtain ⟨sf, hsf, hfev⟩ := hloop es a0 hinv0
  exact ⟨1 + sxs + si + sf, by omega, by
    simpa only [Nat.add_zero] using
      EvalTo.foldList hxev hiev (by simpa [valToList_listToVal] using hfev)⟩

private def iterNat {β : Type} (f : Nat → β → β) (k : Nat) : Nat → β → β
  | 0, acc => acc
  | c + 1, acc => iterNat f (k + 1) c (f k acc)

private theorem EvalB.foldNat_inv {β : Type} {env : List Val} {bound init step : OracleProg}
    {encB : β → Val} {f : Nat → β → β} {Inv : Nat → β → Prop} {N S Bb Bi B : Nat} {a0 : β}
    (hb : EvalB env bound (natToVal N) Bb) (hi : EvalB env init (encB a0) Bi)
    (hinv0 : Inv 0 a0) (hinv : ∀ k acc, k < N → Inv k acc → Inv (k + 1) (f k acc))
    (hstep : ∀ k acc, k < N → Inv k acc →
      EvalB (natToVal k :: encB acc :: env) step (encB (f k acc)) S)
    (hB : 1 + Bb + Bi + N * (S + 1) ≤ B) :
    EvalB env (.foldNat bound init step) (encB (iterNat f 0 N a0)) B := by
  have hloop : ∀ (c k : Nat) (acc : β), k + c = N → Inv k acc →
      ∃ s, s ≤ c * (S + 1) ∧
        FoldNatTo none [] env step k c (encB acc) (encB (iterNat f k c acc)) s 0 [] := by
    intro c; induction c with
    | zero => intro k acc _ _; exact ⟨0, by simp, FoldNatTo.zero⟩
    | succ c ih =>
      intro k acc hkc hik
      obtain ⟨s1, hs1, h1⟩ := hstep k acc (by omega) hik
      obtain ⟨s2, hs2, h2⟩ := ih (k + 1) (f k acc) (by omega) (hinv k acc (by omega) hik)
      have hd1 : (c + 1) * (S + 1) = c * (S + 1) + (S + 1) := by ring
      exact ⟨1 + s1 + s2, by omega,
        by simpa only [iterNat, Nat.add_zero] using FoldNatTo.succ h1 h2⟩
  obtain ⟨sb, hsb, hbev⟩ := hb; obtain ⟨si, hsi, hiev⟩ := hi
  obtain ⟨sf, hsf, hfev⟩ := hloop N 0 a0 (by omega) hinv0
  exact ⟨1 + sb + si + sf, by omega, by
    simpa only [Nat.add_zero] using
      EvalTo.foldNat hbev hiev (by simpa [valToNat_natToVal] using hfev)⟩

private theorem size_decStateToVal_le (st : CnfDecState) :
    (decStateToVal st).size ≤
      4 * (CNF.weight st.clauses + (st.curClause.map Lit.weight).sum + 2 * st.curVar) + 20 := by
  simp only [decStateToVal, Val.size]
  have h1 := size_natToVal_le_linear st.curVar
  have h2 := size_clauseToVal_le st.curClause
  have h3 := size_cnfToVal_le st.clauses
  simp only [Clause.weight] at h2; omega

private theorem Val.isTrue_bit (b : Bool) : (Val.bit b).isTrue = b := by cases b <;> rfl

private theorem natToVal_ne_nil {n : Nat} (h : n ≠ 0) : natToVal n ≠ .nil :=
  fun he => h (by have := congrArg valToNat he; simpa [valToNat] using this)

private theorem natToVal_ne_of_ne {a b : Nat} (h : a ≠ b) : natToVal a ≠ natToVal b :=
  fun he => h (by have := congrArg valToNat he; simpa using this)

private theorem evalB_cnfDecStepProg {env} (st : CnfDecState) (b : Bool) (W : Nat)
    (hW : CNF.weight st.clauses + (st.curClause.map Lit.weight).sum + 2 * st.curVar ≤ W) :
    EvalB (.bit b :: decStateToVal st :: env) cnfDecStepProg
      (decStateToVal (cnfDecStep st b)) (180 * W + 900) := by
  let stV := decStateToVal st
  let env0 := Val.bit b :: stV :: env
  have hstSz : stV.size ≤ 4 * W + 20 := le_trans (size_decStateToVal_le st) (by omega)
  have hclSz : (clauseToVal st.curClause).size ≤ 3 * W + 6 := by
    have := size_clauseToVal_le st.curClause; simp only [Clause.weight] at this; omega
  have hcsSz : (cnfToVal st.clauses).size ≤ 4 * W + 1 :=
    le_trans (size_cnfToVal_le st.clauses) (by omega)
  have hvSz : (natToVal st.curVar).size ≤ W + 1 :=
    le_trans (size_natToVal_le_linear st.curVar) (by omega)
  have hv1Sz : (natToVal (st.curVar + 1)).size ≤ W + 3 :=
    le_trans (size_natToVal_le_linear (st.curVar + 1)) (by omega)
  have hc1 : constValSteps (natToVal 1) ≤ 9 := by
    have := constValSteps_le (natToVal 1); have := size_natToVal_le_linear 1; nlinarith
  have hok := EvalB.unOp (op := .fst) (EvalB.var (env := env0) (i := 1) (v := stV) rfl)
  cases hokB : st.ok with
  | false =>
    exact (EvalB.condF hok (by simp [stV, decStateToVal, UnOp.apply, hokB, Val.isTrue])
      (EvalB.var (env := env0) (i := 1) (v := stV) rfl)).cast
      (by simp [stV, cnfDecStep, hokB]) (by simp [stV, decStateToVal, UnOp.apply, Val.size]; omega)
  | true =>
    have he1 := EvalB.unOp (op := .fst) (EvalB.unOp (op := .snd)
      (EvalB.var (env := env0) (i := 1) (v := stV) rfl))
    let env1 := UnOp.apply .fst (UnOp.apply .snd stV) :: env0
    have he2 := EvalB.unOp (op := .fst) (EvalB.unOp (op := .snd) (EvalB.unOp (op := .snd)
      (EvalB.var (env := env1) (i := 2) (v := stV) rfl)))
    let env2 := UnOp.apply .fst (UnOp.apply .snd (UnOp.apply .snd stV)) :: env1
    have he3 := EvalB.unOp (op := .fst) (EvalB.unOp (op := .snd) (EvalB.unOp (op := .snd)
      (EvalB.unOp (op := .snd) (EvalB.var (env := env2) (i := 3) (v := stV) rfl))))
    let env3 := UnOp.apply .fst (UnOp.apply .snd (UnOp.apply .snd (UnOp.apply .snd stV))) :: env2
    have he4 := EvalB.unOp (op := .fst) (EvalB.unOp (op := .snd) (EvalB.unOp (op := .snd)
      (EvalB.unOp (op := .snd) (EvalB.unOp (op := .snd)
        (EvalB.var (env := env3) (i := 4) (v := stV) rfl)))))
    let env4 := UnOp.apply .fst (UnOp.apply .snd (UnOp.apply .snd
      (UnOp.apply .snd (UnOp.apply .snd stV)))) :: env3
    have he5 := EvalB.unOp (op := .snd) (EvalB.unOp (op := .snd) (EvalB.unOp (op := .snd)
      (EvalB.unOp (op := .snd) (EvalB.unOp (op := .snd)
        (EvalB.var (env := env4) (i := 5) (v := stV) rfl)))))
    let env5 := UnOp.apply .snd (UnOp.apply .snd (UnOp.apply .snd
      (UnOp.apply .snd (UnOp.apply .snd stV)))) :: env4
    have hs1 : (UnOp.apply .snd stV).size ≤ stV.size := by simp [stV, decStateToVal, UnOp.apply, Val.size]
    have hs2 : (UnOp.apply .snd (UnOp.apply .snd stV)).size ≤ stV.size := by
      simp [stV, decStateToVal, UnOp.apply, Val.size]; omega
    have hs3 : (UnOp.apply .snd (UnOp.apply .snd (UnOp.apply .snd stV))).size ≤ stV.size := by
      simp [stV, decStateToVal, UnOp.apply, Val.size]; omega
    have hs4 : (UnOp.apply .snd (UnOp.apply .snd (UnOp.apply .snd
        (UnOp.apply .snd stV)))).size ≤ stV.size := by
      simp [stV, decStateToVal, UnOp.apply, Val.size]; omega
    have hph := EvalB.var (env := env5) (i := 4) (v := .bit st.phase) rfl
    have hpb := EvalB.var (env := env5) (i := 3) (v := .bit st.prevBit) rfl
    have hbv := EvalB.var (env := env5) (i := 5) (v := .bit b) rfl
    have hcv := EvalB.var (env := env5) (i := 2) (v := natToVal st.curVar) rfl
    have hcl := EvalB.var (env := env5) (i := 1) (v := clauseToVal st.curClause) rfl
    have hcs := EvalB.var (env := env5) (i := 0) (v := cnfToVal st.clauses) rfl
    have hinner : EvalB env5
        (.cond (.var 4) (.cond (.var 3) (.cond (.var 5)
          (.pair (.bit true) (.pair (.bit false) (.pair (.bit false)
            (.pair (.natAdd (.var 2) (OracleProg.constNat 1)) (.pair (.var 1) (.var 0))))))
          (.pair (.bit true) (.pair (.bit false) (.pair (.bit false)
            (.pair .nil (.pair (.pair (.pair (.var 2) (.bit true)) (.var 1)) (.var 0)))))))
          (.cond (.var 5) (.pair (.bit true) (.pair (.bit false) (.pair (.bit false)
            (.pair .nil (.pair (.pair (.pair (.var 2) (.bit false)) (.var 1)) (.var 0))))))
            (.cond (.eqVal (.var 2) .nil)
              (.pair (.bit true) (.pair (.bit false) (.pair (.bit false)
                (.pair .nil (.pair .nil (.pair (.var 1) (.var 0)))))))
              (.pair (.bit false) (.pair (.bit false) (.pair (.bit false)
                (.pair (.var 2) (.pair (.var 1) (.var 0)))))))))
        (.pair (.bit true) (.pair (.bit true) (.pair (.var 5)
          (.pair (.var 2) (.pair (.var 1) (.var 0)))))))
        (decStateToVal (cnfDecStep st b)) (80 * W + 300) := by
      cases hphB : st.phase with
      | false =>
        exact (EvalB.condF hph (by simp [hphB, Val.isTrue])
          (EvalB.pair EvalB.bit (EvalB.pair EvalB.bit (EvalB.pair hbv
            (EvalB.pair hcv (EvalB.pair hcl hcs)))))).cast
          (by simp [cnfDecStep, hokB, hphB, decStateToVal])
          (by simp [Val.size]; omega)
      | true =>
        cases hpbB : st.prevBit with
        | true =>
          cases b with
          | true =>
            have hadd := EvalB.binOp (op := .natAdd) hcv (EvalB.constNat (k := 1))
            exact (EvalB.condT hph (by simp [hphB, Val.isTrue])
              (EvalB.condT hpb (by simp [hpbB, Val.isTrue])
                (EvalB.condT hbv (by simp [Val.isTrue])
                  (EvalB.pair EvalB.bit (EvalB.pair EvalB.bit (EvalB.pair EvalB.bit
                    (EvalB.pair hadd (EvalB.pair hcl hcs)))))))).cast
              (by simp [cnfDecStep, hokB, hphB, hpbB, decStateToVal, BinOp.apply])
              (by simp [BinOp.apply, Val.size]; omega)
          | false =>
            exact (EvalB.condT hph (by simp [hphB, Val.isTrue])
              (EvalB.condT hpb (by simp [hpbB, Val.isTrue])
                (EvalB.condF hbv (by simp [Val.isTrue])
                  (EvalB.pair EvalB.bit (EvalB.pair EvalB.bit (EvalB.pair EvalB.bit
                    (EvalB.pair EvalB.nil (EvalB.pair
                      (EvalB.pair (EvalB.pair hcv EvalB.bit) hcl) hcs)))))))).cast
              (by simp [cnfDecStep, hokB, hphB, hpbB, decStateToVal, natToVal_zero,
                clauseToVal, litToVal, listToVal])
              (by simp [Val.size]; omega)
        | false =>
          cases b with
          | true =>
            exact (EvalB.condT hph (by simp [hphB, Val.isTrue])
              (EvalB.condF hpb (by simp [hpbB, Val.isTrue])
                (EvalB.condT hbv (by simp [Val.isTrue])
                  (EvalB.pair EvalB.bit (EvalB.pair EvalB.bit (EvalB.pair EvalB.bit
                    (EvalB.pair EvalB.nil (EvalB.pair
                      (EvalB.pair (EvalB.pair hcv EvalB.bit) hcl) hcs)))))))).cast
              (by simp [cnfDecStep, hokB, hphB, hpbB, decStateToVal, natToVal_zero,
                clauseToVal, litToVal, listToVal])
              (by simp [Val.size]; omega)
          | false =>
            have heq0 := EvalB.binOp (op := .eqVal) hcv EvalB.nil
            by_cases h0 : st.curVar = 0
            · exact (EvalB.condT hph (by simp [hphB, Val.isTrue])
                (EvalB.condF hpb (by simp [hpbB, Val.isTrue])
                  (EvalB.condF hbv (by simp [Val.isTrue])
                    (EvalB.condT heq0 (by simp [BinOp.apply, h0, Val.isTrue])
                      (EvalB.pair EvalB.bit (EvalB.pair EvalB.bit (EvalB.pair EvalB.bit
                        (EvalB.pair EvalB.nil (EvalB.pair EvalB.nil (EvalB.pair hcl hcs)))))))))).cast
                (by simp [cnfDecStep, hokB, hphB, hpbB, h0, decStateToVal, natToVal_zero,
                  clauseToVal, cnfToVal, listToVal])
                (by simp [BinOp.apply, Val.size]; omega)
            · exact (EvalB.condT hph (by simp [hphB, Val.isTrue_bit])
                (EvalB.condF hpb (by simp [hpbB, Val.isTrue_bit])
                  (EvalB.condF hbv (by simp [Val.isTrue_bit])
                    (EvalB.condF heq0 (by simp [BinOp.apply, Val.isTrue_bit, natToVal_ne_nil h0])
                      (EvalB.pair EvalB.bit (EvalB.pair EvalB.bit (EvalB.pair EvalB.bit
                        (EvalB.pair hcv (EvalB.pair hcl hcs))))))))).cast
                (by simp [cnfDecStep, hokB, hphB, hpbB, h0, decStateToVal])
                (by simp [BinOp.apply, Val.size]; omega)
    exact (EvalB.condT hok (by simp [stV, decStateToVal, UnOp.apply, hokB, Val.isTrue])
      (EvalB.letIn he1 (EvalB.letIn he2 (EvalB.letIn he3 (EvalB.letIn he4 (EvalB.letIn he5 hinner)))))).mono
      (by simp [stV, decStateToVal, UnOp.apply, Val.size] at hstSz hs1 hs2 hs3 hs4 ⊢; omega)

/-- Exact evaluation and quadratic step bound for `decodeCnfProg`. -/
theorem evalTo_decodeCnfProg {env} (wIdx : Nat) (w : Word)
    (hw : env.getD wIdx .nil = wordToVal w) :
    ∃ s : Nat, s ≤ (w.length + 1) * (220 * w.length + 1200) ∧
      EvalTo none [] env (decodeCnfProg wIdx)
        (match CNF.decode w with
         | some φ => Val.pair (.bit true) (cnfToVal φ)
         | none => Val.pair (.bit false) .nil)
        s 0 [] := by
  let stW (st : CnfDecState) : Nat :=
    CNF.weight st.clauses + (st.curClause.map Lit.weight).sum + 2 * st.curVar +
      (if st.phase then 1 else 0)
  have hstStep : ∀ st b, stW (cnfDecStep st b) ≤ stW st + 1 := by
    intro st b; dsimp only [cnfDecStep, stW]
    cases st.ok
    · simp
    · cases st.phase
      · simp
      · cases st.prevBit <;> cases b <;> dsimp only
        · by_cases h0 : st.curVar = 0
          · simp [h0, CNF.weight, Clause.weight]; omega
          · simp [h0]; omega
        · simp [Lit.weight]; omega
        · simp [Lit.weight]; omega
        · simp; omega
  have hwordList : ∀ ws : Word, wordToVal ws = listToVal (ws.map Val.bit) := by
    intro ws; induction ws with | nil => rfl | cons b bs ih => simp [wordToVal, listToVal, ih]
  have hfold : EvalB env
      (.foldList (.var wIdx)
        (.pair (.bit true) (.pair (.bit false) (.pair (.bit false) (.pair .nil (.pair .nil .nil)))))
        cnfDecStepProg)
      (decStateToVal (cnfDecRun w)) (w.length * (180 * w.length + 910) + 4 * w.length + 60) :=
    EvalB.foldList_inv (encA := Val.bit) (encB := decStateToVal) (f := cnfDecStep)
      (Inv := fun bs st => stW st + bs.length ≤ w.length) (S := 180 * w.length + 900)
      (es := w) (a0 := cnfDecInit)
      (EvalB.var (hw.trans (hwordList w)))
      ((EvalB.pair EvalB.bit (EvalB.pair EvalB.bit (EvalB.pair EvalB.bit
        (EvalB.pair EvalB.nil (EvalB.pair EvalB.nil EvalB.nil))))).cast
        (by simp [decStateToVal, cnfDecInit, natToVal_zero, clauseToVal, cnfToVal, listToVal])
        (le_refl _))
      (by simp [stW, cnfDecInit, CNF.weight])
      (fun b bs st h => by have := hstStep st b; simp only [List.length_cons] at h; omega)
      (fun b bs st h => evalB_cnfDecStepProg st b w.length (by dsimp only [stW] at h; omega))
      (by have hlen := size_wordToVal w; rw [← hwordList w]
          have hd : w.length * (180 * w.length + 900 + 1) ≤ w.length * (180 * w.length + 910) :=
            Nat.mul_le_mul_left _ (by omega)
          simp [Val.size]; omega)
  let st := cnfDecRun w
  have hstW : stW st ≤ w.length := by
    have hgen : ∀ (bs : Word) (s0 : CnfDecState), stW (bs.foldl cnfDecStep s0) ≤ stW s0 + bs.length := by
      intro bs; induction bs with
      | nil => intro s0; simp
      | cons b tl ih => intro s0; dsimp only [List.foldl_cons]
                        have := ih (cnfDecStep s0 b); have := hstStep s0 b; simp; omega
    have h0 := hgen w cnfDecInit
    have hi : stW cnfDecInit = 0 := by simp [stW, cnfDecInit, CNF.weight]
    dsimp only [st, cnfDecRun]; omega
  have hstSz : (decStateToVal st).size ≤ 4 * w.length + 20 :=
    le_trans (size_decStateToVal_le st) (by dsimp only [stW] at hstW; omega)
  have hcsSz : (cnfToVal st.clauses).size ≤ 4 * w.length + 1 :=
    le_trans (size_cnfToVal_le st.clauses) (by dsimp only [stW] at hstW; omega)
  have hcvSz : (natToVal st.curVar).size ≤ w.length + 1 :=
    le_trans (size_natToVal_le_linear st.curVar) (by dsimp only [stW] at hstW; omega)
  have hclSz : (clauseToVal st.curClause).size ≤ 3 * w.length + 6 := by
    have := size_clauseToVal_le st.curClause; simp only [Clause.weight] at this
    dsimp only [stW] at hstW; omega
  let env1 := decStateToVal st :: env
  have hv0 := EvalB.var (env := env1) (i := 0) (v := decStateToVal st) rfl
  have hokE := EvalB.unOp (op := .fst) hv0
  have hphE := EvalB.unOp (op := .boolNot) (EvalB.unOp (op := .fst) (EvalB.unOp (op := .snd) hv0))
  have hcvE := EvalB.binOp (op := .eqVal)
    (EvalB.unOp (op := .fst) (EvalB.unOp (op := .snd) (EvalB.unOp (op := .snd) (EvalB.unOp (op := .snd) hv0))))
    EvalB.nil
  have hclE := EvalB.unOp (op := .boolNot) (EvalB.unOp (op := .isPair)
    (EvalB.unOp (op := .fst) (EvalB.unOp (op := .snd) (EvalB.unOp (op := .snd)
      (EvalB.unOp (op := .snd) (EvalB.unOp (op := .snd) hv0))))))
  have hcsE := EvalB.unOp (op := .snd) (EvalB.unOp (op := .snd) (EvalB.unOp (op := .snd)
    (EvalB.unOp (op := .snd) (EvalB.unOp (op := .snd) hv0))))
  have hs1 : (UnOp.apply .snd (decStateToVal st)).size ≤ (decStateToVal st).size := by
    simp [decStateToVal, UnOp.apply, Val.size]
  have hs2 : (UnOp.apply .snd (UnOp.apply .snd (decStateToVal st))).size ≤ (decStateToVal st).size := by
    simp [decStateToVal, UnOp.apply, Val.size]; omega
  have hs3 : (UnOp.apply .snd (UnOp.apply .snd (UnOp.apply .snd (decStateToVal st)))).size ≤
      (decStateToVal st).size := by simp [decStateToVal, UnOp.apply, Val.size]; omega
  have hs4 : (UnOp.apply .snd (UnOp.apply .snd (UnOp.apply .snd (UnOp.apply .snd
      (decStateToVal st))))).size ≤ (decStateToVal st).size := by
    simp [decStateToVal, UnOp.apply, Val.size]; omega
  have hclEq : (!(UnOp.apply .isPair (clauseToVal st.curClause)).isTrue) = st.curClause.isEmpty := by
    cases st.curClause <;> simp [clauseToVal, listToVal, UnOp.apply, Val.isTrue]
  have hclIsSz : (UnOp.apply .isPair (clauseToVal st.curClause)).size = 1 := by
    cases clauseToVal st.curClause <;> rfl
  let condB : Bool := st.ok && !st.phase && (st.curVar == 0) && st.curClause.isEmpty
  have hcond : EvalB env1
      (.cond (.fst (.var 0))
        (.cond (.boolNot (.fst (.snd (.var 0))))
          (.cond (.eqVal (.fst (.snd (.snd (.snd (.var 0))))) .nil)
            (.boolNot (.isPair (.fst (.snd (.snd (.snd (.snd (.var 0)))))))) (.bit false))
          (.bit false)) (.bit false))
      (.bit condB) (100 * w.length + 450) := by
    cases h1 : st.ok with
    | false =>
      exact (EvalB.condF hokE (by simp [decStateToVal, UnOp.apply, h1, Val.isTrue]) EvalB.bit).cast
        (by simp [condB, h1]) (by simp [decStateToVal, UnOp.apply, Val.size]; omega)
    | true =>
      cases h2 : st.phase with
      | true =>
        exact (EvalB.condT hokE (by simp [decStateToVal, UnOp.apply, h1, Val.isTrue])
          (EvalB.condF hphE (by simp [decStateToVal, UnOp.apply, h2, Val.isTrue]) EvalB.bit)).cast
          (by simp [condB, h1, h2]) (by simp [decStateToVal, UnOp.apply, Val.size] at hs1 ⊢; omega)
      | false =>
        by_cases h3 : st.curVar = 0
        · exact (EvalB.condT hokE (by simp [decStateToVal, UnOp.apply, h1, Val.isTrue_bit])
            (EvalB.condT hphE (by simp [decStateToVal, UnOp.apply, h2, Val.isTrue_bit])
              (EvalB.condT hcvE
                (by simp [decStateToVal, UnOp.apply, BinOp.apply, h3, Val.isTrue_bit])
                hclE))).cast
            (by change Val.bit (!(UnOp.apply .isPair (clauseToVal st.curClause)).isTrue) = .bit condB
                simp [condB, h1, h2, h3, hclEq])
            (by have hfst1 : (UnOp.apply .fst (UnOp.apply .snd (UnOp.apply .snd
                    (UnOp.apply .snd (decStateToVal st))))).size = (natToVal st.curVar).size := rfl
                have hfst2 : (UnOp.apply .fst (UnOp.apply .snd (UnOp.apply .snd (UnOp.apply .snd
                    (UnOp.apply .snd (decStateToVal st)))))).size = (clauseToVal st.curClause).size := rfl
                have his2 : (UnOp.apply .isPair (UnOp.apply .fst (UnOp.apply .snd (UnOp.apply .snd
                    (UnOp.apply .snd (UnOp.apply .snd (decStateToVal st))))))).size = 1 := hclIsSz
                have hnot2 : (UnOp.apply .boolNot (UnOp.apply .isPair (UnOp.apply .fst (UnOp.apply .snd
                    (UnOp.apply .snd (UnOp.apply .snd (UnOp.apply .snd (decStateToVal st)))))))).size = 1 := rfl
                simp [decStateToVal, UnOp.apply, BinOp.apply, Val.size] at hs1 hs2 hs3 hs4 hfst1 hfst2 his2 hnot2 ⊢
                omega)
        · exact (EvalB.condT hokE (by simp [decStateToVal, UnOp.apply, h1, Val.isTrue_bit])
            (EvalB.condT hphE (by simp [decStateToVal, UnOp.apply, h2, Val.isTrue_bit])
              (EvalB.condF hcvE
                (by simp [decStateToVal, UnOp.apply, BinOp.apply, Val.isTrue_bit, natToVal_ne_nil h3])
                EvalB.bit))).cast
            (by simp [condB, h1, h2, h3])
            (by have hfst1 : (UnOp.apply .fst (UnOp.apply .snd (UnOp.apply .snd
                    (UnOp.apply .snd (decStateToVal st))))).size = (natToVal st.curVar).size := rfl
                simp [decStateToVal, UnOp.apply, BinOp.apply, Val.size] at hs1 hs2 hs3 hfst1 ⊢
                omega)
  have hfin : EvalB env1
      (.cond (.cond (.fst (.var 0))
        (.cond (.boolNot (.fst (.snd (.var 0))))
          (.cond (.eqVal (.fst (.snd (.snd (.snd (.var 0))))) .nil)
            (.boolNot (.isPair (.fst (.snd (.snd (.snd (.snd (.var 0)))))))) (.bit false))
          (.bit false)) (.bit false))
        (.pair (.bit true) (.snd (.snd (.snd (.snd (.snd (.var 0)))))))
        (.pair (.bit false) .nil))
      (match CNF.decode w with
       | some φ => Val.pair (.bit true) (cnfToVal φ)
       | none => Val.pair (.bit false) .nil)
      (160 * w.length + 700) := by
    cases hcb : condB with
    | true =>
      have hdec : CNF.decode w = some st.clauses := by
        unfold CNF.decode; dsimp only
        change (if condB = true then some st.clauses else none) = _; simp [hcb]
      exact (EvalB.condT hcond (by simp [hcb, Val.isTrue]) (EvalB.pair EvalB.bit hcsE)).cast
        (by simp [hdec, decStateToVal, UnOp.apply])
        (by simp [decStateToVal, UnOp.apply, Val.size] at hs1 hs2 hs3 hs4 ⊢; omega)
    | false =>
      have hdec : CNF.decode w = none := by
        unfold CNF.decode; dsimp only
        change (if condB = true then _ else _) = none; simp [hcb]
      exact (EvalB.condF hcond (by simp [hcb, Val.isTrue]) (EvalB.pair EvalB.bit EvalB.nil)).cast
        (by simp [hdec]) (by simp [Val.size]; omega)
  exact (EvalB.letIn hfold hfin).mono (by
    have hdist : (w.length + 1) * (220 * w.length + 1200) =
        w.length * (220 * w.length + 1200) + (220 * w.length + 1200) := by ring
    have h1 : w.length * (180 * w.length + 910) ≤ w.length * (220 * w.length + 1200) :=
      Nat.mul_le_mul_left _ (by omega)
    omega)

/-- Oracle-free program encoding `cnfToVal φ` (`var fIdx`) into `wordToVal (CNF.encode φ)`. -/
def encodeCnfProg (fIdx : Nat) : OracleProg :=
  .foldList (.var fIdx) .nil
    (.foldList (.var 0) (.pair (.bit false) (.pair (.bit false) (.var 1)))
      (.foldNat (.fst (.var 0))
        (.pair (.snd (.var 0)) (.pair (.boolNot (.snd (.var 0))) (.var 1)))
        (.pair (.bit true) (.pair (.bit true) (.var 1)))))

/-- `encodeCnfProg` is syntactically oracle-free. -/
theorem encodeCnfProg_oracleFree (fIdx : Nat) : (encodeCnfProg fIdx).OracleFree := by
  simp [encodeCnfProg, OracleProg.OracleFree]

private theorem evalB_encodeCnfProg {env : List Val} (fIdx : Nat) (φ : CNF) (W : Nat)
    (hW : CNF.weight φ ≤ W) (hf : env.getD fIdx .nil = cnfToVal φ) :
    EvalB env (encodeCnfProg fIdx) (wordToVal (CNF.encode φ)) ((W + 1) ^ 4 * 350 + 400) := by
  have hiterTT : ∀ (c k : Nat) (w : Word),
      iterNat (fun _ a => true :: true :: a) k c w = repeatTT c ++ w := by
    intro c; induction c with | zero => intro _ _; rfl | succ c ih =>
      intro k w; simp only [iterNat, ih, repeatTT, List.cons_append]
      clear ih; induction c with | zero => rfl | succ c' ihc => simp [repeatTT, ihc]
  have hclLen : ∀ c a, (CNF.encodeClauseOnto c a).length = c.weight + a.length := by
    intro c a; unfold CNF.encodeClauseOnto
    have hgen : ∀ (ls : Clause) (w : Word),
        (ls.foldl (fun w' l => repeatTT l.var ++ l.pos :: (!l.pos) :: w') w).length =
          (ls.map Lit.weight).sum + w.length := by
      intro ls; induction ls with | nil => intro _; simp | cons l r ih =>
        intro w; dsimp only [List.foldl_cons]; rw [ih]; simp [Lit.weight]; omega
    rw [hgen]; simp [Clause.weight]; omega
  refine EvalB.foldList_inv (encA := clauseToVal) (encB := wordToVal)
    (f := fun a c => CNF.encodeClauseOnto c a) (Inv := fun ls a => CNF.weight ls + a.length ≤ W)
    (S := (W + 1) ^ 3 * 120 + 200) (es := φ) (a0 := [])
    (EvalB.var (v := listToVal (φ.map clauseToVal)) hf) EvalB.nil
    (by simpa using hW)
    (fun c cs a ha => by rw [hclLen]; simp only [CNF.weight, List.map_cons, List.sum_cons] at ha ⊢; omega)
    (fun c cs a ha => by
      have hca : c.weight + a.length ≤ W := by
        simp only [CNF.weight, List.map_cons, List.sum_cons] at ha; omega
      have hclSz : (clauseToVal c).size ≤ 3 * W := le_trans (size_clauseToVal_le c) (by omega)
      have hcLen : c.length ≤ W := le_trans (Clause.length_le_weight c) (by omega)
      refine EvalB.foldList_inv (encA := litToVal) (encB := wordToVal)
        (f := fun w l => repeatTT l.var ++ l.pos :: (!l.pos) :: w)
        (Inv := fun ls w => (ls.map Lit.weight).sum + w.length ≤ W)
        (S := (W + 1) ^ 2 * 10 + 80) (es := c) (a0 := false :: false :: a)
        (EvalB.var (v := listToVal (c.map litToVal)) rfl)
        (EvalB.pair EvalB.bit (EvalB.pair EvalB.bit (EvalB.var (i := 1) (v := wordToVal a) rfl)))
        (by simp [Clause.weight] at hca ⊢; omega)
        (fun l ls w hw => by simp only [List.map_cons, List.sum_cons, Lit.weight, List.length_append,
          length_repeatTT, List.length_cons] at hw ⊢; omega)
        (fun l ls w hw => by
          have hlw : 2 * l.var + 2 + w.length ≤ W := by
            simp only [List.map_cons, List.sum_cons, Lit.weight] at hw; omega
          have hlSz : (litToVal l).size ≤ 2 * W :=
            le_trans (size_litToVal_le l) (by simp [Lit.weight]; omega)
          have hvarSz : (natToVal l.var).size ≤ W + 1 :=
            le_trans (size_natToVal_le_linear l.var) (by omega)
          have hnotEq : UnOp.apply .boolNot (.bit l.pos) = .bit (!l.pos) := by cases l.pos <;> rfl
          have hv0 := EvalB.var (env := litToVal l :: wordToVal w :: clauseToVal c :: wordToVal a :: env)
            (i := 0) (v := litToVal l) rfl
          have hfst := (EvalB.unOp (op := .fst) hv0).cast (v₂ := natToVal l.var) rfl (le_refl _)
          have hsnd := (EvalB.unOp (op := .snd) hv0).cast (v₂ := .bit l.pos) rfl (le_refl _)
          have hnot := (EvalB.unOp (op := .boolNot) hsnd).cast (v₂ := .bit (!l.pos)) hnotEq (le_refl _)
          have hinit2 := EvalB.pair hsnd
            (EvalB.pair hnot (EvalB.var (i := 1) (v := wordToVal w) rfl))
          have hfn := EvalB.foldNat_inv (encB := wordToVal) (f := fun _ x => true :: true :: x)
            (Inv := fun k x => x.length + 2 * (l.var - k) ≤ W) (N := l.var) (S := 6 * W + 20)
            (B := (W + 1) ^ 2 * 10 + 80) (a0 := l.pos :: (!l.pos) :: w) hfst hinit2 (by simp; omega)
            (fun k x hk hx => by simp; omega)
            (fun k x hk hx =>
              (EvalB.pair EvalB.bit (EvalB.pair EvalB.bit
                (EvalB.var (i := 1) (v := wordToVal x) rfl))).mono
                (by have := size_wordToVal x; simp [Val.size]; omega))
            (by have := size_wordToVal w; simp [litToVal, UnOp.apply, Val.size]; nlinarith)
          simpa only [hiterTT] using hfn)
        (by have := size_wordToVal a; dsimp only [clauseToVal] at hclSz
            have hmul : c.length * ((W + 1) ^ 2 * 10 + 80 + 1) ≤ W * ((W + 1) ^ 2 * 10 + 81) :=
              Nat.mul_le_mul_right _ hcLen
            have h3 : (W + 1) ^ 3 = (W + 1) * (W + 1) ^ 2 := by ring
            have h4 : W * ((W + 1) ^ 2 * 10 + 81) = W * (W + 1) ^ 2 * 10 + 81 * W := by ring
            have h5 : W * (W + 1) ^ 2 ≤ (W + 1) * (W + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
            have h6 : W + 1 ≤ (W + 1) ^ 3 := Nat.le_self_pow (by omega) (W + 1)
            simp [Val.size, wordToVal]; omega))
    (by have hle : φ.length ≤ W := le_trans (CNF.length_le_weight φ) hW
        have hsz := size_cnfToVal_le φ; dsimp only [cnfToVal] at hsz
        have hmul : φ.length * ((W + 1) ^ 3 * 120 + 200 + 1) ≤ W * ((W + 1) ^ 3 * 120 + 201) :=
          Nat.mul_le_mul_right _ hle
        have h3 : (W + 1) ^ 4 = (W + 1) * (W + 1) ^ 3 := by ring
        have h4 : W * ((W + 1) ^ 3 * 120 + 201) = W * (W + 1) ^ 3 * 120 + 201 * W := by ring
        have h5 : W * (W + 1) ^ 3 ≤ (W + 1) * (W + 1) ^ 3 := Nat.mul_le_mul_right _ (by omega)
        have h6 : W + 1 ≤ (W + 1) ^ 4 := Nat.le_self_pow (by omega) (W + 1)
        omega)

/-- Oracle-free program computing `cnfToVal (φ.substVar v b)` where `var vIdx` holds `natToVal v`,
`var bIdx` holds `.bit b`, and `var fIdx` holds `cnfToVal φ`. -/
def substVarProg (vIdx bIdx fIdx : Nat) : OracleProg :=
  .foldList (.var fIdx) .nil
    (.letIn
      (.foldList (.var 0) (.pair (.bit false) .nil)
        (.cond (.fst (.var 1)) (.var 1)
          (.cond (.eqVal (.fst (.var 0)) (.var (vIdx + 4)))
            (.cond (.eqVal (.snd (.var 0)) (.var (bIdx + 4)))
              (.pair (.bit true) (.snd (.var 1))) (.var 1))
            (.pair (.bit false) (.pair (.var 0) (.snd (.var 1)))))))
      (.cond (.fst (.var 0)) (.var 2) (.pair (.snd (.var 0)) (.var 2))))

/-- `substVarProg` is syntactically oracle-free. -/
theorem substVarProg_oracleFree (vIdx bIdx fIdx : Nat) : (substVarProg vIdx bIdx fIdx).OracleFree := by
  simp [substVarProg, OracleProg.OracleFree]

private theorem evalB_substVarProg {env : List Val} (vIdx bIdx fIdx v : Nat) (b : Bool) (φ : CNF) (W : Nat)
    (hW : CNF.weight φ ≤ W) (hvW : v ≤ W)
    (hv : env.getD vIdx .nil = natToVal v) (hb : env.getD bIdx .nil = .bit b)
    (hf : env.getD fIdx .nil = cnfToVal φ) :
    EvalB env (substVarProg vIdx bIdx fIdx) (cnfToVal (φ.substVar v b)) ((W + 1) ^ 3 * 450 + 400) := by
  let encSt : Bool × Clause → Val := fun st => Val.pair (.bit st.1) (clauseToVal st.2)
  have hclStep : ∀ (c : Clause) (acc : CNF), c.weight ≤ W → CNF.weight acc ≤ W →
      EvalB (clauseToVal c :: cnfToVal acc :: env)
        (.foldList (.var 0) (.pair (.bit false) .nil)
          (.cond (.fst (.var 1)) (.var 1)
            (.cond (.eqVal (.fst (.var 0)) (.var (vIdx + 4)))
              (.cond (.eqVal (.snd (.var 0)) (.var (bIdx + 4)))
                (.pair (.bit true) (.snd (.var 1))) (.var 1))
              (.pair (.bit false) (.pair (.var 0) (.snd (.var 1)))))))
        (encSt (Clause.substStep v b c)) ((W + 1) ^ 2 * 165 + 160) := by
    intro c acc hcW haW
    have hcSz : (clauseToVal c).size ≤ 3 * W := le_trans (size_clauseToVal_le c) (by omega)
    have hcLen : c.length ≤ W := le_trans (Clause.length_le_weight c) (by omega)
    refine EvalB.foldList_inv (encA := litToVal) (encB := encSt)
      (f := fun st l => if st.1 then st else if l.var == v then
        if l.pos == b then (true, st.2) else st else (false, l :: st.2))
      (Inv := fun ls st => (ls.map Lit.weight).sum + (st.2.map Lit.weight).sum ≤ W)
      (S := 60 * W + 100) (es := c) (a0 := (false, []))
      (EvalB.var (v := listToVal (c.map litToVal)) rfl)
      (EvalB.pair EvalB.bit EvalB.nil)
      (by simp [Clause.weight] at hcW ⊢; omega)
      (fun l ls st hst => by
        simp only [List.map_cons, List.sum_cons] at hst ⊢
        cases st.1 with
        | true => simp; omega
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases h1 : l.var == v <;> simp only [h1, ↓reduceIte, Bool.false_eq_true]
          · by_cases h2 : l.pos == b <;> simp [h2] <;> omega
          · simp only [List.map_cons, List.sum_cons]; omega)
      (fun l ls st hst => by
        have hlW : l.weight ≤ W := by simp only [List.map_cons, List.sum_cons] at hst; omega
        have hstW : (st.2.map Lit.weight).sum ≤ W := by simp only [List.map_cons, List.sum_cons] at hst; omega
        have hlSz : (litToVal l).size ≤ 2 * W := le_trans (size_litToVal_le l) (by omega)
        have hst2Sz : (clauseToVal st.2).size ≤ 3 * W + 6 := by
          have := size_clauseToVal_le st.2; simp only [Clause.weight] at this; omega
        have hstSz : (encSt st).size ≤ 3 * W + 8 := by simp [encSt, Val.size]; omega
        have hvSz : (natToVal v).size ≤ 2 * W + 1 := le_trans (size_natToVal_le_linear v) (by omega)
        have hlvSz : (natToVal l.var).size ≤ W + 1 :=
          le_trans (size_natToVal_le_linear l.var) (by simp [Lit.weight] at hlW; omega)
        let envL := litToVal l :: encSt st :: clauseToVal c :: cnfToVal acc :: env
        have hv1 := EvalB.var (env := envL) (i := 1) (v := encSt st) rfl
        have hv0 := EvalB.var (env := envL) (i := 0) (v := litToVal l) rfl
        have hf1 := EvalB.unOp (op := .fst) hv1
        have hs1 := EvalB.unOp (op := .snd) hv1
        cases h1 : st.1 with
        | true =>
          exact (EvalB.condT hf1 (by simp [encSt, UnOp.apply, h1, Val.isTrue]) hv1).cast
            (by simp) (by simp [encSt, UnOp.apply, Val.size]; omega)
        | false =>
          have heqv := EvalB.binOp (op := .eqVal) (EvalB.unOp (op := .fst) hv0)
            (EvalB.var (env := envL) (i := vIdx + 4) (v := natToVal v)
              (by simp only [envL, List.getD_cons_succ]; exact hv))
          by_cases hve : l.var = v
          · have heqp := EvalB.binOp (op := .eqVal) (EvalB.unOp (op := .snd) hv0)
              (EvalB.var (env := envL) (i := bIdx + 4) (v := .bit b)
                (by simp only [envL, List.getD_cons_succ]; exact hb))
            by_cases hpe : l.pos = b
            · exact (EvalB.condF hf1 (by simp [encSt, UnOp.apply, h1, Val.isTrue])
                (EvalB.condT heqv (by simp [litToVal, UnOp.apply, BinOp.apply, hve, Val.isTrue])
                  (EvalB.condT heqp (by simp [litToVal, UnOp.apply, BinOp.apply, hpe, Val.isTrue])
                    (EvalB.pair EvalB.bit hs1)))).cast
                (by simp [hve, hpe, encSt, UnOp.apply])
                (by simp [encSt, litToVal, UnOp.apply, BinOp.apply, Val.size]; omega)
            · exact (EvalB.condF hf1 (by simp [encSt, UnOp.apply, h1, Val.isTrue])
                (EvalB.condT heqv (by simp [litToVal, UnOp.apply, BinOp.apply, hve, Val.isTrue])
                  (EvalB.condF heqp (by simp [litToVal, UnOp.apply, BinOp.apply, hpe, Val.isTrue])
                    hv1))).cast
                (by simp [hve, hpe])
                (by simp [encSt, litToVal, UnOp.apply, BinOp.apply, Val.size]; omega)
          · exact (EvalB.condF hf1 (by simp [encSt, UnOp.apply, h1, Val.isTrue_bit])
              (EvalB.condF heqv (by simp [litToVal, UnOp.apply, BinOp.apply, Val.isTrue_bit, natToVal_ne_of_ne hve])
                (EvalB.pair EvalB.bit (EvalB.pair hv0 hs1)))).cast
              (by simp [hve, encSt, UnOp.apply, clauseToVal, listToVal])
              (by simp [encSt, litToVal, UnOp.apply, BinOp.apply, Val.size]; omega))
      (by dsimp only [clauseToVal] at hcSz; simp [Val.size, clauseToVal, listToVal]; nlinarith)
  refine EvalB.foldList_inv (encA := clauseToVal) (encB := cnfToVal)
    (f := fun a c => let r := Clause.substStep v b c; if r.1 then a else r.2 :: a)
    (Inv := fun ls a => CNF.weight ls + CNF.weight a ≤ W)
    (S := (W + 1) ^ 2 * 185 + 220) (es := φ) (a0 := [])
    (EvalB.var (v := listToVal (φ.map clauseToVal)) hf) EvalB.nil
    (by simpa [CNF.weight] using hW)
    (fun c cs a ha => by
      have hspec := clause_substStep_spec v b (fun _ => false) c false []
      have hwC : (Clause.substStep v b c).2.weight ≤ c.weight := by
        simp only [Clause.weight]; have := hspec.2.2; dsimp only [Clause.substStep]
        simp only [List.map_nil, List.sum_nil, Nat.zero_add] at this; omega
      simp only [CNF.weight, List.map_cons, List.sum_cons] at ha ⊢
      by_cases h1 : (Clause.substStep v b c).1
      · simp [h1]; omega
      · simp [h1]; omega)
    (fun c cs a ha => by
      have hcW : c.weight ≤ W := by simp only [CNF.weight, List.map_cons, List.sum_cons] at ha; omega
      have haW : CNF.weight a ≤ W := by
        simp only [CNF.weight, List.map_cons, List.sum_cons] at ha ⊢; omega
      have hrW : (Clause.substStep v b c).2.weight ≤ W := by
        have hspec := clause_substStep_spec v b (fun _ => false) c false []
        simp only [Clause.weight] at hcW ⊢; have := hspec.2.2; dsimp only [Clause.substStep]
        simp only [List.map_nil, List.sum_nil, Nat.zero_add] at this; omega
      have haSz : (cnfToVal a).size ≤ 4 * W + 1 := le_trans (size_cnfToVal_le a) (by omega)
      have hr2Sz : (clauseToVal (Clause.substStep v b c).2).size ≤ 3 * W :=
        le_trans (size_clauseToVal_le _) (by omega)
      have hrSz : (encSt (Clause.substStep v b c)).size ≤ 3 * W + 2 := by simp [encSt, Val.size]; omega
      let env1 := encSt (Clause.substStep v b c) :: clauseToVal c :: cnfToVal a :: env
      have hv0 := EvalB.var (env := env1) (i := 0) (v := encSt _) rfl
      have hv2 := EvalB.var (env := env1) (i := 2) (v := cnfToVal a) rfl
      have hf0 := EvalB.unOp (op := .fst) hv0
      have hbody : EvalB env1 (.cond (.fst (.var 0)) (.var 2) (.pair (.snd (.var 0)) (.var 2)))
          (cnfToVal (if (Clause.substStep v b c).1 then a else (Clause.substStep v b c).2 :: a))
          (20 * W + 40) := by
        cases h1 : (Clause.substStep v b c).1 with
        | true =>
          exact (EvalB.condT hf0 (by simp [encSt, UnOp.apply, h1, Val.isTrue]) hv2).cast
            (by simp) (by simp [encSt, UnOp.apply, Val.size]; omega)
        | false =>
          exact (EvalB.condF hf0 (by simp [encSt, UnOp.apply, h1, Val.isTrue])
            (EvalB.pair (EvalB.unOp (op := .snd) hv0) hv2)).cast
            (by simp [encSt, UnOp.apply, cnfToVal, listToVal])
            (by simp [encSt, UnOp.apply, Val.size]; omega)
      exact (EvalB.letIn (hclStep c a hcW haW) hbody).mono (by nlinarith))
    (by have hle : φ.length ≤ W := le_trans (CNF.length_le_weight φ) hW
        have hsz := size_cnfToVal_le φ; dsimp only [cnfToVal] at hsz
        have hmul : φ.length * ((W + 1) ^ 2 * 185 + 220 + 1) ≤ W * ((W + 1) ^ 2 * 185 + 221) :=
          Nat.mul_le_mul_right _ hle
        have h3 : (W + 1) ^ 3 = (W + 1) * (W + 1) ^ 2 := by ring
        have h4 : W * ((W + 1) ^ 2 * 185 + 221) = W * (W + 1) ^ 2 * 185 + 221 * W := by ring
        have h5 : W * (W + 1) ^ 2 ≤ (W + 1) * (W + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
        have h6 : W + 1 ≤ (W + 1) ^ 3 := Nat.le_self_pow (by omega) (W + 1)
        omega)

/-- Oracle-free program folding `Clause.tagShift sel` over CNF `var fIdx` onto accumulator `init`. -/
def tagShiftCnfProg (sel : Bool) (fIdx : Nat) (init : OracleProg) : OracleProg :=
  .foldList (.var fIdx) init
    (.pair
      (.pair (.pair .nil (.bit sel))
        (.foldList (.var 0) .nil
          (.pair (.pair (.natAdd (.fst (.var 0)) (OracleProg.constNat 1)) (.snd (.var 0))) (.var 1))))
      (.var 1))

/-- Oracle-free program computing `cnfToVal (CNF.disj2 φ ψ)` (`var fIdx` = `φ`, `var gIdx` = `ψ`). -/
def disj2Prog (fIdx gIdx : Nat) : OracleProg :=
  tagShiftCnfProg true gIdx (tagShiftCnfProg false fIdx .nil)

/-- `disj2Prog` is syntactically oracle-free. -/
theorem disj2Prog_oracleFree (fIdx gIdx : Nat) : (disj2Prog fIdx gIdx).OracleFree := by
  simp [disj2Prog, tagShiftCnfProg, OracleProg.OracleFree, OracleProg.constNat_oracleFree]

private theorem evalB_tagShiftCnfProg {env : List Val} (sel : Bool) (fIdx : Nat) (init : OracleProg)
    (φ acc0 : CNF) (W Binit : Nat) (hW : 2 * CNF.weight φ + CNF.weight acc0 ≤ W)
    (hf : env.getD fIdx .nil = cnfToVal φ) (hi : EvalB env init (cnfToVal acc0) Binit) :
    EvalB env (tagShiftCnfProg sel fIdx init)
      (cnfToVal (φ.foldl (fun a c => Clause.tagShift sel c :: a) acc0))
      (Binit + (W + 1) ^ 3 * 160 + 200) := by
  have hc1 : constValSteps (natToVal 1) ≤ 9 := by
    have := constValSteps_le (natToVal 1); have := size_natToVal_le_linear 1; nlinarith
  refine EvalB.foldList_inv (encA := clauseToVal) (encB := cnfToVal)
    (f := fun a c => Clause.tagShift sel c :: a) (Inv := fun ls a => 2 * CNF.weight ls + CNF.weight a ≤ W)
    (S := (W + 1) ^ 2 * 30 + 120) (es := φ) (a0 := acc0)
    (EvalB.var (v := listToVal (φ.map clauseToVal)) hf) hi hW
    (fun c cs a ha => by
      have := Clause.weight_tagShift sel c
      simp only [CNF.weight, List.map_cons, List.sum_cons] at ha ⊢; omega)
    (fun c cs a ha => by
      have hcW : 2 * c.weight ≤ W := by simp only [CNF.weight, List.map_cons, List.sum_cons] at ha; omega
      have haW : CNF.weight a ≤ W := by simp only [CNF.weight, List.map_cons, List.sum_cons] at ha ⊢; omega
      have hcLen : c.length ≤ W := le_trans (Clause.length_le_weight c) (by omega)
      have hcSz : (clauseToVal c).size ≤ 3 * W := le_trans (size_clauseToVal_le c) (by omega)
      have haSz : (cnfToVal a).size ≤ 4 * W + 1 := le_trans (size_cnfToVal_le a) (by omega)
      have hsh : EvalB (clauseToVal c :: cnfToVal a :: env)
          (.foldList (.var 0) .nil
            (.pair (.pair (.natAdd (.fst (.var 0)) (OracleProg.constNat 1)) (.snd (.var 0))) (.var 1)))
          (clauseToVal (c.foldl (fun acc l => l.shift1 :: acc) []))
          (c.length * (24 * W + 60 + 1) + 3 * W + 10) :=
        EvalB.foldList_inv (encA := litToVal) (encB := clauseToVal)
        (f := fun acc l => l.shift1 :: acc)
        (Inv := fun ls cl => 2 * (ls.map Lit.weight).sum + (cl.map Lit.weight).sum ≤ W)
        (S := 24 * W + 60) (es := c) (a0 := [])
        (EvalB.var (v := listToVal (c.map litToVal)) rfl) EvalB.nil
        (by simp [Clause.weight] at hcW ⊢; omega)
        (fun l ls cl hcl => by simp only [List.map_cons, List.sum_cons, Lit.weight, Lit.shift1] at hcl ⊢; omega)
        (fun l ls cl hcl => by
          have hlW : 2 * l.weight ≤ W := by simp only [List.map_cons, List.sum_cons] at hcl; omega
          have hclW : (cl.map Lit.weight).sum ≤ W := by simp only [List.map_cons, List.sum_cons] at hcl; omega
          have hlSz : (litToVal l).size ≤ W := le_trans (size_litToVal_le l) (by omega)
          have hclSz : (clauseToVal cl).size ≤ 3 * W + 6 := by
            have := size_clauseToVal_le cl; simp only [Clause.weight] at this; omega
          have hvSz : (natToVal l.var).size ≤ W + 1 :=
            le_trans (size_natToVal_le_linear l.var) (by simp [Lit.weight] at hlW; omega)
          have hv1Sz : (natToVal (l.var + 1)).size ≤ W + 3 :=
            le_trans (size_natToVal_le_linear (l.var + 1)) (by simp [Lit.weight] at hlW; omega)
          let envL := litToVal l :: clauseToVal cl :: clauseToVal c :: cnfToVal a :: env
          have hv0 := EvalB.var (env := envL) (i := 0) (v := litToVal l) rfl
          have hadd := EvalB.binOp (op := .natAdd) (EvalB.unOp (op := .fst) hv0) (EvalB.constNat (k := 1))
          have hlit := EvalB.pair hadd (EvalB.unOp (op := .snd) hv0)
          exact (EvalB.pair hlit (EvalB.var (env := envL) (i := 1) (v := clauseToVal cl) rfl)).cast
            (by simp [litToVal, Lit.shift1, clauseToVal, listToVal, UnOp.apply, BinOp.apply])
            (by simp [litToVal, UnOp.apply, BinOp.apply, Val.size, valToNat_natToVal]; omega))
        (by dsimp only [clauseToVal] at hcSz; omega)
      have htsW : (Clause.tagShift sel c).weight ≤ W := le_trans (Clause.weight_tagShift sel c) hcW
      have hshSz : (clauseToVal (c.foldl (fun acc l => l.shift1 :: acc) [])).size ≤ 3 * W := by
        have h1 := size_clauseToVal_le (c.foldl (fun acc l => l.shift1 :: acc) [])
        have hrev : ∀ (ls acc : Clause),
            ((ls.foldl (fun a l => l.shift1 :: a) acc).map Lit.weight).sum =
              (acc.map Lit.weight).sum + (ls.map (Lit.weight ∘ Lit.shift1)).sum := by
          intro ls; induction ls with | nil => intro _; simp | cons x xs ih =>
            intro acc; dsimp only [List.foldl_cons]; rw [ih]; simp; omega
        have h2 : Clause.weight (c.foldl (fun acc l => l.shift1 :: acc) []) ≤
            (Clause.tagShift sel c).weight := by
          simp only [Clause.weight, Clause.tagShift, List.map_cons, List.sum_cons, Lit.weight]
          rw [hrev c []]; simp
        omega
      have hhd := EvalB.pair (EvalB.pair EvalB.nil (EvalB.bit (b := sel))) hsh
      exact (EvalB.pair hhd (EvalB.var (i := 1) (v := cnfToVal a) rfl)).cast
        (by simp [Clause.tagShift, cnfToVal, clauseToVal, litToVal, listToVal, natToVal_zero])
        (by have hmul : c.length * (24 * W + 60 + 1) ≤ W * (24 * W + 61) := Nat.mul_le_mul_right _ hcLen
            simp only [Val.size]; nlinarith))
    (by have hle : φ.length ≤ W := le_trans (CNF.length_le_weight φ) (by omega)
        have hsz := size_cnfToVal_le φ; dsimp only [cnfToVal] at hsz
        have hmul : φ.length * ((W + 1) ^ 2 * 30 + 120 + 1) ≤ W * ((W + 1) ^ 2 * 30 + 121) :=
          Nat.mul_le_mul_right _ hle
        have h3 : (W + 1) ^ 3 = (W + 1) * (W + 1) ^ 2 := by ring
        have h4 : W * ((W + 1) ^ 2 * 30 + 121) = W * (W + 1) ^ 2 * 30 + 121 * W := by ring
        have h5 : W * (W + 1) ^ 2 ≤ (W + 1) * (W + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
        have h6 : W + 1 ≤ (W + 1) ^ 3 := Nat.le_self_pow (by omega) (W + 1)
        omega)

private theorem evalB_disj2Prog {env : List Val} (fIdx gIdx : Nat) (φ ψ : CNF) (W : Nat)
    (hW : 2 * CNF.weight φ + 2 * CNF.weight ψ ≤ W)
    (hf : env.getD fIdx .nil = cnfToVal φ) (hg : env.getD gIdx .nil = cnfToVal ψ) :
    EvalB env (disj2Prog fIdx gIdx) (cnfToVal (CNF.disj2 φ ψ)) ((W + 1) ^ 3 * 330 + 420) := by
  have h1 := evalB_tagShiftCnfProg (env := env) false fIdx .nil φ [] W 1
    (by show 2 * CNF.weight φ + 0 ≤ W; omega) hf EvalB.nil
  have hw1 : CNF.weight (φ.foldl (fun a c => Clause.tagShift false c :: a) []) ≤ 2 * CNF.weight φ := by
    have hgen : ∀ (ls acc : CNF),
        CNF.weight (ls.foldl (fun a c => Clause.tagShift false c :: a) acc) ≤
          2 * CNF.weight ls + CNF.weight acc := by
      intro ls; induction ls with | nil => intro _; simp [CNF.weight] | cons c cs ih =>
        intro acc; dsimp only [List.foldl_cons]
        have ih' := ih (Clause.tagShift false c :: acc)
        have ht := Clause.weight_tagShift false c
        simp only [CNF.weight, List.map_cons, List.sum_cons] at ih' ht ⊢; omega
    simpa [CNF.weight] using hgen φ []
  have h2 := evalB_tagShiftCnfProg (env := env) true gIdx (tagShiftCnfProg false fIdx .nil)
    ψ _ W _ (by omega) hg h1
  exact h2.mono (by omega)

/-- Oracle-free program computing `cnfToVal (CNF.orDisjBit b F)` (`var bIdx` = `b`, `var fIdx` = `F`). -/
def orDisjBitProg (bIdx fIdx : Nat) : OracleProg :=
  .snd (.foldList (.var fIdx) (.pair .nil (.pair .nil .nil))
    (.pair (.natAdd (.fst (.var 1)) (OracleProg.constNat 1))
      (.cond (.natTestBit (.fst (.var 1)) (.var (bIdx + 2)))
        (.letIn (.snd (.var 1)) (disj2Prog 1 0)) (.snd (.var 1)))))

/-- `orDisjBitProg` is syntactically oracle-free. -/
theorem orDisjBitProg_oracleFree (bIdx fIdx : Nat) : (orDisjBitProg bIdx fIdx).OracleFree := by
  simp [orDisjBitProg, OracleProg.OracleFree, OracleProg.constNat_oracleFree, disj2Prog_oracleFree]

/-- Frontier list encoding into `Val`. -/
def cnfListToVal (F : List CNF) : Val := listToVal (F.map cnfToVal)

private theorem size_cnfListToVal_le (F : List CNF) (W : Nat)
    (hF : ∀ φ ∈ F, CNF.weight φ ≤ W) : (cnfListToVal F).size ≤ F.length * (4 * W + 2) + 1 := by
  induction F with
  | nil => simp [cnfListToVal, listToVal, Val.size]
  | cons φ rest ih =>
    have h1 := size_cnfToVal_le φ
    have h2 : CNF.weight φ ≤ W := hF φ (by simp)
    have h3 := ih (fun ψ hψ => hF ψ (by simp [hψ]))
    simp only [cnfListToVal, List.map_cons, listToVal, Val.size, List.length_cons] at h3 ⊢
    have : (rest.length + 1) * (4 * W + 2) = rest.length * (4 * W + 2) + (4 * W + 2) := by ring
    omega

private theorem evalB_orDisjBitProg {env : List Val} (bIdx fIdx b : Nat) (F : List CNF) (W : Nat)
    (hbW : b ≤ W) (hFLen : F.length ≤ W) (hF : ∀ φ ∈ F, CNF.weight φ ≤ W)
    (hb : env.getD bIdx .nil = natToVal b) (hf : env.getD fIdx .nil = cnfListToVal F) :
    EvalB env (orDisjBitProg bIdx fIdx) (cnfToVal (CNF.orDisjBit b F))
      ((4 ^ F.length * (W + 2) + 1) ^ 3 * 520 * (F.length + 1) + 700) := by
  let M : Nat := 4 ^ F.length * (W + 2)
  have hW_le_M : W + 2 ≤ M := by
    have : 1 ≤ 4 ^ F.length := Nat.one_le_pow _ _ (by omega)
    dsimp only [M]; nlinarith
  have hM3_ge : 27 ≤ (M + 1) ^ 3 := by
    have : 3 ≤ M + 1 := by omega
    have h1 : 9 ≤ (M + 1) ^ 2 := by nlinarith
    have h2 : (M + 1) ^ 3 = (M + 1) * (M + 1) ^ 2 := by ring
    nlinarith
  have hM_le_M3 : M + 1 ≤ (M + 1) ^ 3 := Nat.le_self_pow (by omega) (M + 1)
  have hc1 : constValSteps (natToVal 1) ≤ 9 := by
    have := constValSteps_le (natToVal 1); have := size_natToVal_le_linear 1; nlinarith
  let encSt : Nat × CNF → Val := fun st => Val.pair (natToVal st.1) (cnfToVal st.2)
  have hstepW : ∀ (k : Nat) (acc : CNF) (φ : CNF),
      CNF.weight acc ≤ 4 ^ k * (W + 2) → CNF.weight φ ≤ W →
      CNF.weight (if k.testBit b then CNF.disj2 φ acc else acc) ≤ 4 ^ (k + 1) * (W + 2) := by
    intro k acc φ ha hp
    by_cases ht : k.testBit b = true
    · simp only [ht, ↓reduceIte]
      have hd := CNF.weight_disj2 φ acc
      have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by omega)
      have h4 : 4 ^ (k + 1) = 4 * 4 ^ k := by rw [Nat.pow_succ]; ring
      rw [h4]; nlinarith
    · simp only [ht, Bool.false_eq_true, ↓reduceIte]
      have h4 : 4 ^ (k + 1) = 4 * 4 ^ k := by rw [Nat.pow_succ]; ring
      rw [h4]; nlinarith
  have hfold : EvalB env
      (.foldList (.var fIdx) (.pair .nil (.pair .nil .nil))
        (.pair (.natAdd (.fst (.var 1)) (OracleProg.constNat 1))
          (.cond (.natTestBit (.fst (.var 1)) (.var (bIdx + 2)))
            (.letIn (.snd (.var 1)) (disj2Prog 1 0)) (.snd (.var 1)))))
      (encSt (F.foldl (fun st φ => (st.1 + 1, if st.1.testBit b then CNF.disj2 φ st.2 else st.2))
        (0, [[]])))
      ((M + 1) ^ 3 * 500 * (F.length + 1) + 600) :=
    EvalB.foldList_inv (encA := cnfToVal) (encB := encSt)
    (f := fun st φ => (st.1 + 1, if st.1.testBit b then CNF.disj2 φ st.2 else st.2))
    (Inv := fun ls st => st.1 + ls.length = F.length ∧
      (∀ φ ∈ ls, CNF.weight φ ≤ W) ∧ CNF.weight st.2 ≤ 4 ^ st.1 * (W + 2))
    (S := (M + 1) ^ 3 * 450 + 500) (es := F) (a0 := (0, [[]]))
    (EvalB.var (v := listToVal (F.map cnfToVal)) hf)
    ((EvalB.pair EvalB.nil (EvalB.pair EvalB.nil EvalB.nil)).cast
      (by simp [encSt, natToVal_zero, cnfToVal, clauseToVal, listToVal]) (le_refl _))
    ⟨by omega, hF, by simp [CNF.weight, Clause.weight]⟩
    (fun φ ls st ⟨hidx, hls, ha⟩ =>
      ⟨by simp only [List.length_cons] at hidx; omega,
       fun ψ hψ => hls ψ (by simp [hψ]),
       hstepW st.1 st.2 φ ha (hls φ (by simp))⟩)
    (fun φ ls st ⟨hidx, hls, ha⟩ => by
      have hpW : CNF.weight φ ≤ W := hls φ (by simp)
      have hpow : 4 ^ st.1 ≤ 4 ^ F.length := Nat.pow_le_pow_right (by omega) (by omega)
      have haM : CNF.weight st.2 ≤ M := le_trans ha (Nat.mul_le_mul_right _ hpow)
      have h4k : 4 ^ (st.1 + 1) ≤ 4 ^ F.length :=
        Nat.pow_le_pow_right (by omega) (by simp only [List.length_cons] at hidx; omega)
      have h2W : 2 * CNF.weight φ + 2 * CNF.weight st.2 ≤ M := by
        have h1 : 1 ≤ 4 ^ st.1 := Nat.one_le_pow _ _ (by omega)
        have hmul : 4 * 4 ^ st.1 = 4 ^ (st.1 + 1) := by rw [Nat.pow_succ]; ring
        have hle : 4 * 4 ^ st.1 * (W + 2) ≤ M := by rw [hmul]; exact Nat.mul_le_mul_right _ h4k
        nlinarith
      have hst1Sz : (natToVal st.1).size ≤ 2 * W + 1 :=
        le_trans (size_natToVal_le_linear st.1) (by omega)
      have hst1pSz : (natToVal (st.1 + 1)).size ≤ 2 * W + 3 :=
        le_trans (size_natToVal_le_linear (st.1 + 1)) (by omega)
      have hbSz : (natToVal b).size ≤ 2 * W + 1 := le_trans (size_natToVal_le_linear b) (by omega)
      have hst2Sz : (cnfToVal st.2).size ≤ 4 * M + 1 := le_trans (size_cnfToVal_le st.2) (by omega)
      have hstSz : (encSt st).size ≤ 4 * M + 2 * W + 3 := by simp [encSt, Val.size]; omega
      let envS := cnfToVal φ :: encSt st :: env
      have hv1 := EvalB.var (env := envS) (i := 1) (v := encSt st) rfl
      have hadd := EvalB.binOp (op := .natAdd) (EvalB.unOp (op := .fst) hv1) (EvalB.constNat (k := 1))
      have htb := EvalB.binOp (op := .natTestBit) (EvalB.unOp (op := .fst) hv1)
        (EvalB.var (env := envS) (i := bIdx + 2) (v := natToVal b)
          (by simp only [envS, List.getD_cons_succ]; exact hb))
      have hs1 := EvalB.unOp (op := .snd) hv1
      have hcond : EvalB envS
          (.cond (.natTestBit (.fst (.var 1)) (.var (bIdx + 2)))
            (.letIn (.snd (.var 1)) (disj2Prog 1 0)) (.snd (.var 1)))
          (cnfToVal (if st.1.testBit b then CNF.disj2 φ st.2 else st.2))
          ((M + 1) ^ 3 * 390 + 460) := by
        cases htbB : st.1.testBit b with
        | true =>
          have hd := evalB_disj2Prog (env := cnfToVal st.2 :: envS) 1 0 φ st.2 M h2W rfl rfl
          exact (EvalB.condT htb
            (by simp [encSt, UnOp.apply, BinOp.apply, htbB, Val.isTrue])
            (EvalB.letIn hs1 hd)).cast
            (by simp) (by simp [encSt, UnOp.apply, BinOp.apply, Val.size]; omega)
        | false =>
          exact (EvalB.condF htb
            (by simp [encSt, UnOp.apply, BinOp.apply, htbB, Val.isTrue]) hs1).cast
            (by simp [encSt, UnOp.apply])
            (by simp [encSt, UnOp.apply, BinOp.apply, Val.size]; omega)
      have hresW : CNF.weight (if st.1.testBit b then CNF.disj2 φ st.2 else st.2) ≤ M :=
        le_trans (hstepW st.1 st.2 φ ha hpW) (Nat.mul_le_mul_right _ h4k)
      have hresSz : (cnfToVal (if st.1.testBit b then CNF.disj2 φ st.2 else st.2)).size ≤ 4 * M + 1 :=
        le_trans (size_cnfToVal_le _) (by omega)
      exact (EvalB.pair hadd hcond).cast
        (by simp [encSt, UnOp.apply, BinOp.apply])
        (by simp only [encSt, UnOp.apply, BinOp.apply, Val.size, valToNat_natToVal]; omega))
    (B := (M + 1) ^ 3 * 500 * (F.length + 1) + 600)
    (by have hFL := size_cnfListToVal_le F W hF
        dsimp only [cnfListToVal] at hFL
        have hS : (M + 1) ^ 3 * 450 + 500 + 1 ≤ (M + 1) ^ 3 * 480 := by omega
        have h1 : F.length * (4 * W + 2) ≤ F.length * ((M + 1) ^ 3 * 4) :=
          Nat.mul_le_mul_left _ (by omega)
        have h2 : F.length * ((M + 1) ^ 3 * 450 + 500 + 1) ≤ F.length * ((M + 1) ^ 3 * 480) :=
          Nat.mul_le_mul_left _ hS
        have h3 : (M + 1) ^ 3 * 500 * (F.length + 1) =
            F.length * ((M + 1) ^ 3 * 500) + (M + 1) ^ 3 * 500 := by ring
        have h4 : F.length * ((M + 1) ^ 3 * 4) + F.length * ((M + 1) ^ 3 * 480) ≤
            F.length * ((M + 1) ^ 3 * 500) := by
          have : F.length * ((M + 1) ^ 3 * 4) + F.length * ((M + 1) ^ 3 * 480) =
              F.length * ((M + 1) ^ 3 * 484) := by ring
          rw [this]
          exact Nat.mul_le_mul_left F.length (Nat.mul_le_mul_left ((M + 1) ^ 3) (by decide : 484 ≤ 500))
        simp [Val.size]; omega)
  have hfinW : (CNF.orDisjBit b F).weight ≤ M := (CNF.orDisjBit_spec b F).2 W hF
  have hfinSz : (UnOp.apply .snd (encSt (F.foldl (fun st φ =>
      (st.1 + 1, if st.1.testBit b then CNF.disj2 φ st.2 else st.2)) (0, [[]])))).size ≤ 4 * M + 1 :=
    le_trans (size_cnfToVal_le (CNF.orDisjBit b F)) (by omega)
  exact (EvalB.unOp (op := .snd) hfold).cast
    (by simp [CNF.orDisjBit, encSt, UnOp.apply])
    (by have : (M + 1) ^ 3 * 520 * (F.length + 1) =
            (M + 1) ^ 3 * 500 * (F.length + 1) + (M + 1) ^ 3 * 20 * (F.length + 1) := by ring
        have h1 : 4 * M + 1 ≤ (M + 1) ^ 3 * 20 * (F.length + 1) := by
          have : (M + 1) ^ 3 * 20 ≤ (M + 1) ^ 3 * 20 * (F.length + 1) :=
            Nat.le_mul_of_pos_right _ (by omega)
          omega
        dsimp only [M] at this h1 hfinSz ⊢; omega)

/-- Oracle-free program erasing index `var uIdx` from frontier `var fIdx` (in reversed fold order). -/
def eraseIdxProg (uIdx fIdx : Nat) : OracleProg :=
  .snd (.foldList (.var fIdx) (.pair .nil .nil)
    (.pair (.natAdd (.fst (.var 1)) (OracleProg.constNat 1))
      (.cond (.eqVal (.fst (.var 1)) (.var (uIdx + 2))) (.snd (.var 1))
        (.pair (.var 0) (.snd (.var 1))))))

/-- `eraseIdxProg` is syntactically oracle-free. -/
theorem eraseIdxProg_oracleFree (uIdx fIdx : Nat) : (eraseIdxProg uIdx fIdx).OracleFree := by
  simp [eraseIdxProg, OracleProg.OracleFree, OracleProg.constNat_oracleFree]

/-- Reversed index-erasure matching `eraseIdxProg` identically. -/
def eraseIdxRev (F : List CNF) (u : Nat) : List CNF :=
  (F.foldl (fun st φ => (st.1 + 1, if st.1 == u then st.2 else φ :: st.2)) (0, [])).2

private theorem eraseIdxRev_spec (F : List CNF) (u : Nat) :
    (u < F.length → (eraseIdxRev F u).length = F.length - 1) ∧
    (∀ φ, φ ∈ eraseIdxRev F u ↔ φ ∈ F.eraseIdx u) := by
  have hgen : ∀ (ls acc : List CNF) (idx : Nat),
      let r := ls.foldl (fun st φ => (st.1 + 1, if st.1 == u then st.2 else φ :: st.2)) (idx, acc)
      r.2 = (if idx ≤ u ∧ u < idx + ls.length then (ls.eraseIdx (u - idx)).reverse else ls.reverse) ++ acc := by
    intro ls; induction ls with
    | nil => intro acc idx; simp
    | cons φ rest ih =>
      intro acc idx; dsimp only [List.foldl_cons]; rw [ih]
      by_cases he : idx = u
      · subst he
        have h3 : idx ≤ idx ∧ idx < idx + (rest.length + 1) := by omega
        simp [h3]
      · have h1 : (idx == u) = false := by simp [he]
        simp only [h1, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        by_cases hlt : idx < u ∧ u < idx + (rest.length + 1)
        · have h2 : idx + 1 ≤ u ∧ u < idx + 1 + rest.length := by omega
          have h3 : idx ≤ u ∧ u < idx + (rest.length + 1) := by omega
          have hsub : u - idx = (u - (idx + 1)) + 1 := by omega
          simp [h2, h3, hsub, List.eraseIdx_cons_succ]
        · have h2 : ¬ (idx + 1 ≤ u ∧ u < idx + 1 + rest.length) := by omega
          have h3 : ¬ (idx ≤ u ∧ u < idx + (rest.length + 1)) := by omega
          simp [h2, h3]
  have h0 := hgen F [] 0
  simp only [Nat.zero_le, true_and, Nat.zero_add, Nat.sub_zero, List.append_nil] at h0
  constructor
  · intro hu; dsimp only [eraseIdxRev]; rw [h0]; simp [hu, List.length_eraseIdx_of_lt hu]
  · intro φ; dsimp only [eraseIdxRev]; rw [h0]
    by_cases hu : u < F.length
    · simp [hu]
    · simp [hu, List.eraseIdx_of_length_le (by omega : F.length ≤ u)]

private theorem evalB_eraseIdxProg {env : List Val} (uIdx fIdx u : Nat) (F : List CNF) (W : Nat)
    (huW : u ≤ F.length) (hF : ∀ φ ∈ F, CNF.weight φ ≤ W)
    (hu : env.getD uIdx .nil = natToVal u) (hf : env.getD fIdx .nil = cnfListToVal F) :
    EvalB env (eraseIdxProg uIdx fIdx) (cnfListToVal (eraseIdxRev F u))
      ((F.length + 1) ^ 2 * (30 * W + 60) + 120) := by
  have hc1 : constValSteps (natToVal 1) ≤ 9 := by
    have := constValSteps_le (natToVal 1); have := size_natToVal_le_linear 1; nlinarith
  let encSt : Nat × List CNF → Val := fun st => Val.pair (natToVal st.1) (cnfListToVal st.2)
  have hfold : EvalB env
      (.foldList (.var fIdx) (.pair .nil .nil)
        (.pair (.natAdd (.fst (.var 1)) (OracleProg.constNat 1))
          (.cond (.eqVal (.fst (.var 1)) (.var (uIdx + 2))) (.snd (.var 1))
            (.pair (.var 0) (.snd (.var 1))))))
      (encSt (F.foldl (fun st φ => (st.1 + 1, if st.1 == u then st.2 else φ :: st.2)) (0, [])))
      ((F.length + 1) ^ 2 * (28 * W + 56) + 90) :=
    EvalB.foldList_inv (encA := cnfToVal) (encB := encSt)
    (f := fun st φ => (st.1 + 1, if st.1 == u then st.2 else φ :: st.2))
    (Inv := fun ls st => st.1 + ls.length = F.length ∧ st.2.length ≤ st.1 ∧
      (∀ φ ∈ ls, CNF.weight φ ≤ W) ∧ (∀ φ ∈ st.2, CNF.weight φ ≤ W))
    (S := (F.length + 1) * (24 * W + 44) + 50) (es := F) (a0 := (0, []))
    (EvalB.var (v := listToVal (F.map cnfToVal)) hf)
    ((EvalB.pair EvalB.nil EvalB.nil).cast
      (by simp [encSt, natToVal_zero, cnfListToVal, listToVal]) (le_refl _))
    ⟨by omega, by simp, hF, by simp⟩
    (fun φ ls st ⟨hidx, hlen, hls, ha⟩ =>
      ⟨by simp only [List.length_cons] at hidx; omega,
       by split <;> simp <;> omega,
       fun ψ hψ => hls ψ (by simp [hψ]),
       fun ψ hψ => by
         by_cases he : st.1 == u
         · simp [he] at hψ; exact ha ψ hψ
         · simp [he] at hψ; rcases hψ with rfl | hψ'
           · exact hls ψ (by simp)
           · exact ha ψ hψ'⟩)
    (fun φ ls st ⟨hidx, hlen, hls, ha⟩ => by
      have hpW : CNF.weight φ ≤ W := hls φ (by simp)
      have hpSz : (cnfToVal φ).size ≤ 4 * W + 1 := le_trans (size_cnfToVal_le φ) (by omega)
      have hst1Sz : (natToVal st.1).size ≤ 2 * F.length + 1 :=
        le_trans (size_natToVal_le_linear st.1) (by omega)
      have hst1pSz : (natToVal (st.1 + 1)).size ≤ 2 * F.length + 3 :=
        le_trans (size_natToVal_le_linear (st.1 + 1)) (by omega)
      have huSz : (natToVal u).size ≤ 2 * F.length + 1 :=
        le_trans (size_natToVal_le_linear u) (by omega)
      have hst2Sz : (cnfListToVal st.2).size ≤ F.length * (4 * W + 2) + 1 :=
        le_trans (size_cnfListToVal_le st.2 W ha)
          (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1)
      have hstSz : (encSt st).size ≤ F.length * (4 * W + 2) + 2 * F.length + 3 := by
        simp [encSt, Val.size]; omega
      let envS := cnfToVal φ :: encSt st :: env
      have hv0 := EvalB.var (env := envS) (i := 0) (v := cnfToVal φ) rfl
      have hv1 := EvalB.var (env := envS) (i := 1) (v := encSt st) rfl
      have hadd := EvalB.binOp (op := .natAdd) (EvalB.unOp (op := .fst) hv1) (EvalB.constNat (k := 1))
      have heq := EvalB.binOp (op := .eqVal) (EvalB.unOp (op := .fst) hv1)
        (EvalB.var (env := envS) (i := uIdx + 2) (v := natToVal u)
          (by simp only [envS, List.getD_cons_succ]; exact hu))
      have hs1 := EvalB.unOp (op := .snd) hv1
      by_cases hiu : st.1 = u
      · exact (EvalB.pair hadd (EvalB.condT heq
          (by simp [encSt, UnOp.apply, BinOp.apply, hiu, Val.isTrue_bit]) hs1)).cast
          (by simp [encSt, UnOp.apply, BinOp.apply, hiu])
          (by simp [encSt, UnOp.apply, BinOp.apply, Val.size]; nlinarith)
      · exact (EvalB.pair hadd (EvalB.condF heq
          (by simp [encSt, UnOp.apply, BinOp.apply, Val.isTrue_bit, natToVal_ne_of_ne hiu])
          (EvalB.pair hv0 hs1))).cast
          (by simp [encSt, UnOp.apply, BinOp.apply, hiu, cnfListToVal, listToVal])
          (by simp [encSt, UnOp.apply, BinOp.apply, Val.size]; nlinarith))
    (B := (F.length + 1) ^ 2 * (28 * W + 56) + 90)
    (by have hFL := size_cnfListToVal_le F W hF
        dsimp only [cnfListToVal] at hFL; simp [Val.size]; nlinarith)
  have hresW : ∀ φ ∈ eraseIdxRev F u, CNF.weight φ ≤ W := fun φ hφ =>
    hF φ (List.mem_of_mem_eraseIdx ((eraseIdxRev_spec F u).2 φ |>.mp hφ))
  have hresLen : (eraseIdxRev F u).length ≤ F.length := by
    by_cases hlt : u < F.length
    · rw [(eraseIdxRev_spec F u).1 hlt]; omega
    · have hgen := (eraseIdxRev_spec F u).2
      have hsub : (eraseIdxRev F u).length ≤ F.length := by
        have hcnt : ∀ (ls acc : List CNF) (i : Nat),
            (ls.foldl (fun st φ => (st.1 + 1, if st.1 == u then st.2 else φ :: st.2)) (i, acc)).2.length ≤
              ls.length + acc.length := by
          intro ls; induction ls with | nil => intro _ _; simp | cons x r ih =>
            intro acc i; dsimp only [List.foldl_cons]
            have := ih (if i == u then acc else x :: acc) (i + 1)
            by_cases hi : i = u <;> simp [hi] at this ⊢ <;> omega
        simpa [eraseIdxRev] using hcnt F [] 0
      exact hsub
  have hresSz : (cnfListToVal (eraseIdxRev F u)).size ≤ F.length * (4 * W + 2) + 1 :=
    le_trans (size_cnfListToVal_le _ W hresW)
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hresLen) 1)
  exact (EvalB.unOp (op := .snd) hfold).cast
    (by simp [eraseIdxRev, encSt, UnOp.apply])
    (by dsimp only [eraseIdxRev] at hresSz; simp only [beq_iff_eq] at hresSz
        simp [encSt, UnOp.apply]; nlinarith)

/-! ### Bit-Indexed OR-Compression Frontier Pruner & Polynomial-Time `CNF-SAT` Solver -/

/-- Oracle-free program pruning a `2 ^ n`-formula frontier (`var fIdx`) down to `2 ^ n - 1`
formulas using an oracle-free `(n, 2 ^ n - 1)`-enumerator `E` with time bound `B`. -/
def pruneFrontierProg (E : OracleProg) (B : PolyBound) (n fIdx : Nat) : OracleProg :=
  .letIn
    (.foldNat (OracleProg.constNat n) .nil
      (.letIn (.natSub (OracleProg.constNat (n - 1)) (.var 0))
        (.letIn (orDisjBitProg 0 (fIdx + 3))
          (.pair (encodeCnfProg 0) (.var 3)))))
    (.letIn
      (.snd (.sim (OracleProg.constNat (encodeProg E)) (.var 0) .nil
        (OracleProg.polyEvalProg B (.valSize (.var 0)))))
      (.letIn (OracleProg.constNat n)
        (.letIn (mapVecToNatProg 0 1)
          (.letIn (OracleProg.constNat (2 ^ n))
            (.letIn (firstMissingProg 0 1)
              (eraseIdxProg 0 (fIdx + 6)))))))

/-- `pruneFrontierProg` is syntactically oracle-free. -/
theorem pruneFrontierProg_oracleFree (E : OracleProg) (B : PolyBound) (n fIdx : Nat) :
    (pruneFrontierProg E B n fIdx).OracleFree := by
  simp only [pruneFrontierProg, OracleProg.OracleFree, OracleProg.constNat_oracleFree,
    orDisjBitProg_oracleFree, encodeCnfProg_oracleFree, mapVecToNatProg_oracleFree,
    firstMissingProg_oracleFree, eraseIdxProg_oracleFree, true_and, and_true]
  exact OracleProg.polyEvalProg_oracleFree _ trivial

/-- Helper turning `iterNat` reverse-indexed tuple assembly into `tupleToVal`. -/
private theorem iterNat_tupleToVal (n : Nat) (hn : 1 ≤ n) (xs : Fin n → Word) :
    iterNat (fun k acc => Val.pair (wordToVal (xs ⟨(n - 1) - k, by omega⟩)) acc) 0 n .nil =
      tupleToVal n xs := by
  have hgen : ∀ (c k : Nat) (hkc : k + c = n) (acc : Val),
      iterNat (fun j a => Val.pair (wordToVal (xs ⟨(n - 1) - j, by omega⟩)) a) k c acc =
        (List.finRange c).foldr
          (fun i a => Val.pair (wordToVal (xs ⟨i.val, lt_of_lt_of_le i.isLt (by omega)⟩)) a) acc := by
    intro c; induction c with
    | zero => intro k hkc acc; simp [iterNat]
    | succ c ih =>
      intro k hkc acc
      simp only [iterNat]
      rw [ih (k + 1) (by omega) _]
      have hfr : List.finRange (c + 1) =
          (List.finRange c).map (Fin.castSucc) ++ [⟨c, by omega⟩] := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [List.getElem_finRange, List.getElem_append]
          by_cases hic : i < c
          · simp [hic]
          · have : i = c := by simp at h1; omega
            subst this; simp
      rw [hfr, List.foldr_append, List.foldr_cons, List.foldr_nil, List.foldr_map]
      congr 1
      have hidx : (n - 1) - k = c := by omega
      simp [hidx]
  have h0 := hgen n 0 (by omega) .nil
  rw [h0]
  unfold tupleToVal
  have hfold : ∀ (l : List (Fin n)),
      l.foldr (fun i a => Val.pair (wordToVal (xs i)) a) .nil =
        listToVal (l.map (fun i => wordToVal (xs i))) := by
    intro l; induction l with | nil => rfl | cons i is ih => simp [listToVal, ih]
  exact hfold (List.finRange n)

private theorem prune_final_budget
    {cN cNm1 cE c2n n K W sTup sPE Bval rSz Tsz sMap sFM Psim2V PpolyV PlinV PtotV : Nat}
    (hK : 1 ≤ K) (hnK : n ≤ K)
    (hTup : sTup ≤ (n + 1) * K * 1000 * PpolyV + (n + 1) * K * (cNm1 + 2000))
    (hTsz : Tsz ≤ 2 * (n + 1) * PpolyV + 2 * n + 1)
    (hMap : sMap ≤ (200 * (n + 1) * (n + 1) + 300) * Psim2V)
    (hFM : sFM ≤ K ^ 2 * (12 * n + 80))
    (hrSz : rSz ≤ Psim2V) (hsPE : sPE ≤ Psim2V) (hB : Bval ≤ Psim2V)
    (hPlin : (K ^ 2 * 60 + 200 * (n + 1) * K) * W +
      (2 * cN + cE + c2n + (n + 1) * K * (cNm1 + 2000) + K ^ 2 * (12 * n + 260) + 4000) ≤ PlinV)
    (hPtot : (200 * (n + 1) * (n + 1) + 400) * Psim2V +
      (1200 * (n + 1) * K + 1200) * PpolyV + PlinV ≤ PtotV) :
    1 + (1 + cN + 1 + sTup) +
      (1 + (1 + (1 + (cE + (1 + Tsz) + 1 + sPE) + Bval + 2) + rSz) +
        (1 + cN + (1 + sMap + (1 + c2n + (1 + sFM + (K ^ 2 * (30 * W + 60) + 120)))))) ≤ PtotV := by
  have hErase : K ^ 2 * (30 * W + 60) + 120 = K ^ 2 * 30 * W + K ^ 2 * 60 + 120 := by ring
  rw [hErase]
  have hPol : (n + 1) * K * 1000 * PpolyV + 2 * (n + 1) * PpolyV ≤
      (1200 * (n + 1) * K + 1200) * PpolyV := by
    have h1 : (n + 1) * K * 1000 + 2 * (n + 1) ≤ 1200 * (n + 1) * K + 1200 := by nlinarith
    have h2 := Nat.mul_le_mul_right PpolyV h1
    have h3 : ((n + 1) * K * 1000 + 2 * (n + 1)) * PpolyV =
        (n + 1) * K * 1000 * PpolyV + 2 * (n + 1) * PpolyV := by ring
    omega
  have hSim : (200 * (n + 1) * (n + 1) + 300) * Psim2V + 4 * Psim2V ≤
      (200 * (n + 1) * (n + 1) + 400) * Psim2V := by
    have h1 : (200 * (n + 1) * (n + 1) + 300) + 4 ≤ 200 * (n + 1) * (n + 1) + 400 := by
      rw [Nat.add_assoc]; exact Nat.add_le_add_left (by decide) _
    have h2 := Nat.mul_le_mul_right Psim2V h1
    have h3 : ((200 * (n + 1) * (n + 1) + 300) + 4) * Psim2V =
        (200 * (n + 1) * (n + 1) + 300) * Psim2V + 4 * Psim2V := by ring
    rwa [h3] at h2
  have hW : K ^ 2 * 30 * W ≤ (K ^ 2 * 60 + 200 * (n + 1) * K) * W :=
    Nat.mul_le_mul_right W (le_trans (Nat.mul_le_mul_left (K ^ 2) (by decide : 30 ≤ 60)) (Nat.le_add_right _ _))
  have h2nK2 : 2 * n ≤ K ^ 2 * 120 := by
    have hKsq : K ≤ K ^ 2 := Nat.le_self_pow (by decide) K
    have : 2 * n ≤ 2 * K ^ 2 := by omega
    have : 2 * K ^ 2 ≤ K ^ 2 * 120 := by nlinarith
    omega
  have hK2le : K ^ 2 * (12 * n + 80) + K ^ 2 * 60 + 2 * n ≤ K ^ 2 * (12 * n + 260) := by
    have h1 : K ^ 2 * (12 * n + 260) = K ^ 2 * (12 * n + 80) + K ^ 2 * 60 + K ^ 2 * 120 := by ring
    omega
  omega

private theorem evalB_pruneTupleProg {env : List Val} (n fIdx W : Nat) (hn : 1 ≤ n)
    (F : List CNF) (hFLen : F.length = 2 ^ n) (hFW : ∀ φ ∈ F, CNF.weight φ ≤ W)
    (hf : env.getD fIdx .nil = cnfListToVal F) :
    let C := 4 ^ (2 ^ n)
    let M := C * (W + 2 ^ n + 2)
    let K := 2 ^ n + 1
    let cN := constValSteps (natToVal n)
    let cNm1 := constValSteps (natToVal (n - 1))
    let S_tup := (M + 1) ^ 4 * 400 + (M + 1) ^ 3 * 530 * K + cNm1 + 4 * n * M + 1800
    EvalB env
      (.foldNat (OracleProg.constNat n) .nil
        (.letIn (.natSub (OracleProg.constNat (n - 1)) (.var 0))
          (.letIn (orDisjBitProg 0 (fIdx + 3))
            (.pair (encodeCnfProg 0) (.var 3)))))
      (tupleToVal n (fun i : Fin n => CNF.encode (CNF.orDisjBit i.val F)))
      (1 + cN + 1 + n * (S_tup + 1)) := by
  intro C M K cN cNm1 S_tup
  let W1 : Nat := W + 2 ^ n
  have hFW1 : ∀ φ ∈ F, CNF.weight φ ≤ W1 := fun φ hφ => le_trans (hFW φ hφ) (by omega)
  let xs : Fin n → Word := fun i => CNF.encode (CNF.orDisjBit i.val F)
  have hCpos : 1 ≤ C := Nat.one_le_pow _ _ (by omega)
  have hWleM : W1 + 2 ≤ M := by dsimp only [M, W1]; nlinarith
  have hxsLen : ∀ i : Fin n, (xs i).length ≤ M := by
    intro i; dsimp only [xs]; rw [CNF.length_encode]
    have hspec := (CNF.orDisjBit_spec i.val F).2 W1 hFW1
    simpa [hFLen, C, M, W1] using hspec
  have hfn := EvalB.foldNat_inv (env := env) (encB := id)
    (f := fun j acc => Val.pair (wordToVal (xs ⟨(n - 1) - j, by omega⟩)) acc)
    (Inv := fun j acc => acc.size ≤ j * (2 * M + 2) + 1) (N := n) (S := S_tup) (a0 := .nil)
    (B := 1 + cN + 1 + n * (S_tup + 1))
    (EvalB.constNat (k := n)) EvalB.nil (by simp [Val.size])
    (fun j acc hj hacc => by
      have hxl := hxsLen ⟨(n - 1) - j, by omega⟩
      have hws := size_wordToVal (xs ⟨(n - 1) - j, by omega⟩)
      simp only [Val.size]
      have : (j + 1) * (2 * M + 2) = j * (2 * M + 2) + (2 * M + 2) := by ring
      omega)
    (fun j acc hj hacc => by
      let b : Nat := (n - 1) - j
      have hbLt : b < n := by omega
      have hn2 : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
      let env0 := natToVal j :: acc :: env
      have hsub := (EvalB.binOp (op := .natSub) (EvalB.constNat (k := n - 1))
        (EvalB.var (env := env0) (i := 0) (v := natToVal j) rfl)).cast
        (v₂ := natToVal b) (by simp [BinOp.apply, b]) (le_refl _)
      let env1 := natToVal b :: env0
      have hor : EvalB env1 (orDisjBitProg 0 (fIdx + 3)) (cnfToVal (CNF.orDisjBit b F))
          ((M + 1) ^ 3 * 520 * K + 700) := by
        have h1 := evalB_orDisjBitProg (env := env1) 0 (fIdx + 3) b F W1
          (by omega) (by omega) hFW1 rfl (by simp only [env1, env0, List.getD_cons_succ]; exact hf)
        simpa only [hFLen, C, M, K, W1] using h1
      let env2 := cnfToVal (CNF.orDisjBit b F) :: env1
      have hforW : CNF.weight (CNF.orDisjBit b F) ≤ M := by
        have := (CNF.orDisjBit_spec b F).2 W1 hFW1; simpa only [hFLen, C, M, W1] using this
      have henc := evalB_encodeCnfProg (env := env2) 0 (CNF.orDisjBit b F) M hforW rfl
      have hv3 := EvalB.var (env := env2) (i := 3) (v := acc) rfl
      have hpr := EvalB.pair henc hv3
      have hjSz : (natToVal j).size ≤ 2 * n + 1 :=
        le_trans (size_natToVal_le_linear j) (by omega)
      have hbSz : (natToVal b).size ≤ 2 * n + 1 :=
        le_trans (size_natToVal_le_linear b) (by omega)
      have haccLe : acc.size ≤ n * (2 * M + 2) + 1 :=
        le_trans hacc (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1)
      have hws : (wordToVal (xs ⟨b, hbLt⟩)).size ≤ 2 * M + 1 := by
        rw [size_wordToVal]; have := hxsLen ⟨b, hbLt⟩; omega
      have hnM : n * (2 * M + 2) = 2 * n * M + 2 * n := by ring
      have h4nM : 2 * (2 * n * M) = 4 * n * M := by ring
      have h2nM : 2 * n ≤ 2 * M := by omega
      have hM1le4 : M + 1 ≤ (M + 1) ^ 4 := Nat.le_self_pow (by decide) (M + 1)
      have horLe : (M + 1) ^ 3 * 520 * K ≤ (M + 1) ^ 3 * 530 * K :=
        Nat.mul_le_mul_right K (Nat.mul_le_mul_left _ (by decide))
      exact (EvalB.letIn hsub (EvalB.letIn hor hpr)).cast
        (by simp [xs, b])
        (by simp only [BinOp.apply, Val.size, valToNat_natToVal]
            have hws' : (wordToVal (CNF.encode (CNF.orDisjBit b F))).size ≤ 2 * M + 1 := hws
            dsimp only [b] at hbSz
            dsimp only [S_tup]; omega))
    (by omega)
  simpa [iterNat_tupleToVal n hn xs] using hfn

private theorem prune_mid_bounds {n K M cNm1 PpolyV PsimV Psim2V sMap sFM Tsz : Nat}
    (hK1 : 1 ≤ K) (hnK : n ≤ K) (hM1pow : (M + 1) ^ 4 ≤ PpolyV)
    (hTszM : Tsz ≤ 2 * n * M + 2 * n + 1)
    (hsMap : sMap ≤ (PsimV + 1) * ((n + 1) * (30 * PsimV + 70 * n + 160)))
    (hPsim2Ge : (PsimV + 1) ^ 2 ≤ Psim2V)
    (hsFM : sFM ≤ K * (K * (12 * n + 40) + 40)) :
    let S_tup := (M + 1) ^ 4 * 400 + (M + 1) ^ 3 * 530 * K + cNm1 + 4 * n * M + 1800
    n * (S_tup + 1) ≤ (n + 1) * K * 1000 * PpolyV + (n + 1) * K * (cNm1 + 2000) ∧
    Tsz ≤ 2 * (n + 1) * PpolyV + 2 * n + 1 ∧
    sMap ≤ (200 * (n + 1) * (n + 1) + 300) * Psim2V ∧
    sFM ≤ K ^ 2 * (12 * n + 80) := by
  intro S_tup
  have hM3leM4 : (M + 1) ^ 3 ≤ (M + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hM1leM4 : M + 1 ≤ (M + 1) ^ 4 := Nat.le_self_pow (by decide) (M + 1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : S_tup + 1 ≤ K * ((M + 1) ^ 4 * 960 + 4 * M + cNm1 + 2000) := by
      have ha : (M + 1) ^ 4 * 400 ≤ K * ((M + 1) ^ 4 * 400) := Nat.le_mul_of_pos_left _ hK1
      have hb : (M + 1) ^ 3 * 530 * K ≤ K * ((M + 1) ^ 4 * 530) := by
        have h34 : (M + 1) ^ 3 * 530 ≤ (M + 1) ^ 4 * 530 := Nat.mul_le_mul_right 530 hM3leM4
        calc (M + 1) ^ 3 * 530 * K = K * ((M + 1) ^ 3 * 530) := Nat.mul_comm _ _
          _ ≤ K * ((M + 1) ^ 4 * 530) := Nat.mul_le_mul_left K h34
      have h4n : 4 * n * M ≤ K * (4 * M) := by
        calc 4 * n * M = n * (4 * M) := by ring
          _ ≤ K * (4 * M) := Nat.mul_le_mul_right _ hnK
      have hc : cNm1 + 1801 ≤ K * (cNm1 + 2000) :=
        le_trans (by omega) (Nat.le_mul_of_pos_left _ hK1)
      have hdist : K * ((M + 1) ^ 4 * 960 + 4 * M + cNm1 + 2000) =
          K * ((M + 1) ^ 4 * 400) + K * ((M + 1) ^ 4 * 530) + K * ((M + 1) ^ 4 * 30) +
            K * (4 * M) + K * (cNm1 + 2000) := by ring
      dsimp only [S_tup]; linarith
    have h2 : n * (S_tup + 1) ≤ (n + 1) * K * ((M + 1) ^ 4 * 960 + 4 * M + cNm1 + 2000) := by
      rw [Nat.mul_assoc]
      exact le_trans (Nat.mul_le_mul_right _ (Nat.le_succ n)) (Nat.mul_le_mul_left (n + 1) h1)
    have h3 : (M + 1) ^ 4 * 960 + 4 * M ≤ 1000 * PpolyV := by linarith
    have h4 : (n + 1) * K * ((M + 1) ^ 4 * 960 + 4 * M + cNm1 + 2000) ≤
        (n + 1) * K * (1000 * PpolyV + (cNm1 + 2000)) :=
      Nat.mul_le_mul_left _ (by linarith)
    have h5 : (n + 1) * K * (1000 * PpolyV + (cNm1 + 2000)) =
        (n + 1) * K * 1000 * PpolyV + (n + 1) * K * (cNm1 + 2000) := by ring
    exact le_trans h2 (h5 ▸ h4)
  · have hMn : n * M ≤ (n + 1) * (M + 1) ^ 4 := Nat.mul_le_mul (Nat.le_succ n) (by linarith)
    have hMp : (n + 1) * (M + 1) ^ 4 ≤ (n + 1) * PpolyV := Nat.mul_le_mul_left _ hM1pow
    linarith
  · have h2 : (n + 1) * (30 * PsimV + 70 * n + 160) ≤
        (PsimV + 1) * (200 * (n + 1) * (n + 1) + 300) := by
      have ha : 30 * PsimV + 70 * n + 160 ≤ (PsimV + 1) * (200 * (n + 1)) := by nlinarith
      have hb : (n + 1) * (30 * PsimV + 70 * n + 160) ≤
          (n + 1) * ((PsimV + 1) * (200 * (n + 1))) := Nat.mul_le_mul_left _ ha
      nlinarith
    have h3 := Nat.mul_le_mul_left (PsimV + 1) h2
    have h4 : (PsimV + 1) * ((PsimV + 1) * (200 * (n + 1) * (n + 1) + 300)) =
        (200 * (n + 1) * (n + 1) + 300) * (PsimV + 1) ^ 2 := by ring
    have h5 := Nat.mul_le_mul_left (200 * (n + 1) * (n + 1) + 300) hPsim2Ge
    linarith
  · have h1 : K * (K * (12 * n + 40) + 40) = K ^ 2 * (12 * n + 40) + 40 * K := by ring
    have hKsq : K ≤ K ^ 2 := Nat.le_self_pow (by decide) K
    have h2 : K ^ 2 * (12 * n + 80) = K ^ 2 * (12 * n + 40) + 40 * K ^ 2 := by ring
    linarith

/-- Existence of a fixed `PolyBound` bounding `pruneFrontierProg E B n fIdx` uniformly in `W`,
together with exact frontier satisfiability, weight, variable, and length invariants. -/
private theorem evalB_pruneFrontierProg (E : OracleProg) (B : PolyBound) (n : Nat) (hn : 1 ≤ n)
    (hE : ∀ xs : Fin n → Word, ∃ res : EvalRes,
      evalCore none [] [tupleToVal n xs] E (B.eval (tupleLen n xs)) = some res ∧
      (valToVecList n res.val).length ≤ 2 ^ n - 1 ∧
      (fun i => CNF_SAT (xs i)) ∈ valToVecList n res.val) :
    ∃ P : PolyBound, ∀ {env : List Val} (fIdx k W : Nat) (F : List CNF),
      F.length = 2 ^ n →
      (∀ φ ∈ F, CNF.weight φ ≤ W ∧ φ.varsLt k) →
      env.getD fIdx .nil = cnfListToVal F →
      ∃ F' : List CNF,
        F'.length = 2 ^ n - 1 ∧
        (∀ φ ∈ F', CNF.weight φ ≤ W ∧ φ.varsLt k) ∧
        ((∃ φ ∈ F', φ.sat) ↔ (∃ φ ∈ F, φ.sat)) ∧
        EvalB env (pruneFrontierProg E B n fIdx) (cnfListToVal F') (P.eval W) := by
  let C : Nat := 4 ^ (2 ^ n)
  let cN : Nat := constValSteps (natToVal n)
  let cNm1 : Nat := constValSteps (natToVal (n - 1))
  let cE : Nat := constValSteps (natToVal (encodeProg E))
  let c2n : Nat := constValSteps (natToVal (2 ^ n))
  let D : Nat := 2 ^ n + 2
  let K : Nat := 2 ^ n + 1
  let Bsz : PolyBound := PolyBound.linear (2 * n * C * D + 2 * n + 1)
  let Psim : PolyBound := (B.comp Bsz).add ((polyEvalValSizeBound B).comp Bsz)
  let Psim2 : PolyBound := (Psim.add (PolyBound.const 1)).mul (Psim.add (PolyBound.const 1))
  let Ppoly : PolyBound := ⟨(C * D + 1) ^ 4, 4⟩
  let Plin : PolyBound := PolyBound.linear
    (K ^ 2 * 60 + 200 * (n + 1) * K + 2 * cN + cE + c2n + (n + 1) * K * (cNm1 + 2000) +
      K ^ 2 * (12 * n + 260) + 4000)
  let Ptotal : PolyBound :=
    (PolyBound.scale (200 * (n + 1) * (n + 1) + 400) Psim2).add
      ((PolyBound.scale (1200 * (n + 1) * K + 1200) Ppoly).add Plin)
  refine ⟨Ptotal, ?_⟩
  intro env fIdx k W F hFLen hF hf
  have hFW : ∀ φ ∈ F, CNF.weight φ ≤ W := fun φ hφ => (hF φ hφ).1
  let W1 : Nat := W + 2 ^ n
  have hFW1 : ∀ φ ∈ F, CNF.weight φ ≤ W1 := fun φ hφ => le_trans (hFW φ hφ) (by omega)
  let xs : Fin n → Word := fun i => CNF.encode (CNF.orDisjBit i.val F)
  let T : Val := tupleToVal n xs
  let M : Nat := C * (W1 + 2)
  have hCpos : 1 ≤ C := Nat.one_le_pow _ _ (by omega)
  have hDge2 : 2 ≤ D := by dsimp only [D]; omega
  have hWleM : W1 + 2 ≤ M := by dsimp only [M]; nlinarith
  have hxsLen : ∀ i : Fin n, (xs i).length ≤ M := by
    intro i; dsimp only [xs]; rw [CNF.length_encode]
    have hspec := (CNF.orDisjBit_spec i.val F).2 W1 hFW1
    simpa [hFLen, C, M] using hspec
  have htupLen : tupleLen n xs ≤ n * M := by
    unfold tupleLen
    have hgen : ∀ l : List (Fin n), (l.map (fun i => (xs i).length)).sum ≤ l.length * M := by
      intro l; induction l with
      | nil => simp
      | cons i is ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have := hxsLen i
        have : (is.length + 1) * M = is.length * M + M := by ring
        omega
    simpa [List.length_finRange] using hgen (List.finRange n)
  have hWD : W + D ≤ D * (W + 1) := by nlinarith
  have hTsz : T.size ≤ Bsz.eval W := by
    dsimp only [T, Bsz, PolyBound.linear, PolyBound.eval]
    simp only [Nat.pow_one]
    rw [size_tupleToVal]
    have h1 : 2 * tupleLen n xs ≤ 2 * (n * M) := Nat.mul_le_mul_left 2 htupLen
    have h2 : M ≤ C * D * (W + 1) := by
      have : W1 + 2 = W + D := by dsimp only [W1, D]; omega
      calc M = C * (W + D) := by dsimp only [M]; rw [this]
        _ ≤ C * (D * (W + 1)) := Nat.mul_le_mul_left C hWD
        _ = C * D * (W + 1) := by ring
    have h3 : 2 * (n * M) ≤ 2 * n * C * D * (W + 1) := by
      calc 2 * (n * M) = 2 * n * M := by ring
        _ ≤ 2 * n * (C * D * (W + 1)) := Nat.mul_le_mul_left _ h2
        _ = 2 * n * C * D * (W + 1) := by ring
    have h4 : (2 * n * C * D + 2 * n + 1) * (W + 1) =
        2 * n * C * D * (W + 1) + (2 * n + 1) * (W + 1) := by ring
    have h5 : 2 * n + 1 ≤ (2 * n + 1) * (W + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  obtain ⟨res, hEres, hElen, hEmem⟩ := hE xs
  have hTlenLe : tupleLen n xs ≤ T.size := by dsimp only [T]; rw [size_tupleToVal]; omega
  have hEresSz : evalCore none [] [T] E (B.eval T.size) = some res :=
    evalCore_mono_le hEres (B.mono hTlenLe)
  have hrSz : res.val.size ≤ B.eval T.size :=
    le_trans (evalCore_size_le_steps hEresSz) (evalCore_steps_bounds hEresSz).2
  have hBmono : B.eval T.size ≤ (B.comp Bsz).eval W :=
    le_trans (B.mono hTsz) (PolyBound.comp_le B Bsz W)
  have hPEmono : (polyEvalValSizeBound B).eval T.size ≤ ((polyEvalValSizeBound B).comp Bsz).eval W :=
    le_trans ((polyEvalValSizeBound B).mono hTsz) (PolyBound.comp_le (polyEvalValSizeBound B) Bsz W)
  have hB_le_Psim : B.eval T.size ≤ Psim.eval W :=
    le_trans (Nat.le_add_right _ _) (le_trans (Nat.add_le_add_right hBmono _) (PolyBound.add_le _ _ W))
  have hPE_le_Psim : (polyEvalValSizeBound B).eval T.size ≤ Psim.eval W :=
    le_trans (Nat.le_add_left _ _) (le_trans (Nat.add_le_add_left hPEmono _) (PolyBound.add_le _ _ W))
  have hPsim2Ge : (Psim.eval W + 1) ^ 2 ≤ Psim2.eval W := by
    have h1 : Psim.eval W + 1 ≤ (Psim.add (PolyBound.const 1)).eval W :=
      le_trans (Nat.add_le_add_left (PolyBound.le_const 1 W) _) (PolyBound.add_le _ _ W)
    have h2 : (Psim.eval W + 1) ^ 2 = (Psim.eval W + 1) * (Psim.eval W + 1) := by ring
    rw [h2]
    exact le_trans (Nat.mul_le_mul h1 h1) (PolyBound.mul_le _ _ W)
  have hPsimLe : Psim.eval W ≤ Psim2.eval W := by
    have h1 : Psim.eval W + 1 ≤ (Psim.eval W + 1) ^ 2 := Nat.le_self_pow (by decide) _
    exact le_trans (Nat.le_succ _) (le_trans h1 hPsim2Ge)
  let codes : List Nat := mapVecCodes n res.val
  have h2n1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  have hcodesLen : codes.length < 2 ^ n := by
    dsimp only [codes]; rw [length_mapVecCodes]
    exact lt_of_le_of_lt hElen (Nat.sub_lt h2n1 (by decide : 0 < 1))
  have hcodesLt : ∀ c ∈ codes, c < 2 ^ n := fun c hc => lt_two_pow_of_mem_mapVecCodes hc
  let uStar : Nat := firstMissing (2 ^ n) codes
  have huSpec := firstMissing_spec hcodesLen
  have huLt : uStar < 2 ^ n := huSpec.1
  have huNotMem : uStar ∉ codes := huSpec.2
  have huVecNotMem : natToVec n uStar ∉ valToVecList n res.val := by
    intro hmem
    have : vecToNat n (natToVec n uStar) ∈ codes :=
      (mem_mapVecCodes_iff n res.val _).mpr ⟨natToVec n uStar, hmem, rfl⟩
    rw [vecToNat_natToVec huLt] at this
    exact huNotMem this
  have hneq : natToVec n uStar ≠ fun b : Fin n => decide (CNF.orDisjBit b.val F).sat := by
    intro heq
    have hsatEq : (fun i : Fin n => CNF_SAT (xs i)) = natToVec n uStar := by
      rw [heq]; funext i
      dsimp only [CNF_SAT, xs]; rw [CNF.decode_encode]
    rw [hsatEq] at hEmem
    exact huVecNotMem hEmem
  let F' : List CNF := eraseIdxRev F uStar
  have hF'spec := eraseIdxRev_spec F uStar
  have hF'len : F'.length = 2 ^ n - 1 := by
    have h1 : F'.length = F.length - 1 := hF'spec.1 (by omega : uStar < F.length)
    omega
  have hF'inv : ∀ φ ∈ F', CNF.weight φ ≤ W ∧ φ.varsLt k := fun φ hφ =>
    hF φ (List.mem_of_mem_eraseIdx (hF'spec.2 φ |>.mp hφ))
  have hF'sat : (∃ φ ∈ F', φ.sat) ↔ (∃ φ ∈ F, φ.sat) := by
    have h1 : (∃ φ ∈ F', φ.sat) ↔ (∃ φ ∈ F.eraseIdx uStar, φ.sat) :=
      ⟨fun ⟨φ, hφ, hs⟩ => ⟨φ, (hF'spec.2 φ).mp hφ, hs⟩,
       fun ⟨φ, hφ, hs⟩ => ⟨φ, (hF'spec.2 φ).mpr hφ, hs⟩⟩
    rw [h1]
    exact (bggo93_frontier_erase_sat_iff hFLen huLt hneq).symm
  have hM1pow : (M + 1) ^ 4 ≤ Ppoly.eval W := by
    dsimp only [Ppoly, PolyBound.eval]
    have hlin : M + 1 ≤ (C * D + 1) * (W + 1) := by
      have : W1 + 2 = W + D := by dsimp only [W1, D]; omega
      have h1 : M ≤ C * D * (W + 1) := by
        calc M = C * (W + D) := by dsimp only [M]; rw [this]
          _ ≤ C * (D * (W + 1)) := Nat.mul_le_mul_left C hWD
          _ = C * D * (W + 1) := by ring
      have h2 : (C * D + 1) * (W + 1) = C * D * (W + 1) + (W + 1) := by ring
      omega
    have hp4 : (M + 1) ^ 4 ≤ ((C * D + 1) * (W + 1)) ^ 4 := Nat.pow_le_pow_left hlin 4
    rw [Nat.mul_pow] at hp4; omega
  have hM3leM4 : (M + 1) ^ 3 ≤ (M + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hM1leM4 : M + 1 ≤ (M + 1) ^ 4 := Nat.le_self_pow (by decide) (M + 1)
  have hK1 : 1 ≤ K := by dsimp only [K]; omega
  have hnK : n ≤ K := by have := Nat.lt_two_pow_self (n := n); dsimp only [K]; omega
  let S_tup : Nat := (M + 1) ^ 4 * 400 + (M + 1) ^ 3 * 530 * K + cNm1 + 4 * n * M + 1800
  have hTup : EvalB env
      (.foldNat (OracleProg.constNat n) .nil
        (.letIn (.natSub (OracleProg.constNat (n - 1)) (.var 0))
          (.letIn (orDisjBitProg 0 (fIdx + 3))
            (.pair (encodeCnfProg 0) (.var 3)))))
      T (1 + cN + 1 + n * (S_tup + 1)) :=
    evalB_pruneTupleProg n fIdx W hn F hFLen hFW hf
  -- Step 2..7: simulate E, extract codes, find firstMissing, eraseIdx
  let envT := T :: env
  obtain ⟨sPE, hsPE, hPEev⟩ := evalTo_polyEval_valSize (X := none) (ans := []) B T env
  have hsimEv : EvalB envT
      (.snd (.sim (OracleProg.constNat (encodeProg E)) (.var 0) .nil
        (OracleProg.polyEvalProg B (.valSize (.var 0)))))
      res.val (1 + (1 + (cE + (1 + T.size) + 1 + sPE) + B.eval T.size + 2) + res.val.size) := by
    have hvarT : EvalTo none [] envT (.var 0) T (1 + T.size) 0 [] :=
      EvalTo.var (idx := 0) (env := envT)
    have h := evalTo_snd_sim (a := T) (EvalTo.constNat (encodeProg E)) hvarT hPEev
    dsimp only at h
    rw [decodeProg_encodeProg] at h
    dsimp only at h
    rw [hEresSz] at h
    dsimp only at h
    exact ⟨_, le_refl _, h⟩
  let envR := res.val :: envT
  let envN := natToVal n :: envR
  obtain ⟨sMap, hsMap, hMapEv⟩ :=
    evalTo_mapVecToNatProg (X := none) (ans := []) (env := envN) 0 1 n res.val rfl rfl
  let envC := listToVal (codes.map natToVal) :: envN
  let envP := natToVal (2 ^ n) :: envC
  obtain ⟨sFM, hsFM, hFMEv⟩ :=
    evalTo_firstMissingProg (X := none) (ans := []) (env := envP) 0 1 n (2 ^ n) codes
      (le_refl _) hcodesLt rfl rfl
  let envU := natToVal uStar :: envP
  have hErase : EvalB envU (eraseIdxProg 0 (fIdx + 6)) (cnfListToVal F')
      (K ^ 2 * (30 * W + 60) + 120) := by
    have h1 := evalB_eraseIdxProg (env := envU) 0 (fIdx + 6) uStar F W
      (by omega) hFW rfl (by simp only [envU, envP, envC, envN, envR, envT, List.getD_cons_succ]; exact hf)
    simpa only [hFLen, K, F'] using h1
  have hChain : EvalB env (pruneFrontierProg E B n fIdx) (cnfListToVal F')
      (1 + (1 + cN + 1 + n * (S_tup + 1)) +
        (1 + (1 + (1 + (cE + (1 + T.size) + 1 + sPE) + B.eval T.size + 2) + res.val.size) +
          (1 + cN + (1 + sMap + (1 + c2n + (1 + sFM + (K ^ 2 * (30 * W + 60) + 120))))))) :=
    EvalB.letIn hTup (EvalB.letIn hsimEv (EvalB.letIn (EvalB.constNat (k := n))
      (EvalB.letIn ⟨sMap, le_refl _, hMapEv⟩ (EvalB.letIn (EvalB.constNat (k := 2 ^ n))
        (EvalB.letIn ⟨sFM, le_refl _, hFMEv⟩ hErase)))))
  refine ⟨F', hF'len, hF'inv, hF'sat, hChain.mono ?_⟩
  have hTszM : T.size ≤ 2 * n * M + 2 * n + 1 := by
    dsimp only [T]; rw [size_tupleToVal]
    have h1 := Nat.mul_le_mul_left 2 htupLen
    have h2 : 2 * (n * M) = 2 * n * M := by ring
    omega
  have hrP : res.val.size ≤ Psim.eval W := le_trans hrSz hB_le_Psim
  have hlenP : (valToList res.val).length ≤ Psim.eval W :=
    le_trans (length_valToList_le res.val) hrP
  have hsMapP : sMap ≤ (Psim.eval W + 1) * ((n + 1) * (30 * Psim.eval W + 70 * n + 160)) :=
    le_trans hsMap (Nat.mul_le_mul (Nat.add_le_add_right hlenP 1)
      (Nat.mul_le_mul_left _
        (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 30 hrP) _) _)))
  have hFMle : sFM ≤ K * (K * (12 * n + 40) + 40) :=
    le_trans hsFM (Nat.mul_le_mul_left K
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.le_of_lt hcodesLen))) _))
  have ⟨hStupPoly, hTszPoly, hMapClean, hFMclean⟩ :=
    prune_mid_bounds (cNm1 := cNm1) hK1 hnK hM1pow hTszM hsMapP hPsim2Ge hFMle
  have hPlinLe :
      (K ^ 2 * 60 + 200 * (n + 1) * K) * W +
      (2 * cN + cE + c2n + (n + 1) * K * (cNm1 + 2000) + K ^ 2 * (12 * n + 260) + 4000) ≤
      Plin.eval W := by
    dsimp only [Plin, PolyBound.linear, PolyBound.eval]; simp only [Nat.pow_one]
    set A := K ^ 2 * 60 + 200 * (n + 1) * K
    set C0 := 2 * cN + cE + c2n + (n + 1) * K * (cNm1 + 2000) + K ^ 2 * (12 * n + 260) + 4000
    have hAC : K ^ 2 * 60 + 200 * (n + 1) * K + 2 * cN + cE + c2n +
        (n + 1) * K * (cNm1 + 2000) + K ^ 2 * (12 * n + 260) + 4000 = A + C0 := by
      dsimp only [A, C0]; ring
    rw [hAC]
    have h1 : (A + C0) * (W + 1) = A * W + C0 * W + A + C0 := by ring
    rw [h1]; omega
  have hPtot :
      (200 * (n + 1) * (n + 1) + 400) * Psim2.eval W +
      (1200 * (n + 1) * K + 1200) * Ppoly.eval W +
      Plin.eval W ≤ Ptotal.eval W := by
    dsimp only [Ptotal]
    rw [Nat.add_assoc]
    have h1 := PolyBound.add_le (PolyBound.scale (1200 * (n + 1) * K + 1200) Ppoly) Plin W
    have h2 := PolyBound.add_le (PolyBound.scale (200 * (n + 1) * (n + 1) + 400) Psim2)
      ((PolyBound.scale (1200 * (n + 1) * K + 1200) Ppoly).add Plin) W
    rw [← PolyBound.scale_eval] at h1
    rw [← PolyBound.scale_eval] at h2
    exact le_trans (Nat.add_le_add_left h1 _) h2
  have hsPE_le : sPE ≤ Psim2.eval W := le_trans (le_trans hsPE hPE_le_Psim) hPsimLe
  have hB_le : B.eval T.size ≤ Psim2.eval W := le_trans hB_le_Psim hPsimLe
  have hr_le : res.val.size ≤ Psim2.eval W := le_trans hrSz hB_le
  exact prune_final_budget hK1 hnK hStupPoly hTszPoly hMapClean
    hFMclean hr_le hsPE_le hB_le hPlinLe hPtot

/-- Oracle-free program pushing formula `var psiIdx` onto frontier state `var stIdx = (len, F)`
and immediately invoking `pruneFrontierProg` whenever the frontier reaches length `2 ^ n`. -/
def pushAndPruneProg (E : OracleProg) (B : PolyBound) (n psiIdx stIdx : Nat) : OracleProg :=
  .letIn (.pair (.var psiIdx) (.snd (.var stIdx)))
    (.letIn (.natAdd (.fst (.var (stIdx + 1))) (OracleProg.constNat 1))
      (.cond (.eqVal (.var 0) (OracleProg.constNat (2 ^ n)))
        (.pair (OracleProg.constNat (2 ^ n - 1)) (pruneFrontierProg E B n 1))
        (.pair (.var 0) (.var 1))))

/-- `pushAndPruneProg` is syntactically oracle-free. -/
theorem pushAndPruneProg_oracleFree (E : OracleProg) (B : PolyBound) (n psiIdx stIdx : Nat) :
    (pushAndPruneProg E B n psiIdx stIdx).OracleFree := by
  simp [pushAndPruneProg, OracleProg.OracleFree, OracleProg.constNat_oracleFree,
    pruneFrontierProg_oracleFree]

/-- Frontier state encoding `(natToVal F.length, cnfListToVal F)`. -/
def frontierStToVal (F : List CNF) : Val :=
  Val.pair (natToVal F.length) (cnfListToVal F)

/-- Oracle-free program expanding every formula in frontier `var stIdx` on variable `var vIdx`
into its `false` and `true` branches while pruning via `pushAndPruneProg`. -/
def expandStepProg (E : OracleProg) (B : PolyBound) (n vIdx stIdx : Nat) : OracleProg :=
  .foldList (.snd (.var stIdx)) (.pair .nil .nil)
    (.letIn (.bit false)
      (.letIn (substVarProg (vIdx + 3) 0 1)
        (.letIn (pushAndPruneProg E B n 0 3)
          (.letIn (.bit true)
            (.letIn (substVarProg (vIdx + 6) 0 4)
              (pushAndPruneProg E B n 0 2))))))

/-- `expandStepProg` is syntactically oracle-free. -/
theorem expandStepProg_oracleFree (E : OracleProg) (B : PolyBound) (n vIdx stIdx : Nat) :
    (expandStepProg E B n vIdx stIdx).OracleFree := by
  simp [expandStepProg, OracleProg.OracleFree, substVarProg_oracleFree, pushAndPruneProg_oracleFree]

/-- Oracle-free polynomial-time `CNF-SAT` solver built from an `(n, 2 ^ n - 1)`-enumerator `E`
with time bound `B`. Decodes the input CNF, eliminates variables `m - 1, …, 0` while maintaining
a pruned frontier of size `< 2 ^ n`, and checks whether the empty CNF `[]` survives. -/
def satSolverProg (E : OracleProg) (B : PolyBound) (n : Nat) : OracleProg :=
  .letIn (decodeCnfProg 0)
    (.cond (.fst (.var 0))
      (.letIn (.foldList (.var 1) .nil (.natAdd (.var 1) (OracleProg.constNat 1)))
        (.letIn
          (.foldNat (.var 0) (.pair (OracleProg.constNat 1) (.pair (.snd (.var 1)) .nil))
            (.letIn (.natSub (.natSub (.var 2) (OracleProg.constNat 1)) (.var 0))
              (expandStepProg E B n 0 2)))
          (.foldList (.snd (.var 0)) (.bit false)
            (.cond (.var 1) (.bit true) (.eqVal (.var 0) .nil)))))
      (.bit false))

/-- `satSolverProg` is syntactically oracle-free. -/
theorem satSolverProg_oracleFree (E : OracleProg) (B : PolyBound) (n : Nat) :
    (satSolverProg E B n).OracleFree := by
  simp [satSolverProg, OracleProg.OracleFree, decodeCnfProg_oracleFree,
    OracleProg.constNat_oracleFree, expandStepProg_oracleFree]

private theorem evalB_pushAndPruneProg (E : OracleProg) (B Ppr : PolyBound) (n : Nat) (hn : 1 ≤ n)
    (hPr : ∀ {env : List Val} (fIdx k W : Nat) (F : List CNF),
      F.length = 2 ^ n → (∀ φ ∈ F, CNF.weight φ ≤ W ∧ φ.varsLt k) →
      env.getD fIdx .nil = cnfListToVal F →
      ∃ F' : List CNF, F'.length = 2 ^ n - 1 ∧ (∀ φ ∈ F', CNF.weight φ ≤ W ∧ φ.varsLt k) ∧
        ((∃ φ ∈ F', φ.sat) ↔ (∃ φ ∈ F, φ.sat)) ∧
        EvalB env (pruneFrontierProg E B n fIdx) (cnfListToVal F') (Ppr.eval W))
    {env : List Val} (psiIdx stIdx k W : Nat) (ψ : CNF) (F : List CNF)
    (hFlt : F.length < 2 ^ n) (hψW : CNF.weight ψ ≤ W) (hψV : ψ.varsLt k)
    (hF : ∀ φ ∈ F, CNF.weight φ ≤ W ∧ φ.varsLt k)
    (hpsi : env.getD psiIdx .nil = cnfToVal ψ) (hst : env.getD stIdx .nil = frontierStToVal F) :
    ∃ F' : List CNF,
      F'.length < 2 ^ n ∧
      (∀ φ ∈ F', CNF.weight φ ≤ W ∧ φ.varsLt k) ∧
      ((∃ φ ∈ F', φ.sat) ↔ (ψ.sat ∨ ∃ φ ∈ F, φ.sat)) ∧
      EvalB env (pushAndPruneProg E B n psiIdx stIdx) (frontierStToVal F')
        (Ppr.eval W + (2 ^ n + 1) * (40 * W + 80) + 10 * n * n + 40 * n + 240) := by
  let K : Nat := 2 ^ n + 1
  have h2nPos : 2 ≤ 2 ^ n := by have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn; simpa using this
  have hc1 : constValSteps (natToVal 1) ≤ 9 := by
    have := constValSteps_le (natToVal 1); have := size_natToVal_le_linear 1; nlinarith
  have h2nSz : (natToVal (2 ^ n)).size ≤ 2 * n + 3 := size_natToVal_two_pow n
  have h2nm1Sz : (natToVal (2 ^ n - 1)).size ≤ 2 * n + 1 :=
    size_natToVal_le_of_lt_pow n (2 ^ n - 1) (by omega)
  have hc2n : constValSteps (natToVal (2 ^ n)) ≤ 4 * n * n + 12 * n + 9 := by
    have := constValSteps_le (natToVal (2 ^ n)); nlinarith
  have hc2nm1 : constValSteps (natToVal (2 ^ n - 1)) ≤ 4 * n * n + 4 * n + 1 := by
    have := constValSteps_le (natToVal (2 ^ n - 1)); nlinarith
  have hFW : ∀ φ ∈ F, CNF.weight φ ≤ W := fun φ hφ => (hF φ hφ).1
  have hF1W : ∀ φ ∈ ψ :: F, CNF.weight φ ≤ W ∧ φ.varsLt k := fun φ hφ =>
    (List.mem_cons.mp hφ).elim (fun h => h ▸ ⟨hψW, hψV⟩) (hF φ)
  have hψSz : (cnfToVal ψ).size ≤ 4 * W + 1 := le_trans (size_cnfToVal_le ψ) (by omega)
  have hFLSz : (cnfListToVal F).size ≤ K * (4 * W + 2) + 1 :=
    le_trans (size_cnfListToVal_le F W hFW)
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1)
  have hLenSz : (natToVal F.length).size ≤ 2 * n + 1 :=
    size_natToVal_le_of_lt_pow n F.length hFlt
  have hLen1Sz : (natToVal (F.length + 1)).size ≤ 2 * n + 3 :=
    size_natToVal_le_of_lt_pow (n + 1) (F.length + 1) (by rw [Nat.pow_succ]; omega)
  have hStSz : (frontierStToVal F).size ≤ K * (4 * W + 2) + 2 * n + 3 := by
    simp [frontierStToVal, Val.size]; omega
  have hF1Sz : (cnfListToVal (ψ :: F)).size ≤ (K + 1) * (4 * W + 2) + 1 := by
    simp only [cnfListToVal, List.map_cons, listToVal, Val.size]
    have : (K + 1) * (4 * W + 2) = K * (4 * W + 2) + (4 * W + 2) := by ring
    dsimp only [cnfListToVal] at hFLSz; omega
  have hnewF : EvalB env (.pair (.var psiIdx) (.snd (.var stIdx))) (cnfListToVal (ψ :: F))
      (3 * K * (4 * W + 2) + 10 * W + 4 * n + 30) := by
    have h1 := EvalB.pair (EvalB.var hpsi) (EvalB.unOp (op := .snd) (EvalB.var hst))
    exact h1.cast (by simp [frontierStToVal, UnOp.apply, cnfListToVal, listToVal])
      (by simp only [frontierStToVal, UnOp.apply, Val.size]
          have : 3 * K * (4 * W + 2) = 3 * (K * (4 * W + 2)) := by ring
          omega)
  let env1 := cnfListToVal (ψ :: F) :: env
  have hnewLen : EvalB env1 (.natAdd (.fst (.var (stIdx + 1))) (OracleProg.constNat 1))
      (natToVal (F.length + 1)) (K * (4 * W + 2) + 8 * n + 30) := by
    have hv := EvalB.var (env := env1) (i := stIdx + 1) (v := frontierStToVal F)
      (by simp only [env1, List.getD_cons_succ]; exact hst)
    exact (EvalB.binOp (op := .natAdd) (EvalB.unOp (op := .fst) hv) (EvalB.constNat (k := 1))).cast
      (by simp [frontierStToVal, UnOp.apply, BinOp.apply])
      (by simp [frontierStToVal, UnOp.apply, BinOp.apply, Val.size, valToNat_natToVal]; omega)
  let env2 := natToVal (F.length + 1) :: env1
  have heq := EvalB.binOp (op := .eqVal) (EvalB.var (env := env2) (i := 0) (v := natToVal (F.length + 1)) rfl)
    (EvalB.constNat (k := 2 ^ n))
  by_cases hfull : F.length + 1 = 2 ^ n
  · obtain ⟨F', hF'len, hF'inv, hF'sat, hPrEv⟩ := hPr (env := env2) 1 k W (ψ :: F)
      (by simp [hfull]) hF1W rfl
    have hF'Sz : (cnfListToVal F').size ≤ K * (4 * W + 2) + 1 :=
      le_trans (size_cnfListToVal_le F' W (fun φ hφ => (hF'inv φ hφ).1))
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1)
    have hbr := (EvalB.pair (EvalB.constNat (k := 2 ^ n - 1)) hPrEv).cast
      (v₂ := frontierStToVal F') (by simp [frontierStToVal, hF'len]) (le_refl _)
    refine ⟨F', by omega, hF'inv, ?_,
      (EvalB.letIn hnewF (EvalB.letIn hnewLen
        (EvalB.condT heq (by simp [BinOp.apply, hfull, Val.isTrue_bit]) hbr))).mono ?_⟩
    · rw [hF'sat]; simp
    · have hK1 : 1 ≤ K := by omega
      simp only [BinOp.apply, Val.size]
      have h1 : 3 * K * (4 * W + 2) + K * (4 * W + 2) + K * (4 * W + 2) + 10 * W ≤
          K * (40 * W + 80) := by nlinarith
      dsimp only [K] at h1 hF'Sz hFLSz ⊢; linarith
  · have hbr := (EvalB.pair (EvalB.var (env := env2) (i := 0) (v := natToVal (F.length + 1)) rfl)
      (EvalB.var (env := env2) (i := 1) (v := cnfListToVal (ψ :: F)) rfl)).cast
      (v₂ := frontierStToVal (ψ :: F)) (by simp [frontierStToVal]) (le_refl _)
    refine ⟨ψ :: F, by simp; omega, hF1W, by simp,
      (EvalB.letIn hnewF (EvalB.letIn hnewLen
        (EvalB.condF heq
          (by simp [BinOp.apply, Val.isTrue_bit, natToVal_ne_of_ne hfull]) hbr))).mono ?_⟩
    have hK3 : 3 ≤ K := by dsimp only [K]; omega
    simp only [BinOp.apply, Val.size]
    have h1 : 3 * K * (4 * W + 2) + K * (4 * W + 2) + 2 * ((K + 1) * (4 * W + 2) + 1) + 10 * W ≤
        K * (40 * W + 80) := by nlinarith
    dsimp only [K] at h1 hF1Sz hFLSz ⊢; linarith

private theorem evalB_expandStepProg (E : OracleProg) (B Ppr : PolyBound) (n : Nat) (hn : 1 ≤ n)
    (hPr : ∀ {env : List Val} (fIdx k W : Nat) (F : List CNF),
      F.length = 2 ^ n → (∀ φ ∈ F, CNF.weight φ ≤ W ∧ φ.varsLt k) →
      env.getD fIdx .nil = cnfListToVal F →
      ∃ F' : List CNF, F'.length = 2 ^ n - 1 ∧ (∀ φ ∈ F', CNF.weight φ ≤ W ∧ φ.varsLt k) ∧
        ((∃ φ ∈ F', φ.sat) ↔ (∃ φ ∈ F, φ.sat)) ∧
        EvalB env (pruneFrontierProg E B n fIdx) (cnfListToVal F') (Ppr.eval W))
    {env : List Val} (vIdx stIdx v W : Nat) (F : List CNF)
    (hvW : v ≤ W) (hFlt : F.length < 2 ^ n)
    (hF : ∀ φ ∈ F, CNF.weight φ ≤ W ∧ φ.varsLt (v + 1))
    (hv : env.getD vIdx .nil = natToVal v) (hst : env.getD stIdx .nil = frontierStToVal F) :
    let K := 2 ^ n + 1
    let PushB := Ppr.eval W + K * (40 * W + 80) + 10 * n * n + 40 * n + 240
    let StepOneB := 2 * PushB + 2 * ((W + 1) ^ 3 * 450 + 400) + 40
    ∃ F' : List CNF,
      F'.length < 2 ^ n ∧
      (∀ φ ∈ F', CNF.weight φ ≤ W ∧ φ.varsLt v) ∧
      ((∃ φ ∈ F', φ.sat) ↔ (∃ φ ∈ F, φ.sat)) ∧
      EvalB env (expandStepProg E B n vIdx stIdx) (frontierStToVal F')
        (K * (StepOneB + 10 * W + 20) + 20 * n + 60) := by
  intro K PushB StepOneB
  have h2nPos : 2 ≤ 2 ^ n := by have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn; simpa using this
  have hFW : ∀ φ ∈ F, CNF.weight φ ≤ W := fun φ hφ => (hF φ hφ).1
  let stepProg : OracleProg :=
    .letIn (.bit false)
      (.letIn (substVarProg (vIdx + 3) 0 1)
        (.letIn (pushAndPruneProg E B n 0 3)
          (.letIn (.bit true)
            (.letIn (substVarProg (vIdx + 6) 0 4)
              (pushAndPruneProg E B n 0 2)))))
  have hloop : ∀ (ls acc : List CNF),
      (∀ φ ∈ ls, CNF.weight φ ≤ W ∧ φ.varsLt (v + 1)) →
      acc.length < 2 ^ n →
      (∀ φ ∈ acc, CNF.weight φ ≤ W ∧ φ.varsLt v) →
      ∃ F' : List CNF,
        F'.length < 2 ^ n ∧
        (∀ φ ∈ F', CNF.weight φ ≤ W ∧ φ.varsLt v) ∧
        ((∃ φ ∈ F', φ.sat) ↔ ((∃ φ ∈ ls, φ.sat) ∨ (∃ φ ∈ acc, φ.sat))) ∧
        ∃ s, s ≤ ls.length * (StepOneB + 1) ∧
          FoldListTo none [] env stepProg
            (ls.map cnfToVal) (frontierStToVal acc) (frontierStToVal F') s 0 [] := by
    intro ls; induction ls with
    | nil =>
      intro acc _ haccLt hacc
      exact ⟨acc, haccLt, hacc, by simp, 0, by simp, FoldListTo.nil⟩
    | cons φ rest ih =>
      intro acc hls haccLt hacc
      have hφ := hls φ (by simp)
      have hφF := CNF.substVar_varsLt_and_weight v false φ
      have hφT := CNF.substVar_varsLt_and_weight v true φ
      let env0 := cnfToVal φ :: frontierStToVal acc :: env
      let env1 := Val.bit false :: env0
      have hsF := evalB_substVarProg (env := env1) (vIdx + 3) 0 1 v false φ W hφ.1 hvW
        (by simp only [env1, env0, List.getD_cons_succ]; exact hv) rfl rfl
      let env2 := cnfToVal (φ.substVar v false) :: env1
      obtain ⟨acc1, hacc1Lt, hacc1Inv, hacc1Sat, hpF⟩ :=
        evalB_pushAndPruneProg E B Ppr n hn hPr (env := env2) 0 3 v W
          (φ.substVar v false) acc haccLt (le_trans hφF.2 hφ.1) (hφF.1 hφ.2) hacc rfl rfl
      let env3 := frontierStToVal acc1 :: env2
      let env4 := Val.bit true :: env3
      have hsT := evalB_substVarProg (env := env4) (vIdx + 6) 0 4 v true φ W hφ.1 hvW
        (by simp only [env4, env3, env2, env1, env0, List.getD_cons_succ]; exact hv) rfl rfl
      let env5 := cnfToVal (φ.substVar v true) :: env4
      obtain ⟨acc2, hacc2Lt, hacc2Inv, hacc2Sat, hpT⟩ :=
        evalB_pushAndPruneProg E B Ppr n hn hPr (env := env5) 0 2 v W
          (φ.substVar v true) acc1 hacc1Lt (le_trans hφT.2 hφ.1) (hφT.1 hφ.2) hacc1Inv rfl rfl
      have hbody : EvalB env0 stepProg (frontierStToVal acc2) StepOneB :=
        (EvalB.letIn EvalB.bit (EvalB.letIn hsF (EvalB.letIn hpF
          (EvalB.letIn EvalB.bit (EvalB.letIn hsT hpT))))).mono
          (by dsimp only [StepOneB, PushB, K]; omega)
      obtain ⟨s1, hs1, h1ev⟩ := hbody
      obtain ⟨F', hF'lt, hF'inv, hF'sat, s2, hs2, h2ev⟩ :=
        ih acc2 (fun ψ hψ => hls ψ (by simp [hψ])) hacc2Lt hacc2Inv
      refine ⟨F', hF'lt, hF'inv, ?_, 1 + s1 + s2, ?_, ?_⟩
      · rw [hF'sat, hacc2Sat, hacc1Sat]
        have hsub := CNF.sat_iff_substVar v φ
        constructor
        · rintro (hR | hT | hF | hA)
          · exact Or.inl (by rcases hR with ⟨ψ, hψ, hs⟩; exact ⟨ψ, List.mem_cons_of_mem _ hψ, hs⟩)
          · exact Or.inl ⟨φ, List.mem_cons_self, hsub.mpr (Or.inr hT)⟩
          · exact Or.inl ⟨φ, List.mem_cons_self, hsub.mpr (Or.inl hF)⟩
          · exact Or.inr hA
        · rintro (⟨ψ, hψ, hs⟩ | hA)
          · rcases List.mem_cons.mp hψ with rfl | hψ'
            · rcases hsub.mp hs with hF | hT
              · exact Or.inr (Or.inr (Or.inl hF))
              · exact Or.inr (Or.inl hT)
            · exact Or.inl ⟨ψ, hψ', hs⟩
          · exact Or.inr (Or.inr (Or.inr hA))
      · rw [List.length_cons, Nat.succ_mul]
        have hsum : 1 + s1 + s2 = s2 + (s1 + 1) := by
          rw [Nat.add_comm 1 s1, Nat.add_comm (s1 + 1) s2]
        rw [hsum]
        exact Nat.add_le_add hs2 (Nat.add_le_add_right hs1 1)
      · simpa only [List.map_cons, Nat.add_zero] using FoldListTo.cons h1ev h2ev
  obtain ⟨F', hF'lt, hF'inv, hF'sat, sL, hsL, hLev⟩ := hloop F [] hF (by simp) (by simp)
  have hxs := EvalB.unOp (op := .snd) (EvalB.var hst)
  have hinit := (EvalB.pair (env := env) EvalB.nil EvalB.nil).cast (v₂ := frontierStToVal [])
    (by simp [frontierStToVal, natToVal_zero, cnfListToVal, listToVal]) (le_refl _)
  obtain ⟨sxs, hsxs, hxsev⟩ := hxs
  obtain ⟨si, hsi, hiev⟩ := hinit
  refine ⟨F', hF'lt, hF'inv, by simpa using hF'sat, 1 + sxs + si + sL, ?_, ?_⟩
  · have hFLSz : (cnfListToVal F).size ≤ K * (4 * W + 2) + 1 :=
      le_trans (size_cnfListToVal_le F W hFW)
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1)
    have hLenSz : (natToVal F.length).size ≤ 2 * n + 1 :=
      size_natToVal_le_of_lt_pow n F.length hFlt
    have hStSz : (frontierStToVal F).size ≤ K * (4 * W + 2) + 2 * n + 3 := by
      simp [frontierStToVal, Val.size]; omega
    have hFLmul : F.length * (StepOneB + 1) ≤ K * (StepOneB + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have hdist : K * (StepOneB + 10 * W + 20) = K * StepOneB + K * (10 * W + 20) := by ring
    have hdist2 : K * (StepOneB + 1) = K * StepOneB + K := by ring
    simp only [frontierStToVal, UnOp.apply, Val.size] at hsxs hsi
    have hK1 : 1 ≤ K := by omega
    nlinarith
  · have hvalL : valToList (UnOp.apply .snd (frontierStToVal F)) = F.map cnfToVal := by
      simp [frontierStToVal, UnOp.apply, cnfListToVal, valToList_listToVal]
    simpa only [expandStepProg, stepProg, Nat.add_zero] using
      EvalTo.foldList hxsev hiev (by rw [hvalL]; exact hLev)

/-- **BGGO 1993 Key Collapse Lemma (Constant-Arity Bounded Enumeration of `CNF-SAT` `⇒ InP`):**
If `CNF_SAT` admits a polynomial-time oracle-free `(n, 2 ^ n - 1)`-enumerator for some constant
`n ≥ 1`, then `CNF_SAT ∈ InP`. -/
theorem bggo93_sat_enum_implies_inP {n : Nat} (hn : 1 ≤ n)
    (henum : IsPBoundedEnum n (2 ^ n - 1) CNF_SAT) :
    InP CNF_SAT := by
  obtain ⟨E, B, hof_E, hE⟩ := henum
  obtain ⟨Ppr, hPr⟩ := evalB_pruneFrontierProg E B n hn hE
  have h2nPos : 2 ≤ 2 ^ n := by
    have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    simpa using this
  let c1 : Nat := constValSteps (natToVal 1)
  have hc1 : c1 ≤ 9 := by have := constValSteps_le (natToVal 1); have := size_natToVal_le_linear 1; nlinarith
  let K : Nat := 2 ^ n + 1
  let PushB (W : Nat) : Nat := Ppr.eval W + K * (40 * W + 80) + 10 * n * n + 40 * n + 240
  let StepOneB (W : Nat) : Nat := 2 * PushB W + 2 * ((W + 1) ^ 3 * 450 + 400) + 40
  -- Assemble the full polynomial bound for `satSolverProg E B n`.
  let LinC : Nat := K * (80 * K + 10) + 100
  let ConstC : Nat := K * (2 * (K * 80 + 10 * n * n + 40 * n + 240) + 860) + 20 * n + 200
  let P_step : PolyBound :=
    (PolyBound.scale (2 * K) Ppr).add
      ((⟨900 * K, 3⟩ : PolyBound).add (PolyBound.linear (LinC + ConstC)))
  let P_quad : PolyBound := ⟨20 * K + 20 * n + 2400, 2⟩
  let P_total : PolyBound := ((PolyBound.linear 1).mul P_step).add P_quad
  refine ⟨satSolverProg E B n, P_total, satSolverProg_oracleFree E B n, ?_⟩
  intro w
  let m : Nat := w.length
  let env0 : List Val := [wordToVal w]
  obtain ⟨sDec, hsDec, hDecEv⟩ := evalTo_decodeCnfProg (env := env0) 0 w rfl
  cases hdec : CNF.decode w with
  | none =>
    have hEv : EvalB env0 (satSolverProg E B n) (.bit false) (P_total.eval m) := by
      have hdecB : EvalB env0 (decodeCnfProg 0) (Val.pair (.bit false) .nil) ((m + 1) * (220 * m + 1200)) :=
        ⟨sDec, hsDec, by simpa [hdec] using hDecEv⟩
      let env1 := Val.pair (.bit false) .nil :: env0
      have hv0 := EvalB.var (env := env1) (i := 0) (v := Val.pair (.bit false) .nil) rfl
      refine (EvalB.letIn hdecB (EvalB.condF (EvalB.unOp (op := .fst) hv0)
        (by simp [UnOp.apply, Val.isTrue_bit]) (EvalB.bit (b := false)))).mono (by
        have hadd := PolyBound.add_le ((PolyBound.linear 1).mul P_step) P_quad m
        have hq : (m + 1) * (220 * m + 1200) + 20 ≤ P_quad.eval m := by
          dsimp only [P_quad, PolyBound.eval]
          have : (m + 1) ^ 2 = (m + 1) * (m + 1) := by ring
          nlinarith
        simp [UnOp.apply, Val.size]; dsimp only [P_total]; omega)
    obtain ⟨s, hs, hev⟩ := hEv
    have hrun := hev (P_total.eval m) hs
    refine ⟨_, hrun, ?_⟩
    simp [CNF_SAT, hdec, Val.isTrue_bit]
  | some φ =>
    have hBounds := CNF.decode_bounds hdec
    have hφW : CNF.weight φ ≤ m := hBounds.1
    have hφV : φ.varsLt m := hBounds.2
    have hdecB : EvalB env0 (decodeCnfProg 0) (Val.pair (.bit true) (cnfToVal φ))
        ((m + 1) * (220 * m + 1200)) := ⟨sDec, hsDec, by simpa [hdec] using hDecEv⟩
    let env1 := Val.pair (.bit true) (cnfToVal φ) :: env0
    have hφSz : (cnfToVal φ).size ≤ 4 * m + 1 := le_trans (size_cnfToVal_le φ) (by omega)
    have hdecSz : (Val.pair (.bit true) (cnfToVal φ)).size ≤ 4 * m + 3 := by simp [Val.size]; omega
    have hwordList : ∀ ws : Word, wordToVal ws = listToVal (ws.map Val.bit) := by
      intro ws; induction ws with | nil => rfl | cons b bs ih => simp [wordToVal, listToVal, ih]
    have hLenFold : EvalB env1
        (.foldList (.var 1) .nil (.natAdd (.var 1) (OracleProg.constNat 1)))
        (natToVal m) (m * (6 * m + 25) + 4 * m + 20) := by
      have hf := EvalB.foldList_inv (env := env1) (encA := Val.bit) (encB := natToVal)
        (f := fun acc _ => acc + 1) (Inv := fun ls acc => acc + ls.length = m)
        (S := 6 * m + 24) (es := w) (a0 := 0)
        (EvalB.var (env := env1) (i := 1) (v := listToVal (w.map Val.bit)) (by simp [env1, env0, hwordList]))
        (EvalB.nil.cast natToVal_zero.symm (le_refl _)) (by omega)
        (fun _ ls acc h => by simp only [List.length_cons] at h; omega)
        (fun b ls acc h => by
          have haSz : (natToVal acc).size ≤ 2 * m + 1 := le_trans (size_natToVal_le_linear acc) (by omega)
          have ha1Sz : (natToVal (acc + 1)).size ≤ 2 * m + 3 :=
            le_trans (size_natToVal_le_linear (acc + 1)) (by omega)
          exact (EvalB.binOp (op := .natAdd) (EvalB.var (i := 1) (v := natToVal acc) rfl)
            (EvalB.constNat (k := 1))).cast
            (by simp [BinOp.apply]) (by simp [BinOp.apply, valToNat_natToVal]; omega))
        (B := m * (6 * m + 25) + 4 * m + 20)
        (by rw [← hwordList w, size_wordToVal w]; dsimp only [m]
            have : w.length * (6 * w.length + 24 + 1) = w.length * (6 * w.length + 25) := rfl
            omega)
      have hcnt : ∀ (ls : Word) (a : Nat), ls.foldl (fun acc _ => acc + 1) a = a + ls.length := by
        intro ls; induction ls with | nil => intro _; simp | cons _ r ih => intro a; simp [ih]; omega
      simpa [hcnt w 0, m] using hf
    let env2 := natToVal m :: env1
    have hInitSt : EvalB env2 (.pair (OracleProg.constNat 1) (.pair (.snd (.var 1)) .nil))
        (frontierStToVal [φ]) (16 * m + 50) := by
      have hv1 := EvalB.unOp (op := .snd)
        (EvalB.var (env := env2) (i := 1) (v := Val.pair (.bit true) (cnfToVal φ)) rfl)
      exact (EvalB.pair (EvalB.constNat (k := 1)) (EvalB.pair hv1 EvalB.nil)).cast
        (by simp [frontierStToVal, UnOp.apply, cnfListToVal, listToVal])
        (by have := size_natToVal_le_linear 1; simp [UnOp.apply, Val.size]; omega)
    -- Main `m`-step elimination foldNat
    have hStepBound : K * (StepOneB m + 10 * m + 20) + 20 * n + 60 + 8 * m + 40 ≤ P_step.eval m := by
      have h1 : K * (StepOneB m + 10 * m + 20) + 20 * n + 60 + 8 * m + 40 ≤
          2 * K * Ppr.eval m + 900 * K * (m + 1) ^ 3 + (LinC * m + ConstC) := by
        dsimp only [StepOneB, PushB, LinC, ConstC]
        have hEq : K * (2 * (Ppr.eval m + K * (40 * m + 80) + 10 * n * n + 40 * n + 240) +
            2 * ((m + 1) ^ 3 * 450 + 400) + 40 + 10 * m + 20) =
            2 * K * Ppr.eval m + 900 * K * (m + 1) ^ 3 +
            K * (80 * K + 10) * m + K * (2 * (K * 80 + 10 * n * n + 40 * n + 240) + 860) := by ring
        have h2 : (K * (80 * K + 10) + 100) * m = K * (80 * K + 10) * m + 100 * m := by ring
        omega
      have hLin : LinC * m + ConstC ≤ (PolyBound.linear (LinC + ConstC)).eval m := by
        dsimp only [PolyBound.linear, PolyBound.eval]; simp only [Nat.pow_one]
        have : (LinC + ConstC) * (m + 1) = LinC * m + ConstC * m + LinC + ConstC := by ring
        omega
      have hCub : 900 * K * (m + 1) ^ 3 ≤ (⟨900 * K, 3⟩ : PolyBound).eval m := by
        dsimp only [PolyBound.eval]; omega
      have hA1 := PolyBound.add_le (⟨900 * K, 3⟩ : PolyBound) (PolyBound.linear (LinC + ConstC)) m
      have hA2 := PolyBound.add_le (PolyBound.scale (2 * K) Ppr)
        ((⟨900 * K, 3⟩ : PolyBound).add (PolyBound.linear (LinC + ConstC))) m
      rw [← PolyBound.scale_eval] at hA2
      exact le_trans h1 (by dsimp only [P_step]; omega)
    have hElim : ∀ (c k : Nat) (F : List CNF),
        k + c = m → F.length < 2 ^ n →
        (∀ ψ ∈ F, CNF.weight ψ ≤ m ∧ ψ.varsLt (m - k)) →
        ∃ F' : List CNF,
          F'.length < 2 ^ n ∧
          (∀ ψ ∈ F', CNF.weight ψ ≤ m ∧ ψ.varsLt 0) ∧
          ((∃ ψ ∈ F', ψ.sat) ↔ (∃ ψ ∈ F, ψ.sat)) ∧
          ∃ s, s ≤ c * (P_step.eval m + 1) ∧
            FoldNatTo none [] env2
              (.letIn (.natSub (.natSub (.var 2) (OracleProg.constNat 1)) (.var 0))
                (expandStepProg E B n 0 2))
              k c (frontierStToVal F) (frontierStToVal F') s 0 [] := by
      intro c; induction c with
      | zero =>
        intro k F hkc hFlt hF
        exact ⟨F, hFlt, by simpa [show m - k = 0 by omega] using hF, Iff.rfl, 0, by simp, FoldNatTo.zero⟩
      | succ c ih =>
        intro k F hkc hFlt hF
        let v : Nat := (m - 1) - k
        have hvEq : m - k = v + 1 := by omega
        have hvEq1 : m - (k + 1) = v := by omega
        let envStep := natToVal k :: frontierStToVal F :: env2
        have hsub : EvalB envStep (.natSub (.natSub (.var 2) (OracleProg.constNat 1)) (.var 0))
            (natToVal v) (8 * m + 35) := by
          have hmSz : (natToVal m).size ≤ 2 * m + 1 := size_natToVal_le_linear m
          have hm1Sz : (natToVal (m - 1)).size ≤ 2 * m + 1 :=
            le_trans (size_natToVal_le_linear (m - 1)) (by omega)
          have hkSz : (natToVal k).size ≤ 2 * m + 1 :=
            le_trans (size_natToVal_le_linear k) (by omega)
          have hvSz : (natToVal v).size ≤ 2 * m + 1 :=
            le_trans (size_natToVal_le_linear v) (by omega)
          have h1 := EvalB.binOp (op := .natSub) (EvalB.var (env := envStep) (i := 2) (v := natToVal m) rfl)
            (EvalB.constNat (k := 1))
          have h2 := EvalB.binOp (op := .natSub) h1 (EvalB.var (env := envStep) (i := 0) (v := natToVal k) rfl)
          exact h2.cast (by simp [BinOp.apply, v])
            (by simp only [BinOp.apply, valToNat_natToVal]; dsimp only [v] at hvSz; omega)
        let envExp := natToVal v :: envStep
        obtain ⟨F1, hF1lt, hF1inv, hF1sat, hExpEv⟩ :=
          evalB_expandStepProg E B Ppr n hn hPr (env := envExp) 0 2 v m F
            (by omega) hFlt (by simpa only [hvEq] using hF) rfl rfl
        have hExpEv' : EvalB envExp (expandStepProg E B n 0 2) (frontierStToVal F1)
            (K * (StepOneB m + 10 * m + 20) + 20 * n + 60) := hExpEv
        obtain ⟨s1, hs1, h1ev⟩ := (EvalB.letIn hsub hExpEv').mono (by omega : _ ≤ P_step.eval m)
        obtain ⟨F', hF'lt, hF'inv, hF'sat, s2, hs2, h2ev⟩ :=
          ih (k + 1) F1 (by omega) hF1lt (by simpa only [hvEq1] using hF1inv)
        have hd : (c + 1) * (P_step.eval m + 1) = c * (P_step.eval m + 1) + (P_step.eval m + 1) := by ring
        exact ⟨F', hF'lt, hF'inv, hF'sat.trans hF1sat, 1 + s1 + s2, by omega,
          by simpa only [Nat.add_zero] using FoldNatTo.succ h1ev h2ev⟩
    obtain ⟨F_fin, hFinLt, hFinInv, hFinSat, sElim, hsElim, hElimEv⟩ :=
      hElim m 0 [φ] (by omega) (by simp; omega) (by simpa using And.intro hφW hφV)
    obtain ⟨si, hsi, hiev⟩ := hInitSt
    have hFoldNat : EvalB env2
        (.foldNat (.var 0) (.pair (OracleProg.constNat 1) (.pair (.snd (.var 1)) .nil))
          (.letIn (.natSub (.natSub (.var 2) (OracleProg.constNat 1)) (.var 0))
            (expandStepProg E B n 0 2)))
        (frontierStToVal F_fin) (1 + (1 + (2 * m + 1)) + (16 * m + 50) + m * (P_step.eval m + 1)) := by
      have hmSz : (natToVal m).size ≤ 2 * m + 1 := size_natToVal_le_linear m
      obtain ⟨sm, hsm, hmev⟩ := EvalB.var (env := env2) (i := 0) (v := natToVal m) rfl
      exact ⟨1 + sm + si + sElim, by omega, by
        simpa only [Nat.add_zero] using
          EvalTo.foldNat hmev hiev (by simpa [valToNat_natToVal] using hElimEv)⟩
    let env3 := frontierStToVal F_fin :: env2
    have hCheck : EvalB env3
        (.foldList (.snd (.var 0)) (.bit false)
          (.cond (.var 1) (.bit true) (.eqVal (.var 0) .nil)))
        (.bit (decide ([] ∈ F_fin)))
        (K * (16 * m + 30) + 20 * n + 60) := by
      have hFinW : ∀ ψ ∈ F_fin, CNF.weight ψ ≤ m := fun ψ hψ => (hFinInv ψ hψ).1
      have hFinSz : (cnfListToVal F_fin).size ≤ K * (4 * m + 2) + 1 :=
        le_trans (size_cnfListToVal_le F_fin m hFinW)
          (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1)
      have hLenSz : (natToVal F_fin.length).size ≤ 2 * n + 1 :=
        size_natToVal_le_of_lt_pow n F_fin.length hFinLt
      have hStSz : (frontierStToVal F_fin).size ≤ K * (4 * m + 2) + 2 * n + 3 := by
        simp [frontierStToVal, Val.size]; omega
      have hxs := (EvalB.unOp (op := .snd) (EvalB.var (env := env3) (i := 0)
        (v := frontierStToVal F_fin) rfl)).cast (v₂ := listToVal (F_fin.map cnfToVal))
        (by simp [frontierStToVal, UnOp.apply, cnfListToVal]) (le_refl _)
      have hfl := EvalB.foldList_inv (env := env3) (encA := cnfToVal) (encB := Val.bit)
        (step := .cond (.var 1) (.bit true) (.eqVal (.var 0) .nil))
        (f := fun acc ψ => acc || decide (ψ = []))
        (Inv := fun ls _ => ∀ ψ ∈ ls, CNF.weight ψ ≤ m)
        (S := 8 * m + 20) (es := F_fin) (a0 := false)
        hxs EvalB.bit hFinW
        (fun _ ls _ h ψ hψ => h ψ (by simp [hψ]))
        (fun ψ ls acc h => by
          have hψW : CNF.weight ψ ≤ m := h ψ (by simp)
          have hψSz : (cnfToVal ψ).size ≤ 4 * m + 1 := le_trans (size_cnfToVal_le ψ) (by omega)
          let envC := cnfToVal ψ :: Val.bit acc :: env3
          have hv1 := EvalB.var (env := envC) (i := 1) (v := .bit acc) rfl
          cases acc with
          | true =>
            exact (EvalB.condT (fBr := .eqVal (.var 0) .nil) hv1
              (by simp [Val.isTrue_bit]) (EvalB.bit (b := true))).cast
              (by simp) (by simp [Val.size])
          | false =>
            have heq := EvalB.binOp (op := .eqVal) (EvalB.var (env := envC) (i := 0) (v := cnfToVal ψ) rfl)
              EvalB.nil
            have hnilEq : decide (cnfToVal ψ = .nil) = decide (ψ = []) := by
              cases ψ <;> simp [cnfToVal, listToVal]
            exact (EvalB.condF (t := .bit true) hv1 (by simp [Val.isTrue_bit]) heq).cast
              (by simp [BinOp.apply, hnilEq]) (by simp [BinOp.apply, Val.size]; omega))
        (B := K * (16 * m + 30) + 20 * n + 60)
        (by have h1 : F_fin.length * (8 * m + 20 + 1) ≤ K * (8 * m + 21) :=
              Nat.mul_le_mul_right _ (by omega)
            simp only [frontierStToVal, UnOp.apply, Val.size] at hStSz ⊢
            dsimp only [cnfListToVal] at hFinSz; nlinarith)
      have hfoldMem : ∀ (ls : List CNF) (b : Bool),
          ls.foldl (fun acc ψ => acc || decide (ψ = [])) b = (b || decide ([] ∈ ls)) := by
        intro ls; induction ls with | nil => intro b; simp | cons ψ r ih =>
          intro b; simp only [List.foldl_cons, ih, List.mem_cons]
          cases b <;> by_cases h : ψ = [] <;> simp [h, eq_comm]
      simpa [hfoldMem F_fin false] using hfl
    have hWhole : EvalB env0 (satSolverProg E B n) (.bit (decide ([] ∈ F_fin))) (P_total.eval m) := by
      have hT := EvalB.letIn hLenFold (EvalB.letIn hFoldNat hCheck)
      have hcond := EvalB.condT (fBr := .bit false)
        (EvalB.unOp (op := .fst) (EvalB.var (env := env1) (i := 0) (v := Val.pair (.bit true) (cnfToVal φ)) rfl))
        (by simp [UnOp.apply, Val.isTrue_bit]) hT
      exact (EvalB.letIn hdecB hcond).mono (by
        have hadd := PolyBound.add_le ((PolyBound.linear 1).mul P_step) P_quad m
        have hmul := PolyBound.mul_le (PolyBound.linear 1) P_step m
        have hlin1 : m ≤ (PolyBound.linear 1).eval m := by
          simp [PolyBound.linear, PolyBound.eval]; omega
        have hmP : m * P_step.eval m ≤ ((PolyBound.linear 1).mul P_step).eval m :=
          le_trans (Nat.mul_le_mul_right _ hlin1) hmul
        have hQuad : (m + 1) * (220 * m + 1200) + m * (6 * m + 25) + 4 * m + 20 +
            (K * (16 * m + 30) + 20 * n + 60) + 40 * m + 120 ≤ P_quad.eval m := by
          dsimp only [P_quad, PolyBound.eval]
          have : (m + 1) ^ 2 = m * m + 2 * m + 1 := by ring
          nlinarith
        have hDist : m * (P_step.eval m + 1) = m * P_step.eval m + m := by ring
        simp only [UnOp.apply, Val.size]; dsimp only [P_total]
        omega)
    obtain ⟨s, hs, hev⟩ := hWhole
    have hrun := hev (P_total.eval m) hs
    refine ⟨_, hrun, ?_⟩
    have hSatIff : φ.sat ↔ [] ∈ F_fin := by
      have h1 : φ.sat ↔ ∃ ψ ∈ [φ], ψ.sat := by simp
      rw [h1, ← hFinSat]
      constructor
      · rintro ⟨ψ, hψ, hsat⟩
        have hnil := (CNF.sat_iff_nil_of_varsLt_zero (hFinInv ψ hψ).2).mp hsat
        rwa [← hnil]
      · intro hmem
        exact ⟨[], hmem, (CNF.sat_iff_nil_of_varsLt_zero (hFinInv [] hmem).2).mpr rfl⟩
    simp only [CNF_SAT, hdec, Val.isTrue_bit, decide_eq_decide]
    exact hSatIff.symm

/-- **BGGO 1993 Flagship Unconditional Collapse for `CNF-SAT`:**
If `CNF_SAT` is not `p`-superterse (i.e., for some constant `n ≥ 1` and some oracle `X`, even
undecidable, `n` instances of `CNF_SAT` can be solved in polynomial time using at most `n - 1`
adaptive queries to `X`), then `CNF_SAT ∈ InP`. -/
theorem bggo93_sat_not_superterse_implies_sat_inP
    (h : ¬ IsPSuperterse CNF_SAT) : InP CNF_SAT := by
  obtain ⟨n, hn, henum⟩ := bggo93_not_superterse_implies_lt_two_pow_enum h
  exact bggo93_sat_enum_implies_inP hn henum

/-- **BGGO 1993 Flagship Theorem 1 (`SAT` Not `p`-Superterse `⇒ P = NP`):**
Under polynomial-time many-one `NP`-completeness of `CNF_SAT`, if `CNF_SAT` is not `p`-superterse
then every language in `InNP` lies in `InP`. -/
theorem bggo93_sat_not_superterse_implies_P_eq_NP
    (hCook : ∀ L : Language, InNP L → PolyManyOneReduces L CNF_SAT)
    (h : ¬ IsPSuperterse CNF_SAT) :
    ∀ L : Language, InNP L → InP L :=
  fun L hL => (hCook L hL).inP (bggo93_sat_not_superterse_implies_sat_inP h)

/-- **BGGO 1993 Flagship Contrapositive (`P ≠ NP ⇒ SAT` Is `p`-Superterse):**
Under polynomial-time many-one `NP`-completeness of `CNF_SAT`, if `P ≠ NP` then `CNF_SAT` is
`p`-superterse against every oracle `X` (even undecidable oracles!). -/
theorem bggo93_P_ne_NP_implies_sat_superterse
    (hCook : ∀ L : Language, InNP L → PolyManyOneReduces L CNF_SAT)
    (hPneNP : ¬ ∀ L : Language, InNP L → InP L) :
    IsPSuperterse CNF_SAT :=
  Classical.byContradiction fun h => hPneNP (bggo93_sat_not_superterse_implies_P_eq_NP hCook h)

end PNP.BGGO93SatSuperterseAndExpDiagCore

