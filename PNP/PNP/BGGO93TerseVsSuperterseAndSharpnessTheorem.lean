/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BGGO93SatSuperterseAndExpDiagCore

/-!
# Terse vs. Superterse Unification, Census Verbosity of `HALT`, and Sharpness Bounds

This module completes the main unification theorems, computability-theoretic contrast, and
sharpness bounds of Richard Beigel, William I. Gasarch, John Gill, and James C. Owings Jr.,
*Terse, Superterse, and Verbose Sets* (*Information and Computation* 103(1):68–85, 1993,
doi:10.1006/inco.1993.1014):

1. **Unconditional `InNP CNF_SAT` & Flagship Theorem 1 (`bggo93_sat_superterse_iff_P_ne_NP`):**
   Constructs an explicit oracle-free polynomial-time verifier `satVerifierProg` proving
   `bggo93_sat_inNP : InNP CNF_SAT`, derives the unconditional equivalence
   `bggo93_sat_superterse_iff_not_inP : IsPSuperterse CNF_SAT ↔ ¬ InP CNF_SAT`, and under
   polynomial-time many-one `NP`-completeness of `CNF_SAT` obtains the exact characterization
   `IsPSuperterse CNF_SAT ↔ ¬ (∀ L, InNP L → InP L)`.
2. **Computability-Theoretic Census Verbosity (`bggo93_re_census_verbose` & `haltSet`):**
   Defines monotone-stage recursively enumerable sets (`IsRE`), proves that the universal
   halting set `haltSet` of the clocked `OracleProg` interpreter satisfies `IsRE haltSet`, shows
   that the `N`-input cardinality threshold predicate `censusPred K xs m` is itself r.e., and
   proves that an explicit `k`-query adaptive binary search (`censusBinSearch`, exact query trace
   length `k`) determines the exact membership vector of `2 ^ k - 1` instances of any r.e. set
   `K` (and in particular `haltSet`) from only `k` adaptive census queries.
3. **Flagship Taxonomy (`bggo93_verbose_terse_superterse_taxonomy`):**
   Unifies the five structural pillars of the verbose / terse / superterse classification.
4. **Sharpness & Executable `decide` Witnesses:**
   Proves `2 ^ n - 1` vs `2 ^ n` exact tightness (`bggo93_trivial_two_pow_enum`), `n = 1` /
   `0`-query tightness (`bggo93_one_enum_iff_inP`), and four kernel-checked `decide` witnesses
   covering `n = 2` and `n = 3` OR-compression pruning, `pivotSort` binary-search verbosity, and
   `k = 3` (`7`-input) census binary search.
-/

namespace PNP.BGGO93TerseVsSuperterseAndSharpnessTheorem

open PNP.BGGO93TerseSuperterseEnumCore
open PNP.BGGO93ExpDiagAndCnfCore
open PNP.BGGO93SatSuperterseAndExpDiagCore

/-! ### Private Bounded Evaluation Combinators (`EvalB`) -/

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

private theorem EvalB.foldList_inv {α β : Type} {env : List Val} {xs init step : OracleProg}
    {encA : α → Val} {encB : β → Val} {f : β → α → β} {Inv : List α → β → Prop} {S Bxs Bi B : Nat}
    {es : List α} {a0 : β}
    (hxs : EvalB env xs (listToVal (es.map encA)) Bxs) (hi : EvalB env init (encB a0) Bi)
    (hinv0 : Inv es a0) (hinv : ∀ e ls a, Inv (e :: ls) a → Inv ls (f a e))
    (hstep : ∀ e ls a, Inv (e :: ls) a →
      EvalB (encA e :: encB a :: env) step (encB (f a e)) S)
    (hB : 1 + Bxs + Bi + es.length * (S + 1) ≤ B) :
    EvalB env (.foldList xs init step) (encB (es.foldl f a0)) B := by
  have hloop : ∀ (ls : List α) (a : β), Inv ls a →
      ∃ s, s ≤ ls.length * (S + 1) ∧
        FoldListTo none [] env step (ls.map encA) (encB a) (encB (ls.foldl f a)) s 0 [] := by
    intro ls; induction ls with
    | nil => intro a _; exact ⟨0, by simp, FoldListTo.nil⟩
    | cons e rest ih =>
      intro a ha
      obtain ⟨s1, hs1, h1⟩ := hstep e rest a ha
      obtain ⟨s2, hs2, h2⟩ := ih (f a e) (hinv e rest a ha)
      have hd : (rest.length + 1) * (S + 1) = rest.length * (S + 1) + (S + 1) := by ring
      exact ⟨1 + s1 + s2, by simp only [List.length_cons] at hd ⊢; omega, by
        simpa only [List.map_cons, List.foldl_cons, Nat.add_zero] using FoldListTo.cons h1 h2⟩
  obtain ⟨sxs, hsxs, hxe⟩ := hxs; obtain ⟨si, hsi, hie⟩ := hi
  obtain ⟨sl, hsl, hle⟩ := hloop es a0 hinv0
  exact ⟨1 + sxs + si + sl, by omega, by
    simpa only [Nat.add_zero] using
      EvalTo.foldList hxe hie (by simpa only [valToList_listToVal] using hle)⟩

private def iterNat {β : Type} (f : Nat → β → β) : Nat → Nat → β → β
  | _, 0, a => a
  | k, c + 1, a => iterNat f (k + 1) c (f k a)

private theorem EvalB.foldNat_inv {β : Type} {env : List Val} {nP init step : OracleProg}
    {encB : β → Val} {f : Nat → β → β} {Inv : Nat → β → Prop} {N S Bn Bi B : Nat} {a0 : β}
    (hn : EvalB env nP (natToVal N) Bn) (hi : EvalB env init (encB a0) Bi)
    (hinv0 : Inv 0 a0) (hinv : ∀ k a, k < N → Inv k a → Inv (k + 1) (f k a))
    (hstep : ∀ k a, k < N → Inv k a →
      EvalB (natToVal k :: encB a :: env) step (encB (f k a)) S)
    (hB : 1 + Bn + Bi + N * (S + 1) ≤ B) :
    EvalB env (.foldNat nP init step) (encB (iterNat f 0 N a0)) B := by
  have hloop : ∀ (c k : Nat) (a : β), k + c = N → Inv k a →
      ∃ s, s ≤ c * (S + 1) ∧
        FoldNatTo none [] env step k c (encB a) (encB (iterNat f k c a)) s 0 [] := by
    intro c; induction c with
    | zero => intro k a _ _; exact ⟨0, by simp, FoldNatTo.zero⟩
    | succ c ih =>
      intro k a hkc ha
      obtain ⟨s1, hs1, h1⟩ := hstep k a (by omega) ha
      obtain ⟨s2, hs2, h2⟩ := ih (k + 1) (f k a) (by omega) (hinv k a (by omega) ha)
      have hd : (c + 1) * (S + 1) = c * (S + 1) + (S + 1) := by ring
      exact ⟨1 + s1 + s2, by omega, by
        simpa only [iterNat, Nat.add_zero] using FoldNatTo.succ h1 h2⟩
  obtain ⟨sn, hsn, hne⟩ := hn; obtain ⟨si, hsi, hie⟩ := hi
  obtain ⟨sl, hsl, hle⟩ := hloop N 0 a0 (by omega) hinv0
  exact ⟨1 + sn + si + sl, by omega, by
    simpa only [Nat.add_zero] using
      EvalTo.foldNat hne hie (by simpa only [valToNat_natToVal] using hle)⟩

private theorem Val.isTrue_bit (b : Bool) : (Val.bit b).isTrue = b := by
  cases b <;> rfl

/-! ## Section 1: Unconditional `InNP CNF_SAT` & Flagship Theorem 1 -/

/-- Oracle-free program reading bit `var vIdx` of binary word `var wIdx`, returning
`.bit (w.getD v false)`. -/
def wordNthBitProg (vIdx wIdx : Nat) : OracleProg :=
  .letIn (.foldNat (.var vIdx) (.var wIdx) (.snd (.var 1)))
    (.cond (.isPair (.var 0)) (.fst (.var 0)) (.bit false))

/-- `wordNthBitProg` is syntactically oracle-free. -/
theorem wordNthBitProg_oracleFree (vIdx wIdx : Nat) : (wordNthBitProg vIdx wIdx).OracleFree := by
  simp [wordNthBitProg, OracleProg.OracleFree]

private theorem evalB_wordNthBitProg {env : List Val} (vIdx wIdx v : Nat) (w : Word)
    (hv : env.getD vIdx .nil = natToVal v) (hw : env.getD wIdx .nil = wordToVal w) :
    EvalB env (wordNthBitProg vIdx wIdx) (.bit (w.getD v false))
      ((v + 2) * (4 * w.length + 12) + 2 * v + 20) := by
  have hdrop : ∀ (c k : Nat) (ws : Word),
      iterNat (fun _ acc => acc.drop 1) k c ws = ws.drop c := by
    intro c; induction c with
    | zero => intro _ _; simp [iterNat]
    | succ c ih =>
      intro k ws; simp only [iterNat, ih, List.drop_drop, Nat.add_comm 1 c]
  have hsndDrop : ∀ ws : Word, UnOp.snd.apply (wordToVal ws) = wordToVal (ws.drop 1) := by
    intro ws; cases ws <;> rfl
  have hfold := EvalB.foldNat_inv (env := env) (encB := wordToVal)
    (f := fun _ acc => acc.drop 1) (Inv := fun _ acc => acc.length ≤ w.length)
    (N := v) (S := 4 * w.length + 8) (a0 := w)
    (EvalB.var hv) (EvalB.var hw) (le_refl _)
    (fun _ acc _ hacc => by simp only [List.length_drop]; omega)
    (fun k acc _ hacc => by
      have h1 : (wordToVal acc).size ≤ 2 * w.length + 1 := by rw [size_wordToVal]; omega
      have h2 : (wordToVal (acc.drop 1)).size ≤ 2 * w.length + 1 := by
        rw [size_wordToVal, List.length_drop]; omega
      exact (EvalB.unOp (op := .snd) (EvalB.var (i := 1) (v := wordToVal acc) rfl)).cast
        (hsndDrop acc) (by rw [hsndDrop]; omega))
    (B := 1 + (1 + (2 * v + 1)) + (1 + (2 * w.length + 1)) + v * (4 * w.length + 9))
    (by have := size_natToVal_le_linear v; rw [size_wordToVal]
        have h9 : 4 * w.length + 8 + 1 = 4 * w.length + 9 := by omega
        rw [h9]; omega)
  rw [hdrop v 0 w] at hfold
  let env1 := wordToVal (w.drop v) :: env
  have hdvSz : (wordToVal (w.drop v)).size ≤ 2 * w.length + 1 := by
    rw [size_wordToVal, List.length_drop]; omega
  have hisP := EvalB.unOp (op := .isPair) (EvalB.var (env := env1) (i := 0) (v := wordToVal (w.drop v)) rfl)
  have hbr : EvalB env1 (.cond (.isPair (.var 0)) (.fst (.var 0)) (.bit false))
      (.bit (w.getD v false)) (4 * w.length + 12) := by
    cases hd : w.drop v with
    | nil =>
      have hget : w.getD v false = false := by
        have hge : w.length ≤ v := List.drop_eq_nil_iff.mp hd
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
      rw [hget]
      refine (EvalB.condF (t := .fst (.var 0)) hisP
        (by rw [hd]; simp [wordToVal, UnOp.apply, Val.isTrue_bit]) (EvalB.bit (b := false))).mono ?_
      rw [hd]; simp [wordToVal, UnOp.apply, Val.size]
    | cons b bs =>
      have hget : w.getD v false = b := by
        have hlt : v < w.length := by
          by_contra hge; push Not at hge
          have := List.drop_eq_nil_iff.mpr hge; rw [this] at hd; cases hd
        have hb : w[v] = b := by
          have h1 : (w.drop v)[0]'(by rw [hd]; simp) = w[v + 0]'(by omega) := List.getElem_drop
          simp [hd] at h1; exact h1.symm
        simp [List.getD_eq_getElem?_getD, hlt, hb]
      rw [hget]
      have hfst := (EvalB.unOp (op := .fst) (EvalB.var (env := env1) (i := 0)
        (v := wordToVal (w.drop v)) rfl)).cast (v₂ := .bit b)
        (by rw [hd]; rfl) (le_refl _)
      refine (EvalB.condT (fBr := .bit false) hisP
        (by rw [hd]; simp [wordToVal, UnOp.apply, Val.isTrue_bit]) hfst).mono ?_
      rw [hd] at hdvSz ⊢
      simp only [wordToVal, UnOp.apply, Val.size] at hdvSz ⊢; omega
  exact (EvalB.letIn hfold hbr).mono (by
    have h1 : (v + 2) * (4 * w.length + 12) = v * (4 * w.length + 12) + 8 * w.length + 24 := by ring
    have h2 : v * (4 * w.length + 9) ≤ v * (4 * w.length + 12) := Nat.mul_le_mul_left v (by omega)
    omega)

/-- Oracle-free program evaluating a clause `var cIdx` under the assignment encoded by binary
word `var wIdx`. -/
def evalClauseProg (wIdx cIdx : Nat) : OracleProg :=
  .foldList (.var cIdx) (.bit false)
    (.cond (.var 1) (.bit true)
      (.letIn (.fst (.var 0))
        (.eqVal (wordNthBitProg 0 (wIdx + 3)) (.snd (.var 1)))))

/-- `evalClauseProg` is syntactically oracle-free. -/
theorem evalClauseProg_oracleFree (wIdx cIdx : Nat) : (evalClauseProg wIdx cIdx).OracleFree := by
  simp [evalClauseProg, OracleProg.OracleFree, wordNthBitProg_oracleFree]

private theorem evalB_evalClauseProg {env : List Val} (wIdx cIdx W : Nat) (c : Clause) (w : Word)
    (hcW : c.weight ≤ W) (hw : env.getD wIdx .nil = wordToVal w)
    (hc : env.getD cIdx .nil = clauseToVal c) :
    EvalB env (evalClauseProg wIdx cIdx) (.bit (c.eval (fun u => w.getD u false)))
      ((W + 1) * ((W + 2) * (4 * w.length + 12) + 12 * W + 50) + 4 * W + 10) := by
  have hcSz : (clauseToVal c).size ≤ 3 * W := le_trans (size_clauseToVal_le c) (by omega)
  have hcLen : c.length ≤ W := le_trans (Clause.length_le_weight c) (by omega)
  have hfold := EvalB.foldList_inv (env := env) (encA := litToVal) (encB := Val.bit)
    (step := .cond (.var 1) (.bit true)
      (.letIn (.fst (.var 0)) (.eqVal (wordNthBitProg 0 (wIdx + 3)) (.snd (.var 1)))))
    (f := fun acc l => acc || l.eval (fun u => w.getD u false))
    (Inv := fun ls _ => ∀ l ∈ ls, l.weight ≤ W)
    (S := (W + 2) * (4 * w.length + 12) + 12 * W + 48) (es := c) (a0 := false)
    (EvalB.var (v := listToVal (c.map litToVal)) hc) EvalB.bit
    (fun l hl => by
      have h1 : l.weight ≤ (c.map Lit.weight).sum := mem_le_list_sum (List.mem_map.mpr ⟨l, hl, rfl⟩)
      simp only [Clause.weight] at hcW; omega)
    (fun _ ls _ h l hl => h l (by simp [hl]))
    (fun l ls acc h => by
      have hlW : l.weight ≤ W := h l (by simp)
      have hlVar : l.var ≤ W := by simp only [Lit.weight] at hlW; omega
      have hlSz : (litToVal l).size ≤ 2 * W := le_trans (size_litToVal_le l) (by omega)
      let env0 := litToVal l :: Val.bit acc :: env
      have hv1 := EvalB.var (env := env0) (i := 1) (v := .bit acc) rfl
      cases acc with
      | true =>
        exact (EvalB.condT
          (fBr := .letIn (.fst (.var 0)) (.eqVal (wordNthBitProg 0 (wIdx + 3)) (.snd (.var 1))))
          hv1 (by simp [Val.isTrue_bit]) (EvalB.bit (b := true))).cast
          (by simp) (by simp only [Val.size]; omega)
      | false =>
        have hfst := (EvalB.unOp (op := .fst) (EvalB.var (env := env0) (i := 0) (v := litToVal l) rfl)).cast
          (v₂ := natToVal l.var) rfl (le_refl _)
        let env1 := natToVal l.var :: env0
        have hnth := evalB_wordNthBitProg (env := env1) 0 (wIdx + 3) l.var w rfl
          (by simp only [env1, env0, List.getD_cons_succ]; exact hw)
        have hsnd := (EvalB.unOp (op := .snd) (EvalB.var (env := env1) (i := 1) (v := litToVal l) rfl)).cast
          (v₂ := .bit l.pos) rfl (le_refl _)
        have heq := (EvalB.binOp (op := .eqVal) hnth hsnd).cast
          (v₂ := .bit (l.eval (fun u => w.getD u false)))
          (by simp only [BinOp.apply, Lit.eval]; cases w.getD l.var false <;> cases l.pos <;> rfl)
          (le_refl _)
        have h1 : (l.var + 2) * (4 * w.length + 12) ≤ (W + 2) * (4 * w.length + 12) :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : (natToVal l.var).size ≤ 2 * W + 1 :=
          le_trans (size_natToVal_le_linear l.var) (by omega)
        exact (EvalB.condF (t := .bit true) hv1 (by simp [Val.isTrue_bit])
          (EvalB.letIn hfst heq)).cast (by simp)
          (by simp only [UnOp.apply, BinOp.apply, Val.size, litToVal]; omega))
    (B := (W + 1) * ((W + 2) * (4 * w.length + 12) + 12 * W + 50) + 4 * W + 10)
    (by have h1 : c.length * ((W + 2) * (4 * w.length + 12) + 12 * W + 48 + 1) ≤
          (W + 1) * ((W + 2) * (4 * w.length + 12) + 12 * W + 50) :=
          Nat.mul_le_mul (by omega) (by omega)
        dsimp only [clauseToVal] at hcSz; omega)
  have hEq : ∀ (ls : Clause) (b : Bool),
      ls.foldl (fun acc l => acc || l.eval (fun u => w.getD u false)) b =
        (b || ls.eval (fun u => w.getD u false)) := by
    intro ls; induction ls with
    | nil => intro b; simp [Clause.eval]
    | cons l r ih =>
      intro b; simp only [List.foldl_cons, ih, Clause.eval, List.any_cons, Bool.or_assoc]
  exact hfold.cast (by simp only [hEq c false, Bool.false_or]) (le_refl _)

/-- Oracle-free program evaluating a CNF formula `var fIdx` under the assignment encoded by
binary word `var wIdx`. -/
def evalCnfProg (wIdx fIdx : Nat) : OracleProg :=
  .foldList (.var fIdx) (.bit true)
    (.cond (.var 1) (evalClauseProg (wIdx + 2) 0) (.bit false))

/-- `evalCnfProg` is syntactically oracle-free. -/
theorem evalCnfProg_oracleFree (wIdx fIdx : Nat) : (evalCnfProg wIdx fIdx).OracleFree := by
  simp [evalCnfProg, OracleProg.OracleFree, evalClauseProg_oracleFree]

private theorem evalB_evalCnfProg {env : List Val} (wIdx fIdx W : Nat) (φ : CNF) (w : Word)
    (hW : φ.weight ≤ W) (hw : env.getD wIdx .nil = wordToVal w)
    (hf : env.getD fIdx .nil = cnfToVal φ) :
    EvalB env (evalCnfProg wIdx fIdx) (.bit (φ.eval (fun u => w.getD u false)))
      ((W + 1) * ((W + 1) * ((W + 2) * (4 * w.length + 12) + 12 * W + 50) + 4 * W + 20) + 4 * W + 10) := by
  have hfSz : (cnfToVal φ).size ≤ 4 * W + 1 := le_trans (size_cnfToVal_le φ) (by omega)
  have hfLen : φ.length ≤ W := le_trans (CNF.length_le_weight φ) (by omega)
  let Scl := (W + 1) * ((W + 2) * (4 * w.length + 12) + 12 * W + 50) + 4 * W + 16
  have hfold := EvalB.foldList_inv (env := env) (encA := clauseToVal) (encB := Val.bit)
    (step := .cond (.var 1) (evalClauseProg (wIdx + 2) 0) (.bit false))
    (f := fun acc c => acc && c.eval (fun u => w.getD u false))
    (Inv := fun ls _ => ∀ c ∈ ls, c.weight ≤ W)
    (S := Scl) (es := φ) (a0 := true)
    (EvalB.var (v := listToVal (φ.map clauseToVal)) hf) EvalB.bit
    (fun c hc => by
      have h1 : c.weight ≤ (φ.map Clause.weight).sum := mem_le_list_sum (List.mem_map.mpr ⟨c, hc, rfl⟩)
      simp only [CNF.weight] at hW; omega)
    (fun _ ls _ h c hc => h c (by simp [hc]))
    (fun c ls acc h => by
      have hcW : c.weight ≤ W := h c (by simp)
      let env0 := clauseToVal c :: Val.bit acc :: env
      have hv1 := EvalB.var (env := env0) (i := 1) (v := .bit acc) rfl
      cases acc with
      | false =>
        exact (EvalB.condF (t := evalClauseProg (wIdx + 2) 0) hv1
          (by simp [Val.isTrue_bit]) (EvalB.bit (b := false))).cast
          (by simp) (by dsimp only [Scl]; simp only [Val.size]; omega)
      | true =>
        have hcl := evalB_evalClauseProg (env := env0) (wIdx + 2) 0 W c w hcW
          (by simp only [env0, List.getD_cons_succ]; exact hw) rfl
        exact (EvalB.condT (fBr := .bit false) hv1 (by simp [Val.isTrue_bit]) hcl).cast
          (by simp) (by dsimp only [Scl]; simp only [Val.size]; omega))
    (B := (W + 1) * ((W + 1) * ((W + 2) * (4 * w.length + 12) + 12 * W + 50) + 4 * W + 20) + 4 * W + 10)
    (by have h1 : φ.length * (Scl + 1) ≤
          (W + 1) * ((W + 1) * ((W + 2) * (4 * w.length + 12) + 12 * W + 50) + 4 * W + 20) :=
          Nat.mul_le_mul (by omega) (by dsimp only [Scl]; omega)
        dsimp only [cnfToVal] at hfSz; omega)
  have hEq : ∀ (ls : CNF) (b : Bool),
      ls.foldl (fun acc c => acc && c.eval (fun u => w.getD u false)) b =
        (b && ls.eval (fun u => w.getD u false)) := by
    intro ls; induction ls with
    | nil => intro b; simp [CNF.eval]
    | cons c r ih =>
      intro b; simp only [List.foldl_cons, ih, CNF.eval, List.all_cons, Bool.and_assoc]
  exact hfold.cast (by simp only [hEq φ true, Bool.true_and]) (le_refl _)

/-- Oracle-free polynomial-time verifier for `CNF_SAT`: expects `Val.pair (wordToVal x) (wordToVal w)`
in `var 0`, decodes `x` via `decodeCnfProg`, and evaluates the decoded CNF on the truth assignment
`u ↦ w.getD u false`. -/
def satVerifierProg : OracleProg :=
  .letIn (.fst (.var 0))
    (.letIn (decodeCnfProg 0)
      (.cond (.fst (.var 0))
        (.letIn (.snd (.var 2))
          (.letIn (.snd (.var 1))
            (evalCnfProg 1 0)))
        (.bit false)))

/-- `satVerifierProg` is syntactically oracle-free. -/
theorem satVerifierProg_oracleFree : satVerifierProg.OracleFree := by
  simp [satVerifierProg, OracleProg.OracleFree, decodeCnfProg_oracleFree, evalCnfProg_oracleFree]

private theorem satVerifier_budget (m k : Nat) :
    let N := m + k
    1 + (1 + (1 + (1 + (2 * m + 1) + (2 * k + 1))) + (2 * m + 1)) +
      (1 + (m + 1) * (220 * m + 1200) +
        (1 + (1 + (1 + (4 * m + 3)) + 1) +
          (1 + (1 + (1 + (1 + (2 * m + 1) + (2 * k + 1))) + (2 * k + 1)) +
            (1 + (1 + (1 + (4 * m + 3)) + (4 * m + 1)) +
              ((m + 1) * ((m + 1) * ((m + 2) * (4 * k + 12) + 12 * m + 50) + 4 * m + 20) +
                4 * m + 10))))) ≤
    2000 * (N + 1) ^ 4 + 2000 := by
  intro N
  have hm : m ≤ N := Nat.le_add_right m k
  have hk : k ≤ N := Nat.le_add_left k m
  have h1 : (m + 2) * (4 * k + 12) + 12 * m + 50 ≤ 40 * (N + 1) ^ 2 + 50 := by
    have : (m + 2) * (4 * k + 12) ≤ (2 * (N + 1)) * (4 * N + 12) :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  have h2 : (m + 1) * ((m + 2) * (4 * k + 12) + 12 * m + 50) + 4 * m + 20 ≤
      120 * (N + 1) ^ 3 := by
    have ha : (m + 1) * ((m + 2) * (4 * k + 12) + 12 * m + 50) ≤
        (N + 1) * (40 * (N + 1) ^ 2 + 50) := Nat.mul_le_mul (by omega) h1
    have hb : (N + 1) * (40 * (N + 1) ^ 2 + 50) = 40 * (N + 1) ^ 3 + 50 * (N + 1) := by ring
    have hc : N + 1 ≤ (N + 1) ^ 3 := Nat.le_self_pow (by decide) (N + 1)
    omega
  have h3 : (m + 1) * ((m + 1) * ((m + 2) * (4 * k + 12) + 12 * m + 50) + 4 * m + 20) ≤
      120 * (N + 1) ^ 4 := by
    have ha := Nat.mul_le_mul (by omega : m + 1 ≤ N + 1) h2
    have hb : (N + 1) * (120 * (N + 1) ^ 3) = 120 * (N + 1) ^ 4 := by ring
    omega
  have h4 : (m + 1) * (220 * m + 1200) ≤ 1500 * (N + 1) ^ 2 := by
    have := Nat.mul_le_mul (by omega : m + 1 ≤ N + 1) (by omega : 220 * m + 1200 ≤ 1500 * (N + 1))
    nlinarith
  have h2le4 : (N + 1) ^ 2 ≤ (N + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have h1le4 : N + 1 ≤ (N + 1) ^ 4 := Nat.le_self_pow (by decide) (N + 1)
  omega

/-- **Unconditional `NP` Membership of `CNF_SAT` (`bggo93_sat_inNP`):**
`CNF_SAT` lies in `InNP` via the oracle-free polynomial-time verifier `satVerifierProg` with linear
witness bound `Bw := PolyBound.linear 1` and quartic time bound `Bv := ⟨2000, 4⟩`. -/
theorem bggo93_sat_inNP : InNP CNF_SAT := by
  let Bv : PolyBound := ⟨2000, 4⟩
  let Bw : PolyBound := PolyBound.linear 1
  refine ⟨satVerifierProg, Bv, Bw, satVerifierProg_oracleFree, fun x => ?_⟩
  have hrun : ∀ w : Word,
      EvalB [Val.pair (wordToVal x) (wordToVal w)] satVerifierProg
        (.bit (match CNF.decode x with
          | none => false
          | some φ => φ.eval (fun u => w.getD u false)))
        (Bv.eval (x.length + w.length)) := by
    intro w
    let env0 := [Val.pair (wordToVal x) (wordToVal w)]
    have hfst0 := (EvalB.unOp (op := .fst) (EvalB.var (env := env0) (i := 0)
      (v := Val.pair (wordToVal x) (wordToVal w)) rfl)).cast (v₂ := wordToVal x) rfl (le_refl _)
    let env1 := wordToVal x :: env0
    obtain ⟨sDec, hsDec, hDecEv⟩ := evalTo_decodeCnfProg (env := env1) 0 x rfl
    cases hdec : CNF.decode x with
    | none =>
      have hdecB : EvalB env1 (decodeCnfProg 0) (Val.pair (.bit false) .nil)
          ((x.length + 1) * (220 * x.length + 1200)) :=
        ⟨sDec, hsDec, by simpa [hdec] using hDecEv⟩
      let env2 := Val.pair (.bit false) .nil :: env1
      have hcond := EvalB.condF
        (t := .letIn (.snd (.var 2)) (.letIn (.snd (.var 1)) (evalCnfProg 1 0)))
        (EvalB.unOp (op := .fst) (EvalB.var (env := env2) (i := 0)
          (v := Val.pair (.bit false) .nil) rfl))
        (by simp [UnOp.apply, Val.isTrue_bit]) (EvalB.bit (b := false))
      refine (EvalB.letIn hfst0 (EvalB.letIn hdecB hcond)).mono ?_
      have hbud := satVerifier_budget x.length w.length
      simp only [Bv, PolyBound.eval, UnOp.apply, Val.size, size_wordToVal] at hbud ⊢
      omega
    | some φ =>
      have hBounds := CNF.decode_bounds hdec
      have hφW : φ.weight ≤ x.length := hBounds.1
      have hφSz : (cnfToVal φ).size ≤ 4 * x.length + 1 := le_trans (size_cnfToVal_le φ) (by omega)
      have hdecB : EvalB env1 (decodeCnfProg 0) (Val.pair (.bit true) (cnfToVal φ))
          ((x.length + 1) * (220 * x.length + 1200)) :=
        ⟨sDec, hsDec, by simpa [hdec] using hDecEv⟩
      let env2 := Val.pair (.bit true) (cnfToVal φ) :: env1
      have hwV := (EvalB.unOp (op := .snd) (EvalB.var (env := env2) (i := 2)
        (v := Val.pair (wordToVal x) (wordToVal w)) rfl)).cast (v₂ := wordToVal w) rfl (le_refl _)
      let env3 := wordToVal w :: env2
      have hφV := (EvalB.unOp (op := .snd) (EvalB.var (env := env3) (i := 1)
        (v := Val.pair (.bit true) (cnfToVal φ)) rfl)).cast (v₂ := cnfToVal φ) rfl (le_refl _)
      let env4 := cnfToVal φ :: env3
      have hevC := evalB_evalCnfProg (env := env4) 1 0 x.length φ w hφW rfl rfl
      have hcond := EvalB.condT (fBr := .bit false)
        (EvalB.unOp (op := .fst) (EvalB.var (env := env2) (i := 0)
          (v := Val.pair (.bit true) (cnfToVal φ)) rfl))
        (by simp [UnOp.apply, Val.isTrue_bit])
        (EvalB.letIn hwV (EvalB.letIn hφV hevC))
      refine (EvalB.letIn hfst0 (EvalB.letIn hdecB hcond)).mono ?_
      have hbud := satVerifier_budget x.length w.length
      simp only [Bv, PolyBound.eval, UnOp.apply, Val.size, size_wordToVal] at hbud ⊢
      omega
  constructor
  · intro hsat
    simp only [CNF_SAT] at hsat
    cases hdec : CNF.decode x with
    | none => simp [hdec] at hsat
    | some φ =>
      simp only [hdec, decide_eq_true_eq] at hsat
      obtain ⟨σ, hσ⟩ := hsat
      let w : Word := (List.range x.length).map σ
      have hwLen : w.length ≤ Bw.eval x.length := by
        simp [w, Bw, PolyBound.linear, PolyBound.eval]; omega
      obtain ⟨s, hs, hev⟩ := hrun w
      refine ⟨w, hwLen, _, hev (Bv.eval (x.length + w.length)) hs, ?_⟩
      have hBounds := CNF.decode_bounds hdec
      have hcongr : φ.eval (fun u => w.getD u false) = φ.eval σ :=
        CNF.eval_congr_varsLt hBounds.2 fun u hu => by
          simp [w, List.getD_eq_getElem?_getD, hu]
      simp only [hdec, Val.isTrue_bit, hcongr, hσ]
  · rintro ⟨w, _, res, hres, htrue⟩
    obtain ⟨s, hs, hev⟩ := hrun w
    have hEq := Option.some.inj (hres.symm.trans (hev (Bv.eval (x.length + w.length)) hs))
    rw [hEq] at htrue
    simp only [CNF_SAT]
    cases hdec : CNF.decode x with
    | none => simp [hdec, Val.isTrue_bit] at htrue
    | some φ =>
      simp only [hdec, Val.isTrue_bit] at htrue
      exact decide_eq_true ⟨fun u => w.getD u false, htrue⟩

/-- **Unconditional `CNF_SAT` Superterseness Equivalence:**
`CNF_SAT` is `p`-superterse if and only if `CNF_SAT ∉ InP`. -/
theorem bggo93_sat_superterse_iff_not_inP :
    IsPSuperterse CNF_SAT ↔ ¬ InP CNF_SAT := by
  constructor
  · intro hSup hP
    exact bggo93_inP_implies_not_pTerse hP hSup.isPTerse
  · intro hNotP
    exact Classical.byContradiction fun hNotSup =>
      hNotP (bggo93_sat_not_superterse_implies_sat_inP hNotSup)

/-- **BGGO 1993 Flagship Theorem 1 (`SAT` `p`-Superterse `↔ P ≠ NP`):**
Under polynomial-time many-one `NP`-completeness of `CNF_SAT`, `CNF_SAT` is `p`-superterse
(against every oracle, even undecidable!) if and only if `P ≠ NP` (`¬ ∀ L, InNP L → InP L`). -/
theorem bggo93_sat_superterse_iff_P_ne_NP
    (hCook : ∀ L : Language, InNP L → PolyManyOneReduces L CNF_SAT) :
    IsPSuperterse CNF_SAT ↔ ¬ ∀ L : Language, InNP L → InP L := by
  constructor
  · intro hSup hPeqNP
    exact bggo93_sat_superterse_iff_not_inP.mp hSup (hPeqNP CNF_SAT bggo93_sat_inNP)
  · exact bggo93_P_ne_NP_implies_sat_superterse hCook

/-! ## Section 2: Computability-Theoretic Census Verbosity of `HALT` & Every r.e. Set -/

/-- Monotone-stage semidecidability (recursively enumerable set): `K` is witnessed by a computable
stage predicate `enum : Nat → Word → Bool` that is monotone in the stage index `t`. -/
def IsRE (K : Word → Prop) : Prop :=
  ∃ enum : Nat → Word → Bool,
    (∀ t x, enum t x = true → enum (t + 1) x = true) ∧
    (∀ x, K x ↔ ∃ t, enum t x = true)

/-- Any raw stage enumerator `e : Nat → Word → Bool` yields a monotone-stage `IsRE` witness by
prefix disjunction. -/
theorem isRE_of_enum {K : Word → Prop} (e : Nat → Word → Bool)
    (h : ∀ x, K x ↔ ∃ t, e t x = true) : IsRE K := by
  refine ⟨fun t x => (List.range (t + 1)).any (fun s => e s x), ?_, ?_⟩
  · intro t x ht
    simp only [List.any_eq_true, List.mem_range] at ht ⊢
    obtain ⟨s, hs, he⟩ := ht
    exact ⟨s, by omega, he⟩
  · intro x
    rw [h x]
    simp only [List.any_eq_true, List.mem_range]
    constructor
    · rintro ⟨t, ht⟩; exact ⟨t, t, by omega, ht⟩
    · rintro ⟨_, s, _, hs⟩; exact ⟨s, hs⟩

/-- Bounded-fuel universal halting stage predicate for the clocked `OracleProg` interpreter:
accepts `(t, w)` iff decoding `natOfBits w` yields a program that halts on `[wordToVal w]`
within `t` steps. -/
def haltStep (t : Nat) (w : Word) : Bool :=
  match decodeProg (natOfBits w) with
  | none => false
  | some p => (evalCore none [] [wordToVal w] p t).isSome

/-- Diagonal halting set `HALT` of the clocked `OracleProg` interpreter. -/
def haltSet (w : Word) : Prop :=
  ∃ t : Nat, haltStep t w = true

/-- `haltStep` is monotone in the fuel parameter `t`. -/
theorem haltStep_mono (t : Nat) (w : Word) (ht : haltStep t w = true) :
    haltStep (t + 1) w = true := by
  unfold haltStep at ht ⊢
  cases hd : decodeProg (natOfBits w) with
  | none => simp [hd] at ht
  | some p =>
    simp only [hd] at ht ⊢
    cases hev : evalCore none [] [wordToVal w] p t with
    | none => simp [hev] at ht
    | some res =>
      rw [evalCore_mono_le hev (Nat.le_succ t)]
      rfl

/-- `haltSet` is recursively enumerable (`IsRE haltSet`). -/
theorem haltSet_isRE : IsRE haltSet :=
  ⟨haltStep, haltStep_mono, fun _ => Iff.rfl⟩

/-- Exact cardinality of true instances of `K` among an `N`-tuple `xs : Fin N → Word`. -/
noncomputable def censusCount (K : Word → Prop) {N : Nat} (xs : Fin N → Word) : Nat :=
  letI := Classical.propDecidable
  (List.finRange N).countP (fun i => decide (K (xs i)))

/-- Cardinality threshold (census) predicate `C_K(xs, m) :⇔ #{i | K (xs i)} ≥ m`. -/
def censusPred (K : Word → Prop) {N : Nat} (xs : Fin N → Word) (m : Nat) : Prop :=
  m ≤ censusCount K xs

/-- Exact upper bound `censusCount K xs ≤ N`. -/
theorem censusCount_le (K : Word → Prop) {N : Nat} (xs : Fin N → Word) :
    censusCount K xs ≤ N := by
  unfold censusCount
  calc (List.finRange N).countP _ ≤ (List.finRange N).length := List.countP_le_length
    _ = N := List.length_finRange

private theorem mono_stage_ge {enum : Nat → Word → Bool}
    (hmono : ∀ t x, enum t x = true → enum (t + 1) x = true)
    {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) (x : Word) (h : enum t₁ x = true) :
    enum t₂ x = true := by
  induction hle with
  | refl => exact h
  | step _ ih => exact hmono _ x ih

private theorem exists_common_stage {K : Word → Prop} {enum : Nat → Word → Bool}
    (hmono : ∀ t x, enum t x = true → enum (t + 1) x = true)
    (hspec : ∀ x, K x ↔ ∃ t, enum t x = true) {N : Nat} (xs : Fin N → Word) :
    ∃ T : Nat, ∀ i : Fin N, enum T (xs i) = true ↔ K (xs i) := by
  classical
  have hgen : ∀ l : List (Fin N),
      ∃ T : Nat, ∀ i ∈ l, enum T (xs i) = true ↔ K (xs i) := by
    intro l; induction l with
    | nil => exact ⟨0, fun _ hi => by cases hi⟩
    | cons i is ih =>
      obtain ⟨T0, hT0⟩ := ih
      by_cases hiK : K (xs i)
      · obtain ⟨ti, hti⟩ := (hspec (xs i)).mp hiK
        refine ⟨max T0 ti, fun j hj => ?_⟩
        rcases List.mem_cons.mp hj with rfl | hj'
        · exact ⟨fun _ => hiK, fun _ => mono_stage_ge hmono (le_max_right T0 ti) _ hti⟩
        · exact ⟨fun h => (hspec _).mpr ⟨_, h⟩,
            fun h => mono_stage_ge hmono (le_max_left T0 ti) _ ((hT0 j hj').mpr h)⟩
      · refine ⟨T0, fun j hj => ?_⟩
        rcases List.mem_cons.mp hj with rfl | hj'
        · exact ⟨fun h => (hiK ((hspec _).mpr ⟨_, h⟩)).elim, fun h => (hiK h).elim⟩
        · exact hT0 j hj'
  obtain ⟨T, hT⟩ := hgen (List.finRange N)
  exact ⟨T, fun i => hT i (List.mem_finRange i)⟩

/-- Monotone stage predicate witnessing that `censusPred K xs m` is itself recursively enumerable
whenever `K` is recursively enumerable (and hence many-one reducible to any r.e.-complete set). -/
def censusStage (enum : Nat → Word → Bool) {N : Nat} (xs : Fin N → Word) (m t : Nat) : Bool :=
  decide (m ≤ (List.finRange N).countP (fun i => enum t (xs i)))

private theorem countP_mono {α : Type} {p q : α → Bool} (h : ∀ a, p a = true → q a = true) :
    ∀ l : List α, l.countP p ≤ l.countP q
  | [] => by simp
  | a :: as => by
    simp only [List.countP_cons]
    have ih := countP_mono h as
    cases hp : p a with
    | false => cases q a <;> simp <;> omega
    | true => rw [h a hp]; simp; omega

private theorem countP_eq_of_pointwise {α : Type} {p q : α → Bool} {l : List α}
    (h : ∀ a ∈ l, p a = q a) : l.countP p = l.countP q := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.countP_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]

private theorem countP_eq_implies_eq {α : Type} {p q : α → Bool}
    (himp : ∀ a, p a = true → q a = true) :
    ∀ l : List α, l.countP p = l.countP q → ∀ a ∈ l, p a = q a
  | [], _, _, ha => by cases ha
  | a :: as, heq, x, hx => by
    simp only [List.countP_cons] at heq
    have hle := countP_mono himp as
    have haEq : p a = q a := by
      cases hp : p a with
      | true => rw [himp a hp]
      | false =>
        cases hq : q a with
        | false => rfl
        | true => simp [hp, hq] at heq; omega
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact haEq
    · rw [haEq] at heq
      have htlEq : as.countP p = as.countP q := by cases q a <;> simp at heq <;> omega
      exact countP_eq_implies_eq himp as htlEq x hx'

/-- Every census threshold query `censusPred K xs m` is semidecidable via `censusStage`:
`censusPred K xs m ↔ ∃ t, censusStage enum xs m t = true`. -/
theorem censusPred_iff_exists_stage {K : Word → Prop} {enum : Nat → Word → Bool}
    (hmono : ∀ t x, enum t x = true → enum (t + 1) x = true)
    (hspec : ∀ x, K x ↔ ∃ t, enum t x = true) {N : Nat} (xs : Fin N → Word) (m : Nat) :
    censusPred K xs m ↔ ∃ t : Nat, censusStage enum xs m t = true := by
  classical
  have hle : ∀ t, (List.finRange N).countP (fun i => enum t (xs i)) ≤ censusCount K xs := by
    intro t
    unfold censusCount
    exact countP_mono (fun i hi => decide_eq_true ((hspec (xs i)).mpr ⟨t, hi⟩)) (List.finRange N)
  constructor
  · intro hm
    obtain ⟨T, hT⟩ := exists_common_stage hmono hspec xs
    refine ⟨T, ?_⟩
    unfold censusStage
    rw [decide_eq_true_eq]
    have heq : (List.finRange N).countP (fun i => enum T (xs i)) = censusCount K xs := by
      unfold censusCount
      exact countP_eq_of_pointwise fun i _ => by
        cases he : enum T (xs i) with
        | true => exact (decide_eq_true ((hT i).mp he)).symm
        | false =>
          have hnot : ¬ K (xs i) := fun h => by rw [(hT i).mpr h] at he; cases he
          exact (decide_eq_false hnot).symm
    unfold censusPred at hm; omega
  · rintro ⟨t, ht⟩
    unfold censusStage at ht
    rw [decide_eq_true_eq] at ht
    exact le_trans ht (hle t)

/-- Single adaptive binary-search step refining interval `[lo, hi]` with one query to threshold
oracle `q : Nat → Bool` (expected to answer `decide (m ≤ c)`). -/
def censusSearchStep (q : Nat → Bool) (st : Nat × Nat) : Nat × Nat :=
  let mid := (st.1 + st.2 + 1) / 2
  if q mid then (mid, st.2) else (st.1, mid - 1)

/-- Iterated `k`-query adaptive binary search over `[0, 2 ^ k - 1]` with explicit query log. -/
def censusSearchTraceAux (q : Nat → Bool) : Nat → Nat × Nat → List Nat × Nat × Nat
  | 0, st => ([], st)
  | k + 1, st =>
    let mid := (st.1 + st.2 + 1) / 2
    let st' := if q mid then (mid, st.2) else (st.1, mid - 1)
    let (qs, finSt) := censusSearchTraceAux q k st'
    (mid :: qs, finSt)

/-- Adaptive `k`-query census binary search returning `(queryList, finalLo)`. -/
def censusSearchTrace (q : Nat → Bool) (k : Nat) : List Nat × Nat :=
  let r := censusSearchTraceAux q k (0, 2 ^ k - 1)
  (r.1, r.2.1)

/-- Final cardinality returned by `k`-query adaptive census binary search. -/
def censusBinSearch (q : Nat → Bool) (k : Nat) : Nat :=
  (censusSearchTrace q k).2

/-- `censusSearchTrace q k` makes **exact** `k` adaptive queries to `q`. -/
theorem censusSearchTrace_length (q : Nat → Bool) (k : Nat) :
    (censusSearchTrace q k).1.length = k := by
  have hgen : ∀ (m : Nat) (st : Nat × Nat), (censusSearchTraceAux q m st).1.length = m := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih => intro st; simp [censusSearchTraceAux, ih]
  exact hgen k (0, 2 ^ k - 1)

/-- Exactness of `k`-query adaptive census binary search: for every `c < 2 ^ k`, querying
`fun m => decide (m ≤ c)` recovers `c` identically in `k` queries. -/
theorem censusBinSearch_exact (k c : Nat) (hc : c < 2 ^ k) :
    censusBinSearch (fun m => decide (m ≤ c)) k = c := by
  have hgen : ∀ (m lo hi : Nat), lo ≤ c → c ≤ hi → hi - lo < 2 ^ m →
      (censusSearchTraceAux (fun t => decide (t ≤ c)) m (lo, hi)).2.1 = c := by
    intro m; induction m with
    | zero =>
      intro lo hi hlo hhi hspan
      simp only [censusSearchTraceAux, Nat.pow_zero] at hspan ⊢
      omega
    | succ m ih =>
      intro lo hi hlo hhi hspan
      dsimp only [censusSearchTraceAux]
      set mid := (lo + hi + 1) / 2
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; ring
      by_cases hle : mid ≤ c
      · simp only [decide_eq_true hle, ↓reduceIte]
        exact ih mid hi hle hhi (by omega)
      · simp only [decide_eq_false hle, Bool.false_eq_true, ↓reduceIte]
        exact ih lo (mid - 1) hlo (by omega) (by omega)
  have hpowPos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  exact hgen k 0 (2 ^ k - 1) (Nat.zero_le c) (by omega) (by omega)

/-- **Computability-Theoretic Census Verbosity of Every r.e. Set (`bggo93_re_census_verbose`):**
For every `k ≥ 1`, every r.e. set `K` (`IsRE K` via monotone `enum`), and every `(2 ^ k - 1)`-tuple
`xs : Fin (2 ^ k - 1) → Word`:
1. The `k`-query adaptive binary search `censusBinSearch` on the r.e. census predicate
   `censusPred K xs` makes **exact** `k` adaptive queries and returns `c = censusCount K xs`.
2. Dovetailing `enum` until `c` distinct inputs appear halts at a finite stage `T` where **every**
   single membership bit `K (xs i)` (`i : Fin (2 ^ k - 1)`) is decided identically by
   `enum T (xs i)`.

This formalizes the sharp computability-vs-complexity contrast of BGGO 1993: while `HALT` and
every r.e.-complete set solve `2 ^ k - 1` instances in `k` adaptive queries, `p`-superterse sets
(such as `superterseE ∈ InE` unconditionally, and `CNF_SAT` assuming `P ≠ NP`) cannot solve even
`n` instances in `n - 1` polynomial-time queries to any oracle. -/
theorem bggo93_re_census_verbose {K : Word → Prop} (hRE : IsRE K) {k : Nat} (hk : 1 ≤ k)
    (xs : Fin (2 ^ k - 1) → Word) :
    ∃ (enum : Nat → Word → Bool),
      (∀ t x, enum t x = true → enum (t + 1) x = true) ∧
      (∀ x, K x ↔ ∃ t, enum t x = true) ∧
      (∀ m, censusPred K xs m ↔ ∃ t, censusStage enum xs m t = true) ∧
      letI := Classical.propDecidable
      let q : Nat → Bool := fun m => decide (censusPred K xs m)
      (censusSearchTrace q k).1.length = k ∧
      censusBinSearch q k = censusCount K xs ∧
      (∃ T : Nat, (List.finRange (2 ^ k - 1)).countP (fun i => enum T (xs i)) = censusBinSearch q k) ∧
      (∀ T : Nat,
        (List.finRange (2 ^ k - 1)).countP (fun i => enum T (xs i)) = censusBinSearch q k →
        ∀ i : Fin (2 ^ k - 1), enum T (xs i) = true ↔ K (xs i)) := by
  classical
  obtain ⟨enum, hmono, hspec⟩ := hRE
  have h2kPos : 1 ≤ 2 ^ k := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    omega
  have hcLt : censusCount K xs < 2 ^ k :=
    lt_of_le_of_lt (censusCount_le K xs) (Nat.sub_lt h2kPos (by decide))
  let q : Nat → Bool := fun m => decide (censusPred K xs m)
  have hqEq : q = fun m => decide (m ≤ censusCount K xs) := funext fun m => by
    dsimp only [q, censusPred]
    by_cases hm : m ≤ censusCount K xs <;> simp [hm]
  have hbin : censusBinSearch q k = censusCount K xs := by
    rw [hqEq]; exact censusBinSearch_exact k (censusCount K xs) hcLt
  obtain ⟨T0, hT0⟩ := exists_common_stage hmono hspec xs
  have hT0cnt : (List.finRange (2 ^ k - 1)).countP (fun i => enum T0 (xs i)) = censusCount K xs := by
    unfold censusCount
    exact countP_eq_of_pointwise fun i _ => by
      cases he : enum T0 (xs i) with
      | true => exact (decide_eq_true ((hT0 i).mp he)).symm
      | false =>
        have hnot : ¬ K (xs i) := fun h => by rw [(hT0 i).mpr h] at he; cases he
        exact (decide_eq_false hnot).symm
  refine ⟨enum, hmono, hspec, fun m => censusPred_iff_exists_stage hmono hspec xs m,
    censusSearchTrace_length q k, hbin, ⟨T0, by rw [hbin, hT0cnt]⟩, fun T hTcnt i => ?_⟩
  rw [hbin] at hTcnt
  have hpt := countP_eq_implies_eq
    (p := fun j : Fin (2 ^ k - 1) => enum T (xs j))
    (q := fun j : Fin (2 ^ k - 1) => decide (K (xs j)))
    (fun j hj => decide_eq_true ((hspec (xs j)).mpr ⟨T, hj⟩))
    (List.finRange (2 ^ k - 1)) hTcnt i (List.mem_finRange i)
  rw [hpt, decide_eq_true_eq]

/-- Direct instantiation of `bggo93_re_census_verbose` on the concrete universal halting set
`haltSet`: for every `k ≥ 1`, `2 ^ k - 1` instances of `haltSet` are decided by `k` adaptive
r.e. census queries followed by dovetailing `haltStep`. -/
theorem bggo93_haltSet_census_verbose {k : Nat} (hk : 1 ≤ k) (xs : Fin (2 ^ k - 1) → Word) :
    letI := Classical.propDecidable
    let q : Nat → Bool := fun m => decide (censusPred haltSet xs m)
    (∀ m, censusPred haltSet xs m ↔ ∃ t, censusStage haltStep xs m t = true) ∧
    (censusSearchTrace q k).1.length = k ∧
    censusBinSearch q k = censusCount haltSet xs ∧
    (∃ T : Nat, (List.finRange (2 ^ k - 1)).countP (fun i => haltStep T (xs i)) =
      censusBinSearch q k) ∧
    (∀ T : Nat,
      (List.finRange (2 ^ k - 1)).countP (fun i => haltStep T (xs i)) = censusBinSearch q k →
      ∀ i : Fin (2 ^ k - 1), haltStep T (xs i) = true ↔ haltSet (xs i)) := by
  classical
  have h2kPos : 1 ≤ 2 ^ k := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    omega
  have hcLt : censusCount haltSet xs < 2 ^ k :=
    lt_of_le_of_lt (censusCount_le haltSet xs) (Nat.sub_lt h2kPos (by decide))
  let q : Nat → Bool := fun m => decide (censusPred haltSet xs m)
  have hqEq : q = fun m => decide (m ≤ censusCount haltSet xs) := funext fun m => by
    dsimp only [q, censusPred]
    by_cases hm : m ≤ censusCount haltSet xs <;> simp [hm]
  have hbin : censusBinSearch q k = censusCount haltSet xs := by
    rw [hqEq]; exact censusBinSearch_exact k (censusCount haltSet xs) hcLt
  obtain ⟨T0, hT0⟩ := exists_common_stage haltStep_mono (fun _ => Iff.rfl) xs
  have hT0cnt : (List.finRange (2 ^ k - 1)).countP (fun i => haltStep T0 (xs i)) =
      censusCount haltSet xs := by
    unfold censusCount
    exact countP_eq_of_pointwise fun i _ => by
      cases he : haltStep T0 (xs i) with
      | true => exact (decide_eq_true ((hT0 i).mp he)).symm
      | false =>
        have hnot : ¬ haltSet (xs i) := fun h => by rw [(hT0 i).mpr h] at he; cases he
        exact (decide_eq_false hnot).symm
  refine ⟨fun m => censusPred_iff_exists_stage haltStep_mono (fun _ => Iff.rfl) xs m,
    censusSearchTrace_length q k, hbin, ⟨T0, by rw [hbin, hT0cnt]⟩, fun T hTcnt i => ?_⟩
  rw [hbin] at hTcnt
  have hpt := countP_eq_implies_eq
    (p := fun j : Fin (2 ^ k - 1) => haltStep T (xs j))
    (q := fun j : Fin (2 ^ k - 1) => decide (haltSet (xs j)))
    (fun j hj => decide_eq_true ⟨T, hj⟩)
    (List.finRange (2 ^ k - 1)) hTcnt i (List.mem_finRange i)
  rw [hpt, decide_eq_true_eq]

/-! ## Section 3: Flagship Taxonomy Unification Theorem -/

/-- **BGGO 1993 Flagship Theorem 2 (`bggo93_verbose_terse_superterse_taxonomy`):**
Unified five-pillar classification theorem combining:
1. Every `p`-superterse set is `p`-terse (`IsPSuperterse A → IsPTerse A`);
2. No set in `InP` is `p`-terse (`InP A → ¬ IsPTerse A`);
3. Every `p`-selective set is `p`-verbose and non-`p`-terse (`InPSelective A → IsPVerbose A ∧ ¬ IsPTerse A`);
4. Unconditional existence of a `p`-superterse set in linear-exponential time `E`
   (`∃ A, InE A ∧ IsPSuperterse A`);
5. Recursion-theoretic census verbosity of `haltSet` (`2 ^ k - 1` instances solved in `k` adaptive
   r.e. census queries for every `k ≥ 1`). -/
theorem bggo93_verbose_terse_superterse_taxonomy :
    (∀ A : Language, IsPSuperterse A → IsPTerse A) ∧
    (∀ A : Language, InP A → ¬ IsPTerse A) ∧
    (∀ A : Language, InPSelective A → IsPVerbose A ∧ ¬ IsPTerse A) ∧
    (∃ A : Language, InE A ∧ IsPSuperterse A) ∧
    (∀ (k : Nat), 1 ≤ k → ∀ xs : Fin (2 ^ k - 1) → Word,
      letI := Classical.propDecidable
      let q : Nat → Bool := fun m => decide (censusPred haltSet xs m)
      (censusSearchTrace q k).1.length = k ∧
      censusBinSearch q k = censusCount haltSet xs ∧
      ∃ T : Nat,
        (List.finRange (2 ^ k - 1)).countP (fun i => haltStep T (xs i)) = censusBinSearch q k ∧
        ∀ i : Fin (2 ^ k - 1), haltStep T (xs i) = true ↔ haltSet (xs i)) := by
  refine ⟨fun _ h => h.isPTerse, fun _ => bggo93_inP_implies_not_pTerse,
    fun _ hS => ⟨bggo93_pSelective_implies_pVerbose hS, bggo93_pSelective_implies_not_pTerse hS⟩,
    bggo93_exists_pSuperterse_in_E, fun k hk xs => ?_⟩
  classical
  obtain ⟨_, hlen, hbin, ⟨T, hTcnt⟩, hTdec⟩ := bggo93_haltSet_census_verbose hk xs
  exact ⟨hlen, hbin, T, hTcnt, hTdec T hTcnt⟩

/-! ## Section 4: Exact Sharpness Bounds & Executable `decide` Witnesses -/

/-- Constant `Val` listing all `2 ^ n` binary membership vectors of length `n`. -/
def allVecsVal (n : Nat) : Val :=
  listToVal ((List.range (2 ^ n)).map (fun u => vecToVal n (natToVec n u)))

/-- **Sharpness Bound 1 (`2 ^ n - 1` vs `2 ^ n` Tightness):**
For **every** arity `n` and **every** language `A` (even undecidable, and in particular for
`superterseE` and `CNF_SAT`), `IsPBoundedEnum n (2 ^ n) A` holds unconditionally via the constant
oracle-free program `OracleProg.constVal (allVecsVal n)`. Hence the `2 ^ n - 1` threshold in
`bggo93_sat_enum_implies_inP` and `superterseE_not_boundedEnum` is sharp to a single vector. -/
theorem bggo93_trivial_two_pow_enum (n : Nat) (A : Language) :
    IsPBoundedEnum n (2 ^ n) A := by
  let vAll := allVecsVal n
  let E : OracleProg := OracleProg.constVal vAll
  let B : PolyBound := PolyBound.const (constValSteps vAll)
  refine ⟨E, B, OracleProg.constVal_oracleFree vAll, fun xs => ?_⟩
  have hev := EvalTo.constVal (X := none) (ans := []) (env := [tupleToVal n xs]) vAll
    (B.eval (tupleLen n xs)) (PolyBound.le_const _ _)
  refine ⟨_, hev, ?_, ?_⟩
  · simp [vAll, allVecsVal, valToVecList, valToList_listToVal]
  · let u := vecToNat n (fun i => A (xs i))
    have huLt : u < 2 ^ n := vecToNat_lt n _
    simp only [vAll, allVecsVal, valToVecList, valToList_listToVal, List.mem_map]
    refine ⟨vecToVal n (natToVec n u), ⟨u, List.mem_range.mpr huLt, rfl⟩, ?_⟩
    rw [valToVec_vecToVal]
    exact natToVec_vecToNat n (fun i => A (xs i))

/-- Helper program extracting `(valToWord (fst (var vIdx))).getD 0 false` as a `.bit` value. -/
def extractHeadBitProg (vIdx : Nat) : OracleProg :=
  .letIn (.fst (.var vIdx))
    (.cond (.isPair (.var 0)) (.eqVal (.fst (.var 0)) (.bit true)) (.bit false))

/-- `extractHeadBitProg` is syntactically oracle-free. -/
theorem extractHeadBitProg_oracleFree (vIdx : Nat) : (extractHeadBitProg vIdx).OracleFree := by
  simp [extractHeadBitProg, OracleProg.OracleFree]

private theorem evalB_extractHeadBitProg {env : List Val} (vIdx : Nat) (v : Val)
    (hv : env.getD vIdx .nil = v) :
    EvalB env (extractHeadBitProg vIdx)
      (.bit (match valToList v with | e :: _ => valToVec 1 e ⟨0, by decide⟩ | [] => false))
      (8 * v.size + 20) := by
  have hfst := EvalB.unOp (op := .fst) (EvalB.var hv)
  let e := UnOp.fst.apply v
  have heSz : e.size ≤ v.size := by
    cases v with
    | nil => simp [e, UnOp.apply, Val.size]
    | bit _ => simp [e, UnOp.apply, Val.size]
    | pair a b => simp [e, UnOp.apply, Val.size]; omega
  let env1 := e :: env
  have hisP := EvalB.unOp (op := .isPair) (EvalB.var (env := env1) (i := 0) (v := e) rfl)
  have hSpec : ∀ u : Val,
      (match u with | .pair (.bit true) _ => true | _ => false) =
        valToVec 1 u ⟨0, by decide⟩ := by
    intro u; cases u with
    | nil => rfl
    | bit _ => rfl
    | pair a b => cases a with
      | nil => rfl
      | pair _ _ => rfl
      | bit flag => cases flag <;> rfl
  have hbr : EvalB env1 (.cond (.isPair (.var 0)) (.eqVal (.fst (.var 0)) (.bit true)) (.bit false))
      (.bit (match valToList v with | u :: _ => valToVec 1 u ⟨0, by decide⟩ | [] => false))
      (5 * v.size + 12) := by
    cases v with
    | nil =>
      exact (EvalB.condF (t := .eqVal (.fst (.var 0)) (.bit true)) hisP
        (by simp [e, UnOp.apply, Val.isTrue_bit]) (EvalB.bit (b := false))).cast
        (by simp [valToList]) (by simp [e, UnOp.apply, Val.size])
    | bit _ =>
      exact (EvalB.condF (t := .eqVal (.fst (.var 0)) (.bit true)) hisP
        (by simp [e, UnOp.apply, Val.isTrue_bit]) (EvalB.bit (b := false))).cast
        (by simp [valToList]) (by simp [e, UnOp.apply, Val.size])
    | pair u rest =>
      have heu : e = u := rfl
      cases u with
      | nil =>
        exact (EvalB.condF (t := .eqVal (.fst (.var 0)) (.bit true)) hisP
          (by simp [heu, UnOp.apply, Val.isTrue_bit]) (EvalB.bit (b := false))).cast
          (by simp [valToList, valToVec, valToWord]) (by simp [heu, UnOp.apply, Val.size])
      | bit _ =>
        exact (EvalB.condF (t := .eqVal (.fst (.var 0)) (.bit true)) hisP
          (by simp [heu, UnOp.apply, Val.isTrue_bit]) (EvalB.bit (b := false))).cast
          (by simp [valToList, valToVec, valToWord]) (by simp [heu, UnOp.apply, Val.size])
      | pair a b =>
        have hfst2 := EvalB.unOp (op := .fst) (EvalB.var (env := env1) (i := 0) (v := e) rfl)
        have heq := EvalB.binOp (op := .eqVal) hfst2 (EvalB.bit (b := true))
        have haSz : a.size ≤ (Val.pair (Val.pair a b) rest).size := by simp [Val.size]; omega
        have hValEq : BinOp.apply .eqVal (UnOp.fst.apply e) (.bit true) =
            .bit (valToVec 1 (Val.pair a b) ⟨0, by decide⟩) := by
          rw [← hSpec (Val.pair a b)]
          cases a with
          | nil => rfl
          | pair _ _ => rfl
          | bit flag => cases flag <;> rfl
        exact (EvalB.condT (fBr := .bit false) hisP
          (by simp [heu, UnOp.apply, Val.isTrue_bit]) heq).cast
          (by simp only [valToList, hValEq])
          (by simp only [heu, UnOp.apply, BinOp.apply, Val.size] at heSz ⊢; omega)
  exact (EvalB.letIn hfst hbr).mono (by dsimp only [e] at heSz; omega)

/-- **Sharpness Bound 2 (`n = 1` / `0`-Query Tightness):**
`(1, 1)`-bounded polynomial-time enumeration characterizes `InP` identically:
`IsPBoundedEnum 1 1 A ↔ InP A`. -/
theorem bggo93_one_enum_iff_inP (A : Language) :
    IsPBoundedEnum 1 1 A ↔ InP A := by
  constructor
  · rintro ⟨E, B, hof_E, hE⟩
    let p : OracleProg :=
      .letIn (.pair (.var 0) .nil)
        (.letIn (.snd (.sim (OracleProg.constNat (encodeProg E)) (.var 0) .nil
            (OracleProg.polyEvalProg B (.valSize (.var 0)))))
          (extractHeadBitProg 0))
    have hof_p : p.OracleFree := by
      simp only [p, OracleProg.OracleFree, OracleProg.constNat_oracleFree,
        extractHeadBitProg_oracleFree]
      exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial, trivial,
        OracleProg.polyEvalProg_oracleFree _ trivial⟩, trivial⟩
    let Bsz : PolyBound := PolyBound.linear 4
    let Bsim : PolyBound := (B.comp Bsz).add ((polyEvalValSizeBound B).comp Bsz)
    let cE := constValSteps (natToVal (encodeProg E))
    let Btot : PolyBound := (PolyBound.scale 20 Bsim).add (PolyBound.linear (cE + 100))
    refine ⟨p, Btot, hof_p, fun x => ?_⟩
    let xs : Fin 1 → Word := fun _ => x
    have htupEq : tupleToVal 1 xs = Val.pair (wordToVal x) .nil := by
      simp [tupleToVal, List.finRange, listToVal, xs]
    have htupLen : tupleLen 1 xs = x.length := by simp [tupleLen, List.finRange, xs]
    obtain ⟨res, hEres, hElen, hEmem⟩ := hE xs
    rw [htupEq, htupLen] at hEres
    let T : Val := Val.pair (wordToVal x) .nil
    have hTsz : T.size = 2 * x.length + 3 := by simp [T, Val.size, size_wordToVal]; omega
    have hTleBsz : T.size ≤ Bsz.eval x.length := by
      simp only [Bsz, PolyBound.linear, PolyBound.eval, Nat.pow_one]; omega
    have hEresSz : evalCore none [] [T] E (B.eval T.size) = some res :=
      evalCore_mono_le hEres (B.mono (by omega))
    have hrSz : res.val.size ≤ B.eval T.size :=
      le_trans (evalCore_size_le_steps hEresSz) (evalCore_steps_bounds hEresSz).2
    have hB_le : B.eval T.size ≤ Bsim.eval x.length :=
      le_trans (le_trans (B.mono hTleBsz) (PolyBound.comp_le B Bsz x.length))
        (le_trans (Nat.le_add_right _ _) (PolyBound.add_le _ _ x.length))
    have hPE_le : (polyEvalValSizeBound B).eval T.size ≤ Bsim.eval x.length :=
      le_trans (le_trans ((polyEvalValSizeBound B).mono hTleBsz)
        (PolyBound.comp_le (polyEvalValSizeBound B) Bsz x.length))
        (le_trans (Nat.le_add_left _ _) (PolyBound.add_le _ _ x.length))
    let env0 := [wordToVal x]
    have hmkT := (EvalB.pair (EvalB.var (env := env0) (i := 0) (v := wordToVal x) rfl) EvalB.nil)
    let env1 := T :: env0
    obtain ⟨sPE, hsPE, hPEev⟩ := evalTo_polyEval_valSize (X := none) (ans := []) B T env0
    have hvarT : EvalTo none [] env1 (.var 0) T (1 + T.size) 0 [] :=
      EvalTo.var (idx := 0) (env := env1)
    have hsim := evalTo_snd_sim (a := T) (EvalTo.constNat (encodeProg E)) hvarT hPEev
    dsimp only at hsim; rw [decodeProg_encodeProg] at hsim; dsimp only at hsim
    rw [hEresSz] at hsim; dsimp only at hsim
    have hsimB : EvalB env1
        (.snd (.sim (OracleProg.constNat (encodeProg E)) (.var 0) .nil
          (OracleProg.polyEvalProg B (.valSize (.var 0)))))
        res.val (1 + (1 + (cE + (1 + T.size) + 1 + sPE) + B.eval T.size + 2) + res.val.size) :=
      ⟨_, le_refl _, hsim⟩
    let env2 := res.val :: env1
    have hext := evalB_extractHeadBitProg (env := env2) 0 res.val rfl
    have hAll : EvalB env0 p
        (.bit (match valToList res.val with | e :: _ => valToVec 1 e ⟨0, by decide⟩ | [] => false))
        (Btot.eval x.length) := by
      refine (EvalB.letIn hmkT (EvalB.letIn hsimB hext)).mono ?_
      have hsc := PolyBound.scale_eval 20 Bsim x.length
      have hadd := PolyBound.add_le (PolyBound.scale 20 Bsim) (PolyBound.linear (cE + 100)) x.length
      have hlin : (cE + 100) * (x.length + 1) + (cE + 100) =
          (PolyBound.linear (cE + 100)).eval x.length := by
        simp [PolyBound.linear, PolyBound.eval]
      have hlinGe : 10 * x.length + cE + 60 ≤ (PolyBound.linear (cE + 100)).eval x.length := by
        rw [← hlin]; nlinarith
      simp only [size_wordToVal, Val.size] at hTsz ⊢
      dsimp only [Btot]; omega
    obtain ⟨s, hs, hev⟩ := hAll
    refine ⟨_, hev (Btot.eval x.length) hs, ?_⟩
    simp only [Val.isTrue_bit]
    cases hl : valToList res.val with
    | nil =>
      simp [valToVecList, hl] at hEmem
    | cons e rest =>
      have hrest : rest = [] := by
        simp only [valToVecList, hl, List.map_cons, List.length_cons, List.length_map] at hElen
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hrest
      simp only [valToVecList, hl, List.map_cons, List.map_nil, List.mem_singleton] at hEmem
      have h0 := congrFun hEmem ⟨0, by decide⟩
      simpa [xs] using h0.symm
  · rintro ⟨p, B, hof_p, hp⟩
    let E : OracleProg :=
      .letIn (.fst (.var 0))
        (.letIn (.snd (.sim (OracleProg.constNat (encodeProg p)) (.var 0) .nil
            (OracleProg.polyEvalProg B (.valSize (.var 0)))))
          (.pair (.pair (.cond (.var 0) (.bit true) (.bit false)) .nil) .nil))
    have hof_E : E.OracleFree := by
      simp only [E, OracleProg.OracleFree, OracleProg.constNat_oracleFree]
      exact ⟨trivial, ⟨trivial, trivial, trivial,
        OracleProg.polyEvalProg_oracleFree _ trivial⟩, ⟨⟨⟨trivial, trivial, trivial⟩, trivial⟩, trivial⟩⟩
    let Bsz : PolyBound := PolyBound.linear 4
    let Bsim : PolyBound := (B.comp Bsz).add ((polyEvalValSizeBound B).comp Bsz)
    let cP := constValSteps (natToVal (encodeProg p))
    let Btot : PolyBound := (PolyBound.scale 10 Bsim).add (PolyBound.linear (cP + 100))
    refine ⟨E, Btot, hof_E, fun xs => ?_⟩
    let x := xs ⟨0, by decide⟩
    have htupEq : tupleToVal 1 xs = Val.pair (wordToVal x) .nil := by
      simp [tupleToVal, List.finRange, listToVal, x]
    have htupLen : tupleLen 1 xs = x.length := by simp [tupleLen, List.finRange, x]
    obtain ⟨res, hres, hresB⟩ := hp x
    have hxSz : (wordToVal x).size = 2 * x.length + 1 := size_wordToVal x
    have hxLeBsz : (wordToVal x).size ≤ Bsz.eval x.length := by
      simp only [Bsz, PolyBound.linear, PolyBound.eval, Nat.pow_one]; omega
    have hresSz : evalCore none [] [wordToVal x] p (B.eval (wordToVal x).size) = some res :=
      evalCore_mono_le hres (B.mono (by omega))
    have hrSz : res.val.size ≤ B.eval (wordToVal x).size :=
      le_trans (evalCore_size_le_steps hresSz) (evalCore_steps_bounds hresSz).2
    have hB_le : B.eval (wordToVal x).size ≤ Bsim.eval x.length :=
      le_trans (le_trans (B.mono hxLeBsz) (PolyBound.comp_le B Bsz x.length))
        (le_trans (Nat.le_add_right _ _) (PolyBound.add_le _ _ x.length))
    have hPE_le : (polyEvalValSizeBound B).eval (wordToVal x).size ≤ Bsim.eval x.length :=
      le_trans (le_trans ((polyEvalValSizeBound B).mono hxLeBsz)
        (PolyBound.comp_le (polyEvalValSizeBound B) Bsz x.length))
        (le_trans (Nat.le_add_left _ _) (PolyBound.add_le _ _ x.length))
    let env0 := [tupleToVal 1 xs]
    have hfst := (EvalB.unOp (op := .fst) (EvalB.var (env := env0) (i := 0)
      (v := tupleToVal 1 xs) rfl)).cast (v₂ := wordToVal x) (by rw [htupEq]; rfl) (le_refl _)
    let env1 := wordToVal x :: env0
    obtain ⟨sPE, hsPE, hPEev⟩ := evalTo_polyEval_valSize (X := none) (ans := []) B (wordToVal x) env0
    have hvarX : EvalTo none [] env1 (.var 0) (wordToVal x) (1 + (wordToVal x).size) 0 [] :=
      EvalTo.var (idx := 0) (env := env1)
    have hsim := evalTo_snd_sim (a := wordToVal x) (EvalTo.constNat (encodeProg p)) hvarX hPEev
    dsimp only at hsim; rw [decodeProg_encodeProg] at hsim; dsimp only at hsim
    rw [hresSz] at hsim; dsimp only at hsim
    have hsimB : EvalB env1
        (.snd (.sim (OracleProg.constNat (encodeProg p)) (.var 0) .nil
          (OracleProg.polyEvalProg B (.valSize (.var 0)))))
        res.val
        (1 + (1 + (cP + (1 + (wordToVal x).size) + 1 + sPE) + B.eval (wordToVal x).size + 2) +
          res.val.size) :=
      ⟨_, le_refl _, hsim⟩
    let env2 := res.val :: env1
    have hnorm : EvalB env2 (.cond (.var 0) (.bit true) (.bit false)) (.bit (A x))
        (2 + res.val.size + 1) := by
      have hv0 := EvalB.var (env := env2) (i := 0) (v := res.val) rfl
      cases hb : res.val.isTrue with
      | true =>
        have hAx : A x = true := by rw [← hresB, hb]
        rw [hAx]
        exact (EvalB.condT (fBr := .bit false) hv0 hb (EvalB.bit (b := true))).mono (by omega)
      | false =>
        have hAx : A x = false := by rw [← hresB, hb]
        rw [hAx]
        exact (EvalB.condF (t := .bit true) hv0 hb (EvalB.bit (b := false))).mono (by omega)
    have hwrap := EvalB.pair (EvalB.pair hnorm EvalB.nil) EvalB.nil
    have hAll : EvalB env0 E (Val.pair (Val.pair (.bit (A x)) .nil) .nil) (Btot.eval x.length) := by
      refine (EvalB.letIn hfst (EvalB.letIn hsimB hwrap)).mono ?_
      have hsc := PolyBound.scale_eval 10 Bsim x.length
      have hadd := PolyBound.add_le (PolyBound.scale 10 Bsim) (PolyBound.linear (cP + 100)) x.length
      have hlin : (cP + 100) * (x.length + 1) + (cP + 100) =
          (PolyBound.linear (cP + 100)).eval x.length := by
        simp [PolyBound.linear, PolyBound.eval]
      have hlinGe : 10 * x.length + cP + 60 ≤ (PolyBound.linear (cP + 100)).eval x.length := by
        rw [← hlin]; nlinarith
      have hTupSz : (tupleToVal 1 xs).size = 2 * x.length + 3 := by
        rw [htupEq]; simp [Val.size, hxSz]; omega
      have hFstEq : UnOp.fst.apply (tupleToVal 1 xs) = wordToVal x := by
        rw [htupEq]; rfl
      rw [hTupSz, hFstEq]
      simp only [Val.size]
      dsimp only [Btot]; omega
    obtain ⟨s, hs, hev⟩ := hAll
    rw [htupLen]
    refine ⟨_, hev (Btot.eval x.length) hs, ?_, ?_⟩
    · simp [valToVecList, valToList]
    · simp only [valToVecList, valToList, List.map_cons, List.map_nil, List.mem_singleton]
      funext i
      have hi : i = ⟨0, by decide⟩ := Subsingleton.elim i ⟨0, by decide⟩
      subst hi
      simp [valToVec, valToWord, x]

/-- Concrete `n = 2` (`4`-formula) CNF frontier with unique satisfiable formula at index `2`
(`0b10`) for executable OR-compression verification. -/
def witnessFrontierN2 : List CNF :=
  [ [[]],
    [[⟨0, true⟩], [⟨0, false⟩]],
    [[⟨0, true⟩]],
    [[⟨0, true⟩], [⟨0, false⟩]] ]

/-- **Executable `decide` Witness 1 (`n = 2` OR-Compression Pruning):**
On the 4-formula frontier `witnessFrontierN2`, the 2 bit-indexed disjunctions `(orDisjBit 0,
orDisjBit 1)` evaluate to `(false, true)` (code `2`); given any 2-vector list `[2, 0]`,
`firstMissing 4 [2, 0] = 1` selects a safe formula to drop, shrinking the frontier to length `3`
while preserving satisfiability identically. -/
theorem bggo93_witness_n2_or_compression :
    witnessFrontierN2.length = 4 ∧
    decide (CNF.orDisjBit 0 witnessFrontierN2).sat = false ∧
    decide (CNF.orDisjBit 1 witnessFrontierN2).sat = true ∧
    firstMissing 4 [2, 0] = 1 ∧
    (witnessFrontierN2.eraseIdx 1).length = 3 ∧
    (witnessFrontierN2.eraseIdx 1).any (fun φ => decide φ.sat) =
      witnessFrontierN2.any (fun φ => decide φ.sat) := by
  decide

/-- Concrete `n = 3` (`8`-formula) CNF frontier with unique satisfiable formula at index `5`
(`0b101`) for executable OR-compression verification. -/
def witnessFrontierN3 : List CNF :=
  [ [[]],
    [[⟨0, true⟩], [⟨0, false⟩]],
    [[]],
    [[⟨0, true⟩], [⟨0, false⟩]],
    [[]],
    [[⟨0, true⟩]],
    [[]],
    [[⟨0, true⟩], [⟨0, false⟩]] ]

/-- **Executable `decide` Witness 2 (`n = 3` OR-Compression Pruning):**
On the 8-formula frontier `witnessFrontierN3`, the 3 bit-indexed disjunctions evaluate to
`(true, false, true)` (code `5`); given a 4-vector list `[5, 0, 2, 7]`, `firstMissing 8` drops
index `1`, shrinking the frontier from `8` to `7` while preserving satisfiability identically. -/
theorem bggo93_witness_n3_or_compression :
    witnessFrontierN3.length = 8 ∧
    decide (CNF.orDisjBit 0 witnessFrontierN3).sat = true ∧
    decide (CNF.orDisjBit 1 witnessFrontierN3).sat = false ∧
    decide (CNF.orDisjBit 2 witnessFrontierN3).sat = true ∧
    firstMissing 8 [5, 0, 2, 7] = 1 ∧
    (witnessFrontierN3.eraseIdx 1).length = 7 ∧
    (witnessFrontierN3.eraseIdx 1).any (fun φ => decide φ.sat) =
      witnessFrontierN3.any (fun φ => decide φ.sat) := by
  decide

/-- Concrete 5-word `p`-selective instance (`A w := decide (w.length ≤ 2)`, selector choosing the
shorter word) for executable `pivotSort` + `cutSearchIter` verbosity verification. -/
def witnessSelectiveLang (w : Word) : Bool := decide (w.length ≤ 2)

/-- Concrete selector witnessing `p`-selectivity of `witnessSelectiveLang`. -/
def witnessSelector (x y : Word) : Bool := decide (x.length ≤ y.length)

/-- Concrete 5-element indexed word list for `pivotSort` binary-search verification. -/
def witnessFiveItems : List (Nat × Word) :=
  [ (0, [true, false, true, false]),
    (1, [true]),
    (2, [false, true, false]),
    (3, []),
    (4, [true, false]) ]

/-- **Executable `decide` Witness 3 (`selSort` + `cutSearchIter` `p`-Verbosity):**
On 5 words, `Nat.clog 2 (5 + 1) = 3` adaptive queries to `witnessSelectiveLang` over the
`selSort witnessSelector`-ordered list locate exact membership cut `3`, classifying all 5 words
without error. -/
theorem bggo93_witness_selSort_verbose :
    let sorted := selSort witnessSelector witnessFiveItems
    let cut := (cutSearchIter witnessSelectiveLang sorted (Nat.clog 2 (5 + 1)) (0, 5)).1
    Nat.clog 2 (5 + 1) = 3 ∧
    sorted.length = 5 ∧
    cut = 3 ∧
    (List.finRange 5).all (fun i =>
      decide (i.val < cut) == witnessSelectiveLang (sorted.getD i.val (0, [])).2) = true := by
  decide

/-- **Executable `decide` Witness 4 (`k = 3`, `7`-Input Census Binary Search):**
For every cardinality `c ∈ {0, 1, …, 7}`, `censusBinSearch (fun m => decide (m ≤ c)) 3` makes
exactly `3` adaptive queries and returns `c` identically. -/
theorem bggo93_witness_census_k3 :
    (List.range 8).all (fun c =>
      let q : Nat → Bool := fun m => decide (m ≤ c)
      decide ((censusSearchTrace q 3).1.length = 3) &&
      decide (censusBinSearch q 3 = c)) = true := by
  decide

end PNP.BGGO93TerseVsSuperterseAndSharpnessTheorem
