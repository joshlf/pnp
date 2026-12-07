/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.KS85CircuitAdviceAndLowHierarchyCore

/-!
# Ko–Schöning (1985): Circuit-Size Complexity and the Low Hierarchy in NP

This module proves the core lowness theorems of Ker-I Ko and Uwe Schöning (1985),
*"On Circuit-Size Complexity and the Low Hierarchy in NP"*, *SIAM Journal on Computing*
**14**(1):41–51 (`doi:10.1137/0214003`), over the concrete clocked oracle-word program model
developed in `PNP.KS85CircuitAdviceAndLowHierarchyCore`:

1. **Prenex normal forms & inlined-oracle `P`-time combinators:** Exact `Σ_2^{P, O}` and
   `Σ_3^{P, O}` quantifier normal forms and a reusable `inP_inlineOracle_withCtx` engine.
2. **Flagship Theorem 1 (`ks85_np_inter_ppoly_subset_low3`):** `NP ∩ P/poly ⊆ L_3`
   (`Σ_3^{P, A} = Σ_3^P`) via constructive 3-alternation circuit-table verification.
3. **Flagship Theorem 2 (`ks85_self_reducible_np_ppoly_subset_low2` & Karp–Lipton corollary):**
   Every downward self-reducible language in `NP ∩ P/poly` (including `CNF-SAT`) lies in `L_2`
   (`Σ_2^{P, A} = Σ_2^P`), yielding `SAT ∈ P/poly ⇒ PH = Σ_2^P = Π_2^P`.
4. **Flagship Theorem 3 (`ks85_sparse_np_subset_low2`, `ks85_apt_np_subset_low2`,
   `ks85_plog_np_subset_low2`, `ks85_sat_in_plog_implies_p_eq_np`):**
   `NP ∩ SPARSE ⊆ L_2`, `NP ∩ TALLY ⊆ L_2`, `NP ∩ APT ⊆ L_2`, `NP ∩ P/log ⊆ L_2 ⊆ L_3`,
   and `CNF-SAT ∈ P/log (prefix) ⇒ P = NP`.
-/

namespace PNP.KS85

/-! ## Section 1: Clocked `WordProg` Combinators and `Σ_2^P` / `Σ_3^P` Prenex Normal Forms -/

/-- A polynomial-time computable word-to-word map witnessed by an oracle-free `WordProg`. -/
def InFP (f : Word → Word) : Prop :=
  ∃ (prog : WordProg) (bound : PolyBound),
    (∀ u : Word, (evalProg emptyOracle [] [] u prog.1).steps ≤ bound.eval u.length) ∧
    (∀ u : Word, (evalProg emptyOracle [] [] u prog.1).val = f u)

/-- Every `InFP` map has output length bounded by its polynomial clock. -/
theorem InFP.length_le {f : Word → Word} (hf : InFP f) :
    ∃ bound : PolyBound, ∀ u : Word, (f u).length ≤ bound.eval u.length := by
  obtain ⟨prog, bound, hst, hval⟩ := hf
  exact ⟨bound, fun u => by
    rw [← hval u]
    exact Nat.le_trans (evalProg_invariants emptyOracle [] [] u prog.1).2.1 (hst u)⟩

/-- Identity map is in `FP`. -/
theorem inFP_id : InFP (fun u => u) :=
  ⟨⟨.input, rfl⟩, PolyBound.lin.add (PolyBound.const 1), fun u => by
    simp only [evalProg]
    have h := PolyBound.lin.le_add (PolyBound.const 1) u.length
    simp only [PolyBound.eval_lin, PolyBound.eval_const] at h; omega, fun _ => rfl⟩

/-- `fstWord` is in `FP`. -/
theorem inFP_fst {f : Word → Word} (hf : InFP f) : InFP (fun u => fstWord (f u)) := by
  obtain ⟨p, b, hs, hv⟩ := hf
  refine ⟨⟨.fst p.1, p.2⟩, b.add (PolyBound.const 1), fun u => ?_, fun u => by simp [evalProg, hv]⟩
  simp only [evalProg]
  have h := b.le_add (PolyBound.const 1) u.length; simp only [PolyBound.eval_const] at h
  have := hs u; omega

/-- `sndWord` is in `FP`. -/
theorem inFP_snd {f : Word → Word} (hf : InFP f) : InFP (fun u => sndWord (f u)) := by
  obtain ⟨p, b, hs, hv⟩ := hf
  refine ⟨⟨.snd p.1, p.2⟩, b.add (PolyBound.const 1), fun u => ?_, fun u => by simp [evalProg, hv]⟩
  simp only [evalProg]
  have h := b.le_add (PolyBound.const 1) u.length; simp only [PolyBound.eval_const] at h
  have := hs u; omega

/-- Pairing two `FP` maps stays in `FP`. -/
theorem inFP_pair {f g : Word → Word} (hf : InFP f) (hg : InFP g) :
    InFP (fun u => pairWord (f u) (g u)) := by
  obtain ⟨pf, bf, hsf, hvf⟩ := hf; obtain ⟨pg, bg, hsg, hvg⟩ := hg
  refine ⟨⟨.pair pf.1 pg.1, by simp [OracleWordProg.IsOracleFree, pf.2, pg.2]⟩,
    ((bf.mul (PolyBound.const 2)).add bg).add (PolyBound.const 3), fun u => ?_,
    fun u => by simp [evalProg, hvf, hvg]⟩
  simp only [evalProg]
  have h1 := (bf.mul (PolyBound.const 2)).le_add bg u.length
  have h2 := ((bf.mul (PolyBound.const 2)).add bg).le_add (PolyBound.const 3) u.length
  rw [← PolyBound.eval_mul] at h1; simp only [PolyBound.eval_const] at h1 h2
  have := hsf u; have := hsg u; omega

/-- Triple pairing of three `FP` maps stays in `FP`. -/
theorem inFP_pair3 {f g h : Word → Word} (hf : InFP f) (hg : InFP g) (hh : InFP h) :
    InFP (fun u => pair3 (f u) (g u) (h u)) :=
  inFP_pair hf (inFP_pair hg hh)

/-- Composing a `P` language with an `FP` map yields a `P` language. -/
theorem inP_comp_inFP {L : Lang} {f : Word → Word} (hL : InP L) (hf : InFP f) :
    InP (fun u => L (f u)) := by
  obtain ⟨pf, bf, hsf, hvf⟩ := hf
  exact inPOracle_of_manyOne ⟨pf, bf, hsf, fun u => by rw [hvf u]⟩ hL

/-- Composing an `InPOracle O` language with an `FP` map yields an `InPOracle O` language. -/
theorem inPOracle_comp_inFP {O : Oracle} {L : Lang} {f : Word → Word}
    (hL : InPOracle O L) (hf : InFP f) : InPOracle O (fun u => L (f u)) := by
  obtain ⟨pf, bf, hsf, hvf⟩ := hf
  exact inPOracle_of_manyOne ⟨pf, bf, hsf, fun u => by rw [hvf u]⟩ hL

/-- Boolean implication `P u → Q u` preserves `InP`. -/
theorem inP_imp {P Q : Lang} (hP : InP P) (hQ : InP Q) :
    InP (fun u => (!P u) || Q u) :=
  inPOracle_or (inPOracle_compLang hP) hQ

/-- Boolean bi-implication `(P u == Q u)` preserves `InP`. -/
theorem inP_beq {P Q : Lang} (hP : InP P) (hQ : InP Q) :
    InP (fun u => decide (P u = Q u)) := by
  have heq : (fun u => decide (P u = Q u)) =
      (fun u => ((!P u) || Q u) && ((!Q u) || P u)) := by
    funext u; cases P u <;> cases Q u <;> rfl
  rw [heq]; exact inPOracle_and (inP_imp hP hQ) (inP_imp hQ hP)

/-- Polynomial length comparison `|(f u)| ≤ p(|g u|)` is in `P`. -/
theorem inP_lenLe {f g : Word → Word} (p : PolyBound) (hf : InFP f) (hg : InFP g) :
    InP (fun u => decide ((f u).length ≤ p.eval (g u).length)) := by
  obtain ⟨pf, bf, hsf, hvf⟩ := hf; obtain ⟨pg, bg, hsg, hvg⟩ := hg
  refine ⟨.lenLePoly p pf.1 pg.1, (bf.add bg).add (PolyBound.const 1), fun O' u => ?_, fun u => ?_⟩
  · have h1 := (evalProg_oracleFree O' emptyOracle [] [] u pf.1 pf.2).2
    have h2 := (evalProg_oracleFree O' emptyOracle [] [] u pg.1 pg.2).2
    simp only [evalProg, h1, h2]
    have ha1 := bf.le_add bg u.length
    have ha2 := (bf.add bg).le_add (PolyBound.const 1) u.length
    simp only [PolyBound.eval_const] at ha2
    have := hsf u; have := hsg u; omega
  · simp [evalProg, hvf u, hvg u]

/-- Direct circuit-table evaluation `evalCircuitTableWord (f u) (g u)` is in `P`. -/
theorem inP_evalCircTbl {f g : Word → Word} (hf : InFP f) (hg : InFP g) :
    InP (fun u => evalCircuitTableWord (f u) (g u)) := by
  obtain ⟨pf, bf, hsf, hvf⟩ := hf; obtain ⟨pg, bg, hsg, hvg⟩ := hg
  refine ⟨.evalCircTbl pf.1 pg.1, (bf.add bg).add (PolyBound.const 1), fun O' u => ?_, fun u => ?_⟩
  · have h1 := (evalProg_oracleFree O' emptyOracle [] [] u pf.1 pf.2).2
    have h2 := (evalProg_oracleFree O' emptyOracle [] [] u pg.1 pg.2).2
    simp only [evalProg, h1, h2]
    have ha1 := bf.le_add bg u.length
    have ha2 := (bf.add bg).le_add (PolyBound.const 1) u.length
    simp only [PolyBound.eval_const] at ha2
    have := hsf u; have := hsg u; omega
  · simp [evalProg, hvf u, hvg u]

/-- Universal check `(unpackList (f u)).all (fun e => P (pairWord (g u) e))` is in `P`. -/
theorem inP_listAll_withParam {f g : Word → Word} {P : Lang}
    (hf : InFP f) (hg : InFP g) (hP : InP P) :
    InP (fun u => (unpackList (f u)).all (fun e => P (pairWord (g u) e))) := by
  obtain ⟨pf, bf, hsf, hvf⟩ := hf; obtain ⟨pg, bg, hsg, hvg⟩ := hg
  obtain ⟨pP, bP, hsP, hdP⟩ := hP
  let pPcl := toClosedOracleFree pP
  let body : OracleWordProg := .withInput (.pair (.ctxAt 0) (.var 0)) pPcl.1
  let prog : OracleWordProg := .withCtx pg.1 (.listAll (liftCtx 0 pf.1) body)
  have hprogFree : prog.IsOracleFree = true := by
    have hlf : (liftCtx 0 pf.1).IsOracleFree = true := by
      have : ∀ (d : Nat) (q : OracleWordProg), (liftCtx d q).IsOracleFree = q.IsOracleFree := by
        intro d q; induction q generalizing d <;> simp_all [liftCtx, OracleWordProg.IsOracleFree]
      rw [this 0 pf.1, pf.2]
    simp [prog, body, OracleWordProg.IsOracleFree, pg.2, hlf, pPcl.2]
  let pairB : PolyBound := ((bg.mul (PolyBound.const 2)).add bf).add (PolyBound.const 2)
  let bEl : PolyBound :=
    (((bP.comp pairB).mul (PolyBound.const 4)).add (bg.mul (PolyBound.const 2))).add bf |>.add
      (PolyBound.const 16)
  let totalB : PolyBound := ((bf.mul bEl).add (bf.add bg)).add (PolyBound.const 10)
  refine ⟨prog, totalB, fun O' u => ?_, fun u => ?_⟩
  · rw [(evalProg_oracleFree O' emptyOracle [] [] u prog hprogFree).2]
    have hlift := evalProg_liftCtx emptyOracle (evalProg emptyOracle [] [] u pg.1).val pf.1 [] [] [] u
    simp only [List.nil_append, List.length_nil, hvg u] at hlift
    have hfl : (f u).length ≤ bf.eval u.length := by
      rw [← hvf u]; exact Nat.le_trans (evalProg_invariants emptyOracle [] [] u pf.1).2.1 (hsf u)
    have hgl : (g u).length ≤ bg.eval u.length := by
      rw [← hvg u]; exact Nat.le_trans (evalProg_invariants emptyOracle [] [] u pg.1).2.1 (hsg u)
    have hel : ∀ e ∈ unpackList (f u),
        (evalProg emptyOracle [g u] [e] u body).steps ≤ bEl.eval u.length := by
      intro e he
      have helen : e.length ≤ bf.eval u.length := Nat.le_trans (mem_unpackList_length_le he) hfl
      have hplen : (pairWord (g u) e).length ≤ pairB.eval u.length := by
        rw [pairWord_length]
        have h1 := (bg.mul (PolyBound.const 2)).le_add bf u.length
        have h2 := ((bg.mul (PolyBound.const 2)).add bf).le_add (PolyBound.const 2) u.length
        rw [← PolyBound.eval_mul] at h1; simp only [PolyBound.eval_const] at h1 h2
        dsimp only [pairB]; omega
      simp only [body, evalProg, List.getD_cons_zero]
      have ⟨_, hsc⟩ := evalProg_toClosedOracleFree emptyOracle [g u] (pairWord (g u) e) pP
      have hps : (evalProg emptyOracle [] [] (pairWord (g u) e) pP).steps ≤
          (bP.comp pairB).eval u.length :=
        Nat.le_trans (hsP emptyOracle _) (Nat.le_trans (bP.mono hplen) (bP.le_comp pairB u.length))
      have h1 := ((bP.comp pairB).mul (PolyBound.const 4)).le_add (bg.mul (PolyBound.const 2)) u.length
      have h2 := (((bP.comp pairB).mul (PolyBound.const 4)).add (bg.mul (PolyBound.const 2))).le_add
        bf u.length
      have h3 := ((((bP.comp pairB).mul (PolyBound.const 4)).add
        (bg.mul (PolyBound.const 2))).add bf).le_add (PolyBound.const 16) u.length
      rw [← PolyBound.eval_mul, ← PolyBound.eval_mul] at h1
      simp only [PolyBound.eval_const] at h1 h2 h3
      dsimp only [bEl, pPcl]; omega
    have hfold := evalListFold_steps_le true _ _ (unpackList (f u)) hel
    have hunp : (unpackList (f u)).length ≤ bf.eval u.length :=
      Nat.le_trans (unpackList_length_le _) hfl
    have hmul : (unpackList (f u)).length * bEl.eval u.length ≤ (bf.mul bEl).eval u.length := by
      rw [← PolyBound.eval_mul]; exact Nat.mul_le_mul_right _ hunp
    simp only [prog, evalProg, hvg u, hlift, hvf u]
    have ha1 := (bf.mul bEl).le_add (bf.add bg) u.length
    have ha2 := ((bf.mul bEl).add (bf.add bg)).le_add (PolyBound.const 10) u.length
    have ha3 := bf.le_add bg u.length
    simp only [PolyBound.eval_const] at ha2
    have := hsf u; have := hsg u; dsimp only [totalB]; omega
  · have hlift := evalProg_liftCtx emptyOracle (evalProg emptyOracle [] [] u pg.1).val pf.1 [] [] [] u
    simp only [List.nil_append, List.length_nil, hvg u] at hlift
    simp only [prog, evalProg, hvg u, hlift, hvf u]
    apply Bool.eq_iff_iff.mpr
    rw [evalListFold_true_iff, List.all_eq_true]
    constructor <;> intro h e he
    · have := h e he
      simp only [body, evalProg, List.getD_cons_zero] at this
      rwa [(evalProg_toClosedOracleFree emptyOracle [g u] _ pP).1, hdP] at this
    · simp only [body, evalProg, List.getD_cons_zero]
      rw [(evalProg_toClosedOracleFree emptyOracle [g u] _ pP).1, hdP]
      exact h e he

/-- Existential check `(unpackList (f u)).any (fun e => P (pairWord (g u) e))` is in `P`. -/
theorem inP_listAny_withParam {f g : Word → Word} {P : Lang}
    (hf : InFP f) (hg : InFP g) (hP : InP P) :
    InP (fun u => (unpackList (f u)).any (fun e => P (pairWord (g u) e))) := by
  have heq : (fun u => (unpackList (f u)).any (fun e => P (pairWord (g u) e))) =
      compLang (fun u => (unpackList (f u)).all (fun e => compLang P (pairWord (g u) e))) := by
    funext u
    apply Bool.eq_iff_iff.mpr
    simp only [compLang, Bool.not_eq_true', List.any_eq_true, List.all_eq_false]
    simp [Bool.not_eq_false]
  rw [heq]
  exact inPOracle_compLang (inP_listAll_withParam hf hg (inPOracle_compLang hP))

/-- Exact polynomial-time membership test `inKeys tbl q` (`(unpackList tbl).any (fst · == q)`). -/
def inKeys (tbl q : Word) : Bool :=
  (unpackList tbl).any (fun e => decide (fstWord e = q))

/-- `inKeys (f u) (g u)` is in `P` whenever `f` and `g` are in `FP`. -/
theorem inP_inKeys {f g : Word → Word} (hf : InFP f) (hg : InFP g) :
    InP (fun u => inKeys (f u) (g u)) := by
  have heqP : InP (fun v => decide (fstWord (sndWord v) = fstWord v)) := by
    refine ⟨.eqWord (.fst (.snd .input)) (.fst .input),
      (PolyBound.lin.mul (PolyBound.const 2)).add (PolyBound.const 8), fun _ v => ?_,
      fun v => by simp [evalProg]; rfl⟩
    simp only [evalProg]
    have h1 := (PolyBound.lin.mul (PolyBound.const 2)).le_add (PolyBound.const 8) v.length
    rw [← PolyBound.eval_mul] at h1; simp only [PolyBound.eval_lin, PolyBound.eval_const] at h1
    omega
  simpa [inKeys] using inP_listAny_withParam hf hg heqP

/-- **Master Inlined-Oracle `P`-Time Engine (`inP_inlineOracle_withCtx`):**
Given a uniformly clocked oracle program `pR` (`bR`), an oracle-free context-indexed query
implementation `subAt` agreeing with `evalTbl (tblFn u)` on queries up to `(bR ∘ bArg)(|u|)` in
at most `bSub(|u|)` steps, the inlined predicate `pR^{evalTbl (tblFn u)}(argFn u)` belongs to `P`. -/
theorem inP_inlineOracle_withCtx (pR : OracleWordProg) (bR : PolyBound)
    (hRsteps : ∀ (O' : Oracle) (z : Word), (evalProg O' [] [] z pR).steps ≤ bR.eval z.length)
    (evalTbl : Word → Word → Bool) (subAt : Nat → OracleWordProg)
    (hsubFree : ∀ d, (subAt d).IsOracleFree = true)
    (tblFn argFn : Word → Word) (htblFP : InFP tblFn) (hargFP : InFP argFn)
    (bArg : PolyBound) (hargLen : ∀ u, (argFn u).length ≤ bArg.eval u.length)
    (bSub : PolyBound)
    (hsubSpec : ∀ (u : Word) (pref suf env : List Word) (x' q : Word),
      q.length ≤ (bR.comp bArg).eval u.length →
      (evalProg emptyOracle (pref ++ tblFn u :: suf) (q :: env) x' (subAt pref.length)).val =
        [evalTbl (tblFn u) q] ∧
      (evalProg emptyOracle (pref ++ tblFn u :: suf) (q :: env) x' (subAt pref.length)).steps ≤
        bSub.eval u.length) :
    InP (fun u => wordToBool (evalProg (evalTbl (tblFn u)) [] [] (argFn u) pR).val) := by
  obtain ⟨pTbl, bTbl, hstTbl, hvTbl⟩ := htblFP
  obtain ⟨pArg, bArgProg, hstArg, hvArg⟩ := hargFP
  have hliftFree : (liftCtx 0 pArg.1).IsOracleFree = true := by
    have : ∀ (d : Nat) (q : OracleWordProg), (liftCtx d q).IsOracleFree = q.IsOracleFree := by
      intro d q; induction q generalizing d <;> simp_all [liftCtx, OracleWordProg.IsOracleFree]
    rw [this 0 pArg.1, pArg.2]
  let prog : OracleWordProg :=
    .withCtx pTbl.1 (.withInput (liftCtx 0 pArg.1) (inlineOracleAt subAt 0 pR))
  have hprogFree : prog.IsOracleFree = true := by
    simp [prog, OracleWordProg.IsOracleFree, pTbl.2, hliftFree,
      inlineOracleAt_isOracleFree subAt hsubFree]
  let bInl : PolyBound := (bR.comp bArg).mul (bSub.add (PolyBound.const 2))
  let totalB : PolyBound := ((bTbl.add bArgProg).add bInl).add (PolyBound.const 4)
  refine ⟨prog, totalB, fun O' u => ?_, fun u => ?_⟩
  · rw [(evalProg_oracleFree O' emptyOracle [] [] u prog hprogFree).2]
    have hlift := evalProg_liftCtx emptyOracle (tblFn u) pArg.1 [] [] [] u
    simp only [List.nil_append, List.length_nil] at hlift
    have hRst : (evalProg (evalTbl (tblFn u)) [] [] (argFn u) pR).steps ≤
        (bR.comp bArg).eval u.length :=
      Nat.le_trans (hRsteps _ _) (Nat.le_trans (bR.mono (hargLen u)) (bR.le_comp bArg u.length))
    have ⟨_, hstInl⟩ := evalProg_inlineOracleAt (evalTbl (tblFn u)) subAt (tblFn u)
      ((bR.comp bArg).eval u.length) (bSub.eval u.length) (hsubSpec u) pR [] [] [] (argFn u) hRst
    simp only [List.nil_append, List.length_nil] at hstInl
    have hmul : (evalProg (evalTbl (tblFn u)) [] [] (argFn u) pR).steps * (bSub.eval u.length + 2) ≤
        bInl.eval u.length := by
      dsimp only [bInl]; rw [← PolyBound.eval_mul]
      exact Nat.mul_le_mul hRst (bSub.le_add (PolyBound.const 2) u.length)
    simp only [prog, evalProg, hvTbl u, hlift, hvArg u]
    have ha1 := bTbl.le_add bArgProg u.length
    have ha2 := (bTbl.add bArgProg).le_add bInl u.length
    have ha3 := ((bTbl.add bArgProg).add bInl).le_add (PolyBound.const 4) u.length
    simp only [PolyBound.eval_const] at ha3
    have := hstTbl u; have := hstArg u; dsimp only [totalB]; omega
  · have hlift := evalProg_liftCtx emptyOracle (tblFn u) pArg.1 [] [] [] u
    simp only [List.nil_append, List.length_nil] at hlift
    have hRst : (evalProg (evalTbl (tblFn u)) [] [] (argFn u) pR).steps ≤
        (bR.comp bArg).eval u.length :=
      Nat.le_trans (hRsteps _ _) (Nat.le_trans (bR.mono (hargLen u)) (bR.le_comp bArg u.length))
    have ⟨hvInl, _⟩ := evalProg_inlineOracleAt (evalTbl (tblFn u)) subAt (tblFn u)
      ((bR.comp bArg).eval u.length) (bSub.eval u.length) (hsubSpec u) pR [] [] [] (argFn u) hRst
    simp only [List.nil_append, List.length_nil] at hvInl
    simp only [prog, evalProg, hvTbl u, hlift, hvArg u, hvInl]

/-- **Prenex Destructor for `Σ_2^{P, O}` (`inSigmaP_two_dest`):**
Every `L ∈ Σ_2^{P, O}` admits uniform input-length bounds `p₁, p₂` and a `P^O` matrix `R` with
`L x = true ↔ ∃ y₁ ≤ p₁(|x|), ∀ y₂ ≤ p₂(|x|), R (pair3 x y₁ y₂) = true`. -/
theorem inSigmaP_two_dest {O : Oracle} {L : Lang} (hL : InSigmaP 2 O L) :
    ∃ (p₁ p₂ : PolyBound) (R : Lang), InPOracle O R ∧
      ∀ x : Word, L x = true ↔
        ∃ y₁ : Word, y₁.length ≤ p₁.eval x.length ∧
          ∀ y₂ : Word, y₂.length ≤ p₂.eval x.length → R (pair3 x y₁ y₂) = true := by
  rcases hL with ⟨p₁, R₁, ⟨p₂, R₂, hR₂c, hR₁c⟩, hLeq⟩
  have hR₂ : InPOracle O R₂ := by
    have h := inPOracle_compLang hR₂c; rwa [compLang_compLang] at h
  let pPair : PolyBound := ((PolyBound.lin.mul (PolyBound.const 2)).add p₁).add (PolyBound.const 2)
  let p₂' : PolyBound := p₂.comp pPair
  let R : Lang := fun u =>
    let x := fstWord u; let y₁ := fstWord (sndWord u); let y₂ := sndWord (sndWord u)
    (!decide (y₂.length ≤ p₂.eval (pairWord x y₁).length)) ||
      compLang R₂ (pairWord (pairWord x y₁) y₂)
  have hR : InPOracle O R := by
    have hlen : InP (fun u =>
        decide ((sndWord (sndWord u)).length ≤
          p₂.eval (pairWord (fstWord u) (fstWord (sndWord u))).length)) :=
      inP_lenLe p₂ (inFP_snd (inFP_snd inFP_id))
        (inFP_pair (inFP_fst inFP_id) (inFP_fst (inFP_snd inFP_id)))
    have hR₂' : InPOracle O (fun u =>
        compLang R₂ (pairWord (pairWord (fstWord u) (fstWord (sndWord u))) (sndWord (sndWord u)))) :=
      inPOracle_comp_inFP (inPOracle_compLang hR₂)
        (inFP_pair (inFP_pair (inFP_fst inFP_id) (inFP_fst (inFP_snd inFP_id)))
          (inFP_snd (inFP_snd inFP_id)))
    exact inPOracle_or (inP_subset_inPOracle O (inPOracle_compLang hlen)) hR₂'
  refine ⟨p₁, p₂', R, hR, fun x => ?_⟩
  rw [hLeq x]
  constructor
  · rintro ⟨y₁, hy₁, hR₁y⟩
    refine ⟨y₁, hy₁, fun y₂ _ => ?_⟩
    simp only [R, pair3, fstWord_pairWord, sndWord_pairWord, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, compLang]
    by_cases hle : y₂.length ≤ p₂.eval (pairWord x y₁).length
    · right
      cases hval : R₂ (pairWord (pairWord x y₁) y₂) with
      | false => rfl
      | true =>
        have hc : compLang R₁ (pairWord x y₁) = true := (hR₁c _).mpr ⟨y₂, hle, hval⟩
        simp [compLang, hR₁y] at hc
    · exact Or.inl hle
  · rintro ⟨y₁, hy₁, hall⟩
    have hpairLe : (pairWord x y₁).length ≤ pPair.eval x.length := by
      rw [pairWord_length]
      have h1 := (PolyBound.lin.mul (PolyBound.const 2)).le_add p₁ x.length
      have h2 := ((PolyBound.lin.mul (PolyBound.const 2)).add p₁).le_add (PolyBound.const 2) x.length
      rw [← PolyBound.eval_mul] at h1; simp only [PolyBound.eval_lin, PolyBound.eval_const] at h1 h2
      dsimp only [pPair]; omega
    refine ⟨y₁, hy₁, ?_⟩
    cases hval : R₁ (pairWord x y₁) with
    | true => rfl
    | false =>
      have hc : compLang R₁ (pairWord x y₁) = true := by simp [compLang, hval]
      obtain ⟨y₂, hy₂, hR₂y⟩ := (hR₁c _).mp hc
      have hy₂' : y₂.length ≤ p₂'.eval x.length :=
        Nat.le_trans hy₂ (Nat.le_trans (p₂.mono hpairLe) (p₂.le_comp pPair x.length))
      have hR := hall y₂ hy₂'
      simp only [R, pair3, fstWord_pairWord, sndWord_pairWord, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, compLang, hR₂y] at hR
      exact False.elim (hR.elim (fun h => h hy₂) (fun h => by simp at h))

/-- **Prenex Constructor for `Σ_2^{P, O}` (`inSigmaP_two_of_prenex`):**
Any language of the form `∃ y₁ ≤ p₁(|x|), ∀ y₂ ≤ p₂(|x|), R (pair3 x y₁ y₂) = true` with
`R ∈ P^O` belongs to `Σ_2^{P, O}`. -/
theorem inSigmaP_two_of_prenex {O : Oracle} {L : Lang} {p₁ p₂ : PolyBound} {R : Lang}
    (hR : InPOracle O R)
    (heq : ∀ x : Word, L x = true ↔
      ∃ y₁ : Word, y₁.length ≤ p₁.eval x.length ∧
        ∀ y₂ : Word, y₂.length ≤ p₂.eval x.length → R (pair3 x y₁ y₂) = true) :
    InSigmaP 2 O L := by
  classical
  let R₁ : Lang := fun u =>
    decide (∀ y₂ : Word, y₂.length ≤ p₂.eval (fstWord u).length →
      R (pair3 (fstWord u) (sndWord u) y₂) = true)
  let R₂ : Lang := fun v =>
    decide ((sndWord v).length ≤ p₂.eval (fstWord (fstWord v)).length) &&
      compLang R (pair3 (fstWord (fstWord v)) (sndWord (fstWord v)) (sndWord v))
  have hR₂in : InPOracle O R₂ :=
    inPOracle_and
      (inP_subset_inPOracle O (inP_lenLe p₂ (inFP_snd inFP_id) (inFP_fst (inFP_fst inFP_id))))
      (inPOracle_comp_inFP (inPOracle_compLang hR)
        (inFP_pair3 (inFP_fst (inFP_fst inFP_id)) (inFP_snd (inFP_fst inFP_id)) (inFP_snd inFP_id)))
  refine ⟨p₁, R₁, ⟨p₂, R₂, inPOracle_compLang hR₂in, fun u => ?_⟩, fun x => ?_⟩
  · simp only [compLang, R₁, Bool.not_eq_true', decide_eq_false_iff_not, not_forall]
    constructor
    · rintro ⟨y₂, hy₂, hnot⟩
      have hy₂u : y₂.length ≤ p₂.eval u.length :=
        Nat.le_trans hy₂ (p₂.mono (fstWord_length_le u))
      refine ⟨y₂, hy₂u, ?_⟩
      simp only [R₂, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, decide_eq_true_eq,
        compLang, Bool.not_eq_true']
      exact ⟨hy₂, Bool.eq_false_iff.mpr hnot⟩
    · rintro ⟨y₂, _, h2⟩
      simp only [R₂, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, decide_eq_true_eq,
        compLang, Bool.not_eq_true'] at h2
      exact ⟨y₂, h2.1, fun htrue => by rw [h2.2] at htrue; cases htrue⟩
  · rw [heq x]
    simp only [R₁, fstWord_pairWord, sndWord_pairWord, decide_eq_true_eq]

/-- Exact prenex characterization of `Σ_2^{P, O}`. -/
theorem inSigmaP_two_iff_prenex (O : Oracle) (L : Lang) :
    InSigmaP 2 O L ↔
      ∃ (p₁ p₂ : PolyBound) (R : Lang), InPOracle O R ∧
        ∀ x : Word, L x = true ↔
          ∃ y₁ : Word, y₁.length ≤ p₁.eval x.length ∧
            ∀ y₂ : Word, y₂.length ≤ p₂.eval x.length → R (pair3 x y₁ y₂) = true :=
  ⟨inSigmaP_two_dest, fun ⟨_, _, _, hR, heq⟩ => inSigmaP_two_of_prenex hR heq⟩

/-- **Prenex Destructor for `Σ_3^{P, O}` (`inSigmaP_three_dest`):**
Every `L ∈ Σ_3^{P, O}` admits uniform input-length bounds `p₁, p₂, p₃` and a `P^O` matrix `R` with
`L x = true ↔ ∃ y₁ ≤ p₁(|x|), ∀ y₂ ≤ p₂(|x|), ∃ y₃ ≤ p₃(|x|), R (pairWord x (pair3 y₁ y₂ y₃)) = true`. -/
theorem inSigmaP_three_dest {O : Oracle} {L : Lang} (hL : InSigmaP 3 O L) :
    ∃ (p₁ p₂ p₃ : PolyBound) (R : Lang), InPOracle O R ∧
      ∀ x : Word, L x = true ↔
        ∃ y₁ : Word, y₁.length ≤ p₁.eval x.length ∧
          ∀ y₂ : Word, y₂.length ≤ p₂.eval x.length →
            ∃ y₃ : Word, y₃.length ≤ p₃.eval x.length ∧
              R (pairWord x (pair3 y₁ y₂ y₃)) = true := by
  rcases hL with ⟨p₁, R₁, hR₁c, hLeq⟩
  obtain ⟨p₂, p₃, R₂, hR₂, hR₁cEq⟩ := inSigmaP_two_dest hR₁c
  let pPair : PolyBound := ((PolyBound.lin.mul (PolyBound.const 2)).add p₁).add (PolyBound.const 2)
  let p₂' : PolyBound := p₂.comp pPair
  let p₃' : PolyBound := p₃.comp pPair
  let R : Lang := fun u =>
    let x := fstWord u
    let y₁ := fstWord (sndWord u)
    let y₂ := fstWord (sndWord (sndWord u))
    let y₃ := sndWord (sndWord (sndWord u))
    (!decide (y₂.length ≤ p₂.eval (pairWord x y₁).length)) ||
      (decide (y₃.length ≤ p₃.eval (pairWord x y₁).length) &&
        compLang R₂ (pair3 (pairWord x y₁) y₂ y₃))
  have hR : InPOracle O R := by
    have hFPx := inFP_fst inFP_id
    have hFPy1 := inFP_fst (inFP_snd inFP_id)
    have hFPy2 := inFP_fst (inFP_snd (inFP_snd inFP_id))
    have hFPy3 := inFP_snd (inFP_snd (inFP_snd inFP_id))
    have hFPxy1 := inFP_pair hFPx hFPy1
    have hl2 := inP_lenLe p₂ hFPy2 hFPxy1
    have hl3 := inP_lenLe p₃ hFPy3 hFPxy1
    have hR2' := inPOracle_comp_inFP (inPOracle_compLang hR₂) (inFP_pair3 hFPxy1 hFPy2 hFPy3)
    exact inPOracle_or (inP_subset_inPOracle O (inPOracle_compLang hl2))
      (inPOracle_and (inP_subset_inPOracle O hl3) hR2')
  refine ⟨p₁, p₂', p₃', R, hR, fun x => ?_⟩
  rw [hLeq x]
  constructor
  · rintro ⟨y₁, hy₁, hR₁y⟩
    have hpairLe : (pairWord x y₁).length ≤ pPair.eval x.length := by
      rw [pairWord_length]
      have h1 := (PolyBound.lin.mul (PolyBound.const 2)).le_add p₁ x.length
      have h2 := ((PolyBound.lin.mul (PolyBound.const 2)).add p₁).le_add (PolyBound.const 2) x.length
      rw [← PolyBound.eval_mul] at h1; simp only [PolyBound.eval_lin, PolyBound.eval_const] at h1 h2
      dsimp only [pPair]; omega
    refine ⟨y₁, hy₁, fun y₂ _ => ?_⟩
    by_cases hy₂ : y₂.length ≤ p₂.eval (pairWord x y₁).length
    · have hnotc : ¬ compLang R₁ (pairWord x y₁) = true := by simp [compLang, hR₁y]
      rw [hR₁cEq] at hnotc
      have ⟨y₃, hy₃, hR₂f⟩ : ∃ y₃, y₃.length ≤ p₃.eval (pairWord x y₁).length ∧
          R₂ (pair3 (pairWord x y₁) y₂ y₃) = false := by
        by_contra hno
        apply hnotc; refine ⟨y₂, hy₂, fun y₃ hy₃ => ?_⟩
        cases hv : R₂ (pair3 (pairWord x y₁) y₂ y₃)
        · exact False.elim (hno ⟨y₃, hy₃, hv⟩)
        · rfl
      refine ⟨y₃, Nat.le_trans hy₃ (Nat.le_trans (p₃.mono hpairLe) (p₃.le_comp pPair x.length)), ?_⟩
      dsimp only [pair3] at hR₂f
      simp only [R, pair3, fstWord_pairWord, sndWord_pairWord, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, compLang, hR₂f]
      exact Or.inr ⟨hy₃, rfl⟩
    · refine ⟨[], Nat.zero_le _, ?_⟩
      simp only [R, pair3, fstWord_pairWord, sndWord_pairWord, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not]
      exact Or.inl hy₂
  · rintro ⟨y₁, hy₁, hall⟩
    have hpairLe : (pairWord x y₁).length ≤ pPair.eval x.length := by
      rw [pairWord_length]
      have h1 := (PolyBound.lin.mul (PolyBound.const 2)).le_add p₁ x.length
      have h2 := ((PolyBound.lin.mul (PolyBound.const 2)).add p₁).le_add (PolyBound.const 2) x.length
      rw [← PolyBound.eval_mul] at h1; simp only [PolyBound.eval_lin, PolyBound.eval_const] at h1 h2
      dsimp only [pPair]; omega
    refine ⟨y₁, hy₁, ?_⟩
    cases hval : R₁ (pairWord x y₁) with
    | true => rfl
    | false =>
      have hc : compLang R₁ (pairWord x y₁) = true := by simp [compLang, hval]
      obtain ⟨y₂, hy₂, hall3⟩ := (hR₁cEq _).mp hc
      have hy₂' : y₂.length ≤ p₂'.eval x.length :=
        Nat.le_trans hy₂ (Nat.le_trans (p₂.mono hpairLe) (p₂.le_comp pPair x.length))
      obtain ⟨y₃, _, hRy⟩ := hall y₂ hy₂'
      simp only [R, pair3, fstWord_pairWord, sndWord_pairWord, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, Bool.and_eq_true, decide_eq_true_eq, compLang] at hRy
      rcases hRy with hbad | ⟨hy₃, hcomp⟩
      · exact False.elim (hbad hy₂)
      · have ht := hall3 y₃ hy₃; dsimp only [pair3] at ht; rw [ht] at hcomp; cases hcomp

/-- **Prenex Constructor for `Σ_3^{P, O}` (`inSigmaP_three_of_prenex`):**
Any language of the form `∃ y₁ ≤ p₁(|x|), ∀ y₂ ≤ p₂(|x|), ∃ y₃ ≤ p₃(|x|), R (x, y₁, y₂, y₃) = true`
with `R ∈ P^O` belongs to `Σ_3^{P, O}`. -/
theorem inSigmaP_three_of_prenex {O : Oracle} {L : Lang} {p₁ p₂ p₃ : PolyBound} {R : Lang}
    (hR : InPOracle O R)
    (heq : ∀ x : Word, L x = true ↔
      ∃ y₁ : Word, y₁.length ≤ p₁.eval x.length ∧
        ∀ y₂ : Word, y₂.length ≤ p₂.eval x.length →
          ∃ y₃ : Word, y₃.length ≤ p₃.eval x.length ∧
            R (pairWord x (pair3 y₁ y₂ y₃)) = true) :
    InSigmaP 3 O L := by
  classical
  let R₁ : Lang := fun u =>
    decide (∀ y₂ : Word, y₂.length ≤ p₂.eval (fstWord u).length →
      ∃ y₃ : Word, y₃.length ≤ p₃.eval (fstWord u).length ∧
        R (pairWord (fstWord u) (pair3 (sndWord u) y₂ y₃)) = true)
  let R₂ : Lang := fun v =>
    let u := fstWord v; let y₂ := fstWord (sndWord v); let y₃ := sndWord (sndWord v)
    decide (y₂.length ≤ p₂.eval (fstWord u).length) &&
      ((!decide (y₃.length ≤ p₃.eval (fstWord u).length)) ||
        compLang R (pairWord (fstWord u) (pair3 (sndWord u) y₂ y₃)))
  have hR₂ : InPOracle O R₂ := by
    have hFPu := inFP_fst inFP_id
    have hFPx := inFP_fst hFPu
    have hFPy1 := inFP_snd hFPu
    have hFPy2 := inFP_fst (inFP_snd inFP_id)
    have hFPy3 := inFP_snd (inFP_snd inFP_id)
    exact inPOracle_and
      (inP_subset_inPOracle O (inP_lenLe p₂ hFPy2 hFPx))
      (inPOracle_or (inP_subset_inPOracle O (inPOracle_compLang (inP_lenLe p₃ hFPy3 hFPx)))
        (inPOracle_comp_inFP (inPOracle_compLang hR)
          (inFP_pair hFPx (inFP_pair3 hFPy1 hFPy2 hFPy3))))
  have hR₁c : InSigmaP 2 O (compLang R₁) := by
    refine @inSigmaP_two_of_prenex O (compLang R₁) p₂ p₃ R₂ hR₂ (fun u => ?_)
    simp only [compLang, R₁, Bool.not_eq_true', decide_eq_false_iff_not, not_forall]
    constructor
    · rintro ⟨y₂, hy₂, hno⟩
      have hno3 : ∀ y₃, y₃.length ≤ p₃.eval (fstWord u).length →
            R (pairWord (fstWord u) (pair3 (sndWord u) y₂ y₃)) = false := fun y₃ hy₃ => by
        cases hv : R (pairWord (fstWord u) (pair3 (sndWord u) y₂ y₃))
        · rfl
        · exact False.elim (hno ⟨y₃, hy₃, hv⟩)
      refine ⟨y₂, Nat.le_trans hy₂ (p₂.mono (fstWord_length_le u)), fun y₃ _ => ?_⟩
      simp only [R₂, pair3, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, decide_eq_true_eq,
        Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, compLang]
      refine ⟨hy₂, ?_⟩
      by_cases hy₃ : y₃.length ≤ p₃.eval (fstWord u).length
      · right
        have h := hno3 y₃ hy₃; dsimp only [pair3] at h; rw [h]
      · exact Or.inl hy₃
    · rintro ⟨y₂, _, hall3⟩
      have hy₂ : y₂.length ≤ p₂.eval (fstWord u).length := by
        have h0 := hall3 [] (Nat.zero_le _)
        simp only [R₂, pair3, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
          decide_eq_true_eq] at h0
        exact h0.1
      refine ⟨y₂, hy₂, fun ⟨y₃, hy₃, hRy⟩ => ?_⟩
      have h3 := hall3 y₃ (Nat.le_trans hy₃ (p₃.mono (fstWord_length_le u)))
      dsimp only [pair3] at hRy
      simp only [R₂, pair3, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, decide_eq_true_eq,
        Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, compLang, hRy] at h3
      exact h3.2.elim (fun hbad => hbad hy₃) (fun hf => by simp at hf)
  refine ⟨p₁, R₁, hR₁c, fun x => ?_⟩
  rw [heq x]
  simp only [R₁, fstWord_pairWord, sndWord_pairWord, decide_eq_true_eq]

/-- Exact prenex characterization of `Σ_3^{P, O}`. -/
theorem inSigmaP_three_iff_prenex (O : Oracle) (L : Lang) :
    InSigmaP 3 O L ↔
      ∃ (p₁ p₂ p₃ : PolyBound) (R : Lang), InPOracle O R ∧
        ∀ x : Word, L x = true ↔
          ∃ y₁ : Word, y₁.length ≤ p₁.eval x.length ∧
            ∀ y₂ : Word, y₂.length ≤ p₂.eval x.length →
              ∃ y₃ : Word, y₃.length ≤ p₃.eval x.length ∧
                R (pairWord x (pair3 y₁ y₂ y₃)) = true :=
  ⟨inSigmaP_three_dest, fun ⟨_, _, _, _, hR, heq⟩ => inSigmaP_three_of_prenex hR heq⟩

/-! ## Section 2: Flagship Theorem 1 — `NP ∩ P/poly ⊆ L_3` (Ko–Schöning 1985) -/

/-- Helper constructing a polynomial-size encoded circuit table for lengths `0, ..., m` from
`InPPoly A`. -/
theorem exists_circuitTable_of_inPPoly {A : Lang} (hPP : InPPoly A) :
    ∃ tBound : PolyBound, ∀ m : Nat, ∃ tbl : Word,
      tbl.length ≤ tBound.eval m ∧
      ∀ z : Word, z.length ≤ m → evalCircuitTableWord tbl z = A z := by
  obtain ⟨pC, hC⟩ := hPP
  let tBound : PolyBound :=
    (PolyBound.lin.add (PolyBound.const 1)).mul ((pC.mul (PolyBound.const 2)).add (PolyBound.const 2))
  refine ⟨tBound, fun m => ?_⟩
  have hEx : ∀ i : Fin (m + 1), ∃ C : PolyCircuit,
      (encodeCircuit C).length ≤ pC.eval i.val ∧
      ∀ z : Word, z.length = i.val → evalCircuit C z = A z := fun i => by
    obtain ⟨C, _, _, hlen, hdec⟩ := hC i.val; exact ⟨C, hlen, hdec⟩
  let cs : List PolyCircuit := List.ofFn (fun i : Fin (m + 1) => Classical.choose (hEx i))
  refine ⟨encodeCircuitTable cs, ?_, fun z hz => ?_⟩
  · have hmem : ∀ w ∈ cs.map encodeCircuit, w.length ≤ pC.eval m := by
      intro w hw
      rcases List.mem_map.mp hw with ⟨C, hCmem, rfl⟩
      rcases List.mem_ofFn.mp hCmem with ⟨i, rfl⟩
      exact Nat.le_trans (Classical.choose_spec (hEx i)).1 (pC.mono (Nat.le_of_lt_succ i.isLt))
    have hpk := packList_length_le (pC.eval m) (cs.map encodeCircuit) hmem
    have hlenCs : (cs.map encodeCircuit).length = m + 1 := by simp [cs]
    rw [hlenCs] at hpk
    dsimp only [encodeCircuitTable, tBound]
    rw [← PolyBound.eval_mul]
    refine Nat.le_trans hpk (Nat.mul_le_mul ?_ ?_)
    · have h1 := PolyBound.lin.le_add (PolyBound.const 1) m
      simp only [PolyBound.eval_lin, PolyBound.eval_const] at h1; omega
    · have h2 := (pC.mul (PolyBound.const 2)).le_add (PolyBound.const 2) m
      rw [← PolyBound.eval_mul] at h2; simp only [PolyBound.eval_const] at h2; omega
  · have hlt : z.length < cs.length := by simp [cs]; omega
    rw [evalCircuitTableWord_encode cs z hlt]
    have hget : cs[z.length] = Classical.choose (hEx ⟨z.length, Nat.lt_succ_of_le hz⟩) :=
      List.getElem_ofFn ..
    rw [hget]
    exact (Classical.choose_spec (hEx ⟨z.length, Nat.lt_succ_of_le hz⟩)).2 z rfl

/-- Helper: `evalCircTbl` query-substitution lemma for `inP_inlineOracle_withCtx`. -/
theorem evalCircTbl_subSpec (tblFn : Word → Word) (bTbl : PolyBound)
    (htblLen : ∀ u, (tblFn u).length ≤ bTbl.eval u.length) (S_poly : PolyBound) :
    let subAt : Nat → OracleWordProg := fun d => .evalCircTbl (.ctxAt d) (.var 0)
    (∀ d, (subAt d).IsOracleFree = true) ∧
    ∀ (u : Word) (pref suf env : List Word) (x' q : Word),
      q.length ≤ S_poly.eval u.length →
      (evalProg emptyOracle (pref ++ tblFn u :: suf) (q :: env) x' (subAt pref.length)).val =
        [evalCircuitTableWord (tblFn u) q] ∧
      (evalProg emptyOracle (pref ++ tblFn u :: suf) (q :: env) x' (subAt pref.length)).steps ≤
        ((bTbl.add S_poly).add (PolyBound.const 3)).eval u.length := by
  refine ⟨fun _ => rfl, fun u pref suf env x' q hq => ?_⟩
  have hctx : (pref ++ tblFn u :: suf).getD pref.length [] = tblFn u := by
    rw [list_getD_lt _ _ _ (by simp), List.getElem_append_right (Nat.le_refl _)]; simp
  simp only [evalProg, hctx, List.getD_cons_zero]
  refine ⟨trivial, ?_⟩
  have h1 := bTbl.le_add S_poly u.length
  have h2 := (bTbl.add S_poly).le_add (PolyBound.const 3) u.length
  simp only [PolyBound.eval_const] at h2
  have := htblLen u; omega

/-- **Ko–Schöning (1985), Flagship Theorem 1 (`ks85_np_inter_ppoly_subset_low3`):**
Every language `A ∈ NP ∩ P/poly` belongs to the third level of Schöning's Low Hierarchy:
`NP ∩ P/poly ⊆ L_3` (i.e., `Σ_3^{P, A} = Σ_3^P`).

Constructive 3-alternation proof: given `L ∈ Σ_3^{P, A}` in prenex form `∃ y₁ ∀ y₂ ∃ y₃ R^A`,
the `Σ_3^P` simulation guesses `(y₁, tbl)` in `∃`, checks completeness (`C(z) = false → ¬ V_A(z, w)`)
in `∀ (y₂, z, w_neg)`, and checks both soundness (`C(z) = true → V_A(z, w_pos)`) and `R^C(x, y₁, y₂, y₃)`
in `∃ (y₃, w_pos)`. -/
theorem ks85_np_inter_ppoly_subset_low3 {A : Lang} (hNP : InNP A) (hPP : InPPoly A) :
    InLow 3 A := by
  refine ⟨hNP, fun L hL => ?_⟩
  obtain ⟨p₁, p₂, p₃, R, ⟨pR, bR, hRsteps, hRdec⟩, hLeq⟩ := inSigmaP_three_dest hL
  obtain ⟨pV, V, hVinP, hAiff⟩ := hNP
  obtain ⟨tBound, hTblEx⟩ := exists_circuitTable_of_inPPoly hPP
  -- Query length ceiling `M_poly(|x|)` for `R^O(pairWord x (pair3 y₁ y₂ y₃))` when `|yᵢ| ≤ pᵢ(|x|)`:
  let argMax : PolyBound :=
    (((PolyBound.lin.mul (PolyBound.const 2)).add (p₁.mul (PolyBound.const 2))).add
      ((p₂.mul (PolyBound.const 2)).add p₃)).add (PolyBound.const 6)
  let M_poly : PolyBound := bR.comp argMax
  let tblPoly : PolyBound := tBound.comp M_poly
  let wPoly : PolyBound := pV.comp M_poly
  let P₁ : PolyBound := ((p₁.mul (PolyBound.const 2)).add tblPoly).add (PolyBound.const 2)
  let P₂ : PolyBound :=
    ((p₂.mul (PolyBound.const 2)).add ((M_poly.mul (PolyBound.const 2)).add wPoly)).add
      (PolyBound.const 4)
  let P₃ : PolyBound := ((p₃.mul (PolyBound.const 2)).add wPoly).add (PolyBound.const 2)
  -- Projections on `u = pairWord x (pair3 Y₁ Y₂ Y₃)`:
  let getX : Word → Word := fun u => fstWord u
  let getY1 : Word → Word := fun u => fstWord (fstWord (sndWord u))
  let getTbl : Word → Word := fun u => sndWord (fstWord (sndWord u))
  let getY2 : Word → Word := fun u => fstWord (fstWord (sndWord (sndWord u)))
  let getZ : Word → Word := fun u => fstWord (sndWord (fstWord (sndWord (sndWord u))))
  let getWneg : Word → Word := fun u => sndWord (sndWord (fstWord (sndWord (sndWord u))))
  let getY3 : Word → Word := fun u => fstWord (sndWord (sndWord (sndWord u)))
  let getWpos : Word → Word := fun u => sndWord (sndWord (sndWord (sndWord u)))
  let getArg : Word → Word := fun u => pairWord (getX u) (pair3 (getY1 u) (getY2 u) (getY3 u))
  -- Polynomial-time oracle-free matrix `R_sim`:
  let R_sim : Lang := fun u =>
    decide ((getY1 u).length ≤ p₁.eval (getX u).length) &&
    ((!(decide ((getZ u).length ≤ M_poly.eval (getX u).length) &&
        decide ((getWneg u).length ≤ pV.eval (getZ u).length) &&
        !(evalCircuitTableWord (getTbl u) (getZ u)))) ||
      compLang V (pairWord (getZ u) (getWneg u))) &&
    ((!(decide ((getZ u).length ≤ M_poly.eval (getX u).length) &&
        evalCircuitTableWord (getTbl u) (getZ u))) ||
      (decide ((getWpos u).length ≤ pV.eval (getZ u).length) &&
        V (pairWord (getZ u) (getWpos u)))) &&
    ((!decide ((getY2 u).length ≤ p₂.eval (getX u).length)) ||
      (decide ((getY3 u).length ≤ p₃.eval (getX u).length) &&
        wordToBool (evalProg (evalCircuitTableWord (getTbl u)) [] [] (getArg u) pR).val))
  have hRsimInP : InP R_sim := by
    have hFPx : InFP getX := inFP_fst inFP_id
    have hFPy1 : InFP getY1 := inFP_fst (inFP_fst (inFP_snd inFP_id))
    have hFPtbl : InFP getTbl := inFP_snd (inFP_fst (inFP_snd inFP_id))
    have hFPy2 : InFP getY2 := inFP_fst (inFP_fst (inFP_snd (inFP_snd inFP_id)))
    have hFPz : InFP getZ := inFP_fst (inFP_snd (inFP_fst (inFP_snd (inFP_snd inFP_id))))
    have hFPwn : InFP getWneg := inFP_snd (inFP_snd (inFP_fst (inFP_snd (inFP_snd inFP_id))))
    have hFPy3 : InFP getY3 := inFP_fst (inFP_snd (inFP_snd (inFP_snd inFP_id)))
    have hFPwp : InFP getWpos := inFP_snd (inFP_snd (inFP_snd (inFP_snd inFP_id)))
    have hFParg : InFP getArg := inFP_pair hFPx (inFP_pair3 hFPy1 hFPy2 hFPy3)
    have htblLen : ∀ u, (getTbl u).length ≤ PolyBound.lin.eval u.length := fun u => by
      have h1 := sndWord_length_le (fstWord (sndWord u))
      have h2 := fstWord_length_le (sndWord u)
      have h3 := sndWord_length_le u
      simp only [PolyBound.eval_lin, getTbl]; omega
    have hargLen : ∀ u, (getArg u).length ≤
        ((PolyBound.lin.mul (PolyBound.const 8)).add (PolyBound.const 6)).eval u.length := fun u => by
      have hx : (getX u).length ≤ u.length := fstWord_length_le u
      have hy1 : (getY1 u).length ≤ u.length :=
        Nat.le_trans (fstWord_length_le _) (Nat.le_trans (fstWord_length_le _) (sndWord_length_le u))
      have hy2 : (getY2 u).length ≤ u.length :=
        Nat.le_trans (fstWord_length_le _) (Nat.le_trans (fstWord_length_le _)
          (Nat.le_trans (sndWord_length_le _) (sndWord_length_le u)))
      have hy3 : (getY3 u).length ≤ u.length :=
        Nat.le_trans (fstWord_length_le _) (Nat.le_trans (sndWord_length_le _)
          (Nat.le_trans (sndWord_length_le _) (sndWord_length_le u)))
      have ha := (PolyBound.lin.mul (PolyBound.const 8)).le_add (PolyBound.const 6) u.length
      rw [← PolyBound.eval_mul] at ha; simp only [PolyBound.eval_lin, PolyBound.eval_const] at ha
      simp only [getArg, pair3, pairWord_length]; omega
    let bArg := (PolyBound.lin.mul (PolyBound.const 8)).add (PolyBound.const 6)
    have ⟨hsubFree, hsubSpec⟩ := evalCircTbl_subSpec getTbl PolyBound.lin htblLen (bR.comp bArg)
    have hInl : InP (fun u =>
        wordToBool (evalProg (evalCircuitTableWord (getTbl u)) [] [] (getArg u) pR).val) :=
      inP_inlineOracle_withCtx pR bR hRsteps evalCircuitTableWord
        (fun d => .evalCircTbl (.ctxAt d) (.var 0)) hsubFree
        getTbl getArg hFPtbl hFParg bArg hargLen ((PolyBound.lin.add (bR.comp bArg)).add (PolyBound.const 3))
        hsubSpec
    have hc1 := inP_lenLe p₁ hFPy1 hFPx
    have hc2 := inP_imp
      (inPOracle_and (inPOracle_and (inP_lenLe M_poly hFPz hFPx) (inP_lenLe pV hFPwn hFPz))
        (inPOracle_compLang (inP_evalCircTbl hFPtbl hFPz)))
      (inP_comp_inFP (inPOracle_compLang hVinP) (inFP_pair hFPz hFPwn))
    have hc3 := inP_imp
      (inPOracle_and (inP_lenLe M_poly hFPz hFPx) (inP_evalCircTbl hFPtbl hFPz))
      (inPOracle_and (inP_lenLe pV hFPwp hFPz) (inP_comp_inFP hVinP (inFP_pair hFPz hFPwp)))
    have hc4 := inP_imp (inP_lenLe p₂ hFPy2 hFPx)
      (inPOracle_and (inP_lenLe p₃ hFPy3 hFPx) hInl)
    exact inPOracle_and (inPOracle_and (inPOracle_and hc1 hc2) hc3) hc4
  -- Helper bounding `getArg` length from `y₁, y₂, y₃` bounds:
  have hArgBound : ∀ (x y₁ y₂ y₃ : Word),
      y₁.length ≤ p₁.eval x.length → y₂.length ≤ p₂.eval x.length → y₃.length ≤ p₃.eval x.length →
      (pairWord x (pair3 y₁ y₂ y₃)).length ≤ argMax.eval x.length := by
    intro x y₁ y₂ y₃ hy₁ hy₂ hy₃
    simp only [pair3, pairWord_length]
    have h1 := (PolyBound.lin.mul (PolyBound.const 2)).le_add (p₁.mul (PolyBound.const 2)) x.length
    have h2 := (p₂.mul (PolyBound.const 2)).le_add p₃ x.length
    have h3 := ((PolyBound.lin.mul (PolyBound.const 2)).add (p₁.mul (PolyBound.const 2))).le_add
      ((p₂.mul (PolyBound.const 2)).add p₃) x.length
    have h4 := (((PolyBound.lin.mul (PolyBound.const 2)).add (p₁.mul (PolyBound.const 2))).add
      ((p₂.mul (PolyBound.const 2)).add p₃)).le_add (PolyBound.const 6) x.length
    rw [← PolyBound.eval_mul, ← PolyBound.eval_mul] at h1
    rw [← PolyBound.eval_mul] at h2
    simp only [PolyBound.eval_lin, PolyBound.eval_const] at h1 h2 h3 h4
    dsimp only [argMax]; omega
  refine inSigmaP_three_of_prenex (p₁ := P₁) (p₂ := P₂) (p₃ := P₃) hRsimInP (fun x => ?_)
  rw [hLeq x]
  constructor
  · rintro ⟨y₁, hy₁, hall2⟩
    obtain ⟨tbl, htblLe, htblDec⟩ := hTblEx (M_poly.eval x.length)
    have hY1le : (pairWord y₁ tbl).length ≤ P₁.eval x.length := by
      rw [pairWord_length]
      have ht : tbl.length ≤ tblPoly.eval x.length :=
        Nat.le_trans htblLe (tBound.le_comp M_poly x.length)
      have h1 := (p₁.mul (PolyBound.const 2)).le_add tblPoly x.length
      have h2 := ((p₁.mul (PolyBound.const 2)).add tblPoly).le_add (PolyBound.const 2) x.length
      rw [← PolyBound.eval_mul] at h1; simp only [PolyBound.eval_const] at h1 h2
      dsimp only [P₁]; omega
    refine ⟨pairWord y₁ tbl, hY1le, fun Y₂ _ => ?_⟩
    set y₂ := fstWord Y₂
    set z := fstWord (sndWord Y₂)
    set wNeg := sndWord (sndWord Y₂)
    -- Choose `wPos` witnessing `A z` if `|z| ≤ M_poly(|x|)` and `A z = true`:
    have hWposEx : ∃ wPos : Word, wPos.length ≤ wPoly.eval x.length ∧
        (z.length ≤ M_poly.eval x.length → evalCircuitTableWord tbl z = true →
          wPos.length ≤ pV.eval z.length ∧ V (pairWord z wPos) = true) := by
      by_cases hz : z.length ≤ M_poly.eval x.length ∧ evalCircuitTableWord tbl z = true
      · have hAz : A z = true := by rw [← htblDec z hz.1, hz.2]
        obtain ⟨w, hw, hVw⟩ := (hAiff z).mp hAz
        exact ⟨w, Nat.le_trans hw (Nat.le_trans (pV.mono hz.1) (pV.le_comp M_poly x.length)),
          fun _ _ => ⟨hw, hVw⟩⟩
      · exact ⟨[], Nat.zero_le _, fun h1 h2 => False.elim (hz ⟨h1, h2⟩)⟩
    obtain ⟨wPos, hwPosLe, hwPosSpec⟩ := hWposEx
    -- Choose `y₃` witnessing `R^A(x, y₁, y₂, y₃)` if `|y₂| ≤ p₂(|x|)`:
    have hY3Ex : ∃ y₃ : Word, y₃.length ≤ p₃.eval x.length ∧
        (y₂.length ≤ p₂.eval x.length →
          wordToBool (evalProg (evalCircuitTableWord tbl) [] []
            (pairWord x (pair3 y₁ y₂ y₃)) pR).val = true) := by
      by_cases hy₂ : y₂.length ≤ p₂.eval x.length
      · obtain ⟨y₃, hy₃, hRy⟩ := hall2 y₂ hy₂
        have hst : (evalProg (evalCircuitTableWord tbl) [] []
            (pairWord x (pair3 y₁ y₂ y₃)) pR).steps ≤ M_poly.eval x.length :=
          Nat.le_trans (hRsteps _ _)
            (Nat.le_trans (bR.mono (hArgBound x y₁ y₂ y₃ hy₁ hy₂ hy₃)) (bR.le_comp argMax x.length))
        have hcongr := evalProg_oracle_congr_len (evalCircuitTableWord tbl) A [] []
          (pairWord x (pair3 y₁ y₂ y₃)) pR (fun q hq => htblDec q (Nat.le_trans hq hst))
        exact ⟨y₃, hy₃, fun _ => by rw [hcongr, hRdec, hRy]⟩
      · exact ⟨[], Nat.zero_le _, fun h => False.elim (hy₂ h)⟩
    obtain ⟨y₃, hy₃, hy₃Spec⟩ := hY3Ex
    have hY3le : (pairWord y₃ wPos).length ≤ P₃.eval x.length := by
      rw [pairWord_length]
      have h1 := (p₃.mul (PolyBound.const 2)).le_add wPoly x.length
      have h2 := ((p₃.mul (PolyBound.const 2)).add wPoly).le_add (PolyBound.const 2) x.length
      rw [← PolyBound.eval_mul] at h1; simp only [PolyBound.eval_const] at h1 h2
      dsimp only [P₃]; omega
    refine ⟨pairWord y₃ wPos, hY3le, ?_⟩
    simp only [R_sim, getX, getY1, getTbl, getY2, getZ, getWneg, getY3, getWpos, getArg,
      pair3, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, compLang]
    refine ⟨⟨⟨hy₁, ?_⟩, ?_⟩, ?_⟩
    · by_cases hpre : z.length ≤ M_poly.eval x.length ∧ wNeg.length ≤ pV.eval z.length ∧
          evalCircuitTableWord tbl z = false
      · right
        have hAz : A z = false := by rw [← htblDec z hpre.1, hpre.2.2]
        cases hVz : V (pairWord z wNeg) with
        | false => rfl
        | true =>
          have hAt : A z = true := (hAiff z).mpr ⟨wNeg, hpre.2.1, hVz⟩
          rw [hAz] at hAt; cases hAt
      · left; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false']
        by_cases h1 : z.length ≤ M_poly.eval x.length
        · by_cases h2 : wNeg.length ≤ pV.eval z.length
          · right
            cases hc : evalCircuitTableWord tbl z
            · exact False.elim (hpre ⟨h1, h2, hc⟩)
            · rfl
          · exact Or.inl (Or.inr h2)
        · exact Or.inl (Or.inl h1)
    · by_cases hpre : z.length ≤ M_poly.eval x.length ∧ evalCircuitTableWord tbl z = true
      · exact Or.inr (hwPosSpec hpre.1 hpre.2)
      · left; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        by_cases h1 : z.length ≤ M_poly.eval x.length
        · right; cases hc : evalCircuitTableWord tbl z
          · rfl
          · exact False.elim (hpre ⟨h1, hc⟩)
        · exact Or.inl h1
    · by_cases hy₂ : y₂.length ≤ p₂.eval x.length
      · exact Or.inr ⟨hy₃, hy₃Spec hy₂⟩
      · exact Or.inl hy₂
  · rintro ⟨Y₁, _, hall2⟩
    set y₁ := fstWord Y₁ with hy₁_def
    set tbl := sndWord Y₁ with htbl_def
    have hEmptyY2 : (pair3 [] [] []).length ≤ P₂.eval x.length := by
      simp only [pair3, pairWord_length, List.length_nil]
      have h1 := ((p₂.mul (PolyBound.const 2)).add
        ((M_poly.mul (PolyBound.const 2)).add wPoly)).le_add (PolyBound.const 4) x.length
      simp only [PolyBound.eval_const] at h1; dsimp only [P₂]; omega
    have hy₁ : y₁.length ≤ p₁.eval x.length := by
      obtain ⟨Y₃, _, hR⟩ := hall2 (pair3 [] [] []) hEmptyY2
      simp only [R_sim, getX, getY1, pair3, fstWord_pairWord, sndWord_pairWord,
        Bool.and_eq_true, decide_eq_true_eq] at hR
      exact hR.1.1.1
    -- Helper: `pair3 y₂ z wNeg` fits inside `P₂.eval x.length`
    have hP2fit : ∀ (y₂ z wNeg : Word),
        y₂.length ≤ p₂.eval x.length → z.length ≤ M_poly.eval x.length →
        wNeg.length ≤ wPoly.eval x.length → (pair3 y₂ z wNeg).length ≤ P₂.eval x.length := by
      intro y₂ z wNeg hy₂ hz hwn
      simp only [pair3, pairWord_length]
      have h1 := (M_poly.mul (PolyBound.const 2)).le_add wPoly x.length
      have h2 := (p₂.mul (PolyBound.const 2)).le_add
        ((M_poly.mul (PolyBound.const 2)).add wPoly) x.length
      have h3 := ((p₂.mul (PolyBound.const 2)).add
        ((M_poly.mul (PolyBound.const 2)).add wPoly)).le_add (PolyBound.const 4) x.length
      rw [← PolyBound.eval_mul] at h1 h2; simp only [PolyBound.eval_const] at h1 h2 h3
      dsimp only [P₂]; omega
    -- Core verification: `evalCircuitTableWord tbl` agrees with `A` on all `|z| ≤ M_poly(|x|)`!
    have hTblSound : ∀ z : Word, z.length ≤ M_poly.eval x.length →
        evalCircuitTableWord tbl z = A z := by
      intro z hz
      cases hc : evalCircuitTableWord tbl z with
      | true =>
        obtain ⟨Y₃, _, hR⟩ := hall2 (pair3 [] z []) (hP2fit [] z [] (Nat.zero_le _) hz (Nat.zero_le _))
        simp only [R_sim, getX, getTbl, getZ, getWpos, pair3, fstWord_pairWord, sndWord_pairWord,
          ← htbl_def, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
          Bool.and_eq_false_iff, decide_eq_false_iff_not, hc] at hR
        rcases hR.1.2 with (hbad | hbad) | ⟨hwp, hV⟩
        · exact False.elim (hbad hz)
        · cases hbad
        · exact ((hAiff z).mpr ⟨sndWord Y₃, hwp, hV⟩).symm
      | false =>
        cases hAz : A z with
        | false => rfl
        | true =>
          obtain ⟨w, hw, hVw⟩ := (hAiff z).mp hAz
          have hwl : w.length ≤ wPoly.eval x.length :=
            Nat.le_trans hw (Nat.le_trans (pV.mono hz) (pV.le_comp M_poly x.length))
          obtain ⟨Y₃, _, hR⟩ := hall2 (pair3 [] z w) (hP2fit [] z w (Nat.zero_le _) hz hwl)
          simp only [R_sim, getX, getTbl, getZ, getWneg, pair3, fstWord_pairWord, sndWord_pairWord,
            ← htbl_def, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
            Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false', compLang, hc,
            hVw] at hR
          rcases hR.1.1.2 with ((h1 | h2) | h3) | h4
          · exact False.elim (h1 hz)
          · exact False.elim (h2 hw)
          · cases h3
          · cases h4
    refine ⟨y₁, hy₁, fun y₂ hy₂ => ?_⟩
    obtain ⟨Y₃, _, hR⟩ := hall2 (pair3 y₂ [] []) (hP2fit y₂ [] [] hy₂ (Nat.zero_le _) (Nat.zero_le _))
    simp only [R_sim, getX, getY1, getTbl, getY2, getY3, getArg, pair3, fstWord_pairWord,
      sndWord_pairWord, ← hy₁_def, ← htbl_def, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not] at hR
    rcases hR.2 with hbad | ⟨hy₃, hsim⟩
    · exact False.elim (hbad hy₂)
    · have hst : (evalProg (evalCircuitTableWord tbl) [] []
          (pairWord x (pair3 y₁ y₂ (fstWord Y₃))) pR).steps ≤ M_poly.eval x.length :=
        Nat.le_trans (hRsteps _ _)
          (Nat.le_trans (bR.mono (hArgBound x y₁ y₂ (fstWord Y₃) hy₁ hy₂ hy₃))
            (bR.le_comp argMax x.length))
      have hcongr := evalProg_oracle_congr_len (evalCircuitTableWord tbl) A [] []
        (pairWord x (pair3 y₁ y₂ (fstWord Y₃))) pR (fun q hq => hTblSound q (Nat.le_trans hq hst))
      dsimp only [pair3] at hcongr
      rw [hcongr, hRdec] at hsim
      exact ⟨fstWord Y₃, hy₃, hsim⟩

/-! ## Section 3: Flagship Theorem 2 — Self-Reducible `NP ∩ P/poly ⊆ L_2` & Karp–Lipton Corollary -/

/-- **Downward Self-Reduction Local Consistency Implies Exact Global Correctness:**
If `O'` satisfies the downward self-reduction equation `O' z = D^{O'}(z)` for every `z` of length
`≤ m`, then `O' z = A z` for every `z` of length `≤ m` by strong induction on `|z|`. -/
theorem downwardSelfRed_consistent_eq {A : Lang} (D : OracleWordProg)
    (hDshorter : ∀ (O : Oracle) (z : Word), ∀ q ∈ (evalProg O [] [] z D).queries, q.length < z.length)
    (hDdec : ∀ z : Word, wordToBool (evalProg A [] [] z D).val = A z)
    (O' : Oracle) (m : Nat)
    (hcons : ∀ z : Word, z.length ≤ m → O' z = wordToBool (evalProg O' [] [] z D).val) :
    ∀ z : Word, z.length ≤ m → O' z = A z := by
  have hstrong : ∀ n : Nat, n ≤ m → ∀ z : Word, z.length = n → O' z = A z := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hnm z hzn
      rw [hcons z (hzn ▸ hnm)]
      have hcongr : evalProg O' [] [] z D = evalProg A [] [] z D :=
        evalProg_oracle_congr O' A [] [] z D fun q hq =>
          have hlt : q.length < n := hzn ▸ hDshorter O' z q hq
          ih q.length hlt (Nat.le_trans (Nat.le_of_lt hlt) hnm) q rfl
      rw [hcongr, hDdec z]
  exact fun z hz => hstrong z.length hz z rfl

/-- **Ko–Schöning (1985), Flagship Theorem 2 (`ks85_self_reducible_np_ppoly_subset_low2`):**
Every downward self-reducible language in `NP ∩ P/poly` belongs to the second level of the Low
Hierarchy: `A ∈ L_2` (`Σ_2^{P, A} = Σ_2^P`).

Local self-reduction consistency `∀ z ≤ M, C(z) = D^C(z)` is purely `Π_1`, merging directly into
the `∀` quantifier of `Σ_2^P`. -/
theorem ks85_self_reducible_np_ppoly_subset_low2 {A : Lang} (hNP : InNP A)
    (hDSR : IsDownwardSelfReducible A) (hPP : InPPoly A) : InLow 2 A := by
  refine ⟨hNP, fun L hL => ?_⟩
  obtain ⟨p₁, p₂, R, ⟨pR, bR, hRsteps, hRdec⟩, hLeq⟩ := inSigmaP_two_dest hL
  obtain ⟨D, bD, hDsteps, hDshorter, hDdec⟩ := hDSR
  obtain ⟨tBound, hTblEx⟩ := exists_circuitTable_of_inPPoly hPP
  let argMax : PolyBound :=
    (((PolyBound.lin.mul (PolyBound.const 2)).add (p₁.mul (PolyBound.const 2))).add p₂).add
      (PolyBound.const 4)
  let M_poly : PolyBound := bR.comp argMax
  let tblPoly : PolyBound := tBound.comp M_poly
  let P₁ : PolyBound := ((p₁.mul (PolyBound.const 2)).add tblPoly).add (PolyBound.const 2)
  let P₂ : PolyBound := ((p₂.mul (PolyBound.const 2)).add M_poly).add (PolyBound.const 2)
  let getX : Word → Word := fun u => fstWord u
  let getY1 : Word → Word := fun u => fstWord (fstWord (sndWord u))
  let getTbl : Word → Word := fun u => sndWord (fstWord (sndWord u))
  let getY2 : Word → Word := fun u => fstWord (sndWord (sndWord u))
  let getZ : Word → Word := fun u => sndWord (sndWord (sndWord u))
  let getArg : Word → Word := fun u => pair3 (getX u) (getY1 u) (getY2 u)
  let R_sim : Lang := fun u =>
    decide ((getY1 u).length ≤ p₁.eval (getX u).length) &&
    ((!decide ((getZ u).length ≤ M_poly.eval (getX u).length)) ||
      decide (evalCircuitTableWord (getTbl u) (getZ u) =
        wordToBool (evalProg (evalCircuitTableWord (getTbl u)) [] [] (getZ u) D).val)) &&
    ((!decide ((getY2 u).length ≤ p₂.eval (getX u).length)) ||
      wordToBool (evalProg (evalCircuitTableWord (getTbl u)) [] [] (getArg u) pR).val)
  have hRsimInP : InP R_sim := by
    have hFPx : InFP getX := inFP_fst inFP_id
    have hFPy1 : InFP getY1 := inFP_fst (inFP_fst (inFP_snd inFP_id))
    have hFPtbl : InFP getTbl := inFP_snd (inFP_fst (inFP_snd inFP_id))
    have hFPy2 : InFP getY2 := inFP_fst (inFP_snd (inFP_snd inFP_id))
    have hFPz : InFP getZ := inFP_snd (inFP_snd (inFP_snd inFP_id))
    have hFParg : InFP getArg := inFP_pair3 hFPx hFPy1 hFPy2
    have htblLen : ∀ u, (getTbl u).length ≤ PolyBound.lin.eval u.length := fun u => by
      have h1 := sndWord_length_le (fstWord (sndWord u))
      have h2 := fstWord_length_le (sndWord u); have h3 := sndWord_length_le u
      simp only [PolyBound.eval_lin, getTbl]; omega
    have hzLen : ∀ u, (getZ u).length ≤ PolyBound.lin.eval u.length := fun u => by
      have h1 := sndWord_length_le (sndWord (sndWord u))
      have h2 := sndWord_length_le (sndWord u); have h3 := sndWord_length_le u
      simp only [PolyBound.eval_lin, getZ]; omega
    let bArg := (PolyBound.lin.mul (PolyBound.const 6)).add (PolyBound.const 4)
    have hargLen : ∀ u, (getArg u).length ≤ bArg.eval u.length := fun u => by
      have hx := fstWord_length_le u
      have hy1 : (getY1 u).length ≤ u.length :=
        Nat.le_trans (fstWord_length_le _) (Nat.le_trans (fstWord_length_le _) (sndWord_length_le u))
      have hy2 : (getY2 u).length ≤ u.length :=
        Nat.le_trans (fstWord_length_le _) (Nat.le_trans (sndWord_length_le _) (sndWord_length_le u))
      have ha := (PolyBound.lin.mul (PolyBound.const 6)).le_add (PolyBound.const 4) u.length
      rw [← PolyBound.eval_mul] at ha; simp only [PolyBound.eval_lin, PolyBound.eval_const] at ha
      simp only [getArg, getX, pair3, pairWord_length, bArg]; omega
    have ⟨hsubFreeD, hsubSpecD⟩ :=
      evalCircTbl_subSpec getTbl PolyBound.lin htblLen (bD.comp PolyBound.lin)
    have hInlD : InP (fun u =>
        wordToBool (evalProg (evalCircuitTableWord (getTbl u)) [] [] (getZ u) D).val) :=
      inP_inlineOracle_withCtx D bD hDsteps evalCircuitTableWord
        (fun d => .evalCircTbl (.ctxAt d) (.var 0)) hsubFreeD
        getTbl getZ hFPtbl hFPz PolyBound.lin hzLen
        ((PolyBound.lin.add (bD.comp PolyBound.lin)).add (PolyBound.const 3)) hsubSpecD
    have ⟨hsubFreeR, hsubSpecR⟩ :=
      evalCircTbl_subSpec getTbl PolyBound.lin htblLen (bR.comp bArg)
    have hInlR : InP (fun u =>
        wordToBool (evalProg (evalCircuitTableWord (getTbl u)) [] [] (getArg u) pR).val) :=
      inP_inlineOracle_withCtx pR bR hRsteps evalCircuitTableWord
        (fun d => .evalCircTbl (.ctxAt d) (.var 0)) hsubFreeR
        getTbl getArg hFPtbl hFParg bArg hargLen
        ((PolyBound.lin.add (bR.comp bArg)).add (PolyBound.const 3)) hsubSpecR
    exact inPOracle_and
      (inPOracle_and (inP_lenLe p₁ hFPy1 hFPx)
        (inP_imp (inP_lenLe M_poly hFPz hFPx) (inP_beq (inP_evalCircTbl hFPtbl hFPz) hInlD)))
      (inP_imp (inP_lenLe p₂ hFPy2 hFPx) hInlR)
  have hArgBound : ∀ (x y₁ y₂ : Word),
      y₁.length ≤ p₁.eval x.length → y₂.length ≤ p₂.eval x.length →
      (pair3 x y₁ y₂).length ≤ argMax.eval x.length := by
    intro x y₁ y₂ hy₁ hy₂
    simp only [pair3, pairWord_length]
    have h1 := (PolyBound.lin.mul (PolyBound.const 2)).le_add (p₁.mul (PolyBound.const 2)) x.length
    have h2 := ((PolyBound.lin.mul (PolyBound.const 2)).add (p₁.mul (PolyBound.const 2))).le_add
      p₂ x.length
    have h3 := (((PolyBound.lin.mul (PolyBound.const 2)).add (p₁.mul (PolyBound.const 2))).add
      p₂).le_add (PolyBound.const 4) x.length
    rw [← PolyBound.eval_mul, ← PolyBound.eval_mul] at h1
    simp only [PolyBound.eval_lin, PolyBound.eval_const] at h1 h2 h3
    dsimp only [argMax]; omega
  refine inSigmaP_two_of_prenex (p₁ := P₁) (p₂ := P₂) hRsimInP (fun x => ?_)
  rw [hLeq x]
  constructor
  · rintro ⟨y₁, hy₁, hall2⟩
    obtain ⟨tbl, htblLe, htblDec⟩ := hTblEx (M_poly.eval x.length)
    have hY1le : (pairWord y₁ tbl).length ≤ P₁.eval x.length := by
      rw [pairWord_length]
      have ht : tbl.length ≤ tblPoly.eval x.length :=
        Nat.le_trans htblLe (tBound.le_comp M_poly x.length)
      have h1 := (p₁.mul (PolyBound.const 2)).le_add tblPoly x.length
      have h2 := ((p₁.mul (PolyBound.const 2)).add tblPoly).le_add (PolyBound.const 2) x.length
      rw [← PolyBound.eval_mul] at h1; simp only [PolyBound.eval_const] at h1 h2
      dsimp only [P₁]; omega
    refine ⟨pairWord y₁ tbl, hY1le, fun Y₂ _ => ?_⟩
    set y₂ := fstWord Y₂; set z := sndWord Y₂
    simp only [R_sim, getX, getY1, getTbl, getY2, getZ, getArg, pair3, fstWord_pairWord,
      sndWord_pairWord, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not]
    refine ⟨⟨hy₁, ?_⟩, ?_⟩
    · by_cases hz : z.length ≤ M_poly.eval x.length
      · right
        have hcongr := evalProg_oracle_congr (evalCircuitTableWord tbl) A [] [] z D
          (fun q hq => htblDec q (Nat.le_trans (Nat.le_of_lt (hDshorter _ z q hq)) hz))
        rw [hcongr, hDdec z, htblDec z hz]
      · exact Or.inl hz
    · by_cases hy₂ : y₂.length ≤ p₂.eval x.length
      · right
        have hst : (evalProg (evalCircuitTableWord tbl) [] [] (pair3 x y₁ y₂) pR).steps ≤
            M_poly.eval x.length :=
          Nat.le_trans (hRsteps _ _)
            (Nat.le_trans (bR.mono (hArgBound x y₁ y₂ hy₁ hy₂)) (bR.le_comp argMax x.length))
        have hcongr := evalProg_oracle_congr_len (evalCircuitTableWord tbl) A [] []
          (pair3 x y₁ y₂) pR (fun q hq => htblDec q (Nat.le_trans hq hst))
        dsimp only [pair3, y₂] at hcongr
        rw [hcongr, hRdec]; exact hall2 y₂ hy₂
      · exact Or.inl hy₂
  · rintro ⟨Y₁, _, hall2⟩
    set y₁ := fstWord Y₁ with hy₁_def; set tbl := sndWord Y₁ with htbl_def
    have hP2fit : ∀ (y₂ z : Word),
        y₂.length ≤ p₂.eval x.length → z.length ≤ M_poly.eval x.length →
        (pairWord y₂ z).length ≤ P₂.eval x.length := by
      intro y₂ z hy₂ hz
      rw [pairWord_length]
      have h1 := (p₂.mul (PolyBound.const 2)).le_add M_poly x.length
      have h2 := ((p₂.mul (PolyBound.const 2)).add M_poly).le_add (PolyBound.const 2) x.length
      rw [← PolyBound.eval_mul] at h1; simp only [PolyBound.eval_const] at h1 h2
      dsimp only [P₂]; omega
    have hy₁ : y₁.length ≤ p₁.eval x.length := by
      have h0 := hall2 (pairWord [] []) (hP2fit [] [] (Nat.zero_le _) (Nat.zero_le _))
      simp only [R_sim, getX, getY1, pair3, fstWord_pairWord, sndWord_pairWord, ← hy₁_def,
        Bool.and_eq_true, decide_eq_true_eq] at h0
      exact h0.1.1
    have hcons : ∀ z : Word, z.length ≤ M_poly.eval x.length →
        evalCircuitTableWord tbl z =
          wordToBool (evalProg (evalCircuitTableWord tbl) [] [] z D).val := by
      intro z hz
      have hR := hall2 (pairWord [] z) (hP2fit [] z (Nat.zero_le _) hz)
      simp only [R_sim, getX, getTbl, getZ, pair3, fstWord_pairWord, sndWord_pairWord, ← htbl_def,
        Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, decide_eq_false_iff_not] at hR
      exact hR.1.2.elim (fun hbad => False.elim (hbad hz)) id
    have hTblSound := downwardSelfRed_consistent_eq D hDshorter hDdec
      (evalCircuitTableWord tbl) (M_poly.eval x.length) hcons
    refine ⟨y₁, hy₁, fun y₂ hy₂ => ?_⟩
    have hR := hall2 (pairWord y₂ []) (hP2fit y₂ [] hy₂ (Nat.zero_le _))
    simp only [R_sim, getX, getY1, getTbl, getY2, getArg, pair3, fstWord_pairWord, sndWord_pairWord,
      ← hy₁_def, ← htbl_def, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not] at hR
    have hsim := hR.2.elim (fun hbad => False.elim (hbad hy₂)) id
    have hst : (evalProg (evalCircuitTableWord tbl) [] [] (pair3 x y₁ y₂) pR).steps ≤
        M_poly.eval x.length :=
      Nat.le_trans (hRsteps _ _)
        (Nat.le_trans (bR.mono (hArgBound x y₁ y₂ hy₁ hy₂)) (bR.le_comp argMax x.length))
    have hcongr := evalProg_oracle_congr_len (evalCircuitTableWord tbl) A [] []
      (pair3 x y₁ y₂) pR (fun q hq => hTblSound q (Nat.le_trans hq hst))
    dsimp only [pair3] at hcongr
    rwa [hcongr, hRdec] at hsim

/-- Every language in `NP ∩ co-NP ∩ P/poly` lies in `L_2` (in fact already in `L_1 ⊆ L_2`). -/
theorem ks85_np_inter_coNP_ppoly_subset_low2 {A : Lang} (hNP : InNP A) (hCoNP : InCoNP A)
    (_hPP : InPPoly A) : InLow 2 A :=
  inLow_mono (inNP_inter_coNP_subset_inLow_one hNP hCoNP)

/-- Unconditional `CNF-SAT` specialization: `cnfSat ∈ P/poly ⇒ cnfSat ∈ L_2`. -/
theorem ks85_cnfSat_in_ppoly_implies_low2 (hPP : InPPoly cnfSat) : InLow 2 cnfSat :=
  ks85_self_reducible_np_ppoly_subset_low2 cnfSat_inNP cnfSat_downwardSelfReducible hPP

/-- **Karp–Lipton Corollary via Ko–Schöning (`ks85_sat_in_ppoly_implies_ph_sigma2`):**
If an `NP`-complete downward self-reducible language `S` has polynomial-size circuits (`S ∈ P/poly`),
then `S ∈ L_2` and the entire polynomial hierarchy collapses to `Σ_2^P = Π_2^P = PH`. -/
theorem ks85_sat_in_ppoly_implies_ph_sigma2 {S : Lang} (hComp : IsNPComplete S)
    (hDSR : IsDownwardSelfReducible S) (hPP : InPPoly S) :
    InLow 2 S ∧
    (∀ L : Lang, InSigmaP 3 emptyOracle L → InSigmaP 2 emptyOracle L) ∧
    (∀ L : Lang, InPiP 2 emptyOracle L → InSigmaP 2 emptyOracle L) ∧
    (∀ L : Lang, InPH emptyOracle L → InSigmaP 2 emptyOracle L) := by
  have hLow2 : InLow 2 S := ks85_self_reducible_np_ppoly_subset_low2 hComp.1 hDSR hPP
  exact ⟨hLow2, np_complete_inLow_implies_ph_collapse hComp hLow2⟩

/-- Specialization of `ks85_sat_in_ppoly_implies_ph_sigma2` to concrete `cnfSat`. -/
theorem ks85_cnfSat_complete_ppoly_implies_ph_sigma2 (hComp : IsNPComplete cnfSat)
    (hPP : InPPoly cnfSat) :
    InLow 2 cnfSat ∧
    (∀ L : Lang, InSigmaP 3 emptyOracle L → InSigmaP 2 emptyOracle L) ∧
    (∀ L : Lang, InPiP 2 emptyOracle L → InSigmaP 2 emptyOracle L) ∧
    (∀ L : Lang, InPH emptyOracle L → InSigmaP 2 emptyOracle L) :=
  ks85_sat_in_ppoly_implies_ph_sigma2 hComp cnfSat_downwardSelfReducible hPP

/-! ## Section 4: Flagship Theorem 3 — `NP ∩ SPARSE ⊆ L_2`, `NP ∩ APT ⊆ L_2`, and `NP ∩ P/log ⊆ L_2` -/

/-- Helper collecting all words in `S` of length `≤ m` into a list of polynomial size. -/
def sparseWordsUpTo (S : Lang) : Nat → List Word
  | 0 => (allWordsOfLen 0).filter (fun z => S z)
  | m + 1 => sparseWordsUpTo S m ++ (allWordsOfLen (m + 1)).filter (fun z => S z)

/-- Exact membership characterization of `sparseWordsUpTo S m`. -/
theorem mem_sparseWordsUpTo (S : Lang) (m : Nat) (z : Word) :
    z ∈ sparseWordsUpTo S m ↔ z.length ≤ m ∧ S z = true := by
  induction m with
  | zero => simp [sparseWordsUpTo, mem_allWordsOfLen]
  | succ m ih =>
    simp only [sparseWordsUpTo, List.mem_append, ih, List.mem_filter, mem_allWordsOfLen]
    constructor
    · rintro (⟨hl, hS⟩ | ⟨hl, hS⟩) <;> exact ⟨by omega, hS⟩
    · rintro ⟨hl, hS⟩
      rcases Nat.lt_or_eq_of_le hl with hlt | heq
      · exact Or.inl ⟨Nat.le_of_lt_succ hlt, hS⟩
      · exact Or.inr ⟨heq, hS⟩

/-- Length bound on `sparseWordsUpTo S m` when `S` has sparsity polynomial `pSp`. -/
theorem sparseWordsUpTo_length_le {S : Lang} {pSp : PolyBound}
    (hSp : ∀ n : Nat, ((allWordsOfLen n).filter (fun z => S z)).length ≤ pSp.eval n) :
    ∀ m : Nat, (sparseWordsUpTo S m).length ≤ (m + 1) * pSp.eval m
  | 0 => by simpa [sparseWordsUpTo] using hSp 0
  | m + 1 => by
    have ih := sparseWordsUpTo_length_le hSp m
    have hm := hSp (m + 1)
    have hmono : pSp.eval m ≤ pSp.eval (m + 1) := pSp.mono (Nat.le_succ m)
    have hmul : (m + 1) * pSp.eval m ≤ (m + 1) * pSp.eval (m + 1) :=
      Nat.mul_le_mul_left (m + 1) hmono
    have hsu : (m + 1 + 1) * pSp.eval (m + 1) = (m + 1) * pSp.eval (m + 1) + pSp.eval (m + 1) := by
      ring
    simp only [sparseWordsUpTo, List.length_append]; omega

/-- Helper: `inKeys` query-substitution lemma for `inP_inlineOracle_withCtx`. -/
theorem inKeys_subSpec (tblFn : Word → Word) (bTbl : PolyBound)
    (htblLen : ∀ u, (tblFn u).length ≤ bTbl.eval u.length) (S_poly : PolyBound) :
    let subAt : Nat → OracleWordProg := fun d =>
      .listAny (.ctxAt d) (.eqWord (.fst (.var 0)) (.var 1))
    (∀ d, (subAt d).IsOracleFree = true) ∧
    ∀ (u : Word) (pref suf env : List Word) (x' q : Word),
      q.length ≤ S_poly.eval u.length →
      (evalProg emptyOracle (pref ++ tblFn u :: suf) (q :: env) x' (subAt pref.length)).val =
        [inKeys (tblFn u) q] ∧
      (evalProg emptyOracle (pref ++ tblFn u :: suf) (q :: env) x' (subAt pref.length)).steps ≤
        ((bTbl.mul ((bTbl.add S_poly).add (PolyBound.const 6))).add
          (bTbl.add (PolyBound.const 4))).eval u.length := by
  refine ⟨fun _ => rfl, fun u pref suf env x' q hq => ?_⟩
  have hctx : (pref ++ tblFn u :: suf).getD pref.length [] = tblFn u := by
    rw [list_getD_lt _ _ _ (by simp), List.getElem_append_right (Nat.le_refl _)]; simp
  have hfoldVal : wordToBool (evalListFold false (fun w =>
      evalProg emptyOracle (pref ++ tblFn u :: suf) (w :: q :: env) x'
        (.eqWord (.fst (.var 0)) (.var 1))) (unpackList (tblFn u))).val = inKeys (tblFn u) q := by
    apply Bool.eq_iff_iff.mpr
    rw [evalListFold_false_iff]
    simp only [inKeys, List.any_eq_true, evalProg, List.getD_cons_zero, List.getD_cons_succ,
      wordToBool_singleton, decide_eq_true_eq]
  have hlen1 := evalListFold_val_length false (fun w =>
      evalProg emptyOracle (pref ++ tblFn u :: suf) (w :: q :: env) x'
        (.eqWord (.fst (.var 0)) (.var 1))) (unpackList (tblFn u))
  have hvalEq : (evalListFold false (fun w =>
      evalProg emptyOracle (pref ++ tblFn u :: suf) (w :: q :: env) x'
        (.eqWord (.fst (.var 0)) (.var 1))) (unpackList (tblFn u))).val = [inKeys (tblFn u) q] := by
    rcases hvs : (evalListFold false _ (unpackList (tblFn u))).val with _ | ⟨b, tl⟩
    · simp [hvs] at hlen1
    · cases tl with
      | cons _ _ => simp [hvs] at hlen1
      | nil => rw [hvs] at hfoldVal; simp [wordToBool_singleton] at hfoldVal; rw [hfoldVal]
  simp only [evalProg, hctx]
  refine ⟨hvalEq, ?_⟩
  have hstepEl : ∀ w ∈ unpackList (tblFn u),
      (evalProg emptyOracle (pref ++ tblFn u :: suf) (w :: q :: env) x'
        (.eqWord (.fst (.var 0)) (.var 1))).steps ≤
        ((bTbl.add S_poly).add (PolyBound.const 6)).eval u.length := by
    intro w hw
    have hwl : w.length ≤ bTbl.eval u.length :=
      Nat.le_trans (mem_unpackList_length_le hw) (htblLen u)
    have h1 := bTbl.le_add S_poly u.length
    have h2 := (bTbl.add S_poly).le_add (PolyBound.const 6) u.length
    simp only [PolyBound.eval_const] at h2
    simp only [evalProg, List.getD_cons_zero, List.getD_cons_succ]; omega
  have hfs := evalListFold_steps_le false _ _ (unpackList (tblFn u)) hstepEl
  simp only [evalProg] at hfs
  have hunp : (unpackList (tblFn u)).length ≤ bTbl.eval u.length :=
    Nat.le_trans (unpackList_length_le _) (htblLen u)
  have hmul : (unpackList (tblFn u)).length *
      ((bTbl.add S_poly).add (PolyBound.const 6)).eval u.length ≤
      (bTbl.mul ((bTbl.add S_poly).add (PolyBound.const 6))).eval u.length := by
    rw [← PolyBound.eval_mul]; exact Nat.mul_le_mul_right _ hunp
  have ha1 := (bTbl.mul ((bTbl.add S_poly).add (PolyBound.const 6))).le_add
    (bTbl.add (PolyBound.const 4)) u.length
  have ha2 := bTbl.le_add (PolyBound.const 4) u.length
  simp only [PolyBound.eval_const] at ha2
  have := htblLen u; omega

/-- **Ko–Schöning (1985), Flagship Theorem 3A (`ks85_sparse_np_subset_low2`):**
Every sparse language in `NP` belongs to the second level of Schöning's Low Hierarchy:
`NP ∩ SPARSE ⊆ L_2` (`Σ_2^{P, S} = Σ_2^P`).

Constructive proof: existentially guess the polynomial-size witness-certified census table
`witTbl = [(s₁, w₁), ..., (s_k, w_k)]` of all strings in `S` of length `≤ M(|x|)`, verify every
entry deterministically in `P`, and fold `∀`-exhaustiveness (`z ∉ keys(witTbl) → ¬ V_S(z, w)`)
directly into the single `∀` quantifier block of `Σ_2^P`. -/
theorem ks85_sparse_np_subset_low2 {S : Lang} (hNP : InNP S) (hSp : IsSparse S) : InLow 2 S := by
  refine ⟨hNP, fun L hL => ?_⟩
  obtain ⟨p₁, p₂, R, ⟨pR, bR, hRsteps, hRdec⟩, hLeq⟩ := inSigmaP_two_dest hL
  obtain ⟨pV, V, hVinP, hSiff⟩ := hNP
  obtain ⟨pSp, hSpBd⟩ := hSp
  let argMax : PolyBound :=
    (((PolyBound.lin.mul (PolyBound.const 2)).add (p₁.mul (PolyBound.const 2))).add p₂).add
      (PolyBound.const 4)
  let M_poly : PolyBound := bR.comp argMax
  let wPoly : PolyBound := pV.comp M_poly
  let entryPoly : PolyBound := ((M_poly.mul (PolyBound.const 2)).add wPoly).add (PolyBound.const 2)
  let countPoly : PolyBound := (M_poly.add (PolyBound.const 1)).mul (pSp.comp M_poly)
  let tblPoly : PolyBound :=
    countPoly.mul ((entryPoly.mul (PolyBound.const 2)).add (PolyBound.const 2))
  let P₁ : PolyBound := ((p₁.mul (PolyBound.const 2)).add tblPoly).add (PolyBound.const 2)
  let P₂ : PolyBound :=
    ((p₂.mul (PolyBound.const 2)).add ((M_poly.mul (PolyBound.const 2)).add wPoly)).add
      (PolyBound.const 4)
  let getX : Word → Word := fun u => fstWord u
  let getY1 : Word → Word := fun u => fstWord (fstWord (sndWord u))
  let getTbl : Word → Word := fun u => sndWord (fstWord (sndWord u))
  let getY2 : Word → Word := fun u => fstWord (sndWord (sndWord u))
  let getZ : Word → Word := fun u => fstWord (sndWord (sndWord (sndWord u)))
  let getW : Word → Word := fun u => sndWord (sndWord (sndWord (sndWord u)))
  let getArg : Word → Word := fun u => pair3 (getX u) (getY1 u) (getY2 u)
  let validEntry : Lang := fun v =>
    let e := sndWord v
    decide ((sndWord e).length ≤ pV.eval (fstWord e).length) && V (pairWord (fstWord e) (sndWord e))
  let R_sim : Lang := fun u =>
    decide ((getY1 u).length ≤ p₁.eval (getX u).length) &&
    (unpackList (getTbl u)).all (fun e => validEntry (pairWord [] e)) &&
    ((!(decide ((getZ u).length ≤ M_poly.eval (getX u).length) &&
        decide ((getW u).length ≤ pV.eval (getZ u).length) &&
        !(inKeys (getTbl u) (getZ u)))) ||
      compLang V (pairWord (getZ u) (getW u))) &&
    ((!decide ((getY2 u).length ≤ p₂.eval (getX u).length)) ||
      wordToBool (evalProg (inKeys (getTbl u)) [] [] (getArg u) pR).val)
  have hRsimInP : InP R_sim := by
    have hFPx : InFP getX := inFP_fst inFP_id
    have hFPy1 : InFP getY1 := inFP_fst (inFP_fst (inFP_snd inFP_id))
    have hFPtbl : InFP getTbl := inFP_snd (inFP_fst (inFP_snd inFP_id))
    have hFPy2 : InFP getY2 := inFP_fst (inFP_snd (inFP_snd inFP_id))
    have hFPz : InFP getZ := inFP_fst (inFP_snd (inFP_snd (inFP_snd inFP_id)))
    have hFPw : InFP getW := inFP_snd (inFP_snd (inFP_snd (inFP_snd inFP_id)))
    have hFParg : InFP getArg := inFP_pair3 hFPx hFPy1 hFPy2
    have hFPempty : InFP (fun _ : Word => ([] : Word)) :=
      ⟨⟨.constWord [], rfl⟩, PolyBound.const 1, fun _ => by simp [evalProg], fun _ => rfl⟩
    have hValidInP : InP validEntry :=
      inPOracle_and (inP_lenLe pV (inFP_snd (inFP_snd inFP_id)) (inFP_fst (inFP_snd inFP_id)))
        (inP_comp_inFP hVinP (inFP_pair (inFP_fst (inFP_snd inFP_id)) (inFP_snd (inFP_snd inFP_id))))
    have htblLen : ∀ u, (getTbl u).length ≤ PolyBound.lin.eval u.length := fun u => by
      have h1 := sndWord_length_le (fstWord (sndWord u))
      have h2 := fstWord_length_le (sndWord u); have h3 := sndWord_length_le u
      simp only [PolyBound.eval_lin, getTbl]; omega
    let bArg := (PolyBound.lin.mul (PolyBound.const 6)).add (PolyBound.const 4)
    have hargLen : ∀ u, (getArg u).length ≤ bArg.eval u.length := fun u => by
      have hx := fstWord_length_le u
      have hy1 : (getY1 u).length ≤ u.length :=
        Nat.le_trans (fstWord_length_le _) (Nat.le_trans (fstWord_length_le _) (sndWord_length_le u))
      have hy2 : (getY2 u).length ≤ u.length :=
        Nat.le_trans (fstWord_length_le _) (Nat.le_trans (sndWord_length_le _) (sndWord_length_le u))
      have ha := (PolyBound.lin.mul (PolyBound.const 6)).le_add (PolyBound.const 4) u.length
      rw [← PolyBound.eval_mul] at ha; simp only [PolyBound.eval_lin, PolyBound.eval_const] at ha
      simp only [getArg, getX, pair3, pairWord_length, bArg]; omega
    have ⟨hsubFree, hsubSpec⟩ := inKeys_subSpec getTbl PolyBound.lin htblLen (bR.comp bArg)
    have hInl : InP (fun u =>
        wordToBool (evalProg (inKeys (getTbl u)) [] [] (getArg u) pR).val) :=
      inP_inlineOracle_withCtx pR bR hRsteps inKeys
        (fun d => .listAny (.ctxAt d) (.eqWord (.fst (.var 0)) (.var 1))) hsubFree
        getTbl getArg hFPtbl hFParg bArg hargLen _ hsubSpec
    have hc1 := inP_lenLe p₁ hFPy1 hFPx
    have hc2 := inP_listAll_withParam hFPtbl hFPempty hValidInP
    have hc3 := inP_imp
      (inPOracle_and (inPOracle_and (inP_lenLe M_poly hFPz hFPx) (inP_lenLe pV hFPw hFPz))
        (inPOracle_compLang (inP_inKeys hFPtbl hFPz)))
      (inP_comp_inFP (inPOracle_compLang hVinP) (inFP_pair hFPz hFPw))
    have hc4 := inP_imp (inP_lenLe p₂ hFPy2 hFPx) hInl
    exact inPOracle_and (inPOracle_and (inPOracle_and hc1 hc2) hc3) hc4
  have hArgBound : ∀ (x y₁ y₂ : Word),
      y₁.length ≤ p₁.eval x.length → y₂.length ≤ p₂.eval x.length →
      (pair3 x y₁ y₂).length ≤ argMax.eval x.length := by
    intro x y₁ y₂ hy₁ hy₂
    simp only [pair3, pairWord_length]
    have h1 := (PolyBound.lin.mul (PolyBound.const 2)).le_add (p₁.mul (PolyBound.const 2)) x.length
    have h2 := ((PolyBound.lin.mul (PolyBound.const 2)).add (p₁.mul (PolyBound.const 2))).le_add
      p₂ x.length
    have h3 := (((PolyBound.lin.mul (PolyBound.const 2)).add (p₁.mul (PolyBound.const 2))).add
      p₂).le_add (PolyBound.const 4) x.length
    rw [← PolyBound.eval_mul, ← PolyBound.eval_mul] at h1
    simp only [PolyBound.eval_lin, PolyBound.eval_const] at h1 h2 h3
    dsimp only [argMax]; omega
  refine inSigmaP_two_of_prenex (p₁ := P₁) (p₂ := P₂) hRsimInP (fun x => ?_)
  rw [hLeq x]
  constructor
  · rintro ⟨y₁, hy₁, hall2⟩
    let M := M_poly.eval x.length
    have hWit : ∀ s : Word, ∃ w : Word, S s = true → w.length ≤ pV.eval s.length ∧ V (pairWord s w) = true :=
      fun s => by
        cases hSs : S s
        · exact ⟨[], fun h => by cases h⟩
        · obtain ⟨w, hw, hVw⟩ := (hSiff s).mp hSs; exact ⟨w, fun _ => ⟨hw, hVw⟩⟩
    let mkE : Word → Word := fun s => pairWord s (Classical.choose (hWit s))
    let entries : List Word := (sparseWordsUpTo S M).map mkE
    let tbl : Word := packList entries
    have hELen : ∀ e ∈ entries, e.length ≤ entryPoly.eval x.length := by
      intro e he
      rcases List.mem_map.mp he with ⟨s, hs, rfl⟩
      have ⟨hsl, hSs⟩ := (mem_sparseWordsUpTo S M s).mp hs
      have ⟨hwl, _⟩ := Classical.choose_spec (hWit s) hSs
      have hwl' : (Classical.choose (hWit s)).length ≤ wPoly.eval x.length :=
        Nat.le_trans hwl (Nat.le_trans (pV.mono hsl) (pV.le_comp M_poly x.length))
      simp only [mkE, pairWord_length]
      have h1 := (M_poly.mul (PolyBound.const 2)).le_add wPoly x.length
      have h2 := ((M_poly.mul (PolyBound.const 2)).add wPoly).le_add (PolyBound.const 2) x.length
      rw [← PolyBound.eval_mul] at h1; simp only [PolyBound.eval_const] at h1 h2
      dsimp only [entryPoly, M]; omega
    have htblLe : tbl.length ≤ tblPoly.eval x.length := by
      have hp := packList_length_le (entryPoly.eval x.length) entries hELen
      have hcnt : entries.length ≤ countPoly.eval x.length := by
        simp only [entries, List.length_map]
        have hsp := sparseWordsUpTo_length_le hSpBd M
        dsimp only [countPoly]; rw [← PolyBound.eval_mul]
        refine Nat.le_trans hsp (Nat.mul_le_mul ?_ (pSp.le_comp M_poly x.length))
        have h1 := M_poly.le_add (PolyBound.const 1) x.length
        simp only [PolyBound.eval_const] at h1; omega
      dsimp only [tbl, tblPoly]; rw [← PolyBound.eval_mul]
      refine Nat.le_trans hp (Nat.mul_le_mul hcnt ?_)
      have h1 := (entryPoly.mul (PolyBound.const 2)).le_add (PolyBound.const 2) x.length
      rw [← PolyBound.eval_mul] at h1; simp only [PolyBound.eval_const] at h1; omega
    have hY1le : (pairWord y₁ tbl).length ≤ P₁.eval x.length := by
      rw [pairWord_length]
      have h1 := (p₁.mul (PolyBound.const 2)).le_add tblPoly x.length
      have h2 := ((p₁.mul (PolyBound.const 2)).add tblPoly).le_add (PolyBound.const 2) x.length
      rw [← PolyBound.eval_mul] at h1; simp only [PolyBound.eval_const] at h1 h2
      dsimp only [P₁]; omega
    have hTblEq : ∀ z : Word, z.length ≤ M → inKeys tbl z = S z := by
      intro z hz
      apply Bool.eq_iff_iff.mpr
      simp only [inKeys, tbl, unpackList_packList, entries, List.any_eq_true, List.mem_map,
        decide_eq_true_eq]
      constructor
      · rintro ⟨_, ⟨s, hs, rfl⟩, hfs⟩
        simp only [mkE, fstWord_pairWord] at hfs; subst hfs
        exact ((mem_sparseWordsUpTo S M s).mp hs).2
      · intro hSz
        exact ⟨mkE z, ⟨z, (mem_sparseWordsUpTo S M z).mpr ⟨hz, hSz⟩, rfl⟩,
          by simp [mkE]⟩
    refine ⟨pairWord y₁ tbl, hY1le, fun Y₂ _ => ?_⟩
    set y₂ := fstWord Y₂; set z := fstWord (sndWord Y₂); set w := sndWord (sndWord Y₂)
    simp only [R_sim, getX, getY1, getTbl, getY2, getZ, getW, getArg, pair3, fstWord_pairWord,
      sndWord_pairWord, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not, compLang]
    refine ⟨⟨⟨hy₁, ?_⟩, ?_⟩, ?_⟩
    · rw [List.all_eq_true]
      intro e he
      simp only [tbl, unpackList_packList, entries, List.mem_map] at he
      rcases he with ⟨s, hs, rfl⟩
      have hSs := ((mem_sparseWordsUpTo S M s).mp hs).2
      have ⟨hwl, hVs⟩ := Classical.choose_spec (hWit s) hSs
      simp [validEntry, mkE, hwl, hVs]
    · by_cases hpre : z.length ≤ M ∧ w.length ≤ pV.eval z.length ∧ inKeys tbl z = false
      · right
        have hSz : S z = false := by rw [← hTblEq z hpre.1, hpre.2.2]
        cases hVz : V (pairWord z w) with
        | false => rfl
        | true =>
          have hSt := (hSiff z).mpr ⟨w, hpre.2.1, hVz⟩; rw [hSz] at hSt; cases hSt
      · left; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false']
        by_cases h1 : z.length ≤ M
        · by_cases h2 : w.length ≤ pV.eval z.length
          · right; cases hk : inKeys tbl z
            · exact False.elim (hpre ⟨h1, h2, hk⟩)
            · rfl
          · exact Or.inl (Or.inr h2)
        · exact Or.inl (Or.inl h1)
    · by_cases hy₂ : y₂.length ≤ p₂.eval x.length
      · right
        have hst : (evalProg (inKeys tbl) [] [] (pair3 x y₁ y₂) pR).steps ≤ M :=
          Nat.le_trans (hRsteps _ _)
            (Nat.le_trans (bR.mono (hArgBound x y₁ y₂ hy₁ hy₂)) (bR.le_comp argMax x.length))
        have hcongr := evalProg_oracle_congr_len (inKeys tbl) S [] []
          (pair3 x y₁ y₂) pR (fun q hq => hTblEq q (Nat.le_trans hq hst))
        dsimp only [pair3, y₂] at hcongr
        rw [hcongr, hRdec]; exact hall2 y₂ hy₂
      · exact Or.inl hy₂
  · rintro ⟨Y₁, _, hall2⟩
    set y₁ := fstWord Y₁ with hy₁_def; set tbl := sndWord Y₁ with htbl_def
    have hP2fit : ∀ (y₂ z w : Word),
        y₂.length ≤ p₂.eval x.length → z.length ≤ M_poly.eval x.length →
        w.length ≤ wPoly.eval x.length → (pair3 y₂ z w).length ≤ P₂.eval x.length := by
      intro y₂ z w hy₂ hz hwl
      simp only [pair3, pairWord_length]
      have h1 := (M_poly.mul (PolyBound.const 2)).le_add wPoly x.length
      have h2 := (p₂.mul (PolyBound.const 2)).le_add
        ((M_poly.mul (PolyBound.const 2)).add wPoly) x.length
      have h3 := ((p₂.mul (PolyBound.const 2)).add
        ((M_poly.mul (PolyBound.const 2)).add wPoly)).le_add (PolyBound.const 4) x.length
      rw [← PolyBound.eval_mul] at h1 h2; simp only [PolyBound.eval_const] at h1 h2 h3
      dsimp only [P₂]; omega
    have h0 := hall2 (pair3 [] [] []) (hP2fit [] [] [] (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    simp only [R_sim, getX, getY1, getTbl, pair3, fstWord_pairWord, sndWord_pairWord,
      ← hy₁_def, ← htbl_def, Bool.and_eq_true, decide_eq_true_eq] at h0
    have hy₁ : y₁.length ≤ p₁.eval x.length := h0.1.1.1
    have hAllValid := List.all_eq_true.mp h0.1.1.2
    have hTblSound : ∀ z : Word, z.length ≤ M_poly.eval x.length → inKeys tbl z = S z := by
      intro z hz
      cases hk : inKeys tbl z with
      | true =>
        simp only [inKeys, List.any_eq_true, decide_eq_true_eq] at hk
        obtain ⟨e, he, hfe⟩ := hk
        have hve := hAllValid e he
        simp only [validEntry, sndWord_pairWord, Bool.and_eq_true, decide_eq_true_eq] at hve
        have hSt : S (fstWord e) = true := (hSiff (fstWord e)).mpr ⟨sndWord e, hve.1, hve.2⟩
        rw [hfe] at hSt; exact hSt.symm
      | false =>
        cases hSz : S z with
        | false => rfl
        | true =>
          obtain ⟨w, hw, hVw⟩ := (hSiff z).mp hSz
          have hwl : w.length ≤ wPoly.eval x.length :=
            Nat.le_trans hw (Nat.le_trans (pV.mono hz) (pV.le_comp M_poly x.length))
          have hR := hall2 (pair3 [] z w) (hP2fit [] z w (Nat.zero_le _) hz hwl)
          simp only [R_sim, getX, getTbl, getZ, getW, pair3, fstWord_pairWord, sndWord_pairWord,
            ← htbl_def, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
            Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false', compLang, hk,
            hVw] at hR
          rcases hR.1.2 with ((h1 | h2) | h3) | h4
          · exact False.elim (h1 hz)
          · exact False.elim (h2 hw)
          · cases h3
          · cases h4
    refine ⟨y₁, hy₁, fun y₂ hy₂ => ?_⟩
    have hR := hall2 (pair3 y₂ [] []) (hP2fit y₂ [] [] hy₂ (Nat.zero_le _) (Nat.zero_le _))
    simp only [R_sim, getX, getY1, getTbl, getY2, getArg, pair3, fstWord_pairWord, sndWord_pairWord,
      ← hy₁_def, ← htbl_def, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not] at hR
    have hsim := hR.2.elim (fun hbad => False.elim (hbad hy₂)) id
    have hst : (evalProg (inKeys tbl) [] [] (pair3 x y₁ y₂) pR).steps ≤ M_poly.eval x.length :=
      Nat.le_trans (hRsteps _ _)
        (Nat.le_trans (bR.mono (hArgBound x y₁ y₂ hy₁ hy₂)) (bR.le_comp argMax x.length))
    have hcongr := evalProg_oracle_congr_len (inKeys tbl) S [] []
      (pair3 x y₁ y₂) pR (fun q hq => hTblSound q (Nat.le_trans hq hst))
    dsimp only [pair3] at hcongr
    rwa [hcongr, hRdec] at hsim

/-- Corollary: every tally language in `NP` lies in `L_2` (`NP ∩ TALLY ⊆ L_2`). -/
theorem ks85_tally_np_subset_low2 {T : Lang} (hNP : InNP T) (hT : IsTally T) : InLow 2 T :=
  ks85_sparse_np_subset_low2 hNP (isTally_implies_isSparse hT)

/-- **Ko–Schöning (1985), Flagship Theorem 3B (`ks85_apt_np_subset_low2`):**
Every Almost-Polynomial-Time language in `NP` belongs to `L_2` (`NP ∩ APT ⊆ L_2`).

Proof: a `P`-time partial decider `M` decides `A` except on a sparse exception set
`E = {z | M(z) = []}`. Guessing the polynomial-size witness-certified list of positive exceptions
`E ∩ A` of length `≤ M(|x|)` and checking `∀`-exhaustiveness on `E` puts `Σ_2^{P, A} ⊆ Σ_2^P`. -/
theorem ks85_apt_np_subset_low2 {A : Lang} (hNP : InNP A) (hAPT : IsAPT A) : InLow 2 A := by
  refine ⟨hNP, fun L hL => ?_⟩
  obtain ⟨p₁, p₂, R, ⟨pR, bR, hRsteps, hRdec⟩, hLeq⟩ := inSigmaP_two_dest hL
  obtain ⟨pV, V, hVinP, hAiff⟩ := hNP
  obtain ⟨Mprog, bM, hMsteps, hMagree, ⟨pSp, hSpBd⟩⟩ := hAPT
  let Mcl : WordProg := toClosedOracleFree Mprog.1
  let isExc : Lang := fun z => (evalProg emptyOracle [] [] z Mprog.1).val.isEmpty
  let evalAPT : Word → Word → Bool := fun tbl z =>
    if isExc z then inKeys tbl z else wordToBool (evalProg emptyOracle [] [] z Mprog.1).val
  have hExcInP : InP isExc := by
    refine ⟨.isEmpty Mprog.1, bM.add (PolyBound.const 1), fun O' z => ?_, fun z => by
      simp [evalProg, isExc]⟩
    rw [(evalProg_oracleFree O' emptyOracle [] [] z (.isEmpty Mprog.1) Mprog.2).2]
    simp only [evalProg]
    have h1 := bM.le_add (PolyBound.const 1) z.length; simp only [PolyBound.eval_const] at h1
    have := hMsteps z; omega
  let argMax : PolyBound :=
    (((PolyBound.lin.mul (PolyBound.const 2)).add (p₁.mul (PolyBound.const 2))).add p₂).add
      (PolyBound.const 4)
  let M_poly : PolyBound := bR.comp argMax
  let wPoly : PolyBound := pV.comp M_poly
  let entryPoly : PolyBound := ((M_poly.mul (PolyBound.const 2)).add wPoly).add (PolyBound.const 2)
  let countPoly : PolyBound := (M_poly.add (PolyBound.const 1)).mul (pSp.comp M_poly)
  let tblPoly : PolyBound :=
    countPoly.mul ((entryPoly.mul (PolyBound.const 2)).add (PolyBound.const 2))
  let P₁ : PolyBound := ((p₁.mul (PolyBound.const 2)).add tblPoly).add (PolyBound.const 2)
  let P₂ : PolyBound :=
    ((p₂.mul (PolyBound.const 2)).add ((M_poly.mul (PolyBound.const 2)).add wPoly)).add
      (PolyBound.const 4)
  let getX : Word → Word := fun u => fstWord u
  let getY1 : Word → Word := fun u => fstWord (fstWord (sndWord u))
  let getTbl : Word → Word := fun u => sndWord (fstWord (sndWord u))
  let getY2 : Word → Word := fun u => fstWord (sndWord (sndWord u))
  let getZ : Word → Word := fun u => fstWord (sndWord (sndWord (sndWord u)))
  let getW : Word → Word := fun u => sndWord (sndWord (sndWord (sndWord u)))
  let getArg : Word → Word := fun u => pair3 (getX u) (getY1 u) (getY2 u)
  let validEntry : Lang := fun v =>
    let e := sndWord v
    decide ((sndWord e).length ≤ pV.eval (fstWord e).length) && V (pairWord (fstWord e) (sndWord e))
  let R_sim : Lang := fun u =>
    decide ((getY1 u).length ≤ p₁.eval (getX u).length) &&
    (unpackList (getTbl u)).all (fun e => validEntry (pairWord [] e)) &&
    ((!(decide ((getZ u).length ≤ M_poly.eval (getX u).length) &&
        decide ((getW u).length ≤ pV.eval (getZ u).length) &&
        isExc (getZ u) &&
        !(inKeys (getTbl u) (getZ u)))) ||
      compLang V (pairWord (getZ u) (getW u))) &&
    ((!decide ((getY2 u).length ≤ p₂.eval (getX u).length)) ||
      wordToBool (evalProg (evalAPT (getTbl u)) [] [] (getArg u) pR).val)
  have hRsimInP : InP R_sim := by
    have hFPx : InFP getX := inFP_fst inFP_id
    have hFPy1 : InFP getY1 := inFP_fst (inFP_fst (inFP_snd inFP_id))
    have hFPtbl : InFP getTbl := inFP_snd (inFP_fst (inFP_snd inFP_id))
    have hFPy2 : InFP getY2 := inFP_fst (inFP_snd (inFP_snd inFP_id))
    have hFPz : InFP getZ := inFP_fst (inFP_snd (inFP_snd (inFP_snd inFP_id)))
    have hFPw : InFP getW := inFP_snd (inFP_snd (inFP_snd (inFP_snd inFP_id)))
    have hFParg : InFP getArg := inFP_pair3 hFPx hFPy1 hFPy2
    have hFPempty : InFP (fun _ : Word => ([] : Word)) :=
      ⟨⟨.constWord [], rfl⟩, PolyBound.const 1, fun _ => by simp [evalProg], fun _ => rfl⟩
    have hValidInP : InP validEntry :=
      inPOracle_and (inP_lenLe pV (inFP_snd (inFP_snd inFP_id)) (inFP_fst (inFP_snd inFP_id)))
        (inP_comp_inFP hVinP (inFP_pair (inFP_fst (inFP_snd inFP_id)) (inFP_snd (inFP_snd inFP_id))))
    have htblLen : ∀ u, (getTbl u).length ≤ PolyBound.lin.eval u.length := fun u => by
      have h1 := sndWord_length_le (fstWord (sndWord u))
      have h2 := fstWord_length_le (sndWord u); have h3 := sndWord_length_le u
      simp only [PolyBound.eval_lin, getTbl]; omega
    let bArg := (PolyBound.lin.mul (PolyBound.const 6)).add (PolyBound.const 4)
    have hargLen : ∀ u, (getArg u).length ≤ bArg.eval u.length := fun u => by
      have hx := fstWord_length_le u
      have hy1 : (getY1 u).length ≤ u.length :=
        Nat.le_trans (fstWord_length_le _) (Nat.le_trans (fstWord_length_le _) (sndWord_length_le u))
      have hy2 : (getY2 u).length ≤ u.length :=
        Nat.le_trans (fstWord_length_le _) (Nat.le_trans (sndWord_length_le _) (sndWord_length_le u))
      have ha := (PolyBound.lin.mul (PolyBound.const 6)).le_add (PolyBound.const 4) u.length
      rw [← PolyBound.eval_mul] at ha; simp only [PolyBound.eval_lin, PolyBound.eval_const] at ha
      simp only [getArg, getX, pair3, pairWord_length, bArg]; omega
    let S_poly : PolyBound := bR.comp bArg
    let subAt : Nat → OracleWordProg := fun d =>
      .letIn (.withInput (.var 0) Mcl.1)
        (.ite (.isEmpty (.var 0))
          (.listAny (.ctxAt d) (.eqWord (.fst (.var 0)) (.var 2)))
          (.notBool (.notBool (.var 0))))
    have hsubFree : ∀ d, (subAt d).IsOracleFree = true := fun _ => by
      simp [subAt, OracleWordProg.IsOracleFree, Mcl.2]
    let bKeys : PolyBound :=
      (PolyBound.lin.mul ((PolyBound.lin.add S_poly).add (PolyBound.const 6))).add
        (PolyBound.lin.add (PolyBound.const 4))
    let bSub : PolyBound :=
      ((((bM.comp S_poly).mul (PolyBound.const 8)).add (S_poly.mul (PolyBound.const 2))).add
        bKeys).add (PolyBound.const 20)
    have hsubSpec : ∀ (u : Word) (pref suf env : List Word) (x' q : Word),
        q.length ≤ S_poly.eval u.length →
        (evalProg emptyOracle (pref ++ getTbl u :: suf) (q :: env) x' (subAt pref.length)).val =
          [evalAPT (getTbl u) q] ∧
        (evalProg emptyOracle (pref ++ getTbl u :: suf) (q :: env) x' (subAt pref.length)).steps ≤
          bSub.eval u.length := by
      intro u pref suf env x' q hq
      have ⟨hvM, hsM⟩ := evalProg_toClosedOracleFree emptyOracle (pref ++ getTbl u :: suf) q Mprog.1
      have hMst : (evalProg emptyOracle [] [] q Mprog.1).steps ≤ (bM.comp S_poly).eval u.length :=
        Nat.le_trans (hMsteps q) (Nat.le_trans (bM.mono hq) (bM.le_comp S_poly u.length))
      have hMvlen : (evalProg emptyOracle [] [] q Mprog.1).val.length ≤ (bM.comp S_poly).eval u.length :=
        Nat.le_trans (evalProg_invariants emptyOracle [] [] q Mprog.1).2.1 hMst
      have ⟨_, hKspec⟩ := inKeys_subSpec getTbl PolyBound.lin htblLen S_poly
      have hctx : (pref ++ getTbl u :: suf).getD pref.length [] = getTbl u := by
        rw [list_getD_lt _ _ _ (by simp), List.getElem_append_right (Nat.le_refl _)]; simp
      simp only [subAt, evalProg, List.getD_cons_zero, List.getD_cons_succ, hctx,
        wordToBool_singleton]
      dsimp only [Mcl]; rw [hvM]
      cases hE : (evalProg emptyOracle [] [] q Mprog.1).val.isEmpty with
      | true =>
        simp only [↓reduceIte, evalAPT, isExc, hE]
        have hfoldVal : wordToBool (evalListFold false (fun w =>
            evalProg emptyOracle (pref ++ getTbl u :: suf)
              (w :: (evalProg emptyOracle [] [] q Mprog.1).val :: q :: env) x'
              (.eqWord (.fst (.var 0)) (.var 2))) (unpackList (getTbl u))).val =
            inKeys (getTbl u) q := by
          apply Bool.eq_iff_iff.mpr; rw [evalListFold_false_iff]
          simp only [inKeys, List.any_eq_true, evalProg, List.getD_cons_zero, List.getD_cons_succ,
            wordToBool_singleton, decide_eq_true_eq]
        have hlen1 := evalListFold_val_length false (fun w =>
            evalProg emptyOracle (pref ++ getTbl u :: suf)
              (w :: (evalProg emptyOracle [] [] q Mprog.1).val :: q :: env) x'
              (.eqWord (.fst (.var 0)) (.var 2))) (unpackList (getTbl u))
        have hvalEq : (evalListFold false (fun w =>
            evalProg emptyOracle (pref ++ getTbl u :: suf)
              (w :: (evalProg emptyOracle [] [] q Mprog.1).val :: q :: env) x'
              (.eqWord (.fst (.var 0)) (.var 2))) (unpackList (getTbl u))).val =
            [inKeys (getTbl u) q] := by
          rcases hvs : (evalListFold false _ (unpackList (getTbl u))).val with _ | ⟨b, tl⟩
          · simp [hvs] at hlen1
          · cases tl with
            | cons _ _ => simp [hvs] at hlen1
            | nil => rw [hvs] at hfoldVal; simp [wordToBool_singleton] at hfoldVal; rw [hfoldVal]
        refine ⟨hvalEq, ?_⟩
        have hstepEl : ∀ w ∈ unpackList (getTbl u),
            (evalProg emptyOracle (pref ++ getTbl u :: suf)
              (w :: (evalProg emptyOracle [] [] q Mprog.1).val :: q :: env) x'
              (.eqWord (.fst (.var 0)) (.var 2))).steps ≤
              ((PolyBound.lin.add S_poly).add (PolyBound.const 6)).eval u.length := by
          intro w hw
          have hwl : w.length ≤ PolyBound.lin.eval u.length :=
            Nat.le_trans (mem_unpackList_length_le hw) (htblLen u)
          have h1 := PolyBound.lin.le_add S_poly u.length
          have h2 := (PolyBound.lin.add S_poly).le_add (PolyBound.const 6) u.length
          simp only [PolyBound.eval_const] at h2
          simp only [evalProg, List.getD_cons_zero, List.getD_cons_succ]; omega
        have hfs := evalListFold_steps_le false _ _ (unpackList (getTbl u)) hstepEl
        simp only [evalProg, List.getD_cons_zero, List.getD_cons_succ] at hfs
        have hunp : (unpackList (getTbl u)).length ≤ PolyBound.lin.eval u.length :=
          Nat.le_trans (unpackList_length_le _) (htblLen u)
        have hmul : (unpackList (getTbl u)).length *
            ((PolyBound.lin.add S_poly).add (PolyBound.const 6)).eval u.length ≤
            (PolyBound.lin.mul ((PolyBound.lin.add S_poly).add (PolyBound.const 6))).eval u.length := by
          rw [← PolyBound.eval_mul]; exact Nat.mul_le_mul_right _ hunp
        have hk1 := (PolyBound.lin.mul ((PolyBound.lin.add S_poly).add (PolyBound.const 6))).le_add
          (PolyBound.lin.add (PolyBound.const 4)) u.length
        have hk2 := PolyBound.lin.le_add (PolyBound.const 4) u.length
        have hb1 := ((bM.comp S_poly).mul (PolyBound.const 8)).le_add
          (S_poly.mul (PolyBound.const 2)) u.length
        have hb2 := (((bM.comp S_poly).mul (PolyBound.const 8)).add
          (S_poly.mul (PolyBound.const 2))).le_add bKeys u.length
        have hb3 := ((((bM.comp S_poly).mul (PolyBound.const 8)).add
          (S_poly.mul (PolyBound.const 2))).add bKeys).le_add (PolyBound.const 20) u.length
        rw [← PolyBound.eval_mul, ← PolyBound.eval_mul] at hb1
        simp only [PolyBound.eval_lin, PolyBound.eval_const] at hk2 hb1 hb2 hb3
        have := htblLen u; simp only [PolyBound.eval_lin] at this
        dsimp only [bSub, bKeys] at hb2 hb3 ⊢; omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, evalAPT, isExc, hE, Bool.not_not]
        refine ⟨trivial, ?_⟩
        have hb1 := ((bM.comp S_poly).mul (PolyBound.const 8)).le_add
          (S_poly.mul (PolyBound.const 2)) u.length
        have hb2 := (((bM.comp S_poly).mul (PolyBound.const 8)).add
          (S_poly.mul (PolyBound.const 2))).le_add bKeys u.length
        have hb3 := ((((bM.comp S_poly).mul (PolyBound.const 8)).add
          (S_poly.mul (PolyBound.const 2))).add bKeys).le_add (PolyBound.const 20) u.length
        rw [← PolyBound.eval_mul, ← PolyBound.eval_mul] at hb1
        simp only [PolyBound.eval_const] at hb1 hb2 hb3
        dsimp only [bSub]; omega
    have hInl : InP (fun u =>
        wordToBool (evalProg (evalAPT (getTbl u)) [] [] (getArg u) pR).val) :=
      inP_inlineOracle_withCtx pR bR hRsteps evalAPT subAt hsubFree
        getTbl getArg hFPtbl hFParg bArg hargLen bSub hsubSpec
    have hc1 := inP_lenLe p₁ hFPy1 hFPx
    have hc2 := inP_listAll_withParam hFPtbl hFPempty hValidInP
    have hc3 := inP_imp
      (inPOracle_and
        (inPOracle_and (inPOracle_and (inP_lenLe M_poly hFPz hFPx) (inP_lenLe pV hFPw hFPz))
          (inP_comp_inFP hExcInP hFPz))
        (inPOracle_compLang (inP_inKeys hFPtbl hFPz)))
      (inP_comp_inFP (inPOracle_compLang hVinP) (inFP_pair hFPz hFPw))
    have hc4 := inP_imp (inP_lenLe p₂ hFPy2 hFPx) hInl
    exact inPOracle_and (inPOracle_and (inPOracle_and hc1 hc2) hc3) hc4
  have hArgBound : ∀ (x y₁ y₂ : Word),
      y₁.length ≤ p₁.eval x.length → y₂.length ≤ p₂.eval x.length →
      (pair3 x y₁ y₂).length ≤ argMax.eval x.length := by
    intro x y₁ y₂ hy₁ hy₂
    simp only [pair3, pairWord_length]
    have h1 := (PolyBound.lin.mul (PolyBound.const 2)).le_add (p₁.mul (PolyBound.const 2)) x.length
    have h2 := ((PolyBound.lin.mul (PolyBound.const 2)).add (p₁.mul (PolyBound.const 2))).le_add
      p₂ x.length
    have h3 := (((PolyBound.lin.mul (PolyBound.const 2)).add (p₁.mul (PolyBound.const 2))).add
      p₂).le_add (PolyBound.const 4) x.length
    rw [← PolyBound.eval_mul, ← PolyBound.eval_mul] at h1
    simp only [PolyBound.eval_lin, PolyBound.eval_const] at h1 h2 h3
    dsimp only [argMax]; omega
  refine inSigmaP_two_of_prenex (p₁ := P₁) (p₂ := P₂) hRsimInP (fun x => ?_)
  rw [hLeq x]
  constructor
  · rintro ⟨y₁, hy₁, hall2⟩
    let M := M_poly.eval x.length
    let posExc : Lang := fun z => isExc z && A z
    have hSpPos : ∀ n : Nat, ((allWordsOfLen n).filter (fun z => posExc z)).length ≤ pSp.eval n := by
      intro n
      have hsub : ((allWordsOfLen n).filter (fun z => posExc z)).length ≤
          ((allWordsOfLen n).filter (fun z => isExc z)).length := by
        have hgo : ∀ ws : List Word, (ws.filter (fun z => isExc z && A z)).length ≤
            (ws.filter (fun z => isExc z)).length := fun ws => by
          induction ws with
          | nil => simp
          | cons a tl ih =>
            simp only [List.filter_cons]
            cases h1 : isExc a <;> cases h2 : A a <;> simp <;> omega
        exact hgo (allWordsOfLen n)
      exact Nat.le_trans hsub (hSpBd n)
    have hWit : ∀ s : Word, ∃ w : Word,
        A s = true → w.length ≤ pV.eval s.length ∧ V (pairWord s w) = true := fun s => by
      cases hAs : A s
      · exact ⟨[], fun h => by cases h⟩
      · obtain ⟨w, hw, hVw⟩ := (hAiff s).mp hAs; exact ⟨w, fun _ => ⟨hw, hVw⟩⟩
    let mkE : Word → Word := fun s => pairWord s (Classical.choose (hWit s))
    let entries : List Word := (sparseWordsUpTo posExc M).map mkE
    let tbl : Word := packList entries
    have hELen : ∀ e ∈ entries, e.length ≤ entryPoly.eval x.length := by
      intro e he
      rcases List.mem_map.mp he with ⟨s, hs, rfl⟩
      have ⟨hsl, hps⟩ := (mem_sparseWordsUpTo posExc M s).mp hs
      have hAs : A s = true := (Bool.and_eq_true .. |>.mp hps).2
      have ⟨hwl, _⟩ := Classical.choose_spec (hWit s) hAs
      have hwl' : (Classical.choose (hWit s)).length ≤ wPoly.eval x.length :=
        Nat.le_trans hwl (Nat.le_trans (pV.mono hsl) (pV.le_comp M_poly x.length))
      simp only [mkE, pairWord_length]
      have h1 := (M_poly.mul (PolyBound.const 2)).le_add wPoly x.length
      have h2 := ((M_poly.mul (PolyBound.const 2)).add wPoly).le_add (PolyBound.const 2) x.length
      rw [← PolyBound.eval_mul] at h1; simp only [PolyBound.eval_const] at h1 h2
      dsimp only [entryPoly, M]; omega
    have htblLe : tbl.length ≤ tblPoly.eval x.length := by
      have hp := packList_length_le (entryPoly.eval x.length) entries hELen
      have hcnt : entries.length ≤ countPoly.eval x.length := by
        simp only [entries, List.length_map]
        have hsp := sparseWordsUpTo_length_le hSpPos M
        dsimp only [countPoly]; rw [← PolyBound.eval_mul]
        refine Nat.le_trans hsp (Nat.mul_le_mul ?_ (pSp.le_comp M_poly x.length))
        have h1 := M_poly.le_add (PolyBound.const 1) x.length
        simp only [PolyBound.eval_const] at h1; omega
      dsimp only [tbl, tblPoly]; rw [← PolyBound.eval_mul]
      refine Nat.le_trans hp (Nat.mul_le_mul hcnt ?_)
      have h1 := (entryPoly.mul (PolyBound.const 2)).le_add (PolyBound.const 2) x.length
      rw [← PolyBound.eval_mul] at h1; simp only [PolyBound.eval_const] at h1; omega
    have hY1le : (pairWord y₁ tbl).length ≤ P₁.eval x.length := by
      rw [pairWord_length]
      have h1 := (p₁.mul (PolyBound.const 2)).le_add tblPoly x.length
      have h2 := ((p₁.mul (PolyBound.const 2)).add tblPoly).le_add (PolyBound.const 2) x.length
      rw [← PolyBound.eval_mul] at h1; simp only [PolyBound.eval_const] at h1 h2
      dsimp only [P₁]; omega
    have hTblEq : ∀ z : Word, z.length ≤ M → evalAPT tbl z = A z := by
      intro z hz
      simp only [evalAPT]
      cases hEz : isExc z with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hne : (evalProg emptyOracle [] [] z Mprog.1).val ≠ [] := fun heq => by
          simp [isExc, heq] at hEz
        exact hMagree z hne
      | true =>
        simp only [↓reduceIte]
        apply Bool.eq_iff_iff.mpr
        simp only [inKeys, tbl, unpackList_packList, entries, List.any_eq_true, List.mem_map,
          decide_eq_true_eq]
        constructor
        · rintro ⟨_, ⟨s, hs, rfl⟩, hfs⟩
          simp only [mkE, fstWord_pairWord] at hfs; subst hfs
          exact (Bool.and_eq_true .. |>.mp ((mem_sparseWordsUpTo posExc M s).mp hs).2).2
        · intro hAz
          exact ⟨mkE z, ⟨z, (mem_sparseWordsUpTo posExc M z).mpr
            ⟨hz, by simp [posExc, hEz, hAz]⟩, rfl⟩, by simp [mkE]⟩
    refine ⟨pairWord y₁ tbl, hY1le, fun Y₂ _ => ?_⟩
    set y₂ := fstWord Y₂; set z := fstWord (sndWord Y₂); set w := sndWord (sndWord Y₂)
    simp only [R_sim, getX, getY1, getTbl, getY2, getZ, getW, getArg, pair3, fstWord_pairWord,
      sndWord_pairWord, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not, compLang]
    refine ⟨⟨⟨hy₁, ?_⟩, ?_⟩, ?_⟩
    · rw [List.all_eq_true]; intro e he
      simp only [tbl, unpackList_packList, entries, List.mem_map] at he
      rcases he with ⟨s, hs, rfl⟩
      have hAs := (Bool.and_eq_true .. |>.mp ((mem_sparseWordsUpTo posExc M s).mp hs).2).2
      have ⟨hwl, hVs⟩ := Classical.choose_spec (hWit s) hAs
      simp [validEntry, mkE, hwl, hVs]
    · by_cases hpre : z.length ≤ M ∧ w.length ≤ pV.eval z.length ∧ isExc z = true ∧ inKeys tbl z = false
      · right
        have hAz : A z = false := by
          have := hTblEq z hpre.1; simp [evalAPT, hpre.2.2.1, hpre.2.2.2] at this; exact this
        cases hVz : V (pairWord z w) with
        | false => rfl
        | true => have hAt := (hAiff z).mpr ⟨w, hpre.2.1, hVz⟩; rw [hAz] at hAt; cases hAt
      · left; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false']
        by_cases h1 : z.length ≤ M
        · by_cases h2 : w.length ≤ pV.eval z.length
          · cases h3 : isExc z
            · exact Or.inl (Or.inr rfl)
            · right; cases h4 : inKeys tbl z
              · exact False.elim (hpre ⟨h1, h2, h3, h4⟩)
              · rfl
          · exact Or.inl (Or.inl (Or.inr h2))
        · exact Or.inl (Or.inl (Or.inl h1))
    · by_cases hy₂ : y₂.length ≤ p₂.eval x.length
      · right
        have hst : (evalProg (evalAPT tbl) [] [] (pair3 x y₁ y₂) pR).steps ≤ M :=
          Nat.le_trans (hRsteps _ _)
            (Nat.le_trans (bR.mono (hArgBound x y₁ y₂ hy₁ hy₂)) (bR.le_comp argMax x.length))
        have hcongr := evalProg_oracle_congr_len (evalAPT tbl) A [] []
          (pair3 x y₁ y₂) pR (fun q hq => hTblEq q (Nat.le_trans hq hst))
        dsimp only [pair3, y₂] at hcongr
        rw [hcongr, hRdec]; exact hall2 y₂ hy₂
      · exact Or.inl hy₂
  · rintro ⟨Y₁, _, hall2⟩
    set y₁ := fstWord Y₁ with hy₁_def; set tbl := sndWord Y₁ with htbl_def
    have hP2fit : ∀ (y₂ z w : Word),
        y₂.length ≤ p₂.eval x.length → z.length ≤ M_poly.eval x.length →
        w.length ≤ wPoly.eval x.length → (pair3 y₂ z w).length ≤ P₂.eval x.length := by
      intro y₂ z w hy₂ hz hwl
      simp only [pair3, pairWord_length]
      have h1 := (M_poly.mul (PolyBound.const 2)).le_add wPoly x.length
      have h2 := (p₂.mul (PolyBound.const 2)).le_add
        ((M_poly.mul (PolyBound.const 2)).add wPoly) x.length
      have h3 := ((p₂.mul (PolyBound.const 2)).add
        ((M_poly.mul (PolyBound.const 2)).add wPoly)).le_add (PolyBound.const 4) x.length
      rw [← PolyBound.eval_mul] at h1 h2; simp only [PolyBound.eval_const] at h1 h2 h3
      dsimp only [P₂]; omega
    have h0 := hall2 (pair3 [] [] []) (hP2fit [] [] [] (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    simp only [R_sim, getX, getY1, getTbl, pair3, fstWord_pairWord, sndWord_pairWord,
      ← hy₁_def, ← htbl_def, Bool.and_eq_true, decide_eq_true_eq] at h0
    have hy₁ : y₁.length ≤ p₁.eval x.length := h0.1.1.1
    have hAllValid := List.all_eq_true.mp h0.1.1.2
    have hTblSound : ∀ z : Word, z.length ≤ M_poly.eval x.length → evalAPT tbl z = A z := by
      intro z hz
      simp only [evalAPT]
      cases hEz : isExc z with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hne : (evalProg emptyOracle [] [] z Mprog.1).val ≠ [] := fun heq => by
          simp [isExc, heq] at hEz
        exact hMagree z hne
      | true =>
        simp only [↓reduceIte]
        cases hk : inKeys tbl z with
        | true =>
          simp only [inKeys, List.any_eq_true, decide_eq_true_eq] at hk
          obtain ⟨e, he, hfe⟩ := hk
          have hve := hAllValid e he
          simp only [validEntry, sndWord_pairWord, Bool.and_eq_true, decide_eq_true_eq] at hve
          have hAt : A (fstWord e) = true := (hAiff (fstWord e)).mpr ⟨sndWord e, hve.1, hve.2⟩
          rw [hfe] at hAt; exact hAt.symm
        | false =>
          cases hAz : A z with
          | false => rfl
          | true =>
            obtain ⟨w, hw, hVw⟩ := (hAiff z).mp hAz
            have hwl : w.length ≤ wPoly.eval x.length :=
              Nat.le_trans hw (Nat.le_trans (pV.mono hz) (pV.le_comp M_poly x.length))
            have hR := hall2 (pair3 [] z w) (hP2fit [] z w (Nat.zero_le _) hz hwl)
            simp only [R_sim, getX, getTbl, getZ, getW, pair3, fstWord_pairWord, sndWord_pairWord,
              ← htbl_def, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
              Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false', compLang,
              hEz, hk, hVw] at hR
            rcases hR.1.2 with (((h1 | h2) | h3) | h4) | h5
            · exact False.elim (h1 hz)
            · exact False.elim (h2 hw)
            · cases h3
            · cases h4
            · cases h5
    refine ⟨y₁, hy₁, fun y₂ hy₂ => ?_⟩
    have hR := hall2 (pair3 y₂ [] []) (hP2fit y₂ [] [] hy₂ (Nat.zero_le _) (Nat.zero_le _))
    simp only [R_sim, getX, getY1, getTbl, getY2, getArg, pair3, fstWord_pairWord, sndWord_pairWord,
      ← hy₁_def, ← htbl_def, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not] at hR
    have hsim := hR.2.elim (fun hbad => False.elim (hbad hy₂)) id
    have hst : (evalProg (evalAPT tbl) [] [] (pair3 x y₁ y₂) pR).steps ≤ M_poly.eval x.length :=
      Nat.le_trans (hRsteps _ _)
        (Nat.le_trans (bR.mono (hArgBound x y₁ y₂ hy₁ hy₂)) (bR.le_comp argMax x.length))
    have hcongr := evalProg_oracle_congr_len (evalAPT tbl) A [] []
      (pair3 x y₁ y₂) pR (fun q hq => hTblSound q (Nat.le_trans hq hst))
    dsimp only [pair3] at hcongr
    rwa [hcongr, hRdec] at hsim

/-- Helper bounding the length of `packList (allWordsUpTo (c * Nat.log 2 (n + 1) + c))` by a
polynomial in `n`. -/
theorem packList_allWordsUpTo_log_poly (c : Nat) :
    ∃ p : PolyBound, ∀ n : Nat,
      (packList (allWordsUpTo (c * Nat.log 2 (n + 1) + c))).length ≤ p.eval n := by
  let L : Nat → Nat := fun n => c * Nat.log 2 (n + 1) + c
  refine ⟨⟨2 ^ (c + 1) * (2 * c + 2) + 2 ^ (c + 1) * (2 * c + 2), c + 1⟩, fun n => ?_⟩
  have hmem : ∀ w ∈ allWordsUpTo (L n), w.length ≤ L n := fun w hw => (mem_allWordsUpTo (L n) w).mp hw
  have hpk := packList_length_le (L n) (allWordsUpTo (L n)) hmem
  have hlen : (allWordsUpTo (L n)).length ≤ 2 ^ (c + 1) * (n + 1) ^ c :=
    Nat.le_trans (Nat.le_of_lt (allWordsUpTo_length_lt (L n))) (two_pow_log_poly_le c n)
  have hlogLe : Nat.log 2 (n + 1) ≤ n + 1 :=
    Nat.le_trans (Nat.lt_two_pow_self.le) (Nat.pow_log_le_self 2 (by omega))
  have h2L : 2 * L n + 2 ≤ (2 * c + 2) * (n + 1) + (2 * c + 2) := by
    dsimp only [L]; nlinarith
  have h2L' : 2 * L n + 2 ≤ (2 * c + 2 + (2 * c + 2)) * (n + 1) := by nlinarith
  calc (packList (allWordsUpTo (L n))).length
      ≤ (allWordsUpTo (L n)).length * (2 * L n + 2) := hpk
    _ ≤ (2 ^ (c + 1) * (n + 1) ^ c) * ((2 * c + 2 + (2 * c + 2)) * (n + 1)) :=
        Nat.mul_le_mul hlen h2L'
    _ = (2 ^ (c + 1) * (2 * c + 2) + 2 ^ (c + 1) * (2 * c + 2)) * (n + 1) ^ (c + 1) := by
        rw [Nat.pow_succ]; ring

/-- `wordsUpToLog c (f u)` is in `FP` whenever `f` is in `FP`. -/
theorem inFP_wordsUpToLog (c : Nat) {f : Word → Word} (hf : InFP f) :
    InFP (fun u => packList (allWordsUpTo (c * Nat.log 2 ((f u).length + 1) + c))) := by
  obtain ⟨pf, bf, hsf, hvf⟩ := hf
  obtain ⟨pLog, hpLog⟩ := packList_allWordsUpTo_log_poly c
  refine ⟨⟨.wordsUpToLog c pf.1, pf.2⟩, (bf.add (pLog.comp bf)).add (PolyBound.const 1),
    fun u => ?_, fun u => by simp [evalProg, hvf]⟩
  simp only [evalProg, hvf u]
  have hfl : (f u).length ≤ bf.eval u.length := by
    rw [← hvf u]; exact Nat.le_trans (evalProg_invariants emptyOracle [] [] u pf.1).2.1 (hsf u)
  have hpl : (packList (allWordsUpTo (c * Nat.log 2 ((f u).length + 1) + c))).length ≤
      (pLog.comp bf).eval u.length :=
    Nat.le_trans (hpLog (f u).length) (Nat.le_trans (pLog.mono hfl) (pLog.le_comp bf u.length))
  have h1 := bf.le_add (pLog.comp bf) u.length
  have h2 := (bf.add (pLog.comp bf)).le_add (PolyBound.const 1) u.length
  simp only [PolyBound.eval_const] at h2
  have := hsf u; omega

/-- `listGet (f u) (g u)` is in `FP` whenever `f` and `g` are in `FP`. -/
theorem inFP_listGet {f g : Word → Word} (hf : InFP f) (hg : InFP g) :
    InFP (fun u => (unpackList (f u)).getD (g u).length []) := by
  obtain ⟨pf, bf, hsf, hvf⟩ := hf; obtain ⟨pg, bg, hsg, hvg⟩ := hg
  refine ⟨⟨.listGet pf.1 pg.1, by simp [OracleWordProg.IsOracleFree, pf.2, pg.2]⟩,
    (bf.add bg).add (PolyBound.const 1), fun u => ?_, fun u => by simp [evalProg, hvf, hvg]⟩
  simp only [evalProg]
  have h1 := bf.le_add bg u.length
  have h2 := (bf.add bg).le_add (PolyBound.const 1) u.length
  simp only [PolyBound.eval_const] at h2
  have := hsf u; have := hsg u; omega

/-- **Ko–Schöning (1985), Logarithmic-Advice Lowness (`ks85_plog_np_subset_low2`):**
Every language in `NP ∩ P/log` belongs to `L_2` (`Σ_2^{P, A} = Σ_2^P`).

Constructive refutation-tournament proof: for each length `k ≤ M(|x|)`, there are only polynomially
many candidate advice strings `a ∈ allWordsUpTo (c * log₂(k + 1) + c)`. Existentially guess a
table `goodTbl = [a_0, ..., a_M]` of chosen advice strings together with a polynomial-size list
`badTbl` refuting every false advice string `(k, a)` (either via a false-negative witness
`(z_e, w_e)` checked in `P`, or via a false-positive input `z_e` checked by `∀ w, ¬ V_A(z_e, w)`).
In the single `∀ (y₂, z, w)` block, verify all refutations in `badTbl` AND verify that every
unrefuted candidate `a` at length `|z|` agrees with `goodTbl[|z|]` on `z`. Since the true advice
cannot be refuted, `goodTbl[|z|]` must agree with `A` on every `z` of length `≤ M(|x|)`. -/
theorem ks85_plog_np_subset_low2 {A : Lang} (hNP : InNP A) (hPLog : InPLog A) : InLow 2 A := by
  refine ⟨hNP, fun L hL => ?_⟩
  obtain ⟨p₁, p₂, R, ⟨pR, bR, hRsteps, hRdec⟩, hLeq⟩ := inSigmaP_two_dest hL
  obtain ⟨pV, V, hVinP, hAiff⟩ := hNP
  obtain ⟨Mprog, bM, c, hMsteps, hAdv⟩ := hPLog
  let Mcl : WordProg := toClosedOracleFree Mprog.1
  let evalM : Word → Word → Bool := fun z a =>
    wordToBool (evalProg emptyOracle [] [] (pairWord z a) Mprog.1).val
  have hEvalMInP : InP (fun u => evalM (fstWord u) (sndWord u)) := by
    refine ⟨.withInput (.pair (.fst .input) (.snd .input)) Mprog.1,
      ((bM.comp (PolyBound.lin.mul (PolyBound.const 4))).add
        (PolyBound.lin.mul (PolyBound.const 4))).add (PolyBound.const 12), fun O' u => ?_,
      fun u => by simp [evalProg, evalM]⟩
    have hfree := (evalProg_oracleFree O' emptyOracle [] [] (pairWord (fstWord u) (sndWord u))
      Mprog.1 Mprog.2).2
    simp only [evalProg, hfree]
    have hpl : (pairWord (fstWord u) (sndWord u)).length ≤
        (PolyBound.lin.mul (PolyBound.const 4)).eval u.length := by
      rw [pairWord_length, ← PolyBound.eval_mul]; simp only [PolyBound.eval_lin, PolyBound.eval_const]
      have := fstWord_length_le u; have := sndWord_length_le u; omega
    have hms := Nat.le_trans (hMsteps _)
      (Nat.le_trans (bM.mono hpl) (bM.le_comp (PolyBound.lin.mul (PolyBound.const 4)) u.length))
    have h1 := (bM.comp (PolyBound.lin.mul (PolyBound.const 4))).le_add
      (PolyBound.lin.mul (PolyBound.const 4)) u.length
    have h2 := ((bM.comp (PolyBound.lin.mul (PolyBound.const 4))).add
      (PolyBound.lin.mul (PolyBound.const 4))).le_add (PolyBound.const 12) u.length
    rw [← PolyBound.eval_mul] at h1; simp only [PolyBound.eval_lin, PolyBound.eval_const] at h1 h2
    omega
  let evalGood : Word → Word → Bool := fun goodTbl z =>
    evalM z ((unpackList goodTbl).getD z.length [])
  have hAdv' : ∀ n : Nat, ∃ adv : Word,
      adv.length ≤ c * Nat.log 2 (n + 1) + c ∧ ∀ z : Word, z.length = n → evalM z adv = A z :=
    hAdv
  obtain ⟨pLogPack, hpLogPack⟩ := packList_allWordsUpTo_log_poly c
  let argMax : PolyBound :=
    (((PolyBound.lin.mul (PolyBound.const 2)).add (p₁.mul (PolyBound.const 2))).add p₂).add
      (PolyBound.const 4)
  let M_poly : PolyBound := bR.comp argMax
  let wPoly : PolyBound := pV.comp M_poly
  let advLenPoly : PolyBound := (M_poly.mul (PolyBound.const c)).add (PolyBound.const (2 * c))
  let goodTblPoly : PolyBound :=
    (M_poly.add (PolyBound.const 1)).mul ((advLenPoly.mul (PolyBound.const 2)).add (PolyBound.const 2))
  -- Each bad-table entry is `pairWord (pairWord z_e a) (pairWord flag w_e)`
  -- where `flag = [true]` means false-negative (`evalM z_e a = false ∧ V(z_e, w_e) = true`)
  -- and `flag = [false]` means false-positive (`evalM z_e a = true ∧ ∀ w ≤ pV(|z_e|), V(z_e, w) = false`).
  let badEntryPoly : PolyBound :=
    ((((M_poly.mul (PolyBound.const 2)).add advLenPoly).add (PolyBound.const 2)).mul
      (PolyBound.const 2)).add (wPoly.add (PolyBound.const 8))
  let candCountPoly : PolyBound :=
    (M_poly.add (PolyBound.const 1)).mul ((PolyBound.const (2 ^ (c + 1))).mul
      ((M_poly.add (PolyBound.const 1)).comp PolyBound.lin |>.mul (PolyBound.const 1)))
  -- Use `pLogPack.comp M_poly` which already upper-bounds `(allWordsUpTo (c*log₂(k+1)+c)).length`!
  let badCountPoly : PolyBound := (M_poly.add (PolyBound.const 1)).mul (pLogPack.comp M_poly)
  let badTblPoly : PolyBound :=
    badCountPoly.mul ((badEntryPoly.mul (PolyBound.const 2)).add (PolyBound.const 2))
  let P₁ : PolyBound :=
    ((p₁.mul (PolyBound.const 2)).add ((goodTblPoly.mul (PolyBound.const 2)).add badTblPoly)).add
      (PolyBound.const 4)
  let P₂ : PolyBound :=
    ((p₂.mul (PolyBound.const 2)).add ((M_poly.mul (PolyBound.const 2)).add wPoly)).add
      (PolyBound.const 4)
  let getX : Word → Word := fun u => fstWord u
  let getY1 : Word → Word := fun u => fstWord (fstWord (sndWord u))
  let getGood : Word → Word := fun u => fstWord (sndWord (fstWord (sndWord u)))
  let getBad : Word → Word := fun u => sndWord (sndWord (fstWord (sndWord u)))
  let getY2 : Word → Word := fun u => fstWord (sndWord (sndWord u))
  let getZ : Word → Word := fun u => fstWord (sndWord (sndWord (sndWord u)))
  let getW : Word → Word := fun u => sndWord (sndWord (sndWord (sndWord u)))
  let getArg : Word → Word := fun u => pair3 (getX u) (getY1 u) (getY2 u)
  -- Refutation-entry checker given parameter `w`:
  let checkBadEntry : Lang := fun v =>
    let w := fstWord v; let e := sndWord v
    let ze := fstWord (fstWord e); let a := sndWord (fstWord e)
    let fl := fstWord (sndWord e); let we := sndWord (sndWord e)
    if wordToBool fl then
      (!evalM ze a) && decide (we.length ≤ pV.eval ze.length) && V (pairWord ze we)
    else
      evalM ze a && ((!decide (w.length ≤ pV.eval ze.length)) || compLang V (pairWord ze w))
  -- Test if candidate `a` at length `|z|` is listed in `badTbl`:
  let isRefutedAt : Word → Word → Word → Bool := fun badTbl z a =>
    (unpackList badTbl).any (fun e =>
      decide ((fstWord (fstWord e)).length = z.length) && decide (sndWord (fstWord e) = a))
  -- Agreement check for all candidates `a ∈ allWordsUpTo (c * log₂(|z| + 1) + c)`:
  let checkCand : Lang := fun v =>
    let param := fstWord v; let a := sndWord v
    let goodTbl := fstWord param; let badTbl := fstWord (sndWord param); let z := sndWord (sndWord param)
    isRefutedAt badTbl z a || decide (evalM z a = evalGood goodTbl z)
  let R_sim : Lang := fun u =>
    decide ((getY1 u).length ≤ p₁.eval (getX u).length) &&
    (unpackList (getBad u)).all (fun e => checkBadEntry (pairWord (getW u) e)) &&
    ((!decide ((getZ u).length ≤ M_poly.eval (getX u).length)) ||
      (unpackList (packList (allWordsUpTo (c * Nat.log 2 ((getZ u).length + 1) + c)))).all
        (fun a => checkCand (pairWord (pair3 (getGood u) (getBad u) (getZ u)) a))) &&
    ((!decide ((getY2 u).length ≤ p₂.eval (getX u).length)) ||
      wordToBool (evalProg (evalGood (getGood u)) [] [] (getArg u) pR).val)
  have hRsimInP : InP R_sim := by
    have hFPx : InFP getX := inFP_fst inFP_id
    have hFPy1 : InFP getY1 := inFP_fst (inFP_fst (inFP_snd inFP_id))
    have hFPgood : InFP getGood := inFP_fst (inFP_snd (inFP_fst (inFP_snd inFP_id)))
    have hFPbad : InFP getBad := inFP_snd (inFP_snd (inFP_fst (inFP_snd inFP_id)))
    have hFPy2 : InFP getY2 := inFP_fst (inFP_snd (inFP_snd inFP_id))
    have hFPz : InFP getZ := inFP_fst (inFP_snd (inFP_snd (inFP_snd inFP_id)))
    have hFPw : InFP getW := inFP_snd (inFP_snd (inFP_snd (inFP_snd inFP_id)))
    have hFParg : InFP getArg := inFP_pair3 hFPx hFPy1 hFPy2
    have hCheckBadInP : InP checkBadEntry := by
      have hW := inFP_fst inFP_id
      have hE := inFP_snd inFP_id
      have hZe := inFP_fst (inFP_fst hE)
      have hA := inFP_snd (inFP_fst hE)
      have hFl := inFP_fst (inFP_snd hE)
      have hWe := inFP_snd (inFP_snd hE)
      have hFlBool : InP (fun v => wordToBool (fstWord (sndWord (sndWord v)))) := by
        refine ⟨.fst (.snd (.snd .input)), PolyBound.lin.add (PolyBound.const 4), fun _ v => ?_,
          fun _ => rfl⟩
        simp only [evalProg]
        have h1 := PolyBound.lin.le_add (PolyBound.const 4) v.length
        simp only [PolyBound.eval_lin, PolyBound.eval_const] at h1; omega
      have hMze : InP (fun v => evalM (fstWord (fstWord (sndWord v))) (sndWord (fstWord (sndWord v)))) := by
        simpa only [fstWord_pairWord, sndWord_pairWord] using inP_comp_inFP hEvalMInP (inFP_pair hZe hA)
      have hT := inPOracle_and (inPOracle_and (inPOracle_compLang hMze) (inP_lenLe pV hWe hZe))
        (inP_comp_inFP hVinP (inFP_pair hZe hWe))
      have hF := inPOracle_and hMze
        (inP_imp (inP_lenLe pV hW hZe) (inP_comp_inFP (inPOracle_compLang hVinP) (inFP_pair hZe hW)))
      have heq : checkBadEntry = fun v =>
          (wordToBool (fstWord (sndWord (sndWord v))) &&
            ((compLang (fun x => evalM (fstWord (fstWord (sndWord x)))
                (sndWord (fstWord (sndWord x)))) v) &&
              decide ((sndWord (sndWord (sndWord v))).length ≤
                pV.eval (fstWord (fstWord (sndWord v))).length) &&
              V (pairWord (fstWord (fstWord (sndWord v))) (sndWord (sndWord (sndWord v)))))) ||
          ((compLang (fun x => wordToBool (fstWord (sndWord (sndWord x)))) v) &&
            (evalM (fstWord (fstWord (sndWord v))) (sndWord (fstWord (sndWord v))) &&
              ((!decide ((fstWord v).length ≤ pV.eval (fstWord (fstWord (sndWord v))).length)) ||
                compLang V (pairWord (fstWord (fstWord (sndWord v))) (fstWord v))))) := by
        funext v; simp only [checkBadEntry, compLang]
        cases wordToBool (fstWord (sndWord (sndWord v))) <;> simp
      rw [heq]
      exact inPOracle_or (inPOracle_and hFlBool hT) (inPOracle_and (inPOracle_compLang hFlBool) hF)
    have hCheckCandInP : InP checkCand := by
      have hParam := inFP_fst inFP_id
      have hCand := inFP_snd inFP_id
      have hGood := inFP_fst hParam
      have hBad := inFP_fst (inFP_snd hParam)
      have hZ := inFP_snd (inFP_snd hParam)
      have hRefEntry : InP (fun w =>
          let za := fstWord w; let e := sndWord w
          decide ((fstWord (fstWord e)).length = (fstWord za).length) &&
            decide (sndWord (fstWord e) = sndWord za)) := by
        have hZe := inFP_fst (inFP_fst (inFP_snd inFP_id))
        have hAe := inFP_snd (inFP_fst (inFP_snd inFP_id))
        have hZz := inFP_fst (inFP_fst inFP_id)
        have hAa := inFP_snd (inFP_fst inFP_id)
        have hFPnil : InFP (fun _ : Word => ([] : Word)) :=
          ⟨⟨.constWord [], rfl⟩, PolyBound.const 1, fun _ => by simp [evalProg], fun _ => rfl⟩
        have hLenEq : InP (fun w =>
            decide ((fstWord (fstWord (sndWord w))).length = (fstWord (fstWord w)).length)) := by
          have heq : (fun w =>
                decide ((fstWord (fstWord (sndWord w))).length = (fstWord (fstWord w)).length)) =
              (fun w =>
                compLang (fun v => decide ((pairWord [] (fstWord (fstWord (sndWord v)))).length ≤
                  PolyBound.lin.eval (fstWord (fstWord v)).length)) w &&
                compLang (fun v => decide ((pairWord [] (fstWord (fstWord v))).length ≤
                  PolyBound.lin.eval (fstWord (fstWord (sndWord v))).length)) w) := by
            funext w
            simp only [compLang, pairWord_length, List.length_nil, PolyBound.eval_lin]
            apply Bool.eq_iff_iff.mpr
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
              decide_eq_true_eq]
            omega
          rw [heq]
          exact inPOracle_and
            (inPOracle_compLang (inP_lenLe PolyBound.lin (inFP_pair hFPnil hZe) hZz))
            (inPOracle_compLang (inP_lenLe PolyBound.lin (inFP_pair hFPnil hZz) hZe))
        have hWordEq : InP (fun w => decide (sndWord (fstWord (sndWord w)) = sndWord (fstWord w))) := by
          obtain ⟨p1, b1, hs1, hv1⟩ := hAe; obtain ⟨p2, b2, hs2, hv2⟩ := hAa
          refine ⟨.eqWord p1.1 p2.1, (b1.add b2).add (PolyBound.const 1), fun O' w => ?_,
            fun w => by simp [evalProg, hv1, hv2]⟩
          simp only [evalProg]
          rw [(evalProg_oracleFree O' emptyOracle [] [] w p1.1 p1.2).2,
              (evalProg_oracleFree O' emptyOracle [] [] w p2.1 p2.2).2]
          have ha1 := b1.le_add b2 w.length; have ha2 := (b1.add b2).le_add (PolyBound.const 1) w.length
          simp only [PolyBound.eval_const] at ha2; have := hs1 w; have := hs2 w; omega
        exact inPOracle_and hLenEq hWordEq
      have hIsRef : InP (fun v =>
          isRefutedAt (fstWord (sndWord (fstWord v))) (sndWord (sndWord (fstWord v))) (sndWord v)) := by
        simpa [isRefutedAt] using inP_listAny_withParam hBad (inFP_pair hZ hCand) hRefEntry
      have hM1 : InP (fun v => evalM (sndWord (sndWord (fstWord v))) (sndWord v)) := by
        simpa only [fstWord_pairWord, sndWord_pairWord] using inP_comp_inFP hEvalMInP (inFP_pair hZ hCand)
      have hM2 : InP (fun v => evalGood (fstWord (fstWord v)) (sndWord (sndWord (fstWord v)))) := by
        simpa only [evalGood, fstWord_pairWord, sndWord_pairWord] using
          inP_comp_inFP hEvalMInP (inFP_pair hZ (inFP_listGet hGood hZ))
      exact inPOracle_or hIsRef (inP_beq hM1 hM2)
    have hgoodLen : ∀ u, (getGood u).length ≤ PolyBound.lin.eval u.length := fun u => by
      have h1 := fstWord_length_le (sndWord (fstWord (sndWord u)))
      have h2 := sndWord_length_le (fstWord (sndWord u))
      have h3 := fstWord_length_le (sndWord u); have h4 := sndWord_length_le u
      simp only [PolyBound.eval_lin, getGood]; omega
    let bArg := (PolyBound.lin.mul (PolyBound.const 6)).add (PolyBound.const 4)
    have hargLen : ∀ u, (getArg u).length ≤ bArg.eval u.length := fun u => by
      have hx := fstWord_length_le u
      have hy1 : (getY1 u).length ≤ u.length :=
        Nat.le_trans (fstWord_length_le _) (Nat.le_trans (fstWord_length_le _) (sndWord_length_le u))
      have hy2 : (getY2 u).length ≤ u.length :=
        Nat.le_trans (fstWord_length_le _) (Nat.le_trans (sndWord_length_le _) (sndWord_length_le u))
      have ha := (PolyBound.lin.mul (PolyBound.const 6)).le_add (PolyBound.const 4) u.length
      rw [← PolyBound.eval_mul] at ha; simp only [PolyBound.eval_lin, PolyBound.eval_const] at ha
      simp only [getArg, getX, pair3, pairWord_length, bArg]; omega
    let S_poly : PolyBound := bR.comp bArg
    let subAt : Nat → OracleWordProg := fun d =>
      .notBool (.notBool (.withInput (.pair (.var 0) (.listGet (.ctxAt d) (.var 0))) Mcl.1))
    have hsubFree : ∀ d, (subAt d).IsOracleFree = true := fun _ => by
      simp [subAt, OracleWordProg.IsOracleFree, Mcl.2]
    let pairSubB : PolyBound := ((S_poly.mul (PolyBound.const 2)).add PolyBound.lin).add (PolyBound.const 2)
    let bSub : PolyBound :=
      ((((bM.comp pairSubB).mul (PolyBound.const 4)).add (S_poly.mul (PolyBound.const 4))).add
        PolyBound.lin).add (PolyBound.const 20)
    have hsubSpec : ∀ (u : Word) (pref suf env : List Word) (x' q : Word),
        q.length ≤ S_poly.eval u.length →
        (evalProg emptyOracle (pref ++ getGood u :: suf) (q :: env) x' (subAt pref.length)).val =
          [evalGood (getGood u) q] ∧
        (evalProg emptyOracle (pref ++ getGood u :: suf) (q :: env) x' (subAt pref.length)).steps ≤
          bSub.eval u.length := by
      intro u pref suf env x' q hq
      have hctx : (pref ++ getGood u :: suf).getD pref.length [] = getGood u := by
        rw [list_getD_lt _ _ _ (by simp), List.getElem_append_right (Nat.le_refl _)]; simp
      set adv := (unpackList (getGood u)).getD q.length []
      have hadvLen : adv.length ≤ PolyBound.lin.eval u.length := by
        dsimp only [adv]
        by_cases hlt : q.length < (unpackList (getGood u)).length
        · rw [list_getD_lt _ _ _ hlt]
          exact Nat.le_trans (mem_unpackList_length_le (List.getElem_mem hlt)) (hgoodLen u)
        · rw [list_getD_ge _ _ _ (Nat.le_of_not_lt hlt)]; simp
      have hplen : (pairWord q adv).length ≤ pairSubB.eval u.length := by
        rw [pairWord_length]
        have h1 := (S_poly.mul (PolyBound.const 2)).le_add PolyBound.lin u.length
        have h2 := ((S_poly.mul (PolyBound.const 2)).add PolyBound.lin).le_add (PolyBound.const 2) u.length
        rw [← PolyBound.eval_mul] at h1; simp only [PolyBound.eval_const] at h1 h2
        dsimp only [pairSubB]; omega
      have ⟨hvM, hsM⟩ := evalProg_toClosedOracleFree emptyOracle (pref ++ getGood u :: suf)
        (pairWord q adv) Mprog.1
      have hMst : (evalProg emptyOracle [] [] (pairWord q adv) Mprog.1).steps ≤
          (bM.comp pairSubB).eval u.length :=
        Nat.le_trans (hMsteps _) (Nat.le_trans (bM.mono hplen) (bM.le_comp pairSubB u.length))
      simp only [subAt, evalProg, List.getD_cons_zero, hctx, wordToBool_singleton, Bool.not_not]
      dsimp only [Mcl]; rw [hvM]
      refine ⟨rfl, ?_⟩
      have h1 := ((bM.comp pairSubB).mul (PolyBound.const 4)).le_add
        (S_poly.mul (PolyBound.const 4)) u.length
      have h2 := (((bM.comp pairSubB).mul (PolyBound.const 4)).add
        (S_poly.mul (PolyBound.const 4))).le_add PolyBound.lin u.length
      have h3 := ((((bM.comp pairSubB).mul (PolyBound.const 4)).add
        (S_poly.mul (PolyBound.const 4))).add PolyBound.lin).le_add (PolyBound.const 20) u.length
      rw [← PolyBound.eval_mul, ← PolyBound.eval_mul] at h1
      simp only [PolyBound.eval_const] at h1 h2 h3
      have := hgoodLen u; dsimp only [bSub, adv] at hsM hMst ⊢; omega
    have hInl : InP (fun u =>
        wordToBool (evalProg (evalGood (getGood u)) [] [] (getArg u) pR).val) :=
      inP_inlineOracle_withCtx pR bR hRsteps evalGood subAt hsubFree
        getGood getArg hFPgood hFParg bArg hargLen bSub hsubSpec
    have hc1 := inP_lenLe p₁ hFPy1 hFPx
    have hc2 := inP_listAll_withParam hFPbad hFPw hCheckBadInP
    have hc3 := inP_imp (inP_lenLe M_poly hFPz hFPx)
      (inP_listAll_withParam (inFP_wordsUpToLog c hFPz)
        (inFP_pair3 hFPgood hFPbad hFPz) hCheckCandInP)
    have hc4 := inP_imp (inP_lenLe p₂ hFPy2 hFPx) hInl
    exact inPOracle_and (inPOracle_and (inPOracle_and hc1 hc2) hc3) hc4
  have hArgBound : ∀ (x y₁ y₂ : Word),
      y₁.length ≤ p₁.eval x.length → y₂.length ≤ p₂.eval x.length →
      (pair3 x y₁ y₂).length ≤ argMax.eval x.length := by
    intro x y₁ y₂ hy₁ hy₂
    simp only [pair3, pairWord_length]
    have h1 := (PolyBound.lin.mul (PolyBound.const 2)).le_add (p₁.mul (PolyBound.const 2)) x.length
    have h2 := ((PolyBound.lin.mul (PolyBound.const 2)).add (p₁.mul (PolyBound.const 2))).le_add
      p₂ x.length
    have h3 := (((PolyBound.lin.mul (PolyBound.const 2)).add (p₁.mul (PolyBound.const 2))).add
      p₂).le_add (PolyBound.const 4) x.length
    rw [← PolyBound.eval_mul, ← PolyBound.eval_mul] at h1
    simp only [PolyBound.eval_lin, PolyBound.eval_const] at h1 h2 h3
    dsimp only [argMax]; omega
  refine inSigmaP_two_of_prenex (p₁ := P₁) (p₂ := P₂) hRsimInP (fun x => ?_)
  rw [hLeq x]
  constructor
  · rintro ⟨y₁, hy₁, hall2⟩
    let M := M_poly.eval x.length
    let goodList : List Word := List.ofFn (fun i : Fin (M + 1) => Classical.choose (hAdv' i.val))
    let goodTbl : Word := packList goodList
    have hAdvLen : ∀ k ≤ M, c * Nat.log 2 (k + 1) + c ≤ advLenPoly.eval x.length := by
      intro k hk
      have hlog : Nat.log 2 (k + 1) ≤ k + 1 :=
        Nat.le_trans Nat.lt_two_pow_self.le (Nat.pow_log_le_self 2 (by omega))
      have h1 := (M_poly.mul (PolyBound.const c)).le_add (PolyBound.const (2 * c)) x.length
      rw [← PolyBound.eval_mul] at h1; simp only [PolyBound.eval_const] at h1
      dsimp only [advLenPoly, M] at *; nlinarith
    have hGoodLe : goodTbl.length ≤ goodTblPoly.eval x.length := by
      have hmem : ∀ w ∈ goodList, w.length ≤ advLenPoly.eval x.length := by
        intro w hw
        rcases List.mem_ofFn.mp hw with ⟨i, rfl⟩
        exact Nat.le_trans (Classical.choose_spec (hAdv' i.val)).1
          (hAdvLen i.val (Nat.le_of_lt_succ i.isLt))
      have hp := packList_length_le (advLenPoly.eval x.length) goodList hmem
      have hlenG : goodList.length = M + 1 := by simp [goodList]
      rw [hlenG] at hp
      dsimp only [goodTbl, goodTblPoly]; rw [← PolyBound.eval_mul]
      refine Nat.le_trans hp (Nat.mul_le_mul ?_ ?_)
      · have h1 := M_poly.le_add (PolyBound.const 1) x.length
        simp only [PolyBound.eval_const] at h1; omega
      · have h2 := (advLenPoly.mul (PolyBound.const 2)).le_add (PolyBound.const 2) x.length
        rw [← PolyBound.eval_mul] at h2; simp only [PolyBound.eval_const] at h2; omega
    have hGoodEq : ∀ z : Word, z.length ≤ M → evalGood goodTbl z = A z := by
      intro z hz
      simp only [evalGood, goodTbl, unpackList_packList]
      have hlt : z.length < goodList.length := by simp [goodList]; omega
      rw [list_getD_lt _ _ _ hlt]
      have hget : goodList[z.length] = Classical.choose (hAdv' z.length) := List.getElem_ofFn ..
      rw [hget]
      exact (Classical.choose_spec (hAdv' z.length)).2 z rfl
    -- Build refutation entries for all wrong candidates at each length `k ≤ M`:
    have hRefChoice : ∀ (k : Nat) (a : Word),
        ∃ opt : Option Word,
          match opt with
          | none => ∀ z : Word, z.length = k → evalM z a = A z
          | some e =>
            (fstWord (fstWord e)).length = k ∧ sndWord (fstWord e) = a ∧
            (∀ w : Word, checkBadEntry (pairWord w e) = true) ∧
            e.length ≤ (if k ≤ M ∧ a.length ≤ c * Nat.log 2 (k + 1) + c
              then badEntryPoly.eval x.length else e.length) := by
      intro k a
      by_cases hcor : ∀ z : Word, z.length = k → evalM z a = A z
      · exact ⟨none, hcor⟩
      · have ⟨ze, hzek, hne⟩ : ∃ ze : Word, ze.length = k ∧ evalM ze a ≠ A ze := by
          by_contra hall; push Not at hall; exact hcor hall
        cases hAz : A ze with
        | true =>
          have hMf : evalM ze a = false := by cases hm : evalM ze a <;> simp_all
          obtain ⟨we, hwe, hVwe⟩ := (hAiff ze).mp hAz
          let e := pairWord (pairWord ze a) (pairWord [true] we)
          refine ⟨some e, by simp [e, hzek], by simp [e], fun w => ?_, ?_⟩
          · simp [checkBadEntry, e, hMf, hwe, hVwe]
          · split
            · next hbd =>
              have hwe' : we.length ≤ wPoly.eval x.length :=
                Nat.le_trans hwe (Nat.le_trans (pV.mono (hzek ▸ hbd.1)) (pV.le_comp M_poly x.length))
              have ha' : a.length ≤ advLenPoly.eval x.length :=
                Nat.le_trans hbd.2 (hAdvLen k hbd.1)
              simp only [e, pairWord_length, List.length_singleton]
              have h1 := (M_poly.mul (PolyBound.const 2)).le_add advLenPoly x.length
              have h2 := ((M_poly.mul (PolyBound.const 2)).add advLenPoly).le_add (PolyBound.const 2) x.length
              have h3 := ((((M_poly.mul (PolyBound.const 2)).add advLenPoly).add (PolyBound.const 2)).mul
                (PolyBound.const 2)).le_add (wPoly.add (PolyBound.const 8)) x.length
              have h4 := wPoly.le_add (PolyBound.const 8) x.length
              rw [← PolyBound.eval_mul] at h1 h3
              simp only [PolyBound.eval_const] at h1 h2 h3 h4
              dsimp only [badEntryPoly, M] at *; omega
            · exact Nat.le_refl _
        | false =>
          have hMt : evalM ze a = true := by cases hm : evalM ze a <;> simp_all
          let e := pairWord (pairWord ze a) (pairWord [false] [])
          refine ⟨some e, by simp [e, hzek], by simp [e], fun w => ?_, ?_⟩
          · simp only [checkBadEntry, e, fstWord_pairWord, sndWord_pairWord, wordToBool_singleton,
              Bool.false_eq_true, ↓reduceIte, hMt, Bool.true_and, Bool.or_eq_true, Bool.not_eq_true',
              decide_eq_false_iff_not, compLang]
            by_cases hwl : w.length ≤ pV.eval ze.length
            · right
              cases hVw : V (pairWord ze w) with
              | false => rfl
              | true => have hAt := (hAiff ze).mpr ⟨w, hwl, hVw⟩; rw [hAz] at hAt; cases hAt
            · exact Or.inl hwl
          · split
            · next hbd =>
              have ha' : a.length ≤ advLenPoly.eval x.length :=
                Nat.le_trans hbd.2 (hAdvLen k hbd.1)
              simp only [e, pairWord_length, List.length_singleton, List.length_nil]
              have h1 := (M_poly.mul (PolyBound.const 2)).le_add advLenPoly x.length
              have h2 := ((M_poly.mul (PolyBound.const 2)).add advLenPoly).le_add (PolyBound.const 2) x.length
              have h3 := ((((M_poly.mul (PolyBound.const 2)).add advLenPoly).add (PolyBound.const 2)).mul
                (PolyBound.const 2)).le_add (wPoly.add (PolyBound.const 8)) x.length
              have h4 := wPoly.le_add (PolyBound.const 8) x.length
              rw [← PolyBound.eval_mul] at h1 h3
              simp only [PolyBound.eval_const] at h1 h2 h3 h4
              dsimp only [badEntryPoly, M] at *; omega
            · exact Nat.le_refl _
    let badForLen : Nat → List Word := fun k =>
      (allWordsUpTo (c * Nat.log 2 (k + 1) + c)).filterMap (fun a => Classical.choose (hRefChoice k a))
    let badEntries : List Word := (List.range (M + 1)).flatMap badForLen
    let badTbl : Word := packList badEntries
    have hBadElLen : ∀ e ∈ badEntries, e.length ≤ badEntryPoly.eval x.length := by
      intro e he
      rcases List.mem_flatMap.mp he with ⟨k, hk, hmem⟩
      have hkm : k ≤ M := Nat.le_of_lt_succ (List.mem_range.mp hk)
      rcases List.mem_filterMap.mp hmem with ⟨a, ha, hsome⟩
      have hal : a.length ≤ c * Nat.log 2 (k + 1) + c := (mem_allWordsUpTo _ a).mp ha
      have hsp := Classical.choose_spec (hRefChoice k a)
      rw [hsome] at hsp
      have hle := hsp.2.2.2; simp only [hkm, hal, and_self, ↓reduceIte] at hle; exact hle
    have hBadCount : badEntries.length ≤ badCountPoly.eval x.length := by
      have hEach : ∀ k ∈ List.range (M + 1), (badForLen k).length ≤ (pLogPack.comp M_poly).eval x.length := by
        intro k hk
        have hkm : k ≤ M := Nat.le_of_lt_succ (List.mem_range.mp hk)
        have hfm : (badForLen k).length ≤ (allWordsUpTo (c * Nat.log 2 (k + 1) + c)).length := by
          dsimp only [badForLen]
          have hgo : ∀ (ws : List Word) (f : Word → Option Word), (ws.filterMap f).length ≤ ws.length := by
            intro ws f; induction ws with
            | nil => simp
            | cons a tl ih => cases hf : f a <;> simp [hf] <;> omega
          exact hgo _ _
        have hup : (allWordsUpTo (c * Nat.log 2 (k + 1) + c)).length ≤
            (packList (allWordsUpTo (c * Nat.log 2 (k + 1) + c))).length := by
          have := unpackList_length_le (packList (allWordsUpTo (c * Nat.log 2 (k + 1) + c)))
          rwa [unpackList_packList] at this
        exact Nat.le_trans hfm (Nat.le_trans hup (Nat.le_trans (hpLogPack k)
          (Nat.le_trans (pLogPack.mono hkm) (pLogPack.le_comp M_poly x.length))))
      have hfl : ∀ (ks : List Nat) (B : Nat), (∀ k ∈ ks, (badForLen k).length ≤ B) →
          (ks.flatMap badForLen).length ≤ ks.length * B := by
        intro ks B h
        induction ks with
        | nil => simp
        | cons k tl ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
          have h1 := h k (List.mem_cons_self ..)
          have h2 := ih (fun j hj => h j (List.mem_cons_of_mem _ hj)); omega
      have hfb := hfl (List.range (M + 1)) ((pLogPack.comp M_poly).eval x.length) hEach
      rw [List.length_range] at hfb
      dsimp only [badEntries, badCountPoly]; rw [← PolyBound.eval_mul]
      refine Nat.le_trans hfb (Nat.mul_le_mul_right _ ?_)
      have h1 := M_poly.le_add (PolyBound.const 1) x.length
      simp only [PolyBound.eval_const] at h1; omega
    have hBadLe : badTbl.length ≤ badTblPoly.eval x.length := by
      have hp := packList_length_le (badEntryPoly.eval x.length) badEntries hBadElLen
      dsimp only [badTbl, badTblPoly]; rw [← PolyBound.eval_mul]
      refine Nat.le_trans hp (Nat.mul_le_mul hBadCount ?_)
      have h1 := (badEntryPoly.mul (PolyBound.const 2)).le_add (PolyBound.const 2) x.length
      rw [← PolyBound.eval_mul] at h1; simp only [PolyBound.eval_const] at h1; omega
    have hY1le : (pair3 y₁ goodTbl badTbl).length ≤ P₁.eval x.length := by
      simp only [pair3, pairWord_length]
      have h1 := (goodTblPoly.mul (PolyBound.const 2)).le_add badTblPoly x.length
      have h2 := (p₁.mul (PolyBound.const 2)).le_add
        ((goodTblPoly.mul (PolyBound.const 2)).add badTblPoly) x.length
      have h3 := ((p₁.mul (PolyBound.const 2)).add
        ((goodTblPoly.mul (PolyBound.const 2)).add badTblPoly)).le_add (PolyBound.const 4) x.length
      rw [← PolyBound.eval_mul] at h1 h2; simp only [PolyBound.eval_const] at h1 h2 h3
      dsimp only [P₁]; omega
    refine ⟨pair3 y₁ goodTbl badTbl, hY1le, fun Y₂ _ => ?_⟩
    set y₂ := fstWord Y₂; set z := fstWord (sndWord Y₂); set w := sndWord (sndWord Y₂)
    simp only [R_sim, getX, getY1, getGood, getBad, getY2, getZ, getW, getArg, pair3,
      fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not]
    refine ⟨⟨⟨hy₁, ?_⟩, ?_⟩, ?_⟩
    · rw [List.all_eq_true]; intro e he
      simp only [badTbl, unpackList_packList, badEntries, List.mem_flatMap, List.mem_range] at he
      rcases he with ⟨k, _, hmem⟩
      rcases List.mem_filterMap.mp hmem with ⟨a, _, hsome⟩
      have hsp := Classical.choose_spec (hRefChoice k a); rw [hsome] at hsp
      exact hsp.2.2.1 w
    · by_cases hz : z.length ≤ M
      · right
        rw [unpackList_packList, List.all_eq_true]
        intro a ha
        simp only [checkCand, fstWord_pairWord, sndWord_pairWord, Bool.or_eq_true,
          decide_eq_true_eq]
        cases hopt : Classical.choose (hRefChoice z.length a) with
        | none =>
          have hsp := Classical.choose_spec (hRefChoice z.length a); rw [hopt] at hsp
          right; rw [hsp z rfl, hGoodEq z hz]
        | some e =>
          have hsp := Classical.choose_spec (hRefChoice z.length a); rw [hopt] at hsp
          left
          simp only [isRefutedAt, badTbl, unpackList_packList, List.any_eq_true,
            Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨e, ?_, hsp.1, hsp.2.1⟩
          simp only [badEntries, List.mem_flatMap, List.mem_range]
          exact ⟨z.length, Nat.lt_succ_of_le hz, List.mem_filterMap.mpr ⟨a, ha, hopt⟩⟩
      · exact Or.inl hz
    · by_cases hy₂ : y₂.length ≤ p₂.eval x.length
      · right
        have hst : (evalProg (evalGood goodTbl) [] [] (pair3 x y₁ y₂) pR).steps ≤ M :=
          Nat.le_trans (hRsteps _ _)
            (Nat.le_trans (bR.mono (hArgBound x y₁ y₂ hy₁ hy₂)) (bR.le_comp argMax x.length))
        have hcongr := evalProg_oracle_congr_len (evalGood goodTbl) A [] []
          (pair3 x y₁ y₂) pR (fun q hq => hGoodEq q (Nat.le_trans hq hst))
        dsimp only [pair3, y₂] at hcongr
        rw [hcongr, hRdec]; exact hall2 y₂ hy₂
      · exact Or.inl hy₂
  · rintro ⟨Y₁, _, hall2⟩
    set y₁ := fstWord Y₁ with hy₁_def
    set goodTbl := fstWord (sndWord Y₁) with hgood_def
    set badTbl := sndWord (sndWord Y₁) with hbad_def
    have hP2fit : ∀ (y₂ z w : Word),
        y₂.length ≤ p₂.eval x.length → z.length ≤ M_poly.eval x.length →
        w.length ≤ wPoly.eval x.length → (pair3 y₂ z w).length ≤ P₂.eval x.length := by
      intro y₂ z w hy₂ hz hwl
      simp only [pair3, pairWord_length]
      have h1 := (M_poly.mul (PolyBound.const 2)).le_add wPoly x.length
      have h2 := (p₂.mul (PolyBound.const 2)).le_add
        ((M_poly.mul (PolyBound.const 2)).add wPoly) x.length
      have h3 := ((p₂.mul (PolyBound.const 2)).add
        ((M_poly.mul (PolyBound.const 2)).add wPoly)).le_add (PolyBound.const 4) x.length
      rw [← PolyBound.eval_mul] at h1 h2; simp only [PolyBound.eval_const] at h1 h2 h3
      dsimp only [P₂]; omega
    have h0 := hall2 (pair3 [] [] []) (hP2fit [] [] [] (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    simp only [R_sim, getX, getY1, pair3, fstWord_pairWord, sndWord_pairWord, ← hy₁_def,
      Bool.and_eq_true, decide_eq_true_eq] at h0
    have hy₁ : y₁.length ≤ p₁.eval x.length := h0.1.1.1
    -- Core tournament soundness: `evalGood goodTbl` agrees with `A` on all `|z| ≤ M_poly(|x|)`!
    have hGoodSound : ∀ z : Word, z.length ≤ M_poly.eval x.length →
        evalGood goodTbl z = A z := by
      intro z hz
      obtain ⟨aTrue, haLen, haDec⟩ := hAdv' z.length
      -- True advice `aTrue` cannot be refuted in `badTbl`:
      have hNotRef : isRefutedAt badTbl z aTrue = false := by
        cases hrf : isRefutedAt badTbl z aTrue with
        | false => rfl
        | true =>
          simp only [isRefutedAt, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hrf
          obtain ⟨e, heMem, hLenE, hAdvE⟩ := hrf
          set ze := fstWord (fstWord e) with hze_def
          have hzek : ze.length = z.length := hLenE
          have hMze : evalM ze aTrue = A ze := haDec ze hzek
          cases hfl : wordToBool (fstWord (sndWord e)) with
          | true =>
            have hR := hall2 (pair3 [] [] [])
              (hP2fit [] [] [] (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
            simp only [R_sim, getBad, getW, pair3, fstWord_pairWord, sndWord_pairWord, ← hbad_def,
              Bool.and_eq_true] at hR
            have hce := (List.all_eq_true.mp hR.1.1.2) e heMem
            simp only [checkBadEntry, sndWord_pairWord, hfl, ↓reduceIte,
              ← hze_def, hAdvE, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hce
            have hAt : A ze = true := (hAiff ze).mpr ⟨sndWord (sndWord e), hce.1.2, hce.2⟩
            rw [hMze, hAt] at hce; cases hce.1.1
          | false =>
            have hR0 := hall2 (pair3 [] [] [])
              (hP2fit [] [] [] (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
            simp only [R_sim, getBad, getW, pair3, fstWord_pairWord, sndWord_pairWord, ← hbad_def,
              Bool.and_eq_true] at hR0
            have hce0 := (List.all_eq_true.mp hR0.1.1.2) e heMem
            simp only [checkBadEntry, fstWord_pairWord, sndWord_pairWord, hfl,
              Bool.false_eq_true, ↓reduceIte, ← hze_def, hAdvE, Bool.and_eq_true] at hce0
            have hAt : A ze = true := by rw [← hMze, hce0.1]
            obtain ⟨we, hwe, hVwe⟩ := (hAiff ze).mp hAt
            have hwel : we.length ≤ wPoly.eval x.length :=
              Nat.le_trans hwe (Nat.le_trans (pV.mono (hzek.symm ▸ hz)) (pV.le_comp M_poly x.length))
            have hRw := hall2 (pair3 [] [] we) (hP2fit [] [] we (Nat.zero_le _) (Nat.zero_le _) hwel)
            simp only [R_sim, getBad, getW, pair3, fstWord_pairWord, sndWord_pairWord, ← hbad_def,
              Bool.and_eq_true] at hRw
            have hcew := (List.all_eq_true.mp hRw.1.1.2) e heMem
            simp only [checkBadEntry, fstWord_pairWord, sndWord_pairWord, hfl,
              Bool.false_eq_true, ↓reduceIte, ← hze_def, hAdvE, Bool.and_eq_true, Bool.or_eq_true,
              Bool.not_eq_true', decide_eq_false_iff_not, compLang, hVwe] at hcew
            exact False.elim (hcew.2.elim (fun h => h hwe) (fun h => by cases h))
      -- Now instantiate `∀` at `z` and look up `aTrue ∈ allWordsUpTo ...`:
      have hRz := hall2 (pair3 [] z []) (hP2fit [] z [] (Nat.zero_le _) hz (Nat.zero_le _))
      simp only [R_sim, getX, getGood, getBad, getZ, pair3, fstWord_pairWord, sndWord_pairWord,
        ← hgood_def, ← hbad_def, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not] at hRz
      have hallC := hRz.1.2.elim (fun h => False.elim (h hz)) id
      rw [unpackList_packList, List.all_eq_true] at hallC
      have hcand := hallC aTrue ((mem_allWordsUpTo _ aTrue).mpr haLen)
      simp only [checkCand, fstWord_pairWord, sndWord_pairWord, hNotRef, Bool.false_or,
        decide_eq_true_eq] at hcand
      rw [← hcand, haDec z rfl]
    refine ⟨y₁, hy₁, fun y₂ hy₂ => ?_⟩
    have hR := hall2 (pair3 y₂ [] []) (hP2fit y₂ [] [] hy₂ (Nat.zero_le _) (Nat.zero_le _))
    simp only [R_sim, getX, getY1, getGood, getY2, getArg, pair3, fstWord_pairWord, sndWord_pairWord,
      ← hy₁_def, ← hgood_def, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not] at hR
    have hsim := hR.2.elim (fun hbad => False.elim (hbad hy₂)) id
    have hst : (evalProg (evalGood goodTbl) [] [] (pair3 x y₁ y₂) pR).steps ≤ M_poly.eval x.length :=
      Nat.le_trans (hRsteps _ _)
        (Nat.le_trans (bR.mono (hArgBound x y₁ y₂ hy₁ hy₂)) (bR.le_comp argMax x.length))
    have hcongr := evalProg_oracle_congr_len (evalGood goodTbl) A [] []
      (pair3 x y₁ y₂) pR (fun q hq => hGoodSound q (Nat.le_trans hq hst))
    dsimp only [pair3] at hcongr
    rwa [hcongr, hRdec] at hsim

/-- Corollary: `NP ∩ P/log ⊆ L_3`. -/
theorem ks85_plog_np_subset_low3 {A : Lang} (hNP : InNP A) (hPLog : InPLog A) : InLow 3 A :=
  inLow_mono (ks85_plog_np_subset_low2 hNP hPLog)

/-- Helper: when `dec` decides `cnfSat` on all formulas of length `≤ (encodeCnf cur).length`,
`evalCnfSearchLoop` returns a valid satisfying assignment whenever `cur` is satisfiable. -/
theorem evalCnfSearchLoop_correct (stepFn : Word → ProgRes) :
    ∀ (k : Nat) (cur : CnfInst),
      cur.numVars = k →
      (∀ w : Word, w.length ≤ (encodeCnf cur).length → wordToBool (stepFn w).val = cnfSat w) →
      (∃ a : Word, a.length = k ∧ evalCnf cur a = true) →
      (evalCnfSearchLoop stepFn k cur).val.length = k ∧
      evalCnf cur (evalCnfSearchLoop stepFn k cur).val = true
  | 0, cur, hnv, _, ⟨a, ha, hev⟩ => by
    cases a with
    | nil => simp [evalCnfSearchLoop, hev]
    | cons _ _ => simp at ha
  | k + 1, cur, hnv, hdec, ⟨a, ha, hev⟩ => by
    have hpos : 0 < cur.numVars := by omega
    have hltF := encodeCnf_restrict_length_lt cur hpos false
    have hltT := encodeCnf_restrict_length_lt cur hpos true
    have hdecF : wordToBool (stepFn (encodeCnf (restrictCnf cur false))).val =
        cnfSat (encodeCnf (restrictCnf cur false)) :=
      hdec _ (Nat.le_of_lt hltF)
    simp only [evalCnfSearchLoop, hdecF]
    cases hsatF : cnfSat (encodeCnf (restrictCnf cur false)) with
    | true =>
      have hExF : ∃ a' : Word, a'.length = k ∧ evalCnf (restrictCnf cur false) a' = true := by
        rw [cnfSat_iff] at hsatF
        obtain ⟨φ', hφ', a', ha', hev'⟩ := hsatF
        rw [decodeCnf_encodeCnf] at hφ'; injection hφ' with hφ'; subst hφ'
        exact ⟨a', by simp [restrictCnf, hnv] at ha'; omega, hev'⟩
      have ih := evalCnfSearchLoop_correct stepFn k (restrictCnf cur false)
        (by simp [restrictCnf, hnv]) (fun w hw => hdec w (Nat.le_trans hw (Nat.le_of_lt hltF))) hExF
      exact ⟨by simp [ih.1], by simp only [Bool.not_true]; rw [← evalCnf_restrict]; exact ih.2⟩
    | false =>
      have hExT : ∃ a' : Word, a'.length = k ∧ evalCnf (restrictCnf cur true) a' = true := by
        cases a with
        | nil => simp at ha
        | cons b bs =>
          cases b with
          | false =>
            have hTrue : cnfSat (encodeCnf (restrictCnf cur false)) = true := by
              rw [cnfSat_iff]
              refine ⟨restrictCnf cur false, decodeCnf_encodeCnf _, bs, ?_, ?_⟩
              · simp [restrictCnf, hnv]; simp at ha; omega
              · rwa [evalCnf_restrict]
            rw [hsatF] at hTrue; cases hTrue
          | true =>
            exact ⟨bs, by simp at ha; omega, by rwa [evalCnf_restrict]⟩
      have ih := evalCnfSearchLoop_correct stepFn k (restrictCnf cur true)
        (by simp [restrictCnf, hnv]) (fun w hw => hdec w (Nat.le_trans hw (Nat.le_of_lt hltT))) hExT
      exact ⟨by simp [ih.1], by simp only [Bool.not_false]; rw [← evalCnf_restrict]; exact ih.2⟩

/-- Helper step bound on `evalCnfSearchLoop` when every call takes at most `B` steps. -/
theorem evalCnfSearchLoop_steps_le (stepFn : Word → ProgRes) (B : Nat) :
    ∀ (k : Nat) (cur : CnfInst),
      cur.numVars = k →
      (∀ w : Word, w.length ≤ (encodeCnf cur).length → (stepFn w).steps ≤ B) →
      (evalCnfSearchLoop stepFn k cur).steps ≤ k * (B + 1)
  | 0, _, _, _ => by simp [evalCnfSearchLoop]
  | k + 1, cur, hnv, hB => by
    have hpos : 0 < cur.numVars := by omega
    have hltF := encodeCnf_restrict_length_lt cur hpos false
    have hltT := encodeCnf_restrict_length_lt cur hpos true
    have h1 := hB (encodeCnf (restrictCnf cur false)) (Nat.le_of_lt hltF)
    have hbit : ∀ b : Bool, (encodeCnf (restrictCnf cur b)).length ≤ (encodeCnf cur).length :=
      fun b => by cases b <;> exact Nat.le_of_lt (by first | exact hltF | exact hltT)
    have ih := evalCnfSearchLoop_steps_le stepFn B k
      (restrictCnf cur (!(wordToBool (stepFn (encodeCnf (restrictCnf cur false))).val)))
      (by simp [restrictCnf, hnv]) (fun w hw => hB w (Nat.le_trans hw (hbit _)))
    simp only [evalCnfSearchLoop, Nat.succ_mul]; omega

/-- **Logarithmic Prefix Advice on `CNF-SAT` Collapses `CNF-SAT` to `P`
(`ks85_cnfSat_in_plog_implies_inP`):**
If `cnfSat ∈ InPLogPrefix`, enumerating all `O(n^c)` candidate advice strings and running
self-reducibility search (`cnfSearchWitness`) + polynomial-time assignment verification decides
`cnfSat` in deterministic polynomial time `P`. -/
theorem ks85_cnfSat_in_plog_implies_inP (hPLog : InPLogPrefix cnfSat) : InP cnfSat := by
  obtain ⟨Mprog, bM, c, hMsteps, hAdv⟩ := hPLog
  let Mcl : WordProg := toClosedOracleFree Mprog.1
  let decBody : OracleWordProg := .withInput (.pair (.var 0) (.var 1)) Mcl.1
  let prog : OracleWordProg :=
    .listAny (.wordsUpToLog c .input)
      (.cnfEvalAssign .input (.cnfSearchWitness decBody .input))
  have hprogFree : prog.IsOracleFree = true := by
    simp [prog, OracleWordProg.IsOracleFree]
  obtain ⟨pLogPack, hpLogPack⟩ := packList_allWordsUpTo_log_poly c
  let advMax : PolyBound := (PolyBound.lin.mul (PolyBound.const c)).add (PolyBound.const (2 * c))
  let pairB : PolyBound := ((PolyBound.lin.mul (PolyBound.const 2)).add advMax).add (PolyBound.const 2)
  let stepDec : PolyBound :=
    ((((bM.comp pairB).mul (PolyBound.const 4)).add (PolyBound.lin.mul (PolyBound.const 2))).add
      advMax).add (PolyBound.const 12)
  let stepIter : PolyBound :=
    ((PolyBound.lin.mul (stepDec.add (PolyBound.const 1))).add (PolyBound.lin.mul (PolyBound.const 2))).add
      (PolyBound.const 10)
  let totalB : PolyBound :=
    ((pLogPack.mul stepIter).add (pLogPack.add PolyBound.lin)).add (PolyBound.const 10)
  refine ⟨prog, totalB, fun O' x => ?_, fun x => ?_⟩
  · rw [(evalProg_oracleFree O' emptyOracle [] [] x prog hprogFree).2]
    set ws := allWordsUpTo (c * Nat.log 2 (x.length + 1) + c)
    have hwsLen : ws.length ≤ pLogPack.eval x.length := by
      have h1 := unpackList_length_le (packList ws)
      rw [unpackList_packList] at h1
      exact Nat.le_trans h1 (hpLogPack x.length)
    have hEl : ∀ a ∈ ws,
        (evalProg emptyOracle [] [a] x (.cnfEvalAssign .input (.cnfSearchWitness decBody .input))).steps ≤
          stepIter.eval x.length := by
      intro a ha
      have haLen : a.length ≤ advMax.eval x.length := by
        have h1 := (mem_allWordsUpTo _ a).mp ha
        have hlog : Nat.log 2 (x.length + 1) ≤ x.length + 1 :=
          Nat.le_trans Nat.lt_two_pow_self.le (Nat.pow_log_le_self 2 (by omega))
        have h2 := (PolyBound.lin.mul (PolyBound.const c)).le_add (PolyBound.const (2 * c)) x.length
        rw [← PolyBound.eval_mul] at h2; simp only [PolyBound.eval_lin, PolyBound.eval_const] at h2
        dsimp only [advMax]; nlinarith
      simp only [evalProg]
      cases hd : decodeCnf x with
      | none =>
        have h2x : 2 * x.length ≤ (PolyBound.lin.mul (PolyBound.const 2)).eval x.length := by
          rw [← PolyBound.eval_mul]; simp only [PolyBound.eval_lin, PolyBound.eval_const]; omega
        have h1 := (PolyBound.lin.mul (stepDec.add (PolyBound.const 1))).le_add
          (PolyBound.lin.mul (PolyBound.const 2)) x.length
        have h2 := ((PolyBound.lin.mul (stepDec.add (PolyBound.const 1))).add
          (PolyBound.lin.mul (PolyBound.const 2))).le_add (PolyBound.const 10) x.length
        simp only [PolyBound.eval_const] at h2
        dsimp only [stepIter]; omega
      | some φ =>
        have hnv : φ.numVars ≤ x.length := by
          rw [decodeCnf_sound hd]; simp only [encodeCnf, List.length_append, unary_length]; omega
        have hDecB : ∀ w : Word, w.length ≤ (encodeCnf φ).length →
            (evalProg emptyOracle [] (w :: [a]) x decBody).steps ≤ stepDec.eval x.length := by
          intro w hw
          have hwx : w.length ≤ x.length := by rw [decodeCnf_sound hd]; exact hw
          have hpl : (pairWord w a).length ≤ pairB.eval x.length := by
            rw [pairWord_length]
            have h1 := (PolyBound.lin.mul (PolyBound.const 2)).le_add advMax x.length
            have h2 := ((PolyBound.lin.mul (PolyBound.const 2)).add advMax).le_add
              (PolyBound.const 2) x.length
            rw [← PolyBound.eval_mul] at h1
            simp only [PolyBound.eval_lin, PolyBound.eval_const] at h1 h2
            dsimp only [pairB]; omega
          have ⟨_, hsM⟩ := evalProg_toClosedOracleFree emptyOracle [] (pairWord w a) Mprog.1
          have hms : (evalProg emptyOracle [] [] (pairWord w a) Mprog.1).steps ≤
              (bM.comp pairB).eval x.length :=
            Nat.le_trans (hMsteps _) (Nat.le_trans (bM.mono hpl) (bM.le_comp pairB x.length))
          simp only [decBody, evalProg, List.getD_cons_zero, List.getD_cons_succ]
          have h1 := ((bM.comp pairB).mul (PolyBound.const 4)).le_add
            (PolyBound.lin.mul (PolyBound.const 2)) x.length
          have h2 := (((bM.comp pairB).mul (PolyBound.const 4)).add
            (PolyBound.lin.mul (PolyBound.const 2))).le_add advMax x.length
          have h3 := ((((bM.comp pairB).mul (PolyBound.const 4)).add
            (PolyBound.lin.mul (PolyBound.const 2))).add advMax).le_add (PolyBound.const 12) x.length
          rw [← PolyBound.eval_mul, ← PolyBound.eval_mul] at h1
          simp only [PolyBound.eval_lin, PolyBound.eval_const] at h1 h2 h3
          dsimp only [stepDec, Mcl]; omega
        have hLoop := evalCnfSearchLoop_steps_le
          (fun w => evalProg emptyOracle [] (w :: [a]) x decBody) (stepDec.eval x.length)
          φ.numVars φ rfl hDecB
        have hmul : φ.numVars * (stepDec.eval x.length + 1) ≤
            (PolyBound.lin.mul (stepDec.add (PolyBound.const 1))).eval x.length := by
          rw [← PolyBound.eval_mul]
          exact Nat.mul_le_mul (by simp only [PolyBound.eval_lin]; omega)
            (stepDec.le_add (PolyBound.const 1) x.length)
        have h2x : 2 * x.length ≤ (PolyBound.lin.mul (PolyBound.const 2)).eval x.length := by
          rw [← PolyBound.eval_mul]; simp only [PolyBound.eval_lin, PolyBound.eval_const]; omega
        have h1 := (PolyBound.lin.mul (stepDec.add (PolyBound.const 1))).le_add
          (PolyBound.lin.mul (PolyBound.const 2)) x.length
        have h2 := ((PolyBound.lin.mul (stepDec.add (PolyBound.const 1))).add
          (PolyBound.lin.mul (PolyBound.const 2))).le_add (PolyBound.const 10) x.length
        simp only [PolyBound.eval_const] at h2
        dsimp only [stepIter]; omega
    have hfold := evalListFold_steps_le false _ _ ws hEl
    simp only [evalProg] at hfold
    have hmul : ws.length * stepIter.eval x.length ≤ (pLogPack.mul stepIter).eval x.length := by
      rw [← PolyBound.eval_mul]; exact Nat.mul_le_mul_right _ hwsLen
    have hpk := hpLogPack x.length
    simp only [prog, evalProg, unpackList_packList]
    have ha1 := (pLogPack.mul stepIter).le_add (pLogPack.add PolyBound.lin) x.length
    have ha2 := ((pLogPack.mul stepIter).add (pLogPack.add PolyBound.lin)).le_add
      (PolyBound.const 10) x.length
    have ha3 := pLogPack.le_add PolyBound.lin x.length
    simp only [PolyBound.eval_lin, PolyBound.eval_const] at ha2 ha3
    dsimp only [totalB, ws] at *; omega
  · apply Bool.eq_iff_iff.mpr
    simp only [prog, evalProg, unpackList_packList, evalListFold_false_iff,
      wordToBool_singleton, cnfSat_iff]
    constructor
    · rintro ⟨a, _, hEv⟩
      cases hd : decodeCnf x with
      | none => simp [cnfEvalAssignWord, hd] at hEv
      | some φ =>
        simp only [hd, cnfEvalAssignWord, Bool.and_eq_true, decide_eq_true_eq] at hEv
        exact ⟨φ, rfl, _, hEv.1, hEv.2⟩
    · rintro ⟨φ, hd, assign, hlen, hev⟩
      obtain ⟨adv, hadvLen, hadvDec⟩ := hAdv x.length
      refine ⟨adv, (mem_allWordsUpTo _ adv).mpr hadvLen, ?_⟩
      simp only [hd, cnfEvalAssignWord, Bool.and_eq_true, decide_eq_true_eq]
      have hstepDec : ∀ w : Word, w.length ≤ (encodeCnf φ).length →
          wordToBool (evalProg emptyOracle [] (w :: [adv]) x decBody).val = cnfSat w := by
        intro w hw
        have hwx : w.length ≤ x.length := by rw [decodeCnf_sound hd]; exact hw
        simp only [decBody, evalProg, List.getD_cons_zero, List.getD_cons_succ]
        rw [(evalProg_toClosedOracleFree emptyOracle [] (pairWord w adv) Mprog.1).1]
        exact hadvDec w hwx
      exact evalCnfSearchLoop_correct
        (fun w => evalProg emptyOracle [] (w :: [adv]) x decBody) φ.numVars φ rfl hstepDec
        ⟨assign, hlen, hev⟩

/-- **Logarithmic Advice Collapse to `P = NP` (`ks85_sat_in_plog_implies_p_eq_np`):**
If `cnfSat` is `NP`-complete and admits prefix `O(log n)` advice (`InPLogPrefix cnfSat`), then
`P = NP`. -/
theorem ks85_sat_in_plog_implies_p_eq_np (hComp : IsNPComplete cnfSat)
    (hPLog : InPLogPrefix cnfSat) : ∀ L : Lang, InNP L → InP L :=
  fun L hL => inPOracle_of_manyOne (hComp.2 L hL) (ks85_cnfSat_in_plog_implies_inP hPLog)

end PNP.KS85
