/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BBL23WeightedPolynomialCalculusCore
import PNP.AlgebraicPCRVerifier
import PNP.HeytingFPBinaryBridge

/-!
# Bonacina–Bonet–Levy (2023/2024) Clocked `BMPolyTimeFn` & `CookReckhowVerifier` for `wPC_{F_2, Z}`

This module constructs the deterministic polynomial-time bit-level Cook–Reckhow proof verifier for
twin-variable Weighted Polynomial Calculus `wPC_{F_2, Z}` of Ilario Bonacina, Maria Luisa Bonet,
and Jordi Levy, *Polynomial Calculus for MaxSAT* (Proc. SAT 2023, LIPIcs vol. 271, pp. 5:1–5:17,
`doi:10.4230/LIPIcs.SAT.2023.5`; *Artificial Intelligence* 337 (2024), 104208,
`doi:10.1016/j.artint.2024.104208`):

1. **Multilinear `𝔽₂` Twin-Variable Word Codec & Weighted-State Checker (`Section 1`):**
   - Bridges `AlgebraicF2PolyWordCore` (`2 * n` twin variables via `pcrVar`) to
     `BBL23WeightedPolynomialCalculusCore` (`TwinVar n`, `H_twin (ZMod 2) n`, `twinClausePoly`)
     via `liftPcrToTwinPoly` and the three-monomial `CorePolyTimeFn` gadget `twinMonoShiftPolyW`.
   - Implements the deterministic polynomial-time step-list verifier `checkWPCZF2StepsW`
     (enforcing Definition 3.3: head item `[1, +1]` and positive weights `+1` on all residual items)
     and formula verifier `checkWPCZF2ProofWord`, proving both `CorePolyTimeFn`
     (`core_checkWPCZF2ProofWord`) and physical `BinaryMachine` `BMPolyTimeFn`
     (`bmPolyTimeFn_checkWPCZF2ProofWord`).

2. **Direct Constructive Compilation to `WPCZProofOf`, Cube-Splitting Completeness, &
   `wpcZF2Verifier` (`Section 2`):**
   - Compiles every proof word accepted by `checkWPCZF2StepsW` on a canonical CNF directly into a
     pure-`IsSplitOnly` `WPCZProofOf (H_twin (ZMod 2) n) (twinEncodeCNF (ZMod 2) cnf) ⟨1, 1⟩` of
     linear step size (`checkWPCZF2StepsW_sound_wpcZ`, `wpcZF2Verifier_accepts_cnf_sound_wpcZ`).
   - Proves completeness on all unsatisfiable CNFs and formulas (`checkWPCZF2ProofWord_complete`),
     packaging the clocked `CookReckhowSystem` (`wpcZF2System`) and `CookReckhowVerifier`
     (`wpcZF2Verifier : ClockedVerifierFor coSatWord`).

## References

- Ilario Bonacina, Maria Luisa Bonet, and Jordi Levy (2023), *Polynomial Calculus for MaxSAT*,
  Proc. 26th International Conference on Theory and Applications of Satisfiability Testing
  (SAT 2023), LIPIcs vol. 271, pp. 5:1–5:17, `doi:10.4230/LIPIcs.SAT.2023.5`.
- Ilario Bonacina, Maria Luisa Bonet, and Jordi Levy (2024), *Polynomial calculus for MaxSAT*,
  Artificial Intelligence 337, 104208, `doi:10.1016/j.artint.2024.104208`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BBL23WeightedPCCookReckhowVerifier

open PNP.SATCertificate
open PNP.FiniteSearch (Assignment Formula)
open PNP.OptimalProofSystems
open PNP.ProofAutomatabilityCore
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.HeytingFPBinaryBridge hiding blanks
open PNP.BinarySATCodecBridge
open PNP.DAGResolutionWordCore
open PNP.DAGResolutionVerifier
open PNP.BinarySATToCanonicalCNF
open PNP.AlgebraicProofCore (pcrVar twinBoolAx pcrClausePoly)
open PNP.AlgebraicF2PolyWordCore
open PNP.HeytingRefutationLattice
  (fstWord sndWord pairWord unpairWord pairWord_length fstWord_pairWord sndWord_pairWord
    fstWord_length_le sndWord_length_le unpairWord_pairWord)
open PNP.AlgebraicProofVerifiers
  (algVerif_checkPolyW_one algVerif_checkPolyW_nil algVerif_checkPolyW_concat
    zmod2_mvPoly_add_self zmod2_mvPoly_sub_eq_add)
open PNP.MaxSATResolutionCore
open PNP.BBL23WeightedPolynomialCalculusCore

private theorem perm_by_count {α : Type} {l₁ l₂ : List α}
    (h : ∀ [DecidableEq α] (x : α), l₁.count x = l₂.count x) : l₁.Perm l₂ := by
  classical
  exact List.perm_iff_count.mpr h

/-! ## Section 3: Clocked `CorePolyTimeFn` / `BMPolyTimeFn` & `CookReckhowVerifier` for `wPC_{F_2, Z}` -/

/-- Map a `PCR` variable index `u : Fin (2 * n)` (`2 * v + (0 or 1)`) to `TwinVar n = Fin n × Bool`. -/
def twinOfPcrIdx {n : Nat} (u : Fin (2 * n)) : TwinVar n :=
  (⟨u.val / 2, by omega⟩, decide (u.val % 2 = 0))

/-- Inverse map from `TwinVar n` to `Fin (2 * n)`, coinciding with `pcrVar tv.1 tv.2`. -/
def pcrIdxOfTwin {n : Nat} (tv : TwinVar n) : Fin (2 * n) :=
  pcrVar tv.1 tv.2

/-- `twinOfPcrIdx (pcrVar v b) = (v, b)`. -/
@[simp] theorem twinOfPcrIdx_pcrVar {n : Nat} (v : Fin n) (b : Bool) :
    twinOfPcrIdx (pcrVar v b) = (v, b) := by
  dsimp only [twinOfPcrIdx, pcrVar]
  cases b
  · refine Prod.ext (Fin.ext ?_) ?_
    · simp; omega
    · simp
  · refine Prod.ext (Fin.ext ?_) ?_
    · simp
    · simp

/-- `pcrIdxOfTwin (twinOfPcrIdx u) = u`. -/
@[simp] theorem pcrIdxOfTwin_twinOfPcrIdx {n : Nat} (u : Fin (2 * n)) :
    pcrIdxOfTwin (twinOfPcrIdx u) = u := by
  ext
  dsimp only [pcrIdxOfTwin, twinOfPcrIdx, pcrVar]
  by_cases h : u.val % 2 = 0
  · simp only [decide_eq_true h, ↓reduceIte]; omega
  · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]; omega

/-- Rename a `Fin (2 * n)` polynomial over `ZMod 2` into `MvPolynomial (TwinVar n) (ZMod 2)`. -/
noncomputable def liftPcrToTwinPoly {n : Nat}
    (p : MvPolynomial (Fin (2 * n)) (ZMod 2)) : MvPolynomial (TwinVar n) (ZMod 2) :=
  MvPolynomial.rename twinOfPcrIdx p

/-- Evaluating `liftPcrToTwinPoly p` on any `α : TwinVar n → ZMod 2` agrees with evaluating `p`
on `α ∘ twinOfPcrIdx`. -/
theorem eval_liftPcrToTwinPoly {n : Nat} (α : TwinVar n → ZMod 2)
    (p : MvPolynomial (Fin (2 * n)) (ZMod 2)) :
    MvPolynomial.eval α (liftPcrToTwinPoly p) = MvPolynomial.eval (α ∘ twinOfPcrIdx) p :=
  MvPolynomial.eval_rename twinOfPcrIdx α p

/-- `liftPcrToTwinPoly (mlRep p)` is `H_twin`-equivalent to `liftPcrToTwinPoly p`. -/
theorem hEquiv_liftPcrToTwinPoly_mlRep {n : Nat}
    (p : MvPolynomial (Fin (2 * n)) (ZMod 2)) :
    HEquiv (H_twin (ZMod 2) n) (liftPcrToTwinPoly (mlRep p)) (liftPcrToTwinPoly p) := by
  intro α _
  rw [eval_liftPcrToTwinPoly, eval_liftPcrToTwinPoly, eval_mlRep]

/-- `liftPcrToTwinPoly (pcrClausePoly (ZMod 2) c)` equals `twinClausePoly (Fq := ZMod 2) c`. -/
theorem liftPcrToTwinPoly_pcrClausePoly {n : Nat} (c : Clause n) :
    liftPcrToTwinPoly (pcrClausePoly (ZMod 2) c) = twinClausePoly (Fq := ZMod 2) c := by
  induction c with
  | nil => simp [pcrClausePoly, twinClausePoly, liftPcrToTwinPoly]
  | cons l rest ih =>
      dsimp only [pcrClausePoly, twinClausePoly, liftPcrToTwinPoly] at ih ⊢
      rw [List.map_cons, List.prod_cons, map_mul, MvPolynomial.rename_X, twinOfPcrIdx_pcrVar, ih,
        List.map_cons, List.prod_cons]
      rfl

/-- `liftPcrToTwinPoly (twinBoolAx (ZMod 2) v)` vanishes on `HCompat (H_twin (ZMod 2) n)`. -/
theorem eval_liftPcrToTwinPoly_twinBoolAx {n : Nat} (v : Fin n)
    {α : TwinVar n → ZMod 2} (hα : HCompat (H_twin (ZMod 2) n) α) :
    MvPolynomial.eval α (liftPcrToTwinPoly (twinBoolAx (ZMod 2) v)) = 0 := by
  obtain ⟨a, rfl⟩ := (hCompat_hTwin_iff α).mp hα
  rw [eval_liftPcrToTwinPoly]
  dsimp only [twinBoolAx]
  simp only [map_sub, map_add, map_one, MvPolynomial.eval_X, Function.comp_apply,
    twinOfPcrIdx_pcrVar, twinAssign]
  cases a v <;> decide

/-- Word-level three-monomial polynomial `mono * (1 + x_v + x̄_v)` (`twinBoolAx v * mono` mod
`x^2 = x`) over `2 * n` variables. -/
def twinMonoShiftPolyW (vW monoW : BWord) : BWord :=
  let xvW := unaryAddW vW vW
  let xbarW := true :: xvW
  encodePairList [monoW, insertVarMonoW xvW monoW, insertVarMonoW xbarW monoW]

/-- `twinMonoShiftPolyW` preserves `CorePolyTimeFn`. -/
theorem core_twinMonoShiftPolyW_of {fv fmono : BWord → BWord}
    (hv : CorePolyTimeFn fv) (hmono : CorePolyTimeFn fmono) :
    CorePolyTimeFn (fun u => twinMonoShiftPolyW (fv u) (fmono u)) := by
  let p_xv := core_unaryAdd_of hv hv
  let p_xb := core_consBit_of p_xv true
  let m1 := core_insertVarMonoW_of p_xv hmono
  let m2 := core_insertVarMonoW_of p_xb hmono
  exact (core_pair hmono (core_pair m1 (core_pair m2 (core_const [])))).of_eq fun _ => rfl

/-- `twinMonoShiftPolyW (unary v.val) monoW` is a valid `2 * n`-variable polynomial word whose
decoded polynomial equals `mlRep (monomial (setExp S) 1 * twinBoolAx (ZMod 2) v)`. -/
theorem twinMonoShiftPolyW_spec {n : Nat} (v : Fin n) {monoW : BWord}
    (hmono : checkMonoW (unary (2 * n)) monoW = true) :
    checkPolyW (unary (2 * n)) (twinMonoShiftPolyW (unary v.val) monoW) = true ∧
      decodeF2Poly (2 * n) (twinMonoShiftPolyW (unary v.val) monoW) =
        mlRep (MvPolynomial.monomial (setExp (decodeF2MonoSet (2 * n) monoW)) 1 *
          twinBoolAx (ZMod 2) v) := by
  obtain ⟨S, rfl⟩ := (checkMonoW_iff (2 * n) monoW).mp hmono
  rw [decodeF2MonoSet_encodeF2Mono]
  have hxv : unaryAddW (unary v.val) (unary v.val) = unary (pcrVar v true).val := by
    rw [unaryAddW_eq]; congr 1; simp only [pcrVar, ↓reduceIte]; omega
  have hxb : (true :: unary (pcrVar v true).val) = unary (pcrVar v false).val := by
    simp only [pcrVar, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, unary, List.replicate_succ,
      List.cons_append]
  dsimp only [twinMonoShiftPolyW]
  rw [hxv, hxb, insertVarMonoW_encodeF2Mono, insertVarMonoW_encodeF2Mono]
  refine ⟨(checkPolyW_iff (2 * n) _).mpr ⟨_, rfl, fun mw hmw => ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmw
    rcases hmw with rfl | rfl | rfl <;> exact checkMonoW_encodeF2Mono _
  · simp only [decodeF2Poly_encodePairList, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, decodeF2MonoSet_encodeF2Mono]
    dsimp only [twinBoolAx]
    rw [zmod2_mvPoly_sub_eq_add, mul_add, mul_add, mul_one, mlRep_add, mlRep_add]
    have hmul_var : ∀ u : Fin (2 * n),
        mlRep (MvPolynomial.monomial (setExp S) (1 : ZMod 2) * MvPolynomial.X u) =
          MvPolynomial.monomial (setExp (insert u S)) 1 := by
      intro u
      have h1 : MvPolynomial.monomial (setExp S) (1 : ZMod 2) * MvPolynomial.X u =
          MvPolynomial.monomial (Finsupp.single u 1 + setExp S) 1 := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, add_comm, one_mul]
      have hsupp : (Finsupp.single u 1 + setExp S).support = insert u S := by
        ext i
        by_cases hi : i = u
        · subst hi; simp [setExp]
        · simp [hi, Finsupp.mem_support_iff, setExp, Finsupp.single_apply]
      rw [h1, mlRep_monomial, hsupp]
    have hself : mlRep (MvPolynomial.monomial (setExp S) (1 : ZMod 2)) =
        MvPolynomial.monomial (setExp S) 1 := by
      have hsupp0 : (setExp S).support = S := by
        ext i; simp [Finsupp.mem_support_iff, setExp, Finsupp.single_apply]
      rw [mlRep_monomial, hsupp0]
    rw [hmul_var (pcrVar v true), hmul_var (pcrVar v false), hself]
    abel

/-- Check whether `itemW = pairWord signW polyW` is a valid unit-signed weighted polynomial item
over `m2W = unary (2 * n)` (`signW ∈ {[true], [false]}` and `checkPolyW m2W polyW = true`). -/
def checkWPCZItemW (m2W itemW : BWord) : Bool :=
  (unpairWord itemW).isSome &&
    ((fstWord itemW == [true]) || (fstWord itemW == [false])) &&
    checkPolyW m2W (sndWord itemW)

/-- `checkWPCZItemW` is computable in polynomial time (`CorePolyTimeFn`). -/
theorem core_checkWPCZItemW {fm2 fitem : BWord → BWord}
    (hm2 : CorePolyTimeFn fm2) (hitem : CorePolyTimeFn fitem) :
    CorePolyTimeFn (fun u => [checkWPCZItemW (fm2 u) (fitem u)]) := by
  let p_sign := core_fst_of hitem
  have p_signOk : CorePolyTimeFn (fun u =>
      [(fstWord (fitem u) == [true]) || (fstWord (fitem u) == [false])]) :=
    (core_ite (core_eq p_sign (core_const [true])) (core_const [true])
      (core_eq p_sign (core_const [false]))).of_eq fun u => by
      cases (fstWord (fitem u) == [true]) <;> cases (fstWord (fitem u) == [false]) <;> rfl
  exact (core_andW (core_andW (core_unpair_isSome_of hitem) p_signOk)
    (core_checkPolyW hm2 (core_snd_of hitem))).of_eq fun _ => rfl

/-- Check whether `stateW` is a valid `encodePairList` of unit-signed `wPC_{F_2, Z}` items. -/
def checkWPCZStateW (m2W stateW : BWord) : Bool :=
  decide (decodePairList stateW |>.isSome) &&
    (pairListStateFoldl
      (fun itemW st m2 => if st == [true] && checkWPCZItemW m2 itemW then [true] else [false])
      stateW [true] m2W == [true])

/-- `checkWPCZStateW` preserves `CorePolyTimeFn`. -/
theorem core_checkWPCZStateW {fm2 fst : BWord → BWord}
    (hm2 : CorePolyTimeFn fm2) (hst : CorePolyTimeFn fst) :
    CorePolyTimeFn (fun u => [checkWPCZStateW (fm2 u) (fst u)]) := by
  let itemStep : BWord → BWord → BWord → BWord :=
    fun itemW st m2 => if st == [true] && checkWPCZItemW m2 itemW then [true] else [false]
  have hstep : CorePolyTimeFn
      (fun q => itemStep (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))) := by
    let p_cond := core_andW (core_eq (core_fst_of core_snd) (core_const [true]))
      (core_checkWPCZItemW (core_snd_of core_snd) core_fst)
    refine (core_ite p_cond (core_const [true]) (core_const [false])).of_eq fun q => ?_
    dsimp only [itemStep, p_cond]
    cases (fstWord (sndWord q) == [true]) <;>
    cases checkWPCZItemW (sndWord (sndWord q)) (fstWord q) <;>
    rfl
  have hfold := core_pairListStateFoldl hst (core_const [true])
    (itemStep := fun itemW st u => itemStep itemW st (fm2 u))
    ((core_comp hstep (core_pair core_fst (core_pair (core_fst_of core_snd)
      (core_comp hm2 (core_snd_of core_snd))))).of_eq fun p => by
        simp [fstWord_pairWord, sndWord_pairWord])
    (fun _ st _ => st = [true] ∨ st = [false])
    2 0
    (fun _ => Or.inl rfl)
    (fun _ st _ _ h => by rcases h with rfl | rfl <;> simp)
    (fun _ _ _ _ _ _ _ _ => by dsimp only [itemStep]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl])
  have hfold' : CorePolyTimeFn (fun u => pairListStateFoldl itemStep (fst u) [true] (fm2 u)) :=
    hfold.of_eq fun u => pairListStateFoldl_congr fun _ _ => rfl
  exact (core_andW (core_isPairList_of hst) (core_eq hfold' (core_const [true]))).of_eq fun _ => rfl

/-- Check that every residual item in `stateW` has positive weight `+1` (`fstWord itemW == [true]`),
enforcing Definition 3.3(2) of Bonacina–Bonet–Levy. -/
def allItemsPosW (stateW : BWord) : Bool :=
  decide (decodePairList stateW |>.isSome) &&
    (pairListStateFoldl
      (fun itemW st _ => if st == [true] && (fstWord itemW == [true]) then [true] else [false])
      stateW [true] [] == [true])

/-- `allItemsPosW` preserves `CorePolyTimeFn`. -/
theorem core_allItemsPosW {fst : BWord → BWord} (hst : CorePolyTimeFn fst) :
    CorePolyTimeFn (fun u => [allItemsPosW (fst u)]) := by
  let itemStep : BWord → BWord → BWord → BWord :=
    fun itemW st _ => if st == [true] && (fstWord itemW == [true]) then [true] else [false]
  have hstep : CorePolyTimeFn
      (fun q => itemStep (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))) := by
    let p_cond := core_andW (core_eq (core_fst_of core_snd) (core_const [true]))
      (core_eq (core_fst_of core_fst) (core_const [true]))
    refine (core_ite p_cond (core_const [true]) (core_const [false])).of_eq fun q => ?_
    dsimp only [itemStep, p_cond]
    cases (fstWord (sndWord q) == [true]) <;>
    cases (fstWord (fstWord q) == [true]) <;>
    rfl
  have hfold := core_pairListStateFoldl hst (core_const [true]) hstep
    (fun _ st _ => st = [true] ∨ st = [false])
    2 0
    (fun _ => Or.inl rfl)
    (fun _ st _ _ h => by rcases h with rfl | rfl <;> simp)
    (fun _ _ _ _ _ _ _ _ => by dsimp only [itemStep]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl])
  exact (core_andW (core_isPairList_of hst) (core_eq hfold (core_const [true]))).of_eq fun _ => rfl

private theorem pcrClauseMonoW_length_le (clauseW : BWord) :
    (pcrClauseMonoW clauseW).length ≤ 10 * clauseW.length + 1 := by
  dsimp only [pcrClauseMonoW, pairListStateFoldl]
  rw [pairWord_length, List.length_nil, Nat.add_zero]
  have hlit_len : ∀ litW : BWord,
      (PNP.AlgebraicF2PolyWordCore.pcrLitVarW litW).length ≤ 2 * litW.length + 2 := by
    intro litW
    dsimp only [PNP.AlgebraicF2PolyWordCore.pcrLitVarW]
    have hsnd : (sndWord litW).length ≤ litW.length := sndWord_length_le litW
    have hadd : (unaryAddW (sndWord litW) (sndWord litW)).length ≤ 2 * (sndWord litW).length + 1 := by
      simp only [unaryAddW, List.length_append, List.length_replicate, List.length_tail, Nat.mul_one]
      omega
    split_ifs
    · simp only [List.length_cons]; omega
    · omega
  have hgen : ∀ (bits rem st : BWord),
      st.length + 5 * rem.length ≤ 5 * clauseW.length →
      (sndWord (bits.foldl (fun acc _ =>
        if (fstWord acc).isEmpty then acc
        else pairWord (sndWord (fstWord acc))
          (insertVarMonoW (PNP.AlgebraicF2PolyWordCore.pcrLitVarW (fstWord (fstWord acc)))
            (sndWord acc)))
        (pairWord rem st))).length ≤ 5 * clauseW.length := by
    intro bits
    induction bits with
    | nil =>
        intro rem st hle
        simp only [List.foldl_nil, sndWord_pairWord]; omega
    | cons _ bs ih =>
        intro rem st hle
        simp only [List.foldl_cons, fstWord_pairWord, sndWord_pairWord]
        cases rem with
        | nil =>
            simp only [List.isEmpty_nil, ↓reduceIte]
            exact ih [] st hle
        | cons b br =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            have hpair : 2 * (fstWord (b :: br)).length + (sndWord (b :: br)).length + 1 ≤
                (b :: br).length := by
              rcases hu : unpairWord (b :: br) with _ | ⟨hd, tl⟩
              · simp [fstWord, sndWord, hu]
              · have hu' := hu
                dsimp only [unpairWord] at hu'
                rcases hp : SATCertificate.parseUnary (b :: br) with _ | ⟨k, rest⟩
                · simp [hp] at hu'
                · simp only [hp] at hu'
                  split_ifs at hu' with hkr
                  simp only [Option.some.injEq, Prod.mk.injEq] at hu'
                  rcases hu' with ⟨rfl, rfl⟩
                  have hps := SATCertificate.parseUnary_sound hp
                  simp only [fstWord, sndWord, hu, Option.getD_some]
                  rw [hps, List.length_append, unary_length, List.length_take,
                    List.length_drop, Nat.min_eq_left hkr]
                  omega
            have hi := insertVarMonoW_length_le
              (PNP.AlgebraicF2PolyWordCore.pcrLitVarW (fstWord (b :: br))) st
            have hv := hlit_len (fstWord (b :: br))
            exact ih (sndWord (b :: br))
              (insertVarMonoW (PNP.AlgebraicF2PolyWordCore.pcrLitVarW (fstWord (b :: br))) st)
              (by omega)
  have hm := hgen clauseW clauseW [] (by simp)
  omega

/-- Initial unit-positive `wPC_{F_2, Z}` state word `[⟨pcrClauseMonoW c, +1⟩ | c ∈ cnf]`. -/
def initWPCZStateW (cnfW : BWord) : BWord :=
  pairListMapW (fun clauseW _ => pairWord [true] (pcrClauseMonoW clauseW)) cnfW []

/-- `initWPCZStateW` preserves `CorePolyTimeFn`. -/
theorem core_initWPCZStateW_of {fcnf : BWord → BWord} (hcnf : CorePolyTimeFn fcnf) :
    CorePolyTimeFn (fun u => initWPCZStateW (fcnf u)) := by
  have hf_step : CorePolyTimeFn (fun q => pairWord [true] (pcrClauseMonoW (fstWord q))) :=
    core_pair (core_const [true]) (core_pcrClauseMonoW_of core_fst)
  have hmap := core_pairListMapW_of hcnf
    (f := fun item _ => pairWord [true] (pcrClauseMonoW item))
    hf_step 10 4 0
    (fun _ item => by
      have hp := pcrClauseMonoW_length_le item
      rw [pairWord_length, List.length_singleton, Nat.pow_zero, Nat.mul_one]
      omega)
  exact hmap.of_eq fun _ =>
    congrArg pairListReverseW (pairListStateFoldl_congr fun _ _ => rfl)

/-- Rule-body transition check from `curStateW` to `nextStateW = sndWord stepW` for a single
word-level `wPC_{F_2, Z}` step `stepW = pairWord ruleW nextStateW`:
- `[false, false, false]`: `rotLeft` (`a :: rest ↦ rest ++ [a]`);
- `[false, false, true]`: `swapHead` (`a :: b :: rest ↦ b :: a :: rest`);
- `[false, true, false]`: `introCancelPair polyW` (`rest ↦ [polyW, +1] :: [polyW, -1] :: rest`);
- `[false, true, true]`: `elimCancelPair` (`[fW, +1] :: [gW, -1] :: rest ↦ rest` if `f ≡ g`);
- `[true, false, false]`: `zeroPolyFold` (`[zW, ±1] :: rest ↦ rest` if `z ≡ 0`, `[BBL23-E0]`);
- `[true, false, true]`: `twinEquivStep (vW, monoW)` (`[f, s] ↦ [f + mono * twinBoolAx v, s]`);
- `[true, true, false]`: `splitVar uW` (`[f, s] ↦ [X_u * f, s] :: [X_u * f + f, s]`). -/
def checkWPCZRuleBodyW (nW m2W curStateW stepW : BWord) : Bool :=
  let ruleW := fstWord stepW
  let nextStateW := sndWord stepW
  let tag := fstWord ruleW
  let arg := sndWord ruleW
  let it1 := fstWord curStateW
  let rest1 := sndWord curStateW
  let it2 := fstWord rest1
  let rest2 := sndWord rest1
  let out1 := fstWord nextStateW
  let nrest1 := sndWord nextStateW
  let out2 := fstWord nrest1
  let nrest2 := sndWord nrest1
  if tag == [false, false, false] then
    (!curStateW.isEmpty) &&
      (nextStateW == pairListConcatW rest1 (pairWord it1 []))
  else if tag == [false, false, true] then
    (!curStateW.isEmpty) && (!rest1.isEmpty) &&
      (nextStateW == pairWord it2 (pairWord it1 rest2))
  else if tag == [false, true, false] then
    checkPolyW m2W arg &&
      (nextStateW == pairWord (pairWord [true] arg) (pairWord (pairWord [false] arg) curStateW))
  else if tag == [false, true, true] then
    (!curStateW.isEmpty) && (!rest1.isEmpty) &&
      (fstWord it1 == [true]) && (fstWord it2 == [false]) &&
      f2PolyEqW (sndWord it1) (sndWord it2) &&
      (nextStateW == rest2)
  else if tag == [true, false, false] then
    (!curStateW.isEmpty) &&
      f2PolyEqW (sndWord it1) [] &&
      (nextStateW == rest1)
  else if tag == [true, false, true] then
    let vW := fstWord arg
    let monoW := sndWord arg
    (!curStateW.isEmpty) && (!nextStateW.isEmpty) &&
      (isUnaryWordBool vW && isUnaryWordBool nW && decide (vW.length < nW.length)) &&
      checkMonoW m2W monoW &&
      (nrest1 == rest1) && (fstWord out1 == fstWord it1) &&
      f2PolyEqW (sndWord out1)
        (pairListConcatW (sndWord it1) (twinMonoShiftPolyW vW monoW))
  else if tag == [true, true, false] then
    (!curStateW.isEmpty) && (!nextStateW.isEmpty) && (!nrest1.isEmpty) &&
      (isUnaryWordBool arg && isUnaryWordBool m2W && decide (arg.length < m2W.length)) &&
      (nrest2 == rest1) &&
      (fstWord out1 == fstWord it1) && (fstWord out2 == fstWord it1) &&
      f2PolyEqW (sndWord out1) (mulVarF2PolyW arg (sndWord it1)) &&
      f2PolyEqW (sndWord out2)
        (pairListConcatW (mulVarF2PolyW arg (sndWord it1)) (sndWord it1))
  else
    false

/-- Validate one complete `wPC_{F_2, Z}` step `stepW = pairWord ruleW nextStateW`. -/
def checkWPCZOneStepW (nW m2W curStateW stepW : BWord) : Bool :=
  (unpairWord stepW).isSome &&
    checkWPCZStateW m2W (sndWord stepW) &&
    checkWPCZRuleBodyW nW m2W curStateW stepW

private theorem core_notEmpty_of {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => [!(f u).isEmpty]) :=
  (core_ite (core_isNil_of hf) (core_const [false]) (core_const [true])).of_eq fun u => by
    cases (f u).isEmpty <;> rfl

/-- `checkWPCZOneStepW` is computable in deterministic polynomial time (`CorePolyTimeFn`). -/
theorem core_checkWPCZOneStepW :
    CorePolyTimeFn (fun u =>
      let nW := fstWord u; let r1 := sndWord u
      let m2W := fstWord r1; let r2 := sndWord r1
      [checkWPCZOneStepW nW m2W (fstWord r2) (sndWord r2)]) := by
  have p_n := core_fst; have p_r1 := core_snd; have p_m2 := core_fst_of p_r1
  have p_r2 := core_snd_of p_r1; have p_cur := core_fst_of p_r2; have p_step := core_snd_of p_r2
  have p_rule := core_fst_of p_step; have p_next := core_snd_of p_step
  have p_tag := core_fst_of p_rule; have p_arg := core_snd_of p_rule
  have p_it1 := core_fst_of p_cur; have p_rest1 := core_snd_of p_cur
  have p_it2 := core_fst_of p_rest1; have p_rest2 := core_snd_of p_rest1
  have p_out1 := core_fst_of p_next; have p_nrest1 := core_snd_of p_next
  have p_out2 := core_fst_of p_nrest1; have p_nrest2 := core_snd_of p_nrest1
  have b_rot := core_andW (core_notEmpty_of p_cur)
    (core_eq p_next (core_pairListConcatW_of p_rest1 (core_pair p_it1 (core_const []))))
  have b_swap := core_andW (core_andW (core_notEmpty_of p_cur) (core_notEmpty_of p_rest1))
    (core_eq p_next (core_pair p_it2 (core_pair p_it1 p_rest2)))
  have b_intro := core_andW (core_checkPolyW p_m2 p_arg)
    (core_eq p_next (core_pair (core_pair (core_const [true]) p_arg)
      (core_pair (core_pair (core_const [false]) p_arg) p_cur)))
  have b_elim := core_andW
    (core_andW (core_andW (core_andW
      (core_andW (core_notEmpty_of p_cur) (core_notEmpty_of p_rest1))
      (core_eq (core_fst_of p_it1) (core_const [true])))
      (core_eq (core_fst_of p_it2) (core_const [false])))
      (core_f2PolyEqW (core_snd_of p_it1) (core_snd_of p_it2)))
    (core_eq p_next p_rest2)
  have b_zfold := core_andW (core_andW (core_notEmpty_of p_cur)
      (core_f2PolyEqW (core_snd_of p_it1) (core_const []))) (core_eq p_next p_rest1)
  have p_vW := core_fst_of p_arg; have p_monoW := core_snd_of p_arg
  have b_twin := core_andW
    (core_andW (core_andW (core_andW (core_andW
      (core_andW (core_notEmpty_of p_cur) (core_notEmpty_of p_next))
      (core_unaryLT_of p_vW p_n)) (core_checkMonoW p_m2 p_monoW))
      (core_eq p_nrest1 p_rest1)) (core_eq (core_fst_of p_out1) (core_fst_of p_it1)))
    (core_f2PolyEqW (core_snd_of p_out1)
      (core_pairListConcatW_of (core_snd_of p_it1) (core_twinMonoShiftPolyW_of p_vW p_monoW)))
  have p_mulU := core_mulVarF2PolyW_of p_arg (core_snd_of p_it1)
  have b_split := core_andW
    (core_andW (core_andW (core_andW (core_andW (core_andW (core_andW
      (core_andW (core_notEmpty_of p_cur) (core_notEmpty_of p_next))
      (core_notEmpty_of p_nrest1)) (core_unaryLT_of p_arg p_m2))
      (core_eq p_nrest2 p_rest1)) (core_eq (core_fst_of p_out1) (core_fst_of p_it1)))
      (core_eq (core_fst_of p_out2) (core_fst_of p_it1)))
      (core_f2PolyEqW (core_snd_of p_out1) p_mulU))
    (core_f2PolyEqW (core_snd_of p_out2) (core_pairListConcatW_of p_mulU (core_snd_of p_it1)))
  have hdisp : CorePolyTimeFn (fun u =>
      [checkWPCZRuleBodyW (fstWord u) (fstWord (sndWord u))
        (fstWord (sndWord (sndWord u))) (sndWord (sndWord (sndWord u)))]) :=
    (core_ite (core_eq p_tag (core_const [false, false, false])) b_rot
      (core_ite (core_eq p_tag (core_const [false, false, true])) b_swap
        (core_ite (core_eq p_tag (core_const [false, true, false])) b_intro
          (core_ite (core_eq p_tag (core_const [false, true, true])) b_elim
            (core_ite (core_eq p_tag (core_const [true, false, false])) b_zfold
              (core_ite (core_eq p_tag (core_const [true, false, true])) b_twin
                (core_ite (core_eq p_tag (core_const [true, true, false])) b_split
                  (core_const [false])))))))).of_eq fun u => by
      dsimp only [checkWPCZRuleBodyW]
      set t := fstWord (fstWord (sndWord (sndWord (sndWord u))))
      cases (t == [false, false, false]) <;> cases (t == [false, false, true]) <;>
      cases (t == [false, true, false]) <;> cases (t == [false, true, true]) <;>
      cases (t == [true, false, false]) <;> cases (t == [true, false, true]) <;>
      cases (t == [true, true, false]) <;> rfl
  exact (core_andW
    (core_andW (core_unpair_isSome_of p_step) (core_checkWPCZStateW p_m2 p_next))
    hdisp).of_eq fun _ => rfl

private def wpczStepsFoldStep (stepW st ctx : BWord) : BWord :=
  let ok := fstWord st == [true]
  let curStateW := sndWord st
  let nW := fstWord ctx
  let m2W := sndWord ctx
  if ok && checkWPCZOneStepW nW m2W curStateW stepW then
    pairWord [true] (sndWord stepW)
  else
    pairWord [false] []

/-- Computable `CorePolyTimeFn` step-list verifier for twin-variable `wPC_{F_2, Z}` `[1, 1]`
refutations (enforcing Definition 3.3: head item is `[1, +1]` and every residual item has
positive weight `+1`). -/
def checkWPCZF2StepsW (nW cnfW stepsW : BWord) : Bool :=
  decide (decodePairList stepsW |>.isSome) &&
    let m2W := unaryAddW nW nW
    let initStW := initWPCZStateW cnfW
    let ctxW := pairWord nW m2W
    let outSt := pairListStateFoldl wpczStepsFoldStep stepsW
      (pairWord [true] initStW) ctxW
    let finalW := sndWord outSt
    (fstWord outSt == [true]) &&
      (!finalW.isEmpty) &&
      (fstWord (fstWord finalW) == [true]) &&
      f2PolyEqW (sndWord (fstWord finalW)) (encodePairList [[]]) &&
      allItemsPosW (sndWord finalW)

/-- `checkWPCZF2StepsW` is computable in deterministic polynomial time (`CorePolyTimeFn`). -/
theorem core_checkWPCZF2StepsW {fn fcnf fsteps : BWord → BWord}
    (hn : CorePolyTimeFn fn) (hcnf : CorePolyTimeFn fcnf) (hsteps : CorePolyTimeFn fsteps) :
    CorePolyTimeFn (fun u => [checkWPCZF2StepsW (fn u) (fcnf u) (fsteps u)]) := by
  have p_m2 := core_unaryAdd_of hn hn
  have p_init := core_initWPCZStateW_of hcnf
  have p_ctx := core_pair hn p_m2
  have hstep : CorePolyTimeFn
      (fun q => wpczStepsFoldStep (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))) := by
    have p_item := core_fst
    have p_st := core_fst_of core_snd
    have p_c := core_snd_of core_snd
    have p_ok := core_eq (core_fst_of p_st) (core_const [true])
    have p_cur := core_snd_of p_st
    have p_n0 := core_fst_of p_c
    have p_m20 := core_snd_of p_c
    have hone : CorePolyTimeFn (fun q =>
        [checkWPCZOneStepW
          (fstWord (sndWord (sndWord q)))
          (sndWord (sndWord (sndWord q)))
          (sndWord (fstWord (sndWord q)))
          (fstWord q)]) :=
      (core_comp core_checkWPCZOneStepW
        (core_pair p_n0 (core_pair p_m20 (core_pair p_cur p_item)))).of_eq fun q => by
        simp [fstWord_pairWord, sndWord_pairWord]
    refine (core_ite (core_andW p_ok hone)
      (core_pair (core_const [true]) (core_snd_of p_item))
      (core_const (pairWord [false] []))).of_eq fun q => ?_
    dsimp only [wpczStepsFoldStep]
    set b1 := fstWord (fstWord (sndWord q)) == [true]
    set b2 := checkWPCZOneStepW (fstWord (sndWord (sndWord q)))
      (sndWord (sndWord (sndWord q))) (sndWord (fstWord (sndWord q))) (fstWord q)
    change (if ([b1 && b2].head? == some true) = true then pairWord [true] (sndWord (fstWord q))
      else pairWord [false] []) =
      if (b1 && b2) = true then pairWord [true] (sndWord (fstWord q)) else pairWord [false] []
    cases (b1 && b2) <;> rfl
  obtain ⟨Ci, Di, hCi⟩ := core_out_len_bound p_init
  obtain ⟨Cs, Ds, hCs⟩ := core_out_len_bound hsteps
  have hfold := core_pairListStateFoldl hsteps
    (core_pair (core_const [true]) p_init)
    (itemStep := fun item st u => wpczStepsFoldStep item st
      (pairWord (fn u) (unaryAddW (fn u) (fn u))))
    ((core_comp hstep (core_pair core_fst (core_pair (core_fst_of core_snd)
      (core_comp p_ctx (core_snd_of core_snd))))).of_eq fun p => by
        simp [fstWord_pairWord, sndWord_pairWord])
    (fun u st _ => ∃ (ok : Bool) (curW : BWord),
      st = pairWord [ok] curW ∧ curW.length ≤ (initWPCZStateW (fcnf u)).length + (fsteps u).length)
    (Ci + Cs + 6) (max Di Ds)
    (fun u => ⟨true, initWPCZStateW (fcnf u), rfl, Nat.le_add_right _ _⟩)
    (fun u st _ _ ⟨ok, curW, hst, hle⟩ => by
      subst hst
      rw [pairWord_length, List.length_singleton]
      have hu_pos : 1 ≤ u.length + 1 := Nat.succ_pos _
      have hpow_i : (u.length + 1) ^ Di ≤ (u.length + 1) ^ max Di Ds :=
        Nat.pow_le_pow_right hu_pos (le_max_left _ _)
      have hpow_s : (u.length + 1) ^ Ds ≤ (u.length + 1) ^ max Di Ds :=
        Nat.pow_le_pow_right hu_pos (le_max_right _ _)
      have h1 : 1 ≤ (u.length + 1) ^ max Di Ds := Nat.pow_pos hu_pos
      have hi_bd := le_trans (hCi u) (Nat.mul_le_mul_left Ci hpow_i)
      have hs_bd := le_trans (hCs u) (Nat.mul_le_mul_left Cs hpow_s)
      simp only [Nat.add_mul]
      omega)
    (fun u item st remLen remNext hlt _ ⟨ok, curW, hst, _⟩ => by
      subst hst
      dsimp only [wpczStepsFoldStep]
      split_ifs
      · refine ⟨true, sndWord item, rfl, ?_⟩
        have hsnd : (sndWord item).length ≤ item.length := sndWord_length_le item
        omega
      · exact ⟨false, [], rfl, Nat.zero_le _⟩)
  have hfold' : CorePolyTimeFn (fun u =>
      pairListStateFoldl wpczStepsFoldStep (fsteps u)
        (pairWord [true] (initWPCZStateW (fcnf u)))
        (pairWord (fn u) (unaryAddW (fn u) (fn u)))) :=
    hfold.of_eq fun u => pairListStateFoldl_congr fun _ _ => rfl
  have p_final := core_snd_of hfold'
  have p_hd := core_fst_of p_final
  exact (core_andW (core_isPairList_of hsteps)
    (core_andW
      (core_andW
        (core_andW
          (core_andW (core_eq (core_fst_of hfold') (core_const [true]))
            (core_notEmpty_of p_final))
          (core_eq (core_fst_of p_hd) (core_const [true])))
        (core_f2PolyEqW (core_snd_of p_hd) (core_const (encodePairList [[]]))))
      (core_allItemsPosW (core_snd_of p_final)))).of_eq fun _ => rfl

/-- Computable formula-level proof checker for `wPC_{F_2, Z}`: dispatches canonical CNF words
(`isAlgCanonCNFW x = true`) with tag `[false]` to `checkWPCZF2StepsW`, and non-canonical
well-formed formulas with tag `[true]` to `checkDAGProofWord`. -/
def checkWPCZF2ProofWord (x pf : BWord) : Bool :=
  if isAlgCanonCNFW x then
    let nc := parseCanonCNFW x
    (fstWord pf == [false]) && checkWPCZF2StepsW (fstWord nc) (sndWord nc) (sndWord pf)
  else
    (fstWord pf == [true]) && isWellFormedFormulaW x && checkDAGProofWord x (sndWord pf)

/-- `checkWPCZF2ProofWord` is computable in deterministic polynomial time (`CorePolyTimeFn`). -/
theorem core_checkWPCZF2ProofWord :
    CorePolyTimeFn (fun u => [checkWPCZF2ProofWord (fstWord u) (sndWord u)]) := by
  have p_x := core_fst
  have p_pf := core_snd
  have p_nc := core_comp core_parseCanonCNFW p_x
  have hcan : CorePolyTimeFn (fun u => [isAlgCanonCNFW (fstWord u)]) :=
    core_comp core_isAlgCanonCNFW p_x
  have hbranchC := core_andW (core_eq (core_fst_of p_pf) (core_const [false]))
    (core_checkWPCZF2StepsW (core_fst_of p_nc) (core_snd_of p_nc) (core_snd_of p_pf))
  have hwf : CorePolyTimeFn (fun u => [isWellFormedFormulaW (fstWord u)]) :=
    core_comp core_isWellFormedFormulaW p_x
  have hdag : CorePolyTimeFn (fun u => [checkDAGProofWord (fstWord u) (sndWord (sndWord u))]) :=
    (core_comp core_checkDAGProofWord (core_pair p_x (core_snd_of p_pf))).of_eq fun _ => by
      simp [fstWord_pairWord, sndWord_pairWord]
  have hbranchF := core_andW
    (core_andW (core_eq (core_fst_of p_pf) (core_const [true])) hwf)
    hdag
  exact (core_ite hcan hbranchC hbranchF).of_eq fun u => by
    unfold checkWPCZF2ProofWord
    cases isAlgCanonCNFW (fstWord u) <;> rfl

/-- Physical clocked `BinaryMachine` polynomial-time decidability (`BMPolyTimeFn`) of the
packed `wPC_{F_2, Z}` proof checker via `HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn`. -/
theorem bmPolyTimeFn_checkWPCZF2ProofWord :
    BMPolyTimeFn (fun u => [checkWPCZF2ProofWord (fstWord u) (sndWord u)]) :=
  (corePolyTimeFn_iff_bmPolyTimeFn _).mp core_checkWPCZF2ProofWord

/-- Decode a unit-signed item word `itemW = pairWord signW polyW` into a `WPoly (ZMod 2) (TwinVar n)`. -/
noncomputable def decodeWPCZItem (n : Nat) (itemW : BWord) : WPoly (ZMod 2) (TwinVar n) :=
  ⟨liftPcrToTwinPoly (decodeF2Poly (2 * n) (sndWord itemW)),
   if fstWord itemW == [true] then 1 else -1⟩

/-- Decode an encoded state word `stateW` into a multiset `List (WPoly (ZMod 2) (TwinVar n))`. -/
noncomputable def decodeWPCZState (n : Nat) (stateW : BWord) : List (WPoly (ZMod 2) (TwinVar n)) :=
  ((decodePairList stateW).getD []).map (decodeWPCZItem n)

private theorem boolAllFold_wpcz {p : BWord → Bool} {ctx : BWord} :
    ∀ (xs : List BWord) (init : Bool),
      xs.foldl (fun st item => if st == [true] && p item then [true] else [false]) [init] =
        [init && xs.all p]
  | [], init => by simp
  | x :: rest, init => by
      simp only [List.foldl_cons, List.all_cons]
      cases init with
      | false =>
          have hstep : (if ([false] == [true]) && p x then [true] else [false]) = [false] := rfl
          rw [hstep, Bool.false_and]
          simpa using boolAllFold_wpcz (p := p) (ctx := ctx) rest false
      | true =>
          cases hpx : p x with
          | false =>
              have hstep : (if ([true] == [true]) && false then [true] else [false]) = [false] := rfl
              rw [hstep, Bool.true_and, Bool.false_and]
              simpa using boolAllFold_wpcz (p := p) (ctx := ctx) rest false
          | true =>
              have hstep : (if ([true] == [true]) && true then [true] else [false]) = [true] := rfl
              rw [hstep, Bool.true_and, Bool.true_and]
              simpa using boolAllFold_wpcz (p := p) (ctx := ctx) rest true

private theorem checkWPCZStateW_iff (n : Nat) (stateW : BWord) :
    checkWPCZStateW (unary (2 * n)) stateW = true ↔
      ∃ items : List BWord, stateW = encodePairList items ∧
        ∀ itemW ∈ items,
          (∃ (b : Bool) (polyW : BWord), itemW = pairWord [b] polyW ∧
            checkPolyW (unary (2 * n)) polyW = true) := by
  dsimp only [checkWPCZStateW]
  rcases hd : decodePairList stateW with _ | items
  · simp only [hd, Option.isSome_none, decide_false, Bool.false_and, Bool.false_eq_true, false_iff]
    rintro ⟨items, rfl, _⟩
    rw [decodePairList_encode] at hd
    cases hd
  · have hst := decodePairList_sound hd
    subst hst
    rw [pairListStateFoldl_encode,
      boolAllFold_wpcz (p := fun itemW => checkWPCZItemW (unary (2 * n)) itemW)
        (ctx := unary (2 * n)) items true]
    simp only [decodePairList_encode, Option.isSome_some, decide_true, Bool.true_and,
      beq_iff_eq, List.cons.injEq, and_true, List.all_eq_true]
    constructor
    · intro hall
      refine ⟨items, rfl, fun itemW hmem => ?_⟩
      have hchk := hall itemW hmem
      dsimp only [checkWPCZItemW] at hchk
      simp only [Bool.and_eq_true] at hchk
      rcases hchk with ⟨⟨hup, hsign⟩, hpoly⟩
      rcases hu : unpairWord itemW with _ | ⟨sW, pW⟩
      · rw [hu] at hup; simp at hup
      · have heq : pairWord sW pW = itemW := by
          dsimp only [unpairWord] at hu
          rcases hp : SATCertificate.parseUnary itemW with _ | ⟨k, rest⟩
          · simp [hp] at hu
          · simp only [hp] at hu
            split_ifs at hu with hkr
            simp only [Option.some.injEq, Prod.mk.injEq] at hu
            rcases hu with ⟨rfl, rfl⟩
            have hps := SATCertificate.parseUnary_sound hp
            dsimp only [pairWord]
            rw [List.length_take, Nat.min_eq_left hkr, List.append_assoc, List.take_append_drop,
              ← hps]
        subst heq
        simp only [fstWord_pairWord, sndWord_pairWord, Bool.or_eq_true, beq_iff_eq] at hsign hpoly
        rcases hsign with rfl | rfl
        · exact ⟨true, pW, rfl, hpoly⟩
        · exact ⟨false, pW, rfl, hpoly⟩
    · rintro ⟨items', heq, hall⟩
      have hitems_eq : items = items' := by
        have h1 : decodePairList (encodePairList items) = decodePairList (encodePairList items') :=
          congrArg decodePairList heq
        simpa [decodePairList_encode] using h1
      subst hitems_eq
      intro itemW hmem
      obtain ⟨b, polyW, rfl, hpoly⟩ := hall itemW hmem
      dsimp only [checkWPCZItemW]
      cases b <;> simp [unpairWord_pairWord, fstWord_pairWord, sndWord_pairWord, hpoly]

private theorem allItemsPosW_encode_iff (items : List BWord) :
    allItemsPosW (encodePairList items) = true ↔
      ∀ itemW ∈ items, fstWord itemW = [true] := by
  dsimp only [allItemsPosW]
  rw [decodePairList_encode, pairListStateFoldl_encode,
    boolAllFold_wpcz (p := fun itemW => fstWord itemW == [true]) (ctx := []) items true]
  simp only [Option.isSome_some, decide_true, Bool.true_and, beq_iff_eq, List.cons.injEq,
    and_true, List.all_eq_true]

private theorem initWPCZStateW_valid (n : Nat) (cnf : CNF n) :
    checkWPCZStateW (unary (2 * n)) (initWPCZStateW (encodeCNFW cnf)) = true ∧
      ∃ d : WPCZDeriv (H_twin (ZMod 2) n)
        (twinEncodeCNF (ZMod 2) cnf)
        (decodeWPCZState n (initWPCZStateW (encodeCNFW cnf))),
        d.IsSplitOnly ∧ d.size ≤ 3 * cnf.length := by
  dsimp only [initWPCZStateW, encodeCNFW]
  rw [pairListMapW_encode]
  let items := (cnf.map encodeClauseW).map fun cW => pairWord [true] (pcrClauseMonoW cW)
  have hvalid : checkWPCZStateW (unary (2 * n)) (encodePairList items) = true := by
    refine (checkWPCZStateW_iff n _).mpr ⟨items, rfl, fun itemW hmem => ?_⟩
    simp only [items, List.mem_map] at hmem
    obtain ⟨_, ⟨c, _, rfl⟩, rfl⟩ := hmem
    exact ⟨true, pcrClauseMonoW (encodeClauseW c), rfl, (pcrClauseMonoW_spec c).1⟩
  refine ⟨hvalid, ?_⟩
  dsimp only [decodeWPCZState]
  rw [decodePairList_encode, Option.getD_some]
  have hmap_eq : items.map (decodeWPCZItem n) =
      cnf.map (fun c =>
        (⟨liftPcrToTwinPoly (decodeF2Poly (2 * n) (pcrClauseMonoW (encodeClauseW c))), 1⟩ :
          WPoly (ZMod 2) (TwinVar n))) := by
    simp [items, decodeWPCZItem, List.map_map, Function.comp_def, fstWord_pairWord,
      sndWord_pairWord]
  rw [hmap_eq]
  clear hvalid items hmap_eq
  induction cnf with
  | nil =>
      exact ⟨.refl [], trivial, Nat.le_refl 0⟩
  | cons c rest ih =>
      obtain ⟨d_rest, hsp_rest, hsz_rest⟩ := ih
      have hpcr := (pcrClauseMonoW_spec c).2
      have heq_c : HEquiv (H_twin (ZMod 2) n)
          (twinClausePoly (Fq := ZMod 2) c)
          (liftPcrToTwinPoly (decodeF2Poly (2 * n) (pcrClauseMonoW (encodeClauseW c)))) := by
        rw [hpcr, ← liftPcrToTwinPoly_pcrClausePoly c]
        exact (hEquiv_liftPcrToTwinPoly_mlRep (pcrClausePoly (ZMod 2) c)).symm
      let out_c : WPoly (ZMod 2) (TwinVar n) :=
        ⟨liftPcrToTwinPoly (decodeF2Poly (2 * n) (pcrClauseMonoW (encodeClauseW c))), 1⟩
      let tailIn := twinEncodeCNF (ZMod 2) rest
      let tailOut := rest.map fun d =>
        (⟨liftPcrToTwinPoly (decodeF2Poly (2 * n) (pcrClauseMonoW (encodeClauseW d))), 1⟩ :
          WPoly (ZMod 2) (TwinVar n))
      have hp1 : (out_c :: tailIn).Perm (tailIn ++ [out_c]) :=
        perm_by_count fun _ => by
          simp only [List.count_append, List.count_cons, List.count_nil]; omega
      have hp2 : (tailOut ++ [out_c]).Perm (out_c :: tailOut) :=
        perm_by_count fun _ => by
          simp only [List.count_append, List.count_cons, List.count_nil]; omega
      let d_tot : WPCZDeriv (H_twin (ZMod 2) n)
          (⟨twinClausePoly c, 1⟩ :: tailIn) (out_c :: tailOut) :=
        .step (.hEquiv _ _ 1 tailIn heq_c)
          (.step (.foldUnfold (.perm hp1))
            ((d_rest.addContext [out_c]).append
              (.step (.foldUnfold (.perm hp2)) (.refl _))))
      refine ⟨d_tot, ?_, ?_⟩
      · exact ⟨trivial, trivial,
          WPCZDeriv.isSplitOnly_append
            (WPCZDeriv.isSplitOnly_addContext _ hsp_rest) ⟨trivial, trivial⟩⟩
      · dsimp only [d_tot]
        simp only [WPCZDeriv.size_append, WPCZDeriv.size_addContext, WPCZDeriv.size,
          List.length_cons]
        omega

private theorem checkWPCZOneStepW_compile {n : Nat} {curStateW stepW : BWord}
    (hcur : checkWPCZStateW (unary (2 * n)) curStateW = true)
    (hchk : checkWPCZOneStepW (unary n) (unary (2 * n)) curStateW stepW = true) :
    checkWPCZStateW (unary (2 * n)) (sndWord stepW) = true ∧
      ∃ d : WPCZDeriv (H_twin (ZMod 2) n)
        (decodeWPCZState n curStateW)
        (decodeWPCZState n (sndWord stepW)),
        d.IsSplitOnly ∧ d.size ≤ 5 := by
  dsimp only [checkWPCZOneStepW] at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨_, hnext_st⟩, hbody⟩
  refine ⟨hnext_st, ?_⟩
  obtain ⟨curItems, hcur_eq, hcur_all⟩ := (checkWPCZStateW_iff n curStateW).mp hcur
  obtain ⟨nextItems, hnext_eq, hnext_all⟩ := (checkWPCZStateW_iff n (sndWord stepW)).mp hnext_st
  dsimp only [checkWPCZRuleBodyW] at hbody
  set tag := fstWord (fstWord stepW)
  set arg := sndWord (fstWord stepW)
  split_ifs at hbody with ht0 ht1 ht2 ht3 ht4 ht5 ht6
  · -- Branch 1: `rotLeft` (`[false, false, false]`)
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hbody
    rcases hbody with ⟨hne, hnx⟩
    cases curItems with
    | nil =>
        simp [encodePairList] at hcur_eq
        rw [hcur_eq] at hne; simp at hne
    | cons it1 restItems =>
        have hfst : fstWord curStateW = it1 := by
          rw [hcur_eq, encodePairList, fstWord_pairWord]
        have hsnd : sndWord curStateW = encodePairList restItems := by
          rw [hcur_eq, encodePairList, sndWord_pairWord]
        have hcat : pairListConcatW (sndWord curStateW) (pairWord (fstWord curStateW) []) =
            encodePairList (restItems ++ [it1]) := by
          rw [hfst, hsnd]
          exact pairListConcatW_encode restItems [it1]
        rw [hcat] at hnx
        dsimp only [decodeWPCZState]
        rw [hcur_eq, hnx, decodePairList_encode, decodePairList_encode, Option.getD_some,
          Option.getD_some, List.map_cons, List.map_append, List.map_singleton]
        have hp : (decodeWPCZItem n it1 :: restItems.map (decodeWPCZItem n)).Perm
            (restItems.map (decodeWPCZItem n) ++ [decodeWPCZItem n it1]) :=
          perm_by_count fun _ => by
            simp only [List.count_append, List.count_cons, List.count_nil]; omega
        exact ⟨.step (.foldUnfold (.perm hp)) (.refl _), ⟨trivial, trivial⟩,
          by simp [WPCZDeriv.size]⟩
  · -- Branch 2: `swapHead` (`[false, false, true]`)
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hbody
    rcases hbody with ⟨⟨hne1, hne2⟩, hnx⟩
    cases curItems with
    | nil =>
        simp [encodePairList] at hcur_eq; rw [hcur_eq] at hne1; simp at hne1
    | cons it1 restItems =>
        cases restItems with
        | nil =>
            simp [encodePairList, sndWord_pairWord] at hcur_eq
            rw [hcur_eq, sndWord_pairWord] at hne2; simp at hne2
        | cons it2 restItems2 =>
            have h1 : fstWord curStateW = it1 := by
              rw [hcur_eq, encodePairList, fstWord_pairWord]
            have h2 : fstWord (sndWord curStateW) = it2 := by
              rw [hcur_eq, encodePairList, sndWord_pairWord, encodePairList, fstWord_pairWord]
            have h3 : sndWord (sndWord curStateW) = encodePairList restItems2 := by
              rw [hcur_eq, encodePairList, sndWord_pairWord, encodePairList, sndWord_pairWord]
            rw [h1, h2, h3] at hnx
            have hnx' : sndWord stepW = encodePairList (it2 :: it1 :: restItems2) := hnx
            dsimp only [decodeWPCZState]
            rw [hcur_eq, hnx', decodePairList_encode, decodePairList_encode, Option.getD_some,
              Option.getD_some, List.map_cons, List.map_cons, List.map_cons, List.map_cons]
            exact ⟨.step (.foldUnfold (.perm (List.Perm.swap _ _ _))) (.refl _),
              ⟨trivial, trivial⟩, by simp [WPCZDeriv.size]⟩
  · -- Branch 3: `introCancelPair` (`[false, true, false]`)
    simp only [Bool.and_eq_true, beq_iff_eq] at hbody
    rcases hbody with ⟨_, hnx⟩
    have hnx' : sndWord stepW =
        encodePairList (pairWord [true] arg :: pairWord [false] arg :: curItems) := by
      rw [hcur_eq] at hnx; exact hnx
    dsimp only [decodeWPCZState]
    rw [hcur_eq, hnx', decodePairList_encode, decodePairList_encode, Option.getD_some,
      Option.getD_some, List.map_cons, List.map_cons]
    have hpos : decodeWPCZItem n (pairWord [true] arg) =
        ⟨liftPcrToTwinPoly (decodeF2Poly (2 * n) arg), 1⟩ := by
      simp [decodeWPCZItem, fstWord_pairWord, sndWord_pairWord]
    have hneg : decodeWPCZItem n (pairWord [false] arg) =
        ⟨liftPcrToTwinPoly (decodeF2Poly (2 * n) arg), -1⟩ := by
      simp [decodeWPCZItem, fstWord_pairWord, sndWord_pairWord]
    rw [hpos, hneg]
    exact ⟨wpcZ_intro_cancel_pair (H_twin (ZMod 2) n)
      (liftPcrToTwinPoly (decodeF2Poly (2 * n) arg)) 1 (curItems.map (decodeWPCZItem n)),
      ⟨trivial, trivial, trivial⟩, by simp [wpcZ_intro_cancel_pair, WPCZDeriv.size]⟩
  · -- Branch 4: `elimCancelPair` (`[false, true, true]`)
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hbody
    rcases hbody with ⟨⟨⟨⟨⟨hne1, hne2⟩, hs1⟩, hs2⟩, hpeq⟩, hnx⟩
    cases curItems with
    | nil =>
        simp [encodePairList] at hcur_eq; rw [hcur_eq] at hne1; simp at hne1
    | cons it1 restItems =>
        cases restItems with
        | nil =>
            rw [hcur_eq, encodePairList, sndWord_pairWord] at hne2; simp [encodePairList] at hne2
        | cons it2 restItems2 =>
            have h1 : fstWord curStateW = it1 := by
              rw [hcur_eq, encodePairList, fstWord_pairWord]
            have h2 : fstWord (sndWord curStateW) = it2 := by
              rw [hcur_eq, encodePairList, sndWord_pairWord, encodePairList, fstWord_pairWord]
            have h3 : sndWord (sndWord curStateW) = encodePairList restItems2 := by
              rw [hcur_eq, encodePairList, sndWord_pairWord, encodePairList, sndWord_pairWord]
            rw [h1] at hs1 hpeq
            rw [h2] at hs2 hpeq
            rw [h3] at hnx
            obtain ⟨b1, p1W, rfl, hp1⟩ := hcur_all it1 List.mem_cons_self
            obtain ⟨b2, p2W, rfl, hp2⟩ := hcur_all it2 (List.mem_cons_of_mem _ List.mem_cons_self)
            rw [sndWord_pairWord, sndWord_pairWord] at hpeq
            have hdec_eq : decodeF2Poly (2 * n) p1W = decodeF2Poly (2 * n) p2W :=
              (f2PolyEqW_iff hp1 hp2).mp hpeq
            dsimp only [decodeWPCZState]
            rw [hcur_eq, hnx, decodePairList_encode, decodePairList_encode, Option.getD_some,
              Option.getD_some, List.map_cons, List.map_cons]
            have hd1 : decodeWPCZItem n (pairWord [b1] p1W) =
                ⟨liftPcrToTwinPoly (decodeF2Poly (2 * n) p1W), 1⟩ := by
              simp [decodeWPCZItem, hs1, sndWord_pairWord]
            have hd2 : decodeWPCZItem n (pairWord [b2] p2W) =
                ⟨liftPcrToTwinPoly (decodeF2Poly (2 * n) p1W), -1⟩ := by
              simp [decodeWPCZItem, hs2, sndWord_pairWord, hdec_eq]
            rw [hd1, hd2]
            exact ⟨wpcZ_elim_cancel_pair (H_twin (ZMod 2) n)
              (liftPcrToTwinPoly (decodeF2Poly (2 * n) p1W)) 1
              (restItems2.map (decodeWPCZItem n)),
              ⟨trivial, trivial, trivial⟩, by simp [wpcZ_elim_cancel_pair, WPCZDeriv.size]⟩
  · -- Branch 5: `zeroPolyFold` (`[true, false, false]`, `[BBL23-E0]`)
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hbody
    rcases hbody with ⟨⟨hne1, hpeq⟩, hnx⟩
    cases curItems with
    | nil =>
        simp [encodePairList] at hcur_eq; rw [hcur_eq] at hne1; simp at hne1
    | cons it1 restItems =>
        have h1 : fstWord curStateW = it1 := by rw [hcur_eq, encodePairList, fstWord_pairWord]
        have h2 : sndWord curStateW = encodePairList restItems := by
          rw [hcur_eq, encodePairList, sndWord_pairWord]
        rw [h1] at hpeq
        rw [h2] at hnx
        obtain ⟨b1, p1W, rfl, hp1⟩ := hcur_all it1 List.mem_cons_self
        rw [sndWord_pairWord] at hpeq
        have hdec0 : decodeF2Poly (2 * n) p1W = 0 :=
          ((f2PolyEqW_iff hp1 (algVerif_checkPolyW_nil (2 * n)).1).mp hpeq).trans
            (algVerif_checkPolyW_nil (2 * n)).2
        dsimp only [decodeWPCZState]
        rw [hcur_eq, hnx, decodePairList_encode, decodePairList_encode, Option.getD_some,
          Option.getD_some, List.map_cons]
        have hd1 : decodeWPCZItem n (pairWord [b1] p1W) =
            ⟨0, if ([b1] == [true]) then 1 else -1⟩ := by
          simp [decodeWPCZItem, sndWord_pairWord, hdec0, liftPcrToTwinPoly]
        rw [hd1]
        exact ⟨.step (.foldUnfold (.zeroPolyFold _ _)) (.refl _),
          ⟨trivial, trivial⟩, by simp [WPCZDeriv.size]⟩
  · -- Branch 6: `twinEquivStep` (`[true, false, true]`)
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at hbody
    rcases hbody with ⟨⟨⟨⟨⟨⟨hne_cur, hne_nxt⟩, ⟨⟨hvU, _⟩, hvLt⟩⟩, hmono⟩, htl_eq⟩, hsign_eq⟩, hpeq⟩
    obtain ⟨kv, hkv⟩ := (isUnaryWordBool_iff (fstWord arg)).mp hvU
    have hkv_lt : kv < n := by rw [hkv, unary_length, unary_length] at hvLt; omega
    let v : Fin n := ⟨kv, hkv_lt⟩
    cases curItems with
    | nil =>
        simp [encodePairList] at hcur_eq; rw [hcur_eq] at hne_cur; simp at hne_cur
    | cons it1 restItems =>
        cases nextItems with
        | nil =>
            simp [encodePairList] at hnext_eq; rw [hnext_eq] at hne_nxt; simp at hne_nxt
        | cons out1 nrestItems =>
            have hc1 : fstWord curStateW = it1 := by
              rw [hcur_eq, encodePairList, fstWord_pairWord]
            have hc2 : sndWord curStateW = encodePairList restItems := by
              rw [hcur_eq, encodePairList, sndWord_pairWord]
            have hn1 : fstWord (sndWord stepW) = out1 := by
              rw [hnext_eq, encodePairList, fstWord_pairWord]
            have hn2 : sndWord (sndWord stepW) = encodePairList nrestItems := by
              rw [hnext_eq, encodePairList, sndWord_pairWord]
            rw [hc1, hn1] at hsign_eq hpeq
            rw [hc2, hn2] at htl_eq
            have hnrest_eq : nrestItems = restItems := by
              have hd := congrArg decodePairList htl_eq
              simpa [decodePairList_encode] using hd
            subst hnrest_eq
            obtain ⟨b1, p1W, rfl, hp1⟩ := hcur_all it1 List.mem_cons_self
            obtain ⟨bOut, pOutW, rfl, hpOut⟩ := hnext_all out1 List.mem_cons_self
            simp only [fstWord_pairWord, sndWord_pairWord] at hsign_eq hpeq
            rw [hkv] at hpeq
            have htw := twinMonoShiftPolyW_spec v hmono
            have hcat := algVerif_checkPolyW_concat hp1 htw.1
            have hdec_out : decodeF2Poly (2 * n) pOutW =
                decodeF2Poly (2 * n) p1W +
                  mlRep (MvPolynomial.monomial (setExp (decodeF2MonoSet (2 * n) (sndWord arg))) 1 *
                    twinBoolAx (ZMod 2) v) :=
              ((f2PolyEqW_iff hpOut hcat.1).mp hpeq).trans (hcat.2.trans (by rw [htw.2]))
            have heq_twin : HEquiv (H_twin (ZMod 2) n)
                (liftPcrToTwinPoly (decodeF2Poly (2 * n) p1W))
                (liftPcrToTwinPoly (decodeF2Poly (2 * n) pOutW)) := by
              intro α hα
              rw [hdec_out]
              dsimp only [liftPcrToTwinPoly]
              rw [map_add, map_add]
              change MvPolynomial.eval α (liftPcrToTwinPoly (decodeF2Poly (2 * n) p1W)) =
                MvPolynomial.eval α (liftPcrToTwinPoly (decodeF2Poly (2 * n) p1W)) +
                  MvPolynomial.eval α (liftPcrToTwinPoly
                    (mlRep (MvPolynomial.monomial (setExp (decodeF2MonoSet (2 * n) (sndWord arg))) 1 *
                      twinBoolAx (ZMod 2) v)))
              rw [hEquiv_liftPcrToTwinPoly_mlRep _ α hα]
              dsimp only [liftPcrToTwinPoly]
              rw [map_mul, map_mul]
              change _ = _ + MvPolynomial.eval α (liftPcrToTwinPoly _) *
                MvPolynomial.eval α (liftPcrToTwinPoly (twinBoolAx (ZMod 2) v))
              rw [eval_liftPcrToTwinPoly_twinBoolAx v hα, mul_zero, add_zero]
            dsimp only [decodeWPCZState]
            rw [hcur_eq, hnext_eq, decodePairList_encode, decodePairList_encode, Option.getD_some,
              Option.getD_some, List.map_cons, List.map_cons]
            have hb_eq : bOut = b1 := by simpa using hsign_eq
            have hdec_in : decodeWPCZItem n (pairWord [b1] p1W) =
                ⟨liftPcrToTwinPoly (decodeF2Poly (2 * n) p1W),
                  if ([b1] == [true]) then 1 else -1⟩ := by
              simp [decodeWPCZItem, fstWord_pairWord, sndWord_pairWord]
            have hdec_out_it : decodeWPCZItem n (pairWord [bOut] pOutW) =
                ⟨liftPcrToTwinPoly (decodeF2Poly (2 * n) pOutW),
                  if ([b1] == [true]) then 1 else -1⟩ := by
              rw [hb_eq]; simp [decodeWPCZItem, fstWord_pairWord, sndWord_pairWord]
            rw [hdec_in, hdec_out_it]
            exact ⟨.step (.hEquiv _ _ _ _ heq_twin) (.refl _), ⟨trivial, trivial⟩,
              by simp [WPCZDeriv.size]⟩
  · -- Branch 7: `splitVar` (`[true, true, false]`)
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at hbody
    rcases hbody with
      ⟨⟨⟨⟨⟨⟨⟨⟨hne_cur, hne_nxt⟩, hne_nr1⟩, ⟨⟨huU, _⟩, huLt⟩⟩, htl_eq⟩, hs1⟩, hs2⟩, heq1⟩, heq2⟩
    obtain ⟨ku, hku⟩ := (isUnaryWordBool_iff arg).mp huU
    have hku_lt : ku < 2 * n := by rw [hku, unary_length, unary_length] at huLt; omega
    let u : Fin (2 * n) := ⟨ku, hku_lt⟩
    cases curItems with
    | nil =>
        simp [encodePairList] at hcur_eq; rw [hcur_eq] at hne_cur; simp at hne_cur
    | cons it1 restItems =>
        cases nextItems with
        | nil =>
            simp [encodePairList] at hnext_eq; rw [hnext_eq] at hne_nxt; simp at hne_nxt
        | cons out1 nrest1 =>
            cases nrest1 with
            | nil =>
                rw [hnext_eq, encodePairList, sndWord_pairWord] at hne_nr1
                simp [encodePairList] at hne_nr1
            | cons out2 nrest2 =>
                have hc1 : fstWord curStateW = it1 := by
                  rw [hcur_eq, encodePairList, fstWord_pairWord]
                have hc2 : sndWord curStateW = encodePairList restItems := by
                  rw [hcur_eq, encodePairList, sndWord_pairWord]
                have hn1 : fstWord (sndWord stepW) = out1 := by
                  rw [hnext_eq, encodePairList, fstWord_pairWord]
                have hn2 : fstWord (sndWord (sndWord stepW)) = out2 := by
                  rw [hnext_eq, encodePairList, sndWord_pairWord, encodePairList, fstWord_pairWord]
                have hn3 : sndWord (sndWord (sndWord stepW)) = encodePairList nrest2 := by
                  rw [hnext_eq, encodePairList, sndWord_pairWord, encodePairList, sndWord_pairWord]
                rw [hc1] at hs1 hs2 heq1 heq2
                rw [hn1] at hs1 heq1
                rw [hn2] at hs2 heq2
                rw [hc2, hn3] at htl_eq
                have hnr_eq : nrest2 = restItems := by
                  have hd := congrArg decodePairList htl_eq
                  simpa [decodePairList_encode] using hd
                subst hnr_eq
                obtain ⟨b1, p1W, rfl, hp1⟩ := hcur_all it1 List.mem_cons_self
                obtain ⟨bo1, po1W, rfl, hpo1⟩ := hnext_all out1 List.mem_cons_self
                obtain ⟨bo2, po2W, rfl, hpo2⟩ :=
                  hnext_all out2 (List.mem_cons_of_mem _ List.mem_cons_self)
                simp only [fstWord_pairWord, sndWord_pairWord] at hs1 hs2 heq1 heq2
                rw [hku] at heq1 heq2
                have hmv_chk := checkPolyW_mulVarF2PolyW u hp1
                have hmv_dec := decodeF2Poly_mulVarF2PolyW u hp1
                have hcat := algVerif_checkPolyW_concat hmv_chk hp1
                have hdec1 : decodeF2Poly (2 * n) po1W =
                    mlRep (MvPolynomial.X u * decodeF2Poly (2 * n) p1W) :=
                  ((f2PolyEqW_iff hpo1 hmv_chk).mp heq1).trans hmv_dec
                have hdec2 : decodeF2Poly (2 * n) po2W =
                    mlRep (MvPolynomial.X u * decodeF2Poly (2 * n) p1W) +
                      decodeF2Poly (2 * n) p1W :=
                  ((f2PolyEqW_iff hpo2 hcat.1).mp heq2).trans (hcat.2.trans (by rw [hmv_dec]))
                let fT := liftPcrToTwinPoly (decodeF2Poly (2 * n) p1W)
                let gT : MvPolynomial (TwinVar n) (ZMod 2) := MvPolynomial.X (twinOfPcrIdx u)
                let wS : Int := if ([b1] == [true]) then 1 else -1
                let tailT := nrest2.map (decodeWPCZItem n)
                have hcard2 : Fintype.card (ZMod 2) - 1 = 1 := by decide
                have heq_b1 : HEquiv (H_twin (ZMod 2) n) (fT * gT)
                    (liftPcrToTwinPoly (decodeF2Poly (2 * n) po1W)) := by
                  intro α hα
                  rw [hdec1, hEquiv_liftPcrToTwinPoly_mlRep _ α hα]
                  dsimp only [fT, gT, liftPcrToTwinPoly]
                  rw [map_mul, map_mul, MvPolynomial.rename_X, map_mul, mul_comm]
                have heq_b2 : HEquiv (H_twin (ZMod 2) n)
                    (fT * (gT ^ (Fintype.card (ZMod 2) - 1) - 1))
                    (liftPcrToTwinPoly (decodeF2Poly (2 * n) po2W)) := by
                  intro α hα
                  rw [hcard2, pow_one, hdec2]
                  dsimp only [liftPcrToTwinPoly]
                  rw [map_add, map_add]
                  change _ = MvPolynomial.eval α
                      (liftPcrToTwinPoly (mlRep (MvPolynomial.X u * decodeF2Poly (2 * n) p1W))) +
                    MvPolynomial.eval α fT
                  rw [hEquiv_liftPcrToTwinPoly_mlRep _ α hα]
                  dsimp only [fT, gT, liftPcrToTwinPoly]
                  rw [map_mul, map_mul, MvPolynomial.rename_X, zmod2_mvPoly_sub_eq_add,
                    map_add, map_one, map_mul]
                  ring
                dsimp only [decodeWPCZState]
                rw [hcur_eq, hnext_eq, decodePairList_encode, decodePairList_encode,
                  Option.getD_some, Option.getD_some, List.map_cons, List.map_cons, List.map_cons]
                have hbo1 : bo1 = b1 := by simpa using hs1
                have hbo2 : bo2 = b1 := by simpa using hs2
                have hdec_c : decodeWPCZItem n (pairWord [b1] p1W) = ⟨fT, wS⟩ := by
                  simp [decodeWPCZItem, fstWord_pairWord, sndWord_pairWord, fT, wS]
                have hdec_o1 : decodeWPCZItem n (pairWord [bo1] po1W) =
                    ⟨liftPcrToTwinPoly (decodeF2Poly (2 * n) po1W), wS⟩ := by
                  rw [hbo1]; simp [decodeWPCZItem, fstWord_pairWord, sndWord_pairWord, wS]
                have hdec_o2 : decodeWPCZItem n (pairWord [bo2] po2W) =
                    ⟨liftPcrToTwinPoly (decodeF2Poly (2 * n) po2W), wS⟩ := by
                  rw [hbo2]; simp [decodeWPCZItem, fstWord_pairWord, sndWord_pairWord, wS]
                rw [hdec_c, hdec_o1, hdec_o2]
                let o1 := liftPcrToTwinPoly (decodeF2Poly (2 * n) po1W)
                let o2 := liftPcrToTwinPoly (decodeF2Poly (2 * n) po2W)
                let d_sp : WPCZDeriv (H_twin (ZMod 2) n)
                    (⟨fT, wS⟩ :: tailT) (⟨o1, wS⟩ :: ⟨o2, wS⟩ :: tailT) :=
                  .step (.split fT gT wS tailT)
                    (.step (.hEquiv _ _ wS _ heq_b1)
                      (.step (.foldUnfold (.perm (List.Perm.swap _ _ tailT)))
                        (.step (.hEquiv _ _ wS _ heq_b2)
                          (.step (.foldUnfold (.perm (List.Perm.swap _ _ tailT))) (.refl _)))))
                exact ⟨d_sp, ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩,
                  by simp [d_sp, WPCZDeriv.size]⟩

/-- **Direct Constructive Soundness of `checkWPCZF2StepsW` (`checkWPCZF2StepsW_sound_wpcZ`):**
Every proof step-word `stepsW` accepted by `checkWPCZF2StepsW (unary n) (encodeCNFW cnf)` compiles
directly into a pure-`IsSplitOnly` `π : WPCZProofOf (H_twin (ZMod 2) n) (twinEncodeCNF (ZMod 2) cnf)
⟨1, 1⟩` of step size `≤ 5 * stepsW.length + 3 * cnf.length + 1`. -/
theorem checkWPCZF2StepsW_sound_wpcZ {n : Nat} (cnf : CNF n) {stepsW : BWord}
    (h : checkWPCZF2StepsW (unary n) (encodeCNFW cnf) stepsW = true) :
    ∃ π : WPCZProofOf (H_twin (ZMod 2) n) (twinEncodeCNF (ZMod 2) cnf) ⟨1, 1⟩,
      π.deriv.IsSplitOnly ∧ π.size ≤ 5 * stepsW.length + 3 * cnf.length + 1 := by
  dsimp only [checkWPCZF2StepsW] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨hpl, ⟨⟨⟨⟨hok, hne_fin⟩, hhd_pos⟩, hhd_one⟩, hrest_pos⟩⟩
  rcases hd : decodePairList stepsW with _ | steps
  · rw [hd] at hpl; simp at hpl
  · have hsteps_eq := decodePairList_sound hd
    have hsteps_len_le : steps.length ≤ stepsW.length := by
      rw [hsteps_eq]
      clear hok hne_fin hhd_pos hhd_one hrest_pos hpl hd hsteps_eq
      induction steps with
      | nil => simp [encodePairList]
      | cons w ws ih =>
          simp only [encodePairList, pairWord_length, List.length_cons]
          omega
    let m2W := unaryAddW (unary n) (unary n)
    have hm2 : m2W = unary (2 * n) := by
      dsimp only [m2W]; rw [unaryAddW_eq]; exact congrArg unary (by omega)
    let ctxW := pairWord (unary n) m2W
    have hstay_false : ∀ (rem : List BWord) (w : BWord),
        fstWord (rem.foldl (fun st item => wpczStepsFoldStep item st ctxW)
          (pairWord [false] w)) = [false] := by
      intro rem
      induction rem with
      | nil => intro _; simp [fstWord_pairWord]
      | cons r rs ihr =>
          intro w
          simp only [List.foldl_cons, wpczStepsFoldStep, fstWord_pairWord]
          have hf : ([false] == [true]) = false := rfl
          rw [hf, Bool.false_and]
          exact ihr []
    have hloop : ∀ (rem : List BWord) (curW : BWord),
        checkWPCZStateW (unary (2 * n)) curW = true →
        fstWord (rem.foldl (fun st item => wpczStepsFoldStep item st ctxW)
          (pairWord [true] curW)) = [true] →
        let finalW := sndWord (rem.foldl (fun st item => wpczStepsFoldStep item st ctxW)
          (pairWord [true] curW))
        checkWPCZStateW (unary (2 * n)) finalW = true ∧
          ∃ d : WPCZDeriv (H_twin (ZMod 2) n) (decodeWPCZState n curW) (decodeWPCZState n finalW),
            d.IsSplitOnly ∧ d.size ≤ 5 * rem.length := by
      intro rem
      induction rem with
      | nil =>
          intro curW hcur _
          simp only [List.foldl_nil, sndWord_pairWord, List.length_nil, Nat.mul_zero]
          exact ⟨hcur, .refl _, trivial, Nat.le_refl 0⟩
      | cons stepW rest ih =>
          intro curW hcur hfold_ok
          simp only [List.foldl_cons] at hfold_ok ⊢
          have hstep_ev : wpczStepsFoldStep stepW (pairWord [true] curW) ctxW =
              if checkWPCZOneStepW (unary n) (unary (2 * n)) curW stepW then
                pairWord [true] (sndWord stepW)
              else
                pairWord [false] [] := by
            dsimp only [wpczStepsFoldStep, ctxW]
            simp [fstWord_pairWord, sndWord_pairWord, hm2]
          rw [hstep_ev] at hfold_ok ⊢
          cases hchk : checkWPCZOneStepW (unary n) (unary (2 * n)) curW stepW with
          | false =>
              rw [hchk] at hfold_ok
              simp only [Bool.false_eq_true, ↓reduceIte] at hfold_ok
              rw [hstay_false] at hfold_ok
              simp at hfold_ok
          | true =>
              rw [hchk] at hfold_ok
              simp only [↓reduceIte] at hfold_ok ⊢
              obtain ⟨hnxt_valid, d1, hsp1, hsz1⟩ := checkWPCZOneStepW_compile hcur hchk
              obtain ⟨hfin_valid, d2, hsp2, hsz2⟩ := ih (sndWord stepW) hnxt_valid hfold_ok
              refine ⟨hfin_valid, d1.append d2, WPCZDeriv.isSplitOnly_append hsp1 hsp2, ?_⟩
              simp only [WPCZDeriv.size_append, List.length_cons, Nat.mul_add, Nat.mul_one]
              omega
    rw [hsteps_eq, pairListStateFoldl_encode] at hok hne_fin hhd_pos hhd_one hrest_pos
    obtain ⟨hinit_valid, d_init, hsp_init, hsz_init⟩ := initWPCZStateW_valid n cnf
    set finalW := sndWord (steps.foldl (fun st item => wpczStepsFoldStep item st ctxW)
      (pairWord [true] (initWPCZStateW (encodeCNFW cnf))))
    obtain ⟨hfin_valid, d_steps, hsp_steps, hsz_steps⟩ :=
      hloop steps (initWPCZStateW (encodeCNFW cnf)) hinit_valid hok
    obtain ⟨finItems, hfin_eq, hfin_all⟩ := (checkWPCZStateW_iff n finalW).mp hfin_valid
    cases finItems with
    | nil =>
        simp [encodePairList] at hfin_eq; rw [hfin_eq] at hne_fin; simp at hne_fin
    | cons hdItem restItems =>
        have hhd_eq : fstWord finalW = hdItem := by
          rw [hfin_eq, encodePairList, fstWord_pairWord]
        have htl_eq : sndWord finalW = encodePairList restItems := by
          rw [hfin_eq, encodePairList, sndWord_pairWord]
        rw [hhd_eq] at hhd_pos hhd_one
        rw [htl_eq] at hrest_pos
        obtain ⟨bHd, hdPolyW, rfl, hhd_poly⟩ := hfin_all hdItem List.mem_cons_self
        rw [sndWord_pairWord] at hhd_one
        have hone := algVerif_checkPolyW_one (2 * n)
        have hdec1 : decodeF2Poly (2 * n) hdPolyW = 1 :=
          ((f2PolyEqW_iff hhd_poly hone.1).mp hhd_one).trans hone.2
        have hpos_all := (allItemsPosW_encode_iff restItems).mp hrest_pos
        have hrest_nn : AllNonnegWeights (restItems.map (decodeWPCZItem n)) := by
          intro wp hwp
          obtain ⟨itW, hit_mem, rfl⟩ := List.mem_map.mp hwp
          have hpos := hpos_all itW hit_mem
          simp [decodeWPCZItem, hpos]
        have hhd_dec : decodeWPCZItem n (pairWord [bHd] hdPolyW) = ⟨1, 1⟩ := by
          simp [decodeWPCZItem, hhd_pos, sndWord_pairWord, hdec1, liftPcrToTwinPoly]
        have hfin_dec : decodeWPCZState n finalW =
            ⟨1, 1⟩ :: restItems.map (decodeWPCZItem n) := by
          dsimp only [decodeWPCZState]
          rw [hfin_eq, decodePairList_encode, Option.getD_some, List.map_cons, hhd_dec]
        have hfin_d : ∀ L, decodeWPCZState n finalW = L →
            ∃ d : WPCZDeriv (H_twin (ZMod 2) n)
              (decodeWPCZState n (initWPCZStateW (encodeCNFW cnf))) L,
            d.IsSplitOnly ∧ d.size ≤ 5 * steps.length := by
          intro L hL; subst hL; exact ⟨d_steps, hsp_steps, hsz_steps⟩
        obtain ⟨d_steps', hsp_steps', hsz_steps'⟩ := hfin_d _ hfin_dec
        let d_full := d_init.append d_steps'
        refine ⟨⟨restItems.map (decodeWPCZItem n), d_full, hrest_nn⟩,
          WPCZDeriv.isSplitOnly_append hsp_init hsp_steps', ?_⟩
        dsimp only [WPCZProofOf.size, d_full]
        rw [WPCZDeriv.size_append]
        have hmul_le : 5 * steps.length ≤ 5 * stepsW.length :=
          Nat.mul_le_mul_left 5 hsteps_len_le
        omega

/-- Formula-level soundness of `checkWPCZF2ProofWord`: if `checkWPCZF2ProofWord x pf = true`,
then `unSatWord x = true`. -/
theorem checkWPCZF2ProofWord_sound {x pf : BWord}
    (h : checkWPCZF2ProofWord x pf = true) : unSatWord x = true := by
  dsimp only [checkWPCZF2ProofWord] at h
  split_ifs at h with hcan
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨n, cnf, hx_eq, hnW, hcnfW⟩ := isAlgCanonCNFW_sound hcan
    rw [hnW, hcnfW] at h
    obtain ⟨π, _, _⟩ := checkWPCZF2StepsW_sound_wpcZ cnf h.2
    have hnn : AllNonnegWeights (twinEncodeCNF (ZMod 2) cnf) := by
      intro wp hwp; obtain ⟨c, _, rfl⟩ := List.mem_map.mp hwp; change (0 : Int) ≤ 1; decide
    have hcost := wpcZ_sound_costH hnn π
    have hge1 : (1 : Nat) ≤ violCount cnf (fun _ => false) ∨ True := Or.inr trivial
    have hviol : ∀ a : Assignment n, 1 ≤ violCount cnf a :=
      (coe_le_costH_twinEncodeCNF_iff (Fq := ZMod 2) cnf 1).mp (by simpa using hcost)
    have hunsat : cnf.Unsatisfiable := by
      intro a
      rw [Bool.eq_false_iff]
      intro hsat
      have hall := (CNF.eval_eq_true_iff cnf a).mp hsat
      have hv0_gen : ∀ cs : CNF n, (∀ c ∈ cs, c.eval a = true) → violCount cs a = 0 := by
        intro cs
        induction cs with
        | nil => intro _; rfl
        | cons c rest ih =>
            intro hcs
            have hc := hcs c List.mem_cons_self
            simp only [violCount_cons, violClause, hc, ↓reduceIte, zero_add]
            exact ih fun d hd => hcs d (List.mem_cons_of_mem c hd)
      have hv0 : violCount cnf a = 0 := hv0_gen cnf hall
      have := hviol a
      omega
    rw [hx_eq, PNP.OptimalProofSystems.unSatWord_encodeFormula, Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr fun hsat => by
      obtain ⟨α, hα⟩ := (PNP.FiniteSearch.sat_iff_satisfiable _).mp hsat
      have hc := (PNP.PigeonholeTreeResolution.CNF.eval_toFormula cnf α).symm.trans hα
      rw [hunsat α] at hc
      contradiction
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨_, hwf⟩, hdag⟩
    rw [isWellFormedFormulaW_eq] at hwf
    rcases hdec : decodeFormula x with _ | ⟨n, φ⟩
    · rw [hdec] at hwf; simp at hwf
    · have hx_eq := PNP.SATCertificate.decodeFormula_sound hdec
      rw [hx_eq] at hdag ⊢
      have hacc := (dagResVerifier_accepts_formula_iff φ (sndWord pf)).mpr hdag
      have hco := dagResVerifier.accepts_sound hacc
      rwa [PNP.OptimalProofSystems.unSatWord_eq_coSatWord_of_encodeFormula]

/-! ### Word-Level Cube-Splitting Completeness for `checkWPCZF2StepsW` & `wpcZF2Verifier` -/

private inductive WPCZWordTrace (n : Nat) : BWord → BWord → Prop where
  | refl {st : BWord} (hvalid : checkWPCZStateW (unary (2 * n)) st = true) :
      WPCZWordTrace n st st
  | snoc {st₀ st₁ : BWord} (stepW : BWord)
      (hprev : WPCZWordTrace n st₀ st₁)
      (hstep : checkWPCZOneStepW (unary n) (unary (2 * n)) st₁ stepW = true) :
      WPCZWordTrace n st₀ (sndWord stepW)

private theorem wpczWordTrace_valid_right {n : Nat} {st₀ st₁ : BWord}
    (h : WPCZWordTrace n st₀ st₁) : checkWPCZStateW (unary (2 * n)) st₁ = true := by
  cases h with
  | refl hv => exact hv
  | snoc _ _ hst =>
      dsimp only [checkWPCZOneStepW] at hst
      simp only [Bool.and_eq_true] at hst
      exact hst.1.2

private theorem wpczWordTrace_trans {n : Nat} {st₀ st₁ st₂ : BWord}
    (h₁ : WPCZWordTrace n st₀ st₁) (h₂ : WPCZWordTrace n st₁ st₂) :
    WPCZWordTrace n st₀ st₂ := by
  induction h₂ with
  | refl _ => exact h₁
  | snoc stepW _ hstep ih => exact .snoc stepW ih hstep

private theorem wpczWordTrace_to_steps {n : Nat} {st₀ st₁ : BWord}
    (h : WPCZWordTrace n st₀ st₁) :
    ∃ steps : List BWord,
      steps.foldl (fun st item =>
        wpczStepsFoldStep item st (pairWord (unary n) (unaryAddW (unary n) (unary n))))
        (pairWord [true] st₀) = pairWord [true] st₁ := by
  have hm2 : unaryAddW (unary n) (unary n) = unary (2 * n) := by
    rw [unaryAddW_eq]; exact congrArg unary (by omega)
  induction h with
  | refl _ => exact ⟨[], rfl⟩
  | snoc stepW _ hstep ih =>
      obtain ⟨steps, hfold⟩ := ih
      refine ⟨steps ++ [stepW], ?_⟩
      rw [List.foldl_append, hfold, List.foldl_cons, List.foldl_nil]
      dsimp only [wpczStepsFoldStep]
      simp [fstWord_pairWord, sndWord_pairWord, hm2, hstep]

private def encSignedItems (xs : List (Bool × BWord)) : BWord :=
  encodePairList (xs.map fun p => pairWord [p.1] p.2)

private def ValidSignedItems (n : Nat) (xs : List (Bool × BWord)) : Prop :=
  ∀ p ∈ xs, checkPolyW (unary (2 * n)) p.2 = true

private theorem checkWPCZStateW_encSignedItems {n : Nat} {xs : List (Bool × BWord)}
    (hxs : ValidSignedItems n xs) :
    checkWPCZStateW (unary (2 * n)) (encSignedItems xs) = true := by
  refine (checkWPCZStateW_iff n _).mpr ⟨_, rfl, fun itemW hmem => ?_⟩
  obtain ⟨⟨b, pW⟩, hp_mem, rfl⟩ := List.mem_map.mp hmem
  exact ⟨b, pW, rfl, hxs (b, pW) hp_mem⟩

private theorem encSignedItems_cons (x : Bool × BWord) (xs : List (Bool × BWord)) :
    encSignedItems (x :: xs) = pairWord (pairWord [x.1] x.2) (encSignedItems xs) := rfl

private theorem encSignedItems_isEmpty_false {x : Bool × BWord} {xs : List (Bool × BWord)} :
    (encSignedItems (x :: xs)).isEmpty = false := by
  dsimp only [encSignedItems, List.map_cons, encodePairList, pairWord, unary]
  rfl

private theorem checkWPCZRuleBodyW_rotLeft (nW m2W curW nextW : BWord) :
    checkWPCZRuleBodyW nW m2W curW (pairWord (pairWord [false, false, false] []) nextW) =
      ((!curW.isEmpty) &&
        (nextW == pairListConcatW (sndWord curW) (pairWord (fstWord curW) []))) := by
  dsimp only [checkWPCZRuleBodyW]
  rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord]
  rfl

private theorem checkWPCZRuleBodyW_swapHead (nW m2W curW nextW : BWord) :
    checkWPCZRuleBodyW nW m2W curW (pairWord (pairWord [false, false, true] []) nextW) =
      ((!curW.isEmpty) && (!(sndWord curW).isEmpty) &&
        (nextW == pairWord (fstWord (sndWord curW))
          (pairWord (fstWord curW) (sndWord (sndWord curW))))) := by
  dsimp only [checkWPCZRuleBodyW]
  rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord]
  rfl

private theorem checkWPCZRuleBodyW_introCancelPair (nW m2W curW arg nextW : BWord) :
    checkWPCZRuleBodyW nW m2W curW (pairWord (pairWord [false, true, false] arg) nextW) =
      (checkPolyW m2W arg &&
        (nextW == pairWord (pairWord [true] arg) (pairWord (pairWord [false] arg) curW))) := by
  dsimp only [checkWPCZRuleBodyW]
  rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
  rfl

private theorem checkWPCZRuleBodyW_elimCancelPair (nW m2W curW nextW : BWord) :
    checkWPCZRuleBodyW nW m2W curW (pairWord (pairWord [false, true, true] []) nextW) =
      ((!curW.isEmpty) && (!(sndWord curW).isEmpty) &&
        (fstWord (fstWord curW) == [true]) && (fstWord (fstWord (sndWord curW)) == [false]) &&
        f2PolyEqW (sndWord (fstWord curW)) (sndWord (fstWord (sndWord curW))) &&
        (nextW == sndWord (sndWord curW))) := by
  dsimp only [checkWPCZRuleBodyW]
  rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord]
  rfl

private theorem checkWPCZRuleBodyW_twinEquivStep (nW m2W curW vW monoW nextW : BWord) :
    checkWPCZRuleBodyW nW m2W curW
        (pairWord (pairWord [true, false, true] (pairWord vW monoW)) nextW) =
      ((!curW.isEmpty) && (!nextW.isEmpty) &&
        (isUnaryWordBool vW && isUnaryWordBool nW && decide (vW.length < nW.length)) &&
        checkMonoW m2W monoW &&
        (sndWord nextW == sndWord curW) &&
        (fstWord (fstWord nextW) == fstWord (fstWord curW)) &&
        f2PolyEqW (sndWord (fstWord nextW))
          (pairListConcatW (sndWord (fstWord curW)) (twinMonoShiftPolyW vW monoW))) := by
  dsimp only [checkWPCZRuleBodyW]
  rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord, fstWord_pairWord,
    sndWord_pairWord]
  rfl

private theorem checkWPCZRuleBodyW_splitVar (nW m2W curW arg nextW : BWord) :
    checkWPCZRuleBodyW nW m2W curW (pairWord (pairWord [true, true, false] arg) nextW) =
      ((!curW.isEmpty) && (!nextW.isEmpty) && (!(sndWord nextW).isEmpty) &&
        (isUnaryWordBool arg && isUnaryWordBool m2W && decide (arg.length < m2W.length)) &&
        (sndWord (sndWord nextW) == sndWord curW) &&
        (fstWord (fstWord nextW) == fstWord (fstWord curW)) &&
        (fstWord (fstWord (sndWord nextW)) == fstWord (fstWord curW)) &&
        f2PolyEqW (sndWord (fstWord nextW)) (mulVarF2PolyW arg (sndWord (fstWord curW))) &&
        f2PolyEqW (sndWord (fstWord (sndWord nextW)))
          (pairListConcatW (mulVarF2PolyW arg (sndWord (fstWord curW)))
            (sndWord (fstWord curW)))) := by
  dsimp only [checkWPCZRuleBodyW]
  rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
  rfl

private theorem trace_rotLeft {n : Nat} (x : Bool × BWord) (xs : List (Bool × BWord))
    (hv : ValidSignedItems n (x :: xs)) :
    WPCZWordTrace n (encSignedItems (x :: xs)) (encSignedItems (xs ++ [x])) := by
  have hv_out : ValidSignedItems n (xs ++ [x]) := fun p hp => by
    rcases List.mem_append.mp hp with h1 | h2
    · exact hv p (List.mem_cons_of_mem x h1)
    · rcases List.mem_singleton.mp h2 with rfl; exact hv p List.mem_cons_self
  let nextW := encSignedItems (xs ++ [x])
  let stepW := pairWord (pairWord [false, false, false] []) nextW
  have hchk : checkWPCZOneStepW (unary n) (unary (2 * n)) (encSignedItems (x :: xs)) stepW =
      true := by
    have hst := checkWPCZStateW_encSignedItems hv_out
    have hne : (encSignedItems (x :: xs)).isEmpty = false := encSignedItems_isEmpty_false
    have hcat : pairListConcatW (sndWord (encSignedItems (x :: xs)))
        (pairWord (fstWord (encSignedItems (x :: xs))) []) = nextW := by
      have hfst : fstWord (encSignedItems (x :: xs)) = pairWord [x.1] x.2 := by
        rw [encSignedItems_cons, fstWord_pairWord]
      have hsnd : sndWord (encSignedItems (x :: xs)) = encSignedItems xs := by
        rw [encSignedItems_cons, sndWord_pairWord]
      rw [hfst, hsnd]
      have hsing : pairWord (pairWord [x.1] x.2) [] = encodePairList [pairWord [x.1] x.2] := rfl
      rw [hsing]
      dsimp only [encSignedItems, nextW]
      rw [pairListConcatW_encode, List.map_append, List.map_singleton]
    dsimp only [checkWPCZOneStepW, stepW]
    rw [unpairWord_pairWord, Option.isSome_some, sndWord_pairWord, checkWPCZRuleBodyW_rotLeft,
      hst, hne, hcat]
    simp
  simpa [stepW, sndWord_pairWord] using
    WPCZWordTrace.snoc stepW (.refl (checkWPCZStateW_encSignedItems hv)) hchk

private theorem trace_swapHead {n : Nat} (x y : Bool × BWord) (xs : List (Bool × BWord))
    (hv : ValidSignedItems n (x :: y :: xs)) :
    WPCZWordTrace n (encSignedItems (x :: y :: xs)) (encSignedItems (y :: x :: xs)) := by
  have hv_out : ValidSignedItems n (y :: x :: xs) := fun p hp => by
    rcases List.mem_cons.mp hp with rfl | hp1
    · exact hv p (List.mem_cons_of_mem x List.mem_cons_self)
    · rcases List.mem_cons.mp hp1 with rfl | hp2
      · exact hv p List.mem_cons_self
      · exact hv p (List.mem_cons_of_mem x (List.mem_cons_of_mem y hp2))
  let nextW := encSignedItems (y :: x :: xs)
  let stepW := pairWord (pairWord [false, false, true] []) nextW
  have hchk : checkWPCZOneStepW (unary n) (unary (2 * n)) (encSignedItems (x :: y :: xs)) stepW =
      true := by
    have hst := checkWPCZStateW_encSignedItems hv_out
    have hne1 : (encSignedItems (x :: y :: xs)).isEmpty = false := encSignedItems_isEmpty_false
    have hsnd : sndWord (encSignedItems (x :: y :: xs)) = encSignedItems (y :: xs) := by
      rw [encSignedItems_cons, sndWord_pairWord]
    have hne2 : (sndWord (encSignedItems (x :: y :: xs))).isEmpty = false := by
      rw [hsnd]; exact encSignedItems_isEmpty_false
    have hsw : pairWord (fstWord (sndWord (encSignedItems (x :: y :: xs))))
        (pairWord (fstWord (encSignedItems (x :: y :: xs)))
          (sndWord (sndWord (encSignedItems (x :: y :: xs))))) = nextW := by
      rw [hsnd, encSignedItems_cons x (y :: xs), fstWord_pairWord, encSignedItems_cons y xs,
        fstWord_pairWord, sndWord_pairWord]
      rfl
    dsimp only [checkWPCZOneStepW, stepW]
    rw [unpairWord_pairWord, Option.isSome_some, sndWord_pairWord, checkWPCZRuleBodyW_swapHead,
      hst, hne1, hne2, hsw]
    simp
  simpa [stepW, sndWord_pairWord] using
    WPCZWordTrace.snoc stepW (.refl (checkWPCZStateW_encSignedItems hv)) hchk

private theorem trace_append_comm {n : Nat} :
    ∀ (l₁ l₂ : List (Bool × BWord)),
      ValidSignedItems n (l₁ ++ l₂) →
      WPCZWordTrace n (encSignedItems (l₁ ++ l₂)) (encSignedItems (l₂ ++ l₁))
  | [], l₂, hv => by
      simpa using WPCZWordTrace.refl (checkWPCZStateW_encSignedItems (by simpa using hv))
  | a :: r, l₂, hv => by
      have h1 := trace_rotLeft a (r ++ l₂) hv
      have hv2 : ValidSignedItems n (r ++ (l₂ ++ [a])) := fun p hp => by
        rcases List.mem_append.mp hp with hr | hla
        · exact hv p (List.mem_cons_of_mem a (List.mem_append_left l₂ hr))
        · rcases List.mem_append.mp hla with hl | ha
          · exact hv p (List.mem_cons_of_mem a (List.mem_append_right r hl))
          · rcases List.mem_singleton.mp ha with rfl; exact hv p List.mem_cons_self
      have h2 := trace_append_comm r (l₂ ++ [a]) hv2
      simpa [List.append_assoc] using wpczWordTrace_trans (by simpa [List.append_assoc] using h1) h2

private theorem trace_adj_swap {n : Nat} (l₁ : List (Bool × BWord)) (x y : Bool × BWord)
    (l₂ : List (Bool × BWord)) (hv : ValidSignedItems n (l₁ ++ x :: y :: l₂)) :
    WPCZWordTrace n (encSignedItems (l₁ ++ x :: y :: l₂))
      (encSignedItems (l₁ ++ y :: x :: l₂)) := by
  have h1 := trace_append_comm l₁ (x :: y :: l₂) hv
  have hv_mid : ValidSignedItems n (x :: y :: (l₂ ++ l₁)) := fun p hp => by
    have hmem : p ∈ l₁ ++ x :: y :: l₂ := by
      simp only [List.mem_cons, List.mem_append] at hp ⊢
      tauto
    exact hv p hmem
  have h2 := trace_swapHead x y (l₂ ++ l₁) hv_mid
  have hv_mid2 : ValidSignedItems n ((y :: x :: l₂) ++ l₁) := fun p hp => by
    have hmem : p ∈ l₁ ++ x :: y :: l₂ := by
      simp only [List.mem_cons, List.mem_append] at hp ⊢
      tauto
    exact hv p hmem
  have h3 := trace_append_comm (y :: x :: l₂) l₁ hv_mid2
  exact wpczWordTrace_trans h1 (wpczWordTrace_trans (by simpa using h2) (by simpa using h3))

private theorem trace_pull_elem_pref {n : Nat} :
    ∀ (l₁ pref : List (Bool × BWord)) (a : Bool × BWord) (l₂ : List (Bool × BWord)),
      ValidSignedItems n (pref ++ l₁ ++ a :: l₂) →
      WPCZWordTrace n (encSignedItems (pref ++ l₁ ++ a :: l₂))
        (encSignedItems (pref ++ a :: (l₁ ++ l₂)))
  | [], pref, a, l₂, hv => by
      simpa using WPCZWordTrace.refl (checkWPCZStateW_encSignedItems (by simpa using hv))
  | b :: r, pref, a, l₂, hv => by
      have hv1 : ValidSignedItems n ((pref ++ [b]) ++ r ++ a :: l₂) := by
        simpa [List.append_assoc] using hv
      have h1 := trace_pull_elem_pref r (pref ++ [b]) a l₂ hv1
      have hv2 : ValidSignedItems n (pref ++ b :: a :: (r ++ l₂)) := fun p hp => by
        have hmem : p ∈ pref ++ (b :: r) ++ a :: l₂ := by
          simp only [List.mem_cons, List.mem_append] at hp ⊢
          tauto
        exact hv p hmem
      have h2 := trace_adj_swap pref b a (r ++ l₂) hv2
      exact wpczWordTrace_trans (by simpa [List.append_assoc] using h1)
        (by simpa [List.append_assoc] using h2)

private theorem trace_perm_pref {n : Nat} :
    ∀ (ys pref xs : List (Bool × BWord)),
      xs.Perm ys →
      ValidSignedItems n (pref ++ xs) →
      WPCZWordTrace n (encSignedItems (pref ++ xs)) (encSignedItems (pref ++ ys))
  | [], pref, xs, hp, hv => by
      cases List.Perm.nil_eq hp.symm
      exact WPCZWordTrace.refl (checkWPCZStateW_encSignedItems hv)
  | a :: restY, pref, xs, hp, hv => by
      have ha_mem : a ∈ xs := hp.symm.subset List.mem_cons_self
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha_mem
      have hp_rest : (l₁ ++ l₂).Perm restY := by
        have hp' : (a :: (l₁ ++ l₂)).Perm (a :: restY) :=
          (List.perm_middle.symm).trans hp
        exact List.Perm.cons_inv hp'
      have h1 := trace_pull_elem_pref l₁ pref a l₂ (by simpa [List.append_assoc] using hv)
      have hv2 : ValidSignedItems n ((pref ++ [a]) ++ (l₁ ++ l₂)) := fun p hp2 => by
        have hmem : p ∈ pref ++ (l₁ ++ a :: l₂) := by
          simp only [List.mem_cons, List.mem_append] at hp2 ⊢
          tauto
        exact hv p hmem
      have h2 := trace_perm_pref restY (pref ++ [a]) (l₁ ++ l₂) hp_rest hv2
      exact wpczWordTrace_trans (by simpa [List.append_assoc] using h1)
        (by simpa [List.append_assoc] using h2)

private theorem trace_perm {n : Nat} {xs ys : List (Bool × BWord)}
    (hp : xs.Perm ys) (hv : ValidSignedItems n xs) :
    WPCZWordTrace n (encSignedItems xs) (encSignedItems ys) := by
  simpa using trace_perm_pref ys [] xs hp (by simpa using hv)

private theorem trace_introCancelPair {n : Nat} (pW : BWord) (xs : List (Bool × BWord))
    (hpW : checkPolyW (unary (2 * n)) pW = true) (hv : ValidSignedItems n xs) :
    WPCZWordTrace n (encSignedItems xs) (encSignedItems ((true, pW) :: (false, pW) :: xs)) := by
  have hv_out : ValidSignedItems n ((true, pW) :: (false, pW) :: xs) := fun p hp => by
    rcases List.mem_cons.mp hp with rfl | hp1
    · exact hpW
    · rcases List.mem_cons.mp hp1 with rfl | hp2
      · exact hpW
      · exact hv p hp2
  let nextW := encSignedItems ((true, pW) :: (false, pW) :: xs)
  let stepW := pairWord (pairWord [false, true, false] pW) nextW
  have hchk : checkWPCZOneStepW (unary n) (unary (2 * n)) (encSignedItems xs) stepW = true := by
    have hst := checkWPCZStateW_encSignedItems hv_out
    have hnx : nextW = pairWord (pairWord [true] pW)
        (pairWord (pairWord [false] pW) (encSignedItems xs)) := rfl
    dsimp only [checkWPCZOneStepW, stepW]
    rw [unpairWord_pairWord, Option.isSome_some, sndWord_pairWord,
      checkWPCZRuleBodyW_introCancelPair, hst, hpW, hnx]
    simp
  simpa [stepW, sndWord_pairWord] using
    WPCZWordTrace.snoc stepW (.refl (checkWPCZStateW_encSignedItems hv)) hchk

private theorem trace_elimCancelPair {n : Nat} (pW qW : BWord) (xs : List (Bool × BWord))
    (hpq : decodeF2Poly (2 * n) pW = decodeF2Poly (2 * n) qW)
    (hv : ValidSignedItems n ((true, pW) :: (false, qW) :: xs)) :
    WPCZWordTrace n (encSignedItems ((true, pW) :: (false, qW) :: xs)) (encSignedItems xs) := by
  have hpW : checkPolyW (unary (2 * n)) pW = true := hv (true, pW) List.mem_cons_self
  have hqW : checkPolyW (unary (2 * n)) qW = true :=
    hv (false, qW) (List.mem_cons_of_mem _ List.mem_cons_self)
  have hv_out : ValidSignedItems n xs := fun p hp =>
    hv p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))
  let nextW := encSignedItems xs
  let stepW := pairWord (pairWord [false, true, true] []) nextW
  have hchk : checkWPCZOneStepW (unary n) (unary (2 * n))
      (encSignedItems ((true, pW) :: (false, qW) :: xs)) stepW = true := by
    have hst := checkWPCZStateW_encSignedItems hv_out
    have hne1 : (encSignedItems ((true, pW) :: (false, qW) :: xs)).isEmpty = false :=
      encSignedItems_isEmpty_false
    have hsnd : sndWord (encSignedItems ((true, pW) :: (false, qW) :: xs)) =
        encSignedItems ((false, qW) :: xs) := by
      rw [encSignedItems_cons, sndWord_pairWord]
    have hne2 : (sndWord (encSignedItems ((true, pW) :: (false, qW) :: xs))).isEmpty = false := by
      rw [hsnd]; exact encSignedItems_isEmpty_false
    have hfst1 : fstWord (encSignedItems ((true, pW) :: (false, qW) :: xs)) =
        pairWord [true] pW := by
      rw [encSignedItems_cons, fstWord_pairWord]
    have hfst2 : fstWord (sndWord (encSignedItems ((true, pW) :: (false, qW) :: xs))) =
        pairWord [false] qW := by
      rw [hsnd, encSignedItems_cons, fstWord_pairWord]
    have hsnd2 : sndWord (sndWord (encSignedItems ((true, pW) :: (false, qW) :: xs))) = nextW := by
      rw [hsnd, encSignedItems_cons, sndWord_pairWord]
    have heqW : f2PolyEqW pW qW = true := (f2PolyEqW_iff hpW hqW).mpr hpq
    dsimp only [checkWPCZOneStepW, stepW]
    rw [unpairWord_pairWord, Option.isSome_some, sndWord_pairWord,
      checkWPCZRuleBodyW_elimCancelPair, hst, hne1, hne2, hfst1, hfst2, hsnd2,
      fstWord_pairWord, fstWord_pairWord, sndWord_pairWord, sndWord_pairWord, heqW]
    simp
  simpa [stepW, sndWord_pairWord] using
    WPCZWordTrace.snoc stepW (.refl (checkWPCZStateW_encSignedItems hv)) hchk

/-- Single-monomial polynomial word `encodePairList [encodeF2Mono S]`. -/
private def singleMonoPolyW {m : Nat} (S : Finset (Fin m)) : BWord :=
  encodePairList [encodeF2Mono S]

private theorem checkPolyW_singleMonoPolyW {m : Nat} (S : Finset (Fin m)) :
    checkPolyW (unary m) (singleMonoPolyW S) = true :=
  (checkPolyW_iff m _).mpr ⟨[encodeF2Mono S], rfl, fun mw hmw => by
    rcases List.mem_singleton.mp hmw with rfl
    exact checkMonoW_encodeF2Mono S⟩

private theorem decodeF2Poly_singleMonoPolyW {m : Nat} (S : Finset (Fin m)) :
    decodeF2Poly m (singleMonoPolyW S) = MvPolynomial.monomial (setExp S) 1 := by
  simp [singleMonoPolyW, decodeF2Poly_encodePairList]

/-- Split `(b, singleMonoPolyW S)` on variable `v : Fin n` (`splitVar (pcrVar v true)` +
`twinEquivStep (v, encodeF2Mono S)`), producing `(b, singleMonoPolyW (insert (pcrVar v true) S))`
and `(b, singleMonoPolyW (insert (pcrVar v false) S))`! -/
private theorem trace_split_singleMono {n : Nat} (b : Bool) (S : Finset (Fin (2 * n)))
    (v : Fin n) (xs : List (Bool × BWord)) (hv_xs : ValidSignedItems n xs) :
    WPCZWordTrace n
      (encSignedItems ((b, singleMonoPolyW S) :: xs))
      (encSignedItems
        ((b, singleMonoPolyW (insert (pcrVar v true) S)) ::
         (b, singleMonoPolyW (insert (pcrVar v false) S)) :: xs)) := by
  let pS := singleMonoPolyW S
  let pPos := singleMonoPolyW (insert (pcrVar v true) S)
  let pNeg := singleMonoPolyW (insert (pcrVar v false) S)
  let pMid := pairListConcatW pPos pS
  have hpS : checkPolyW (unary (2 * n)) pS = true := checkPolyW_singleMonoPolyW S
  have hpPos : checkPolyW (unary (2 * n)) pPos = true := checkPolyW_singleMonoPolyW _
  have hpNeg : checkPolyW (unary (2 * n)) pNeg = true := checkPolyW_singleMonoPolyW _
  have hpMid : checkPolyW (unary (2 * n)) pMid = true :=
    (algVerif_checkPolyW_concat hpPos hpS).1
  have hv0 : ValidSignedItems n ((b, pS) :: xs) := fun p hp => by
    rcases List.mem_cons.mp hp with rfl | hrest
    · exact hpS
    · exact hv_xs p hrest
  have hv1 : ValidSignedItems n ((b, pPos) :: (b, pMid) :: xs) := fun p hp => by
    rcases List.mem_cons.mp hp with rfl | h1
    · exact hpPos
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact hpMid
      · exact hv_xs p h2
  -- Step 1: `splitVar (unary (pcrVar v true).val)` -> `(b, pPos) :: (b, pMid) :: xs`
  let uPos := pcrVar v true
  let st1W := encSignedItems ((b, pPos) :: (b, pMid) :: xs)
  let step1W := pairWord (pairWord [true, true, false] (unary uPos.val)) st1W
  have hmul_eq : mulVarF2PolyW (unary uPos.val) pS = pPos := by
    dsimp only [pS, pPos, singleMonoPolyW, mulVarF2PolyW]
    rw [pairListMapW_encode, List.map_singleton, insertVarMonoW_encodeF2Mono]
  have hchk1 : checkWPCZOneStepW (unary n) (unary (2 * n))
      (encSignedItems ((b, pS) :: xs)) step1W = true := by
    have hst1 := checkWPCZStateW_encSignedItems hv1
    have hne_c : (encSignedItems ((b, pS) :: xs)).isEmpty = false := encSignedItems_isEmpty_false
    have hne_n1 : st1W.isEmpty = false := encSignedItems_isEmpty_false
    have hsnd_n1 : sndWord st1W = encSignedItems ((b, pMid) :: xs) := by
      dsimp only [st1W]; rw [encSignedItems_cons, sndWord_pairWord]
    have hne_n2 : (sndWord st1W).isEmpty = false := by
      rw [hsnd_n1]; exact encSignedItems_isEmpty_false
    have hfst_c : fstWord (encSignedItems ((b, pS) :: xs)) = pairWord [b] pS := by
      rw [encSignedItems_cons, fstWord_pairWord]
    have hsnd_c : sndWord (encSignedItems ((b, pS) :: xs)) = encSignedItems xs := by
      rw [encSignedItems_cons, sndWord_pairWord]
    have hfst_n1 : fstWord st1W = pairWord [b] pPos := by
      dsimp only [st1W]; rw [encSignedItems_cons, fstWord_pairWord]
    have hfst_n2 : fstWord (sndWord st1W) = pairWord [b] pMid := by
      rw [hsnd_n1, encSignedItems_cons, fstWord_pairWord]
    have hsnd_n2 : sndWord (sndWord st1W) = encSignedItems xs := by
      rw [hsnd_n1, encSignedItems_cons, sndWord_pairWord]
    have huU : isUnaryWordBool (unary uPos.val) = true :=
      (isUnaryWordBool_iff _).mpr ⟨uPos.val, rfl⟩
    have hm2U : isUnaryWordBool (unary (2 * n)) = true :=
      (isUnaryWordBool_iff _).mpr ⟨2 * n, rfl⟩
    have hlen_lt : (unary uPos.val).length < (unary (2 * n)).length := by
      rw [unary_length, unary_length]; exact Nat.add_lt_add_right uPos.isLt 1
    have heq_pos : f2PolyEqW pPos (mulVarF2PolyW (unary uPos.val) pS) = true := by
      rw [hmul_eq]; exact (f2PolyEqW_iff hpPos hpPos).mpr rfl
    have heq_mid : f2PolyEqW pMid
        (pairListConcatW (mulVarF2PolyW (unary uPos.val) pS) pS) = true := by
      rw [hmul_eq]; exact (f2PolyEqW_iff hpMid hpMid).mpr rfl
    dsimp only [checkWPCZOneStepW, step1W]
    rw [unpairWord_pairWord, Option.isSome_some, sndWord_pairWord, checkWPCZRuleBodyW_splitVar,
      hst1, hne_c, hne_n1, hne_n2, huU, hm2U, decide_eq_true hlen_lt, hsnd_n2, hsnd_c,
      hfst_n1, hfst_n2, hfst_c, fstWord_pairWord, fstWord_pairWord, fstWord_pairWord,
      sndWord_pairWord, sndWord_pairWord, sndWord_pairWord, heq_pos, heq_mid]
    simp
  have tr1 : WPCZWordTrace n (encSignedItems ((b, pS) :: xs)) st1W := by
    simpa [step1W, sndWord_pairWord] using
      WPCZWordTrace.snoc step1W (.refl (checkWPCZStateW_encSignedItems hv0)) hchk1
  -- Step 2: `swapHead` -> `(b, pMid) :: (b, pPos) :: xs`
  have tr2 := trace_swapHead (b, pPos) (b, pMid) xs hv1
  have hv2 : ValidSignedItems n ((b, pMid) :: (b, pPos) :: xs) := fun p hp => by
    rcases List.mem_cons.mp hp with rfl | h1
    · exact hpMid
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact hpPos
      · exact hv_xs p h2
  -- Step 3: `twinEquivStep (v, encodeF2Mono S)` on `(b, pMid)` -> `(b, pNeg) :: (b, pPos) :: xs`
  have hv3 : ValidSignedItems n ((b, pNeg) :: (b, pPos) :: xs) := fun p hp => by
    rcases List.mem_cons.mp hp with rfl | h1
    · exact hpNeg
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact hpPos
      · exact hv_xs p h2
  let st3W := encSignedItems ((b, pNeg) :: (b, pPos) :: xs)
  let step3W := pairWord (pairWord [true, false, true] (pairWord (unary v.val) (encodeF2Mono S)))
    st3W
  have hchk3 : checkWPCZOneStepW (unary n) (unary (2 * n))
      (encSignedItems ((b, pMid) :: (b, pPos) :: xs)) step3W = true := by
    have hst3 := checkWPCZStateW_encSignedItems hv3
    have hne_c : (encSignedItems ((b, pMid) :: (b, pPos) :: xs)).isEmpty = false :=
      encSignedItems_isEmpty_false
    have hne_n : st3W.isEmpty = false := encSignedItems_isEmpty_false
    have hfst_c : fstWord (encSignedItems ((b, pMid) :: (b, pPos) :: xs)) = pairWord [b] pMid := by
      rw [encSignedItems_cons, fstWord_pairWord]
    have hsnd_c : sndWord (encSignedItems ((b, pMid) :: (b, pPos) :: xs)) =
        encSignedItems ((b, pPos) :: xs) := by
      rw [encSignedItems_cons, sndWord_pairWord]
    have hfst_n : fstWord st3W = pairWord [b] pNeg := by
      dsimp only [st3W]; rw [encSignedItems_cons, fstWord_pairWord]
    have hsnd_n : sndWord st3W = encSignedItems ((b, pPos) :: xs) := by
      dsimp only [st3W]; rw [encSignedItems_cons, sndWord_pairWord]
    have hvU : isUnaryWordBool (unary v.val) = true := (isUnaryWordBool_iff _).mpr ⟨v.val, rfl⟩
    have hnU : isUnaryWordBool (unary n) = true := (isUnaryWordBool_iff _).mpr ⟨n, rfl⟩
    have hlen_lt : (unary v.val).length < (unary n).length := by
      rw [unary_length, unary_length]; exact Nat.add_lt_add_right v.isLt 1
    have hm_chk : checkMonoW (unary (2 * n)) (encodeF2Mono S) = true := checkMonoW_encodeF2Mono S
    have htw := twinMonoShiftPolyW_spec v hm_chk
    have hcat_tw := algVerif_checkPolyW_concat hpMid htw.1
    have heq_neg : f2PolyEqW pNeg
        (pairListConcatW pMid (twinMonoShiftPolyW (unary v.val) (encodeF2Mono S))) = true := by
      refine (f2PolyEqW_iff hpNeg hcat_tw.1).mpr ?_
      rw [hcat_tw.2, (algVerif_checkPolyW_concat hpPos hpS).2, htw.2,
        decodeF2MonoSet_encodeF2Mono]
      dsimp only [pPos, pNeg, pS]
      rw [decodeF2Poly_singleMonoPolyW, decodeF2Poly_singleMonoPolyW, decodeF2Poly_singleMonoPolyW]
      dsimp only [twinBoolAx]
      rw [zmod2_mvPoly_sub_eq_add, mul_add, mul_add, mul_one, mlRep_add, mlRep_add]
      have hmv : ∀ w : Fin (2 * n),
          mlRep (MvPolynomial.monomial (setExp S) (1 : ZMod 2) * MvPolynomial.X w) =
            MvPolynomial.monomial (setExp (insert w S)) 1 := by
        intro w
        have h1 : MvPolynomial.monomial (setExp S) (1 : ZMod 2) * MvPolynomial.X w =
            MvPolynomial.monomial (Finsupp.single w 1 + setExp S) 1 := by
          rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, add_comm, one_mul]
        have hsupp : (Finsupp.single w 1 + setExp S).support = insert w S := by
          ext i; by_cases hi : i = w
          · subst hi; simp [setExp]
          · simp [hi, Finsupp.mem_support_iff, setExp, Finsupp.single_apply]
        rw [h1, mlRep_monomial, hsupp]
      have hself : mlRep (MvPolynomial.monomial (setExp S) (1 : ZMod 2)) =
          MvPolynomial.monomial (setExp S) 1 := by
        have hsupp0 : (setExp S).support = S := by
          ext i; simp [Finsupp.mem_support_iff, setExp, Finsupp.single_apply]
        rw [mlRep_monomial, hsupp0]
      rw [hmv (pcrVar v true), hmv (pcrVar v false), hself]
      set A := MvPolynomial.monomial (setExp (insert (pcrVar v true) S)) (1 : ZMod 2)
      set B := MvPolynomial.monomial (setExp S) (1 : ZMod 2)
      set C := MvPolynomial.monomial (setExp (insert (pcrVar v false) S)) (1 : ZMod 2)
      have hAA := zmod2_mvPoly_add_self A
      have hBB := zmod2_mvPoly_add_self B
      calc
        C = (A + A) + (B + B) + C := by rw [hAA, hBB, zero_add, zero_add]
        _ = (A + B) + (A + C + B) := by abel
    dsimp only [checkWPCZOneStepW, step3W]
    rw [unpairWord_pairWord, Option.isSome_some, sndWord_pairWord,
      checkWPCZRuleBodyW_twinEquivStep, hst3, hne_c, hne_n, hvU, hnU, decide_eq_true hlen_lt,
      hm_chk, hsnd_n, hsnd_c, hfst_n, hfst_c, fstWord_pairWord, fstWord_pairWord,
      sndWord_pairWord, sndWord_pairWord, heq_neg]
    simp
  have tr3 : WPCZWordTrace n (encSignedItems ((b, pMid) :: (b, pPos) :: xs)) st3W := by
    simpa [step3W, sndWord_pairWord] using
      WPCZWordTrace.snoc step3W (.refl (checkWPCZStateW_encSignedItems hv2)) hchk3
  -- Step 4: `swapHead` -> `(b, pPos) :: (b, pNeg) :: xs`
  have tr4 := trace_swapHead (b, pNeg) (b, pPos) xs hv3
  exact wpczWordTrace_trans tr1 (wpczWordTrace_trans tr2 (wpczWordTrace_trans tr3 tr4))

/-- Enumerate all partial assignments on a variable list `vs : List (Fin n)` as twin-variable
`Finset (Fin (2 * n))` extensions of an initial set `S`. -/
private def expandCubeSets {n : Nat} : List (Fin n) → Finset (Fin (2 * n)) →
    List (Finset (Fin (2 * n)))
  | [], S => [S]
  | v :: vs, S =>
      expandCubeSets vs (insert (pcrVar v true) S) ++
        expandCubeSets vs (insert (pcrVar v false) S)

private theorem expandCubeSets_valid {n : Nat} (b : Bool) (vs : List (Fin n))
    (S : Finset (Fin (2 * n))) :
    ValidSignedItems n ((expandCubeSets vs S).map fun T => (b, singleMonoPolyW T)) := by
  intro p hp
  obtain ⟨T, _, rfl⟩ := List.mem_map.mp hp
  exact checkPolyW_singleMonoPolyW T

private theorem trace_expandCubeSets {n : Nat} (b : Bool) :
    ∀ (vs : List (Fin n)) (S : Finset (Fin (2 * n))) (xs : List (Bool × BWord)),
      ValidSignedItems n xs →
      WPCZWordTrace n
        (encSignedItems ((b, singleMonoPolyW S) :: xs))
        (encSignedItems
          (((expandCubeSets vs S).map fun T => (b, singleMonoPolyW T)) ++ xs))
  | [], S, xs, hv_xs => by
      dsimp only [expandCubeSets, List.map_singleton, List.singleton_append]
      exact .refl (checkWPCZStateW_encSignedItems fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hr
        · exact checkPolyW_singleMonoPolyW S
        · exact hv_xs p hr)
  | v :: vs, S, xs, hv_xs => by
      have tr_sp := trace_split_singleMono b S v xs hv_xs
      have hv_tail1 : ValidSignedItems n ((b, singleMonoPolyW (insert (pcrVar v false) S)) :: xs) :=
        fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hr
          · exact checkPolyW_singleMonoPolyW _
          · exact hv_xs p hr
      have tr_L := trace_expandCubeSets b vs (insert (pcrVar v true) S)
        ((b, singleMonoPolyW (insert (pcrVar v false) S)) :: xs) hv_tail1
      let outL := (expandCubeSets vs (insert (pcrVar v true) S)).map
        fun T => (b, singleMonoPolyW T)
      let outR := (expandCubeSets vs (insert (pcrVar v false) S)).map
        fun T => (b, singleMonoPolyW T)
      have hv_L : ValidSignedItems n outL := expandCubeSets_valid b vs _
      have hv_R : ValidSignedItems n outR := expandCubeSets_valid b vs _
      have hp_bringR :
          (outL ++ ((b, singleMonoPolyW (insert (pcrVar v false) S)) :: xs)).Perm
          ((b, singleMonoPolyW (insert (pcrVar v false) S)) :: (outL ++ xs)) :=
        perm_by_count fun _ => by
          simp only [List.count_append, List.count_cons]; omega
      have hv_mid : ValidSignedItems n
          (outL ++ ((b, singleMonoPolyW (insert (pcrVar v false) S)) :: xs)) := fun p hp => by
        rcases List.mem_append.mp hp with h1 | h2
        · exact hv_L p h1
        · exact hv_tail1 p h2
      have tr_p1 := trace_perm hp_bringR hv_mid
      have hv_tail2 : ValidSignedItems n (outL ++ xs) := fun p hp => by
        rcases List.mem_append.mp hp with h1 | h2
        · exact hv_L p h1
        · exact hv_xs p h2
      have tr_R := trace_expandCubeSets b vs (insert (pcrVar v false) S) (outL ++ xs) hv_tail2
      have hp_end : (outR ++ (outL ++ xs)).Perm ((outL ++ outR) ++ xs) :=
        perm_by_count fun _ => by simp only [List.count_append]; omega
      have hv_end : ValidSignedItems n (outR ++ (outL ++ xs)) := fun p hp => by
        rcases List.mem_append.mp hp with h1 | h2
        · exact hv_R p h1
        · exact hv_tail2 p h2
      have tr_p2 := trace_perm hp_end hv_end
      have hmap_app : ((expandCubeSets (v :: vs) S).map fun T => (b, singleMonoPolyW T)) =
          outL ++ outR := by
        simp [expandCubeSets, outL, outR, List.map_append]
      rw [hmap_app]
      exact wpczWordTrace_trans tr_sp
        (wpczWordTrace_trans tr_L
          (wpczWordTrace_trans tr_p1 (wpczWordTrace_trans tr_R tr_p2)))

private def expandAssigns {n : Nat} : List (Fin n) → List (Assignment n)
  | [] => [fun _ => false]
  | v :: vs =>
      (expandAssigns vs).map (fun a u => if u = v then true else a u) ++
        (expandAssigns vs).map (fun a u => if u = v then false else a u)

private def assignCubeOn {n : Nat} (a : Assignment n) : List (Fin n) → Finset (Fin (2 * n))
  | [] => ∅
  | v :: vs => insert (pcrVar v (a v)) (assignCubeOn a vs)

private theorem assignCubeOn_congr {n : Nat} {a b : Assignment n} {vs : List (Fin n)}
    (h : ∀ u ∈ vs, a u = b u) : assignCubeOn a vs = assignCubeOn b vs := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
      simp only [assignCubeOn, h v List.mem_cons_self,
        ih fun u hu => h u (List.mem_cons_of_mem v hu)]

private theorem expandCubeSets_eq_map {n : Nat} :
    ∀ (vs : List (Fin n)), vs.Nodup → ∀ (S : Finset (Fin (2 * n))),
      expandCubeSets vs S = (expandAssigns vs).map (fun a => S ∪ assignCubeOn a vs)
  | [], _, S => by simp [expandCubeSets, expandAssigns, assignCubeOn]
  | v :: vs, hnd, S => by
      obtain ⟨hv_not, hnd_vs⟩ := List.nodup_cons.mp hnd
      dsimp only [expandCubeSets, expandAssigns]
      rw [expandCubeSets_eq_map vs hnd_vs (insert (pcrVar v true) S),
        expandCubeSets_eq_map vs hnd_vs (insert (pcrVar v false) S),
        List.map_append, List.map_map, List.map_map]
      congr 1 <;> (refine List.map_congr_left fun a _ => ?_)
      · dsimp only [Function.comp_def, assignCubeOn]
        have hcon := assignCubeOn_congr (a := fun u => if u = v then true else a u) (b := a)
          (vs := vs) fun u hu => by have hne : u ≠ v := fun he => hv_not (he ▸ hu); simp [hne]
        simp only [↓reduceIte, hcon]; ext x; simp [or_left_comm]
      · dsimp only [Function.comp_def, assignCubeOn]
        have hcon := assignCubeOn_congr (a := fun u => if u = v then false else a u) (b := a)
          (vs := vs) fun u hu => by have hne : u ≠ v := fun he => hv_not (he ▸ hu); simp [hne]
        simp only [↓reduceIte, hcon]; ext x; simp [or_left_comm]

private theorem expandCubeSets_mem_and_nodup {n : Nat} :
    ∀ (vs : List (Fin n)), vs.Nodup → ∀ (S : Finset (Fin (2 * n))),
      (∀ v ∈ vs, pcrVar v true ∉ S ∧ pcrVar v false ∉ S) →
      (expandCubeSets vs S).Nodup ∧ ∀ T ∈ expandCubeSets vs S, S ⊆ T
  | [], _, S, _ => ⟨List.nodup_singleton S, fun T hT => by
      rcases List.mem_singleton.mp hT with rfl; exact Finset.Subset.refl T⟩
  | v :: vs, hnd, S, hdisj => by
      obtain ⟨hv_not, hnd_vs⟩ := List.nodup_cons.mp hnd
      have hne_tf : pcrVar v true ≠ pcrVar v false := by
        intro h; have hv := congrArg Fin.val h; simp [pcrVar] at hv
      have hpcr_ne : ∀ u ∈ vs, ∀ b₁ b₂ : Bool, pcrVar u b₁ ≠ pcrVar v b₂ := by
        intro u hu b₁ b₂ h; have hv := congrArg Fin.val h
        have huv : u = v := Fin.ext (by cases b₁ <;> cases b₂ <;> simp [pcrVar] at hv <;> omega)
        exact hv_not (huv ▸ hu)
      have hdisjL : ∀ u ∈ vs, pcrVar u true ∉ insert (pcrVar v true) S ∧
          pcrVar u false ∉ insert (pcrVar v true) S := fun u hu => by
        simp [Finset.mem_insert, hpcr_ne u hu true true, hpcr_ne u hu false true,
          (hdisj u (List.mem_cons_of_mem v hu)).1, (hdisj u (List.mem_cons_of_mem v hu)).2]
      have hdisjR : ∀ u ∈ vs, pcrVar u true ∉ insert (pcrVar v false) S ∧
          pcrVar u false ∉ insert (pcrVar v false) S := fun u hu => by
        simp [Finset.mem_insert, hpcr_ne u hu true false, hpcr_ne u hu false false,
          (hdisj u (List.mem_cons_of_mem v hu)).1, (hdisj u (List.mem_cons_of_mem v hu)).2]
      obtain ⟨hndL, hsubL⟩ := expandCubeSets_mem_and_nodup vs hnd_vs _ hdisjL
      obtain ⟨hndR, hsubR⟩ := expandCubeSets_mem_and_nodup vs hnd_vs _ hdisjR
      have hnot_vtrue_R : ∀ T ∈ expandCubeSets vs (insert (pcrVar v false) S),
          pcrVar v true ∉ T := by
        intro T hT hmem
        rw [expandCubeSets_eq_map vs hnd_vs] at hT
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hT
        rcases Finset.mem_union.mp hmem with hS | hcube
        · rcases Finset.mem_insert.mp hS with heq | hS0
          · exact hne_tf heq
          · exact (hdisj v List.mem_cons_self).1 hS0
        · have hnot : ∀ ws : List (Fin n), v ∉ ws → pcrVar v true ∉ assignCubeOn a ws := by
            intro ws hvw; induction ws with
            | nil => simp [assignCubeOn]
            | cons w wr ihw =>
                have hvw' : v ≠ w ∧ v ∉ wr := by simpa [List.mem_cons] using hvw
                simp only [assignCubeOn, Finset.mem_insert, not_or]
                refine ⟨fun he => ?_, ihw hvw'.2⟩
                have hwv : w = v := Fin.ext (by
                  have hv2 := congrArg Fin.val he; cases haw : a w <;> simp [pcrVar, haw] at hv2 <;> omega)
                exact hvw'.1 hwv.symm
          exact hnot vs hv_not hcube
      refine ⟨List.nodup_append.mpr ⟨hndL, hndR, fun T hTL U hUR heq => ?_⟩, fun T hT => ?_⟩
      · exact hnot_vtrue_R T (heq ▸ hUR) (hsubL T hTL (Finset.mem_insert_self _ _))
      · rcases List.mem_append.mp hT with hL | hR
        · exact Finset.Subset.trans (Finset.subset_insert _ _) (hsubL T hL)
        · exact Finset.Subset.trans (Finset.subset_insert _ _) (hsubR T hR)

private def clauseTwinSet {n : Nat} (c : Clause n) : Finset (Fin (2 * n)) :=
  (c.map fun l => pcrVar l.var (!l.sign)).toFinset

private theorem pcrClauseMonoW_eq_singleMonoPolyW {n : Nat} (c : Clause n) :
    pcrClauseMonoW (encodeClauseW c) = singleMonoPolyW (clauseTwinSet c) := by
  dsimp only [pcrClauseMonoW, singleMonoPolyW, encodeClauseW, encodePairList]
  rw [pairListStateFoldl_encode]
  have hgen : ∀ (ls : Clause n) (S₀ : Finset (Fin (2 * n))),
      (ls.map encodeLitW).foldl
        (fun st litW => insertVarMonoW (PNP.AlgebraicF2PolyWordCore.pcrLitVarW litW) st)
        (encodeF2Mono S₀) = encodeF2Mono (S₀ ∪ clauseTwinSet ls) := by
    intro ls
    induction ls with
    | nil => intro S₀; simp [clauseTwinSet]
    | cons l rest ih =>
        intro S₀
        have hpcr : PNP.AlgebraicF2PolyWordCore.pcrLitVarW (encodeLitW l) =
            unary (pcrVar l.var (!l.sign)).val := by
          dsimp only [PNP.AlgebraicF2PolyWordCore.pcrLitVarW, encodeLitW]
          rw [fstWord_pairWord, sndWord_pairWord, unaryAddW_eq]
          cases l.sign <;> simp [pcrVar, unary, List.replicate_succ] <;> omega
        simp only [List.map_cons, List.foldl_cons, hpcr, insertVarMonoW_encodeF2Mono, ih]
        congr 1; ext x; simp [clauseTwinSet, or_left_comm]
  have h0 : ([] : BWord) = encodeF2Mono (∅ : Finset (Fin (2 * n))) := by
    simp [encodeF2Mono, encodePairList]
  rw [h0, hgen c ∅, Finset.empty_union]

private theorem clauseTwinSet_subset_of_eval_false {n : Nat} {c : Clause n} {a : Assignment n}
    (hf : c.eval a = false) :
    clauseTwinSet c ⊆ assignCubeOn a (List.finRange n) := by
  have hmem_cube : ∀ v : Fin n, pcrVar v (a v) ∈ assignCubeOn a (List.finRange n) := by
    intro v
    have hgen : ∀ vs : List (Fin n), v ∈ vs → pcrVar v (a v) ∈ assignCubeOn a vs := by
      intro vs hv
      induction vs with
      | nil => nomatch hv
      | cons u rest ih =>
          rcases List.mem_cons.mp hv with rfl | hr
          · simp [assignCubeOn]
          · simp [assignCubeOn, ih hr]
    exact hgen _ (List.mem_finRange v)
  intro x hx
  simp only [clauseTwinSet, List.mem_toFinset, List.mem_map] at hx
  obtain ⟨l, hl_mem, rfl⟩ := hx
  have hl_f : l.eval a = false := by
    rw [Bool.eq_false_iff]; intro ht
    exact absurd ((Clause.eval_eq_true_iff c a).mpr ⟨l, hl_mem, ht⟩) (by simp [hf])
  have hav : a l.var = !l.sign := by
    dsimp only [Lit.eval] at hl_f
    cases ha : a l.var <;> cases hs : l.sign <;> simp [ha, hs] at hl_f ⊢
  rw [← hav]
  exact hmem_cube l.var

private theorem trace_expandAllClauses {n : Nat} :
    ∀ (cs : CNF n) (xs : List (Bool × BWord)),
      ValidSignedItems n xs →
      WPCZWordTrace n
        (encSignedItems ((cs.map fun c => (true, pcrClauseMonoW (encodeClauseW c))) ++ xs))
        (encSignedItems
          ((cs.flatMap fun c =>
            (expandCubeSets (List.finRange n) (clauseTwinSet c)).map
              fun T => (true, singleMonoPolyW T)) ++ xs))
  | [], xs, hv_xs => .refl (checkWPCZStateW_encSignedItems hv_xs)
  | c :: rest, xs, hv_xs => by
      let restIn := rest.map fun d => (true, pcrClauseMonoW (encodeClauseW d))
      have hv_restIn : ValidSignedItems n (restIn ++ xs) := fun p hp => by
        rcases List.mem_append.mp hp with h1 | h2
        · obtain ⟨d, _, rfl⟩ := List.mem_map.mp h1; exact (pcrClauseMonoW_spec d).1
        · exact hv_xs p h2
      rw [List.map_cons, List.cons_append, pcrClauseMonoW_eq_singleMonoPolyW c]
      have tr_c := trace_expandCubeSets true (List.finRange n) (clauseTwinSet c)
        (restIn ++ xs) hv_restIn
      let outC := (expandCubeSets (List.finRange n) (clauseTwinSet c)).map
        fun T => (true, singleMonoPolyW T)
      have hv_outC : ValidSignedItems n outC := expandCubeSets_valid true _ _
      have hp1 : (outC ++ (restIn ++ xs)).Perm (restIn ++ (outC ++ xs)) :=
        perm_by_count fun _ => by simp only [List.count_append]; omega
      have hv1 : ValidSignedItems n (outC ++ (restIn ++ xs)) := fun p hp => by
        rcases List.mem_append.mp hp with h1 | h2
        · exact hv_outC p h1
        · exact hv_restIn p h2
      have tr_p1 := trace_perm hp1 hv1
      have hv_tail : ValidSignedItems n (outC ++ xs) := fun p hp => by
        rcases List.mem_append.mp hp with h1 | h2
        · exact hv_outC p h1
        · exact hv_xs p h2
      have tr_rest := trace_expandAllClauses rest (outC ++ xs) hv_tail
      let outRest := rest.flatMap fun d =>
        (expandCubeSets (List.finRange n) (clauseTwinSet d)).map
          fun T => (true, singleMonoPolyW T)
      have hv_outRest : ValidSignedItems n outRest := fun p hp => by
        obtain ⟨d, _, hm⟩ := List.mem_flatMap.mp hp
        exact expandCubeSets_valid true _ _ p hm
      have hp2 : (outRest ++ (outC ++ xs)).Perm ((outC ++ outRest) ++ xs) :=
        perm_by_count fun _ => by simp only [List.count_append]; omega
      have hv2 : ValidSignedItems n (outRest ++ (outC ++ xs)) := fun p hp => by
        rcases List.mem_append.mp hp with h1 | h2
        · exact hv_outRest p h1
        · exact hv_tail p h2
      have tr_p2 := trace_perm hp2 hv2
      simpa [List.flatMap_cons, outC, outRest, List.append_assoc] using
        wpczWordTrace_trans tr_c (wpczWordTrace_trans tr_p1 (wpczWordTrace_trans tr_rest tr_p2))

private theorem checkWPCZF2StepsW_complete_unsat {n : Nat} (cnf : CNF n)
    (hunsat : cnf.Unsatisfiable) :
    ∃ stepsW : BWord, checkWPCZF2StepsW (unary n) (encodeCNFW cnf) stepsW = true := by
  let initItems : List (Bool × BWord) := cnf.map fun c => (true, pcrClauseMonoW (encodeClauseW c))
  have hinit_eq : initWPCZStateW (encodeCNFW cnf) = encSignedItems initItems := by
    dsimp only [initWPCZStateW, encodeCNFW, encSignedItems, initItems]
    rw [pairListMapW_encode, List.map_map, List.map_map]; rfl
  have tr_pos := trace_expandAllClauses cnf [] (fun _ h => nomatch h)
  simp only [List.append_nil] at tr_pos
  let posPool : List (Bool × BWord) := cnf.flatMap fun c =>
    (expandCubeSets (List.finRange n) (clauseTwinSet c)).map fun T => (true, singleMonoPolyW T)
  have hv_posPool : ValidSignedItems n posPool := fun p hp => by
    obtain ⟨c, _, hm⟩ := List.mem_flatMap.mp hp; exact expandCubeSets_valid true _ _ p hm
  let oneMonoW : BWord := singleMonoPolyW (∅ : Finset (Fin (2 * n)))
  have hone_eq : oneMonoW = encodePairList [[]] := by
    simp [oneMonoW, singleMonoPolyW, encodeF2Mono, encodePairList]
  have tr_intro := trace_introCancelPair oneMonoW posPool
    (checkPolyW_singleMonoPolyW (∅ : Finset (Fin (2 * n)))) hv_posPool
  have hv_after_intro : ValidSignedItems n
      ((true, oneMonoW) :: (false, oneMonoW) :: posPool) := fun p hp => by
    rcases List.mem_cons.mp hp with rfl | h1
    · exact checkPolyW_singleMonoPolyW (∅ : Finset (Fin (2 * n)))
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact checkPolyW_singleMonoPolyW (∅ : Finset (Fin (2 * n)))
      · exact hv_posPool p h2
  have tr_sw := trace_swapHead (true, oneMonoW) (false, oneMonoW)
    posPool hv_after_intro
  have hv_tail_one : ValidSignedItems n ((true, oneMonoW) :: posPool) := fun p hp => by
    rcases List.mem_cons.mp hp with rfl | hr
    · exact checkPolyW_singleMonoPolyW (∅ : Finset (Fin (2 * n)))
    · exact hv_posPool p hr
  have tr_neg := trace_expandCubeSets false (List.finRange n) ∅
    ((true, oneMonoW) :: posPool) hv_tail_one
  let negSets := expandCubeSets (List.finRange n) (∅ : Finset (Fin (2 * n)))
  have hneg_nd : negSets.Nodup :=
    (expandCubeSets_mem_and_nodup (List.finRange n) (List.nodup_finRange n) ∅
      fun _ _ => by simp).1
  have hsingle_inj : ∀ {A B : Finset (Fin (2 * n))},
      singleMonoPolyW A = singleMonoPolyW B → A = B := by
    intro A B h
    have hd : decodeF2MonoSet (2 * n) (encodeF2Mono A) =
        decodeF2MonoSet (2 * n) (encodeF2Mono B) := by
      have h1 : fstWord (singleMonoPolyW A) = fstWord (singleMonoPolyW B) := congrArg fstWord h
      dsimp only [singleMonoPolyW, encodePairList] at h1
      rw [fstWord_pairWord, fstWord_pairWord] at h1; rw [h1]
    simpa using hd
  have hcover : ∀ T ∈ negSets, (true, singleMonoPolyW T) ∈ posPool := by
    intro T hT
    dsimp only [negSets] at hT
    rw [expandCubeSets_eq_map (List.finRange n) (List.nodup_finRange n) ∅] at hT
    obtain ⟨a, ha_mem, rfl⟩ := List.mem_map.mp hT
    rw [Finset.empty_union]
    have ha_f : cnf.eval a = false := hunsat a
    have hex_c : ∃ c ∈ cnf, c.eval a = false := by
      by_contra hnone; push Not at hnone
      have ht : cnf.eval a = true := (CNF.eval_eq_true_iff cnf a).mpr fun c hc =>
        Bool.eq_true_of_not_eq_false (hnone c hc)
      rw [ha_f] at ht; cases ht
    obtain ⟨c, hc_mem, hc_f⟩ := hex_c
    have hsub := clauseTwinSet_subset_of_eval_false hc_f
    have hunion : clauseTwinSet c ∪ assignCubeOn a (List.finRange n) =
        assignCubeOn a (List.finRange n) := Finset.union_eq_right.mpr hsub
    refine List.mem_flatMap.mpr ⟨c, hc_mem, List.mem_map.mpr ⟨assignCubeOn a (List.finRange n), ?_, rfl⟩⟩
    rw [expandCubeSets_eq_map (List.finRange n) (List.nodup_finRange n), ← hunion]
    exact List.mem_map.mpr ⟨a, ha_mem, rfl⟩
  have hcancel : ∀ (ns : List (Finset (Fin (2 * n)))) (pool : List (Bool × BWord)),
      ns.Nodup → ValidSignedItems n pool → (∀ p ∈ pool, p.1 = true) →
      (∀ T ∈ ns, (true, singleMonoPolyW T) ∈ pool) →
      ∃ remPool : List (Bool × BWord),
        ValidSignedItems n remPool ∧ (∀ p ∈ remPool, p.1 = true) ∧
        WPCZWordTrace n
          (encSignedItems (((ns.map fun T => (false, singleMonoPolyW T))) ++
            ((true, oneMonoW) :: pool)))
          (encSignedItems ((true, oneMonoW) :: remPool)) := by
    intro ns; induction ns with
    | nil => intro pool _ hv hp _; exact ⟨pool, hv, hp, .refl (checkWPCZStateW_encSignedItems
        fun q hq => by rcases List.mem_cons.mp hq with rfl | hr
                       · exact checkPolyW_singleMonoPolyW (∅ : Finset (Fin (2 * n)))
                       · exact hv q hr)⟩
    | cons T rest ih =>
        intro pool hnd hv hpos hcov
        obtain ⟨hT_not, hnd_r⟩ := List.nodup_cons.mp hnd
        obtain ⟨l₁, l₂, hpool_eq⟩ := List.append_of_mem (hcov T List.mem_cons_self)
        subst hpool_eq
        let pool' := l₁ ++ l₂
        have hv' : ValidSignedItems n pool' := fun p hp =>
          hv p (by rcases List.mem_append.mp hp with h1 | h2
                   · exact List.mem_append_left _ h1
                   · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2))
        have hpos' : ∀ p ∈ pool', p.1 = true := fun p hp =>
          hpos p (by rcases List.mem_append.mp hp with h1 | h2
                     · exact List.mem_append_left _ h1
                     · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2))
        have hcov' : ∀ U ∈ rest, (true, singleMonoPolyW U) ∈ pool' := by
          intro U hU
          have hm := hcov U (List.mem_cons_of_mem T hU)
          rcases List.mem_append.mp hm with h1 | h2
          · exact List.mem_append_left _ h1
          · rcases List.mem_cons.mp h2 with heq | h3
            · injection heq with _ hpeq
              exact absurd (hsingle_inj hpeq) (fun hUT => hT_not (hUT ▸ hU))
            · exact List.mem_append_right _ h3
        let tailRest := (rest.map fun U => (false, singleMonoPolyW U)) ++
          ((true, oneMonoW) :: pool')
        have hv_tailRest : ValidSignedItems n tailRest := fun p hp => by
          rcases List.mem_append.mp hp with h1 | h2
          · obtain ⟨U, _, rfl⟩ := List.mem_map.mp h1; exact checkPolyW_singleMonoPolyW U
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact checkPolyW_singleMonoPolyW (∅ : Finset (Fin (2 * n)))
            · exact hv' p h3
        have hp_front :
            (((T :: rest).map fun U => (false, singleMonoPolyW U)) ++
              ((true, oneMonoW) :: (l₁ ++ (true, singleMonoPolyW T) :: l₂))).Perm
            ((true, singleMonoPolyW T) :: (false, singleMonoPolyW T) :: tailRest) :=
          perm_by_count fun _ => by
            simp only [tailRest, pool', List.map_cons, List.cons_append, List.append_assoc,
              List.count_append, List.count_cons]; omega
        have hv_all : ValidSignedItems n
            (((T :: rest).map fun U => (false, singleMonoPolyW U)) ++
              ((true, oneMonoW) :: (l₁ ++ (true, singleMonoPolyW T) :: l₂))) := fun p hp => by
          rcases List.mem_append.mp hp with h1 | h2
          · obtain ⟨U, _, rfl⟩ := List.mem_map.mp h1; exact checkPolyW_singleMonoPolyW U
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact checkPolyW_singleMonoPolyW (∅ : Finset (Fin (2 * n)))
            · exact hv p h3
        have tr_p := trace_perm hp_front hv_all
        have hv_pair : ValidSignedItems n
            ((true, singleMonoPolyW T) :: (false, singleMonoPolyW T) :: tailRest) := fun p hp => by
          rcases List.mem_cons.mp hp with rfl | h1
          · exact checkPolyW_singleMonoPolyW T
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact checkPolyW_singleMonoPolyW T
            · exact hv_tailRest p h2
        have tr_el := trace_elimCancelPair (singleMonoPolyW T) (singleMonoPolyW T) tailRest rfl hv_pair
        obtain ⟨remPool, hv_rem, hpos_rem, tr_ih⟩ := ih pool' hnd_r hv' hpos' hcov'
        exact ⟨remPool, hv_rem, hpos_rem,
          wpczWordTrace_trans tr_p (wpczWordTrace_trans tr_el tr_ih)⟩
  obtain ⟨remPool, hv_rem, hpos_rem, tr_can⟩ := hcancel negSets posPool hneg_nd hv_posPool
    (fun p hp => by
      obtain ⟨c, _, hm⟩ := List.mem_flatMap.mp hp
      obtain ⟨T, _, rfl⟩ := List.mem_map.mp hm; rfl) hcover
  have tr_all : WPCZWordTrace n (initWPCZStateW (encodeCNFW cnf))
      (encSignedItems ((true, oneMonoW) :: remPool)) := by
    rw [hinit_eq]
    exact wpczWordTrace_trans tr_pos
      (wpczWordTrace_trans tr_intro
        (wpczWordTrace_trans tr_sw (wpczWordTrace_trans tr_neg tr_can)))
  obtain ⟨steps, hfold⟩ := wpczWordTrace_to_steps tr_all
  refine ⟨encodePairList steps, ?_⟩
  dsimp only [checkWPCZF2StepsW]
  rw [decodePairList_encode, pairListStateFoldl_encode, hfold]
  have hne : (encSignedItems ((true, oneMonoW) :: remPool)).isEmpty = false :=
    encSignedItems_isEmpty_false
  have hhd_f : fstWord (fstWord (encSignedItems ((true, oneMonoW) :: remPool))) = [true] := by
    rw [encSignedItems_cons, fstWord_pairWord, fstWord_pairWord]
  have hhd_s : sndWord (fstWord (encSignedItems ((true, oneMonoW) :: remPool))) =
      encodePairList [[]] := by
    rw [encSignedItems_cons, fstWord_pairWord, sndWord_pairWord, hone_eq]
  have hone := algVerif_checkPolyW_one (2 * n)
  have heq1 : f2PolyEqW (encodePairList [[]]) (encodePairList [[]]) = true :=
    (f2PolyEqW_iff hone.1 hone.1).mpr rfl
  have htl : sndWord (encSignedItems ((true, oneMonoW) :: remPool)) =
      encSignedItems remPool := by
    rw [encSignedItems_cons, sndWord_pairWord]
  have hall_pos : allItemsPosW (encSignedItems remPool) = true := by
    dsimp only [encSignedItems]
    refine (allItemsPosW_encode_iff _).mpr fun itW hit => ?_
    obtain ⟨⟨b, qW⟩, hq_mem, rfl⟩ := List.mem_map.mp hit
    rw [fstWord_pairWord, hpos_rem (b, qW) hq_mem]
  simp [hne, hhd_f, hhd_s, heq1, htl, hall_pos]

/-- Formula-level completeness of `checkWPCZF2ProofWord` on all unsatisfiable formula words. -/
theorem checkWPCZF2ProofWord_complete {x : BWord} (hx : unSatWord x = true) :
    ∃ pf : BWord, checkWPCZF2ProofWord x pf = true := by
  by_cases hcan : isAlgCanonCNFW x = true
  · obtain ⟨n, cnf, hx_eq, hnW, hcnfW⟩ := isAlgCanonCNFW_sound hcan
    rw [hx_eq, OptimalProofSystems.unSatWord_encodeFormula] at hx
    have hunsat : cnf.Unsatisfiable := fun α =>
      Bool.eq_false_iff.mpr fun hα => by
        have hs : FiniteSearch.sat cnf.toFormula = true :=
          (FiniteSearch.sat_iff_satisfiable _).mpr
            ⟨α, (PigeonholeTreeResolution.CNF.eval_toFormula cnf α).trans hα⟩
        rw [hs] at hx; simp at hx
    obtain ⟨stepsW, hsteps⟩ := checkWPCZF2StepsW_complete_unsat cnf hunsat
    refine ⟨pairWord [false] stepsW, ?_⟩
    dsimp only [checkWPCZF2ProofWord]
    simp [hcan, fstWord_pairWord, sndWord_pairWord, hnW, hcnfW, hsteps]
  · have hcan_f : isAlgCanonCNFW x = false := Bool.eq_false_iff.mpr hcan
    rcases hdec : decodeFormula x with _ | ⟨n, φ⟩
    · rw [OptimalProofSystems.unSatWord_eq_false_of_malformed hdec] at hx; simp at hx
    · have hx_eq := SATCertificate.decodeFormula_sound hdec
      have hco : coSatWord (encodeFormula φ) = true := by
        rw [← OptimalProofSystems.unSatWord_eq_coSatWord_of_encodeFormula, ← hx_eq]; exact hx
      obtain ⟨dagPf, hdag_ev⟩ := dagResVerifier.complete (encodeFormula φ) hco
      have hdag_acc : dagResVerifier.accepts (encodeFormula φ) dagPf = true :=
        (ClockedVerifierFor.accepts_eq_true_iff dagResVerifier _ _).mpr hdag_ev
      have hdag_chk := (dagResVerifier_accepts_formula_iff φ dagPf).mp hdag_acc
      refine ⟨pairWord [true] dagPf, ?_⟩
      dsimp only [checkWPCZF2ProofWord]
      simp only [hcan_f, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord,
        beq_self_eq_true, Bool.true_and, isWellFormedFormulaW_eq, hdec, Option.isSome_some]
      rwa [hx_eq]

private theorem core_packCheckWPCZF2ProofWord :
    CorePolyTimeFn (fun z =>
      [match unpackPairProof z with
       | none => false
       | some p => checkWPCZF2ProofWord p.1 p.2]) :=
  (core_ite (core_unpackPair_ok core_id)
    (core_comp core_checkWPCZF2ProofWord
      (core_pair (core_unpackPair_fst core_id) (core_unpackPair_snd core_id)))
    (core_const [false])).of_eq fun z => by
    cases unpackPairProof z with
    | none => simp
    | some p => simp [fstWord_pairWord, sndWord_pairWord]

/-- Clocked Cook–Reckhow proof system for twin-variable `wPC_{F_2, Z}` (`wpcZF2System`). -/
noncomputable def wpcZF2System : CookReckhowSystem :=
  let hP := corePolyTimeFn_bool_to_inP core_packCheckWPCZF2ProofWord
  { prog := hP.choose
    c := hP.choose_spec.choose
    k := hP.choose_spec.choose_spec.choose
    total := fun z => ⟨_, hP.choose_spec.choose_spec.choose_spec z⟩
    sound := fun x pf hacc => by
      have hev := hP.choose_spec.choose_spec.choose_spec (pairProof x pf)
      dsimp only at hev; rw [unpackPairProof_pairProof] at hev; rw [hev] at hacc
      exact checkWPCZF2ProofWord_sound (Option.some.inj hacc)
    complete := fun x hx => by
      obtain ⟨pf, hpf⟩ := checkWPCZF2ProofWord_complete hx
      refine ⟨pf, ?_⟩
      have hev := hP.choose_spec.choose_spec.choose_spec (pairProof x pf)
      dsimp only at hev; rw [unpackPairProof_pairProof] at hev; dsimp only at hev
      rw [hpf] at hev; exact hev }

private theorem wpcZF2System_accepts_iff (x pf : BWord) :
    wpcZF2System.accepts x pf = true ↔ checkWPCZF2ProofWord x pf = true := by
  rw [ClockedVerifierFor.accepts_eq_true_iff]
  dsimp only [wpcZF2System]
  have hev := (corePolyTimeFn_bool_to_inP core_packCheckWPCZF2ProofWord).choose_spec.choose_spec.choose_spec
    (pairProof x pf)
  dsimp only at hev; rw [unpackPairProof_pairProof] at hev; rw [hev, Option.some.injEq]

/-- Clocked `BinaryMachine` `CookReckhowVerifier` (`ClockedVerifierFor coSatWord`) for
twin-variable `wPC_{F_2, Z}` (`wpcZF2Verifier`). -/
noncomputable def wpcZF2Verifier : CookReckhowVerifier :=
  systemToVerifier wpcZF2System

/-- On any well-formed formula `encodeFormula φ`, `wpcZF2Verifier.accepts` agrees identically with
`checkWPCZF2ProofWord`. -/
theorem wpcZF2Verifier_accepts_formula_iff {n : Nat} (φ : Formula n) (pf : BWord) :
    wpcZF2Verifier.accepts (encodeFormula φ) pf = true ↔
      checkWPCZF2ProofWord (encodeFormula φ) pf = true := by
  rw [wpcZF2Verifier, OptimalProofSystems.systemToVerifier_accepts,
    SATCertificate.decodeFormula_encodeFormula]
  simp only [Option.isSome_some, Bool.not_true, Bool.false_or]
  exact wpcZF2System_accepts_iff (encodeFormula φ) pf

/-- Canonical CNF soundness of `wpcZF2Verifier`: any proof word `pf` accepted on
`encodeFormula cnf.toFormula` compiles constructively to a pure-`IsSplitOnly`
`π : WPCZProofOf (H_twin (ZMod 2) n) (twinEncodeCNF (ZMod 2) cnf) ⟨1, 1⟩` of linear step size
`≤ 5 * pf.length + 3 * cnf.length + 1`. -/
theorem wpcZF2Verifier_accepts_cnf_sound_wpcZ {n : Nat} {cnf : CNF n} {pf : BWord}
    (h : wpcZF2Verifier.accepts (encodeFormula cnf.toFormula) pf = true) :
    ∃ π : WPCZProofOf (H_twin (ZMod 2) n) (twinEncodeCNF (ZMod 2) cnf) ⟨1, 1⟩,
      π.deriv.IsSplitOnly ∧ π.size ≤ 5 * pf.length + 3 * cnf.length + 1 := by
  rw [wpcZF2Verifier_accepts_formula_iff] at h
  dsimp only [checkWPCZF2ProofWord] at h
  simp only [isAlgCanonCNFW_encodeCanonical, ↓reduceIte, parseCanonCNFW_encode,
    fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true] at h
  obtain ⟨π, hsp, hsz⟩ := checkWPCZF2StepsW_sound_wpcZ cnf h.2
  have hsnd := sndWord_length_le pf
  exact ⟨π, hsp, by omega⟩

end PNP.BBL23WeightedPCCookReckhowVerifier


