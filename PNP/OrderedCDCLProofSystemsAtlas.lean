/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OrderedDecisionCDCLCore
import PNP.HalfOrderedResSimulationCore
import PNP.OrderedCDCLWidthAndSepCore
import PNP.CDCLRestartsEquivDAGRes
import PNP.CDCLWidthAndRestartsAtlas
import PNP.HeytingFPBinaryBridge
import PNP.OrderedResVsTreeResIncomparability
import PNP.AtseriasDalmauWidthDuality
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis
/-!
# Ordered-Decision CDCL Equivalence, Width Breakdown, & Proof-System Atlas (`MPR '19/'22` §§4–6)
Completes Mull, Pang, and Razborov (*On CDCL-Based Proof Systems with the Ordered Decision Strategy*,
`arXiv:1909.04135`, `doi:10.48550/arXiv.1909.04135`; *SAT 2020*, `doi:10.1007/978-3-030-51825-7_12`;
*SIAM J. Comput.* 2022, `doi:10.1137/20m1362528`): §4.1 `CDCL(π-D) =_p CDCL(π-D, FIRST-L) =_p π-P₀`;
§4.2/§2.14–2.17 `π-P₀ + weaken =_p GeneralRes =_p CDCL`; §5 `IsKRobust`, width LB, `Ind_m[⊕r]` (`[MPR-E4]`),
`WIDTH-(1-ε)n` separation; §6 `OrderedRes ⊊_p GeneralRes`, `TreeRes ⋈_p OrderedRes`, `[MPR-E1..E4]`, barriers.
-/
namespace PNP.OrderedCDCLProofSystemsAtlas
open PNP.FiniteSearch PNP.DAGResolutionWidthSize PNP.CDCLAssertingLearningCore
open PNP.RegularResAndROBP (dagStepResolvedVars dagResolvedVarsRun)
open PNP.SubResolutionHierarchyCore PNP.OrderedDecisionCDCLCore PNP.HalfOrderedResSimulationCore
open PNP.OrderedCDCLWidthAndSepCore PNP.CDCLRestartsEquivDAGRes
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BussFregePHP (PSimulates cnfSize cnfSize_le cnfSize_append)
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem dagResSystem)
open PNP.OptimalProofSystems (unSatWord)
open PNP.HeytingFPBinaryBridge (BMPolyTimeFn)
open PNP.AtseriasDalmauWidthDuality (HasNarrowWidthRefutation)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
private abbrev bAnd := @Bool.and_eq_true
private abbrev bOr := @Bool.or_eq_true
private abbrev bNeT := @Bool.not_eq_true'
private abbrev bFI := @Bool.false_eq_true
private abbrev dEqT := @decide_eq_true_eq
private abbrev dEqF := @decide_eq_false_iff_not
private abbrev gAppL := @List.getElem?_append_left
private abbrev gAppR := @List.getElem?_append_right
private abbrev gSome := @List.getElem?_eq_some_iff
private abbrev gEl := @List.getElem?_eq_getElem
private abbrev lLenA := @List.length_append
private abbrev lLenC := @List.length_cons
private abbrev lLenN := @List.length_nil
private abbrev lLenS := @List.length_singleton
private abbrev lMemA := @List.mem_append
private abbrev lMemAL := @List.mem_append_left
private abbrev lMemAR := @List.mem_append_right
private abbrev lMemF := @List.mem_filter
private abbrev lMemFM := @List.mem_filterMap
private abbrev lMemM := @List.mem_map
private abbrev lMemC := @List.mem_cons
private abbrev lMemS := @List.mem_singleton
private abbrev lNdS := @List.nodup_singleton
private abbrev lNdC := @List.nodup_cons
private abbrev lMemGEI := @List.mem_iff_getElem
private abbrev mCons := @List.mem_cons_of_mem
private abbrev mSelf := @List.mem_cons_self
private abbrev lMemGE := @List.mem_of_getElem?
private abbrev lAll := @List.all_eq_true
private abbrev lAny := @List.any_eq_true
private abbrev oInj := @Option.some.inj
private abbrev dAppL := @getD_append_left'
private abbrev dAppR := @getD_append_right'
private abbrev lMemD := @mem_dedupLits
private abbrev piMinI := @isPiSmallestUnassigned_iff
private abbrev pPref := @piP0Exec_getElem?_prefix
private abbrev csI := @clauseSetEq_iff
private abbrev iTautF := @isTautology_false_iff
private theorem taNone {n : Nat} {t : List (TrailEntry n)} {v : Fin n} (h : trailHasVar t v = false) :
    trailAssign t v = none := trailAssign_none_of_not_hasVar h
private theorem exSwap {n : Nat} {cL cR : Clause n} {piv : Fin n} {out : Clause n} (a : Bool) :
    (if a then exactResValid cL cR piv out else exactResValid cR cL piv out) = true ↔ ⟨piv, a⟩ ∈ cL ∧
    ⟨piv, !a⟩ ∈ cR ∧ ∀ lt : Lit n, lt ∈ out ↔ (lt ≠ ⟨piv, a⟩ ∧ lt ∈ cL) ∨ (lt ≠ ⟨piv, !a⟩ ∧ lt ∈ cR) := by
  cases a
  · simp only [bFI, ↓reduceIte, exactResValid_iff, Bool.not_false]
    exact ⟨fun ⟨h1, h2, hm⟩ => ⟨h2, h1, fun lt => (hm lt).trans or_comm⟩,
      fun ⟨h1, h2, hm⟩ => ⟨h2, h1, fun lt => (hm lt).trans or_comm⟩⟩
  · simp only [↓reduceIte, exactResValid_iff, Bool.not_true]
private theorem gHere {α : Type} (xs : List α) (x : α) : getElem? (xs ++ [x]) xs.length = some x := by
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
/-! ## Section 1: `Theorem 4.1` (`CDCL(π-D) =_p CDCL(π-D, FIRST-L) =_p π-P₀`) -/
private theorem clauseSetEq_refl {n : Nat} (c : Clause n) : clauseSetEq c c = true := csI.mpr fun _ => Iff.rfl
private theorem clauseSetEq_dedupLits {n : Nat} (c : Clause n) : clauseSetEq (dedupLits c) c = true :=
  clauseSetEq_iff.mpr fun _ => lMemD
private theorem litMap_trailHasVar_eq {n : Nat} :
    ∀ {t₁ t₂ : List (TrailEntry n)}, t₁.map TrailEntry.entryLit = t₂.map TrailEntry.entryLit →
      ∀ v : Fin n, trailHasVar t₁ v = trailHasVar t₂ v
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | _ :: r1, _ :: r2, h, v => by
      simp only [List.map_cons, List.cons.injEq] at h
      have ih := litMap_trailHasVar_eq h.2 v; rw [trailHasVar, List.any_cons, trailHasVar, List.any_cons, h.1]
      rw [← trailHasVar, ← trailHasVar, ih]
private theorem litMap_trailAssign_eq {n : Nat} :
    ∀ {t₁ t₂ : List (TrailEntry n)}, t₁.map TrailEntry.entryLit = t₂.map TrailEntry.entryLit →
      trailAssign t₁ = trailAssign t₂
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | _ :: r1, _ :: r2, h => by
      simp only [List.map_cons, List.cons.injEq] at h; have ihr := litMap_trailAssign_eq h.2; funext v
      simp only [trailAssign, ihr, h.1]
private theorem clauseSetEq_trailHasPivotBefore {n : Nat} :
    ∀ {t₁ t₂ : List (TrailEntry n)}, t₁.map TrailEntry.entryLit = t₂.map TrailEntry.entryLit →
      ∀ {c₁ c₂ : Clause n}, clauseSetEq c₁ c₂ = true → ∀ piv a,
        trailHasPivotBefore t₁ c₁ piv a = trailHasPivotBefore t₂ c₂ piv a
  | [], [], _, _, _, _, _, _ => rfl
  | [], _ :: _, h, _, _, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _, _, _ => by simp at h
  | e1 :: r1, e2 :: r2, hl, c₁, c₂, hc, piv, a => by
      have heq := clauseSetEq_iff.mp hc; simp only [List.map_cons, List.cons.injEq] at hl
      have hev : e1.entryLit.var = e2.entryLit.var := congrArg Lit.var hl.1
      have hes : e1.entryLit.sign = e2.entryLit.sign := congrArg Lit.sign hl.1; dsimp only [trailHasPivotBefore]
      rw [hev]; cases hpk : e2.entryLit.var == piv with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact clauseSetEq_trailHasPivotBefore hl.2 hc piv a
      | true =>
          simp only [↓reduceIte, hes]; congr 1; apply Bool.eq_iff_iff.mpr
          simp only [lAll, Bool.or_eq_true, dEqT]; constructor <;> intro hall lt hmem
          · rcases hall lt ((heq lt).mpr hmem) with hp | hv
            · exact Or.inl hp
            · exact Or.inr ((litMap_trailHasVar_eq hl.2 lt.var) ▸ hv)
          · rcases hall lt ((heq lt).mp hmem) with hp | hv
            · exact Or.inl hp
            · exact Or.inr ((litMap_trailHasVar_eq hl.2 lt.var).symm ▸ hv)
private theorem clauseSetEq_clauseIsUnitUnder {n : Nat} {c₁ c₂ : Clause n}
    (hc : clauseSetEq c₁ c₂ = true) (ρ : PartialAssign n) (l : Lit n) :
    clauseIsUnitUnder c₁ ρ l = clauseIsUnitUnder c₂ ρ l := by
  have heq := clauseSetEq_iff.mp hc; apply Bool.eq_iff_iff.mpr; simp only [clauseIsUnitUnder_iff, heq]
private theorem trailAssign_eq_none_of_trailHasVar_false {n : Nat}
    {t : List (TrailEntry n)} {v : Fin n} (h : trailHasVar t v = false) : trailAssign t v = none := taNone h
private theorem exactResValid_swap {n : Nat} {cL cR : Clause n} {piv : Fin n} {out : Clause n} (a : Bool) :
    (if a then exactResValid cL cR piv out else exactResValid cR cL piv out) = true ↔ ⟨piv, a⟩ ∈ cL ∧ ⟨piv, !a⟩ ∈ cR ∧
      ∀ lt : Lit n, lt ∈ out ↔ (lt ≠ ⟨piv, a⟩ ∧ lt ∈ cL) ∨ (lt ≠ ⟨piv, !a⟩ ∧ lt ∈ cR) := exSwap a
private theorem piP0_axiomInit {n : Nat} (π : VarOrder n) (cnf : CNF n) :
    ∀ cs : CNF n, (∀ c ∈ cs, c ∈ cnf) → ∃ ss : List (PiP0Step n), ss.length ≤ cs.length ∧
        piP0StepsValid π cnf [] ss = true ∧
        (∀ c ∈ cs, isTautology c = false →
          ∃ i c', optAt (piP0Exec [] ss) i = some (Sum.inl c') ∧ clauseSetEq c' c = true) ∧
        (∀ i c', optAt (piP0Exec [] ss) i = some (Sum.inl c') → ∃ out ∈ cs, ∀ lt ∈ c', lt ∈ out)
  | [], _ => ⟨[], Nat.le_refl _, rfl, (fun _ h => by cases h), (fun _ _ h => by simp [optAt, piP0Exec] at h)⟩
  | c :: cs, hsub => by
      obtain ⟨ss, hlen, hval, hrec, horig⟩ := piP0_axiomInit π cnf cs fun x hx => hsub x (mCons _ hx)
      by_cases ht : isTautology c = true
      · refine ⟨ss, by simp only [lLenC]; omega, hval, fun x hx hnt => ?_, fun i c' hg => ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx'
          · rw [ht] at hnt; cases hnt
          · exact hrec x hx' hnt
        · obtain ⟨out, ho, hlt⟩ := horig i c' hg; exact ⟨out, mCons _ ho, hlt⟩
      · have hnt_c : isTautology c = false := by cases hc : isTautology c <;> simp_all
        have hax : cnf.any (fun ax => clauseSetEq (dedupLits c) ax) = true :=
          List.any_eq_true.mpr ⟨c, hsub c mSelf, clauseSetEq_dedupLits c⟩
        have hnt_d : isTautology (dedupLits c) = false := by
          rw [isTautology_congr (clauseSetEq_dedupLits c)]; exact hnt_c
        have hstep : PiP0Step.isValid π cnf (piP0Exec [] ss) (.axiomClause (dedupLits c)) = true := by
          simp [PiP0Step.isValid, hnt_d, nodup_dedupLits, hax]
        refine ⟨ss ++ [.axiomClause (dedupLits c)], ?_, ?_, fun x hx hnt => ?_, fun i c' hg => ?_⟩
        · rw [lLenA, lLenS, lLenC]; omega
        · simp only [piP0StepsValid_append, hval, piP0StepsValid, hstep, Bool.and_self]
        · rcases List.mem_cons.mp hx with rfl | hx'
          · refine ⟨(piP0Exec [] ss).length, dedupLits x, ?_, clauseSetEq_dedupLits x⟩
            simp only [optAt, piP0Exec_append, piP0Exec, PiP0Step.line]; rw [gHere]
          · obtain ⟨i, c', hget, hceq⟩ := hrec x hx' hnt
            dsimp only [optAt] at hget ⊢; rw [piP0Exec_append]; exact ⟨i, c', piP0Exec_getElem?_prefix _ _ hget, hceq⟩
        · simp only [optAt, piP0Exec_append, piP0Exec] at hg
          by_cases hilt : i < (piP0Exec [] ss).length
          · rw [gAppL hilt] at hg
            obtain ⟨out, ho, hlt⟩ := horig i c' hg; exact ⟨out, mCons _ ho, hlt⟩
          · rw [gAppR (Nat.le_of_not_gt hilt)] at hg
            have hlen1 := (List.getElem?_eq_some_iff.mp hg).1; simp only [lLenS] at hlen1
            rw [show i - (piP0Exec [] ss).length = 0 by omega, List.getElem?_cons_zero] at hg
            injection hg with hi; injection hi with heqc; subst heqc
            exact ⟨c, mSelf, fun lt h => mem_dedupLits.mp h⟩
/-- Inductive provenance invariant connecting every clause derived in `orderedCDCLBase_to_piP0`
back to a clause in `st.db` via unit-propagated pivots on a preceding trail. -/
private def WalkChain {n : Nat} (tFull : List (TrailEntry n)) (c out : Clause n) : Prop :=
  ∃ pivots : List (Fin n), (∀ p ∈ pivots, ∃ e ∈ tFull, e.entryLit.var = p ∧ e.reason?.isSome = true) ∧
    ∀ lt : Lit n, lt ∈ c → lt.var ∉ pivots → lt ∈ out
private structure BaseToPiP0Inv {n : Nat} (π : VarOrder n) (cnf : CNF n)
    (st : MPRState n) (ss : List (PiP0Step n)) : Prop where
  valid : piP0StepsValid π cnf [] ss = true
  ord : OrdTrailInv π st.tr
  clauses : ∀ c ∈ st.db, isTautology c = false →
    ∃ i c', optAt (piP0Exec [] ss) i = some (Sum.inl c') ∧ clauseSetEq c' c = true
  suffixes : ∀ k ≤ st.tr.length, ∃ i t', optAt (piP0Exec [] ss) i = some (Sum.inr t') ∧
      t'.map TrailEntry.entryLit = (st.tr.drop k).map TrailEntry.entryLit ∧
      t'.map (fun e => e.reason?.isNone) = (st.tr.drop k).map (fun e => e.reason?.isNone)
  origins : ∀ i c, optAt (piP0Exec [] ss) i = some (Sum.inl c) → ∃ out ∈ st.db, (∀ lt ∈ c, lt ∈ out) ∨
      ∃ tIdx tFull, tIdx < i ∧ optAt (piP0Exec [] ss) tIdx = some (Sum.inr tFull) ∧ WalkChain tFull c out
private theorem reasonMap_hasSome_of_eq {n : Nat} :
    ∀ {t₁ t₂ : List (TrailEntry n)} {e : TrailEntry n}, t₁.map (fun x => x.entryLit) = t₂.map (fun x => x.entryLit) →
      t₁.map (fun x => x.reason?.isNone) = t₂.map (fun x => x.reason?.isNone) →
      e ∈ t₂ → e.reason?.isSome = true →
      ∃ e' ∈ t₁, e'.entryLit = e.entryLit ∧ e'.reason?.isSome = true
  | [], _ :: _, _, h, _, _, _ => by simp at h
  | _ :: _, [], _, _, _, hm, _ => by cases hm
  | x :: r1, y :: r2, e, hl, hr, hm, hsome => by
      simp only [List.map_cons, List.cons.injEq] at hl hr; rcases List.mem_cons.mp hm with rfl | hmem
      · refine ⟨x, mSelf, hl.1, ?_⟩
        cases hx : x.reason? <;> cases hy : e.reason? <;> simp_all
      · obtain ⟨e', he', hl', hs'⟩ := reasonMap_hasSome_of_eq hl.2 hr.2 hmem hsome
        exact ⟨e', mCons _ he', hl', hs'⟩
private theorem walkMPRLearn_walkChain {n : Nat} {db : CNF n} {trFull tFull : List (TrailEntry n)}
    (htF_map : tFull.map TrailEntry.entryLit = trFull.map TrailEntry.entryLit)
    (htF_rmap : tFull.map (fun e => e.reason?.isNone) = trFull.map (fun e => e.reason?.isNone)) :
    ∀ (steps : List (MPRLearnStep n)) (k : Nat) (cur out : Clause n), k + steps.length ≤ trFull.length →
      walkMPRLearn db (trFull.drop k) steps cur = some out →
      WalkChain tFull cur out
  | [], _, cur, out, _, hw => by
      simp only [walkMPRLearn] at hw; cases hw; exact ⟨[], (fun _ h => by cases h), (fun _ h _ => h)⟩
  | none :: steps, k, cur, out, hlen, hw => by
      have hk : k < trFull.length := by simp only [lLenC] at hlen; omega
      rw [List.drop_eq_getElem_cons hk] at hw; dsimp only [walkMPRLearn] at hw; split_ifs at hw
      exact walkMPRLearn_walkChain htF_map htF_rmap steps (k + 1) cur out
        (by simp only [lLenC] at hlen; omega) hw
  | some (rIdx, nextC) :: steps, k, cur, out, hlen, hw => by
      have hk : k < trFull.length := by simp only [lLenC] at hlen; omega
      rw [List.drop_eq_getElem_cons hk] at hw; dsimp only [walkMPRLearn] at hw; cases hr : trFull[k].reason? with
      | none => rw [hr] at hw; cases hw
      | some _ =>
          rw [hr] at hw; dsimp only at hw; cases hg : db[rIdx]? with
          | none => rw [hg] at hw; cases hw
          | some rC =>
              rw [hg] at hw; dsimp only at hw; split_ifs at hw with hc
              simp only [bAnd, memBool_iff_mpr, beq_iff_eq] at hc; rcases hc with ⟨_, rfl⟩
              obtain ⟨pivs, hpivs, hlt_sub⟩ := walkMPRLearn_walkChain htF_map htF_rmap steps (k + 1)
                (mprResolveUnit cur rC trFull[k].entryLit) out
                (by simp only [lLenC] at hlen; omega) hw
              refine ⟨trFull[k].entryLit.var :: pivs, fun p hp => ?_, fun lt hlt hnin => ?_⟩
              · rcases List.mem_cons.mp hp with rfl | hp'
                · obtain ⟨x, hx, hxl, hxs⟩ := reasonMap_hasSome_of_eq htF_map htF_rmap
                    (List.getElem_mem hk) (by simp [hr])
                  exact ⟨x, hx, by rw [hxl], hxs⟩
                · exact hpivs p hp'
              · have hne : lt.var ≠ trFull[k].entryLit.var := fun h => hnin (h ▸ mSelf)
                exact hlt_sub lt ((mem_mprResolveUnit cur rC trFull[k].entryLit lt).mpr
                  (Or.inl ⟨fun heq => hne (by rw [heq, litNeg_var]), hlt⟩))
                  fun hp' => hnin (mCons _ hp')
private theorem baseToPiP0_walk {n : Nat} (π : VarOrder n) (cnf : CNF n)
    (st : MPRState n) (tFullIdx : Nat) (tFull : List (TrailEntry n)) (hd : trailDistinctVars st.tr = true)
    (htF_map : tFull.map TrailEntry.entryLit = st.tr.map TrailEntry.entryLit)
    (htF_rmap : tFull.map (fun e => e.reason?.isNone) = st.tr.map (fun e => e.reason?.isNone)) :
    ∀ (steps : List (MPRLearnStep n)) (k : Nat) (cur out : Clause n) (ss : List (PiP0Step n)),
      k + steps.length ≤ st.tr.length → piP0StepsValid π cnf [] ss = true →
      optAt (piP0Exec [] ss) tFullIdx = some (Sum.inr tFull) → tFullIdx < (piP0Exec [] ss).length →
      (∀ c ∈ st.db, isTautology c = false →
        ∃ i c', optAt (piP0Exec [] ss) i = some (Sum.inl c') ∧ clauseSetEq c' c = true) →
      InSuffixCk st.db st.tr (st.tr.drop k) cur → walkMPRLearn st.db (st.tr.drop k) steps cur = some out →
      (∃ i c', optAt (piP0Exec [] ss) i = some (Sum.inl c') ∧ clauseSetEq c' cur = true) →
      ∃ ss' : List (PiP0Step n), ss'.length ≤ steps.length ∧ piP0StepsValid π cnf [] (ss ++ ss') = true ∧
        (∃ i c', optAt (piP0Exec [] (ss ++ ss')) i = some (Sum.inl c') ∧ clauseSetEq c' out = true) ∧
        (∀ i c, (piP0Exec [] ss).length ≤ i → optAt (piP0Exec [] (ss ++ ss')) i = some (Sum.inl c) →
          WalkChain tFull c out)
  | [], _, cur, out, ss, _, hval, _, _, _, _, hwalk, hcur => by
      simp only [walkMPRLearn] at hwalk; cases hwalk
      exact ⟨[], Nat.le_refl _, by simpa using hval, by simpa using hcur, fun i c hge hi => by
        exfalso; have := (List.getElem?_eq_some_iff.mp hi).1; simp only [List.append_nil] at this; omega⟩
  | none :: steps, k, cur, out, ss, hlen, hval, htF, htF_lt, hdb, hin, hwalk, hcur => by
      have hk : k < st.tr.length := by simp only [lLenC] at hlen; omega
      have hdrop : st.tr.drop k = st.tr[k] :: st.tr.drop (k + 1) := List.drop_eq_getElem_cons hk
      rw [hdrop] at hin hwalk; dsimp only [walkMPRLearn] at hwalk; split_ifs at hwalk with hcond
      have hin' : InSuffixCk st.db st.tr (st.tr.drop (k + 1)) cur := by
        rcases Bool.or_eq_true _ _ |>.mp hcond with hdec | hnin
        · exact InSuffixCk.skipDec _ _ cur (Option.isNone_iff_eq_none.mp hdec) hin
        · cases hr : st.tr[k].reason? with
          | none => exact InSuffixCk.skipDec _ _ cur hr hin
          | some _ =>
              have hmb_f : memBool (litNeg st.tr[k].entryLit) cur = false := by
                cases hmb : memBool (litNeg st.tr[k].entryLit) cur with | false => rfl | true => simp [hmb] at hnin
              exact InSuffixCk.skipProp _ _ cur (by simp [hr]) hin (memBool_false_iff_mpr.mp hmb_f)
      obtain ⟨ss', hsl, hval', hout, hwc⟩ := baseToPiP0_walk π cnf st tFullIdx tFull hd htF_map htF_rmap
        steps (k + 1) cur out ss (by simp only [lLenC] at hlen; omega) hval htF htF_lt hdb
        hin' hwalk hcur
      refine ⟨ss', Nat.le_trans hsl (Nat.le_succ _), hval', hout, hwc⟩
  | some (rIdx, nextC) :: steps, k, cur, out, ss, hlen, hval, htF, htF_lt, hdb, hin, hwalk, hcur => by
      have hk : k < st.tr.length := by simp only [lLenC] at hlen; omega
      have hdrop : st.tr.drop k = st.tr[k] :: st.tr.drop (k + 1) := List.drop_eq_getElem_cons hk
      rw [hdrop] at hin hwalk; dsimp only [walkMPRLearn] at hwalk; cases hr : st.tr[k].reason? with
      | none => rw [hr] at hwalk; cases hwalk
      | some _ =>
          rw [hr] at hwalk; dsimp only at hwalk; cases hg : st.db[rIdx]? with
          | none => rw [hg] at hwalk; cases hwalk
          | some rC =>
              rw [hg] at hwalk; dsimp only at hwalk; split_ifs at hwalk with hcond
              simp only [bAnd, memBool_iff_mpr, beq_iff_eq] at hcond
              rcases hcond with ⟨⟨hmem, hunit⟩, heq_n⟩; rw [heq_n] at hwalk; set e := st.tr[k]
              have hrC_mem : rC ∈ st.db := List.mem_of_getElem? hg
              have hrC_nt : isTautology rC = false := not_isTautology_of_clauseIsUnitUnder hunit
              obtain ⟨cRIdx, cR', hget_cR, hceq_cR⟩ := hdb rC hrC_mem hrC_nt
              obtain ⟨cCurIdx, cCur', hget_cCur, hceq_cur⟩ := hcur
              have hin' : InSuffixCk st.db st.tr (st.tr.drop (k + 1)) (mprResolveUnit cur rC e.entryLit) :=
                InSuffixCk.resolveProp e (st.tr.drop (k + 1)) cur rC (by simp [hr]) hin hrC_mem hmem hunit
              obtain ⟨hf_next, hnt_next, hnd_next, _, _⟩ := claim_2_9_inSuffixCk hd hin'
              set nextOut := mprResolveUnit cur rC e.entryLit
              have hres_valid : (if e.entryLit.sign then exactResValid cR' cCur' e.entryLit.var nextOut
                  else exactResValid cCur' cR' e.entryLit.var nextOut) = true := by
                refine (exactResValid_swap e.entryLit.sign).mpr ⟨?_, ?_, fun lt => ?_⟩
                · exact (clauseSetEq_iff.mp hceq_cR e.entryLit).mpr (clauseIsUnitUnder_iff.mp hunit).1
                · exact (clauseSetEq_iff.mp hceq_cur (litNeg e.entryLit)).mpr hmem
                · rw [mem_mprResolveUnit]
                  have h1 := clauseSetEq_iff.mp hceq_cur lt; have h2 := clauseSetEq_iff.mp hceq_cR lt
                  have hneg : litNeg e.entryLit = ⟨e.entryLit.var, !e.entryLit.sign⟩ := rfl
                  have hlit : (⟨e.entryLit.var, e.entryLit.sign⟩ : Lit n) = e.entryLit := rfl; rw [← hneg, hlit]; tauto
              have hf_tFull : nextOut.falsifiedBy (trailAssign tFull) = true := by rwa [litMap_trailAssign_eq htF_map]
              have hpiv_before : trailHasPivotBefore tFull cR' e.entryLit.var e.entryLit.sign = true := by
                rw [clauseSetEq_trailHasPivotBefore htF_map hceq_cR]
                refine trailHasPivotBefore_iff.mpr ⟨st.tr.take k, e, st.tr.drop (k + 1),
                  by rw [← hdrop, List.take_append_drop], fun e' he' hve => ?_, rfl, fun lt hlt => ?_⟩
                · have hnd := trailDistinctVars_nodup hd; have htake := List.take_append_drop k st.tr
                  rw [← htake, hdrop, List.map_append, List.map_cons] at hnd
                  exact (List.nodup_append.mp hnd).2.2 _ (List.mem_map.mpr ⟨e', he', rfl⟩) _
                    mSelf hve
                · by_cases hlte : lt = e.entryLit
                  · exact Or.inl (by rw [hlte])
                  · obtain ⟨_, _, hall⟩ := clauseIsUnitUnder_iff.mp hunit
                    rcases hall lt hlt with rfl | hfl
                    · exact absurd rfl hlte
                    · right; have hne_none : trailAssign (st.tr.drop (k + 1)) lt.var ≠ none := by
                        rw [beq_iff_eq.mp hfl]; simp
                      cases hv : trailHasVar (st.tr.drop (k + 1)) lt.var with
                      | true => rfl
                      | false => exact absurd (trailAssign_eq_none_of_trailHasVar_false hv) hne_none
              set step : PiP0Step n := .learnClause cRIdx cCurIdx tFullIdx e.entryLit.var e.entryLit.sign nextOut
              have hstep_v : step.isValid π cnf (piP0Exec [] ss) = true := by
                dsimp only [step, PiP0Step.isValid]; set L := piP0Exec [] ss
                have hL' : L[cRIdx]? = some (Sum.inl cR') := hget_cR
                have hC' : L[cCurIdx]? = some (Sum.inl cCur') := hget_cCur
                have hT' : L[tFullIdx]? = some (Sum.inr tFull) := htF
                rw [hL', hC', hT']; simp [hnt_next, hnd_next, hres_valid, hf_tFull, hpiv_before]
              have hval1 : piP0StepsValid π cnf [] (ss ++ [step]) = true := by
                simp only [piP0StepsValid_append, hval, piP0StepsValid, hstep_v, Bool.and_self]
              have htF1 : optAt (piP0Exec [] (ss ++ [step])) tFullIdx = some (Sum.inr tFull) := by
                dsimp only [optAt] at htF ⊢; rw [piP0Exec_append]; exact piP0Exec_getElem?_prefix _ [step] htF
              have htF_lt1 : tFullIdx < (piP0Exec [] (ss ++ [step])).length := by
                simp only [piP0Exec_append, piP0Exec, lLenA, lLenS]; omega
              have hdb1 : ∀ c ∈ st.db, isTautology c = false →
                  ∃ i c', optAt (piP0Exec [] (ss ++ [step])) i = some (Sum.inl c') ∧
                    clauseSetEq c' c = true := fun c hc hnt => by
                obtain ⟨i, c', hg', hce⟩ := hdb c hc hnt; dsimp only [optAt] at hg' ⊢
                rw [piP0Exec_append]; exact ⟨i, c', piP0Exec_getElem?_prefix _ [step] hg', hce⟩
              have hcur1 : ∃ i c', optAt (piP0Exec [] (ss ++ [step])) i = some (Sum.inl c') ∧
                  clauseSetEq c' nextOut = true := by
                refine ⟨(piP0Exec [] ss).length, nextOut, ?_, clauseSetEq_refl nextOut⟩
                simp only [optAt, piP0Exec_append, piP0Exec, step, PiP0Step.line]; rw [gHere]
              obtain ⟨ss', hsl, hval', hout, hwc⟩ := baseToPiP0_walk π cnf st tFullIdx tFull hd htF_map htF_rmap
                steps (k + 1) nextOut out (ss ++ [step])
                (by simp only [lLenC] at hlen; omega) hval1 htF1 htF_lt1 hdb1 hin' hwalk hcur1
              refine ⟨step :: ss', by simp only [lLenC]; omega,
                by simpa [List.append_assoc] using hval', by simpa [List.append_assoc] using hout,
                fun i c hge hi => ?_⟩
              by_cases hieq : i = (piP0Exec [] ss).length
              · subst hieq
                have hg_step : optAt (piP0Exec [] (ss ++ [step])) (piP0Exec [] ss).length = some (Sum.inl nextOut) := by
                  simp only [optAt, piP0Exec_append, piP0Exec, step, PiP0Step.line]; rw [gHere]
                have hg_all := piP0Exec_getElem?_prefix (piP0Exec [] (ss ++ [step])) ss' hg_step
                dsimp only [optAt] at hg_all hi; rw [← piP0Exec_append] at hg_all
                simp only [List.append_assoc, List.singleton_append] at hg_all
                rw [hi] at hg_all; injection hg_all with heqc; injection heqc with hceq; subst hceq
                exact walkMPRLearn_walkChain htF_map htF_rmap steps (k + 1) nextOut out
                  (by simp only [lLenC] at hlen; omega) hwalk
              · have hgt : (piP0Exec [] (ss ++ [step])).length ≤ i := by
                  simp only [piP0Exec_append, piP0Exec, lLenA, lLenS]; omega
                exact hwc i c hgt (by simpa [List.append_assoc] using hi)
private theorem piP0Exec_getElem?_left {n : Nat} : ∀ (ys : List (PiP0Step n)) (xs : List (PiP0Line n)) {i : Nat},
      i < xs.length → optAt (piP0Exec xs ys) i = optAt xs i
  | [], _, _, _ => rfl
  | y :: ys, xs, i, hi => by
      dsimp only [optAt] at *; rw [piP0Exec]; have ih := piP0Exec_getElem?_left ys (xs ++ [y.line xs]) (i := i)
        (by simp only [lLenA, lLenS]; omega)
      dsimp only [optAt] at ih; rw [ih, gAppL hi]
private theorem origins_append_trail {n : Nat} (ss : List (PiP0Step n)) (step : PiP0Step n)
    {db : CNF n} {t' : List (TrailEntry n)} (hline : step.line (piP0Exec [] ss) = Sum.inr t')
    (horig : ∀ i c, optAt (piP0Exec [] ss) i = some (Sum.inl c) → ∃ out ∈ db, (∀ lt ∈ c, lt ∈ out) ∨
        ∃ tIdx tFull, tIdx < i ∧ optAt (piP0Exec [] ss) tIdx = some (Sum.inr tFull) ∧ WalkChain tFull c out) :
    ∀ i c, optAt (piP0Exec [] (ss ++ [step])) i = some (Sum.inl c) → ∃ out ∈ db, (∀ lt ∈ c, lt ∈ out) ∨
        ∃ tIdx tFull, tIdx < i ∧ optAt (piP0Exec [] (ss ++ [step])) tIdx = some (Sum.inr tFull) ∧
          WalkChain tFull c out := by
  intro i c hi; simp only [optAt, piP0Exec_append, piP0Exec, hline] at hi; by_cases hilt : i < (piP0Exec [] ss).length
  · rw [gAppL hilt] at hi
    obtain ⟨out, ho, hbr⟩ := horig i c hi
    exact ⟨out, ho, hbr.imp id fun ⟨ti, tF, hti, hgt, hwc⟩ => ⟨ti, tF, hti,
      by dsimp only [optAt] at hgt ⊢; rw [piP0Exec_append]; exact piP0Exec_getElem?_prefix _ [step] hgt, hwc⟩⟩
  · rw [gAppR (Nat.le_of_not_gt hilt)] at hi
    have hlen1 := (List.getElem?_eq_some_iff.mp hi).1; simp only [lLenS] at hlen1
    rw [show i - (piP0Exec [] ss).length = 0 by omega, List.getElem?_cons_zero] at hi; cases hi
private theorem baseToPiP0_step {n : Nat} (π : VarOrder n) (cnf : CNF n)
    {st : MPRState n} {ss : List (PiP0Step n)} (hinv : BaseToPiP0Inv π cnf st ss)
    {act : MPRAction n} (hall : AllowedAction [amendPiD π] st act) :
    ∃ ss' : List (PiP0Step n), ss'.length ≤ n + 1 ∧ BaseToPiP0Inv π cnf (act.apply st) (ss ++ ss') := by
  have hbv := hall.2.1; have hpid : amendPiD π st act := hall.2.2.1 (amendPiD π) mSelf
  have hord' := ordCDCL_step_ordTrailInv hinv.ord hbv hpid; cases act with
  | decide l =>
      obtain ⟨tIdx, t', hget, hmap, hrmap⟩ := hinv.suffixes 0 (Nat.zero_le _); rw [List.drop_zero] at hmap hrmap
      have hmin : isPiSmallestUnassigned π t' l.var = true := isPiSmallestUnassigned_iff.mpr
        ⟨by rw [litMap_trailHasVar_eq hmap]; simpa [MPRAction.basicValid] using hbv,
         fun u hu => by rw [litMap_trailHasVar_eq hmap] at hu; exact hpid u hu⟩
      set step : PiP0Step n := .decideTrail tIdx l.var l.sign
      have hsv : step.isValid π cnf (piP0Exec [] ss) = true := by
        dsimp only [step, PiP0Step.isValid]; set L := piP0Exec [] ss
        have hT' : L[tIdx]? = some (Sum.inr t') := hget; rw [hT']; exact hmin
      have hline : step.line (piP0Exec [] ss) = Sum.inr (⟨l, currentLevel t' + 1, none⟩ :: t') := by
        dsimp only [step, PiP0Step.line]; set L := piP0Exec [] ss
        have hT' : L[tIdx]? = some (Sum.inr t') := hget; rw [hT']
      refine ⟨[step], by simp only [lLenS]; omega,
        ⟨by simp only [piP0StepsValid_append, hinv.valid, piP0StepsValid, hsv, Bool.and_self],
          hord', fun c hc hnt => ?_, fun k hk => ?_, origins_append_trail ss step hline hinv.origins⟩⟩
      · obtain ⟨i, c', hg, heq⟩ := hinv.clauses c hc hnt; dsimp only [optAt] at hg ⊢
        rw [piP0Exec_append]; exact ⟨i, c', piP0Exec_getElem?_prefix _ [step] hg, heq⟩
      · simp only [MPRAction.apply, lLenC] at hk ⊢; cases k with
        | zero =>
            refine ⟨(piP0Exec [] ss).length, ⟨l, currentLevel t' + 1, none⟩ :: t', ?_, by simp [hmap], by simp [hrmap]⟩
            simp only [optAt, piP0Exec_append, piP0Exec, hline]; rw [gHere]
        | succ k =>
            obtain ⟨i, ti, hg, hm, hrm⟩ := hinv.suffixes k (by omega); dsimp only [optAt] at hg ⊢
            rw [piP0Exec_append]; exact ⟨i, ti, piP0Exec_getElem?_prefix _ [step] hg, hm, hrm⟩
  | unitProp rIdx l =>
      simp only [MPRAction.basicValid, bAnd, Bool.not_eq_true'] at hbv; cases hg : st.db[rIdx]? with
      | none => simp [hg] at hbv
      | some rC =>
          rw [hg] at hbv; dsimp only at hbv
          have hnt_r : isTautology rC = false := not_isTautology_of_clauseIsUnitUnder hbv.2
          obtain ⟨cIdx, c', hget_c, hceq⟩ := hinv.clauses rC (List.mem_of_getElem? hg) hnt_r
          obtain ⟨tIdx, t', hget_t, hmap, hrmap⟩ := hinv.suffixes 0 (Nat.zero_le _); rw [List.drop_zero] at hmap hrmap
          have hunit' : clauseIsUnitUnder c' (trailAssign t') l = true := by
            rw [clauseSetEq_clauseIsUnitUnder hceq, litMap_trailAssign_eq hmap]; exact hbv.2
          have hunass' : trailHasVar t' l.var = false := by rw [litMap_trailHasVar_eq hmap]; exact hbv.1
          set step : PiP0Step n := .unitPropTrail tIdx cIdx l
          have hsv : step.isValid π cnf (piP0Exec [] ss) = true := by
            dsimp only [step, PiP0Step.isValid]; set L := piP0Exec [] ss
            have hT' : L[tIdx]? = some (Sum.inr t') := hget_t; have hC' : L[cIdx]? = some (Sum.inl c') := hget_c
            rw [hT', hC']; simp [hunass', hunit']
          have hline : step.line (piP0Exec [] ss) = Sum.inr (⟨l, currentLevel t', some cIdx⟩ :: t') := by
            dsimp only [step, PiP0Step.line]; set L := piP0Exec [] ss
            have hT' : L[tIdx]? = some (Sum.inr t') := hget_t; rw [hT']
          refine ⟨[step], by simp only [lLenS]; omega,
            ⟨by simp only [piP0StepsValid_append, hinv.valid, piP0StepsValid, hsv, Bool.and_self],
              hord', fun c hc hnt => ?_, fun k hk => ?_, origins_append_trail ss step hline hinv.origins⟩⟩
          · obtain ⟨i, c1, hg1, heq1⟩ := hinv.clauses c hc hnt; dsimp only [optAt] at hg1 ⊢
            rw [piP0Exec_append]; exact ⟨i, c1, piP0Exec_getElem?_prefix _ [step] hg1, heq1⟩
          · simp only [MPRAction.apply, lLenC] at hk ⊢; cases k with
            | zero =>
                refine ⟨(piP0Exec [] ss).length, ⟨l, currentLevel t', some cIdx⟩ :: t', ?_,
                  by simp [hmap], by simp [hrmap]⟩
                simp only [optAt, piP0Exec_append, piP0Exec, hline]; rw [gHere]
            | succ k =>
                obtain ⟨i, ti, hg1, hm1, hrm1⟩ := hinv.suffixes k (by omega); dsimp only [optAt] at hg1 ⊢
                rw [piP0Exec_append]; exact ⟨i, ti, piP0Exec_getElem?_prefix _ [step] hg1, hm1, hrm1⟩
  | learn w backLen =>
      simp only [MPRAction.basicValid, bAnd] at hbv; rcases hbv with ⟨hwv, _⟩
      simp only [MPRLearnWitness.isValid, bAnd] at hwv; rcases hwv with ⟨_, hdbw⟩
      cases hg : st.db[w.startIdx]? with
      | none => simp [hg] at hdbw
      | some c0 =>
          rw [hg] at hdbw; simp only [bAnd, beq_iff_eq] at hdbw; have hc0_mem : c0 ∈ st.db := List.mem_of_getElem? hg
          have hnt0 : isTautology c0 = false := not_isTautology_of_falsifiedBy hdbw.1
          obtain ⟨i0, c'0, hg0, hceq0⟩ := hinv.clauses c0 hc0_mem hnt0
          obtain ⟨tIdx, tFull, hget_t, hmap, hrmap⟩ := hinv.suffixes 0 (Nat.zero_le _)
          rw [List.drop_zero] at hmap hrmap
          have htF_lt : tIdx < (piP0Exec [] ss).length := (List.getElem?_eq_some_iff.mp hget_t).1
          have hwalk_len : w.steps.length ≤ st.tr.length := walkMPRLearn_length_le hdbw.2
          have hnd_tr : st.tr.length ≤ n := trail_length_le_of_nodup (trailDistinctVars_nodup hinv.ord.1)
          have hin0 : InSuffixCk st.db st.tr (st.tr.drop 0) (dedupLits c0) := by
            rw [List.drop_zero]; exact InSuffixCk.base c0 hc0_mem hdbw.1
          obtain ⟨ss', hsl, hval', ⟨iw, cw, hgw, hceqw⟩, hwc⟩ := baseToPiP0_walk π cnf st tIdx tFull
            hinv.ord.1 hmap hrmap w.steps 0 (dedupLits c0) w.learned ss (by omega) hinv.valid hget_t
            htF_lt hinv.clauses hin0 (by simpa [List.drop_zero] using hdbw.2)
            ⟨i0, c'0, hg0, clauseSetEq_trans hceq0 (clauseSetEq_symm (clauseSetEq_dedupLits c0))⟩
          refine ⟨ss', Nat.le_trans hsl (by omega), ⟨hval', hord', ?_, ?_, ?_⟩⟩
          · intro c hc hnt; rcases mprExec_db_cons_or_mem hc with h_old | ⟨w', b', heq_act, hcase⟩
            · obtain ⟨i1, c1, hg1, hce1⟩ := hinv.clauses c h_old hnt; dsimp only [optAt] at hg1 ⊢
              rw [piP0Exec_append]; exact ⟨i1, c1, piP0Exec_getElem?_prefix _ ss' hg1, hce1⟩
            · injection heq_act with hw_eq _; subst hw_eq
              rcases hcase with ⟨hw_nil, rfl⟩ | ⟨_, rfl⟩ <;> [rw [hw_nil] at hceqw; skip] <;>
                exact ⟨iw, cw, hgw, hceqw⟩
          · intro k hk; dsimp only [MPRAction.apply] at hk ⊢; by_cases hwe : w.learned.isEmpty = true
            · simp only [hwe, ↓reduceIte] at hk ⊢
              obtain ⟨i1, t1, hg1, hm1, hrm1⟩ := hinv.suffixes st.tr.length (Nat.le_refl _)
              have heq_len : k = 0 := by simp at hk; omega
              subst heq_len; dsimp only [optAt] at hg1 ⊢; rw [piP0Exec_append]
              exact ⟨i1, t1, piP0Exec_getElem?_prefix _ ss' hg1, by simpa using hm1, by simpa using hrm1⟩
            · have hwf : w.learned.isEmpty = false := Bool.eq_false_iff.mpr hwe
              simp only [hwf, Bool.false_eq_true, ↓reduceIte, trailPrefix] at hk ⊢; rw [List.length_drop] at hk
              obtain ⟨i1, t1, hg1, hm1, hrm1⟩ := hinv.suffixes (st.tr.length - backLen + k) (by omega)
              dsimp only [optAt] at hg1 ⊢; rw [piP0Exec_append, List.drop_drop]
              exact ⟨i1, t1, piP0Exec_getElem?_prefix _ ss' hg1,
                by simpa [Nat.add_comm] using hm1, by simpa [Nat.add_comm] using hrm1⟩
          · intro i c hi; by_cases hilt : i < (piP0Exec [] ss).length
            · simp only [optAt, piP0Exec_append] at hi; have hle := piP0Exec_getElem?_left ss' (piP0Exec [] ss) hilt
              dsimp only [optAt] at hle; change optAt (piP0Exec (piP0Exec [] ss) ss') i = some (Sum.inl c) at hi
              dsimp only [optAt] at hi; rw [hle] at hi; obtain ⟨out, ho, hbr⟩ := hinv.origins i c hi
              have ho' : out ∈ ((MPRAction.learn w backLen).apply st).db := by
                dsimp only [MPRAction.apply]; split_ifs <;> exact List.mem_append_left _ ho
              exact ⟨out, ho', hbr.imp id fun ⟨ti, tF, hti, hgt, hwc'⟩ => ⟨ti, tF, hti,
                by dsimp only [optAt] at hgt ⊢; rw [piP0Exec_append]; exact piP0Exec_getElem?_prefix _ ss' hgt, hwc'⟩⟩
            · have hge : (piP0Exec [] ss).length ≤ i := Nat.le_of_not_gt hilt
              have hw_db : w.learned ∈ ((MPRAction.learn w backLen).apply st).db := by
                dsimp only [MPRAction.apply]; split_ifs with he
                · rw [List.isEmpty_iff.mp he]; simp
                · simp
              exact ⟨w.learned, hw_db, Or.inr ⟨tIdx, tFull, Nat.lt_of_lt_of_le htF_lt hge,
                by dsimp only [optAt] at hget_t ⊢; rw [piP0Exec_append]; exact piP0Exec_getElem?_prefix _ ss' hget_t,
                hwc i c hge hi⟩⟩
private theorem baseToPiP0_run {n : Nat} (π : VarOrder n) (cnf : CNF n) :
    ∀ (steps : List (MPRAction n)) (st : MPRState n) (ss : List (PiP0Step n)), mprStepsAllowed [amendPiD π] st steps →
      BaseToPiP0Inv π cnf st ss →
      ∃ ss' : List (PiP0Step n), ss'.length ≤ (n + 1) * steps.length ∧
        BaseToPiP0Inv π cnf (mprExec st steps) (ss ++ ss')
  | [], _, _, _, hinv => ⟨[], by simp, by simpa [mprExec] using hinv⟩
  | act :: steps, st, ss, hval, hinv => by
      obtain ⟨ss1, hl1, hinv1⟩ := baseToPiP0_step π cnf hinv hval.1
      obtain ⟨ss2, hl2, hinv2⟩ := baseToPiP0_run π cnf steps (act.apply st) (ss ++ ss1) hval.2 hinv1
      refine ⟨ss1 ++ ss2, ?_, ?_⟩
      · simp only [lLenA, lLenC]
        have : (n + 1) * (steps.length + 1) = (n + 1) * steps.length + (n + 1) := by ring
        omega
      · simpa [List.append_assoc, mprExec] using hinv2
private theorem orderedCDCLBase_hinv0 {n : Nat} (π : VarOrder n) (cnf : CNF n) :
    let hInit := piP0_axiomInit π cnf cnf (fun _ h => h); let ss0 := Classical.choose hInit
    BaseToPiP0Inv π cnf { db := cnf, tr := [] } (ss0 ++ [.emptyTrail]) := by
  intro hInit ss0; have h0 := Classical.choose_spec hInit
  have hval1 : piP0StepsValid π cnf [] (ss0 ++ [.emptyTrail]) = true := (by rw [piP0StepsValid_append, h0.2.1]; rfl)
  refine ⟨hval1, ⟨rfl, fun pref _ _ heq => by cases pref <;> simp at heq⟩,
    fun c hc hnt => ?_, fun k hk => ?_, fun i c hi => ?_⟩
  · obtain ⟨i, c', hg, he⟩ := h0.2.2.1 c hc hnt; dsimp only [optAt] at hg ⊢
    refine ⟨i, c', ?_, he⟩; rw [piP0Exec_append]; exact piP0Exec_getElem?_prefix _ [.emptyTrail] hg
  · have hk0 : k = 0 := by simp at hk; omega
    subst hk0; refine ⟨(piP0Exec [] ss0).length, [], ?_, rfl, rfl⟩
    simp only [optAt, piP0Exec_append, piP0Exec, PiP0Step.line]; rw [gHere]
  · obtain ⟨out, ho, hlt⟩ := h0.2.2.2 i c (by
      simp only [optAt, piP0Exec_append, piP0Exec] at hi; by_cases hilt : i < (piP0Exec [] ss0).length
      · rwa [gAppL hilt] at hi
      · rw [gAppR (Nat.le_of_not_gt hilt)] at hi
        have hlen1 := (List.getElem?_eq_some_iff.mp hi).1; simp only [lLenS] at hlen1
        rw [show i - (piP0Exec [] ss0).length = 0 by omega, List.getElem?_cons_zero] at hi; cases hi)
    exact ⟨out, ho, Or.inl hlt⟩
private theorem mprExec_db_mem_iff {n : Nat} :
    ∀ (steps : List (MPRAction n)) (st : MPRState n) {d : Clause n}, d ∈ (mprExec st steps).db →
      d ∈ st.db ∨ ∃ w backLen, .learn w backLen ∈ steps ∧ d = w.learned
  | [], _, _, h => Or.inl h
  | act :: steps, st, d, h => by
      rcases mprExec_db_mem_iff steps (act.apply st) h with h1 | ⟨w, b, hm, heq⟩
      · rcases mprExec_db_cons_or_mem h1 with h0 | ⟨w, b, rfl, (⟨he, hc⟩ | ⟨_, hc⟩)⟩
        · exact Or.inl h0
        · exact Or.inr ⟨w, b, mSelf, by rw [he, hc]⟩
        · exact Or.inr ⟨w, b, mSelf, hc⟩
      · exact Or.inr ⟨w, b, mCons _ hm, heq⟩
/-- **Direct translation `CDCL(π-D) → π-P₀` (Theorem 4.1, direction 1):**
any `MPRCDCLRefutation [amendPiD π] cnf` is compiled to a `PiP0Proof π cnf` of size at most
`cnf.length + 1 + (n + 1) * R.size`. -/
noncomputable def orderedCDCLBase_to_piP0 {n : Nat} {π : VarOrder n} {cnf : CNF n}
    (R : MPRCDCLRefutation [amendPiD π] cnf) : PiP0Proof π cnf := let hInit := piP0_axiomInit π cnf cnf (fun _ h => h)
  let ss0 := Classical.choose hInit; let ss1 := ss0 ++ [.emptyTrail]; let hinv0 := orderedCDCLBase_hinv0 π cnf
  let hRun := baseToPiP0_run π cnf R.steps { db := cnf, tr := [] } ss1 R.valid hinv0; let ss2 := Classical.choose hRun
  let h2 := Classical.choose_spec hRun; let hEnd := h2.2.clauses [] R.refuted rfl
  { steps := ss1 ++ ss2
    valid := h2.2.valid
    refuted := by
      obtain ⟨i, c', hg, he⟩ := hEnd
      have hnil : c' = [] := by cases c' with
        | nil => rfl
        | cons l _ => have hm := (clauseSetEq_iff.mp he l).mp mSelf; cases hm
      rw [hnil] at hg; exact List.mem_of_getElem? hg }
/-- Size bound for `orderedCDCLBase_to_piP0`. -/
theorem orderedCDCLBase_to_piP0_size {n : Nat} {π : VarOrder n} {cnf : CNF n} (R : MPRCDCLRefutation [amendPiD π] cnf) :
    (orderedCDCLBase_to_piP0 R).size ≤ cnf.length + 1 + (n + 1) * R.size := by
  dsimp only [orderedCDCLBase_to_piP0, PiP0Proof.size, MPRCDCLRefutation.size]
  have h0 := (Classical.choose_spec (piP0_axiomInit π cnf cnf (fun _ h => h))).1
  have h2 := (Classical.choose_spec (baseToPiP0_run π cnf R.steps { db := cnf, tr := [] } _
    R.valid (orderedCDCLBase_hinv0 π cnf))).1
  simp only [lLenA, lLenS]; omega
/-- Clause provenance invariant for `orderedCDCLBase_to_piP0`: every clause derived along
`orderedCDCLBase_to_piP0 R` traces via a `WalkChain` back to either an axiom of `cnf` or a
clause learned by some `.learn w backLen` step of `R`. -/
theorem orderedCDCLBase_to_piP0_origins {n : Nat} {π : VarOrder n} {cnf : CNF n}
    (R : MPRCDCLRefutation [amendPiD π] cnf) :
    ∀ i c, optAt (piP0Exec [] (orderedCDCLBase_to_piP0 R).steps) i = some (Sum.inl c) →
      ∃ out, (out ∈ cnf ∨ ∃ w bl, .learn w bl ∈ R.steps ∧ out = w.learned) ∧ ((∀ lt ∈ c, lt ∈ out) ∨
          ∃ tIdx tFull, tIdx < i ∧ optAt (piP0Exec [] (orderedCDCLBase_to_piP0 R).steps) tIdx = some (Sum.inr tFull) ∧
            ∃ pivots : List (Fin n), (∀ p ∈ pivots, ∃ e ∈ tFull, e.entryLit.var = p ∧ e.reason?.isSome = true) ∧
              ∀ lt ∈ c, lt.var ∉ pivots → lt ∈ out) := by
  intro i c hi
  have h2 := (Classical.choose_spec (baseToPiP0_run π cnf R.steps { db := cnf, tr := [] }
    (Classical.choose (piP0_axiomInit π cnf cnf (fun _ h => h)) ++ [.emptyTrail])
    R.valid (orderedCDCLBase_hinv0 π cnf))).2
  obtain ⟨out, ho, hbr⟩ := h2.origins i c hi; exact ⟨out, mprExec_db_mem_iff R.steps { db := cnf, tr := [] } ho, hbr⟩
/-- **`π-P₀` `p`-simulates `CDCL(π-D)` (Theorem 4.1):**
`piP0System πFam` `p`-simulates `orderedCDCLBaseSystem πFam`. -/
theorem piP0_p_simulates_orderedCDCLBase (πFam : ∀ n : Nat, VarOrder n) :
    PSimulates (piP0System πFam) (orderedCDCLBaseSystem πFam) := by
  refine ⟨2, 2, fun {n cnf} R => ⟨orderedCDCLBase_to_piP0 R, ?_⟩⟩
  have hs := orderedCDCLBase_to_piP0_size R; have hc := cnf_length_le_cnfSize cnf
  change (orderedCDCLBase_to_piP0 R).size ≤ 2 * (R.size + cnfSize cnf + n + 2) ^ 2
  set Z := R.size + cnfSize cnf + n + 2
  have hZ1 : 1 ≤ Z := by omega
  have hZ2 : Z ≤ Z * Z := by simpa using Nat.mul_le_mul_left Z hZ1
  have hn1 : n + 1 ≤ Z := by omega
  have hr : R.size ≤ Z := by omega
  have hmul : (n + 1) * R.size ≤ Z * Z := Nat.mul_le_mul hn1 hr
  have hcnf_le : cnf.length + 1 ≤ Z * Z := by omega
  have hpow : Z ^ 2 = Z * Z := Nat.pow_two Z; omega
/-! ### Direction 2 (`π-P₀ → CDCL(π-D, FIRST-L)`) -/
private inductive ValidTrailFromDB {n : Nat} (π : VarOrder n) (db : CNF n) : List (TrailEntry n) → Prop where
  | nil : ValidTrailFromDB π db []
  | decide (rest : List (TrailEntry n)) (l : Lit n) (lvl : Nat)
      (hrest : ValidTrailFromDB π db rest) (hmin : isPiSmallestUnassigned π rest l.var = true) :
      ValidTrailFromDB π db (⟨l, lvl, none⟩ :: rest)
  | unit (rest : List (TrailEntry n)) (l : Lit n) (lvl r0 : Nat) (rC : Clause n)
      (hrest : ValidTrailFromDB π db rest) (hunass : trailHasVar rest l.var = false) (hmem : rC ∈ db)
      (hunit : clauseIsUnitUnder rC (trailAssign rest) l = true) :
      ValidTrailFromDB π db (⟨l, lvl, some r0⟩ :: rest)
private theorem validTrailFromDB_distinct {n : Nat} {π : VarOrder n} {db : CNF n} :
    ∀ {tr : List (TrailEntry n)}, ValidTrailFromDB π db tr → trailDistinctVars tr = true
  | _, .nil => rfl
  | _, .decide _ l _ hrest hmin => by
      simp only [trailDistinctVars, bAnd, Bool.not_eq_true']
      exact ⟨(isPiSmallestUnassigned_iff.mp hmin).1, validTrailFromDB_distinct hrest⟩
  | _, .unit _ _ _ _ _ hrest hunass _ _ => by
      simp only [trailDistinctVars, bAnd, Bool.not_eq_true']; exact ⟨hunass, validTrailFromDB_distinct hrest⟩
private theorem validTrailFromDB_tail {n : Nat} {π : VarOrder n} {db : CNF n}
    {e : TrailEntry n} {rest : List (TrailEntry n)} (h : ValidTrailFromDB π db (e :: rest)) :
    ValidTrailFromDB π db rest := by
  cases h with
  | decide _ _ _ hrest _ => exact hrest
  | unit _ _ _ _ _ hrest _ _ _ => exact hrest
private theorem validTrailFromDB_mono {n : Nat} {π : VarOrder n} {db₁ db₂ : CNF n}
    (hsub : ∀ c ∈ db₁, ∃ d ∈ db₂, clauseSetEq d c = true) :
    ∀ {tr : List (TrailEntry n)}, ValidTrailFromDB π db₁ tr → ValidTrailFromDB π db₂ tr
  | _, .nil => .nil
  | _, .decide rest l lvl hrest hmin => .decide rest l lvl (validTrailFromDB_mono hsub hrest) hmin
  | _, .unit rest l lvl r0 rC hrest hunass hmem hunit => by
      obtain ⟨d, hd, hceq⟩ := hsub rC hmem; exact .unit rest l lvl r0 d (validTrailFromDB_mono hsub hrest) hunass hd
        ((clauseSetEq_clauseIsUnitUnder hceq (trailAssign rest) l).symm ▸ hunit)
private theorem piP0StepsValid_validTrail_inv {n : Nat} {π : VarOrder n} {cnf : CNF n} :
    ∀ {prev : List (PiP0Line n)} {ss : List (PiP0Step n)}, (∀ c, Sum.inl c ∈ prev → isTautology c = false ∧ c.Nodup) →
      (∀ t, Sum.inr t ∈ prev → ValidTrailFromDB π (cnf ++ prev.filterMap (Sum.elim some (fun _ => none))) t) →
      (∀ c, Sum.inl c ∈ prev → ∃ d ∈ (cnf ++ prev.filterMap (Sum.elim some (fun _ => none))), clauseSetEq d c = true) →
      piP0StepsValid π cnf prev ss = true →
      (∀ c, Sum.inl c ∈ piP0Exec prev ss → isTautology c = false ∧ c.Nodup) ∧
      (∀ t, Sum.inr t ∈ piP0Exec prev ss → ValidTrailFromDB π
          (cnf ++ (piP0Exec prev ss).filterMap (Sum.elim some (fun _ => none))) t) ∧
      (∀ c, Sum.inl c ∈ piP0Exec prev ss → ∃ d ∈ (cnf ++ (piP0Exec prev ss).filterMap (Sum.elim some (fun _ => none))),
          clauseSetEq d c = true)
  | prev, [], hcl, htr, hmem, _ => ⟨hcl, htr, hmem⟩
  | prev, s :: ss, hcl, htr, hmem, hv => by
      simp only [piP0StepsValid, bAnd] at hv; have hs := hv.1
      set db0 := cnf ++ prev.filterMap (Sum.elim some (fun _ => none))
      set db1 := cnf ++ (prev ++ [s.line prev]).filterMap (Sum.elim some (fun _ => none))
      have hsub01 : ∀ x ∈ db0, x ∈ db1 := by
        intro x hx; rcases List.mem_append.mp hx with h1 | h2
        · exact List.mem_append.mpr (Or.inl h1)
        · exact List.mem_append.mpr (Or.inr (by rw [List.filterMap_append]; exact List.mem_append.mpr (Or.inl h2)))
      have hmono01 : ∀ x ∈ db0, ∃ d ∈ db1, clauseSetEq d x = true := fun x hx => ⟨x, hsub01 x hx, clauseSetEq_refl x⟩
      refine piP0StepsValid_validTrail_inv (prev := prev ++ [s.line prev]) ?_ ?_ ?_ hv.2
      · intro c hc; rcases List.mem_append.mp hc with h1 | h2
        · exact hcl c h1
        · have heq := (List.mem_singleton.mp h2).symm; cases s with
          | axiomClause c0 =>
              dsimp only [PiP0Step.line] at heq; cases heq
              simp only [PiP0Step.isValid, bAnd, Bool.not_eq_true'] at hs; exact ⟨hs.1.1, of_decide_eq_true hs.1.2⟩
          | emptyTrail => cases heq
          | decideTrail tIdx _ _ =>
              dsimp only [PiP0Step.line] at heq
              cases h : prev[tIdx]? with | none => simp [h] at heq | some l => cases l <;> simp [h] at heq
          | unitPropTrail tIdx _ _ =>
              dsimp only [PiP0Step.line] at heq
              cases h : prev[tIdx]? with | none => simp [h] at heq | some l => cases l <;> simp [h] at heq
          | learnClause cLIdx cRIdx tIdx _ _ out =>
              dsimp only [PiP0Step.line] at heq; cases heq; dsimp only [PiP0Step.isValid] at hs
              rcases hL : prev[cLIdx]? with _ | (_ | _) <;> rcases hR : prev[cRIdx]? with _ | (_ | _) <;>
                rcases hT : prev[tIdx]? with _ | (_ | _) <;>
                first | (simp [hL, hR, hT] at hs; done) | skip
              simp only [hL, hR, hT, bAnd, Bool.not_eq_true'] at hs; exact ⟨hs.1.1.1.1, of_decide_eq_true hs.1.1.1.2⟩
      · intro t ht; rcases List.mem_append.mp ht with h1 | h2
        · exact validTrailFromDB_mono hmono01 (htr t h1)
        · have heq := (List.mem_singleton.mp h2).symm; cases s with
          | axiomClause _ => cases heq
          | emptyTrail => dsimp only [PiP0Step.line] at heq; cases heq; exact .nil
          | decideTrail tIdx v b =>
              dsimp only [PiP0Step.line, PiP0Step.isValid] at heq hs
              rcases hT : prev[tIdx]? with _ | (_ | t0) <;> first | (simp [hT] at hs; done) | skip
              simp only [hT] at heq hs; cases heq; exact .decide t0 ⟨v, b⟩ (currentLevel t0 + 1)
                (validTrailFromDB_mono hmono01 (htr t0 (List.mem_of_getElem? hT))) hs
          | unitPropTrail tIdx cIdx l =>
              dsimp only [PiP0Step.line, PiP0Step.isValid] at heq hs
              rcases hT : prev[tIdx]? with _ | (_ | t0) <;> rcases hC : prev[cIdx]? with _ | (c0 | _) <;>
                first | (simp [hT, hC] at hs; done) | skip
              simp only [hT, hC, bAnd, Bool.not_eq_true'] at hs; simp only [hT] at heq; cases heq
              obtain ⟨d0, hd0, hceq0⟩ := hmem c0 (List.mem_of_getElem? hC); exact .unit t0 l (currentLevel t0) cIdx d0
                (validTrailFromDB_mono hmono01 (htr t0 (List.mem_of_getElem? hT))) hs.1
                (hsub01 d0 hd0) ((clauseSetEq_clauseIsUnitUnder hceq0 (trailAssign t0) l) ▸ hs.2)
          | learnClause _ _ _ _ _ _ => cases heq
      · intro c hc
        rcases List.mem_append.mp hc with h1 | h2
        · obtain ⟨d, hd, he⟩ := hmem c h1; exact ⟨d, hsub01 d hd, he⟩
        · have heq := (List.mem_singleton.mp h2).symm
          have hm_db1 : c ∈ db1 := by
            dsimp only [db1]; refine List.mem_append.mpr (Or.inr ?_); rw [List.filterMap_append]
            refine List.mem_append.mpr (Or.inr ?_); rw [heq]; exact List.mem_filterMap.mpr ⟨Sum.inl c, mSelf, rfl⟩
          exact ⟨c, hm_db1, clauseSetEq_refl c⟩
private theorem findIdxInDB_spec {n : Nat} (p : Clause n → Bool) :
    ∀ db : CNF n, (∃ c ∈ db, p c = true) → ∃ idx : Nat, ∃ c, (db[idx]? = some c ∧ p c = true)
  | [], h => by obtain ⟨_, hc, _⟩ := h; cases hc
  | c :: cs, h => by
      by_cases hp : p c = true
      · exact ⟨0, c, rfl, hp⟩
      · obtain ⟨idx, d, hg, hpd⟩ := findIdxInDB_spec p cs (by
          obtain ⟨x, hx, hpx⟩ := h; rcases List.mem_cons.mp hx with rfl | hx'
          · exact absurd hpx hp
          · exact ⟨x, hx', hpx⟩)
        exact ⟨idx + 1, d, by simpa using hg, hpd⟩
private theorem replaySuffix_cdcl {n : Nat} (π : VarOrder n) (st0 : MPRState n) (hd : st0.tr = [])
    (hnempty : ([] : Clause n) ∉ st0.db) (dR : Clause n) (hdR : dR ∈ st0.db) :
    ∀ tr : List (TrailEntry n), ValidTrailFromDB π st0.db tr →
      (∀ suf : List (TrailEntry n), (∃ pref, tr = pref ++ suf) → clauseSatisfiedBy dR (trailAssign suf) = false) →
      ∃ acts : List (MPRAction n), acts.length ≤ tr.length ∧
        mprStepsAllowed [amendPiD π, amendFirstL] st0 acts ∧ (mprExec st0 acts).db = st0.db ∧
        (mprExec st0 acts).tr.map TrailEntry.entryLit = tr.map TrailEntry.entryLit ∧
        trailDistinctVars (mprExec st0 acts).tr = true
  | [], _, _ => ⟨[], Nat.zero_le _, trivial, rfl, by simp [mprExec, hd], by simp [mprExec, hd, trailDistinctVars]⟩
  | e :: rest, hvt, hnsat => by
      have hrest := validTrailFromDB_tail hvt
      have hnsat_r : ∀ suf, (∃ pref, rest = pref ++ suf) →
          clauseSatisfiedBy dR (trailAssign suf) = false := fun suf ⟨pref, h⟩ =>
        hnsat suf ⟨e :: pref, by simp [h]⟩
      obtain ⟨acts1, hlen1, hal1, hdb1, hmap1, hdist1⟩ := replaySuffix_cdcl π st0 hd hnempty dR hdR rest hrest hnsat_r
      set st1 := mprExec st0 acts1
      have hterm1 : st1.isTerminal = false := by
        simp only [MPRState.isTerminal, hdb1, Bool.or_eq_false_iff]
        refine ⟨memBool_false_iff_mpr.mpr hnempty, ?_⟩; by_contra hnot
        have hall : ∀ c ∈ st0.db, clauseSatisfiedBy c (trailAssign st1.tr) = true := by
          cases h : st0.db.all (fun c => clauseSatisfiedBy c (trailAssign st1.tr)) with
          | true => exact List.all_eq_true.mp h | false => exact absurd h hnot
        have hfalse := hnsat rest ⟨[e], rfl⟩; rw [← litMap_trailAssign_eq hmap1] at hfalse
        have := hall dR hdR; rw [this] at hfalse; cases hfalse
      cases hvt with
      | decide _ l lvl _ hmin =>
          have hunass : trailHasVar st1.tr l.var = false := by
            rw [litMap_trailHasVar_eq hmap1]; exact (isPiSmallestUnassigned_iff.mp hmin).1
          have hpid : amendPiD π st1 (.decide l) := fun u hu => by
            rw [litMap_trailHasVar_eq hmap1] at hu; exact (isPiSmallestUnassigned_iff.mp hmin).2 u hu
          have hbv : (MPRAction.decide l).basicValid st1 = true := by simpa [MPRAction.basicValid] using hunass
          have hall1 : AllowedAction [amendPiD π, amendFirstL] st1 (.decide l) := by
            refine ⟨hterm1, hbv, fun am ham => ?_, fun _ _ h => by cases h⟩
            rcases List.mem_cons.mp ham with rfl | ham'; exact hpid; rw [List.mem_singleton.mp ham']; trivial
          refine ⟨acts1 ++ [.decide l], by simp; omega, (mprStepsAllowed_append _ _ _ _).mpr ⟨hal1, hall1, trivial⟩,
            by rw [mprExec_append, mprExec]; exact hdb1,
            by rw [mprExec_append, mprExec]; exact congrArg (l :: ·) hmap1,
            by rw [mprExec_append, mprExec]; exact trailDistinctVars_step hdist1 hbv⟩
      | unit _ l lvl _ rC _ hunass hrC_mem hunit =>
          have hexs : ∃ c ∈ st1.db, clauseIsUnitUnder c (trailAssign st1.tr) l = true :=
            ⟨rC, hdb1 ▸ hrC_mem, by rw [litMap_trailAssign_eq hmap1]; exact hunit⟩
          obtain ⟨rIdx, rC0, hget0, hunit0⟩ :=
            findIdxInDB_spec (fun c => clauseIsUnitUnder c (trailAssign st1.tr) l) st1.db hexs
          have hunass1 : trailHasVar st1.tr l.var = false := by rw [litMap_trailHasVar_eq hmap1]; exact hunass
          have hbv : (MPRAction.unitProp rIdx l).basicValid st1 = true := by
            simp [MPRAction.basicValid, hunass1, hget0, hunit0]
          have hall1 : AllowedAction [amendPiD π, amendFirstL] st1 (.unitProp rIdx l) := by
            refine ⟨hterm1, hbv, fun am ham => ?_, fun _ _ h => by cases h⟩
            rcases List.mem_cons.mp ham with rfl | ham' <;> (try rw [List.mem_singleton.mp ham']) <;> trivial
          refine ⟨acts1 ++ [.unitProp rIdx l], by simp; omega,
            (mprStepsAllowed_append _ _ _ _).mpr ⟨hal1, hall1, trivial⟩,
            by rw [mprExec_append, mprExec]; exact hdb1,
            by rw [mprExec_append, mprExec]; exact congrArg (l :: ·) hmap1,
            by rw [mprExec_append, mprExec]; exact trailDistinctVars_step hdist1 hbv⟩
private theorem fillPiDecisions_cdcl {n : Nat} (π : VarOrder n) (out dR : Clause n) :
    ∀ (k : Nat) (st : MPRState n) (hk : k ≤ n), dR ∈ st.db → ([] : Clause n) ∉ st.db → trailDistinctVars st.tr = true →
      (∀ (j : Nat) (hj : j < k), trailHasVar st.tr (π.invFun ⟨j, Nat.lt_of_lt_of_le hj hk⟩) = true) →
      clauseSatisfiedBy dR (trailAssign st.tr) = false →
      (∀ lt ∈ dR, lt ∈ out ∨ (∃ b, trailAssign st.tr lt.var = some b ∧ b ≠ lt.sign)) →
      (∀ lt ∈ out, trailHasVar st.tr lt.var = true → lt.falsifiedBy (trailAssign st.tr) = true) →
      isTautology out = false →
      ∃ decs : List (MPRAction n), decs.length ≤ n - k ∧ mprStepsAllowed [amendPiD π, amendFirstL] st decs ∧
        (mprExec st decs).db = st.db ∧
        (∃ suf : List (TrailEntry n), suf.length = decs.length ∧ (∀ e ∈ suf, e.reason? = none) ∧
          (mprExec st decs).tr = suf ++ st.tr) ∧
        (∀ v : Fin n, trailHasVar (mprExec st decs).tr v = true) ∧
        (∀ lt ∈ out, lt.falsifiedBy (trailAssign (mprExec st decs).tr) = true)
  | k, st, hk, hdR, hne, hdist, hcov, hnsat, hdRo, hout_cov, hnt => by
      by_cases hkn : k = n
      · subst hkn
        refine ⟨[], by simp, trivial, rfl, ⟨[], rfl, (fun _ h => absurd h List.not_mem_nil), rfl⟩,
          fun v => by simpa [mprExec, π.left_inv] using hcov (π.toFun v).val (π.toFun v).isLt, fun lt hlt => ?_⟩
        have hcov_v := hcov (π.toFun lt.var).val (π.toFun lt.var).isLt; simp only [π.left_inv] at hcov_v
        exact hout_cov lt hlt hcov_v
      · have hlt_k : k < n := Nat.lt_of_le_of_ne hk hkn; set v : Fin n := π.invFun ⟨k, hlt_k⟩
        cases hv : trailHasVar st.tr v with
        | true =>
            have hcov' : ∀ (j : Nat) (hj : j < k + 1),
                trailHasVar st.tr (π.invFun ⟨j, Nat.lt_of_lt_of_le hj hlt_k⟩) = true := fun j hj => by
              by_cases hjk : j = k; subst hjk; simpa [v] using hv
              exact hcov j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjk)
            obtain ⟨decs, hlen, hal, hdb, ⟨suf, hsl, hdec, htr⟩, hallv, hout⟩ :=
              fillPiDecisions_cdcl π out dR (k + 1) st hlt_k hdR hne hdist hcov' hnsat hdRo hout_cov hnt
            exact ⟨decs, Nat.le_trans hlen (by omega), hal, hdb, ⟨suf, hsl, hdec, htr⟩, hallv, hout⟩
        | false =>
            set l : Lit n := ⟨v, !(memBool ⟨v, true⟩ out)⟩
            have hterm : st.isTerminal = false := by
              simp only [MPRState.isTerminal, Bool.or_eq_false_iff]
              refine ⟨memBool_false_iff_mpr.mpr hne, ?_⟩; by_contra hnot
              have hall : ∀ c ∈ st.db, clauseSatisfiedBy c (trailAssign st.tr) = true := by
                cases h : st.db.all (fun c => clauseSatisfiedBy c (trailAssign st.tr)) with
                | true => exact List.all_eq_true.mp h | false => exact absurd h hnot
              have := hall dR hdR; rw [this] at hnsat; cases hnsat
            have hbv : (MPRAction.decide l).basicValid st = true := by simpa [MPRAction.basicValid, l] using hv
            have hpid : amendPiD π st (.decide l) := fun u hu => by
              dsimp only [l]; rw [π.right_inv]; dsimp only; by_contra hnot
              have hcu := hcov (π.toFun u).val (Nat.lt_of_not_ge hnot)
              simp only [π.left_inv] at hcu; rw [hcu] at hu; cases hu
            have hall1 : AllowedAction [amendPiD π, amendFirstL] st (.decide l) := by
              refine ⟨hterm, hbv, fun am ham => ?_, fun _ _ h => by cases h⟩
              rcases List.mem_cons.mp ham with rfl | ham'; exact hpid; rw [List.mem_singleton.mp ham']; trivial
            set st1 := (MPRAction.decide l).apply st
            have hdist1 : trailDistinctVars st1.tr = true := trailDistinctVars_step hdist hbv
            have hcov1 : ∀ (j : Nat) (hj : j < k + 1),
                trailHasVar st1.tr (π.invFun ⟨j, Nat.lt_of_lt_of_le hj hlt_k⟩) = true := fun j hj => by
              change (decide (l.var = π.invFun ⟨j, Nat.lt_of_lt_of_le hj hlt_k⟩) ||
                trailHasVar st.tr (π.invFun ⟨j, Nat.lt_of_lt_of_le hj hlt_k⟩)) = true
              rw [Bool.or_eq_true, dEqT]; by_cases hjk : j = k; subst hjk; exact Or.inl rfl
              exact Or.inr (hcov j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjk))
            have hl_falsifies : ∀ lt ∈ out, lt.var = v → lt.falsifiedBy (trailAssign st1.tr) = true := by
              intro lt hlt heqv
              have hassign_v : trailAssign st1.tr v = some l.sign := by
                simp [st1, MPRAction.apply, trailAssign, l, assignSet_self]
              rcases lt with ⟨u, s⟩; dsimp only at heqv; subst heqv; dsimp only [Lit.falsifiedBy]; rw [hassign_v]
              cases s with
              | true => simp [l, memBool_iff_mpr.mpr hlt]
              | false =>
                  have hnin : (⟨v, true⟩ : Lit n) ∉ out := fun hmem =>
                    (isTautology_false_iff.mp hnt ⟨v, false⟩ hlt) hmem
                  simp [l, memBool_false_iff_mpr.mpr hnin]
            have hnsat1 : clauseSatisfiedBy dR (trailAssign st1.tr) = false :=
              clauseSatisfiedBy_eq_false_iff.mpr fun lt hlt => by
                rcases hdRo lt hlt with hlo | ⟨b, hb, hne_b⟩
                · by_cases hv_lt : lt.var = v
                  · have hf := beq_iff_eq.mp (hl_falsifies lt hlo hv_lt)
                    rw [hf]; intro heq; injection heq with heq_b; cases lt.sign <;> simp at heq_b
                  · rw [show trailAssign st1.tr lt.var = trailAssign st.tr lt.var by
                      simp [st1, MPRAction.apply, trailAssign, l, assignSet_ne _ hv_lt]]
                    exact (clauseSatisfiedBy_eq_false_iff.mp hnsat) lt hlt
                · have hne_lt : lt.var ≠ v := fun heq => by
                    rw [heq, trailAssign_eq_none_of_trailHasVar_false hv] at hb; cases hb
                  rw [show trailAssign st1.tr lt.var = trailAssign st.tr lt.var by
                    simp [st1, MPRAction.apply, trailAssign, l, assignSet_ne _ hne_lt], hb]
                  intro heq; injection heq with hs; exact hne_b hs
            have hdRo1 : ∀ lt ∈ dR, lt ∈ out ∨ (∃ b, trailAssign st1.tr lt.var = some b ∧ b ≠ lt.sign) :=
              fun lt hlt => (hdRo lt hlt).elim Or.inl fun ⟨b, hb, hne_b⟩ =>
                Or.inr ⟨b, trailAssign_cons_of_distinct hdist1 hb, hne_b⟩
            have hout_cov1 : ∀ lt ∈ out, trailHasVar st1.tr lt.var = true →
                lt.falsifiedBy (trailAssign st1.tr) = true := fun lt hlt htv => by
              by_cases hv_lt : lt.var = v; exact hl_falsifies lt hlt hv_lt
              rcases Bool.or_eq_true _ _ |>.mp (htv : (decide (l.var = lt.var) || trailHasVar st.tr lt.var) = true) with
                h_eq | h_old
              · exact absurd (decide_eq_true_eq.mp h_eq).symm hv_lt
              · exact lit_falsifiedBy_cons_of_distinct hdist1 (hout_cov lt hlt h_old)
            obtain ⟨decs', hlen', hal', hdb', ⟨suf', hsl', hdec', htr'⟩, hallv', hout'⟩ :=
              fillPiDecisions_cdcl π out dR (k + 1) st1 hlt_k (by simpa [st1, MPRAction.apply] using hdR)
                (by simpa [st1, MPRAction.apply] using hne) hdist1 hcov1 hnsat1 hdRo1 hout_cov1 hnt
            refine ⟨.decide l :: decs', by simp only [lLenC]; omega, ⟨hall1, hal'⟩,
              by dsimp only [mprExec]; rw [hdb']; rfl,
              ⟨suf' ++ [⟨l, currentLevel st.tr + 1, none⟩], by simp [hsl'], fun e he => ?_,
                by rw [mprExec, List.append_assoc]; exact htr'⟩, hallv', hout'⟩
            · rcases List.mem_append.mp he with h1 | h2
              · exact hdec' e h1
              · rw [List.mem_singleton.mp h2]
private theorem validTrailFromDB_drop_to {n : Nat} {π : VarOrder n} {db : CNF n} :
    ∀ (pref : List (TrailEntry n)) (rest : List (TrailEntry n)), ValidTrailFromDB π db (pref ++ rest) →
      ValidTrailFromDB π db rest
  | [], _, h => h
  | _ :: pref, rest, h => validTrailFromDB_drop_to pref rest (validTrailFromDB_tail h)
private theorem list_getElem?_replicate_none {n : Nat} :
    ∀ (k i : Nat), i < k → (let r := List.replicate k (none : MPRLearnStep n); r[i]?) = some none
  | k + 1, 0, _ => rfl
  | k + 1, i + 1, hi => list_getElem?_replicate_none k i (by omega)
private theorem trailAssign_append_mem {n : Nat} {pref : List (TrailEntry n)}
    {tr : List (TrailEntry n)} (hd : trailDistinctVars (pref ++ tr) = true)
    {v : Fin n} {b : Bool} (ha : trailAssign tr v = some b) : trailAssign (pref ++ tr) v = some b := by
  induction pref with
  | nil => exact ha
  | cons _ _ ih => exact trailAssign_cons_of_distinct hd (ih (trailDistinctVars_tail hd))
private theorem walk_replicate_none_prefix {n : Nat} (db : CNF n) (step : MPRLearnStep n) :
    ∀ (l1 : List (TrailEntry n)) (base : List (TrailEntry n)) (cur : Clause n), (∀ e ∈ l1, e.reason? = none) →
      walkMPRLearn db (l1 ++ base) (List.replicate l1.length none ++ [step]) cur =
        walkMPRLearn db base [step] cur
  | [], _, _, _ => rfl
  | e :: r1, base, cur, hdec => by
      simp only [List.cons_append, lLenC, List.replicate_succ, walkMPRLearn]
      have hed := hdec e mSelf; simp only [hed, Option.isNone_none, Bool.true_or, ↓reduceIte]
      exact walk_replicate_none_prefix db step r1 base cur fun x hx => hdec x (mCons _ hx)
private theorem mprStepsAllowed_db_mono {n : Nat} (ams : List (Amendment n)) :
    ∀ (st : MPRState n) (acts : List (MPRAction n)) (c : Clause n),
      c ∈ st.db → mprStepsAllowed ams st acts → c ∈ (mprExec st acts).db
  | _, [], _, hc, _ => hc
  | st, act :: acts, c, hc, hval => by
      refine mprStepsAllowed_db_mono ams (act.apply st) acts c ?_ hval.2
      cases act with
      | decide _ => exact hc
      | unitProp _ _ => exact hc
      | learn w _ => dsimp only [MPRAction.apply]; split_ifs <;> exact List.mem_append.mpr (Or.inl hc)
private theorem mprStepsAllowed_trailDistinctVars {n : Nat} (ams : List (Amendment n)) :
    ∀ (st : MPRState n) (acts : List (MPRAction n)), trailDistinctVars st.tr = true → mprStepsAllowed ams st acts →
      trailDistinctVars (mprExec st acts).tr = true
  | _, [], h, _ => h
  | st, act :: acts, h, hv =>
      mprStepsAllowed_trailDistinctVars ams (act.apply st) acts
        (trailDistinctVars_step h hv.1.2.1) hv.2
private theorem piP0Step_to_firstL {n : Nat} (π : VarOrder n) (cnf : CNF n)
    (prev : List (PiP0Line n)) (s : PiP0Step n) (st : MPRState n) (hsv : s.isValid π cnf prev = true)
    (hcnf_sub : ∀ ax ∈ cnf, ax ∈ st.db) (hvt_prev : ∀ t, Sum.inr t ∈ prev → ValidTrailFromDB π st.db t)
    (hcl_prev : ∀ c, Sum.inl c ∈ prev → ∃ d ∈ st.db, clauseSetEq d c = true)
    (hnt_prev : ∀ c, Sum.inl c ∈ prev → isTautology c = false ∧ c.Nodup) (htr_empty : st.tr = [])
    (hne : ([] : Clause n) ∉ st.db) :
    ∃ acts : List (MPRAction n), acts.length ≤ n + 2 ∧ mprStepsAllowed [amendPiD π, amendFirstL] st acts ∧
      (mprExec st acts).tr = [] ∧ (∀ ax ∈ cnf, ax ∈ (mprExec st acts).db) ∧
      ((([] : Clause n) ∈ (mprExec st acts).db) ∨ (∀ c, Sum.inl c ∈ prev ++ [s.line prev] →
          ∃ d ∈ (mprExec st acts).db, clauseSetEq d c = true)) := by
  cases s with
  | axiomClause c =>
      refine ⟨[], by simp, trivial, htr_empty, hcnf_sub, Or.inr fun x hx => ?_⟩
      rcases List.mem_append.mp hx with h1 | h2
      · exact hcl_prev x h1
      · rw [lMemS] at h2
        dsimp only [PiP0Step.line] at h2; cases h2
        simp only [PiP0Step.isValid, bAnd, lAny] at hsv
        obtain ⟨ax, hax, heq⟩ := hsv.2; exact ⟨ax, hcnf_sub ax hax, clauseSetEq_symm heq⟩
  | emptyTrail => exact ⟨[], by simp, trivial, htr_empty, hcnf_sub,
    Or.inr fun x hx => (lMemA.mp hx).elim (hcl_prev x) fun h2 => by cases lMemS.mp h2⟩
  | decideTrail tIdx0 _ _ =>
      refine ⟨[], by simp, trivial, htr_empty, hcnf_sub, Or.inr fun x hx => ?_⟩; rcases lMemA.mp hx with h1 | h2
      · exact hcl_prev x h1
      · rw [lMemS] at h2; dsimp only [PiP0Step.line] at h2; cases h0 : prev[tIdx0]? with
        | none => rw [h0] at h2; cases h2
        | some l0 => cases l0 <;> rw [h0] at h2 <;> cases h2
  | unitPropTrail tIdx0 _ _ =>
      refine ⟨[], by simp, trivial, htr_empty, hcnf_sub, Or.inr fun x hx => ?_⟩; rcases lMemA.mp hx with h1 | h2
      · exact hcl_prev x h1
      · rw [lMemS] at h2; dsimp only [PiP0Step.line] at h2; cases h0 : prev[tIdx0]? with
        | none => rw [h0] at h2; cases h2
        | some l0 => cases l0 <;> rw [h0] at h2 <;> cases h2
  | learnClause cLIdx cRIdx tIdx piv a out =>
      dsimp only [PiP0Step.isValid] at hsv
      rcases hL : prev[cLIdx]? with _ | (cL | _) <;> rcases hR : prev[cRIdx]? with _ | (cR | _) <;>
        rcases hT : prev[tIdx]? with _ | (_ | t) <;> first | (simp [hL, hR, hT] at hsv; done) | skip
      simp only [hL, hR, hT, bAnd, Bool.not_eq_true'] at hsv
      rcases hsv with ⟨⟨⟨⟨hnt_out, hnd_out⟩, hres⟩, hf_out⟩, hpiv⟩
      obtain ⟨dL, hdL_mem, hceqL⟩ := hcl_prev cL (List.mem_of_getElem? hL)
      obtain ⟨dR, hdR_mem, hceqR⟩ := hcl_prev cR (List.mem_of_getElem? hR)
      obtain ⟨dLIdx, dL0, hgL0, hceL0⟩ := findIdxInDB_spec (fun x => clauseSetEq x cL) st.db ⟨dL, hdL_mem, hceqL⟩
      obtain ⟨dRIdx, dR0, hgR0, hceR0⟩ := findIdxInDB_spec (fun x => clauseSetEq x cR) st.db ⟨dR, hdR_mem, hceqR⟩
      set out' := mprResolveUnit (dedupLits dR0) dL0 ⟨piv, a⟩; have hres_spec := (exactResValid_swap a).mp hres
      have hceq_out : clauseSetEq out' out = true := clauseSetEq_iff.mpr fun lt => by
        rw [mem_mprResolveUnit, hres_spec.2.2 lt]
        have h1 := clauseSetEq_iff.mp hceL0 lt; have h2 := clauseSetEq_iff.mp hceR0 lt
        have hd2 : lt ∈ dedupLits dR0 ↔ lt ∈ dR0 := lMemD
        have hneg : litNeg (⟨piv, a⟩ : Lit n) = ⟨piv, !a⟩ := rfl; rw [hneg]; tauto
      by_cases halready : st.db.any (fun c => clauseSetEq c out') = true
      · obtain ⟨dO, hdO_mem, hceqO⟩ := List.any_eq_true.mp halready
        refine ⟨[], by simp, trivial, htr_empty, hcnf_sub, Or.inr fun x hx => ?_⟩
        rcases List.mem_append.mp hx with h1 | h2
        · exact hcl_prev x h1
        · rw [lMemS] at h2; dsimp only [PiP0Step.line] at h2; cases h2
          exact ⟨dO, hdO_mem, clauseSetEq_trans hceqO hceq_out⟩
      · have hnot_in : st.db.any (fun c => clauseSetEq c out') = false := Bool.eq_false_iff.mpr halready
        have hvt_t := hvt_prev t (List.mem_of_getElem? hT); have hdist_t := validTrailFromDB_distinct hvt_t
        obtain ⟨pref, e, rest, htr_eq, _, he_lit, hpiv_lits⟩ := trailHasPivotBefore_iff.mp hpiv
        have hvt_erest : ValidTrailFromDB π st.db (e :: rest) :=
          validTrailFromDB_drop_to pref (e :: rest) (htr_eq ▸ hvt_t)
        have hvt_rest : ValidTrailFromDB π st.db rest := validTrailFromDB_tail hvt_erest
        have hdist_erest : trailDistinctVars (e :: rest) = true := validTrailFromDB_distinct hvt_erest
        have hpiv_unass_rest : trailHasVar rest piv = false := by
          simp only [trailDistinctVars, bAnd, Bool.not_eq_true'] at hdist_erest; simpa [he_lit] using hdist_erest.1
        have hdR0_mem : dR0 ∈ st.db := List.mem_of_getElem? hgR0
        have hnt_cL : isTautology cL = false := (hnt_prev cL (List.mem_of_getElem? hL)).1
        have hdR0_spec : ∀ lt ∈ dR0, lt = ⟨piv, !a⟩ ∨ lt ∈ out := fun lt hlt => by
          have hltR := (clauseSetEq_iff.mp hceR0 lt).mp hlt; by_cases heq_n : lt = ⟨piv, !a⟩; exact Or.inl heq_n
          exact Or.inr ((hres_spec.2.2 lt).mpr (Or.inr ⟨heq_n, hltR⟩))
        have hnsat_rest : ∀ suf, (∃ p0, rest = p0 ++ suf) →
            clauseSatisfiedBy dR0 (trailAssign suf) = false := fun suf ⟨p0, hp0⟩ =>
          clauseSatisfiedBy_eq_false_iff.mpr fun lt hlt => by
            rcases hdR0_spec lt hlt with rfl | hl_out
            · have hne_piv : trailHasVar suf piv = false := by
                cases hhv : trailHasVar suf piv with | false => rfl | true =>
                  obtain ⟨x, hx, hxv⟩ := trailHasVar_eq_true.mp hhv
                  have ht := trailHasVar_eq_true.mpr ⟨x, hp0 ▸ List.mem_append_right p0 hx, hxv⟩
                  rw [hpiv_unass_rest] at ht; cases ht
              rw [trailAssign_eq_none_of_trailHasVar_false hne_piv]; simp
            · have htr_full : t = (pref ++ e :: p0) ++ suf := by
                rw [htr_eq, hp0, List.append_assoc, List.cons_append]
              intro ha_sat; have ha_t := htr_full ▸ trailAssign_append_mem (htr_full ▸ hdist_t) ha_sat
              have hf_t := (Clause.falsifiedBy_iff _ _).mp hf_out lt hl_out
              rw [ha_t] at hf_t; cases lt.sign <;> simp at hf_t
        obtain ⟨acts1, hlen1, hal1, hdb1, hmap1, hdist1⟩ :=
          replaySuffix_cdcl π st htr_empty hne dR0 hdR0_mem rest hvt_rest hnsat_rest
        set st1 := mprExec st acts1
        have hcL_unit : clauseIsUnitUnder dL0 (trailAssign st1.tr) ⟨piv, a⟩ = true := by
          rw [litMap_trailAssign_eq hmap1]
          refine clauseIsUnitUnder_iff.mpr ⟨(clauseSetEq_iff.mp hceL0 _).mpr hres_spec.1,
            trailAssign_eq_none_of_trailHasVar_false hpiv_unass_rest, fun lt hlt => ?_⟩
          have hltL := (clauseSetEq_iff.mp hceL0 lt).mp hlt; by_cases heq_p : lt = ⟨piv, a⟩; exact Or.inl heq_p
          right; have hnot_opp : lt ≠ ⟨piv, !a⟩ := fun heq => by
            rw [heq] at hltL; exact absurd hltL (isTautology_false_iff.mp hnt_cL ⟨piv, a⟩ hres_spec.1)
          have hl_out : lt ∈ out := (hres_spec.2.2 lt).mpr (Or.inl ⟨heq_p, hltL⟩)
          have hl_t := (Clause.falsifiedBy_iff _ _).mp hf_out lt hl_out
          have hvar_r : trailHasVar rest lt.var = true := by
            rcases hpiv_lits lt hltL with hvp | hvr
            · exfalso; rcases lt with ⟨lv, ls⟩; dsimp only at hvp; subst hvp; cases a <;> cases ls <;>
                simp at heq_p hnot_opp
            · exact hvr
          obtain ⟨x, hx, hxv⟩ := trailHasVar_eq_true.mp hvar_r
          have ha_r := trailAssign_of_mem_distinct (validTrailFromDB_distinct hvt_rest) hx
          have hdist_pe : trailDistinctVars ((pref ++ [e]) ++ rest) = true := by
            simpa [List.append_assoc, ← htr_eq] using hdist_t
          have ha_t := trailAssign_append_mem hdist_pe ha_r
          have ha_t' : trailAssign t lt.var = some x.entryLit.sign := by
            rw [htr_eq, ← hxv]; simpa [List.append_assoc] using ha_t
          rw [ha_t'] at hl_t; have hs_eq : x.entryLit.sign = !lt.sign := by injection hl_t
          dsimp only [Lit.falsifiedBy]; rw [← hxv, ha_r, hs_eq]; simp
        have hunass_piv1 : trailHasVar st1.tr piv = false := by rw [litMap_trailHasVar_eq hmap1]; exact hpiv_unass_rest
        have hterm1 : st1.isTerminal = false := by
          simp only [MPRState.isTerminal, hdb1, Bool.or_eq_false_iff]
          refine ⟨memBool_false_iff_mpr.mpr hne, ?_⟩; by_contra hnot
          have hall : ∀ c ∈ st.db, clauseSatisfiedBy c (trailAssign st1.tr) = true := by
            cases h : st.db.all (fun c => clauseSatisfiedBy c (trailAssign st1.tr)) with
            | true => exact List.all_eq_true.mp h | false => exact absurd h hnot
          have := hall dR0 hdR0_mem; rw [litMap_trailAssign_eq hmap1, hnsat_rest rest ⟨[], rfl⟩] at this; cases this
        have hbv2 : (MPRAction.unitProp dLIdx ⟨piv, a⟩).basicValid st1 = true := by
          simp [MPRAction.basicValid, hunass_piv1, hdb1, hgL0, hcL_unit]
        have hall2 : AllowedAction [amendPiD π, amendFirstL] st1 (.unitProp dLIdx ⟨piv, a⟩) := by
          refine ⟨hterm1, hbv2, fun am ham => ?_, fun _ _ h => by cases h⟩
          rcases List.mem_cons.mp ham with rfl | ham' <;> (try rw [List.mem_singleton.mp ham']) <;> trivial
        set st2 := (MPRAction.unitProp dLIdx ⟨piv, a⟩).apply st1
        have hdist2 : trailDistinctVars st2.tr = true := trailDistinctVars_step hdist1 hbv2
        have hmap2 : st2.tr.map TrailEntry.entryLit = (e :: rest).map TrailEntry.entryLit := by
          simp [st2, MPRAction.apply, he_lit, hmap1]
        have hnsat2 : clauseSatisfiedBy dR0 (trailAssign st2.tr) = false := by
          rw [litMap_trailAssign_eq hmap2]; refine clauseSatisfiedBy_eq_false_iff.mpr fun lt hlt => ?_
          rcases hdR0_spec lt hlt with rfl | hl_out
          · have ha_piv : trailAssign (e :: rest) piv = some a := by simp [trailAssign, he_lit, assignSet_self]
            rw [ha_piv]; intro heq; injection heq with hs; cases a <;> simp at hs
          · intro ha_sat; have ha_t := htr_eq ▸ trailAssign_append_mem (htr_eq ▸ hdist_t) ha_sat
            have hf_t := (Clause.falsifiedBy_iff _ _).mp hf_out lt hl_out; rw [ha_t] at hf_t
            cases lt.sign <;> simp at hf_t
        have hdRo2 : ∀ lt ∈ dR0, lt ∈ out' ∨ (∃ b, trailAssign st2.tr lt.var = some b ∧ b ≠ lt.sign) := fun lt hlt => by
          rcases hdR0_spec lt hlt with rfl | hl_out
          · refine Or.inr ⟨a, ?_, by cases a <;> simp⟩
            rw [litMap_trailAssign_eq hmap2]; simp [trailAssign, he_lit, assignSet_self]
          · exact Or.inl ((clauseSetEq_iff.mp hceq_out lt).mpr hl_out)
        have hout_cov2 : ∀ lt ∈ out',
            trailHasVar st2.tr lt.var = true → lt.falsifiedBy (trailAssign st2.tr) = true := by
          intro lt hlt htv; rw [litMap_trailHasVar_eq hmap2] at htv; rw [litMap_trailAssign_eq hmap2]
          have hf_t := (Clause.falsifiedBy_iff _ _).mp hf_out lt ((clauseSetEq_iff.mp hceq_out lt).mp hlt)
          obtain ⟨x, hx, hxv⟩ := trailHasVar_eq_true.mp htv; have ha_er := trailAssign_of_mem_distinct hdist_erest hx
          have ha_t := trailAssign_append_mem (htr_eq ▸ hdist_t) ha_er
          rw [htr_eq, ← hxv, ha_t] at hf_t; have hs_eq : x.entryLit.sign = !lt.sign := by injection hf_t
          dsimp only [Lit.falsifiedBy]; rw [← hxv, ha_er, hs_eq]; simp
        have hnt_out' : isTautology out' = false := by rw [isTautology_congr hceq_out]; exact hnt_out
        obtain ⟨decs, hlen_d, hal_d, hdb_d, ⟨suf, hsl_d, hdec_d, htr_d⟩, _, hout_d⟩ :=
          fillPiDecisions_cdcl π out' dR0 0 st2 (Nat.zero_le _)
            (by simpa [st2, MPRAction.apply, hdb1] using hdR0_mem)
            (by simpa [st2, MPRAction.apply, hdb1] using hne)
            hdist2 (fun j hj => by omega) hnsat2 hdRo2 hout_cov2 hnt_out'
        set st3 := mprExec st2 decs
        have hdist3 : trailDistinctVars st3.tr = true := mprStepsAllowed_trailDistinctVars _ st2 decs hdist2 hal_d
        have hlen3_bound : acts1.length + 1 + decs.length + 1 ≤ n + 2 := by
          have hle := trail_length_le_of_nodup (trailDistinctVars_nodup hdist3)
          have hst3_len : st3.tr.length = suf.length + st2.tr.length := by rw [htr_d, lLenA]
          have hst2_len : st2.tr.length = st1.tr.length + 1 := by simp [st2, MPRAction.apply]
          have hlen_st1 : st1.tr.length = rest.length := by simpa using congrArg List.length hmap1
          omega
        have hdR0_falsified3 : dR0.falsifiedBy (trailAssign st3.tr) = true :=
          (Clause.falsifiedBy_iff _ _).mpr fun lt hlt => by
            rcases hdRo2 lt hlt with hlo | ⟨b, hb, hne_b⟩
            · exact beq_iff_eq.mp (hout_d lt hlo)
            · have h1 := trailAssign_append_mem (htr_d ▸ hdist3) hb
              rw [htr_d, h1]; cases lb : lt.sign <;> cases b <;> simp_all
        have hdb3 : st3.db = st.db := by rw [hdb_d]; exact hdb1
        have hwalk3 : walkMPRLearn st3.db st3.tr
            (List.replicate suf.length none ++ [some (dLIdx, out')]) (dedupLits dR0) = some out' := by
          rw [htr_d, walk_replicate_none_prefix st3.db (some (dLIdx, out')) suf st2.tr (dedupLits dR0) hdec_d]
          have hm_neg : memBool (litNeg ⟨piv, a⟩) (dedupLits dR0) = true := by
            refine memBool_iff_mpr.mpr (mem_dedupLits.mpr ?_); have hneg : litNeg (⟨piv, a⟩ : Lit n) = ⟨piv, !a⟩ := rfl
            rw [hneg]; exact (clauseSetEq_iff.mp hceR0 _).mpr hres_spec.2.1
          have hdb_L : st3.db[dLIdx]? = some dL0 := by rw [hdb3]; exact hgL0
          simp [st2, MPRAction.apply, walkMPRLearn, hdb_L, hm_neg, hcL_unit, out']
        have hterm3 : st3.isTerminal = false := by
          simp only [MPRState.isTerminal, hdb3, Bool.or_eq_false_iff]
          refine ⟨memBool_false_iff_mpr.mpr hne, ?_⟩; by_contra hnot
          have hall : ∀ c ∈ st.db, clauseSatisfiedBy c (trailAssign st3.tr) = true := by
            cases h : st.db.all (fun c => clauseSatisfiedBy c (trailAssign st3.tr)) with
            | true => exact List.all_eq_true.mp h | false => exact absurd h hnot
          obtain ⟨lt, hlt, ha⟩ := clauseSatisfiedBy_eq_true_iff.mp (hall dR0 hdR0_mem)
          have hf := (Clause.falsifiedBy_iff _ _).mp hdR0_falsified3 lt hlt; rw [ha] at hf; cases lt.sign <;> simp at hf
        set w : MPRLearnWitness n := ⟨dRIdx, List.replicate suf.length none ++ [some (dLIdx, out')], out'⟩
        have hw_valid : w.isValid st3 = true := by
          dsimp only [MPRLearnWitness.isValid, w]; have hdbR : st3.db[dRIdx]? = some dR0 := by rw [hdb3]; exact hgR0
          rw [hdbR]; dsimp only; rw [hdR0_falsified3, hwalk3]
          simp only [lLenA, List.length_replicate, lLenS, beq_self_eq_true,
            Bool.and_self, Bool.and_true]
          exact decide_eq_true (Nat.le_add_left 1 suf.length)
        have hfull_pre : mprStepsAllowed [amendPiD π, amendFirstL] st
            (acts1 ++ [.unitProp dLIdx ⟨piv, a⟩] ++ decs) := by
          rw [mprStepsAllowed_append, mprStepsAllowed_append, mprExec_append, mprExec]
          exact ⟨⟨hal1, hall2, trivial⟩, hal_d⟩
        have h_exec3 : mprExec st (acts1 ++ [.unitProp dLIdx ⟨piv, a⟩] ++ decs) = st3 := by
          rw [mprExec_append, mprExec_append, mprExec]; rfl
        by_cases h0 : ∃ w0 : MPRLearnWitness n,
            w0.isValid st3 = true ∧ w0.learned = [] ∧ MPRAction.basicValid st3 (.learn w0 0) = true
        · obtain ⟨w0, hw0v, hw0e, hw0b⟩ := h0
          have hall0 : AllowedAction [amendPiD π, amendFirstL] st3 (.learn w0 0) := by
            refine ⟨hterm3, hw0b, fun am ham => ?_, fun _ _ heq hne0 => ?_⟩
            · rcases List.mem_cons.mp ham with rfl | ham'; trivial
              rw [List.mem_singleton.mp ham']; exact fun h => absurd hw0e h
            · cases heq; exact absurd hw0e hne0
          have hfull_all : mprStepsAllowed [amendPiD π, amendFirstL] st
              (acts1 ++ [.unitProp dLIdx ⟨piv, a⟩] ++ decs ++ [.learn w0 0]) := by
            rw [mprStepsAllowed_append, h_exec3]; exact ⟨hfull_pre, hall0, trivial⟩
          refine ⟨acts1 ++ [.unitProp dLIdx ⟨piv, a⟩] ++ decs ++ [.learn w0 0],
            by simp only [lLenA, lLenS]; omega, hfull_all,
            by rw [mprExec_append, h_exec3, mprExec, MPRAction.apply]; simp [hw0e, mprExec],
            fun ax hax => mprStepsAllowed_db_mono _ st _ ax (hcnf_sub ax hax) hfull_all, Or.inl ?_⟩
          rw [mprExec_append, h_exec3, mprExec, MPRAction.apply]
          simp only [hw0e, List.isEmpty_nil, ↓reduceIte, mprExec]; exact List.mem_append.mpr (Or.inr mSelf)
        · have h_emp : out' ≠ [] := fun he => h0 ⟨w, hw_valid, he, by
            dsimp only [MPRAction.basicValid]; rw [hw_valid]; simp [w, he]⟩
          have hnf0 : out'.falsifiedBy (trailAssign (trailPrefix 0 st3.tr)) = false := by
            have hpref0 : trailPrefix 0 st3.tr = [] := by simp [trailPrefix]
            rw [hpref0]; refine Bool.eq_false_iff.mpr fun hf => h_emp ?_; cases h : out' with
            | nil => rfl
            | cons l0 _ => cases (Clause.falsifiedBy_iff _ _).mp (h ▸ hf) l0 mSelf
          have heis : w.learned.isEmpty = false := by
            dsimp only [w]; cases h : out' with | nil => exact absurd h h_emp | cons _ _ => rfl
          have hbv3 : (MPRAction.learn w 0).basicValid st3 = true := by
            dsimp only [MPRAction.basicValid]; rw [hw_valid, heis]
            dsimp only [w, Bool.false_eq_true, ↓reduceIte]; rw [hdb3, hnot_in, hnf0]; rfl
          have hamF : amendFirstL st3 (.learn w 0) := fun _ => ⟨suf.length, dLIdx, out', by simp [w], fun i hi => by
              dsimp only [w]; rw [gAppL (by simp; omega)]
              exact list_getElem?_replicate_none suf.length i hi,
              by dsimp only [w]; rw [gAppR (by simp),
                List.length_replicate, Nat.sub_self, List.getElem?_cons_zero]⟩
          have hall3 : AllowedAction [amendPiD π, amendFirstL] st3 (.learn w 0) := by
            refine ⟨hterm3, hbv3, fun am ham => ?_, fun _ _ h _ => ?_⟩
            · rcases List.mem_cons.mp ham with rfl | ham'; trivial; rw [List.mem_singleton.mp ham']; exact hamF
            · cases h; exact h0
          have hfull_all : mprStepsAllowed [amendPiD π, amendFirstL] st
              (acts1 ++ [.unitProp dLIdx ⟨piv, a⟩] ++ decs ++ [.learn w 0]) := by
            rw [mprStepsAllowed_append, h_exec3]; exact ⟨hfull_pre, hall3, trivial⟩
          refine ⟨acts1 ++ [.unitProp dLIdx ⟨piv, a⟩] ++ decs ++ [.learn w 0],
            by simp only [lLenA, lLenS]; omega, hfull_all,
            by rw [mprExec_append, h_exec3, mprExec, MPRAction.apply]; simp [w, heis, trailPrefix, mprExec],
            fun ax hax => mprStepsAllowed_db_mono _ st _ ax (hcnf_sub ax hax) hfull_all, Or.inr fun x hx => ?_⟩
          rcases List.mem_append.mp hx with h1 | h2
          · obtain ⟨d, hd, hce⟩ := hcl_prev x h1; exact ⟨d, mprStepsAllowed_db_mono _ st _ d hd hfull_all, hce⟩
          · rw [lMemS] at h2; dsimp only [PiP0Step.line] at h2; cases h2
            refine ⟨out', ?_, hceq_out⟩; rw [mprExec_append, h_exec3, mprExec, MPRAction.apply]
            simp only [w, heis, Bool.false_eq_true, ↓reduceIte, mprExec]; exact List.mem_append.mpr (Or.inr mSelf)
private theorem piP0Steps_to_firstL {n : Nat} (π : VarOrder n) (cnf : CNF n) :
    ∀ (ss : List (PiP0Step n)) (prev : List (PiP0Line n)) (st : MPRState n), piP0StepsValid π cnf prev ss = true →
      (∀ c, Sum.inl c ∈ prev → isTautology c = false ∧ c.Nodup) →
      (∀ t, Sum.inr t ∈ prev → ValidTrailFromDB π (cnf ++ prev.filterMap (Sum.elim some (fun _ => none))) t) →
      (∀ c, Sum.inl c ∈ prev → ∃ d ∈ (cnf ++ prev.filterMap (Sum.elim some (fun _ => none))), clauseSetEq d c = true) →
      (∀ ax ∈ cnf, ax ∈ st.db) → (∀ t, Sum.inr t ∈ prev → ValidTrailFromDB π st.db t) →
      (∀ c, Sum.inl c ∈ prev → ∃ d ∈ st.db, clauseSetEq d c = true) → st.tr = [] →
      ((([] : Clause n) ∈ st.db) ∨ (∃ c, Sum.inl c ∈ piP0Exec prev ss ∧ c = [])) →
      ∃ acts : List (MPRAction n), acts.length ≤ (n + 2) * ss.length ∧
        mprStepsAllowed [amendPiD π, amendFirstL] st acts ∧
        ([] : Clause n) ∈ (mprExec st acts).db
  | [], prev, st, _, _, _, _, _, _, hcl, _, hor => by
      rcases hor with hst | ⟨c, hc, rfl⟩
      · exact ⟨[], by simp, trivial, hst⟩
      · obtain ⟨d, hd, hce⟩ := hcl [] hc
        have hdn : d = [] := by cases d with
          | nil => rfl
          | cons l _ => have hm := (clauseSetEq_iff.mp hce l).mp mSelf; cases hm
        exact ⟨[], by simp, trivial, hdn ▸ hd⟩
  | s :: ss, prev, st, hv, hnt, hvt_orig, hmem_orig, hcnf, hvt, hcl, htr, hor => by
      by_cases hn_st : ([] : Clause n) ∈ st.db
      · exact ⟨[], by simp, trivial, hn_st⟩
      · have hv_split := hv
        simp only [piP0StepsValid, bAnd] at hv_split; have hsv := hv_split.1
        obtain ⟨acts1, hl1, hal1, htr1, hcnf1, hres1⟩ :=
          piP0Step_to_firstL π cnf prev s st hsv hcnf hvt hcl hnt htr hn_st
        set st1 := mprExec st acts1
        have hstep_inv := piP0StepsValid_validTrail_inv (prev := prev) (ss := [s]) hnt hvt_orig hmem_orig
          (by simp [piP0StepsValid, hsv])
        have hnt1 := hstep_inv.1
        have hvt_orig1 : ∀ t, Sum.inr t ∈ prev ++ [s.line prev] →
            ValidTrailFromDB π (cnf ++ (prev ++ [s.line prev]).filterMap (Sum.elim some (fun _ => none)))
              t := by
          simpa [piP0Exec] using hstep_inv.2.1
        have hmem_orig1 : ∀ c, Sum.inl c ∈ prev ++ [s.line prev] →
            ∃ d ∈ (cnf ++ (prev ++ [s.line prev]).filterMap (Sum.elim some (fun _ => none))),
              clauseSetEq d c = true := by
          simpa [piP0Exec] using hstep_inv.2.2
        rcases hres1 with hnil1 | hcl1
        · refine ⟨acts1, ?_, hal1, hnil1⟩
          have hle1 : n + 2 ≤ (n + 2) * (ss.length + 1) := Nat.le_mul_of_pos_right (n + 2) (Nat.succ_pos _)
          simp only [lLenC]; omega
        · have hvt1 : ∀ t, Sum.inr t ∈ prev ++ [s.line prev] → ValidTrailFromDB π st1.db t := by
            intro t ht; have h1 := hvt_orig1 t ht
            refine validTrailFromDB_mono (fun x hx => ?_) h1; rcases List.mem_append.mp hx with h_cnf | h_pf
            · exact ⟨x, hcnf1 x h_cnf, clauseSetEq_refl x⟩
            · rw [List.mem_filterMap] at h_pf
              obtain ⟨ln, hln, hsel⟩ := h_pf; cases ln with
              | inr _ => simp [Sum.elim] at hsel
              | inl c0 => simp only [Sum.elim, Option.some.injEq] at hsel; rw [← hsel]; exact hcl1 c0 hln
          have hor1 : ([] : Clause n) ∈ st1.db ∨ ∃ c, Sum.inl c ∈ piP0Exec (prev ++ [s.line prev]) ss ∧ c = [] := by
            rcases hor with hst | ⟨c, hc, heq⟩
            · exact absurd hst hn_st
            · right; exact ⟨c, by simpa [piP0Exec] using hc, heq⟩
          obtain ⟨acts2, hl2, hal2, href2⟩ := piP0Steps_to_firstL π cnf ss (prev ++ [s.line prev]) st1
            hv_split.2 hnt1 hvt_orig1 hmem_orig1 hcnf1 hvt1 hcl1 htr1 hor1
          refine ⟨acts1 ++ acts2, ?_, (mprStepsAllowed_append _ _ _ _).mpr ⟨hal1, hal2⟩,
            by simpa [mprExec_append] using href2⟩
          simp only [lLenA, lLenC]
          have : (n + 2) * (ss.length + 1) = (n + 2) * ss.length + (n + 2) := by ring
          omega
private theorem piP0_to_firstL_ex {n : Nat} {π : VarOrder n} {cnf : CNF n} (P : PiP0Proof π cnf) :
    ∃ acts : List (MPRAction n), acts.length ≤ (n + 2) * P.steps.length ∧
      mprStepsAllowed [amendPiD π, amendFirstL] { db := cnf, tr := [] } acts ∧
      ([] : Clause n) ∈ (mprExec { db := cnf, tr := [] } acts).db :=
  piP0Steps_to_firstL π cnf P.steps [] { db := cnf, tr := [] } P.valid
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    (fun _ h => h) (fun _ h => by cases h) (fun _ h => by cases h) rfl
    (Or.inr ⟨[], P.refuted, rfl⟩)
/-- **Direct translation `π-P₀ → CDCL(π-D, FIRST-L)` (Theorem 4.1, direction 2):**
any `PiP0Proof π cnf` is compiled to an `MPRCDCLRefutation [amendPiD π, amendFirstL] cnf` of size
at most `(n + 2) * P.size`. -/
noncomputable def piP0_to_orderedCDCLFirst {n : Nat} {π : VarOrder n} {cnf : CNF n}
    (P : PiP0Proof π cnf) : MPRCDCLRefutation [amendPiD π, amendFirstL] cnf where
  steps := Classical.choose (piP0_to_firstL_ex P)
  valid := (Classical.choose_spec (piP0_to_firstL_ex P)).2.1
  refuted := (Classical.choose_spec (piP0_to_firstL_ex P)).2.2
/-- Size bound for `piP0_to_orderedCDCLFirst`. -/
theorem piP0_to_orderedCDCLFirst_size {n : Nat} {π : VarOrder n} {cnf : CNF n} (P : PiP0Proof π cnf) :
    (piP0_to_orderedCDCLFirst P).size ≤ (n + 2) * P.size := by
  dsimp only [piP0_to_orderedCDCLFirst, MPRCDCLRefutation.size, PiP0Proof.size]
  exact (Classical.choose_spec (piP0_to_firstL_ex P)).1
/-- **`CDCL(π-D, FIRST-L)` `p`-simulates `π-P₀` (Theorem 4.1):**
`orderedCDCLFirstSystem πFam` `p`-simulates `piP0System πFam`. -/
theorem orderedCDCLFirst_p_simulates_piP0 (πFam : ∀ n : Nat, VarOrder n) :
    PSimulates (orderedCDCLFirstSystem πFam) (piP0System πFam) := by
  refine ⟨1, 2, fun {n cnf} P => ⟨piP0_to_orderedCDCLFirst P, ?_⟩⟩; have hs := piP0_to_orderedCDCLFirst_size P
  change (piP0_to_orderedCDCLFirst P).size ≤ 1 * (P.size + cnfSize cnf + n + 2) ^ 2
  set Z := P.size + cnfSize cnf + n + 2
  have hn2 : n + 2 ≤ Z := by omega
  have hp : P.size ≤ Z := by omega
  have hmul : (n + 2) * P.size ≤ Z * Z := Nat.mul_le_mul hn2 hp; rw [Nat.one_mul, Nat.pow_two]
  exact Nat.le_trans hs hmul
/-- **Theorem 4.1 (`CDCL(π-D) =_p CDCL(π-D, FIRST-L) =_p π-P₀`):**
all three systems are pairwise polynomially equivalent for every variable order family `πFam`. -/
theorem theorem_4_1_orderedCDCL_equiv_piP0 (πFam : ∀ n : Nat, VarOrder n) :
    PSimulates (orderedCDCLBaseSystem πFam) (orderedCDCLFirstSystem πFam) ∧
    PSimulates (orderedCDCLFirstSystem πFam) (piP0System πFam) ∧
    PSimulates (piP0System πFam) (orderedCDCLBaseSystem πFam) ∧
    PSimulates (orderedCDCLFirstSystem πFam) (orderedCDCLBaseSystem πFam) ∧
    PSimulates (orderedCDCLBaseSystem πFam) (piP0System πFam) ∧
    PSimulates (piP0System πFam) (orderedCDCLFirstSystem πFam) := by
  have hbf := orderedCDCLBase_p_simulates_first πFam; have hfp := orderedCDCLFirst_p_simulates_piP0 πFam
  have hpb := piP0_p_simulates_orderedCDCLBase πFam
  refine ⟨hbf, hfp, hpb, PNP.TC0Frege.PSimulates.trans hfp hpb, PNP.TC0Frege.PSimulates.trans hbf hfp,
    PNP.TC0Frege.PSimulates.trans hpb hbf⟩
/-! ## Section 2: `π-P₀ + weakening =_p GeneralRes` (Lemma 4.2 & Theorem 4.3) -/
/-- Steps of `π-P₀ + weakening`: all `PiP0Step n` rules plus clause weakening
(`weakenClause cIdx out` derives `out ⊇ c` provided `out` is non-tautological and `Nodup`). -/
inductive PiP0WeakenStep (n : Nat) where
  | base (s : PiP0Step n)
  | weakenClause (cIdx : Nat) (out : Clause n)
  deriving DecidableEq, Repr
/-- Line emitted by a `PiP0WeakenStep n` given previously emitted lines `prev`. -/
def PiP0WeakenStep.line {n : Nat} (prev : List (PiP0Line n)) : PiP0WeakenStep n → PiP0Line n
  | .base s => s.line prev
  | .weakenClause _ out => Sum.inl out
/-- Local validity predicate for `PiP0WeakenStep n` under order `π` and CNF `cnf`. -/
def PiP0WeakenStep.isValid {n : Nat} (π : VarOrder n) (cnf : CNF n) (prev : List (PiP0Line n)) : PiP0WeakenStep n → Bool
  | .base s => s.isValid π cnf prev
  | .weakenClause cIdx out =>
      match optAt prev cIdx with
      | some (Sum.inl c) => c.all (fun lt => memBool lt out) && !(isTautology out) && out.Nodup
      | _ => false
/-- Execute a `List (PiP0WeakenStep n)` starting from `prev`. -/
def piP0WeakenExec {n : Nat} : List (PiP0Line n) → List (PiP0WeakenStep n) → List (PiP0Line n)
  | prev, [] => prev
  | prev, s :: ss => piP0WeakenExec (prev ++ [s.line prev]) ss
/-- Concatenation law for `piP0WeakenExec`. -/
theorem piP0WeakenExec_append {n : Nat} (prev : List (PiP0Line n)) (s₁ s₂ : List (PiP0WeakenStep n)) :
    piP0WeakenExec prev (s₁ ++ s₂) = piP0WeakenExec (piP0WeakenExec prev s₁) s₂ := by
  induction s₁ generalizing prev with
  | nil => rfl
  | cons _ _ ih => exact ih _
/-- Safe `optAt` append-left lift from an existing element proof. -/
private theorem getElem?_append_left_some {α : Type} {xs : List α} (ys : List α)
    {i : Nat} {x : α} (h : optAt xs i = some x) : optAt (xs ++ ys) i = some x := by
  dsimp only [optAt] at h ⊢; rw [gAppL (List.getElem?_eq_some_iff.mp h).1]; exact h
/-- Prefix indexing invariance for `piP0WeakenExec`. -/
theorem piP0WeakenExec_getElem?_prefix {n : Nat} :
    ∀ (prev : List (PiP0Line n)) (ss : List (PiP0WeakenStep n)) {i : Nat} {x : PiP0Line n},
      optAt prev i = some x → optAt (piP0WeakenExec prev ss) i = some x
  | _, [], _, _, h => h
  | prev, s :: ss, _, _, h => piP0WeakenExec_getElem?_prefix (prev ++ [s.line prev]) ss (getElem?_append_left_some _ h)
/-- Validity of a `List (PiP0WeakenStep n)` sequence relative to `π`, `cnf`, and prefix `prev`. -/
def piP0WeakenStepsValid {n : Nat} (π : VarOrder n) (cnf : CNF n) : List (PiP0Line n) → List (PiP0WeakenStep n) → Bool
  | _, [] => true
  | prev, s :: ss => s.isValid π cnf prev && piP0WeakenStepsValid π cnf (prev ++ [s.line prev]) ss
/-- Concatenation law for `piP0WeakenStepsValid`. -/
theorem piP0WeakenStepsValid_append {n : Nat} (π : VarOrder n) (cnf : CNF n)
    (prev : List (PiP0Line n)) (s₁ s₂ : List (PiP0WeakenStep n)) : piP0WeakenStepsValid π cnf prev (s₁ ++ s₂) =
      (piP0WeakenStepsValid π cnf prev s₁ && piP0WeakenStepsValid π cnf (piP0WeakenExec prev s₁) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp [piP0WeakenStepsValid, piP0WeakenExec]
  | cons _ _ ih => simp only [List.cons_append, piP0WeakenStepsValid, piP0WeakenExec, ih, Bool.and_assoc]
/-- `Iff` form of `piP0WeakenStepsValid_append`. -/
theorem piP0WeakenStepsValid_append_true {n : Nat} {π : VarOrder n} {cnf : CNF n}
    {prev : List (PiP0Line n)} {s₁ s₂ : List (PiP0WeakenStep n)} : piP0WeakenStepsValid π cnf prev (s₁ ++ s₂) = true ↔
      piP0WeakenStepsValid π cnf prev s₁ = true ∧ piP0WeakenStepsValid π cnf (piP0WeakenExec prev s₁) s₂ = true := by
  rw [piP0WeakenStepsValid_append, bAnd]
/-- Valid `π-P₀ + weakening` refutation deriving the empty clause `Sum.inl []`. -/
structure PiP0WeakenProof {n : Nat} (π : VarOrder n) (cnf : CNF n) where
  steps : List (PiP0WeakenStep n)
  valid : piP0WeakenStepsValid π cnf [] steps = true
  refuted : Sum.inl ([] : Clause n) ∈ piP0WeakenExec [] steps
/-- Proof size `P.steps.length` of a `PiP0WeakenProof`. -/
def PiP0WeakenProof.size {n : Nat} {π : VarOrder n} {cnf : CNF n} (P : PiP0WeakenProof π cnf) : Nat := P.steps.length
private theorem piP0Weaken_sound_inv {n : Nat} (π : VarOrder n) (cnf : CNF n)
    (a : Assignment n) (ha : CNF.eval cnf a = true) :
    ∀ (ss : List (PiP0WeakenStep n)) (prev : List (PiP0Line n)), piP0WeakenStepsValid π cnf prev ss = true →
      (∀ c, Sum.inl c ∈ prev → Clause.eval c a = true) → (∀ t, Sum.inr t ∈ prev → trailDistinctVars t = true) →
      ∀ c, Sum.inl c ∈ piP0WeakenExec prev ss → Clause.eval c a = true
  | [], _, _, hcl, _, c, hc => hcl c hc
  | s :: ss, prev, hv, hcl, htr, c, hc => by
      simp only [piP0WeakenStepsValid, bAnd] at hv
      have hs := hv.1; cases s with
      | base s0 =>
          have hsv0 : piP0StepsValid π cnf prev [s0] = true := by simp only [piP0StepsValid, Bool.and_true]; exact hs
          have hi := piP0StepsValid_sound_eval (n := n) (π := π) (cnf := cnf) ha hcl htr hsv0
          exact piP0Weaken_sound_inv π cnf a ha ss (prev ++ [PiP0WeakenStep.line prev (.base s0)])
            hv.2 (by simpa [piP0Exec, PiP0WeakenStep.line] using hi.1)
            (by simpa [piP0Exec, PiP0WeakenStep.line] using hi.2) c hc
      | weakenClause cIdx out =>
          dsimp only [PiP0WeakenStep.isValid, PiP0WeakenStep.line, optAt] at hs; cases hC : prev[cIdx]? with
          | none => simp [hC] at hs
          | some lC => cases lC with
            | inr _ => simp [hC] at hs
            | inl c0 =>
                simp only [hC, bAnd, Bool.not_eq_true', dEqT] at hs
                have hsub : ∀ lt ∈ c0, lt ∈ out := fun lt hlt => memBool_iff_mpr.mp (List.all_eq_true.mp hs.1.1 lt hlt)
                refine piP0Weaken_sound_inv π cnf a ha ss (prev ++ [Sum.inl out]) hv.2
                  (fun d hd => ?_) (fun t0 ht0 => ?_) c hc
                · rcases List.mem_append.mp hd with h1 | h2
                  · exact hcl d h1
                  · injection (List.mem_singleton.mp h2) with hd_eq
                    cases hd_eq
                    obtain ⟨lt, hlt, htrue⟩ := List.any_eq_true.mp (hcl c0 (List.mem_of_getElem? hC))
                    exact List.any_eq_true.mpr ⟨lt, hsub lt hlt, htrue⟩
                · rcases List.mem_append.mp ht0 with h1 | h2
                  · exact htr t0 h1
                  · simp at h2
/-- Choice-free soundness of `PiP0WeakenProof`: every refutation certifies `cnf.Unsatisfiable`. -/
theorem piP0Weaken_sound {n : Nat} {π : VarOrder n} {cnf : CNF n} (P : PiP0WeakenProof π cnf) : cnf.Unsatisfiable := by
  intro a; cases hev : CNF.eval cnf a with
  | false => rfl
  | true =>
      exfalso; have h0 := piP0Weaken_sound_inv π cnf a hev P.steps [] P.valid
        (fun _ h => by cases h) (fun _ h => by cases h) [] P.refuted
      simp [Clause.eval] at h0
/-- `π-P₀ + weakening` packaged as a `CNFProofSystem`. -/
def piP0WeakenSystem (πFam : ∀ n : Nat, VarOrder n) : CNFProofSystem where
  Proof := fun {n} cnf => PiP0WeakenProof (πFam n) cnf
  size := (·.size)
  sound := (piP0Weaken_sound ·)
/-- Embed any valid `PiP0Step` sequence verbatim into `PiP0WeakenStep` via `.base`. -/
theorem piP0Steps_to_piP0Weaken {n : Nat} (π : VarOrder n) (cnf : CNF n) :
    ∀ (ss : List (PiP0Step n)) (prev : List (PiP0Line n)), piP0StepsValid π cnf prev ss = true →
      piP0WeakenStepsValid π cnf prev (ss.map .base) = true ∧
      piP0WeakenExec prev (ss.map .base) = piP0Exec prev ss
  | [], _, _ => ⟨rfl, rfl⟩
  | s :: ss, prev, hv => by
      simp only [piP0StepsValid, bAnd] at hv
      obtain ⟨ih1, ih2⟩ := piP0Steps_to_piP0Weaken π cnf ss (prev ++ [s.line prev]) hv.2
      exact ⟨by simp [piP0WeakenStepsValid, PiP0WeakenStep.isValid, PiP0WeakenStep.line, hv.1, ih1],
        by simpa [piP0WeakenExec, piP0Exec, PiP0WeakenStep.line] using ih2⟩
private theorem dagStepsValid_take {n : Nat} (cnf : CNF n) :
    ∀ (k : Nat) (prev : List (Clause n)) (ds : List (DAGResStep n)),
      dagStepsValid cnf prev ds = true → dagStepsValid cnf prev (ds.take k) = true
  | 0, _, _, _ => rfl
  | _ + 1, _, [], _ => rfl
  | k + 1, prev, d :: ds, hv => by
      simp only [List.take_succ_cons, dagStepsValid, bAnd] at hv ⊢
      exact ⟨hv.1, dagStepsValid_take cnf k (prev ++ [d.clause]) ds hv.2⟩
private theorem idxMap_trail_step {n : Nat} {prev : List (PiP0Line n)} {prevD : List (Clause n)}
    {idxMap : List (Option Nat)} (hlen : idxMap.length = prev.length) (hmap : ∀ i c, optAt prev i = some (Sum.inl c) →
      ∃ j < prevD.length, idxMap.getD i none = some j ∧ optAt prevD j = some c) (t : List (TrailEntry n)) :
    ∀ i c, optAt (prev ++ [Sum.inr t]) i = some (Sum.inl c) →
      ∃ j < prevD.length, (idxMap ++ [none]).getD i none = some j ∧ optAt prevD j = some c := by
  intro i c hi; dsimp only [optAt] at hi; by_cases hlt : i < prev.length
  · rw [gAppL hlt] at hi
    obtain ⟨j1, hj1, hm1, hd1⟩ := hmap i c hi
    exact ⟨j1, hj1, by rw [getD_append_left' idxMap [none] none (hlen ▸ hlt)]; exact hm1, hd1⟩
  · have hip : i = prev.length := by
      have hle := (List.getElem?_eq_some_iff.mp hi).1; simp only [lLenA, lLenS] at hle; omega
    subst hip; rw [gAppR (Nat.le_refl _), Nat.sub_self] at hi; cases hi
private theorem idxMap_clause_step {n : Nat} {prev : List (PiP0Line n)} {prevD extra : List (Clause n)}
    {idxMap : List (Option Nat)} {cOut : Clause n} (hlen : idxMap.length = prev.length)
    (hmap : ∀ i c, optAt prev i = some (Sum.inl c) →
      ∃ j < prevD.length, idxMap.getD i none = some j ∧ optAt prevD j = some c)
    (jNew : Nat) (hjlt : jNew < (prevD ++ extra).length) (hjget : optAt (prevD ++ extra) jNew = some cOut) :
    ∀ i c, optAt (prev ++ [Sum.inl cOut]) i = some (Sum.inl c) → ∃ j < (prevD ++ extra).length,
        (idxMap ++ [some jNew]).getD i none = some j ∧ optAt (prevD ++ extra) j = some c := by
  intro i c hi; dsimp only [optAt] at hi; by_cases hlt : i < prev.length
  · rw [gAppL hlt] at hi
    obtain ⟨j1, hj1, hm1, hd1⟩ := hmap i c hi
    exact ⟨j1, by simp only [lLenA]; omega,
      by rw [getD_append_left' idxMap [some jNew] none (hlen ▸ hlt)]; exact hm1,
      getElem?_append_left_some _ hd1⟩
  · have hip : i = prev.length := by
      have hle := (List.getElem?_eq_some_iff.mp hi).1; simp only [lLenA, lLenS] at hle; omega
    subst hip; rw [gHere] at hi
    injection hi with heq; cases heq
    exact ⟨jNew, hjlt, by rw [← hlen, getD_append_self]; rfl, hjget⟩
private theorem piP0Weaken_to_dagSteps {n : Nat} (π : VarOrder n) (cnf : CNF n) :
    ∀ (ss : List (PiP0WeakenStep n)) (prev : List (PiP0Line n)) (prevD : List (Clause n))
      (idxMap : List (Option Nat)),
      piP0WeakenStepsValid π cnf prev ss = true → idxMap.length = prev.length →
      (∀ i c, optAt prev i = some (Sum.inl c) →
        ∃ j < prevD.length, idxMap.getD i none = some j ∧ optAt prevD j = some c) →
      ∃ ds : List (DAGResStep n), ds.length ≤ 2 * ss.length ∧ dagStepsValid cnf prevD ds = true ∧
        ∀ c, Sum.inl c ∈ piP0WeakenExec prev ss →
          ∃ j < (prevD ++ ds.map DAGResStep.clause).length, optAt (prevD ++ ds.map DAGResStep.clause) j = some c
  | [], _, prevD, _, _, _, hmap => by
      refine ⟨[], by simp, rfl, fun c hc => ?_⟩; obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hc
      obtain ⟨j, hj, _, hdj⟩ := hmap i c (by rw [← hget]; exact gEl hi)
      exact ⟨j, by simpa using hj, by simpa [optAt] using hdj⟩
  | s :: ss, prev, prevD, idxMap, hv, hlen, hmap => by
      simp only [piP0WeakenStepsValid, bAnd] at hv; have hs := hv.1; cases s with
      | weakenClause cIdx out =>
          dsimp only [PiP0WeakenStep.isValid, PiP0WeakenStep.line, optAt] at hs
          rcases hC : prev[cIdx]? with _ | (c0 | _) <;> first | (simp [hC] at hs; done) | skip
          simp only [hC, bAnd, Bool.not_eq_true', dEqT] at hs; obtain ⟨j, _, _, hdj⟩ := hmap cIdx c0 hC
          have hstep : (DAGResStep.weaken j out).isValid cnf prevD = true := by
            simp only [DAGResStep.isValid, show prevD[j]? = some c0 from hdj, lAll, dEqT]
            exact fun lt hlt => memBool_iff_mpr.mp (List.all_eq_true.mp hs.1.1 lt hlt)
          have hmap1 := idxMap_clause_step (extra := [out]) hlen hmap prevD.length (by simp)
            (by simp only [optAt]; rw [gAppR (Nat.le_refl _),
              Nat.sub_self, List.getElem?_cons_zero])
          obtain ⟨ds, _, hds_val, hds_cov⟩ := piP0Weaken_to_dagSteps π cnf ss
            (prev ++ [Sum.inl out]) (prevD ++ [out]) (idxMap ++ [some prevD.length]) hv.2 (by simp [hlen]) hmap1
          refine ⟨.weaken j out :: ds, by simp; omega,
            by simpa [dagStepsValid, hstep, DAGResStep.clause] using hds_val, fun c hc => ?_⟩
          simpa only [piP0WeakenExec, PiP0WeakenStep.line, List.map_cons, DAGResStep.clause,
            List.append_assoc, List.cons_append, List.nil_append] using hds_cov c hc
      | base s0 =>
          cases s0 with
          | emptyTrail =>
              obtain ⟨ds, _, hds_val, hds_cov⟩ :=
                piP0Weaken_to_dagSteps π cnf ss (prev ++ [Sum.inr []]) prevD (idxMap ++ [none]) hv.2 (by simp [hlen])
                  (idxMap_trail_step hlen hmap [])
              exact ⟨ds, by simp; omega, hds_val, by simpa [piP0WeakenExec, PiP0WeakenStep.line,
                PiP0Step.line] using hds_cov⟩
          | decideTrail tIdx v b =>
              dsimp only [PiP0WeakenStep.isValid, PiP0Step.isValid] at hs
              rcases hT : prev[tIdx]? with _ | (_ | t0) <;> first | (simp [hT] at hs; done) | skip
              let t1 : List (TrailEntry n) := ⟨⟨v, b⟩, currentLevel t0 + 1, none⟩ :: t0
              obtain ⟨ds, _, hds_val, hds_cov⟩ :=
                piP0Weaken_to_dagSteps π cnf ss (prev ++ [Sum.inr t1]) prevD (idxMap ++ [none]) (by simpa
                  [PiP0WeakenStep.line, PiP0Step.line, hT,
                    t1] using hv.2) (by simp [hlen]) (idxMap_trail_step hlen hmap t1)
              exact ⟨ds, by simp; omega, hds_val, fun c hc => hds_cov c (by simpa [piP0WeakenExec, PiP0WeakenStep.line,
                PiP0Step.line, hT, t1] using hc)⟩
          | unitPropTrail tIdx cIdx l =>
              dsimp only [PiP0WeakenStep.isValid, PiP0Step.isValid] at hs
              rcases hT : prev[tIdx]? with _ | (_ | t0) <;> first | (simp [hT] at hs; done) | skip
              let t1 : List (TrailEntry n) := ⟨l, currentLevel t0, some cIdx⟩ :: t0
              obtain ⟨ds, _, hds_val, hds_cov⟩ :=
                piP0Weaken_to_dagSteps π cnf ss (prev ++ [Sum.inr t1]) prevD (idxMap ++ [none]) (by simpa
                  [PiP0WeakenStep.line, PiP0Step.line, hT,
                    t1] using hv.2) (by simp [hlen]) (idxMap_trail_step hlen hmap t1)
              exact ⟨ds, by simp; omega, hds_val, fun c hc => hds_cov c (by simpa [piP0WeakenExec, PiP0WeakenStep.line,
                PiP0Step.line, hT, t1] using hc)⟩
          | axiomClause c =>
              dsimp only [PiP0WeakenStep.isValid, PiP0Step.isValid] at hs
              simp only [bAnd, lAny] at hs; obtain ⟨ax, hax, hceq⟩ := hs.2
              have hst1 : (DAGResStep.axiomClause ax).isValid cnf prevD = true := decide_eq_true hax
              have hst2 : (DAGResStep.weaken prevD.length c).isValid cnf (prevD ++ [ax]) = true := by
                simp only [DAGResStep.isValid, gAppR (Nat.le_refl _),
                  Nat.sub_self, List.getElem?_cons_zero, lAll, dEqT]
                exact fun lt hlt => (clauseSetEq_iff.mp hceq lt).mpr hlt
              have hmap1 := idxMap_clause_step (extra := [ax, c]) hlen hmap (prevD.length + 1) (by simp)
                (by simp only [optAt]; rw [gAppR (by omega),
                  show prevD.length + 1 - prevD.length = 1 by omega]; rfl)
              obtain ⟨ds, _, hds_val, hds_cov⟩ := piP0Weaken_to_dagSteps π cnf ss
                (prev ++ [Sum.inl c]) (prevD ++ [ax, c]) (idxMap ++ [some (prevD.length + 1)])
                hv.2 (by simp [hlen]) hmap1
              refine ⟨.axiomClause ax :: .weaken prevD.length c :: ds, by simp; omega, ?_, ?_⟩
              · simp only [dagStepsValid, bAnd, hst1, hst2, DAGResStep.clause, true_and]
                simpa only [List.append_assoc, List.singleton_append] using hds_val
              · intro x hx
                simpa only [piP0WeakenExec, PiP0WeakenStep.line, List.map_cons, DAGResStep.clause,
                  List.append_assoc, List.cons_append, List.nil_append] using hds_cov x hx
          | learnClause cLIdx cRIdx tIdx piv a out =>
              dsimp only [PiP0WeakenStep.isValid, PiP0Step.isValid] at hs
              rcases hL : prev[cLIdx]? with _ | (cL | _) <;> rcases hR : prev[cRIdx]? with _ | (cR | _) <;>
                rcases hT : prev[tIdx]? with _ | (_ | _) <;>
                first | (simp [hL, hR, hT] at hs; done) | skip
              simp only [hL, hR, hT, bAnd, Bool.not_eq_true', dEqT] at hs
              obtain ⟨jL, _, _, hdjL⟩ := hmap cLIdx cL hL; obtain ⟨jR, _, _, hdjR⟩ := hmap cRIdx cR hR
              have hres := (exactResValid_swap a).mp hs.1.1.2
              let i1 := if a then jL else jR; let i2 := if a then jR else jL
              have hstep : (DAGResStep.resolve piv i1 i2 out).isValid cnf prevD = true := by
                dsimp only [DAGResStep.isValid, i1, i2]
                have hdL : prevD[jL]? = some cL := hdjL; have hdR : prevD[jR]? = some cR := hdjR
                cases a <;> simp only [↓reduceIte, Bool.false_eq_true, hdL, hdR, bAnd, dEqT, lAll, Bool.or_eq_true]
                · refine ⟨⟨⟨by simpa using hres.2.1, hres.1⟩, fun lt hlt => ?_⟩, fun lt hlt => ?_⟩
                  · by_cases he : lt = ⟨piv, true⟩
                    · exact Or.inl he
                    · exact Or.inr ((hres.2.2 lt).mpr (Or.inr ⟨by simpa using he, hlt⟩))
                  · by_cases he : lt = ⟨piv, false⟩
                    · exact Or.inl he
                    · exact Or.inr ((hres.2.2 lt).mpr (Or.inl ⟨he, hlt⟩))
                · refine ⟨⟨⟨hres.1, by simpa using hres.2.1⟩, fun lt hlt => ?_⟩, fun lt hlt => ?_⟩
                  · by_cases he : lt = ⟨piv, true⟩
                    · exact Or.inl he
                    · exact Or.inr ((hres.2.2 lt).mpr (Or.inl ⟨he, hlt⟩))
                  · by_cases he : lt = ⟨piv, false⟩
                    · exact Or.inl he
                    · exact Or.inr ((hres.2.2 lt).mpr (Or.inr ⟨by simpa using he, hlt⟩))
              have hmap1 := idxMap_clause_step (extra := [out]) hlen hmap prevD.length (by simp)
                (by simp only [optAt]; rw [gAppR (Nat.le_refl _),
                  Nat.sub_self, List.getElem?_cons_zero])
              obtain ⟨ds, _, hds_val, hds_cov⟩ := piP0Weaken_to_dagSteps π cnf ss
                (prev ++ [Sum.inl out]) (prevD ++ [out]) (idxMap ++ [some prevD.length])
                hv.2 (by simp [hlen]) hmap1
              refine ⟨.resolve piv i1 i2 out :: ds, by simp; omega,
                by simpa [dagStepsValid, hstep, DAGResStep.clause] using hds_val, fun x hx => ?_⟩
              simpa only [piP0WeakenExec, PiP0WeakenStep.line, List.map_cons, DAGResStep.clause,
                List.append_assoc, List.cons_append, List.nil_append] using hds_cov x hx
/-- **`GeneralRes ≤_p π-P₀ + weakening` (Theorem 4.3, direction 1):**
`dagResSystem` `p`-simulates `piP0WeakenSystem πFam`. -/
theorem dagRes_p_simulates_piP0Weaken (πFam : ∀ n : Nat, VarOrder n) :
    PSimulates dagResSystem (piP0WeakenSystem πFam) := by
  refine ⟨2, 1, fun {n cnf} P => ?_⟩
  obtain ⟨ds, hlen, hval, hcov⟩ := piP0Weaken_to_dagSteps (πFam n) cnf P.steps [] [] [] P.valid rfl
    (fun _ _ h => by cases h)
  obtain ⟨j, hj, hget⟩ := hcov [] P.refuted; simp only [List.nil_append, List.length_map, optAt] at hj hget
  let ds' := ds.take (j + 1)
  have hlen' : ds'.length = j + 1 := by rw [List.length_take]; exact Nat.min_eq_left hj
  have hne : ds' ≠ [] := fun h => by rw [h] at hlen'; cases hlen'
  have hlast : (ds'.getLast hne).clause = [] := by
    rw [List.getLast_eq_getElem]; have hgj := (List.getElem?_eq_some_iff.mp hget).2; rw [List.getElem_map] at hgj
    have hdt : ds'[j]'(by omega) = ds[j] := List.getElem_take; simpa [hlen', hdt] using hgj
  refine ⟨⟨ds', dagStepsValid_take cnf (j + 1) [] ds hval, hne, hlast⟩, ?_⟩
  change ds'.length ≤ 2 * (P.size + cnfSize cnf + n + 2) ^ 1; rw [Nat.pow_one]
  have hds_le : ds'.length ≤ ds.length := by simp [ds', List.length_take]
  have hps : P.size = P.steps.length := rfl; omega
private theorem lemma_4_2_loop_at {n : Nat} (π : VarOrder n) (cnf : CNF n)
    (eIdx : Nat) (eC : Clause n) (tBase : List (TrailEntry n))
    (hnt_eC : isTautology eC = false) (he_fals : eC.falsifiedBy (trailAssign tBase) = true) :
    ∀ (ls : List (Lit n)) (prev : List (PiP0Line n)) (tCurIdx : Nat) (tCur : List (TrailEntry n)),
      optAt prev tCurIdx = some (Sum.inr tCur) → optAt prev eIdx = some (Sum.inl eC) → trailDistinctVars tCur = true →
      (∃ pref, tCur = pref ++ tBase) → (ls.map Lit.var).Nodup → (∀ l ∈ ls, trailHasVar tCur l.var = false) →
      ∃ ss : List (PiP0WeakenStep n), ss.length = 2 * ls.length ∧ piP0WeakenStepsValid π cnf prev ss = true ∧
        ∃ tOutIdx : Nat, ∃ tOut : List (TrailEntry n), ∃ suf : List (TrailEntry n),
          optAt (piP0WeakenExec prev ss) tOutIdx = some (Sum.inr tOut) ∧
          trailDistinctVars tOut = true ∧ tOut = suf ++ tCur ∧
          suf.map TrailEntry.entryLit = ls.reverse
  | [], _, tCurIdx, tCur, hlast, _, hdist, _, _, _ => ⟨[], by simp, rfl, tCurIdx, tCur, [], hlast, hdist, rfl, rfl⟩
  | l :: ls, prev, tCurIdx, tCur, hlast, hE, hdist, ⟨pref, htC⟩, hnd_ls, hunass => by
      have hl_unass : trailHasVar tCur l.var = false := hunass l mSelf; set e' : Clause n := dedupLits (l :: eC)
      have hnt_var : ∀ x ∈ eC, x.var ≠ l.var := fun x hx hvx => by
        have hfb := (Clause.falsifiedBy_iff _ _).mp he_fals x hx
        have ht : trailHasVar tBase x.var = true := by
          cases h : trailHasVar tBase x.var <;> simp_all [trailAssign_none_of_not_hasVar]
        obtain ⟨e, he, hve⟩ := trailHasVar_eq_true.mp ht
        have hct := trailHasVar_eq_true.mpr ⟨e, htC ▸ List.mem_append_right pref he, hve⟩
        rw [hvx, hl_unass] at hct; cases hct
      have he'_nt : isTautology e' = false := isTautology_false_iff.mpr fun x hx hneg => by
        rcases List.mem_cons.mp (mem_dedupLits.mp hx) with rfl | hx_e
        · rcases List.mem_cons.mp (mem_dedupLits.mp hneg) with heq_l | hneg_e
          · rcases x with ⟨_, (_ | _)⟩ <;> cases heq_l
          · exact hnt_var (litNeg x) hneg_e rfl
        · rcases List.mem_cons.mp (mem_dedupLits.mp hneg) with heq_l | hneg_e
          · exact hnt_var x hx_e (by rw [← heq_l]; rfl)
          · exact isTautology_false_iff.mp hnt_eC x hx_e hneg_e
      have hs1 : (PiP0WeakenStep.weakenClause eIdx e').isValid π cnf prev = true := by
        dsimp only [PiP0WeakenStep.isValid, optAt] at *; rw [show prev[eIdx]? = some (Sum.inl eC) from hE]
        simp only [bAnd, Bool.not_eq_true', dEqT, lAll, memBool_iff_mpr]
        exact ⟨⟨fun x hx => mem_dedupLits.mpr (mCons _ hx), he'_nt⟩, nodup_dedupLits _⟩
      set prev1 := prev ++ [Sum.inl e']
      have hlast1 : optAt prev1 tCurIdx = some (Sum.inr tCur) := getElem?_append_left_some _ hlast
      have hE1 : optAt prev1 eIdx = some (Sum.inl eC) := getElem?_append_left_some _ hE
      have he'_last : optAt prev1 prev.length = some (Sum.inl e') := by simp [optAt, prev1]
      have hunit : clauseIsUnitUnder e' (trailAssign tCur) l = true := by
        refine clauseIsUnitUnder_iff.mpr ⟨mem_dedupLits.mpr mSelf,
          trailAssign_none_of_not_hasVar hl_unass, fun lt hlt => ?_⟩
        rcases List.mem_cons.mp (mem_dedupLits.mp hlt) with rfl | hlte
        · exact Or.inl rfl
        · right
          have hf_c := trailAssign_append_mem (htC ▸ hdist) ((Clause.falsifiedBy_iff _ _).mp he_fals lt hlte)
          rw [← htC] at hf_c; dsimp only [Lit.falsifiedBy]; rw [hf_c]; simp
      have hs2 : (PiP0WeakenStep.base (.unitPropTrail tCurIdx prev.length l)).isValid π cnf prev1 = true := by
        dsimp only [PiP0WeakenStep.isValid, PiP0Step.isValid]
        rw [show prev1[tCurIdx]? = some (Sum.inr tCur) from hlast1,
          show prev1[prev.length]? = some (Sum.inl e') from he'_last]
        exact (bAnd _ _).mpr ⟨by simp [hl_unass], hunit⟩
      set prev2 := prev1 ++ [(PiP0WeakenStep.base (.unitPropTrail tCurIdx prev.length l)).line prev1]
      set tCur' : List (TrailEntry n) := ⟨l, currentLevel tCur, some prev.length⟩ :: tCur
      have hlast2 : optAt prev2 prev1.length = some (Sum.inr tCur') := by
        have hline2 : (PiP0WeakenStep.base (.unitPropTrail tCurIdx prev.length l)).line prev1 =
            Sum.inr tCur' := by
          dsimp only [PiP0WeakenStep.line, PiP0Step.line, tCur']
          rw [show prev1[tCurIdx]? = some (Sum.inr tCur) from hlast1]
        simp [optAt, prev2, hline2]
      have hE2 : optAt prev2 eIdx = some (Sum.inl eC) := getElem?_append_left_some _ hE1
      have hdist' : trailDistinctVars tCur' = true := by simp [tCur', trailDistinctVars, hl_unass, hdist]
      have hunass' : ∀ x ∈ ls, trailHasVar tCur' x.var = false := fun x hx => by
        have hne_v : x.var ≠ l.var := fun heq => (List.nodup_cons.mp hnd_ls).1 (heq ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)
        simpa [tCur', trailHasVar, Ne.symm hne_v] using hunass x (mCons _ hx)
      obtain ⟨ss, hsl, hsv, tOutIdx, tOut, suf, hlast_out, hdist_out, htout, hsuf_map⟩ :=
        lemma_4_2_loop_at π cnf eIdx eC tBase hnt_eC he_fals ls prev2 prev1.length tCur'
          hlast2 hE2 hdist' ⟨⟨l, currentLevel tCur, some prev.length⟩ :: pref, by simp [tCur', htC]⟩
          (List.nodup_cons.mp hnd_ls).2 hunass'
      refine ⟨.weakenClause eIdx e' :: .base (.unitPropTrail tCurIdx prev.length l) :: ss,
        by simp [hsl]; omega, ?_, tOutIdx, tOut, suf ++ [⟨l, currentLevel tCur, some prev.length⟩],
        ?_, hdist_out, by rw [htout, List.append_assoc]; rfl, by simp [hsuf_map]⟩
      · simp only [piP0WeakenStepsValid, hs1, Bool.true_and]; exact (bAnd _ _).mpr ⟨hs2, hsv⟩
      · simpa only [piP0WeakenExec, prev2, prev1, PiP0WeakenStep.line, PiP0Step.line] using hlast_out
/-- **Lemma 4.2 (`lemma_4_2_piP0Weaken_resolve`):**
derives `out` from resolvable `cL`, `cR` and trail-falsified `eC` in at most `2 * n + 1` steps. -/
theorem lemma_4_2_piP0Weaken_resolve {n : Nat} (π : VarOrder n) (cnf : CNF n)
    (prev : List (PiP0Line n)) (cLIdx cRIdx eIdx tIdx : Nat)
    (cL cR eC out : Clause n) (t : List (TrailEntry n)) (piv : Fin n) (a : Bool)
    (hL : optAt prev cLIdx = some (Sum.inl cL)) (hR : optAt prev cRIdx = some (Sum.inl cR))
    (hE : optAt prev eIdx = some (Sum.inl eC)) (hT : optAt prev tIdx = some (Sum.inr t))
    (hdist : trailDistinctVars t = true) (hpiv_unass : trailHasVar t piv = false)
    (he_fals : eC.falsifiedBy (trailAssign t) = true)
    (hnt_cL : isTautology cL = false) (hnt_cR : isTautology cR = false)
    (hnt_eC : isTautology eC = false) (hnt_out : isTautology out = false) (hnd_out : out.Nodup)
    (hres : (if a then exactResValid cL cR piv out else exactResValid cR cL piv out) = true)
    (hout_t : ∀ lt ∈ out, trailHasVar t lt.var = true → lt.falsifiedBy (trailAssign t) = true) :
    ∃ ss : List (PiP0WeakenStep n), ss.length ≤ 2 * n + 1 ∧ piP0WeakenStepsValid π cnf prev ss = true ∧
      ∃ i : Nat, optAt (piP0WeakenExec prev ss) i = some (Sum.inl out) := by
  have hres_s := (exactResValid_swap a).mp hres
  have hpiv_not_out : ∀ lt ∈ out, lt.var ≠ piv := fun lt hlt hvp => by
    rcases (hres_s.2.2 lt).mp hlt with ⟨hne1, hl1⟩ | ⟨hne2, hr1⟩
    · rcases lt with ⟨vx, (_ | _)⟩ <;> dsimp only at hvp <;> subst hvp <;> cases a <;>
        first | exact hne1 rfl | exact isTautology_false_iff.mp hnt_cL ⟨vx, _⟩ hres_s.1 hl1
    · rcases lt with ⟨vx, (_ | _)⟩ <;> dsimp only at hvp <;> subst hvp <;> cases a <;>
        first | exact hne2 rfl | exact isTautology_false_iff.mp hnt_cR ⟨vx, _⟩ hres_s.2.1 hr1
  let unassNeg := (out.filter (fun lt => !(trailHasVar t lt.var))).map litNeg; let ls := unassNeg ++ [⟨piv, a⟩]
  have hnd_u : (unassNeg.map Lit.var).Nodup := by
    have hmap_eq : unassNeg.map Lit.var =
        (out.filter (fun lt => !(trailHasVar t lt.var))).map Lit.var := by
      simp [unassNeg, List.map_map, Function.comp, litNeg_var]
    rw [hmap_eq]
    refine (hnd_out.filter _).map_on fun x hx y hy hxy => ?_
    rcases x with ⟨vx, (_ | _)⟩ <;> rcases y with ⟨vy, (_ | _)⟩ <;> dsimp only at hxy <;> subst hxy
    · rfl
    · exact absurd (List.mem_filter.mp hy).1
        (isTautology_false_iff.mp hnt_out ⟨vx, false⟩ (List.mem_filter.mp hx).1)
    · exact absurd (List.mem_filter.mp hy).1
        (isTautology_false_iff.mp hnt_out ⟨vx, true⟩ (List.mem_filter.mp hx).1)
    · rfl
  have hnd_ls : (ls.map Lit.var).Nodup := by
    rw [List.map_append]; refine List.nodup_append.mpr ⟨hnd_u, lNdS _, fun u hu v hv heq => ?_⟩
    rw [List.mem_singleton.mp hv] at heq; obtain ⟨_, hlt, rfl⟩ := List.mem_map.mp hu
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hlt
    exact hpiv_not_out o (List.mem_filter.mp ho).1 (by simpa [litNeg_var] using heq)
  have hls_len : ls.length ≤ n := by
    have hsub := nodup_length_le_of_subset _ _ hnd_ls fun v _ => List.mem_finRange v
    simpa [List.length_map, List.length_finRange] using hsub
  have hunass_ls : ∀ x ∈ ls, trailHasVar t x.var = false := fun x hx => by
    rcases List.mem_append.mp hx with h1 | h2
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp h1; simpa [litNeg_var] using (List.mem_filter.mp ho).2
    · rw [List.mem_singleton.mp h2]; exact hpiv_unass
  obtain ⟨ss1, hsl1, hsv1, tOutIdx, tOut, suf, htO, hdistO, htout, hsuf_map⟩ :=
    lemma_4_2_loop_at π cnf eIdx eC t hnt_eC he_fals ls prev tIdx t hT hE hdist ⟨[], rfl⟩ hnd_ls hunass_ls
  set prev1 := piP0WeakenExec prev ss1
  have hcL1 : optAt prev1 cLIdx = some (Sum.inl cL) := piP0WeakenExec_getElem?_prefix prev ss1 hL
  have hcR1 : optAt prev1 cRIdx = some (Sum.inl cR) := piP0WeakenExec_getElem?_prefix prev ss1 hR
  have hsuf_cons : ∃ suf0 e0, suf = e0 :: suf0 ∧ e0.entryLit = ⟨piv, a⟩ := by
    have hs_rev : (suf.map TrailEntry.entryLit) = ⟨piv, a⟩ :: unassNeg.reverse := by
      simp [ls, List.reverse_append] at hsuf_map; exact hsuf_map
    cases hsuf : suf with
    | nil => rw [hsuf] at hs_rev; cases hs_rev
    | cons e0 suf0 => rw [hsuf, List.map_cons, List.cons.injEq] at hs_rev; exact ⟨suf0, e0, rfl, hs_rev.1⟩
  obtain ⟨suf0, e0, hsuf_eq, he0_lit⟩ := hsuf_cons
  have hf_out : out.falsifiedBy (trailAssign tOut) = true := (Clause.falsifiedBy_iff _ _).mpr fun lt hlt => by
    by_cases hv : trailHasVar t lt.var = true
    · rw [htout]; exact trailAssign_append_mem (htout ▸ hdistO) (beq_iff_eq.mp (hout_t lt hlt hv))
    · have hvf : trailHasVar t lt.var = false := by cases h : trailHasVar t lt.var <;> simp_all
      have hm_suf : litNeg lt ∈ suf.map TrailEntry.entryLit := by
        rw [hsuf_map, List.mem_reverse]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨lt, List.mem_filter.mpr ⟨hlt, by simp [hvf]⟩, rfl⟩)
      obtain ⟨e', he', he'l⟩ := List.mem_map.mp hm_suf
      have ha_o := trailAssign_of_mem_distinct hdistO (htout ▸ List.mem_append_left t he')
      rw [show lt.var = e'.entryLit.var by rw [he'l, litNeg_var], ha_o, he'l]; rfl
  have hpiv_tO : trailHasPivotBefore tOut cL piv a = true := by
    refine trailHasPivotBefore_iff.mpr
      ⟨[], e0, suf0 ++ t, (by rw [htout, hsuf_eq]; rfl), fun _ h => False.elim (List.not_mem_nil h), he0_lit, ?_⟩
    intro lt hlt; by_cases hvp : lt.var = piv; exact Or.inl hvp; right
    have hl_out : lt ∈ out := (hres_s.2.2 lt).mpr (Or.inl ⟨fun h => hvp (by rw [h]), hlt⟩)
    by_cases hv : trailHasVar t lt.var = true
    · obtain ⟨e, he, hve⟩ := trailHasVar_eq_true.mp hv
      exact trailHasVar_eq_true.mpr ⟨e, List.mem_append_right suf0 he, hve⟩
    · have hvf : trailHasVar t lt.var = false := by cases h : trailHasVar t lt.var <;> simp_all
      have hs_rev : (suf.map TrailEntry.entryLit) = ⟨piv, a⟩ :: unassNeg.reverse := by
        simp [ls, List.reverse_append] at hsuf_map; exact hsuf_map
      rw [hsuf_eq, List.map_cons, List.cons.injEq] at hs_rev
      have hm_s : litNeg lt ∈ suf0.map TrailEntry.entryLit := by
        rw [hs_rev.2, List.mem_reverse]; exact List.mem_map.mpr ⟨lt, List.mem_filter.mpr ⟨hl_out, by simp [hvf]⟩, rfl⟩
      obtain ⟨e', he', he'l⟩ := List.mem_map.mp hm_s
      exact trailHasVar_eq_true.mpr ⟨e', List.mem_append_left t he', by rw [he'l, litNeg_var]⟩
  set lstep : PiP0WeakenStep n := .base (.learnClause cLIdx cRIdx tOutIdx piv a out)
  have hl_valid : lstep.isValid π cnf prev1 = true := by
    dsimp only [lstep, PiP0WeakenStep.isValid, PiP0Step.isValid, optAt] at *
    rw [show prev1[cLIdx]? = some (Sum.inl cL) from hcL1, show prev1[cRIdx]? = some (Sum.inl cR) from hcR1,
      show prev1[tOutIdx]? = some (Sum.inr tOut) from htO]; simp [hnt_out, hnd_out, hres, hf_out, hpiv_tO]
  refine ⟨ss1 ++ [lstep], by simp [hsl1]; omega,
    piP0WeakenStepsValid_append_true.mpr ⟨hsv1, by simpa [piP0WeakenStepsValid, prev1] using hl_valid⟩,
    prev1.length, by simp [optAt, piP0WeakenExec_append, piP0WeakenExec, prev1, lstep, PiP0WeakenStep.line,
      PiP0Step.line]⟩
private theorem piP0_to_piP0Weaken_size {n : Nat} {π : VarOrder n} {cnf : CNF n} (P : PiP0Proof π cnf) :
    ∃ W : PiP0WeakenProof π cnf, W.size = P.size := by
  have heq : ∀ (prev : List (PiP0Line n)) (ss : List (PiP0Step n)),
      piP0WeakenExec prev (ss.map PiP0WeakenStep.base) = piP0Exec prev ss := fun prev ss => by
    induction ss generalizing prev with
    | nil => rfl
    | cons s ss ih => simp only [List.map_cons, piP0WeakenExec, piP0Exec, PiP0WeakenStep.line, ih]
  have hv : ∀ (prev : List (PiP0Line n)) (ss : List (PiP0Step n)),
      piP0WeakenStepsValid π cnf prev (ss.map PiP0WeakenStep.base) = piP0StepsValid π cnf prev ss := fun prev ss => by
    induction ss generalizing prev with
    | nil => rfl
    | cons s ss ih => simp only [List.map_cons, piP0WeakenStepsValid, piP0StepsValid, PiP0WeakenStep.isValid,
        PiP0WeakenStep.line, ih]
  exact ⟨{ steps := P.steps.map PiP0WeakenStep.base, valid := (hv [] P.steps).trans P.valid,
           refuted := (heq [] P.steps).symm ▸ P.refuted }, by simp [PiP0WeakenProof.size, PiP0Proof.size]⟩
/-- **Theorem 2.17 (`π-P₀ =_p GeneralRes`):** `piP0System πFam` and `dagResSystem` mutually `p`-simulate
each other for every variable ordering family `πFam`. -/
theorem theorem_2_17_piP0_equiv_dagRes (πFam : ∀ n : Nat, VarOrder n) :
    PSimulates (piP0System πFam) dagResSystem ∧ PSimulates dagResSystem (piP0System πFam) := by
  refine ⟨theorem_4_10_piP0_simulates_res πFam, ?_⟩
  have hw : PSimulates (piP0WeakenSystem πFam) (piP0System πFam) := ⟨1, 1, fun {n cnf} P => by
    obtain ⟨W, hW⟩ := piP0_to_piP0Weaken_size P; refine ⟨W, ?_⟩
    show W.size ≤ 1 * (P.size + cnfSize cnf + n + 2) ^ 1; rw [Nat.pow_one, Nat.one_mul, hW]; omega⟩
  exact PNP.TC0Frege.PSimulates.trans (dagRes_p_simulates_piP0Weaken πFam) hw
/-- **Theorem 2.14 (`CDCL(π-D, FIRST-L) =_p CDCL(π-D) =_p GeneralRes =_p CDCL`):**
both `orderedCDCLFirstSystem πFam` and `orderedCDCLBaseSystem πFam` are `p`-equivalent to
`dagResSystem` and `cdclSystem` for every variable ordering family `πFam`. -/
theorem theorem_2_14_firstL_equiv_generalRes (πFam : ∀ n : Nat, VarOrder n) :
    (PSimulates (orderedCDCLFirstSystem πFam) dagResSystem ∧
     PSimulates dagResSystem (orderedCDCLFirstSystem πFam)) ∧
    (PSimulates (orderedCDCLBaseSystem πFam) cdclSystem ∧
     PSimulates cdclSystem (orderedCDCLBaseSystem πFam)) := by
  have h41 := theorem_4_1_orderedCDCL_equiv_piP0 πFam; have h217 := theorem_2_17_piP0_equiv_dagRes πFam
  have h1 := PNP.TC0Frege.PSimulates.trans h41.2.1 h217.1; have h2 := PNP.TC0Frege.PSimulates.trans h217.2 h41.2.2.2.2.2
  have hb_d := PNP.TC0Frege.PSimulates.trans h41.2.2.2.2.1 h217.1
  have hd_b := PNP.TC0Frege.PSimulates.trans h217.2 h41.2.2.1
  exact ⟨⟨h1, h2⟩, ⟨PNP.TC0Frege.PSimulates.trans hb_d cdcl_equiv_dagRes.2,
    PNP.TC0Frege.PSimulates.trans cdcl_equiv_dagRes.1 hd_b⟩⟩
/-- `piP0WeakenSystem πFam` `p`-simulates `dagResSystem` via `piP0System πFam`. -/
theorem piP0Weaken_p_simulates_dagRes (πFam : ∀ n : Nat, VarOrder n) :
    PSimulates (piP0WeakenSystem πFam) dagResSystem := by
  have hw : PSimulates (piP0WeakenSystem πFam) (piP0System πFam) := ⟨1, 1, fun {n cnf} P => by
    obtain ⟨W, hW⟩ := piP0_to_piP0Weaken_size P; refine ⟨W, ?_⟩
    show W.size ≤ 1 * (P.size + cnfSize cnf + n + 2) ^ 1; rw [Nat.pow_one, Nat.one_mul, hW]; omega⟩
  exact PNP.TC0Frege.PSimulates.trans hw (theorem_4_10_piP0_simulates_res πFam)
/-- **Theorem 4.3 (`π-P₀ + weakening =_p GeneralRes`):** `piP0WeakenSystem πFam` and `dagResSystem`
mutually `p`-simulate each other. -/
theorem theorem_4_3_piP0Weaken_equiv_dagRes (πFam : ∀ n : Nat, VarOrder n) :
    PSimulates (piP0WeakenSystem πFam) dagResSystem ∧ PSimulates dagResSystem (piP0WeakenSystem πFam) :=
  ⟨piP0Weaken_p_simulates_dagRes πFam, dagRes_p_simulates_piP0Weaken πFam⟩
/-! ## Section 5a: `k`-Robustness (`Def 5.1`) & `(w + 1)`-Trivial Trail Invariants -/
/-- **Almost-`w`-small clause (MPR19 §5):** clause `c` mentions at most one variable outside
`Var_π^w = {v | (π.toFun v).val < w}`. -/
def IsAlmostSmall {n : Nat} (π : VarOrder n) (w : Nat) (c : Clause n) : Prop :=
  ∀ l₁ ∈ c, ∀ l₂ ∈ c, w ≤ (π.toFun l₁.var).val → w ≤ (π.toFun l₂.var).val → l₁.var = l₂.var
/-- Decidable Boolean predicate equivalent to `IsAlmostSmall`. -/
def isAlmostSmallBool {n : Nat} (π : VarOrder n) (w : Nat) (c : Clause n) : Bool :=
  c.all fun l₁ => !(decide (w ≤ (π.toFun l₁.var).val)) ||
    c.all fun l₂ => !(decide (w ≤ (π.toFun l₂.var).val)) || decide (l₁.var = l₂.var)
/-- Characterization of `isAlmostSmallBool π w c = true`. -/
theorem isAlmostSmallBool_iff {n : Nat} (π : VarOrder n) (w : Nat) (c : Clause n) :
    isAlmostSmallBool π w c = true ↔ IsAlmostSmall π w c := by
  simp only [isAlmostSmallBool, lAll, Bool.or_eq_true, bNeT, dEqF, dEqT, IsAlmostSmall]
  exact ⟨fun h l₁ hl₁ l₂ hl₂ hw₁ hw₂ => (h l₁ hl₁).elim (absurd hw₁) (fun h2 => (h2 l₂ hl₂).elim (absurd hw₂) id),
    fun h l₁ hl₁ => if hw₁ : w ≤ (π.toFun l₁.var).val then Or.inr fun l₂ hl₂ =>
      if hw₂ : w ≤ (π.toFun l₂.var).val then Or.inr (h l₁ hl₁ l₂ hl₂ hw₁ hw₂) else Or.inl hw₂ else Or.inl hw₁⟩
/-- `k`-triviality for newest-first trail `t`: the earliest `min t.length k` entries on `t`
are decisions `reason? = none` on `π⁻¹(0), π⁻¹(1), ...` in exact `π`-increasing order. -/
def IsTrailKTrivial {n : Nat} (π : VarOrder n) (k : Nat) (t : List (TrailEntry n)) : Prop :=
  ∀ j, j < t.length → j < k → ∃ (hjn : j < n) (a : Bool) (lv : Nat),
    t[t.length - 1 - j]? = some ⟨⟨π.invFun ⟨j, hjn⟩, a⟩, lv, none⟩
/-- On a `k`-trivial trail of length `< k`, variable `v` appears iff `(π.toFun v).val < t.length`. -/
theorem trKTriv_hasVar {n : Nat} {π : VarOrder n} {k : Nat} {t : List (TrailEntry n)}
    (ht : IsTrailKTrivial π k t) (hlen : t.length < k) :
    ∀ v : Fin n, trailHasVar t v = true ↔ (π.toFun v).val < t.length := fun v => ⟨fun hv => by
  obtain ⟨e, he, heq⟩ := trailHasVar_eq_true.mp hv; obtain ⟨i, hi, rfl⟩ := lMemGEI.mp he; set j := t.length - 1 - i
  obtain ⟨hjn, _, _, hj⟩ := ht j (by omega) (by omega)
  rw [show t.length - 1 - j = i by omega, gEl hi] at hj; injection hj with he_eq
  have hve : v = π.invFun ⟨j, hjn⟩ := by
    have h1 : (t[i]'hi).entryLit.var = π.invFun ⟨j, hjn⟩ := by
      simpa [TrailEntry.entryLit] using congrArg (·.entryLit.var) he_eq
    rw [← heq, h1]
  rw [hve, π.right_inv]; dsimp only; omega, fun hlt => by
  obtain ⟨hjn, a, lv, hj⟩ := ht (π.toFun v).val hlt (Nat.lt_trans hlt hlen)
  have hlt_i : t.length - 1 - (π.toFun v).val < t.length := by omega
  refine trailHasVar_eq_true.mpr ⟨t[t.length - 1 - (π.toFun v).val]'hlt_i, List.getElem_mem hlt_i, ?_⟩
  rw [gEl hlt_i] at hj; injection hj with he; rw [he]; simp [π.left_inv]⟩
/-- Preserving `IsTrailKTrivial` across an ordered decision step (`isPiSmallestUnassigned`). -/
theorem trKTriv_dec {n : Nat} {π : VarOrder n} {k : Nat} {t : List (TrailEntry n)} {v : Fin n} {b : Bool}
    (ht : IsTrailKTrivial π k t) (hmin : isPiSmallestUnassigned π t v = true) :
    IsTrailKTrivial π k (⟨⟨v, b⟩, currentLevel t + 1, none⟩ :: t) := by
  intro j hj hjk; rw [lLenC] at hj; by_cases hjlt : j < t.length
  · obtain ⟨hjn, a, lv, hj0⟩ := ht j hjlt hjk; refine ⟨hjn, a, lv, ?_⟩
    rw [lLenC, show t.length + 1 - 1 - j = (t.length - 1 - j) + 1 by omega]; simpa [List.getElem?_cons_succ] using hj0
  · obtain rfl : j = t.length := by omega
    have hm := piMinI.mp hmin; have hge : t.length ≤ (π.toFun v).val := by
      by_contra hlt; rw [(trKTriv_hasVar ht hjk v).mpr (Nat.lt_of_not_ge hlt)] at hm; cases hm.1
    have htn : t.length < n := Nat.lt_of_le_of_lt hge (π.toFun v).isLt
    have hu_f : trailHasVar t (π.invFun ⟨t.length, htn⟩) = false := by
      cases hh : trailHasVar t (π.invFun ⟨t.length, htn⟩); rfl
      have := (trKTriv_hasVar ht hjk _).mp hh; simp [π.right_inv] at this
    have hle : (π.toFun v).val ≤ t.length := by have h1 := hm.2 _ hu_f; rw [π.right_inv] at h1; exact h1
    have hveq : v = π.invFun ⟨t.length, htn⟩ := π.left_inv v ▸ congrArg π.invFun (Fin.ext (Nat.le_antisymm hle hge))
    refine ⟨htn, b, currentLevel t + 1, ?_⟩; rw [lLenC, show t.length + 1 - 1 - t.length = 0 by omega]; simp [hveq]
/-- Preserving `IsTrailKTrivial π (w + 1)` across a unit propagation from a non-almost-`w`-small clause. -/
theorem trKTriv_unit {n : Nat} {π : VarOrder n} {w : Nat} {t : List (TrailEntry n)} {c : Clause n}
    {l : Lit n} {cIdx : Nat} (ht : IsTrailKTrivial π (w + 1) t)
    (hu : clauseIsUnitUnder c (trailAssign t) l = true) (hnot : ¬ IsAlmostSmall π w c) :
    IsTrailKTrivial π (w + 1) (⟨l, currentLevel t, some cIdx⟩ :: t) := by
  have hw_le : w + 1 ≤ t.length := by
    by_contra hlt; have hlt' : t.length < w + 1 := Nat.lt_of_not_ge hlt; have huf := clauseIsUnitUnder_iff.mp hu
    have lit_lt : ∀ lt ∈ c, lt ≠ l → (π.toFun lt.var).val < w := fun lt hlt_m hne => by
      have hf := (huf.2.2 lt hlt_m).resolve_left hne; have hhv : trailHasVar t lt.var = true := by
        cases hv : trailHasVar t lt.var
        · dsimp only [Lit.falsifiedBy] at hf; rw [taNone hv] at hf; cases hf
        · rfl
      have := (trKTriv_hasVar ht hlt' lt.var).mp hhv; omega
    apply hnot; intro l₁ hl₁ l₂ hl₂ hw₁ hw₂
    have he1 : l₁ = l := by by_contra hne; exact absurd (lit_lt l₁ hl₁ hne) (by omega)
    have he2 : l₂ = l := by by_contra hne; exact absurd (lit_lt l₂ hl₂ hne) (by omega)
    rw [he1, he2]
  intro j hj hjk; rw [lLenC] at hj; obtain ⟨hjn, a, lv, hj0⟩ := ht j (by omega) hjk
  refine ⟨hjn, a, lv, ?_⟩; rw [lLenC, show t.length + 1 - 1 - j = (t.length - 1 - j) + 1 by omega]
  simpa [List.getElem?_cons_succ] using hj0
/-- Every unit-propagation entry (`reason?.isSome = true`) on a `(w + 1)`-trivial trail has
`π`-rank strictly above `w` (`w + 1 ≤ (π.toFun e.entryLit.var).val`). -/
theorem unit_rank_ge_of_trailKTrivial {n : Nat} {π : VarOrder n} {w : Nat} {t : List (TrailEntry n)}
    (ht : IsTrailKTrivial π (w + 1) t) (hd : trailDistinctVars t = true) {e : TrailEntry n}
    (he : e ∈ t) (hr : e.reason?.isSome = true) : w + 1 ≤ (π.toFun e.entryLit.var).val := by
  by_contra hlt; have hlt' : (π.toFun e.entryLit.var).val < w + 1 := Nat.lt_of_not_ge hlt
  by_cases ht_len : (π.toFun e.entryLit.var).val < t.length
  · obtain ⟨hjn, a, lv, hj⟩ := ht _ ht_len hlt'; obtain ⟨i, hi, hie⟩ := lMemGEI.mp he
    have hveq : (t[i]'hi).entryLit.var = π.invFun ⟨_, hjn⟩ := by rw [hie, π.left_inv]
    have hidx : i = t.length - 1 - (π.toFun e.entryLit.var).val := by
      by_contra hne
      have hne_m := (List.nodup_iff_getElem?_ne_getElem?.mp (trailDistinctVars_nodup hd))
      let vs := t.map fun x => x.entryLit.var
      have hget_i : vs[i]? = some (π.invFun ⟨_, hjn⟩) := by simp [vs, gEl hi, hveq]
      have hget_j : vs[t.length - 1 - (π.toFun e.entryLit.var).val]? = some (π.invFun ⟨_, hjn⟩) := by
        simp only [vs, List.getElem?_map, hj]; rfl
      rcases Nat.lt_or_gt_of_ne hne with h1 | h2
      · exact hne_m i _ h1 (by simp; omega) (hget_i.trans hget_j.symm)
      · exact hne_m _ i h2 (by simp; exact hi) (hget_j.trans hget_i.symm)
    have heq_e : e = ⟨⟨π.invFun ⟨_, hjn⟩, a⟩, lv, none⟩ := oInj (by
      have hs : (t[i]? : Option (TrailEntry n)) = some e := by rw [gEl hi, hie]
      rw [hidx] at hs; exact hs.symm.trans hj)
    rw [heq_e] at hr; cases hr
  · exact absurd ((trKTriv_hasVar ht (by omega) e.entryLit.var).mp (trailHasVar_eq_true.mpr ⟨e, he, rfl⟩)) (by omega)
/-- On a `(w + 1)`-trivial trail, any `π-P₀` learning step from a non-almost-`w`-small clause resolves
on a pivot with `π`-rank strictly above `w` (`w + 1 ≤ (π.toFun piv).val`). -/
theorem trKTriv_piv_ge {n : Nat} {π : VarOrder n} {w : Nat} {t : List (TrailEntry n)} {cL : Clause n}
    {piv : Fin n} {a : Bool} (ht : IsTrailKTrivial π (w + 1) t) (hd : trailDistinctVars t = true)
    (hp : trailHasPivotBefore t cL piv a = true) (hnot : ¬ IsAlmostSmall π w cL) :
    w + 1 ≤ (π.toFun piv).val := by
  by_contra hlt; have hlt' : (π.toFun piv).val < w + 1 := Nat.lt_of_not_ge hlt
  obtain ⟨pref, e, rest, heq_t, _, he_lit, hrest⟩ := trailHasPivotBefore_iff.mp hp
  have hp_len : (π.toFun piv).val < t.length := by
    by_contra hn
    have := (trKTriv_hasVar ht (by omega) piv).mp (trailHasVar_eq_true.mpr ⟨e, heq_t ▸ lMemAR pref mSelf,
      by rw [he_lit]⟩); omega
  obtain ⟨hjn, b0, lv0, hj⟩ := ht (π.toFun piv).val hp_len hlt'
  have hpref_lt : pref.length < t.length := by rw [heq_t, lLenA, lLenC]; omega
  have hvar1 : (t[pref.length]'hpref_lt).entryLit.var = piv := by simp [heq_t, he_lit]
  have hidx : pref.length = t.length - 1 - (π.toFun piv).val := by
    by_contra hne
    have hne_m := (List.nodup_iff_getElem?_ne_getElem?.mp (trailDistinctVars_nodup hd))
    let vs := t.map fun x => x.entryLit.var
    have hget_i : vs[pref.length]? = some piv := by simp [vs, gEl hpref_lt, hvar1]
    have hget_j : vs[t.length - 1 - (π.toFun piv).val]? = some piv := by
      simp only [vs, List.getElem?_map, hj, Option.map_some, Option.some.injEq]; rw [π.left_inv]
    rcases Nat.lt_or_gt_of_ne hne with h1 | h2
    · exact hne_m _ _ h1 (by simp; omega) (hget_i.trans hget_j.symm)
    · exact hne_m _ _ h2 (by simp; exact hpref_lt) (hget_j.trans hget_i.symm)
  have hlen_rest : rest.length = (π.toFun piv).val := by
    have := congrArg List.length heq_t; simp only [lLenA, lLenC] at this; omega
  have hvars_rest : ∀ u, trailHasVar rest u = true → (π.toFun u).val < (π.toFun piv).val := fun u hu => by
    obtain ⟨er, her, hur⟩ := trailHasVar_eq_true.mp hu; obtain ⟨ir, hir, rfl⟩ := lMemGEI.mp her
    have hi_t : t[pref.length + 1 + ir]? = some (rest[ir]'hir) := by
      rw [heq_t, gAppR (by omega : pref.length ≤ pref.length + 1 + ir),
        show pref.length + 1 + ir - pref.length = ir + 1 by omega, List.getElem?_cons_succ, gEl hir]
    set jr := (π.toFun piv).val - 1 - ir; obtain ⟨hjr_n, _, _, hjr_e⟩ := ht jr (by omega) (by omega)
    rw [show t.length - 1 - jr = pref.length + 1 + ir by omega, hi_t] at hjr_e; injection hjr_e with he_eq
    have hue : u = π.invFun ⟨jr, hjr_n⟩ := by have h2 := congrArg (·.entryLit.var) he_eq; simpa [← hur] using h2
    rw [hue, π.right_inv]; dsimp only; omega
  apply hnot; intro l₁ hl₁ l₂ hl₂ hw₁ hw₂
  have hv1 : l₁.var = piv := (hrest l₁ hl₁).elim id (fun hr => by have := hvars_rest l₁.var hr; omega)
  have hv2 : l₂.var = piv := (hrest l₂ hl₂).elim id (fun hr => by have := hvars_rest l₂.var hr; omega); rw [hv1, hv2]
/-- Partial-assignment restriction `τ|_ρ` (Definition 5.1): drops clauses satisfied by `ρ` and
strips literals falsified by `ρ`. -/
def cnfRestrictAssign {n : Nat} (ρ : PartialAssign n) (cnf : CNF n) : CNF n :=
  cnf.filterMap fun c => if clauseSatisfiedBy c ρ then none else some (clauseRestrLits c ρ)
/-- **Minimal unsatisfiability (`IsMinUnsat`):** `cnf` is unsatisfiable and deleting any clause
yields a satisfiable CNF (`cnf.eraseIdx k` is satisfiable for all `k < cnf.length`). -/
def IsMinUnsat {n : Nat} (cnf : CNF n) : Prop :=
  cnf.Unsatisfiable ∧ ∀ k < cnf.length, ∃ a : Assignment n, CNF.eval (cnf.eraseIdx k) a = true
/-- Constraint `|Var(ρ) \ Var_π^w| ≤ 1`: at most one variable with `π`-rank `≥ w` is assigned in `ρ`. -/
def assignAtMostOneAbove {n : Nat} (π : VarOrder n) (w : Nat) (ρ : PartialAssign n) : Prop :=
  ∀ u v : Fin n, (ρ u).isSome = true → (ρ v).isSome = true → w ≤ (π.toFun u).val → w ≤ (π.toFun v).val → u = v
/-- **Definition 5.1 (`w`-robustness, MPR19 §5):** variable order `π` is `w`-robust for `cnf` iff
under every partial assignment `ρ` with `|Var(ρ) \ Var_π^w| ≤ 1`, (i) `cnf|_ρ` is minimally
unsatisfiable and (ii) every `v ∈ Var(ρ)` appears in some clause of `cnf` not satisfied by `ρ`. -/
def IsKRobust {n : Nat} (π : VarOrder n) (w : Nat) (cnf : CNF n) : Prop :=
  ∀ ρ : PartialAssign n, assignAtMostOneAbove π w ρ →
    IsMinUnsat (cnfRestrictAssign ρ cnf) ∧
    ∀ v : Fin n, (ρ v).isSome = true → ∃ orig ∈ cnf, clauseSatisfiedBy orig ρ = false ∧ ∃ lt ∈ orig, lt.var = v
/-- Deleting index `idx` from a list preserves membership of every element unequal to `xs[idx]`. -/
theorem mem_eraseIdx_of_ne {α : Type} {xs : List α} {idx : Nat} {x y : α} (hidx : idx < xs.length)
    (hy : xs[idx]? = some y) (hx : x ∈ xs) (hne : x ≠ y) : x ∈ xs.eraseIdx idx := by
  obtain ⟨m, hm, rfl⟩ := lMemGEI.mp hx
  have hmi : m ≠ idx := fun he => hne (by subst he; exact oInj ((gEl hm).symm.trans hy))
  rcases Nat.lt_or_gt_of_ne hmi with h1 | h2
  · exact @lMemGE _ (xs.eraseIdx idx) m _ (by rw [List.getElem?_eraseIdx_of_lt h1, gEl hm])
  · exact @lMemGE _ (xs.eraseIdx idx) (m - 1) _ (by rw [List.getElem?_eraseIdx_of_ge (by omega),
    show m - 1 + 1 = m by omega, gEl hm])
/-- Every minimally unsatisfiable CNF is duplicate-free (`cnf.Nodup`). -/
theorem minUnsat_nodup {n : Nat} {cnf : CNF n} (h : IsMinUnsat cnf) : cnf.Nodup := by
  rw [List.nodup_iff_getElem?_ne_getElem?]; intro i j hij hlt heq
  obtain ⟨a, ha⟩ := h.2 i (Nat.lt_trans hij hlt); refine absurd (h.1 a) (fun hfal => ?_)
  have hmem_i : cnf[i]'(Nat.lt_trans hij hlt) ∈ cnf.eraseIdx i := by
    have heq' : cnf[i]'(Nat.lt_trans hij hlt) = cnf[j]'hlt :=
      oInj (by rw [← gEl (Nat.lt_trans hij hlt), ← gEl hlt]; exact heq)
    rw [heq']; exact @lMemGE _ (cnf.eraseIdx i) (j - 1) _ (by rw [List.getElem?_eraseIdx_of_ge (by omega),
      show j - 1 + 1 = j by omega, gEl hlt])
  have hci := (CNF.eval_eq_true_iff _ a).mp ha _ hmem_i
  have hev_all : CNF.eval cnf a = true := (CNF.eval_eq_true_iff cnf a).mpr fun c hc => by
    by_cases hceq : c = cnf[i]'(Nat.lt_trans hij hlt)
    · exact hceq ▸ hci
    · exact (CNF.eval_eq_true_iff _ a).mp ha _ (mem_eraseIdx_of_ne (Nat.lt_trans hij hlt) (gEl _) hc hceq)
  rw [hev_all] at hfal; cases hfal
/-- Satisfaction of a restricted clause lifts directly to satisfaction of the unrestricted clause. -/
theorem clause_eval_of_restr {n : Nat} {c : Clause n} {ρ : PartialAssign n} {a : Assignment n}
    (hev : Clause.eval (clauseRestrLits c ρ) a = true) : Clause.eval c a = true := by
  obtain ⟨lt, hlt, hl⟩ := (Clause.eval_eq_true_iff _ a).mp hev
  exact (Clause.eval_eq_true_iff c a).mpr ⟨lt, (mem_clauseRestrLits.mp hlt).1, hl⟩
private theorem filterMap_nodup_inj {α β : Type} {f : α → Option β} : ∀ {xs : List α}, (xs.filterMap f).Nodup →
    ∀ {a₁ a₂ : α}, a₁ ∈ xs → a₂ ∈ xs → a₁ ≠ a₂ → ∀ {y : β}, f a₁ = some y → f a₂ = some y → False
  | [], _, _, _, h1, _, _, _, _, _ => by cases h1
  | x :: xs, hnd, a₁, a₂, h1, h2, hne, _, hf1, hf2 => by
      rcases lMemC.mp h1 with rfl | h1' <;> rcases lMemC.mp h2 with rfl | h2'
      · exact hne rfl
      · dsimp only [List.filterMap] at hnd; rw [hf1] at hnd; exact (lNdC.mp hnd).1 (lMemFM.mpr ⟨a₂, h2', hf2⟩)
      · dsimp only [List.filterMap] at hnd; rw [hf2] at hnd; exact (lNdC.mp hnd).1 (lMemFM.mpr ⟨a₁, h1', hf1⟩)
      · have hnd' : (xs.filterMap f).Nodup := by
          dsimp only [List.filterMap] at hnd; cases hfx : f x with
          | none => rw [hfx] at hnd; exact hnd
          | some _ => rw [hfx] at hnd; exact (lNdC.mp hnd).2
        exact filterMap_nodup_inj hnd' h1' h2' hne hf1 hf2
/-- Distinct unsatisfied clauses of `cnf` restrict to distinct clauses when `cnf|_ρ` is minimally unsat. -/
theorem cnfRestr_inj {n : Nat} {cnf : CNF n} {ρ : PartialAssign n} (hmu : IsMinUnsat (cnfRestrictAssign ρ cnf))
    {c₁ c₂ : Clause n} (hc₁ : c₁ ∈ cnf) (hs₁ : clauseSatisfiedBy c₁ ρ = false) (hc₂ : c₂ ∈ cnf)
    (hs₂ : clauseSatisfiedBy c₂ ρ = false) (hne : c₁ ≠ c₂) : clauseRestrLits c₁ ρ ≠ clauseRestrLits c₂ ρ := fun heq =>
  filterMap_nodup_inj (minUnsat_nodup hmu) hc₁ hc₂ hne (y := clauseRestrLits c₁ ρ) (by simp [hs₁]) (by simp [hs₂, heq])
/-! ## Section 5b: `Theorem 5.2`, `Ind_m[⊕r]` (`[MPR-E4]`), & `Theorem 5.3 / 2.15` -/
/-- Clause width contributed by a single `PiP0Step`: `clauseWidth c` on clause steps, `0` on trail steps. -/
def piP0StepWidth {n : Nat} : PiP0Step n → Nat
  | .axiomClause c => clauseWidth c
  | .learnClause _ _ _ _ _ out => clauseWidth out
  | _ => 0
/-- Maximum `clauseWidth` across a sequence of `PiP0Step`s. -/
def piP0StepsWidth {n : Nat} (ss : List (PiP0Step n)) : Nat :=
  ss.foldl (fun m s => max m (piP0StepWidth s)) 0
/-- Width (`piP0StepsWidth P.steps`) of a `PiP0Proof`. -/
def piP0ProofWidth {n : Nat} {π : VarOrder n} {cnf : CNF n} (P : PiP0Proof π cnf) : Nat :=
  piP0StepsWidth P.steps
/-- Every step in `ss` has `piP0StepWidth s ≤ piP0StepsWidth ss`. -/
theorem piP0StepWidth_le_piP0StepsWidth {n : Nat} {ss : List (PiP0Step n)} {s : PiP0Step n}
    (hs : s ∈ ss) : piP0StepWidth s ≤ piP0StepsWidth ss := by
  suffices h : ∀ (xs : List (PiP0Step n)) (init : Nat),
      (∀ x ∈ xs, piP0StepWidth x ≤ xs.foldl (fun m d => max m (piP0StepWidth d)) init) ∧
      init ≤ xs.foldl (fun m d => max m (piP0StepWidth d)) init from
    (h ss 0).1 s hs
  intro xs
  induction xs with
  | nil => intro init; refine ⟨(fun _ hx => False.elim (by cases hx)), Nat.le_refl init⟩
  | cons d ds ih =>
    intro init; obtain ⟨ih1, ih2⟩ := ih (max init (piP0StepWidth d))
    refine ⟨fun x hx => ?_, Nat.le_trans (Nat.le_max_left _ _) ih2⟩; rcases lMemC.mp hx with rfl | hmem
    · exact Nat.le_trans (Nat.le_max_right _ _) ih2
    · exact ih1 x hmem
/-- Clause emitted by a `PiP0Step`, if any (`some c` on `.axiomClause` / `.learnClause`, `none` on trail steps). -/
def piP0StepClause? {n : Nat} : PiP0Step n → Option (Clause n)
  | .axiomClause c => some c
  | .learnClause _ _ _ _ _ out => some out
  | _ => none
private theorem p0ExecLen {n : Nat} :
    ∀ (prev : List (PiP0Line n)) (ss : List (PiP0Step n)), (piP0Exec prev ss).length = prev.length + ss.length
  | _, [] => rfl
  | prev, s :: ss => by dsimp only [piP0Exec]; rw [p0ExecLen, lLenA, lLenS, lLenC]; omega
private theorem p0StepsValAt {n : Nat} (π : VarOrder n) (cnf : CNF n) :
    ∀ (ss : List (PiP0Step n)) (prev : List (PiP0Line n)) (i : Nat) (hi : i < ss.length),
      piP0StepsValid π cnf prev ss = true →
      (ss[i]'hi).isValid π cnf (piP0Exec prev (ss.take i)) = true ∧
      optAt (piP0Exec prev ss) (prev.length + i) = some ((ss[i]'hi).line (piP0Exec prev (ss.take i)))
  | [], _, _, hi, _ => by cases hi
  | s :: ss, prev, 0, _, hv => by
    simp only [piP0StepsValid, bAnd] at hv; simp only [List.take_zero, piP0Exec, List.getElem_cons_zero, Nat.add_zero]
    refine ⟨hv.1, ?_⟩; dsimp only [optAt]; exact pPref (prev ++ [s.line prev]) ss (by rw [gHere])
  | s :: ss, prev, i + 1, hi, hv => by
    simp only [piP0StepsValid, bAnd] at hv; have hi' : i < ss.length := by simp at hi; omega
    obtain ⟨ih1, ih2⟩ := p0StepsValAt π cnf ss (prev ++ [s.line prev]) i hi' hv.2
    simp only [List.take_succ_cons, piP0Exec, List.getElem_cons_succ]
    rw [lLenA, lLenS, show prev.length + 1 + i = prev.length + (i + 1) by omega] at ih2; exact ⟨ih1, ih2⟩
private theorem p0ExecTake_getElem? {n : Nat} (ss : List (PiP0Step n)) {i j : Nat} (hji : j < i) (hi : i ≤ ss.length) :
    optAt (piP0Exec [] (ss.take i)) j = optAt (piP0Exec [] ss) j := by
  have hlt : j < (piP0Exec [] (ss.take i)).length := by
    rw [p0ExecLen, lLenN, Nat.zero_add, List.length_take_of_le hi]; exact hji
  dsimp only [optAt]; conv_rhs => rw [← List.take_append_drop i ss, piP0Exec_append]
  rw [gEl hlt]; exact (pPref (piP0Exec [] (ss.take i)) (ss.drop i) (gEl hlt)).symm
private theorem p0StepClause_eq_line {n : Nat} {prev : List (PiP0Line n)} {s : PiP0Step n} {c : Clause n} :
    piP0StepClause? s = some c ↔ s.line prev = Sum.inl c := by
  cases s <;> simp [piP0StepClause?, PiP0Step.line] <;> try (split <;> simp)
private def stepIsAS {n : Nat} (π : VarOrder n) (w : Nat) (s : PiP0Step n) : Bool :=
  match piP0StepClause? s with
  | some c => isAlmostSmallBool π w c
  | none => false
private theorem firstASIdx_spec {n : Nat} (π : VarOrder n) (w : Nat) :
    ∀ ss : List (PiP0Step n), (∃ k, ∃ hk : k < ss.length, stepIsAS π w (ss[k]'hk) = true) →
      ∃ k₀, ∃ hk₀ : k₀ < ss.length, stepIsAS π w (ss[k₀]'hk₀) = true ∧
        ∀ j (hj : j < k₀), stepIsAS π w (ss[j]'(Nat.lt_trans hj hk₀)) = false
  | [], ⟨k, hk, _⟩ => by cases hk
  | s :: ss, ⟨k, hk, htrue⟩ => by
    by_cases hs : stepIsAS π w s = true
    · exact ⟨0, Nat.zero_lt_succ _, hs, fun j hj => by cases hj⟩
    · have hsf : stepIsAS π w s = false := Bool.eq_false_iff.mpr hs
      cases k with
      | zero => simp at htrue; rw [hsf] at htrue; cases htrue
      | succ k' =>
        have hk' : k' < ss.length := by simp at hk; omega
        obtain ⟨m₀, hm₀, hm_t, hm_min⟩ := firstASIdx_spec π w ss ⟨k', hk', by simpa using htrue⟩
        refine ⟨m₀ + 1, Nat.succ_lt_succ hm₀, hm_t, fun j hj => ?_⟩
        cases j with
        | zero => exact hsf
        | succ j' => exact hm_min j' (Nat.lt_of_succ_lt_succ hj)
private theorem p0Exec_take_line {n : Nat} {π : VarOrder n} {cnf : CNF n} {ss : List (PiP0Step n)}
    (hv : piP0StepsValid π cnf [] ss = true) {idx j : Nat} (hij : idx < j) (hj : j ≤ ss.length)
    {x : PiP0Line n} (hget : getElem? (piP0Exec [] (ss.take j)) idx = some x) :
    (ss[idx]'(Nat.lt_of_lt_of_le hij hj)).line (piP0Exec [] (ss.take idx)) = x := by
  have h1 := p0ExecTake_getElem? ss hij hj; dsimp only [optAt] at h1; rw [hget] at h1
  have h2 := (p0StepsValAt π cnf ss [] idx (Nat.lt_of_lt_of_le hij hj) hv).2
  rw [lLenN, Nat.zero_add] at h2; dsimp only [optAt] at h2; rw [← h1] at h2; exact (oInj h2).symm
private theorem p0Step_valid_trails_triv {n w : Nat} (π : VarOrder n) {cnf : CNF n} {ss : List (PiP0Step n)}
    (hv : piP0StepsValid π cnf [] ss = true) (k₀ : Nat) (hk₀ : k₀ < ss.length)
    (hmin : ∀ j (hj : j < k₀), stepIsAS π w (ss[j]'(Nat.lt_trans hj hk₀)) = false) :
    ∀ j, j < k₀ → ∀ (hj : j < ss.length) t,
      (ss[j]'hj).line (piP0Exec [] (ss.take j)) = Sum.inr t →
      IsTrailKTrivial π (w + 1) t ∧ trailDistinctVars t = true := by
  intro j; induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hjk hj t hline; have hst := (p0StepsValAt π cnf ss [] j hj hv).1; set prevj := piP0Exec [] (ss.take j)
    have hplen : prevj.length = j := by rw [p0ExecLen, lLenN, Nat.zero_add, List.length_take_of_le (Nat.le_of_lt hj)]
    cases hs : ss[j]'hj with
  | axiomClause c => rw [hs, PiP0Step.line] at hline; cases hline
  | learnClause _ _ _ _ _ _ => rw [hs, PiP0Step.line] at hline; cases hline
  | emptyTrail => rw [hs,
    PiP0Step.line] at hline; injection hline with ht; subst ht; exact ⟨(fun _ hq _ => by cases hq), rfl⟩
  | decideTrail tIdx v a =>
    rw [hs, PiP0Step.isValid] at hst; rw [hs, PiP0Step.line] at hline
    rcases hT : prevj[tIdx]? with _ | (_ | t₀) <;> first | (simp [hT] at hst; done) | skip
    rw [hT] at hst hline; injection hline with ht; subst ht; have ht_lt : tIdx < j := by
      rw [← hplen]; exact (gSome.mp hT).1
    obtain ⟨ht0_tr, ht0_d⟩ :=
      ih tIdx ht_lt (Nat.lt_trans ht_lt hjk) (Nat.lt_trans ht_lt hj) t₀ (p0Exec_take_line hv ht_lt (Nat.le_of_lt hj) hT)
    exact ⟨trKTriv_dec ht0_tr hst, by simp only [trailDistinctVars, bAnd, bNeT]; exact ⟨(piMinI.mp hst).1, ht0_d⟩⟩
  | unitPropTrail tIdx cIdx l =>
    rw [hs, PiP0Step.isValid] at hst; rw [hs, PiP0Step.line] at hline
    rcases hT : prevj[tIdx]? with _ | (_ | t₀) <;> rcases hC : prevj[cIdx]? with _ | (c₀ | _) <;>
      first | (simp [hT, hC] at hst; done) | skip
    rw [hT, hC] at hst; rw [hT] at hline; injection hline with ht; subst ht; simp only [bAnd, bNeT] at hst
    have ht_lt : tIdx < j := by rw [← hplen]; exact (gSome.mp hT).1
    have hc_lt : cIdx < j := by rw [← hplen]; exact (gSome.mp hC).1
    obtain ⟨ht0_tr, ht0_d⟩ :=
      ih tIdx ht_lt (Nat.lt_trans ht_lt hjk) (Nat.lt_trans ht_lt hj) t₀ (p0Exec_take_line hv ht_lt (Nat.le_of_lt hj) hT)
    have hpc := p0StepClause_eq_line.mpr (p0Exec_take_line hv hc_lt (Nat.le_of_lt hj) hC)
    have hnot_as : ¬ IsAlmostSmall π w c₀ := fun has => by
      have hf := hmin cIdx (Nat.lt_trans hc_lt hjk); dsimp only [stepIsAS] at hf; rw [hpc] at hf; dsimp only at hf
      rw [(isAlmostSmallBool_iff π w c₀).mpr has] at hf; cases hf
    exact ⟨trKTriv_unit ht0_tr hst.2 hnot_as, by simp only [trailDistinctVars, bAnd, bNeT]; exact ⟨hst.1, ht0_d⟩⟩
private inductive InReachTo {n : Nat} (ss : List (PiP0Step n)) (k₀ : Nat) : Nat → Prop
  | target : InReachTo ss k₀ k₀
  | left {j cL cR tIdx piv a out} (hj : j < ss.length)
      (hstep : ss[j]'hj = .learnClause cL cR tIdx piv a out) (hr : InReachTo ss k₀ j) : InReachTo ss k₀ cL
  | right {j cL cR tIdx piv a out} (hj : j < ss.length)
      (hstep : ss[j]'hj = .learnClause cL cR tIdx piv a out) (hr : InReachTo ss k₀ j) : InReachTo ss k₀ cR
/-- Every trail occurring strictly before the first almost-`w`-small clause step `k₀` in a valid
`π-P₀` proof is `(w + 1)`-trivial and variable-distinct. -/
theorem piP0_prefix_triv {n w : Nat} (π : VarOrder n) {cnf : CNF n} (P : PiP0Proof π cnf) :
    ∃ k₀, ∃ hk₀ : k₀ < P.steps.length, ∃ C : Clause n, piP0StepClause? (P.steps[k₀]'hk₀) = some C ∧
      IsAlmostSmall π w C ∧
      (∀ j (hj : j < k₀), piP0StepClause? (P.steps[j]'(Nat.lt_trans hj hk₀)) = none ∨
        ∃ d, piP0StepClause? (P.steps[j]'(Nat.lt_trans hj hk₀)) = some d ∧ ¬ IsAlmostSmall π w d) ∧
      (∀ j < k₀, ∀ (hj : j < P.steps.length) t,
        (P.steps[j]'hj).line (piP0Exec [] (P.steps.take j)) = Sum.inr t →
        IsTrailKTrivial π (w + 1) t ∧ trailDistinctVars t = true) := by
  obtain ⟨k, hk, hmemk⟩ := lMemGEI.mp P.refuted
  have hk_lt : k < P.steps.length := by rwa [p0ExecLen, lLenN, Nat.zero_add] at hk
  have hline_k := (p0StepsValAt π cnf P.steps [] k hk_lt P.valid).2
  dsimp only [optAt] at hline_k; rw [lLenN, Nat.zero_add, gEl hk] at hline_k; rw [hmemk] at hline_k
  have hpc_k := p0StepClause_eq_line.mpr (oInj hline_k).symm
  have has_k : stepIsAS π w (P.steps[k]'hk_lt) = true := by
    dsimp only [stepIsAS]; rw [hpc_k]; exact (isAlmostSmallBool_iff π w []).mpr (fun _ h => by cases h)
  obtain ⟨k₀, hk₀, has_k0, hmin⟩ := firstASIdx_spec π w P.steps ⟨k, hk_lt, has_k⟩
  have hcl : ∃ C, piP0StepClause? (P.steps[k₀]'hk₀) = some C ∧ IsAlmostSmall π w C := by
    dsimp only [stepIsAS] at has_k0
    cases hpc : piP0StepClause? (P.steps[k₀]'hk₀) with
    | none => rw [hpc] at has_k0; cases has_k0
    | some C => rw [hpc] at has_k0; exact ⟨C, rfl, (isAlmostSmallBool_iff π w C).mp has_k0⟩
  obtain ⟨C, hC_eq, hC_as⟩ := hcl
  refine ⟨k₀, hk₀, C, hC_eq, hC_as, fun j hj => ?_, p0Step_valid_trails_triv π P.valid k₀ hk₀ hmin⟩
  have hf := hmin j hj; dsimp only [stepIsAS] at hf
  cases hpc : piP0StepClause? (P.steps[j]'(Nat.lt_trans hj hk₀)) with
  | none => exact Or.inl rfl
  | some d =>
    right; refine ⟨d, rfl,
      fun has => by rw [hpc] at hf; dsimp only at hf; rw [(isAlmostSmallBool_iff π w d).mpr has] at hf; cases hf⟩
private theorem inReachTo_le {n : Nat} {π : VarOrder n} {cnf : CNF n} {ss : List (PiP0Step n)}
    (hv : piP0StepsValid π cnf [] ss = true) {k₀ : Nat} (hk₀ : k₀ < ss.length) :
    ∀ {i}, InReachTo ss k₀ i → i ≤ k₀ ∧ i < ss.length
  | _, .target => ⟨Nat.le_refl _, hk₀⟩
  | _, .left (j := j) (cL := cLIdx) hj hstep hr => by
    obtain ⟨hjle, hjlt⟩ := inReachTo_le hv hk₀ hr
    have hval := (p0StepsValAt π cnf ss [] j hjlt hv).1; rw [hstep, PiP0Step.isValid] at hval
    set pk := piP0Exec [] (ss.take j)
    rcases hL : pk[cLIdx]? with _ | (cL | _) <;> first | (simp [hL] at hval; done) | skip
    have hlen : pk.length = j := by
      dsimp only [pk]; rw [p0ExecLen, lLenN, Nat.zero_add, List.length_take_of_le (Nat.le_of_lt hjlt)]
    have hcL_lt := (gSome.mp hL).1; rw [hlen] at hcL_lt; exact ⟨by omega, by omega⟩
  | _, .right (j := j) (cL := cLIdx) (cR := cRIdx) hj hstep hr => by
    obtain ⟨hjle, hjlt⟩ := inReachTo_le hv hk₀ hr
    have hval := (p0StepsValAt π cnf ss [] j hjlt hv).1; rw [hstep, PiP0Step.isValid] at hval
    set pk := piP0Exec [] (ss.take j)
    rcases hL : pk[cLIdx]? with _ | (cL | _) <;> rcases hR : pk[cRIdx]? with _ | (cR | _) <;>
      first | (simp [hL, hR] at hval; done) | skip
    have hlen : pk.length = j := by
      dsimp only [pk]; rw [p0ExecLen, lLenN, Nat.zero_add, List.length_take_of_le (Nat.le_of_lt hjlt)]
    have hcR_lt := (gSome.mp hR).1; rw [hlen] at hcR_lt; exact ⟨by omega, by omega⟩
private theorem p0Learn_props {n w : Nat} {π : VarOrder n} {cnf : CNF n} {ss : List (PiP0Step n)}
    (hv : piP0StepsValid π cnf [] ss = true) {k₀ j : Nat} (hk₀ : k₀ < ss.length)
    (hmin : ∀ q (hq : q < k₀), piP0StepClause? (ss[q]'(Nat.lt_trans hq hk₀)) = none ∨
      ∃ d, piP0StepClause? (ss[q]'(Nat.lt_trans hq hk₀)) = some d ∧ ¬ IsAlmostSmall π w d)
    (htriv : ∀ q < k₀, ∀ (hq : q < ss.length) t, (ss[q]'hq).line (piP0Exec [] (ss.take q)) = Sum.inr t →
      IsTrailKTrivial π (w + 1) t ∧ trailDistinctVars t = true)
    (hjk : j ≤ k₀) (hj : j < ss.length) {cLIdx cRIdx tIdx : Nat} {piv : Fin n} {a : Bool} {out : Clause n}
    (hstep : ss[j]'hj = .learnClause cLIdx cRIdx tIdx piv a out) :
    ∃ (cL cR : Clause n) (hcL : cLIdx < j) (hcR : cRIdx < j),
      piP0StepClause? (ss[cLIdx]'(Nat.lt_trans hcL hj)) = some cL ∧
      piP0StepClause? (ss[cRIdx]'(Nat.lt_trans hcR hj)) = some cR ∧
      (if a then exactResValid cL cR piv out else exactResValid cR cL piv out) = true ∧
      w + 1 ≤ (π.toFun piv).val ∧ isTautology out = false ∧ out.Nodup := by
  have hval := (p0StepsValAt π cnf ss [] j hj hv).1; rw [hstep, PiP0Step.isValid] at hval
  set prevj := piP0Exec [] (ss.take j)
  have hplen : prevj.length = j := by rw [p0ExecLen, lLenN, Nat.zero_add, List.length_take_of_le (Nat.le_of_lt hj)]
  rcases hL : prevj[cLIdx]? with _ | (cL | _) <;> rcases hR : prevj[cRIdx]? with _ | (cR | _) <;>
    rcases hT : prevj[tIdx]? with _ | (_ | t) <;> first | (simp [hL, hR, hT] at hval; done) | skip
  rw [hL, hR, hT] at hval; simp only [bAnd, bNeT, dEqT] at hval
  have hcL_lt : cLIdx < j := by rw [← hplen]; exact (gSome.mp hL).1
  have hcR_lt : cRIdx < j := by rw [← hplen]; exact (gSome.mp hR).1
  have ht_lt : tIdx < j := by rw [← hplen]; exact (gSome.mp hT).1
  have hcL_cl := p0StepClause_eq_line.mpr (p0Exec_take_line hv hcL_lt (Nat.le_of_lt hj) hL)
  have hcR_cl := p0StepClause_eq_line.mpr (p0Exec_take_line hv hcR_lt (Nat.le_of_lt hj) hR)
  have ht_tr := htriv tIdx (by omega) (by omega) t (p0Exec_take_line hv ht_lt (Nat.le_of_lt hj) hT)
  have hcL_nas : ¬ IsAlmostSmall π w cL := by
    rcases hmin cLIdx (by omega) with hnone | ⟨d, hd, hnd⟩
    · rw [hcL_cl] at hnone; cases hnone
    · rw [hcL_cl] at hd; injection hd with h1; exact h1 ▸ hnd
  exact ⟨cL, cR, hcL_lt, hcR_lt, hcL_cl, hcR_cl, hval.1.1.2,
    trKTriv_piv_ge ht_tr.1 ht_tr.2 hval.2 hcL_nas, hval.1.1.1.1, hval.1.1.1.2⟩
private theorem inReachTo_lowVar {n w : Nat} {π : VarOrder n} {cnf : CNF n} {ss : List (PiP0Step n)}
    (hv : piP0StepsValid π cnf [] ss = true) {k₀ : Nat} (hk₀ : k₀ < ss.length) {C : Clause n}
    (hC_eq : piP0StepClause? (ss[k₀]'hk₀) = some C)
    (hmin : ∀ q (hq : q < k₀), piP0StepClause? (ss[q]'(Nat.lt_trans hq hk₀)) = none ∨
      ∃ d, piP0StepClause? (ss[q]'(Nat.lt_trans hq hk₀)) = some d ∧ ¬ IsAlmostSmall π w d)
    (htriv : ∀ q < k₀, ∀ (hq : q < ss.length) t, (ss[q]'hq).line (piP0Exec [] (ss.take q)) = Sum.inr t →
      IsTrailKTrivial π (w + 1) t ∧ trailDistinctVars t = true)
    {v : Fin n} (hvw : (π.toFun v).val < w) :
    ∀ {i} (hr : InReachTo ss k₀ i) (D : Clause n),
      piP0StepClause? (ss[i]'(inReachTo_le hv hk₀ hr).2) = some D →
      (∃ lt ∈ D, lt.var = v) → ∃ lt ∈ C, lt.var = v
  | _, .target, D, hD, ⟨lt, hlt, hlv⟩ => by rw [hC_eq] at hD; injection hD with h1; exact ⟨lt, h1 ▸ hlt, hlv⟩
  | i, .left (piv := piv) (a := a) hj hstep hr, D, hD, ⟨lt, hlt, hlv⟩ => by
    have hjle := (inReachTo_le hv hk₀ hr).1; have hjlt := (inReachTo_le hv hk₀ hr).2
    obtain ⟨cL, _, hcL_lt, _, hcL_cl, _, hres, hpiv, _, _⟩ := p0Learn_props hv hk₀ hmin htriv hjle hjlt hstep
    rw [hcL_cl] at hD; injection hD with h1; subst h1
    have hne_piv : lt ≠ ⟨piv, a⟩ := fun heq => by
      have hve : v = piv := by rw [← hlv]; exact congrArg Lit.var heq
      rw [hve] at hvw; omega
    have hout : lt ∈ _ := ((exSwap a).mp hres).2.2 lt |>.mpr (Or.inl ⟨hne_piv, hlt⟩)
    refine inReachTo_lowVar hv hk₀ hC_eq hmin htriv hvw hr _ ?_ ⟨lt, hout, hlv⟩; simp [piP0StepClause?, hstep]
  | i, .right (piv := piv) (a := a) hj hstep hr, D, hD, ⟨lt, hlt, hlv⟩ => by
    have hjle := (inReachTo_le hv hk₀ hr).1; have hjlt := (inReachTo_le hv hk₀ hr).2
    obtain ⟨_, cR, _, hcR_lt, _, hcR_cl, hres, hpiv, _, _⟩ := p0Learn_props hv hk₀ hmin htriv hjle hjlt hstep
    rw [hcR_cl] at hD; injection hD with h1; subst h1
    have hne_piv : lt ≠ ⟨piv, !a⟩ := fun heq => by
      have hve : v = piv := by rw [← hlv]; exact congrArg Lit.var heq
      rw [hve] at hvw; omega
    have hout : lt ∈ _ := ((exSwap a).mp hres).2.2 lt |>.mpr (Or.inr ⟨hne_piv, hlt⟩)
    refine inReachTo_lowVar hv hk₀ hC_eq hmin htriv hvw hr _ ?_ ⟨lt, hout, hlv⟩; simp [piP0StepClause?, hstep]
private theorem clause_eval_of_assign_extends_eq {n : Nat} {c ax : Clause n}
    (hceq : clauseSetEq c ax = true) {a : Assignment n} (h : Clause.eval ax a = true) : Clause.eval c a = true := by
  obtain ⟨lt, hlt, hev⟩ := (Clause.eval_eq_true_iff ax a).mp h
  exact (Clause.eval_eq_true_iff c a).mpr ⟨lt, (csI.mp hceq lt).mpr hlt, hev⟩
private theorem inReachTo_axiom_eval {n w : Nat} {π : VarOrder n} {cnf : CNF n} {ss : List (PiP0Step n)}
    (hv : piP0StepsValid π cnf [] ss = true) {k₀ : Nat} (hk₀ : k₀ < ss.length)
    (hmin : ∀ q (hq : q < k₀), piP0StepClause? (ss[q]'(Nat.lt_trans hq hk₀)) = none ∨
      ∃ d, piP0StepClause? (ss[q]'(Nat.lt_trans hq hk₀)) = some d ∧ ¬ IsAlmostSmall π w d)
    (htriv : ∀ q < k₀, ∀ (hq : q < ss.length) t, (ss[q]'hq).line (piP0Exec [] (ss.take q)) = Sum.inr t →
      IsTrailKTrivial π (w + 1) t ∧ trailDistinctVars t = true)
    (a : Assignment n)
    (hax : ∀ i (hr : InReachTo ss k₀ i) c, ss[i]'(inReachTo_le hv hk₀ hr).2 = .axiomClause c → Clause.eval c a = true) :
    ∀ i (hr : InReachTo ss k₀ i), ∀ D, piP0StepClause? (ss[i]'(inReachTo_le hv hk₀ hr).2) = some D →
      Clause.eval D a = true := by
  intro i; induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hr D hD; have hil := inReachTo_le hv hk₀ hr
    cases hst : ss[i]'hil.2 with
    | axiomClause c => rw [hst] at hD; simp [piP0StepClause?] at hD; subst hD; exact hax i hr c hst
    | emptyTrail => rw [hst] at hD; simp [piP0StepClause?] at hD
    | decideTrail _ _ _ => rw [hst] at hD; simp [piP0StepClause?] at hD
    | unitPropTrail _ _ _ => rw [hst] at hD; simp [piP0StepClause?] at hD
    | learnClause cLIdx cRIdx tIdx piv b out =>
      rw [hst] at hD; simp [piP0StepClause?] at hD; subst hD
      obtain ⟨cL, cR, hcL_lt, hcR_lt, hcL_cl, hcR_cl, hres, _, _, _⟩ := p0Learn_props hv hk₀ hmin htriv hil.1 hil.2 hst
      have hevL := ih cLIdx hcL_lt (InReachTo.left hil.2 hst hr) cL hcL_cl
      have hevR := ih cRIdx hcR_lt (InReachTo.right hil.2 hst hr) cR hcR_cl; obtain ⟨_, _, hm⟩ := (exSwap b).mp hres
      cases ha : a piv with
      | true =>
        cases b
        · obtain ⟨lt, hlt, hl_ev⟩ := (Clause.eval_eq_true_iff cL a).mp hevL
          exact (Clause.eval_eq_true_iff out a).mpr ⟨lt, (hm lt).mpr (Or.inl ⟨fun he => by subst he; simp [Lit.eval,
            ha] at hl_ev, hlt⟩), hl_ev⟩
        · obtain ⟨lt, hlt, hl_ev⟩ := (Clause.eval_eq_true_iff cR a).mp hevR
          exact (Clause.eval_eq_true_iff out a).mpr ⟨lt, (hm lt).mpr (Or.inr ⟨fun he => by subst he; simp [Lit.eval,
            ha] at hl_ev, hlt⟩), hl_ev⟩
      | false =>
        cases b
        · obtain ⟨lt, hlt, hl_ev⟩ := (Clause.eval_eq_true_iff cR a).mp hevR
          exact (Clause.eval_eq_true_iff out a).mpr ⟨lt, (hm lt).mpr (Or.inr ⟨fun he => by subst he; simp [Lit.eval,
            ha] at hl_ev, hlt⟩), hl_ev⟩
        · obtain ⟨lt, hlt, hl_ev⟩ := (Clause.eval_eq_true_iff cL a).mp hevL
          exact (Clause.eval_eq_true_iff out a).mpr ⟨lt, (hm lt).mpr (Or.inl ⟨fun he => by subst he; simp [Lit.eval,
            ha] at hl_ev, hlt⟩), hl_ev⟩
/-- Every variable `v` with `π`-rank `< w` appears in the first almost-`w`-small clause `C`
of any `w`-robust `π-P₀` proof. -/
theorem firstAlmostSmall_contains_lowVars {n w : Nat} (π : VarOrder n) {cnf : CNF n}
    (hrob : IsKRobust π w cnf) (P : PiP0Proof π cnf) :
    ∃ k₀, ∃ hk₀ : k₀ < P.steps.length, ∃ C : Clause n, piP0StepClause? (P.steps[k₀]'hk₀) = some C ∧
      IsAlmostSmall π w C ∧
      (∀ j (hj : j < k₀), piP0StepClause? (P.steps[j]'(Nat.lt_trans hj hk₀)) = none ∨
        ∃ d, piP0StepClause? (P.steps[j]'(Nat.lt_trans hj hk₀)) = some d ∧ ¬ IsAlmostSmall π w d) ∧
      (∀ j < k₀, ∀ (hj : j < P.steps.length) t,
        (P.steps[j]'hj).line (piP0Exec [] (P.steps.take j)) = Sum.inr t →
        IsTrailKTrivial π (w + 1) t ∧ trailDistinctVars t = true) ∧
      ∀ v : Fin n, (π.toFun v).val < w → ∃ lt ∈ C, lt.var = v := by
  obtain ⟨k₀, hk₀, C, hC_eq, hC_as, hmin, htriv⟩ := piP0_prefix_triv π P
  refine ⟨k₀, hk₀, C, hC_eq, hC_as, hmin, htriv, fun v hvw => ?_⟩
  by_contra hnot_v
  have hval_k := (p0StepsValAt π cnf P.steps [] k₀ hk₀ P.valid).1
  have hC_prop : isTautology C = false ∧ C.Nodup := by
    cases hst : P.steps[k₀]'hk₀ with
    | axiomClause c =>
      rw [hst] at hC_eq hval_k; simp [piP0StepClause?] at hC_eq; subst hC_eq
      simp only [PiP0Step.isValid, bAnd, bNeT, dEqT] at hval_k; exact hval_k.1
    | emptyTrail => rw [hst] at hC_eq; simp [piP0StepClause?] at hC_eq
    | decideTrail _ _ _ => rw [hst] at hC_eq; simp [piP0StepClause?] at hC_eq
    | unitPropTrail _ _ _ => rw [hst] at hC_eq; simp [piP0StepClause?] at hC_eq
    | learnClause cLIdx cRIdx tIdx _ _ out =>
      rw [hst] at hC_eq hval_k; simp [piP0StepClause?] at hC_eq; subst hC_eq
      dsimp only [PiP0Step.isValid] at hval_k; set prevk := piP0Exec [] (P.steps.take k₀)
      rcases hL : prevk[cLIdx]? with _ | (cL | _) <;> rcases hR : prevk[cRIdx]? with _ | (cR | _) <;>
        rcases hT : prevk[tIdx]? with _ | (_ | t) <;> first | (simp [hL, hR, hT] at hval_k; done) | skip
      simp only [hL, hR, hT, bAnd, bNeT, dEqT] at hval_k; exact hval_k.1.1.1
  let ρ : PartialAssign n := fun u =>
    match C.find? (fun lt => lt.var == u) with
    | some lt => some (!lt.sign)
    | none => if (π.toFun u).val < w then some false else none
  have hρ_one : assignAtMostOneAbove π w ρ := fun u₁ u₂ h1 h2 hw1 hw2 => by
    have hfind : ∀ u, (ρ u).isSome = true → w ≤ (π.toFun u).val → ∃ lt ∈ C, lt.var = u := fun u hu hwu => by
      dsimp only [ρ] at hu; cases hf : C.find? (fun lt => lt.var == u) with
      | none =>
        rw [hf] at hu; have hlt_f : ¬ (π.toFun u).val < w := by omega
        simp [hlt_f] at hu
      | some lt =>
        have hm := List.mem_of_find?_eq_some hf; have hbe := List.find?_some hf; exact ⟨lt, hm, beq_iff_eq.mp hbe⟩
    obtain ⟨l₁, hl₁, hv1⟩ := hfind u₁ h1 hw1; obtain ⟨l₂, hl₂, hv2⟩ := hfind u₂ h2 hw2
    rw [← hv1, ← hv2]; exact hC_as l₁ hl₁ l₂ hl₂ (hv1 ▸ hw1) (hv2 ▸ hw2)
  have hρ_v : (ρ v).isSome = true := by
    dsimp only [ρ]; cases hf : C.find? (fun lt => lt.var == v) with
    | some _ => rfl
    | none => simp [hvw]
  obtain ⟨hminU, hvar_ex⟩ := hrob ρ hρ_one; obtain ⟨orig₀, horig₀, hnsat₀, lt₀, hlt₀, hlv₀⟩ := hvar_ex v hρ_v
  by_cases hex_reach : ∃ (i : Nat) (hr : InReachTo P.steps k₀ i) (ax : Clause n),
      P.steps[i]'(inReachTo_le P.valid hk₀ hr).2 = .axiomClause ax ∧ clauseSetEq ax orig₀ = true
  · obtain ⟨i, hr, ax, hax_eq, hceq⟩ := hex_reach
    have hax_cl : piP0StepClause? (P.steps[i]'(inReachTo_le P.valid hk₀ hr).2) = some ax := by
      simp [piP0StepClause?, hax_eq]
    have hmem_ax : lt₀ ∈ ax := (csI.mp hceq lt₀).mpr hlt₀
    exact hnot_v (inReachTo_lowVar P.valid hk₀ hC_eq hmin htriv hvw hr ax hax_cl ⟨lt₀, hmem_ax, hlv₀⟩)
  · have hmem_r : clauseRestrLits orig₀ ρ ∈ cnfRestrictAssign ρ cnf :=
      lMemFM.mpr ⟨orig₀, horig₀, by simp [hnsat₀]⟩
    obtain ⟨idx₀, hidx₀, hget₀⟩ := lMemGEI.mp hmem_r; obtain ⟨a₀, ha₀⟩ := hminU.2 idx₀ hidx₀
    let a' : Assignment n := fun u => match ρ u with | some b => b | none => a₀ u
    have ha'_ext : ∀ u b, ρ u = some b → a' u = b := fun u b h => by dsimp only [a']; rw [h]
    have ha'_sat_C : Clause.eval C a' = false := by
      rw [Bool.eq_false_iff]; intro hev; obtain ⟨lt, hlt, hl_ev⟩ := (Clause.eval_eq_true_iff C a').mp hev
      have hfind_ne : C.find? (fun x => x.var == lt.var) ≠ none := fun hn => by
        have := List.find?_eq_none.mp hn lt hlt; simp at this
      cases hf : C.find? (fun x => x.var == lt.var) with
      | none => exact hfind_ne hf
      | some lt' =>
        have hm' := List.mem_of_find?_eq_some hf
        have hbe := List.find?_some hf; have hv' : lt'.var = lt.var := beq_iff_eq.mp hbe
        have hs_eq : lt'.sign = lt.sign := by
          by_contra hne_s
          have hlt'_eq : lt' = litNeg lt := by
            rcases lt with ⟨v1, (_ | _)⟩ <;> rcases lt' with ⟨v2, (_ | _)⟩ <;>
              first | (exfalso; apply hne_s; rfl) | (dsimp only at hv'; subst hv'; rfl)
          exact absurd (hlt'_eq ▸ hm') (iTautF.mp hC_prop.1 lt hlt)
        have hρ_lt : ρ lt.var = some (!lt.sign) := by dsimp only [ρ]; rw [hf]; dsimp only; rw [hs_eq]
        have ha'_lt := ha'_ext lt.var (!lt.sign) hρ_lt
        rcases lt with ⟨_, (_ | _)⟩ <;> dsimp only [Lit.eval] at hl_ev <;> rw [ha'_lt] at hl_ev <;> cases hl_ev
    have hev_all := inReachTo_axiom_eval P.valid hk₀ hmin htriv a' (fun i hr ax hax_st => by
      have hil := inReachTo_le P.valid hk₀ hr; have hval_i := (p0StepsValAt π cnf P.steps [] i hil.2 P.valid).1
      rw [hax_st, PiP0Step.isValid] at hval_i; simp only [bAnd, lAny] at hval_i
      obtain ⟨orig', horig', hceq'⟩ := hval_i.2
      have hne_orig : orig' ≠ orig₀ := fun heq => hex_reach ⟨i, hr, ax, hax_st, heq ▸ hceq'⟩
      by_cases hsat' : clauseSatisfiedBy orig' ρ = true
      · obtain ⟨lt, hlt, hρ_lt⟩ := clauseSatisfiedBy_eq_true_iff.mp hsat'
        exact clause_eval_of_assign_extends_eq hceq'
          ((Clause.eval_eq_true_iff orig' a').mpr ⟨lt, hlt, by simp [Lit.eval, ha'_ext lt.var lt.sign hρ_lt]⟩)
      · have hnsf' : clauseSatisfiedBy orig' ρ = false := Bool.eq_false_iff.mpr hsat'
        have hne_r : clauseRestrLits orig' ρ ≠ clauseRestrLits orig₀ ρ :=
          cnfRestr_inj hminU horig' hnsf' horig₀ hnsat₀ hne_orig
        have hmem_e := mem_eraseIdx_of_ne hidx₀ (gEl hidx₀ |>.trans (by rw [hget₀]))
          (lMemFM.mpr ⟨orig', horig', by simp [hnsf']⟩) hne_r
        have hev_r := (CNF.eval_eq_true_iff _ a₀).mp ha₀ _ hmem_e
        obtain ⟨lt, hlt, hev_lt⟩ := (Clause.eval_eq_true_iff _ a₀).mp hev_r
        obtain ⟨hlt_o, hρ_none⟩ := mem_clauseRestrLits.mp hlt
        have ha'_eq : a' lt.var = a₀ lt.var := by dsimp only [a']; rw [hρ_none]
        exact clause_eval_of_assign_extends_eq hceq'
          ((Clause.eval_eq_true_iff orig' a').mpr ⟨lt, hlt_o, by simpa [Lit.eval, ha'_eq] using hev_lt⟩))
      k₀ InReachTo.target C hC_eq
    rw [hev_all] at ha'_sat_C; cases ha'_sat_C
/-- **Theorem 5.2 (MPR19 §5, `theorem_5_2_piP0_robust_width_lb`):**
if `π : VarOrder n` is `w`-robust for `cnf` (`w ≤ n`), then every `π-P₀` refutation of `cnf`
has width at least `w` (`w ≤ piP0ProofWidth P`). -/
theorem theorem_5_2_piP0_robust_width_lb {n w : Nat} (π : VarOrder n) {cnf : CNF n}
    (hw : w ≤ n) (hrob : IsKRobust π w cnf) (P : PiP0Proof π cnf) : w ≤ piP0ProofWidth P := by
  obtain ⟨k₀, hk₀, C, hC_eq, _, _, _, hlow⟩ := firstAlmostSmall_contains_lowVars π hrob P
  let lows : List (Fin n) := (List.finRange w).map fun i : Fin w => π.invFun ⟨i.val, Nat.lt_of_lt_of_le i.isLt hw⟩
  have hnd : lows.Nodup := (List.nodup_finRange w).map_on fun i _ j _ heq =>
    Fin.ext (by simpa [π.right_inv] using congrArg (fun x => (π.toFun x).val) heq)
  have hsub : ∀ v ∈ lows, v ∈ (dedupLits C).map Lit.var := fun v hv => by
    obtain ⟨i, _, rfl⟩ := lMemM.mp hv; have hlt : (π.toFun (π.invFun ⟨i.val, Nat.lt_of_lt_of_le i.isLt hw⟩)).val < w :=
      by rw [π.right_inv]; exact i.isLt
    obtain ⟨lt, hlt_c, hlt_v⟩ := hlow _ hlt; exact lMemM.mpr ⟨lt, lMemD.mpr hlt_c, hlt_v⟩
  have hlen := nodup_length_le_of_subset lows ((dedupLits C).map Lit.var) hnd hsub
  simp only [lows, List.length_map, List.length_finRange] at hlen
  have hcw : clauseWidth C = piP0StepWidth (P.steps[k₀]'hk₀) := by
    cases hst : P.steps[k₀]'hk₀ <;> simp [hst, piP0StepClause?] at hC_eq <;> simp [piP0StepWidth, ← hC_eq]
  refine Nat.le_trans hlen ?_; change clauseWidth C ≤ piP0StepsWidth P.steps; rw [hcw]
  exact piP0StepWidth_le_piP0StepsWidth (List.getElem_mem hk₀)
/-- Parity index map `indVar π i j := π⁻¹(j * m + i)` into `Fin (r * m)` (`[MPR-E4]`). -/
def indVar {m r : Nat} (π : VarOrder (r * m)) (i : Fin m) (j : Fin r) : Fin (r * m) :=
  π.invFun ⟨j.val * m + i.val, by have hj : j.val + 1 ≤ r := j.isLt; have hm := i.isLt; nlinarith⟩
private theorem indVar_inj {m r : Nat} (π : VarOrder (r * m)) {i₁ i₂ : Fin m} {j₁ j₂ : Fin r}
    (h : indVar π i₁ j₁ = indVar π i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hval := congrArg (fun x => (π.toFun x).val) h
  dsimp only [indVar] at hval; rw [π.right_inv, π.right_inv] at hval; dsimp only at hval
  have hj : j₁ = j₂ := Fin.ext (by
    rcases Nat.lt_or_ge j₁.val j₂.val with h1 | h2
    · have := Nat.mul_le_mul_right m h1; rw [Nat.succ_mul] at this; omega
    · rcases Nat.lt_or_ge j₂.val j₁.val with h3 | h4
      · have := Nat.mul_le_mul_right m h3; rw [Nat.succ_mul] at this; omega
      · omega)
  subst hj; exact ⟨Fin.ext (by omega), rfl⟩
/-- All `2 ^ k` Boolean tuples of length `k`, appended on the right for hypercube slicing. -/
def boolTuples : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (boolTuples k).map (· ++ [false]) ++ (boolTuples k).map (· ++ [true])
/-- XOR parity of a Boolean list. -/
def listXor : List Bool → Bool
  | [] => false
  | b :: bs => xor b (listXor bs)
private theorem boolTuples_length {k : Nat} : ∀ {s : List Bool}, s ∈ boolTuples k → s.length = k := by
  induction k with
  | zero => intro s hs; simp [boolTuples] at hs; simp [hs]
  | succ k ih =>
    intro s hs; dsimp only [boolTuples] at hs
    rcases lMemA.mp hs with h | h <;> obtain ⟨p, hp, rfl⟩ := lMemM.mp h <;> simp [ih hp]
private theorem mem_boolTuples_of_length : ∀ {k : Nat} {s : List Bool}, s.length = k → s ∈ boolTuples k
  | 0, [], _ => mSelf
  | 0, _ :: _, h => by simp at h
  | k + 1, s, h => by
    have hne : s ≠ [] := fun he => by rw [he] at h; simp at h
    have hlast : s.dropLast ++ [s.getLast hne] = s := List.dropLast_append_getLast hne
    have hdl : s.dropLast.length = k := by rw [List.length_dropLast, h]; simp
    have hm := mem_boolTuples_of_length hdl
    rw [← hlast]; cases s.getLast hne
    · exact lMemAL _ (lMemM.mpr ⟨_, hm, rfl⟩)
    · exact lMemAR _ (lMemM.mpr ⟨_, hm, rfl⟩)
private theorem take_append_eq {α : Type} {k : Nat} {a : List α} (x : α) (ha : a.length = k) :
    (a ++ [x]).take k = a := by rw [← ha, List.take_left]
private theorem boolTuples_nodup : ∀ k : Nat, (boolTuples k).Nodup
  | 0 => lNdS _
  | k + 1 => by
    dsimp only [boolTuples]; refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
    · exact (boolTuples_nodup k).map_on fun a ha b hb heq => by
        have h := congrArg (List.take k) heq
        rwa [take_append_eq false (boolTuples_length ha), take_append_eq false (boolTuples_length hb)] at h
    · exact (boolTuples_nodup k).map_on fun a ha b hb heq => by
        have h := congrArg (List.take k) heq
        rwa [take_append_eq true (boolTuples_length ha), take_append_eq true (boolTuples_length hb)] at h
    · intro x hx y hy heq
      obtain ⟨a, ha, rfl⟩ := lMemM.mp hx; obtain ⟨b, hb, rfl⟩ := lMemM.mp hy
      have hg1 : getElem? (a ++ [false]) k = some false := by
        rw [gAppR (by rw [boolTuples_length ha]), boolTuples_length ha, Nat.sub_self]; rfl
      have hg2 : getElem? (b ++ [true]) k = some true := by
        rw [gAppR (by rw [boolTuples_length hb]), boolTuples_length hb, Nat.sub_self]; rfl
      rw [heq, hg2] at hg1; cases hg1
/-- Partial clause forbidding Boolean prefix `p` on the first `k` coordinates of block `i`. -/
def partialForbidLits {m r : Nat} (π : VarOrder (r * m)) (i : Fin m) :
    (k : Nat) → (hk : k ≤ r) → List Bool → Clause (r * m)
  | 0, _, _ => []
  | k + 1, hk, p => partialForbidLits π i k (Nat.le_of_lt hk) p ++ [⟨indVar π i ⟨k, hk⟩, !(p.getD k false)⟩]
/-- Full `r`-literal clause on block `i` forbidding assignment vector `s` (`⟨indVar π i j, !(s.getD j)⟩`). -/
abbrev blockForbidClause {m r : Nat} (π : VarOrder (r * m)) (i : Fin m) (s : List Bool) : Clause (r * m) :=
  partialForbidLits π i r (Nat.le_refl r) s
private theorem partialForbidLits_length {m r : Nat} (π : VarOrder (r * m)) (i : Fin m) :
    ∀ k (hk : k ≤ r) p, (partialForbidLits π i k hk p).length = k
  | 0, _, _ => rfl
  | k + 1, hk, p => by dsimp only [partialForbidLits]; rw [lLenA, lLenS, partialForbidLits_length π i k _ p]
private theorem partialForbidLits_getElem? {m r : Nat} (π : VarOrder (r * m)) (i : Fin m) :
    ∀ k (hk : k ≤ r) (p : List Bool) (j : Nat) (hj : j < k),
      getElem? (partialForbidLits π i k hk p) j =
        some ⟨indVar π i ⟨j, Nat.lt_of_lt_of_le hj hk⟩, !(p.getD j false)⟩
  | 0, _, _, _, hj => by cases hj
  | k + 1, hk, p, j, hj => by
    dsimp only [partialForbidLits]; rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
    · rw [gAppL (by rw [partialForbidLits_length]; exact hlt)]
      exact partialForbidLits_getElem? π i k (Nat.le_of_lt hk) p j hlt
    · rw [gAppR (by rw [partialForbidLits_length]), partialForbidLits_length, Nat.sub_self,
        List.getElem?_cons_zero]
private theorem partialForbidLits_append_suf {m r : Nat} (π : VarOrder (r * m)) (i : Fin m)
    (k : Nat) (hk : k ≤ r) (p suf : List Bool) (hp : p.length = k) :
    partialForbidLits π i k hk (p ++ suf) = partialForbidLits π i k hk p := by
  apply List.ext_getElem?
  intro j; by_cases hj : j < k
  · rw [partialForbidLits_getElem? π i k hk (p ++ suf) j hj, partialForbidLits_getElem? π i k hk p j hj,
      dAppL p suf false (by omega)]
  · rw [List.getElem?_eq_none (by rw [partialForbidLits_length]; omega),
      List.getElem?_eq_none (by rw [partialForbidLits_length]; omega)]
private theorem partialForbidLits_cons_last {m r : Nat} (π : VarOrder (r * m)) (i : Fin m)
    (k : Nat) (hk : k + 1 ≤ r) (p : List Bool) (hp : p.length = k) (b : Bool) :
    partialForbidLits π i (k + 1) hk (p ++ [b]) =
      partialForbidLits π i k (Nat.le_of_lt hk) p ++ [⟨indVar π i ⟨k, hk⟩, !b⟩] := by
  dsimp only [partialForbidLits]
  rw [partialForbidLits_append_suf π i k _ p [b] hp, dAppR p [b] false (Nat.le_of_eq hp), hp,
    Nat.sub_self, List.getD_cons_zero]
private theorem partialForbidLits_mem_iff {m r : Nat} (π : VarOrder (r * m)) (i : Fin m) :
    ∀ k (hk : k ≤ r) (p : List Bool) (lt : Lit (r * m)),
      lt ∈ partialForbidLits π i k hk p ↔ ∃ (j : Nat) (hj : j < k),
        lt = ⟨indVar π i ⟨j, Nat.lt_of_lt_of_le hj hk⟩, !(p.getD j false)⟩
  | 0, _, _, _ => ⟨(fun h => by cases h), (fun ⟨_, hj, _⟩ => by cases hj)⟩
  | k + 1, hk, p, lt => by
    dsimp only [partialForbidLits]; rw [lMemA, lMemS, partialForbidLits_mem_iff π i k _ p]; constructor
    · rintro (⟨j, hj, hlt⟩ | hlast)
      · exact ⟨j, Nat.lt_succ_of_lt hj, hlt⟩
      · exact ⟨k, Nat.lt_succ_self k, hlast⟩
    · rintro ⟨j, hj, hlt⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt_k | rfl
      · exact Or.inl ⟨j, hlt_k, hlt⟩
      · exact Or.inr hlt
private theorem blockForbidClause_inj {m r : Nat} (π : VarOrder (r * m)) (hr : 1 ≤ r)
    {i₁ i₂ : Fin m} {s₁ s₂ : List Bool} (hs₁ : s₁.length = r) (hs₂ : s₂.length = r)
    (heq : blockForbidClause π i₁ s₁ = blockForbidClause π i₂ s₂) : i₁ = i₂ ∧ s₁ = s₂ := by
  have hg0 := congrArg (fun c => getElem? c 0) heq
  rw [partialForbidLits_getElem? π i₁ r (Nat.le_refl r) s₁ 0 hr,
    partialForbidLits_getElem? π i₂ r (Nat.le_refl r) s₂ 0 hr] at hg0
  injection hg0 with hlt0; have hi := (indVar_inj π (congrArg Lit.var hlt0)).1; subst hi
  refine ⟨rfl, List.ext_getElem? fun j => ?_⟩; by_cases hj : j < r
  · have hgj := congrArg (fun c => getElem? c j) heq
    rw [partialForbidLits_getElem? π i₁ r (Nat.le_refl r) s₁ j hj,
      partialForbidLits_getElem? π i₁ r (Nat.le_refl r) s₂ j hj] at hgj
    injection hgj with hltj
    have hsg := congrArg Lit.sign hltj; dsimp only at hsg
    have hb : s₁.getD j false = s₂.getD j false := by
      cases ha : s₁.getD j false <;> cases hb' : s₂.getD j false <;>
        rw [ha, hb'] at hsg <;> first | rfl | cases hsg
    have h1 : s₁[j]'(by omega) = s₂[j]'(by omega) := by
      simpa [List.getD_eq_getElem?_getD, gEl (by omega : j < s₁.length), gEl (by omega : j < s₂.length)] using hb
    rw [gEl (by omega : j < s₁.length), gEl (by omega : j < s₂.length), h1]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
private theorem blockForbidClause_eval_false_iff {m r : Nat} (π : VarOrder (r * m)) (i : Fin m) (s : List Bool)
    (a : Assignment (r * m)) :
    Clause.eval (blockForbidClause π i s) a = false ↔ ∀ (j : Fin r), a (indVar π i j) = s.getD j.val false := by
  rw [Bool.eq_false_iff]; constructor
  · intro hne j; by_contra hdiff
    apply hne; refine (Clause.eval_eq_true_iff _ a).mpr ⟨⟨indVar π i j, !(s.getD j.val false)⟩, ?_, ?_⟩
    · exact (partialForbidLits_mem_iff π i r (Nat.le_refl r) s _).mpr ⟨j.val, j.isLt, rfl⟩
    · dsimp only [Lit.eval]; cases h1 : a (indVar π i j) <;> cases h2 : s.getD j.val false <;>
        rw [h1, h2] at hdiff <;> first | exact absurd rfl hdiff | rfl
  · intro hall hev; obtain ⟨lt, hlt, hlt_ev⟩ := (Clause.eval_eq_true_iff _ a).mp hev
    obtain ⟨j, hj, rfl⟩ := (partialForbidLits_mem_iff π i r (Nat.le_refl r) s lt).mp hlt
    have := hall ⟨j, hj⟩; dsimp only [Lit.eval] at hlt_ev; rw [this] at hlt_ev; cases s.getD j false <;> simp at hlt_ev
private theorem filterMap_eraseIdx_mem_of_nodup {α β : Type} (f : α → Option β) :
    ∀ (xs : List α) (k : Nat), k < (xs.filterMap f).length → xs.Nodup →
      ∃ x₀ ∈ xs, getElem? (xs.filterMap f) k = f x₀ ∧
        ∀ y ∈ (xs.filterMap f).eraseIdx k, ∃ x ∈ xs, x ≠ x₀ ∧ f x = some y
  | [], _, hk, _ => by cases hk
  | x :: xs, k, hk, hnd => by
    obtain ⟨hx_nin, hxs_nd⟩ := lNdC.mp hnd; dsimp only [List.filterMap] at hk ⊢
    cases hfx : f x with
    | none =>
      rw [hfx] at hk; dsimp only; obtain ⟨x₀, hx0, hget0, hall⟩ := filterMap_eraseIdx_mem_of_nodup f xs k hk hxs_nd
      exact ⟨x₀, mCons _ hx0, hget0, fun y hy => let ⟨z, hz, hne, hfz⟩ := hall y hy; ⟨z, mCons _ hz, hne, hfz⟩⟩
    | some b =>
      rw [hfx] at hk; dsimp only
      cases k with
      | zero =>
        refine ⟨x, mSelf, by simp [hfx], fun y hy => ?_⟩; obtain ⟨z, hz, hfz⟩ := lMemFM.mp (by simpa using hy)
        exact ⟨z, mCons _ hz, fun heq => hx_nin (heq ▸ hz), hfz⟩
      | succ k' =>
        have hk' : k' < (xs.filterMap f).length := by simpa using hk
        obtain ⟨x₀, hx0, hget0, hall⟩ := filterMap_eraseIdx_mem_of_nodup f xs k' hk' hxs_nd
        refine ⟨x₀, mCons _ hx0, by simpa using hget0, fun y hy => ?_⟩; simp only [List.eraseIdx_cons_succ] at hy
        rcases lMemC.mp hy with rfl | hy'
        · exact ⟨x, mSelf, fun heq => hx_nin (heq.symm ▸ hx0), hfx⟩
        · obtain ⟨z, hz, hne, hfz⟩ := hall y hy'; exact ⟨z, mCons _ hz, hne, hfz⟩
/-- **`Ind_m[⊕r]` CNF Family (`MPR19 §5`, `[MPR-E4]`):** `r`-ary parity substitution of the
`m`-step Induction principle `x₀ ∧ ⋀ (¬x_i ∨ x_{i+1}) ∧ ¬x_{m-1}` under variable order `π`. -/
def indXorCNF {m r : Nat} (π : VarOrder (r * m)) : CNF (r * m) :=
  if hm : 1 ≤ m then
    let tups := boolTuples r
    let startClauses := (tups.filter (fun s => !listXor s)).map (fun s => blockForbidClause π ⟨0, hm⟩ s)
    let edgeClauses := (List.range (m - 1)).flatMap fun i =>
      if hi : i + 1 < m then
        (tups.filter listXor).flatMap fun s₁ =>
          (tups.filter (fun s => !listXor s)).map fun s₂ =>
            blockForbidClause π ⟨i, by omega⟩ s₁ ++ blockForbidClause π ⟨i + 1, hi⟩ s₂
      else []
    let endClauses := (tups.filter listXor).map
      (fun s => blockForbidClause π ⟨m - 1, Nat.sub_lt hm (by decide)⟩ s)
    startClauses ++ edgeClauses ++ endClauses
  else [[]]
/-- Every clause in `indXorCNF π` has width at most `2 * r` (`O(r)`, independent of `m`). -/
theorem indXorCNF_clauseWidth_le {m r : Nat} (π : VarOrder (r * m)) : ∀ c ∈ indXorCNF π, clauseWidth c ≤ 2 * r := by
  intro c hc; dsimp only [indXorCNF] at hc; split_ifs at hc with hm
  · have hle_len : c.length ≤ 2 * r := by
      rcases lMemA.mp hc with hse | hend
      · rcases lMemA.mp hse with hst | hed
        · obtain ⟨s, _, rfl⟩ := lMemM.mp hst; rw [partialForbidLits_length]; omega
        · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hed; split_ifs at hi with hii
          · obtain ⟨s₁, _, h2⟩ := List.mem_flatMap.mp hi; obtain ⟨s₂, _, rfl⟩ := lMemM.mp h2
            rw [lLenA, partialForbidLits_length, partialForbidLits_length]; omega
          · cases hi
      · obtain ⟨s, _, rfl⟩ := lMemM.mp hend; rw [partialForbidLits_length]; omega
    exact Nat.le_trans (length_dedupLits_le c) hle_len
  · simp at hc; subst hc; simp
/-- `cnfWidth (indXorCNF π) ≤ 2 * r`. -/
theorem indXorCNF_cnfWidth_le {m r : Nat} (π : VarOrder (r * m)) : cnfWidth (indXorCNF π) ≤ 2 * r :=
  cnfWidth_le_of_all (indXorCNF_clauseWidth_le π)
private theorem indXorCNF_eq {m r : Nat} (π : VarOrder (r * m)) (hm : 1 ≤ m) :
    indXorCNF π = (let tups := boolTuples r
      (tups.filter (fun s => !listXor s)).map (blockForbidClause π ⟨0, hm⟩) ++
      ((List.range (m - 1)).flatMap fun i => if hi : i + 1 < m then
        (tups.filter listXor).flatMap fun s₁ => (tups.filter (fun s => !listXor s)).map fun s₂ =>
          blockForbidClause π ⟨i, by omega⟩ s₁ ++ blockForbidClause π ⟨i + 1, hi⟩ s₂ else []) ++
      (tups.filter listXor).map (blockForbidClause π ⟨m - 1, Nat.sub_lt hm (by decide)⟩)) := by
  dsimp only [indXorCNF]; split_ifs; rfl
private theorem indXorCNF_mem_start {m r : Nat} {π : VarOrder (r * m)} (hm : 1 ≤ m) {s : List Bool}
    (hs : s.length = r) (hx : listXor s = false) : blockForbidClause π ⟨0, hm⟩ s ∈ indXorCNF π := by
  rw [indXorCNF_eq π hm]; apply lMemAL; apply lMemAL
  exact lMemM.mpr ⟨s, lMemF.mpr ⟨mem_boolTuples_of_length hs, by simp [hx]⟩, rfl⟩
private theorem indXorCNF_mem_edge {m r : Nat} {π : VarOrder (r * m)} (hm : 1 ≤ m) {i : Nat} (hi : i + 1 < m)
    {s₁ s₂ : List Bool} (hs₁ : s₁.length = r) (hs₂ : s₂.length = r)
    (hx₁ : listXor s₁ = true) (hx₂ : listXor s₂ = false) :
    blockForbidClause π ⟨i, by omega⟩ s₁ ++ blockForbidClause π ⟨i + 1, hi⟩ s₂ ∈ indXorCNF π := by
  rw [indXorCNF_eq π hm]; apply lMemAL; apply lMemAR; refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by omega), ?_⟩
  split_ifs
  · refine List.mem_flatMap.mpr ⟨s₁, lMemF.mpr ⟨mem_boolTuples_of_length hs₁, hx₁⟩, ?_⟩
    exact lMemM.mpr ⟨s₂, lMemF.mpr ⟨mem_boolTuples_of_length hs₂, by simp [hx₂]⟩, rfl⟩
private theorem indXorCNF_mem_end {m r : Nat} {π : VarOrder (r * m)} (hm : 1 ≤ m) {s : List Bool}
    (hs : s.length = r) (hx : listXor s = true) :
    blockForbidClause π ⟨m - 1, Nat.sub_lt hm (by decide)⟩ s ∈ indXorCNF π := by
  rw [indXorCNF_eq π hm]; apply lMemAR; exact lMemM.mpr ⟨s, lMemF.mpr ⟨mem_boolTuples_of_length hs, hx⟩, rfl⟩
private theorem pairwise_disjoint_of_nodup {α β : Type} : ∀ {xs : List α}, xs.Nodup → ∀ (f : α → List β),
    (∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → ∀ y, y ∈ f a → y ∈ f b → False) →
    xs.Pairwise (fun a b => List.Disjoint (f a) (f b))
  | [], _, _, _ => List.Pairwise.nil
  | x :: _xs, hnd, f, hdisj =>
    let ⟨hx, hxs⟩ := lNdC.mp hnd
    List.pairwise_cons.mpr
      ⟨fun b hb _ hy1 hy2 => hdisj x mSelf b (mCons _ hb) (fun he => hx (he ▸ hb)) _ hy1 hy2,
       pairwise_disjoint_of_nodup hxs f fun a ha b hb => hdisj a (mCons _ ha) b (mCons _ hb)⟩
private theorem indXorCNF_nodup {m r : Nat} (π : VarOrder (r * m)) (hm : 1 ≤ m) (hr : 2 ≤ r) : (indXorCNF π).Nodup := by
  rw [indXorCNF_eq π hm]; set tups := boolTuples r; have hnd_t := boolTuples_nodup r
  have injF : ∀ {i} {a b : List Bool}, a ∈ boolTuples r → b ∈ boolTuples r →
      blockForbidClause π i a = blockForbidClause π i b → a = b := fun ha hb h =>
    (blockForbidClause_inj π (by omega) (boolTuples_length ha) (boolTuples_length hb) h).2
  have hnd_st : ((tups.filter (fun s => !listXor s)).map (blockForbidClause π ⟨0, hm⟩)).Nodup :=
    (hnd_t.filter _).map_on fun _ h1 _ h2 h => injF (lMemF.mp h1).1 (lMemF.mp h2).1 h
  have hnd_en : ((tups.filter listXor).map (blockForbidClause π ⟨m - 1, Nat.sub_lt hm (by decide)⟩)).Nodup :=
    (hnd_t.filter _).map_on fun _ h1 _ h2 h => injF (lMemF.mp h1).1 (lMemF.mp h2).1 h
  have hnd_ed : ((List.range (m - 1)).flatMap fun i => if hi : i + 1 < m then
      (tups.filter listXor).flatMap fun s₁ => (tups.filter (fun s => !listXor s)).map fun s₂ =>
        blockForbidClause π ⟨i, by omega⟩ s₁ ++ blockForbidClause π ⟨i + 1, hi⟩ s₂ else []).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun i _ => ?_, pairwise_disjoint_of_nodup List.nodup_range _
        fun i hi j hj hne c hc1 hc2 => ?_⟩
    · split_ifs with hii
      · refine List.nodup_flatMap.mpr ⟨fun s₁ _ => (hnd_t.filter _).map_on fun _ ha _ hb h =>
            injF (lMemF.mp ha).1 (lMemF.mp hb).1 (List.append_cancel_left h),
          pairwise_disjoint_of_nodup (hnd_t.filter _) _ fun s₁ hs1 s₁' hs1' hne c hc1 hc2 => ?_⟩
        obtain ⟨_, _, hc1e⟩ := lMemM.mp hc1; obtain ⟨_, _, hc2e⟩ := lMemM.mp hc2
        have hl1 : (blockForbidClause π ⟨i, by omega⟩ s₁).length =
            (blockForbidClause π ⟨i, by omega⟩ s₁').length := by
          rw [partialForbidLits_length, partialForbidLits_length]
        exact hne (injF (lMemF.mp hs1).1 (lMemF.mp hs1').1 (List.append_inj (hc1e.trans hc2e.symm) hl1).1)
      · exact List.nodup_nil
    · have hii1 : i + 1 < m := by have := List.mem_range.mp hi; omega
      have hij1 : j + 1 < m := by have := List.mem_range.mp hj; omega
      split_ifs at hc1; split_ifs at hc2
      obtain ⟨s₁, hs1, hm1⟩ := List.mem_flatMap.mp hc1; obtain ⟨_, _, hc1e⟩ := lMemM.mp hm1
      obtain ⟨s₁', hs1', hm2⟩ := List.mem_flatMap.mp hc2; obtain ⟨_, _, hc2e⟩ := lMemM.mp hm2
      have hl1 : (blockForbidClause π ⟨i, by omega⟩ s₁).length =
          (blockForbidClause π ⟨j, by omega⟩ s₁').length := by
        rw [partialForbidLits_length, partialForbidLits_length]
      have hie := (blockForbidClause_inj π (by omega) (boolTuples_length (lMemF.mp hs1).1)
        (boolTuples_length (lMemF.mp hs1').1) (List.append_inj (hc1e.trans hc2e.symm) hl1).1).1
      exact hne (congrArg Fin.val hie)
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hnd_st, hnd_ed, fun c hc1 d hd1 heq => ?_⟩, hnd_en,
      fun c hc1 d hd1 heq => ?_⟩
  · obtain ⟨s, _, rfl⟩ := lMemM.mp hc1; obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hd1; split_ifs at hi with hii
    · obtain ⟨s₁, _, h2⟩ := List.mem_flatMap.mp hi; obtain ⟨s₂, _, heqd⟩ := lMemM.mp h2
      have hlen := congrArg List.length (heq.trans heqd.symm)
      rw [partialForbidLits_length, lLenA, partialForbidLits_length, partialForbidLits_length] at hlen; omega
    · cases hi
  · rcases lMemA.mp hc1 with hst | hed
    · obtain ⟨s₁, hs1, rfl⟩ := lMemM.mp hst; obtain ⟨s₂, hs2, heqd⟩ := lMemM.mp hd1
      have hs := (blockForbidClause_inj π (by omega) (boolTuples_length (lMemF.mp hs1).1)
        (boolTuples_length (lMemF.mp hs2).1) (heq.trans heqd.symm)).2
      have hx1 := (lMemF.mp hs1).2; have hx2 := (lMemF.mp hs2).2; rw [hs, hx2] at hx1; cases hx1
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hed; split_ifs at hi with hii
      · obtain ⟨s₁, _, h2⟩ := List.mem_flatMap.mp hi; obtain ⟨s₂, _, heqc⟩ := lMemM.mp h2
        obtain ⟨_, _, heqd⟩ := lMemM.mp hd1; have hlen := congrArg List.length ((heqc.trans heq).trans heqd.symm)
        rw [lLenA, partialForbidLits_length, partialForbidLits_length, partialForbidLits_length] at hlen; omega
      · cases hi
private noncomputable def extendBlock {m r : Nat} (ρ : PartialAssign (r * m)) (π : VarOrder (r * m))
    (i : Fin m) (want : Bool) (hfree : ∃ j₀ : Fin r, ρ (indVar π i j₀) = none) :
    { s : List Bool // s.length = r ∧ listXor s = want ∧
      ∀ j : Fin r, ∀ b, ρ (indVar π i j) = some b → s.getD j.val false = b } := by
  let j₀ := Classical.choose hfree; have hj₀ : ρ (indVar π i j₀) = none := Classical.choose_spec hfree
  let raw : List Bool := (List.finRange r).map fun j => match ρ (indVar π i j) with | some b => b | none => false
  let flip := xor want (listXor raw)
  let s : List Bool := (List.finRange r).map fun j =>
    if j = j₀ then xor (match ρ (indVar π i j₀) with | some b => b | none => false) flip
    else match ρ (indVar π i j) with | some b => b | none => false
  have hs_len : s.length = r := by simp [s]
  have hxor : listXor s = want := by
    have hgen : ∀ (js : List (Fin r)) (f₁ f₂ : Fin r → Bool) (k : Fin r), k ∈ js → js.Nodup →
        (∀ x ∈ js, x ≠ k → f₁ x = f₂ x) →
        listXor (js.map f₁) = xor (f₁ k) (xor (f₂ k) (listXor (js.map f₂))) := by
      intro js; induction js with
      | nil => intro _ _ _ hk; cases hk
      | cons y ys ih =>
        intro f₁ f₂ k hk hnd hne; obtain ⟨hyn, hys⟩ := lNdC.mp hnd; rcases lMemC.mp hk with rfl | hky
        · have heq : ys.map f₁ = ys.map f₂ :=
            List.map_congr_left fun x hx => hne x (mCons _ hx) (fun he => hyn (he ▸ hx))
          simp only [List.map_cons, listXor, heq]; cases f₁ k <;> cases f₂ k <;> cases listXor (ys.map f₂) <;> rfl
        · have h1 := hne y mSelf (fun he => hyn (he ▸ hky))
          have ih' := ih f₁ f₂ k hky hys (fun x hx hxne => hne x (mCons _ hx) hxne)
          simp only [List.map_cons, listXor, ih', h1]
          cases f₁ k <;> cases f₂ k <;> cases f₂ y <;> cases listXor (ys.map f₂) <;> rfl
    have h1 := hgen (List.finRange r)
      (fun j => if j = j₀ then xor (match ρ (indVar π i j₀) with | some b => b | none => false) flip
        else match ρ (indVar π i j) with | some b => b | none => false)
      (fun j => match ρ (indVar π i j) with | some b => b | none => false) j₀
      (List.mem_finRange j₀) (List.nodup_finRange r) (fun x _ hx => by simp [hx])
    change listXor s = _ at h1; rw [h1]; simp only [↓reduceIte, hj₀]
    change xor (xor false flip) (xor false (listXor raw)) = want
    cases want <;> cases hx : listXor raw <;> simp [flip, hx]
  have hagree : ∀ j : Fin r, ∀ b, ρ (indVar π i j) = some b → s.getD j.val false = b := fun j b hρ => by
    have hne : j ≠ j₀ := fun he => by rw [he, hj₀] at hρ; cases hρ
    have hlt : j.val < s.length := by rw [hs_len]; exact j.isLt
    have hget : s[j.val]? = some (s.getD j.val false) := by simp [List.getD_eq_getElem?_getD, gEl hlt]
    have hget' : s[j.val]? = some b := by
      dsimp only [s]; rw [List.getElem?_map, gEl (by rw [List.length_finRange]; exact j.isLt), List.getElem_finRange]
      simp [hne, hρ]
    exact oInj (hget.symm.trans hget')
  exact ⟨s, hs_len, hxor, hagree⟩
private theorem indXor_block_free {m r : Nat} {π : VarOrder (r * m)} {ρ : PartialAssign (r * m)}
    (hr : 2 ≤ r) (hρ : assignAtMostOneAbove π ((r - 2) * m) ρ) (i : Fin m) :
    ∃ j₀ : Fin r, ρ (indVar π i j₀) = none := by
  let jA : Fin r := ⟨r - 2, by omega⟩; let jB : Fin r := ⟨r - 1, by omega⟩
  cases hA : ρ (indVar π i jA) with
  | none => exact ⟨jA, hA⟩
  | some _ =>
    cases hB : ρ (indVar π i jB) with
    | none => exact ⟨jB, hB⟩
    | some _ =>
      have hrankA : (r - 2) * m ≤ (π.toFun (indVar π i jA)).val := by
        dsimp only [indVar]; rw [π.right_inv]; dsimp only [jA]; exact Nat.le_add_right _ _
      have hrankB : (r - 2) * m ≤ (π.toFun (indVar π i jB)).val := by
        dsimp only [indVar]; rw [π.right_inv]; dsimp only [jB]
        have := Nat.mul_le_mul_right m (by omega : r - 2 ≤ r - 1); omega
      have heq := hρ (indVar π i jA) (indVar π i jB) (by simp [hA]) (by simp [hB]) hrankA hrankB
      have hj_eq := (indVar_inj π heq).2; have hval := congrArg Fin.val hj_eq; simp [jA, jB] at hval; omega
private theorem blockForbidClause_eq_of_eval_false {m r : Nat} {π : VarOrder (r * m)} {a : Assignment (r * m)}
    {i : Fin m} {s v : List Bool} (hs : s.length = r) (hv : v.length = r)
    (ha : ∀ j : Fin r, a (indVar π i j) = v.getD j.val false)
    (hfal : Clause.eval (blockForbidClause π i s) a = false) : s = v :=
  List.ext_getElem? fun j => by
    by_cases hj : j < r
    · have hg := (blockForbidClause_eval_false_iff π i s a).mp hfal ⟨j, hj⟩
      rw [ha ⟨j, hj⟩] at hg
      have h1 : s[j]'(by rw [hs]; exact hj) = v[j]'(by rw [hv]; exact hj) := by
        simpa [List.getD_eq_getElem?_getD, gEl (by rw [hs]; exact hj), gEl (by rw [hv]; exact hj)] using hg.symm
      rw [gEl (by rw [hs]; exact hj), gEl (by rw [hv]; exact hj), h1]
    · rw [List.getElem?_eq_none (by rw [hs]; omega), List.getElem?_eq_none (by rw [hv]; omega)]
private theorem indXor_assign_from_vec {m r : Nat} (π : VarOrder (r * m)) (hm : 1 ≤ m)
    {ρ : PartialAssign (r * m)} {orig : Clause (r * m)} (vec : Fin m → List Bool)
    (hvec_len : ∀ i, (vec i).length = r)
    (hvec_agr : ∀ i (j : Fin r) b, ρ (indVar π i j) = some b → (vec i).getD j.val false = b)
    (hnot0 : listXor (vec ⟨0, hm⟩) = false → blockForbidClause π ⟨0, hm⟩ (vec ⟨0, hm⟩) = orig)
    (hnotE : ∀ i (hi : i + 1 < m), listXor (vec ⟨i, by omega⟩) = true →
      listXor (vec ⟨i + 1, hi⟩) = false →
      blockForbidClause π ⟨i, by omega⟩ (vec ⟨i, by omega⟩) ++
        blockForbidClause π ⟨i + 1, hi⟩ (vec ⟨i + 1, hi⟩) = orig)
    (hnotM : listXor (vec ⟨m - 1, Nat.sub_lt hm (by decide)⟩) = true →
      blockForbidClause π ⟨m - 1, Nat.sub_lt hm (by decide)⟩
        (vec ⟨m - 1, Nat.sub_lt hm (by decide)⟩) = orig) :
    ∃ a : Assignment (r * m), (∀ v b, ρ v = some b → a v = b) ∧
      ∀ orig' ∈ indXorCNF π, orig' ≠ orig → Clause.eval orig' a = true := by
  let a : Assignment (r * m) := fun v =>
    let ij := (π.toFun v).val
    (vec ⟨ij % m, Nat.mod_lt _ hm⟩).getD (ij / m) false
  have ha : ∀ i (j : Fin r), a (indVar π i j) = (vec i).getD j.val false := fun i j => by
    dsimp only [a, indVar]; rw [π.right_inv]; dsimp only
    have hdiv : (j.val * m + i.val) / m = j.val := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hm,
        Nat.div_eq_of_lt i.isLt, Nat.zero_add]
    have hmod : (j.val * m + i.val) % m = i.val := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
    simp only [hdiv, hmod, Fin.eta]
  have ha_ext : ∀ v b, ρ v = some b → a v = b := fun v b hρv => by
    have hvlt : (π.toFun v).val < m * r := Nat.mul_comm r m ▸ (π.toFun v).isLt
    let i₀ : Fin m := ⟨(π.toFun v).val % m, Nat.mod_lt _ hm⟩
    let j₀ : Fin r := ⟨(π.toFun v).val / m, Nat.div_lt_of_lt_mul hvlt⟩
    have heq_v : indVar π i₀ j₀ = v := by
      dsimp only [indVar, i₀, j₀]
      have hdivmod : ((π.toFun v).val / m) * m + (π.toFun v).val % m = (π.toFun v).val := by
        rw [Nat.mul_comm, Nat.div_add_mod]
      exact (congrArg π.invFun (Fin.ext hdivmod)).trans (π.left_inv v)
    rw [← heq_v, ha i₀ j₀]; exact hvec_agr i₀ j₀ b (heq_v ▸ hρv)
  refine ⟨a, ha_ext, fun orig' ho' hne' => ?_⟩; rw [indXorCNF_eq π hm] at ho'; rcases lMemA.mp ho' with hse' | hend'
  · rcases lMemA.mp hse' with hst' | hed'
    · obtain ⟨s', hs', rfl⟩ := lMemM.mp hst'
      cases hev : Clause.eval (blockForbidClause π ⟨0, hm⟩ s') a
      · have hs_eq := blockForbidClause_eq_of_eval_false (boolTuples_length (lMemF.mp hs').1)
          (hvec_len _) (ha _) hev
        have hxf := (lMemF.mp hs').2
        have h0f : listXor (vec ⟨0, hm⟩) = false := by
          rw [← hs_eq]; cases hx' : listXor s' with | false => rfl | true => rw [hx'] at hxf; cases hxf
        exact absurd (congrArg (blockForbidClause π ⟨0, hm⟩) hs_eq |>.trans (hnot0 h0f)) hne'
      · rfl
    · obtain ⟨i', _, hi'⟩ := List.mem_flatMap.mp hed'; split_ifs at hi' with hii'
      · obtain ⟨s₁', hs1', h2'⟩ := List.mem_flatMap.mp hi'
        obtain ⟨s₂', hs2', rfl⟩ := lMemM.mp h2'
        dsimp only [Clause.eval] at *; rw [List.any_append, Bool.or_eq_true]; by_contra hboth
        simp only [not_or, Bool.not_eq_true] at hboth
        have e1 := blockForbidClause_eq_of_eval_false (boolTuples_length (lMemF.mp hs1').1)
          (hvec_len _) (ha _) hboth.1
        have e2 := blockForbidClause_eq_of_eval_false (boolTuples_length (lMemF.mp hs2').1)
          (hvec_len _) (ha _) hboth.2
        have h1t : listXor (vec ⟨i', by omega⟩) = true := e1 ▸ (lMemF.mp hs1').2
        have h2f : listXor (vec ⟨i' + 1, hii'⟩) = false := by
          have hf := (lMemF.mp hs2').2; rw [← e2]; cases hx2 : listXor s₂' with
          | false => rfl | true => rw [hx2] at hf; cases hf
        exact hne' (e1 ▸ e2 ▸ hnotE i' hii' h1t h2f)
      · cases hi'
  · obtain ⟨s', hs', rfl⟩ := lMemM.mp hend'
    cases hev : Clause.eval (blockForbidClause π ⟨m - 1, _⟩ s') a
    · have hs_eq := blockForbidClause_eq_of_eval_false (boolTuples_length (lMemF.mp hs').1)
        (hvec_len _) (ha _) hev
      exact absurd (congrArg (blockForbidClause π ⟨m - 1, _⟩) hs_eq |>.trans
        (hnotM (hs_eq ▸ (lMemF.mp hs').2))) hne'
    · rfl
/-- **`Ind_m[⊕r]` is `((r - 2) * m)`-Robust (MPR19 §5, Def. 5.1):** holds for every order
`π : VarOrder (r * m)`, every `m ≥ 1`, and every `r ≥ 2`. -/
theorem indXorCNF_kRobust {m r : Nat} (π : VarOrder (r * m)) (hm : 1 ≤ m) (hr : 2 ≤ r) :
    IsKRobust π ((r - 2) * m) (indXorCNF π) := by
  intro ρ hρ; have hfree : ∀ i : Fin m, ∃ j₀ : Fin r, ρ (indVar π i j₀) = none := indXor_block_free hr hρ
  have hnot_sat_of_agree : ∀ (i : Fin m) (s : List Bool),
      (∀ j : Fin r, ∀ b, ρ (indVar π i j) = some b → s.getD j.val false = b) →
      clauseSatisfiedBy (blockForbidClause π i s) ρ = false := fun i s hagr =>
    clauseSatisfiedBy_eq_false_iff.mpr fun lt hlt hsat => by
      obtain ⟨j, hj, rfl⟩ := (partialForbidLits_mem_iff π i r (Nat.le_refl r) s lt).mp hlt
      have h1 := hagr ⟨j, hj⟩ _ hsat; cases hs : s.getD j false <;> rw [hs] at h1 <;> cases h1
  have hagree_of_not_sat : ∀ (i : Fin m) (s : List Bool),
      clauseSatisfiedBy (blockForbidClause π i s) ρ = false →
      ∀ j : Fin r, ∀ b, ρ (indVar π i j) = some b → s.getD j.val false = b := fun i s hns j b hρj => by
    have hlt : ⟨indVar π i j, !(s.getD j.val false)⟩ ∈ blockForbidClause π i s :=
      (partialForbidLits_mem_iff π i r (Nat.le_refl r) s _).mpr ⟨j.val, j.isLt, rfl⟩
    have hne := clauseSatisfiedBy_eq_false_iff.mp hns _ hlt; rw [hρj] at hne
    cases hb : b <;> cases hs : s.getD j.val false <;> rw [hb, hs] at hne <;> first | rfl | exact absurd rfl hne
  have hunsat : (cnfRestrictAssign ρ (indXorCNF π)).Unsatisfiable := fun a => by
    by_contra htrue; have htr : CNF.eval (cnfRestrictAssign ρ (indXorCNF π)) a = true :=
      by_contra fun hn => htrue (Bool.eq_false_iff.mpr hn)
    let a' : Assignment (r * m) := fun v => match ρ v with | some b => b | none => a v
    have hev_of_not_sat : ∀ orig ∈ indXorCNF π, clauseSatisfiedBy orig ρ = false →
        Clause.eval orig a' = true := fun orig ho hns => by
      have hm_r : clauseRestrLits orig ρ ∈ cnfRestrictAssign ρ (indXorCNF π) :=
        lMemFM.mpr ⟨orig, ho, by simp [hns]⟩
      obtain ⟨lt, hlt, hl_ev⟩ := (Clause.eval_eq_true_iff _ a).mp ((CNF.eval_eq_true_iff _ a).mp htr _ hm_r)
      obtain ⟨hlt_o, hρ_n⟩ := mem_clauseRestrLits.mp hlt
      have ha'_eq : a' lt.var = a lt.var := by dsimp only [a']; rw [hρ_n]
      exact (Clause.eval_eq_true_iff orig a').mpr ⟨lt, hlt_o, by simpa [Lit.eval, ha'_eq] using hl_ev⟩
    let blockS (i : Fin m) : List Bool := (List.finRange r).map fun j => a' (indVar π i j)
    have hlen_bs : ∀ i, (blockS i).length = r := fun i => by simp [blockS]
    have hget_bs : ∀ i (j : Fin r), (blockS i).getD j.val false = a' (indVar π i j) := fun i j => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, gEl (by simp : j.val < (List.finRange r).length),
        List.getElem_finRange]; rfl
    have hb_fal : ∀ i, clauseSatisfiedBy (blockForbidClause π i (blockS i)) ρ = false ∧
        Clause.eval (blockForbidClause π i (blockS i)) a' = false := fun i =>
      ⟨hnot_sat_of_agree i (blockS i) fun j b hρj => by rw [hget_bs i j]; dsimp only [a']; rw [hρj],
       (blockForbidClause_eval_false_iff π i (blockS i) a').mpr fun j => (hget_bs i j).symm⟩
    have hpar_all : ∀ k, (hk : k < m) → listXor (blockS ⟨k, hk⟩) = true := by
      intro k; induction k with
      | zero =>
        intro hk; cases hx0 : listXor (blockS ⟨0, hk⟩) with
        | true => rfl
        | false =>
          have hev := hev_of_not_sat _ (indXorCNF_mem_start hm (hlen_bs _) hx0) (hb_fal ⟨0, hm⟩).1
          rw [(hb_fal ⟨0, hm⟩).2] at hev; cases hev
      | succ k ih =>
        intro hk; have hk0 : k < m := Nat.lt_of_succ_lt hk; have hpk := ih hk0
        cases hxk : listXor (blockS ⟨k + 1, hk⟩) with
        | true => rfl
        | false =>
          have hns : clauseSatisfiedBy (blockForbidClause π ⟨k, hk0⟩ (blockS ⟨k, hk0⟩) ++
              blockForbidClause π ⟨k + 1, hk⟩ (blockS ⟨k + 1, hk⟩)) ρ = false :=
            clauseSatisfiedBy_eq_false_iff.mpr fun lt hlt hsat => (lMemA.mp hlt).elim
              (clauseSatisfiedBy_eq_false_iff.mp (hb_fal ⟨k, hk0⟩).1 lt · hsat)
              (clauseSatisfiedBy_eq_false_iff.mp (hb_fal ⟨k + 1, hk⟩).1 lt · hsat)
          have hev := hev_of_not_sat _ (indXorCNF_mem_edge hm hk (hlen_bs _) (hlen_bs _) hpk hxk) hns
          dsimp only [Clause.eval] at hev; rw [List.any_append] at hev
          have f1 : (blockForbidClause π ⟨k, hk0⟩ (blockS ⟨k, hk0⟩)).any (·.eval a') = false := (hb_fal ⟨k, hk0⟩).2
          have f2 : (blockForbidClause π ⟨k + 1, hk⟩ (blockS ⟨k + 1, hk⟩)).any (·.eval a') = false :=
            (hb_fal ⟨k + 1, hk⟩).2
          rw [f1, f2] at hev; cases hev
    have hpend := hpar_all (m - 1) (Nat.sub_lt hm (by decide))
    have hev_e := hev_of_not_sat _ (indXorCNF_mem_end hm (hlen_bs _) hpend) (hb_fal ⟨m - 1, _⟩).1
    rw [(hb_fal ⟨m - 1, _⟩).2] at hev_e; cases hev_e
  have hmin : ∀ k < (cnfRestrictAssign ρ (indXorCNF π)).length,
      ∃ a : Assignment (r * m), CNF.eval ((cnfRestrictAssign ρ (indXorCNF π)).eraseIdx k) a = true := fun k hk => by
    let rf : Clause (r * m) → Option (Clause (r * m)) := fun c =>
      if clauseSatisfiedBy c ρ then none else some (clauseRestrLits c ρ)
    obtain ⟨orig, horig, hget_o, hall_er⟩ := filterMap_eraseIdx_mem_of_nodup rf (indXorCNF π) k hk
      (indXorCNF_nodup π hm hr)
    let cr := cnfRestrictAssign ρ (indXorCNF π); have hforig : rf orig = some (cr[k]'hk) := hget_o.symm.trans (gEl hk)
    have hnsf : clauseSatisfiedBy orig ρ = false := by
      dsimp only [rf] at hforig; split_ifs at hforig with hsat; exact Bool.eq_false_iff.mpr hsat
    have finish_from : ∀ a : Assignment (r * m), (∀ v b, ρ v = some b → a v = b) →
        (∀ orig' ∈ indXorCNF π, orig' ≠ orig → Clause.eval orig' a = true) →
        ∃ a' : Assignment (r * m), CNF.eval ((cnfRestrictAssign ρ (indXorCNF π)).eraseIdx k) a' = true :=
      fun a ha_ext hother => ⟨a, (CNF.eval_eq_true_iff _ a).mpr fun y hy => by
        obtain ⟨orig', horig', hne', hfy⟩ := hall_er y hy; dsimp only [rf] at hfy; split_ifs at hfy with hs'
        injection hfy with hfy'; subst hfy'
        have hnsf' : clauseSatisfiedBy orig' ρ = false := Bool.eq_false_iff.mpr hs'
        obtain ⟨lt, hlt, hl_ev⟩ := (Clause.eval_eq_true_iff orig' a).mp (hother orig' horig' hne')
        have hρn : ρ lt.var = none := by
          cases hrv : ρ lt.var with
          | none => rfl
          | some b =>
            have ha_b := ha_ext lt.var b hrv; dsimp only [Lit.eval] at hl_ev; rw [ha_b, beq_iff_eq] at hl_ev
            exact False.elim ((clauseSatisfiedBy_eq_false_iff.mp hnsf' lt hlt) (by rw [hrv, hl_ev]))
        exact (Clause.eval_eq_true_iff _ a).mpr ⟨lt, mem_clauseRestrLits.mpr ⟨hlt, hρn⟩, hl_ev⟩⟩
    rw [indXorCNF_eq π hm] at horig; rcases lMemA.mp horig with hse | hend
    · rcases lMemA.mp hse with hst | hed
      · obtain ⟨s₀, hs₀, rfl⟩ := lMemM.mp hst; have hs0_len := boolTuples_length (lMemF.mp hs₀).1
        let vec : Fin m → List Bool := fun i => if i.val = 0 then s₀ else (extendBlock ρ π i false (hfree i)).1
        have hvec_xor : ∀ i : Fin m, listXor (vec i) = false := fun i => by
          dsimp only [vec]; split_ifs with h0
          · have hf := (lMemF.mp hs₀).2; cases hx : listXor s₀ with | false => rfl | true => rw [hx] at hf; cases hf
          · exact (extendBlock ρ π i false (hfree i)).2.2.1
        obtain ⟨a, ha_ext, hother⟩ := indXor_assign_from_vec π hm (orig := blockForbidClause π ⟨0, hm⟩ s₀) vec
          (fun i => by dsimp only [vec]; split_ifs; exact hs0_len; exact (extendBlock ρ π i false (hfree i)).2.1)
          (fun i j b hρj => by
            dsimp only [vec]; split_ifs with h0
            · have hi0 : (⟨0, hm⟩ : Fin m) = i := Fin.ext h0.symm
              exact hagree_of_not_sat ⟨0, hm⟩ s₀ hnsf j b (by rwa [hi0])
            · exact (extendBlock ρ π i false (hfree i)).2.2.2 j b hρj)
          (fun _ => by simp only [vec, ↓reduceIte])
          (fun i hi h1 => by rw [hvec_xor ⟨i, by omega⟩] at h1; cases h1)
          (fun h1 => by rw [hvec_xor ⟨m - 1, Nat.sub_lt hm (by decide)⟩] at h1; cases h1)
        exact finish_from a ha_ext hother
      · obtain ⟨i₀, _, hi0⟩ := List.mem_flatMap.mp hed; split_ifs at hi0 with hii0
        · obtain ⟨s₁, hs1, h2⟩ := List.mem_flatMap.mp hi0; obtain ⟨s₂, hs2, rfl⟩ := lMemM.mp h2
          have hs1_len := boolTuples_length (lMemF.mp hs1).1; have hs2_len := boolTuples_length (lMemF.mp hs2).1
          let vec : Fin m → List Bool := fun i =>
            if i.val = i₀ then s₁ else if i.val = i₀ + 1 then s₂ else (extendBlock ρ π i (decide (i.val < i₀)) (hfree
              i)).1
          have hvec_xor : ∀ i : Fin m, listXor (vec i) = decide (i.val ≤ i₀) := fun i => by
            dsimp only [vec]; split_ifs with h1 h2
            · rw [h1]; simp [(lMemF.mp hs1).2]
            · have hgt : ¬ i.val ≤ i₀ := by omega
              rw [decide_eq_false hgt]; have hf2 := (lMemF.mp hs2).2
              cases hx2 : listXor s₂ with | false => rfl | true => rw [hx2] at hf2; cases hf2
            · have hlt_iff : i.val < i₀ ↔ i.val ≤ i₀ := by omega
              rw [(extendBlock ρ π i _ (hfree i)).2.2.1]; simp [hlt_iff]
          obtain ⟨a, ha_ext, hother⟩ := indXor_assign_from_vec π hm
            (orig := blockForbidClause π ⟨i₀, by omega⟩ s₁ ++ blockForbidClause π ⟨i₀ + 1, hii0⟩ s₂) vec
            (fun i => by dsimp only [vec]; split_ifs; exact hs1_len; exact hs2_len; exact (extendBlock ρ π i (decide
              (i.val < i₀)) (hfree i)).2.1)
            (fun i j b hρj => by
              dsimp only [vec]; split_ifs with h1 h2
              · have hi1 : (⟨i₀, by omega⟩ : Fin m) = i := Fin.ext h1.symm
                exact hagree_of_not_sat ⟨i₀, by omega⟩ s₁ (clauseSatisfiedBy_eq_false_iff.mpr fun lt hlt =>
                  clauseSatisfiedBy_eq_false_iff.mp hnsf lt (lMemAL _ hlt)) j b (by rwa [hi1])
              · have hi2 : (⟨i₀ + 1, hii0⟩ : Fin m) = i := Fin.ext h2.symm
                exact hagree_of_not_sat ⟨i₀ + 1, hii0⟩ s₂ (clauseSatisfiedBy_eq_false_iff.mpr fun lt hlt =>
                  clauseSatisfiedBy_eq_false_iff.mp hnsf lt (lMemAR _ hlt)) j b (by rwa [hi2])
              · exact (extendBlock ρ π i _ (hfree i)).2.2.2 j b hρj)
            (fun h1 => by rw [hvec_xor ⟨0, hm⟩] at h1; simp at h1)
            (fun i hi h1 h2 => by
              rw [hvec_xor ⟨i, by omega⟩] at h1; rw [hvec_xor ⟨i + 1, hi⟩] at h2
              have hi_eq : i = i₀ := by simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2; omega
              subst hi_eq; simp only [vec]; split_ifs <;> first | rfl | omega)
            (fun h1 => by
              rw [hvec_xor ⟨m - 1, Nat.sub_lt hm (by decide)⟩] at h1
              have hle := dEqT.mp h1; dsimp at hle; omega)
          exact finish_from a ha_ext hother
        · cases hi0
    · obtain ⟨s_e, hs_e, rfl⟩ := lMemM.mp hend; have hse_len := boolTuples_length (lMemF.mp hs_e).1
      let vec : Fin m → List Bool := fun i => if i.val = m - 1 then s_e else (extendBlock ρ π i true (hfree i)).1
      have hvec_xor : ∀ i : Fin m, listXor (vec i) = true := fun i => by
        dsimp only [vec]; split_ifs with hm1
        · exact (lMemF.mp hs_e).2
        · exact (extendBlock ρ π i true (hfree i)).2.2.1
      obtain ⟨a, ha_ext, hother⟩ := indXor_assign_from_vec π hm
        (orig := blockForbidClause π ⟨m - 1, Nat.sub_lt hm (by decide)⟩ s_e) vec
        (fun i => by dsimp only [vec]; split_ifs; exact hse_len; exact (extendBlock ρ π i true (hfree i)).2.1)
        (fun i j b hρj => by
          dsimp only [vec]; split_ifs with hm1
          · have him1 : (⟨m - 1, Nat.sub_lt hm (by decide)⟩ : Fin m) = i := Fin.ext hm1.symm
            exact hagree_of_not_sat ⟨m - 1, Nat.sub_lt hm (by decide)⟩ s_e hnsf j b (by rwa [him1])
          · exact (extendBlock ρ π i true (hfree i)).2.2.2 j b hρj)
        (fun h1 => by rw [hvec_xor ⟨0, hm⟩] at h1; cases h1)
        (fun i hi _ h2 => by rw [hvec_xor ⟨i + 1, hi⟩] at h2; cases h2)
        (fun _ => by simp only [vec, ↓reduceIte])
      exact finish_from a ha_ext hother
  refine ⟨⟨hunsat, hmin⟩, fun v hρv => ?_⟩; have hv_lt : (π.toFun v).val < m * r := Nat.mul_comm r m ▸ (π.toFun v).isLt
  let i : Fin m := ⟨(π.toFun v).val % m, Nat.mod_lt _ hm⟩
  let j : Fin r := ⟨(π.toFun v).val / m, Nat.div_lt_of_lt_mul hv_lt⟩
  have hiv : indVar π i j = v := by
    dsimp only [indVar, i, j]
    refine (congrArg π.invFun (Fin.ext ?_)).trans (π.left_inv v); dsimp; rw [Nat.mul_comm, Nat.div_add_mod]
  have hmem_v : ∀ (s : List Bool), (⟨indVar π i j, !(s.getD j.val false)⟩ : Lit (r * m)) ∈
      blockForbidClause π i s ∧ (⟨indVar π i j, !(s.getD j.val false)⟩ : Lit (r * m)).var = v := fun s =>
    ⟨(partialForbidLits_mem_iff π i r (Nat.le_refl r) s _).mpr ⟨j.val, j.isLt, rfl⟩, hiv⟩
  by_cases hi0 : i.val = 0
  · obtain ⟨s, hs_len, hs_xor, hs_agr⟩ := extendBlock ρ π i false (hfree i)
    have hhi0 : i = ⟨0, hm⟩ := Fin.ext hi0
    exact ⟨_, indXorCNF_mem_start hm hs_len hs_xor,
      hnot_sat_of_agree ⟨0, hm⟩ s fun j b h => hs_agr j b (hhi0 ▸ h), _, hhi0 ▸ (hmem_v s).1, (hmem_v s).2⟩
  · have hi_ge : 1 ≤ i.val := by omega
    let ip : Fin m := ⟨i.val - 1, by omega⟩
    have hip1 : i = ⟨ip.val + 1, by dsimp [ip]; omega⟩ := Fin.ext (by dsimp [ip]; omega)
    obtain ⟨s₁, hs1_len, hs1_xor, hs1_agr⟩ := extendBlock ρ π ip true (hfree ip)
    obtain ⟨s₂, hs2_len, hs2_xor, hs2_agr⟩ := extendBlock ρ π i false (hfree i)
    have hns : clauseSatisfiedBy (blockForbidClause π ip s₁ ++ blockForbidClause π i s₂) ρ = false :=
      clauseSatisfiedBy_eq_false_iff.mpr fun lt hlt => (lMemA.mp hlt).elim
        (clauseSatisfiedBy_eq_false_iff.mp (hnot_sat_of_agree ip s₁ hs1_agr) lt)
        (clauseSatisfiedBy_eq_false_iff.mp (hnot_sat_of_agree i s₂ hs2_agr) lt)
    exact ⟨_, hip1 ▸ indXorCNF_mem_edge hm (by omega) hs1_len hs2_len hs1_xor hs2_xor,
      hns, _, lMemAR _ (hmem_v s₂).1, (hmem_v s₂).2⟩
private def hcTree {m r : Nat} (π : VarOrder (r * m)) (i : Fin m) (suf : Clause (r * m))
    (leafStep : List Bool → DAGResStep (r * m)) :
    (d : Nat) → (p : List Bool) → (hp : p.length + d ≤ r) → Nat → List (DAGResStep (r * m))
  | 0, p, hp, _ => [leafStep p]
  | d + 1, p, hp, baseLen =>
      let sL := hcTree π i suf leafStep d (p ++ [false]) (by simp; omega) baseLen; let iL := baseLen + sL.length - 1
      let sR := hcTree π i suf leafStep d (p ++ [true]) (by simp; omega) (baseLen + sL.length)
      let iR := baseLen + sL.length + sR.length - 1; let c := partialForbidLits π i p.length (by omega) p ++ suf
      sL ++ sR ++ [.resolve (indVar π i ⟨p.length, by omega⟩) iL iR c]
private theorem hcTree_length {m r : Nat} (π : VarOrder (r * m)) (i : Fin m) (suf : Clause (r * m))
    (leafStep : List Bool → DAGResStep (r * m)) :
    ∀ d p hp baseLen, (hcTree π i suf leafStep d p hp baseLen).length = 2 ^ (d + 1) - 1
  | 0, _, _, _ => rfl
  | d + 1, p, hp, baseLen => by
    dsimp only [hcTree]; rw [lLenA, lLenA, lLenS, hcTree_length π i suf leafStep d (p ++ [false]),
      hcTree_length π i suf leafStep d (p ++ [true])]
    have hpow : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow _ _ (by decide); rw [Nat.pow_succ]; omega
private theorem dagStepsValid_append {n : Nat} {cnf : CNF n} : ∀ (xs ys : List (DAGResStep n)) (prev : List (Clause n)),
      dagStepsValid cnf prev (xs ++ ys) =
        (dagStepsValid cnf prev xs && dagStepsValid cnf (prev ++ xs.map DAGResStep.clause) ys)
  | [], ys, prev => by simp [dagStepsValid]
  | x :: xs, ys, prev => by
    dsimp only [List.cons_append, dagStepsValid, List.map_cons]
    rw [dagStepsValid_append xs ys (prev ++ [x.clause]), List.append_assoc, Bool.and_assoc]; rfl
private theorem hcTree_spec {m r : Nat} (π : VarOrder (r * m)) (i : Fin m) (cnf : CNF (r * m)) (suf : Clause (r * m))
    (leafStep : List Bool → DAGResStep (r * m)) :
    ∀ (d : Nat) (p : List Bool) (hp : p.length + d = r) (prev : List (Clause (r * m))),
      (∀ (s : List Bool), s.length = r → ∀ (prev' : List (Clause (r * m))),
        prev.length ≤ prev'.length → (∀ k < prev.length, prev'[k]? = prev[k]?) →
        (leafStep s).isValid cnf prev' = true ∧
        (leafStep s).clause = blockForbidClause π i s ++ suf ∧
        (leafStep s).clause.length ≤ r + suf.length) →
      let ss := hcTree π i suf leafStep d p (by omega) prev.length
      ss ≠ [] ∧ dagStepsValid cnf prev ss = true ∧
      getElem? (prev ++ ss.map DAGResStep.clause) (prev.length + ss.length - 1) =
        some (partialForbidLits π i p.length (by omega) p ++ suf) ∧
      ∀ st ∈ ss, st.clause.length ≤ r + suf.length
  | 0, p, hp, prev, hleaf => by
    have hpl : p.length = r := by omega
    obtain ⟨hv, hcl, hlen⟩ := hleaf p hpl prev (Nat.le_refl _) (fun _ _ => rfl)
    have hpf : partialForbidLits π i p.length (by omega) p = blockForbidClause π i p := by
      have hr_eq : p.length = r := hpl; cases hr_eq; rfl
    refine ⟨List.cons_ne_nil _ _, ?_, ?_, fun st hst => by rw [lMemS.mp hst]; exact hlen⟩
    · dsimp only [hcTree, dagStepsValid]; rw [hv]; rfl
    · simp only [hcTree, List.map_singleton, lLenS, hpf, ← hcl]
      rw [gAppR (by omega), show prev.length + 1 - 1 - prev.length = 0 by omega, List.getElem?_cons_zero]
  | d + 1, p, hp, prev, hleaf => by
    let sL := hcTree π i suf leafStep d (p ++ [false]) (by simp; omega) prev.length
    have ihL := hcTree_spec π i cnf suf leafStep d (p ++ [false]) (by simp; omega) prev hleaf
    let prev1 := prev ++ sL.map DAGResStep.clause
    have hlen1 : prev1.length = prev.length + sL.length := by dsimp only [prev1]; rw [lLenA, List.length_map]
    have ihR := hcTree_spec π i cnf suf leafStep d (p ++ [true]) (by simp; omega) prev1
      fun s hs prev' hge hpref => hleaf s hs prev' (Nat.le_trans (by dsimp only [prev1]; rw [lLenA]; omega) hge)
        fun k hk => (hpref k (by rw [hlen1]; omega)).trans (gAppL hk)
    let sR := hcTree π i suf leafStep d (p ++ [true]) (by simp; omega) prev1.length
    have hsR_eq : hcTree π i suf leafStep d (p ++ [true]) (by simp; omega) (prev.length + sL.length) = sR := by
      dsimp only [sR]; rw [hlen1]
    let iL := prev.length + sL.length - 1; let iR := prev.length + sL.length + sR.length - 1
    let piv := indVar π i ⟨p.length, by omega⟩; let c := partialForbidLits π i p.length (by omega) p ++ suf
    let prev2 := prev1 ++ sR.map DAGResStep.clause; have hsL_pos : 1 ≤ sL.length := List.length_pos_of_ne_nil ihL.1
    have hsR_pos : 1 ≤ sR.length := List.length_pos_of_ne_nil ihR.1
    have hgL : prev2[iL]? = some (partialForbidLits π i (p.length + 1) (by omega) (p ++ [false]) ++ suf) := by
      change getElem? (prev1 ++ sR.map DAGResStep.clause) iL = _
      have hiL_lt : iL < prev1.length := by dsimp only [iL]; rw [hlen1]; omega
      rw [gAppL hiL_lt]; simpa [iL, List.length_append] using ihL.2.2.1
    have hgR : prev2[iR]? = some (partialForbidLits π i (p.length + 1) (by omega) (p ++ [true]) ++ suf) := by
      change getElem? (prev1 ++ sR.map DAGResStep.clause) iR = _
      have hiR_eq : iR = prev1.length + sR.length - 1 := by dsimp only [iR]; rw [hlen1]
      rw [hiR_eq]; simpa [sR, List.length_append] using ihR.2.2.1
    rw [partialForbidLits_cons_last π i p.length (by omega) p rfl false] at hgL
    rw [partialForbidLits_cons_last π i p.length (by omega) p rfl true] at hgR
    have hv_step : (DAGResStep.resolve piv iL iR c).isValid cnf prev2 = true := by
      dsimp only [DAGResStep.isValid]; rw [hgL, hgR]; simp only [bAnd, dEqT, lAll, bOr, Bool.not_false, Bool.not_true]
      refine ⟨⟨⟨lMemAL _ (lMemAR _ (lMemS.mpr rfl)), lMemAL _ (lMemAR _ (lMemS.mpr rfl))⟩,
        fun lt hlt => ?_⟩, fun lt hlt => ?_⟩
      · rcases lMemA.mp hlt with h1 | h2
        · rcases lMemA.mp h1 with h1a | h1b
          · exact Or.inr (lMemAL _ h1a)
          · exact Or.inl (lMemS.mp h1b)
        · exact Or.inr (lMemAR _ h2)
      · rcases lMemA.mp hlt with h1 | h2
        · rcases lMemA.mp h1 with h1a | h1b
          · exact Or.inr (lMemAL _ h1a)
          · exact Or.inl (lMemS.mp h1b)
        · exact Or.inr (lMemAR _ h2)
    have hc_len : c.length ≤ r + suf.length := by dsimp only [c]; rw [lLenA, partialForbidLits_length]; omega
    have hval_all : dagStepsValid cnf prev (sL ++ sR ++ [DAGResStep.resolve piv iL iR c]) = true := by
      rw [dagStepsValid_append (sL ++ sR) [DAGResStep.resolve piv iL iR c] prev, dagStepsValid_append sL sR prev,
        ihL.2.1, Bool.true_and, bAnd]
      refine ⟨ihR.2.1, ?_⟩; dsimp only [dagStepsValid]; rw [List.map_append, ← List.append_assoc, hv_step]; rfl
    have hlast_eq : getElem? (prev ++ (sL ++ sR ++ [DAGResStep.resolve piv iL iR c]).map DAGResStep.clause)
        (prev.length + (sL ++ sR ++ [DAGResStep.resolve piv iL iR c]).length - 1) = some c := by
      simp only [List.map_append, List.map_singleton, ← List.append_assoc, lLenA, lLenS]
      have hlen_sub : prev.length + (sL.length + sR.length + 1) - 1 = prev2.length := by
        dsimp only [prev2, prev1]; rw [lLenA, lLenA, List.length_map, List.length_map]; omega
      rw [hlen_sub]; change getElem? (prev2 ++ [c]) prev2.length = some c; exact gHere prev2 c
    refine ⟨?_, ?_, ?_, fun st hst => ?_⟩
    · dsimp only [hcTree]; simp
    · dsimp only [hcTree]; rw [hsR_eq]; exact hval_all
    · dsimp only [hcTree]; rw [hsR_eq]; exact hlast_eq
    · dsimp only [hcTree] at hst; rw [hsR_eq] at hst
      rcases lMemA.mp hst with h1 | h2
      · rcases lMemA.mp h1 with hL | hR; exact ihL.2.2.2 st hL; exact ihR.2.2.2 st hR
      · rw [lMemS.mp h2]; exact hc_len
private def indXorStepLoop {m r : Nat} (π : VarOrder (r * m)) {k : Nat} (hk0 : k < m) (hk : k + 1 < m)
    (prevIdx : List Bool → Nat) : List (List Bool) → Nat → List (DAGResStep (r * m))
  | [], _ => []
  | s₂ :: rest, curLen =>
      let t := hcTree π ⟨k, hk0⟩ (blockForbidClause π ⟨k + 1, hk⟩ s₂) (fun s₁ =>
        if listXor s₁ then .axiomClause (blockForbidClause π ⟨k, hk0⟩ s₁ ++ blockForbidClause π ⟨k + 1, hk⟩ s₂)
        else .weaken (prevIdx s₁) (blockForbidClause π ⟨k, hk0⟩ s₁ ++ blockForbidClause π ⟨k + 1, hk⟩ s₂))
        r [] (by simp) curLen
      t ++ indXorStepLoop π hk0 hk prevIdx rest (curLen + t.length)
private def indXorStepBuild {m r : Nat} (π : VarOrder (r * m)) (hm : 1 ≤ m) : (k : Nat) → (hk : k < m) →
      { p : List (DAGResStep (r * m)) × (List Bool → Nat) //
        p.1 ≠ [] ∧ dagStepsValid (indXorCNF π) [] p.1 = true ∧
        (∀ s ∈ (boolTuples r).filter (fun s => !listXor s),
          getElem? (p.1.map DAGResStep.clause) (p.2 s) = some (blockForbidClause π ⟨k, hk⟩ s)) ∧
        ∀ st ∈ p.1, st.clause.length ≤ 2 * r }
  | 0, hk => by
    let startTupls := (boolTuples r).filter (fun s => !listXor s)
    let ss := startTupls.map (fun s => DAGResStep.axiomClause (blockForbidClause π ⟨0, hk⟩ s))
    have hne_tups : ∃ s, s ∈ startTupls :=
      ⟨List.replicate r false, lMemF.mpr ⟨mem_boolTuples_of_length (by simp), by
        clear * -; induction r with
        | zero => rfl
        | succ r ih => rw [List.replicate_succ, listXor]; simp [ih]⟩⟩
    have hne : ss ≠ [] := by
      obtain ⟨s, hs⟩ := hne_tups; exact fun he => by
        have hm0 : DAGResStep.axiomClause (blockForbidClause π ⟨0, hk⟩ s) ∈ ss := lMemM.mpr ⟨s, hs, rfl⟩
        rw [he] at hm0; cases hm0
    have hv : dagStepsValid (indXorCNF π) [] ss = true := by
      have hgen : ∀ (xs : List (List Bool)) (prev : List (Clause (r * m))),
          (∀ s ∈ xs, blockForbidClause π ⟨0, hk⟩ s ∈ indXorCNF π) →
          dagStepsValid (indXorCNF π) prev (xs.map fun s => .axiomClause (blockForbidClause π ⟨0, hk⟩ s)) = true := by
        intro xs; induction xs with
        | nil => intros; rfl
        | cons x xs ih =>
          intro prev hmem; simp only [List.map_cons, dagStepsValid, DAGResStep.isValid, decide_eq_true_eq, bAnd]
          exact ⟨hmem x mSelf, ih (prev ++ [blockForbidClause π ⟨0, hk⟩ x]) fun y hy => hmem y (mCons _ hy)⟩
      refine hgen startTupls [] fun s hs =>
        indXorCNF_mem_start hm (boolTuples_length (lMemF.mp hs).1)
          (by have h1 := (lMemF.mp hs).2; cases hx : listXor s with
            | false => rfl | true => rw [hx] at h1; cases h1)
    let idxFn : List Bool → Nat := fun s => startTupls.idxOf s
    refine ⟨(ss, idxFn), hne, hv, fun s hs => ?_, fun st hst => ?_⟩
    · simp only [ss, List.map_map, Function.comp_def, DAGResStep.clause]
      have hidx : startTupls.idxOf s < startTupls.length := List.idxOf_lt_length_of_mem hs
      rw [List.getElem?_map, gEl hidx, Option.map_some, List.getElem_idxOf]
    · obtain ⟨s, _, rfl⟩ := lMemM.mp hst; dsimp only [DAGResStep.clause]; rw [partialForbidLits_length]; omega
  | k + 1, hk => by
    have hk0 : k < m := Nat.lt_of_succ_lt hk
    obtain ⟨⟨prevS, prevIdx⟩, hprev_ne, hprev_v, hprev_map, hprev_w⟩ := indXorStepBuild π hm k hk0
    let targets := (boolTuples r).filter (fun s => !listXor s)
    let leaf (s₂ : List Bool) : List Bool → DAGResStep (r * m) := fun s₁ =>
      if listXor s₁ then .axiomClause (blockForbidClause π ⟨k, hk0⟩ s₁ ++ blockForbidClause π ⟨k + 1, hk⟩ s₂)
      else .weaken (prevIdx s₁) (blockForbidClause π ⟨k, hk0⟩ s₁ ++ blockForbidClause π ⟨k + 1, hk⟩ s₂)
    have htree_len : ∀ s₂ base, (hcTree π ⟨k, hk0⟩ (blockForbidClause π ⟨k + 1, hk⟩ s₂) (leaf s₂) r []
        (by simp) base).length = 2 ^ (r + 1) - 1 := fun s₂ base =>
      hcTree_length π ⟨k, hk0⟩ _ _ r [] (by simp) base
    have hloop_spec : ∀ (xs : List (List Bool)) (curPrev : List (Clause (r * m))),
        curPrev.length ≥ prevS.length → (∀ i < prevS.length, curPrev[i]? = getElem? (prevS.map DAGResStep.clause) i) →
        (∀ s₂ ∈ xs, s₂ ∈ targets) →
        let app := indXorStepLoop π hk0 hk prevIdx xs curPrev.length
        dagStepsValid (indXorCNF π) curPrev app = true ∧
        app.length = xs.length * (2 ^ (r + 1) - 1) ∧
        (∀ idx (hidx : idx < xs.length),
          getElem? (curPrev ++ app.map DAGResStep.clause)
            (curPrev.length + idx * (2 ^ (r + 1) - 1) + (2 ^ (r + 1) - 1) - 1) =
              some (blockForbidClause π ⟨k + 1, hk⟩ (xs[idx]'hidx))) ∧
        ∀ st ∈ app, st.clause.length ≤ 2 * r := by
      intro xs; induction xs with
      | nil =>
        intro curPrev _ _ _; refine ⟨rfl, (by simp [indXorStepLoop]), (fun _ hidx => by cases hidx),
          fun _ h => by cases h⟩
      | cons s₂ rest ih =>
        intro curPrev hge hpref hsub; have hs2_mem := hsub s₂ mSelf
        have hspec := hcTree_spec π ⟨k, hk0⟩ (indXorCNF π) (blockForbidClause π ⟨k + 1, hk⟩ s₂)
          (leaf s₂) r [] (by simp) curPrev fun s₁ hs1 prev' hge' hpref' => by
            have hcl_len : (blockForbidClause π ⟨k, hk0⟩ s₁ ++ blockForbidClause π ⟨k + 1, hk⟩ s₂).length ≤
                r + (blockForbidClause π ⟨k + 1, hk⟩ s₂).length := by rw [lLenA, partialForbidLits_length]
            by_cases hxor : listXor s₁ = true
            · dsimp only [leaf]; simp only [hxor, ↓reduceIte, DAGResStep.isValid, decide_eq_true_eq]
              have hx2 : listXor s₂ = false := by
                have h2 := (lMemF.mp hs2_mem).2; cases hx : listXor s₂ with
                | false => rfl | true => rw [hx] at h2; cases h2
              exact ⟨indXorCNF_mem_edge hm hk hs1 (boolTuples_length (lMemF.mp hs2_mem).1) hxor hx2, rfl, hcl_len⟩
            · have hxf : listXor s₁ = false := Bool.eq_false_iff.mpr hxor
              dsimp only [leaf]; simp only [hxf, bFI, ↓reduceIte, DAGResStep.isValid]
              have hget_prev := hprev_map s₁ (lMemF.mpr ⟨mem_boolTuples_of_length hs1, by simp [hxf]⟩)
              have hi_lt : prevIdx s₁ < prevS.length := by
                rw [← List.length_map (f := DAGResStep.clause)]; exact (gSome.mp hget_prev).1
              have hg_cur := (hpref' (prevIdx s₁) (Nat.lt_of_lt_of_le hi_lt hge)).trans
                ((hpref (prevIdx s₁) hi_lt).trans hget_prev)
              refine ⟨?_, rfl, hcl_len⟩; rw [hg_cur]; exact lAll.mpr fun _ hx => dEqT.mpr (lMemAL _ hx)
        let t1 := hcTree π ⟨k, hk0⟩ (blockForbidClause π ⟨k + 1, hk⟩ s₂) (leaf s₂) r [] (by simp) curPrev.length
        have ht1_len : t1.length = 2 ^ (r + 1) - 1 := htree_len s₂ _
        have ht1_pos : 1 ≤ t1.length := List.length_pos_of_ne_nil hspec.1
        let curNext := curPrev ++ t1.map DAGResStep.clause
        have hlen_cn : curNext.length = curPrev.length + t1.length := by
          dsimp only [curNext]; rw [lLenA, List.length_map]
        have hih := ih curNext (Nat.le_trans hge (by simp [curNext])) (fun i hi => by
          simpa [curNext, gAppL (Nat.lt_of_lt_of_le hi hge)] using hpref i hi) (fun x hx => hsub x (mCons _ hx))
        have hstep_eq : indXorStepLoop π hk0 hk prevIdx (s₂ :: rest) curPrev.length =
            t1 ++ indXorStepLoop π hk0 hk prevIdx rest (curPrev.length + t1.length) := rfl
        have hlen_app := hih.2.1; refine ⟨?_, ?_, fun idx hidx => ?_, fun st hst => ?_⟩
        · rw [hstep_eq, dagStepsValid_append, hspec.2.1, Bool.true_and]; simpa [curNext] using hih.1
        · rw [hlen_cn, ht1_len] at hlen_app; rw [hstep_eq, lLenA, ht1_len, hlen_app, lLenC, Nat.succ_mul]; omega
        · cases idx with
          | zero =>
            have hlt1 : curPrev.length + t1.length - 1 < (curPrev ++ t1.map DAGResStep.clause).length := by
              rw [lLenA, List.length_map]; omega
            rw [Nat.zero_mul, Nat.add_zero, ← ht1_len, hstep_eq, List.map_append, ← List.append_assoc, gAppL hlt1]
            simpa [partialForbidLits] using hspec.2.2.1
          | succ idx' =>
            have hidx' : idx' < rest.length := by simp at hidx; omega
            have hrec := hih.2.2.1 idx' hidx'
            have hidx_eq : curPrev.length + ((idx' + 1) * (2 ^ (r + 1) - 1)) + (2 ^ (r + 1) - 1) - 1 =
                curNext.length + idx' * (2 ^ (r + 1) - 1) + (2 ^ (r + 1) - 1) - 1 := by
              rw [hlen_cn, ht1_len, Nat.succ_mul]; omega
            rw [hstep_eq, List.map_append, ← List.append_assoc, ← hlen_cn, hidx_eq]; exact hrec
        · rw [hstep_eq] at hst; rcases lMemA.mp hst with h1 | h2
          · exact Nat.le_trans (hspec.2.2.2 st h1) (by rw [partialForbidLits_length]; omega)
          · rw [← hlen_cn] at h2; exact hih.2.2.2 st h2
    have hsp := hloop_spec targets (prevS.map DAGResStep.clause) (by simp) (fun _ _ => rfl) (fun _ h => h)
    let app := indXorStepLoop π hk0 hk prevIdx targets (prevS.map DAGResStep.clause).length
    have hv_all : dagStepsValid (indXorCNF π) [] (prevS ++ app) = true := by
      rw [dagStepsValid_append, hprev_v, Bool.true_and]; exact hsp.1
    refine ⟨(prevS ++ app, fun s => prevS.length + targets.idxOf s * (2 ^ (r + 1) - 1) +
        (2 ^ (r + 1) - 1) - 1),
      (fun he => hprev_ne (List.append_eq_nil_iff.mp he).1), hv_all, fun s hs => ?_, fun st hst => ?_⟩
    · have hidx := List.idxOf_lt_length_of_mem hs
      have hget := hsp.2.2.1 (targets.idxOf s) hidx; simp only [List.length_map, List.getElem_idxOf] at hget
      simpa [app, List.map_append, Nat.add_assoc] using hget
    · rcases lMemA.mp hst with h1 | h2; exact hprev_w st h1; exact hsp.2.2.2 st h2
/-- **`Ind_m[⊕r]` Upper Bound:** `indXorCNF π` admits an explicit `DAGResProof` of width at most
`2 * r` (`O(r)`, independent of `m`), for every order `π`, `m ≥ 1`, and `r ≥ 1`. -/
theorem indXorCNF_width_ub {m r : Nat} (π : VarOrder (r * m)) (hm : 1 ≤ m) (hr : 1 ≤ r) :
    ∃ δ : DAGResProof (indXorCNF π), δ.width ≤ 2 * r := by
  obtain ⟨⟨prevS, prevIdx⟩, hne_p, hv_p, hmap_p, hw_p⟩ := indXorStepBuild π hm (m - 1) (Nat.sub_lt hm (by decide))
  let leaf : List Bool → DAGResStep (r * m) := fun s =>
    if listXor s then .axiomClause (blockForbidClause π ⟨m - 1, Nat.sub_lt hm (by decide)⟩ s)
    else .weaken (prevIdx s) (blockForbidClause π ⟨m - 1, Nat.sub_lt hm (by decide)⟩ s)
  let finTree := hcTree π ⟨m - 1, Nat.sub_lt hm (by decide)⟩ [] leaf r [] (by simp) prevS.length
  have hspec := hcTree_spec π ⟨m - 1, Nat.sub_lt hm (by decide)⟩ (indXorCNF π) [] leaf r [] (by simp)
    (prevS.map DAGResStep.clause) fun s hs prev' hge hpref => by
      by_cases hx : listXor s = true
      · dsimp only [leaf]; simp only [hx, ↓reduceIte, DAGResStep.isValid, decide_eq_true_eq]
        exact ⟨indXorCNF_mem_end hm hs hx, (List.append_nil _).symm,
          by dsimp only [DAGResStep.clause]; rw [partialForbidLits_length]; omega⟩
      · have hxf : listXor s = false := Bool.eq_false_iff.mpr hx
        dsimp only [leaf]; simp only [hxf, bFI, ↓reduceIte, DAGResStep.isValid]
        have hget := hmap_p s (lMemF.mpr ⟨mem_boolTuples_of_length hs, by simp [hxf]⟩)
        have hlt : prevIdx s < (prevS.map DAGResStep.clause).length := (gSome.mp hget).1; rw [(hpref _ hlt).trans hget]
        exact ⟨lAll.mpr fun _ h => dEqT.mpr h, (List.append_nil _).symm,
          by dsimp only [DAGResStep.clause]; rw [partialForbidLits_length]; omega⟩
  let full := prevS ++ finTree
  have hne_f : full ≠ [] := fun he => hne_p (List.append_eq_nil_iff.mp he).1
  have hft_pos : 1 ≤ finTree.length := List.length_pos_of_ne_nil (by simpa [finTree] using hspec.1)
  have hv_f : dagStepsValid (indXorCNF π) [] full = true := by
    rw [dagStepsValid_append, hv_p, Bool.true_and]; simpa [finTree] using hspec.2.1
  have hlast_f : (full.getLast hne_f).clause = [] := by
    have hget := hspec.2.2.1; simp only [List.length_map] at hget
    have hlt : prevS.length + finTree.length - 1 < full.length := by simp [full]; omega
    have hg_full : getElem? (full.map DAGResStep.clause) (full.length - 1) = some [] := by
      simpa [full, List.map_append, List.length_append, partialForbidLits] using hget
    rw [List.getElem?_map, gEl (show full.length - 1 < full.length by omega)] at hg_full
    injection hg_full with hc; rw [List.getLast_eq_getElem hne_f]; exact hc
  refine ⟨⟨full, hv_f, hne_f, hlast_f⟩, dagStepsWidth_le_of_all fun st hst => ?_⟩
  refine Nat.le_trans (length_dedupLits_le _) ?_; rcases lMemA.mp hst with h1 | h2
  · exact hw_p st h1
  · exact Nat.le_trans (hspec.2.2.2 st (by simpa [finTree] using h2)) (by simp; omega)
/-- **Theorem 5.3 / 2.15 (`theorem_5_3_ordered_firstL_vs_width_sep`, MPR19 §5 & §2):**
for every variable-ordering family `πFam` and every slack fraction `ε = ε_num / ε_den > 0`,
there exists a parity parameter `r` and an infinite family `Ind_m[⊕r]` (`m ≥ 3`, `N = r * m`)
refutable in constant `O(r)` resolution width (`≤ 2 * r`, hence polynomial size in
`CDCL(π-D, FIRST-L)` by `Thm 2.14`) yet **unconditionally unprovable** (`IsEmpty`) in
`CDCL(π-D, WIDTH-((ε_den - ε_num) * N / ε_den))`. -/
theorem theorem_5_3_ordered_firstL_vs_width_sep (πFam : ∀ n : Nat, VarOrder n)
    (ε_num ε_den : Nat) (hden : 0 < ε_den) (hpos : 0 < ε_num) (hlt : ε_num ≤ ε_den) :
    ∃ r : Nat, 2 ≤ r ∧ ∀ m ≥ 3,
      let N := r * m; let F := indXorCNF (πFam N); let wBound := ((ε_den - ε_num) * N) / ε_den
      F.Unsatisfiable ∧
      (∃ δ : DAGResProof F, δ.width ≤ 2 * r) ∧
      IsEmpty (MPRCDCLRefutation [amendPiD (πFam N), amendWidth wBound] F) := by
  let r := max 7 (3 * ε_den + 1)
  have hr2 : 2 ≤ r := by dsimp [r]; omega
  refine ⟨r, hr2, fun m hm => ?_⟩; let N := r * m; let π := πFam N; let F := indXorCNF π
  let wBound := ((ε_den - ε_num) * N) / ε_den
  have h1m : 1 ≤ m := by omega
  obtain ⟨δ, hδ_w⟩ := indXorCNF_width_ub π h1m (by omega : 1 ≤ r)
  refine ⟨(dagRes_to_resProof δ).elim fun rp _ => resProof_sound rp, ⟨δ, hδ_w⟩, ⟨fun R => ?_⟩⟩
  have hm_lt : wBound < (r - 2) * m := by
    have hr7 : 7 ≤ r := by dsimp [r]; omega
    have hr_d : 3 * ε_den + 1 ≤ r := by dsimp [r]; omega
    have hmul : (ε_den - ε_num) * (r * m) < ε_den * ((r - 2) * m) := by
      have hsub1 : ε_den * (r - 2) + 2 * ε_den = ε_den * r := by
        rw [Nat.mul_comm 2 ε_den, ← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      have hsub2 : (ε_den - ε_num) * r + ε_num * r = ε_den * r := by rw [← Nat.add_mul, Nat.sub_add_cancel hlt]
      have hpos_r : r ≤ ε_num * r := by simpa using Nat.mul_le_mul_right r hpos
      have h1 : (ε_den - ε_num) * r < ε_den * (r - 2) := by omega
      rw [← Nat.mul_assoc, ← Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right h1 (by omega)
    exact Nat.div_lt_of_lt_mul hmul
  have h2r_lt : 2 * r < (r - 2) * m := by
    have hr7 : 7 ≤ r := by dsimp [r]; omega
    have hmul3 : (r - 2) * 3 ≤ (r - 2) * m := Nat.mul_le_mul_left _ hm; omega
  let R₀ : MPRCDCLRefutation [amendPiD π] F :=
    { steps := R.steps
      valid := by
        have hsub : ∀ st steps, mprStepsAllowed [amendPiD π, amendWidth wBound] st steps →
            mprStepsAllowed [amendPiD π] st steps := by
          intro st steps hv; induction steps generalizing st with
          | nil => trivial
          | cons a rest ih =>
            refine ⟨⟨hv.1.1, hv.1.2.1, fun am ham => ?_, hv.1.2.2.2⟩, ih _ hv.2⟩
            simp at ham; subst ham; exact hv.1.2.2.1 _ mSelf
        exact hsub _ _ R.valid
      refuted := R.refuted }
  let w := (r - 2) * m; have hrob := indXorCNF_kRobust π h1m hr2; let P := orderedCDCLBase_to_piP0 R₀
  obtain ⟨k₀, hk₀, C, hC_eq, _, _, htriv, hlow⟩ := firstAlmostSmall_contains_lowVars π hrob P
  have hi_C : optAt (piP0Exec [] P.steps) k₀ = some (Sum.inl C) := by
    have h2 := (p0StepsValAt π F P.steps [] k₀ hk₀ P.valid).2
    rw [lLenN, Nat.zero_add] at h2; rwa [p0StepClause_eq_line.mp hC_eq] at h2
  obtain ⟨out, hor_orig, hbranch⟩ := orderedCDCLBase_to_piP0_origins R₀ k₀ C hi_C
  have hsub_low : ∀ v : Fin N, (π.toFun v).val < w → ∃ lt ∈ out, lt.var = v := fun v hv => by
    obtain ⟨lt, hlt_C, hlv⟩ := hlow v hv; rcases hbranch with hinc | ⟨tIdx, tFull, ht_lt, ht_get, pivots, hpiv, hout_p⟩
    · exact ⟨lt, hinc lt hlt_C, hlv⟩
    · have hnotin : lt.var ∉ pivots := fun hp => by
        obtain ⟨e, he, hep, hreas⟩ := hpiv lt.var hp
        have ht_lt_len : tIdx < P.steps.length := by
          have hlenP : (piP0Exec [] P.steps).length = P.steps.length := by rw [p0ExecLen, lLenN, Nat.zero_add]
          exact hlenP ▸ (gSome.mp ht_get).1
        have ht_get' : getElem? (piP0Exec [] (P.steps.take P.steps.length)) tIdx = some (Sum.inr tFull) := by
          simpa [optAt] using ht_get
        obtain ⟨ht_tr, ht_d⟩ := htriv tIdx ht_lt ht_lt_len tFull
          (p0Exec_take_line P.valid ht_lt_len (Nat.le_refl _) ht_get')
        have hge := unit_rank_ge_of_trailKTrivial ht_tr ht_d he hreas; rw [hep, hlv] at hge; omega
      exact ⟨lt, hout_p lt hlt_C hnotin, hlv⟩
  have hw_le_out : w ≤ clauseWidth out := by
    have hwN : w ≤ N := Nat.mul_le_mul_right m (by omega)
    let lows : List (Fin N) := (List.finRange w).map fun i : Fin w => π.invFun ⟨i.val, Nat.lt_of_lt_of_le i.isLt hwN⟩
    have hnd : lows.Nodup := (List.nodup_finRange w).map_on fun i _ j _ heq => by
      have h1 := congrArg (fun x => (π.toFun x).val) heq; simp only [π.right_inv] at h1; exact Fin.ext h1
    have hsub : ∀ v ∈ lows, v ∈ (dedupLits out).map Lit.var := fun v hv => by
      obtain ⟨i, _, rfl⟩ := lMemM.mp hv
      have hlt_v : (π.toFun (π.invFun ⟨i.val, Nat.lt_of_lt_of_le i.isLt hwN⟩)).val < w := by
        rw [π.right_inv]; exact i.isLt
      obtain ⟨lt, hlt_o, hlt_v'⟩ := hsub_low _ hlt_v; exact lMemM.mpr ⟨lt, lMemD.mpr hlt_o, hlt_v'⟩
    have hlen := nodup_length_le_of_subset lows ((dedupLits out).map Lit.var) hnd hsub
    simpa [lows, List.length_map, List.length_finRange, clauseWidth] using hlen
  rcases hor_orig with hax | ⟨wl, bl, hmem_R, rfl⟩
  · have := indXorCNF_clauseWidth_le π out hax; omega
  · have hwalk : ∀ st steps, mprStepsAllowed [amendPiD π, amendWidth wBound] st steps →
        ∀ a ∈ steps, match a with | .learn w' _ => clauseWidth w'.learned ≤ wBound | _ => True := by
      intro st steps hv a ha; induction steps generalizing st with
      | nil => cases ha
      | cons hd tl ih =>
        rcases lMemC.mp ha with rfl | htl
        · exact hv.1.2.2.1 (amendWidth wBound) (mCons _ mSelf)
        · exact ih (hd.apply st) hv.2 htl
    have := hwalk { db := F, tr := [] } R.steps R.valid (.learn wl bl) hmem_R; dsimp only at this; omega
/-! ## Section 6: Lattice Synthesis, Concrete `[MPR-E1..E4]` Witnesses, & Four-Barrier Bridges -/
/-- **Theorem 6 (`ordered_cdcl_strategy_lattice_synthesis`):** unifies MPR19 strategy simulations,
`OrderedRes ⊊_p GeneralRes`, `TreeRes ⋈_p OrderedRes`, `Ind_m[⊕r]` breakdown, and `CDCL` lattice. -/
theorem ordered_cdcl_strategy_lattice_synthesis (πFam : ∀ n : Nat, VarOrder n) :
    ((PSimulates (orderedCDCLDecisionSystem πFam) (orderedResReverseSystem πFam) ∧ PSimulates (orderedResReverseSystem
      πFam) (orderedCDCLDecisionSystem πFam)) ∧
      (PSimulates orderedCDCLDecisionAnySystem orderedResSystem ∧ PSimulates orderedResSystem
        orderedCDCLDecisionAnySystem)) ∧
    ((PSimulates (orderedCDCLBaseSystem πFam) (orderedCDCLFirstSystem πFam) ∧ PSimulates (orderedCDCLFirstSystem πFam)
      (piP0System πFam) ∧
        PSimulates (piP0System πFam) (orderedCDCLBaseSystem πFam)) ∧
      (PSimulates (piP0System πFam) dagResSystem ∧ PSimulates dagResSystem (piP0System πFam)) ∧
      (PSimulates (piP0WeakenSystem πFam) dagResSystem ∧ PSimulates dagResSystem (piP0WeakenSystem πFam)) ∧
      (PSimulates (orderedCDCLFirstSystem πFam) dagResSystem ∧ PSimulates dagResSystem (orderedCDCLFirstSystem πFam)) ∧
      (PSimulates (orderedCDCLBaseSystem πFam) cdclSystem ∧ PSimulates cdclSystem (orderedCDCLBaseSystem πFam))) ∧
    ((PSimulates dagResSystem orderedResSystem ∧ ¬ PSimulates orderedResSystem dagResSystem) ∧
      (PSimulates dagResSystem orderedCDCLDecisionAnySystem ∧ ¬ PSimulates orderedCDCLDecisionAnySystem dagResSystem) ∧
      PSimulates (orderedCDCLFirstSystem πFam) (orderedCDCLDecisionSystem πFam)) ∧
    (∀ (ε_num ε_den : Nat), 0 < ε_den → 0 < ε_num → ε_num ≤ ε_den → ∃ r : Nat, 2 ≤ r ∧ ∀ m ≥ 3,
      let N := r * m; let F := indXorCNF (πFam N); let wBound := ((ε_den - ε_num) * N) / ε_den
      (∃ δ : DAGResProof F, δ.width ≤ 2 * r) ∧ IsEmpty (MPRCDCLRefutation [amendPiD (πFam N), amendWidth wBound] F)) ∧
    ((¬ PSimulates PNP.BussFregePHP.treeResSystem orderedResSystem ∧ ¬ PSimulates orderedResSystem
      PNP.BussFregePHP.treeResSystem) ∧
      (PSimulates PNP.RegularResAndROBP.regularResSystem PNP.BussFregePHP.treeResSystem ∧ ¬ PSimulates
        PNP.BussFregePHP.treeResSystem PNP.RegularResAndROBP.regularResSystem) ∧
      (PSimulates cdclSystem dagResSystem ∧ PSimulates dagResSystem cdclSystem)) := by
  have hlat := PNP.CDCLRestartsEquivDAGRes.sat_solver_resolution_lattice_synthesis
  have hdag_reg : PSimulates dagResSystem PNP.RegularResAndROBP.regularResSystem :=
    PNP.TC0Frege.PSimulates.trans hlat.2.2.2.2.1.2.1.2 (PNP.TC0Frege.PSimulates.trans hlat.2.2.2.2.1.1 hlat.2.2.2.1.1)
  have hdag_ord : PSimulates dagResSystem orderedResSystem :=
    PNP.TC0Frege.PSimulates.trans hdag_reg regularRes_p_simulates_orderedRes
  have hord_not_dag : ¬ PSimulates orderedResSystem dagResSystem := fun h =>
    PNP.OrderedResVsTreeResIncomparability.orderedRes_strictly_p_dominated_by_regularRes.2
      (PNP.TC0Frege.PSimulates.trans h hdag_reg)
  have h41 := theorem_4_1_orderedCDCL_equiv_piP0 πFam; have h214 := theorem_2_14_firstL_equiv_generalRes πFam
  have hdec := orderedCDCLDecision_p_equiv_orderedResReverse πFam
  have hdec_any := orderedCDCLDecisionAny_p_equiv_orderedRes
  have hordRev_to_ord : PSimulates orderedResSystem (orderedResReverseSystem πFam) := ⟨1, 1, fun {n cnf} p =>
    ⟨⟨(πFam n).reverse, p⟩, by
      show p.size ≤ 1 * (p.size + cnfSize cnf + n + 2) ^ 1; simp only [Nat.pow_one, Nat.one_mul]; omega⟩⟩
  have hfirst_to_dec : PSimulates (orderedCDCLFirstSystem πFam) (orderedCDCLDecisionSystem πFam) :=
    PNP.TC0Frege.PSimulates.trans h214.1.1 (PNP.TC0Frege.PSimulates.trans hdag_ord (PNP.TC0Frege.PSimulates.trans
      hordRev_to_ord hdec.2))
  refine ⟨⟨hdec, hdec_any⟩, ⟨⟨h41.1, h41.2.1, h41.2.2.1⟩, theorem_2_17_piP0_equiv_dagRes πFam,
      theorem_4_3_piP0Weaken_equiv_dagRes πFam, h214.1, h214.2⟩,
    ⟨⟨hdag_ord, hord_not_dag⟩, ⟨PNP.TC0Frege.PSimulates.trans hdag_ord hdec_any.2,
      fun h => hord_not_dag (PNP.TC0Frege.PSimulates.trans hdec_any.2 h)⟩, hfirst_to_dec⟩,
    ?_ ,
    ⟨PNP.OrderedResVsTreeResIncomparability.treeRes_orderedRes_incomparable, hlat.2.1, hlat.2.2.2.2.1.2.1⟩⟩
  · intro e1 e2 h1 h2 h3
    obtain ⟨r, hr, hfor⟩ := theorem_5_3_ordered_firstL_vs_width_sep πFam e1 e2 h1 h2 h3
    exact ⟨r, hr, fun m hm => ⟨(hfor m hm).2.1, (hfor m hm).2.2⟩⟩
/-- **`[MPR-E1]` Concrete Witness (`decide`/`rfl`):** explicit 2-variable formula refutable in both
`CDCL(id-D, DECISION-L)` and `OrderedRes (id.reverse)`. -/
theorem mpr_e1_witness :
    let cnf : CNF 2 := [[⟨1, true⟩], [⟨1, false⟩, ⟨0, true⟩], [⟨0, false⟩]]
    let resSteps : List (DAGResStep 2) :=
      [.axiomClause [⟨1, true⟩], .axiomClause [⟨1, false⟩, ⟨0, true⟩],
       .resolve ⟨1, by decide⟩ 0 1 [⟨0, true⟩], .axiomClause [⟨0, false⟩],
       .resolve ⟨0, by decide⟩ 2 3 []]
    dagStepsValid cnf [] resSteps = true ∧
    dagStepsOrdered (VarOrder.id 2).reverse [] resSteps = true ∧
    MPRAction.basicValid { db := cnf, tr := [] } (.unitProp 0 ⟨1, true⟩) = true := by
  decide
/-- **`[MPR-E2]` Concrete Witness (`decide`/`rfl`):** explicit step that is `π`-half-ordered
(`resStepHalfOrdered = true`) while violating bottom-up `π`-ordering (`resStepPiOrdered = false`). -/
theorem mpr_e2_witness :
    let prev : List (Clause 2) := [[⟨0, true⟩], [⟨0, false⟩, ⟨1, true⟩]]
    let st : ResStep 2 := .resolve ⟨0, by decide⟩ 0 1 [⟨1, true⟩]
    resStepHalfOrdered (VarOrder.id 2) prev st = true ∧
    resStepPiOrdered (VarOrder.id 2) prev st = false := by
  decide
/-- **`[MPR-E3]` Concrete Witness (`decide`/`rfl`):** explicit valid `π-P₀` clause/trail derivation
using `Decision` and symmetric `Learning` (`piP0StepsValid = true`). -/
theorem mpr_e3_witness :
    let cnf : CNF 2 := [[⟨0, true⟩], [⟨0, false⟩]]
    let ss : List (PiP0Step 2) :=
      [.axiomClause [⟨0, true⟩], .axiomClause [⟨0, false⟩], .emptyTrail,
       .decideTrail 2 ⟨0, by decide⟩ true, .learnClause 0 1 3 ⟨0, by decide⟩ true []]
    piP0StepsValid (VarOrder.id 2) cnf [] ss = true ∧
    optAt (piP0Exec [] ss) 4 = some (Sum.inl []) := by
  decide
/-- **`[MPR-E4]` Concrete Witness (`decide`/`rfl`):** explicit 4-variable `Ind_2[⊕2]` CNF check
(`8` clauses, width `≤ 4`, and binary edge clauses fail `isAlmostSmallBool` for `w = 0`). -/
theorem mpr_e4_witness :
    let F := indXorCNF (VarOrder.id (2 * 2)) (m := 2) (r := 2)
    F.length = 8 ∧ isAlmostSmallBool (VarOrder.id 4) 0 [⟨⟨0, by decide⟩, true⟩, ⟨⟨1, by decide⟩,
      false⟩] = false ∧ cnfWidth F = 4 := by
  refine ⟨by decide, by decide, Nat.le_antisymm (indXorCNF_cnfWidth_le _) ?_⟩
  have hm : [⟨⟨0, by decide⟩, false⟩, ⟨⟨2, by decide⟩, true⟩, ⟨⟨1, by decide⟩, true⟩, ⟨⟨3, by decide⟩,
    true⟩] ∈ indXorCNF (VarOrder.id (2 * 2)) (m := 2) (r := 2) := by decide
  exact Nat.le_trans (by decide) (clauseWidth_le_cnfWidth hm)
/-- **Unrelativized MPR19 & Four-Barrier Atlas (`ordered_cdcl_unrelativized_barriers_atlas`):** unites the MPR19
strategy lattice, width separation, and binary compilation with unrelativized complexity barriers. -/
theorem ordered_cdcl_unrelativized_barriers_atlas (πFam : ∀ n : Nat, VarOrder n) :
    (PSimulates (orderedCDCLFirstSystem πFam) dagResSystem ∧ PSimulates dagResSystem (orderedCDCLFirstSystem πFam) ∧
      PSimulates dagResSystem orderedCDCLDecisionAnySystem ∧ ¬ PSimulates orderedCDCLDecisionAnySystem dagResSystem ∧
      BMPolyTimeFn mprOptLiftClauseWord) ∧
    (∀ {n k : Nat}, PNP.CDCLClauseLearning1UIPCore.AssertingLearningScheme n → ∀ {cnf : CNF n},
      HasNarrowWidthRefutation cnf k → ∃ σ : CDCLRefutation cnf,
        PNP.CDCLClauseLearning1UIPCore.cdclConflicts σ ≤ (2 * n + 1) ^ k * (k * (n + 1)) + 1 ∧
        σ.size ≤ (2 * n + 1) ^ k * (k * (n + 1) * (n + 2)) + (n + 1)) ∧
    ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom → ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧ PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ {p n d : Nat}, 1 ≤ p → ∀ (T : PNP.AlgebrizationBarrier.AlgQueryTree (n + 1) p), T.depth ≤ d →
        (∀ X Y, T.eval (PNP.AlgebrizationBarrier.mleExt p (PNP.AlgebrizationBarrier.pairOracle X Y)) =
          PNP.AlgebrizationBarrier.disjPred X Y) → 2 ^ (2 ^ n) ≤ p ^ (2 * d))) ∧
    (∀ lenTerm fBit, (∀ n : Nat,
        let N := n + (5 * n + 1) + 2 + PNP.SecondOrderBoundedArith.circuitEncLen n (5 * n + 1)
        n + (5 * n + 1) ≤ lenTerm.evalLen (fun _ => 0) (PNP.ParisWilkieAC0FregeIndependence.singleLen N)) →
      IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 lenTerm (PNP.PichVTC0AndVNC1Unprovability.witnessedCircuitLBMatrix fBit)])) :=
  let hlat := ordered_cdcl_strategy_lattice_synthesis πFam
  let haft := PNP.CDCLWidthAndRestartsAtlas.aft_cdcl_width_and_restarts_grand_atlas
  let halg := PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np
  let hpich := PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast
  ⟨⟨hlat.2.1.2.2.2.1.1, hlat.2.1.2.2.2.1.2, hlat.2.2.1.2.1.1, hlat.2.2.1.2.1.2, mprOptLiftClauseWord_bm⟩,
   (fun {n k} S {_} href => (haft.2.1 (n := n) (k := k) S href).1),
   ⟨PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier, halg.2.2.1⟩, hpich.2.1⟩
/-- **Isolated `[Entailment.Consistent Peano]` Grand Capstone (`ordered_cdcl_grand_barrier_peano_capstone`):**
isolates `[Entailment.Consistent Peano]` when uniting MPR19 with `four_barrier_and_escape_route_synthesis`. -/
theorem ordered_cdcl_grand_barrier_peano_capstone [Entailment.Consistent Peano] (πFam : ∀ n : Nat, VarOrder n) :
    (PSimulates (orderedCDCLFirstSystem πFam) dagResSystem ∧ PSimulates dagResSystem (orderedCDCLFirstSystem πFam) ∧
      ¬ PSimulates orderedCDCLDecisionAnySystem dagResSystem) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧ (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) :=
  let hlat := ordered_cdcl_strategy_lattice_synthesis πFam
  let hgb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  ⟨⟨hlat.2.1.2.2.2.1.1, hlat.2.1.2.2.2.1.2, hlat.2.2.1.2.1.2⟩, ⟨hgb.1.1.1, hgb.1.1.2.1, hgb.1.1.2.2.2.2.2.2⟩⟩
end PNP.OrderedCDCLProofSystemsAtlas
