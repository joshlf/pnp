/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OrderedDecisionCDCLCore
import PNP.HalfOrderedResSimulationCore
import PNP.CDCLRestartsEquivDAGRes
import PNP.CDCLWidthAndRestartsAtlas
import PNP.HeytingFPBinaryBridge
import PNP.OrderedResVsTreeResIncomparability
import PNP.AtseriasDalmauWidthDuality
/-!
# Ordered-Decision CDCL General-Resolution Simulation, Binary Compilation, & `k`-Robustness (`MPR '19/'22` §§4–5a)
Formalizes the core simulation, clocked binary-machine compilation, and robustness foundations of
Mull, Pang, and Razborov (*On CDCL-Based Proof Systems with the Ordered Decision Strategy*,
`arXiv:1909.04135`, `doi:10.48550/arXiv.1909.04135`; *SAT 2020*,
`doi:10.1007/978-3-030-51825-7_12`; *SIAM J. Comput.* 2022, `doi:10.1137/20m1362528`):
1. **Lifting, Variable Deletion `Del_S(Π)`, & Recursive `Sim` (`Section 3`, Defs 4.4–4.5, Lems 4.7–4.9, Thm 4.10):**
   Constructs connected resolution pruning `pruneResProof`, variable deletion `Del_S(Π)`,
   Claim 4.6, Lemma 4.7, Lemma 4.8 (`restrictResProof_exists`), Lemma 4.9, and the full
   recursive `Sim` theorem with active-variable guards, proving `piP0System πFam ≤_p dagResSystem`.
2. **Constructive Binary-Machine `BMPolyTimeFn` Compilation (`Section 4`, `HeytingFPBinaryBridge`):**
   Compiles canonical self-delimiting word encodings of MPR19 literals, clauses, variable orders,
   and optional-literal lifting streams into clocked `BinaryMachine` transducers (`BMPolyTimeFn`).
-/
namespace PNP.OrderedCDCLWidthAndSepCore
open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BussFregePHP (PSimulates cnfSize cnfSize_le cnfSize_append)
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem dagResSystem)
open PNP.OptimalProofSystems (unSatWord)
open PNP.CDCLAssertingLearningCore
open PNP.RegularResAndROBP (dagStepResolvedVars dagResolvedVarsRun)
open PNP.SubResolutionHierarchyCore
open PNP.OrderedDecisionCDCLCore
open PNP.HalfOrderedResSimulationCore
open PNP.CDCLRestartsEquivDAGRes
open PNP.HeytingRefutationLattice (pairWord fstWord sndWord pairWord_inj
  pairWord_length fstWord_pairWord sndWord_pairWord)
open PNP.HeytingFPBinaryBridge (BMPolyTimeFn CorePolyTimeFn bmPolyTimeFn_const bmPolyTimeFn_comp
  bmPolyTimeFn_pair bmPolyTimeFn_iteBool bmPolyTimeFn_isNil bmPolyTimeFn_fst bmPolyTimeFn_snd
  corePolyTimeFn_iff_bmPolyTimeFn)
private abbrev bAnd := @Bool.and_eq_true
private abbrev bOr := @Bool.or_eq_true
private abbrev bNeT := @Bool.not_eq_true'
private abbrev bFI := @Bool.false_eq_true
private abbrev bEqF := @Bool.eq_false_iff
private abbrev dEqT := @decide_eq_true_eq
private abbrev dEqF := @decide_eq_false_iff_not
private abbrev bEq := @beq_iff_eq
private abbrev bNe := @bne_iff_ne
private abbrev bFNe := @beq_false_of_ne
private abbrev gAppL := @List.getElem?_append_left
private abbrev gAppR := @List.getElem?_append_right
private abbrev gSome := @List.getElem?_eq_some_iff
private abbrev gEl := @List.getElem?_eq_getElem
private abbrev lLenA := @List.length_append
private abbrev lLenC := @List.length_cons
private abbrev lLenN := @List.length_nil
private abbrev lLenS := @List.length_singleton
private abbrev lFilt := @List.length_filter_le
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
private abbrev lGLMem := @List.getLast_mem
private abbrev mCons := @List.mem_cons_of_mem
private abbrev mSelf := @List.mem_cons_self
private abbrev lMemGE := @List.mem_of_getElem?
private abbrev lAll := @List.all_eq_true
private abbrev lAny := @List.any_eq_true
private abbrev lGdG := @List.getD_eq_getElem?_getD
private abbrev oInj := @Option.some.inj
private abbrev nMulL := @Nat.mul_le_mul_left
private abbrev nMulR := @Nat.mul_le_mul_right
private abbrev nLeT := @Nat.le_trans
private abbrev nPow2 := @Nat.pow_two
private abbrev nNeLt := @Nat.ne_of_lt
private abbrev pPref := @piP0Exec_getElem?_prefix
private abbrev pvApp := @piP0StepsValid_append
private abbrev peApp := @piP0Exec_append
private abbrev csI := @clauseSetEq_iff
private abbrev exI := @exactResValid_iff
private abbrev cfI := @Clause.falsifiedBy_iff
private abbrev mbIff := @memBool_iff_mpr
private abbrev mbF := @memBool_false_iff_mpr
private abbrev iTautF := @isTautology_false_iff
private abbrev dAppL := @getD_append_left'
private abbrev dAppR := @getD_append_right'
private abbrev lMemD := @mem_dedupLits
private abbrev piMinI := @isPiSmallestUnassigned_iff
private theorem gHere {α : Type} (xs : List α) (x : α) : getElem? (xs ++ [x]) xs.length = some x := by
 rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
private theorem csRefl {n : Nat} (c : Clause n) : clauseSetEq c c = true := csI.mpr fun _ => Iff.rfl
private theorem taNone {n : Nat} {t : List (TrailEntry n)} {v : Fin n} (h : trailHasVar t v = false) :
    trailAssign t v = none := trailAssign_none_of_not_hasVar h
private theorem exSwap {n : Nat} {cL cR : Clause n} {piv : Fin n} {out : Clause n} (a : Bool) :
    (if a then exactResValid cL cR piv out else exactResValid cR cL piv out) = true ↔ ⟨piv, a⟩ ∈ cL ∧
    ⟨piv, !a⟩ ∈ cR ∧ ∀ lt : Lit n, lt ∈ out ↔ (lt ≠ ⟨piv, a⟩ ∧ lt ∈ cL) ∨ (lt ≠ ⟨piv, !a⟩ ∧ lt ∈ cR) := by
  cases a
  · simp only [bFI, ↓reduceIte, exI, Bool.not_false]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, fun lt => (h3 lt).trans or_comm⟩,
      fun ⟨h1, h2, h3⟩ => ⟨h2, h1, fun lt => (h3 lt).trans or_comm⟩⟩
  · simp only [↓reduceIte, exI, Bool.not_true]
private theorem gAppLS {α : Type} {xs : List α} (ys : List α) {i : Nat} {x : α} (h : optAt xs i = some x) :
    optAt (xs ++ ys) i = some x := by dsimp only [optAt] at h ⊢; rw [gAppL (gSome.mp h).1]; exact h
/-! ## Section 3: Lifting, Variable Deletion `Del_S(Π)`, & `Sim` (`Theorem 4.10 / 2.17 / 2.14`) -/
/-- Connected non-tautological resolution refutation (`Def 4.5` precondition): every non-final
node `m < steps.length - 1` appears as an antecedent of some later resolution step `p > m`. -/
structure ConnectedResProof {n : Nat} (cnf : CNF n) extends ResProof cnf where
 connected : ∀ m < steps.length - 1, ∃ p v iL iR c,
  m < p ∧ p < steps.length ∧ optAt steps p = some (.resolve v iL iR c) ∧ (m = iL ∨ m = iR)
/-- Number of `.resolve` steps in `steps` whose pivot satisfies predicate `S`. -/
def resCountIn {n : Nat} (S : Fin n → Bool) : List (ResStep n) → Nat
 | [] => 0 | .resolve v _ _ _ :: ss => (if S v then 1 else 0) + resCountIn S ss | _ :: ss => resCountIn S ss
/-- Total number of `.resolve` steps in `steps`. -/
abbrev resCount {n : Nat} (steps : List (ResStep n)) : Nat := resCountIn (fun _ => true) steps
/-- Antecedent index multiset emitted by `.resolve` steps in `steps`. -/
private def rEdges {n : Nat} : List (ResStep n) → List Nat
 | [] => [] | .resolve _ iL iR _ :: ss => iL :: iR :: rEdges ss | _ :: ss => rEdges ss
private theorem rEdgesL {n : Nat} : ∀ steps : List (ResStep n), (rEdges steps).length = 2 * resCount steps
 | [] => rfl | .axiomClause _ :: ss => (by simp [rEdges, resCount, resCountIn, rEdgesL ss])
 | .resolve _ _ _ _ :: ss => (by simp [rEdges, resCount, resCountIn, rEdgesL ss]; omega)
private theorem memREdge {n : Nat} : ∀ {steps : List (ResStep n)} {p : Nat} {v : Fin n} {iL iR : Nat} {c : Clause n},
  optAt steps p = some (.resolve v iL iR c) → iL ∈ rEdges steps ∧ iR ∈ rEdges steps
 | [], _, _, _, _, _, h => (by cases h) | .axiomClause _ :: ss, 0, _, _, _, _, h => (by cases h)
 | .resolve _ _ _ _ :: ss, 0, v, iL, iR, c, h => (by injection h with heq; cases heq; exact ⟨mSelf, mCons _ mSelf⟩)
 | s :: ss, p + 1, v, iL, iR, c, h => by
   have ih := memREdge (steps := ss) (p := p) h; cases s with
   | axiomClause _ => exact ih
   | resolve _ _ _ _ =>
    simp only [rEdges]; exact ⟨mCons _ (mCons _ ih.1), mCons _ (mCons _ ih.2)⟩
/-- Connected proof size is bounded by `2 * resCount + 1`. -/
theorem connSzRc {n : Nat} {cnf : CNF n} (R : ConnectedResProof cnf) : R.steps.length ≤ 2 * resCount R.steps + 1 := by
 have hsub : ∀ m ∈ List.range (R.steps.length - 1), m ∈ rEdges R.steps := fun m hm => by
  obtain ⟨p, v, iL, iR, c, _, _, hp, hor⟩ := R.connected m (List.mem_range.mp hm); have hm' := memREdge hp
  exact hor.elim (fun h => h ▸ hm'.1) (fun h => h ▸ hm'.2)
 have hle := nodup_length_le_of_subset _ _ List.nodup_range hsub; rw [List.length_range, rEdgesL] at hle; omega
/-- Deduplicated list of variables actively resolved in `steps`. -/
def activeResVars {n : Nat} (steps : List (ResStep n)) : List (Fin n) :=
 dedupLits (steps.filterMap fun | .resolve v _ _ _ => some v | _ => none)
/-- `activeResVars steps` has no duplicates. -/
theorem nodup_activeResVars {n : Nat} (steps : List (ResStep n)) : (activeResVars steps).Nodup := nodup_dedupLits _
private theorem mAV {n : Nat} {steps : List (ResStep n)} {v : Fin n} : v ∈ activeResVars steps ↔ ∃ iL iR c, .resolve v
   iL iR c ∈ steps := by
 simp only [activeResVars, lMemD, lMemFM]; constructor
 · rintro ⟨s, hs, hsome⟩; cases s with
   | axiomClause _ => cases hsome
   | resolve u iL iR c => simp only [Option.some.injEq] at hsome; subst hsome; exact ⟨iL, iR, c, hs⟩
 · rintro ⟨iL, iR, c, hs⟩; exact ⟨.resolve v iL iR c, hs, rfl⟩
/-- Axioms explicitly invoked in `steps`. -/
def usedAxioms {n : Nat} (steps : List (ResStep n)) : CNF n :=
 steps.filterMap fun | .axiomClause c => some c | _ => none
private theorem mUA {n : Nat} {steps : List (ResStep n)} {c : Clause n} : c ∈ usedAxioms steps ↔ .axiomClause c ∈
   steps := by
 simp only [usedAxioms, lMemFM]; constructor
 · rintro ⟨s, hs, hsome⟩; cases s with | axiomClause d => cases hsome; exact hs | resolve _ _ _ _ => cases hsome
 { exact fun hc => ⟨.axiomClause c, hc, rfl⟩ }
private theorem rcMono {n : Nat} {S₁ S₂ : Fin n → Bool} (h : ∀ v, S₁ v = true → S₂ v = true) : ∀ ss : List
  (ResStep n), resCountIn S₁ ss ≤ resCountIn S₂ ss
 | [] => Nat.le_refl 0 | .axiomClause _ :: ss => rcMono h ss
 | .resolve v _ _ _ :: ss => by
   dsimp only [resCountIn]; have ih := rcMono h ss; cases h1 : S₁ v with
   | false => simp only [bFI, ↓reduceIte, Nat.zero_add]; omega | true => rw [h v h1]; simp only [↓reduceIte]; omega
private theorem rcDisj {n : Nat} {S₁ S₂ : Fin n → Bool} (hdisj : ∀ v, !(S₁ v && S₂ v) = true) : ∀ ss : List
  (ResStep n), resCountIn S₁ ss + resCountIn S₂ ss ≤ resCountIn (fun v => S₁ v || S₂ v) ss
 | [] => Nat.le_refl 0 | .axiomClause _ :: ss => rcDisj hdisj ss
 | .resolve v _ _ _ :: ss => by
   dsimp only [resCountIn]; have ih := rcDisj hdisj ss; have hd := hdisj v
   by_cases h1 : S₁ v = true <;> by_cases h2 : S₂ v = true; { simp [h1, h2] at hd }
   { have h2f : S₂ v = false := bEqF.mpr h2; simp [h1, h2f]; omega }
   { have h1f : S₁ v = false := bEqF.mpr h1; simp [h1f, h2]; omega }
   { have h1f : S₁ v = false := bEqF.mpr h1; have h2f : S₂ v = false := bEqF.mpr h2; simp [h1f, h2f]; omega }
private theorem rcZ {n : Nat} (U : Fin n → Bool) : ∀ ls : List (ResStep n), (∀ v ∈ activeResVars ls, U v = false) →
  resCountIn U ls = 0
 | [] => fun _ => rfl | .axiomClause _ :: ss => fun h => rcZ U ss h
 | .resolve u _ _ _ :: ss => fun h => by
   have hu : U u = false := h u (mAV.mpr ⟨_, _, _, mSelf⟩)
   simp only [resCountIn, hu, bFI, ↓reduceIte, Nat.zero_add]; exact rcZ U ss fun v hv =>
    h v (let ⟨a, b, c, hm⟩ := mAV.mp hv; mAV.mpr ⟨a, b, c, mCons _ hm⟩)
private theorem cWlk {n : Nat} {cnf : CNF n} (R : ConnectedResProof cnf) (P : Nat → Prop) (hstep : ∀ m p v iL iR c, m
  < p → p < R.steps.length → R.steps[p]? = some (.resolve v iL iR c) → (m = iL ∨ m = iR) → P m → P p) : ∀ d m, m <
  R.steps.length → R.steps.length - 1 - m = d → P m → P (R.steps.length - 1) := by
 intro d; induction d using Nat.strong_induction_on with
 | h d ih =>
  intro m hm hd hpm; by_cases hlast : m = R.steps.length - 1; { subst hlast; exact hpm }
  obtain ⟨p, v, iL, iR, c, hmp, hp_lt, hp_eq, hor⟩ := R.connected m (by omega)
  exact ih (R.steps.length - 1 - p) (by omega) p hp_lt rfl (hstep m p v iL iR c hmp hp_lt hp_eq hor hpm)
private theorem rBnd {n : Nat} {cnf : CNF n} (R : ResProof cnf) : ∀ i < R.steps.length, match R.steps[i]? with
  | some (.resolve _ iL iR _) => iL < i ∧ iR < i | _ => True := fun i hi => by
 have h := resStepsValid_parents_lt (prev := []) R.valid hi; cases hs : R.steps[i]? with
 | none => trivial
 | some s => cases s with | axiomClause _ => trivial | resolve _ _ _ _ => rw [hs, lLenN, Nat.zero_add] at h; exact h
private theorem rcPosM {n : Nat} {steps : List (ResStep n)} {v : Fin n} (hv : v ∈ activeResVars steps) : 1 ≤
  resCountIn (fun u => decide (u = v)) steps := by
 obtain ⟨iL, iR, c, hmem⟩ := mAV.mp hv; induction steps with
 | nil => cases hmem
 | cons s ss ih =>
   rcases lMemC.mp hmem with rfl | hmem'; { simp [resCountIn] }
   · have ih1 := ih (mAV.mpr ⟨iL, iR, c, hmem'⟩) hmem'
     cases s with
     | axiomClause _ => simpa [resCountIn] using ih1 | resolve u _ _ _ => dsimp only [resCountIn]; omega
/-- Every variable appearing in any clause of a `ConnectedResProof` belongs to `activeResVars`. -/
theorem cVSub {n : Nat} {cnf : CNF n} (R : ConnectedResProof cnf) : ∀ k < R.steps.length, ∀ s, optAt R.steps k = some
  s → ∀ lt ∈ s.clause, lt.var ∈ activeResVars R.steps := by
 suffices hrev : ∀ d k, k < R.steps.length → R.steps.length - 1 - k = d →
   ∀ s, optAt R.steps k = some s → ∀ lt ∈ s.clause, lt.var ∈ activeResVars R.steps from
  fun k hk s hs lt hlt => hrev (R.steps.length - 1 - k) k hk rfl s hs lt hlt
 intro d; induction d using Nat.strong_induction_on with
 | h d ih =>
   intro k hk hd s hs lt hlt; by_cases hlast : k = R.steps.length - 1
   · subst hlast; have hget : optAt R.steps (R.steps.length - 1) = some (R.steps.getLast R.nonempty) := by
       rw [optAt, List.getLast_eq_getElem R.nonempty]; exact gEl hk
     rw [hget] at hs; injection hs with heq; rw [← heq, R.last_nil] at hlt; cases hlt
   · have hk_lt : k < R.steps.length - 1 := (by omega)
     obtain ⟨p, piv, iL, iR, c, hkp, hp_lt, hp_eq, hor⟩ := R.connected k hk_lt
     have hv_sub := resStepsValid_step_prop (cnf := cnf) (prev := []) hp_lt R.valid
     rw [optAt] at hp_eq; have hsp : R.steps[p]'hp_lt = .resolve piv iL iR c := oInj ((gEl hp_lt).symm.trans hp_eq)
     rw [hsp, List.nil_append] at hv_sub; dsimp only [ResStep.isValid] at hv_sub
     have hbounds := resStepsValid_parents_lt (prev := []) R.valid hp_lt
     rw [gEl hp_lt, hsp, lLenN, Nat.zero_add] at hbounds
     rcases hL : R.steps[iL]? with _ | sL <;> rcases hR : R.steps[iR]? with _ | sR
     { have := gEl (by omega : iL < R.steps.length); rw [this] at hL; cases hL }
     { have := gEl (by omega : iL < R.steps.length); rw [this] at hL; cases hL }
     { have := gEl (by omega : iR < R.steps.length); rw [this] at hR; cases hR }
     · have hL' : optAt ((R.steps.take p).map ResStep.clause) iL = some sL.clause := by
         dsimp only [optAt]; rw [List.getElem?_map, List.getElem?_take_of_lt hbounds.1, hL]; rfl
       have hR' : optAt ((R.steps.take p).map ResStep.clause) iR = some sR.clause := by
         dsimp only [optAt]; rw [List.getElem?_map, List.getElem?_take_of_lt hbounds.2, hR]; rfl
       dsimp only [optAt] at hL' hR'; rw [hL', hR', bAnd, bAnd] at hv_sub; have hex := exI.mp hv_sub.2
       have hpiv_mem : piv ∈ activeResVars R.steps := mAV.mpr ⟨iL, iR, c, lMemGE hp_eq⟩
       have hpc : optAt R.steps p = some (.resolve piv iL iR c) := hp_eq; rcases hor with rfl | rfl
       · dsimp only [optAt] at hs; rw [hL] at hs; injection hs with hse; rw [← hse] at hlt
         by_cases hlt_p : lt = ⟨piv, true⟩; rw [hlt_p]; exact hpiv_mem
         exact ih (R.steps.length - 1 - p) (by omega) p hp_lt rfl _ hpc lt ((hex.2.2 lt).mpr (Or.inl ⟨hlt_p, hlt⟩))
       · dsimp only [optAt] at hs; rw [hR] at hs; injection hs with hse; rw [← hse] at hlt
         by_cases hlt_p : lt = ⟨piv, false⟩; rw [hlt_p]; exact hpiv_mem
         exact ih (R.steps.length - 1 - p) (by omega) p hp_lt rfl _ hpc lt ((hex.2.2 lt).mpr (Or.inr ⟨hlt_p, hlt⟩))
private theorem connNilAx {n : Nat} {cnf : CNF n} (R : ConnectedResProof cnf) : ([] : Clause n) ∈ usedAxioms R.steps →
   R.steps.length = 1 ∧ activeResVars R.steps = [] := by
 intro hmem; obtain ⟨k, hk, hget⟩ := lMemGEI.mp (mUA.mp hmem); by_cases hlast : k = R.steps.length - 1
 · have hlen1 : R.steps.length = 1 := by
     cases k with
     | zero => omega
     | succ k0 =>
       exfalso
       have hlast_res : ∀ d m, m < R.steps.length - 1 → R.steps.length - 1 - m = d →
         ∃ v iL iR c, optAt R.steps (R.steps.length - 1) = some (.resolve v iL iR c) := by
        intro d; induction d using Nat.strong_induction_on with
        | h d ih =>
          intro m hm hd; obtain ⟨p, piv, iL, iR, c, hmp, hp_lt, hp_eq, _⟩ := R.connected m hm
          by_cases hpe : p = R.steps.length - 1; { exact ⟨piv, iL, iR, c, hpe ▸ hp_eq⟩ }
          { exact ih (R.steps.length - 1 - p) (by omega) p (by omega) rfl }
       obtain ⟨v, iL, iR, c, hres⟩ := hlast_res (R.steps.length - 1) 0 (by omega) rfl
       dsimp only [optAt] at hres; rw [← hlast, gEl hk, hget] at hres; cases hres
   have hs0 : R.steps = [.axiomClause []] := by cases hs : R.steps with
     | nil => simp [hs] at hlen1
     | cons a tl =>
       have htn : tl = [] := List.length_eq_zero_iff.mp (by rw [hs, lLenC] at hlen1; omega)
       subst htn; cases hk_eq : k with | zero => simp [hs] at hget; simp [hget] | succ _ => exfalso; omega
   exact ⟨hlen1, by simp [hs0, activeResVars, dedupLits]⟩
 · exfalso; obtain ⟨p, piv, iL, iR, c, _, hp_lt, hp_eq, hor⟩ := R.connected k (by omega)
   have hv_sub := resStepsValid_step_prop (cnf := cnf) (prev := []) hp_lt R.valid
   have hsp : R.steps[p]'hp_lt = .resolve piv iL iR c := oInj ((gEl hp_lt).symm.trans hp_eq)
   have hbounds := resStepsValid_parents_lt (prev := []) R.valid hp_lt
   rw [gEl hp_lt, hsp, lLenN, Nat.zero_add] at hbounds
   rw [hsp, List.nil_append] at hv_sub; dsimp only [ResStep.isValid] at hv_sub
   have hL : optAt ((R.steps.take p).map ResStep.clause) iL =
      some (R.steps[iL]'(Nat.lt_trans hbounds.1 hp_lt)).clause := by
     dsimp only [optAt]; rw [List.getElem?_map, List.getElem?_take_of_lt hbounds.1,
      gEl (Nat.lt_trans hbounds.1 hp_lt)]
     rfl
   have hR : optAt ((R.steps.take p).map ResStep.clause) iR =
      some (R.steps[iR]'(Nat.lt_trans hbounds.2 hp_lt)).clause := by
     dsimp only [optAt]; rw [List.getElem?_map, List.getElem?_take_of_lt hbounds.2,
      gEl (Nat.lt_trans hbounds.2 hp_lt)]
     rfl
   dsimp only [optAt] at hL hR; rw [hL, hR, bAnd, bAnd] at hv_sub
   have hex := exI.mp hv_sub.2; rcases hor with rfl | rfl
   · have h1 := hex.1
     have hkeq : (R.steps[k]'(Nat.lt_trans hbounds.1 hp_lt)).clause = [] := congrArg ResStep.clause hget
     rw [hkeq] at h1; cases h1
   · have h2 := hex.2.1
     have hkeq : (R.steps[k]'(Nat.lt_trans hbounds.2 hp_lt)).clause = [] := congrArg ResStep.clause hget
     rw [hkeq] at h2; cases h2
private theorem pfRcLe {n : Nat} (mark : Nat → Bool) (S : Fin n → Bool) : ∀ (idx : Nat) (ss : List (ResStep n)),
  resCountIn S (pruneFilterAux mark idx ss) ≤ resCountIn S ss
 | _, [] => Nat.le_refl 0
 | idx, s :: ss => by
   dsimp only [pruneFilterAux]; have ih := pfRcLe mark S (idx + 1) ss; by_cases hm : mark idx = true
   · simp only [hm, ↓reduceIte]; cases s with
     | axiomClause _ => exact ih | resolve v _ _ _ => simp only [remapResStep, resCountIn]; omega
   · have hmf : mark idx = false := bEqF.mpr hm
     simp only [hmf, bFI, ↓reduceIte]; cases s <;> simp only [resCountIn] <;> omega
private theorem pfUaSub {n : Nat} (mark : Nat → Bool) : ∀ (idx : Nat) (ss : List (ResStep n)) (c : Clause n), c ∈
  usedAxioms (pruneFilterAux mark idx ss) → c ∈ usedAxioms ss
 | _, [], _, hc => (by simp [pruneFilterAux, usedAxioms] at hc)
 | idx, s :: ss, c, hc => by
   dsimp only [pruneFilterAux] at hc; split_ifs at hc
   · rcases lMemC.mp (mUA.mp hc) with h1 | h2
     · cases s with
       | axiomClause d => simp only [remapResStep] at h1; cases h1; exact mUA.mpr mSelf
       | resolve _ _ _ _ => simp [remapResStep] at h1
     { exact mUA.mpr (mCons _ (mUA.mp (pfUaSub mark (idx + 1) ss c (mUA.mpr h2)))) }
   · exact mUA.mpr (mCons _ (mUA.mp (pfUaSub mark (idx + 1) ss c hc)))
/-- Prune any `ResProof cnf` to a `ConnectedResProof cnf` with non-increasing `resCountIn`
and a subset of `usedAxioms`. -/
def pruneResProof {n : Nat} {cnf : CNF n} (R : ResProof cnf) : ConnectedResProof cnf :=
 let mark := resBackwardReach R.steps (R.steps.length - 1); let out := pruneFilterAux mark 0 R.steps
 have hbounds := rBnd R; have hspec := resBackwardReach_spec R.steps (R.steps.length - 1) hbounds
 have hvo := pruneFilterAux_valid_ord (VarOrder.id n) 0 false false false cnf (fun _ _ => true)
  (fun _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ _ => rfl) R.steps mark (fun hi heq hm => hspec.2.1 hi heq hm)
  R.steps [] [] [] [] (by simp) (fun t ht => by simp [gEl ht]) rfl rfl rfl
  (fun _ h => by cases h) R.valid (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
 have hpr := pruneConnected_reaches R.steps R.nonempty hbounds
 ⟨⟨out, hvo.1, hpr.1, by rw [hpr.2.2.1, R.last_nil]⟩, hpr.2.2.2.1⟩
/-- Pruning does not increase `resCountIn S` for any variable predicate `S`. -/
theorem pruneResProof_resCountIn_le {n : Nat} {cnf : CNF n} (R : ResProof cnf) (S : Fin n → Bool) : resCountIn S
 (pruneResProof R).steps ≤ resCountIn S R.steps := pfRcLe _ S 0 R.steps
/-- Pruning only uses a subset of the original proof's `usedAxioms`. -/
theorem pruneResProof_usedAxioms_sub {n : Nat} {cnf : CNF n} (R : ResProof cnf) : ∀ c ∈ usedAxioms
 (pruneResProof R).steps, c ∈ usedAxioms R.steps := pfUaSub _ 0 R.steps
/-- Clause resulting from deleting every literal with variable in `S` (`Def 4.5`). -/
def delClause {n : Nat} (S : Fin n → Bool) (c : Clause n) : Clause n := c.filter (fun lt => !(S lt.var))
/-- CNF resulting from deleting variables in `S`, dropping clauses whose variables lie in `S`. -/
def delCNF {n : Nat} (S : Fin n → Bool) (cnf : CNF n) : CNF n :=
 (cnf.filter (fun c => c.any (fun lt => !(S lt.var)))).map (delClause S)
private theorem dClP {n : Nat} (S : Fin n → Bool) {c : Clause n} (hnt : isTautology c = false) (hnd : c.Nodup) :
  isTautology (delClause S c) = false ∧ (delClause S c).Nodup :=
 ⟨iTautF.mpr fun lt h1 h2 =>
  iTautF.mp hnt lt (lMemF.mp h1).1 (lMemF.mp h2).1, hnd.filter _⟩
private theorem getD_of_getElem? {α : Type} {xs : List α} {i : Nat} {x d : α} (h : xs[i]? = some x) : xs.getD i d = x
  := by
 simp [h]
private theorem rcApp {n : Nat} (S : Fin n → Bool) (xs : List (ResStep n)) : ∀ ys : List (ResStep n), resCountIn S
  (xs ++ ys) = resCountIn S xs + resCountIn S ys := by
 induction xs with
 | nil => intro ys; simp [resCountIn]
 | cons s ss ih =>
   intro ys; cases s with
   | axiomClause _ => simpa [List.cons_append, resCountIn] using ih ys
   | resolve v _ _ _ => simp only [List.cons_append, resCountIn, ih ys]; omega
private theorem rcTk {n : Nat} (S : Fin n → Bool) : ∀ (k : Nat) (xs : List (ResStep n)), resCountIn S (xs.take k) ≤
  resCountIn S xs
 | 0, _ => Nat.zero_le _ | _ + 1, [] => Nat.le_refl 0
 | k + 1, s :: ss => (by have ih := rcTk S k ss; cases s <;> simp only [List.take_succ_cons, resCountIn] <;> omega)
private theorem uaApp {n : Nat} (xs ys : List (ResStep n)) : usedAxioms (xs ++ ys) = usedAxioms xs ++ usedAxioms ys
  := by
 simp [usedAxioms]
private theorem uaTk {n : Nat} : ∀ (k : Nat) (xs : List (ResStep n)) (c : Clause n), c ∈ usedAxioms (xs.take k) → c ∈
  usedAxioms xs
 | 0, _, _, hc => (by simp [usedAxioms] at hc) | _ + 1, [], _, hc => (by simp [usedAxioms] at hc)
 | k + 1, s :: ss, c, hc => by
   simp only [List.take_succ_cons, mUA, lMemC] at hc ⊢
   rcases hc with rfl | h2; exact Or.inl rfl; exact Or.inr (mUA.mp (uaTk k ss c (mUA.mpr h2)))
private theorem rsLitUA {n : Nat} {cnf : CNF n} : ∀ (steps : List (ResStep n)) (prev : List (Clause n)), resStepsValid
  cnf prev steps = true → ∀ s ∈ steps, ∀ lt ∈ s.clause, (∃ c ∈ prev, lt ∈ c) ∨ ∃ orig ∈ usedAxioms steps, lt ∈ orig
 | [], _, _, _, hs, _, _ => (by cases hs)
 | s :: ss, prev, hv, s', hs', lt, hlt => by
   simp only [resStepsValid, bAnd] at hv
   have hsrc : ∀ lt ∈ s.clause, (∃ c ∈ prev, lt ∈ c) ∨ ∃ orig ∈ usedAxioms [s], lt ∈ orig := by
     have hv1 := hv.1; cases s with
     | axiomClause c => intro z hz; exact Or.inr ⟨c, mUA.mpr mSelf, hz⟩
     | resolve v iL iR c =>
       intro z hz; dsimp only [ResStep.isValid] at hv1
       rcases hL : prev[iL]? with _ | cL <;> rcases hR : prev[iR]? with _ | cR <;>
         first | (simp [hL, hR] at hv1; done) | skip
       simp only [hL, hR, bAnd] at hv1; rcases ((exI.mp hv1.2).2.2 z).mp hz with ⟨_, h1⟩ | ⟨_, h2⟩
       { exact Or.inl ⟨cL, lMemGE hL, h1⟩ }; { exact Or.inl ⟨cR, lMemGE hR, h2⟩ }
   rcases lMemC.mp hs' with rfl | hmem
   · rcases hsrc lt hlt with h1 | ⟨o, ho, hlo⟩
     { exact Or.inl h1 }
     { have ho1 := mUA.mp ho; rw [lMemS] at ho1; exact Or.inr ⟨o, mUA.mpr (by rw [ho1]; exact mSelf), hlo⟩ }
   · exact (rsLitUA ss (prev ++ [s.clause]) hv.2 s' hmem lt hlt).elim
      (fun ⟨c, hc, hltc⟩ => by
       rcases lMemA.mp hc with h1 | h2; { exact Or.inl ⟨c, h1, hltc⟩ }
       · rw [lMemS.mp h2] at hltc; rcases hsrc lt hltc with hp | ⟨o, ho, hlo⟩; { exact Or.inl hp }
         · have ho1 := mUA.mp ho; rw [lMemS] at ho1; exact Or.inr ⟨o, mUA.mpr (by rw [ho1]; exact mSelf), hlo⟩)
      (fun ⟨o, ho, hlo⟩ =>
       Or.inr ⟨o, mUA.mpr (mCons _ (mUA.mp ho)), hlo⟩)
private def dStep {n : Nat} (S : Fin n → Bool) (st : List (ResStep n) × List (Option (Nat × Clause n))) : ResStep n →
  List (ResStep n) × List (Option (Nat × Clause n))
 | .axiomClause c =>
   if c.any (fun lt => !(S lt.var)) then let c' := delClause S c
    (st.1 ++ [.axiomClause c'], st.2 ++ [some (st.1.length, c')])
   else (st.1, st.2 ++ [none])
 | .resolve v iL iR _ =>
   match st.2.getD iL none, st.2.getD iR none with
   | none, none => (st.1, st.2 ++ [none]) | none, some (jR, cR') => (st.1, st.2 ++ [some (jR, cR')])
   | some (jL, cL'), none => (st.1, st.2 ++ [some (jL, cL')])
   | some (jL, cL'), some (jR, cR') =>
     if !memBool ⟨v, true⟩ cL' then (st.1, st.2 ++ [some (jL, cL')])
     else if !memBool ⟨v, false⟩ cR' then (st.1, st.2 ++ [some (jR, cR')])
     else let c' := mprResolve cL' cR' v
      (st.1 ++ [.resolve v jL jR c'], st.2 ++ [some (st.1.length, c')])
private def dRun {n : Nat} (S : Fin n → Bool) (st : List (ResStep n) × List (Option (Nat × Clause n))) : List
  (ResStep n) → List (ResStep n) × List (Option (Nat × Clause n))
 | [] => st | s :: ss => dRun S (dStep S st s) ss
private theorem dStepNmp {n : Nat} (S : Fin n → Bool) (st : List (ResStep n) × List (Option (Nat × Clause n)))
  (s : ResStep n) : ∃ x, (dStep S st s).2 = st.2 ++ [x] := by
 cases s with
 | axiomClause c => dsimp only [dStep]; split_ifs <;> exact ⟨_, rfl⟩
 | resolve v iL iR _ =>
   dsimp only [dStep]; cases hL : st.2.getD iL none <;> cases hR : st.2.getD iR none; { exact ⟨_, rfl⟩ }
   { exact ⟨_, rfl⟩ }; { exact ⟨_, rfl⟩ }; { dsimp only; split_ifs <;> exact ⟨_, rfl⟩ }
private theorem dRunNmp {n : Nat} (S : Fin n → Bool) : ∀ (ss : List (ResStep n))
  (st : List (ResStep n) × List (Option (Nat × Clause n))) (i : Nat), i < st.2.length → (dRun S st ss).2.getD i none
  = st.2.getD i none
 | [], _, _, _ => rfl
 | s :: ss, st, i, hi => by
   obtain ⟨x, hx⟩ := dStepNmp S st s; have hlt : i < (dStep S st s).2.length := (by rw [hx, lLenA]; omega)
   rw [dRun, dRunNmp S ss (dStep S st s) i hlt, hx]; exact dAppL st.2 [x] none hi
private abbrev DSInv {n : Nat} (S : Fin n → Bool) (out : List (ResStep n)) (c0 : Clause n) : Option (Nat × Clause n) →
  Prop
 | none => ∀ lt ∈ c0, S lt.var = true
 | some (j, c') => j < out.length ∧ (optAt out j).map ResStep.clause = some c' ∧
   (∀ lt ∈ c', lt ∈ delClause S c0) ∧ isTautology c' = false ∧ c'.Nodup
private theorem dSide {n : Nat} {S : Fin n → Bool} {out : List (ResStep n)} {c0 c0' c : Clause n} {j0 : Nat}
  {litDrop : Lit n} (hinv0 : DSInv S out c0 (some (j0, c0'))) (hsub0 : ∀ lt ∈ c0, lt ≠ litDrop → lt ∈ c)
  (hne0 : litDrop ∉ c0') : DSInv S out c (some (j0, c0')) := by
 dsimp only [DSInv] at hinv0 ⊢; refine ⟨hinv0.1, hinv0.2.1, fun lt hlt => ?_, hinv0.2.2.2⟩
 obtain ⟨hm, hns⟩ := lMemF.mp (hinv0.2.2.1 lt hlt); exact lMemF.mpr ⟨hsub0 lt hm (fun heq => hne0 (heq ▸ hlt)), hns⟩
private def DSPost {n : Nat} (S : Fin n → Bool) (cnf : CNF n) (s : ResStep n) (prevC : List (Clause n))
  (out : List (ResStep n)) (nmap : List (Option (Nat × Clause n)))
  (res : List (ResStep n) × List (Option (Nat × Clause n))) : Prop :=
 res.2.length = prevC.length + 1 ∧ resStepsValid (delCNF S cnf) [] res.1 = true ∧
 (∀ U : Fin n → Bool, resCountIn U res.1 ≤ resCountIn U out + resCountIn (fun v => U v && !(S v)) [s]) ∧
 (∀ ax ∈ usedAxioms res.1, ax ∈ usedAxioms out ∨
  ∃ orig ∈ usedAxioms [s], orig.any (fun lt => !(S lt.var)) = true ∧ ax = delClause S orig) ∧
 (∀ c, s = .axiomClause c → c.any (fun lt => !(S lt.var)) = true → (res.2.getD prevC.length none).isSome = true) ∧
 (∀ v iL iR c, s = .resolve v iL iR c → ((nmap.getD iL none).isSome || (nmap.getD iR none).isSome) = true →
  (res.2.getD prevC.length none).isSome = true) ∧
 (∀ i < prevC.length + 1, DSInv S res.1 ((prevC ++ [s.clause]).getD i []) (res.2.getD i none))
private theorem dSInv {n : Nat} (S : Fin n → Bool) (cnf : CNF n) (s : ResStep n) (prevC : List (Clause n))
  (out : List (ResStep n)) (nmap : List (Option (Nat × Clause n))) (hlen : nmap.length = prevC.length)
  (hvs : s.isValid cnf prevC = true) (hnt : ∀ c ∈ prevC, isTautology c = false ∧ c.Nodup)
  (hout : resStepsValid (delCNF S cnf) [] out = true)
  (hinv : ∀ i < prevC.length, DSInv S out (prevC.getD i []) (nmap.getD i none)) : DSPost S cnf s prevC out nmap
  (dStep S (out, nmap) s) := by
 have hnt_s := resStepsValid_props (cnf := cnf) (prev := prevC) (ss := [s]) hnt
  (by dsimp only [resStepsValid]; simp [hvs]) s mSelf
 have lift_old : ∀ (newS : Option (Nat × Clause n)) (ext : List (ResStep n)) (i : Nat), i < prevC.length →
    DSInv S (out ++ ext) ((prevC ++ [s.clause]).getD i []) ((nmap ++ [newS]).getD i none) := by
  intro newS ext i hi; rw [dAppL nmap [newS] none (hlen ▸ hi), dAppL prevC [s.clause] [] hi]
  have hi0 := hinv i hi; cases hm : nmap.getD i none with
  | none => rw [hm] at hi0; exact hi0
  | some p =>
      rcases p with ⟨j, c'⟩; rw [hm] at hi0; refine ⟨by simp; omega, ?_, hi0.2.2⟩
      dsimp only [optAt]; rw [gAppL hi0.1]; exact hi0.2.1
 have finish_noOut : ∀ (newS : Option (Nat × Clause n)), DSInv S out s.clause newS →
    (∀ c, s = .axiomClause c → c.any (fun lt => !(S lt.var)) = true → newS.isSome = true) →
    (∀ v iL iR c, s = .resolve v iL iR c →
      ((nmap.getD iL none).isSome || (nmap.getD iR none).isSome) = true → newS.isSome = true) →
    DSPost S cnf s prevC out nmap (out, nmap ++ [newS]) := by
  intro newS hnew his1 his2; have hn_eq : optAt (nmap ++ [newS]) prevC.length = some newS := (by simp [optAt, hlen])
  dsimp only [optAt] at hn_eq
  refine ⟨by simp [hlen], hout, fun _ => Nat.le_add_right _ _, fun ax hax => Or.inl hax,
    fun c hsc hany => ?_, fun v iL iR c hsr hor => ?_, fun i hi => ?_⟩
  { dsimp only; rw [lGdG, hn_eq]; exact his1 c hsc hany }
  { dsimp only; rw [lGdG, hn_eq]; exact his2 v iL iR c hsr hor }
  · by_cases hilt : i < prevC.length
    { have hlo := lift_old newS [] i hilt; simpa using hlo }
    · have hieq : i = prevC.length := (by omega)
      subst hieq; have hp_eq : optAt (prevC ++ [s.clause]) prevC.length = some s.clause := (by simp [optAt])
      dsimp only [optAt] at hp_eq; dsimp only; rw [lGdG, lGdG, hn_eq, hp_eq]; exact hnew
 have sideInv : ∀ {j' : Nat} {c' c0 : Clause n} {litD : Lit n}, DSInv S out c0 (some (j', c')) →
    (∀ lt ∈ c0, lt ≠ litD → lt ∈ s.clause) → litD ∉ c' → DSPost S cnf s prevC out nmap (out, nmap ++ [some (j', c')]) :=
  fun hinvX hsub hne => finish_noOut (some _) (dSide hinvX hsub hne) (fun _ _ _ => rfl)
    (fun _ _ _ _ _ _ => rfl)
 cases s with
 | axiomClause c =>
    dsimp only [dStep]; by_cases hany : c.any (fun lt => !(S lt.var)) = true
    · simp only [hany, ↓reduceIte]
      have hsv_p : (!isTautology c && decide c.Nodup && cnf.any (fun ax => clauseSetEq c ax)) = true := hvs
      rw [bAnd] at hsv_p; obtain ⟨orig, horig, hceq⟩ := lAny.mp hsv_p.2
      have horig_any : orig.any (fun lt => !(S lt.var)) = true := by
        obtain ⟨lt, hlt, hns⟩ := lAny.mp hany; exact lAny.mpr ⟨lt, (csI.mp hceq lt).mp hlt, hns⟩
      have hceq_del : clauseSetEq (delClause S c) (delClause S orig) = true :=
        csI.mpr fun lt => by simp [delClause, csI.mp hceq lt]
      obtain ⟨hnt_d, hnd_d⟩ := dClP S hnt_s.1 hnt_s.2; have hstep_v :
          (ResStep.axiomClause (delClause S c)).isValid (delCNF S cnf) (out.map ResStep.clause) = true := by
        simp only [ResStep.isValid, bAnd, bNeT, dEqT, lAny]
        exact ⟨⟨hnt_d, hnd_d⟩, delClause S orig, lMemM.mpr ⟨orig, lMemF.mpr ⟨horig, horig_any⟩, rfl⟩, hceq_del⟩
      have hn_eq : optAt (nmap ++ [some (out.length, delClause S c)]) prevC.length =
          some (some (out.length, delClause S c)) := (by simp [optAt, hlen])
      dsimp only [optAt] at hn_eq
      refine ⟨by simp [hlen], by rw [resStepsValid_append, hout]; simp [resStepsValid, hstep_v],
        fun U => by simp [rcApp, resCountIn], fun ax hax => ?_,
        fun c' hc' _ => ?_, fun _ _ _ _ hs_r _ => by simp at hs_r, fun i hi => ?_⟩
      · rw [uaApp] at hax; rcases lMemA.mp hax with h1 | h2
        { exact Or.inl h1 }
        { rw [mUA, lMemS] at h2; injection h2 with haxeq; exact Or.inr ⟨c, mUA.mpr mSelf, hany, haxeq⟩ }
      { injection hc' with hc_eq; subst hc_eq; rw [lGdG, hn_eq]; rfl }
      · by_cases hilt : i < prevC.length
        { exact lift_old (some (out.length, delClause S c)) [.axiomClause (delClause S c)] i hilt }
        · have hieq : i = prevC.length := (by omega)
          subst hieq; have hp_eq : optAt (prevC ++ [c]) prevC.length = some c := (by simp [optAt])
          dsimp only [optAt] at hp_eq; dsimp only [ResStep.clause]; simp only [lGdG]; rw [hn_eq, hp_eq]
          exact ⟨by simp, by simp [optAt, ResStep.clause], fun _ h => h, hnt_d, hnd_d⟩
    · have hbf : c.any (fun lt => !(S lt.var)) = false := bEqF.mpr hany
      simp only [hbf, bFI, ↓reduceIte]; exact finish_noOut none (fun lt hlt => by
        cases h : S lt.var; exact absurd (lAny.mpr ⟨lt, hlt, by simp [h]⟩) hany; rfl)
        (fun c' hc' ha' => by injection hc' with hce; rw [← hce] at ha'; exact absurd ha' hany)
        (fun _ _ _ _ hs_r _ => by simp at hs_r)
 | resolve v iL iR c =>
    dsimp only [ResStep.isValid, ResStep.clause] at hvs hnt_s ⊢
    rcases hL : prevC[iL]? with _ | cL <;> rcases hR : prevC[iR]? with _ | cR <;>
      first | (simp [hL, hR] at hvs; done) | skip
    simp only [hL, hR, bAnd] at hvs; have hex := exI.mp hvs.2; have hiL_lt : iL < prevC.length := (gSome.mp hL).1
    have hiR_lt : iR < prevC.length := (gSome.mp hR).1; have hinvL := hinv iL hiL_lt; have hinvR := hinv iR hiR_lt
    rw [getD_of_getElem? hL] at hinvL; rw [getD_of_getElem? hR] at hinvR; dsimp only [dStep]
    cases hmL : nmap.getD iL none with
    | none =>
        rw [hmL] at hinvL; cases hmR : nmap.getD iR none with
        | none =>
           rw [hmR] at hinvR; dsimp only
           refine finish_noOut none (fun lt hlt => ?_) (fun _ hs_a _ => by simp at hs_a)
             (fun _ _ _ _ hs_r hor => by
               injection hs_r with _ hiL hiR _; subst hiL hiR; rw [hmL, hmR] at hor; cases hor)
           rcases (hex.2.2 lt).mp hlt with ⟨_, hm1⟩ | ⟨_, hm2⟩; exact hinvL lt hm1; exact hinvR lt hm2
        | some pR =>
          rcases pR with ⟨jR, cR'⟩; rw [hmR] at hinvR; have hSv : S v = true := hinvL ⟨v, true⟩ hex.1
          exact sideInv hinvR (fun lt h1 h2 => (hex.2.2 lt).mpr (Or.inr ⟨h2, h1⟩))
            fun hm => by have := (lMemF.mp (hinvR.2.2.1 ⟨v, false⟩ hm)).2; simp [hSv] at this
    | some pL =>
        rcases pL with ⟨jL, cL'⟩; rw [hmL] at hinvL; dsimp only [DSInv] at hinvL; cases hmR : nmap.getD iR none with
        | none =>
          rw [hmR] at hinvR; have hSv : S v = true := hinvR ⟨v, false⟩ hex.2.1
          exact sideInv hinvL (fun lt h1 h2 => (hex.2.2 lt).mpr (Or.inl ⟨h2, h1⟩))
            fun hm => by have := (lMemF.mp (hinvL.2.2.1 ⟨v, true⟩ hm)).2; simp [hSv] at this
        | some pR =>
           rcases pR with ⟨jR, cR'⟩; rw [hmR] at hinvR; dsimp only [DSInv] at hinvR; dsimp only
           by_cases h1 : memBool ⟨v, true⟩ cL' = true
           · by_cases h2 : memBool ⟨v, false⟩ cR' = true
             · simp only [h1, h2, Bool.not_true, bFI, ↓reduceIte]; set c' := mprResolve cL' cR' v
               have hc'_sub : ∀ lt ∈ c', lt ∈ delClause S c := fun lt hlt => by
                 rcases (mem_mprResolve cL' cR' v lt).mp hlt with ⟨hne, hl⟩ | ⟨hne, hr⟩
                 · obtain ⟨hm_l, hns⟩ := lMemF.mp (hinvL.2.2.1 lt hl)
                   exact lMemF.mpr ⟨(hex.2.2 lt).mpr (Or.inl ⟨hne, hm_l⟩), hns⟩
                 · obtain ⟨hm_r, hns⟩ := lMemF.mp (hinvR.2.2.1 lt hr)
                   exact lMemF.mpr ⟨(hex.2.2 lt).mpr (Or.inr ⟨hne, hm_r⟩), hns⟩
               obtain ⟨hnt_dc, _⟩ := dClP S hnt_s.1 hnt_s.2
               have hnt_c' : isTautology c' = false := iTautF.mpr fun z hz hnz =>
                 iTautF.mp hnt_dc z (hc'_sub z hz) (hc'_sub (litNeg z) hnz)
               have hnd_c' : c'.Nodup := nodup_mprResolve cL' cR' v
               have hp1 : (⟨v, true⟩ : Lit n) ∈ cL' := mbIff.mp h1
               have hp2 : (⟨v, false⟩ : Lit n) ∈ cR' := mbIff.mp h2
               have hns_v : !(S v) = true := (by simpa using (lMemF.mp (hinvL.2.2.1 ⟨v, true⟩ hp1)).2)
               have hex' : exactResValid cL' cR' v c' = true := exactResValid_exactResolvent hp1 hp2
               have hmL' : Option.map ResStep.clause out[jL]? = some cL' := hinvL.2.1
               have hmR' : Option.map ResStep.clause out[jR]? = some cR' := hinvR.2.1; have hstep_v :
                   (ResStep.resolve v jL jR c').isValid (delCNF S cnf) (out.map ResStep.clause) = true := by
                 dsimp only [ResStep.isValid]; rw [List.getElem?_map, List.getElem?_map, hmL', hmR']
                 simp [hnt_c', hnd_c', hex']
               have hn_eq : optAt (nmap ++ [some (out.length, c')]) prevC.length =
                   some (some (out.length, c')) := (by simp [optAt, hlen])
               dsimp only [optAt] at hn_eq
               refine ⟨by simp [hlen], by rw [resStepsValid_append, hout]; simp [resStepsValid, hstep_v],
                 fun U => ?_, fun ax hax => ?_,
                 fun _ hs_a _ => by simp at hs_a, fun _ _ _ _ _ _ => ?_, fun i hi => ?_⟩
               · have hSv_f : S v = false := by cases h : S v; rfl; rw [h] at hns_v; cases hns_v
                 rw [rcApp]; simp [resCountIn, hSv_f]
               { rw [uaApp] at hax; rcases lMemA.mp hax with ha1 | ha2; exact Or.inl ha1; simp [usedAxioms] at ha2 }
               { rw [lGdG, hn_eq]; rfl }
               · by_cases hilt : i < prevC.length
                 { exact lift_old (some (out.length, c')) [.resolve v jL jR c'] i hilt }
                 · have hieq : i = prevC.length := (by omega)
                   subst hieq; have hp_eq : optAt (prevC ++ [c]) prevC.length = some c := (by simp [optAt])
                   dsimp only [optAt, ResStep.clause] at hp_eq ⊢; rw [lGdG, lGdG, hn_eq,
                    hp_eq]; exact ⟨by simp, by simp [optAt, ResStep.clause], hc'_sub, hnt_c', hnd_c'⟩
             · have h2f : memBool ⟨v, false⟩ cR' = false := bEqF.mpr h2
               simp only [h1, h2f, Bool.not_true, Bool.not_false, bFI, ↓reduceIte]
               exact sideInv hinvR (fun lt h1' h2' => (hex.2.2 lt).mpr (Or.inr ⟨h2', h1'⟩)) (mbF.mp h2f)
           · have h1f : memBool ⟨v, true⟩ cL' = false := bEqF.mpr h1; simp only [h1f, Bool.not_false, ↓reduceIte]
             exact sideInv hinvL (fun lt h1' h2' => (hex.2.2 lt).mpr (Or.inl ⟨h2', h1'⟩)) (mbF.mp h1f)
private theorem dRInv {n : Nat} (S : Fin n → Bool) (cnf : CNF n) : ∀ (ss : List (ResStep n)) (prevC : List (Clause n))
  (out : List (ResStep n)) (nmap : List (Option (Nat × Clause n))), nmap.length = prevC.length → resStepsValid cnf
  prevC ss = true → (∀ c ∈ prevC, isTautology c = false ∧ c.Nodup) → resStepsValid (delCNF S cnf) [] out = true →
  (∀ i < prevC.length, DSInv S out (prevC.getD i []) (nmap.getD i none)) → let res := dRun S (out, nmap) ss
   res.2.length = prevC.length + ss.length ∧ resStepsValid (delCNF S cnf) [] res.1 = true ∧
   (∀ U : Fin n → Bool, resCountIn U res.1 ≤ resCountIn U out + resCountIn (fun v => U v && !(S v)) ss) ∧
   (∀ ax ∈ usedAxioms res.1, ax ∈ usedAxioms out ∨
     ∃ orig ∈ usedAxioms ss, orig.any (fun lt => !(S lt.var)) = true ∧ ax = delClause S orig) ∧
   (∀ p < ss.length, match optAt ss p with
     | some (.axiomClause c) => c.any (fun lt => !(S lt.var)) = true →
        (res.2.getD (prevC.length + p) none).isSome = true
     | some (.resolve _ iL iR _) => ((res.2.getD iL none).isSome || (res.2.getD iR none).isSome) = true →
        (res.2.getD (prevC.length + p) none).isSome = true
     | none => True) ∧
   (∀ i < prevC.length + ss.length, DSInv S res.1 ((prevC ++ ss.map ResStep.clause).getD i []) (res.2.getD i none))
 | [], prevC, out, nmap, hlen, _, _, hout, hinv => by
   refine ⟨by simp [dRun, hlen], hout, fun _ => by simp [dRun, resCountIn],
     fun _ hax => Or.inl hax, fun p hp => by simp at hp,
     fun i hi => by simpa [dRun] using hinv i (by simpa using hi)⟩
 | s :: ss, prevC, out, nmap, hlen, hv, hnt, hout, hinv => by
   simp only [resStepsValid, bAnd] at hv
   have hnt_s := resStepsValid_props (cnf := cnf) (prev := prevC) (ss := [s]) hnt
     (by dsimp only [resStepsValid]; simp [hv.1]) s mSelf
   have hst := dSInv S cnf s prevC out nmap hlen hv.1 hnt hout hinv; set st1 := dStep S (out, nmap) s
   have hnt1 : ∀ c ∈ prevC ++ [s.clause], isTautology c = false ∧ c.Nodup := fun c hc => by
     rcases lMemA.mp hc with h1 | h2; exact hnt c h1; rw [lMemS.mp h2]; exact hnt_s
   have ih := dRInv S cnf ss (prevC ++ [s.clause]) st1.1 st1.2 (by rw [lLenA, lLenS]; exact hst.1) hv.2 hnt1 hst.2.1
     (fun i hi => hst.2.2.2.2.2.2 i (by simpa [lLenA] using hi))
   refine ⟨?_, ih.2.1, fun U => ?_, fun ax hax => ?_, fun p hp => ?_, fun i hi => ?_⟩
   · have ih1 := ih.1; simp only [lLenA, lLenS] at ih1
     change (dRun S (st1.1, st1.2) ss).2.length = prevC.length + (ss.length + 1); omega
   · have h1 := ih.2.2.1 U; have h2 := hst.2.2.1 U; have hc : resCountIn (fun v => U v && !(S v)) (s :: ss) =
        resCountIn (fun v => U v && !(S v)) [s] + resCountIn (fun v => U v && !(S v)) ss := by
       cases s <;> simp [resCountIn]
     rw [hc]; change resCountIn U (dRun S (st1.1, st1.2) ss).1 ≤ _; omega
   · rcases ih.2.2.2.1 ax hax with h1 | ⟨orig, ho, ha, heq⟩
     · rcases hst.2.2.2.1 ax h1 with h0 | ⟨o, ho0, ha0, heq0⟩
       { exact Or.inl h0 }
       { exact Or.inr ⟨o, mUA.mpr (by have := mUA.mp ho0; rw [lMemS] at this; rw [this]; exact mSelf), ha0, heq0⟩ }
     { exact Or.inr ⟨orig, mUA.mpr (mCons _ (mUA.mp ho)), ha, heq⟩ }
   · cases p with
     | zero =>
        dsimp only [optAt, List.getElem?_cons_zero]; rw [Nat.add_zero]
        have hp0 := dRunNmp S ss st1 prevC.length (by rw [hst.1]; omega)
        have hst_eq : dRun S (out, nmap) (s :: ss) = dRun S st1 ss := rfl; rw [hst_eq, hp0]
        have hv1 := hv.1; cases hs_e : s with
        | axiomClause c => intro hany; exact hst.2.2.2.2.1 c hs_e hany
        | resolve v iL iR c =>
         have hsv : resStepsValid cnf prevC [ResStep.resolve v iL iR c] = true := by
          rw [resStepsValid, bAnd]; exact ⟨hs_e ▸ hv1, rfl⟩
         have hb := resStepsValid_parents_lt (i := 0) hsv (by simp); simp only [List.getElem?_cons_zero] at hb
         have hpL := dRunNmp S ss st1 iL (by rw [hst.1]; omega)
         have hpR := dRunNmp S ss st1 iR (by rw [hst.1]; omega)
         obtain ⟨x, hx⟩ := dStepNmp S (out, nmap) (.resolve v iL iR c)
         have hL' : st1.2.getD iL none = nmap.getD iL none := by
          rw [show st1 = dStep S (out, nmap) (.resolve v iL iR c) from hs_e ▸ rfl, hx]
          exact dAppL nmap [x] none (hlen ▸ hb.1)
         have hR' : st1.2.getD iR none = nmap.getD iR none := by
          rw [show st1 = dStep S (out, nmap) (.resolve v iL iR c) from hs_e ▸ rfl, hx]
          exact dAppL nmap [x] none (hlen ▸ hb.2)
         dsimp only; rw [hpL, hpR, hL', hR']; intro h_or; exact hst.2.2.2.2.2.1 v iL iR c hs_e h_or
     | succ p' =>
        have hp' := ih.2.2.2.2.1 p' (by simp only [lLenC] at hp; omega)
        simpa [dRun, optAt, lLenA, Nat.add_assoc, Nat.add_comm 1 p'] using hp'
   · have hhi : i < (prevC ++ [s.clause]).length + ss.length := by
       simp only [lLenA, lLenC] at hi ⊢; omega
     simpa [dRun, List.append_assoc, lLenA, Nat.add_assoc] using ih.2.2.2.2.2 i hhi
/-- **Claim 4.6 & Lemma 4.7 (`Del_S(Π)`):** for any `ConnectedResProof cnf` containing at least one
axiom not entirely inside `S`, variable deletion yields a `ConnectedResProof (delCNF S cnf)`
satisfying the exact `resCountIn` monotonicity bound `resCountIn U D ≤ resCountIn (U && !S) R`
and preserving non-empty `usedAxioms` from `R`. -/
theorem delResProof_exists {n : Nat} {cnf : CNF n} (S : Fin n → Bool) (R : ConnectedResProof cnf)
  (hax_pos : ∃ ax ∈ usedAxioms R.steps, ax.any (fun lt => !(S lt.var)) = true) : ∃ D : ConnectedResProof
  (delCNF S cnf), (∀ U : Fin n → Bool, resCountIn U D.steps ≤ resCountIn (fun v => U v && !(S v)) R.steps) ∧ (∀ ax ∈
  usedAxioms D.steps, ∃ orig ∈ usedAxioms R.steps, orig.any (fun lt => !(S lt.var)) = true ∧ ax = delClause S orig)
  := by
 have hinv := dRInv S cnf R.steps [] [] [] rfl R.valid (fun _ h => by cases h) rfl (fun _ h => by cases h)
 set res := dRun S ([], []) R.steps; have hex_some_m : ∃ m < R.steps.length, (res.2.getD m none).isSome = true := by
  obtain ⟨orig, horig, hany⟩ := hax_pos; obtain ⟨m, hm, hget⟩ := lMemGEI.mp (mUA.mp horig); refine ⟨m, hm, ?_⟩
  have hp := hinv.2.2.2.2.1 m hm; simp only [optAt, gEl hm, hget, lLenN] at hp; simpa using hp hany
 have hlast_some : (res.2.getD (R.steps.length - 1) none).isSome = true := let ⟨m, hm, hsm⟩ := hex_some_m
  cWlk R (fun q => (res.2.getD q none).isSome = true) (fun q p v iL iR c _ hp hp_eq hor hq => by
   have hp_spec := hinv.2.2.2.2.1 p hp; dsimp only [optAt] at hp_spec; rw [hp_eq, lLenN, Nat.zero_add] at hp_spec
   apply hp_spec; rw [bOr]; rcases hor with rfl | rfl; exact Or.inl hq;
     exact Or.inr hq) (R.steps.length - 1 - m) m hm rfl hsm
 have hlen_res := hinv.1; simp only [lLenN, Nat.zero_add] at hlen_res
 have hlast_lt : R.steps.length - 1 < res.2.length := by
  rw [hlen_res]; exact Nat.sub_lt (List.length_pos_of_ne_nil R.nonempty) Nat.one_pos
 cases hget_last : res.2.getD (R.steps.length - 1) none with
 | none => rw [hget_last] at hlast_some; cases hlast_some
 | some p =>
   rcases p with ⟨jL, c'⟩; have hjL := hinv.2.2.2.2.2 (R.steps.length - 1) (by
     rw [lLenN, Nat.zero_add]; exact Nat.sub_lt (List.length_pos_of_ne_nil R.nonempty) Nat.one_pos)
   rw [hget_last] at hjL; have hc'_nil : c' = [] := by
     have hlast_c : ([] ++ R.steps.map ResStep.clause).getD (R.steps.length - 1) [] = [] := by
      rw [List.nil_append, lGdG, List.getElem?_map,
       gEl (Nat.sub_lt (List.length_pos_of_ne_nil R.nonempty) Nat.one_pos)]
      simp [← List.getLast_eq_getElem R.nonempty, R.last_nil]
     rw [hlast_c] at hjL; exact List.eq_nil_iff_forall_not_mem.mpr fun lt hlt => by
      have := lMemF.mp (hjL.2.2.1 lt hlt); cases this.1
   set out_p := res.1.take (jL + 1); have hne_p : out_p ≠ [] := List.ne_nil_of_length_pos (by simp [out_p, hjL.1])
   have hlast_p : (out_p.getLast hne_p).clause = [] := by
     have hlen_p : out_p.length = jL + 1 := (by simp only [out_p, List.length_take]; omega)
     rw [List.getLast_eq_getElem, show out_p[out_p.length - 1] = res.1[jL]'hjL.1 by
      simp [out_p, hlen_p, List.getElem_take]]
     have hmap := hjL.2.1; dsimp only [optAt] at hmap; rw [gEl hjL.1] at hmap
     injection hmap with hm; exact hm.trans hc'_nil
   let R0 : ResProof (delCNF S cnf) := ⟨out_p, resStepsValid_take _ _ _ (jL + 1) hinv.2.1, hne_p, hlast_p⟩
   refine ⟨pruneResProof R0, fun U => ?_, fun ax hax => ?_⟩
   · have h1 := pruneResProof_resCountIn_le R0 U
     have h2 : resCountIn U R0.steps ≤ resCountIn U res.1 := rcTk U (jL + 1) res.1
     have h3 := hinv.2.2.1 U; simp only [resCountIn, Nat.zero_add] at h3; omega
   · have h1 := uaTk (jL + 1) res.1 ax (pruneResProof_usedAxioms_sub R0 ax hax)
     rcases hinv.2.2.2.1 ax h1 with h0 | hok; simp [usedAxioms] at h0; exact hok
/-- **Claim 4.6 active-variable helper:** if any active resolution variable of `R` lies outside
`S`, then `R` uses at least one axiom containing a literal outside `S`. -/
theorem exists_usedAxiom_outside_of_mem_activeResVars {n : Nat} {cnf : CNF n} (S : Fin n → Bool) (R : ResProof cnf)
   {w : Fin n} (hw : w ∈ activeResVars R.steps) (hSw : S w = false) : ∃ orig ∈ usedAxioms R.steps, orig.any
   (fun lt => !(S lt.var)) = true := by
 obtain ⟨iL, iR, c, hmem⟩ := mAV.mp hw; obtain ⟨k, hk, hget⟩ := lMemGEI.mp hmem
 have hb := resStepsValid_parents_lt (prev := []) R.valid hk; rw [gEl hk, hget, lLenN, Nat.zero_add] at hb
 dsimp only at hb; have hstep := resStepsValid_step_prop (cnf := cnf) (prev := []) hk R.valid
 rw [hget, List.nil_append] at hstep; dsimp only [ResStep.isValid] at hstep
 have hL : optAt ((R.steps.take k).map ResStep.clause) iL = some (R.steps[iL]'(Nat.lt_trans hb.1 hk)).clause := by
   dsimp only [optAt]; rw [List.getElem?_map, List.getElem?_take_of_lt hb.1, gEl (Nat.lt_trans hb.1 hk)]; rfl
 have hR : optAt ((R.steps.take k).map ResStep.clause) iR = some (R.steps[iR]'(Nat.lt_trans hb.2 hk)).clause := by
   dsimp only [optAt]; rw [List.getElem?_map, List.getElem?_take_of_lt hb.2, gEl (Nat.lt_trans hb.2 hk)]; rfl
 dsimp only [optAt] at hL hR; rw [hL, hR, bAnd] at hstep
 have hwt : (⟨w, true⟩ : Lit n) ∈ (R.steps[iL]'(Nat.lt_trans hb.1 hk)).clause := (exI.mp hstep.2).1
 rcases rsLitUA R.steps [] R.valid (R.steps[iL]'(Nat.lt_trans hb.1 hk)) (List.getElem_mem (Nat.lt_trans hb.1 hk))
   ⟨w, true⟩ hwt with ⟨_, hc, _⟩ | ⟨orig, horig, hlt⟩
 { cases hc }
 · exact ⟨orig, horig, lAny.mpr ⟨⟨w, true⟩, hlt, by simp [hSw]⟩⟩
/-- Clause restriction under setting literal `l` true: returns `none` if `l ∈ c` (satisfied),
otherwise removes `litNeg l` from `c`. -/
def restrictClause {n : Nat} (l : Lit n) (c : Clause n) : Option (Clause n) :=
 if memBool l c then none else some (c.filter (fun lt => lt != litNeg l))
/-- CNF restriction under setting literal `l` true. -/
def restrictCNF {n : Nat} (l : Lit n) (cnf : CNF n) : CNF n := cnf.filterMap (restrictClause l)
private theorem rClP {n : Nat} (l : Lit n) {c : Clause n} (hnt : isTautology c = false) (hnd : c.Nodup) : isTautology
  (c.filter (fun lt => lt != litNeg l)) = false ∧ (c.filter (fun lt => lt != litNeg l)).Nodup :=
 ⟨iTautF.mpr fun lt h1 h2 =>
  iTautF.mp hnt lt (lMemF.mp h1).1 (lMemF.mp h2).1, hnd.filter _⟩
private def negN {n : Nat} (o : Option (Nat × Clause n)) (hasNeg : List Bool) : Bool :=
 match o with | none => true | some (j, _) => hasNeg.getD j false
private def rStep {n : Nat} (l : Lit n) (st : List (ResStep n) × List (Option (Nat × Clause n)) × List Bool) : ResStep
  n → List (ResStep n) × List (Option (Nat × Clause n)) × List Bool
 | .axiomClause c =>
   if memBool l c then (st.1, st.2.1 ++ [none], st.2.2)
   else let c' := c.filter (fun lt => lt != litNeg l)
    (st.1 ++ [.axiomClause c'], st.2.1 ++ [some (st.1.length, c')], st.2.2 ++ [memBool (litNeg l) c])
 | .resolve v iL iR _ =>
   match st.2.1.getD iL none, st.2.1.getD iR none with
   | none, none => (st.1, st.2.1 ++ [none], st.2.2)
   | none, some (jR, cR') =>
     if l == ⟨v, true⟩ then (st.1, st.2.1 ++ [some (jR, cR')], st.2.2) else (st.1, st.2.1 ++ [none], st.2.2)
   | some (jL, cL'), none =>
     if l == ⟨v, false⟩ then (st.1, st.2.1 ++ [some (jL, cL')], st.2.2) else (st.1, st.2.1 ++ [none], st.2.2)
   | some (jL, cL'), some (jR, cR') =>
     if !memBool ⟨v, true⟩ cL' then (st.1, st.2.1 ++ [some (jL, cL')], st.2.2)
     else if !memBool ⟨v, false⟩ cR' then (st.1, st.2.1 ++ [some (jR, cR')], st.2.2)
     else let c' := mprResolve cL' cR' v
      (st.1 ++ [.resolve v jL jR c'], st.2.1 ++ [some (st.1.length, c')],
       st.2.2 ++ [st.2.2.getD jL false || st.2.2.getD jR false])
private def rRun {n : Nat} (l : Lit n) (st : List (ResStep n) × List (Option (Nat × Clause n)) × List Bool) : List
  (ResStep n) → List (ResStep n) × List (Option (Nat × Clause n)) × List Bool
 | [] => st | s :: ss => rRun l (rStep l st s) ss
private theorem rStepPre {n : Nat} (l : Lit n) (st : List (ResStep n) × List (Option (Nat × Clause n)) × List Bool)
  (s : ResStep n) : (∃ xs : List (ResStep n), (rStep l st s).1 = st.1 ++ xs) ∧
  (∃ x, (rStep l st s).2.1 = st.2.1 ++ [x]) ∧ ∃ ys : List Bool, (rStep l st s).2.2 = st.2.2 ++ ys := by
 cases s with
 | axiomClause c =>
   dsimp only [rStep]; by_cases hc : memBool l c = true
   { simp only [hc, ↓reduceIte]; exact ⟨⟨[], by simp⟩, ⟨_, rfl⟩, ⟨[], by simp⟩⟩ }
   · have hcf : memBool l c = false := bEqF.mpr hc
     simp only [hcf, bFI, ↓reduceIte]; exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩
 | resolve v iL iR _ =>
   dsimp only [rStep]; cases hL : st.2.1.getD iL none <;> cases hR : st.2.1.getD iR none <;> dsimp only
   { exact ⟨⟨[], by simp⟩, ⟨_, rfl⟩, ⟨[], by simp⟩⟩ }
   { split_ifs <;> exact ⟨⟨[], by simp⟩, ⟨_, rfl⟩, ⟨[], by simp⟩⟩ }
   { split_ifs <;> exact ⟨⟨[], by simp⟩, ⟨_, rfl⟩, ⟨[], by simp⟩⟩ }
   · rename_i pL pR; by_cases h1 : (!memBool ⟨v, true⟩ pL.2) = true
     { simp only [h1, ↓reduceIte]; exact ⟨⟨[], by simp⟩, ⟨_, rfl⟩, ⟨[], by simp⟩⟩ }
     · have h1f : (!memBool ⟨v, true⟩ pL.2) = false := bEqF.mpr h1
       simp only [h1f, bFI, ↓reduceIte]; by_cases h2 : (!memBool ⟨v, false⟩ pR.2) = true
       { simp only [h2, ↓reduceIte]; exact ⟨⟨[], by simp⟩, ⟨_, rfl⟩, ⟨[], by simp⟩⟩ }
       · have h2f : (!memBool ⟨v, false⟩ pR.2) = false := bEqF.mpr h2
         simp only [h2f, bFI, ↓reduceIte]; exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩
private theorem rRunPre {n : Nat} (l : Lit n) : ∀ (ss : List (ResStep n))
  (st : List (ResStep n) × List (Option (Nat × Clause n)) × List Bool),
  (st.1.length ≤ (rRun l st ss).1.length ∧ ∀ i < st.1.length, optAt (rRun l st ss).1 i = optAt st.1 i) ∧
  (∀ i < st.2.1.length, (rRun l st ss).2.1.getD i none = st.2.1.getD i none) ∧
  (∀ j < st.2.2.length, (rRun l st ss).2.2.getD j false = st.2.2.getD j false)
 | [], _ => ⟨⟨Nat.le_refl _, fun _ _ => rfl⟩, fun _ _ => rfl, fun _ _ => rfl⟩
 | s :: ss, st => by
   obtain ⟨⟨xs, hxs⟩, ⟨x, hx⟩, ⟨ys, hys⟩⟩ := rStepPre l st s
   have h0 : st.1.length ≤ (rStep l st s).1.length := (by rw [hxs, lLenA]; omega)
   have h1 : st.2.1.length ≤ (rStep l st s).2.1.length := (by rw [hx, lLenA]; omega)
   have h2 : st.2.2.length ≤ (rStep l st s).2.2.length := (by rw [hys, lLenA]; omega)
   have ih := rRunPre l ss (rStep l st s); refine ⟨⟨nLeT h0 ih.1.1, fun i hi => ?_⟩, fun i hi => ?_, fun j hj => ?_⟩
   { rw [rRun, ih.1.2 i (by omega)]; simp only [optAt, hxs, gAppL hi] }
   { rw [rRun, ih.2.1 i (by omega), hx]; exact dAppL st.2.1 [x] none hi }
   { rw [rRun, ih.2.2 j (by omega), hys]; exact dAppL st.2.2 ys false hj }
private abbrev RHNInv {n : Nat} (l : Lit n) (axP : Clause n → Prop) (out : List (ResStep n)) (hasNeg : List Bool) :
  Prop :=
 ∀ j < out.length, hasNeg.getD j false = true →
  (∀ c', optAt out j = some (.axiomClause c') →
   ∃ orig, axP orig ∧ litNeg l ∈ orig ∧ c' = orig.filter (fun lt => lt != litNeg l)) ∧
  (∀ v a b c', optAt out j = some (.resolve v a b c') →
   a < j ∧ b < j ∧ (hasNeg.getD a false = true ∨ hasNeg.getD b false = true))
private abbrev RSInv {n : Nat} (l : Lit n) (out : List (ResStep n)) (hasNeg : List Bool) (c0 : Clause n) : Option
  (Nat × Clause n) → Prop
 | none => memBool l c0 = true
 | some (j, c') => j < out.length ∧ (optAt out j).map ResStep.clause = some c' ∧
   memBool l c0 = false ∧ (∀ lt ∈ c', lt ∈ c0 ∧ lt ≠ litNeg l) ∧
   (litNeg l ∈ c0 → hasNeg.getD j false = true) ∧
   (∀ lt ∈ c0, lt ≠ litNeg l → lt ∈ c' ∨ hasNeg.getD j false = true) ∧
   isTautology c' = false ∧ c'.Nodup
private theorem rSide {n : Nat} {l : Lit n} {out : List (ResStep n)} {hasNeg : List Bool} {c0 c0' c : Clause n}
  {j0 : Nat} {litDrop : Lit n} (hinv0 : RSInv l out hasNeg c0 (some (j0, c0'))) (hmc_f : memBool l c = false)
  (hsub0 : ∀ lt ∈ c0, lt ≠ litDrop → lt ∈ c) (hne0 : litDrop ∉ c0') (hj0_neg : hasNeg.getD j0 false = true) : RSInv
  l out hasNeg c (some (j0, c0')) := by
 dsimp only [RSInv] at hinv0 ⊢; refine ⟨hinv0.1, hinv0.2.1, hmc_f, fun lt hlt => ?_, fun _ => hj0_neg,
  fun _ _ _ => Or.inr hj0_neg, hinv0.2.2.2.2.2.2⟩
 obtain ⟨hr1, hr2⟩ := hinv0.2.2.2.1 lt hlt; exact ⟨hsub0 lt hr1 (fun heq => hne0 (heq ▸ hlt)), hr2⟩
private def RSPost {n : Nat} (l : Lit n) (cnf : CNF n) (axP : Clause n → Prop) (s : ResStep n)
  (prevC : List (Clause n)) (out : List (ResStep n)) (nmap : List (Option (Nat × Clause n))) (hasNeg : List Bool)
  (res : List (ResStep n) × List (Option (Nat × Clause n)) × List Bool) : Prop :=
 res.2.1.length = prevC.length + 1 ∧ res.2.2.length = res.1.length ∧
 resStepsValid (restrictCNF l cnf) [] res.1 = true ∧
 (∀ U : Fin n → Bool, resCountIn U res.1 ≤ resCountIn U out + resCountIn (fun v => U v && (v != l.var)) [s]) ∧
 RHNInv l axP res.1 res.2.2 ∧
 (∀ v iL iR c, s = .resolve v iL iR c → (negN (nmap.getD iL none) hasNeg || negN (nmap.getD iR none) hasNeg) = true →
  negN (res.2.1.getD prevC.length none) res.2.2 = true) ∧
 (∀ i < prevC.length + 1, RSInv l res.1 res.2.2 ((prevC ++ [s.clause]).getD i []) (res.2.1.getD i none))
private theorem rHNOld {n : Nat} {l : Lit n} {axP : Clause n → Prop} {out : List (ResStep n)} {hasNeg : List Bool}
  (hnlen : hasNeg.length = out.length) (hnegS : RHNInv l axP out hasNeg) {st : ResStep n} {b : Bool} {j : Nat}
  (hjlt : j < out.length) (hget : (hasNeg ++ [b]).getD j false = true) : (∀ c1, optAt (out ++ [st]) j = some
  (.axiomClause c1) → ∃ orig, axP orig ∧ litNeg l ∈ orig ∧ c1 = orig.filter (fun lt => lt != litNeg l)) ∧ (∀ v' a'
  b' c1, optAt (out ++ [st]) j = some (.resolve v' a' b' c1) → a' < j ∧ b' < j ∧
  ((hasNeg ++ [b]).getD a' false = true ∨ (hasNeg ++ [b]).getD b' false = true)) := by
 rw [dAppL hasNeg _ false (hnlen ▸ hjlt)] at hget; obtain ⟨h1, h2⟩ := hnegS j hjlt hget
 refine ⟨fun c1 hc1 => h1 c1 (by dsimp only [optAt] at hc1 ⊢; rwa [gAppL hjlt] at hc1), fun v' a' b' c1 hr => ?_⟩
 obtain ⟨ha, hb, hor⟩ := h2 v' a' b' c1 (by dsimp only [optAt] at hr ⊢; rwa [gAppL hjlt] at hr)
 exact ⟨ha, hb, by rw [dAppL hasNeg _ false (hnlen ▸ Nat.lt_trans ha hjlt),
  dAppL hasNeg _ false (hnlen ▸ Nat.lt_trans hb hjlt)]; exact hor⟩
private theorem rSMF {n : Nat} {l : Lit n} {c cL cR : Clause n} {v : Fin n} (hex : exactResValid cL cR v c = true)
  (hL : l ∈ cL → False) (hR : l ∈ cR → False) : memBool l c = false := by
 by_contra hmt; have hm : memBool l c = true := by cases h : memBool l c; exact absurd h hmt; rfl
 rcases ((exI.mp hex).2.2 l).mp (mbIff.mp hm) with ⟨_, hm1⟩ | ⟨_, hm2⟩; { exact hL hm1 }; { exact hR hm2 }
private theorem rSNew {n : Nat} (l : Lit n) (cnf : CNF n) (axP : Clause n → Prop) (v : Fin n) (iL iR jL jR : Nat)
   (c cL cR cL' cR' : Clause n) (prevC : List (Clause n)) (out : List (ResStep n))
   (nmap : List (Option (Nat × Clause n))) (hasNeg : List Bool) (hlen : nmap.length = prevC.length)
   (hnlen : hasNeg.length = out.length) (hout : resStepsValid (restrictCNF l cnf) [] out = true)
   (hnegS : RHNInv l axP out hasNeg) (hnt_s1 : isTautology c = false) (hex_v : exactResValid cL cR v c = true)
   (hmL : nmap.getD iL none = some (jL, cL')) (hmR : nmap.getD iR none = some (jR, cR'))
   (hinvL : RSInv l out hasNeg cL (some (jL, cL'))) (hinvR : RSInv l out hasNeg cR (some (jR, cR')))
   (hmc_f : memBool l c = false) (h1 : memBool ⟨v, true⟩ cL' = true) (h2 : memBool ⟨v, false⟩ cR' = true) (lift_old :
   ∀ (newS : Option (Nat × Clause n)) (ext : List (ResStep n)) (hsuf : List Bool) (i : Nat), i < prevC.length → RSInv
   l (out ++ ext) (hasNeg ++ hsuf) ((prevC ++ [c]).getD i []) ((nmap ++ [newS]).getD i none)) :
   let c' := mprResolve cL' cR' v;
   RSPost l cnf axP (.resolve v iL iR c) prevC out nmap hasNeg
     (out ++ [.resolve v jL jR c'], nmap ++ [some (out.length, c')],
       hasNeg ++ [hasNeg.getD jL false || hasNeg.getD jR false]) := by
 have hex := exI.mp hex_v; set c' := mprResolve cL' cR' v; have hne_vl : v ≠ l.var := fun hveq => by
   have hpL := (hinvL.2.2.2.1 ⟨v, true⟩ (mbIff.mp h1)).2; have hpR := (hinvR.2.2.2.1 ⟨v, false⟩ (mbIff.mp h2)).2
   rcases l with ⟨lv, (_ | _)⟩ <;> dsimp only at hveq <;> subst hveq; { exact hpL rfl }; { exact hpR rfl }
 have hc'_sub : ∀ lt ∈ c', lt ∈ c ∧ lt ≠ litNeg l := fun lt hlt => by
   rcases (mem_mprResolve cL' cR' v lt).mp hlt with ⟨hne, hl⟩ | ⟨hne, hr⟩
   { obtain ⟨hm_l, hnl⟩ := hinvL.2.2.2.1 lt hl; exact ⟨(hex.2.2 lt).mpr (Or.inl ⟨hne, hm_l⟩), hnl⟩ }
   { obtain ⟨hm_r, hnl⟩ := hinvR.2.2.2.1 lt hr; exact ⟨(hex.2.2 lt).mpr (Or.inr ⟨hne, hm_r⟩), hnl⟩ }
 have hnt_c' : isTautology c' = false := iTautF.mpr fun z hz hnz =>
   iTautF.mp hnt_s1 z (hc'_sub z hz).1 (hc'_sub (litNeg z) hnz).1
 have hnd_c' : c'.Nodup := nodup_mprResolve cL' cR' v
 have hex' : exactResValid cL' cR' v c' = true := exactResValid_exactResolvent (mbIff.mp h1) (mbIff.mp h2)
 have hmL' : Option.map ResStep.clause out[jL]? = some cL' := hinvL.2.1
 have hmR' : Option.map ResStep.clause out[jR]? = some cR' := hinvR.2.1
 have hstep_v : (ResStep.resolve v jL jR c').isValid (restrictCNF l cnf) (out.map ResStep.clause) = true := by
   dsimp only [ResStep.isValid]; rw [List.getElem?_map, List.getElem?_map, hmL', hmR']; simp [hnt_c', hnd_c', hex']
 have hn_eq : optAt (nmap ++ [some (out.length, c')]) prevC.length =
     some (some (out.length, c')) := (by simp [optAt, hlen])
 dsimp only [optAt] at hn_eq
 refine ⟨by simp [hlen], by simp [hnlen], by rw [resStepsValid_append, hout]; simp [resStepsValid, hstep_v],
   fun U => by rw [rcApp]; simp [resCountIn, hne_vl], fun j hj hget => ?_,
   fun _ _ _ _ hs_r hor => ?_, fun i hi => ?_⟩
 · by_cases hjlt : j < out.length
   { exact rHNOld hnlen hnegS hjlt hget }
   · have hjeq : j = out.length := (by simp only [lLenA, lLenS] at hj; omega)
     subst hjeq; rw [dAppR hasNeg _ false hnlen.le, hnlen, Nat.sub_self] at hget
     refine ⟨fun _ hc1 => (by dsimp only [optAt] at hc1; rw [gAppR (Nat.le_refl _), Nat.sub_self] at hc1; cases hc1),
       fun v' a b c1 hr => ?_⟩
     dsimp only [optAt] at hr; rw [gAppR (Nat.le_refl _), Nat.sub_self] at hr
     injection hr with hrs; cases hrs; refine ⟨hinvL.1, hinvR.1, ?_⟩
     rw [dAppL hasNeg _ false (hnlen ▸ hinvL.1), dAppL hasNeg _ false (hnlen ▸ hinvR.1)]; exact bOr _ _ |>.mp hget
 · injection hs_r with _ hiL' hiR' _; subst hiL' hiR'; dsimp only [negN] at *
   rw [hmL, hmR] at hor; rw [lGdG, hn_eq]; dsimp only [Option.getD]
   rw [dAppR hasNeg _ false hnlen.le, hnlen, Nat.sub_self]; exact hor
 · by_cases hilt : i < prevC.length
   · exact lift_old (some (out.length, c')) [.resolve v jL jR c'] [hasNeg.getD jL false || hasNeg.getD jR false] i hilt
   · have hieq : i = prevC.length := (by omega)
     subst hieq; have hp_eq : optAt (prevC ++ [c]) prevC.length = some c := (by simp [optAt])
     dsimp only [optAt] at hp_eq; dsimp only [ResStep.clause]
     rw [lGdG (l := prevC ++ [c]), lGdG (l := nmap ++ [some (out.length, c')]), hn_eq, hp_eq]
     refine ⟨by simp, by simp [optAt, ResStep.clause], hmc_f, hc'_sub, fun hneg => ?_,
       fun lt hlt hnl => ?_, hnt_c', hnd_c'⟩
     · rw [dAppR hasNeg _ false hnlen.le, hnlen, Nat.sub_self, List.getD_cons_zero, bOr]
       rcases (hex.2.2 (litNeg l)).mp hneg with ⟨_, hmL''⟩ | ⟨_, hmR''⟩; { exact Or.inl (hinvL.2.2.2.2.1 hmL'') }
       { exact Or.inr (hinvR.2.2.2.2.1 hmR'') }
     · rw [dAppR hasNeg _ false hnlen.le, hnlen, Nat.sub_self, List.getD_cons_zero, bOr]
       rcases (hex.2.2 lt).mp hlt with ⟨hne, hmL''⟩ | ⟨hne, hmR''⟩
       · rcases hinvL.2.2.2.2.2.1 lt hmL'' hnl with hm' | hneg
         { exact Or.inl ((mem_mprResolve cL' cR' v lt).mpr (Or.inl ⟨hne, hm'⟩)) }; { exact Or.inr (Or.inl hneg) }
       · rcases hinvR.2.2.2.2.2.1 lt hmR'' hnl with hm' | hneg
         { exact Or.inl ((mem_mprResolve cL' cR' v lt).mpr (Or.inr ⟨hne, hm'⟩)) }; { exact Or.inr (Or.inr hneg) }
private theorem rSNeg {n : Nat} {l : Lit n} {out : List (ResStep n)} {hasNeg : List Bool} {c0 c0' : Clause n}
  {j0 : Nat} {litDrop : Lit n} (hinv0 : RSInv l out hasNeg c0 (some (j0, c0'))) (hm : litDrop ∈ c0)
  (hf : memBool litDrop c0' = false) : hasNeg.getD j0 false = true := by
 by_cases hnr : litDrop = litNeg l; exact hinv0.2.2.2.2.1 (hnr ▸ hm)
 rcases hinv0.2.2.2.2.2.1 litDrop hm hnr with h1 | h2; { rw [mbIff.mpr h1] at hf; cases hf }; { exact h2 }
private theorem rSInv {n : Nat} (l : Lit n) (cnf : CNF n) (axP : Clause n → Prop) (s : ResStep n)
  (prevC : List (Clause n)) (out : List (ResStep n)) (nmap : List (Option (Nat × Clause n))) (hasNeg : List Bool)
  (hlen : nmap.length = prevC.length) (hnlen : hasNeg.length = out.length) (hvs : s.isValid cnf prevC = true)
  (haxS : ∀ ax ∈ usedAxioms [s], axP ax) (hnt : ∀ c ∈ prevC, isTautology c = false ∧ c.Nodup)
  (hout : resStepsValid (restrictCNF l cnf) [] out = true) (hnegS : RHNInv l axP out hasNeg)
  (hinv : ∀ i < prevC.length, RSInv l out hasNeg (prevC.getD i []) (nmap.getD i none)) : RSPost l cnf axP s prevC
  out nmap hasNeg (rStep l (out, nmap, hasNeg) s) := by
 have hnt_s := resStepsValid_props (cnf := cnf) (prev := prevC) (ss := [s]) hnt
  (by dsimp only [resStepsValid]; simp [hvs]) s mSelf
 have lift_old : ∀ (newS : Option (Nat × Clause n)) (ext : List (ResStep n)) (hsuf : List Bool) (i : Nat),
    i < prevC.length →
    RSInv l (out ++ ext) (hasNeg ++ hsuf) ((prevC ++ [s.clause]).getD i [])
      ((nmap ++ [newS]).getD i none) := by
  intro newS ext hsuf i hi; rw [dAppL nmap [newS] none (hlen ▸ hi), dAppL prevC [s.clause] [] hi]
  have hi0 := hinv i hi; cases hm : nmap.getD i none with
  | none => rw [hm] at hi0; exact hi0
  | some p =>
      rcases p with ⟨j, c'⟩; rw [hm] at hi0
      refine ⟨by simp; omega, ?_, hi0.2.2.1, hi0.2.2.2.1, fun hneg => ?_, fun lt hlt hnl => ?_, hi0.2.2.2.2.2.2⟩
      { dsimp only [optAt]; rw [gAppL hi0.1]; exact hi0.2.1 }
      { rw [dAppL hasNeg hsuf false (hnlen ▸ hi0.1)]; exact hi0.2.2.2.2.1 hneg }
      { rw [dAppL hasNeg hsuf false (hnlen ▸ hi0.1)]; exact hi0.2.2.2.2.2.1 lt hlt hnl }
 have finish_noOut : ∀ (newS : Option (Nat × Clause n)), RSInv l out hasNeg s.clause newS →
    (∀ v iL iR c, s = .resolve v iL iR c →
      (negN (nmap.getD iL none) hasNeg || negN (nmap.getD iR none) hasNeg) = true →
      negN newS hasNeg = true) →
    RSPost l cnf axP s prevC out nmap hasNeg (out, nmap ++ [newS], hasNeg) := by
  intro newS hnew hnegProp; have hn_eq : optAt (nmap ++ [newS]) prevC.length = some newS := (by simp [optAt, hlen])
  dsimp only [optAt] at hn_eq; refine ⟨by simp [hlen], hnlen, hout, fun _ => Nat.le_add_right _ _, hnegS,
    fun v iL iR c hsr hor => ?_, fun i hi => ?_⟩
  { dsimp only; rw [lGdG, hn_eq]; exact hnegProp v iL iR c hsr hor }
  · by_cases hilt : i < prevC.length
    { have hlo := lift_old newS [] [] i hilt; simpa using hlo }
    · have hieq : i = prevC.length := (by omega)
      subst hieq; have hp_eq : optAt (prevC ++ [s.clause]) prevC.length = some s.clause := (by simp [optAt])
      dsimp only [optAt] at hp_eq; dsimp only; rw [lGdG, lGdG, hn_eq, hp_eq]; exact hnew
 have sideInv : ∀ {j' : Nat} {c' c0 : Clause n} {litD : Lit n}, RSInv l out hasNeg c0 (some (j', c')) →
    memBool l s.clause = false → (∀ lt ∈ c0, lt ≠ litD → lt ∈ s.clause) → litD ∉ c' → hasNeg.getD j' false = true →
    RSPost l cnf axP s prevC out nmap hasNeg (out, nmap ++ [some (j', c')], hasNeg) :=
  fun hinvX hmf hsub hne hj => finish_noOut (some _) (rSide hinvX hmf hsub hne hj) (fun _ _ _ _ _ _ => hj)
 cases s with
 | axiomClause c =>
    dsimp only [rStep]; by_cases hmc : memBool l c = true
    { simp only [hmc, ↓reduceIte]; exact finish_noOut none hmc (fun _ _ _ _ hs_r _ => by simp at hs_r) }
    · have hmcf : memBool l c = false := bEqF.mpr hmc; simp only [hmcf, bFI, ↓reduceIte]
      have hsv_p : (!isTautology c && decide c.Nodup && cnf.any (fun ax => clauseSetEq c ax)) = true := hvs
      rw [bAnd] at hsv_p; obtain ⟨orig, horig, hceq⟩ := lAny.mp hsv_p.2; have hmo_f : memBool l orig = false := by
        cases hmo : memBool l orig; rfl; exact absurd (mbIff.mpr ((csI.mp hceq l).mpr (mbIff.mp hmo))) hmc
      set c' := c.filter (fun lt => lt != litNeg l)
      have hceq_f : clauseSetEq c' (orig.filter (fun lt => lt != litNeg l)) = true :=
        csI.mpr fun lt => by simp [c', csI.mp hceq lt]
      obtain ⟨hnt_d, hnd_d⟩ := rClP l hnt_s.1 hnt_s.2
      have hstep_v : (ResStep.axiomClause c').isValid (restrictCNF l cnf) (out.map ResStep.clause) = true := by
        simp only [ResStep.isValid, bAnd, bNeT, dEqT, lAny]
        exact ⟨⟨hnt_d, hnd_d⟩, orig.filter (fun lt => lt != litNeg l),
          lMemFM.mpr ⟨orig, horig, by simp [restrictClause, hmo_f]⟩, hceq_f⟩
      have hn_eq : optAt (nmap ++ [some (out.length, c')]) prevC.length = some (some (out.length, c')) := by
        simp [optAt, hlen]
      dsimp only [optAt] at hn_eq
      refine ⟨by simp [hlen], by simp [hnlen], by rw [resStepsValid_append, hout]; simp [resStepsValid, hstep_v],
        fun U => by simp [rcApp, resCountIn], fun j hj hget => ?_,
        fun _ _ _ _ hs_r _ => by simp at hs_r, fun i hi => ?_⟩
      · by_cases hjlt : j < out.length
        { exact rHNOld hnlen hnegS hjlt hget }
        · have hjeq : j = out.length := by
                 simp only [lLenA, lLenS] at hj; omega
          subst hjeq; rw [dAppR hasNeg _ false hnlen.le, hnlen, Nat.sub_self] at hget
          have hmb : memBool (litNeg l) c = true := (by simpa using hget)
          refine ⟨fun c1 hc1 => ?_, fun _ _ _ _ hr => by
           dsimp only [optAt] at hr; rw [gAppR (Nat.le_refl _), Nat.sub_self] at hr; cases hr⟩
          dsimp only [optAt] at hc1; rw [gAppR (Nat.le_refl _), Nat.sub_self] at hc1; injection hc1 with hs1
          cases hs1; exact ⟨c, haxS c (mUA.mpr mSelf), mbIff.mp hmb, rfl⟩
      · by_cases hilt : i < prevC.length
        { exact lift_old (some (out.length, c')) [.axiomClause c'] [memBool (litNeg l) c] i hilt }
        · have hieq : i = prevC.length := (by omega)
          subst hieq; have hp_eq : optAt (prevC ++ [c]) prevC.length = some c := (by simp [optAt])
          dsimp only [optAt] at hp_eq; dsimp only [ResStep.clause]; simp only [lGdG]; rw [hn_eq, hp_eq]
          refine ⟨by simp, by simp [optAt, ResStep.clause], hmcf, fun lt hlt => ?_, fun hneg => ?_,
           fun lt hlt hnl => Or.inl (lMemF.mpr ⟨hlt, bNe.mpr hnl⟩), hnt_d, hnd_d⟩
          { have hm := lMemF.mp hlt; exact ⟨hm.1, fun heq => by simp [heq] at hm⟩ }
          { rw [dAppR hasNeg _ false hnlen.le, hnlen, Nat.sub_self]; exact mbIff.mpr hneg }
 | resolve v iL iR c =>
    dsimp only [ResStep.isValid, ResStep.clause] at hvs hnt_s ⊢
    rcases hL : prevC[iL]? with _ | cL <;> rcases hR : prevC[iR]? with _ | cR <;>
      first | (simp [hL, hR] at hvs; done) | skip
    simp only [hL, hR, bAnd] at hvs; have hex := exI.mp hvs.2; have hiL_lt : iL < prevC.length := (gSome.mp hL).1
    have hiR_lt : iR < prevC.length := (gSome.mp hR).1; have hinvL := hinv iL hiL_lt; have hinvR := hinv iR hiR_lt
    rw [getD_of_getElem? hL] at hinvL; rw [getD_of_getElem? hR] at hinvR; dsimp only [rStep]
    cases hmL : nmap.getD iL none with
    | none =>
        rw [hmL] at hinvL; cases hmR : nmap.getD iR none with
        | none =>
           rw [hmR] at hinvR; dsimp only; have hmc : memBool l c = true := by
             have h1 := mbIff.mp hinvL; have h2 := mbIff.mp hinvR; by_cases hl1 : l = ⟨v, true⟩
             { exact mbIff.mpr ((hex.2.2 l).mpr (Or.inr ⟨(fun h => by rw [h] at hl1; cases hl1), h2⟩)) }
             { exact mbIff.mpr ((hex.2.2 l).mpr (Or.inl ⟨hl1, h1⟩)) }
           exact finish_noOut none hmc (fun _ _ _ _ _ _ => rfl)
        | some pR =>
           rcases pR with ⟨jR, cR'⟩; rw [hmR] at hinvR; dsimp only [RSInv] at hinvR; dsimp only
           by_cases hl : l == ⟨v, true⟩
           · simp only [hl, ↓reduceIte]; have hleq : l = ⟨v, true⟩ := bEq.mp hl
             have hjR_neg : hasNeg.getD jR false = true := hinvR.2.2.2.2.1 (hleq ▸ hex.2.1)
             have hmc_f : memBool l c = false := bEqF.mpr fun hm => by
               rcases ((exI.mp hvs.2).2.2 l).mp (mbIff.mp hm) with ⟨hne, _⟩ | ⟨_, hmR'⟩
               { exact hne hleq }
               { rw [mbIff.mpr hmR'] at hinvR; cases hinvR.2.2.1 }
             exact sideInv hinvR hmc_f (fun lt h1 h2 => (hex.2.2 lt).mpr (Or.inr ⟨h2, h1⟩)) (fun hm =>
               (hinvR.2.2.2.1 _ hm).2 (by rw [hleq]; rfl)) hjR_neg
           · simp only [bEqF.mpr hl, bFI, ↓reduceIte]
             exact finish_noOut none (mbIff.mpr ((hex.2.2 l).mpr (Or.inl ⟨fun h => hl
               (bEq.mpr h), mbIff.mp hinvL⟩))) (fun _ _ _ _ _ _ => rfl)
    | some pL =>
        rcases pL with ⟨jL, cL'⟩; rw [hmL] at hinvL; dsimp only [RSInv] at hinvL; cases hmR : nmap.getD iR none with
        | none =>
           rw [hmR] at hinvR; dsimp only; by_cases hl : l == ⟨v, false⟩
           · simp only [hl, ↓reduceIte]; have hleq : l = ⟨v, false⟩ := bEq.mp hl
             have hjL_neg : hasNeg.getD jL false = true := hinvL.2.2.2.2.1 (hleq ▸ hex.1)
             have hmc_f : memBool l c = false := bEqF.mpr fun hm => by
               rcases ((exI.mp hvs.2).2.2 l).mp (mbIff.mp hm) with ⟨_, hmL'⟩ | ⟨hne, _⟩
               { rw [mbIff.mpr hmL'] at hinvL; cases hinvL.2.2.1 }
               { exact hne hleq }
             exact sideInv hinvL hmc_f (fun lt h1 h2 => (hex.2.2 lt).mpr (Or.inl ⟨h2, h1⟩)) (fun hm =>
               (hinvL.2.2.2.1 _ hm).2 (by rw [hleq]; rfl)) hjL_neg
           · simp only [bEqF.mpr hl, bFI, ↓reduceIte]
             exact finish_noOut none (mbIff.mpr ((hex.2.2 l).mpr (Or.inr ⟨fun h => hl
               (bEq.mpr h), mbIff.mp hinvR⟩))) (fun _ _ _ _ _ _ => rfl)
        | some pR =>
           rcases pR with ⟨jR, cR'⟩; rw [hmR] at hinvR; dsimp only [RSInv] at hinvR; dsimp only
           have hmc_f : memBool l c = false := rSMF hvs.2
             (fun hm => by rw [mbIff.mpr hm] at hinvL; cases hinvL.2.2.1)
             (fun hm => by rw [mbIff.mpr hm] at hinvR; cases hinvR.2.2.1)
           by_cases h1 : memBool ⟨v, true⟩ cL' = true
           · by_cases h2 : memBool ⟨v, false⟩ cR' = true
             · simp only [h1, h2, Bool.not_true, bFI, ↓reduceIte]
               exact rSNew l cnf axP v iL iR jL jR c cL cR cL' cR' prevC out nmap hasNeg
                hlen hnlen hout hnegS hnt_s.1 hvs.2 hmL hmR hinvL hinvR hmc_f h1 h2 lift_old
             · have h2f : memBool ⟨v, false⟩ cR' = false := bEqF.mpr h2
               simp only [h1, h2f, Bool.not_true, Bool.not_false, bFI, ↓reduceIte]
               have hjR_neg := rSNeg hinvR hex.2.1 h2f
               exact sideInv hinvR hmc_f (fun lt h1' h2' => (hex.2.2 lt).mpr (Or.inr ⟨h2', h1'⟩)) (mbF.mp h2f) hjR_neg
           · have h1f : memBool ⟨v, true⟩ cL' = false := bEqF.mpr h1
             simp only [h1f, Bool.not_false, ↓reduceIte]; have hjL_neg := rSNeg hinvL hex.1 h1f
             exact sideInv hinvL hmc_f (fun lt h1' h2' => (hex.2.2 lt).mpr (Or.inl ⟨h2', h1'⟩)) (mbF.mp h1f) hjL_neg
private theorem rRInv {n : Nat} (l : Lit n) (cnf : CNF n) (axP : Clause n → Prop) : ∀ (ss : List (ResStep n))
  (prevC : List (Clause n)) (out : List (ResStep n)) (nmap : List (Option (Nat × Clause n))) (hasNeg : List Bool),
  nmap.length = prevC.length → hasNeg.length = out.length → resStepsValid cnf prevC ss = true →
  (∀ ax ∈ usedAxioms ss, axP ax) → (∀ c ∈ prevC, isTautology c = false ∧ c.Nodup) → resStepsValid
  (restrictCNF l cnf) [] out = true → RHNInv l axP out hasNeg →
  (∀ i < prevC.length, RSInv l out hasNeg (prevC.getD i []) (nmap.getD i none)) →
  let res := rRun l (out, nmap, hasNeg) ss;
  res.2.1.length = prevC.length + ss.length ∧ res.2.2.length = res.1.length ∧
   resStepsValid (restrictCNF l cnf) [] res.1 = true ∧
   (∀ U : Fin n → Bool, resCountIn U res.1 ≤ resCountIn U out + resCountIn (fun v => U v && (v != l.var)) ss) ∧
   RHNInv l axP res.1 res.2.2 ∧
   (∀ p < ss.length, match optAt ss p with
     | some (.resolve _ iL iR _) =>
       (negN (res.2.1.getD iL none) res.2.2 || negN (res.2.1.getD iR none) res.2.2) = true →
       negN (res.2.1.getD (prevC.length + p) none) res.2.2 = true
     | _ => True) ∧
   (∀ i < prevC.length + ss.length, RSInv l res.1 res.2.2 ((prevC ++ ss.map ResStep.clause).getD i [])
     (res.2.1.getD i none))
 | [], prevC, out, nmap, hasNeg, hlen, hnlen, _, _, _, hout, hnegS, hinv => by
   refine ⟨by simp [rRun, hlen], hnlen, hout, fun _ => by simp [rRun, resCountIn],
     hnegS, fun p hp => by simp at hp, fun i hi => by simpa [rRun] using hinv i (by simpa using hi)⟩
 | s :: ss, prevC, out, nmap, hasNeg, hlen, hnlen, hv, haxP, hnt, hout, hnegS, hinv => by
   simp only [resStepsValid, bAnd] at hv
   have hnt_s := resStepsValid_props (cnf := cnf) (prev := prevC) (ss := [s]) hnt
     (by dsimp only [resStepsValid]; simp [hv.1]) s mSelf
   have haxS : ∀ ax ∈ usedAxioms [s], axP ax := fun ax h => by
     apply haxP; cases s with
     | axiomClause c => simp only [usedAxioms, List.filterMap, lMemS] at h; rw [h]; exact mUA.mpr mSelf
     | resolve _ _ _ _ => simp [usedAxioms] at h
   have hst := rSInv l cnf axP s prevC out nmap hasNeg hlen hnlen hv.1 haxS hnt hout hnegS hinv
   set st1 := rStep l (out, nmap, hasNeg) s
   have hnt1 : ∀ c ∈ prevC ++ [s.clause], isTautology c = false ∧ c.Nodup := fun c hc => by
     rcases lMemA.mp hc with h1 | h2; exact hnt c h1; rw [lMemS.mp h2]; exact hnt_s
   have haxSS : ∀ ax ∈ usedAxioms ss, axP ax := fun ax h =>
     haxP ax (mUA.mpr (mCons _ (mUA.mp h)))
   have ih := rRInv l cnf axP ss (prevC ++ [s.clause]) st1.1 st1.2.1 st1.2.2 (by rw [lLenA, lLenS]; exact hst.1)
     hst.2.1 hv.2 haxSS hnt1 hst.2.2.1 hst.2.2.2.2.1 (fun i hi => hst.2.2.2.2.2.2 i (by simpa [lLenA] using hi))
   refine ⟨?_, ih.2.1, ih.2.2.1, fun U => ?_, ih.2.2.2.2.1, fun p hp => ?_, fun i hi => ?_⟩
   { have ih1 := ih.1; rw [lLenA, lLenS] at ih1; exact ih1.trans (by simp only [lLenC]; omega) }
   · have h1 := ih.2.2.2.1 U; have h2 := hst.2.2.2.1 U
     have hc : resCountIn (fun v => U v && (v != l.var)) (s :: ss) =
       resCountIn (fun v => U v && (v != l.var)) [s] + resCountIn (fun v => U v && (v != l.var)) ss := by
      cases s <;> simp [resCountIn]
     rw [hc]; exact nLeT h1 (by omega)
   · cases p with
     | zero =>
       dsimp only [optAt, List.getElem?_cons_zero]; rw [Nat.add_zero]
       have hpref := rRunPre l ss st1; cases hs_e : s with
       | axiomClause _ => trivial
       | resolve v iL iR c =>
        have hsv : resStepsValid cnf prevC [ResStep.resolve v iL iR c] = true := by
         rw [resStepsValid, bAnd]; exact ⟨hs_e ▸ hv.1, rfl⟩
        have hb := resStepsValid_parents_lt (i := 0) hsv (by simp); simp only [List.getElem?_cons_zero] at hb
        obtain ⟨⟨xs, hxs⟩, ⟨x, hx⟩, ⟨ys, hys⟩⟩ := rStepPre l (out, nmap, hasNeg) (.resolve v iL iR c)
        have hst_e : st1 = rStep l (out, nmap, hasNeg) (.resolve v iL iR c) := hs_e ▸ rfl
        have hpres_prev : ∀ idx, idx < prevC.length →
          negN ((rRun l st1 ss).2.1.getD idx none) (rRun l st1 ss).2.2 =
           negN (nmap.getD idx none) hasNeg := fun idx hidx => by
         have hd1 : (rRun l st1 ss).2.1.getD idx none = nmap.getD idx none := by
          rw [hpref.2.1 idx (by rw [hst.1]; omega), hst_e, hx]; exact dAppL nmap [x] none (hlen ▸ hidx)
         rw [hd1]; cases hm : nmap.getD idx none with
         | none => rfl
         | some q =>
           rcases q with ⟨jq, cq⟩; dsimp only [negN]
           have hjq : jq < out.length := (by have h0 := hinv idx hidx; rw [hm] at h0; exact h0.1)
           have hjq1 : jq < st1.1.length := Nat.lt_of_lt_of_le hjq
            (by rw [hst_e, hxs, lLenA]; exact Nat.le_add_right _ _)
           rw [hpref.2.2 jq (hst.2.1 ▸ hjq1), hst_e, hys, dAppL hasNeg ys false (hnlen ▸ hjq)]
        intro h_or; dsimp only [rRun] at h_or ⊢; rw [← hst_e] at h_or ⊢
        rw [hpres_prev iL hb.1, hpres_prev iR hb.2] at h_or; have hp_st1 := hst.2.2.2.2.2.1 v iL iR c hs_e h_or
        have hltp : prevC.length < st1.2.1.length := (by rw [hst.1]; omega)
        have hdp : (rRun l st1 ss).2.1.getD prevC.length none =
          st1.2.1.getD prevC.length none := hpref.2.1 prevC.length hltp
        rw [hdp]; cases hmp : st1.2.1.getD prevC.length none with
        | none => rfl
        | some q =>
          rcases q with ⟨jq, cq⟩; dsimp only [negN] at hp_st1 ⊢; rw [hmp] at hp_st1
          have hjq : jq < st1.1.length := by
           have hs1 := hst.2.2.2.2.2.2 prevC.length (Nat.lt_succ_self _); rw [hmp] at hs1; exact hs1.1
          rw [hpref.2.2 jq (hst.2.1 ▸ hjq)]; exact hp_st1
     | succ p' =>
       have hp' := ih.2.2.2.2.2.1 p' (by simp only [lLenC] at hp; omega)
       simpa [rRun, optAt, lLenA, Nat.add_assoc, Nat.add_comm 1 p'] using hp'
   · have hhi : i < (prevC ++ [s.clause]).length + ss.length := by
      simp only [lLenA, lLenC] at hi ⊢; omega
     simpa [rRun, List.append_assoc, lLenA, Nat.add_assoc] using ih.2.2.2.2.2.2 i hhi
private theorem rsStEx {n : Nat} {cnf : CNF n} {R : ConnectedResProof cnf} {k : Nat} (hk : k < R.steps.length)
  {v : Fin n} {iL iR : Nat} {c : Clause n} (hsk : R.steps[k]'hk = .resolve v iL iR c) : iL < k ∧ iR < k ∧
  exactResValid (R.steps[iL]'(Nat.lt_trans (by {
   have hb := resStepsValid_parents_lt (prev := []) R.valid hk
   rw [gEl hk, hsk, lLenN, Nat.zero_add] at hb; exact hb.1 }) hk)).clause
   (R.steps[iR]'(Nat.lt_trans (by {
   have hb := resStepsValid_parents_lt (prev := []) R.valid hk
   rw [gEl hk, hsk, lLenN, Nat.zero_add] at hb; exact hb.2 }) hk)).clause v c = true := by
 have hb := resStepsValid_parents_lt (prev := []) R.valid hk; rw [gEl hk, hsk, lLenN, Nat.zero_add] at hb
 have hsv := resStepsValid_step_prop (cnf := cnf) (prev := []) hk R.valid; rw [hsk, List.nil_append] at hsv
 dsimp only [ResStep.isValid] at hsv
 have hL : getElem? ((R.steps.take k).map ResStep.clause) iL = some (R.steps[iL]'(Nat.lt_trans hb.1 hk)).clause := by
  rw [List.getElem?_map, List.getElem?_take_of_lt hb.1, gEl (Nat.lt_trans hb.1 hk)]; rfl
 have hR : getElem? ((R.steps.take k).map ResStep.clause) iR = some (R.steps[iR]'(Nat.lt_trans hb.2 hk)).clause := by
  rw [List.getElem?_map, List.getElem?_take_of_lt hb.2, gEl (Nat.lt_trans hb.2 hk)]; rfl
 rw [hL, hR, bAnd, bAnd] at hsv; exact ⟨hb.1, hb.2, hsv.2⟩
private theorem hnTrAx {n : Nat} {cnf0 : CNF n} (l : Lit n) (R0 : ResProof cnf0)
  (hasNeg : List Bool) (axP : Clause n → Prop)
  (hneg : ∀ j < R0.steps.length, hasNeg.getD j false = true → (∀ c', optAt R0.steps j = some (.axiomClause c') →
    ∃ orig, axP orig ∧ litNeg l ∈ orig ∧ c' = orig.filter (fun lt => lt != litNeg l)) ∧
   (∀ v a b c', optAt R0.steps j = some (.resolve v a b c') →
    a < j ∧ b < j ∧ (hasNeg.getD a false = true ∨ hasNeg.getD b false = true))) :
  let mark := resBackwardReach R0.steps (R0.steps.length - 1)
  ∀ j < R0.steps.length, mark j = true → hasNeg.getD j false = true → ∃ k < R0.steps.length, ∃ c', mark k = true ∧
    R0.steps[k]? = some (.axiomClause c') ∧
    ∃ orig, axP orig ∧ litNeg l ∈ orig ∧ c' = orig.filter (fun lt => lt != litNeg l) := by
 intro mark j; induction j using Nat.strong_induction_on with
 | h j ih =>
   intro hj hm hnj; have hbounds : ∀ i < R0.steps.length, match R0.steps[i]? with
     | some (.resolve _ iL iR _) => iL < i ∧ iR < i | _ => True := fun i hi => by
    have h := resStepsValid_parents_lt (prev := []) R0.valid hi; cases hs : R0.steps[i]? with
    | none => trivial
    | some s => cases s with
     | axiomClause _ => trivial | resolve _ _ _ _ => rw [hs, lLenN, Nat.zero_add] at h; exact h
   have hspec := resBackwardReach_spec R0.steps (R0.steps.length - 1) hbounds; cases hs : R0.steps[j]? with
   | none => rw [gEl hj] at hs; cases hs
   | some s => cases s with
    | axiomClause c' =>
      obtain ⟨orig, ho, hl, heq⟩ := (hneg j hj hnj).1 c' (by simpa [optAt] using hs)
      exact ⟨j, hj, c', hm, hs, orig, ho, hl, heq⟩
    | resolve v a b c' =>
      obtain ⟨ha, hb, hor⟩ := (hneg j hj hnj).2 v a b c' (by simpa [optAt] using hs)
      obtain ⟨hma, hmb⟩ := hspec.2.1 hj hs hm; rcases hor with hna | hnb
      { exact ih a ha (Nat.lt_trans ha hj) hma hna }
      · exact ih b hb (Nat.lt_trans hb hj) hmb hnb
/-- **Lemma 4.8 (`restrictResProof_exists`):** restricting a connected resolution refutation `R`
by literal `l` produces a connected refutation `Pr` of `restrictCNF l cnf` using no more
resolution steps, zero resolutions on `l.var`, only active variables of `R`, and whenever
`l.var ∈ activeResVars R.steps`, at least one used axiom `orig` of `R` containing `litNeg l`
whose restricted clause survives in `usedAxioms Pr.steps`. -/
theorem restrictResProof_exists {n : Nat} {cnf : CNF n} (l : Lit n) (R : ConnectedResProof cnf) : ∃ Pr :
   ConnectedResProof (restrictCNF l cnf),
   (∀ U : Fin n → Bool, resCountIn U Pr.steps ≤ resCountIn (fun v => U v && (v != l.var)) R.steps) ∧
   (∀ v, v ∈ activeResVars Pr.steps → v ≠ l.var ∧ v ∈ activeResVars R.steps) ∧ (l.var ∈ activeResVars R.steps → ∃
   orig ∈ usedAxioms R.steps, litNeg l ∈ orig ∧ orig.filter (fun lt => lt != litNeg l) ∈ usedAxioms Pr.steps) := by
 have hinv := rRInv l cnf (fun ax => ax ∈ usedAxioms R.steps) R.steps [] [] [] []
   rfl rfl R.valid (fun _ h => h) (fun _ h => by cases h) rfl (fun _ h => by cases h) (fun _ h => by cases h)
 set res := rRun l ([], [], []) R.steps; have hlen_res := hinv.1; simp only [lLenN, Nat.zero_add] at hlen_res
 have hlast_c : ([] ++ R.steps.map ResStep.clause).getD (R.steps.length - 1) [] = [] := by
   rw [List.nil_append, lGdG, List.getElem?_map, gEl (Nat.sub_lt (List.length_pos_of_ne_nil R.nonempty) Nat.one_pos)]
   simp [← List.getLast_eq_getElem R.nonempty, R.last_nil]
 have hj_last : ∃ jL c', res.2.1.getD (R.steps.length - 1) none = some (jL, c') := by
   have hli := hinv.2.2.2.2.2.2 (R.steps.length - 1) (by
    rw [lLenN, Nat.zero_add]; exact Nat.sub_lt (List.length_pos_of_ne_nil R.nonempty) Nat.one_pos)
   cases hg : res.2.1.getD (R.steps.length - 1) none with
   | none => rw [hg, hlast_c] at hli; cases hli | some p => exact ⟨p.1, p.2, rfl⟩
 obtain ⟨jL, c', hget_last⟩ := hj_last; have hjL := hinv.2.2.2.2.2.2 (R.steps.length - 1) (by
   rw [lLenN, Nat.zero_add]; exact Nat.sub_lt (List.length_pos_of_ne_nil R.nonempty) Nat.one_pos)
 rw [hget_last, hlast_c] at hjL
 have hc'_nil : c' = [] := List.eq_nil_iff_forall_not_mem.mpr fun lt hlt => by cases (hjL.2.2.2.1 lt hlt).1
 set out_p := res.1.take (jL + 1); have hne_p : out_p ≠ [] := List.ne_nil_of_length_pos (by simp [out_p, hjL.1])
 have hlast_p : (out_p.getLast hne_p).clause = [] := by
   have hlen_p : out_p.length = jL + 1 := (by simp only [out_p, List.length_take]; omega)
   rw [List.getLast_eq_getElem, show out_p[out_p.length - 1] = res.1[jL]'hjL.1 by simp [out_p, hlen_p,
    List.getElem_take]]
   have hmap := hjL.2.1; dsimp only [optAt] at hmap; rw [gEl hjL.1] at hmap
   injection hmap with hm; exact hm.trans hc'_nil
 let R0 : ResProof (restrictCNF l cnf) := ⟨out_p, resStepsValid_take _ _ _ (jL + 1) hinv.2.2.1, hne_p, hlast_p⟩
 set Pr := pruneResProof R0; refine ⟨Pr, fun U => ?_, fun v hv => ?_, fun hl_act => ?_⟩
 · have h1 := pruneResProof_resCountIn_le R0 U
   have h2 : resCountIn U R0.steps ≤ resCountIn U res.1 := rcTk U (jL + 1) res.1
   have h3 := hinv.2.2.2.1 U; simp only [resCountIn, Nat.zero_add] at h3; exact nLeT h1 (nLeT h2 h3)
 · have hpos := rcPosM hv; dsimp only [Pr] at hpos
   have hle := pruneResProof_resCountIn_le R0 (fun u => decide (u = v)); dsimp only [R0, out_p] at hle
   have hle2 := rcTk (fun u => decide (u = v)) (jL + 1) res.1
   have hle3 := hinv.2.2.2.1 (fun u => decide (u = v)); simp only [resCountIn, Nat.zero_add] at hle3
   have hres_pos : 1 ≤ resCountIn (fun u => decide (u = v) && (u != l.var)) R.steps :=
    nLeT hpos (nLeT hle (nLeT hle2 hle3))
   have hne_v : v ≠ l.var := by
    by_contra heq; subst heq
    have h0 := rcZ (fun u => decide (u = l.var) && (u != l.var)) R.steps
      (fun u _ => by by_cases h : u = l.var <;> simp [h])
    omega
   refine ⟨hne_v, ?_⟩; by_contra hnot
   have h0 := rcZ (fun u => decide (u = v) && (u != l.var)) R.steps (fun u hu => by
    by_cases h : u = v; { subst h; exact absurd hu hnot }; { simp [h] })
   omega
 · obtain ⟨iL, iR, c, hmem⟩ := mAV.mp hl_act
   obtain ⟨p, hp, hget_p⟩ := lMemGEI.mp hmem; have hsp : R.steps[p]'hp = .resolve l.var iL iR c := (by rw [hget_p])
   obtain ⟨hb1, hb2, hex_p⟩ := rsStEx hp hsp; have hex := exI.mp hex_p; have hbounds := And.intro hb1 hb2
   have hside_neg : ∀ (k : Nat) (hk : k < R.steps.length), l ∈ (R.steps[k]'hk).clause →
      negN (res.2.1.getD k none) res.2.2 = true := fun k hk hmem => by
    have hk_inv := hinv.2.2.2.2.2.2 k (by simp only [lLenN, Nat.zero_add]; exact hk)
    cases hg : res.2.1.getD k none with
    | none => rfl
    | some q =>
       have hk_cl : ([] ++ R.steps.map ResStep.clause).getD k [] = (R.steps[k]'hk).clause := by
         simp only [List.nil_append, lGdG, List.getElem?_map, gEl hk]; rfl
       dsimp only [RSInv] at hk_inv; rw [hg, hk_cl, mbIff.mpr hmem] at hk_inv; cases hk_inv.2.2.1
   have hp_neg : negN (res.2.1.getD p none) res.2.2 = true := by
    have hp_spec := hinv.2.2.2.2.2.1 p hp; simp only [optAt, gEl hp, hget_p, lLenN, Nat.zero_add] at hp_spec
    apply hp_spec; rw [bOr]; cases hls : l.sign
    · right; exact hside_neg iR (Nat.lt_trans hbounds.2 hp)
       ((by cases l; dsimp only at hls ⊢; rw [hls] : l = ⟨l.var, false⟩) ▸ hex.2.1)
    · left; exact hside_neg iL (Nat.lt_trans hbounds.1 hp)
       ((by cases l; dsimp only at hls ⊢; rw [hls] : l = ⟨l.var, true⟩) ▸ hex.1)
   have hlast_neg : negN (res.2.1.getD (R.steps.length - 1) none) res.2.2 = true :=
    cWlk R (fun q => negN (res.2.1.getD q none) res.2.2 = true) (fun q r v iL' iR' c' _ hr hq_eq hor hq => by
      have hr_spec := hinv.2.2.2.2.2.1 r hr; dsimp only [optAt] at hr_spec; rw [hq_eq, lLenN, Nat.zero_add] at hr_spec
      apply hr_spec; rw [bOr]; rcases hor with rfl | rfl; exact Or.inl hq; exact Or.inr hq)
      (R.steps.length - 1 - p) p hp rfl hp_neg
   rw [hget_last] at hlast_neg; dsimp only [negN] at hlast_neg; have hbounds0 := rBnd R0
   have hmark0 := (resBackwardReach_spec R0.steps (R0.steps.length - 1) hbounds0).1
   have hjL_r0 : jL < R0.steps.length := (by simp only [R0, out_p, List.length_take]; omega)
   have hjL_eq : jL = R0.steps.length - 1 := (by simp only [R0, out_p, List.length_take]; omega)
   have hneg0 : ∀ j < R0.steps.length, res.2.2.getD j false = true →
      (∀ c1, optAt R0.steps j = some (.axiomClause c1) →
       ∃ orig, orig ∈ usedAxioms R.steps ∧ litNeg l ∈ orig ∧ c1 = orig.filter (fun lt => lt != litNeg l)) ∧
      (∀ v a b c1, optAt R0.steps j = some (.resolve v a b c1) →
       a < j ∧ b < j ∧ (res.2.2.getD a false = true ∨ res.2.2.getD b false = true)) := fun j hj hjn => by
    have hjr : j < res.1.length := (by simp only [R0, out_p, List.length_take] at hj; omega)
    have htake : optAt R0.steps j = optAt res.1 j := by
      dsimp only [R0, out_p, optAt]
      rw [List.getElem?_take_of_lt (by simp only [R0, out_p, List.length_take] at hj; omega)]
    rw [htake]; exact hinv.2.2.2.2.1 j hjr hjn
   obtain ⟨k, hk, c'', hmk, hget_k, orig, horig, hl_orig, heq_c''⟩ :=
    hnTrAx l R0 res.2.2 (fun ax => ax ∈ usedAxioms R.steps) hneg0 jL hjL_r0 (hjL_eq ▸ hmark0) hlast_neg
   have hpr_get := pruneFilterAux_getElem? (resBackwardReach R0.steps (R0.steps.length - 1)) 0 R0.steps hk (by simpa
    using hmk)
   rw [gEl hk] at hget_k; injection hget_k with hs_k
   have hrm : remapResStep (countPMask (resBackwardReach R0.steps (R0.steps.length - 1))) (R0.steps[k]'hk) =
      .axiomClause c'' := (by rw [hs_k]; rfl)
   rw [hrm] at hpr_get; exact ⟨orig, horig, hl_orig, heq_c'' ▸ mUA.mpr (lMemGE hpr_get)⟩
/-- Predicate checking that every clause/unit/learn step of `ss` only mentions variables with
`π`-rank at least `cut` (so variables `< cut` only ever appear in `.decideTrail`). -/
def piP0StepsCutAbove {n : Nat} (π : VarOrder n) (cut : Nat) : List (PiP0Step n) → Bool
 | [] => true
 | .axiomClause c :: ss => c.all (fun lt => decide (cut ≤ (π.toFun lt.var).val)) && piP0StepsCutAbove π cut ss
 | .emptyTrail :: ss => piP0StepsCutAbove π cut ss | .decideTrail _ _ _ :: ss => piP0StepsCutAbove π cut ss
 | .unitPropTrail _ _ l :: ss => decide (cut ≤ (π.toFun l.var).val) && piP0StepsCutAbove π cut ss
 | .learnClause _ _ _ piv _ out :: ss => decide (cut ≤ (π.toFun piv).val) &&
  out.all (fun lt => decide (cut ≤ (π.toFun lt.var).val)) && piP0StepsCutAbove π cut ss
/-- Predicate checking that every clause/unit/learn step of `ss` only uses variables satisfying `U`. -/
def piP0StepsVarMask {n : Nat} (U : Fin n → Bool) : List (PiP0Step n) → Bool
 | [] => true | .axiomClause c :: ss => c.all (fun lt => U lt.var) && piP0StepsVarMask U ss
 | .emptyTrail :: ss => piP0StepsVarMask U ss | .decideTrail _ _ _ :: ss => piP0StepsVarMask U ss
 | .unitPropTrail _ _ l :: ss => U l.var && piP0StepsVarMask U ss
 | .learnClause _ _ _ piv _ out :: ss => U piv && out.all (fun lt => U lt.var) && piP0StepsVarMask U ss
private theorem pmApp {n : Nat} (U : Fin n → Bool) (s₁ s₂ : List (PiP0Step n)) : piP0StepsVarMask U (s₁ ++ s₂) =
  (piP0StepsVarMask U s₁ && piP0StepsVarMask U s₂) := by
 induction s₁ with
 | nil => simp [piP0StepsVarMask] | cons s ss ih => cases s <;> simp [piP0StepsVarMask, ih, Bool.and_assoc]
private theorem pmMono {n : Nat} {U₁ U₂ : Fin n → Bool} (h : ∀ v, U₁ v = true → U₂ v = true) : ∀ ss : List
  (PiP0Step n), piP0StepsVarMask U₁ ss = true → piP0StepsVarMask U₂ ss = true
 | [], _ => rfl
 | .axiomClause c :: ss, hv => by
   simp only [piP0StepsVarMask, bAnd, lAll] at hv ⊢; exact ⟨fun lt hlt => h lt.var (hv.1 lt hlt), pmMono h ss hv.2⟩
 | .emptyTrail :: ss, hv => pmMono h ss hv | .decideTrail _ _ _ :: ss, hv => pmMono h ss hv
 | .unitPropTrail _ _ l :: ss, hv => by
   simp only [piP0StepsVarMask, bAnd] at hv ⊢; exact ⟨h l.var hv.1, pmMono h ss hv.2⟩
 | .learnClause _ _ _ piv _ out :: ss, hv => by
   simp only [piP0StepsVarMask, bAnd, lAll] at hv ⊢
   exact ⟨⟨h piv hv.1.1, fun lt hlt => h lt.var (hv.1.2 lt hlt)⟩, pmMono h ss hv.2⟩
private theorem pmCut {n : Nat} (π : VarOrder n) (cut : Nat) {U : Fin n → Bool}
  (hcut : ∀ v, U v = true → cut ≤ (π.toFun v).val) : ∀ ss : List (PiP0Step n), piP0StepsVarMask U ss = true →
  piP0StepsCutAbove π cut ss = true
 | [], _ => rfl
 | .axiomClause c :: ss, hv => by
   simp only [piP0StepsVarMask, piP0StepsCutAbove, bAnd, lAll, dEqT] at hv ⊢
   exact ⟨fun lt hlt => hcut lt.var (hv.1 lt hlt), pmCut π cut hcut ss hv.2⟩
 | .emptyTrail :: ss, hv => pmCut π cut hcut ss hv | .decideTrail _ _ _ :: ss, hv => pmCut π cut hcut ss hv
 | .unitPropTrail _ _ l :: ss, hv => by
   simp only [piP0StepsVarMask, piP0StepsCutAbove, bAnd, dEqT] at hv ⊢
   exact ⟨hcut l.var hv.1, pmCut π cut hcut ss hv.2⟩
 | .learnClause _ _ _ piv _ out :: ss, hv => by
   simp only [piP0StepsVarMask, piP0StepsCutAbove, bAnd, lAll, dEqT] at hv ⊢
   exact ⟨⟨hcut piv hv.1.1, fun lt hlt => hcut lt.var (hv.1.2 lt hlt)⟩, pmCut π cut hcut ss hv.2⟩
private def pDPr {n : Nat} (π : VarOrder n) (target : Fin n → Bool) (prevLen : Nat) : ∀ k : Nat, k ≤ n → List
  (PiP0Step n)
 | 0, _ => [.emptyTrail]
 | k' + 1, hk =>
   pDPr π target prevLen k' (Nat.le_of_lt hk) ++
    [.decideTrail (prevLen + k') (π.invFun ⟨k', hk⟩) (target (π.invFun ⟨k', hk⟩))]
private theorem pDLn {n : Nat} (π : VarOrder n) (target : Fin n → Bool) (prevLen : Nat) : ∀ (k : Nat) (hk : k ≤ n),
  (pDPr π target prevLen k hk).length = k + 1
 | 0, _ => rfl | k' + 1, hk => (by simp only [pDPr, lLenA, lLenS, pDLn π target prevLen k' (Nat.le_of_lt hk)])
private theorem pDMk {n : Nat} (π : VarOrder n) (target : Fin n → Bool) (prevLen : Nat) (U : Fin n → Bool) : ∀
  (k : Nat) (hk : k ≤ n), piP0StepsVarMask U (pDPr π target prevLen k hk) = true
 | 0, _ => rfl
 | k' + 1, hk => (by rw [pDPr, pmApp]; exact (bAnd _ _).mpr ⟨pDMk π target prevLen U k' (Nat.le_of_lt hk), rfl⟩)
private theorem pExLen {n : Nat} : ∀ (xs : List (PiP0Line n)) (ys : List (PiP0Step n)), (piP0Exec xs ys).length =
  xs.length + ys.length
 | _, [] => rfl | xs, y :: ys => (by rw [piP0Exec, pExLen (xs ++ [y.line xs]) ys, lLenA, lLenS, lLenC]; omega)
private theorem voInj {n : Nat} (π : VarOrder n) {a b : Fin n} (h : π.toFun a = π.toFun b) : a = b :=
 π.left_inv a ▸ π.left_inv b ▸ congrArg π.invFun h
private theorem imNe {f : Nat → Nat} {k0 v k : Nat} (h : k ≠ k0) : (if k = k0 then v else f k) = f k := by
 split_ifs with heq; exact absurd heq h; rfl
private theorem imEq {f : Nat → Nat} {k0 v k : Nat} (h : k = k0) : (if k = k0 then v else f k) = v := by subst h; simp
private theorem ntSing {n : Nat} (l : Lit n) : isTautology [l] = false := by
 cases l with | mk v s => cases s <;> simp [isTautology, memBool, litNeg]
private theorem eqSing {α : Type} {xs : List α} {x : α} (hnd : xs.Nodup) (hx : x ∈ xs) (hall : ∀ z ∈ xs, z = x) : xs =
  [x] := by
 cases xs with
 | nil => cases hx
 | cons a tl =>
   have ha : a = x := hall a mSelf; subst ha; have htl : tl = [] := List.eq_nil_iff_forall_not_mem.mpr fun b hb =>
    (lNdC.mp hnd).1 (hall b (mCons _ hb) ▸ hb)
   rw [htl]
private theorem rvNotIn {n : Nat} {cL cR c : Clause n} {v : Fin n} (hntL : isTautology cL = false)
  (hntR : isTautology cR = false) (hex : exactResValid cL cR v c = true) : ∀ lt ∈ c, lt.var ≠ v
  := fun lt hlt heq => by
 have hp := exI.mp hex; rcases lt with ⟨lv, (_ | _)⟩ <;> dsimp only at heq <;> subst heq <;>
  rcases (hp.2.2 _).mp hlt with ⟨hne, hl⟩ | ⟨hne, hr⟩
 { exact iTautF.mp hntL ⟨lv, true⟩ hp.1 hl }; { exact absurd rfl hne }; { exact absurd rfl hne }
 { exact iTautF.mp hntR ⟨lv, false⟩ hp.2.1 hr }
private theorem fPartLen {α : Type} (l : List α) (p : α → Bool) : (l.filter p).length +
  (l.filter fun x => !p x).length = l.length := by
 induction l with | nil => rfl | cons a tl ih => cases hp : p a <;> simp [hp] <;> omega
private abbrev liftCut {n : Nat} (π : VarOrder n) : Option (Fin n) → Nat
 | none => 0 | some x₁ => (π.toFun x₁).val + 1
private theorem mvNeg {n : Nat} : ∀ c : Clause n, (c.map litNeg).map Lit.var = c.map Lit.var
 | [] => rfl | l :: ls => (by simp [litNeg_var, mvNeg ls])
private theorem pDSp {n : Nat} (π : VarOrder n) (cnf : CNF n) (target : Fin n → Bool) : ∀ (k : Nat) (hk : k ≤ n)
  (prev : List (PiP0Line n)), piP0StepsValid π cnf prev (pDPr π target prev.length k hk) = true ∧ ∃ t : List
  (TrailEntry n), optAt (piP0Exec prev (pDPr π target prev.length k hk)) (prev.length + k) = some (Sum.inr t) ∧
  trailDistinctVars t = true ∧ (∀ u : Fin n, trailHasVar t u = true ↔ (π.toFun u).val < k) ∧
  (∀ u : Fin n, (π.toFun u).val < k → trailAssign t u = some (target u)) ∧ (∀ cL : Clause n, ∀ piv a,
  (π.toFun piv).val < k → target piv = a → (∀ lt ∈ cL, lt.var ≠ piv → (π.toFun lt.var).val < (π.toFun piv).val) →
  trailHasPivotBefore t cL piv a = true)
 | 0, _, prev => by
   refine ⟨rfl, [], ?_, rfl, fun u => by simp [trailHasVar], fun _ h => by omega, fun _ _ _ h => by omega⟩
   simp [optAt, pDPr, piP0Exec, PiP0Step.line]
 | k' + 1, hk, prev => by
   obtain ⟨hv1, t1, ht1_get, ht1_dist, ht1_has, ht1_asg, ht1_piv⟩ := pDSp π cnf target k' (Nat.le_of_lt hk) prev
   set ss1 := pDPr π target prev.length k' (Nat.le_of_lt hk); set prev1 := piP0Exec prev ss1
   set v : Fin n := π.invFun ⟨k', hk⟩; set s_new : PiP0Step n := .decideTrail (prev.length + k') v (target v)
   have hmin : isPiSmallestUnassigned π t1 v = true := piMinI.mpr
      ⟨(by
        cases h : trailHasVar t1 v with
        | false => rfl
        | true => have hlt := (ht1_has v).mp h; simp only [v, π.right_inv] at hlt; omega),
      fun u hu => by
        have hn : ¬(π.toFun u).val < k' := fun hlt => by rw [(ht1_has u).mpr hlt] at hu; cases hu
        simp only [v, π.right_inv]; omega⟩
   have hsv : s_new.isValid π cnf prev1 = true := by
     dsimp only [s_new, PiP0Step.isValid, prev1]; dsimp only [optAt] at ht1_get; rw [ht1_get]; exact hmin
   refine ⟨(by rw [pDPr, pvApp]; exact (bAnd _ _).mpr ⟨hv1, (bAnd _ _).mpr ⟨hsv, rfl⟩⟩),
     ⟨⟨v, target v⟩, currentLevel t1 + 1, none⟩ :: t1, ?_, ?_, fun u => ?_, fun u hu => ?_, ?_⟩
   · have hlen1 : prev1.length = prev.length + (k' + 1) := (by rw [pExLen, pDLn])
     simp only [optAt, pDPr, peApp, piP0Exec]; rw [show prev.length + (k' + 1) = prev1.length by omega]
     dsimp only [s_new, PiP0Step.line, prev1, optAt] at ht1_get ⊢; rw [ht1_get]; rw [gHere]
   · simp only [trailDistinctVars, bAnd, bNeT]; exact ⟨(by
       cases h : trailHasVar t1 v with
       | false => rfl
       | true => have hlt := (ht1_has v).mp h; simp only [v, π.right_inv] at hlt; omega), ht1_dist⟩
   · rw [show trailHasVar (⟨⟨v, target v⟩, currentLevel t1 + 1, none⟩ :: t1) u =
         (decide (v = u) || trailHasVar t1 u) from rfl, bOr, dEqT, ht1_has u]
     constructor
     · rintro (rfl | hlt)
       { exact Nat.lt_of_lt_of_le (by simp only [v, π.right_inv]; exact Nat.lt_succ_self _) (Nat.le_refl _) }
       { exact Nat.lt_succ_of_lt hlt }
     · intro hlt; by_cases heq : (π.toFun u).val = k'
       { left; exact π.left_inv u ▸ congrArg π.invFun (Fin.ext heq.symm) }; { right; omega }
   · by_cases heq : u = v
     { subst heq; simp [trailAssign, assignSet_self] }
     · rw [show trailAssign (⟨⟨v, target v⟩, currentLevel t1 + 1, none⟩ :: t1) u =
          assignSet (trailAssign t1) v (target v) u from rfl, assignSet_ne _ heq]
       exact ht1_asg u (by
         by_contra hge; have hkeq : (π.toFun u).val = k' := (by omega)
         exact heq (π.left_inv u ▸ congrArg π.invFun (Fin.ext hkeq)))
   · intro cL piv a hpiv hta hlt_ord; dsimp only [trailHasPivotBefore]; by_cases heqv : v = piv
     · subst heqv; simp only [beq_self_eq_true, ↓reduceIte, hta, Bool.true_and, lAll, bOr, dEqT]
       intro lt hlt; by_cases hlp : lt.var = v; { exact Or.inl hlp }
       · right; exact (ht1_has lt.var).mpr (by
          have h1 := hlt_ord lt hlt hlp; simp only [v, π.right_inv] at h1; exact h1)
     · have hne : (v == piv) = false := bFNe heqv; simp only [hne, bFI, ↓reduceIte]; exact ht1_piv cL piv a (by
         by_contra hge; have hkeq : (π.toFun piv).val = k' := (by omega)
         exact heqv (congrArg π.invFun (Fin.ext hkeq.symm) |>.trans (π.left_inv piv))) hta hlt_ord
private def fTgt {n : Nat} (out : Clause n) (piv : Fin n) (a : Bool) (v : Fin n) : Bool :=
 if v == piv then a else match out.find? (fun lt => lt.var == v) with | some lt => !lt.sign | none => false
private theorem pLrnD {n : Nat} (π : VarOrder n) (cnf : CNF n) (prev : List (PiP0Line n)) {cLIdx cRIdx : Nat}
   {cL cR out : Clause n} {piv : Fin n} {a : Bool} (hcL : prev[cLIdx]? = some (Sum.inl cL))
   (hcR : prev[cRIdx]? = some (Sum.inl cR)) (hntL : isTautology cL = false) (hntR : isTautology cR = false)
   (hnt : isTautology out = false) (hnd : out.Nodup)
   (hres : (if a then exactResValid cL cR piv out else exactResValid cR cL piv out) = true)
   (hpiv_ord : ∀ lt ∈ cL, lt.var ≠ piv → (π.toFun lt.var).val < (π.toFun piv).val) :
   let ss := pDPr π (fTgt out piv a) prev.length n (Nat.le_refl n) ++ [.learnClause cLIdx cRIdx (prev.length + n) piv
     a out];
   ss.length = n + 2 ∧ piP0StepsValid π cnf prev ss = true ∧
   optAt (piP0Exec prev ss) (prev.length + n + 1) = some (Sum.inl out) ∧
   (∀ U : Fin n → Bool, U piv = true → (∀ lt ∈ out, U lt.var = true) → piP0StepsVarMask U ss = true) := by
 intro ss; obtain ⟨hv_pre, t, ht_get, _, ht_has, ht_asg, ht_piv⟩ := pDSp π cnf (fTgt out piv a) n (Nat.le_refl n) prev
 set ss0 := pDPr π (fTgt out piv a) prev.length n (Nat.le_refl n); set prev0 := piP0Exec prev ss0
 have hlen_pre : prev0.length = prev.length + n + 1 := (by rw [pExLen, pDLn]; omega)
 have hcL0 : prev0[cLIdx]? = some (Sum.inl cL) := pPref prev ss0 hcL
 have hcR0 : prev0[cRIdx]? = some (Sum.inl cR) := pPref prev ss0 hcR
 have hpiv_notin : ∀ lt ∈ out, lt.var ≠ piv := fun lt hlt heq => by
   have ⟨hpL, hpR, hiff⟩ := (exSwap a).mp hres; rcases lt with ⟨lv, b⟩; dsimp only at heq; subst heq
   rcases (hiff ⟨lv, b⟩).mp hlt with ⟨hne, hl⟩ | ⟨hne, hr'⟩
   · cases a <;> cases b
     { exact hne rfl }; { exact iTautF.mp hntL ⟨lv, false⟩ hpL hl }; { exact iTautF.mp hntL ⟨lv, true⟩ hpL hl }
     { exact hne rfl }
   · cases a <;> cases b
     { exact iTautF.mp hntR ⟨lv, true⟩ hpR hr' }; { exact hne rfl }; { exact hne rfl }
     { exact iTautF.mp hntR ⟨lv, false⟩ hpR hr' }
 have hfals : out.falsifiedBy (trailAssign t) = true := (cfI _ _).mpr fun lt hlt => by
   rw [ht_asg lt.var (π.toFun lt.var).isLt]; dsimp only [fTgt]; rw [bFNe (hpiv_notin lt hlt)]
   simp only [bFI, ↓reduceIte]; cases hfind : out.find? (fun x => x.var == lt.var) with
   | none => exact absurd (List.find?_eq_none.mp hfind lt hlt) (by simp)
   | some lt' =>
      have hmem := List.mem_of_find?_eq_some hfind
      have hvar : lt'.var = lt.var := bEq.mp (List.find?_some (p := fun x : Lit n => x.var == lt.var) hfind)
      have hsig : lt'.sign = lt.sign := by
       cases h1 : lt'.sign <;> cases h2 : lt.sign; { rfl }
       · exfalso; cases lt' with | mk v1 b1 => cases lt with | mk v2 b2 =>
          dsimp only at hvar h1 h2; subst hvar h1 h2; exact iTautF.mp hnt ⟨v1, true⟩ hlt hmem
       · exfalso; cases lt' with | mk v1 b1 => cases lt with | mk v2 b2 =>
          dsimp only at hvar h1 h2; subst hvar h1 h2; exact iTautF.mp hnt ⟨v1, true⟩ hmem hlt
       { rfl }
      simp [hsig]
 have hpiv_t : trailHasPivotBefore t cL piv a = true := ht_piv cL piv a (π.toFun piv).isLt (by simp [fTgt]) hpiv_ord
 have hs_val : (PiP0Step.learnClause cLIdx cRIdx (prev.length + n) piv a out).isValid π cnf prev0 = true := by
   dsimp only [PiP0Step.isValid]; dsimp only [optAt] at ht_get; rw [hcL0, hcR0, ht_get]
   simp [hnt, hnd, hres, hfals, hpiv_t]
 refine ⟨by simp only [ss, lLenA, lLenS, pDLn],
   (by rw [pvApp]; exact (bAnd _ _).mpr ⟨hv_pre, (bAnd _ _).mpr ⟨hs_val, rfl⟩⟩), ?_, fun U hUp hUo => ?_⟩
 · simp only [optAt, ss, peApp, piP0Exec, PiP0Step.line]
   rw [show prev.length + n + 1 = prev0.length by omega]; rw [gHere]
 · rw [pmApp]; refine (bAnd _ _).mpr ⟨pDMk _ _ _ _ _ _, ?_⟩
   simp only [piP0StepsVarMask, bAnd, Bool.and_true, lAll]; exact ⟨hUp, hUo⟩
private abbrev HLift {n : Nat} (x1Opt : Option (Fin n)) (c cLift : Clause n) : Prop := match x1Opt with
 | none => ∀ lt, lt ∈ cLift ↔ lt ∈ c | some x₁ => (∀ lt ∈ c, lt ∈ cLift) ∧ (∀ lt ∈ cLift, lt ∈ c ∨ lt = ⟨x₁, true⟩)
private abbrev TLift {n : Nat} (π : VarOrder n) (cut : Nat) (x1Opt : Option (Fin n)) (t0 tLift : List (TrailEntry n))
  : Prop :=
 trailDistinctVars tLift = true ∧
 (∀ u : Fin n, trailHasVar tLift u = true ↔ (trailHasVar t0 u = true ∨ (π.toFun u).val < cut)) ∧
 (∀ u : Fin n, cut ≤ (π.toFun u).val → trailAssign tLift u = trailAssign t0 u) ∧
 (∀ u : Fin n, (π.toFun u).val < cut → trailAssign tLift u = some false) ∧
 (∀ c0 piv a, (∀ lt ∈ c0, cut ≤ (π.toFun lt.var).val) → cut ≤ (π.toFun piv).val →
  trailHasPivotBefore t0 c0 piv a = true → ∀ cLift, HLift x1Opt c0 cLift →
  trailHasPivotBefore tLift cLift piv a = true)
private theorem pStLp {n : Nat} (π : VarOrder n) (cnf : CNF n) (keep : Option (Lit n))
  (uPred : Clause n → Lit n → Prop) (hu_spec : ∀ uC uLit, uPred uC uLit → uLit ∈ uC ∧
  (∀ kl, keep = some kl → kl.var ≠ uLit.var) ∧ ∀ lt ∈ uC, lt = uLit ∨
  (keep = some lt ∧ (π.toFun lt.var).val < (π.toFun uLit.var).val)) : ∀ (units : List (Nat × Clause n × Lit n))
  (prev : List (PiP0Line n)) (curIdx : Nat) (cur : Clause n), prev[curIdx]? = some (Sum.inl cur) → isTautology cur =
  false → cur.Nodup → (∀ kl, keep = some kl → kl ∈ cur) →
  (∀ x, x ∈ units → prev[x.1]? = some (Sum.inl x.2.1) ∧ uPred x.2.1 x.2.2) → ∃ ss : List (PiP0Step n), ss.length ≤
  units.length * (n + 2) ∧ piP0StepsValid π cnf prev ss = true ∧ ∃ outIdx out, optAt (piP0Exec prev ss) outIdx =
  some (Sum.inl out) ∧ isTautology out = false ∧ out.Nodup ∧ (∀ kl, keep = some kl → kl ∈ out) ∧
  (∀ lt ∈ out, lt ∈ cur) ∧ (∀ lt ∈ cur, lt ∈ out ∨ ∃ x ∈ units, lt = litNeg x.2.2) ∧
  (∀ x ∈ units, litNeg x.2.2 ∉ out) ∧ (∀ U : Fin n → Bool, (∀ x ∈ units, U x.2.2.var = true) →
  (∀ lt ∈ cur, U lt.var = true) → piP0StepsVarMask U ss = true)
 | [], prev, curIdx, cur, hcur, hnt, hnd, hkeep, _ =>
   ⟨[], Nat.zero_le _, rfl, curIdx, cur, hcur, hnt, hnd, hkeep, (fun _ h => h), (fun _ h => Or.inl h),
     (fun _ hx => by cases hx), (fun _ _ _ => rfl)⟩
 | (uIdx, uC, uLit) :: us, prev, curIdx, cur, hcur, hnt, hnd, hkeep, hunits => by
   have hu0 := hunits (uIdx, uC, uLit) mSelf; obtain ⟨hu_mem, hkl_ne, hu_sub⟩ := hu_spec uC uLit hu0.2
   have hnt_uC : isTautology uC = false := iTautF.mpr fun z hz hnz => by
     rcases hu_sub z hz with rfl | ⟨hk1, _⟩
     · rcases hu_sub (litNeg z) hnz with h2 | ⟨hk2, _⟩
       · cases z with | mk _ s => cases s <;> cases h2
       { exact hkl_ne (litNeg z) hk2 (by simp [litNeg]) }
     · rcases hu_sub (litNeg z) hnz with rfl | ⟨hk2, _⟩
       { exact hkl_ne z hk1 (by simp [litNeg]) }
       · have hlit : z = litNeg z := oInj (hk1.symm.trans hk2)
         cases z with | mk _ s => cases s <;> cases hlit
   by_cases hneg : memBool (litNeg uLit) cur = true
   · have hneg_mem : litNeg uLit ∈ cur := mbIff.mp hneg
     have hu_eq : ∀ b, uLit.sign = b → (⟨uLit.var, b⟩ : Lit n) = uLit := fun b hb => by cases uLit; cases hb; rfl
     have hneg_eq : ∀ b, uLit.sign = b → (⟨uLit.var, !b⟩ : Lit n) = litNeg uLit := fun b hb => by
       cases uLit; cases hb; rfl
     let out1 : Clause n := if uLit.sign then mprResolve uC cur uLit.var else mprResolve cur uC uLit.var
     have hres1 : (if uLit.sign then exactResValid uC cur uLit.var out1
         else exactResValid cur uC uLit.var out1) = true := by
       cases hs : uLit.sign <;> simp only [hs, bFI, ↓reduceIte, out1]
       { exact exactResValid_exactResolvent (hneg_eq false hs ▸ hneg_mem) (hu_eq false hs ▸ hu_mem) }
       { exact exactResValid_exactResolvent (hu_eq true hs ▸ hu_mem) (hneg_eq true hs ▸ hneg_mem) }
     have hout1_sub : ∀ lt ∈ out1, lt ∈ cur := fun lt hlt => by
       rcases ((exSwap uLit.sign).mp hres1).2.2 lt |>.mp hlt with ⟨hne, hl⟩ | ⟨_, hr⟩
       · rcases hu_sub lt hl with rfl | ⟨hk, _⟩
         { exfalso; rcases lt with ⟨_, (_ | _)⟩ <;> exact hne rfl }; { exact hkeep lt hk }
       { exact hr }
     have hnot_out1 : litNeg uLit ∉ out1 := fun hmem => by
       rcases ((exSwap uLit.sign).mp hres1).2.2 (litNeg uLit) |>.mp hmem with ⟨_, hl⟩ | ⟨hne, _⟩
       · rcases hu_sub (litNeg uLit) hl with heq | ⟨hk, _⟩
         · cases uLit with | mk _ s => cases s <;> cases heq
         { exact hkl_ne (litNeg uLit) hk (by simp [litNeg]) }
       { exact hne (by cases uLit with | mk _ s => cases s <;> rfl) }
     have hnt1 : isTautology out1 = false := iTautF.mpr fun z hz hnz =>
       iTautF.mp hnt z (hout1_sub z hz) (hout1_sub (litNeg z) hnz)
     have hnd1 : out1.Nodup := (by dsimp only [out1]; split_ifs <;> exact nodup_mprResolve _ _ _)
     have hkeep1 : ∀ kl, keep = some kl → kl ∈ out1 := fun kl hkl =>
       ((exSwap uLit.sign).mp hres1).2.2 kl |>.mpr (Or.inr ⟨fun heq => hkl_ne kl hkl (by rw [heq]), hkeep kl hkl⟩)
     have hcur1 : ∀ lt ∈ cur, lt ∈ out1 ∨ lt = litNeg uLit := fun lt hlt => by
       by_cases hne : lt = litNeg uLit; exact Or.inr hne
       exact Or.inl (((exSwap uLit.sign).mp hres1).2.2 lt |>.mpr (Or.inr ⟨by
         cases uLit; simpa [litNeg] using hne, hlt⟩))
     have hord1 : ∀ lt ∈ uC, lt.var ≠ uLit.var → (π.toFun lt.var).val < (π.toFun uLit.var).val :=
       fun lt hlt hne => (hu_sub lt hlt).elim (fun h => absurd (congrArg Lit.var h) hne) (fun h => h.2)
     obtain ⟨hl1, hv1, hg1, hm1⟩ := pLrnD π cnf prev hu0.1 hcur hnt_uC hnt hnt1 hnd1 hres1 hord1
     set step1 := pDPr π (fTgt out1 uLit.var uLit.sign) prev.length n (Nat.le_refl n) ++
       [.learnClause uIdx curIdx (prev.length + n) uLit.var uLit.sign out1]
     set prev1 := piP0Exec prev step1
     obtain ⟨ss2, hl2, hv2, oIdx, out2, ho2, hnt2, hnd2, hkeep2, hsub2, hcov2, hno2, hm2⟩ := pStLp π cnf keep uPred
       hu_spec us prev1 (prev.length + n + 1) out1 hg1 hnt1 hnd1 hkeep1 fun x hx =>
       ⟨pPref prev _ (hunits x (mCons _ hx)).1, (hunits x (mCons _ hx)).2⟩
     refine ⟨step1 ++ ss2, (by simp only [lLenA, lLenC, Nat.succ_mul]; omega),
       (by rw [pvApp]; exact (bAnd _ _).mpr ⟨hv1, hv2⟩),
       oIdx, out2, by simpa [optAt, prev1, peApp] using ho2, hnt2, hnd2, hkeep2,
       fun lt hlt => hout1_sub lt (hsub2 lt hlt), fun lt hlt => ?_, fun x hx => ?_, fun U huU hcU => ?_⟩
     · rcases hcur1 lt hlt with ho | rfl
       { rcases hcov2 lt ho with h2 | ⟨x, hx, rfl⟩; exact Or.inl h2; exact Or.inr ⟨x, mCons _ hx, rfl⟩ }
       { exact Or.inr ⟨(uIdx, uC, uLit), mSelf, rfl⟩ }
     { rcases lMemC.mp hx with rfl | hx'; { exact fun hbad => hnot_out1 (hsub2 _ hbad) }; { exact hno2 x hx' } }
     · rw [pmApp]; refine (bAnd _ _).mpr ⟨hm1 U (huU _ mSelf)
         (fun lt hlt => hcU lt (hout1_sub lt hlt)), hm2 U (fun x hx => huU x (mCons _ hx))
         (fun lt hlt => hcU lt (hout1_sub lt hlt))⟩
   · have hnot_cur : litNeg uLit ∉ cur := fun hm => absurd (mbIff.mpr hm) hneg
     obtain ⟨ss2, hl2, hv2, oIdx, out2, ho2, hnt2, hnd2, hkeep2, hsub2, hcov2, hno2, hm2⟩ := pStLp π cnf keep uPred
       hu_spec us prev curIdx cur hcur hnt hnd hkeep fun x hx => hunits x (mCons _ hx)
     refine ⟨ss2, nLeT hl2 (by simp only [lLenC, Nat.succ_mul]; omega), hv2, oIdx, out2, ho2,
       hnt2, hnd2, hkeep2, hsub2, fun lt hlt => (hcov2 lt hlt).imp id fun ⟨x, hx, he⟩ =>
         ⟨x, mCons _ hx, he⟩,
       fun x hx => (lMemC.mp hx).elim (fun he => he ▸ fun hm => hnot_cur (hsub2 _ hm)) (hno2 x),
       fun U huU hcU => hm2 U (fun x hx => huU x (mCons _ hx)) hcU⟩
private theorem hlUnit {n : Nat} {π : VarOrder n} {cut : Nat} {x1Opt : Option (Fin n)} {c0 cLift : Clause n}
   {t0 tLift : List (TrailEntry n)} {l : Lit n} (hx1 : ∀ x₁, x1Opt = some x₁ → (π.toFun x₁).val < cut)
   (hc0_cut : ∀ lt ∈ c0, cut ≤ (π.toFun lt.var).val) (hl_cut : cut ≤ (π.toFun l.var).val)
   (hlift : HLift x1Opt c0 cLift) (htlift : TLift π cut x1Opt t0 tLift)
   (hunit : clauseIsUnitUnder c0 (trailAssign t0) l = true) : clauseIsUnitUnder cLift (trailAssign tLift) l = true
   := by
 obtain ⟨hl_mem, hl_none, hall⟩ := clauseIsUnitUnder_iff.mp hunit
 refine clauseIsUnitUnder_iff.mpr ⟨?_, by rw [htlift.2.2.1 l.var hl_cut]; exact hl_none, fun lt hlt => ?_⟩
 · cases x1Opt with
   | none => exact (hlift l).mpr hl_mem | some _ => exact hlift.1 l hl_mem
 · cases x1Opt with
   | none =>
    have hm0 := (hlift lt).mp hlt; rcases hall lt hm0 with rfl | hf; exact Or.inl rfl
    right; rw [Lit.falsifiedBy, htlift.2.2.1 lt.var (hc0_cut lt hm0)]; exact hf
   | some x₁ =>
    rcases hlift.2 lt hlt with hm0 | rfl
    · rcases hall lt hm0 with rfl | hf; exact Or.inl rfl
      right; rw [Lit.falsifiedBy, htlift.2.2.1 lt.var (hc0_cut lt hm0)]; exact hf
    { right; rw [Lit.falsifiedBy, htlift.2.2.2.1 x₁ (hx1 x₁ rfl)]; rfl }
private theorem hlExRes {n : Nat} : ∀ (x1Opt : Option (Fin n)) {cL cR cLLift cRLift out : Clause n} {piv : Fin n}
  {a : Bool}, (∀ x₁, x1Opt = some x₁ → piv ≠ x₁) → (∀ x₁, x1Opt = some x₁ → ∀ lt ∈ out, lt.var ≠ x₁) → HLift x1Opt
  cL cLLift → HLift x1Opt cR cRLift → (if a then exactResValid cL cR piv out else exactResValid cR cL piv out) =
  true → let outLift := match x1Opt with
   | none => out
   | some x₁ => if memBool ⟨x₁, true⟩ cLLift || memBool ⟨x₁, true⟩ cRLift then out ++ [⟨x₁, true⟩] else out
  (if a then exactResValid cLLift cRLift piv outLift else exactResValid cRLift cLLift piv outLift) = true
 | none, cL, cR, cLLift, cRLift, out, piv, a, _, _, hL, hR, hres => by
   dsimp only [HLift] at hL hR; obtain ⟨hpL, hpR, hiff⟩ := (exSwap a).mp hres
   exact (exSwap a).mpr ⟨(hL _).mpr hpL, (hR _).mpr hpR, fun lt => by simp [hL lt, hR lt, hiff lt]⟩
 | some x₁, cL, cR, cLLift, cRLift, out, piv, a, hpiv_ne, hout_ne, hL, hR, hres => by
   dsimp only [HLift] at hL hR; obtain ⟨hpL, hpR, hiff⟩ := (exSwap a).mp hres
   refine (exSwap a).mpr ⟨hL.1 _ hpL, hR.1 _ hpR, fun lt => ?_⟩; dsimp only; by_cases heq : lt = ⟨x₁, true⟩
   · subst heq; have hnep := hpiv_ne x₁ rfl
     have h1 : (⟨x₁, true⟩ : Lit n) ≠ ⟨piv, a⟩ := fun h => hnep (congrArg Lit.var h).symm
     have h2 : (⟨x₁, true⟩ : Lit n) ≠ ⟨piv, !a⟩ := fun h => hnep (congrArg Lit.var h).symm
     have hno : (⟨x₁, true⟩ : Lit n) ∉ out := fun hm => hout_ne x₁ rfl _ hm rfl; split_ifs with hb
     · rw [lMemA, lMemS]; refine ⟨fun _ => ?_, fun _ => Or.inr rfl⟩
       rcases (bOr _ _).mp hb with hm1 | hm2; { exact Or.inl ⟨h1, mbIff.mp hm1⟩ }; { exact Or.inr ⟨h2, mbIff.mp hm2⟩ }
     · have hbf := (Bool.or_eq_false_iff).mp (bEqF.mpr hb)
       refine ⟨fun hm => absurd hm hno, ?_⟩; rintro (⟨_, hm⟩ | ⟨_, hm⟩)
       { have := mbIff.mpr hm; rw [this] at hbf; cases hbf.1 }
       { have := mbIff.mpr hm; rw [this] at hbf; cases hbf.2 }
   · have hne_mem : lt ∉ [⟨x₁, true⟩] := (by simp [heq])
     have hmL : lt ∈ cLLift ↔ lt ∈ cL := ⟨fun h => (hL.2 lt h).resolve_right heq, fun h => hL.1 lt h⟩
     have hmR : lt ∈ cRLift ↔ lt ∈ cR := ⟨fun h => (hR.2 lt h).resolve_right heq, fun h => hR.1 lt h⟩
     split_ifs <;> simp [hne_mem, hmL, hmR, hiff lt]
private theorem tlCons {n : Nat} {π : VarOrder n} {cut : Nat} {x1Opt : Option (Fin n)}
  (hx1 : ∀ x₁, x1Opt = some x₁ → (π.toFun x₁).val < cut) {t0 tLift : List (TrailEntry n)} {l0 : Lit n}
  {lv0 lvL : Nat} {r0 rL : Option Nat} (htlift : TLift π cut x1Opt t0 tLift) (hl_cut : cut ≤ (π.toFun l0.var).val)
  (hunass : trailHasVar tLift l0.var = false) : TLift π cut x1Opt (⟨l0, lv0, r0⟩ :: t0) (⟨l0, lvL, rL⟩ :: tLift) := by
 refine ⟨by simp only [trailDistinctVars, bAnd, bNeT]; exact ⟨hunass, htlift.1⟩,
  fun u => by
   rw [show trailHasVar (⟨l0, lvL, rL⟩ :: tLift) u = (decide (l0.var = u) || trailHasVar tLift u) from rfl,
     show trailHasVar (⟨l0, lv0, r0⟩ :: t0) u = (decide (l0.var = u) || trailHasVar t0 u) from rfl,
     bOr, bOr, dEqT, htlift.2.1 u]; tauto,
  fun u hu => by
   by_cases huv : u = l0.var; { subst huv; simp [trailAssign, assignSet_self] }
   · rw [show trailAssign (⟨l0, lvL, rL⟩ :: tLift) u = assignSet (trailAssign tLift) l0.var l0.sign u from rfl,
      show trailAssign (⟨l0, lv0, r0⟩ :: t0) u = assignSet (trailAssign t0) l0.var l0.sign u from rfl,
      assignSet_ne _ huv, assignSet_ne _ huv]; exact htlift.2.2.1 u hu,
  fun u hu => by
   have huv : u ≠ l0.var := fun heq => by rw [heq] at hu; omega
   rw [show trailAssign (⟨l0, lvL, rL⟩ :: tLift) u = assignSet (trailAssign tLift) l0.var l0.sign u from rfl,
     assignSet_ne _ huv]; exact htlift.2.2.2.1 u hu,
  fun c0 piv a hc0 hpiv ht_p cLift hclift => by
   dsimp only [trailHasPivotBefore] at ht_p ⊢
   by_cases hvp : l0.var = piv
   · subst hvp; simp only [beq_self_eq_true, ↓reduceIte, bAnd, lAll, bOr, dEqT] at ht_p ⊢
     refine ⟨ht_p.1, fun lt hlt => ?_⟩; cases x1Opt with
     | none =>
       rcases ht_p.2 lt ((hclift lt).mp hlt) with h1 | h2; { exact Or.inl h1 }
       { exact Or.inr ((htlift.2.1 lt.var).mpr (Or.inl h2)) }
     | some x₁ =>
       rcases hclift.2 lt hlt with h0 | rfl
       · rcases ht_p.2 lt h0 with h1 | h2
         { exact Or.inl h1 }; { exact Or.inr ((htlift.2.1 lt.var).mpr (Or.inl h2)) }
       { right; exact (htlift.2.1 x₁).mpr (Or.inr (hx1 x₁ rfl)) }
   · have hne : (l0.var == piv) = false := bFNe hvp; simp only [hne, bFI, ↓reduceIte] at ht_p ⊢
     exact htlift.2.2.2.2 c0 piv a hc0 hpiv ht_p cLift hclift⟩
private theorem p0AppC {α : Type} (xs : List α) (x : α) {i : Nat} {y : α} (h : optAt (xs ++ [x]) i = some y) :
   (i < xs.length ∧ optAt xs i = some y) ∨ (i = xs.length ∧ x = y) := by
 dsimp only [optAt] at h ⊢
 by_cases hlt : i < xs.length; { left; rw [gAppL hlt] at h; exact ⟨hlt, h⟩ }
 · right; have hle := (gSome.mp h).1; simp only [lLenA, lLenS] at hle
   have heq : i = xs.length := (by omega); subst heq; rw [gHere] at h; exact ⟨rfl, oInj h⟩
private abbrev LClM {n : Nat} (x1Opt : Option (Fin n)) (cut : Nat) (π : VarOrder n) (prev0 prev : List (PiP0Line n))
  (idxMap : Nat → Nat) : Prop :=
 ∀ (i : Nat) c0, optAt prev0 i = some (Sum.inl c0) → ∃ cLift, optAt prev (idxMap i) = some (Sum.inl cLift) ∧
  HLift x1Opt c0 cLift ∧ isTautology cLift = false ∧ cLift.Nodup ∧ (∀ lt ∈ c0, cut ≤ (π.toFun lt.var).val)
private abbrev LTrM {n : Nat} (π : VarOrder n) (cut : Nat) (x1Opt : Option (Fin n)) (prev0 prev : List (PiP0Line n))
  (idxMap : Nat → Nat) : Prop :=
 ∀ (i : Nat) t0, optAt prev0 i = some (Sum.inr t0) → ∃ tLift, optAt prev (idxMap i) = some (Sum.inr tLift) ∧
  TLift π cut x1Opt t0 tLift
private theorem leAppT {n : Nat} {π : VarOrder n} {cut : Nat} {x1Opt : Option (Fin n)}
   {prev0 prev : List (PiP0Line n)} {idxMap : Nat → Nat} {t0 tLift : List (TrailEntry n)}
   (hcl : LClM x1Opt cut π prev0 prev idxMap) (htr : LTrM π cut x1Opt prev0 prev idxMap)
   (htl : TLift π cut x1Opt t0 tLift) : let idxMap' := fun k => if k = prev0.length then prev.length else idxMap k
   LClM x1Opt cut π (prev0 ++ [Sum.inr t0]) (prev ++ [Sum.inr tLift]) idxMap' ∧
   LTrM π cut x1Opt (prev0 ++ [Sum.inr t0]) (prev ++ [Sum.inr tLift]) idxMap' := by
 intro idxMap'; constructor
 · intro i c0 hi; rcases p0AppC prev0 _ hi with ⟨hlt, hi0⟩ | ⟨_, hbad⟩
   · obtain ⟨cL, hg, rest⟩ := hcl i c0 hi0
     exact ⟨cL, by simp only [idxMap', imNe (nNeLt hlt)]; exact gAppLS _ hg, rest⟩
   { cases hbad }
 · intro i t' hi; rcases p0AppC prev0 _ hi with ⟨hlt, hi0⟩ | ⟨rfl, hteq⟩
   · obtain ⟨tL, hg, htL⟩ := htr i t' hi0
     exact ⟨tL, by simp only [idxMap', imNe (nNeLt hlt)]; exact gAppLS _ hg, htL⟩
   · injection hteq with ht'; subst ht'; refine ⟨tLift, ?_, htl⟩
     simp only [idxMap', imEq rfl, optAt]; rw [gAppR (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
private theorem leSetC {n : Nat} {π : VarOrder n} {cut : Nat} {x1Opt : Option (Fin n)}
   {prev0 prev : List (PiP0Line n)} {idxMap : Nat → Nat} {c cL : Clause n} {iL : Nat}
   (hcl : LClM x1Opt cut π prev0 prev idxMap) (htr : LTrM π cut x1Opt prev0 prev idxMap)
   (hg : optAt prev iL = some (Sum.inl cL)) (hl : HLift x1Opt c cL) (hnt : isTautology cL = false) (hnd : cL.Nodup)
   (hc : ∀ lt ∈ c, cut ≤ (π.toFun lt.var).val) : let idxMap' := fun k => if k = prev0.length then iL else idxMap k
   LClM x1Opt cut π (prev0 ++ [Sum.inl c]) prev idxMap' ∧
   LTrM π cut x1Opt (prev0 ++ [Sum.inl c]) prev idxMap' := by
 intro idxMap'; refine ⟨fun i c0 hi => ?_, fun i t0 hi => ?_⟩
 · rcases p0AppC prev0 _ hi with ⟨hlt, hi0⟩ | ⟨rfl, hceq⟩
   { simpa only [idxMap', imNe (nNeLt hlt)] using hcl i c0 hi0 }
   { injection hceq with hc0; subst hc0; simpa only [idxMap', imEq rfl] using ⟨cL, hg, hl, hnt, hnd, hc⟩ }
 · rcases p0AppC prev0 _ hi with ⟨hlt, hi0⟩ | ⟨_, hbad⟩
   { simpa only [idxMap', imNe (nNeLt hlt)] using htr i t0 hi0 }; { cases hbad }
private theorem leSetT {n : Nat} {π : VarOrder n} {cut : Nat} {x1Opt : Option (Fin n)}
   {prev0 prev : List (PiP0Line n)} {idxMap : Nat → Nat} {t tL : List (TrailEntry n)} {iL : Nat}
   (hcl : LClM x1Opt cut π prev0 prev idxMap) (htr : LTrM π cut x1Opt prev0 prev idxMap)
   (hg : optAt prev iL = some (Sum.inr tL)) (htl : TLift π cut x1Opt t tL) :
   let idxMap' := fun k => if k = prev0.length then iL else idxMap k;
   LClM x1Opt cut π (prev0 ++ [Sum.inr t]) prev idxMap' ∧
   LTrM π cut x1Opt (prev0 ++ [Sum.inr t]) prev idxMap' := by
 intro idxMap'; refine ⟨fun i c0 hi => ?_, fun i t0 hi => ?_⟩
 · rcases p0AppC prev0 _ hi with ⟨hlt, hi0⟩ | ⟨_, hbad⟩
   { simpa only [idxMap', imNe (nNeLt hlt)] using hcl i c0 hi0 }; { cases hbad }
 · rcases p0AppC prev0 _ hi with ⟨hlt, hi0⟩ | ⟨rfl, hteq⟩
   { simpa only [idxMap', imNe (nNeLt hlt)] using htr i t0 hi0 }
   { injection hteq with ht'; subst ht'; simpa only [idxMap', imEq rfl] using ⟨tL, hg, htl⟩ }
private theorem leAppC {n : Nat} {π : VarOrder n} {cut : Nat} {x1Opt : Option (Fin n)}
   {prev0 prev : List (PiP0Line n)} {idxMap : Nat → Nat} {c cL : Clause n} (hcl : LClM x1Opt cut π prev0 prev idxMap)
   (htr : LTrM π cut x1Opt prev0 prev idxMap) (hl : HLift x1Opt c cL) (hnt : isTautology cL = false) (hnd : cL.Nodup)
   (hc : ∀ lt ∈ c, cut ≤ (π.toFun lt.var).val) :
   let idxMap' := fun k => if k = prev0.length then prev.length else idxMap k;
   LClM x1Opt cut π (prev0 ++ [Sum.inl c]) (prev ++ [Sum.inl cL]) idxMap' ∧
   LTrM π cut x1Opt (prev0 ++ [Sum.inl c]) (prev ++ [Sum.inl cL]) idxMap' := by
 intro idxMap'; refine ⟨fun i cA hi => ?_, fun i t' hi => ?_⟩
 · rcases p0AppC prev0 _ hi with ⟨hlt, hi0⟩ | ⟨rfl, hceq⟩
   · obtain ⟨cL', hg, hl'⟩ := hcl i cA hi0
     exact ⟨cL', by simp only [idxMap', imNe (nNeLt hlt)]; exact gAppLS _ hg, hl'⟩
   · injection hceq with hcA; subst hcA
     refine ⟨cL, ?_, hl, hnt, hnd, hc⟩; simp only [idxMap', imEq rfl, optAt]; rw [gHere]
 · rcases p0AppC prev0 _ hi with ⟨hlt, hi0⟩ | ⟨_, hbad⟩
   · obtain ⟨tL, hg, htL⟩ := htr i t' hi0
     exact ⟨tL, by simp only [idxMap', imNe (nNeLt hlt)]; exact gAppLS _ hg, htL⟩
   { cases hbad }
private theorem pSpAxA {n : Nat} {x1Opt : Option (Fin n)} {cut : Nat} {π : VarOrder n} {cnf0 : CNF n}
  {prev : List (PiP0Line n)} (ln : PiP0Line n) (hax : ∀ c, cnf0.any (fun ax => clauseSetEq c ax) = true →
  isTautology c = false → c.Nodup → (∀ lt ∈ c, cut ≤ (π.toFun lt.var).val) → ∃ i : Nat, ∃ cLift : Clause n, optAt
  prev i = some (Sum.inl cLift) ∧ HLift x1Opt c cLift ∧ isTautology cLift = false ∧ cLift.Nodup) : ∀ c, cnf0.any
  (fun ax => clauseSetEq c ax) = true → isTautology c = false → c.Nodup → (∀ lt ∈ c, cut ≤ (π.toFun lt.var).val) → ∃
  i : Nat, ∃ cLift : Clause n, optAt (prev ++ [ln]) i = some (Sum.inl cLift) ∧ HLift x1Opt c cLift ∧ isTautology
  cLift = false ∧ cLift.Nodup := fun c0 ha hb hc hd =>
 let ⟨i, cL, hg, hl⟩ := hax c0 ha hb hc hd; ⟨i, cL, gAppLS _ hg, hl⟩
private theorem uaPr {n : Nat} {cnf : CNF n} : ∀ (prev : List (Clause n)) (steps : List (ResStep n)), resStepsValid
  cnf prev steps = true → ∀ c ∈ usedAxioms steps, isTautology c = false ∧ c.Nodup ∧ cnf.any
  (fun ax => clauseSetEq c ax) = true
 | _, [], _, _, hc => (by simp [usedAxioms] at hc)
 | prev, s :: ss, hv, c, hc => by
   simp only [resStepsValid, bAnd] at hv; rcases lMemC.mp (mUA.mp hc) with rfl | h2
   { simp only [ResStep.isValid, bAnd, bNeT] at hv; exact ⟨hv.1.1.1, of_decide_eq_true hv.1.1.2, hv.1.2⟩ }
   { exact uaPr (prev ++ [s.clause]) ss hv.2 c (mUA.mpr h2) }
private def tUAP {n : Nat} {cnf : CNF n} (R : ConnectedResProof cnf) : ConnectedResProof (usedAxioms R.steps) where
 steps := R.steps
 valid := by
  suffices h : ∀ (prev : List (Clause n)) (steps : List (ResStep n)), resStepsValid cnf prev steps = true →
    (∀ c ∈ usedAxioms steps, c ∈ usedAxioms R.steps) → resStepsValid (usedAxioms R.steps) prev steps = true from
   h [] R.steps R.valid (fun _ hc => hc)
  intro prev steps hv hsub; induction steps generalizing prev with
  | nil => rfl
  | cons s ss ih =>
    simp only [resStepsValid, bAnd] at hv ⊢
    refine ⟨?_, ih (prev ++ [s.clause]) hv.2 fun c hc => hsub c (by simp only [mUA] at hc ⊢; exact mCons _ hc)⟩
    cases s with
    | axiomClause c =>
     simp only [ResStep.isValid, bAnd] at hv ⊢; exact ⟨hv.1.1, lAny.mpr ⟨c, hsub c (mUA.mpr mSelf), csRefl c⟩⟩
    | resolve _ _ _ _ => exact hv.1
 nonempty := R.nonempty
 last_nil := R.last_nil
 connected := R.connected
private theorem pRAx {n : Nat} (l : Lit n) {src : CNF n} {P : ConnectedResProof (restrictCNF l src)} {ax : Clause n}
   (hax : ax ∈ usedAxioms P.steps) : ∃ orig ∈ src, l ∉ orig ∧ clauseSetEq ax (orig.filter (fun lt => lt != litNeg l))
   = true := by
 have hax_p := uaPr [] P.steps P.valid ax hax; obtain ⟨rc, hrc_m, hceq_rc⟩ := lAny.mp hax_p.2.2
 dsimp only [restrictCNF] at hrc_m; obtain ⟨orig, horig, hrc_eq⟩ := lMemFM.mp hrc_m
 by_cases hsat : memBool l orig = true; { simp only [restrictClause, hsat, ↓reduceIte] at hrc_eq; cases hrc_eq }
 · have hsf := bEqF.mpr hsat
   simp only [restrictClause, hsf, bFI, ↓reduceIte, Option.some.injEq] at hrc_eq; subst hrc_eq
   exact ⟨orig, horig, fun h => absurd (mbIff.mpr h) hsat, hceq_rc⟩
private theorem clVarsNd {n : Nat} : ∀ {c : Clause n}, isTautology c = false → c.Nodup → (c.map Lit.var).Nodup
 | [], _, _ => List.nodup_nil
 | lt :: lts, hnt, hnd => by
  have hnd_s := lNdC.mp hnd; have hnt_t : isTautology lts = false := iTautF.mpr fun z h1 h2 =>
   iTautF.mp hnt z (mCons _ h1) (mCons _ h2)
  refine lNdC.mpr ⟨fun hm => ?_, clVarsNd hnt_t hnd_s.2⟩; rcases lMemM.mp hm with ⟨lt', hlt', hvar⟩
  rcases lt with ⟨v, (_ | _)⟩ <;> rcases lt' with ⟨v', (_ | _)⟩ <;> dsimp only at hvar <;> subst hvar
  { exact hnd_s.1 hlt' }; { exact iTautF.mp hnt ⟨v', true⟩ (mCons _ hlt') mSelf }
  { exact iTautF.mp hnt ⟨v', true⟩ mSelf (mCons _ hlt') }; { exact hnd_s.1 hlt' }
private theorem cLenNd {n : Nat} {c : Clause n} (hnt : isTautology c = false) (hnd : c.Nodup) : c.length ≤ n := by
 have hle := nodup_length_le_of_subset _ (List.finRange n) (clVarsNd hnt hnd) (fun v _ => List.mem_finRange v)
 simpa [List.length_map, List.length_finRange] using hle
private theorem rcLL {n : Nat} : ∀ ls : List (ResStep n), resCount ls ≤ ls.length
 | [] => Nat.le_refl 0 | .axiomClause _ :: ss => Nat.le_succ_of_le (rcLL ss)
 | .resolve _ _ _ _ :: ss => by change 1 + resCount ss ≤ ss.length + 1; have := rcLL ss; omega
private abbrev pSpOutLift {n : Nat} (cLL cRL out : Clause n) : Option (Fin n) → Clause n
 | none => out
 | some x₁ => if memBool (⟨x₁, true⟩ : Lit n) cLL || memBool (⟨x₁, true⟩ : Lit n) cRL
   then out ++ [⟨x₁, true⟩] else out
private theorem pSpO {n : Nat} {x1Opt : Option (Fin n)} {cut : Nat} {π : VarOrder n}
  (hx1 : ∀ x₁, x1Opt = some x₁ → (π.toFun x₁).val < cut) {cL cR cLL cRL out : Clause n} {piv : Fin n} {a : Bool}
  (hnt : isTautology out = false) (hnd : out.Nodup) (hout_cut : ∀ lt ∈ out, cut ≤ (π.toFun lt.var).val)
  (hpiv_cut : cut ≤ (π.toFun piv).val) (hclL : HLift x1Opt cL cLL) (hclR : HLift x1Opt cR cRL)
  (hres : (if a then exactResValid cL cR piv out else exactResValid cR cL piv out) = true) :
  HLift x1Opt out (pSpOutLift cLL cRL out x1Opt) ∧ isTautology (pSpOutLift cLL cRL out x1Opt) = false ∧
  (pSpOutLift cLL cRL out x1Opt).Nodup ∧
  (if a then exactResValid cLL cRL piv (pSpOutLift cLL cRL out x1Opt)
    else exactResValid cRL cLL piv (pSpOutLift cLL cRL out x1Opt)) = true := by
 have hl : HLift x1Opt out (pSpOutLift cLL cRL out x1Opt) := by
  cases hx : x1Opt with
  | none => subst hx; exact fun _ => Iff.rfl
  | some x₁ =>
    subst hx; dsimp only [HLift, pSpOutLift]; split_ifs
    · exact ⟨fun _ h => lMemAL _ h, fun _ h => by simpa only [lMemA, lMemS] using h⟩
    · exact ⟨fun _ h => h, fun _ h => Or.inl h⟩
 have hntL : isTautology (pSpOutLift cLL cRL out x1Opt) = false := by
  cases hx : x1Opt with
  | none => subst hx; exact hnt
  | some x₁ =>
    subst hx; dsimp only [pSpOutLift]; split_ifs
    · refine iTautF.mpr fun z hz hnz => ?_
      simp only [lMemA, lMemS] at hz hnz; rcases hz with hz1 | hz2 <;> rcases hnz with hnz1 | hnz2
      { exact iTautF.mp hnt z hz1 hnz1 }
      · have hzc := hout_cut z hz1; have hzx : z.var = x₁ := (by rw [← litNeg_var z, hnz2])
        rw [hzx] at hzc; have := hx1 x₁ rfl; omega
      · have hnc := hout_cut (litNeg z) hnz1; rw [litNeg_var, hz2] at hnc; dsimp only at hnc
        have := hx1 x₁ rfl; omega
      { rw [hz2] at hnz2; cases hnz2 }
    { exact hnt }
 have hndL : (pSpOutLift cLL cRL out x1Opt).Nodup := by
  cases hx : x1Opt with
  | none => subst hx; exact hnd
  | some x₁ =>
    subst hx; dsimp only [pSpOutLift]; split_ifs
    · refine List.nodup_append.mpr ⟨hnd, lNdS _, fun lt hlt y hy heq => ?_⟩
      rw [lMemS.mp hy] at heq; subst heq; have hltc := hout_cut _ hlt; dsimp only at hltc; have := hx1 x₁ rfl; omega
    { exact hnd }
 have hrL := hlExRes x1Opt (fun x₁ hx heq => by have := hx1 x₁ hx; rw [← heq] at this; omega)
  (fun x₁ hx lt hlt heq => by have hltc := hout_cut lt hlt; have := hx1 x₁ hx; rw [heq] at hltc; omega) hclL hclR hres
 refine ⟨hl, hntL, hndL, ?_⟩
 cases hx : x1Opt with
 | none => subst hx; exact hrL
 | some x₁ => subst hx; exact hrL
private theorem pSpR {n : Nat} (π : VarOrder n) (cnf0 cnf : CNF n) (x1Opt : Option (Fin n)) (cut : Nat)
  (hx1 : ∀ x₁, x1Opt = some x₁ → (π.toFun x₁).val < cut) (tau0Idx : Nat) (tau0 : List (TrailEntry n)) : ∀
  (ss : List (PiP0Step n)) (prev0 prev : List (PiP0Line n)) (idxMap : Nat → Nat), piP0StepsValid π cnf0 prev0 ss =
  true → piP0StepsCutAbove π cut ss = true → optAt prev tau0Idx = some (Sum.inr tau0) → trailDistinctVars tau0 =
  true → (∀ u : Fin n, trailHasVar tau0 u = true ↔ (π.toFun u).val < cut) →
  (∀ u : Fin n, (π.toFun u).val < cut → trailAssign tau0 u = some false) → (∀ c, cnf0.any
  (fun ax => clauseSetEq c ax) = true → isTautology c = false → c.Nodup → (∀ lt ∈ c, cut ≤ (π.toFun lt.var).val) → ∃
  i : Nat, ∃ cLift : Clause n, optAt prev i = some (Sum.inl cLift) ∧ HLift x1Opt c cLift ∧ isTautology cLift = false
  ∧ cLift.Nodup) → LClM x1Opt cut π prev0 prev idxMap → LTrM π cut x1Opt prev0 prev idxMap → ∃ ss' : List
  (PiP0Step n), ss'.length ≤ ss.length ∧ piP0StepsValid π cnf prev ss' = true ∧ (∀ U : Fin n → Bool,
  (∀ x₁, x1Opt = some x₁ → U x₁ = true) → piP0StepsVarMask U ss = true → piP0StepsVarMask U ss' = true) ∧ (∀
  (i : Nat) c0, optAt (piP0Exec prev0 ss) i = some (Sum.inl c0) → ∃ j : Nat, ∃ cLift : Clause n, optAt
  (piP0Exec prev ss') j = some (Sum.inl cLift) ∧ HLift x1Opt c0 cLift ∧ isTautology cLift = false ∧ cLift.Nodup)
 | [], prev0, prev, idxMap, _, _, _, _, _, _, _, hcl, _ =>
   ⟨[], Nat.zero_le _, rfl, (fun _ _ _ => rfl), fun i c0 hi =>
    let ⟨cLift, hg, hl, hnt, hnd, _⟩ := hcl i c0 hi; ⟨idxMap i, cLift, hg, hl, hnt, hnd⟩⟩
 | s :: ss, prev0, prev, idxMap, hv, hcut, htau, htau_d, htau_h, htau_a, hax, hcl, htr => by
   simp only [piP0StepsValid, bAnd] at hv; have hs_v := hv.1; have hcut_split : (match s with
     | .axiomClause c => c.all (fun lt => decide (cut ≤ (π.toFun lt.var).val))
     | .emptyTrail | .decideTrail _ _ _ => true | .unitPropTrail _ _ l => decide (cut ≤ (π.toFun l.var).val)
     | .learnClause _ _ _ piv _ out => decide (cut ≤ (π.toFun piv).val) &&
         out.all (fun lt => decide (cut ≤ (π.toFun lt.var).val))) = true ∧
     piP0StepsCutAbove π cut ss = true := by
    cases s <;> dsimp only [piP0StepsCutAbove] at hcut <;>
     (try exact ⟨rfl, hcut⟩) <;> exact (bAnd _ _).mp hcut
   cases s with
   | axiomClause c =>
     simp only [PiP0Step.isValid, bAnd, bNeT, dEqT] at hs_v
     have hccut : ∀ lt ∈ c, cut ≤ (π.toFun lt.var).val := fun lt hlt =>
       dEqT.mp (lAll.mp hcut_split.1 lt hlt)
     obtain ⟨iLift, cLift, hgLift, hlLift, hntLift, hndLift⟩ := hax c hs_v.2 hs_v.1.1 hs_v.1.2 hccut
     obtain ⟨hcl', htr'⟩ := leSetC hcl htr hgLift hlLift hntLift hndLift hccut
     obtain ⟨ss', hsl, hv', hm', hcov⟩ := pSpR π cnf0 cnf x1Opt cut hx1 tau0Idx tau0
       ss (prev0 ++ [Sum.inl c]) prev _ hv.2 hcut_split.2 htau htau_d htau_h htau_a hax hcl' htr'
     refine ⟨ss', nLeT hsl (Nat.le_succ _), hv', fun U hUx hmU => ?_, by
       simpa only [piP0Exec, PiP0Step.line] using hcov⟩
     dsimp only [piP0StepsVarMask] at hmU; exact hm' U hUx ((bAnd _ _).mp hmU).2
   | emptyTrail =>
     have htlift0 : TLift π cut x1Opt [] tau0 := ⟨htau_d, fun u => (htau_h u).trans
       (or_iff_right (fun h => by cases h)).symm,
       fun u hu => by
         have hf : trailHasVar tau0 u = false := by
           cases hv : trailHasVar tau0 u; rfl; exact absurd ((htau_h u).mp hv) (by omega)
         exact taNone hf,
       htau_a, fun _ _ _ _ _ hpiv => by simp [trailHasPivotBefore] at hpiv⟩
     obtain ⟨hcl', htr'⟩ := leSetT hcl htr htau htlift0
     obtain ⟨ss', hsl, hv', hm', hcov⟩ := pSpR π cnf0 cnf x1Opt cut hx1 tau0Idx tau0
       ss (prev0 ++ [Sum.inr []]) prev _ hv.2 hcut_split.2 htau htau_d htau_h htau_a hax hcl' htr'
     exact ⟨ss', nLeT hsl (Nat.le_succ _), hv', fun U hUx hmU => hm' U hUx hmU, by
       simpa only [piP0Exec, PiP0Step.line] using hcov⟩
   | decideTrail tIdx v b =>
     dsimp only [PiP0Step.isValid] at hs_v
     rcases hT0 : prev0[tIdx]? with _ | (_ | t0) <;> first | (simp [hT0] at hs_v; done) | skip
     obtain ⟨tLift, hgT, htlift⟩ := htr tIdx t0 hT0; by_cases hlt_cut : (π.toFun v).val < cut
     · have htlift' : TLift π cut x1Opt (⟨⟨v, b⟩, currentLevel t0 + 1, none⟩ :: t0) tLift :=
         ⟨htlift.1, fun u => by
           rw [show trailHasVar (⟨⟨v, b⟩, currentLevel t0 + 1, none⟩ :: t0) u =
               (decide (v = u) || trailHasVar t0 u) from rfl, bOr, dEqT, htlift.2.1 u]
           exact ⟨fun h => h.elim (fun h1 => Or.inl (Or.inr h1)) Or.inr,
             fun h => h.elim (fun h1 => h1.elim (fun he => Or.inr (he ▸ hlt_cut)) Or.inl) Or.inr⟩,
          fun u hu => by
            have hne : u ≠ v := fun heq => by rw [heq] at hu; omega
            rw [show trailAssign (⟨⟨v, b⟩, currentLevel t0 + 1, none⟩ :: t0) u =
              assignSet (trailAssign t0) v b u from rfl, assignSet_ne _ hne]; exact htlift.2.2.1 u hu,
          htlift.2.2.2.1,
          fun c0 piv a hc0 hpiv ht_p cLift hclift => by
            have hne_p : v ≠ piv := fun heq => by rw [heq] at hlt_cut; omega
            dsimp only [trailHasPivotBefore] at ht_p; rw [bFNe hne_p] at ht_p; simp only [bFI, ↓reduceIte] at ht_p
            exact htlift.2.2.2.2 c0 piv a hc0 hpiv ht_p cLift hclift⟩
       have hline : (PiP0Step.decideTrail tIdx v b).line prev0 =
           Sum.inr (⟨⟨v, b⟩, currentLevel t0 + 1, none⟩ :: t0) := (by dsimp only [PiP0Step.line]; rw [hT0])
       obtain ⟨hcl', htr'⟩ := leSetT hcl htr hgT htlift'
       obtain ⟨ss', hsl, hv', hm', hcov⟩ := pSpR π cnf0 cnf x1Opt cut hx1 tau0Idx tau0
         ss (prev0 ++ [Sum.inr (⟨⟨v, b⟩, currentLevel t0 + 1, none⟩ :: t0)]) prev _
         (hline ▸ hv.2) hcut_split.2 htau htau_d htau_h htau_a hax hcl' htr'
       exact ⟨ss', nLeT hsl (Nat.le_succ _), hv', fun U hUx hmU => hm' U hUx hmU, by
         simpa only [piP0Exec, PiP0Step.line, hT0] using hcov⟩
     · have hge_cut : cut ≤ (π.toFun v).val := Nat.le_of_not_gt hlt_cut
       have hmin0 := piMinI.mp (by simpa [hT0] using hs_v); have hunass_v : trailHasVar tLift v = false := by
         cases hvL : trailHasVar tLift v; rfl
         rcases (htlift.2.1 v).mp hvL with h1 | h2; rw [hmin0.1] at h1; cases h1; exact absurd h2 hlt_cut
       have hminL : isPiSmallestUnassigned π tLift v = true := piMinI.mpr
         ⟨hunass_v, fun u hu => hmin0.2 u (by
           cases hu0 : trailHasVar t0 u; rfl; have := (htlift.2.1 u).mpr (Or.inl hu0); rw [this] at hu; cases hu)⟩
       set s_new : PiP0Step n := .decideTrail (idxMap tIdx) v b; have hsvL : s_new.isValid π cnf prev = true := by
         dsimp only [s_new, PiP0Step.isValid]; dsimp only [optAt] at hgT; rw [hgT]; exact hminL
       have htlift' := tlCons (l0 := ⟨v, b⟩) (lv0 := currentLevel t0 + 1) (r0 := none)
         (lvL := currentLevel tLift + 1) (rL := none) hx1 htlift hge_cut hunass_v
       obtain ⟨hcl', htr'⟩ := leAppT hcl htr htlift'; have hline : (PiP0Step.decideTrail tIdx v b).line prev0 =
           Sum.inr (⟨⟨v, b⟩, currentLevel t0 + 1, none⟩ :: t0) := (by dsimp only [PiP0Step.line]; rw [hT0])
       obtain ⟨ss', hsl, hv', hm', hcov⟩ := pSpR π cnf0 cnf x1Opt cut hx1 tau0Idx tau0 ss (prev0 ++ [Sum.inr _])
         (prev ++ [Sum.inr _]) _ (hline ▸ hv.2) hcut_split.2 (gAppLS _ htau) htau_d htau_h htau_a (pSpAxA _ hax) hcl'
         htr'
       refine ⟨s_new :: ss', by simp only [lLenC]; omega, ?_, fun U hUx hmU => hm' U hUx hmU, ?_⟩
       · rw [piP0StepsValid]; exact (bAnd _ _).mpr ⟨hsvL, by
           dsimp only [optAt] at hgT; simpa only [s_new, PiP0Step.line, hgT] using hv'⟩
       { dsimp only [optAt] at hgT; simpa only [piP0Exec, PiP0Step.line, hT0, hgT, s_new] using hcov }
   | unitPropTrail tIdx cIdx l =>
     dsimp only [PiP0Step.isValid] at hs_v
     rcases hT0 : prev0[tIdx]? with _ | (_ | t0) <;> rcases hC0 : prev0[cIdx]? with _ | (c0 | _) <;>
       first | (simp [hT0, hC0] at hs_v; done) | skip
     simp only [hT0, hC0, bAnd, bNeT] at hs_v; obtain ⟨tLift, hgT, htlift⟩ := htr tIdx t0 hT0
     obtain ⟨cLift, hgC, hclift, _, _, hc0_cut⟩ := hcl cIdx c0 hC0
     have hl_cut : cut ≤ (π.toFun l.var).val := dEqT.mp hcut_split.1
     have hunass_l : trailHasVar tLift l.var = false := by
       cases hvL : trailHasVar tLift l.var; rfl
       rcases (htlift.2.1 l.var).mp hvL with h1 | h2; rw [hs_v.1] at h1; cases h1; omega
     have hunitL := hlUnit hx1 hc0_cut hl_cut hclift htlift hs_v.2
     set s_new : PiP0Step n := .unitPropTrail (idxMap tIdx) (idxMap cIdx) l
     have hsvL : s_new.isValid π cnf prev = true := by
       dsimp only [s_new, PiP0Step.isValid]; dsimp only [optAt] at hgT hgC; rw [hgT, hgC]; simp [hunass_l, hunitL]
     have htlift' := tlCons (lv0 := currentLevel t0) (r0 := some cIdx)
       (lvL := currentLevel tLift) (rL := some (idxMap cIdx)) hx1 htlift hl_cut hunass_l
     obtain ⟨hcl', htr'⟩ := leAppT hcl htr htlift'; have hline : (PiP0Step.unitPropTrail tIdx cIdx l).line prev0 =
         Sum.inr (⟨l, currentLevel t0, some cIdx⟩ :: t0) := (by dsimp only [PiP0Step.line]; rw [hT0])
     obtain ⟨ss', hsl, hv', hm', hcov⟩ := pSpR π cnf0 cnf x1Opt cut hx1 tau0Idx tau0
       ss (prev0 ++ [Sum.inr _]) (prev ++ [Sum.inr _]) _ (hline ▸ hv.2) hcut_split.2
       (gAppLS _ htau) htau_d htau_h htau_a
       (fun c0 ha hb hc hd => let ⟨i, cL, hg, hl⟩ := hax c0 ha hb hc hd
         ⟨i, cL, gAppLS _ hg, hl⟩) hcl' htr'
     refine ⟨s_new :: ss', by simp only [lLenC]; omega, ?_, fun U hUx hmU => ?_, ?_⟩
     · rw [piP0StepsValid]; exact (bAnd _ _).mpr ⟨hsvL, by
         dsimp only [optAt] at hgT; simpa only [s_new, PiP0Step.line, hgT] using hv'⟩
     · dsimp only [piP0StepsVarMask] at hmU ⊢; have hm := (bAnd _ _).mp hmU
       exact (bAnd _ _).mpr ⟨hm.1, hm' U hUx hm.2⟩
     { dsimp only [optAt] at hgT; simpa only [piP0Exec, PiP0Step.line, hT0, hgT, s_new] using hcov }
   | learnClause cLIdx cRIdx tIdx piv a out =>
     dsimp only [PiP0Step.isValid] at hs_v
     rcases hL0 : prev0[cLIdx]? with _ | (cL | _) <;> rcases hR0 : prev0[cRIdx]? with _ | (cR | _) <;>
       rcases hT0 : prev0[tIdx]? with _ | (_ | t0) <;> first | (simp [hL0, hR0, hT0] at hs_v; done) | skip
     simp only [hL0, hR0, hT0, bAnd, bNeT, dEqT] at hs_v
     obtain ⟨cLLift, hgL, hclL, _, _, hcL_cut⟩ := hcl cLIdx cL hL0
     obtain ⟨cRLift, hgR, hclR, _, _, _⟩ := hcl cRIdx cR hR0; obtain ⟨tLift, hgT, htlift⟩ := htr tIdx t0 hT0
     have hc_cut := (bAnd _ _).mp hcut_split.1; have hpiv_cut : cut ≤ (π.toFun piv).val := dEqT.mp hc_cut.1
     have hout_cut : ∀ lt ∈ out, cut ≤ (π.toFun lt.var).val := fun lt hlt =>
       dEqT.mp (lAll.mp hc_cut.2 lt hlt)
     let outLift := pSpOutLift cLLift cRLift out x1Opt; obtain ⟨hlLift, hnt_oL, hnd_oL, hresL'⟩ :=
       pSpO hx1 hs_v.1.1.1.1 hs_v.1.1.1.2 hout_cut hpiv_cut hclL hclR hs_v.1.1.2
     have hfalsL : outLift.falsifiedBy (trailAssign tLift) = true := (cfI _ _).mpr fun lt hlt => by
       cases hx : x1Opt with
       | none =>
         have hmo : lt ∈ out := by subst hx; exact hlt
         rw [htlift.2.2.1 lt.var (hout_cut lt hmo)]; exact (cfI _ _).mp hs_v.1.2 lt hmo
       | some x₁ =>
         subst hx; rcases hlLift.2 lt hlt with hmo | rfl
         · rw [htlift.2.2.1 lt.var (hout_cut lt hmo)]; exact (cfI _ _).mp hs_v.1.2 lt hmo
         · exact htlift.2.2.2.1 x₁ (hx1 x₁ rfl)
     have hpivL := htlift.2.2.2.2 cL piv a hcL_cut hpiv_cut hs_v.2 cLLift hclL
     set s_new : PiP0Step n := .learnClause (idxMap cLIdx) (idxMap cRIdx) (idxMap tIdx) piv a outLift
     have hsvL : s_new.isValid π cnf prev = true := by
       dsimp only [s_new, PiP0Step.isValid]; dsimp only [optAt] at hgL hgR hgT; rw [hgL, hgR, hgT]
       dsimp only [outLift] at hfalsL ⊢; simp [hnt_oL, hnd_oL, hresL', hfalsL, hpivL]
     let prev1 := prev ++ [Sum.inl outLift]; obtain ⟨hcl', htr'⟩ := leAppC hcl htr hlLift hnt_oL hnd_oL hout_cut
     obtain ⟨ss', hsl, hv', hm', hcov⟩ := pSpR π cnf0 cnf x1Opt cut hx1 tau0Idx tau0 ss (prev0 ++ [Sum.inl out]) prev1
       _ hv.2 hcut_split.2 (gAppLS _ htau) htau_d htau_h htau_a (pSpAxA _ hax) hcl' htr'
     refine ⟨s_new :: ss', by simp only [lLenC]; omega, ?_, fun U hUx hmU => ?_, ?_⟩
     { rw [piP0StepsValid]; exact (bAnd _ _).mpr ⟨hsvL, by simpa only [s_new, PiP0Step.line] using hv'⟩ }
     · dsimp only [piP0StepsVarMask] at hmU ⊢; have h1 := (bAnd _ _).mp hmU; have h11 := (bAnd _ _).mp h1.1
       have hol : outLift.all (fun lt => U lt.var) = true := lAll.mpr fun lt hlt => by
         cases hx : x1Opt with
         | none => subst hx; exact lAll.mp h11.2 lt hlt
         | some x₁ =>
             subst hx; rcases hlLift.2 lt hlt with hmo | rfl; { exact lAll.mp h11.2 lt hmo }; { exact hUx x₁ rfl }
       exact (bAnd _ _).mpr ⟨(bAnd _ _).mpr ⟨h11.1, hol⟩, hm' U hUx h1.2⟩
     { simpa only [piP0Exec, PiP0Step.line, s_new] using hcov }
private theorem pSplice {n : Nat} (π : VarOrder n) (cnf0 cnf : CNF n) (prev : List (PiP0Line n))
  (x1Opt : Option (Fin n)) (ss : List (PiP0Step n)) (hval : piP0StepsValid π cnf0 [] ss = true)
  (hcut : piP0StepsCutAbove π (liftCut π x1Opt) ss = true) (hax : ∀ c, cnf0.any (fun ax => clauseSetEq c ax) = true
  → isTautology c = false → c.Nodup → (∀ lt ∈ c, liftCut π x1Opt ≤ (π.toFun lt.var).val) → ∃ i : Nat, ∃ cLift :
  Clause n, optAt prev i = some (Sum.inl cLift) ∧ HLift x1Opt c cLift ∧ isTautology cLift = false ∧ cLift.Nodup) : ∃
  ss' : List (PiP0Step n), ss'.length ≤ n + 1 + ss.length ∧ piP0StepsValid π cnf prev ss' = true ∧ (∀ U : Fin n →
  Bool, (∀ x₁, x1Opt = some x₁ → U x₁ = true) → piP0StepsVarMask U ss = true → piP0StepsVarMask U ss' = true) ∧ (∀
  (i : Nat) c0, optAt (piP0Exec [] ss) i = some (Sum.inl c0) → ∃ j : Nat, ∃ cLift : Clause n, optAt
  (piP0Exec prev ss') j = some (Sum.inl cLift) ∧ HLift x1Opt c0 cLift ∧ isTautology cLift = false ∧ cLift.Nodup) := by
 let cut := liftCut π x1Opt
 have hcut_le : cut ≤ n := by cases x1Opt with | none => exact Nat.zero_le _ | some x₁ => exact (π.toFun x₁).isLt
 have hx1 : ∀ x₁, x1Opt = some x₁ → (π.toFun x₁).val < cut := fun x₁ hx => by simp [cut, liftCut, hx]
 obtain ⟨hv_pre, tau0, htau_get, htau_d, htau_h, htau_a, _⟩ := pDSp π cnf (fun _ => false) cut hcut_le prev
 set pre := pDPr π (fun _ => false) prev.length cut hcut_le; set prev1 := piP0Exec prev pre
 obtain ⟨ss', hsl, hv', hm', hcov⟩ := pSpR π cnf0 cnf x1Opt cut hx1 (prev.length + cut) tau0
  ss [] prev1 (fun k => k) hval hcut htau_get htau_d htau_h htau_a
  (fun c0 ha hb hc hd => let ⟨i, cL, hg, hl⟩ := hax c0 ha hb hc hd
   ⟨i, cL, pPref prev pre hg, hl⟩)
  (fun _ _ h => by cases h) (fun _ _ h => by cases h)
 refine ⟨pre ++ ss', ?_, by rw [pvApp]; exact (bAnd _ _).mpr ⟨hv_pre, hv'⟩, fun U hUx hmU => ?_, fun i c0 hi => ?_⟩
 { simp only [lLenA, pre, pDLn]; omega }; { rw [pmApp]; exact (bAnd _ _).mpr ⟨pDMk _ _ _ _ _ _, hm' U hUx hmU⟩ }
 { obtain ⟨j, cLift, hg, hl⟩ := hcov i c0 hi; exact ⟨j, cLift, by simpa only [optAt, prev1, peApp] using hg, hl⟩ }
private theorem pvMono {n : Nat} (π : VarOrder n) {cnf1 cnf2 : CNF n}
  (hsub : ∀ c, cnf1.any (fun ax => clauseSetEq c ax) = true → cnf2.any (fun ax => clauseSetEq c ax) = true) : ∀
  (prev : List (PiP0Line n)) (ss : List (PiP0Step n)), piP0StepsValid π cnf1 prev ss = true → piP0StepsValid π cnf2
  prev ss = true
 | _, [], _ => rfl
 | prev, s :: ss, hv => by
   simp only [piP0StepsValid, bAnd] at hv ⊢
   refine ⟨?_, pvMono π hsub (prev ++ [s.line prev]) ss hv.2⟩; cases s with
   | axiomClause c => simp only [PiP0Step.isValid, bAnd] at hv ⊢; exact ⟨hv.1.1, hsub c hv.1.2⟩
   | emptyTrail => exact hv.1 | decideTrail _ _ _ => exact hv.1
   | unitPropTrail _ _ _ => exact hv.1 | learnClause _ _ _ _ _ _ => exact hv.1
private theorem pCZ {n : Nat} (π : VarOrder n) : ∀ ss : List (PiP0Step n), piP0StepsCutAbove π 0 ss = true
 | [] => rfl | .axiomClause c :: ss => (by simp [piP0StepsCutAbove, pCZ π ss])
 | .emptyTrail :: ss => pCZ π ss | .decideTrail _ _ _ :: ss => pCZ π ss
 | .unitPropTrail _ _ _ :: ss => (by simp [piP0StepsCutAbove, pCZ π ss])
 | .learnClause _ _ _ _ _ _ :: ss => (by simp [piP0StepsCutAbove, pCZ π ss])
private theorem uaLenLe {n : Nat} : ∀ steps : List (ResStep n), (usedAxioms steps).length ≤ steps.length
 | [] => Nat.le_refl 0 | .axiomClause _ :: ss => Nat.succ_le_succ (uaLenLe ss)
 | .resolve _ _ _ _ :: ss => Nat.le_succ_of_le (uaLenLe ss)
private theorem exMinAV {n : Nat} (π : VarOrder n) : ∀ (vs : List (Fin n)), vs ≠ [] → ∃ x₁ ∈ vs, ∀ v ∈ vs,
  (π.toFun x₁).val ≤ (π.toFun v).val
 | [], h => absurd rfl h | [x], _ => ⟨x, mSelf, fun _ hv => (by rw [lMemS.mp hv])⟩
 | x :: y :: rest, _ => by
   obtain ⟨m, hm_mem, hm_min⟩ := exMinAV π (y :: rest) (List.cons_ne_nil _ _)
   by_cases hxm : (π.toFun x).val ≤ (π.toFun m).val
   · exact ⟨x, mSelf, fun v hv => (lMemC.mp hv).elim
      (fun he => he ▸ Nat.le_refl _) (fun hr => nLeT hxm (hm_min v hr))⟩
   { exact ⟨m, mCons _ hm_mem, fun v hv => (lMemC.mp hv).elim (fun he => by rw [he]; omega) (hm_min v)⟩ }
private theorem exCsEq {n : Nat} {cL cR cL' cR' out : Clause n} {piv : Fin n} (hL : clauseSetEq cL' cL = true)
  (hR : clauseSetEq cR' cR = true) (hres : exactResValid cL cR piv out = true) : exactResValid cL' cR' piv out =
  true := by
 have heqL := csI.mp hL; have heqR := csI.mp hR; obtain ⟨hpL, hpR, hiff⟩ := exI.mp hres
 exact exI.mpr ⟨(heqL _).mpr hpL, (heqR _).mpr hpR, fun lt => (hiff lt).trans (by simp [heqL lt, heqR lt])⟩
private theorem rsPr {n : Nat} {cnf : CNF n} {steps : List (ResStep n)} : ∀ {prev : List (Clause n)}, resStepsValid
  cnf prev steps = true → (∀ c ∈ prev, isTautology c = false ∧ c.Nodup) → ∀ {k : Nat} (hk : k < steps.length),
  isTautology (steps[k]'hk).clause = false ∧ (steps[k]'hk).clause.Nodup := by
 induction steps with
 | nil => intro _ _ _ k hk; cases hk
 | cons s ss ih =>
   intro prev hv hprev k hk; simp only [resStepsValid, bAnd] at hv
   have hs_props : isTautology s.clause = false ∧ s.clause.Nodup := by
    cases s with
    | axiomClause c => simp only [ResStep.isValid, bAnd, bNeT] at hv; exact ⟨hv.1.1.1, of_decide_eq_true hv.1.1.2⟩
    | resolve v iL iR c =>
      dsimp only [ResStep.isValid] at hv
      cases hL : prev[iL]? <;> cases hR : prev[iR]? <;> first | (simp [hL, hR] at hv; done) | skip
      simp only [hL, hR, bAnd, bNeT] at hv; exact ⟨hv.1.1.1, of_decide_eq_true hv.1.1.2⟩
   cases k with
   | zero => exact hs_props
   | succ k' =>
     refine ih hv.2 (fun c hc => (lMemA.mp hc).elim (hprev c)
      (fun hs => by rw [lMemS.mp hs]; exact hs_props)) (Nat.lt_of_succ_lt_succ hk)
private theorem exStripU {n : Nat} {prev : List (PiP0Line n)} : ∀ (cs : List (Lit n)),
  (∀ lt ∈ cs, ∃ idx : Nat, optAt prev idx = some (Sum.inl [litNeg lt])) → ∃ us : List (Nat × Clause n × Lit n),
  us.length = cs.length ∧
  (∀ x ∈ us, optAt prev x.1 = some (Sum.inl x.2.1) ∧ x.2.1 = [x.2.2] ∧ ∃ lt ∈ cs, x.2.2 = litNeg lt) ∧
  (∀ lt ∈ cs, ∃ x ∈ us, x.2.2 = litNeg lt)
 | [], _ => ⟨[], rfl, (fun _ hx => by cases hx), (fun _ hl => by cases hl)⟩
 | l :: ls, h => by
   obtain ⟨idx, hidx⟩ := h l mSelf; obtain ⟨us, hl, hspec, hcov⟩ := exStripU ls fun z hz => h z (mCons _ hz)
   refine ⟨(idx, [litNeg l], litNeg l) :: us, by simp [hl], fun x hx => ?_, fun z hz => ?_⟩
   · rcases lMemC.mp hx with rfl | hrest
     { exact ⟨hidx, rfl, l, mSelf, rfl⟩ }
     { obtain ⟨ha, hb, lt, hlt, heq⟩ := hspec x hrest; exact ⟨ha, hb, lt, mCons _ hlt, heq⟩ }
   · exact (lMemC.mp hz).elim (fun he => ⟨(idx, [litNeg l], litNeg l), mSelf, congrArg litNeg he.symm⟩)
      (fun hrest => let ⟨x, hx, heq⟩ := hcov z hrest; ⟨x, mCons _ hx, heq⟩)
private theorem pStU {n : Nat} (π : VarOrder n) (cnf : CNF n) (prev : List (PiP0Line n)) (curIdx : Nat)
  (cur : Clause n) (keepLit : Lit n) (hcur : optAt prev curIdx = some (Sum.inl cur)) (hnt : isTautology cur = false)
  (hnd : cur.Nodup) (hk_mem : keepLit ∈ cur) (dropLits : List (Lit n))
  (hsub : ∀ lt ∈ cur, lt = keepLit ∨ lt ∈ dropLits) (hne : ∀ lt ∈ dropLits, lt.var ≠ keepLit.var)
  (hunits : ∀ lt ∈ dropLits, ∃ idx : Nat, optAt prev idx = some (Sum.inl [litNeg lt])) : ∃ ss : List (PiP0Step n),
  ss.length ≤ dropLits.length * (n + 2) ∧ piP0StepsValid π cnf prev ss = true ∧ (∀ U : Fin n → Bool,
  (∀ lt ∈ cur, U lt.var = true) → (∀ lt ∈ dropLits, U lt.var = true) → piP0StepsVarMask U ss = true) ∧ ∃ outIdx :
  Nat, optAt (piP0Exec prev ss) outIdx = some (Sum.inl [keepLit]) := by
 obtain ⟨us, hul, hus, hucov⟩ := exStripU dropLits hunits
 have hu_spec : ∀ (uC : Clause n) (uLit : Lit n), (uC = [uLit] ∧ uLit.var ≠ keepLit.var) →
   uLit ∈ uC ∧ (∀ kl, some keepLit = some kl → kl.var ≠ uLit.var) ∧
   ∀ lt ∈ uC, lt = uLit ∨ (some keepLit = some lt ∧ (π.toFun lt.var).val < (π.toFun uLit.var).val) :=
  fun uC uLit ⟨heq, hnv⟩ => ⟨heq ▸ lMemS.mpr rfl, fun kl hkl => by
   injection hkl with hkeq; rw [← hkeq]; exact hnv.symm, fun lt hlt => Or.inl (lMemS.mp (heq ▸ hlt))⟩
 obtain ⟨ss, hsl, hv, outIdx, out, ho, _, hnd_o, hkeep_o, hsub_o, _, hno_o, hm⟩ :=
  pStLp π cnf (some keepLit) (fun uC uLit => uC = [uLit] ∧ uLit.var ≠ keepLit.var) hu_spec us prev
   curIdx cur hcur hnt hnd (fun kl hkl => by injection hkl with hk; rw [← hk]; exact hk_mem)
   fun x hx => let ⟨hg, heq, lt, hlt, hneg⟩ := hus x hx
     ⟨hg, heq, by rw [hneg, litNeg_var]; exact hne lt hlt⟩
 have hout_eq : out = [keepLit] := by
  have hmem_k := hkeep_o keepLit rfl; have hall : ∀ lt ∈ out, lt = keepLit := fun lt hlt => by
   rcases hsub lt (hsub_o lt hlt) with rfl | hd; { rfl }
   · obtain ⟨x, hx, hx_eq⟩ := hucov lt hd
     have hbad : litNeg x.2.2 = lt := (by rw [hx_eq, litNeg_litNeg]); exact absurd (hbad ▸ hlt) (hno_o x hx)
  exact eqSing hnd_o hmem_k hall
 refine ⟨ss, by rw [← hul]; exact hsl, hv, fun U hUc hUd => hm U (fun x hx => by
  obtain ⟨_, _, lt, hlt, hneg⟩ := hus x hx; rw [hneg, litNeg_var]; exact hUd lt hlt) hUc,
  outIdx, hout_eq ▸ ho⟩
private theorem pSAU {n : Nat} (π : VarOrder n) (cnf : CNF n) {src : CNF n} (l target : Lit n)
  (htgt : target = litNeg l) (P : ConnectedResProof (restrictCNF l src)) (prev : List (PiP0Line n)) (iOrig : Nat)
  (orig : Clause n) (hgOrig : optAt prev iOrig = some (Sum.inl orig)) (hnt : isTautology orig = false)
  (hnd : orig.Nodup) (hl_orig : target ∈ orig) (hfilt : orig.filter (fun lt => lt != target) ∈ usedAxioms P.steps)
  (hunit_exact : ∀ v ∈ activeResVars P.steps, ∀ b : Bool, ∃ i, optAt prev i = some (Sum.inl [⟨v, b⟩])) : ∃ ss : List
  (PiP0Step n), ss.length ≤ n * (n + 2) ∧ piP0StepsValid π cnf prev ss = true ∧
  (∀ U : Fin n → Bool, (∀ lt ∈ orig, U lt.var = true) → piP0StepsVarMask U ss = true) ∧ ∃ idx, optAt
  (piP0Exec prev ss) idx = some (Sum.inl [target]) := by
 obtain ⟨kp, hkp, hgkp⟩ := lMemGEI.mp (mUA.mp hfilt); set dropLits := orig.filter (fun lt => lt != target)
 have hdl_len : dropLits.length ≤ n := nLeT (lFilt _ _) (cLenNd hnt hnd)
 have hdrop_u : ∀ lt ∈ dropLits, ∃ idx : Nat, optAt prev idx = some (Sum.inl [litNeg lt]) := fun lt hlt => by
  have hlt' : lt ∈ (P.steps[kp]'hkp).clause := (by rw [hgkp]; exact hlt)
  exact hunit_exact lt.var (cVSub P kp hkp _ (gEl hkp) lt hlt') (!lt.sign)
 obtain ⟨ss, hl, hv, hm, idx, hg⟩ := pStU π cnf prev iOrig orig target hgOrig hnt hnd hl_orig dropLits
  (fun lt hlt => by by_cases heq : lt = target; exact Or.inl heq; exact Or.inr (lMemF.mpr ⟨hlt, bNe.mpr heq⟩))
  (fun lt hlt heq => by
   have hf := lMemF.mp hlt; have hne := bNe.mp hf.2; have hln : lt = litNeg target := by
     rcases lt with ⟨_, b1⟩; rcases target with ⟨_, b2⟩; dsimp only at heq
     subst heq; cases b1 <;> cases b2 <;> simp_all [litNeg]
   exact iTautF.mp hnt target hl_orig (hln ▸ hf.1))
  hdrop_u
 exact ⟨ss, nLeT hl (nMulR _ hdl_len), hv, fun U hUo => hm U hUo (fun lt hlt => hUo lt (lMemF.mp hlt).1), idx, hg⟩
private theorem pUpChain {n : Nat} (π : VarOrder n) (cnf : CNF n) (x₁ : Fin n) (unitLookup : Lit n → Nat × Clause n) :
  ∀ (todo : List (Lit n)) (prev : List (PiP0Line n)) (curTIdx : Nat) (curT : List (TrailEntry n)), optAt prev
  curTIdx = some (Sum.inr curT) → trailDistinctVars curT = true → trailAssign curT x₁ = some false →
  (∀ lt ∈ todo, lt.var ≠ x₁ ∧ trailHasVar curT lt.var = false) → (todo.map Lit.var).Nodup → (∀ lt ∈ todo, optAt prev
  (unitLookup lt).1 = some (Sum.inl (unitLookup lt).2) ∧ HLift (some x₁) [lt] (unitLookup lt).2) → ∃ ss : List
  (PiP0Step n), ss.length = todo.length ∧ piP0StepsValid π cnf prev ss = true ∧
  (∀ U : Fin n → Bool, (∀ lt ∈ todo, U lt.var = true) → piP0StepsVarMask U ss = true) ∧ ∃ outTIdx outT, optAt
  (piP0Exec prev ss) outTIdx = some (Sum.inr outT) ∧ trailDistinctVars outT = true ∧
  (∀ v : Fin n, trailHasVar outT v = true ↔ (trailHasVar curT v = true ∨ ∃ lt ∈ todo, lt.var = v)) ∧
  (∀ lt ∈ todo, trailAssign outT lt.var = some lt.sign) ∧
  (∀ v : Fin n, (∀ lt ∈ todo, lt.var ≠ v) → trailAssign outT v = trailAssign curT v)
 | [], prev, curTIdx, curT, hT, hd, _, _, _, _ =>
   ⟨[], rfl, rfl, (fun _ _ => rfl), curTIdx, curT, hT, hd, (fun v => by simp),
     (fun _ hm => by cases hm), (fun _ _ => rfl)⟩
 | l :: rest, prev, curTIdx, curT, hT, hd, hx1, hfree, hndv, hlu => by
   have hl_ok := hlu l mSelf; have hl_free := hfree l mSelf
   have hu_valid : clauseIsUnitUnder (unitLookup l).2 (trailAssign curT) l = true := by
     refine clauseIsUnitUnder_iff.mpr ⟨hl_ok.2.1 l mSelf, taNone hl_free.2, fun lt hlt => ?_⟩
     rcases hl_ok.2.2 lt hlt with h1 | rfl; { exact Or.inl (lMemS.mp h1) }; { right; rw [Lit.falsifiedBy, hx1]; rfl }
   set step : PiP0Step n := .unitPropTrail curTIdx (unitLookup l).1 l
   have hsv : step.isValid π cnf prev = true := by
     dsimp only [step, PiP0Step.isValid]; dsimp only [optAt] at hT hl_ok; rw [hT, hl_ok.1]; simp [hl_free.2, hu_valid]
   set curT1 := ⟨l, currentLevel curT, some (unitLookup l).1⟩ :: curT; set prev1 := prev ++ [Sum.inr curT1]
   have hT1 : optAt prev1 prev.length = some (Sum.inr curT1) := by
     dsimp only [optAt, prev1]; rw [gAppR (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
   have hd1 : trailDistinctVars curT1 = true := by
     simp only [trailDistinctVars, curT1, bAnd, bNeT]; exact ⟨hl_free.2, hd⟩
   have hx1_1 : trailAssign curT1 x₁ = some false := by
     rw [show trailAssign curT1 x₁ = assignSet (trailAssign curT) l.var l.sign x₁ from rfl,
       assignSet_ne _ hl_free.1.symm]; exact hx1
   rw [List.map_cons, lNdC] at hndv; have hne_rest : ∀ lt ∈ rest, lt.var ≠ l.var := fun lt hlt heq =>
     hndv.1 (heq ▸ lMemM.mpr ⟨lt, hlt, rfl⟩)
   have hfree1 : ∀ lt ∈ rest, lt.var ≠ x₁ ∧ trailHasVar curT1 lt.var = false := fun lt hlt =>
     ⟨(hfree lt (mCons _ hlt)).1, by
       rw [show trailHasVar curT1 lt.var = (decide (l.var = lt.var) || trailHasVar curT lt.var) from rfl,
         Bool.or_eq_false_iff, dEqF]
       exact ⟨(hne_rest lt hlt).symm, (hfree lt (mCons _ hlt)).2⟩⟩
   obtain ⟨ss2, hl2, hv2, hm2, outTIdx, outT, ho2, hdo2, hho2, hao2, hpres2⟩ := pUpChain π cnf x₁ unitLookup rest
     prev1 prev.length curT1 hT1 hd1 hx1_1 hfree1 hndv.2 fun lt hlt =>
     ⟨gAppLS _ (hlu lt (mCons _ hlt)).1, (hlu lt (mCons _ hlt)).2⟩
   have hline : prev ++ [step.line prev] = prev1 := by
     dsimp only [step, PiP0Step.line, prev1, curT1]; dsimp only [optAt] at hT; rw [hT]
   refine ⟨step :: ss2, (by simp [hl2]), (by rw [piP0StepsValid]; exact (bAnd _ _).mpr ⟨hsv, hline ▸ hv2⟩),
     fun U hU => (bAnd _ _).mpr ⟨hU l mSelf, hm2 U fun lt hlt => hU lt (mCons _ hlt)⟩,
     outTIdx, outT, (by dsimp only [optAt] at ho2 ⊢; rw [piP0Exec, hline]; exact ho2), hdo2,
     fun v => ?_, fun lt hlt => ?_, fun v hv => ?_⟩
   · rw [hho2 v, show trailHasVar curT1 v = (decide (l.var = v) || trailHasVar curT v) from rfl, bOr, dEqT]
     constructor
     · rintro ((rfl | h1) | ⟨lt, hlt, rfl⟩)
       { exact Or.inr ⟨l, mSelf, rfl⟩ }; { exact Or.inl h1 }; { exact Or.inr ⟨lt, mCons _ hlt, rfl⟩ }
     · rintro (h1 | ⟨lt, hlt, rfl⟩)
       { exact Or.inl (Or.inr h1) }
       · exact (lMemC.mp hlt).elim (fun he => Or.inl (Or.inl (congrArg Lit.var he).symm))
          (fun hrest => Or.inr ⟨lt, hrest, rfl⟩)
   · exact (lMemC.mp hlt).elim
       (fun he => by
         rw [he, hpres2 l.var (fun lt hlt heq => absurd heq (hne_rest lt hlt))]
         simp [curT1, trailAssign, assignSet_self])
       (fun hrest => hao2 lt hrest)
   · rw [hpres2 v (fun lt hlt => hv lt (mCons _ hlt))]
     rw [show trailAssign curT1 v = assignSet (trailAssign curT) l.var l.sign v from rfl,
       assignSet_ne _ (hv l mSelf).symm]
private theorem pFwd {n : Nat} (π : VarOrder n) (cnf : CNF n) (x₁ : Fin n) (cut : Nat)
  (hcut_eq : cut = (π.toFun x₁).val + 1) {cnf1 : CNF n} (R₁ : ConnectedResProof cnf1)
  (hvars_cut : ∀ v ∈ activeResVars R₁.steps, v ≠ x₁ ∧ cut ≤ (π.toFun v).val) (unitLookup : Lit n → Nat × Clause n) :
  ∀ (k : Nat) (hk : k ≤ R₁.steps.length) (prev : List (PiP0Line n)), (∀ ax ∈ usedAxioms R₁.steps, ∃ i : Nat, ∃ c' :
  Clause n, optAt prev i = some (Sum.inl c') ∧ clauseSetEq c' ax = true ∧ isTautology c' = false ∧ c'.Nodup) → (∀ v
  ∈ activeResVars R₁.steps, ∀ b : Bool, optAt prev (unitLookup ⟨v, b⟩).1 = some (Sum.inl (unitLookup ⟨v, b⟩).2) ∧
  HLift (some x₁) [⟨v, b⟩] (unitLookup ⟨v, b⟩).2) → ∃ ss : List (PiP0Step n), ss.length ≤ (2 * n + 3) * k ∧
  piP0StepsValid π cnf prev ss = true ∧ piP0StepsVarMask (fun v => decide (v ∈ activeResVars R₁.steps)) ss = true ∧
  ∀ j (hj : j < k), ∃ idx : Nat, ∃ c' : Clause n, optAt (piP0Exec prev ss) idx = some (Sum.inl c') ∧ clauseSetEq c'
  (R₁.steps[j]'(Nat.lt_of_lt_of_le hj hk)).clause = true ∧ isTautology c' = false ∧ c'.Nodup
 | 0, _, _, _, _ => ⟨[], Nat.zero_le _, rfl, rfl, fun _ hj => by cases hj⟩
 | k' + 1, hk, prev, hax, hunits => by
   obtain ⟨ss1, hl1, hv1, hm1, hcov1⟩ :=
    pFwd π cnf x₁ cut hcut_eq R₁ hvars_cut unitLookup k' (Nat.le_of_lt hk) prev hax hunits
   set prev1 := piP0Exec prev ss1; have hk' : k' < R₁.steps.length := hk
   have hax1 : ∀ ax ∈ usedAxioms R₁.steps, ∃ i : Nat, ∃ c' : Clause n, optAt prev1 i = some (Sum.inl c') ∧
     clauseSetEq c' ax = true ∧ isTautology c' = false ∧ c'.Nodup := fun ax ha =>
    let ⟨i, c', hg, rest⟩ := hax ax ha; ⟨i, c', pPref prev ss1 hg, rest⟩
   have hunits1 : ∀ v ∈ activeResVars R₁.steps, ∀ b : Bool,
     optAt prev1 (unitLookup ⟨v, b⟩).1 = some (Sum.inl (unitLookup ⟨v, b⟩).2) ∧
     HLift (some x₁) [⟨v, b⟩] (unitLookup ⟨v, b⟩).2 := fun v hv b =>
    let ⟨hg, hl⟩ := hunits v hv b; ⟨pPref prev ss1 hg, hl⟩
   cases hstep : R₁.steps[k']'hk' with
   | axiomClause c =>
     have hcmem : c ∈ usedAxioms R₁.steps := mUA.mpr (hstep ▸ List.getElem_mem hk')
     obtain ⟨i, c', hg, rest⟩ := hax1 c hcmem
     refine ⟨ss1, nLeT hl1 (nMulL _ (Nat.le_succ _)), hv1, hm1, fun j hj => ?_⟩; by_cases hjk : j < k'
     { exact hcov1 j hjk }
     { have heq : j = k' := (by omega); subst heq; refine ⟨i, c', hg, (by rw [hstep]; exact rest)⟩ }
   | resolve v iL iR c =>
     obtain ⟨hiL, hiR, hstep_ex⟩ := rsStEx hk' hstep; obtain ⟨iL', cL', hgL, hceqL, _, _⟩ := hcov1 iL hiL
     obtain ⟨iR', cR', hgR, hceqR, _, _⟩ := hcov1 iR hiR; have hc_props := rsPr R₁.valid (fun _ h => by cases h) hk'
     have hnt_c : isTautology c = false := (by rw [hstep] at hc_props; exact hc_props.1)
     have hnd_c : c.Nodup := (by rw [hstep] at hc_props; exact hc_props.2)
     set cL := (R₁.steps[iL]'(Nat.lt_trans hiL hk')).clause; set cR := (R₁.steps[iR]'(Nat.lt_trans hiR hk')).clause
     have hres : exactResValid cL' cR' v c = true := exCsEq hceqL hceqR hstep_ex
     have hv_act : v ∈ activeResVars R₁.steps := mAV.mpr ⟨iL, iR, c, hstep ▸ List.getElem_mem hk'⟩
     have hc_act : ∀ lt ∈ c, lt.var ∈ activeResVars R₁.steps := fun lt hlt =>
       cVSub R₁ k' hk' _ (gEl hk') lt (by simp [hstep]; exact hlt)
     have hcut_le : cut ≤ n := (by rw [hcut_eq]; exact (π.toFun x₁).isLt)
     obtain ⟨hv_pre, tau0, htau_get, htau_d, htau_h, htau_a, _⟩ := pDSp π cnf (fun _ => false) cut hcut_le prev1
     set ss_pre := pDPr π (fun _ => false) prev1.length cut hcut_le; set prev2 := piP0Exec prev1 ss_pre
     have hx1_tau : trailAssign tau0 x₁ = some false := htau_a x₁ (by rw [hcut_eq]; exact Nat.lt_succ_self _)
     set todo := c.map litNeg; have htodo_vars : (todo.map Lit.var).Nodup := by
       rw [show todo.map Lit.var = c.map Lit.var from mvNeg c]; exact clVarsNd hnt_c hnd_c
     have htodo_free : ∀ lt ∈ todo, lt.var ≠ x₁ ∧ trailHasVar tau0 lt.var = false := fun lt hlt => by
       rcases lMemM.mp hlt with ⟨lt0, hlt0, hlt_eq⟩; have hvc := hvars_cut lt0.var (hc_act lt0 hlt0)
       rw [← hlt_eq, litNeg_var]; refine ⟨hvc.1, ?_⟩; cases ht : trailHasVar tau0 lt0.var; rfl
       exact absurd ((htau_h lt0.var).mp ht) (Nat.not_lt_of_ge hvc.2)
     have hv_notin_c : ∀ lt ∈ c, lt.var ≠ v := rvNotIn
       (rsPr R₁.valid (fun _ h => by cases h) (Nat.lt_trans hiL hk')).1
       (rsPr R₁.valid (fun _ h => by cases h) (Nat.lt_trans hiR hk')).1 hstep_ex
     obtain ⟨ss_up, hl_up, hv_up, hm_up, t1Idx, t1, ht1_get, ht1_d, ht1_has, ht1_asg, ht1_pres⟩ :=
       pUpChain π cnf x₁ unitLookup todo prev2 (prev1.length + cut) tau0 htau_get htau_d hx1_tau
         htodo_free htodo_vars fun lt hlt => by
          rcases lMemM.mp hlt with ⟨lt0, hlt0, hlt_eq⟩; have hg := hunits1 lt0.var (hc_act lt0 hlt0) (!lt0.sign)
          rw [← hlt_eq]; exact ⟨pPref prev1 ss_pre hg.1, hg.2⟩
     set prev3 := piP0Exec prev2 ss_up; have hv_free : trailHasVar t1 v = false := by
       cases htv : trailHasVar t1 v; rfl; rcases (ht1_has v).mp htv with h1 | ⟨lt, hlt, heq⟩
       { exact absurd ((htau_h v).mp h1) (Nat.not_lt_of_ge (hvars_cut v hv_act).2) }
       { rcases lMemM.mp hlt with ⟨lt0, hlt0, rfl⟩; rw [litNeg_var] at heq; exact absurd heq (hv_notin_c lt0 hlt0) }
     have hx1_t1 : trailAssign t1 x₁ = some false := by
       rw [ht1_pres x₁ (fun lt hlt => (htodo_free lt hlt).1)]; exact hx1_tau
     have hv_unit_ok := hunits1 v hv_act true
     have hv_u : clauseIsUnitUnder (unitLookup ⟨v, true⟩).2 (trailAssign t1) ⟨v, true⟩ = true := by
       refine clauseIsUnitUnder_iff.mpr ⟨hv_unit_ok.2.1 ⟨v, true⟩ mSelf, taNone hv_free, fun lt hlt => ?_⟩
       rcases hv_unit_ok.2.2 lt hlt with h1 | rfl; { exact Or.inl (lMemS.mp h1) }
       { right; rw [Lit.falsifiedBy, hx1_t1]; rfl }
     set step_v : PiP0Step n := .unitPropTrail t1Idx (unitLookup ⟨v, true⟩).1 ⟨v, true⟩
     have hsv_v : step_v.isValid π cnf prev3 = true := by
       dsimp only [step_v, PiP0Step.isValid]; dsimp only [optAt] at ht1_get
       have hgv := pPref prev2 ss_up (pPref prev1 ss_pre hv_unit_ok.1)
       dsimp only [optAt] at hgv; rw [ht1_get, hgv]; simp [hv_free, hv_u]
     set t2 := ⟨⟨v, true⟩, currentLevel t1, some (unitLookup ⟨v, true⟩).1⟩ :: t1; set prev4 := prev3 ++ [Sum.inr t2]
     have hfals_c : c.falsifiedBy (trailAssign t2) = true := (cfI _ _).mpr fun lt hlt => by
       have hne := hv_notin_c lt hlt
       rw [show trailAssign t2 lt.var = assignSet (trailAssign t1) v true lt.var from rfl, assignSet_ne _ hne]
       have ha := ht1_asg (litNeg lt) (lMemM.mpr ⟨lt, hlt, rfl⟩); rw [litNeg_var] at ha; exact ha
     have hpiv_cL' : trailHasPivotBefore t2 cL' v true = true := by
       refine trailHasPivotBefore_iff.mpr ⟨[], ⟨⟨v, true⟩, currentLevel t1, some (unitLookup ⟨v, true⟩).1⟩, t1,
         rfl, (fun _ h => by cases h), rfl, fun lt hlt => ?_⟩
       by_cases hltv : lt.var = v; { exact Or.inl hltv }
       · right; have hmL := (csI.mp hceqL lt).mp hlt
         have hlt_c := (exI.mp hstep_ex).2.2 lt |>.mpr (Or.inl ⟨fun he => hltv (congrArg Lit.var he), hmL⟩)
         exact (ht1_has lt.var).mpr (Or.inr ⟨litNeg lt, lMemM.mpr ⟨lt, hlt_c, rfl⟩, rfl⟩)
     have hline_v : step_v.line prev3 = Sum.inr t2 := by
       dsimp only [step_v, PiP0Step.line]; dsimp only [optAt] at ht1_get; rw [ht1_get]
     set step_learn : PiP0Step n := .learnClause iL' iR' prev3.length v true c
     have hprev4_eq : prev4 = piP0Exec prev3 [step_v] := (by dsimp only [prev4, piP0Exec]; rw [hline_v])
     have hsv_l : step_learn.isValid π cnf prev4 = true := by
       dsimp only [step_learn, PiP0Step.isValid]
       have hgL4 : prev4[iL']? = some (Sum.inl cL') := hprev4_eq ▸ pPref prev3 [step_v]
         (pPref prev2 ss_up (pPref prev1 ss_pre hgL))
       have hgR4 : prev4[iR']? = some (Sum.inl cR') := hprev4_eq ▸ pPref prev3 [step_v]
         (pPref prev2 ss_up (pPref prev1 ss_pre hgR))
       have ht2_get : prev4[prev3.length]? = some (Sum.inr t2) := (by dsimp only [prev4]; rw [gHere])
       rw [hgL4, hgR4, ht2_get]; simp [hnt_c, hnd_c, hres, hfals_c, hpiv_cL']
     set tail := ss_pre ++ ss_up ++ [step_v, step_learn]; have htail_len : tail.length ≤ 2 * n + 3 := by
       have hcl_len := cLenNd hnt_c hnd_c
       simp only [tail, lLenA, lLenC, lLenN, ss_pre, pDLn, hl_up, todo, List.length_map]; omega
     have htail_val : piP0StepsValid π cnf prev1 tail = true := by
       rw [show tail = ss_pre ++ (ss_up ++ [step_v, step_learn]) by simp only [tail, List.append_assoc]]; rw [pvApp]
       refine (bAnd _ _).mpr ⟨hv_pre, ?_⟩; rw [pvApp]; refine (bAnd _ _).mpr ⟨hv_up, ?_⟩; rw [piP0StepsValid]
       refine (bAnd _ _).mpr ⟨hsv_v, ?_⟩; rw [piP0StepsValid, bAnd]; refine ⟨?_, rfl⟩
       change step_learn.isValid π cnf (piP0Exec prev2 ss_up ++ [step_v.line prev3]) = true; rw [hline_v]; exact hsv_l
     have htail_mask : piP0StepsVarMask (fun u => decide (u ∈ activeResVars R₁.steps)) tail = true := by
       rw [show tail = ss_pre ++ (ss_up ++ [step_v, step_learn]) by simp only [tail, List.append_assoc]]
       rw [pmApp]; refine (bAnd _ _).mpr ⟨pDMk _ _ _ _ _ _, ?_⟩
       rw [pmApp]; refine (bAnd _ _).mpr ⟨hm_up _ (fun lt hlt => by
         rcases lMemM.mp hlt with ⟨lt0, hlt0, rfl⟩; rw [litNeg_var]; exact decide_eq_true (hc_act lt0 hlt0)), ?_⟩
       simp only [piP0StepsVarMask, step_v, step_learn, bAnd, Bool.and_true, lAll, dEqT]
       exact ⟨hv_act, ⟨hv_act, fun lt hlt => hc_act lt hlt⟩⟩
     refine ⟨ss1 ++ tail, (by simp only [lLenA, Nat.mul_succ]; omega),
       (by rw [pvApp]; exact (bAnd _ _).mpr ⟨hv1, htail_val⟩),
       (by rw [pmApp]; exact (bAnd _ _).mpr ⟨hm1, htail_mask⟩), fun j hj => ?_⟩
     by_cases hjk : j < k'
     { obtain ⟨idx, c', hg, rest⟩ := hcov1 j hjk; exact ⟨idx, c', by rw [peApp]; exact pPref prev1 tail hg, rest⟩ }
     · have heq : j = k' := (by omega)
       subst heq; refine ⟨prev4.length, c, ?_, (by rw [hstep]; exact ⟨csRefl c, hnt_c, hnd_c⟩)⟩
       dsimp only [optAt]; rw [peApp]; have hex_tail : piP0Exec prev1 tail = prev4 ++ [Sum.inl c] := by
         rw [show tail = ss_pre ++ (ss_up ++ [step_v, step_learn]) by simp only [tail, List.append_assoc]]
         rw [peApp, peApp]; change piP0Exec (prev3 ++ [step_v.line prev3]) [step_learn] = _; rw [hline_v]; rfl
       rw [hex_tail, gHere]
private theorem pRev {n : Nat} (π : VarOrder n) (cnf : CNF n) {cnf1 : CNF n} (R₁ : ConnectedResProof cnf1)
  (prev0 : List (PiP0Line n)) (hfwd : ∀ j (hj : j < R₁.steps.length), ∃ idx : Nat, ∃ c' : Clause n, optAt prev0 idx
  = some (Sum.inl c') ∧ clauseSetEq c' (R₁.steps[j]'hj).clause = true ∧ isTautology c' = false ∧ c'.Nodup) : ∀
  (d : Nat), d ≤ R₁.steps.length → ∃ ss : List (PiP0Step n), ss.length ≤ 2 * n * (n + 2) * d ∧ piP0StepsValid π cnf
  prev0 ss = true ∧ piP0StepsVarMask (fun v => decide (v ∈ activeResVars R₁.steps)) ss = true ∧ ∀ (j : Nat)
  (hj : j < R₁.steps.length), R₁.steps.length - d ≤ j →
  (∀ lt ∈ (R₁.steps[j]'hj).clause, ∃ idx : Nat, optAt (piP0Exec prev0 ss) idx = some (Sum.inl [litNeg lt])) ∧
  (match R₁.steps[j]'hj with
       | .resolve v _ _ _ => ∀ b : Bool, ∃ idx : Nat, optAt (piP0Exec prev0 ss) idx = some (Sum.inl [⟨v, b⟩])
       | _ => True)
 | 0, _ => ⟨[], Nat.zero_le _, rfl, rfl, fun j hj hge => by omega⟩
 | d' + 1, hd => by
   obtain ⟨ss1, hl1, hv1, hm1, hinv1⟩ := pRev π cnf R₁ prev0 hfwd d' (Nat.le_of_lt hd)
   set prev1 := piP0Exec prev0 ss1; set k := R₁.steps.length - (d' + 1); have hk : k < R₁.steps.length := (by omega)
   have hcov_k : ∀ lt ∈ (R₁.steps[k]'hk).clause, ∃ idx : Nat, optAt prev1 idx = some (Sum.inl [litNeg lt]) := by
    intro lt hlt; by_cases hlast : k = R₁.steps.length - 1
    · have heq_last : (R₁.steps[k]'hk).clause = [] := by
        have := R₁.last_nil; rw [List.getLast_eq_getElem R₁.nonempty] at this; simpa [hlast] using this
      rw [heq_last] at hlt; cases hlt
    · obtain ⟨p, vp, iLp, iRp, cp, hkp, hp_lt, hp_eq, hor⟩ := R₁.connected k (by omega)
      have hp_ih := hinv1 p hp_lt (by omega)
      have hsp : R₁.steps[p]'hp_lt = .resolve vp iLp iRp cp := oInj ((gEl hp_lt).symm.trans hp_eq)
      obtain ⟨hpL, hpR, hex_p⟩ := rsStEx hp_lt hsp; have hex := exI.mp hex_p
      have hcp_neg : ∀ z ∈ cp, ∃ idx : Nat, optAt prev1 idx = some (Sum.inl [litNeg z]) := fun z hz =>
        hp_ih.1 z (by rw [hsp]; exact hz)
      have hvp_both : ∀ b : Bool, ∃ idx : Nat, optAt prev1 idx = some (Sum.inl [⟨vp, b⟩]) := by
        have := hp_ih.2; rw [hsp] at this; exact this
      rcases hor with rfl | rfl
      · by_cases hlt_p : lt = ⟨vp, true⟩
        { subst hlt_p; obtain ⟨idx, hg⟩ := hvp_both false; exact ⟨idx, hg⟩ }
        { exact hcp_neg lt ((hex.2.2 lt).mpr (Or.inl ⟨hlt_p, hlt⟩)) }
      · by_cases hlt_p : lt = ⟨vp, false⟩
        { subst hlt_p; obtain ⟨idx, hg⟩ := hvp_both true; exact ⟨idx, hg⟩ }
        { exact hcp_neg lt ((hex.2.2 lt).mpr (Or.inr ⟨hlt_p, hlt⟩)) }
   cases hsk : R₁.steps[k]'hk with
   | axiomClause _ =>
      refine ⟨ss1, nLeT hl1 (nMulL _ (Nat.le_succ _)), hv1, hm1, fun j hj hge => ?_⟩
      by_cases hjk : R₁.steps.length - d' ≤ j; { exact hinv1 j hj hjk }
      { have heq : j = k := (by omega); subst heq; refine ⟨hcov_k, by rw [hsk]; trivial⟩ }
   | resolve v iL iR c =>
      obtain ⟨hiL, hiR, hstep_ex⟩ := rsStEx hk hsk; have hex := exI.mp hstep_ex; have hbk := And.intro hiL hiR
      have hc_props := rsPr R₁.valid (fun _ h => by cases h) hk
      have hnt_c : isTautology c = false := (by rw [hsk] at hc_props; exact hc_props.1)
      have hnd_c : c.Nodup := (by rw [hsk] at hc_props; exact hc_props.2)
      have hc_len : c.length ≤ n := cLenNd hnt_c hnd_c
      obtain ⟨iL', cL', hgL, hceqL, hntL', hndL'⟩ := hfwd iL (Nat.lt_trans hbk.1 hk)
      obtain ⟨iR', cR', hgR, hceqR, hntR', hndR'⟩ := hfwd iR (Nat.lt_trans hbk.2 hk); have hgL1 := pPref prev0 ss1 hgL
      have hgR1 := pPref prev0 ss1 hgR
      have hc_neg : ∀ lt ∈ c, ∃ idx : Nat, optAt prev1 idx = some (Sum.inl [litNeg lt]) :=
        fun lt hlt => hcov_k lt (by rw [hsk]; exact hlt)
      have hv_act : v ∈ activeResVars R₁.steps := mAV.mpr ⟨iL, iR, c, hsk ▸ List.getElem_mem hk⟩
      have hc_act : ∀ lt ∈ c, lt.var ∈ activeResVars R₁.steps := fun lt hlt =>
        cVSub R₁ k hk _ (gEl hk) lt (by simp [hsk]; exact hlt)
      have hv_notin_c : ∀ lt ∈ c, lt.var ≠ v := rvNotIn
        (rsPr R₁.valid (fun _ h => by cases h) (Nat.lt_trans hbk.1 hk)).1
        (rsPr R₁.valid (fun _ h => by cases h) (Nat.lt_trans hbk.2 hk)).1 hstep_ex
      have hcL_act : ∀ lt ∈ cL', lt.var ∈ activeResVars R₁.steps := fun lt hlt => by
        by_cases hlv : lt = ⟨v, true⟩; { subst hlv; exact hv_act }
        { exact hc_act lt ((hex.2.2 lt).mpr (Or.inl ⟨hlv, (csI.mp hceqL lt).mp hlt⟩)) }
      have hcR_act : ∀ lt ∈ cR', lt.var ∈ activeResVars R₁.steps := fun lt hlt => by
        by_cases hlv : lt = ⟨v, false⟩; { subst hlv; exact hv_act }
        { exact hc_act lt ((hex.2.2 lt).mpr (Or.inr ⟨hlv, (csI.mp hceqR lt).mp hlt⟩)) }
      obtain ⟨ssT, hlT, hvT, hmT, iT, hgT⟩ := pStU π cnf prev1 iL' cL' ⟨v, true⟩ hgL1 hntL' hndL'
        ((csI.mp hceqL _).mpr hex.1) c (fun lt hlt => by
         by_cases hlv : lt = ⟨v, true⟩; exact Or.inl hlv
         exact Or.inr ((hex.2.2 lt).mpr (Or.inl ⟨hlv, (csI.mp hceqL lt).mp hlt⟩)))
        hv_notin_c hc_neg
      set prev2 := piP0Exec prev1 ssT
      have hc_neg2 : ∀ lt ∈ c, ∃ idx : Nat, optAt prev2 idx = some (Sum.inl [litNeg lt]) := fun lt hlt =>
        let ⟨idx, hg⟩ := hc_neg lt hlt; ⟨idx, pPref prev1 ssT hg⟩
      obtain ⟨ssF, hlF, hvF, hmF, iF, hgF⟩ := pStU π cnf prev2 iR' cR' ⟨v, false⟩ (pPref prev1 ssT hgR1) hntR' hndR'
        ((csI.mp hceqR _).mpr hex.2.1) c (fun lt hlt => by
         by_cases hlv : lt = ⟨v, false⟩; exact Or.inl hlv
         exact Or.inr ((hex.2.2 lt).mpr (Or.inr ⟨hlv, (csI.mp hceqR lt).mp hlt⟩)))
        hv_notin_c hc_neg2
      have hl_mul : c.length * (n + 2) ≤ n * (n + 2) := nMulR _ hc_len; refine ⟨ss1 ++ (ssT ++ ssF), (by
        simp only [lLenA]
        rw [show 2 * n * (n + 2) * (d' + 1) = 2 * n * (n + 2) * d' + n * (n + 2) + n * (n + 2) by ring]
        omega),
        (by rw [pvApp, pvApp]; exact (bAnd _ _).mpr ⟨hv1, (bAnd _ _).mpr ⟨hvT, hvF⟩⟩),
        (by
          rw [pmApp, pmApp]; exact (bAnd _ _).mpr ⟨hm1,
           (bAnd _ _).mpr ⟨hmT _ (fun lt hlt => decide_eq_true (hcL_act lt hlt)) (fun lt hlt => decide_eq_true
             (hc_act lt hlt)),
            hmF _ (fun lt hlt => decide_eq_true (hcR_act lt hlt)) (fun lt hlt => decide_eq_true (hc_act lt hlt))⟩⟩),
        fun j hj hge => ?_⟩
      by_cases hjk : R₁.steps.length - d' ≤ j
      · obtain ⟨ha, hb⟩ := hinv1 j hj hjk; refine ⟨fun lt hlt => let ⟨idx, hg⟩ := ha lt hlt
          ⟨idx, by rw [peApp]; exact pPref prev1 (ssT ++ ssF) hg⟩, ?_⟩
        cases hsj : R₁.steps[j]'hj with
        | axiomClause _ => trivial
        | resolve u _ _ _ =>
          rw [hsj] at hb; intro b; obtain ⟨idx, hg⟩ := hb b
          exact ⟨idx, by rw [peApp]; exact pPref prev1 (ssT ++ ssF) hg⟩
      · have heq : j = k := (by omega); subst heq; refine ⟨fun lt hlt => let ⟨idx, hg⟩ := hcov_k lt hlt
          ⟨idx, by rw [peApp]; exact pPref prev1 (ssT ++ ssF) hg⟩, ?_⟩
        rw [hsk]; intro b; cases b; { exact ⟨iF, by rw [peApp, peApp]; exact hgF⟩ }
        { exact ⟨iT, by rw [peApp, peApp]; exact pPref prev2 ssF hgT⟩ }
private theorem pLem49 {n : Nat} (π : VarOrder n) (cnf : CNF n) (x₁ : Fin n) (cut : Nat)
   (hcut_eq : cut = (π.toFun x₁).val + 1) {cnf1 : CNF n} (R₁ : ConnectedResProof cnf1)
   (hvars_cut : ∀ v ∈ activeResVars R₁.steps, v ≠ x₁ ∧ cut ≤ (π.toFun v).val) (unitLookup : Lit n → Nat × Clause n)
   (prev : List (PiP0Line n)) (hax : ∀ ax ∈ usedAxioms R₁.steps, ∃ i : Nat, ∃ c' : Clause n, optAt prev i = some
   (Sum.inl c') ∧ clauseSetEq c' ax = true ∧ isTautology c' = false ∧ c'.Nodup) (hunits : ∀ v ∈ activeResVars
   R₁.steps, ∀ b : Bool, optAt prev (unitLookup ⟨v, b⟩).1 = some (Sum.inl (unitLookup ⟨v, b⟩).2) ∧ HLift (some x₁)
   [⟨v, b⟩] (unitLookup ⟨v, b⟩).2) : ∃ ss : List (PiP0Step n), ss.length ≤ 4 * (n + 2) * (n + 2) * R₁.steps.length ∧
   piP0StepsValid π cnf prev ss = true ∧ piP0StepsVarMask (fun v => decide (v ∈ activeResVars R₁.steps)) ss = true ∧
   ∀ v ∈ activeResVars R₁.steps, ∀ b : Bool, ∃ idx : Nat, optAt (piP0Exec prev ss) idx = some (Sum.inl [⟨v, b⟩]) := by
 obtain ⟨ssF, hlF, hvF, hmF, hcovF⟩ :=
   pFwd π cnf x₁ cut hcut_eq R₁ hvars_cut unitLookup R₁.steps.length (Nat.le_refl _) prev hax hunits
 obtain ⟨ssR, hlR, hvR, hmR, hinvR⟩ := pRev π cnf R₁ (piP0Exec prev ssF) hcovF R₁.steps.length (Nat.le_refl _)
 refine ⟨ssF ++ ssR, ?_, by rw [pvApp]; exact (bAnd _ _).mpr ⟨hvF, hvR⟩,
   by rw [pmApp]; exact (bAnd _ _).mpr ⟨hmF, hmR⟩, fun v hv b => ?_⟩
 · have hsum : (2 * n + 3) + 2 * n * (n + 2) ≤ 4 * (n + 2) * (n + 2) := (by nlinarith)
   have hmul := nMulR R₁.steps.length hsum; simp only [lLenA]; nlinarith
 · obtain ⟨iL, iR, c, hmem⟩ := mAV.mp hv
   obtain ⟨j, hj, hget⟩ := lMemGEI.mp hmem; have hres := (hinvR j hj (by simp)).2; rw [hget] at hres
   simpa only [peApp] using hres b
private theorem hlUCases {n : Nat} {x₁ : Fin n} {l : Lit n} {cLift : Clause n} (hl : HLift (some x₁) [l] cLift)
   (hnd : cLift.Nodup) : (⟨x₁, true⟩ ∉ cLift ∧ cLift = [l]) ∨ ⟨x₁, true⟩ ∈ cLift := by
 by_cases hm : (⟨x₁, true⟩ : Lit n) ∈ cLift; { exact Or.inr hm }
 · left; refine ⟨hm, ?_⟩; have hl_m : l ∈ cLift := hl.1 l mSelf
   have hall : ∀ z ∈ cLift, z = l := fun z hz => by
    rcases hl.2 z hz with h1 | rfl; exact lMemS.mp h1; exact absurd hz hm
   exact eqSing hnd hl_m hall
private theorem pDelStrip {n : Nat} (π : VarOrder n) (cnf : CNF n) (S_acc : List (Fin n)) (prev : List (PiP0Line n))
  (axIdx : Nat) (ax1 : Clause n) (hax : optAt prev axIdx = some (Sum.inl ax1)) (hnt : isTautology ax1 = false)
  (hnd : ax1.Nodup) (hunits : ∀ v ∈ S_acc, ∀ b : Bool, ∃ idx : Nat, optAt prev idx = some (Sum.inl [⟨v, b⟩])) : ∃ ss
  : List (PiP0Step n), ss.length ≤ ax1.length * (n + 2) ∧ piP0StepsValid π cnf prev ss = true ∧
  (∀ U : Fin n → Bool, (∀ lt ∈ ax1, U lt.var = true) → piP0StepsVarMask U ss = true) ∧ ∃ outIdx out, optAt
  (piP0Exec prev ss) outIdx = some (Sum.inl out) ∧ isTautology out = false ∧ out.Nodup ∧
  (∀ lt, lt ∈ out ↔ lt ∈ ax1 ∧ lt.var ∉ S_acc) := by
 set dropLits := ax1.filter (fun lt => decide (lt.var ∈ S_acc))
 have hdl_len : dropLits.length ≤ ax1.length := lFilt _ _
 have hdl_u : ∀ lt ∈ dropLits, ∃ idx : Nat, optAt prev idx = some (Sum.inl [litNeg lt]) := fun lt hlt =>
  hunits lt.var (dEqT.mp (lMemF.mp hlt).2) (!lt.sign)
 obtain ⟨us, hul, hus, hucov⟩ := exStripU dropLits hdl_u
 have hu_spec : ∀ (uC : Clause n) (uLit : Lit n), uC = [uLit] →
   uLit ∈ uC ∧ (∀ kl : Lit n, none = some kl → kl.var ≠ uLit.var) ∧
   ∀ lt ∈ uC, lt = uLit ∨ (none = some lt ∧ (π.toFun lt.var).val < (π.toFun uLit.var).val) :=
  fun uC uLit heq => ⟨heq ▸ lMemS.mpr rfl, (fun _ hk => by cases hk), fun lt hlt => Or.inl (lMemS.mp (heq ▸ hlt))⟩
 obtain ⟨ss, hsl, hv, outIdx, out, ho, hnt_o, hnd_o, _, hsub_o, hcov_o, hno_o, hm⟩ :=
  pStLp π cnf none (fun uC uLit => uC = [uLit]) hu_spec us prev axIdx ax1 hax hnt hnd
   (fun _ hk => by cases hk) fun x hx => ⟨(hus x hx).1, (hus x hx).2.1⟩
 refine ⟨ss, nLeT hsl (by rw [hul]; exact nMulR _ hdl_len), hv,
  fun U hU => hm U (fun x hx => by
   obtain ⟨_, _, lt, hlt, hneg⟩ := hus x hx; rw [hneg, litNeg_var]; exact hU lt (lMemF.mp hlt).1) hU,
  outIdx, out, ho, hnt_o, hnd_o, fun lt => ⟨fun hlt => ⟨hsub_o lt hlt, fun hmS => by
   have hmd : lt ∈ dropLits := lMemF.mpr ⟨hsub_o lt hlt, decide_eq_true hmS⟩; obtain ⟨x, hx, hx_eq⟩ := hucov lt hmd
   have heq_neg : litNeg x.2.2 = lt := (by rw [hx_eq, litNeg_litNeg])
   exact hno_o x hx (heq_neg ▸ hlt)⟩, fun ⟨hlt, hnS⟩ => by
   rcases hcov_o lt hlt with ho' | ⟨x, hx, rfl⟩; { exact ho' }
   · obtain ⟨_, _, lt0, hlt0, hneg⟩ := hus x hx; have hlt_eq : litNeg x.2.2 = lt0 := (by rw [hneg, litNeg_litNeg])
     rw [hlt_eq] at hnS; exact absurd (dEqT.mp (lMemF.mp hlt0).2) hnS⟩⟩
private theorem dRPAv {n : Nat} {cnf : CNF n} (S : Fin n → Bool) (R : ConnectedResProof cnf)
   (hax_pos : ∃ ax ∈ usedAxioms R.steps, ax.any (fun lt => !(S lt.var)) = true) : ∃ D : ConnectedResProof
   (delCNF S cnf), (∀ U : Fin n → Bool, resCountIn U D.steps ≤ resCountIn (fun v => U v && !(S v)) R.steps) ∧
   (∀ v, v ∈ activeResVars D.steps → v ∈ activeResVars R.steps ∧ S v = false) ∧ (∀ ax ∈ usedAxioms D.steps, ∃ orig ∈
   usedAxioms R.steps, orig.any (fun lt => !(S lt.var)) = true ∧ ax = delClause S orig) ∧ activeResVars D.steps ≠ []
   := by
 obtain ⟨D, hrc, hax⟩ := delResProof_exists S R hax_pos; refine ⟨D, hrc, fun v hv => ?_, hax, ?_⟩
 · have hpos := rcPosM hv; have hle := nLeT hpos (hrc (fun u => decide (u = v)))
   have hSv : S v = false := by
    cases hS : S v; rfl
    suffices h0 : ∀ ls : List (ResStep n), resCountIn (fun u => decide (u = v) && !(S u)) ls = 0 by
     rw [h0] at hle; cases hle
    intro ls; induction ls with
    | nil => rfl
    | cons s ss ih => cases s with
     | axiomClause _ => exact ih
     | resolve u _ _ _ => dsimp only [resCountIn]; by_cases hu : u = v <;> simp [hu, hS, ih]
   refine ⟨?_, hSv⟩; by_contra hnot
   suffices h0 : ∀ ls : List (ResStep n), v ∉ activeResVars ls →
     resCountIn (fun u => decide (u = v) && !(S u)) ls = 0 from absurd (h0 R.steps hnot) (by omega)
   intro ls hnv; induction ls with
   | nil => rfl
   | cons s ss ih => cases s with
    | axiomClause _ => exact ih fun hm => hnv (mAV.mpr
      (match mAV.mp hm with | ⟨a, b, c0, hs0⟩ => ⟨a, b, c0, mCons _ hs0⟩))
    | resolve u iL iR c =>
      have ih' := ih fun hm => hnv (mAV.mpr (match mAV.mp hm with | ⟨a, b, c0, hs0⟩ => ⟨a, b, c0, mCons _ hs0⟩))
      dsimp only [resCountIn]; by_cases hu : u = v; { subst hu; exact absurd (mAV.mpr ⟨iL, iR, c, mSelf⟩) hnv }
      { simp [hu, ih'] }
 · intro heq; have hno_res : ∀ v iL iR c, .resolve v iL iR c ∈ D.steps → False := fun v iL iR c hm => by
    have := mAV.mpr ⟨iL, iR, c, hm⟩; rw [heq] at this; cases this
   cases hlast : D.steps.getLast D.nonempty with
   | resolve v iL iR c => exact hno_res v iL iR c (hlast ▸ lGLMem D.nonempty)
   | axiomClause c =>
     have hc_nil : c = [] := (by have := D.last_nil; rw [hlast] at this; exact this)
     have hcm : ([] : Clause n) ∈ usedAxioms D.steps := mUA.mpr (hc_nil ▸ hlast ▸ lGLMem D.nonempty)
     obtain ⟨orig, _, hany, hdel⟩ := hax [] hcm; obtain ⟨lt, hlt, hS⟩ := lAny.mp hany
     have hm : lt ∈ delClause S orig := lMemF.mpr ⟨hlt, hS⟩; rw [← hdel] at hm; cases hm
private theorem rcEqAct {n : Nat} : ∀ steps : List (ResStep n), resCount steps = resCountIn
  (fun v => decide (v ∈ activeResVars steps)) steps := by
 intro steps; suffices h : ∀ (ss : List (ResStep n)) (U : Fin n → Bool),
   (∀ v, (∃ iL iR c, .resolve v iL iR c ∈ ss) → U v = true) → resCount ss = resCountIn U ss from
  h steps _ fun v hm => decide_eq_true (mAV.mpr hm)
 intro ss U hU; induction ss with
 | nil => rfl
 | cons s ss ih => cases s with
  | axiomClause _ => exact ih fun v hv => hU v (let ⟨a, b, c, hm⟩ := hv; ⟨a, b, c, mCons _ hm⟩)
  | resolve v iL iR c =>
    have hUv := hU v ⟨iL, iR, c, mSelf⟩
    have ih' := ih fun w hw => hU w (let ⟨a, b, c0, hm⟩ := hw; ⟨a, b, c0, mCons _ hm⟩)
    simp only [resCount, resCountIn, hUv, ↓reduceIte] at ih' ⊢; rw [ih']
private theorem nilNotUA {n : Nat} {cnf : CNF n} (R : ConnectedResProof cnf) (hpos : 1 ≤ resCount R.steps) :
  ([] : Clause n) ∉ usedAxioms R.steps := fun hm => by
 have ⟨hl1, _⟩ := connNilAx R hm; cases h : R.steps with
 | nil => exact R.nonempty h
 | cons s ss =>
   have htn : ss = [] := List.length_eq_zero_iff.mp (by rw [h, lLenC] at hl1; omega); subst htn; cases s with
   | axiomClause _ => simp [h, resCount, resCountIn] at hpos
   | resolve _ iL iR _ =>
    have hb := resStepsValid_parents_lt (prev := []) R.valid (i := 0) (by simp [h]); simp [h] at hb
private theorem rcPosNe {n : Nat} {steps : List (ResStep n)} (hne : activeResVars steps ≠ []) : 1 ≤ resCount steps := by
 cases ha : activeResVars steps with
 | nil => exact absurd ha hne
 | cons v _ => have hpos := rcPosM (ha ▸ mSelf); exact nLeT hpos (rcMono (fun _ _ => rfl) steps)
private theorem pAxEmit {n : Nat} (π : VarOrder n) (cnf : CNF n) (U : Fin n → Bool) : ∀ (axs : List (Clause n))
  (prev : List (PiP0Line n)), (∀ ax ∈ axs, isTautology ax = false ∧ ax.Nodup ∧ cnf.any (fun c => clauseSetEq ax c) =
  true ∧ ∀ lt ∈ ax, U lt.var = true) → ∃ ss : List (PiP0Step n), ss.length = axs.length ∧ piP0StepsValid π cnf prev
  ss = true ∧ piP0StepsVarMask U ss = true ∧ ∀ ax ∈ axs, ∃ idx : Nat, optAt (piP0Exec prev ss) idx = some
  (Sum.inl ax)
 | [], prev, _ => ⟨[], rfl, rfl, rfl, fun _ h => by cases h⟩
 | ax :: rest, prev, hax => by
   have ha0 := hax ax mSelf; set step : PiP0Step n := .axiomClause ax
   have hsv : step.isValid π cnf prev = true := by
    simp only [step, PiP0Step.isValid, ha0.1, decide_eq_true ha0.2.1, ha0.2.2.1, Bool.not_false, Bool.and_true]
   obtain ⟨ss2, hl2, hv2, hm2, hcov2⟩ := pAxEmit π cnf U rest (prev ++ [Sum.inl ax]) fun a ha => hax a (mCons _ ha)
   refine ⟨step :: ss2, (by simp [hl2]), (by rw [piP0StepsValid]; exact (bAnd _ _).mpr ⟨hsv, hv2⟩),
    (by simp only [step, piP0StepsVarMask, bAnd, lAll]; exact ⟨fun lt hlt => ha0.2.2.2 lt hlt, hm2⟩), fun a ha => ?_⟩
   rcases lMemC.mp ha with rfl | hrest; { exact ⟨prev.length, pPref (prev ++ [Sum.inl a]) ss2 (by rw [gHere])⟩ }
   { exact hcov2 a hrest }
private theorem pS4Lp {n : Nat} (π : VarOrder n) (cnf : CNF n) (x₁ : Fin n) (x1Idx : Nat) (U : Fin n → Bool)
  (hUx1 : U x₁ = true) : ∀ (axs : List (Clause n)) (prev : List (PiP0Line n)), optAt prev x1Idx = some
  (Sum.inl [⟨x₁, true⟩]) → (∀ orig ∈ axs, (∃ idx : Nat, optAt prev idx = some (Sum.inl orig)) ∧ isTautology orig =
  false ∧ orig.Nodup ∧ ∀ lt ∈ orig, U lt.var = true) → ∃ ss : List (PiP0Step n), ss.length ≤ axs.length * (n + 2) ∧
  piP0StepsValid π cnf prev ss = true ∧ piP0StepsVarMask U ss = true ∧ ∀ orig ∈ axs, ∃ idx cLift, optAt
  (piP0Exec prev ss) idx = some (Sum.inl cLift) ∧ HLift (some x₁) (delClause (fun v => decide (v = x₁)) orig) cLift
  ∧ isTautology cLift = false ∧ cLift.Nodup ∧
  ((⟨x₁, true⟩ : Lit n) ∉ orig → ∀ lt, lt ∈ cLift ↔ lt ∈ orig.filter (fun l => l != ⟨x₁, false⟩))
 | [], prev, _, _ => ⟨[], Nat.zero_le _, rfl, rfl, fun _ h => by cases h⟩
 | orig :: rest, prev, hx1, haxs => by
   have ho0 := haxs orig mSelf; obtain ⟨iOrig, hgOrig⟩ := ho0.1; by_cases hneg : memBool ⟨x₁, false⟩ orig = true
   · have hneg_mem : (⟨x₁, false⟩ : Lit n) ∈ orig := mbIff.mp hneg
     let out1 := orig.filter (fun lt => lt != ⟨x₁, false⟩)
     have hres1 : exactResValid [⟨x₁, true⟩] orig x₁ out1 = true := exI.mpr
       ⟨lMemS.mpr rfl, hneg_mem, fun lt => by
         simp only [out1, lMemF, bNe, ne_eq, lMemS]; constructor; { rintro ⟨hlt, hne⟩; exact Or.inr ⟨hne, hlt⟩ }
         · rintro (⟨hne, rfl⟩ | ⟨hne, hlt⟩); exact absurd rfl hne; exact ⟨hlt, hne⟩⟩
     have hnt1 : isTautology out1 = false := iTautF.mpr fun z h1 h2 =>
       iTautF.mp ho0.2.1 z (lMemF.mp h1).1 (lMemF.mp h2).1
     have hnd1 : out1.Nodup := ho0.2.2.1.filter _
     obtain ⟨hl1, hv1, hg1, hm1⟩ := pLrnD π cnf prev (a := true) hx1 hgOrig
       (ntSing _) ho0.2.1 hnt1 hnd1 (by simp only [↓reduceIte]; exact hres1) (fun lt hlt hne => by
         rw [lMemS.mp hlt] at hne; exact absurd rfl hne)
     set step1 := pDPr π (fTgt out1 x₁ true) prev.length n (Nat.le_refl n) ++
       [.learnClause x1Idx iOrig (prev.length + n) x₁ true out1]
     set prev1 := piP0Exec prev step1; obtain ⟨ss2, hl2, hv2, hm2, hcov2⟩ := pS4Lp π cnf x₁ x1Idx U hUx1 rest prev1
       (pPref prev step1 hx1) fun o ho =>
         let ⟨⟨io, hgo⟩, hrest⟩ := haxs o (mCons _ ho)
         ⟨⟨io, pPref prev step1 hgo⟩, hrest⟩
     have hpos_not : (⟨x₁, true⟩ : Lit n) ∉ orig := fun hp =>
       iTautF.mp ho0.2.1 ⟨x₁, true⟩ hp hneg_mem
     have hl_orig : HLift (some x₁) (delClause (fun v => decide (v = x₁)) orig) out1 :=
       ⟨fun lt hlt => by
         have hf := lMemF.mp hlt; refine lMemF.mpr ⟨hf.1, bNe.mpr fun heq => ?_⟩
         rw [heq] at hf; simp at hf,
        fun lt hlt => Or.inl (lMemF.mpr ⟨(lMemF.mp hlt).1, by
          simp only [bNeT, dEqF]; intro hve; have hne := bNe.mp (lMemF.mp hlt).2
          rcases lt with ⟨lv, (_ | _)⟩ <;> dsimp only at hve <;> subst hve; { exact hne rfl }
          · exact hpos_not (lMemF.mp hlt).1⟩)⟩
     refine ⟨step1 ++ ss2, (by simp only [lLenA, hl1, lLenC, Nat.succ_mul]; omega),
       (by rw [pvApp]; exact (bAnd _ _).mpr ⟨hv1, hv2⟩),
       (by rw [pmApp]; exact (bAnd _ _).mpr ⟨hm1 U hUx1 (fun lt hlt => ho0.2.2.2 lt (lMemF.mp hlt).1), hm2⟩),
       fun o ho => ?_⟩
     rcases lMemC.mp ho with rfl | hrest
     · exact ⟨prev.length + n + 1, out1, (by dsimp only [optAt] at hg1 ⊢; rw [peApp]; exact pPref prev1 ss2 hg1),
         hl_orig, hnt1, hnd1, fun _ _ => Iff.rfl⟩
     { obtain ⟨idx, cL, hg, rest⟩ := hcov2 o hrest; exact ⟨idx, cL, by simpa [optAt, prev1, peApp] using hg, rest⟩ }
   · have hneg_not : (⟨x₁, false⟩ : Lit n) ∉ orig := fun h => absurd (mbIff.mpr h) hneg
     obtain ⟨ss2, hl2, hv2, hm2, hcov2⟩ := pS4Lp π cnf x₁ x1Idx U hUx1 rest prev hx1 fun o ho => haxs o (mCons _ ho)
     have hl_orig : HLift (some x₁) (delClause (fun v => decide (v = x₁)) orig) orig :=
       ⟨fun lt hlt => (lMemF.mp hlt).1, fun lt hlt => by
         by_cases hve : lt.var = x₁
         · rcases lt with ⟨lv, (_ | _)⟩
           { dsimp only at hve; subst hve; exact absurd hlt hneg_not }; { right; exact congrArg (Lit.mk · true) hve }
         · exact Or.inl (lMemF.mpr ⟨hlt, by simp [hve]⟩)⟩
     exact ⟨ss2, nLeT hl2 (by simp only [lLenC, Nat.succ_mul]; omega), hv2, hm2,
       fun o ho => (lMemC.mp ho).elim (fun heq => heq ▸ ⟨iOrig, orig,
         pPref prev ss2 hgOrig, hl_orig, ho0.2.1, ho0.2.2.1,
         fun _ lt => ⟨fun hlt => lMemF.mpr ⟨hlt, bNe.mpr fun h => hneg_not (h ▸ hlt)⟩,
           fun hlt => (lMemF.mp hlt).1⟩⟩) (hcov2 o)⟩
private theorem pS5Pr {n : Nat} (π : VarOrder n) (cnf_ψ : CNF n) (x₁ : Fin n) (U_hi : Fin n → Bool)
  (S_acc : List (Fin n)) (S_mask : Fin n → Bool) (hSm_eq : ∀ v, S_mask v = (decide (v = x₁) || decide (v ∈ S_acc)))
  : ∀ (axs : List (Clause n)) (prev : List (PiP0Line n)),
  (∀ v ∈ S_acc, ∀ b : Bool, ∃ idx : Nat, optAt prev idx = some (Sum.inl [⟨v, b⟩])) → (∀ ax ∈ axs, ∃ orig, delClause
  (fun v => decide (v = x₁)) orig ∈ cnf_ψ ∧ isTautology orig = false ∧ orig.Nodup ∧
  (∀ lt ∈ orig, lt.var ≠ x₁ → U_hi lt.var = true) ∧ ax = delClause S_mask orig) → ∃ ss : List (PiP0Step n),
  ss.length ≤ axs.length * ((n + 1) * (n + 2) + 1) ∧ piP0StepsValid π cnf_ψ prev ss = true ∧ piP0StepsVarMask U_hi
  ss = true ∧ ∀ ax ∈ axs, ∃ idx : Nat, ∃ cLift : Clause n, optAt (piP0Exec prev ss) idx = some (Sum.inl cLift) ∧
  HLift none ax cLift ∧ isTautology cLift = false ∧ cLift.Nodup
 | [], prev, _, _ => ⟨[], Nat.zero_le _, rfl, rfl, fun _ h => by cases h⟩
 | ax :: rest, prev, hunits, haxs => by
   obtain ⟨orig, hmem_ψ, hnt_o, hnd_o, hUo, heq_ax⟩ := haxs ax mSelf
   set ax1 := delClause (fun v => decide (v = x₁)) orig; have hprops1 := dClP (fun v => decide (v = x₁)) hnt_o hnd_o
   have hlen1 : ax1.length ≤ n := cLenNd hprops1.1 hprops1.2
   have hU1 : ∀ lt ∈ ax1, U_hi lt.var = true := fun lt hlt =>
     let hf := lMemF.mp hlt; hUo lt hf.1 fun heq => by rw [heq] at hf; simp at hf
   set step0 : PiP0Step n := .axiomClause ax1; have hsv0 : step0.isValid π cnf_ψ prev = true := by
     dsimp only [step0, PiP0Step.isValid]; rw [hprops1.1, decide_eq_true hprops1.2]
     exact (bAnd _ _).mpr ⟨rfl, lAny.mpr ⟨ax1, hmem_ψ, csRefl ax1⟩⟩
   set prev1 := prev ++ [Sum.inl ax1]
   have hax1_get : optAt prev1 prev.length = some (Sum.inl ax1) := (by dsimp only [optAt, prev1]; rw [gHere])
   have hunits1 : ∀ v ∈ S_acc, ∀ b : Bool, ∃ idx : Nat, optAt prev1 idx = some (Sum.inl [⟨v, b⟩]) :=
     fun v hv b => let ⟨idx, hg⟩ := hunits v hv b; ⟨idx, gAppLS _ hg⟩
   obtain ⟨ss_s, hl_s, hv_s, hm_s, oIdx, cLift, ho_s, hnt_s, hnd_s, hsub_s⟩ :=
     pDelStrip π cnf_ψ S_acc prev1 prev.length ax1 hax1_get hprops1.1 hprops1.2 hunits1
   set prev2 := piP0Exec prev1 ss_s
   have hunits2 : ∀ v ∈ S_acc, ∀ b : Bool, ∃ idx : Nat, optAt prev2 idx = some (Sum.inl [⟨v, b⟩]) :=
     fun v hv b => let ⟨idx, hg⟩ := hunits1 v hv b; ⟨idx, pPref prev1 ss_s hg⟩
   obtain ⟨ss_r, hl_r, hv_r, hm_r, hcov_r⟩ := pS5Pr π cnf_ψ x₁ U_hi S_acc S_mask hSm_eq
     rest prev2 hunits2 fun a ha => haxs a (mCons _ ha)
   have hl_lift : HLift none ax cLift := fun lt => by
     rw [hsub_s lt, heq_ax]; simp only [ax1, delClause, lMemF, bNeT, hSm_eq, Bool.or_eq_false_iff, dEqF]; tauto
   have hl_mul : ax1.length * (n + 2) ≤ n * (n + 2) := nMulR _ hlen1
   refine ⟨step0 :: (ss_s ++ ss_r), (by simp only [lLenC, lLenA, Nat.succ_mul]; nlinarith),
     (by rw [piP0StepsValid, pvApp]; exact (bAnd _ _).mpr ⟨hsv0, (bAnd _ _).mpr ⟨hv_s, hv_r⟩⟩),
     (by
       simp only [step0, piP0StepsVarMask, pmApp, bAnd, lAll]
       exact ⟨fun lt hlt => hU1 lt hlt, hm_s U_hi hU1, hm_r⟩), fun a ha => ?_⟩
   rcases lMemC.mp ha with rfl | hrest
   · exact ⟨oIdx, cLift, (by dsimp only [optAt] at ho_s ⊢; rw [piP0Exec, peApp]; exact pPref prev2 ss_r ho_s),
      hl_lift, hnt_s, hnd_s⟩
   · obtain ⟨idx, cL, hg, rest_h⟩ := hcov_r a hrest
     exact ⟨idx, cL, by simpa only [optAt, piP0Exec, step0, PiP0Step.line, peApp, prev1] using hg, rest_h⟩
private theorem pS9Lp {n : Nat} (π : VarOrder n) (cnf : CNF n) (x₁ : Fin n) (x1NegIdx : Nat) (U_all : Fin n → Bool)
  (hUx1 : U_all x₁ = true) : ∀ (vs : List (Fin n)) (prev : List (PiP0Line n)), optAt prev x1NegIdx = some
  (Sum.inl [⟨x₁, false⟩]) → (∀ v ∈ vs, v ≠ x₁ ∧ U_all v = true ∧ ∀ b : Bool, ∃ i cLift, optAt prev i = some
  (Sum.inl cLift) ∧ HLift (some x₁) [⟨v, b⟩] cLift ∧ isTautology cLift = false ∧ cLift.Nodup) → ∃ ss : List
  (PiP0Step n), ss.length ≤ 2 * vs.length * (n + 2) ∧ piP0StepsValid π cnf prev ss = true ∧ piP0StepsVarMask U_all
  ss = true ∧ ∀ v ∈ vs, ∀ b : Bool, ∃ idx : Nat, optAt (piP0Exec prev ss) idx = some (Sum.inl [⟨v, b⟩])
 | [], prev, _, _ => ⟨[], Nat.zero_le _, rfl, rfl, fun _ h => by cases h⟩
 | v :: rest, prev, hx1, hvs => by
   have hv0 := hvs v mSelf; obtain ⟨iF, cF, hgF, hlF, hntF, hndF⟩ := hv0.2.2 false
   have hcF_var : ∀ lt ∈ cF, U_all lt.var = true := fun lt hlt => by
     rcases hlF.2 lt hlt with h1 | rfl; rw [lMemS.mp h1]; exact hv0.2.1; exact hUx1
   obtain ⟨ssF, hlF_len, hvF, hmF, idxF, hgF_out⟩ := pStU π cnf prev iF cF ⟨v, false⟩ hgF hntF hndF
     (hlF.1 _ mSelf) [⟨x₁, true⟩] (fun lt hlt => by
      rcases hlF.2 lt hlt with h1 | rfl; exact Or.inl (lMemS.mp h1); exact Or.inr mSelf)
     (fun lt hlt => by rw [lMemS.mp hlt]; exact hv0.1.symm)
     (fun lt hlt => by rw [lMemS.mp hlt]; exact ⟨x1NegIdx, hx1⟩)
   set prev1 := piP0Exec prev ssF; obtain ⟨iT, cT, hgT, hlT, hntT, hndT⟩ := hv0.2.2 true
   have hcT_var : ∀ lt ∈ cT, U_all lt.var = true := fun lt hlt => by
     rcases hlT.2 lt hlt with h1 | rfl; rw [lMemS.mp h1]; exact hv0.2.1; exact hUx1
   obtain ⟨ssT, hlT_len, hvT, hmT, idxT, hgT_out⟩ := pStU π cnf prev1 iT cT ⟨v, true⟩
     (pPref prev ssF hgT) hntT hndT (hlT.1 _ mSelf) [⟨x₁, true⟩]
     (fun lt hlt => by
      rcases hlT.2 lt hlt with h1 | rfl; exact Or.inl (lMemS.mp h1); exact Or.inr mSelf)
     (fun lt hlt => by rw [lMemS.mp hlt]; exact hv0.1.symm)
     (fun lt hlt => by rw [lMemS.mp hlt]; exact ⟨x1NegIdx, pPref prev ssF hx1⟩)
   set prev2 := piP0Exec prev1 ssT
   obtain ⟨ssR, hlR, hvR, hmR, hcovR⟩ := pS9Lp π cnf x₁ x1NegIdx U_all hUx1 rest prev2
     (pPref prev1 ssT (pPref prev ssF hx1)) fun w hw =>
      let ⟨hne, hUw, hbw⟩ := hvs w (mCons _ hw)
      ⟨hne, hUw, fun b => let ⟨i, cL, hg, rest_h⟩ := hbw b
       ⟨i, cL, pPref prev1 ssT (pPref prev ssF hg), rest_h⟩⟩
   refine ⟨ssF ++ (ssT ++ ssR), (by simp only [lLenA, lLenC, lLenN] at hlF_len hlT_len hlR ⊢; nlinarith),
     (by rw [pvApp, pvApp]; exact (bAnd _ _).mpr ⟨hvF, (bAnd _ _).mpr ⟨hvT, hvR⟩⟩),
     (by
      rw [pmApp, pmApp]; exact (bAnd _ _).mpr
       ⟨hmF U_all hcF_var (fun lt hlt => by rw [lMemS.mp hlt]; exact hUx1),
        (bAnd _ _).mpr ⟨hmT U_all hcT_var (fun lt hlt => by rw [lMemS.mp hlt]; exact hUx1), hmR⟩⟩),
     fun w hw b => ?_⟩
   rcases lMemC.mp hw with rfl | hrest
   · cases b
     { exact ⟨idxF, (by rw [peApp, peApp]; exact pPref prev2 ssR (pPref prev1 ssT hgF_out))⟩ }
     { exact ⟨idxT, by rw [peApp, peApp]; exact pPref prev2 ssR hgT_out⟩ }
   { simpa only [peApp] using hcovR w hrest b }
private def SRProp (n : Nat) (π : VarOrder n) (m : Nat) : Prop :=
 ∀ (cnf : CNF n) (R : ConnectedResProof cnf), 1 ≤ resCount R.steps → resCount R.steps ≤ m → ∃ ss : List (PiP0Step n),
  ss.length ≤ 32 * (n + 2) ^ 3 * (resCount R.steps) ^ 2 ∧ piP0StepsValid π (usedAxioms R.steps) [] ss = true ∧
  piP0StepsVarMask (fun v => decide (v ∈ activeResVars R.steps)) ss = true ∧ ∀ v ∈ activeResVars R.steps, ∀ b : Bool,
  ∃ i : Nat, optAt (piP0Exec [] ss) i = some (Sum.inl [⟨v, b⟩])
private theorem rcDSub {n : Nat} (U V W : Fin n → Bool) (ls : List (ResStep n)) (hd : ∀ v, !(U v && V v) = true)
  (hUV : ∀ v, (U v || V v) = true → W v = true) : resCountIn U ls + resCountIn V ls ≤ resCountIn W ls := by
 have := rcDisj hd ls; have := rcMono hUV ls; omega
private theorem s5Len {n uaLen ssiLen sspLen sssLen piRc M M' lRest : Nat} (hua : uaLen ≤ 2 * piRc + 1)
  (hpi : 1 ≤ piRc) (_hn1 : 1 ≤ n + 2) (hlp : sspLen ≤ uaLen * ((n + 1) * (n + 2) + 1) + (n + 1))
  (hls : sssLen ≤ ssiLen) (hsi : ssiLen ≤ 32 * (n + 2) ^ 3 * piRc ^ 2) (hadd : piRc + M' ≤ M)
  (hlr : lRest ≤ 32 * (n + 2) ^ 3 * M' ^ 2 + 4 * (n + 2) ^ 2 * M') : sspLen + (sssLen + lRest) ≤ 32 * (n + 2) ^ 3 *
  M ^ 2 + 4 * (n + 2) ^ 2 * M := by
 have hquad : piRc ^ 2 + M' ^ 2 ≤ M ^ 2 := (by rw [nPow2, nPow2, nPow2]; nlinarith)
 have h1 : uaLen * ((n + 1) * (n + 2) + 1) + (n + 1) ≤ (2 * piRc + 1) * (n + 2) ^ 2 + (n + 2) ^ 2 := by nlinarith
 have h2 : (2 * piRc + 1) * (n + 2) ^ 2 + (n + 2) ^ 2 ≤ 4 * (n + 2) ^ 2 * piRc := by nlinarith
 have hs1 : sspLen ≤ 4 * (n + 2) ^ 2 * piRc := nLeT hlp (nLeT h1 h2)
 have hs2 : 32 * (n + 2) ^ 3 * (piRc ^ 2 + M' ^ 2) ≤ 32 * (n + 2) ^ 3 * M ^ 2 := nMulL _ hquad
 have hs3 : 4 * (n + 2) ^ 2 * (piRc + M') ≤ 4 * (n + 2) ^ 2 * M := nMulL _ hadd; rw [Nat.mul_add] at hs2 hs3; omega
private theorem s5Lp {n : Nat} (π : VarOrder n) (m : Nat) (ih : ∀ m' < m, SRProp n π m') {cnf : CNF n}
  (R : ConnectedResProof cnf) (hRm : resCount R.steps ≤ m) (x₁ : Fin n) (hx1 : x₁ ∈ activeResVars R.steps)
  (cnf_ψ : CNF n) (U_hi : Fin n → Bool) (hUhi : ∀ v, U_hi v = (decide (v ∈ activeResVars R.steps) && !(v == x₁)))
  (hcnf_del : ∀ orig ∈ usedAxioms R.steps, orig.any (fun lt => !decide (lt.var = x₁)) = true → delClause
  (fun v => decide (v = x₁)) orig ∈ cnf_ψ) : ∀ (rem : Nat) (S_acc : List (Fin n)) (prev : List (PiP0Line n)),
  ((activeResVars R.steps).filter (fun v => !(decide (v = x₁) || decide (v ∈ S_acc)))).length ≤ rem →
  (∀ v ∈ S_acc, v ∈ activeResVars R.steps ∧ v ≠ x₁) →
  (∀ v ∈ S_acc, ∀ b : Bool, ∃ idx : Nat, optAt prev idx = some (Sum.inl [⟨v, b⟩])) →
  let S_mask := fun v => decide (v = x₁) || decide (v ∈ S_acc);
  let M := resCountIn (fun v => decide (v ∈ activeResVars R.steps) && !(S_mask v)) R.steps;
   ∃ ss : List (PiP0Step n), ss.length ≤ 32 * (n + 2) ^ 3 * M ^ 2 + 4 * (n + 2) ^ 2 * M ∧ piP0StepsValid π cnf_ψ prev
    ss = true ∧ piP0StepsVarMask U_hi ss = true ∧ ∀ v ∈ activeResVars R.steps, v ≠ x₁ → ∀ b : Bool, ∃ idx : Nat,
    optAt (piP0Exec prev ss) idx = some (Sum.inl [⟨v, b⟩])
 | rem, S_acc, prev, hrem, hS_sub, hunits => by
   intro S_mask M; set remList := (activeResVars R.steps).filter (fun v => !(S_mask v)); cases hf : remList with
   | nil =>
    refine ⟨[], Nat.zero_le _, rfl, rfl, fun v hv hne b => ?_⟩
    have hmemS : S_mask v = true := by
     by_contra hn
     have hn' : (!(S_mask v)) = true := by cases hs : S_mask v; rfl; exact absurd hs hn
     have : v ∈ remList := lMemF.mpr ⟨hv, hn'⟩; rw [hf] at this; cases this
    have hvS : v ∈ S_acc := by
     rcases (bOr _ _).mp hmemS with h1 | h2; { exact absurd (dEqT.mp h1) hne }; { exact dEqT.mp h2 }
    exact hunits v hvS b
   | cons w _ =>
    have hw_mem : w ∈ remList := hf ▸ mSelf; have hw_act := (lMemF.mp hw_mem).1; have hw_Sm : S_mask w = false := by
     have h2 := (lMemF.mp hw_mem).2; cases hs : S_mask w; rfl; rw [hs] at h2; cases h2
    obtain ⟨orig, horig, hany⟩ := exists_usedAxiom_outside_of_mem_activeResVars S_mask R.toResProof hw_act hw_Sm
    obtain ⟨Pi, hPi_rc, hPi_vars, hPi_ax, hPi_ne⟩ := dRPAv S_mask (tUAP R) ⟨orig, horig, hany⟩
    dsimp only [tUAP] at hPi_rc hPi_vars hPi_ax; have hPi_pos : 1 ≤ resCount Pi.steps := rcPosNe hPi_ne
    have hrc_x1 : 1 ≤ resCountIn (fun v => decide (v = x₁)) R.steps := rcPosM hx1
    have hx1_Sm : S_mask x₁ = true := (by simp [S_mask]); have hmPi_le : resCount Pi.steps ≤ M := by
     rw [rcEqAct Pi.steps]; refine nLeT (hPi_rc _) (rcMono (fun v hv => ?_) R.steps)
     simp only [bAnd, bNeT, dEqT] at hv; exact (bAnd _ _).mpr ⟨decide_eq_true (hPi_vars v hv.1).1, by simp [hv.2]⟩
    have hM_le_m1 : M ≤ resCount R.steps - 1 :=
     Nat.le_sub_of_add_le (nLeT (Nat.add_le_add_left hrc_x1 M)
      (rcDSub _ _ (fun _ => true) R.steps (fun v => by by_cases heq : v = x₁ <;> simp [heq, hx1_Sm]) (fun _ _ => rfl)))
    have hmPi_lt : resCount Pi.steps < m := (by omega)
    obtain ⟨ss_i, hl_i, hv_i, hm_i, hcov_i⟩ := ih (resCount Pi.steps) hmPi_lt (delCNF S_mask (usedAxioms R.steps))
     Pi hPi_pos (Nat.le_refl _)
    have hR_ax_props := uaPr [] R.steps R.valid
    obtain ⟨ss_p, hl_p, hv_p, hm_p, hcov_p⟩ := pS5Pr π cnf_ψ x₁ U_hi S_acc S_mask
     (fun _ => rfl) (usedAxioms Pi.steps) prev hunits fun ax hax => by
      obtain ⟨o, ho, ho_any, heq⟩ := hPi_ax ax hax; have hp := hR_ax_props o ho
      have ho_any_x1 : o.any (fun lt => !decide (lt.var = x₁)) = true := by
       obtain ⟨lt, hlt, hlS⟩ := lAny.mp ho_any; refine lAny.mpr ⟨lt, hlt, ?_⟩; simp only [bNeT, dEqF]; intro heq_v
       rw [heq_v] at hlS; simp [hx1_Sm] at hlS
      exact ⟨o, hcnf_del o ho ho_any_x1, hp.1, hp.2.1, fun lt hlt hnex => by
       rw [hUhi]; exact (bAnd _ _).mpr ⟨decide_eq_true (by
         obtain ⟨k, hk, hg⟩ := lMemGEI.mp (mUA.mp ho); exact cVSub R k hk _ (gEl hk) lt
           (by simp [hg]; exact hlt)), by simp [hnex]⟩, heq⟩
    set prev1 := piP0Exec prev ss_p
    have hcov_p' : ∀ c, (usedAxioms Pi.steps).any (fun ax => clauseSetEq c ax) = true →
      isTautology c = false → c.Nodup → (∀ lt ∈ c, 0 ≤ (π.toFun lt.var).val) →
      ∃ i : Nat, ∃ cLift : Clause n, optAt prev1 i = some (Sum.inl cLift) ∧ HLift none c cLift ∧
       isTautology cLift = false ∧ cLift.Nodup := fun c hc _ _ _ => by
     obtain ⟨ax, hax_mem, hceq⟩ := lAny.mp hc; obtain ⟨idx, cLift, hg, hlif, rest⟩ := hcov_p ax hax_mem
     exact ⟨idx, cLift, hg, (fun lt => (hlif lt).trans (csI.mp hceq lt).symm), rest⟩
    obtain ⟨ss_s, hl_s, hv_s, hm_s, hcov_s⟩ := pSplice π (usedAxioms Pi.steps) cnf_ψ prev1 none ss_i
     hv_i (pCZ π ss_i) hcov_p'
    set prev2 := piP0Exec prev1 ss_s; set S_acc' := S_acc ++ activeResVars Pi.steps
    set remList' := (activeResVars R.steps).filter (fun v => !(decide (v = x₁) || decide (v ∈ S_acc')))
    have hw_drop : ∃ w₀ ∈ remList, w₀ ∉ remList' := by
     cases hpi : activeResVars Pi.steps with
     | nil => exact absurd hpi hPi_ne
     | cons v₀ _ =>
       have hv0_mem : v₀ ∈ activeResVars Pi.steps := hpi ▸ mSelf; have hv0_R := hPi_vars v₀ hv0_mem
       refine ⟨v₀, lMemF.mpr ⟨hv0_R.1, by rw [hv0_R.2]; rfl⟩, fun hbad => ?_⟩; have hf2 := (lMemF.mp hbad).2
       simp only [bNeT, Bool.or_eq_false_iff, dEqF, S_acc'] at hf2; exact hf2.2 (lMemAR S_acc hv0_mem)
    have hrem_lt : remList'.length < rem := by
     obtain ⟨w₀, hw0_in, hw0_out⟩ := hw_drop; have hsub : ∀ z ∈ remList', z ∈ remList ∧ z ≠ w₀ := fun z hz => by
      have hf' := lMemF.mp hz; have hm' : z ∉ S_acc' := fun h => by simp [h] at hf'
      refine ⟨lMemF.mpr ⟨hf'.1, by
       simp only [S_mask, bNeT, Bool.or_eq_false_iff, dEqF] at hf' ⊢
       exact ⟨hf'.2.1, fun hS => hm' (lMemAL _ hS)⟩⟩, fun heq => hw0_out (heq ▸ hz)⟩
     have hlt1 : remList'.length < remList.length := by
      have hnd : remList'.Nodup := (nodup_activeResVars R.steps).filter _
      have hle := nodup_length_le_of_subset _ (remList.filter (fun z => decide (z ≠ w₀))) hnd
       fun z hz => lMemF.mpr ⟨(hsub z hz).1, decide_eq_true (hsub z hz).2⟩
      have hw_sub : (remList.filter (fun z => decide (z ≠ w₀))).length < remList.length := by
       have hc := fPartLen remList (fun z => decide (z ≠ w₀))
       have hpos : 0 < (remList.filter (fun z => !decide (z ≠ w₀))).length :=
         List.length_pos_of_ne_nil (List.ne_nil_of_mem (lMemF.mpr ⟨hw0_in, by simp⟩))
       omega
      omega
     omega
    cases rem with
    | zero => cases hrem_lt
    | succ rem' =>
      have hS'_sub : ∀ v ∈ S_acc', v ∈ activeResVars R.steps ∧ v ≠ x₁ := fun v hv => by
       rcases lMemA.mp hv with h1 | h2; { exact hS_sub v h1 }
       { have hr := hPi_vars v h2; exact ⟨hr.1, fun heq => by simp [S_mask, heq] at hr⟩ }
      have hunits2 : ∀ v ∈ S_acc', ∀ b : Bool, ∃ idx : Nat, optAt prev2 idx = some (Sum.inl [⟨v, b⟩]) := by
       intro v hv b; rcases lMemA.mp hv with h1 | h2
       { obtain ⟨idx, hg⟩ := hunits v h1 b; exact ⟨idx, pPref prev1 ss_s (pPref prev ss_p hg)⟩ }
       · obtain ⟨i, hg⟩ := hcov_i v h2 b; obtain ⟨j, cLift, hgLift, hlif, _, hndL⟩ := hcov_s i [⟨v, b⟩] hg
         have hceq : cLift = [⟨v, b⟩] := eqSing hndL
           ((hlif ⟨v, b⟩).mpr mSelf) fun lt hlt => lMemS.mp ((hlif lt).mp hlt)
         exact ⟨j, hceq ▸ hgLift⟩
      obtain ⟨ss_rest, hl_rest, hv_rest, hm_rest, hcov_rest⟩ := s5Lp π m ih R hRm x₁ hx1
       cnf_ψ U_hi hUhi hcnf_del rem' S_acc' prev2 (Nat.le_of_lt_succ hrem_lt) hS'_sub hunits2
      set M' := resCountIn (fun v => decide (v ∈ activeResVars R.steps) &&
       !(decide (v = x₁) || decide (v ∈ S_acc'))) R.steps
      have hdisjM : ∀ v, !((decide (v ∈ activeResVars R.steps) && decide (v ∈ activeResVars Pi.steps)) &&
         (decide (v ∈ activeResVars R.steps) && !(decide (v = x₁) || decide (v ∈ S_acc')))) = true :=
       fun v => by by_cases hv : v ∈ activeResVars Pi.steps <;> simp [hv, S_acc']
      have haddM : resCount Pi.steps + M' ≤ M := by
       have hm1 : resCount Pi.steps ≤
           resCountIn (fun v => decide (v ∈ activeResVars R.steps) && decide (v ∈ activeResVars Pi.steps)) R.steps := by
         rw [rcEqAct Pi.steps]; exact nLeT (hPi_rc _) (rcMono (fun v hv => by
           simp only [bAnd, bNeT, dEqT] at hv ⊢; exact ⟨(hPi_vars v hv.1).1, hv.1⟩) R.steps)
       have hm2 := rcDSub _ _ (fun v => decide (v ∈ activeResVars R.steps) && !(S_mask v)) R.steps hdisjM
         (fun v hv => by
         simp only [bOr, bAnd, bNeT, dEqT] at hv ⊢; rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
         { refine ⟨h1, ?_⟩; cases hSm : S_mask v; rfl; exact absurd hSm (by simp [(hPi_vars v h2).2]) }
         · refine ⟨h1, ?_⟩; cases hSm : S_mask v; rfl
           simp only [S_mask, bOr, dEqT] at hSm; have h2' := (Bool.or_eq_false_iff).mp h2; rcases hSm with rfl | hS
           { exact absurd rfl (dEqF.mp h2'.1) }
           · exact absurd (lMemAL _ hS) (dEqF.mp h2'.2))
       omega
      have hm_mask : piP0StepsVarMask U_hi ss_s = true := hm_s U_hi (fun _ h => by cases h)
       (pmMono (fun v hv => by
         rw [hUhi]; have hv' := hPi_vars v (dEqT.mp hv); exact (bAnd _ _).mpr ⟨decide_eq_true hv'.1, by
           simp only [bNeT, beq_eq_false_iff_ne]; intro heq; rw [heq] at hv'; simp [hx1_Sm] at hv'⟩) ss_i hm_i)
      refine ⟨ss_p ++ (ss_s ++ ss_rest), ?_,
       (by rw [pvApp, pvApp]; exact (bAnd _ _).mpr ⟨hv_p, (bAnd _ _).mpr ⟨hv_s, hv_rest⟩⟩),
       (by rw [pmApp, pmApp]; exact (bAnd _ _).mpr ⟨hm_p, (bAnd _ _).mpr ⟨hm_mask, hm_rest⟩⟩),
       fun v hv hne b => by simpa only [peApp] using hcov_rest v hv hne b⟩
      simp only [lLenA]; have hs5 := s5Len (nLeT (uaLenLe _) (connSzRc Pi)) hPi_pos (by omega)
        (Nat.add_le_add_right hl_p (n + 1)) (Nat.le_refl ss_i.length) hl_i haddM hl_rest
      have := hl_s; omega
private theorem sqAddLe {a b c : Nat} (h : a + b ≤ c) : a ^ 2 + b ^ 2 ≤ c ^ 2 := by
 have h1 := Nat.pow_le_pow_left h 2; rw [nPow2, nPow2, nPow2] at *; nlinarith
private theorem predSqLe (m : Nat) (hm : 1 ≤ m) : (m - 1) ^ 2 + m ≤ m ^ 2 := by
 obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm; rw [Nat.add_sub_cancel, nPow2, nPow2]; nlinarith
private theorem voCutNe {n : Nat} (π : VarOrder n) {x₁ v : Fin n} (hle : (π.toFun x₁).val ≤ (π.toFun v).val)
  (hne : v ≠ x₁) : (π.toFun x₁).val + 1 ≤ (π.toFun v).val := by
 have : (π.toFun x₁).val ≠ (π.toFun v).val := fun h => hne (voInj π (Fin.ext h)).symm; omega
private theorem rRcLt {n : Nat} {cnf : CNF n} {R : ConnectedResProof cnf} {x₁ : Fin n} {b : Bool}
  {P : ConnectedResProof (restrictCNF ⟨x₁, b⟩ cnf)}
  (hrc : ∀ U, resCountIn U P.steps ≤ resCountIn (fun v => U v && (v != x₁)) R.steps)
  (hx1 : x₁ ∈ activeResVars R.steps) : resCount P.steps + 1 ≤ resCount R.steps := by
 have h1 := rcPosM hx1
 have h2 : resCount P.steps ≤ resCountIn (fun v => v != x₁) R.steps := (by simpa [resCount] using hrc (fun _ => true))
 have hd : ∀ v, !((v != x₁) && decide (v = x₁)) = true := fun v => by by_cases h : v = x₁ <;> simp [h]
 have h3 := rcDisj hd R.steps
 have h4 : resCountIn (fun v => (v != x₁) || decide (v = x₁)) R.steps ≤ resCount R.steps := by
   simpa [resCount] using rcMono (S₁ := fun v => (v != x₁) || decide (v = x₁)) (S₂ := fun _ => true) (fun _ _ => rfl)
     R.steps
 omega
private theorem pvApp6 {n : Nat} {π : VarOrder n} {cnf : CNF n} {p : List (PiP0Line n)}
  {s1 s2 s3 s4 s5 s6 s7 : List (PiP0Step n)} (h1 : piP0StepsValid π cnf p s1 = true)
  (h2 : piP0StepsValid π cnf (piP0Exec p s1) s2 = true)
  (h3 : piP0StepsValid π cnf (piP0Exec (piP0Exec p s1) s2) s3 = true)
  (h4 : piP0StepsValid π cnf (piP0Exec (piP0Exec (piP0Exec p s1) s2) s3) s4 = true)
  (h5 : piP0StepsValid π cnf (piP0Exec (piP0Exec (piP0Exec (piP0Exec p s1) s2) s3) s4) s5 = true)
  (h6 : piP0StepsValid π cnf (piP0Exec (piP0Exec (piP0Exec (piP0Exec (piP0Exec p s1) s2) s3) s4) s5) s6 = true) (h7
  : piP0StepsValid π cnf (piP0Exec (piP0Exec (piP0Exec (piP0Exec (piP0Exec (piP0Exec p s1) s2) s3) s4) s5) s6) s7 =
  true) : piP0StepsValid π cnf p (s1 ++ (s2 ++ (s3 ++ (s4 ++ (s5 ++ (s6 ++ s7)))))) = true := by
 rw [pvApp, pvApp, pvApp, pvApp, pvApp, pvApp]; exact (bAnd _ _).mpr ⟨h1, (bAnd _ _).mpr ⟨h2, (bAnd _ _).mpr
  ⟨h3, (bAnd _ _).mpr ⟨h4, (bAnd _ _).mpr ⟨h5, (bAnd _ _).mpr ⟨h6, h7⟩⟩⟩⟩⟩⟩
private theorem pmApp6 {n : Nat} {U : Fin n → Bool} {s1 s2 s3 s4 s5 s6 s7 : List (PiP0Step n)}
  (h1 : piP0StepsVarMask U s1 = true) (h2 : piP0StepsVarMask U s2 = true) (h3 : piP0StepsVarMask U s3 = true)
  (h4 : piP0StepsVarMask U s4 = true) (h5 : piP0StepsVarMask U s5 = true) (h6 : piP0StepsVarMask U s6 = true)
  (h7 : piP0StepsVarMask U s7 = true) : piP0StepsVarMask U (s1 ++ (s2 ++ (s3 ++ (s4 ++ (s5 ++ (s6 ++ s7)))))) = true
  := by
 rw [pmApp, pmApp, pmApp, pmApp, pmApp, pmApp]; exact (bAnd _ _).mpr ⟨h1, (bAnd _ _).mpr ⟨h2, (bAnd _ _).mpr
  ⟨h3, (bAnd _ _).mpr ⟨h4, (bAnd _ _).mpr ⟨h5, (bAnd _ _).mpr ⟨h6, h7⟩⟩⟩⟩⟩⟩
private theorem srLenB {n Rrc P0rc M0 l1 l23 l4 l5 l6 l7 l8 l9 il5 p1len rvl dl8 : Nat} (h1_le : 1 ≤ Rrc)
  (hm0M : P0rc + M0 ≤ Rrc - 1) (h1 : l1 ≤ 2 * Rrc + 1) (h23 : l23 ≤ 32 * (n + 2) ^ 3 * P0rc ^ 2 + 2 * (n + 2) ^ 2)
  (h4 : l4 ≤ (2 * Rrc + 1) * (n + 2)) (h5 : l5 ≤ 32 * (n + 2) ^ 3 * M0 ^ 2 + 4 * (n + 2) ^ 2 * M0)
  (h6 : l6 ≤ (n + 1) + il5 + l5) (hi5 : il5 ≤ 2 * n) (h7 : l7 ≤ 4 * (n + 2) * (n + 2) * p1len)
  (hp1 : p1len ≤ 2 * Rrc) (h8 : l8 ≤ dl8 * (n + 2)) (hd8 : dl8 ≤ n) (h9 : l9 ≤ 2 * rvl * (n + 2)) (hrv : rvl ≤ n) :
  l1 + (l23 + (l4 + (l6 + (l7 + (l8 + l9))))) ≤ 32 * (n + 2) ^ 3 * Rrc ^ 2 := by
 set k := n + 2; have hk2 : 2 ≤ k := (by omega); have hM0_le : M0 ≤ Rrc := (by omega)
 have hl5_mul : l5 ≤ 32 * k ^ 3 * M0 ^ 2 + 4 * k ^ 2 * Rrc := by
  have := nMulL (4 * k ^ 2) hM0_le; omega
 have hl7_mul : l7 ≤ 8 * k ^ 2 * Rrc := by
  have hm := nLeT h7 (nMulL (4 * k * k) hp1); rw [show 4 * k * k * (2 * Rrc) = 8 * k ^ 2 * Rrc by ring] at hm; exact hm
 have hnk : n * k ≤ k ^ 2 := (by rw [nPow2]; exact nMulR _ (by omega));
   have hl8_mul : l8 ≤ k ^ 2 := nLeT h8 (nLeT (nMulR _ hd8) hnk)
 have hl9_mul : l9 ≤ 2 * k ^ 2 := nLeT (nLeT h9 (nMulR _ (nMulL 2 hrv))) (by rw [Nat.mul_assoc]; exact nMulL 2 hnk)
 have hk2_4 : 4 ≤ k ^ 2 := (by rw [nPow2]; exact Nat.mul_le_mul hk2 hk2)
 have hnr1 : l1 ≤ k ^ 2 * Rrc := nLeT (by omega : l1 ≤ 4 * Rrc) (nMulR _ hk2_4); have hnr2 : l4 ≤ 2 * k ^ 2 * Rrc := by
  have h4a : l4 ≤ 3 * Rrc * k := nLeT h4 (nMulR k (by omega : 2 * Rrc + 1 ≤ 3 * Rrc)); have h3 : 3 * k ≤ 2 * k ^ 2 := by
   have hm := nMulR k (by omega : 3 ≤ 2 * k); rw [Nat.mul_assoc, ← nPow2] at hm; exact hm
  exact nLeT h4a (by
    rw [show 3 * Rrc * k = Rrc * (3 * k) by ring, show 2 * k ^ 2 * Rrc = Rrc * (2 * k ^ 2) by ring]
    exact nMulL _ h3)
 have hnr3 : 2 * k ^ 2 + ((n + 1) + 2 * n) + l8 + l9 ≤ 8 * k ^ 2 * Rrc := by
  have hlin : (n + 1) + 2 * n ≤ 3 * k := (by omega)
  have h3k : 3 * k ≤ 3 * k ^ 2 := nMulL 3 (by rw [nPow2]; exact Nat.le_mul_of_pos_right k (by omega))
  have hsum : 2 * k ^ 2 + ((n + 1) + 2 * n) + l8 + l9 ≤ 8 * k ^ 2 := by omega
  exact nLeT hsum (by simpa [Nat.mul_one] using nMulL (8 * k ^ 2) h1_le)
 have hnr4 : 32 * k ^ 3 * M0 ^ 2 + 32 * k ^ 3 * P0rc ^ 2 ≤ 32 * k ^ 3 * (Rrc - 1) ^ 2 := by
  have hsq := sqAddLe hm0M; rw [Nat.add_comm] at hsq; rw [← Nat.mul_add]; exact nMulL _ hsq
 have hpred := predSqLe Rrc h1_le
 have hnr5 : 32 * k ^ 3 * (Rrc - 1) ^ 2 + 32 * k ^ 3 * Rrc ≤ 32 * k ^ 3 * Rrc ^ 2 := by
  rw [← Nat.mul_add]; exact nMulL (32 * k ^ 3) hpred
 have h23k : 23 * k ^ 2 ≤ 32 * k ^ 3 := by
  have hk_32 : 23 ≤ 32 * k := by omega
  have hm := nMulR (k ^ 2) hk_32; rw [show 32 * k * k ^ 2 = 32 * k ^ 3 by rw [nPow2]; ring] at hm; exact hm
 have hlin_sum : l1 + l4 + 2 * k ^ 2 + ((n + 1) + 2 * n) + 4 * k ^ 2 * Rrc + l7 + l8 + l9 ≤ 23 * k ^ 2 * Rrc := by
   have ha1 := Nat.add_le_add (Nat.add_le_add hnr1 hnr2) hnr3
   have ha2 := Nat.add_le_add (Nat.le_refl (4 * k ^ 2 * Rrc)) hl7_mul; have ha := Nat.add_le_add ha1 ha2
   rw [show k ^ 2 * Rrc + 2 * k ^ 2 * Rrc + 8 * k ^ 2 * Rrc + (4 * k ^ 2 * Rrc + 8 * k ^ 2 * Rrc) =
     23 * k ^ 2 * Rrc by ring] at ha
   omega
 have hlin_big : l1 + l4 + 2 * k ^ 2 + ((n + 1) + 2 * n) + 4 * k ^ 2 * Rrc + l7 + l8 + l9 ≤ 32 * k ^ 3 * Rrc :=
   nLeT hlin_sum (nMulR Rrc h23k)
 omega
private theorem srP0Empty {n : Nat} {cnf : CNF n} {R : ConnectedResProof cnf} {x₁ : Fin n}
  (hx1_mem : x₁ ∈ activeResVars R.steps)
  (hR_ax_u : ∀ orig ∈ usedAxioms R.steps, isTautology orig = false ∧ orig.Nodup)
  (P₀ : ConnectedResProof (restrictCNF ⟨x₁, false⟩ (usedAxioms R.steps))) (hP0_e : activeResVars P₀.steps = [])
  (hP0_ex : x₁ ∈ activeResVars R.steps → ∃ orig ∈ usedAxioms R.steps, litNeg ⟨x₁, false⟩ ∈ orig ∧ orig.filter
  (fun lt => lt != litNeg ⟨x₁, false⟩) ∈ usedAxioms P₀.steps) : ∃ orig ∈ usedAxioms R.steps, orig = [⟨x₁, true⟩] := by
 have hno : ∀ v iL iR c, .resolve v iL iR c ∈ P₀.steps → False := fun v iL iR c hm => by
  have := mAV.mpr ⟨iL, iR, c, hm⟩; rw [hP0_e] at this; cases this
 have hP0_nil : ([] : Clause n) ∈ usedAxioms P₀.steps := by
  cases hl : P₀.steps.getLast P₀.nonempty with
  | resolve v iL iR c => exact absurd (hl ▸ lGLMem P₀.nonempty) (hno v iL iR c)
  | axiomClause c =>
    have hc : c = [] := (by have := P₀.last_nil; rw [hl] at this; exact this)
    exact mUA.mpr (hc ▸ hl ▸ lGLMem P₀.nonempty)
 have hP0_len1 := (connNilAx P₀ hP0_nil).1; obtain ⟨orig, horig, hl_orig, hfilt⟩ := hP0_ex hx1_mem
 have hused_p0 : usedAxioms P₀.steps = [[]] := by
  cases hs : P₀.steps with
  | nil => exact absurd hs P₀.nonempty
  | cons a tl =>
   have htn : tl = [] := List.length_eq_zero_iff.mp (by rw [hs, lLenC] at hP0_len1; omega); subst htn; cases a with
   | axiomClause c =>
     have hc : c = [] := (by have := P₀.last_nil; simp [hs] at this; exact this); simp [usedAxioms, hc]
   | resolve _ iL iR _ => exact absurd (hs ▸ mSelf) (hno _ iL iR _)
 rw [hused_p0, lMemS] at hfilt; refine ⟨orig, horig, ?_⟩; have hall : ∀ z ∈ orig, z = ⟨x₁, true⟩ := fun z hz => by
  by_contra hne; have : z ∈ orig.filter (fun lt => lt != litNeg ⟨x₁, false⟩) := lMemF.mpr ⟨hz, bNe.mpr hne⟩
  rw [hfilt] at this; cases this
 cases ho : orig with
 | nil => rw [ho] at hl_orig; cases hl_orig
 | cons a tl =>
  have ha := hall a (ho ▸ mSelf); subst ha; have htl : tl = [] := List.eq_nil_iff_forall_not_mem.mpr fun b hb => by
   have hb' := hall b (ho ▸ mCons _ hb); subst hb'; exact (lNdC.mp (ho ▸ (hR_ax_u orig horig).2)).1 hb
  rw [htl]
private theorem srP0Br {n m : Nat} (π : VarOrder n) (ih : ∀ m' < m, SRProp n π m') {cnf : CNF n}
   (R : ConnectedResProof cnf) (hm_le : resCount R.steps ≤ m) (x₁ : Fin n) (hx1_mem : x₁ ∈ activeResVars R.steps)
   (hx1_min : ∀ v ∈ activeResVars R.steps, (π.toFun x₁).val ≤ (π.toFun v).val) (hR_ax_u : ∀ orig ∈ usedAxioms
   R.steps, isTautology orig = false ∧ orig.Nodup ∧ (usedAxioms R.steps).any (fun c => clauseSetEq orig c) = true ∧ ∀
   lt ∈ orig, decide (lt.var ∈ activeResVars R.steps) = true) (prev1 : List (PiP0Line n))
   (hcov1 : ∀ orig ∈ usedAxioms R.steps, ∃ i, optAt prev1 i = some (Sum.inl orig))
   (P₀ : ConnectedResProof (restrictCNF ⟨x₁, false⟩ (usedAxioms R.steps)))
   (hP0_rc : ∀ U, resCountIn U P₀.steps ≤ resCountIn (fun v => U v && (v != x₁)) R.steps)
   (hP0_vars : ∀ v ∈ activeResVars P₀.steps, v ≠ x₁ ∧ v ∈ activeResVars R.steps) (hP0_ex : x₁ ∈ activeResVars R.steps
   → ∃ orig ∈ usedAxioms R.steps, litNeg ⟨x₁, false⟩ ∈ orig ∧ orig.filter (fun lt => lt != litNeg ⟨x₁, false⟩) ∈
   usedAxioms P₀.steps) : ∃ ss23 : List (PiP0Step n), ss23.length ≤ 32 * (n + 2) ^ 3 * (resCount P₀.steps) ^ 2 + 2 *
   (n + 2) ^ 2 ∧ piP0StepsValid π (usedAxioms R.steps) prev1 ss23 = true ∧ piP0StepsVarMask
   (fun v => decide (v ∈ activeResVars R.steps)) ss23 = true ∧ (∀ y ∈ activeResVars P₀.steps, ∀ b : Bool, ∃ i cLift,
   optAt (piP0Exec prev1 ss23) i = some (Sum.inl cLift) ∧ HLift (some x₁) [⟨y, b⟩] cLift ∧ isTautology cLift = false
   ∧ cLift.Nodup) ∧ ∃ x1Idx, optAt (piP0Exec prev1 ss23) x1Idx = some (Sum.inl [⟨x₁, true⟩]) := by
 set cut := (π.toFun x₁).val + 1; set U_all : Fin n → Bool := fun v => decide (v ∈ activeResVars R.steps)
 have hP0_cut : ∀ v ∈ activeResVars P₀.steps, v ≠ x₁ ∧ cut ≤ (π.toFun v).val :=
   fun v hv => let h := hP0_vars v hv; ⟨h.1, voCutNe π (hx1_min v h.2) h.1⟩
 by_cases hP0_e : activeResVars P₀.steps = []
 · obtain ⟨orig, horig, horig_eq⟩ := srP0Empty hx1_mem (fun o ho => ⟨(hR_ax_u o ho).1,
   (hR_ax_u o ho).2.1⟩) P₀ hP0_e hP0_ex
   obtain ⟨idx, hg⟩ := hcov1 orig horig
   exact ⟨[], Nat.zero_le _, rfl, rfl, (fun y hy => by rw [hP0_e] at hy; cases hy), ⟨idx, horig_eq ▸ hg⟩⟩
 · have hP0_pos : 1 ≤ resCount P₀.steps := rcPosNe hP0_e
   have hP0_lt : resCount P₀.steps < m := Nat.lt_of_lt_of_le (rRcLt (R := tUAP R) hP0_rc hx1_mem) hm_le
   obtain ⟨ss0, hl0, hv0, hm0, hcov0⟩ := ih (resCount P₀.steps) hP0_lt (restrictCNF ⟨x₁, false⟩ (usedAxioms R.steps))
     P₀ hP0_pos (Nat.le_refl _)
   have hm0_cut : piP0StepsCutAbove π cut ss0 = true := pmCut π cut (fun v hv => (hP0_cut v (dEqT.mp hv)).2) ss0 hm0
   have hP0_ax : ∀ c, (usedAxioms P₀.steps).any (fun ax => clauseSetEq c ax) = true → isTautology c = false →
      c.Nodup → (∀ lt ∈ c, cut ≤ (π.toFun lt.var).val) →
      ∃ i : Nat, ∃ cLift : Clause n, optAt prev1 i = some (Sum.inl cLift) ∧ HLift (some x₁) c cLift ∧
        isTautology cLift = false ∧ cLift.Nodup := fun c hc _ _ _ => by
     obtain ⟨ax, hax_m, hceq⟩ := lAny.mp hc; obtain ⟨orig, horig, _, hceq_rc⟩ := pRAx ⟨x₁, false⟩ hax_m
     obtain ⟨i, hg⟩ := hcov1 orig horig; have horig_p := hR_ax_u orig horig
     refine ⟨i, orig, hg, ⟨fun lt hlt => (lMemF.mp ((csI.mp hceq_rc lt).mp ((csI.mp hceq lt).mp hlt))).1,
      fun lt hlt => by
        by_cases hlt_x : lt = ⟨x₁, true⟩
        · exact Or.inr hlt_x
        · left; exact (csI.mp hceq lt).mpr ((csI.mp hceq_rc lt).mpr (lMemF.mpr ⟨hlt, by simpa [litNeg] using hlt_x⟩))⟩,
      horig_p.1, horig_p.2.1⟩
   obtain ⟨ss2, hl2, hv2, hm2, hcov2⟩ := pSplice π (usedAxioms P₀.steps) (usedAxioms R.steps)
     prev1 (some x₁) ss0 hv0 hm0_cut hP0_ax
   set prev2 := piP0Exec prev1 ss2; have hm2_all : piP0StepsVarMask U_all ss2 = true := hm2 U_all
     (fun _ hx => by injection hx with h'; rw [← h']; exact decide_eq_true hx1_mem)
     (pmMono (fun v hv => decide_eq_true (hP0_vars v (dEqT.mp hv)).2) ss0 hm0)
   have hcov2_u : ∀ y ∈ activeResVars P₀.steps, ∀ b : Bool, ∃ i cLift,
      optAt prev2 i = some (Sum.inl cLift) ∧ HLift (some x₁) [⟨y, b⟩] cLift ∧
      isTautology cLift = false ∧ cLift.Nodup := fun y hy b => by
     obtain ⟨i, hg⟩ := hcov0 y hy b; exact hcov2 i [⟨y, b⟩] hg
   by_cases hex_x1 : ∃ y ∈ activeResVars P₀.steps, ∃ b : Bool, ∃ i cLift, optAt prev2 i = some (Sum.inl cLift) ∧ HLift
     (some x₁) [⟨y, b⟩] cLift ∧ isTautology cLift = false ∧ cLift.Nodup ∧ (⟨x₁, true⟩ : Lit n) ∈ cLift
   · obtain ⟨y, hy, b, iB, cB, hgB, hlB, hntB, hndB, hxB⟩ := hex_x1
     obtain ⟨iN, cN, hgN, hlN, hntN, hndN⟩ := hcov2_u y hy (!b); have hne_yx : y ≠ x₁ := (hP0_vars y hy).1
     have hy_lt : (π.toFun x₁).val < (π.toFun y).val := (hP0_cut y hy).2; let ha : Bool := !b
     have hres : (if ha then exactResValid cN cB y [⟨x₁, true⟩]
        else exactResValid cB cN y [⟨x₁, true⟩]) = true := by
      cases b <;> dsimp only [ha] <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte, bFI, exI, lMemS]
      · exact ⟨hlN.1 _ mSelf, hlB.1 _ mSelf, fun lt => ⟨(by
          rintro rfl; exact Or.inr ⟨fun h => hne_yx (congrArg Lit.var h).symm, hxB⟩),
         (by
          rintro (⟨hne, hl⟩ | ⟨hne, hr⟩)
          · exact (hlN.2 lt hl).elim (fun h => absurd (lMemS.mp h) hne) id
          · exact (hlB.2 lt hr).elim (fun h => absurd (lMemS.mp h) hne) id)⟩⟩
      · exact ⟨hlB.1 _ mSelf, hlN.1 _ mSelf, fun lt => ⟨(by
          rintro rfl; exact Or.inl ⟨fun h => hne_yx (congrArg Lit.var h).symm, hxB⟩),
         (by
          rintro (⟨hne, hl⟩ | ⟨hne, hr⟩)
          · exact (hlB.2 lt hl).elim (fun h => absurd (lMemS.mp h) hne) id
          · exact (hlN.2 lt hr).elim (fun h => absurd (lMemS.mp h) hne) id)⟩⟩
     obtain ⟨hl3, hv3, hg3, hm3⟩ := pLrnD π (usedAxioms R.steps) prev2 (a := ha) hgN hgB hntN hntB
      (ntSing _) (lNdS _) hres (fun lt hlt hne => by
        rcases hlN.2 lt hlt with h1 | rfl
        · rw [lMemS.mp h1] at hne; exact absurd rfl hne
        · exact hy_lt)
     set step3 := pDPr π (fTgt [⟨x₁, true⟩] y ha) prev2.length n (Nat.le_refl n) ++
      [.learnClause iN iB (prev2.length + n) y ha [⟨x₁, true⟩]]
     refine ⟨ss2 ++ step3, (by
      have h_sq : n + 1 + (n + 2) ≤ 2 * (n + 2) ^ 2 := (by rw [nPow2]; nlinarith); simp only [lLenA, hl3]; omega),
      (by rw [pvApp]; exact (bAnd _ _).mpr ⟨hv2, hv3⟩),
      (by rw [pmApp]; exact (bAnd _ _).mpr ⟨hm2_all, hm3 U_all
        (decide_eq_true (hP0_vars y hy).2) (fun lt hlt => by
         rw [lMemS.mp hlt]; exact decide_eq_true hx1_mem)⟩),
      fun y' hy' b' => let ⟨i, cL, hg, rest⟩ := hcov2_u y' hy' b'
        ⟨i, cL, by rw [peApp]; exact pPref prev2 step3 hg, rest⟩,
      ⟨prev2.length + n + 1, by rw [peApp]; exact hg3⟩⟩
   · have hunit_exact : ∀ y ∈ activeResVars P₀.steps, ∀ b : Bool,
        ∃ i, optAt prev2 i = some (Sum.inl [⟨y, b⟩]) := fun y hy b => by
      obtain ⟨i, cL, hg, hlif, hntL, hndL⟩ := hcov2_u y hy b; rcases hlUCases hlif hndL with ⟨_, rfl⟩ | hbad
      { exact ⟨i, hg⟩ }; { exact absurd ⟨y, hy, b, i, cL, hg, hlif, hntL, hndL, hbad⟩ hex_x1 }
     obtain ⟨orig, horig, hl_orig, hfilt⟩ := hP0_ex hx1_mem
     obtain ⟨iOrig, hgOrig⟩ := hcov1 orig horig; have horig_p := hR_ax_u orig horig
     obtain ⟨ss3, hl3, hv3, hm3, x1Idx, hg3⟩ := pSAU π (usedAxioms R.steps) ⟨x₁, false⟩ ⟨x₁, true⟩ rfl P₀
      prev2 iOrig orig (pPref prev1 ss2 hgOrig) horig_p.1 horig_p.2.1 hl_orig hfilt hunit_exact
     refine ⟨ss2 ++ ss3, (by
      simp only [lLenA]; have hdl_sq : ss3.length ≤ (n + 2) ^ 2 := nLeT hl3 (by rw [nPow2]; exact nMulR _ (by omega))
      have hnp : n + 1 ≤ (n + 2) ^ 2 := (by rw [nPow2]; exact nLeT (by omega) (Nat.le_mul_of_pos_right _ (by omega)))
      omega),
      (by rw [pvApp]; exact (bAnd _ _).mpr ⟨hv2, hv3⟩),
      (by rw [pmApp]; exact (bAnd _ _).mpr ⟨hm2_all, hm3 U_all horig_p.2.2.2⟩),
      fun y hy b => let ⟨i, cL, hg, rest⟩ := hcov2_u y hy b
        ⟨i, cL, by rw [peApp]; exact pPref prev2 ss3 hg, rest⟩,
      ⟨x1Idx, by rw [peApp]; exact hg3⟩⟩
private theorem flatMap2Len {α β : Type} (f : α → List β) (hf : ∀ x, (f x).length = 2) :
  ∀ xs : List α, (xs.flatMap f).length = 2 * xs.length
 | [] => rfl
 | x :: xs => by
   have ih := flatMap2Len f hf xs
   simp only [List.flatMap_cons, List.length_append, List.length_cons, hf x, ih]; omega
private theorem simRec {n : Nat} (π : VarOrder n) : ∀ m : Nat, SRProp n π m := by
 intro m; induction m using Nat.strong_induction_on with
 | h m ih =>
  intro cnf R hR_pos hm_le; have hact_ne : activeResVars R.steps ≠ [] := fun he => by
    cases hlast : R.steps.getLast R.nonempty with
    | resolve v iL iR c => have := mAV.mpr ⟨iL, iR, c, hlast ▸ lGLMem R.nonempty⟩; rw [he] at this; cases this
    | axiomClause c =>
        have h0 : ([] : Clause n) ∈ usedAxioms R.steps := mUA.mpr (R.last_nil ▸ hlast ▸ lGLMem R.nonempty)
        exact nilNotUA R hR_pos h0
  obtain ⟨x₁, hx1_mem, hx1_min⟩ := exMinAV π (activeResVars R.steps) hact_ne; set cut := (π.toFun x₁).val + 1
  set U_all : Fin n → Bool := fun v => decide (v ∈ activeResVars R.steps)
  set U_hi : Fin n → Bool := fun v => decide (v ∈ activeResVars R.steps) && !(v == x₁)
  have hax_props := uaPr [] R.steps R.valid
  have hR_ax_u : ∀ orig ∈ usedAxioms R.steps, isTautology orig = false ∧ orig.Nodup ∧
      (usedAxioms R.steps).any (fun c => clauseSetEq orig c) = true ∧ ∀ lt ∈ orig, U_all lt.var = true :=
    fun orig ho => ⟨(hax_props orig ho).1, (hax_props orig ho).2.1,
      lAny.mpr ⟨orig, ho, csRefl orig⟩, fun lt hlt => decide_eq_true (by
        obtain ⟨k, hk, hg⟩ := lMemGEI.mp (mUA.mp ho); exact cVSub R k hk _ (gEl hk) lt (by simp [hg]; exact hlt))⟩
  obtain ⟨ss1, hl1, hv1, hm1, hcov1⟩ := pAxEmit π (usedAxioms R.steps) U_all (usedAxioms R.steps) [] hR_ax_u
  set prev1 := piP0Exec [] ss1
  have hhl1_le : ss1.length ≤ 2 * resCount R.steps + 1 := (by rw [hl1]; exact nLeT (uaLenLe _) (connSzRc R))
  obtain ⟨P₀, hP0_rc, hP0_vars, hP0_ex⟩ := restrictResProof_exists ⟨x₁, false⟩ (tUAP R)
  dsimp only [tUAP] at hP0_rc hP0_vars hP0_ex
  have hP0_cut : ∀ v ∈ activeResVars P₀.steps, v ≠ x₁ ∧ cut ≤ (π.toFun v).val :=
    fun v hv => let h := hP0_vars v hv; ⟨h.1, voCutNe π (hx1_min v h.2) h.1⟩
  obtain ⟨ss23, hl23, hv23, hm23, hcov23_u, hx1_pos_idx, hx1_pos_get⟩ :=
    srP0Br π ih R hm_le x₁ hx1_mem hx1_min hR_ax_u prev1 (fun o ho => hcov1 o ho) P₀ hP0_rc hP0_vars hP0_ex
  set prev3 := piP0Exec prev1 ss23
  obtain ⟨ss4, hl4, hv4, hm4, hcov4⟩ := pS4Lp π (usedAxioms R.steps) x₁ hx1_pos_idx U_all
    (decide_eq_true hx1_mem) (usedAxioms R.steps) prev3 hx1_pos_get fun orig ho =>
      let ⟨i, hg⟩ := hcov1 orig ho
      ⟨⟨i, pPref prev1 ss23 hg⟩, (hR_ax_u orig ho).1, (hR_ax_u orig ho).2.1, (hR_ax_u orig ho).2.2.2⟩
  set prev4 := piP0Exec prev3 ss4; have hhl4_le : ss4.length ≤ (2 * resCount R.steps + 1) * (n + 2) := nLeT hl4
    (nMulR _ (nLeT (uaLenLe _) (connSzRc R)))
  set p0Vars := activeResVars P₀.steps
  set cnf_ψ : CNF n := delCNF (fun v => decide (v = x₁)) (usedAxioms R.steps) ++
    p0Vars.flatMap (fun y => [[⟨y, false⟩], [⟨y, true⟩]])
  set init_ψ : List (Clause n) := p0Vars.flatMap (fun y => [[⟨y, false⟩], [⟨y, true⟩]])
  have hinit_len : init_ψ.length ≤ 2 * n := by
    have hle0 := nodup_length_le_of_subset _ (List.finRange n) (nodup_activeResVars P₀.steps)
      (fun v _ => List.mem_finRange v)
    rw [List.length_finRange] at hle0
    have hfl := flatMap2Len (fun y : Fin n => [([⟨y, false⟩] : Clause n), [⟨y, true⟩]]) (fun _ => rfl) p0Vars
    dsimp only [p0Vars] at hfl; change init_ψ.length = 2 * (activeResVars P₀.steps).length at hfl; omega
  have hUhi_eq : ∀ v, U_hi v = (decide (v ∈ activeResVars R.steps) && !(v == x₁)) := fun _ => rfl
  have hinit_ok : ∀ ax ∈ init_ψ, isTautology ax = false ∧ ax.Nodup ∧
      cnf_ψ.any (fun c => clauseSetEq ax c) = true ∧ ∀ lt ∈ ax, U_hi lt.var = true := fun ax hax => by
    obtain ⟨y, hy, hm_y⟩ := List.mem_flatMap.mp hax; have hy_R := hP0_vars y hy
    have hmem_ψ : ax ∈ cnf_ψ := lMemAR _ (List.mem_flatMap.mpr ⟨y, hy, hm_y⟩)
    simp only [lMemC, List.not_mem_nil, or_false] at hm_y; rcases hm_y with rfl | rfl <;> exact ⟨ntSing _, lNdS _,
      lAny.mpr ⟨_, hmem_ψ, csRefl _⟩, fun lt hlt => by
        rw [lMemS.mp hlt]; rw [hUhi_eq]; simp [hy_R.2, hy_R.1]⟩
  obtain ⟨ss_init5, hl_i5, hv_i5, hm_i5, hcov_i5⟩ := pAxEmit π cnf_ψ U_hi init_ψ [] hinit_ok
  set prev_i5 := piP0Exec [] ss_init5
  have hcov_p0_5 : ∀ y ∈ p0Vars, ∀ b : Bool, ∃ idx : Nat, optAt prev_i5 idx = some (Sum.inl [⟨y, b⟩]) :=
    fun y hy b => hcov_i5 [⟨y, b⟩] (List.mem_flatMap.mpr ⟨y, hy, by cases b <;> simp⟩)
  have hrem_init : ((activeResVars R.steps).filter (fun v => !(decide (v = x₁) || decide (v ∈ p0Vars)))).length ≤
      (activeResVars R.steps).length := lFilt _ _
  obtain ⟨ss5, hl5, hv5, hm5, hcov5⟩ := s5Lp π m ih R hm_le x₁ hx1_mem cnf_ψ U_hi hUhi_eq
    (fun o ho hany => lMemAL _ (lMemM.mpr ⟨o, lMemF.mpr ⟨ho, hany⟩, rfl⟩)) (activeResVars R.steps).length p0Vars
    prev_i5 hrem_init (fun v hv => ⟨(hP0_vars v hv).2, (hP0_vars v hv).1⟩) hcov_p0_5
  set υ := ss_init5 ++ ss5
  have hυ_val : piP0StepsValid π cnf_ψ [] υ = true := (by rw [pvApp]; exact (bAnd _ _).mpr ⟨hv_i5, hv5⟩)
  have hυ_mask : piP0StepsVarMask U_hi υ = true := (by rw [pmApp]; exact (bAnd _ _).mpr ⟨hm_i5, hm5⟩)
  have hυ_cut : piP0StepsCutAbove π cut υ = true := pmCut π cut (fun v hv => by
    rw [hUhi_eq, bAnd, bNeT, beq_eq_false_iff_ne, dEqT] at hv; have hle := hx1_min v hv.1
    have hne : (π.toFun x₁).val ≠ (π.toFun v).val := fun h => hv.2 (voInj π (Fin.ext h)).symm
    omega) υ hυ_mask
  have hψ_ax : ∀ c, cnf_ψ.any (fun ax => clauseSetEq c ax) = true → isTautology c = false → c.Nodup →
      (∀ lt ∈ c, cut ≤ (π.toFun lt.var).val) →
      ∃ i : Nat, ∃ cLift : Clause n, optAt prev4 i = some (Sum.inl cLift) ∧ HLift (some x₁) c cLift ∧
        isTautology cLift = false ∧ cLift.Nodup := fun c hc _ _ _ => by
    obtain ⟨ax, hax_m, hceq⟩ := lAny.mp hc
    suffices haxL : ∃ i cL, optAt prev4 i = some (Sum.inl cL) ∧ HLift
      (some x₁) ax cL ∧ isTautology cL = false ∧ cL.Nodup by
      obtain ⟨i, cL, hg, hl, hnt, hnd⟩ := haxL
      exact ⟨i, cL, hg, ⟨fun lt h => hl.1 lt ((csI.mp hceq lt).mp h), fun lt h => (hl.2 lt h).imp (fun hm =>
        (csI.mp hceq lt).mpr hm) id⟩, hnt, hnd⟩
    rcases lMemA.mp hax_m with hdel | hunit
    · obtain ⟨orig, horig_f, rfl⟩ := lMemM.mp hdel
      obtain ⟨i, cL, hg, hlif, hntL, hndL, _⟩ := hcov4 orig (lMemF.mp horig_f).1; exact ⟨i, cL, hg, hlif, hntL, hndL⟩
    · obtain ⟨y, hy, hmy⟩ := List.mem_flatMap.mp hunit; simp only [lMemC, List.not_mem_nil, or_false] at hmy
      rcases hmy with rfl | rfl <;> obtain ⟨i, cL, hg, rest⟩ := hcov23_u y hy _ <;> exact ⟨i, cL, pPref prev3 ss4 hg,
        rest⟩
  obtain ⟨ss6, hl6, hv6, hm6, hcov6⟩ := pSplice π cnf_ψ (usedAxioms R.steps) prev4 (some x₁) υ hυ_val hυ_cut hψ_ax
  set prev6 := piP0Exec prev4 ss6; have hm6_all : piP0StepsVarMask U_all ss6 = true := hm6 U_all
    (fun _ hx => by injection hx with h'; rw [← h']; exact decide_eq_true hx1_mem)
    (pmMono (fun v hv => by rw [hUhi_eq] at hv; exact (bAnd _ _).mp hv |>.1) υ hυ_mask)
  have hcov6_u : ∀ v ∈ activeResVars R.steps, v ≠ x₁ → ∀ b : Bool, ∃ i cLift,
      optAt prev6 i = some (Sum.inl cLift) ∧ HLift (some x₁) [⟨v, b⟩] cLift ∧
      isTautology cLift = false ∧ cLift.Nodup := fun v hv hne b => by
    obtain ⟨i, hg⟩ := hcov5 v hv hne b; exact hcov6 i [⟨v, b⟩] (by simpa only [υ, peApp, prev_i5] using hg)
      -- Step 7: Lemma 4.9 on Π₁
  obtain ⟨P₁, hP1_rc, hP1_vars, hP1_ex⟩ := restrictResProof_exists ⟨x₁, true⟩ (tUAP R)
  dsimp only [tUAP] at hP1_rc hP1_vars hP1_ex
  have hP1_cut : ∀ v ∈ activeResVars P₁.steps, v ≠ x₁ ∧ cut ≤ (π.toFun v).val :=
    fun v hv => let h := hP1_vars v hv; ⟨h.1, voCutNe π (hx1_min v h.2) h.1⟩
  have hP1_ax : ∀ ax ∈ usedAxioms P₁.steps, ∃ i : Nat, ∃ c' : Clause n, optAt prev6 i = some (Sum.inl c') ∧
      clauseSetEq c' ax = true ∧ isTautology c' = false ∧ c'.Nodup := fun ax hax => by
    obtain ⟨orig, horig, hnot_t, hceq_rc⟩ := pRAx ⟨x₁, true⟩ hax
    obtain ⟨i, c', hg, _, hnt', hnd', heq_nt⟩ := hcov4 orig horig
    refine ⟨i, c', pPref prev4 ss6 hg, csI.mpr fun lt => ?_, hnt', hnd'⟩
    rw [heq_nt hnot_t lt]; exact (csI.mp hceq_rc lt).symm
  let unitLookup : Lit n → Nat × Clause n := fun lt =>
    let _ : Decidable (lt.var ∈ activeResVars P₁.steps) := Classical.propDecidable _
    if h : lt.var ∈ activeResVars P₁.steps then
      let ex := hcov6_u lt.var (hP1_vars lt.var h).2 (hP1_vars lt.var h).1 lt.sign
      (Classical.choose ex, Classical.choose (Classical.choose_spec ex))
    else (0, [])
  have hunitL : ∀ v ∈ activeResVars P₁.steps, ∀ b : Bool,
      optAt prev6 (unitLookup ⟨v, b⟩).1 = some (Sum.inl (unitLookup ⟨v, b⟩).2) ∧
      HLift (some x₁) [⟨v, b⟩] (unitLookup ⟨v, b⟩).2 := fun v hv b => by
    simp only [unitLookup]; split_ifs
    have hsp := Classical.choose_spec (Classical.choose_spec (hcov6_u v (hP1_vars v hv).2 (hP1_vars v hv).1 b))
    exact ⟨hsp.1, hsp.2.1⟩
  obtain ⟨ss7, hl7, hv7, hm7, hcov7⟩ := pLem49 π (usedAxioms R.steps) x₁ cut rfl P₁ hP1_cut
    unitLookup prev6 hP1_ax hunitL
  set prev7 := piP0Exec prev6 ss7; have hm7_all : piP0StepsVarMask U_all ss7 = true := pmMono
    (fun v hv => decide_eq_true (hP1_vars v (dEqT.mp hv)).2) ss7 hm7
  have hP1_len_le : P₁.steps.length ≤ 2 * resCount R.steps := by
    have hlen1 := connSzRc P₁; have hlt1 := rRcLt (R := tUAP R) hP1_rc hx1_mem; dsimp only [tUAP] at hlt1; omega
      -- Step 8: derive [⟨x₁, false⟩]
  obtain ⟨orig8, horig8, hl_orig8, hfilt8⟩ := hP1_ex hx1_mem
  obtain ⟨iOrig8, hgOrig8⟩ := hcov1 orig8 horig8; have horig8_p := hR_ax_u orig8 horig8
  obtain ⟨ss8, hl8, hv8, hm8, x1NegIdx, hg8⟩ := pSAU π (usedAxioms R.steps) ⟨x₁, true⟩ ⟨x₁, false⟩ rfl P₁ prev7 iOrig8
    orig8 (pPref prev6 ss7 (pPref prev4 ss6 (pPref prev3 ss4 (pPref prev1 ss23 hgOrig8)))) horig8_p.1 horig8_p.2.1
    hl_orig8 hfilt8 hcov7
  set prev8 := piP0Exec prev7 ss8
      -- Step 9: strip remaining variables
  set restVars := (activeResVars R.steps).filter (fun v => !(v == x₁))
  have hrv_len : restVars.length ≤ n := by
    have hnd : restVars.Nodup := (nodup_activeResVars R.steps).filter _
    have hle := nodup_length_le_of_subset _ (List.finRange n) hnd (fun v _ => List.mem_finRange v)
    simpa [List.length_finRange] using hle
  obtain ⟨ss9, hl9, hv9, hm9, hcov9⟩ := pS9Lp π (usedAxioms R.steps) x₁ x1NegIdx U_all
    (decide_eq_true hx1_mem) restVars prev8 hg8 fun v hv => by
      have hf := lMemF.mp hv; have hne : v ≠ x₁ := fun heq => by rw [heq] at hf; simp at hf
      refine ⟨hne, decide_eq_true hf.1, fun b => ?_⟩; obtain ⟨i, cL, hg, rest⟩ := hcov6_u v hf.1 hne b
      exact ⟨i, cL, pPref prev7 ss8 (pPref prev6 ss7 hg), rest⟩
  refine ⟨ss1 ++ (ss23 ++ (ss4 ++ (ss6 ++ (ss7 ++ (ss8 ++ ss9))))), ?_,
    pvApp6 hv1 hv23 hv4 hv6 hv7 hv8 hv9, pmApp6 hm1 hm23 hm4 hm6_all hm7_all (hm8 U_all horig8_p.2.2.2) hm9,
    fun v hv b => ?_⟩
  · have hM_disj : ∀ v, !((decide (v ∈ activeResVars R.steps) && decide (v ∈ activeResVars P₀.steps)) &&
        (decide (v ∈ activeResVars R.steps) && !(decide (v = x₁) || decide (v ∈ p0Vars)))) = true :=
      fun v => by by_cases hp : v ∈ activeResVars P₀.steps <;> simp [p0Vars, hp]
    have hm0_part : resCount P₀.steps ≤
        resCountIn (fun v => decide (v ∈ activeResVars R.steps) && decide (v ∈ activeResVars P₀.steps))
         R.steps := by
      rw [rcEqAct P₀.steps]; exact nLeT (hP0_rc _) (rcMono (fun v hv => by
        simp only [bAnd, dEqT] at hv ⊢; exact ⟨(hP0_vars v hv.1).2, hv.1⟩) R.steps)
    set M₀ := resCountIn
      (fun v => decide (v ∈ activeResVars R.steps) && !(decide (v = x₁) || decide (v ∈ p0Vars))) R.steps
    have hx1_not : x₁ ∉ activeResVars P₀.steps := fun h => (hP0_vars x₁ h).1 rfl
    have hs1 := rcDSub _ _ _ R.steps hM_disj (fun _ h => h)
    let U1_m : Fin n → Bool := fun v => decide (v = x₁)
    let V1_m : Fin n → Bool := fun v => decide (v ∈ activeResVars R.steps) && decide (v ∈ activeResVars P₀.steps) ||
      decide (v ∈ activeResVars R.steps) && !(decide (v = x₁) || decide (v ∈ p0Vars))
    have hs2 := rcDSub U1_m V1_m (fun _ => true) R.steps
      (fun v => by by_cases hx : v = x₁ <;> simp [U1_m, V1_m, hx, p0Vars, hx1_not]) (fun _ _ => rfl)
    dsimp only [U1_m, V1_m, p0Vars] at hs2; dsimp only [p0Vars] at hs1
    rw [show resCountIn (fun _ => true) R.steps = resCount R.steps from rfl] at hs2
    have hrc_x1 := rcPosM hx1_mem
    have hm0_le : resCount P₀.steps + resCountIn (fun v => decide (v ∈ activeResVars R.steps) && !(decide (v = x₁) ||
      decide (v ∈ activeResVars P₀.steps))) R.steps ≤ resCount R.steps - 1 := (by omega)
    have hm0M_sum : resCount P₀.steps + M₀ ≤ resCount R.steps - 1 := hm0_le; simp only [lLenA]
    exact srLenB hR_pos hm0M_sum hhl1_le hl23 hhl4_le hl5
      (by simpa only [υ, lLenA, hl_i5, Nat.add_assoc] using hl6) hinit_len hl7 hP1_len_le hl8 (Nat.le_refl n) hl9
        hrv_len
  · by_cases hvx : v = x₁
    · subst hvx; cases b
      · exact ⟨x1NegIdx, (by
         dsimp only [optAt] at hg8 ⊢; rw [peApp, peApp, peApp, peApp, peApp, peApp]; exact pPref prev8 ss9 hg8)⟩
      · exact ⟨hx1_pos_idx, (by
         dsimp only [optAt] at hx1_pos_get ⊢; rw [peApp, peApp, peApp, peApp, peApp, peApp]
         exact pPref prev8 ss9 (pPref prev7 ss8 (pPref prev6 ss7 (pPref prev4 ss6 (pPref prev3 ss4 hx1_pos_get)))))⟩
    · obtain ⟨idx, hg⟩ := hcov9 v (lMemF.mpr ⟨hv, by simp [hvx]⟩) b
      exact ⟨idx, (by dsimp only [optAt] at hg ⊢; rw [peApp, peApp, peApp, peApp, peApp, peApp]; exact hg)⟩
private theorem resToP0Sp {n : Nat} (π : VarOrder n) {cnf : CNF n} (R : ResProof cnf) : ∃ P : PiP0Proof π cnf, P.size
   ≤ 33 * (n + 2) ^ 3 * (R.size + 1) ^ 2 := by
 set Rc := pruneResProof R; by_cases h0 : ([] : Clause n) ∈ usedAxioms Rc.steps
 · have hp0 : piP0StepsValid π cnf [] [.axiomClause []] = true := by
     have hp := (uaPr [] Rc.steps Rc.valid [] h0).2.2; simp [piP0StepsValid, PiP0Step.isValid, isTautology, hp]
   refine ⟨⟨⟨[.axiomClause []], hp0⟩, (by simp [piP0Exec, PiP0Step.line])⟩, ?_⟩
   simp only [PiP0Proof.size, List.length_singleton]
   have hpow3 : 1 ≤ (n + 2) ^ 3 := (by rw [show (n + 2) ^ 3 = (n + 2) * (n + 2) * (n + 2) by ring]; nlinarith)
   have hpow2 : 1 ≤ (R.size + 1) ^ 2 := (by rw [nPow2]; nlinarith); nlinarith
 · have hpos : 1 ≤ resCount Rc.steps := by
    cases hlast : Rc.steps.getLast Rc.nonempty with
    | resolve _ _ _ _ =>
       exact rcPosNe fun he => (by have hm := mAV.mpr ⟨_, _, _, hlast ▸ lGLMem Rc.nonempty⟩; rw [he] at hm; cases hm)
    | axiomClause c =>
       have hc : c = [] := (by have := Rc.last_nil; rw [hlast] at this; exact this)
       exact absurd (mUA.mpr (hc ▸ hlast ▸ lGLMem Rc.nonempty)) h0
   obtain ⟨ss, hl_ss, hv_ss, _, hcov_ss⟩ := simRec π (resCount Rc.steps) cnf Rc hpos (Nat.le_refl _)
   have hact_ne : activeResVars Rc.steps ≠ [] := fun he => by
    have hrc := rcEqAct Rc.steps; have hzero := rcZ (fun _ => false) Rc.steps (fun _ _ => rfl)
    have hmap_f : (fun v : Fin n => decide (v ∈ activeResVars Rc.steps)) = fun _ => false := by
     rw [he]; funext v; exact decide_eq_false List.not_mem_nil
    rw [← hmap_f] at hzero; omega
   set v₀ := (activeResVars Rc.steps).head hact_ne; have hv0 : v₀ ∈ activeResVars Rc.steps := List.head_mem hact_ne
   set prev0 := piP0Exec [] ss; obtain ⟨iT, hgT⟩ := hcov_ss v₀ hv0 true; obtain ⟨iF, hgF⟩ := hcov_ss v₀ hv0 false
   have hmono : ∀ c, (usedAxioms Rc.steps).any (fun ax => clauseSetEq c ax) = true →
     cnf.any (fun ax => clauseSetEq c ax) = true := fun c hc => by
    obtain ⟨ax, hax, hceq⟩ := lAny.mp hc; obtain ⟨orig, ho, hax_eq⟩ := lAny.mp (uaPr [] Rc.steps Rc.valid ax hax).2.2
    exact lAny.mpr ⟨orig, ho, clauseSetEq_trans hceq hax_eq⟩
   have hv_cnf : piP0StepsValid π cnf [] ss = true := pvMono π hmono [] ss hv_ss
   have hres_nil : exactResValid [⟨v₀, true⟩] [⟨v₀, false⟩] v₀ [] = true := exI.mpr
    ⟨mSelf, mSelf, fun lt => ⟨(fun h => nomatch h), fun h => by
     rcases h with ⟨hne, hl⟩ | ⟨hne, hr⟩; { exact absurd (lMemS.mp hl) hne }
     · exact absurd (lMemS.mp hr) hne⟩⟩
   obtain ⟨hl_fin, hv_fin, hg_fin, _⟩ := pLrnD π cnf prev0 (a := true) hgT hgF (ntSing _) (ntSing _) (by rfl)
     List.nodup_nil (by simp only [↓reduceIte]; exact hres_nil)
     (fun lt hlt hne => by rw [lMemS.mp hlt] at hne; exact absurd rfl hne)
   set tail := pDPr π (fTgt [] v₀ true) prev0.length n (Nat.le_refl n) ++
    [.learnClause iT iF (prev0.length + n) v₀ true []]
   refine ⟨⟨⟨ss ++ tail, (by rw [pvApp]; exact (bAnd _ _).mpr ⟨hv_cnf, hv_fin⟩)⟩,
      (by simp only [optAt, peApp] at hg_fin ⊢; exact lMemGE hg_fin)⟩, ?_⟩
   have hrc_le : resCount Rc.steps ≤ R.size := nLeT (pruneResProof_resCountIn_le R (fun _ => true)) (rcLL R.steps)
   have h1 : (n + 2) ≤ (n + 2) ^ 3 := (by rw [show (n + 2) ^ 3 = (n + 2) * (n + 2) ^ 2 by ring]; nlinarith)
   have h2 : 1 ≤ (R.size + 1) ^ 2 := (by rw [nPow2]; nlinarith)
   have h3 : (resCount Rc.steps) ^ 2 ≤ (R.size + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
   have h_tail : n + 2 ≤ (n + 2) ^ 3 * (R.size + 1) ^ 2 := (by have hm := Nat.mul_le_mul h1 h2; nlinarith)
   have h_main : 32 * (n + 2) ^ 3 * (resCount Rc.steps) ^ 2 ≤ 32 * (n + 2) ^ 3 * (R.size + 1) ^ 2 := nMulL _ h3
   rw [show 33 * (n + 2) ^ 3 * (R.size + 1) ^ 2 = 32 * (n + 2) ^ 3 * (R.size + 1) ^ 2 + (n + 2) ^ 3 * (R.size + 1) ^
     2 by ring]
   dsimp only [PiP0Proof.size]; rw [lLenA, hl_fin]; omega
/-- Compile any non-tautological exact resolution refutation `R : ResProof cnf` into a `PiP0Proof π cnf`
of size at most `33 * (n + 2) ^ 3 * (R.size + 1) ^ 2`. -/
noncomputable def resProof_to_piP0 {n : Nat} (π : VarOrder n) {cnf : CNF n} (R : ResProof cnf) : PiP0Proof π cnf :=
 Classical.choose (resToP0Sp π R)
/-- Size bound for `resProof_to_piP0`: `≤ 33 * (n + 2) ^ 3 * (R.size + 1) ^ 2`. -/
theorem resProof_to_piP0_size {n : Nat} (π : VarOrder n) {cnf : CNF n} (R : ResProof cnf) :
  (resProof_to_piP0 π R).size ≤ 33 * (n + 2) ^ 3 * (R.size + 1) ^ 2 :=
 Classical.choose_spec (resToP0Sp π R)
/-- **Theorem 4.10 (`Sim`, MPR19 §4):** `π-P₀` polynomially simulates `GeneralRes` (`dagResSystem`),
for every fixed variable ordering family `πFam`. -/
theorem theorem_4_10_piP0_simulates_res (πFam : ∀ n : Nat, VarOrder n) : PSimulates (piP0System πFam) dagResSystem := by
 refine ⟨33, 5, fun {n cnf} δ => ?_⟩; obtain ⟨R, hR⟩ := dagRes_to_resProof δ; refine ⟨resProof_to_piP0 (πFam n) R, ?_⟩
 have hsz := resProof_to_piP0_size (πFam n) R
 change (resProof_to_piP0 (πFam n) R).size ≤ 33 * (δ.size + cnfSize cnf + n + 2) ^ 5
 set Z := δ.size + cnfSize cnf + n + 2; have hn2 : n + 2 ≤ Z := (by omega); have hr1 : R.size + 1 ≤ Z := (by omega)
 have hmul : (n + 2) ^ 3 * (R.size + 1) ^ 2 ≤ Z ^ 3 * Z ^ 2 :=
  Nat.mul_le_mul (Nat.pow_le_pow_left hn2 3) (Nat.pow_le_pow_left hr1 2)
 have hpow : Z ^ 3 * Z ^ 2 = Z ^ 5 := (by rw [← Nat.pow_add]); nlinarith
/-! ## Section 4: Binary-Machine `BMPolyTimeFn` Compilation (`HeytingFPBinaryBridge`) -/
section BinaryMachineCompilation
private theorem unary_inj {a b : Nat} (h : SATCertificate.unary a = SATCertificate.unary b) : a = b := by
  have := congrArg List.length h; simp [SATCertificate.unary_length] at this; exact this
private theorem unary_isEmpty_false (k : Nat) : (SATCertificate.unary k).isEmpty = false := by cases k <;> rfl
private theorem list_map_eq_of_mem {α β : Type} {f g : α → β} :
    ∀ {xs : List α}, xs.map f = xs.map g → ∀ x ∈ xs, f x = g x
  | [], _, _, h => by cases h
  | _ :: ts, he, x, hx => by
      simp only [List.map_cons, List.cons.injEq] at he
      rcases lMemC.mp hx with rfl | ht; exact he.1; exact list_map_eq_of_mem he.2 x ht
/-- Canonical self-delimiting word encoding of a literal `⟨v, b⟩` via `pairWord`. -/
def encLitW {n : Nat} (l : Lit n) : HeytingRefutationLattice.Word := pairWord (SATCertificate.unary l.var.val) [l.sign]
/-- `encLitW` is injective on `Lit n`. -/
theorem encLitW_inj {n : Nat} {a b : Lit n} (h : encLitW a = encLitW b) : a = b := by
  obtain ⟨h1, h2⟩ := pairWord_inj.mp h; have hv := Fin.ext (unary_inj h1); cases a; cases b
  simp only [Lit.mk.injEq] at hv ⊢; simp only [List.cons.injEq, and_true] at h2; exact ⟨hv, h2⟩
/-- Canonical self-delimiting word encoding of a propositional clause via right-nested `pairWord`. -/
def encClauseW {n : Nat} : Clause n → HeytingRefutationLattice.Word
  | [] => [] | l :: ls => pairWord (encLitW l) (encClauseW ls)
/-- `encClauseW` is injective on `Clause n`. -/
theorem encClauseW_inj {n : Nat} : ∀ {c₁ c₂ : Clause n}, encClauseW c₁ = encClauseW c₂ → c₁ = c₂
  | [], [], _ => rfl
  | [], _ :: _, h => by have hl := congrArg List.length h; simp [encClauseW, pairWord_length] at hl
  | _ :: _, [], h => by have hl := congrArg List.length h; simp [encClauseW, pairWord_length] at hl
  | _ :: _, _ :: _, h => by obtain ⟨h1, h2⟩ := pairWord_inj.mp h; rw [encLitW_inj h1, encClauseW_inj h2]
/-- Self-delimiting encoding of `Option (Fin n)` (`[]` for `none`, `unary v.val` for `some v`). -/
def encOptVarW {n : Nat} : Option (Fin n) → HeytingRefutationLattice.Word
  | none => [] | some v => SATCertificate.unary v.val
/-- `encOptVarW` is injective on `Option (Fin n)`. -/
theorem encOptVarW_inj {n : Nat} : ∀ {a b : Option (Fin n)}, encOptVarW a = encOptVarW b → a = b
  | none, none, _ => rfl
  | none, some _, h => by have := congrArg List.length h; simp [encOptVarW, SATCertificate.unary_length] at this
  | some _, none, h => by have := congrArg List.length h; simp [encOptVarW, SATCertificate.unary_length] at this
  | some _, some _, h => congrArg some (Fin.ext (unary_inj h))
/-- Self-delimiting encoding of a variable list `List (Fin n)`. -/
def encFinListW {n : Nat} : List (Fin n) → HeytingRefutationLattice.Word
  | [] => [] | v :: vs => pairWord (SATCertificate.unary v.val) (encFinListW vs)
/-- `encFinListW` is injective on `List (Fin n)`. -/
theorem encFinListW_inj {n : Nat} : ∀ {xs ys : List (Fin n)}, encFinListW xs = encFinListW ys → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by have hl := congrArg List.length h; simp [encFinListW, pairWord_length] at hl
  | _ :: _, [], h => by have hl := congrArg List.length h; simp [encFinListW, pairWord_length] at hl
  | _ :: _, _ :: _, h => by obtain ⟨h1, h2⟩ := pairWord_inj.mp h; rw [Fin.ext (unary_inj h1), encFinListW_inj h2]
/-- Canonical self-delimiting word encoding of a total variable order `π : VarOrder n`. -/
def encVarOrderW {n : Nat} (π : VarOrder n) : HeytingRefutationLattice.Word :=
  encFinListW ((List.finRange n).map π.toFun)
/-- `encVarOrderW` uniquely determines `π.toFun`. -/
theorem encVarOrderW_inj {n : Nat} {p₁ p₂ : VarOrder n} (h : encVarOrderW p₁ = encVarOrderW p₂) :
    ∀ v : Fin n, p₁.toFun v = p₂.toFun v := fun v => by
  exact congrArg p₁.toFun (rfl : v = v) |> fun _ => list_map_eq_of_mem (encFinListW_inj h) v (List.mem_finRange v)
/-- Word-level optional-literal clause lifter implementing `HasLift` on clocked `BinaryMachine`s:
prepends `⟨x₁, true⟩` when the left pair component is non-empty (`some x₁`), leaving `c` unchanged
when empty (`none`). -/
def mprOptLiftClauseWord (u : HeytingRefutationLattice.Word) : HeytingRefutationLattice.Word :=
  if (fstWord u).isEmpty then sndWord u else pairWord (pairWord (fstWord u) [true]) (sndWord u)
/-- `mprOptLiftClauseWord` commutes cleanly with `encOptVarW` and `encClauseW`. -/
theorem mprOptLiftClauseWord_spec {n : Nat} (x1Opt : Option (Fin n)) (c : Clause n) :
    mprOptLiftClauseWord (pairWord (encOptVarW x1Opt) (encClauseW c)) =
      encClauseW (match x1Opt with | none => c | some x₁ => ⟨x₁, true⟩ :: c) := by
  cases x1Opt with
  | none => simp [mprOptLiftClauseWord, encOptVarW, fstWord_pairWord, sndWord_pairWord]
  | some x₁ => simp [mprOptLiftClauseWord, encOptVarW, unary_isEmpty_false,
      fstWord_pairWord, sndWord_pairWord, encClauseW, encLitW]
/-- Clocked `BinaryMachine` transducer compilation (`BMPolyTimeFn`) for `mprOptLiftClauseWord`. -/
theorem mprOptLiftClauseWord_bm : BMPolyTimeFn mprOptLiftClauseWord :=
  bmPolyTimeFn_iteBool (bmPolyTimeFn_comp bmPolyTimeFn_isNil bmPolyTimeFn_fst) bmPolyTimeFn_snd
    (bmPolyTimeFn_pair (bmPolyTimeFn_pair bmPolyTimeFn_fst (bmPolyTimeFn_const [true])) bmPolyTimeFn_snd)
/-- Equivalent functional `CorePolyTimeFn` witness for `mprOptLiftClauseWord`. -/
theorem mprOptLiftClauseWord_core : CorePolyTimeFn mprOptLiftClauseWord := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr
  mprOptLiftClauseWord_bm
end BinaryMachineCompilation
end PNP.OrderedCDCLWidthAndSepCore
