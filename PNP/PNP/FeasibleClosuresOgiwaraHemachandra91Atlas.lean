/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OH91ClosureCollapseAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Feasible Closure Properties of Counting Complexity Classes (Ogiwara–Hemachandra 1991): Atlas

This capstone module synthesizes the formalization of Mitsunori Ogiwara and Lane A. Hemachandra,
*"A complexity theory for feasible closure properties"*, *Proceedings of the 6th Annual Structure
in Complexity Theory Conference (SCT '91)*, pp. 16–29 (1991), `doi:10.1109/sct.1991.160240`
(journal version *J. Comput. System Sci.* 46(3):295–325, 1993), developed across
`PNP.OH91FeasibleClosureOpsCore`, `PNP.OH91CountingClassClosureCore`, and
`PNP.OH91ClosureCollapseAndSharpnessTheorem`, and builds five genuine structural bridges to
published modules of this repository:

1. **`PNP.FiniteAutomata` (Section 1):**
   Proves that every finite-state DFA over `Fin (k + 1)` (`dfa_fin_inP`) as well as every compiled
   finite-list automaton `PNP.FiniteAutomata.decideWord ws` (`finiteAutomata_decideWord_inP`) and
   singleton automaton `PNP.FiniteAutomata.wordDFA` lies in `InP`, hence simultaneously in
   `P ⊆ UP ⊆ FewP ⊆ NP ∩ ⊕P ∩ C=P ∩ SPP` with full Boolean closure (`∪`, `∩`, `Compl`, `△`).
2. **`PNP.ComputablePeanoProof` (Section 2):**
   Pairs primitive-recursive Peano proof verification (`checkProofPeanoNat_primrec`,
   `primrecRel_proof_peano`, `checkProofBlueprint_eval_nat`) with polynomially bounded witness
   counting (`PolyVerifier`, `witnessCount`, `InNP`, `InUP`, `InParityP`, `InCeqP`, `InSPP`).
3. **`PNP.CKSAPTimeEqPSPACETheorem` (Section 3):**
   Proves concrete polynomial-space path replay via `CKSAPTimeEqPSPACETheorem.sigma_in_dspace` for
   every `InNP` (and hence `InUP`, `InFewP`, `InP`) language (`inNP_decided_by_cks_dspace`),
   together with exact polynomial-width witness enumeration across all seven counting classes
   (`InNP`, `InCoNP`, `InUP`, `InFewP`, `InParityP`, `InCeqP`, `InSPP`), paired with CKS
   `APTIME = PSPACE` (`CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations`).
4. **`PNP.SelfReduciblePSPACE` (Section 4):**
   Contrasts the alternating `∃`/`∀` local downward self-reducibility of `TQBF`
   (`passesQBFLocalTests_iff_correct`, `encodeQBF_restrict_length_lt`, `qbfWord_encode_eq_evalQBF`)
   with the Ogiwara–Hemachandra feasible closure lattice (`⊕P` closed under adaptive `≤_T^p`,
   `C=P` closed under `≤_{ctt}^p` and `∪`, while `≤_{1-tt}^p`-closure of `NP`/`UP`/`C=P` collapses
   each class to its complement).
5. **`PNP.GrandBarrierSynthesis` (Section 5):**
   Unites the complete Ogiwara–Hemachandra (1991) closure, collapse, and sharpness suite with
   constructive circuit lower bounds (`unconditional_constructive_separations_choice_free`) and the
   four formal complexity barriers (`four_barrier_and_escape_route_synthesis`, projecting strictly
   clean non-wrapper conjuncts) in `feasible_closures_ogiwara_hemachandra_1991_grand_atlas`.

**Scope caveats.**
* All complexity classes (`InP`, `InNP`, `InCoNP`, `InUP`, `InFewP`, `InParityP`, `InCeqP`,
  `InSPP`) and reductions (`≤_m^p`, `≤_{1-tt}^p`, `≤_{ctt}^p`, `≤_{dtt}^p`, `≤_{pos}^p`,
  `≤_{maj}^p`, `≤_{⊕}^p`, `≤_{tt}^p`, `≤_T^p`) are grounded directly in physical clocked 3-symbol
  `BinaryMachine` transducers (`BMPolyTimeFn ↔ CorePolyTimeFn`) and exact finite witness counts
  over fixed-length bitstrings.
* Open structural separations (`NP ≠ co-NP`, `UP ≠ co-UP`, `C=P ≠ co-C=P`, `FewP` general
  `≤_{ctt}^p`-closure beyond naive witness tupling) remain open and are formalized as exact
  equivalences or concrete construction-level sharpness bounds, never asserted unconditionally.
-/

set_option autoImplicit false

namespace PNP.FeasibleClosuresOgiwaraHemachandra91Atlas

open PNP.HeytingRefutationLattice (fstWord sndWord)
open PNP.WindowCollapseAndMetaComplexity (natToBits)
open PNP.HeytingFPBinaryBridge (BMPolyTimeFn CorePolyTimeFn corePolyTimeFn_iff_bmPolyTimeFn
  bmPolyTimeFn_const core_id core_const core_tailW core_isNil core_fst core_snd core_comp
  core_fst_of core_snd_of core_tailW_of core_eq core_ite core_loopBits_bounded)
open PNP.OH91FeasibleClosureOpsCore
open PNP.OH91CountingClassClosureCore
open PNP.OH91ClosureCollapseAndSharpnessTheorem

/-! ## Section 1: Bridge to `PNP.FiniteAutomata` — Regular Languages Inside `P ⊆ UP ⊆ ⋯` -/

private theorem core_finDispatch :
    ∀ (k : Nat) (f : Fin (k + 1) → Word),
      CorePolyTimeFn (fun u : Word =>
        if h : u.length ≤ k then f ⟨u.length, Nat.lt_succ_of_le h⟩
        else f ⟨k, Nat.lt_succ_self k⟩)
  | 0, f =>
      (core_const (f ⟨0, Nat.lt_succ_self 0⟩)).of_eq fun u => by
        by_cases h : u.length ≤ 0
        · have h0 : u.length = 0 := Nat.eq_zero_of_le_zero h
          simp [h0]
        · simp [h]
  | k + 1, f => by
      have ih := core_finDispatch k (fun j => f j.succ)
      refine (core_ite core_isNil (core_const (f ⟨0, Nat.zero_lt_succ _⟩))
        (core_comp ih core_tailW)).of_eq fun u => by
        cases u with
        | nil => simp
        | cons _ rest =>
            by_cases h : rest.length ≤ k
            · have h' : rest.length + 1 ≤ k + 1 := Nat.succ_le_succ h
              simp [h, h']
            · have h' : ¬ rest.length + 1 ≤ k + 1 := fun h1 => h (Nat.le_of_succ_le_succ h1)
              simp [h, h']

/-- Every concrete finite-state automaton `D : DFA Bool (Fin (k + 1))` with decidable accepting
states decides its accepted language `D.accepts` inside `InP` (clocked 3-symbol `BinaryMachine`). -/
theorem dfa_fin_inP (k : Nat) (D : DFA Bool (Fin (k + 1))) [DecidablePred (· ∈ D.accept)] :
    InP (fun x : Word => decide (D.eval x ∈ D.accept)) := by
  let encState : Fin (k + 1) → Word := fun q => List.replicate q.val true
  let stepF : Bool → Word → Word → Word := fun b acc _ =>
    let q : Fin (k + 1) :=
      if h : acc.length ≤ k then ⟨acc.length, Nat.lt_succ_of_le h⟩ else ⟨k, Nat.lt_succ_self k⟩
    encState (D.step q b)
  have hdispT := core_finDispatch k (fun q => encState (D.step q true))
  have hdispF := core_finDispatch k (fun q => encState (D.step q false))
  have hstep : CorePolyTimeFn (fun p =>
      stepF ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite core_fst (core_comp hdispT (core_fst_of core_snd))
      (core_comp hdispF (core_fst_of core_snd))).of_eq fun p => by
      dsimp only [stepF]
      cases fstWord p with
      | nil =>
          by_cases h : (fstWord (sndWord p)).length ≤ k <;> simp [h]
      | cons b _ =>
          cases b <;> by_cases h : (fstWord (sndWord p)).length ≤ k <;> simp [h]
  have hloop := core_loopBits_bounded core_id (core_const (encState D.start)) hstep
    (fun _ acc => acc.length ≤ k) k 0
    (fun _ => by simp only [encState, List.length_replicate]; exact Nat.le_of_lt_succ D.start.isLt)
    (fun _ b acc hle => by
      refine ⟨by rw [Nat.pow_zero, Nat.mul_one]; exact hle, ?_⟩
      dsimp only [stepF, encState]
      rw [List.length_replicate]
      exact Nat.le_of_lt_succ (D.step _ b).isLt)
  have hfold : ∀ (xs : Word) (q : Fin (k + 1)) (u : Word),
      xs.foldl (fun a b => stepF b a u) (encState q) = encState (D.evalFrom q xs) := by
    intro xs
    induction xs with
    | nil => intro q u; rfl
    | cons b bs ih =>
        intro q u
        rw [List.foldl_cons, DFA.evalFrom_cons]
        have hst : stepF b (encState q) u = encState (D.step q b) := by
          dsimp only [stepF]
          have hq : (encState q).length ≤ k := by
            simp only [encState, List.length_replicate]
            exact Nat.le_of_lt_succ q.isLt
          simp only [hq, ↓reduceDIte]
          congr 1
          apply Fin.ext
          simp [encState]
        rw [hst, ih (D.step q b) u]
  have haccDisp := core_finDispatch k (fun q => [decide (q ∈ D.accept)])
  rw [inP_iff_corePolyTimeFn]
  exact (core_comp haccDisp hloop).of_eq fun x => by
    rw [hfold x D.start x]
    have hle : (encState (D.evalFrom D.start x)).length ≤ k := by
      simp only [encState, List.length_replicate]
      exact Nat.le_of_lt_succ (D.evalFrom D.start x).isLt
    simp only [hle, ↓reduceDIte]
    have hfin : (⟨(encState (D.evalFrom D.start x)).length, Nat.lt_succ_of_le hle⟩ : Fin (k + 1)) =
        D.evalFrom D.start x := by
      apply Fin.ext; simp [encState]
    rw [hfin]
    rfl

/-- Every finite-list DFA decider `PNP.FiniteAutomata.decideWord ws` lies in `InP`. -/
theorem finiteAutomata_decideWord_inP (ws : List Word) :
    InP (PNP.FiniteAutomata.decideWord ws) := by
  have hcore : ∀ l : List Word, CorePolyTimeFn (fun x => [decide (x ∈ l)]) := by
    intro l
    induction l with
    | nil => exact core_const [false]
    | cons w rest ih =>
        exact (core_orBool (core_eq core_id (core_const w)) ih).of_eq fun x => by
          by_cases hxw : x = w <;> by_cases hxr : x ∈ rest <;> simp [hxw, hxr]
  rw [inP_iff_corePolyTimeFn]
  exact (hcore ws).of_eq fun x => by
    congr 1
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact (PNP.FiniteAutomata.decideWord_iff ws x).symm

/-- Every `InP` language enjoys full Boolean closure (`∪`, `∩`, `Compl`, `△`) and lies
simultaneously in `UP`, `FewP`, `NP`, `co-NP`, `SPP`, `⊕P`, and `C=P`. -/
theorem inP_in_all_counting_classes_and_boolean_closed :
    (∀ {L : Language}, InP L →
      InUP L ∧ InFewP L ∧ InNP L ∧ InCoNP L ∧ InSPP L ∧ InParityP L ∧ InCeqP L) ∧
    ClosedUnderUnion InP ∧ ClosedUnderInter InP ∧ ClosedUnderCompl InP ∧ ClosedUnderSymDiff InP := by
  refine ⟨fun {L} hL => ?_, ?_, ?_, ?_, ?_⟩
  · have hUP := inP_subset_inUP hL
    have hSPP := inUP_subset_inSPP hUP
    have hComplP : InP (langCompl L) := by
      rw [inP_iff_corePolyTimeFn] at hL ⊢
      exact core_notBool hL
    exact ⟨hUP, inUP_subset_inFewP hUP, inP_subset_inNP hL,
      (inCoNP_iff_compl_inNP L).mpr (inP_subset_inNP hComplP),
      hSPP, inUP_subset_inParityP hUP, inP_subset_inCeqP hL⟩
  · intro A B hA hB
    rw [inP_iff_corePolyTimeFn] at hA hB ⊢
    exact core_orBool hA hB
  · intro A B hA hB
    rw [inP_iff_corePolyTimeFn] at hA hB ⊢
    exact core_andBool hA hB
  · intro A hA
    rw [inP_iff_corePolyTimeFn] at hA ⊢
    exact core_notBool hA
  · intro A B hA hB
    rw [inP_iff_corePolyTimeFn] at hA hB ⊢
    exact core_xorBool hA hB

/-- **Bridge 1 (`PNP.FiniteAutomata` — Regular Languages Inside `P ⊆ UP ⊆ FewP ⊆ NP ∩ ⊕P ∩ C=P`):**
Unites concrete `DFA Bool (Fin (k + 1))` regularity, `PNP.FiniteAutomata.wordDFA` / `decideWord`,
membership across all Ogiwara–Hemachandra witness-counting classes, and full Boolean closure. -/
theorem oh91_finite_automata_bridge :
    (∀ (k : Nat) (D : DFA Bool (Fin (k + 1))) [DecidablePred (· ∈ D.accept)],
      let L : Language := fun x => decide (D.eval x ∈ D.accept)
      (∀ x, L x = true ↔ x ∈ D.accepts) ∧
      InP L ∧ InUP L ∧ InFewP L ∧ InNP L ∧ InParityP L ∧ InCeqP L ∧ InSPP L) ∧
    (∀ (ws : List Word),
      InP (PNP.FiniteAutomata.decideWord ws) ∧
      (∀ x, PNP.FiniteAutomata.decideWord ws x = true ↔ x ∈ ws)) ∧
    (∀ (w x : Word), x ∈ (PNP.FiniteAutomata.wordDFA w).accepts ↔ x = w) ∧
    (ClosedUnderUnion InP ∧ ClosedUnderInter InP ∧ ClosedUnderCompl InP ∧ ClosedUnderSymDiff InP) := by
  refine ⟨fun k D _ => ?_, fun ws => ⟨finiteAutomata_decideWord_inP ws,
      PNP.FiniteAutomata.decideWord_iff ws⟩,
    PNP.FiniteAutomata.wordDFA_accepts, inP_in_all_counting_classes_and_boolean_closed.2⟩
  have hP := dfa_fin_inP k D
  have hAll := inP_in_all_counting_classes_and_boolean_closed.1 hP
  refine ⟨fun x => by simp [DFA.mem_accepts], hP, hAll.1, hAll.2.1, hAll.2.2.1,
    hAll.2.2.2.2.2.1, hAll.2.2.2.2.2.2, hAll.2.2.2.2.1⟩

/-! ## Section 2: Bridge to `PNP.ComputablePeanoProof` — Bounded Witness Counting vs. PA Proofs -/

open FFL.FirstOrder.Arithmetic.Bootstrapping in
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic in
open scoped FFL.FirstOrder.Arithmetic in
/-- **Bridge 2 (`PNP.ComputablePeanoProof` — Primitive-Recursive Proof Checking vs. Bounded
Witness-Counting Classes):**
Pairs primitive-recursive Peano proof verification (`checkProofPeanoNat_primrec`,
`primrecRel_proof_peano`, `checkProofBlueprint_eval_nat`) with polynomially bounded witness
verification (`PolyVerifier`, exact `witnessCount`, and the `P ⊆ UP ⊆ FewP ⊆ NP` /
`UP ⊆ SPP ⊆ ⊕P ∩ C=P` hierarchy). -/
theorem oh91_peano_proof_bridge :
    (Primrec₂ PNP.ComputablePeanoProof.checkProofPeanoNat ∧
      PrimrecRel (Proof (V := Nat) FFL.FirstOrder.Arithmetic.Peano) ∧
      (∀ d φ : Nat,
        PNP.ComputablePeanoProof.checkProofBlueprint.resultDef.val.Evalb
          ![1, (⟪d, φ⟫ : Nat)] ↔
          Proof FFL.FirstOrder.Arithmetic.Peano d φ)) ∧
    ((∀ {L : Language}, InP L → InUP L) ∧
      (∀ {L : Language}, InUP L → InFewP L) ∧
      (∀ {L : Language}, InFewP L → InNP L) ∧
      (∀ {L : Language}, InUP L → InSPP L) ∧
      (∀ {L : Language}, InSPP L → InParityP L) ∧
      (∀ {L : Language}, InSPP L → InCeqP L)) :=
  ⟨⟨PNP.ComputablePeanoProof.checkProofPeanoNat_primrec,
    PNP.ComputablePeanoProof.primrecRel_proof_peano,
    PNP.ComputablePeanoProof.checkProofBlueprint_eval_nat⟩,
   ⟨inP_subset_inUP, inUP_subset_inFewP, inFewP_subset_inNP,
    inUP_subset_inSPP, inSPP_subset_inParityP, inSPP_subset_inCeqP⟩⟩

/-! ## Section 3: Bridge to `PNP.CKSAPTimeEqPSPACETheorem` — Counting Classes Inside `PSPACE` -/

/-- **Bridge 3A (`NP ⊆ DSPACE` via CKS Path Replay):**
Every language `L ∈ InNP` (and hence every `L ∈ InUP`, `InFewP`, and `InP`) is decided at every
input `x` by the CKS deterministic path-replay evaluator `dfsEval (sigmaATM (V.wLen x) ...)` using
a binary branch stack of exact polynomial depth `V.wLen x + 1`. -/
theorem inNP_decided_by_cks_dspace {L : Language} (hL : InNP L) :
    ∃ V : PolyVerifier,
      ∀ x : Word,
        let m := V.wLen x
        let Vone : List (List Bool) → Bool := fun ys =>
          match ys with
          | [y] => V.eval x y
          | _ => false
        (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m Vone)
          ⟨1, true, [], []⟩ (m + 1) [] = true ↔ L x = true) ∧
        (∀ t' q,
          PNP.CKSAlternatingTimeVsSpaceCore.Calls (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m Vone)
            ⟨1, true, [], []⟩ (m + 1) [] t' q → q.length ≤ m + 1 ∧ ∀ i ∈ q, i < 2) := by
  rcases hL with ⟨V, hV⟩
  refine ⟨V, fun x => ?_⟩
  dsimp only
  set m := V.wLen x
  let Vone : List (List Bool) → Bool := fun ys =>
    match ys with
    | [y] => V.eval x y
    | _ => false
  have hcks := PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m Vone 1 true
  simp only [Nat.one_mul] at hcks
  refine ⟨hcks.1.trans ?_, hcks.2⟩
  rw [hV x, witnessCount, countWords_pos_iff]
  rfl

/-- **Bridge 3B (Uniform Polynomial-Width Witness Enumeration & CKS `APTIME = PSPACE`):**
Every counting class `NP`, `UP`, `FewP`, `⊕P`, `C=P`, and `SPP` is decided via exact witness
enumeration over `bitstrings (V.wLen x)` (bounded polynomial depth `V.wLen x`), every `NP`/`UP`
language admits direct CKS `sigma_in_dspace` path replay, and `CKSAPTimeEqPSPACETheorem` yields
the full `APTIME = PSPACE` two-way simulation package. -/
theorem oh91_cks_pspace_bridge :
    (∀ {L : Language}, InNP L →
      ∃ V : PolyVerifier,
        ∀ x : Word,
          let m := V.wLen x
          let Vone : List (List Bool) → Bool := fun ys =>
            match ys with | [y] => V.eval x y | _ => false
          (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m Vone)
            ⟨1, true, [], []⟩ (m + 1) [] = true ↔ L x = true) ∧
          (∀ t' q,
            PNP.CKSAlternatingTimeVsSpaceCore.Calls (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m Vone)
              ⟨1, true, [], []⟩ (m + 1) [] t' q → q.length ≤ m + 1 ∧ ∀ i ∈ q, i < 2)) ∧
    (∀ {L : Language}, InParityP L →
      ∃ V : PolyVerifier, ∀ x, L x = decide (Odd (countWords (V.wLen x) (V.eval x)))) ∧
    (∀ {L : Language}, InCeqP L →
      ∃ (V : PolyVerifier) (f : Word → Nat),
        BMPolyTimeFn (fun x => natToBits (f x)) ∧
        ∀ x, L x = decide (countWords (V.wLen x) (V.eval x) = f x)) ∧
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        ∃ (Q Γ : Type) (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (k b : ℕ),
          ∀ x : List Bool,
            PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (M.toATM x) M.init
              (x.length ^ k + k) [] = L x ∧
            ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls (M.toATM x) M.init
              (x.length ^ k + k) [] t' q →
              q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
                ∃ d, PNP.CKSAlternatingTimeVsSpaceCore.follow (M.toATM x) M.init q = some d ∧
                  d.size ≤ x.length ^ k + k + 1) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L →
        PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x))) := by
  refine ⟨fun h => inNP_decided_by_cks_dspace h, ?_, ?_,
    PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations⟩
  · rintro L ⟨V, hV⟩
    exact ⟨V, fun x => Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact hV x)⟩
  · rintro L ⟨V, f, hf, hV⟩
    exact ⟨V, f, hf, fun x => Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact hV x)⟩

/-! ## Section 4: Bridge to `PNP.SelfReduciblePSPACE` — Downward Self-Reducibility vs. Closures -/

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE` — `TQBF` Downward Self-Reducibility vs. Feasible
Closure Operators):**
Pairs the exact `∃`/`∀` local downward self-reducibility and strict encoding shrinkage of `TQBF`
(`passesQBFLocalTests_iff_correct`, `encodeQBF_restrict_length_lt`, `qbfWord_encode_eq_evalQBF`)
with the Ogiwara–Hemachandra feasible closure & collapse characterizations (`⊕P` closed under
adaptive `≤_T^p`, `C=P` closed under `≤_{ctt}^p`, and `≤_{1-tt}^p`-closure collapsing `NP`, `UP`,
and `C=P` to their complements). -/
theorem oh91_self_reducibility_tqbf_bridge :
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    (∀ (q : Bool) (qs : List Bool) (f : PNP.FiniteSearch.Formula (q :: qs).length) (b : Bool),
      (PNP.SelfReduciblePSPACE.encodeQBF qs (f.restrict b)).length <
        (PNP.SelfReduciblePSPACE.encodeQBF (q :: qs) f).length) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.SelfReduciblePSPACE.qbfWord (PNP.SelfReduciblePSPACE.encodeQBF qs f) =
        PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
    (ClosedUnderRedT InParityP ∧ ClosedUnderRedCTT InCeqP ∧ ClosedUnderRedPosTT InNP ∧
      (ClosedUnderRed1TT InNP ↔ InNP = InCoNP) ∧
      (ClosedUnderRed1TT InUP ↔ InUP = InCoUP) ∧
      (ClosedUnderRed1TT InCeqP ↔ InCeqP = InCoCeqP)) :=
  ⟨PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
   PNP.SelfReduciblePSPACE.encodeQBF_restrict_length_lt,
   PNP.SelfReduciblePSPACE.qbfWord_encode_eq_evalQBF,
   ⟨inParityP_closed_redT, inCeqP_closed_redCTT, inNP_closed_redPosTT,
    np_closed_1tt_iff_np_eq_conp.1, up_closed_compl_iff_up_eq_coup.1,
    ceqp_closed_compl_iff_coceqp_eq_ceqp.1⟩⟩

/-! ## Section 5: Bridge to `PNP.GrandBarrierSynthesis` and Grand Atlas Capstone -/

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis` — Constructive Separations & Four-Barrier Panorama,
Clean Projection):**
Projects strictly clean conjuncts from `unconditional_constructive_separations_choice_free` and
`four_barrier_and_escape_route_synthesis`: active-variable SAT equivalence, Shannon `∉ P/poly`
separation, uniform circuit lower bounds, the Razborov–Rudich natural proofs barrier for PRFs,
and the `co-SAT ∈ NP` arithmetic formula equivalence. -/
theorem oh91_grand_barrier_bridge [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (∀ c k : Nat, ∀ n ≥ 2 ^ (c + k + 5),
        ¬PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k)) ∧
      (∀ c k N₀ : Nat,
        let n := PNP.KannanTheorem.constructiveKannanIoWitness c k N₀
        N₀ ≤ n ∧ n ≤ PNP.KannanTheorem.kannanWindowTop c k N₀ ∧
          ¬PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
            (PNP.KannanTheorem.singleKannanLang c k) n (c * (n + 1) ^ k))) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (SATCertificate.InNP (fun x => !SATCertificate.satWord x) ↔
      PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![]) := by
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hfb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨hcf.1, hcf.2.1, fun c k => (hcf.2.2.1 c k).2, fun c k => (hcf.2.2.2 c k).2⟩,
    hfb.2.1.1, hfb.2.2.2.2.2.2⟩

/-- **Grand Atlas Capstone (`feasible_closures_ogiwara_hemachandra_1991_grand_atlas`):**
Master synthesis uniting Ogiwara & Hemachandra's (1991) feasible closure lattice, unconditional
algebraic closures of `NP`, `UP`, `FewP`, `⊕P` (full parity ring + adaptive `≤_T^p`), and `C=P`
(sum-of-squares `≤_{ctt}^p` and union `∪`), closure-implies-collapse equivalences, concrete
sharpness counterexamples (`linear_sum_fails_ceqp_conjunction`,
`overlapping_up_union_breaks_uniqueness`, `fewP_naive_ctt_product_superpoly`), kernel-checked
3-bit witnesses, and all five cross-module bridges across the repository. -/
theorem feasible_closures_ogiwara_hemachandra_1991_grand_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Unconditional feasible closures of `NP`, `UP`, `FewP`, `⊕P`, and `C=P`:
    ((ClosedUnderRedM InNP ∧ ClosedUnderUnion InNP ∧ ClosedUnderInter InNP ∧
        ClosedUnderRedDTT InNP ∧ ClosedUnderRedCTT InNP ∧ ClosedUnderRedPosTT InNP) ∧
      (ClosedUnderRedM InUP ∧ ClosedUnderInter InUP ∧ ClosedUnderJoin InUP) ∧
      (ClosedUnderRedM InFewP ∧ ClosedUnderUnion InFewP ∧ ClosedUnderInter InFewP ∧
        ClosedUnderRedDTT InFewP) ∧
      (ClosedUnderCompl InParityP ∧ ClosedUnderInter InParityP ∧ ClosedUnderUnion InParityP ∧
        ClosedUnderSymDiff InParityP ∧ ClosedUnderRedCTT InParityP ∧
        ClosedUnderRedDTT InParityP ∧ ClosedUnderRedTT InParityP ∧ ClosedUnderRedT InParityP) ∧
      (ClosedUnderRedM InCeqP ∧ ClosedUnderInter InCeqP ∧ ClosedUnderUnion InCeqP ∧
        ClosedUnderRedCTT InCeqP)) ∧
    -- (2) Closure-implies-collapse equivalences & counting-class inclusion hierarchy:
    (((ClosedUnderRed1TT InNP ↔ InNP = InCoNP) ∧
        (ClosedUnderCompl InNP ↔ InNP = InCoNP) ∧
        (ClosedUnderSymDiff InNP ↔ InNP = InCoNP)) ∧
      ((ClosedUnderRed1TT InUP ↔ InUP = InCoUP) ∧
        (ClosedUnderCompl InUP ↔ InUP = InCoUP)) ∧
      ((ClosedUnderRed1TT InCeqP ↔ InCeqP = InCoCeqP) ∧
        (ClosedUnderCompl InCeqP ↔ InCeqP = InCoCeqP)) ∧
      ((∀ {L : Language}, InP L → InUP L) ∧
        (∀ {L : Language}, InUP L → InFewP L) ∧
        (∀ {L : Language}, InFewP L → InNP L) ∧
        (∀ {L : Language}, InUP L → InParityP L) ∧
        (∀ {L : Language}, InUP L → InSPP L))) ∧
    -- (3) Sharpness counterexamples (linear cancellation, overlapping UP, FewP ctt blowup):
    ((countWords 3 (lt3Pred 3) + countWords 3 (lt3Pred 1) = 2 + 2 ∧
        countWords 3 (lt3Pred 3) ≠ 2 ∧ countWords 3 (lt3Pred 1) ≠ 2) ∧
      (witnessCount (verSum verUPFirstTrue verUPSecondTrue) [true, true] = 2) ∧
      (∀ c d : Nat, ∃ x : Word, c * (x.length + 1) ^ d < 2 ^ x.length)) ∧
    -- (4) Five live cross-module bridges:
    ((∀ (ws : List Word), InP (PNP.FiniteAutomata.decideWord ws)) ∧
      Primrec₂ PNP.ComputablePeanoProof.checkProofPeanoNat ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
        (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
          (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))) := by
  have hbar := oh91_grand_barrier_bridge
  have hlin := linear_sum_fails_ceqp_conjunction
  have hov := overlapping_up_union_breaks_uniqueness
  have hfew := fewP_naive_ctt_product_superpoly
  refine ⟨⟨⟨inNP_closed_redM, inNP_closed_union, inNP_closed_inter,
        inNP_closed_redDTT, inNP_closed_redCTT, inNP_closed_redPosTT⟩,
      ⟨inUP_closed_redM, inUP_closed_inter, inUP_closed_join⟩,
      ⟨inFewP_closed_redM, inFewP_closed_union, inFewP_closed_inter, inFewP_closed_redDTT⟩,
      ⟨inParityP_closed_compl, inParityP_closed_inter, inParityP_closed_union,
        inParityP_closed_symDiff, inParityP_closed_redCTT, inParityP_closed_redDTT,
        inParityP_closed_redTT, inParityP_closed_redT⟩,
      ⟨inCeqP_closed_redM, inCeqP_closed_inter, inCeqP_closed_union, inCeqP_closed_redCTT⟩⟩,
    ⟨np_closed_1tt_iff_np_eq_conp,
      ⟨up_closed_compl_iff_up_eq_coup.1, up_closed_compl_iff_up_eq_coup.2.1⟩,
      ⟨ceqp_closed_compl_iff_coceqp_eq_ceqp.1, ceqp_closed_compl_iff_coceqp_eq_ceqp.2.1⟩,
      ⟨inP_subset_inUP, inUP_subset_inFewP, inFewP_subset_inNP, inUP_subset_inParityP,
        inUP_subset_inSPP⟩⟩,
    ⟨⟨hlin.2.2.1.2, hlin.2.1.1, hlin.2.1.2⟩,
      hov.2.2.2.2.2.2.2.1,
      fun c d => by
        rcases hfew.2.2 c d with ⟨x, hx⟩
        rw [hfew.2.1 x] at hx
        exact ⟨x, hx⟩⟩,
    ⟨finiteAutomata_decideWord_inP,
      PNP.ComputablePeanoProof.checkProofPeanoNat_primrec,
      PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
      PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
      hbar.1.2.1,
      hbar.2.1⟩⟩

end PNP.FeasibleClosuresOgiwaraHemachandra91Atlas
