/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BDGMPDiffieHellmanAC0FregeProofs
import PNP.WeakAutomatabilityAndReflectionCore
import PNP.AtseriasBonetWeakAutomEquivalence
import PNP.ProofAutomatabilityCore

/-!
# BDGMP (`2004`) Non-Feasible Interpolation and Non-(Weak-)Automatability for `AC⁰`-Frege

This module establishes the main conditional proof-complexity lower bounds of Bonet, Domingo,
Gavaldà, Maciel, & Pitassi (*Comput. Complex.* **13(1–2)**:47–68, 2004,
`doi:10.1007/s00037-004-0183-5`) for constant-depth pure `AC⁰`-Frege (`ac0PKFregeSystem d`):

1. **Variable Renaming, Trace-Variable Extraction, & Linear-Size Partial Restriction for `AC⁰`-Frege
   (`Section 1`):**
   - `ac0Frege_mapVar`: depth-preserving, exact-size-preserving variable renaming on
     `AC0FregeRefutation cnf d`.
   - `ac0TraceVars` / `ac0UsedHyps`: linear-size extraction of all variables and hypothesis clauses
     referenced by an `AC0FregeRefutation`.
   - `ac0Frege_restrict`: depth-preserving, linear-size (`≤ 15 * π.symbolSize`) partial-assignment
     restriction of any `AC0FregeRefutation cnf d` (`d ≥ 1`) under any hypothesis-covering CNF `G`.
2. **Krajíček–Pudlák Bridge & `CircuitAutomatable` Hierarchy (`Section 2`):**
   - `ac0Frege_weaklyAutomatable_implies_feasible_interpolation`: for every `d ≥ 1`, weak
     automatability (`WeaklyAutomatable (ac0PKFregeSystem d)`) implies polynomial feasible
     interpolation (`AdmitsPolyFeasibleInterpolation (ac0PKFregeSystem d)`).
   - Defines `CircuitAutomatable` (non-uniform circuit proof-search automatability) and proves
     `circuitAutomatable_implies_weaklyAutomatable`, `sizeSimulates_ac0PKFrege_mono`, and
     `non_weaklyAutomatable_of_sizeSimulates`.
3. **BDGMP (`2004`) Main Conditional Barriers (`Section 3`):**
   - Defines subexponential Diffie–Hellman bit hardness `DiffieHellmanBitSubexpHard q` (no
     `2 ^ O(k ^ (1 / q))`-size Boolean circuit family computes every bit of `g ^ (a * b) % m` from
     `(g ^ a % m, g ^ b % m)`) and proves `dhBitSubexpHard_implies_pPolyHard`.
   - **`bdgmp_ac0Frege_no_feasible_interpolation`:** for every integer `q ≥ 1`, there exists a
     fixed constant depth `d₀ ≥ 1` such that for all `d ≥ d₀`, polynomial feasible interpolation
     for `ac0PKFregeSystem d` breaks `DiffieHellmanBitSubexpHard q`.
   - **`bdgmp_ac0Frege_not_automatable`:** for every `q ≥ 1`, there exists `d₀ ≥ 1` such that
     under `DiffieHellmanBitSubexpHard q`, for every `d ≥ d₀`, `ac0PKFregeSystem d` admits neither
     polynomial feasible interpolation, nor weak automatability, nor circuit automatability — and
     every system `Q` that size-simulates `ac0PKFregeSystem d` likewise fails both weak and circuit
     automatability.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BDGMPAC0FregeNonInterpAndNonAutom

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.BoundedDepthFregeAndInterpolation
  (InterpCircuit InterpWire InterpGate CNFProofSystem SplitCNF isVarX isVarY isVarZ
    splitVarX splitVarY splitVarZ splitAssign splitAssign_varX splitAssign_varY splitAssign_varZ
    AdmitsFeasibleInterpolation AdmitsPolyFeasibleInterpolation)
open PNP.AC02FregeWRPBarrier
  (AC02Formula litToAC02 litToAC02_depth clauseToAC02 clauseToAC02_depth)
open PNP.ParisWilkieAC0FregeIndependence
  (AC0Sequent AC0FregeStep ac0FregeRun ac0FregeStepsValid ac0FregeRun_length
    ac0FregeRun_append ac0FregeStepsValid_append AC0FregeDerivation AC0FregeRefutation
    ac0PKFregeSystem listSubsetBool_ac0_eq_true_iff)
open PNP.WeakAutomatabilityAndReflectionCore
  (codeVarCount cnfCode InputWire circuitSubst circuitSubst_eval circuitSubst_size
    circuitSubst_wf substAssign circuitNegate circuitNegate_eval circuitNegate_size
    circuitNegate_wf WeaklyAutomatable SizeSimulates weaklyAutomatable_of_sizeSimulates
    listPos listPos_lt getElem?_listPos mapLit mapClause mapCNF extractZVar
    renameToList pushAssign)
open PNP.BonetPitassiRazFregeBarrier
  (dhSplitCNF dhPubAssign dhPubXVal dhPubYVal ComputesDHBit DiffieHellmanBitComputableInPPoly
    DiffieHellmanBitHardness dh_split_characterization testBit_finNatVal)
open PNP.BDGMPRedundantArithmeticAC0Core
  (ac02_hasNoXor_orList ac02_size_pos)
open PNP.BDGMPDiffieHellmanAC0FregeProofs
  (ac0PKFrege_depth_mono bdgmp_ac0Frege_refutes_dhSplitCNF)

/-! ## Section 1: `AC0FregeRefutation` Variable Renaming, Variable Extraction, & Restriction -/

section AC0FregeOperations

private theorem ac0FregeStepsValid_hasNoXor_inv_local {n : Nat} (cnf : CNF n)
    (steps : List (AC0FregeStep n)) :
    ∀ (prev : List (AC0Sequent n)),
      ac0FregeStepsValid cnf prev steps = true →
      (∀ S ∈ prev, S.hasNoXor = true) →
      ∀ S ∈ ac0FregeRun prev steps, S.hasNoXor = true := by
  induction steps with
  | nil => intro prev _ hprev S hS; exact hprev S hS
  | cons s ss ih =>
      intro prev hv hprev S hS
      simp only [ac0FregeStepsValid, Bool.and_eq_true] at hv
      apply ih (prev ++ [s.sequent]) hv.2
      · intro T hT
        rcases List.mem_append.mp hT with h1 | h2
        · exact hprev T h1
        · obtain rfl := List.mem_singleton.mp h2
          exact AC0FregeStep.hasNoXor_of_valid hv.1 hprev
      · exact hS

private theorem list_getD_map_eq {α β : Type} (f : α → β) (d : α) :
    ∀ (l : List α) (k : Nat), (l.map f).getD k (f d) = f (l.getD k d)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, k + 1 => list_getD_map_eq f d xs k

private theorem ac0FregeRun_eq_prev_append_map {n : Nat} :
    ∀ (prev : List (AC0Sequent n)) (ss : List (AC0FregeStep n)),
      ac0FregeRun prev ss = prev ++ ss.map AC0FregeStep.sequent
  | prev, [] => (List.append_nil prev).symm
  | prev, s :: ss => by
      rw [ac0FregeRun, List.map_cons, ac0FregeRun_eq_prev_append_map (prev ++ [s.sequent]) ss,
        List.append_assoc, List.singleton_append]

private theorem ac0FregeRun_nil_eq_map {n : Nat} (ss : List (AC0FregeStep n)) :
    ac0FregeRun [] ss = ss.map AC0FregeStep.sequent := by
  rw [ac0FregeRun_eq_prev_append_map, List.nil_append]

private theorem foldl_sum_seqSize_append {n : Nat} (xs ys : List (AC0Sequent n)) (acc : Nat) :
    (xs ++ ys).foldl (fun a S => a + S.size) acc =
      ys.foldl (fun a S => a + S.size) (xs.foldl (fun a S => a + S.size) acc) :=
  List.foldl_append

private theorem foldl_sum_seqSize_shift {n : Nat} :
    ∀ (xs : List (AC0Sequent n)) (acc : Nat),
      xs.foldl (fun a S => a + S.size) acc = acc + xs.foldl (fun a S => a + S.size) 0
  | [], acc => (Nat.add_zero acc).symm
  | S :: rest, acc => by
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_sum_seqSize_shift rest (acc + S.size), foldl_sum_seqSize_shift rest S.size,
        Nat.add_assoc]

private theorem foldl_max_depth_le_iff {n : Nat} :
    ∀ (xs : List (AC0Sequent n)) (acc d : Nat),
      xs.foldl (fun a S => max a S.depth) acc ≤ d ↔ acc ≤ d ∧ ∀ S ∈ xs, S.depth ≤ d
  | [], acc, d => by simp
  | S :: rest, acc, d => by
      simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
      rw [foldl_max_depth_le_iff rest (max acc S.depth) d, Nat.max_le]
      tauto

private theorem ac0Seq_size_pos {n : Nat} (S : AC0Sequent n) : 1 ≤ S.size := by
  dsimp only [AC0Sequent.size]; omega

private theorem length_le_foldl_sum_seqSize {n : Nat} :
    ∀ (xs : List (AC0Sequent n)), xs.length ≤ xs.foldl (fun a S => a + S.size) 0
  | [] => Nat.le_refl 0
  | S :: rest => by
      simp only [List.length_cons, List.foldl_cons, Nat.zero_add]
      rw [foldl_sum_seqSize_shift rest S.size]
      have h1 := ac0Seq_size_pos S
      have h2 := length_le_foldl_sum_seqSize rest
      omega

/-! ### Variable Renaming on `AC02Formula`, `AC0Sequent`, `AC0FregeStep`, and `AC0FregeRefutation` -/

mutual
  /-- Rename variables inside an `AC02Formula n` along `f : Fin n → Fin m`. -/
  def ac02MapVar {n m : Nat} (f : Fin n → Fin m) : AC02Formula n → AC02Formula m
    | .var v => .var (f v)
    | .const b => .const b
    | .neg φ => .neg (ac02MapVar f φ)
    | .andList fs => .andList (ac02MapVarList f fs)
    | .orList fs => .orList (ac02MapVarList f fs)
    | .xorList fs => .xorList (ac02MapVarList f fs)

  /-- Elementwise variable renaming on lists of `AC02Formula n`. -/
  def ac02MapVarList {n m : Nat} (f : Fin n → Fin m) : List (AC02Formula n) → List (AC02Formula m)
    | [] => []
    | φ :: rest => ac02MapVar f φ :: ac02MapVarList f rest
end

private theorem ac02MapVarList_eq_map {n m : Nat} (f : Fin n → Fin m) :
    ∀ fs : List (AC02Formula n), ac02MapVarList f fs = fs.map (ac02MapVar f)
  | [] => rfl
  | φ :: rest => by simp only [ac02MapVarList, List.map_cons, ac02MapVarList_eq_map f rest]

mutual
  private theorem ac02MapVar_depth {n m : Nat} (f : Fin n → Fin m) :
      ∀ φ : AC02Formula n, (ac02MapVar f φ).depth = φ.depth
    | .var _ | .const _ => rfl
    | .neg φ => ac02MapVar_depth f φ
    | .andList fs | .orList fs | .xorList fs =>
        congrArg (1 + ·) (ac02MapVarList_maxDepth f fs)

  private theorem ac02MapVarList_maxDepth {n m : Nat} (f : Fin n → Fin m) :
      ∀ fs : List (AC02Formula n),
        AC02Formula.depth.maxDepth (ac02MapVarList f fs) = AC02Formula.depth.maxDepth fs
    | [] => rfl
    | φ :: rest => by
        dsimp only [ac02MapVarList, AC02Formula.depth.maxDepth]
        rw [ac02MapVar_depth f φ, ac02MapVarList_maxDepth f rest]
end

mutual
  private theorem ac02MapVar_size {n m : Nat} (f : Fin n → Fin m) :
      ∀ φ : AC02Formula n, (ac02MapVar f φ).size = φ.size
    | .var _ | .const _ => rfl
    | .neg φ => congrArg (1 + ·) (ac02MapVar_size f φ)
    | .andList fs | .orList fs | .xorList fs =>
        congrArg (1 + ·) (ac02MapVarList_sumSize f fs)

  private theorem ac02MapVarList_sumSize {n m : Nat} (f : Fin n → Fin m) :
      ∀ fs : List (AC02Formula n),
        AC02Formula.size.sumSize (ac02MapVarList f fs) = AC02Formula.size.sumSize fs
    | [] => rfl
    | φ :: rest => by
        dsimp only [ac02MapVarList, AC02Formula.size.sumSize]
        rw [ac02MapVar_size f φ, ac02MapVarList_sumSize f rest]
end

mutual
  private theorem ac02MapVar_hasNoXor {n m : Nat} (f : Fin n → Fin m) :
      ∀ φ : AC02Formula n, (ac02MapVar f φ).hasNoXor = φ.hasNoXor
    | .var _ | .const _ => rfl
    | .neg φ => ac02MapVar_hasNoXor f φ
    | .andList fs | .orList fs => ac02MapVarList_allNoXor f fs
    | .xorList _ => rfl

  private theorem ac02MapVarList_allNoXor {n m : Nat} (f : Fin n → Fin m) :
      ∀ fs : List (AC02Formula n),
        AC02Formula.hasNoXor.allNoXor (ac02MapVarList f fs) = AC02Formula.hasNoXor.allNoXor fs
    | [] => rfl
    | φ :: rest => by
        dsimp only [ac02MapVarList, AC02Formula.hasNoXor.allNoXor]
        rw [ac02MapVar_hasNoXor f φ, ac02MapVarList_allNoXor f rest]
end

private theorem ac02MapVar_litToAC02 {n m : Nat} (f : Fin n → Fin m) (l : Lit n) :
    ac02MapVar f (litToAC02 l) = litToAC02 (mapLit f l) := by
  dsimp only [litToAC02, mapLit]
  cases l.sign <;> rfl

private theorem ac02MapVar_clauseToAC02 {n m : Nat} (f : Fin n → Fin m) (c : Clause n) :
    ac02MapVar f (clauseToAC02 c) = clauseToAC02 (mapClause f c) := by
  dsimp only [clauseToAC02, mapClause, ac02MapVar]
  rw [ac02MapVarList_eq_map, List.map_map, List.map_map]
  congr 1; apply List.map_congr_left; intro l _
  exact ac02MapVar_litToAC02 f l

/-- Rename variables inside an `AC0Sequent n` along `f : Fin n → Fin m`. -/
def ac0SeqMapVar {n m : Nat} (f : Fin n → Fin m) (S : AC0Sequent n) : AC0Sequent m :=
  ⟨S.lhs.map (ac02MapVar f), S.rhs.map (ac02MapVar f)⟩

private theorem ac0SeqMapVar_depth {n m : Nat} (f : Fin n → Fin m) (S : AC0Sequent n) :
    (ac0SeqMapVar f S).depth = S.depth := by
  dsimp only [ac0SeqMapVar, AC0Sequent.depth]
  rw [← ac02MapVarList_eq_map, ← ac02MapVarList_eq_map,
    ac02MapVarList_maxDepth, ac02MapVarList_maxDepth]

private theorem ac0SeqMapVar_size {n m : Nat} (f : Fin n → Fin m) (S : AC0Sequent n) :
    (ac0SeqMapVar f S).size = S.size := by
  dsimp only [ac0SeqMapVar, AC0Sequent.size]
  rw [← ac02MapVarList_eq_map, ← ac02MapVarList_eq_map,
    ac02MapVarList_sumSize, ac02MapVarList_sumSize]

private theorem ac0SeqMapVar_hasNoXor {n m : Nat} (f : Fin n → Fin m) (S : AC0Sequent n) :
    (ac0SeqMapVar f S).hasNoXor = S.hasNoXor := by
  dsimp only [ac0SeqMapVar, AC0Sequent.hasNoXor]
  rw [List.all_map, List.all_map]
  congr 1 <;> (congr 1; funext φ; exact ac02MapVar_hasNoXor f φ)

/-- Rename variables inside an `AC0FregeStep n` along `f : Fin n → Fin m`. -/
def ac0StepMapVar {n m : Nat} (f : Fin n → Fin m) : AC0FregeStep n → AC0FregeStep m
  | .ax φ => .ax (ac02MapVar f φ)
  | .hyp c => .hyp (mapClause f c)
  | .constFalseL => .constFalseL
  | .constTrueR => .constTrueR
  | .struct i Γ' Δ' => .struct i (Γ'.map (ac02MapVar f)) (Δ'.map (ac02MapVar f))
  | .cut i j φ Γ Δ => .cut i j (ac02MapVar f φ) (Γ.map (ac02MapVar f)) (Δ.map (ac02MapVar f))
  | .negL i φ Γ Δ => .negL i (ac02MapVar f φ) (Γ.map (ac02MapVar f)) (Δ.map (ac02MapVar f))
  | .negR i φ Γ Δ => .negR i (ac02MapVar f φ) (Γ.map (ac02MapVar f)) (Δ.map (ac02MapVar f))
  | .andL i k fs Γ Δ =>
      .andL i k (fs.map (ac02MapVar f)) (Γ.map (ac02MapVar f)) (Δ.map (ac02MapVar f))
  | .andR idxs fs Γ Δ =>
      .andR idxs (fs.map (ac02MapVar f)) (Γ.map (ac02MapVar f)) (Δ.map (ac02MapVar f))
  | .orL idxs fs Γ Δ =>
      .orL idxs (fs.map (ac02MapVar f)) (Γ.map (ac02MapVar f)) (Δ.map (ac02MapVar f))
  | .orR i k fs Γ Δ =>
      .orR i k (fs.map (ac02MapVar f)) (Γ.map (ac02MapVar f)) (Δ.map (ac02MapVar f))

private theorem ac0StepMapVar_sequent {n m : Nat} (f : Fin n → Fin m) (s : AC0FregeStep n) :
    (ac0StepMapVar f s).sequent = ac0SeqMapVar f s.sequent := by
  cases s with
  | ax _ | constFalseL | constTrueR | struct _ _ _ | cut _ _ _ _ _ | negL _ _ _ _ | negR _ _ _ _ => rfl
  | hyp c =>
      dsimp only [ac0StepMapVar, AC0FregeStep.sequent, ac0SeqMapVar, List.map]
      rw [ac02MapVar_clauseToAC02]
  | andL _ _ fs _ _ | andR _ fs _ _ | orL _ fs _ _ | orR _ _ fs _ _ =>
      dsimp only [ac0StepMapVar, AC0FregeStep.sequent, ac0SeqMapVar, List.map, ac02MapVar]
      rw [ac02MapVarList_eq_map]

private theorem ac0StepMapVar_isValid {n m : Nat} (f : Fin n → Fin m) (cnf : CNF n)
    (prev : List (AC0Sequent n)) (s : AC0FregeStep n)
    (hv : s.isValid cnf prev = true) :
    (ac0StepMapVar f s).isValid (mapCNF f cnf) (prev.map (ac0SeqMapVar f)) = true := by
  cases s with
  | ax φ =>
      dsimp only [ac0StepMapVar, AC0FregeStep.isValid] at hv ⊢
      rwa [ac02MapVar_hasNoXor]
  | hyp c =>
      dsimp only [ac0StepMapVar, AC0FregeStep.isValid] at hv ⊢
      exact decide_eq_true (List.mem_map_of_mem (of_decide_eq_true hv))
  | constFalseL | constTrueR => rfl
  | struct i Γ' Δ' =>
      dsimp only [ac0StepMapVar, AC0FregeStep.isValid] at hv ⊢
      rw [List.getElem?_map]
      cases hi : prev[i]? with
      | none => rw [hi] at hv; cases hv
      | some S =>
          rw [hi] at hv
          simp only [Option.map_some, Bool.and_eq_true, List.all_map] at hv ⊢
          refine ⟨⟨⟨(listSubsetBool_ac0_eq_true_iff _ _).mpr fun x hx => ?_,
            (listSubsetBool_ac0_eq_true_iff _ _).mpr fun x hx => ?_⟩, ?_⟩, ?_⟩
          · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
            exact List.mem_map_of_mem ((listSubsetBool_ac0_eq_true_iff _ _).mp hv.1.1.1 y hy)
          · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
            exact List.mem_map_of_mem ((listSubsetBool_ac0_eq_true_iff _ _).mp hv.1.1.2 y hy)
          · rw [List.all_eq_true]; intro y hy
            dsimp only [Function.comp_apply]; rw [ac02MapVar_hasNoXor]
            exact List.all_eq_true.mp hv.1.2 y hy
          · rw [List.all_eq_true]; intro y hy
            dsimp only [Function.comp_apply]; rw [ac02MapVar_hasNoXor]
            exact List.all_eq_true.mp hv.2 y hy
  | cut i j φ Γ Δ =>
      dsimp only [ac0StepMapVar, AC0FregeStep.isValid] at hv ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
      rw [List.getElem?_map, List.getElem?_map, hv.1, hv.2]
      exact ⟨rfl, rfl⟩
  | negL i φ Γ Δ | negR i φ Γ Δ =>
      dsimp only [ac0StepMapVar, AC0FregeStep.isValid] at hv ⊢
      simp only [decide_eq_true_eq] at hv ⊢
      rw [List.getElem?_map, hv]; rfl
  | andL i k fs Γ Δ | orR i k fs Γ Δ =>
      dsimp only [ac0StepMapVar, AC0FregeStep.isValid] at hv ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_map, List.all_map] at hv ⊢
      refine ⟨⟨hv.1.1, List.all_eq_true.mpr fun y hy => by
        dsimp only [Function.comp_apply]; rw [ac02MapVar_hasNoXor]
        exact List.all_eq_true.mp hv.1.2 y hy⟩, ?_⟩
      rw [List.getElem?_map, hv.2]
      have hget : (fs.map (ac02MapVar f)).getD k (.const false) =
          ac02MapVar f (fs.getD k (.const false)) := list_getD_map_eq (ac02MapVar f) (.const false) fs k
      rw [hget]; rfl
  | andR idxs fs Γ Δ | orL idxs fs Γ Δ =>
      dsimp only [ac0StepMapVar, AC0FregeStep.isValid] at hv ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_map, List.all_map] at hv ⊢
      refine ⟨⟨⟨hv.1.1.1,
        List.all_eq_true.mpr fun y hy => by
          dsimp only [Function.comp_apply]; rw [ac02MapVar_hasNoXor]
          exact List.all_eq_true.mp hv.1.1.2 y hy⟩,
        List.all_eq_true.mpr fun y hy => by
          dsimp only [Function.comp_apply]; rw [ac02MapVar_hasNoXor]
          exact List.all_eq_true.mp hv.1.2 y hy⟩,
        List.all_eq_true.mpr fun p hp => ?_⟩
      obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp hp
      have hk1 : k < idxs.length := by simp at hk; omega
      have hk2 : k < fs.length := by omega
      have hp1 : p.1 = idxs[k] := by rw [← hpk]; simp
      have hp2 : p.2 = ac02MapVar f fs[k] := by rw [← hpk]; simp
      have hzip : (idxs[k], fs[k]) ∈ idxs.zip fs := by
        rw [List.mem_iff_getElem]; exact ⟨k, by simp [hk1, hk2], by simp⟩
      have hprev := of_decide_eq_true (List.all_eq_true.mp hv.2 _ hzip)
      rw [hp1, hp2, List.getElem?_map, hprev]
      exact decide_eq_true rfl

private theorem ac0StepsMapVar_valid {n m : Nat} (f : Fin n → Fin m) (cnf : CNF n) :
    ∀ (ss : List (AC0FregeStep n)) (prev : List (AC0Sequent n)),
      ac0FregeStepsValid cnf prev ss = true →
      ac0FregeStepsValid (mapCNF f cnf) (prev.map (ac0SeqMapVar f)) (ss.map (ac0StepMapVar f)) = true
  | [], _, _ => rfl
  | s :: ss, prev, hv => by
      simp only [List.map_cons, ac0FregeStepsValid, Bool.and_eq_true] at hv ⊢
      refine ⟨ac0StepMapVar_isValid f cnf prev s hv.1, ?_⟩
      have hsub := ac0StepsMapVar_valid f cnf ss (prev ++ [s.sequent]) hv.2
      rwa [List.map_append, List.map_singleton, ← ac0StepMapVar_sequent f s] at hsub

/-- **Exact-Size, Depth-Preserving Variable Renaming for `AC0FregeRefutation` (`ac0Frege_mapVar`):**
maps any `AC0FregeRefutation cnf d` along `f : Fin n → Fin m` to an
`AC0FregeRefutation (mapCNF f cnf) d` with identical depth and symbol size. -/
def ac0Frege_mapVar {n m d : Nat} {cnf : CNF n} (f : Fin n → Fin m)
    (π : AC0FregeRefutation cnf d) : AC0FregeRefutation (mapCNF f cnf) d where
  steps := π.steps.map (ac0StepMapVar f)
  valid := ac0StepsMapVar_valid f cnf π.steps [] π.valid
  nonempty := by intro h; exact π.nonempty (List.map_eq_nil_iff.mp h)
  last_eq := by
    rw [ac0FregeRun_nil_eq_map, List.map_map, List.length_map]
    have hcomp : AC0FregeStep.sequent ∘ ac0StepMapVar f = ac0SeqMapVar f ∘ AC0FregeStep.sequent := by
      funext s; exact ac0StepMapVar_sequent f s
    rw [hcomp, ← List.map_map, ← ac0FregeRun_nil_eq_map]
    have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
    have hlt : π.steps.length - 1 < (ac0FregeRun [] π.steps).length := by
      rw [ac0FregeRun_length, List.length_nil, Nat.zero_add]; omega
    have hlast := π.last_eq
    rw [List.getD_eq_getElem _ _ hlt] at hlast
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hlt), List.getElem_map, hlast]
    rfl
  depth_le := by
    rw [ac0FregeRun_nil_eq_map, List.map_map]
    have hcomp : AC0FregeStep.sequent ∘ ac0StepMapVar f = ac0SeqMapVar f ∘ AC0FregeStep.sequent := by
      funext s; exact ac0StepMapVar_sequent f s
    rw [hcomp, ← List.map_map, ← ac0FregeRun_nil_eq_map]
    rw [foldl_max_depth_le_iff]
    refine ⟨Nat.zero_le d, fun S hS => ?_⟩
    obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hS
    rw [ac0SeqMapVar_depth]
    exact ((foldl_max_depth_le_iff _ 0 d).mp π.depth_le).2 T hT
  no_xor := by
    rw [ac0FregeRun_nil_eq_map, List.map_map]
    have hcomp : AC0FregeStep.sequent ∘ ac0StepMapVar f = ac0SeqMapVar f ∘ AC0FregeStep.sequent := by
      funext s; exact ac0StepMapVar_sequent f s
    rw [hcomp, ← List.map_map, ← ac0FregeRun_nil_eq_map, List.all_map, List.all_eq_true]
    intro T hT; dsimp only [Function.comp_apply]; rw [ac0SeqMapVar_hasNoXor]
    exact List.all_eq_true.mp π.no_xor T hT

/-- `ac0Frege_mapVar` preserves `symbolSize` identically. -/
theorem ac0Frege_mapVar_symbolSize {n m d : Nat} {cnf : CNF n} (f : Fin n → Fin m)
    (π : AC0FregeRefutation cnf d) : (ac0Frege_mapVar f π).symbolSize = π.symbolSize := by
  dsimp only [ac0Frege_mapVar, AC0FregeDerivation.symbolSize]
  rw [ac0FregeRun_nil_eq_map, List.map_map]
  have hcomp : AC0FregeStep.sequent ∘ ac0StepMapVar f = ac0SeqMapVar f ∘ AC0FregeStep.sequent := by
    funext s; exact ac0StepMapVar_sequent f s
  rw [hcomp, ← List.map_map, ← ac0FregeRun_nil_eq_map]
  congr 1
  have haux : ∀ (xs : List (AC0Sequent n)) (acc : Nat),
      (xs.map (ac0SeqMapVar f)).foldl (fun a S => a + S.size) acc =
        xs.foldl (fun a S => a + S.size) acc := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons S rest ih =>
        intro acc; simp only [List.map_cons, List.foldl_cons, ac0SeqMapVar_size]; exact ih _
  exact haux _ 0

/-! ### Active Variables & Hypothesis Clauses of an `AC0FregeRefutation` -/

mutual
  /-- List all variable occurrences in an `AC02Formula n`. -/
  def ac02Vars {n : Nat} : AC02Formula n → List (Fin n)
    | .var v => [v]
    | .const _ => []
    | .neg φ => ac02Vars φ
    | .andList fs | .orList fs | .xorList fs => ac02ListVars fs

  /-- List all variable occurrences in a list of `AC02Formula n`. -/
  def ac02ListVars {n : Nat} : List (AC02Formula n) → List (Fin n)
    | [] => []
    | φ :: rest => ac02Vars φ ++ ac02ListVars rest
end

mutual
  private theorem ac02Vars_length_le_size {n : Nat} :
      ∀ φ : AC02Formula n, (ac02Vars φ).length ≤ φ.size
    | .var _ => Nat.le_refl 1
    | .const _ => Nat.zero_le 1
    | .neg φ => Nat.le_trans (ac02Vars_length_le_size φ) (by dsimp only [AC02Formula.size]; omega)
    | .andList fs | .orList fs | .xorList fs =>
        Nat.le_trans (ac02ListVars_length_le_sumSize fs) (by dsimp only [AC02Formula.size]; omega)

  private theorem ac02ListVars_length_le_sumSize {n : Nat} :
      ∀ fs : List (AC02Formula n), (ac02ListVars fs).length ≤ AC02Formula.size.sumSize fs
    | [] => Nat.le_refl 0
    | φ :: rest => by
        dsimp only [ac02ListVars, AC02Formula.size.sumSize]
        rw [List.length_append]
        exact Nat.add_le_add (ac02Vars_length_le_size φ) (ac02ListVars_length_le_sumSize rest)
end

private theorem mem_ac02Vars_of_mem_clause {n : Nat} {c : Clause n} {l : Lit n} (hl : l ∈ c) :
    l.var ∈ ac02Vars (clauseToAC02 c) := by
  dsimp only [clauseToAC02, ac02Vars]
  have aux : ∀ (cs : List (Lit n)), l ∈ cs → l.var ∈ ac02ListVars (cs.map litToAC02) := by
    intro cs
    induction cs with
    | nil => intro h; cases h
    | cons x xs ih =>
        intro hx
        dsimp only [List.map, ac02ListVars]
        rcases List.mem_cons.mp hx with rfl | hrest
        · refine List.mem_append_left _ ?_
          dsimp only [litToAC02]; cases l.sign <;> exact List.mem_cons_self
        · exact List.mem_append_right _ (ih hrest)
  exact aux c hl

/-- Collect all variable occurrences across a sequent trace. -/
def ac0TraceVars {n : Nat} (trace : List (AC0Sequent n)) : List (Fin n) :=
  trace.flatMap fun S => ac02ListVars S.lhs ++ ac02ListVars S.rhs

private theorem ac0TraceVars_length_le {n : Nat} :
    ∀ trace : List (AC0Sequent n),
      (ac0TraceVars trace).length ≤ trace.foldl (fun a S => a + S.size) 0
  | [] => Nat.le_refl 0
  | S :: rest => by
      dsimp only [ac0TraceVars] at *
      rw [List.flatMap_cons, List.length_append, List.length_append, List.foldl_cons, Nat.zero_add,
        foldl_sum_seqSize_shift rest S.size]
      have hL := ac02ListVars_length_le_sumSize S.lhs
      have hR := ac02ListVars_length_le_sumSize S.rhs
      have hrest := ac0TraceVars_length_le rest
      dsimp only [ac0TraceVars] at hrest
      have hSsz : S.size = AC02Formula.size.sumSize S.lhs + AC02Formula.size.sumSize S.rhs + 1 := rfl
      omega

/-- Collect all hypothesis clauses invoked by `.hyp c` steps in `steps`. -/
def ac0UsedHyps {n : Nat} : List (AC0FregeStep n) → List (Clause n)
  | [] => []
  | .hyp c :: rest => c :: ac0UsedHyps rest
  | _ :: rest => ac0UsedHyps rest

private theorem mem_ac0UsedHyps_iff {n : Nat} {c : Clause n} :
    ∀ {steps : List (AC0FregeStep n)}, c ∈ ac0UsedHyps steps ↔ AC0FregeStep.hyp c ∈ steps
  | [] => by simp [ac0UsedHyps]
  | s :: ss => by
      cases s with
      | hyp c' =>
          simp only [ac0UsedHyps, List.mem_cons, AC0FregeStep.hyp.injEq, mem_ac0UsedHyps_iff]
      | ax _ | constFalseL | constTrueR | struct _ _ _ | cut _ _ _ _ _
      | negL _ _ _ _ | negR _ _ _ _ | andL _ _ _ _ _ | andR _ _ _ _
      | orL _ _ _ _ | orR _ _ _ _ _ =>
          simp only [ac0UsedHyps, List.mem_cons, reduceCtorEq, false_or, mem_ac0UsedHyps_iff]

private theorem ac0UsedHyps_length_le {n : Nat} :
    ∀ steps : List (AC0FregeStep n), (ac0UsedHyps steps).length ≤ steps.length
  | [] => Nat.le_refl 0
  | .hyp _ :: rest => Nat.succ_le_succ (ac0UsedHyps_length_le rest)
  | .ax _ :: rest | .constFalseL :: rest | .constTrueR :: rest | .struct _ _ _ :: rest
  | .cut _ _ _ _ _ :: rest | .negL _ _ _ _ :: rest | .negR _ _ _ _ :: rest
  | .andL _ _ _ _ _ :: rest | .andR _ _ _ _ :: rest | .orL _ _ _ _ :: rest
  | .orR _ _ _ _ _ :: rest => Nat.le_trans (ac0UsedHyps_length_le rest) (Nat.le_succ _)

private theorem mem_cnf_of_ac0Hyp {n : Nat} {cnf : CNF n} {c : Clause n} :
    ∀ (steps : List (AC0FregeStep n)) (prev : List (AC0Sequent n)),
      ac0FregeStepsValid cnf prev steps = true → AC0FregeStep.hyp c ∈ steps → c ∈ cnf
  | [], _, _, h => by cases h
  | s :: ss, prev, hv, hs => by
      simp only [ac0FregeStepsValid, Bool.and_eq_true] at hv
      rcases List.mem_cons.mp hs with rfl | hrest
      · exact of_decide_eq_true hv.1
      · exact mem_cnf_of_ac0Hyp ss (prev ++ [s.sequent]) hv.2 hrest

private theorem mem_ac0TraceVars_of_hyp {n : Nat} {steps : List (AC0FregeStep n)} {c : Clause n}
    {l : Lit n} (hc : AC0FregeStep.hyp c ∈ steps) (hl : l ∈ c) :
    l.var ∈ ac0TraceVars (ac0FregeRun [] steps) := by
  rw [ac0FregeRun_nil_eq_map]
  refine List.mem_flatMap.mpr ⟨⟨[], [clauseToAC02 c]⟩, List.mem_map.mpr ⟨.hyp c, hc, rfl⟩, ?_⟩
  refine List.mem_append_right _ ?_
  dsimp only [ac02ListVars]
  exact List.mem_append_left _ (mem_ac02Vars_of_mem_clause hl)

/-- Deduplicate a list of `Fin n` variables. -/
private def dedupFin {n : Nat} : List (Fin n) → List (Fin n)
  | [] => []
  | v :: vs => v :: (dedupFin vs).filter (fun u => decide (u ≠ v))

private theorem mem_dedupFin {n : Nat} {v : Fin n} : ∀ {l : List (Fin n)}, v ∈ dedupFin l ↔ v ∈ l
  | [] => Iff.rfl
  | x :: xs => by
      dsimp only [dedupFin]
      simp only [List.mem_cons, List.mem_filter, decide_eq_true_eq, mem_dedupFin]
      by_cases h : v = x
      · subst h; simp
      · simp [h]

private theorem length_dedupFin_le {n : Nat} : ∀ l : List (Fin n), (dedupFin l).length ≤ l.length
  | [] => Nat.le_refl 0
  | _ :: xs => Nat.succ_le_succ (Nat.le_trans (List.length_filter_le _ _) (length_dedupFin_le xs))

/-! ### Depth-Preserving Linear-Size Partial-Assignment Restriction for `AC0FregeRefutation` -/

mutual
  /-- Substitute a partial truth assignment `ρ : Fin n → Option Bool` into an `AC02Formula n`,
  replacing every assigned variable `ρ v = some b` by `.const b`. -/
  def ac02Restrict {n : Nat} (ρ : Fin n → Option Bool) : AC02Formula n → AC02Formula n
    | .var v => match ρ v with | some b => .const b | none => .var v
    | .const b => .const b
    | .neg φ => .neg (ac02Restrict ρ φ)
    | .andList fs => .andList (ac02RestrictList ρ fs)
    | .orList fs => .orList (ac02RestrictList ρ fs)
    | .xorList fs => .xorList (ac02RestrictList ρ fs)

  /-- Elementwise partial-assignment restriction on lists of `AC02Formula n`. -/
  def ac02RestrictList {n : Nat} (ρ : Fin n → Option Bool) :
      List (AC02Formula n) → List (AC02Formula n)
    | [] => []
    | φ :: rest => ac02Restrict ρ φ :: ac02RestrictList ρ rest
end

private theorem ac02RestrictList_eq_map {n : Nat} (ρ : Fin n → Option Bool) :
    ∀ fs : List (AC02Formula n), ac02RestrictList ρ fs = fs.map (ac02Restrict ρ)
  | [] => rfl
  | φ :: rest => by simp only [ac02RestrictList, List.map_cons, ac02RestrictList_eq_map ρ rest]

mutual
  private theorem ac02Restrict_depth {n : Nat} (ρ : Fin n → Option Bool) :
      ∀ φ : AC02Formula n, (ac02Restrict ρ φ).depth = φ.depth
    | .var v => by dsimp only [ac02Restrict]; cases ρ v <;> rfl
    | .const _ => rfl
    | .neg φ => ac02Restrict_depth ρ φ
    | .andList fs | .orList fs | .xorList fs =>
        congrArg (1 + ·) (ac02RestrictList_maxDepth ρ fs)

  private theorem ac02RestrictList_maxDepth {n : Nat} (ρ : Fin n → Option Bool) :
      ∀ fs : List (AC02Formula n),
        AC02Formula.depth.maxDepth (ac02RestrictList ρ fs) = AC02Formula.depth.maxDepth fs
    | [] => rfl
    | φ :: rest => by
        dsimp only [ac02RestrictList, AC02Formula.depth.maxDepth]
        rw [ac02Restrict_depth ρ φ, ac02RestrictList_maxDepth ρ rest]
end

mutual
  private theorem ac02Restrict_size {n : Nat} (ρ : Fin n → Option Bool) :
      ∀ φ : AC02Formula n, (ac02Restrict ρ φ).size = φ.size
    | .var v => by dsimp only [ac02Restrict]; cases ρ v <;> rfl
    | .const _ => rfl
    | .neg φ => congrArg (1 + ·) (ac02Restrict_size ρ φ)
    | .andList fs | .orList fs | .xorList fs =>
        congrArg (1 + ·) (ac02RestrictList_sumSize ρ fs)

  private theorem ac02RestrictList_sumSize {n : Nat} (ρ : Fin n → Option Bool) :
      ∀ fs : List (AC02Formula n),
        AC02Formula.size.sumSize (ac02RestrictList ρ fs) = AC02Formula.size.sumSize fs
    | [] => rfl
    | φ :: rest => by
        dsimp only [ac02RestrictList, AC02Formula.size.sumSize]
        rw [ac02Restrict_size ρ φ, ac02RestrictList_sumSize ρ rest]
end

mutual
  private theorem ac02Restrict_hasNoXor {n : Nat} (ρ : Fin n → Option Bool) :
      ∀ φ : AC02Formula n, (ac02Restrict ρ φ).hasNoXor = φ.hasNoXor
    | .var v => by dsimp only [ac02Restrict]; cases ρ v <;> rfl
    | .const _ => rfl
    | .neg φ => ac02Restrict_hasNoXor ρ φ
    | .andList fs | .orList fs => ac02RestrictList_allNoXor ρ fs
    | .xorList _ => rfl

  private theorem ac02RestrictList_allNoXor {n : Nat} (ρ : Fin n → Option Bool) :
      ∀ fs : List (AC02Formula n),
        AC02Formula.hasNoXor.allNoXor (ac02RestrictList ρ fs) = AC02Formula.hasNoXor.allNoXor fs
    | [] => rfl
    | φ :: rest => by
        dsimp only [ac02RestrictList, AC02Formula.hasNoXor.allNoXor]
        rw [ac02Restrict_hasNoXor ρ φ, ac02RestrictList_allNoXor ρ rest]
end

private theorem ac02Restrict_litToAC02_none {n : Nat} (ρ : Fin n → Option Bool) (l : Lit n)
    (h : ρ l.var = none) : ac02Restrict ρ (litToAC02 l) = litToAC02 l := by
  dsimp only [litToAC02]; cases l.sign <;> simp [ac02Restrict, h]

private theorem ac02Restrict_clauseToAC02_none {n : Nat} (ρ : Fin n → Option Bool) (c : Clause n)
    (h : ∀ l ∈ c, ρ l.var = none) : ac02Restrict ρ (clauseToAC02 c) = clauseToAC02 c := by
  dsimp only [clauseToAC02, ac02Restrict]
  rw [ac02RestrictList_eq_map, List.map_map]
  congr 1; apply List.map_congr_left; intro l hl
  exact ac02Restrict_litToAC02_none ρ l (h l hl)

/-- Restrict every formula in an `AC0Sequent n` under `ρ`. -/
def ac0SeqRestrict {n : Nat} (ρ : Fin n → Option Bool) (S : AC0Sequent n) : AC0Sequent n :=
  ⟨S.lhs.map (ac02Restrict ρ), S.rhs.map (ac02Restrict ρ)⟩

private theorem ac0SeqRestrict_depth {n : Nat} (ρ : Fin n → Option Bool) (S : AC0Sequent n) :
    (ac0SeqRestrict ρ S).depth = S.depth := by
  dsimp only [ac0SeqRestrict, AC0Sequent.depth]
  rw [← ac02RestrictList_eq_map, ← ac02RestrictList_eq_map,
    ac02RestrictList_maxDepth, ac02RestrictList_maxDepth]

private theorem ac0SeqRestrict_size {n : Nat} (ρ : Fin n → Option Bool) (S : AC0Sequent n) :
    (ac0SeqRestrict ρ S).size = S.size := by
  dsimp only [ac0SeqRestrict, AC0Sequent.size]
  rw [← ac02RestrictList_eq_map, ← ac02RestrictList_eq_map,
    ac02RestrictList_sumSize, ac02RestrictList_sumSize]

private def ac0StepRestrictNonHyp {n : Nat} (ρ : Fin n → Option Bool) (lm : Nat → Nat) :
    AC0FregeStep n → AC0FregeStep n
  | .ax φ => .ax (ac02Restrict ρ φ)
  | .hyp c => .hyp c
  | .constFalseL => .constFalseL
  | .constTrueR => .constTrueR
  | .struct i Γ' Δ' => .struct (lm i) (Γ'.map (ac02Restrict ρ)) (Δ'.map (ac02Restrict ρ))
  | .cut i j φ Γ Δ =>
      .cut (lm i) (lm j) (ac02Restrict ρ φ) (Γ.map (ac02Restrict ρ)) (Δ.map (ac02Restrict ρ))
  | .negL i φ Γ Δ => .negL (lm i) (ac02Restrict ρ φ) (Γ.map (ac02Restrict ρ)) (Δ.map (ac02Restrict ρ))
  | .negR i φ Γ Δ => .negR (lm i) (ac02Restrict ρ φ) (Γ.map (ac02Restrict ρ)) (Δ.map (ac02Restrict ρ))
  | .andL i k fs Γ Δ =>
      .andL (lm i) k (fs.map (ac02Restrict ρ)) (Γ.map (ac02Restrict ρ)) (Δ.map (ac02Restrict ρ))
  | .andR idxs fs Γ Δ =>
      .andR (idxs.map lm) (fs.map (ac02Restrict ρ)) (Γ.map (ac02Restrict ρ)) (Δ.map (ac02Restrict ρ))
  | .orL idxs fs Γ Δ =>
      .orL (idxs.map lm) (fs.map (ac02Restrict ρ)) (Γ.map (ac02Restrict ρ)) (Δ.map (ac02Restrict ρ))
  | .orR i k fs Γ Δ =>
      .orR (lm i) k (fs.map (ac02Restrict ρ)) (Γ.map (ac02Restrict ρ)) (Δ.map (ac02Restrict ρ))

private theorem ac0StepRestrictNonHyp_valid {n : Nat} (ρ : Fin n → Option Bool) (lm : Nat → Nat)
    {cnf G : CNF n} {prev outTrace : List (AC0Sequent n)} {s : AC0FregeStep n}
    (hNonHyp : ∀ c, s ≠ .hyp c)
    (hMap : ∀ i S, prev[i]? = some S → outTrace[lm i]? = some (ac0SeqRestrict ρ S))
    (hv : s.isValid cnf prev = true) :
    (ac0StepRestrictNonHyp ρ lm s).isValid G outTrace = true ∧
      (ac0StepRestrictNonHyp ρ lm s).sequent = ac0SeqRestrict ρ s.sequent := by
  cases s with
  | hyp c => exact False.elim (hNonHyp c rfl)
  | ax φ =>
      dsimp only [ac0StepRestrictNonHyp, AC0FregeStep.isValid, AC0FregeStep.sequent, ac0SeqRestrict] at hv ⊢
      exact ⟨by rwa [ac02Restrict_hasNoXor], rfl⟩
  | constFalseL | constTrueR => exact ⟨rfl, rfl⟩
  | struct i Γ' Δ' =>
      dsimp only [ac0StepRestrictNonHyp, AC0FregeStep.isValid, AC0FregeStep.sequent, ac0SeqRestrict] at hv ⊢
      cases hi : prev[i]? with
      | none => rw [hi] at hv; cases hv
      | some S =>
          rw [hi] at hv; rw [hMap i S hi]
          simp only [Bool.and_eq_true, List.all_map] at hv ⊢
          refine ⟨⟨⟨⟨(listSubsetBool_ac0_eq_true_iff _ _).mpr fun x hx => ?_,
            (listSubsetBool_ac0_eq_true_iff _ _).mpr fun x hx => ?_⟩, ?_⟩, ?_⟩, trivial⟩
          · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
            exact List.mem_map_of_mem ((listSubsetBool_ac0_eq_true_iff _ _).mp hv.1.1.1 y hy)
          · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
            exact List.mem_map_of_mem ((listSubsetBool_ac0_eq_true_iff _ _).mp hv.1.1.2 y hy)
          · rw [List.all_eq_true]; intro y hy
            dsimp only [Function.comp_apply]; rw [ac02Restrict_hasNoXor]
            exact List.all_eq_true.mp hv.1.2 y hy
          · rw [List.all_eq_true]; intro y hy
            dsimp only [Function.comp_apply]; rw [ac02Restrict_hasNoXor]
            exact List.all_eq_true.mp hv.2 y hy
  | cut i j φ Γ Δ =>
      dsimp only [ac0StepRestrictNonHyp, AC0FregeStep.isValid, AC0FregeStep.sequent, ac0SeqRestrict] at hv ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
      exact ⟨⟨hMap i _ hv.1, hMap j _ hv.2⟩, trivial⟩
  | negL i φ Γ Δ | negR i φ Γ Δ =>
      dsimp only [ac0StepRestrictNonHyp, AC0FregeStep.isValid, AC0FregeStep.sequent, ac0SeqRestrict] at hv ⊢
      simp only [decide_eq_true_eq] at hv ⊢
      exact ⟨hMap i _ hv, rfl⟩
  | andL i k fs Γ Δ | orR i k fs Γ Δ =>
      dsimp only [ac0StepRestrictNonHyp, AC0FregeStep.isValid, AC0FregeStep.sequent, ac0SeqRestrict] at hv ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_map, List.all_map] at hv ⊢
      have hget : (fs.map (ac02Restrict ρ)).getD k (.const false) =
          ac02Restrict ρ (fs.getD k (.const false)) :=
        list_getD_map_eq (ac02Restrict ρ) (.const false) fs k
      refine ⟨⟨⟨hv.1.1, List.all_eq_true.mpr fun y hy => by
        dsimp only [Function.comp_apply]; rw [ac02Restrict_hasNoXor]
        exact List.all_eq_true.mp hv.1.2 y hy⟩, ?_⟩, ?_⟩
      · rw [hget]; exact hMap i _ hv.2
      · dsimp only [ac02Restrict, List.map]; rw [ac02RestrictList_eq_map]
  | andR idxs fs Γ Δ | orL idxs fs Γ Δ =>
      dsimp only [ac0StepRestrictNonHyp, AC0FregeStep.isValid, AC0FregeStep.sequent, ac0SeqRestrict] at hv ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_map, List.all_map] at hv ⊢
      refine ⟨⟨⟨⟨hv.1.1.1,
        List.all_eq_true.mpr fun y hy => by
          dsimp only [Function.comp_apply]; rw [ac02Restrict_hasNoXor]
          exact List.all_eq_true.mp hv.1.1.2 y hy⟩,
        List.all_eq_true.mpr fun y hy => by
          dsimp only [Function.comp_apply]; rw [ac02Restrict_hasNoXor]
          exact List.all_eq_true.mp hv.1.2 y hy⟩,
        List.all_eq_true.mpr fun p hp => ?_⟩, ?_⟩
      · obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp hp
        have hk1 : k < idxs.length := by simp at hk; omega
        have hk2 : k < fs.length := by omega
        have hp1 : p.1 = lm idxs[k] := by rw [← hpk]; simp
        have hp2 : p.2 = ac02Restrict ρ fs[k] := by rw [← hpk]; simp
        have hzip : (idxs[k], fs[k]) ∈ idxs.zip fs := by
          rw [List.mem_iff_getElem]; exact ⟨k, by simp [hk1, hk2], by simp⟩
        have hprev := of_decide_eq_true (List.all_eq_true.mp hv.2 _ hzip)
        rw [hp1, hp2, hMap _ _ hprev]
        exact decide_eq_true rfl
      · dsimp only [ac02Restrict, List.map]; rw [ac02RestrictList_eq_map]

private theorem ac0StepsValid_at_take {n : Nat} {cnf : CNF n} (steps : List (AC0FregeStep n))
    (hv : ac0FregeStepsValid cnf [] steps = true) (k : Nat) (hk : k < steps.length) :
    (steps[k]'hk).isValid cnf (ac0FregeRun [] (steps.take k)) = true := by
  have hsplit : steps = steps.take k ++ steps[k]'hk :: steps.drop (k + 1) := by
    have h1 := List.take_append_drop k steps
    have h2 : steps.drop k = steps[k]'hk :: steps.drop (k + 1) := List.drop_eq_getElem_cons hk
    rw [h2] at h1; exact h1.symm
  rw [hsplit, ac0FregeStepsValid_append, ac0FregeStepsValid, Bool.and_eq_true, Bool.and_eq_true] at hv
  exact hv.2.1

/-- **Depth-Preserving, Linear-Size Partial-Assignment Restriction for `AC0FregeRefutation`
(`ac0Frege_restrict`):**
Given `ρ : Fin n → Option Bool`, `d ≥ 1`, `π : AC0FregeRefutation cnf d`, and a target CNF `G`
covering every hypothesis clause `.hyp c ∈ π.steps` (either untouched in `G`, satisfied by `ρ`, or
implied by an unassigned unit clause `[l] ∈ G`), produces `π' : AC0FregeRefutation G d` with
`π'.symbolSize ≤ 15 * π.symbolSize`. -/
theorem ac0Frege_restrict {n d : Nat} (hd1 : 1 ≤ d) {cnf G : CNF n}
    (ρ : Fin n → Option Bool) (π : AC0FregeRefutation cnf d)
    (hHyp : ∀ c, AC0FregeStep.hyp c ∈ π.steps →
      (c ∈ G ∧ ∀ l ∈ c, ρ l.var = none) ∨
      (∃ l ∈ c, ρ l.var = some l.sign) ∨
      (∃ l ∈ c, [l] ∈ G ∧ ρ l.var = none)) :
    ∃ π' : AC0FregeRefutation G d, π'.symbolSize ≤ 15 * π.symbolSize := by
  have hDepthAll : ∀ k (hk : k < π.steps.length), (π.steps[k]'hk).sequent.depth ≤ d := fun k hk => by
    have hmem : (π.steps[k]'hk).sequent ∈ ac0FregeRun [] π.steps := by
      rw [ac0FregeRun_nil_eq_map]; exact List.mem_map_of_mem (List.getElem_mem hk)
    exact ((foldl_max_depth_le_iff _ 0 d).mp π.depth_le).2 _ hmem
  have hPrefix : ∀ k (hk : k ≤ π.steps.length),
      ∃ (out : List (AC0FregeStep n)) (lm : Nat → Nat),
        ac0FregeStepsValid G [] out = true ∧
        (∀ S ∈ ac0FregeRun [] out, S.depth ≤ d) ∧
        (ac0FregeRun [] out).foldl (fun a S => a + S.size) 0 ≤
          15 * ((ac0FregeRun [] (π.steps.take k)).foldl (fun a S => a + S.size) 0) ∧
        (∀ m (hm : m < k),
          GetElem?.getElem? (ac0FregeRun [] out) (lm m) =
            some (ac0SeqRestrict ρ (π.steps[m]'(by omega)).sequent)) ∧
        (0 < k → out ≠ [] ∧ lm (k - 1) = out.length - 1) := by
    intro k
    induction k with
    | zero =>
        intro _
        exact ⟨[], fun _ => 0, rfl, (fun _ h => by cases h), Nat.le_refl 0,
          (fun _ hm => by omega), (fun h => by omega)⟩
    | succ k ih =>
        intro hk
        obtain ⟨out, lm, hout_v, hout_d, hout_sz, hout_m, _⟩ := ih (by omega)
        have hklt : k < π.steps.length := by omega
        let s := π.steps[k]'hklt
        have hs_v : s.isValid cnf (ac0FregeRun [] (π.steps.take k)) = true :=
          ac0StepsValid_at_take π.steps π.valid k hklt
        have hs_d : s.sequent.depth ≤ d := hDepthAll k hklt
        have hTakeSucc : π.steps.take (k + 1) = π.steps.take k ++ [s] := by
          rw [List.take_succ_eq_append_getElem hklt]
        have hRunTake : (ac0FregeRun [] (π.steps.take (k + 1))).foldl (fun a S => a + S.size) 0 =
            (ac0FregeRun [] (π.steps.take k)).foldl (fun a S => a + S.size) 0 + s.sequent.size := by
          rw [hTakeSucc, ac0FregeRun_append, ac0FregeRun, ac0FregeRun,
            foldl_sum_seqSize_append, List.foldl_cons, List.foldl_nil]
        -- Helper to close the step after appending `extra` valid steps whose last sequent is
        -- `ac0SeqRestrict ρ s.sequent`
        have hClose : ∀ (extra : List (AC0FregeStep n)),
            extra ≠ [] →
            ac0FregeStepsValid G (ac0FregeRun [] out) extra = true →
            (∀ S ∈ extra.map AC0FregeStep.sequent, S.depth ≤ d) →
            (extra.map AC0FregeStep.sequent).foldl (fun a S => a + S.size) 0 ≤ 15 * s.sequent.size →
            GetElem?.getElem? (extra.map AC0FregeStep.sequent) (extra.length - 1) =
              some (ac0SeqRestrict ρ s.sequent) →
            ∃ (out' : List (AC0FregeStep n)) (lm' : Nat → Nat),
              ac0FregeStepsValid G [] out' = true ∧
              (∀ S ∈ ac0FregeRun [] out', S.depth ≤ d) ∧
              (ac0FregeRun [] out').foldl (fun a S => a + S.size) 0 ≤
                15 * ((ac0FregeRun [] (π.steps.take (k + 1))).foldl (fun a S => a + S.size) 0) ∧
              (∀ m (hm : m < k + 1),
                GetElem?.getElem? (ac0FregeRun [] out') (lm' m) =
                  some (ac0SeqRestrict ρ (π.steps[m]'(by omega)).sequent)) ∧
              (0 < k + 1 → out' ≠ [] ∧ lm' (k + 1 - 1) = out'.length - 1) := by
          intro extra hex_ne hex_v hex_d hex_sz hex_last
          let out' := out ++ extra
          let lm' := fun m => if m < k then lm m else out.length + extra.length - 1
          have hposE : 0 < extra.length := List.length_pos_of_ne_nil hex_ne
          have hrun' : ac0FregeRun [] out' = ac0FregeRun [] out ++ extra.map AC0FregeStep.sequent := by
            dsimp only [out']; rw [ac0FregeRun_nil_eq_map, List.map_append, ← ac0FregeRun_nil_eq_map]
          have hlenOut : (ac0FregeRun [] out).length = out.length := by
            rw [ac0FregeRun_length, List.length_nil, Nat.zero_add]
          refine ⟨out', lm', ?_, ?_, ?_, ?_, fun _ => ?_⟩
          · dsimp only [out']; rw [ac0FregeStepsValid_append, hout_v, Bool.true_and]; exact hex_v
          · intro S hS; rw [hrun'] at hS
            rcases List.mem_append.mp hS with h1 | h2
            · exact hout_d S h1
            · exact hex_d S h2
          · rw [hrun', foldl_sum_seqSize_append, foldl_sum_seqSize_shift, hRunTake, Nat.mul_add]
            omega
          · intro m hm
            by_cases hmk : m < k
            · dsimp only [lm']; simp only [hmk, ↓reduceIte]
              have hm_old := hout_m m hmk
              have hlt_out : lm m < (ac0FregeRun [] out).length :=
                (List.getElem?_eq_some_iff.mp hm_old).1
              rw [hrun', List.getElem?_append_left hlt_out]; exact hm_old
            · have hmeq : m = k := by omega
              subst hmeq
              dsimp only [lm']; simp only [Nat.lt_irrefl, ↓reduceIte]
              rw [hrun', List.getElem?_append_right (by rw [hlenOut]; omega), hlenOut,
                show out.length + extra.length - 1 - out.length = extra.length - 1 by omega]
              exact hex_last
          · refine ⟨by dsimp only [out']; intro h; exact hex_ne (List.append_eq_nil_iff.mp h).2, ?_⟩
            dsimp only [lm', out']
            simp only [Nat.add_sub_cancel, Nat.lt_irrefl, ↓reduceIte, List.length_append]
        -- Case split on whether `s` is `.hyp c` or a non-hypothesis step
        cases hs_eq : s with
        | ax _ | constFalseL | constTrueR | struct _ _ _ | cut _ _ _ _ _
        | negL _ _ _ _ | negR _ _ _ _ | andL _ _ _ _ _ | andR _ _ _ _
        | orL _ _ _ _ | orR _ _ _ _ _ =>
            have hMapPrev : ∀ i S, GetElem?.getElem? (ac0FregeRun [] (π.steps.take k)) i = some S →
                GetElem?.getElem? (ac0FregeRun [] out) (lm i) = some (ac0SeqRestrict ρ S) := by
              intro i S hi
              rw [ac0FregeRun_nil_eq_map] at hi
              obtain ⟨hi_lt, hval⟩ := List.getElem?_eq_some_iff.mp hi
              rw [List.length_map, List.length_take] at hi_lt
              have hik : i < k := by omega
              simp only [List.getElem_map, List.getElem_take] at hval
              rw [← hval]; exact hout_m i hik
            have hNonHyp : ∀ c, s ≠ .hyp c := by rw [hs_eq]; intro c h; cases h
            obtain ⟨hv', hseq'⟩ := ac0StepRestrictNonHyp_valid ρ lm hNonHyp hMapPrev hs_v
            refine hClose [ac0StepRestrictNonHyp ρ lm s] (by simp) ?_ ?_ ?_ ?_
            · dsimp only [ac0FregeStepsValid]; rw [hv']; rfl
            · intro S hS; obtain rfl := List.mem_singleton.mp hS
              rw [hseq', ac0SeqRestrict_depth]; exact hs_d
            · simp only [List.map_singleton, List.foldl_cons, List.foldl_nil, Nat.zero_add,
                hseq', ac0SeqRestrict_size]
              omega
            · simp only [List.map_singleton, List.length_singleton, Nat.sub_self,
                List.getElem?_cons_zero, hseq']
        | hyp c =>
            have hcMem : AC0FregeStep.hyp c ∈ π.steps := hs_eq ▸ List.getElem_mem hklt
            have hs_seq : s.sequent = ⟨[], [clauseToAC02 c]⟩ := by rw [hs_eq]; rfl
            have hClSize : 2 ≤ s.sequent.size := by
              rw [hs_seq]; dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
              have := ac02_size_pos (clauseToAC02 c); omega
            have hClNX : ((c.map litToAC02).map (ac02Restrict ρ)).all AC02Formula.hasNoXor = true := by
              rw [List.all_eq_true]; intro f hf
              obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
              obtain ⟨l, _, rfl⟩ := List.mem_map.mp hg
              rw [ac02Restrict_hasNoXor]; dsimp only [litToAC02]; cases l.sign <;> rfl
            have hRestCl : ac02Restrict ρ (clauseToAC02 c) =
                .orList ((c.map litToAC02).map (ac02Restrict ρ)) := by
              dsimp only [clauseToAC02, ac02Restrict]; rw [ac02RestrictList_eq_map]
            have hRestClD : (ac02Restrict ρ (clauseToAC02 c)).depth = 1 := by
              rw [ac02Restrict_depth, clauseToAC02_depth]
            rcases hHyp c hcMem with ⟨hcG, hNone⟩ | ⟨l, hl, hSat⟩ | ⟨l, hl, hUnitG, hNone⟩
            · -- Case 1: `c ∈ G` and all literals in `c` are untouched by `ρ`
              have hEq : ac0SeqRestrict ρ s.sequent = ⟨[], [clauseToAC02 c]⟩ := by
                rw [hs_seq]; dsimp only [ac0SeqRestrict, List.map]
                rw [ac02Restrict_clauseToAC02_none ρ c hNone]
              refine hClose [.hyp c] (by simp) ?_ ?_ ?_ ?_
              · dsimp only [ac0FregeStepsValid, AC0FregeStep.isValid]
                rw [decide_eq_true hcG]; rfl
              · intro S hS; obtain rfl := List.mem_singleton.mp hS
                dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth]
                rw [clauseToAC02_depth]; omega
              · simp only [List.map_singleton, List.foldl_cons, List.foldl_nil, Nat.zero_add]
                change (⟨[], [clauseToAC02 c]⟩ : AC0Sequent n).size ≤ 15 * s.sequent.size
                rw [hs_seq]; omega
              · rw [hEq]
                simp only [List.map_singleton, List.length_singleton, Nat.sub_self,
                  List.getElem?_cons_zero, AC0FregeStep.sequent]
            · -- Case 2: literal `l ∈ c` is satisfied by `ρ` (`ρ l.var = some l.sign`)
              obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hl
              let fs := (c.map litToAC02).map (ac02Restrict ρ)
              have hfsLen : fs.length = c.length := by simp [fs]
              have hfsGet : fs.getD idx (.const false) = ac02Restrict ρ (litToAC02 l) := by
                rw [List.getD_eq_getElem _ _ (by omega)]
                dsimp only [fs]; simp only [List.getElem_map, hget]
              cases hsign : l.sign with
              | true =>
                  rw [hsign] at hSat
                  have hLitEq : fs.getD idx (.const false) = .const true := by
                    rw [hfsGet]; dsimp only [litToAC02]; rw [hsign]; simp [ac02Restrict, hSat]
                  let extra : List (AC0FregeStep n) := [.constTrueR, .orR out.length idx fs [] []]
                  refine hClose extra (by simp [extra]) ?_ ?_ ?_ ?_
                  · dsimp only [extra, ac0FregeStepsValid, AC0FregeStep.isValid]
                    rw [Bool.true_and, Bool.and_true]
                    have hgetO : GetElem?.getElem? (ac0FregeRun [] out ++ [AC0FregeStep.constTrueR.sequent])
                        out.length = some ⟨[], [.const true]⟩ := by
                      rw [List.getElem?_append_right (by rw [ac0FregeRun_length]; simp),
                        ac0FregeRun_length, List.length_nil, Nat.zero_add, Nat.sub_self,
                        List.getElem?_cons_zero]; rfl
                    simp only [Bool.and_eq_true, decide_eq_true_eq, hfsLen, hClNX, hLitEq, hgetO,
                      and_true]
                    exact ⟨hidx, hClNX⟩
                  · intro S hS
                    simp only [extra, List.map_cons, List.map_nil, List.mem_cons,
                      List.not_mem_nil, or_false] at hS
                    rcases hS with rfl | rfl
                    · dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth,
                        AC02Formula.depth]; omega
                    · dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth]
                      rw [← hRestCl, hRestClD]; omega
                  · simp only [extra, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
                      Nat.zero_add]
                    have h1 : (AC0FregeStep.constTrueR (n := n)).sequent.size = 2 := rfl
                    have h2 : (AC0FregeStep.orR out.length idx fs [] []).sequent.size = s.sequent.size := by
                      rw [hs_seq]
                      dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]
                      rw [← hRestCl, ac02Restrict_size]
                    rw [h1, h2]; omega
                  · rw [hs_seq]
                    simp only [extra, List.map_cons, List.map_nil, List.length_cons, List.length_nil,
                      Nat.add_sub_cancel, List.getElem?_cons_succ, List.getElem?_cons_zero,
                      AC0FregeStep.sequent, ac0SeqRestrict, List.map, hRestCl]; rfl
              | false =>
                  rw [hsign] at hSat
                  have hLitEq : fs.getD idx (.const false) = .neg (.const false) := by
                    rw [hfsGet]; dsimp only [litToAC02]; rw [hsign]; simp [ac02Restrict, hSat]
                  let extra : List (AC0FregeStep n) :=
                    [.constFalseL, .negR out.length (.const false) [] [],
                     .orR (out.length + 1) idx fs [] []]
                  refine hClose extra (by simp [extra]) ?_ ?_ ?_ ?_
                  · dsimp only [extra, ac0FregeStepsValid, AC0FregeStep.isValid]
                    rw [Bool.true_and, Bool.and_true]
                    have hlenO : (ac0FregeRun [] out).length = out.length := by
                      rw [ac0FregeRun_length, List.length_nil, Nat.zero_add]
                    have hget0 : GetElem?.getElem? (ac0FregeRun [] out ++ [AC0FregeStep.constFalseL.sequent])
                        out.length = some ⟨[.const false], []⟩ := by
                      rw [List.getElem?_append_right (by omega), hlenO, Nat.sub_self,
                        List.getElem?_cons_zero]; rfl
                    have hget1 : GetElem?.getElem? ((ac0FregeRun [] out ++ [AC0FregeStep.constFalseL.sequent]) ++
                        [(AC0FregeStep.negR out.length (.const false) [] []).sequent]) (out.length + 1) =
                        some ⟨[], [.neg (.const false)]⟩ := by
                      rw [List.getElem?_append_right (by rw [List.length_append, hlenO]; simp),
                        List.length_append, hlenO, List.length_singleton, Nat.sub_self,
                        List.getElem?_cons_zero]; rfl
                    simp only [Bool.and_eq_true, decide_eq_true_eq, hfsLen, hClNX, hLitEq, hget0, hget1,
                      and_true, true_and]
                    exact ⟨hidx, hClNX⟩
                  · intro S hS
                    simp only [extra, List.map_cons, List.map_nil, List.mem_cons,
                      List.not_mem_nil, or_false] at hS
                    rcases hS with rfl | rfl | rfl
                    · dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth,
                        AC02Formula.depth]; omega
                    · dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth,
                        AC02Formula.depth]; omega
                    · dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth]
                      rw [← hRestCl, hRestClD]; omega
                  · simp only [extra, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
                      Nat.zero_add]
                    have h1 : (AC0FregeStep.constFalseL (n := n)).sequent.size = 2 := rfl
                    have h2 : (AC0FregeStep.negR (n := n) out.length (.const false) [] []).sequent.size = 3 := rfl
                    have h3 : (AC0FregeStep.orR (out.length + 1) idx fs [] []).sequent.size =
                        s.sequent.size := by
                      rw [hs_seq]
                      dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]
                      rw [← hRestCl, ac02Restrict_size]
                    rw [h1, h2, h3]; omega
                  · rw [hs_seq]
                    simp only [extra, List.map_cons, List.map_nil, List.length_cons, List.length_nil,
                      Nat.add_sub_cancel, List.getElem?_cons_succ, List.getElem?_cons_zero,
                      AC0FregeStep.sequent, ac0SeqRestrict, List.map, hRestCl]; rfl
            · -- Case 3: `[l] ∈ G` and `ρ l.var = none`
              obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hl
              let fs := (c.map litToAC02).map (ac02Restrict ρ)
              have hfsLen : fs.length = c.length := by simp [fs]
              have hLitEq : fs.getD idx (.const false) = litToAC02 l := by
                rw [List.getD_eq_getElem _ _ (by omega)]
                dsimp only [fs]; simp only [List.getElem_map, hget]
                exact ac02Restrict_litToAC02_none ρ l hNone
              have hLitNX : (litToAC02 l).hasNoXor = true := by
                dsimp only [litToAC02]; cases l.sign <;> rfl
              have hLitSz : (litToAC02 l).size ≤ 2 := by
                dsimp only [litToAC02]; cases l.sign <;> simp [AC02Formula.size]
              let u := clauseToAC02 [l]
              have huEq : u = .orList [litToAC02 l] := rfl
              have huNX : u.hasNoXor = true := by
                rw [huEq, ac02_hasNoXor_orList]; simp [hLitNX]
              let s0 : AC0FregeStep n := .hyp [l]
              let s0w : AC0FregeStep n := .struct out.length [] [u, litToAC02 l]
              let s1 : AC0FregeStep n := .ax (litToAC02 l)
              let s2 : AC0FregeStep n := .orL [out.length + 2] [litToAC02 l] [] [litToAC02 l]
              let s3 : AC0FregeStep n := .cut (out.length + 1) (out.length + 3) u [] [litToAC02 l]
              let s4 : AC0FregeStep n := .orR (out.length + 4) idx fs [] []
              let extra : List (AC0FregeStep n) := [s0, s0w, s1, s2, s3, s4]
              refine hClose extra (by simp [extra]) ?_ ?_ ?_ ?_
              · have hlenO : (ac0FregeRun [] out).length = out.length := by
                  rw [ac0FregeRun_length, List.length_nil, Nat.zero_add]
                dsimp only [extra, ac0FregeStepsValid]
                simp only [Bool.and_eq_true, Bool.and_true]
                let r0 := ac0FregeRun [] out ++ [s0.sequent]
                let r1 := r0 ++ [s0w.sequent]
                let r2 := r1 ++ [s1.sequent]
                let r3 := r2 ++ [s2.sequent]
                let r4 := r3 ++ [s3.sequent]
                have hr0_len : r0.length = out.length + 1 := by simp [r0, hlenO]
                have hr1_len : r1.length = out.length + 2 := by simp [r1, hr0_len]
                have hr2_len : r2.length = out.length + 3 := by simp [r2, hr1_len]
                have hr3_len : r3.length = out.length + 4 := by simp [r3, hr2_len]
                have hget0 : r0[out.length]? = some ⟨[], [u]⟩ := by
                  dsimp only [r0]
                  rw [List.getElem?_append_right (by omega), hlenO, Nat.sub_self,
                    List.getElem?_cons_zero]; rfl
                have hget0w : r1[out.length + 1]? = some ⟨[], [u, litToAC02 l]⟩ := by
                  dsimp only [r1]
                  rw [List.getElem?_append_right (by omega), hr0_len, Nat.sub_self,
                    List.getElem?_cons_zero]; rfl
                have hget1 : r2[out.length + 2]? = some ⟨[litToAC02 l], [litToAC02 l]⟩ := by
                  dsimp only [r2]
                  rw [List.getElem?_append_right (by omega), hr1_len, Nat.sub_self,
                    List.getElem?_cons_zero]; rfl
                have hget0w_3 : r3[out.length + 1]? = some ⟨[], [u, litToAC02 l]⟩ := by
                  dsimp only [r3, r2]
                  rw [List.getElem?_append_left (by simp [r2, hr2_len]),
                    List.getElem?_append_left (by omega)]
                  exact hget0w
                have hget2_3 : r3[out.length + 3]? = some ⟨[u], [litToAC02 l]⟩ := by
                  dsimp only [r3]
                  rw [List.getElem?_append_right (by omega), hr2_len, Nat.sub_self,
                    List.getElem?_cons_zero]; rfl
                have hget3 : r4[out.length + 4]? = some ⟨[], [litToAC02 l]⟩ := by
                  dsimp only [r4]
                  rw [List.getElem?_append_right (by omega), hr3_len, Nat.sub_self,
                    List.getElem?_cons_zero]; rfl
                refine ⟨decide_eq_true hUnitG, ?_, hLitNX, ?_, ?_, ?_⟩
                · dsimp only [s0w, AC0FregeStep.isValid]
                  dsimp only [r0] at hget0
                  rw [hget0]
                  simp only [Bool.and_eq_true, List.all_nil, List.all_cons, huNX, hLitNX,
                    Bool.and_true, and_true]
                  refine ⟨(listSubsetBool_ac0_eq_true_iff _ _).mpr (fun _ h => by cases h),
                    (listSubsetBool_ac0_eq_true_iff _ _).mpr (fun x hx => ?_)⟩
                  obtain rfl := List.mem_singleton.mp hx; exact List.mem_cons_self
                · dsimp only [s2, AC0FregeStep.isValid]
                  dsimp only [r2, r1, r0] at hget1
                  simp only [List.length_singleton, decide_true, List.all_nil, List.all_cons,
                    hLitNX, List.zip_cons_cons, List.zip_nil_right, Bool.and_true, Bool.true_and,
                    hget1]
                · dsimp only [s3, AC0FregeStep.isValid]
                  dsimp only [r3, r2, r1, r0] at hget0w_3 hget2_3
                  simp only [Bool.and_eq_true, decide_eq_true_eq, hget0w_3, hget2_3, and_self]
                · dsimp only [s4, AC0FregeStep.isValid]
                  dsimp only [r4, r3, r2, r1, r0] at hget3
                  simp only [Bool.and_eq_true, decide_eq_true_eq, hfsLen, hLitEq, hget3, and_true]
                  exact ⟨hidx, hClNX⟩
              · intro S hS
                simp only [extra, List.map_cons, List.map_nil, List.mem_cons,
                  List.not_mem_nil, or_false] at hS
                rcases hS with rfl | rfl | rfl | rfl | rfl | rfl
                · dsimp only [s0, AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth]
                  rw [clauseToAC02_depth]; omega
                · dsimp only [s0w, AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth]
                  rw [clauseToAC02_depth, litToAC02_depth]; omega
                · dsimp only [s1, AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth]
                  rw [litToAC02_depth]; omega
                · dsimp only [s2, AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth]
                  rw [← huEq, clauseToAC02_depth, litToAC02_depth]; omega
                · dsimp only [s3, AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth]
                  rw [litToAC02_depth]; omega
                · dsimp only [s4, AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth]
                  rw [← hRestCl, hRestClD]; omega
              · simp only [extra, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
                  Nat.zero_add]
                have hsz0 : s0.sequent.size ≤ 4 := by
                  dsimp only [s0, AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
                    clauseToAC02, List.map, AC02Formula.size]; omega
                have hsz0w : s0w.sequent.size ≤ 6 := by
                  dsimp only [s0w, AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
                    u, clauseToAC02, List.map, AC02Formula.size]; omega
                have hsz1 : s1.sequent.size ≤ 5 := by
                  dsimp only [s1, AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]; omega
                have hsz2 : s2.sequent.size ≤ 6 := by
                  dsimp only [s2, AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
                    AC02Formula.size]; omega
                have hsz3 : s3.sequent.size ≤ 3 := by
                  dsimp only [s3, AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]; omega
                have hsz4 : s4.sequent.size = s.sequent.size := by
                  rw [hs_seq]
                  dsimp only [s4, AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]
                  rw [← hRestCl, ac02Restrict_size]
                omega
              · rw [hs_seq]
                simp only [extra, List.map_cons, List.map_nil, List.length_cons, List.length_nil,
                  Nat.add_sub_cancel, List.getElem?_cons_succ, List.getElem?_cons_zero, s4,
                  AC0FregeStep.sequent, ac0SeqRestrict, List.map, hRestCl]; rfl
  obtain ⟨out, lm, hout_v, hout_d, hout_sz, hout_m, hout_last⟩ := hPrefix π.steps.length (Nat.le_refl _)
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  obtain ⟨hout_ne, hlm_last⟩ := hout_last hpos
  have htake : π.steps.take π.steps.length = π.steps := List.take_length
  rw [htake] at hout_sz
  have hLastSeq : (π.steps[π.steps.length - 1]'(by omega)).sequent = ⟨[], []⟩ := by
    have h1 := π.last_eq
    rw [ac0FregeRun_nil_eq_map] at h1
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; omega), List.getElem_map] at h1
    exact h1
  have hOutLast : (ac0FregeRun [] out).getD (out.length - 1) ⟨[], []⟩ = ⟨[], []⟩ := by
    have hm := hout_m (π.steps.length - 1) (by omega)
    rw [hlm_last, hLastSeq] at hm
    rw [List.getD_eq_getElem?_getD, hm]; rfl
  let ref : AC0FregeRefutation G d :=
    { steps := out
      valid := hout_v
      nonempty := hout_ne
      last_eq := hOutLast
      depth_le := (foldl_max_depth_le_iff _ 0 d).mpr ⟨Nat.zero_le d, hout_d⟩
      no_xor := List.all_eq_true.mpr (ac0FregeStepsValid_hasNoXor_inv_local G out [] hout_v
        (fun _ h => by cases h)) }
  refine ⟨ref, ?_⟩
  dsimp only [ref, AC0FregeDerivation.symbolSize]
  omega

end AC0FregeOperations

/-! ## Section 2: Krajíček–Pudlák Bridge (`WeaklyAutomatable → FeasibleInterpolation`) & `CircuitAutomatable` -/

section WeakAutomAndCircuitAutom

private def unitCNF {nA nB nZ : Nat} (Z_used : List (Fin nZ)) (γ : Assignment nZ) :
    CNF (nA + nB + nZ) :=
  Z_used.map fun z => [⟨splitVarZ nA nB nZ z, γ z⟩]

private def codeWireFor {nA nB nZ n_T : Nat} (A_ren : CNF n_T)
    (Z_used : List (Fin nZ)) (renameVar : Fin (nA + nB + nZ) → Fin n_T)
    (hn_T : 0 < n_T) (m_T : Nat) (v : Fin (codeVarCount n_T m_T)) : InputWire nZ :=
  let j := v.val / 2 / n_T
  let i : Fin n_T := ⟨v.val / 2 % n_T, Nat.mod_lt _ hn_T⟩
  let b : Bool := v.val % 2 == 1
  if j < A_ren.length then
    .const (decide ((⟨i, b⟩ : Lit n_T) ∈ A_ren.getD j []))
  else
    match Z_used[j - A_ren.length]? with
    | some z =>
        if i = renameVar (splitVarZ nA nB nZ z) then .lit z b
        else .const false
    | none => .const false

private theorem substAssign_codeWireFor {nA nB nZ n_T : Nat} (A_ren : CNF n_T)
    (Z_used : List (Fin nZ)) (renameVar : Fin (nA + nB + nZ) → Fin n_T)
    (hn_T : 0 < n_T) (m_T : Nat) (γ : Assignment nZ) :
    substAssign (codeWireFor A_ren Z_used renameVar hn_T m_T) γ =
      cnfCode (A_ren ++ mapCNF renameVar (unitCNF (nA := nA) (nB := nB) Z_used γ)) m_T := by
  funext v
  dsimp only [substAssign, codeWireFor, cnfCode]
  simp only [hn_T, ↓reduceDIte]
  set j := v.val / 2 / n_T
  set i : Fin n_T := ⟨v.val / 2 % n_T, Nat.mod_lt _ hn_T⟩
  set b : Bool := v.val % 2 == 1
  set Z_ren := mapCNF renameVar (unitCNF (nA := nA) (nB := nB) Z_used γ)
  by_cases hj : j < A_ren.length
  · simp only [hj, ↓reduceIte, InputWire.eval]
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
      List.getElem_append_left hj]
  · simp only [hj, ↓reduceIte]
    have hj_ge : A_ren.length ≤ j := Nat.le_of_not_lt hj
    have hgetD_app : (A_ren ++ Z_ren).getD j [] = Z_ren.getD (j - A_ren.length) [] := by
      by_cases hlt : j < (A_ren ++ Z_ren).length
      · rw [List.getD_eq_getElem _ _ hlt, List.getElem_append_right hj_ge]
        have hlt' : j - A_ren.length < Z_ren.length := by rw [List.length_append] at hlt; omega
        rw [List.getD_eq_getElem _ _ hlt']
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]
        have hge' : Z_ren.length ≤ j - A_ren.length := by rw [List.length_append] at hlt; omega
        rw [List.getD_eq_default _ _ hge']
    rw [hgetD_app]
    have hZ_eq : Z_ren = Z_used.map (fun z => [⟨renameVar (splitVarZ nA nB nZ z), γ z⟩]) := by
      dsimp only [Z_ren, mapCNF, unitCNF, mapClause, mapLit]; rw [List.map_map]; rfl
    cases hz : Z_used[j - A_ren.length]? with
    | none =>
        simp only [hz]
        have hge' : Z_ren.length ≤ j - A_ren.length := by
          rw [hZ_eq, List.length_map]; exact List.getElem?_eq_none_iff.mp hz
        rw [List.getD_eq_default _ _ hge']; rfl
    | some z =>
        simp only [hz]
        have hlt' : j - A_ren.length < Z_ren.length := by
          rw [hZ_eq, List.length_map]; exact (List.getElem?_eq_some_iff.mp hz).1
        have hgetZ : Z_ren.getD (j - A_ren.length) [] =
            [⟨renameVar (splitVarZ nA nB nZ z), γ z⟩] := by
          rw [List.getD_eq_getElem _ _ hlt']
          have hget? : Z_ren[j - A_ren.length]? =
              some [⟨renameVar (splitVarZ nA nB nZ z), γ z⟩] := by
            rw [hZ_eq, List.getElem?_map, hz]; rfl
          exact Option.some.inj (by rw [← List.getElem?_eq_getElem hlt', hget?])
        rw [hgetZ]
        split_ifs with heq
        · simp only [InputWire.eval, List.mem_singleton, Lit.mk.injEq, heq, true_and]
          cases γ z <;> cases b <;> rfl
        · simp only [InputWire.eval, List.mem_singleton, Lit.mk.injEq]
          exact (decide_eq_false (fun h => heq h.1)).symm

private theorem splitVarZ_extractZVar_local {nA nB nZ : Nat} {v : Fin (nA + nB + nZ)}
    {z : Fin nZ} (h : extractZVar nA nB nZ v = some z) :
    splitVarZ nA nB nZ z = v := by
  dsimp only [extractZVar] at h
  split_ifs at h with hge
  injection h with hz
  ext; rw [← hz]; dsimp only [splitVarZ]; omega

private theorem extractZVar_splitVarZ_local {nA nB nZ : Nat} (z : Fin nZ) :
    extractZVar nA nB nZ (splitVarZ nA nB nZ z) = some z := by
  dsimp only [extractZVar, splitVarZ]
  have hge : nA + nB ≤ nA + nB + z.val := by omega
  simp only [hge, ↓reduceDIte]; congr 1; ext; dsimp only; omega

private theorem pushAssign_renameToList_local {n : Nat} (U : List (Fin n)) (α : Assignment n)
    {v : Fin n} (hv : v ∈ U) : pushAssign U α (renameToList U v) = α v := by
  have hlt : listPos U v < U.length := listPos_lt hv
  have hmin : min (listPos U v) U.length = listPos U v := Nat.min_eq_left (Nat.le_of_lt hlt)
  dsimp only [pushAssign, renameToList]
  rw [hmin, getElem?_listPos hv]

private theorem mapCNF_eval_pushAssign_local {n : Nat} (U : List (Fin n)) (α : Assignment n)
    {cnf : CNF n} (hcnf : ∀ c ∈ cnf, ∀ l ∈ c, l.var ∈ U) :
    (mapCNF (renameToList U) cnf).eval (pushAssign U α) = cnf.eval α := by
  have hcl : ∀ (c : Clause n), (∀ l ∈ c, l.var ∈ U) →
      (mapClause (renameToList U) c).eval (pushAssign U α) = c.eval α := by
    intro c
    induction c with
    | nil => intro _; rfl
    | cons l ls ih =>
        intro hc
        dsimp only [mapClause] at ih ⊢
        rw [List.map_cons, PNP.PigeonholeTreeResolution.Clause.eval_cons]
        have hl : (mapLit (renameToList U) l).eval (pushAssign U α) = l.eval α := by
          dsimp only [PNP.PigeonholeTreeResolution.Lit.eval, mapLit]
          rw [pushAssign_renameToList_local U α (hc l List.mem_cons_self)]
        rw [hl, ih (fun l' hl' => hc l' (List.mem_cons_of_mem _ hl'))]; rfl
  induction cnf with
  | nil => rfl
  | cons c cs ih =>
      dsimp only [mapCNF, PNP.PigeonholeTreeResolution.CNF.eval] at ih ⊢
      rw [List.map_cons, List.all_cons, hcl c (hcnf c List.mem_cons_self),
        ih (fun c' hc' => hcnf c' (List.mem_cons_of_mem _ hc'))]; rfl

/-- **Krajíček–Pudlák Bridge for Constant-Depth `AC⁰`-Frege (`d ≥ 1`):**
If `ac0PKFregeSystem d` is weakly automatable (`WeaklyAutomatable (ac0PKFregeSystem d)`), then
`ac0PKFregeSystem d` admits polynomial feasible interpolation
(`AdmitsPolyFeasibleInterpolation (ac0PKFregeSystem d)`). -/
theorem ac0Frege_weaklyAutomatable_implies_feasible_interpolation (d : Nat) (hd : 1 ≤ d) :
    WeaklyAutomatable (ac0PKFregeSystem d) →
      AdmitsPolyFeasibleInterpolation (ac0PKFregeSystem d) := by
  rintro ⟨cW, dW, hWA⟩
  refine ⟨cW * 20 ^ dW + 1, dW, fun {nA nB nZ} split π => ?_⟩
  let U := dedupFin (ac0TraceVars (ac0FregeRun [] π.steps))
  let A_used := (ac0UsedHyps π.steps).filter (fun c => decide (c ∈ split.clausesA))
  let Z_used := U.filterMap (extractZVar nA nB nZ)
  let n_T := U.length + 1
  let m_T := A_used.length + Z_used.length
  let s_T := 15 * π.symbolSize
  let renameVar := renameToList U
  let A_ren := mapCNF renameVar A_used
  have hn_T : 0 < n_T := Nat.succ_pos _
  obtain ⟨D, hD_wf, hD_sz, hD_sat, hD_ref⟩ := hWA n_T m_T s_T
  let σ := codeWireFor A_ren Z_used renameVar hn_T m_T
  let I := circuitNegate (circuitSubst D σ)
  refine ⟨I, circuitNegate_wf (circuitSubst_wf hD_wf σ), ?_, fun γ hA => ?_, fun γ hB => ?_⟩
  · have hU_len : U.length ≤ π.symbolSize := by
      have h1 := length_dedupFin_le (ac0TraceVars (ac0FregeRun [] π.steps))
      have h2 := ac0TraceVars_length_le (ac0FregeRun [] π.steps)
      dsimp only [U, AC0FregeDerivation.symbolSize]; omega
    have hA_len : A_used.length ≤ π.symbolSize := by
      have h1 := List.length_filter_le (fun c => decide (c ∈ split.clausesA)) (ac0UsedHyps π.steps)
      have h2 := ac0UsedHyps_length_le π.steps
      have h3 := length_le_foldl_sum_seqSize (ac0FregeRun [] π.steps)
      rw [ac0FregeRun_length, List.length_nil, Nat.zero_add] at h3
      dsimp only [A_used, AC0FregeDerivation.symbolSize]; omega
    have hZ_len : Z_used.length ≤ U.length := List.length_filterMap_le _ _
    have hsum : n_T + m_T + s_T + 1 ≤ 20 * (π.symbolSize + 1) := by
      dsimp only [n_T, m_T, s_T]; omega
    have hpow := Nat.mul_le_mul_left cW (Nat.pow_le_pow_left hsum dW)
    rw [Nat.mul_pow] at hpow
    have h1pow : 1 ≤ (π.symbolSize + 1) ^ dW := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hI_sz : I.size = D.size + 1 := by dsimp only [I]; rw [circuitNegate_size, circuitSubst_size]
    change I.size ≤ (cW * 20 ^ dW + 1) * ((ac0PKFregeSystem d).size π + 1) ^ dW
    dsimp only [ac0PKFregeSystem]
    rw [Nat.add_mul, Nat.one_mul]
    have hD_le := Nat.le_trans hD_sz hpow
    rw [← Nat.mul_assoc] at hD_le
    omega
  · obtain ⟨x, hx⟩ := hA
    let α := splitAssign x (fun _ : Fin nB => false) γ
    let G : CNF (nA + nB + nZ) := A_used ++ unitCNF (nA := nA) (nB := nB) Z_used γ
    let T_γ : CNF n_T := A_ren ++ mapCNF renameVar (unitCNF (nA := nA) (nB := nB) Z_used γ)
    have hG_eval : PNP.PigeonholeTreeResolution.CNF.eval G α = true := by
      rw [PNP.PigeonholeTreeResolution.CNF.eval_eq_true_iff]
      intro c hc
      rcases List.mem_append.mp hc with hcA | hcZ
      · have hcA' : c ∈ split.clausesA := of_decide_eq_true (List.mem_filter.mp hcA).2
        exact (PNP.PigeonholeTreeResolution.CNF.eval_eq_true_iff _ _).mp hx c hcA'
      · obtain ⟨z, _, rfl⟩ := List.mem_map.mp hcZ
        refine (PNP.PigeonholeTreeResolution.Clause.eval_eq_true_iff _ _).mpr
          ⟨⟨splitVarZ nA nB nZ z, γ z⟩, List.mem_cons_self, ?_⟩
        dsimp only [PNP.PigeonholeTreeResolution.Lit.eval, α]
        rw [splitAssign_varZ]; cases γ z <;> rfl
    have hG_vars : ∀ c ∈ G, ∀ l ∈ c, l.var ∈ U := by
      intro c hc l hl
      rcases List.mem_append.mp hc with hcA | hcZ
      · have hax : AC0FregeStep.hyp c ∈ π.steps :=
          mem_ac0UsedHyps_iff.mp (List.mem_filter.mp hcA).1
        exact mem_dedupFin.mpr (mem_ac0TraceVars_of_hyp hax hl)
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hcZ
        obtain rfl := List.mem_singleton.mp hl
        obtain ⟨v, hvU, hvz⟩ := List.mem_filterMap.mp hz
        rwa [splitVarZ_extractZVar_local hvz]
    have hT_eq : mapCNF renameVar G = T_γ := by
      dsimp only [G, T_γ, A_ren, mapCNF]; rw [List.map_append]
    have hT_eval : T_γ.eval (pushAssign U α) = true := by
      rw [← hT_eq, mapCNF_eval_pushAssign_local U α hG_vars, hG_eval]
    have hT_len : T_γ.length = m_T := by
      dsimp only [T_γ, A_ren, mapCNF, unitCNF, m_T]; simp [List.length_append, List.length_map]
    have hD_true := hD_sat T_γ hT_len ⟨pushAssign U α, hT_eval⟩
    dsimp only [I]
    rw [circuitNegate_eval, circuitSubst_eval, substAssign_codeWireFor]
    rw [show A_ren ++ mapCNF renameVar (unitCNF Z_used γ) = T_γ from rfl, hD_true]; rfl
  · obtain ⟨y, hy⟩ := hB
    let ρ : Fin (nA + nB + nZ) → Option Bool := fun v =>
      if h : isVarY nA nB nZ v = true then
        have hlt : v.val - nA < nB := by
          dsimp only [isVarY] at h
          rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h; omega
        some (y ⟨v.val - nA, hlt⟩)
      else none
    let G := A_used ++ unitCNF (nA := nA) (nB := nB) Z_used γ
    have hHyp : ∀ c, AC0FregeStep.hyp c ∈ π.steps →
        (c ∈ G ∧ ∀ l ∈ c, ρ l.var = none) ∨
        (∃ l ∈ c, ρ l.var = some l.sign) ∨
        (∃ l ∈ c, [l] ∈ G ∧ ρ l.var = none) := by
      intro c hc_step
      by_cases hcA : c ∈ split.clausesA
      · left
        have hcA_used : c ∈ A_used :=
          List.mem_filter.mpr ⟨mem_ac0UsedHyps_iff.mpr hc_step, decide_eq_true hcA⟩
        refine ⟨List.mem_append_left _ hcA_used, fun l hl => ?_⟩
        have hny : isVarY nA nB nZ l.var = false := by
          have h := List.all_eq_true.mp (split.onlyXZ c hcA) l hl; simpa using h
        dsimp only [ρ]; simp [hny]
      · have hc_toCNF : c ∈ split.toCNF := mem_cnf_of_ac0Hyp π.steps [] π.valid hc_step
        have hcB : c ∈ split.clausesB := by
          rcases List.mem_append.mp hc_toCNF with hA' | hB'
          · exact False.elim (hcA hA')
          · exact hB'
        have hc_eval : c.eval (splitAssign (fun _ => false) y γ) = true :=
          (PNP.PigeonholeTreeResolution.CNF.eval_eq_true_iff _ _).mp hy c hcB
        obtain ⟨l, hl, hlev⟩ :=
          (PNP.PigeonholeTreeResolution.Clause.eval_eq_true_iff _ _).mp hc_eval
        have hnx : isVarX nA nB nZ l.var = false := by
          have h := List.all_eq_true.mp (split.onlyYZ c hcB) l hl; simpa using h
        have hgeA : nA ≤ l.var.val := by
          dsimp only [isVarX] at hnx
          by_contra hlt
          have hlt' : l.var.val < nA := Nat.lt_of_not_le hlt
          rw [decide_eq_true hlt'] at hnx; cases hnx
        by_cases hltB : l.var.val < nA + nB
        · right; left
          refine ⟨l, hl, ?_⟩
          have hisY : isVarY nA nB nZ l.var = true := by
            dsimp only [isVarY]; rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
            exact ⟨hgeA, hltB⟩
          have heq_y : splitAssign (fun _ => false) y γ l.var = y ⟨l.var.val - nA, by omega⟩ := by
            dsimp only [splitAssign]; have hna : ¬ (l.var.val < nA) := by omega
            simp only [hna, ↓reduceDIte, hltB]
          dsimp only [PNP.PigeonholeTreeResolution.Lit.eval] at hlev
          have hls : splitAssign (fun _ => false) y γ l.var = l.sign := by simpa using hlev
          dsimp only [ρ]; simp only [hisY, ↓reduceDIte]; congr 1; rw [← heq_y, hls]
        · right; right
          have hgeAB : nA + nB ≤ l.var.val := Nat.le_of_not_lt hltB
          let z : Fin nZ := ⟨l.var.val - (nA + nB), by omega⟩
          have hz_var : splitVarZ nA nB nZ z = l.var := by ext; dsimp only [splitVarZ, z]; omega
          have hny : isVarY nA nB nZ l.var = false := by
            dsimp only [isVarY]; rw [decide_eq_false hltB, Bool.and_false]
          have hρ_none : ρ l.var = none := by dsimp only [ρ]; simp [hny]
          have hl_sign : γ z = l.sign := by
            dsimp only [PNP.PigeonholeTreeResolution.Lit.eval] at hlev
            have h1 : splitAssign (fun _ => false) y γ l.var = γ z := by
              rw [← hz_var, splitAssign_varZ]
            rw [← h1]; simpa using hlev
          have hz_mem : z ∈ Z_used := by
            refine List.mem_filterMap.mpr ⟨l.var,
              mem_dedupFin.mpr (mem_ac0TraceVars_of_hyp hc_step hl), ?_⟩
            rw [← hz_var, extractZVar_splitVarZ_local]
          have hd_mem : [l] ∈ unitCNF (nA := nA) (nB := nB) Z_used γ := by
            refine List.mem_map.mpr ⟨z, hz_mem, ?_⟩
            have hl_eq : (⟨splitVarZ nA nB nZ z, γ z⟩ : Lit (nA + nB + nZ)) = l := by
              cases l; simp only [PNP.PigeonholeTreeResolution.Lit.mk.injEq]; exact ⟨hz_var, hl_sign⟩
            rw [hl_eq]
          exact ⟨l, hl, List.mem_append_right _ hd_mem, hρ_none⟩
    obtain ⟨π_res, hπ_res_sz⟩ := ac0Frege_restrict hd ρ π hHyp
    let π_T := ac0Frege_mapVar renameVar π_res
    let T_γ := A_ren ++ mapCNF renameVar (unitCNF (nA := nA) (nB := nB) Z_used γ)
    have hT_eq : mapCNF renameVar G = T_γ := by
      dsimp only [G, T_γ, A_ren, mapCNF]; rw [List.map_append]
    have hT_len : T_γ.length = m_T := by
      dsimp only [T_γ, A_ren, mapCNF, unitCNF, m_T]; simp [List.length_append, List.length_map]
    let π_T' : (ac0PKFregeSystem d).Proof T_γ := hT_eq ▸ π_T
    have hπ_T'_sz : (ac0PKFregeSystem d).size π_T' ≤ s_T := by
      have hcast : ∀ {c₁ c₂ : CNF (U.length + 1)} (h : c₁ = c₂) (p : AC0FregeRefutation c₁ d),
          (h ▸ p).symbolSize = p.symbolSize := fun h p => by subst h; rfl
      have heq_sz : (ac0PKFregeSystem d).size π_T' = π_T.symbolSize := hcast hT_eq π_T
      rw [heq_sz, ac0Frege_mapVar_symbolSize]; exact hπ_res_sz
    have hD_false := hD_ref T_γ hT_len π_T' hπ_T'_sz
    dsimp only [I]
    rw [circuitNegate_eval, circuitSubst_eval, substAssign_codeWireFor]
    rw [show A_ren ++ mapCNF renameVar (unitCNF Z_used γ) = T_γ from rfl, hD_false]; rfl

/-- **Non-Uniform Circuit Automatability (`CircuitAutomatable S`):**
A `CNFProofSystem S` is circuit-automatable if, for every `(n, m, s)`, there is a polynomial-size
proof-search circuit family `D : InterpCircuit (codeVarCount n m)` that accepts every satisfiable
`m`-clause `n`-variable CNF and rejects every CNF admitting an `S`-refutation of size `≤ s`,
together with a polynomial size-witnessing oracle returning an `S`-refutation of size
`≤ c * (n + m + s + 1) ^ k` whenever one of size `≤ s` exists. -/
def CircuitAutomatable (S : CNFProofSystem) : Prop :=
  ∃ c k : Nat, ∀ n m s : Nat,
    (∃ D : InterpCircuit (codeVarCount n m),
      D.WellFormed ∧ D.size ≤ c * (n + m + s + 1) ^ k ∧
      (∀ F : CNF n, F.length = m → (∃ α : Assignment n, F.eval α = true) →
        D.eval (cnfCode F m) = true) ∧
      (∀ F : CNF n, F.length = m → ∀ π : S.Proof F, S.size π ≤ s →
        D.eval (cnfCode F m) = false)) ∧
    (∀ F : CNF n, F.length = m → (∃ π : S.Proof F, S.size π ≤ s) →
      ∃ π' : S.Proof F, S.size π' ≤ c * (n + m + s + 1) ^ k)

/-- Circuit automatability implies weak automatability. -/
theorem circuitAutomatable_implies_weaklyAutomatable {S : CNFProofSystem} :
    CircuitAutomatable S → WeaklyAutomatable S := fun ⟨c, k, h⟩ =>
  ⟨c, k, fun n m s => (h n m s).1⟩

/-- Exact depth monotonicity packaged as `SizeSimulates (ac0PKFregeSystem d₂) (ac0PKFregeSystem d₁)`. -/
theorem sizeSimulates_ac0PKFrege_mono {d₁ d₂ : Nat} (hle : d₁ ≤ d₂) :
    SizeSimulates (ac0PKFregeSystem d₂) (ac0PKFregeSystem d₁) := by
  refine ⟨1, 1, fun {n cnf} π => ?_⟩
  have r := ac0PKFrege_depth_mono hle π
  refine ⟨r.1, ?_⟩
  rw [r.2, Nat.one_mul, Nat.pow_one]; omega

/-- Contrapositive of `weaklyAutomatable_of_sizeSimulates`: non-weak-automatability transfers upward
to every stronger proof system `Q` that size-simulates `P`. -/
theorem non_weaklyAutomatable_of_sizeSimulates {Q P : CNFProofSystem}
    (hsim : SizeSimulates Q P) (hP : ¬ WeaklyAutomatable P) :
    ¬ WeaklyAutomatable Q := fun hQ => hP (weaklyAutomatable_of_sizeSimulates hsim hQ)

end WeakAutomAndCircuitAutom

/-! ## Section 3: BDGMP (`2004`) Conditional Non-Interpolation & Non-Automatability Barriers -/

section BDGMPBarriers

/-- Subexponential circuit family (`2 ^ O(k ^ (1 / q))`) computing every bit `idx < k` of the
Diffie–Hellman shared secret `g ^ (a * b) % m` from `(g ^ a % m, g ^ b % m)`. -/
def DiffieHellmanBitSubexpComputable (q : Nat) : Prop :=
  ∃ B : Nat, ∀ {k m g idx r : Nat},
    1 ≤ k → 2 ≤ m → m ≤ 2 ^ k → g < m → idx < k → k ≤ r ^ q →
    ∃ C : InterpCircuit (2 * k), ComputesDHBit k m g idx C ∧ C.size ≤ 2 ^ (B * (r + 1))

/-- **Subexponential Diffie–Hellman Bit Hardness (`DiffieHellmanBitSubexpHard q`):**
No `2 ^ O(k ^ (1 / q))`-size Boolean circuit family computes every bit of `g ^ (a * b) % m`
from `(g ^ a % m, g ^ b % m)`. -/
def DiffieHellmanBitSubexpHard (q : Nat) : Prop :=
  ¬ DiffieHellmanBitSubexpComputable q

private theorem nat_le_two_pow_m3 : ∀ x : Nat, x ≤ 2 ^ x
  | 0 => by decide
  | x + 1 => by
      have ih := nat_le_two_pow_m3 x
      have hpos : 1 ≤ 2 ^ x := Nat.one_le_pow _ _ (by decide)
      rw [Nat.pow_succ]; omega

/-- `P/poly` Diffie–Hellman bit computability implies subexponential `2 ^ O(k ^ (1 / q))`
computability for every `q ≥ 1`. -/
theorem dhBitPPoly_implies_subexp (q : Nat) (hq : 1 ≤ q) :
    DiffieHellmanBitComputableInPPoly → DiffieHellmanBitSubexpComputable q := by
  rintro ⟨C_sz, d_sz, hP⟩
  refine ⟨C_sz + 3 * q * d_sz + 2, fun {k m g idx r} hk hm2 hmk hgm hidx hkr => ?_⟩
  obtain ⟨C, hComp, hSz⟩ := hP hk hm2 hmk hgm hidx
  refine ⟨C, hComp, ?_⟩
  have hr1 : 1 ≤ r := by
    by_contra hr0
    have hr_eq : r = 0 := by omega
    subst hr_eq; rw [Nat.zero_pow (by omega)] at hkr; omega
  have hk2 : k + 2 ≤ (3 * r) ^ q := by
    have h3q : 3 ≤ 3 ^ q := by
      calc 3 = 3 ^ 1 := rfl
        _ ≤ 3 ^ q := Nat.pow_le_pow_right (by decide) hq
    have hrq_pos : 1 ≤ r ^ q := Nat.one_le_pow _ _ hr1
    rw [Nat.mul_pow]; exact Nat.le_trans (by omega) (Nat.mul_le_mul_right (r ^ q) h3q)
  have h3r : 3 * r ≤ 2 ^ (3 * (r + 1)) :=
    Nat.le_trans (nat_le_two_pow_m3 (3 * r)) (Nat.pow_le_pow_right (by decide) (by omega))
  have hpow : (k + 2) ^ d_sz ≤ 2 ^ (3 * q * d_sz * (r + 1)) := by
    have h1 := Nat.pow_le_pow_left hk2 d_sz
    have h2 := Nat.pow_le_pow_left h3r (q * d_sz)
    rw [← Nat.pow_mul] at h1 h2
    have heq : 3 * (r + 1) * (q * d_sz) = 3 * q * d_sz * (r + 1) := by
      rw [Nat.mul_assoc 3 (r + 1), Nat.mul_comm (r + 1), ← Nat.mul_assoc, ← Nat.mul_assoc]
    rw [heq] at h2; exact Nat.le_trans h1 h2
  have hC : C_sz ≤ 2 ^ C_sz := nat_le_two_pow_m3 C_sz
  have hprod : C_sz * (k + 2) ^ d_sz ≤ 2 ^ (C_sz + 3 * q * d_sz * (r + 1)) := by
    rw [Nat.pow_add]; exact Nat.mul_le_mul hC hpow
  have hexp : C_sz + 3 * q * d_sz * (r + 1) ≤ (C_sz + 3 * q * d_sz + 2) * (r + 1) := by
    rw [Nat.add_mul, Nat.add_mul]
    have : C_sz ≤ C_sz * (r + 1) := Nat.le_mul_of_pos_right C_sz (by omega)
    omega
  exact Nat.le_trans hSz (Nat.le_trans hprod (Nat.pow_le_pow_right (by decide) hexp))

/-- Subexponential Diffie–Hellman bit hardness implies standard `P/poly` Diffie–Hellman bit
hardness (`DiffieHellmanBitHardness`). -/
theorem dhBitSubexpHard_implies_pPolyHard (q : Nat) (hq : 1 ≤ q) :
    DiffieHellmanBitSubexpHard q → DiffieHellmanBitHardness :=
  fun hHard hP => hHard (dhBitPPoly_implies_subexp q hq hP)

private theorem dhPubVal_dhPubAssign_local {k X Y : Nat} (isX : Bool)
    (hV : (if isX then X else Y) < 2 ^ k) :
    (if isX then dhPubXVal k (dhPubAssign k X Y) else dhPubYVal k (dhPubAssign k X Y)) =
      (if isX then X else Y) := by
  cases isX
  · dsimp only [dhPubYVal, dhPubAssign] at hV ⊢
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Bool.false_eq_true, ↓reduceIte]; rw [testBit_finNatVal]
    by_cases hi : i < k
    · simp only [hi, ↓reduceDIte, show ¬ (k + i < k) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    · simp only [hi, ↓reduceDIte]
      exact (Nat.testBit_eq_false_of_lt
        (Nat.lt_of_lt_of_le hV (Nat.pow_le_pow_right (by decide) (by omega)))).symm
  · dsimp only [dhPubXVal, dhPubAssign] at hV ⊢
    apply Nat.eq_of_testBit_eq; intro i
    simp only [↓reduceIte]; rw [testBit_finNatVal]
    by_cases hi : i < k
    · simp only [hi, ↓reduceDIte, ↓reduceIte]
    · simp only [hi, ↓reduceDIte]
      exact (Nat.testBit_eq_false_of_lt
        (Nat.lt_of_lt_of_le hV (Nat.pow_le_pow_right (by decide) (by omega)))).symm

/-- Generic bridge: subexponential `2 ^ (A * (r + 1))`-size `S`-refutations of `dhSplitCNF`
together with polynomial feasible interpolation for `S` break `DiffieHellmanBitSubexpHard q`. -/
theorem dh_subexp_refutation_and_poly_interpolation_breaks_dh (S : CNFProofSystem) (q A : Nat)
    (hRef : ∀ {k m g idx r : Nat},
      1 ≤ k → 2 ≤ m → m ≤ 2 ^ k → g < m → idx < k → k ≤ r ^ q →
      ∃ π : S.Proof (dhSplitCNF k m g idx).toCNF, S.size π ≤ 2 ^ (A * (r + 1)))
    (hInterp : AdmitsPolyFeasibleInterpolation S) :
    DiffieHellmanBitSubexpComputable q := by
  obtain ⟨c, d_i, hInt⟩ := hInterp
  refine ⟨c + (A + 1) * d_i + 2, fun {k m g idx r} hk hm2 hmk hgm hidx hkr => ?_⟩
  obtain ⟨π, hπ⟩ := hRef hk hm2 hmk hgm hidx hkr
  obtain ⟨I, hWF, hIsz, hIA, hIB⟩ := hInt (dhSplitCNF k m g idx) π
  let C := circuitNegate I
  refine ⟨C, ⟨circuitNegate_wf hWF, fun a b ha hb => ?_⟩, ?_⟩
  · let X := (g ^ a) % m
    let Y := (g ^ b) % m
    have hX_lt := Nat.mod_lt (g ^ a) (by omega : 0 < m)
    have hY_lt := Nat.mod_lt (g ^ b) (by omega : 0 < m)
    let z := dhPubAssign k X Y
    have hzX : dhPubXVal k z = X := dhPubVal_dhPubAssign_local true (Nat.lt_of_lt_of_le hX_lt hmk)
    have hzY : dhPubYVal k z = Y := dhPubVal_dhPubAssign_local false (Nat.lt_of_lt_of_le hY_lt hmk)
    have hchar := dh_split_characterization hk hm2 hmk hgm hidx z
    have heqA : (dhPubYVal k z ^ a) % m = (g ^ (a * b)) % m := by
      rw [hzY, ← Nat.pow_mod, ← Nat.pow_mul, Nat.mul_comm b a]
    have heqB : (dhPubXVal k z ^ b) % m = (g ^ (a * b)) % m := by
      rw [hzX, ← Nat.pow_mod, ← Nat.pow_mul]
    dsimp only [C]; rw [circuitNegate_eval]
    cases hbit : ((g ^ (a * b)) % m).testBit idx
    · rw [hIB z (hchar.2.mpr ⟨hzY ▸ hY_lt, hzX ▸ hX_lt, b, hb, hzY ▸ rfl, heqB.symm ▸ hbit⟩)]; rfl
    · rw [hIA z (hchar.1.mpr ⟨hzX ▸ hX_lt, hzY ▸ hY_lt, a, ha, hzX ▸ rfl, heqA.symm ▸ hbit⟩)]; rfl
  · have hCsz : C.size = I.size + 1 := circuitNegate_size I
    have hs1 : S.size π + 1 ≤ 2 ^ (A * (r + 1) + 1) := by
      have h1 : 1 ≤ 2 ^ (A * (r + 1)) := Nat.one_le_pow _ _ (by decide)
      rw [Nat.pow_succ]; omega
    have hs1' : S.size π + 1 ≤ 2 ^ ((A + 1) * (r + 1)) := by
      refine Nat.le_trans hs1 (Nat.pow_le_pow_right (by decide) ?_)
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hpow : (S.size π + 1) ^ d_i ≤ 2 ^ ((A + 1) * d_i * (r + 1)) := by
      have h1 := Nat.pow_le_pow_left hs1' d_i
      rw [← Nat.pow_mul] at h1
      have heq : (A + 1) * (r + 1) * d_i = (A + 1) * d_i * (r + 1) := by
        rw [Nat.mul_assoc, Nat.mul_comm (r + 1) d_i, ← Nat.mul_assoc]
      rwa [heq] at h1
    have hc : c ≤ 2 ^ c := nat_le_two_pow_m3 c
    have hIsz2 : I.size ≤ 2 ^ (c + (A + 1) * d_i * (r + 1)) :=
      Nat.le_trans hIsz (by rw [Nat.pow_add]; exact Nat.mul_le_mul hc hpow)
    have hC2 : C.size ≤ 2 ^ (c + (A + 1) * d_i * (r + 1) + 1) := by
      have h1 : 1 ≤ 2 ^ (c + (A + 1) * d_i * (r + 1)) := Nat.one_le_pow _ _ (by decide)
      rw [hCsz, Nat.pow_succ]; omega
    have hexp : c + (A + 1) * d_i * (r + 1) + 1 ≤ (c + (A + 1) * d_i + 2) * (r + 1) := by
      rw [Nat.add_mul (c + (A + 1) * d_i) 2 (r + 1), Nat.add_mul c ((A + 1) * d_i) (r + 1)]
      have h1 : c ≤ c * (r + 1) := Nat.le_mul_of_pos_right c (by omega)
      have h2 : 1 ≤ 2 * (r + 1) := by omega
      omega
    exact Nat.le_trans hC2 (Nat.pow_le_pow_right (by decide) hexp)

/-- **BDGMP (`2004`) Non-Feasible Interpolation Theorem for `AC⁰_{d₀}`-Frege
(`bdgmp_ac0Frege_no_feasible_interpolation`):**
For every integer `q ≥ 1`, there exists a fixed constant depth `d₀ ≥ 1` such that for every depth
`d ≥ d₀`:
1. If `ac0PKFregeSystem d` admits polynomial feasible interpolation, then every bit of the
   Diffie–Hellman shared secret is computable by `2 ^ O(k ^ (1 / q))`-size Boolean circuits;
2. Equivalently, under `DiffieHellmanBitSubexpHard q`, `ac0PKFregeSystem d` does not admit
   polynomial feasible interpolation. -/
theorem bdgmp_ac0Frege_no_feasible_interpolation (q : Nat) (hq : 1 ≤ q) :
    ∃ d₀ : Nat, 1 ≤ d₀ ∧ ∀ d : Nat, d₀ ≤ d →
      (AdmitsPolyFeasibleInterpolation (ac0PKFregeSystem d) → DiffieHellmanBitSubexpComputable q) ∧
      (DiffieHellmanBitSubexpHard q → ¬ AdmitsPolyFeasibleInterpolation (ac0PKFregeSystem d)) := by
  obtain ⟨d₀, A, hd₀, hRef⟩ := bdgmp_ac0Frege_refutes_dhSplitCNF q hq
  refine ⟨d₀, hd₀, fun d hd => ?_⟩
  have h1 : AdmitsPolyFeasibleInterpolation (ac0PKFregeSystem d) →
      DiffieHellmanBitSubexpComputable q := fun hInt =>
    dh_subexp_refutation_and_poly_interpolation_breaks_dh (ac0PKFregeSystem d) q A
      (fun hk hm2 hmk hgm hidx hkr => hRef hk hm2 hmk hgm hidx hkr hd) hInt
  exact ⟨h1, fun hHard hInt => hHard (h1 hInt)⟩

/-- **BDGMP (`2004`) Main Non-Automatability & Non-Weak-Automatability Theorem for `AC⁰_{d₀}`-Frege
(`bdgmp_ac0Frege_not_automatable`):**
For every integer `q ≥ 1`, there exists a fixed constant depth `d₀ ≥ 1` such that under
`DiffieHellmanBitSubexpHard q`, for every depth `d ≥ d₀`:
1. `ac0PKFregeSystem d` does not admit polynomial feasible interpolation;
2. `ac0PKFregeSystem d` is not weakly automatable;
3. `ac0PKFregeSystem d` is not circuit-automatable;
4. Every stronger `CNFProofSystem Q` with `SizeSimulates Q (ac0PKFregeSystem d)` is neither weakly
   automatable nor circuit-automatable. -/
theorem bdgmp_ac0Frege_not_automatable (q : Nat) (hq : 1 ≤ q) :
    ∃ d₀ : Nat, 1 ≤ d₀ ∧
      (DiffieHellmanBitSubexpHard q →
        ∀ d : Nat, d₀ ≤ d →
          ¬ AdmitsPolyFeasibleInterpolation (ac0PKFregeSystem d) ∧
          ¬ WeaklyAutomatable (ac0PKFregeSystem d) ∧
          ¬ CircuitAutomatable (ac0PKFregeSystem d) ∧
          ∀ Q : CNFProofSystem, SizeSimulates Q (ac0PKFregeSystem d) →
            ¬ WeaklyAutomatable Q ∧ ¬ CircuitAutomatable Q) := by
  obtain ⟨d₀, hd₀, hNoInt⟩ := bdgmp_ac0Frege_no_feasible_interpolation q hq
  refine ⟨d₀, hd₀, fun hHard d hd => ?_⟩
  have hd1 : 1 ≤ d := Nat.le_trans hd₀ hd
  have hNI : ¬ AdmitsPolyFeasibleInterpolation (ac0PKFregeSystem d) := (hNoInt d hd).2 hHard
  have hNWA : ¬ WeaklyAutomatable (ac0PKFregeSystem d) := fun hWA =>
    hNI (ac0Frege_weaklyAutomatable_implies_feasible_interpolation d hd1 hWA)
  have hNCA : ¬ CircuitAutomatable (ac0PKFregeSystem d) := fun hCA =>
    hNWA (circuitAutomatable_implies_weaklyAutomatable hCA)
  refine ⟨hNI, hNWA, hNCA, fun Q hSim => ?_⟩
  have hQ_NWA : ¬ WeaklyAutomatable Q := non_weaklyAutomatable_of_sizeSimulates hSim hNWA
  exact ⟨hQ_NWA, fun hQ_CA => hQ_NWA (circuitAutomatable_implies_weaklyAutomatable hQ_CA)⟩

end BDGMPBarriers

end PNP.BDGMPAC0FregeNonInterpAndNonAutom
