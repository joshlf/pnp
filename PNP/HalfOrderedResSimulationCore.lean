/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OrderedDecisionCDCLCore
import PNP.CDCLRestartsEquivDAGRes

/-!
# `π`-Half-Ordered Resolution, `Theorem 2.6`, `Theorem 3.4`, & `Theorem 2.13` (`MPR '19/'22` §3)
Formalizes Section 3 of Mull, Pang, & Razborov (*On CDCL-Based Proof Systems with the Ordered
Decision Strategy*, `arXiv:1909.04135`): (1) `HalfOrderedResProof` (`Def. 2.5`) and `MPROrdered π =_p
OrderedRes π.reverse`; (2) `Theorem 2.6` (`MPROrdered =_p HalfOrdered` via `elimOneVarRun`, `L_k`, `D_k`,
and contraction `Π̃_{k+1} → Π_{k+1}`); (3) `Theorems 3.4 & 2.13` (`CDCL(π-D, DECISION-L) =_p HalfOrdered
=_p OrderedRes π.reverse`, both fixed-order and existential `orderedCDCLDecisionAnySystem =_p orderedResSystem`).
-/
namespace PNP.HalfOrderedResSimulationCore
open PNP.FiniteSearch PNP.DAGResolutionWidthSize PNP.CDCLAssertingLearningCore
open PNP.RegularResAndROBP PNP.SubResolutionHierarchyCore PNP.OrderedDecisionCDCLCore PNP.CDCLRestartsEquivDAGRes
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BussFregePHP (PSimulates cnfSize cnfSize_le cnfSize_append)
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem)
open PNP.TC0Frege (PSimulates.refl PSimulates.trans)
open PNP.OptimalProofSystems (unSatWord)
/-! ## Section 1: `π`-Half-Ordered Resolution & Exact `OrderedResProof π.reverse` Bridge -/
/-- MPR19 `π`-half-ordered resolution rule (Definition 2.5): at least one antecedent minus its
pivot literal is `(π.toFun v).val`-small (`∀ l ∈ C, π(l) < π(x_i)` or `∀ l ∈ D, π(l) < π(x_i)`). -/
def resStepHalfOrdered {n : Nat} (π : VarOrder n) (prev : List (Clause n)) : ResStep n → Bool
  | .axiomClause _ => true
  | .resolve v iL iR _ =>
      match prev[iL]?, prev[iR]? with
      | some cL, some cR =>
          clausePiSmall π (π.toFun v).val (cL.filter (fun lt => decide (lt ≠ ⟨v, true⟩))) ||
          clausePiSmall π (π.toFun v).val (cR.filter (fun lt => decide (lt ≠ ⟨v, false⟩)))
      | _, _ => false
/-- Characterization of `resStepHalfOrdered π prev (.resolve v iL iR c) = true`. -/
theorem resStepHalfOrdered_resolve_iff {n : Nat} {π : VarOrder n} {prev : List (Clause n)}
    {v : Fin n} {iL iR : Nat} {c : Clause n} : resStepHalfOrdered π prev (.resolve v iL iR c) = true ↔
      ∃ cL cR, prev[iL]? = some cL ∧ prev[iR]? = some cR ∧
        ((∀ lt ∈ cL, lt ≠ ⟨v, true⟩ → (π.toFun lt.var).val < (π.toFun v).val) ∨
         (∀ lt ∈ cR, lt ≠ ⟨v, false⟩ → (π.toFun lt.var).val < (π.toFun v).val)) := by
  dsimp [resStepHalfOrdered]; cases hL : prev[iL]? with
  | none => simp
  | some cL => cases hR : prev[iR]? with
    | none => simp
    | some cR =>
      simp only [Bool.or_eq_true, clausePiSmall_iff, List.mem_filter, decide_eq_true_eq, and_imp]; constructor
      · intro h; exact ⟨cL, cR, rfl, rfl, h.elim (fun h1 => Or.inl (fun _ => h1 _)) (fun h2 => Or.inr (fun _ => h2 _))⟩
      · rintro ⟨_, _, heL, heR, h⟩; cases heL; cases heR
        exact h.elim (fun h1 => Or.inl (fun _ => h1 _)) (fun h2 => Or.inr (fun _ => h2 _))
/-- Sequence check for `π`-half-ordered resolution (`resStepHalfOrdered`). -/
def resStepsHalfOrdered {n : Nat} (π : VarOrder n) : List (Clause n) → List (ResStep n) → Bool
  | _, [] => true
  | prev, s :: ss => resStepHalfOrdered π prev s && resStepsHalfOrdered π (prev ++ [s.clause]) ss
/-- Concatenation law for `resStepsHalfOrdered`. -/
theorem resStepsHalfOrdered_append {n : Nat} (π : VarOrder n) (prev : List (Clause n)) (s₁ s₂ : List (ResStep n)) :
    resStepsHalfOrdered π prev (s₁ ++ s₂) = (resStepsHalfOrdered π prev s₁ &&
        resStepsHalfOrdered π (prev ++ s₁.map ResStep.clause) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp [resStepsHalfOrdered]
  | cons _ _ ih =>
    simp only [List.cons_append, resStepsHalfOrdered, List.map_cons, ih, Bool.and_assoc, List.append_assoc]; simp
/-- Every `π`-ordered `ResStep` is automatically `π`-half-ordered whenever exact resolution holds. -/
theorem resStepPiOrdered_implies_halfOrdered {n : Nat} {π : VarOrder n} {cnf : CNF n}
    {prev : List (Clause n)} {s : ResStep n}
    (hv : s.isValid cnf prev = true) (ho : resStepPiOrdered π prev s = true) :
    resStepHalfOrdered π prev s = true := by
  cases s with
  | axiomClause _ => rfl
  | resolve v iL iR c =>
    dsimp [ResStep.isValid] at hv; rcases hL : prev[iL]? with _ | cL <;> rcases hR : prev[iR]? with _ | cR <;>
      first | (simp [hL, hR] at hv; done) | skip
    simp only [hL, hR, Bool.and_eq_true] at hv; dsimp [resStepPiOrdered] at ho
    simp only [Bool.and_eq_true, clausePiSmall_iff] at ho
    exact resStepHalfOrdered_resolve_iff.mpr ⟨cL, cR, hL, hR, Or.inl fun lt hlt hne =>
      ho.2 lt ((exactResValid_mem_iff hv.2 lt).mpr (Or.inl ⟨hne, hlt⟩))⟩
/-- MPR19 `π`-ordered resolution refutation (weakening-free, bottom-up eliminated). -/
structure MPROrderedResProof {n : Nat} (π : VarOrder n) (cnf : CNF n) extends ResProof cnf where
  ordered : resStepsPiOrdered π [] steps = true
/-- `π`-half-ordered resolution refutation (Definition 2.5). -/
structure HalfOrderedResProof {n : Nat} (π : VarOrder n) (cnf : CNF n) extends ResProof cnf where
  halfOrdered : resStepsHalfOrdered π [] steps = true
/-- Embed any `MPROrderedResProof π cnf` into `HalfOrderedResProof π cnf` of identical size. -/
def mprOrderedRes_to_halfOrderedRes {n : Nat} {π : VarOrder n} {cnf : CNF n}
    (p : MPROrderedResProof π cnf) : HalfOrderedResProof π cnf :=
  have haux : ∀ (prev : List (Clause n)) (ss : List (ResStep n)), resStepsValid cnf prev ss = true →
      resStepsPiOrdered π prev ss = true → resStepsHalfOrdered π prev ss = true := fun prev ss => by
    induction ss generalizing prev with
    | nil => intros; rfl
    | cons _ _ ih => simp only [resStepsValid, resStepsPiOrdered, resStepsHalfOrdered, Bool.and_eq_true]
                     exact fun hv ho => ⟨resStepPiOrdered_implies_halfOrdered hv.1 ho.1, ih _ hv.2 ho.2⟩
  { toResProof := p.toResProof, halfOrdered := haux [] p.steps p.valid p.ordered }
/-- `MPROrderedResProof` packaged as a `CNFProofSystem` for order family `πFam`. -/
def mprOrderedResSystem (πFam : ∀ n : Nat, VarOrder n) : CNFProofSystem :=
  { Proof := fun {n} cnf => MPROrderedResProof (πFam n) cnf, size := (·.size), sound := (resProof_sound ·.toResProof) }
/-- `HalfOrderedResProof` packaged as a `CNFProofSystem` for order family `πFam`. -/
def halfOrderedResSystem (πFam : ∀ n : Nat, VarOrder n) : CNFProofSystem :=
  { Proof := fun {n} cnf => HalfOrderedResProof (πFam n) cnf, size := (·.size), sound := (resProof_sound ·.toResProof) }
/-- Existential `HalfOrderedResProof` proof system quantifying over variable order `π`. -/
def halfOrderedResAnySystem : CNFProofSystem :=
  { Proof := fun {n} cnf => Σ π : VarOrder n, HalfOrderedResProof π cnf
    size := (·.2.size), sound := (resProof_sound ·.2.toResProof) }
/-- `HalfOrdered` trivially `p`-simulates `MPROrdered` (`≤ 1 * S`). -/
theorem halfOrdered_p_simulates_mprOrdered (πFam : ∀ n : Nat, VarOrder n) :
    PSimulates (halfOrderedResSystem πFam) (mprOrderedResSystem πFam) := by
  refine ⟨1, 1, fun {n cnf} p => ⟨mprOrderedRes_to_halfOrderedRes p, ?_⟩⟩
  show (mprOrderedRes_to_halfOrderedRes p).size ≤ 1 * (p.size + cnfSize cnf + n + 2) ^ 1
  dsimp [mprOrderedRes_to_halfOrderedRes, ResProof.size]; rw [Nat.pow_one, Nat.one_mul]; omega
/-! ### Subsection 1.1: Exact Equivalence with `OrderedResProof π.reverse` -/
private def dagStepHalfOrdered {n : Nat} (π : VarOrder n) (prev : List (Clause n)) : DAGResStep n → Bool
  | .axiomClause _ | .weaken _ _ => true
  | .resolve v iL iR _ =>
      match prev[iL]?, prev[iR]? with
      | some cL, some cR =>
          clausePiSmall π (π.toFun v).val (cL.filter (fun lt => decide (lt ≠ ⟨v, true⟩))) ||
          clausePiSmall π (π.toFun v).val (cR.filter (fun lt => decide (lt ≠ ⟨v, false⟩)))
      | _, _ => false
private def dagStepsHalfOrdered {n : Nat} (π : VarOrder n) : List (Clause n) → List (DAGResStep n) → Bool
  | _, [] => true
  | prev, s :: ss => dagStepHalfOrdered π prev s && dagStepsHalfOrdered π (prev ++ [s.clause]) ss
private theorem resStepsPred_halfOrdered {n : Nat} (π : VarOrder n) :
    ∀ (prev : List (Clause n)) (ss : List (ResStep n)),
      resStepsPred (resStepHalfOrdered π) prev ss = resStepsHalfOrdered π prev ss
  | _, [] => rfl | prev, s :: ss => by
    dsimp only [resStepsPred, resStepsHalfOrdered]; rw [resStepsPred_halfOrdered π (prev ++ [s.clause]) ss]
private theorem dagStepsPred_halfOrdered {n : Nat} (π : VarOrder n) :
    ∀ (prev : List (Clause n)) (ss : List (DAGResStep n)),
      dagStepsPred (dagStepHalfOrdered π) prev ss = dagStepsHalfOrdered π prev ss
  | _, [] => rfl | prev, s :: ss => (by
      dsimp only [dagStepsPred, dagStepsHalfOrdered]; rw [dagStepsPred_halfOrdered π])
private theorem contractDAG_halfOrdered_res {n : Nat} (π : VarOrder n) : ∀ prevC prevC' v iL jL cL cL' iR jR cR cR' c,
      (∀ l ∈ cL', l ∈ cL) → (∀ l ∈ cR', l ∈ cR) → prevC[iL]? = some cL → prevC[iR]? = some cR →
      prevC'[jL]? = some cL' → prevC'[jR]? = some cR' → dagStepHalfOrdered π prevC (.resolve v iL iR c) = true →
      resStepHalfOrdered π prevC' (.resolve v jL jR (mprResolve cL' cR' v)) = true := by
  intro prevC prevC' v iL jL cL cL' iR jR cR cR' c hsL hsR hgL hgR hiL hiR hdp
  dsimp only [dagStepHalfOrdered] at hdp; rw [hgL, hgR] at hdp; dsimp only [resStepHalfOrdered]; rw [hiL, hiR]
  simp only [Bool.or_eq_true, clausePiSmall_iff, List.mem_filter, decide_eq_true_eq, and_imp] at hdp ⊢
  exact hdp.elim (fun hL => Or.inl fun lt hl hn => hL lt (hsL lt hl) hn)
    (fun hR => Or.inr fun lt hl hn => hR lt (hsR lt hl) hn)
/-- **`[MPR-E1]` Forward:** every MPR19 `π`-ordered refutation compiles to an
`OrderedResProof π.reverse cnf` of size at most `2 * p.size`. -/
theorem mprOrderedRes_to_orderedResReverse {n : Nat} {π : VarOrder n} {cnf : CNF n} (p : MPROrderedResProof π cnf) :
    ∃ q : OrderedResProof π.reverse cnf, q.size ≤ 2 * p.size := by
  have hsp := resStepToDAGAux_spec true π cnf p.steps [] [] [] []
    rfl (fun _ => rfl) (fun _ h => by simp at h) p.valid (fun _ => p.ordered)
  obtain ⟨hne, hlast⟩ := hsp.2.2 p.nonempty
  exact ⟨⟨⟨resStepToDAGAux cnf [] 0 p.steps, hsp.1, hne, by simp at hlast; rw [hlast]; exact p.last_nil⟩,
    by simpa only [List.length_nil] using hsp.2.1 rfl⟩, resStepToDAGAux_length_le cnf [] 0 p.steps⟩
/-! ### Subsection 1.2: Contraction & Pruning (`OrderedResProof π.reverse → MPROrderedResProof π`) -/
/-- Prune any `ResProof cnf` with `resStepsOrderedDesc π` to a connected `MPROrderedResProof π cnf`
of size at most `ρ.size`. -/
def resProofOrderedDesc_to_mprOrderedRes {n : Nat} {π : VarOrder n} {cnf : CNF n}
    (ρ : ResProof cnf) (hod : resStepsOrderedDesc π [] ρ.steps = true) : MPROrderedResProof π cnf :=
  let mark := resBackwardReach ρ.steps (ρ.steps.length - 1); let out := pruneFilterAux mark 0 ρ.steps
  have hbounds : ∀ i < ρ.steps.length, match ρ.steps[i]? with
      | some (.resolve _ iL iR _) => iL < i ∧ iR < i | _ => True := fun i hi => by
    have h := resStepsValid_parents_lt (prev := []) ρ.valid hi
    rcases hs : ρ.steps[i]? with _ | (_ | _) <;>
      rw [hs] at h <;> simp only [List.length_nil, Nat.zero_add] at h <;> exact h
  have hspec := resBackwardReach_spec ρ.steps (ρ.steps.length - 1) hbounds
  have hinv := pruneFilterAux_valid_ord π 0 true false false cnf (fun _ _ => true)
    (fun _ _ => rfl) (by intros; rfl) ρ.steps mark (fun hi heq hm => hspec.2.1 hi heq hm)
    ρ.steps [] [] [] [] (by simp) (fun _ _ => by simp) rfl rfl rfl (fun _ h => by simp at h)
    ρ.valid (fun _ => hod) (fun h => by cases h) (fun h => by cases h)
  have hpr := pruneConnected_reaches ρ.steps ρ.nonempty hbounds
  { steps := out, valid := hinv.1, nonempty := hpr.1, last_nil := by rw [hpr.2.2.1, ρ.last_nil]
    ordered := connected_orderedDesc_implies_piOrdered out hinv.1 hpr.1
      (by rw [hpr.2.2.1, ρ.last_nil]) hpr.2.2.2.1 (hinv.2.1 rfl) }
/-- Size bound for `resProofOrderedDesc_to_mprOrderedRes`: pruning strictly preserves or shrinks proof size. -/
theorem resProofOrderedDesc_to_mprOrderedRes_size {n : Nat} {π : VarOrder n} {cnf : CNF n}
    (ρ : ResProof cnf) (hod : resStepsOrderedDesc π [] ρ.steps = true) :
    (resProofOrderedDesc_to_mprOrderedRes ρ hod).size ≤ ρ.size := by
  dsimp only [resProofOrderedDesc_to_mprOrderedRes, ResProof.size]; exact (pruneFilterAux_length _ 0 ρ.steps).1
/-- **`[MPR-E1]` Reverse:** every `OrderedResProof π.reverse cnf` contracts and prunes to a
non-tautological, weakening-free `MPROrderedResProof π cnf` of size at most `q.size`. -/
def orderedResReverse_to_mprOrderedRes {n : Nat} {π : VarOrder n} {cnf : CNF n}
    (q : OrderedResProof π.reverse cnf) : { p : MPROrderedResProof π cnf // p.size ≤ q.size } :=
  have hinv := contractDAGRun_inv π 0 true false false cnf (fun _ _ => true) (fun _ _ => true)
    (fun _ _ _ _ => rfl) (by intros; rfl) q.steps q.steps [] [] ⟨[], [], [], []⟩ (by simp)
    (fun _ h => by cases h) (fun _ _ => by simp) rfl (contractDAGInv_empty π 0 true false false cnf _ q.steps)
    q.valid (fun _ => q.ordered) (fun h => by cases h) (fun h => by cases h)
  let st' := contractDAGRun ⟨[], [], [], []⟩ 0 q.steps; have hpos := List.length_pos_of_ne_nil q.nonempty
  have hlast_inv := hinv.hinv (q.steps.length - 1) (by simp; omega)
  have hlast_cl : (q.steps.map DAGResStep.clause).getD (q.steps.length - 1) [] = [] := by
    rw [getD_eq_of_getElem? (List.getElem?_eq_getElem (by simp [hpos])), List.getElem_map,
      ← List.getLast_eq_getElem q.nonempty]; exact q.last_nil
  match hm : st'.nodeMap.getD (q.steps.length - 1) none with
  | none => False.elim <| by
      simp only [List.nil_append, List.length_nil] at hlast_inv; dsimp only [st'] at hm
      rw [hm, hlast_cl] at hlast_inv; simp [NodeEntryInv, isTautology] at hlast_inv
  | some (j, c') =>
      have hlast_p : j < st'.out.length ∧ st'.out[j]?.map ResStep.clause = some c' ∧ ∀ l ∈ c', l ∈ ([] : Clause n) :=
        by simp only [List.nil_append, List.length_nil] at hlast_inv; dsimp only [st'] at hm
           rw [hm, hlast_cl] at hlast_inv; exact ⟨hlast_inv.1, hlast_inv.2.1, hlast_inv.2.2.2.2.1⟩
      have hcnil : c' = [] := List.eq_nil_iff_forall_not_mem.mpr fun _ hl => by cases hlast_p.2.2 _ hl
      let pref := st'.out.take (j + 1); have hlen : pref.length = j + 1 := by simp [pref, List.length_take]; omega
      have hne : pref ≠ [] := fun h => by have := congrArg List.length h; rw [hlen] at this; simp at this
      let ρ : ResProof cnf := ⟨pref, resStepsValid_take cnf [] st'.out (j + 1) hinv.hv, hne, by
        rw [List.getLast_eq_getElem hne]; simp only [pref, hlen, Nat.add_sub_cancel, List.getElem_take]
        have hg := hlast_p.2.1; rw [List.getElem?_eq_getElem hlast_p.1, Option.map_some] at hg
        exact Option.some.inj (hg.trans (congrArg some hcnil))⟩
      have hord := resStepsOrderedDesc_take π [] st'.out (j + 1) (hinv.hord rfl)
      have h2 : pref.length ≤ st'.out.length := (by simp only [pref, List.length_take]; omega)
      ⟨resProofOrderedDesc_to_mprOrderedRes ρ hord,
        Nat.le_trans (resProofOrderedDesc_to_mprOrderedRes_size ρ hord) (Nat.le_trans h2
          (by simpa [st', OrderedResProof.size, DAGResProof.size] using hinv.hol))⟩
/-- Exact bidirectional `p`-equivalence `MPROrdered πFam =_p OrderedRes (πFam ·).reverse`
for every variable-order family `πFam`. -/
theorem mprOrderedRes_p_equiv_orderedResReverse (πFam : ∀ n : Nat, VarOrder n) :
    (∀ {n} {cnf : CNF n} (p : MPROrderedResProof (πFam n) cnf),
      ∃ q : OrderedResProof (πFam n).reverse cnf, q.size ≤ 2 * p.size) ∧
    (∀ {n} {cnf : CNF n} (q : OrderedResProof (πFam n).reverse cnf),
      ∃ p : MPROrderedResProof (πFam n) cnf, p.size ≤ q.size) := ⟨fun p => mprOrderedRes_to_orderedResReverse p,
   fun q => ⟨(orderedResReverse_to_mprOrderedRes q).1, (orderedResReverse_to_mprOrderedRes q).2⟩⟩
/-! ## Section 2: `π`-Ordered `p`-Simulates `π`-Half-Ordered Resolution (`Theorem 2.6`) -/
/-- Boolean mask selecting nodes `i < steps.length` in `L_k` (minimal `k`-small nodes). -/
def inLkMask {n : Nat} (π : VarOrder n) (k : Nat) (steps : List (ResStep n)) (i : Nat) : Bool := match steps[i]? with
  | none => false
  | some (.axiomClause c) => clausePiSmall π k c
  | some (.resolve _ iL _ c) => clausePiSmall π k c && match steps[iL]? with
      | some sL => !(clausePiSmall π k sL.clause)
      | none => false
/-- Boolean mask selecting nodes `i < steps.length` in `D_k = dcl_{Π_k}(L_k)`. -/
def inDkMask {n : Nat} (π : VarOrder n) (k : Nat) (steps : List (ResStep n)) (i : Nat) : Bool := match steps[i]? with
  | none => false
  | some s => !(clausePiSmall π k s.clause) || inLkMask π k steps i
/-- Boolean mask selecting nodes `i < steps.length` in `U \ L_k` (strictly above `L_k`). -/
def inUmLkMask {n : Nat} (π : VarOrder n) (k : Nat) (steps : List (ResStep n)) (i : Nat) : Bool := match steps[i]? with
  | none => false
  | some s => clausePiSmall π k s.clause && !(inLkMask π k steps i)
private theorem inDk_partition {n : Nat} (π : VarOrder n) (k : Nat) (steps : List (ResStep n))
    {i : Nat} (hi : i < steps.length) : inUmLkMask π k steps i = !(inDkMask π k steps i) := by
  dsimp [inDkMask, inUmLkMask]; rw [List.getElem?_eq_getElem hi]
  cases clausePiSmall π k (steps[i]'hi).clause <;> cases inLkMask π k steps i <;> simp
private theorem inDk_count_add_inUmLk {n : Nat} (π : VarOrder n) (k : Nat) (steps : List (ResStep n)) :
    ∀ m ≤ steps.length, countPMask (inDkMask π k steps) m + countPMask (inUmLkMask π k steps) m = m := by
  intro m hm; induction m with
  | zero => simp [countPMask_zero]
  | succ m ih => rw [countPMask_succ, countPMask_succ, inDk_partition π k steps (by omega)]; have ih1 := ih (by omega)
                 cases inDkMask π k steps m <;> simp <;> omega
private theorem inLk_le_inDk {n : Nat} (π : VarOrder n) (k : Nat) (steps : List (ResStep n)) :
    ∀ m, countPMask (inLkMask π k steps) m ≤ countPMask (inDkMask π k steps) m := fun m =>
  countPMask_le_of_imp m fun i _ hi => by
    dsimp [inDkMask]; rcases hsm : steps[i]? with _ | s <;> [simp [inLkMask, hsm] at hi; simp [hi]]
private theorem prune_halfOrdered_stage {n : Nat} (π : VarOrder n) (kOrd : Nat) {cnf : CNF n}
    (steps : List (ResStep n)) (hv : resStepsValid cnf [] steps = true) (hne : steps ≠ [])
    (hlast : (steps.getLast hne).clause = []) (hho : resStepsHalfOrdered π [] steps = true)
    (hou : resStepsOrderedUpTo π kOrd [] steps = true) : let target := steps.length - 1
    let mark := resBackwardReach steps target; let out := pruneFilterAux mark 0 steps
    ∃ (hout_ne : out ≠ []), out.length ≤ steps.length ∧ resStepsValid cnf [] out = true ∧
      resStepsHalfOrdered π [] out = true ∧ resStepsOrderedUpTo π kOrd [] out = true ∧
      (out.getLast hout_ne).clause = [] ∧ (∀ k < out.length - 1, ∃ m v iL iR c,
        k < m ∧ m < out.length ∧ out[m]? = some (.resolve v iL iR c) ∧ (k = iL ∨ k = iR)) ∧
      (∀ k < out.length, ∃ orig, ∃ (horig : orig < steps.length), mark orig = true ∧ countPMask mark orig = k ∧
        out[k]? = some (remapResStep (countPMask mark) (steps[orig]'horig))) := by
  intro target mark out
  have hbounds : ∀ i < steps.length, match steps[i]? with
      | some (.resolve _ iL iR _) => iL < i ∧ iR < i | _ => True := fun i hi => by
    have h := resStepsValid_parents_lt (prev := []) hv hi; rcases hs : steps[i]? with _ | (_ | _) <;>
      rw [hs] at h <;> simp only [List.length_nil, Nat.zero_add] at h <;> exact h
  have hspec := resBackwardReach_spec steps target hbounds
  have hvo := pruneFilterAux_valid_ord π kOrd false true true cnf (resStepHalfOrdered π)
    (fun _ _ => rfl) (fun _ _ _ _ _ _ _ _ hjL hjR h => by dsimp [resStepHalfOrdered] at h ⊢; rwa [hjL, hjR])
    steps mark (fun hi heq hm => hspec.2.1 hi heq hm) steps [] [] [] [] (by simp) (fun _ _ => by simp)
    rfl rfl rfl (fun _ h => by simp at h) hv (fun h => by cases h) (fun _ => hou)
    (fun _ => by rw [resStepsPred_halfOrdered]; exact hho)
  have hpr := pruneConnected_reaches steps hne hbounds
  exact ⟨hpr.1, hpr.2.1, hvo.1, (by rw [← resStepsPred_halfOrdered]; exact hvo.2.2.2 rfl),
    hvo.2.2.1 rfl, by rw [hpr.2.2.1, hlast], hpr.2.2.2.1, hpr.2.2.2.2⟩
private inductive DStep (n : Nat) where
  | ax (c : Clause n)
  | wk (p : Nat) (c : Clause n)
  | res (v : Fin n) (iL iR : Nat) (c : Clause n)
private def DStep.clause {n : Nat} : DStep n → Clause n | .ax c | .wk _ c | .res _ _ _ c => c
private def dStepValid {n : Nat} (π : VarOrder n) (cnf : CNF n) (k : Nat) (prev : List (Clause n)) : DStep n → Bool
  | .ax c => !isTautology c && decide c.Nodup && cnf.any (fun a => clauseSetEq c a)
  | .wk p c => !isTautology c && decide c.Nodup && match prev[p]? with
      | some c₀ => c₀.all (fun lt => memBool lt c)
      | none => false
  | .res v iL iR c =>
      !isTautology c && decide c.Nodup && decide (k ≤ (π.toFun v).val) && match prev[iL]?, prev[iR]? with
      | some cL, some cR => exactResValid cL cR v c &&
          (clausePiSmall π (π.toFun v).val (cL.filter (fun lt => decide (lt ≠ ⟨v, true⟩))) ||
           clausePiSmall π (π.toFun v).val (cR.filter (fun lt => decide (lt ≠ ⟨v, false⟩))))
      | _, _ => false
private def dStepsValid {n : Nat} (π : VarOrder n) (cnf : CNF n) (k : Nat) : List (Clause n) → List (DStep n) → Bool
  | _, [] => true
  | prev, s :: ss => dStepValid π cnf k prev s && dStepsValid π cnf k (prev ++ [s.clause]) ss
private def countResXK {n : Nat} (xk1 : Fin n) : List (DStep n) → Nat
  | [] => 0
  | .res v _ _ _ :: gs => (if v == xk1 then 1 else 0) + countResXK xk1 gs
  | _ :: gs => countResXK xk1 gs
private def findResXK {n : Nat} (xk1 : Fin n) (idx : Nat) : List (DStep n) → Option Nat
  | [] => none
  | .res v _ _ _ :: gs => if v == xk1 then some idx else findResXK xk1 (idx + 1) gs
  | _ :: gs => findResXK xk1 (idx + 1) gs
private def computeReachAux {n : Nat} (w : Nat) : Nat → List Bool → List (DStep n) → List Bool
  | _, acc, [] => acc
  | j, acc, s :: gs => computeReachAux w (j + 1) (acc ++ [if j == w then true else match s with
      | .ax _ => false
      | .wk p _ => acc.getD p false
      | .res _ iL iR _ => acc.getD iL false || acc.getD iR false]) gs
private def elimRoundAux {n : Nat} (π : VarOrder n) (xk1 : Fin n) (w wKeep wAdd : Nat)
    (litKeep litAdd : Lit n) (inA : List Bool) : Nat → List (DStep n) → List (Option (Nat × Lit n)) → List (DStep n) →
    List (Option (Nat × Lit n)) → List (DStep n) × List (Option (Nat × Lit n))
  | _, [], _, accG, accD => (accG, accD)
  | j, old :: gs, dOld :: ds, accG, accD =>
      let go := elimRoundAux π xk1 w wKeep wAdd litKeep litAdd inA (j + 1) gs ds
      if !inA.getD j false then go (accG ++ [old]) (accD ++ [dOld])
      else if j == w then go (accG ++ [.wk wAdd (old.clause ++ [litAdd])]) (accD ++ [some (wKeep, litAdd)])
      else if memBool litKeep old.clause then go (accG ++ [.wk wKeep old.clause]) (accD ++ [dOld])
      else if memBool litAdd old.clause then go (accG ++ [old]) (accD ++ [dOld])
      else match old with
        | .res y iL iR c =>
            if y == xk1 then
              let u := if litKeep == ⟨xk1, true⟩ then iR else iL
              go (accG ++ [.wk u (c ++ [litAdd])]) (accD ++ [some (wKeep, litAdd)])
            else if memBool litAdd (accG.getD iL (.ax [])).clause || memBool litAdd (accG.getD iR (.ax [])).clause then
              go (accG ++ [.res y iL iR (c ++ [litAdd])]) (accD ++ [some (wKeep, litAdd)])
            else go (accG ++ [old]) (accD ++ [dOld])
        | .wk p c =>
            if memBool litAdd (accG.getD p (.ax [])).clause then
              go (accG ++ [.wk p (c ++ [litAdd])]) (accD ++ [some (wKeep, litAdd)])
            else go (accG ++ [old]) (accD ++ [dOld])
        | .ax _ => go (accG ++ [old]) (accD ++ [dOld])
  | _, _, _, accG, accD => (accG, accD)
private def elimOneVarRun {n : Nat} (π : VarOrder n) (xk1 : Fin n) :
    Nat → List (DStep n) → List (Option (Nat × Lit n)) → List (DStep n) × List (Option (Nat × Lit n))
  | 0, gs, diff => (gs, diff)
  | fuel + 1, gs, diff =>
      match findResXK xk1 0 gs with
      | none => (gs, diff)
      | some w => match gs[w]? with
        | some (.res _ iL iR _) =>
            let inA := computeReachAux w 0 [] gs
            let res := if clausePiSmall π (π.toFun xk1).val
                ((gs.getD iL (.ax [])).clause.filter (fun lt => decide (lt ≠ ⟨xk1, true⟩)))
              then elimRoundAux π xk1 w iL iR ⟨xk1, true⟩ ⟨xk1, false⟩ inA 0 gs diff [] []
              else elimRoundAux π xk1 w iR iL ⟨xk1, false⟩ ⟨xk1, true⟩ inA 0 gs diff [] []
            elimOneVarRun π xk1 fuel res.1 res.2
        | _ => (gs, diff)
private structure OrdStageProof {n : Nat} (π : VarOrder n) (cnf : CNF n) (k : Nat) where
  steps : List (ResStep n)
  valid : resStepsValid cnf [] steps = true
  nonempty : steps ≠ []
  last_nil : (steps.getLast nonempty).clause = []
  halfOrdered : resStepsHalfOrdered π [] steps = true
  upTo : resStepsOrderedUpTo π k [] steps = true
  connected : ∀ m < steps.length - 1, ∃ p v iL iR c,
    m < p ∧ p < steps.length ∧ steps[p]? = some (.resolve v iL iR c) ∧ (m = iL ∨ m = iR)
private theorem dStepsValid_append {n : Nat} (π : VarOrder n) (cnf : CNF n) (k : Nat)
    (prev : List (Clause n)) (s₁ s₂ : List (DStep n)) : dStepsValid π cnf k prev (s₁ ++ s₂) =
      (dStepsValid π cnf k prev s₁ && dStepsValid π cnf k (prev ++ s₁.map DStep.clause) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp [dStepsValid]
  | cons s ss ih =>
    simp only [List.cons_append, dStepsValid, List.map_cons, ih, Bool.and_assoc, List.append_assoc]; simp
private theorem dStepsValid_step_prop {n : Nat} {π : VarOrder n} {cnf : CNF n} {k : Nat} :
    ∀ {prev : List (Clause n)} {gs : List (DStep n)} {i : Nat} (hi : i < gs.length),
      dStepsValid π cnf k prev gs = true → dStepValid π cnf k (prev ++ (gs.take i).map DStep.clause) (gs[i]'hi) = true
  | _, [], _, hi, _ => by cases hi
  | prev, s :: ss, 0, _, hv => by simp only [dStepsValid, Bool.and_eq_true] at hv; simpa using hv.1
  | prev, s :: ss, i + 1, hi, hv => by
    simp only [dStepsValid, Bool.and_eq_true] at hv
    have hr := dStepsValid_step_prop (prev := prev ++ [s.clause]) (gs := ss) (i := i) (by simp at hi; omega) hv.2
    simpa [List.take_succ_cons, List.append_assoc] using hr
private theorem dStepsValid_parents_lt {n : Nat} {π : VarOrder n} {cnf : CNF n} {k : Nat}
    {prev : List (Clause n)} {gs : List (DStep n)} {i : Nat}
    (hv : dStepsValid π cnf k prev gs = true) (hi : i < gs.length) : match gs[i]? with
    | some (.wk p _) => p < prev.length + i
    | some (.res _ iL iR _) => iL < prev.length + i ∧ iR < prev.length + i
    | _ => True := by
  have hsi := dStepsValid_step_prop hi hv
  rw [List.getElem?_eq_getElem hi]; let prevM := prev ++ (gs.take i).map DStep.clause
  have hlen : prevM.length = prev.length + i := by simp [prevM, List.length_take]; omega
  cases hs : gs[i]'hi with
  | ax _ => trivial
  | wk p c =>
      rw [hs] at hsi; simp only [dStepValid, Bool.and_eq_true] at hsi; cases hp : prevM[p]? with
      | none => rw [hp] at hsi; cases hsi.2
      | some _ => rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hp).1
  | res v iL iR c =>
      rw [hs] at hsi; simp only [dStepValid, Bool.and_eq_true] at hsi
      rcases hL : prevM[iL]? with _ | _ <;> rcases hR : prevM[iR]? with _ | _ <;>
        first | (have h2 := hsi.2; rw [hL, hR] at h2; cases h2) | skip
      rw [← hlen]; exact ⟨(List.getElem?_eq_some_iff.mp hL).1, (List.getElem?_eq_some_iff.mp hR).1⟩
private theorem dStepsValid_clause_props {n : Nat} {π : VarOrder n} {cnf : CNF n} {k : Nat}
    {gs : List (DStep n)} (hv : dStepsValid π cnf k [] gs = true) {i : Nat} (hi : i < gs.length) :
    isTautology (gs[i]'hi).clause = false ∧ (gs[i]'hi).clause.Nodup := by
  have hsi := dStepsValid_step_prop hi hv; cases hs : gs[i]'hi <;> rw [hs] at hsi <;>
    simp only [dStepValid, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hsi
  all_goals first | exact hsi.1 | exact hsi.1.1
private theorem findResXK_none_iff {n : Nat} (xk1 : Fin n) (idx : Nat) (gs : List (DStep n)) :
    findResXK xk1 idx gs = none ↔ ∀ j (hj : j < gs.length), ∀ v iL iR c, gs[j]'hj = .res v iL iR c → v ≠ xk1 := by
  induction gs generalizing idx with
  | nil => simp [findResXK]
  | cons s gs ih =>
    have shift : (findResXK xk1 (idx + 1) gs = none ↔
        ∀ j (hj : j < gs.length), ∀ v iL iR c, gs[j]'hj = .res v iL iR c → v ≠ xk1) →
        (∀ v iL iR c, s = .res v iL iR c → v ≠ xk1) → (findResXK xk1 (idx + 1) gs = none ↔
          ∀ j (hj : j < (s :: gs).length), ∀ v iL iR c, optAt (s :: gs) j = some (.res v iL iR c) → v ≠ xk1) := by
      intro h1 htop; rw [h1]; refine ⟨fun h j _ v iL iR c hje => ?_, fun h j hj v iL iR c hje => ?_⟩
      · cases j with
        | zero => exact htop v iL iR c (Option.some.inj hje)
        | succ j =>
          exact h j (by have := (List.getElem?_eq_some_iff.mp hje).1; simp at this; omega) v iL iR c
            (Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hje))
      · exact h (j + 1) (by simp; omega) v iL iR c (by
          simpa [optAt, List.getElem?_cons_succ, List.getElem?_eq_getElem hj] using congrArg some hje)
    cases s with
    | ax _ | wk _ _ =>
      have h0 := shift (ih (idx + 1)) (fun _ _ _ _ h => by cases h); dsimp only [findResXK]; rw [h0]
      exact ⟨fun h j hj v iL iR c hje => h j hj v iL iR c (by simp [optAt, List.getElem?_eq_getElem hj, hje]),
        fun h j hj v iL iR c hje => h j hj v iL iR c (by simpa [optAt, List.getElem?_eq_getElem hj] using hje)⟩
    | res v₀ _ _ _ =>
      dsimp only [findResXK]; by_cases heq : v₀ = xk1
      · subst heq; simp only [beq_self_eq_true, ↓reduceIte]
        exact ⟨fun h => (by cases h), fun h => absurd rfl (h 0 (by simp) v₀ _ _ _ rfl)⟩
      · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
        have h0 := shift (ih (idx + 1)) (fun v _ _ _ h he => by cases h; exact heq he); rw [h0]
        exact ⟨fun h j hj v iL iR c hje => h j hj v iL iR c (by simp [optAt, List.getElem?_eq_getElem hj, hje]),
          fun h j hj v iL iR c hje => h j hj v iL iR c (by simpa [optAt, List.getElem?_eq_getElem hj] using hje)⟩
private theorem findResXK_some_spec {n : Nat} (xk1 : Fin n) :
    ∀ (idx w : Nat) (gs : List (DStep n)), findResXK xk1 idx gs = some w →
      ∃ j < gs.length, w = idx + j ∧ ∃ iL iR c, gs[j]? = some (.res xk1 iL iR c) := by
  intro idx w gs; induction gs generalizing idx with
  | nil => simp [findResXK]
  | cons s gs ih =>
    intro h; cases s with
    | ax _ | wk _ _ =>
      obtain ⟨j, hj, rfl, iL, iR, c, hgj⟩ := ih (idx + 1) h; exact ⟨j + 1, by simp; omega, by omega, iL, iR, c, hgj⟩
    | res v iL iR c =>
      dsimp only [findResXK] at h; by_cases hv : v = xk1
      · subst hv; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
        exact ⟨0, by simp, by omega, iL, iR, c, rfl⟩
      · simp only [beq_false_of_ne hv, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨j, hj, rfl, iL', iR', c', hgj⟩ := ih (idx + 1) h
        exact ⟨j + 1, by simp; omega, by omega, iL', iR', c', hgj⟩
private theorem dStepsValid_mono_k {n : Nat} {π : VarOrder n} {cnf : CNF n} {k : Nat}
    (xk1 : Fin n) (hxk : (π.toFun xk1).val = k) (gs : List (DStep n))
    (hv : dStepsValid π cnf k [] gs = true) (hnone : findResXK xk1 0 gs = none) :
    dStepsValid π cnf (k + 1) [] gs = true := by
  have hna := (findResXK_none_iff xk1 0 gs).mp hnone
  have aux : ∀ (prev : List (Clause n)) (ss : List (DStep n)), prev.length + ss.length = gs.length →
      (∀ t (ht : t < ss.length), gs[prev.length + t]? = some (ss[t]'ht)) →
      dStepsValid π cnf k prev ss = true → dStepsValid π cnf (k + 1) prev ss = true := by
    intro prev ss hfl hsub hva; induction ss generalizing prev with
    | nil => rfl
    | cons s ss ih =>
      simp only [dStepsValid, Bool.and_eq_true] at hva ⊢; have hlt0 : prev.length < gs.length := by simp at hfl; omega
      have hs0 := Option.some.inj ((List.getElem?_eq_getElem hlt0).symm.trans (by simpa using hsub 0 (by simp)))
      refine ⟨?_, ih (prev ++ [s.clause]) (by simp at hfl ⊢; omega) (fun t _ => by
        have h1 := hsub (t + 1) (by simp; omega)
        rw [show prev.length + (t + 1) = (prev ++ [s.clause]).length + t by simp; omega] at h1
        simpa [List.getElem_cons_succ] using h1) hva.2⟩
      cases s with
      | ax _ | wk _ _ => exact hva.1
      | res v _ _ _ =>
        have hne := hna prev.length hlt0 v _ _ _ hs0
        have hne_val : (π.toFun v).val ≠ k := fun h =>
          hne (by simpa [π.left_inv] using congrArg π.invFun (Fin.ext (h.trans hxk.symm)))
        have hv1 := hva.1; simp only [dStepValid, Bool.and_eq_true, decide_eq_true_eq] at hv1 ⊢
        exact ⟨⟨⟨hv1.1.1.1, hv1.1.1.2⟩, by omega⟩, hv1.2⟩
  exact aux [] gs (by simp) (fun _ _ => by simp) hv
private theorem dStepValid_wk_extract {n : Nat} {π : VarOrder n} {cnf : CNF n} {k : Nat}
    {gs : List (DStep n)} (hv : dStepsValid π cnf k [] gs = true)
    {j p : Nat} {c : Clause n} (hj : j < gs.length) (hgs : gs[j]'hj = .wk p c) :
    p < j ∧ isTautology c = false ∧ c.Nodup ∧ ∀ l ∈ (gs.getD p (.ax [])).clause, l ∈ c := by
  have hpar := dStepsValid_parents_lt hv hj
  rw [List.getElem?_eq_getElem hj, hgs] at hpar; simp only [List.length_nil, Nat.zero_add] at hpar
  have hst := dStepsValid_step_prop hj hv; rw [hgs] at hst; dsimp [dStepValid, List.nil_append] at hst
  rw [List.getElem?_map, List.getElem?_take_of_lt hpar,
    List.getElem?_eq_getElem (Nat.lt_trans hpar hj), Option.map_some] at hst
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true, memBool_iff_mpr] at hst
  exact ⟨hpar, hst.1.1, hst.1.2, fun l hl => by
    rw [getD_eq_getElem_of_lt gs (Nat.lt_trans hpar hj)] at hl; exact hst.2 l hl⟩
private theorem dStepValid_res_extract {n : Nat} {π : VarOrder n} {cnf : CNF n} {k : Nat}
    {gs : List (DStep n)} (hv : dStepsValid π cnf k [] gs = true)
    {j iL iR : Nat} {v : Fin n} {c : Clause n} (hj : j < gs.length) (hgs : gs[j]'hj = .res v iL iR c) :
    iL < j ∧ iR < j ∧ isTautology c = false ∧ c.Nodup ∧ k ≤ (π.toFun v).val ∧
    exactResValid (gs.getD iL (.ax [])).clause (gs.getD iR (.ax [])).clause v c = true ∧
    (clausePiSmall π (π.toFun v).val ((gs.getD iL (.ax [])).clause.filter (fun lt => decide (lt ≠ ⟨v, true⟩))) = true ∨
     clausePiSmall π (π.toFun v).val
       ((gs.getD iR (.ax [])).clause.filter (fun lt => decide (lt ≠ ⟨v, false⟩))) = true) ∧
    isTautology (gs.getD iL (.ax [])).clause = false ∧ isTautology (gs.getD iR (.ax [])).clause = false := by
  have hpar := dStepsValid_parents_lt hv hj
  rw [List.getElem?_eq_getElem hj, hgs] at hpar; simp only [List.length_nil, Nat.zero_add] at hpar
  have hst := dStepsValid_step_prop hj hv; rw [hgs] at hst; dsimp [dStepValid, List.nil_append] at hst
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_take_of_lt hpar.1, List.getElem?_take_of_lt hpar.2,
    List.getElem?_eq_getElem (Nat.lt_trans hpar.1 hj), List.getElem?_eq_getElem (Nat.lt_trans hpar.2 hj)] at hst
  simp only [Option.map_some, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hst
  have hiL_c := congrArg DStep.clause (getD_eq_getElem_of_lt gs (d := .ax []) (Nat.lt_trans hpar.1 hj))
  have hiR_c := congrArg DStep.clause (getD_eq_getElem_of_lt gs (d := .ax []) (Nat.lt_trans hpar.2 hj))
  exact ⟨hpar.1, hpar.2, hst.1.1.1, hst.1.1.2, hst.1.2, by rw [hiL_c, hiR_c]; exact hst.2.1,
    by rw [hiL_c, hiR_c]; exact Bool.or_eq_true _ _ |>.mp hst.2.2,
    by rw [hiL_c]; exact (dStepsValid_clause_props hv (Nat.lt_trans hpar.1 hj)).1,
    by rw [hiR_c]; exact (dStepsValid_clause_props hv (Nat.lt_trans hpar.2 hj)).1⟩
private theorem dStepValid_wk_transfer {n : Nat} (π : VarOrder n) (cnf : CNF n) (k : Nat)
    {accG : List (DStep n)} {p : Nat} {c : Clause n} (hp : p < accG.length)
    (hnt : isTautology c = false) (hnd : c.Nodup) (hsub : ∀ l ∈ (accG.getD p (.ax [])).clause, l ∈ c) :
    dStepValid π cnf k (accG.map DStep.clause) (.wk p c) = true := by
  dsimp only [dStepValid]
  rw [List.getElem?_map, List.getElem?_eq_getElem hp, Option.map_some, ← getD_eq_getElem_of_lt accG hp]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true, memBool_iff_mpr]
  exact ⟨⟨hnt, hnd⟩, hsub⟩
private theorem dStepValid_res_transfer {n : Nat} (π : VarOrder n) (cnf : CNF n) (k : Nat)
    {accG : List (DStep n)} {v : Fin n} {iL iR : Nat} {c : Clause n}
    (hL : iL < accG.length) (hR : iR < accG.length) (hnt : isTautology c = false) (hnd : c.Nodup)
    (hkv : k ≤ (π.toFun v).val)
    (hex : exactResValid (accG.getD iL (.ax [])).clause (accG.getD iR (.ax [])).clause v c = true)
    (hho : (clausePiSmall π (π.toFun v).val
        ((accG.getD iL (.ax [])).clause.filter (fun lt => decide (lt ≠ ⟨v, true⟩))) || clausePiSmall π (π.toFun v).val
        ((accG.getD iR (.ax [])).clause.filter (fun lt => decide (lt ≠ ⟨v, false⟩)))) = true) :
    dStepValid π cnf k (accG.map DStep.clause) (.res v iL iR c) = true := by
  dsimp only [dStepValid]
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hL, List.getElem?_eq_getElem hR,
    Option.map_some, Option.map_some, ← getD_eq_getElem_of_lt accG hL, ← getD_eq_getElem_of_lt accG hR]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]; exact ⟨⟨⟨hnt, hnd⟩, hkv⟩, hex, hho⟩
private def stepReachBool {n : Nat} (w j : Nat) (acc : List Bool) (s : DStep n) : Bool :=
  if j == w then true else match s with
  | .ax _ => false | .wk p _ => acc.getD p false | .res _ iL iR _ => acc.getD iL false || acc.getD iR false
private theorem computeReachAux_step_cons {n : Nat} (w j : Nat) (acc : List Bool) (s : DStep n) (ss : List (DStep n)) :
    computeReachAux w j acc (s :: ss) = computeReachAux w (j + 1) (acc ++ [stepReachBool w j acc s]) ss := rfl
private theorem computeReachAux_props {n : Nat} {π : VarOrder n} {cnf : CNF n} {k : Nat}
    (w : Nat) (B : Clause n) (hBk : clausePiSmall π k B = true) (gs : List (DStep n))
    (hv : dStepsValid π cnf k [] gs = true) (hw : w < gs.length) (hBw : ∀ lt ∈ B, lt ∈ (gs[w]'hw).clause) :
    let inA := computeReachAux w 0 [] gs; inA.length = gs.length ∧ inA[w]? = some true ∧ ∀ j (hj : j < gs.length),
      (inA[j]? = some true → ∀ lt ∈ B, lt ∈ (gs[j]'hj).clause) ∧ (inA[j]? = some false → j ≠ w ∧ match gs[j]'hj with
        | .ax _ => True
        | .wk p _ => inA[p]? = some false
        | .res _ iL iR _ => inA[iL]? = some false ∧ inA[iR]? = some false) := by
  have hgen : ∀ (ss : List (DStep n)) (acc : List Bool), acc.length + ss.length = gs.length →
      (∀ t (ht : t < ss.length), gs[acc.length + t]? = some (ss[t]'ht)) →
      (∀ j (hj : j < acc.length) (hjg : j < gs.length),
        (acc[j]? = some true → ∀ lt ∈ B, lt ∈ (gs[j]'hjg).clause) ∧ (acc[j]? = some false → j ≠ w ∧
          match gs[j]'hjg with
          | .ax _ => True
          | .wk p _ => acc[p]? = some false
          | .res _ iL iR _ => acc[iL]? = some false ∧ acc[iR]? = some false)) →
      (w < acc.length → acc[w]? = some true) → let out := computeReachAux w acc.length acc ss
      out.length = gs.length ∧ out[w]? = some true ∧ ∀ j (hj : j < gs.length),
        (out[j]? = some true → ∀ lt ∈ B, lt ∈ (gs[j]'hj).clause) ∧ (out[j]? = some false → j ≠ w ∧
          match gs[j]'hj with
          | .ax _ => True
          | .wk p _ => out[p]? = some false
          | .res _ iL iR _ => out[iL]? = some false ∧ out[iR]? = some false) := by
    intro ss; induction ss with
    | nil => intro acc hfl _ hinv hwa; simp only [computeReachAux, List.length_nil, Nat.add_zero] at hfl ⊢
             exact ⟨hfl, hwa (hfl ▸ hw), fun j hj => hinv j (hfl ▸ hj) hj⟩
    | cons s ss ih =>
      intro acc hfl hsub hinv hwa; have hjlt : acc.length < gs.length := by simp at hfl; omega
      have hs_eq : gs[acc.length]'hjlt = s := Option.some.inj ((List.getElem?_eq_getElem hjlt).symm.trans
        (by have h0 := hsub 0 (by simp); simp only [Nat.add_zero, List.getElem_cons_zero] at h0; exact h0))
      let b := stepReachBool w acc.length acc s
      have hb_spec : (b = true → ∀ lt ∈ B, lt ∈ s.clause) ∧ (b = false → acc.length ≠ w ∧
          (∀ p c, s = .wk p c → p < acc.length ∧ acc[p]? = some false) ∧ (∀ v iL iR c, s = .res v iL iR c →
            iL < acc.length ∧ iR < acc.length ∧ acc[iL]? = some false ∧ acc[iR]? = some false)) := by
        by_cases heqw : acc.length = w
        · have hbt : b = true := by simp [b, stepReachBool, heqw]
          exact ⟨fun _ => by subst heqw; rw [← hs_eq]; exact hBw, fun hf => absurd hbt (by simp [hf])⟩
        · have hbne := beq_false_of_ne heqw
          refine ⟨fun ht => ?_, fun hf => ⟨heqw, fun p c heqs => ?_, fun v iL iR c heqs => ?_⟩⟩
          · cases hs_s : s with
            | ax _ => simp [b, stepReachBool, hbne, hs_s] at ht
            | wk p c =>
              obtain ⟨hp, _, _, hsub'⟩ := dStepValid_wk_extract hv hjlt (hs_eq.trans hs_s)
              have hpt : p < acc.length ∧ acc[p]? = some true :=
                ⟨hp, by rw [List.getElem?_eq_getElem hp, ← getD_eq_getElem_of_lt acc hp]
                        simpa [b, stepReachBool, hbne, hs_s] using ht⟩
              intro lt hlB; apply hsub' lt; rw [getD_eq_getElem_of_lt gs (Nat.lt_trans hp hjlt)]
              exact (hinv p hp (Nat.lt_trans hp hjlt)).1 hpt.2 lt hlB
            | res v iL iR c =>
              obtain ⟨hiL, hiR, _, _, hk_v, hex, _, _⟩ := dStepValid_res_extract hv hjlt (hs_eq.trans hs_s)
              have hbf : b = (acc.getD iL false || acc.getD iR false) := by simp [b, stepReachBool, hbne, hs_s]
              rw [hbf, getD_eq_getElem_of_lt acc hiL, getD_eq_getElem_of_lt acc hiR, Bool.or_eq_true] at ht
              have side (idx : Nat) (hidx : idx < acc.length) (hacc : acc[idx]? = some true) :
                  ∀ lt ∈ B, lt ∈ (gs.getD idx (.ax [])).clause := fun lt hl => by
                rw [getD_eq_getElem_of_lt gs (Nat.lt_trans hidx hjlt)]
                exact (hinv idx hidx (Nat.lt_trans hidx hjlt)).1 hacc lt hl
              intro lt hlB; have hltv := Nat.lt_of_lt_of_le (clausePiSmall_iff.mp hBk lt hlB) hk_v
              exact (ht.elim (fun hL => Or.inl (side iL hiL (by rw [List.getElem?_eq_getElem hiL, hL]) lt hlB))
                (fun hR => Or.inr (side iR hiR (by rw [List.getElem?_eq_getElem hiR, hR]) lt hlB))).elim
                (fun hL => (exactResValid_mem_iff hex lt).mpr
                  (Or.inl ⟨fun h => by rw [h] at hltv; exact Nat.lt_irrefl _ hltv, hL⟩))
                (fun hR => (exactResValid_mem_iff hex lt).mpr
                  (Or.inr ⟨fun h => by rw [h] at hltv; exact Nat.lt_irrefl _ hltv, hR⟩))
          · have hp := (dStepValid_wk_extract hv hjlt (hs_eq.trans heqs)).1
            have hbf : b = acc.getD p false := by simp [b, stepReachBool, hbne, heqs]
            exact ⟨hp, by rw [List.getElem?_eq_getElem hp, ← getD_eq_getElem_of_lt acc hp, ← hbf, hf]⟩
          · obtain ⟨hiL, hiR, _⟩ := dStepValid_res_extract hv hjlt (hs_eq.trans heqs)
            have hbf : b = (acc.getD iL false || acc.getD iR false) := by simp [b, stepReachBool, hbne, heqs]
            rw [hbf, getD_eq_getElem_of_lt acc hiL, getD_eq_getElem_of_lt acc hiR, Bool.or_eq_false_iff] at hf
            exact ⟨hiL, hiR, by rw [List.getElem?_eq_getElem hiL, hf.1], by rw [List.getElem?_eq_getElem hiR, hf.2]⟩
      have hrec := ih (acc ++ [b]) (by simp at hfl ⊢; omega) (fun t ht => by
        have h1 := hsub (t + 1) (by simp; omega)
        rw [show acc.length + (t + 1) = (acc ++ [b]).length + t by simp; omega] at h1
        simpa [List.getElem_cons_succ] using h1)
        (fun j hj hjg => by
          simp only [List.length_append, List.length_singleton] at hj; by_cases hlt : j < acc.length
          · rw [List.getElem?_append_left hlt]; obtain ⟨hT, hF⟩ := hinv j hlt hjg; refine ⟨hT, fun hf => ?_⟩
            obtain ⟨hnw, hm⟩ := hF hf; refine ⟨hnw, ?_⟩; cases hgj : gs[j]'hjg with
            | ax _ => trivial
            | wk p _ => have hp := (dStepValid_wk_extract hv hjg hgj).1; rw [hgj] at hm; dsimp at hm ⊢
                        rw [List.getElem?_append_left (by omega)]; exact hm
            | res _ iL iR _ =>
              obtain ⟨hiL, hiR, _⟩ := dStepValid_res_extract hv hjg hgj; rw [hgj] at hm; dsimp at hm ⊢
              exact ⟨by rw [List.getElem?_append_left (by omega)]; exact hm.1,
                by rw [List.getElem?_append_left (by omega)]; exact hm.2⟩
          · obtain rfl : j = acc.length := by omega
            rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
            refine ⟨fun h => by rw [Option.some.inj h] at hb_spec; rw [hs_eq]; exact hb_spec.1 rfl, fun h => ?_⟩
            rw [Option.some.inj h] at hb_spec; have hf2 := hb_spec.2 rfl; refine ⟨hf2.1, ?_⟩
            cases hgs_s : gs[acc.length]'hjg with
            | ax _ => trivial
            | wk p c => obtain ⟨hp, hpf⟩ := hf2.2.1 p c (hs_eq.symm.trans hgs_s); dsimp
                        rw [List.getElem?_append_left hp]; exact hpf
            | res v iL iR c =>
              obtain ⟨hL, hR, hLf, hRf⟩ := hf2.2.2 v iL iR c (hs_eq.symm.trans hgs_s); dsimp
              exact ⟨by rw [List.getElem?_append_left hL]; exact hLf,
                by rw [List.getElem?_append_left hR]; exact hRf⟩)
        (fun hw' => by
          simp only [List.length_append, List.length_singleton] at hw'; by_cases hlt : w < acc.length
          · rw [List.getElem?_append_left hlt]; exact hwa hlt
          · obtain rfl : w = acc.length := by omega
            rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
            exact congrArg some (by simp [b, stepReachBool]))
      rw [computeReachAux_step_cons]; dsimp [b] at hrec; simpa [List.length_append, List.length_singleton] using hrec
  exact hgen gs [] (Nat.zero_add _) (fun _ _ => by simp) (fun _ h _ => by cases h) (fun h => by cases h)
private theorem computeReachAux_lt_false {n : Nat} (w : Nat) : ∀ (gs : List (DStep n)) (acc : List Bool) (j : Nat),
      (∀ i < acc.length, i < w → acc[i]? = some false) → (∀ i < gs.length, match gs[i]? with
        | some (.wk p _) => p < acc.length + i
        | some (.res _ iL iR _) => iL < acc.length + i ∧ iR < acc.length + i | _ => True) →
      j < w → j < acc.length + gs.length → optAt (computeReachAux w acc.length acc gs) j = some false
  | [], acc, j, hlt, _, hjw, hjlen => by simp only [List.length_nil, Nat.add_zero] at hjlen; exact hlt j hjlen hjw
  | s :: ss, acc, j, hlt, hpar, hjw, hjlen => by
    let b := stepReachBool w acc.length acc s
    have hrec := computeReachAux_lt_false w ss (acc ++ [b]) j (fun i hi hiw => by
      simp only [List.length_append, List.length_singleton] at hi; by_cases hil : i < acc.length
      · rw [List.getElem?_append_left hil]; exact hlt i hil hiw
      · obtain rfl : i = acc.length := by omega
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
        dsimp only [b, stepReachBool]; rw [beq_false_of_ne (by omega)]
        have hp0 := hpar 0 (by simp); rw [List.getElem?_cons_zero] at hp0; cases hs : s with
        | ax _ => rfl
        | wk p _ => rw [hs] at hp0; dsimp; rw [List.getD_eq_getElem?_getD, hlt p hp0 (by omega)]; rfl
        | res _ iL iR _ => rw [hs] at hp0; dsimp; rw [List.getD_eq_getElem?_getD,
            List.getD_eq_getElem?_getD, hlt iL hp0.1 (by omega), hlt iR hp0.2 (by omega)]; rfl)
      (fun i _ => by simpa [List.getElem?_cons_succ, List.length_append, List.length_singleton,
        Nat.add_assoc, Nat.add_comm 1 i] using hpar (i + 1) (by simp; omega)) hjw (by simp at hjlen ⊢; omega)
    rw [computeReachAux_step_cons]; dsimp [b, optAt] at hrec ⊢
    simpa [List.length_append, List.length_singleton] using hrec
private theorem dStepsValid_snoc {n : Nat} {π : VarOrder n} {cnf : CNF n} {k : Nat}
    {gs : List (DStep n)} {s : DStep n} (hv : dStepsValid π cnf k [] gs = true)
    (hs : dStepValid π cnf k (gs.map DStep.clause) s = true) : dStepsValid π cnf k [] (gs ++ [s]) = true := by
  rw [dStepsValid_append, hv, Bool.true_and, List.nil_append]; simp [dStepsValid, hs]
private theorem nodup_append_singleton {α : Type} {xs : List α} {x : α}
    (hnd : xs.Nodup) (hnin : x ∉ xs) : (xs ++ [x]).Nodup :=
  List.nodup_append.mpr ⟨hnd, List.nodup_singleton x, fun _ ha _ hb he => hnin ((List.mem_singleton.mp hb ▸ he) ▸ ha)⟩
private theorem isTautology_append_singleton {n : Nat} {c : Clause n} {l : Lit n}
    (hnt : isTautology c = false) (hneg : litNeg l ∉ c) : isTautology (c ++ [l]) = false := by
  refine isTautology_false_iff.mpr fun a ha1 ha2 => ?_; rcases List.mem_append.mp ha1 with h1 | h1
  · exact (List.mem_append.mp ha2).elim (isTautology_false_iff.mp hnt a h1)
      fun h2 => hneg (((litNeg_litNeg a).symm.trans (congrArg litNeg (List.mem_singleton.mp h2))) ▸ h1)
  · rw [List.mem_singleton.mp h1] at ha2; exact (List.mem_append.mp ha2).elim hneg fun h2 => by
      have h2e := List.mem_singleton.mp h2; rcases l with ⟨v, (_ | _)⟩ <;> simp [litNeg] at h2e
private theorem exactResValid_no_pos {n : Nat} {cL cR c : Clause n} {v : Fin n}
    (hex : exactResValid cL cR v c = true) (hntR : isTautology cR = false) : ⟨v, true⟩ ∉ c := fun hm =>
  ((exactResValid_mem_iff hex ⟨v, true⟩).mp hm).elim (·.1 rfl)
    fun h => isTautology_false_iff.mp hntR ⟨v, true⟩ h.2 (exactResValid_pivots hex).2
private theorem exactResValid_no_neg {n : Nat} {cL cR c : Clause n} {v : Fin n}
    (hex : exactResValid cL cR v c = true) (hntL : isTautology cL = false) : ⟨v, false⟩ ∉ c := fun hm =>
  ((exactResValid_mem_iff hex ⟨v, false⟩).mp hm).elim
    (fun h => isTautology_false_iff.mp hntL ⟨v, true⟩ (exactResValid_pivots hex).1 h.2) (·.1 rfl)
private theorem exactResValid_add_lit {n : Nat} {cL0 cR0 cL cR c0 cNew : Clause n} {v : Fin n}
    (hex : exactResValid cL0 cR0 v c0 = true) (hsubL : ∀ l ∈ cL0, l ∈ cL) (hsubR : ∀ l ∈ cR0, l ∈ cR)
    (hresL : ∀ l ∈ cL, l = ⟨v, true⟩ ∨ l ∈ cNew) (hresR : ∀ l ∈ cR, l = ⟨v, false⟩ ∨ l ∈ cNew)
    (hmemNew : ∀ l ∈ cNew, (l ≠ ⟨v, true⟩ ∧ l ∈ cL) ∨ (l ≠ ⟨v, false⟩ ∧ l ∈ cR)) :
    exactResValid cL cR v cNew = true := by
  have hp := exactResValid_pivots hex; simp only [exactResValid, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, Bool.or_eq_true, ne_eq]; exact ⟨⟨⟨⟨hsubL _ hp.1, hsubR _ hp.2⟩, hresL⟩, hresR⟩, hmemNew⟩
private theorem dStepValid_res_add_lit {n : Nat} {π : VarOrder n} {k : Nat}
    {xk1 y : Fin n} {c0 cNew cL0 cR0 cL cR : Clause n} {litAdd : Lit n}
    (hxk : (π.toFun xk1).val = k) (hyne : y ≠ xk1) (hlvar : litAdd.var = xk1) (hk_le : k ≤ (π.toFun y).val)
    (hex : exactResValid cL0 cR0 y c0 = true)
    (hho : clausePiSmall π (π.toFun y).val (cL0.filter (fun lt => decide (lt ≠ ⟨y, true⟩))) = true ∨
      clausePiSmall π (π.toFun y).val (cR0.filter (fun lt => decide (lt ≠ ⟨y, false⟩))) = true)
    (hcL : cL = cL0 ∨ cL = cL0 ++ [litAdd]) (hcR : cR = cR0 ∨ cR = cR0 ++ [litAdd])
    (hcNew : (cNew = c0 ∧ litAdd ∈ c0) ∨ (cNew = c0 ++ [litAdd] ∧ (litAdd ∈ cL ∨ litAdd ∈ cR))) :
    exactResValid cL cR y cNew = true ∧
    (clausePiSmall π (π.toFun y).val (cL.filter (fun lt => decide (lt ≠ ⟨y, true⟩))) ||
     clausePiSmall π (π.toFun y).val (cR.filter (fun lt => decide (lt ≠ ⟨y, false⟩)))) = true := by
  have hy_ne_val : (π.toFun y).val ≠ k := fun he => hyne
    ((π.left_inv y).symm.trans ((congrArg π.invFun (Fin.ext (he.trans hxk.symm))).trans (π.left_inv xk1)))
  have hk_lt_y : k < (π.toFun y).val := (by omega)
  have hneA1 : litAdd ≠ ⟨y, true⟩ := fun h => hyne (by rw [← hlvar, h])
  have hneA2 : litAdd ≠ ⟨y, false⟩ := fun h => hyne (by rw [← hlvar, h])
  have hsubL : ∀ l ∈ cL0, l ∈ cL := fun l hl => hcL.elim (· ▸ hl) (· ▸ List.mem_append_left _ hl)
  have hsubR : ∀ l ∈ cR0, l ∈ cR := fun l hl => hcR.elim (· ▸ hl) (· ▸ List.mem_append_left _ hl)
  have hside : ∀ {c0_s c_s : Clause n} {pLit : Lit n}, (c_s = c0_s ∨ c_s = c0_s ++ [litAdd]) →
      (∀ l ∈ c0_s, l ≠ pLit → l ∈ c0) → ∀ l ∈ c_s, l = pLit ∨ l ∈ cNew := by
    intro c0_s c_s pLit hcs hmem l hl
    have h0 : l ∈ c0_s ∨ l = litAdd := by
      rcases hcs with he | he <;> rw [he] at hl <;>
        [exact Or.inl hl; exact (List.mem_append.mp hl).elim Or.inl (fun h2 => Or.inr (List.mem_singleton.mp h2))]
    rcases h0 with h1 | rfl
    · by_cases hv : l = pLit; · exact Or.inl hv
      · exact Or.inr (hcNew.elim (fun h => h.1 ▸ hmem l h1 hv) fun h => h.1 ▸ List.mem_append_left _ (hmem l h1 hv))
    · exact Or.inr (hcNew.elim (fun h => h.1 ▸ h.2) fun h => h.1 ▸ List.mem_append_right _ List.mem_cons_self)
  have hmemNew : ∀ l ∈ cNew, (l ≠ ⟨y, true⟩ ∧ l ∈ cL) ∨ (l ≠ ⟨y, false⟩ ∧ l ∈ cR) := fun l hl => by
    rcases hcNew with ⟨he, _⟩ | ⟨he, hmem⟩ <;> rw [he] at hl
    · exact ((exactResValid_mem_iff hex l).mp hl).elim (fun h => Or.inl ⟨h.1, hsubL l h.2⟩)
        fun h => Or.inr ⟨h.1, hsubR l h.2⟩
    · rcases List.mem_append.mp hl with h1 | h2
      · exact ((exactResValid_mem_iff hex l).mp h1).elim (fun h => Or.inl ⟨h.1, hsubL l h.2⟩)
          fun h => Or.inr ⟨h.1, hsubR l h.2⟩
      · rw [List.mem_singleton.mp h2]; exact hmem.elim (fun ha => Or.inl ⟨hneA1, ha⟩) fun ha => Or.inr ⟨hneA2, ha⟩
  refine ⟨exactResValid_add_lit hex hsubL hsubR
    (hside hcL fun l hl hne => (exactResValid_mem_iff hex l).mpr (Or.inl ⟨hne, hl⟩))
    (hside hcR fun l hl hne => (exactResValid_mem_iff hex l).mpr (Or.inr ⟨hne, hl⟩)) hmemNew, ?_⟩
  simp only [Bool.or_eq_true, clausePiSmall_iff, List.mem_filter, decide_eq_true_eq, and_imp] at hho ⊢
  have hsm_side : ∀ {c0_s c_s : Clause n} {pLit : Lit n}, (c_s = c0_s ∨ c_s = c0_s ++ [litAdd]) →
      (∀ lt ∈ c0_s, lt ≠ pLit → (π.toFun lt.var).val < (π.toFun y).val) →
      ∀ lt ∈ c_s, lt ≠ pLit → (π.toFun lt.var).val < (π.toFun y).val := fun hcs hs lt hl hne => by
    rcases hcs with he | he <;> rw [he] at hl; · exact hs lt hl hne
    · exact (List.mem_append.mp hl).elim (fun h1 => hs lt h1 hne)
        fun h2 => by rw [List.mem_singleton.mp h2, hlvar, hxk]; exact hk_lt_y
  exact hho.elim (fun hL => Or.inl (hsm_side hcL hL)) (fun hR => Or.inr (hsm_side hcR hR))
private theorem countResXK_append {n : Nat} (xk1 : Fin n) (s₁ s₂ : List (DStep n)) :
    countResXK xk1 (s₁ ++ s₂) = countResXK xk1 s₁ + countResXK xk1 s₂ := by
  induction s₁ with
  | nil => simp [countResXK]
  | cons s ss ih =>
    cases s with
    | ax _ | wk _ _ => simp [countResXK, ih]
    | res v _ _ _ => simp only [List.cons_append, countResXK, ih]; omega
private def DiffSomeProp {n : Nat} (π : VarOrder n) (k : Nat) (xk1 : Fin n)
    (orig gs : List (DStep n)) (diff : List (Option (Nat × Lit n)))
    (j wP : Nat) (litAdd : Lit n) (newCl : Clause n) : Prop := wP < j ∧ diff[wP]? = some none ∧ litAdd.var = xk1 ∧
  litNeg litAdd ∈ (gs.getD wP (.ax [])).clause ∧
  clausePiSmall π k ((gs.getD wP (.ax [])).clause.filter (fun lt => decide (lt ≠ litNeg litAdd))) = true ∧
  (∀ l ∈ (gs.getD wP (.ax [])).clause, l = litNeg litAdd ∨ l ∈ (orig.getD j (.ax [])).clause) ∧
  newCl = (orig.getD j (.ax [])).clause ++ [litAdd] ∧
  litAdd ∉ (orig.getD j (.ax [])).clause ∧ litNeg litAdd ∉ (orig.getD j (.ax [])).clause
private def DiffOptProp {n : Nat} (π : VarOrder n) (k : Nat) (xk1 : Fin n)
    (orig gs : List (DStep n)) (diff : List (Option (Nat × Lit n)))
    (j : Nat) (newCl : Clause n) : Option (Nat × Lit n) → Prop
  | none => newCl = (orig.getD j (.ax [])).clause
  | some (wP, litAdd) => DiffSomeProp π k xk1 orig gs diff j wP litAdd newCl
private structure StageGraphInv {n : Nat} (π : VarOrder n) (cnf : CNF n) (k : Nat)
    (xk1 : Fin n) (orig gs : List (DStep n)) (diff : List (Option (Nat × Lit n))) : Prop where
  hgs_len : gs.length = orig.length
  hdiff_len : diff.length = orig.length
  hval : dStepsValid π cnf k [] gs = true
  hres_none : ∀ j < orig.length, ∀ v iL iR c,
    gs[j]? = some (.res v iL iR c) → v = xk1 → diff[iL]? = some none ∧ diff[iR]? = some none
  hdiff : ∀ j < orig.length, match diff[j]? with
    | some d => DiffOptProp π k xk1 orig gs diff j (gs.getD j (.ax [])).clause d
    | none => False
private structure ElimRoundCtx {n : Nat} (π : VarOrder n) (cnf : CNF n) (k : Nat) (xk1 : Fin n)
    (orig gs : List (DStep n)) (diff : List (Option (Nat × Lit n)))
    (w wKeep wAdd : Nat) (litKeep litAdd : Lit n) (inA : List Bool) (B : Clause n) : Prop where
  hxk : (π.toFun xk1).val = k
  hinv : StageGraphInv π cnf k xk1 orig gs diff
  hw_lt : w < orig.length
  hw_gs : w < gs.length
  hwK : wKeep < w
  hwA : wAdd < w
  hlvar : litAdd.var = xk1
  hnegK : litNeg litAdd = litKeep
  hnegA : litAdd = litNeg litKeep
  hlitA_cases : litAdd = ⟨xk1, true⟩ ∨ litAdd = ⟨xk1, false⟩
  hlitK_cases : litKeep = ⟨xk1, true⟩ ∨ litKeep = ⟨xk1, false⟩
  hvar_cases : ∀ l : Lit n, l.var = xk1 → l = litKeep ∨ l = litAdd
  hB_eq : B = (gs.getD wKeep (.ax [])).clause.filter (fun lt => decide (lt ≠ litKeep))
  hB_or : ∀ l ∈ (gs.getD wKeep (.ax [])).clause, l = litKeep ∨ l ∈ B
  hsmK : clausePiSmall π k B = true
  hlK_mem : litKeep ∈ (gs.getD wKeep (.ax [])).clause
  hdiffK : diff[wKeep]? = some none
  hw_is_res : ∃ iL iR c, gs[w]? = some (.res xk1 iL iR c)
  hreach_len : inA.length = gs.length
  hreach_true : ∀ j (hj : j < gs.length), inA[j]? = some true → ∀ lt ∈ B, lt ∈ (gs[j]'hj).clause
  hreach_false : ∀ j (hj : j < gs.length), inA[j]? = some false → j ≠ w ∧ match gs[j]'hj with
    | .ax _ => True
    | .wk p _ => inA[p]? = some false
    | .res _ iL iR _ => inA[iL]? = some false ∧ inA[iR]? = some false
  hlt_inA : ∀ i < w, inA[i]? = some false
  hcw_nin : litAdd ∉ (gs.getD w (.ax [])).clause ∧ litKeep ∉ (gs.getD w (.ax [])).clause
  hcw_orig : (gs.getD w (.ax [])).clause = (orig.getD w (.ax [])).clause
  hw_resolve : ∀ lt, lt ∈ (gs.getD w (.ax [])).clause ↔ (lt ≠ litKeep ∧ lt ∈ (gs.getD wKeep (.ax [])).clause) ∨
    (lt ≠ litAdd ∧ lt ∈ (gs.getD wAdd (.ax [])).clause)
private structure ElimAccInv {n : Nat} {π : VarOrder n} {cnf : CNF n} {k : Nat} {xk1 : Fin n}
    {orig gs : List (DStep n)} {diff : List (Option (Nat × Lit n))}
    {w wKeep wAdd : Nat} {litKeep litAdd : Lit n} {inA : List Bool} {B : Clause n}
    (C : ElimRoundCtx π cnf k xk1 orig gs diff w wKeep wAdd litKeep litAdd inA B)
    (gsSuf : List (DStep n)) (dsSuf : List (Option (Nat × Lit n)))
    (accG : List (DStep n)) (accD : List (Option (Nat × Lit n))) : Prop where
  hlen : accG.length = accD.length
  hsum : accG.length + gsSuf.length = orig.length
  hds : dsSuf.length = gsSuf.length
  hsubG : ∀ t (ht : t < gsSuf.length), gs[accG.length + t]? = some (gsSuf[t]'ht)
  hsubD : ∀ t (ht : t < dsSuf.length), diff[accG.length + t]? = some (dsSuf[t]'ht)
  hva : dStepsValid π cnf k [] accG = true
  hrn : ∀ i < accG.length, ∀ v iL iR c, accG[i]? = some (.res v iL iR c) → v = xk1 →
    accD[i]? = some none ∧ accD[iL]? = some none ∧ accD[iR]? = some none
  hcl : ∀ i < accG.length, (accG.getD i (.ax [])).clause = (gs.getD i (.ax [])).clause ∨
    (accG.getD i (.ax [])).clause = (gs.getD i (.ax [])).clause ++ [litAdd]
  hinA : ∀ i < accG.length,
    (inA[i]? = some false → accG[i]? = gs[i]? ∧ accD[i]? = diff[i]?) ∧
    (inA[i]? = some true → (∀ v iL iR c, accG[i]? = some (.res v iL iR c) → v ≠ xk1) ∧
      (litKeep ∈ (gs.getD i (.ax [])).clause ∨ litAdd ∈ (gs.getD i (.ax [])).clause →
        (accG.getD i (.ax [])).clause = (gs.getD i (.ax [])).clause ∧ accD[i]? = diff[i]?))
  hda : ∀ i < accG.length, match accD[i]? with
    | some d => DiffOptProp π k xk1 orig accG accD i (accG.getD i (.ax [])).clause d
    | none => False
private theorem elim_cl_unch {n} {accG gs : List (DStep n)} {p} (h : accG[p]? = gs[p]?) :
    (accG.getD p (.ax [])).clause = (gs.getD p (.ax [])).clause := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, h]
private theorem elim_wP_unch {n : Nat} {π : VarOrder n} {cnf : CNF n} {k : Nat} {xk1 : Fin n}
    {orig gs : List (DStep n)} {diff : List (Option (Nat × Lit n))}
    {w wKeep wAdd : Nat} {litKeep litAdd : Lit n} {inA : List Bool} {B : Clause n}
    {C : ElimRoundCtx π cnf k xk1 orig gs diff w wKeep wAdd litKeep litAdd inA B}
    {gsSuf dsSuf accG accD} (I : ElimAccInv C gsSuf dsSuf accG accD) {wP : Nat} {litA : Lit n}
    (hwPj : wP < accG.length) (hdwP : diff[wP]? = some none) (hlAv : litA.var = xk1)
    (hlmem : litNeg litA ∈ (gs.getD wP (.ax [])).clause) :
    (accG.getD wP (.ax [])).clause = (gs.getD wP (.ax [])).clause ∧ accD[wP]? = some none := by
  have hinA_len : wP < inA.length := by rw [C.hreach_len, C.hinv.hgs_len]; have := I.hsum; omega
  cases hwa : inA[wP]? with
  | none => exact absurd ((List.getElem?_eq_none_iff).mp hwa) (by omega)
  | some b => cases b with
    | false => have h1 := (I.hinA wP hwPj).1 hwa; exact ⟨elim_cl_unch h1.1, h1.2 ▸ hdwP⟩
    | true =>
      have h1 := ((I.hinA wP hwPj).2 (by simpa using hwa)).2 ((C.hvar_cases _ (by simpa [litNeg] using hlAv)).elim
        (fun he => Or.inl (he ▸ hlmem)) (fun he => Or.inr (he ▸ hlmem))); exact ⟨h1.1, h1.2 ▸ hdwP⟩
private theorem elim_diffOpt_ext {n} {π : VarOrder n} {k} {xk1} {orig accG : List (DStep n)}
    {accD : List (Option (Nat × Lit n))} {i} {c} {d} (hd : DiffOptProp π k xk1 orig accG accD i c d)
    (hlen : accG.length = accD.length) (hi : i ≤ accG.length) {newS newD} :
    DiffOptProp π k xk1 orig (accG ++ [newS]) (accD ++ [newD]) i c d := by
  rcases d with _ | ⟨wP, litA⟩
  · exact hd
  · dsimp only [DiffOptProp, DiffSomeProp] at hd ⊢; have hwP : wP < accG.length := Nat.lt_of_lt_of_le hd.1 hi
    rw [List.getElem?_append_left (hlen ▸ hwP), getD_append_left' accG [newS] (.ax []) hwP]; exact hd
private theorem elim_head_gs {n π cnf k xk1 orig gs diff w wKeep wAdd litKeep litAdd inA B}
    {C : ElimRoundCtx π cnf k xk1 orig gs diff w wKeep wAdd litKeep litAdd inA B}
    {old : DStep n} {gsRem dsSuf accG accD} (I : ElimAccInv C (old :: gsRem) dsSuf accG accD) :
    gs[accG.length]? = some old := by
  have h0 := I.hsubG 0 (by simp); simp only [Nat.add_zero, List.getElem_cons_zero] at h0; exact h0
private theorem elim_head_diff {n π cnf k xk1 orig gs diff w wKeep wAdd litKeep litAdd inA B}
    {C : ElimRoundCtx π cnf k xk1 orig gs diff w wKeep wAdd litKeep litAdd inA B}
    {gsSuf : List (DStep n)} {dOld} {dsRem accG accD} (I : ElimAccInv C gsSuf (dOld :: dsRem) accG accD) :
    diff[accG.length]? = some dOld := by
  have h0 := I.hsubD 0 (by simp); simp only [Nat.add_zero, List.getElem_cons_zero] at h0; exact h0
private theorem elim_dOld_preserve {n π cnf k xk1 orig gs diff w wKeep wAdd litKeep litAdd inA B}
    {C : ElimRoundCtx π cnf k xk1 orig gs diff w wKeep wAdd litKeep litAdd inA B}
    {old : DStep n} {gsRem} {dOld} {dsRem accG accD} (I : ElimAccInv C (old :: gsRem) (dOld :: dsRem) accG accD) :
    DiffOptProp π k xk1 orig accG accD accG.length old.clause dOld := by
  have hj_lt : accG.length < orig.length := by have := I.hsum; simp at this; omega
  have hgs_j := elim_head_gs I; have hdiff_j := elim_head_diff I
  have hj_gs_cl : (gs.getD accG.length (.ax [])).clause = old.clause :=
    congrArg DStep.clause (getD_eq_of_getElem? hgs_j)
  have hdn := C.hinv.hdiff accG.length hj_lt; rw [hdiff_j] at hdn; cases hd0 : dOld with
  | none => rw [hd0] at hdn; rw [← hj_gs_cl]; exact hdn
  | some p0 =>
    rcases p0 with ⟨wP, litA⟩; rw [hd0] at hdn; dsimp only [DiffOptProp, DiffSomeProp] at hdn ⊢
    have hu := elim_wP_unch I hdn.1 hdn.2.1 hdn.2.2.1 hdn.2.2.2.1
    exact ⟨hdn.1, hu.2, hdn.2.2.1, hu.1 ▸ hdn.2.2.2.1, hu.1 ▸ hdn.2.2.2.2.1,
      hu.1 ▸ hdn.2.2.2.2.2.1, hj_gs_cl ▸ hdn.2.2.2.2.2.2.1, hdn.2.2.2.2.2.2.2⟩
private theorem elimRoundAux_mkStep {n π cnf k xk1 orig gs diff w wKeep wAdd litKeep litAdd inA B}
    (C : ElimRoundCtx π cnf k xk1 orig gs diff w wKeep wAdd litKeep litAdd inA B)
    {old : DStep n} {gsRem} {dOld} {dsRem accG accD} (I : ElimAccInv C (old :: gsRem) (dOld :: dsRem) accG accD)
    (newS newD) (hv_new : dStepValid π cnf k (accG.map DStep.clause) newS = true)
    (hrn_new : ∀ v iL iR c, newS = .res v iL iR c → v = xk1 →
      newD = none ∧ accD[iL]? = some none ∧ accD[iR]? = some none)
    (hcl_new : newS.clause = old.clause ∨ newS.clause = old.clause ++ [litAdd])
    (hf_new : inA[accG.length]? = some false → newS = old ∧ newD = dOld)
    (ht_new : inA[accG.length]? = some true → (∀ v iL iR c, newS = .res v iL iR c → v ≠ xk1) ∧
      (litKeep ∈ old.clause ∨ litAdd ∈ old.clause → newS.clause = old.clause ∧ newD = dOld))
    (hd_new : DiffOptProp π k xk1 orig accG accD accG.length newS.clause newD) :
    ElimAccInv C gsRem dsRem (accG ++ [newS]) (accD ++ [newD]) := by
  let j := accG.length; have hgs_j : gs[j]? = some old := elim_head_gs I; have hdiff_j := elim_head_diff I
  have hj_gs_cl : (gs.getD j (.ax [])).clause = old.clause := congrArg DStep.clause (getD_eq_of_getElem? hgs_j)
  have hva1 := dStepsValid_snoc I.hva hv_new
  exact {
    hlen := by simp [I.hlen], hsum := by have := I.hsum; simp at this ⊢; omega
    hds := by have := I.hds; simp at this ⊢; exact this
    hsubG := fun t _ => by
      have h1 := I.hsubG (t + 1) (by simp; omega)
      rw [show accG.length + (t + 1) = (accG ++ [newS]).length + t by simp; omega] at h1
      simpa [List.getElem_cons_succ] using h1
    hsubD := fun t _ => by
      have h1 := I.hsubD (t + 1) (by simp; omega)
      rw [show accG.length + (t + 1) = (accG ++ [newS]).length + t by simp; omega] at h1
      simpa [List.getElem_cons_succ] using h1
    hva := hva1
    hrn := fun i hi v iL iR c hgi hvx => by
      simp only [List.length_append, List.length_singleton] at hi; by_cases hil : i < j
      · rw [List.getElem?_append_left hil] at hgi; have hr0 := I.hrn i hil v iL iR c hgi hvx
        have hpi0 := dStepsValid_parents_lt I.hva hil; rw [hgi] at hpi0
        simp only [List.length_nil, Nat.zero_add] at hpi0
        rw [List.getElem?_append_left (I.hlen ▸ hil), List.getElem?_append_left (by rw [← I.hlen]; omega),
          List.getElem?_append_left (by rw [← I.hlen]; omega)]; exact hr0
      · obtain rfl : i = j := (by dsimp [j]; omega)
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hgi
        have hr0 := hrn_new v iL iR c hgi hvx; have hpi := dStepsValid_parents_lt hva1 (i := j) (by simp [j])
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, hgi] at hpi
        simp only [List.length_nil, Nat.zero_add] at hpi
        rw [List.getElem?_append_right (by rw [← I.hlen]), ← I.hlen, Nat.sub_self, List.getElem?_cons_zero,
          List.getElem?_append_left (by rw [← I.hlen]; exact hpi.1),
          List.getElem?_append_left (by rw [← I.hlen]; exact hpi.2)]; exact ⟨congrArg some hr0.1, hr0.2⟩
    hcl := fun i hi => by
      simp only [List.length_append, List.length_singleton] at hi; by_cases hil : i < j
      · rw [getD_append_left' accG [newS] (.ax []) hil]; exact I.hcl i hil
      · obtain rfl : i = j := (by dsimp [j]; omega); rw [getD_append_self, hj_gs_cl]; exact hcl_new
    hinA := fun i hi => by
      simp only [List.length_append, List.length_singleton] at hi; by_cases hil : i < j
      · rw [List.getElem?_append_left hil, List.getElem?_append_left (I.hlen ▸ hil),
          getD_append_left' accG [newS] (.ax []) hil]; exact I.hinA i hil
      · obtain rfl : i = j := (by dsimp [j]; omega)
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
          List.getElem?_append_right (by rw [← I.hlen]), ← I.hlen, Nat.sub_self, List.getElem?_cons_zero,
          getD_append_self, hj_gs_cl]
        refine ⟨fun hf => let ⟨e1, e2⟩ := hf_new hf; ⟨e1 ▸ hgs_j.symm, e2 ▸ hdiff_j.symm⟩,
          fun ht => let ⟨hnr, hlk⟩ := ht_new ht; ⟨fun v iL iR c hg => hnr v iL iR c (Option.some.inj hg),
            fun hor => ⟨(hlk hor).1, by rw [(hlk hor).2]; exact hdiff_j.symm⟩⟩⟩
    hda := fun i hi => by
      simp only [List.length_append, List.length_singleton] at hi; by_cases hil : i < j
      · rw [List.getElem?_append_left (I.hlen ▸ hil), getD_append_left' accG [newS] (.ax []) hil]
        have hd0 := I.hda i hil; cases hdi : accD[i]? with
        | none => rw [hdi] at hd0; cases hd0
        | some _ => rw [hdi] at hd0; exact elim_diffOpt_ext hd0 I.hlen (Nat.le_of_lt hil)
      · obtain rfl : i = j := (by dsimp [j]; omega)
        rw [List.getElem?_append_right (by rw [← I.hlen]), ← I.hlen, Nat.sub_self,
          List.getElem?_cons_zero, getD_append_self]
        exact elim_diffOpt_ext hd_new I.hlen (Nat.le_refl _) }
private theorem elim_step_pack {n π cnf k xk1 orig gs diff w wKeep wAdd litKeep litAdd inA B}
    (C : ElimRoundCtx π cnf k xk1 orig gs diff w wKeep wAdd litKeep litAdd inA B)
    {old : DStep n} {gsRem dOld dsRem accG accD} (I : ElimAccInv C (old :: gsRem) (dOld :: dsRem) accG accD)
    (hinA_true : inA[accG.length]? = some true) (hw_lt_j : w < accG.length)
    (newS newD) (hv_new : dStepValid π cnf k (accG.map DStep.clause) newS = true)
    (hrn_t : ∀ v iL iR c, newS = .res v iL iR c → v ≠ xk1)
    (hcl_new : newS.clause = old.clause ∨ newS.clause = old.clause ++ [litAdd])
    (ht_clk : litKeep ∈ old.clause ∨ litAdd ∈ old.clause → newS.clause = old.clause ∧ newD = dOld)
    (hd_new : DiffOptProp π k xk1 orig accG accD accG.length newS.clause newD)
    (hcnt : countResXK xk1 [newS] ≤ countResXK xk1 [old])
    (hrec : elimRoundAux π xk1 w wKeep wAdd litKeep litAdd inA accG.length (old :: gsRem) (dOld :: dsRem) accG accD =
      elimRoundAux π xk1 w wKeep wAdd litKeep litAdd inA
        (accG.length + 1) gsRem dsRem (accG ++ [newS]) (accD ++ [newD])) :
    ∃ newS newD, elimRoundAux π xk1 w wKeep wAdd litKeep litAdd inA accG.length (old :: gsRem) (dOld :: dsRem)
        accG accD = elimRoundAux π xk1 w wKeep wAdd litKeep litAdd inA
        (accG.length + 1) gsRem dsRem (accG ++ [newS]) (accD ++ [newD]) ∧
      ElimAccInv C gsRem dsRem (accG ++ [newS]) (accD ++ [newD]) ∧
      countResXK xk1 [newS] + (if w < accG.length + 1 then 1 else 0) ≤
        countResXK xk1 [old] + (if w < accG.length then 1 else 0) :=
  ⟨newS, newD, hrec, elimRoundAux_mkStep C I newS newD hv_new (fun _ _ _ _ he hvx => absurd hvx (hrn_t _ _ _ _ he))
    hcl_new (fun h => by rw [hinA_true] at h; cases h) (fun _ => ⟨hrn_t, ht_clk⟩) hd_new,
    by have : w < accG.length + 1 := Nat.lt_succ_of_lt hw_lt_j; simp only [hw_lt_j, this, ↓reduceIte]; omega⟩
private theorem elim_res_no_xk1_mem {n : Nat} {π : VarOrder n} {cnf : CNF n} {k : Nat} {xk1 : Fin n}
    {gs : List (DStep n)} (hv : dStepsValid π cnf k [] gs = true) {j : Nat} (hj : j < gs.length)
    {iL iR : Nat} {c : Clause n} (heq : gs[j]'hj = .res xk1 iL iR c) {lt : Lit n} (hl : lt.var = xk1) :
    lt ∉ c := by
  obtain ⟨_, _, _, _, _, hex, _, hntL, hntR⟩ := dStepValid_res_extract hv hj heq
  rcases lt with ⟨v, (_ | _)⟩ <;> dsimp only at hl <;> subst hl <;>
    [exact exactResValid_no_neg hex hntL; exact exactResValid_no_pos hex hntR]
private theorem elim_old_step_valid {n : Nat} {π : VarOrder n} {cnf : CNF n} {k : Nat} {xk1 : Fin n}
    {orig gs : List (DStep n)} {diff : List (Option (Nat × Lit n))}
    {w wKeep wAdd : Nat} {litKeep litAdd : Lit n} {inA : List Bool} {B : Clause n}
    (C : ElimRoundCtx π cnf k xk1 orig gs diff w wKeep wAdd litKeep litAdd inA B)
    {gsRem dsRem accG accD} {old : DStep n}
    (I : ElimAccInv C (old :: gsRem) dsRem accG accD) (hj_gs : accG.length < gs.length)
    (hold_eq : gs[accG.length]'hj_gs = old)
    (hreach_ok : match old with
      | .ax _ => True
      | .wk p _ => inA[p]? = some false ∨ litAdd ∈ old.clause
      | .res v iL iR _ => (inA[iL]? = some false ∧ inA[iR]? = some false) ∨ (v ≠ xk1 ∧ litAdd ∈ old.clause)) :
    dStepValid π cnf k (accG.map DStep.clause) old = true := by
  cases old with
  | ax c => have hst := dStepsValid_step_prop hj_gs C.hinv.hval; rw [hold_eq] at hst; exact hst
  | wk p c =>
    obtain ⟨hp_j, hnt, hnd, hsub⟩ := dStepValid_wk_extract C.hinv.hval hj_gs hold_eq
    refine dStepValid_wk_transfer π cnf k hp_j hnt hnd fun lt hlt => ?_; rcases hreach_ok with hfa | hmA
    · rw [elim_cl_unch ((I.hinA p hp_j).1 hfa).1] at hlt; exact hsub lt hlt
    · exact (I.hcl p hp_j).elim (fun he => hsub lt (he ▸ hlt)) fun he => by
        rw [he] at hlt; exact (List.mem_append.mp hlt).elim (hsub lt) fun h2 => List.mem_singleton.mp h2 ▸ hmA
  | res y iL iR c =>
    obtain ⟨hiL, hiR, hnt, hnd, hkv, hex, hho, _⟩ := dStepValid_res_extract C.hinv.hval hj_gs hold_eq
    rcases hreach_ok with ⟨hfL, hfR⟩ | ⟨hyne, hmA⟩
    · have hL := elim_cl_unch ((I.hinA iL hiL).1 hfL).1; have hR := elim_cl_unch ((I.hinA iR hiR).1 hfR).1
      exact dStepValid_res_transfer π cnf k hiL hiR hnt hnd hkv
        (hL ▸ hR ▸ hex) (by rw [hL, hR]; exact Bool.or_eq_true _ _ |>.mpr hho)
    · have hok := dStepValid_res_add_lit C.hxk hyne C.hlvar hkv hex hho
        (I.hcl iL hiL) (I.hcl iR hiR) (Or.inl ⟨rfl, hmA⟩)
      exact dStepValid_res_transfer π cnf k hiL hiR hnt hnd hkv hok.1 hok.2
private theorem elimRoundAux_step_spec {n π cnf k xk1 orig gs diff w wKeep wAdd litKeep litAdd inA B}
    (C : ElimRoundCtx π cnf k xk1 orig gs diff w wKeep wAdd litKeep litAdd inA B)
    (old : DStep n) (gsRem : List (DStep n)) (dOld : Option (Nat × Lit n)) (dsRem : List (Option (Nat × Lit n)))
    (accG : List (DStep n)) (accD : List (Option (Nat × Lit n)))
    (I : ElimAccInv C (old :: gsRem) (dOld :: dsRem) accG accD) :
    ∃ newS newD, elimRoundAux π xk1 w wKeep wAdd litKeep litAdd inA accG.length (old :: gsRem) (dOld :: dsRem)
        accG accD = elimRoundAux π xk1 w wKeep wAdd litKeep litAdd inA
        (accG.length + 1) gsRem dsRem (accG ++ [newS]) (accD ++ [newD]) ∧
      ElimAccInv C gsRem dsRem (accG ++ [newS]) (accD ++ [newD]) ∧
      countResXK xk1 [newS] + (if w < accG.length + 1 then 1 else 0) ≤
        countResXK xk1 [old] + (if w < accG.length then 1 else 0) := by
  let j := accG.length; have hj_lt : j < orig.length := by have := I.hsum; simp at this; omega
  have hj_gs : j < gs.length := C.hinv.hgs_len ▸ hj_lt; have hgs_j : gs[j]? = some old := elim_head_gs I
  have hj_gs_cl : (gs.getD j (.ax [])).clause = old.clause := congrArg DStep.clause (getD_eq_of_getElem? hgs_j)
  have hold_eq := Option.some.inj ((List.getElem?_eq_getElem hj_gs).symm.trans hgs_j)
  have hold_cl_props := dStepsValid_clause_props C.hinv.hval hj_gs; rw [hold_eq] at hold_cl_props
  have hdOld_pres := elim_dOld_preserve I
  have haccD_old : ∀ v iL iR c, old = .res v iL iR c → v = xk1 → dOld = none := fun v iL iR c heq hvx => by
    cases hd0 : dOld with
    | none => rfl
    | some p0 => have hdn := hdOld_pres; rw [hd0] at hdn; dsimp only [DiffOptProp, DiffSomeProp] at hdn
                 exact absurd (by change p0.2 ∈ (DStep.res v iL iR c).clause; rw [← heq, hdn.2.2.2.2.2.2.1]; simp)
                   (elim_res_no_xk1_mem C.hinv.hval hj_gs (hold_eq.trans (hvx ▸ heq)) hdn.2.2.1)
  have hinA_j_len : j < inA.length := by rw [C.hreach_len, C.hinv.hgs_len]; exact hj_lt
  by_cases hinA_false : inA.getD j false = false
  · have hinA_none : inA[j]? = some false := by
      rw [getD_eq_getElem_of_lt inA hinA_j_len] at hinA_false; rw [List.getElem?_eq_getElem hinA_j_len, hinA_false]
    have hnot : (!inA.getD accG.length false) = true := by dsimp [j] at hinA_false; rw [hinA_false]; rfl
    have hF := C.hreach_false j hj_gs hinA_none; rw [hold_eq] at hF
    have hv_old := elim_old_step_valid C I hj_gs hold_eq (by
      cases old with | ax _ => trivial | wk _ _ => exact Or.inl hF.2 | res _ _ _ _ => exact Or.inl ⟨hF.2.1, hF.2.2⟩)
    exact ⟨old, dOld, (by dsimp [elimRoundAux]; simp only [hnot, ↓reduceIte]),
      elimRoundAux_mkStep C I old dOld hv_old (fun v iL iR c heq hvx => by
        rw [heq] at hF; obtain ⟨hiL, hiR, _⟩ := dStepValid_res_extract C.hinv.hval hj_gs (hold_eq.trans heq)
        have hrn0 := C.hinv.hres_none j hj_lt v iL iR c (heq ▸ hgs_j) hvx
        exact ⟨haccD_old v iL iR c heq hvx, ((I.hinA iL hiL).1 hF.2.1).2 ▸ hrn0.1,
          ((I.hinA iR hiR).1 hF.2.2).2 ▸ hrn0.2⟩)
        (Or.inl rfl) (fun _ => ⟨rfl, rfl⟩) (fun h => by rw [hinA_none] at h; cases h) hdOld_pres,
      by have hne := hF.1; dsimp [j] at hne; split_ifs <;> omega⟩
  · have hinA_t := Bool.eq_true_of_not_eq_false hinA_false
    have hinA_true : inA[j]? = some true := by
      rw [getD_eq_getElem_of_lt inA hinA_j_len] at hinA_t; rw [List.getElem?_eq_getElem hinA_j_len, hinA_t]
    have hnot : (!inA.getD accG.length false) = false := by dsimp [j] at hinA_t; rw [hinA_t]; rfl
    have hB_old : ∀ lt ∈ B, lt ∈ old.clause := by
      have := C.hreach_true j hj_gs hinA_true; rw [hold_eq] at this; exact this
    have hB_orig : (old.clause = (orig.getD j (.ax [])).clause) →
        ∀ l ∈ (gs.getD wKeep (.ax [])).clause, l = litKeep ∨ l ∈ (orig.getD j (.ax [])).clause :=
      fun heq l hl => (C.hB_or l hl).elim Or.inl fun hb => Or.inr (heq ▸ hB_old l hb)
    by_cases hjw_eq : accG.length == w
    · have hjw_r : j = w := beq_iff_eq.mp hjw_eq; subst hjw_r; obtain ⟨_, _, _, hw_res_j⟩ := C.hw_is_res
      have hold_w : old = .res xk1 _ _ _ := Option.some.inj (hgs_j.symm.trans hw_res_j)
      have hA_cl := elim_cl_unch ((I.hinA wAdd C.hwA).1 (C.hlt_inA wAdd C.hwA)).1
      have hK_unch := (I.hinA wKeep C.hwK).1 (C.hlt_inA wKeep C.hwK); have hK_cl := elim_cl_unch hK_unch.1
      have hcw_old_nin : litAdd ∉ old.clause ∧ litKeep ∉ old.clause := by rw [← hj_gs_cl]; exact C.hcw_nin
      have hv_w := dStepValid_wk_transfer π cnf k C.hwA
        (isTautology_append_singleton hold_cl_props.1 (C.hnegK ▸ hcw_old_nin.2))
        (nodup_append_singleton hold_cl_props.2 hcw_old_nin.1) fun lt hlt =>
          if he : lt = litAdd then he ▸ List.mem_append_right _ List.mem_cons_self
          else List.mem_append_left _ (by
            rw [hA_cl] at hlt; rw [← hj_gs_cl]; exact (C.hw_resolve lt).mpr (Or.inr ⟨he, hlt⟩))
      exact ⟨.wk wAdd (old.clause ++ [litAdd]), some (wKeep, litAdd),
        (by dsimp [elimRoundAux]; simp only [hnot, Bool.false_eq_true, ↓reduceIte, hjw_eq]),
        elimRoundAux_mkStep C I _ _ hv_w (fun _ _ _ _ h => by cases h) (Or.inr rfl)
          (fun h => by rw [hinA_true] at h; cases h)
          (fun _ => ⟨(fun _ _ _ _ h => by cases h), fun hor => absurd hor (by simp [hcw_old_nin.1, hcw_old_nin.2])⟩)
          ⟨C.hwK, hK_unch.2 ▸ C.hdiffK, C.hlvar, C.hnegK ▸ hK_cl ▸ C.hlK_mem, C.hnegK ▸ hK_cl ▸ C.hB_eq ▸ C.hsmK,
            C.hnegK ▸ hK_cl ▸ hB_orig (hj_gs_cl.symm.trans C.hcw_orig),
            by change old.clause ++ [litAdd] = _; rw [← hj_gs_cl, C.hcw_orig],
            C.hcw_orig ▸ C.hcw_nin.1, C.hnegK ▸ C.hcw_orig ▸ C.hcw_nin.2⟩, by rw [hold_w]; simp [countResXK, j]⟩
    · have hjw_f := Bool.eq_false_iff.mpr hjw_eq
      have hw_lt_j : w < accG.length := by
        by_contra hle; have hne : accG.length ≠ w := fun h => hjw_eq (beq_iff_eq.mpr h)
        have := C.hlt_inA accG.length (by omega); rw [this] at hinA_true; cases hinA_true
      have pack := elim_step_pack C I hinA_true hw_lt_j; by_cases hmemK : memBool litKeep old.clause = true
      · have hwK_acc : wKeep < accG.length := Nat.lt_trans C.hwK hw_lt_j
        have hK_cl := elim_cl_unch ((I.hinA wKeep hwK_acc).1 (C.hlt_inA wKeep C.hwK)).1
        have hv_wk := dStepValid_wk_transfer π cnf k hwK_acc hold_cl_props.1 hold_cl_props.2
          fun lt hlt => (C.hB_or lt (hK_cl ▸ hlt)).elim (fun he => he ▸ memBool_iff_mpr.mp hmemK) (hB_old lt)
        exact pack (.wk wKeep old.clause) dOld hv_wk (fun _ _ _ _ h => by cases h) (Or.inl rfl)
          (fun _ => ⟨rfl, rfl⟩) hdOld_pres (by simp [countResXK])
          (by dsimp [elimRoundAux]; simp only [hnot, Bool.false_eq_true, ↓reduceIte, hjw_f, hmemK])
      · have hmemKf := Bool.eq_false_iff.mpr hmemK; have hninK := memBool_false_iff_mpr.mp hmemKf
        by_cases hmemA : memBool litAdd old.clause = true
        · have hmAm := memBool_iff_mpr.mp hmemA
          have hres_ne : ∀ v iL iR c, old = .res v iL iR c → v ≠ xk1 := fun v iL iR c heq hvx =>
            elim_res_no_xk1_mem C.hinv.hval hj_gs (hold_eq.trans (hvx ▸ heq)) C.hlvar (by rwa [heq] at hmAm)
          have hv_old2 := elim_old_step_valid C I hj_gs hold_eq (by
            cases old with
            | ax _ => trivial | wk _ _ => exact Or.inr hmAm | res y _ _ _ => exact Or.inr ⟨hres_ne y _ _ _ rfl, hmAm⟩)
          exact pack old dOld hv_old2 hres_ne (Or.inl rfl) (fun _ => ⟨rfl, rfl⟩) hdOld_pres (Nat.le_refl _)
            (by dsimp [elimRoundAux]; simp only [hnot, Bool.false_eq_true, ↓reduceIte, hjw_f, hmemKf, hmemA])
        · have hmemAf := Bool.eq_false_iff.mpr hmemA; have hninA := memBool_false_iff_mpr.mp hmemAf
          have hdOld_none : dOld = none := by
            cases hd0 : dOld with
            | none => rfl
            | some p0 => have hdn := hdOld_pres; rw [hd0] at hdn; dsimp only [DiffOptProp, DiffSomeProp] at hdn
                         have hmem : p0.2 ∈ old.clause := by rw [hdn.2.2.2.2.2.2.1]; simp
                         exact (C.hvar_cases p0.2 hdn.2.2.1).elim (fun h1 => absurd (h1 ▸ hmem) hninK)
                           (fun h2 => absurd (h2 ▸ hmem) hninA)
          have horig_eq : old.clause = (orig.getD j (.ax [])).clause := by
            have h0 := hdOld_pres; rw [hdOld_none] at h0; exact h0
          have hcNew_nt := isTautology_append_singleton hold_cl_props.1 (C.hnegK ▸ hninK)
          have hcNew_nd := nodup_append_singleton hold_cl_props.2 hninA
          have hwK_acc : wKeep < accG.length := Nat.lt_trans C.hwK hw_lt_j
          have hK_unch := (I.hinA wKeep hwK_acc).1 (C.hlt_inA wKeep C.hwK); have hK_cl := elim_cl_unch hK_unch.1
          have hK_info : DiffSomeProp π k xk1 orig accG accD j wKeep litAdd (old.clause ++ [litAdd]) :=
            ⟨hwK_acc, hK_unch.2 ▸ C.hdiffK, C.hlvar, C.hnegK ▸ hK_cl ▸ C.hlK_mem, C.hnegK ▸ hK_cl ▸ C.hB_eq ▸ C.hsmK,
              C.hnegK ▸ hK_cl ▸ hB_orig horig_eq, by rw [horig_eq], horig_eq ▸ hninA, C.hnegK ▸ horig_eq ▸ hninK⟩
          have hcl_of_nin : ∀ {p}, p < j → memBool litAdd (accG.getD p (.ax [])).clause = false →
              (accG.getD p (.ax [])).clause = (gs.getD p (.ax [])).clause := fun {p} hp hm =>
            (I.hcl p hp).elim id fun he => False.elim <| (memBool_false_iff_mpr.mp hm) <|
              by rw [he]; exact List.mem_append_right _ List.mem_cons_self
          cases old with
          | ax c =>
            have hst := dStepsValid_step_prop hj_gs C.hinv.hval; rw [hold_eq] at hst
            exact pack (.ax c) none hst (fun _ _ _ _ h => by cases h) (Or.inl rfl)
                (fun _ => ⟨rfl, hdOld_none.symm⟩) horig_eq (Nat.le_refl _) (by
                  dsimp [elimRoundAux]
                  simp only [hnot, Bool.false_eq_true, ↓reduceIte, hjw_f, hmemKf, hmemAf, hdOld_none])
          | wk p c =>
            obtain ⟨hp_j, hnt, hnd, hsub⟩ := dStepValid_wk_extract C.hinv.hval hj_gs hold_eq
            dsimp [DStep.clause] at hcNew_nt hcNew_nd
            by_cases hmem_cp : memBool litAdd (accG.getD p (.ax [])).clause = true
            · have hv_wk := dStepValid_wk_transfer π cnf k hp_j hcNew_nt hcNew_nd fun lt hlt =>
                (I.hcl p hp_j).elim (fun he => List.mem_append_left _ (hsub lt (he ▸ hlt))) fun he => by
                  rw [he] at hlt; exact (List.mem_append.mp hlt).elim (fun h1 => List.mem_append_left _ (hsub lt h1))
                    fun h2 => List.mem_singleton.mp h2 ▸ List.mem_append_right _ List.mem_cons_self
              exact pack (.wk p (c ++ [litAdd])) (some (wKeep, litAdd)) hv_wk (fun _ _ _ _ h => by cases h)
                (Or.inr rfl) (fun hor => hor.elim (absurd · hninK) (absurd · hninA)) hK_info (by simp [countResXK])
                (by dsimp [elimRoundAux]
                    simp only [hnot, Bool.false_eq_true, ↓reduceIte, hjw_f, hmemKf, hmemAf, hmem_cp])
            · have hmem_cpf := Bool.eq_false_iff.mpr hmem_cp; have hcp_eq := hcl_of_nin hp_j hmem_cpf
              have hv_wk := dStepValid_wk_transfer π cnf k hp_j hnt hnd fun lt hlt => hsub lt (hcp_eq ▸ hlt)
              exact pack (.wk p c) none hv_wk (fun _ _ _ _ h => by cases h) (Or.inl rfl)
                (fun _ => ⟨rfl, hdOld_none.symm⟩) horig_eq (Nat.le_refl _)
                (by dsimp [elimRoundAux]
                    simp only [hnot, Bool.false_eq_true, ↓reduceIte, hjw_f, hmemKf, hmemAf, hmem_cpf, hdOld_none])
          | res y iL iR c =>
            obtain ⟨hiL, hiR, hnt, hnd, hkv, hex, hho, _⟩ := dStepValid_res_extract C.hinv.hval hj_gs hold_eq
            dsimp [DStep.clause] at hcNew_nt hcNew_nd; by_cases hyx : y == xk1
            · have hy_eq := beq_iff_eq.mp hyx; let u := if litKeep == ⟨y, true⟩ then iR else iL
              have hu_lt : u < j := by dsimp [u]; split_ifs <;> assumption
              have hpiv_o := exactResValid_pivots (hy_eq ▸ hex)
              have hlkt : litKeep ≠ ⟨xk1, true⟩ → litKeep = ⟨xk1, false⟩ :=
                fun h => C.hlitK_cases.elim (fun h1 => absurd h1 h) id
              have hu_mem : litAdd ∈ (gs.getD u (.ax [])).clause := by
                dsimp [u]; by_cases hlk : litKeep = ⟨y, true⟩
                · simp only [beq_iff_eq.mpr hlk, ↓reduceIte]
                  rw [show litAdd = ⟨xk1, false⟩ from C.hnegA ▸ (hy_eq ▸ hlk) ▸ rfl]; exact hpiv_o.2
                · simp only [beq_false_of_ne hlk, Bool.false_eq_true, ↓reduceIte]
                  rw [show litAdd = ⟨xk1, true⟩ from C.hnegA ▸ hlkt (hy_eq ▸ hlk) ▸ rfl]; exact hpiv_o.1
              have hu_cl_eq : (accG.getD u (.ax [])).clause = (gs.getD u (.ax [])).clause := by
                have hinA_u_len : u < inA.length := by rw [C.hreach_len, C.hinv.hgs_len]; omega
                cases hiu : inA[u]? with
                | none => exact absurd ((List.getElem?_eq_none_iff).mp hiu) (by omega)
                | some bu => cases bu with
                  | false => exact elim_cl_unch ((I.hinA u hu_lt).1 hiu).1
                  | true => exact (((I.hinA u hu_lt).2 hiu).2 (Or.inr hu_mem)).1
              have hv_wk := dStepValid_wk_transfer π cnf k hu_lt hcNew_nt hcNew_nd fun lt hlt => by
                by_cases he : lt = litAdd
                · subst he; exact List.mem_append_right _ List.mem_cons_self
                · apply List.mem_append_left; rw [hu_cl_eq] at hlt; dsimp [u] at hlt; by_cases hlk : litKeep = ⟨y, true⟩
                  · simp [beq_iff_eq.mpr hlk] at hlt; exact (exactResValid_mem_iff (hy_eq ▸ hex) lt).mpr
                      (Or.inr ⟨(show litAdd = ⟨xk1, false⟩ from C.hnegA ▸ (hy_eq ▸ hlk) ▸ rfl) ▸ he, hlt⟩)
                  · simp [beq_false_of_ne hlk] at hlt; exact (exactResValid_mem_iff (hy_eq ▸ hex) lt).mpr
                      (Or.inl ⟨(show litAdd = ⟨xk1, true⟩ from C.hnegA ▸ hlkt (hy_eq ▸ hlk) ▸ rfl) ▸ he, hlt⟩)
              exact pack (.wk u (c ++ [litAdd])) (some (wKeep, litAdd)) hv_wk (fun _ _ _ _ h => by cases h)
                (Or.inr rfl) (fun hor => hor.elim (absurd · hninK) (absurd · hninA))
                hK_info (by simp [countResXK, hy_eq])
                (by dsimp only [elimRoundAux, u]
                    simp only [hnot, Bool.false_eq_true, ↓reduceIte, hjw_f, hmemKf, hmemAf, hyx]; rw [hy_eq])
            · have hyx_f := Bool.eq_false_iff.mpr hyx; have hyne : y ≠ xk1 := fun h => hyx (beq_iff_eq.mpr h)
              by_cases hmem_p : (memBool litAdd (accG.getD iL (.ax [])).clause ||
                  memBool litAdd (accG.getD iR (.ax [])).clause) = true
              · have hok := dStepValid_res_add_lit C.hxk hyne C.hlvar hkv hex hho (I.hcl iL hiL) (I.hcl iR hiR)
                  (Or.inr ⟨rfl, by simpa only [Bool.or_eq_true, memBool_iff_mpr] using hmem_p⟩)
                have hv_res := dStepValid_res_transfer π cnf k hiL hiR hcNew_nt hcNew_nd hkv hok.1 hok.2
                exact pack (.res y iL iR (c ++ [litAdd])) (some (wKeep, litAdd)) hv_res
                  (fun _ _ _ _ heq hvx => by cases heq; exact absurd hvx hyne) (Or.inr rfl)
                  (fun hor => hor.elim (absurd · hninK) (absurd · hninA)) hK_info
                  (by simp [countResXK, beq_false_of_ne hyne]) (by
                    dsimp [elimRoundAux]
                    simp only [hnot, Bool.false_eq_true, ↓reduceIte, hjw_f, hmemKf, hmemAf, hyx_f, hmem_p])
              · have hmem_pf0 := Bool.eq_false_iff.mpr hmem_p; have hmem_pf := hmem_pf0
                rw [Bool.or_eq_false_iff] at hmem_pf
                have hcL_eq := hcl_of_nin hiL hmem_pf.1; have hcR_eq := hcl_of_nin hiR hmem_pf.2
                have hv_res := dStepValid_res_transfer π cnf k hiL hiR hnt hnd hkv (hcL_eq ▸ hcR_eq ▸ hex)
                  (by rw [hcL_eq, hcR_eq]; exact Bool.or_eq_true _ _ |>.mpr hho)
                exact pack (.res y iL iR c) none hv_res (fun _ _ _ _ heq hvx => by cases heq; exact absurd hvx hyne)
                  (Or.inl rfl) (fun _ => ⟨rfl, hdOld_none.symm⟩) horig_eq (Nat.le_refl _) (by
                    dsimp [elimRoundAux]; simp only [hnot, Bool.false_eq_true, ↓reduceIte,
                      hjw_f, hmemKf, hmemAf, hyx_f, hmem_pf0, hdOld_none])
private theorem elimRoundAux_run_inv {n π cnf k xk1 orig gs diff w wKeep wAdd litKeep litAdd inA B}
    (C : ElimRoundCtx π cnf k xk1 orig gs diff w wKeep wAdd litKeep litAdd inA B) :
    ∀ (gsSuf : List (DStep n)) (dsSuf : List (Option (Nat × Lit n)))
      (accG : List (DStep n)) (accD : List (Option (Nat × Lit n))), ElimAccInv C gsSuf dsSuf accG accD →
      let out := elimRoundAux π xk1 w wKeep wAdd litKeep litAdd inA accG.length gsSuf dsSuf accG accD
      StageGraphInv π cnf k xk1 orig out.1 out.2 ∧
      countResXK xk1 out.1 < countResXK xk1 accG + countResXK xk1 gsSuf + (if w < accG.length then 1 else 0)
  | [], dsSuf, accG, accD, I => by
    obtain rfl : dsSuf = [] := List.length_eq_zero_iff.mp I.hds; have hsum := I.hsum
    simp only [elimRoundAux, List.length_nil, Nat.add_zero] at hsum ⊢; have hwt : w < accG.length := hsum.symm ▸ C.hw_lt
    exact ⟨⟨hsum, I.hlen.symm.trans hsum, I.hva,
      fun j hj v iL iR c hgj hvx => (I.hrn j (hsum ▸ hj) v iL iR c hgj hvx).2,
      fun j hj => I.hda j (hsum ▸ hj)⟩, by simp [countResXK, hwt]⟩
  | _ :: _, [], _, _, I => by have := I.hds; simp at this
  | old :: gsRem, dOld :: dsRem, accG, accD, I => by
    obtain ⟨newS, newD, heq, I1, _⟩ := elimRoundAux_step_spec C old gsRem dOld dsRem accG accD I
    have hrec := elimRoundAux_run_inv C gsRem dsRem (accG ++ [newS]) (accD ++ [newD]) I1
    have hlen1 : (accG ++ [newS]).length = accG.length + 1 := by simp
    rw [heq]; dsimp only at hrec ⊢; rw [hlen1] at hrec; refine ⟨hrec.1, ?_⟩
    have h1 := hrec.2; rw [countResXK_append] at h1
    have : countResXK xk1 (old :: gsRem) = countResXK xk1 [old] + countResXK xk1 gsRem := by
      cases old with
      | ax _ | wk _ _ => simp [countResXK]
      | res _ _ _ _ => simp only [countResXK]; omega
    omega
private theorem elimRoundAux_inv {n : Nat} (π : VarOrder n) (cnf : CNF n) (k : Nat)
    (xk1 : Fin n) (hxk : (π.toFun xk1).val = k) (orig gs : List (DStep n))
    (diff : List (Option (Nat × Lit n))) (hinv : StageGraphInv π cnf k xk1 orig gs diff)
    (w : Nat) (hfind : findResXK xk1 0 gs = some w) : let w_step := gs[w]?
    match w_step with
    | some (.res _ iL iR _) =>
        let cL := (gs.getD iL (.ax [])).clause; let inA := computeReachAux w 0 [] gs
        let res := if clausePiSmall π (π.toFun xk1).val (cL.filter (fun lt => decide (lt ≠ ⟨xk1, true⟩))) then
            elimRoundAux π xk1 w iL iR ⟨xk1, true⟩ ⟨xk1, false⟩ inA 0 gs diff [] []
          else elimRoundAux π xk1 w iR iL ⟨xk1, false⟩ ⟨xk1, true⟩ inA 0 gs diff [] []
        StageGraphInv π cnf k xk1 orig res.1 res.2 ∧ countResXK xk1 res.1 < countResXK xk1 gs
    | _ => False := by
  obtain ⟨jw, hjw, hweq, iLw, iRw, cw, hw_eq⟩ := findResXK_some_spec xk1 0 w gs hfind; have heqw : w = jw := by omega
  rw [← heqw] at hjw hw_eq; dsimp only; rw [hw_eq]; dsimp only; have hw_lt : w < orig.length := hinv.hgs_len ▸ hjw
  have hgw := Option.some.inj ((List.getElem?_eq_getElem hjw).symm.trans hw_eq)
  obtain ⟨hwiL, hwiR, _, _, _, hsw1, hsw2, hLw_nt, hRw_nt⟩ := dStepValid_res_extract hinv.hval hjw hgw
  have hround : ∀ (wKeep wAdd : Nat) (litKeep litAdd : Lit n), wKeep < w → wAdd < w → litAdd.var = xk1 →
      litNeg litAdd = litKeep → litAdd = litNeg litKeep →
      (wKeep = iLw ∧ wAdd = iRw ∧ litKeep = ⟨xk1, true⟩ ∨ wKeep = iRw ∧ wAdd = iLw ∧ litKeep = ⟨xk1, false⟩) →
      clausePiSmall π k ((gs.getD wKeep (.ax [])).clause.filter (fun lt => decide (lt ≠ litKeep))) = true →
      let inA := computeReachAux w 0 [] gs
      let res := elimRoundAux π xk1 w wKeep wAdd litKeep litAdd inA 0 gs diff [] []
      StageGraphInv π cnf k xk1 orig res.1 res.2 ∧ countResXK xk1 res.1 < countResXK xk1 gs := by
    intro wKeep wAdd litKeep litAdd hwK hwA hlvar hnegK hnegA hwhich hsmK inA res
    have hpiv := exactResValid_pivots hsw1; have hlK_mem : litKeep ∈ (gs.getD wKeep (.ax [])).clause := by
      rcases hwhich with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> [exact hpiv.1; exact hpiv.2]
    let B := (gs.getD wKeep (.ax [])).clause.filter (fun lt => decide (lt ≠ litKeep))
    have hres_w : ∀ lt, lt ∈ (gs.getD w (.ax [])).clause ↔ (lt ≠ litKeep ∧ lt ∈ (gs.getD wKeep (.ax [])).clause) ∨
        (lt ≠ litAdd ∧ lt ∈ (gs.getD wAdd (.ax [])).clause) := fun lt => by
      rw [getD_eq_getElem_of_lt gs hjw, hgw]; change lt ∈ cw ↔ _
      rcases hwhich with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact (exactResValid_mem_iff hsw1 lt).trans (by rw [show litAdd = ⟨xk1, false⟩ from hnegA ▸ rfl])
      · exact (exactResValid_mem_iff hsw1 lt).trans (Or.comm.trans (by rw [show litAdd = ⟨xk1, true⟩ from hnegA ▸ rfl]))
    have hBw : ∀ lt ∈ B, lt ∈ (gs[w]'hjw).clause := fun lt hlt => by
      simp only [B, List.mem_filter, decide_eq_true_eq] at hlt
      rw [← getD_eq_getElem_of_lt gs hjw]; exact (hres_w lt).mpr (Or.inl ⟨hlt.2, hlt.1⟩)
    have hreach := computeReachAux_props w B hsmK gs hinv.hval hjw hBw
    have hlt_inA : ∀ i < w, inA[i]? = some false := fun i hi =>
      computeReachAux_lt_false w gs [] i (fun _ h => by cases h) (fun j hj => by
        have h := dStepsValid_parents_lt hinv.hval hj; rcases hs : gs[j]? with _ | (_ | _) <;> rw [hs] at h <;>
          simp only [List.length_nil, Nat.zero_add] at h ⊢ <;> exact h) hi (by omega)
    have hrn := hinv.hres_none w hw_lt xk1 iLw iRw cw hw_eq rfl; have hdiffK : diff[wKeep]? = some none := by
      rcases hwhich with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> [exact hrn.1; exact hrn.2]
    have hlitA_cases : litAdd = ⟨xk1, true⟩ ∨ litAdd = ⟨xk1, false⟩ := by
      rcases litAdd with ⟨v, (_ | _)⟩ <;> dsimp only at hlvar <;> subst hlvar <;> simp
    have hlitK_cases : litKeep = ⟨xk1, true⟩ ∨ litKeep = ⟨xk1, false⟩ := by
      rw [← hnegK]; rcases hlitA_cases with h1 | h1 <;> simp [h1, litNeg]
    have hcw_nin : litAdd ∉ cw ∧ litKeep ∉ cw :=
      ⟨fun hm => hlitA_cases.elim (fun he => exactResValid_no_pos hsw1 hRw_nt (he ▸ hm))
          (fun he => exactResValid_no_neg hsw1 hLw_nt (he ▸ hm)),
       fun hm => hlitK_cases.elim (fun he => exactResValid_no_pos hsw1 hRw_nt (he ▸ hm))
          (fun he => exactResValid_no_neg hsw1 hLw_nt (he ▸ hm))⟩
    have hvar_cases : ∀ l : Lit n, l.var = xk1 → l = litKeep ∨ l = litAdd := fun l hl => by
      rcases l with ⟨v, (_ | _)⟩ <;> dsimp only at hl <;> subst hl <;>
        rcases hlitA_cases with hA | hA <;> rcases hlitK_cases with hK | hK <;>
        first | exact Or.inl hK.symm | exact Or.inr hA.symm |
          exact absurd (hnegK.trans (hK.trans hA.symm)) (by subst hA; simp [litNeg])
    have hcw_orig : cw = (orig.getD w (.ax [])).clause := by
      have hd := hinv.hdiff w hw_lt; rcases hdj : diff[w]? with _ | opt
      · rw [hdj] at hd; exact False.elim hd
      · rcases opt with _ | ⟨_, lP⟩
        · rw [hdj] at hd; rwa [congrArg DStep.clause (getD_eq_of_getElem? hw_eq)] at hd
        · rw [hdj] at hd; dsimp only [DiffOptProp, DiffSomeProp] at hd
          have hmem_cw : lP ∈ cw := by
            have hgw_d : (gs.getD w (.ax [])).clause = cw :=
              congrArg DStep.clause (getD_eq_of_getElem? (d := .ax []) hw_eq)
            have := hd.2.2.2.2.2.2.1; rw [hgw_d] at this; rw [this]; simp
          exact False.elim ((hvar_cases lP hd.2.2.1).elim (fun h => absurd hmem_cw (h ▸ hcw_nin.2))
            (fun h => absurd hmem_cw (h ▸ hcw_nin.1)))
    have hcw_gs : (gs.getD w (.ax [])).clause = cw := congrArg DStep.clause (getD_eq_of_getElem? hw_eq)
    let C : ElimRoundCtx π cnf k xk1 orig gs diff w wKeep wAdd litKeep litAdd inA B :=
      { hxk := hxk, hinv := hinv, hw_lt := hw_lt, hw_gs := hjw, hwK := hwK, hwA := hwA, hlvar := hlvar, hnegK := hnegK,
        hnegA := hnegA, hlitA_cases := hlitA_cases, hlitK_cases := hlitK_cases, hvar_cases := hvar_cases, hB_eq := rfl,
        hB_or := fun l hl => if h : l = litKeep then Or.inl h else Or.inr (List.mem_filter.mpr ⟨hl, decide_eq_true h⟩),
        hsmK := hsmK, hlK_mem := hlK_mem, hdiffK := hdiffK, hw_is_res := ⟨iLw, iRw, cw, hw_eq⟩,
        hreach_len := hreach.1, hreach_true := fun j hj ht => (hreach.2.2 j hj).1 ht,
        hreach_false := fun j hj hf => (hreach.2.2 j hj).2 hf, hlt_inA := hlt_inA,
        hcw_nin := hcw_gs ▸ hcw_nin, hcw_orig := hcw_gs ▸ hcw_orig, hw_resolve := hres_w }
    have I0 : ElimAccInv C gs diff [] [] :=
      { hlen := rfl, hsum := by simpa using hinv.hgs_len, hds := by rw [hinv.hgs_len, hinv.hdiff_len],
        hsubG := fun _ _ => by simp, hsubD := fun _ _ => by simp, hva := rfl, hrn := (fun _ h => by cases h),
        hcl := (fun _ h => by cases h), hinA := (fun _ h => by cases h), hda := (fun _ h => by cases h) }
    simpa [inA, res, countResXK] using elimRoundAux_run_inv C gs diff [] [] I0
  by_cases hsm : clausePiSmall π (π.toFun xk1).val
      ((gs.getD iLw (.ax [])).clause.filter (fun lt => decide (lt ≠ ⟨xk1, true⟩))) = true
  · simp only [hsm, ↓reduceIte]
    exact hround iLw iRw ⟨xk1, true⟩ ⟨xk1, false⟩ hwiL hwiR rfl rfl rfl (Or.inl ⟨rfl, rfl, rfl⟩) (hxk ▸ hsm)
  · have hsmf := Bool.eq_false_iff.mpr hsm; simp only [hsmf, Bool.false_eq_true, ↓reduceIte]
    exact hround iRw iLw ⟨xk1, false⟩ ⟨xk1, true⟩ hwiR hwiL rfl rfl rfl (Or.inr ⟨rfl, rfl, rfl⟩)
      (hsw2.elim (fun h => by rw [h] at hsmf; cases hsmf) (fun h => hxk ▸ h))
private theorem countResXK_le_length {n : Nat} (xk1 : Fin n) (gs : List (DStep n)) : countResXK xk1 gs ≤ gs.length := by
  induction gs with
  | nil => simp [countResXK]
  | cons s gs ih => cases s with
    | ax _ | wk _ _ => simp [countResXK]; omega
    | res _ _ _ _ => simp only [countResXK, List.length_cons]; split_ifs <;> omega
private theorem elimOneVarRun_props {n : Nat} (π : VarOrder n) (cnf : CNF n) (k : Nat)
    (xk1 : Fin n) (hxk : (π.toFun xk1).val = k) (orig : List (DStep n)) (horig : dStepsValid π cnf k [] orig = true) :
    let res := elimOneVarRun π xk1 orig.length orig (List.replicate orig.length none)
    res.1.length = orig.length ∧ res.2.length = orig.length ∧ dStepsValid π cnf (k + 1) [] res.1 = true ∧
    ∀ j < orig.length, match res.2[j]? with
      | some d => DiffOptProp π k xk1 orig res.1 res.2 j (res.1.getD j (.ax [])).clause d
      | none => False := by
  have hzero : ∀ (xs : List (DStep n)) (iL iR : Nat) (c : Clause n),
      countResXK xk1 xs = 0 → ∀ (idx : Nat) (h : idx < xs.length), xs[idx]'h ≠ .res xk1 iL iR c := by
    intro xs iL iR c hzc idx h hxs; induction xs generalizing idx with
    | nil => cases h
    | cons s xs ih => cases idx with
      | zero => dsimp only [List.getElem_cons_zero] at hxs; subst hxs; simp [countResXK] at hzc
      | succ idx => cases s with
        | ax _ | wk _ _ => exact ih hzc idx (by simp at h; omega) hxs
        | res _ _ _ _ => dsimp [countResXK] at hzc; exact ih (by omega) idx (by simp at h; omega) hxs
  have hgen : ∀ (fuel : Nat) (gs : List (DStep n)) (diff : List (Option (Nat × Lit n))),
      StageGraphInv π cnf k xk1 orig gs diff → countResXK xk1 gs ≤ fuel → let res := elimOneVarRun π xk1 fuel gs diff
      StageGraphInv π cnf k xk1 orig res.1 res.2 ∧ findResXK xk1 0 res.1 = none := by
    intro fuel; induction fuel with
    | zero => intro gs diff hinv hcnt; exact ⟨hinv, (findResXK_none_iff xk1 0 gs).mpr fun j hj _ iL iR c hgj heq =>
        False.elim (hzero gs iL iR c (by omega) j hj (heq ▸ hgj))⟩
    | succ f ih =>
      intro gs diff hinv hcnt; dsimp [elimOneVarRun]
      cases hfind : findResXK xk1 0 gs with
      | none => exact ⟨hinv, hfind⟩
      | some w =>
        have hstep := elimRoundAux_inv π cnf k xk1 hxk orig gs diff hinv w hfind
        rcases hw_s : gs[w]? with _ | (_ | _ | ⟨_, iL, _, _⟩) <;> rw [hw_s] at hstep
        · exact False.elim hstep
        · exact False.elim hstep
        · exact False.elim hstep
        · dsimp only at hstep ⊢; by_cases hsm : clausePiSmall π (π.toFun xk1).val
              ((gs.getD iL (.ax [])).clause.filter (fun lt => decide (lt ≠ ⟨xk1, true⟩))) = true
          · simp only [hsm, ↓reduceIte] at hstep; rw [hw_s]; dsimp only; simp only [hsm, ↓reduceIte]
            exact ih _ _ hstep.1 (by omega)
          · have hsmf := Bool.eq_false_iff.mpr hsm; simp only [hsmf, Bool.false_eq_true, ↓reduceIte] at hstep
            rw [hw_s]; dsimp only; simp only [hsmf, Bool.false_eq_true, ↓reduceIte]; exact ih _ _ hstep.1 (by omega)
  have hinit : StageGraphInv π cnf k xk1 orig orig (List.replicate orig.length none) :=
    { hgs_len := rfl, hdiff_len := List.length_replicate, hval := horig, hres_none := fun j hj v iL iR c hgj _ => by
        have hpar := dStepsValid_parents_lt horig hj; rw [hgj] at hpar
        simp only [List.length_nil, Nat.zero_add] at hpar
        exact ⟨by rw [List.getElem?_replicate]; split_ifs <;> first | rfl | omega,
          by rw [List.getElem?_replicate]; split_ifs <;> first | rfl | omega⟩,
      hdiff := fun j hj => by simp [hj, DiffOptProp] }
  obtain ⟨hfin, hnone⟩ := hgen orig.length orig (List.replicate orig.length none) hinit (countResXK_le_length xk1 orig)
  exact ⟨hfin.hgs_len, hfin.hdiff_len, dStepsValid_mono_k xk1 hxk _ hfin.hval hnone, hfin.hdiff⟩
private theorem resStepsHalfOrdered_take {n : Nat} (π : VarOrder n) (prev : List (Clause n))
    (ss : List (ResStep n)) (k : Nat) :
    resStepsHalfOrdered π prev ss = true → resStepsHalfOrdered π prev (ss.take k) = true := by
  intro h
  have h1 : resStepsHalfOrdered π prev (ss.take k ++ ss.drop k) = true := (by simpa [List.take_append_drop] using h)
  rw [resStepsHalfOrdered_append, Bool.and_eq_true] at h1; exact h1.1
private theorem resStepsHalfOrdered_step_prop {n : Nat} {π : VarOrder n} :
    ∀ {prev : List (Clause n)} {ss : List (ResStep n)} {i : Nat} (hi : i < ss.length),
      resStepsHalfOrdered π prev ss = true →
      resStepHalfOrdered π (prev ++ (ss.take i).map ResStep.clause) (ss[i]'hi) = true
  | _, [], _, hi, _ => by cases hi
  | prev, s :: ss, 0, _, h => by simp only [resStepsHalfOrdered, Bool.and_eq_true] at h; simpa using h.1
  | prev, s :: ss, i + 1, hi, h => by
    simp only [resStepsHalfOrdered, Bool.and_eq_true] at h; simpa [List.take_succ_cons, List.append_assoc] using
      resStepsHalfOrdered_step_prop (prev := prev ++ [s.clause]) (ss := ss) (i := i) (by simp at hi; omega) h.2
private theorem dStepsValid_of_forall {n} {π : VarOrder n} {cnf : CNF n} {k : Nat} :
    ∀ (prev : List (Clause n)) (gs : List (DStep n)),
      (∀ i (hi : i < gs.length), dStepValid π cnf k (prev ++ (gs.take i).map DStep.clause) (gs[i]'hi) = true) →
      dStepsValid π cnf k prev gs = true
  | _, [], _ => rfl
  | prev, s :: ss, hall => by
    have h0 := hall 0 (by simp); simp only [List.getElem_cons_zero, List.take_zero, List.map_nil, List.append_nil] at h0
    simp only [dStepsValid, Bool.and_eq_true]
    exact ⟨h0, dStepsValid_of_forall (prev ++ [s.clause]) ss fun i _ => by
      have h := hall (i + 1) (by simp; omega)
      simpa only [List.getElem_cons_succ, List.take_succ_cons, List.map_cons,
        List.append_assoc, List.singleton_append] using h⟩
private theorem dagStepsValid_of_forall {n} (cnf : CNF n) : ∀ (prev : List (Clause n)) (ss : List (DAGResStep n)),
      (∀ i (hi : i < ss.length), (ss[i]'hi).isValid cnf (prev ++ (ss.take i).map DAGResStep.clause) = true) →
      dagStepsValid cnf prev ss = true
  | _, [], _ => rfl
  | prev, s :: ss, hall => by
    have h0 := hall 0 (by simp); simp only [List.getElem_cons_zero, List.take_zero, List.map_nil, List.append_nil] at h0
    simp only [dagStepsValid, Bool.and_eq_true]
    exact ⟨h0, dagStepsValid_of_forall cnf (prev ++ [s.clause]) ss fun i _ => by
      have h := hall (i + 1) (by simp; omega)
      simpa only [List.getElem_cons_succ, List.take_succ_cons, List.map_cons,
        List.append_assoc, List.singleton_append] using h⟩
private theorem dagStepsHalfOrdered_of_forall {n} (π : VarOrder n) :
    ∀ (prev : List (Clause n)) (ss : List (DAGResStep n)),
      (∀ i (hi : i < ss.length), dagStepHalfOrdered π (prev ++ (ss.take i).map DAGResStep.clause) (ss[i]'hi) = true) →
      dagStepsHalfOrdered π prev ss = true
  | _, [], _ => rfl
  | prev, s :: ss, hall => by
    have h0 := hall 0 (by simp); simp only [List.getElem_cons_zero, List.take_zero, List.map_nil, List.append_nil] at h0
    simp only [dagStepsHalfOrdered, Bool.and_eq_true]
    exact ⟨h0, dagStepsHalfOrdered_of_forall π (prev ++ [s.clause]) ss fun i _ => by
      have h := hall (i + 1) (by simp; omega)
      simpa only [List.getElem_cons_succ, List.take_succ_cons, List.map_cons,
        List.append_assoc, List.singleton_append] using h⟩
private theorem dagStepsOrderedUpTo_of_forall {n} (π : VarOrder n) (k : Nat) :
    ∀ (prevV : List (List (Fin n))) (ss : List (DAGResStep n)),
      (∀ i (hi : i < ss.length), dagStepOrderedUpTo π k (dagResolvedVarsRun prevV (ss.take i)) (ss[i]'hi) = true) →
      dagStepsOrderedUpTo π k prevV ss = true
  | _, [], _ => rfl
  | prevV, s :: ss, hall => by
    have h0 := hall 0 (by simp); simp only [List.getElem_cons_zero, List.take_zero, dagResolvedVarsRun] at h0
    simp only [dagStepsOrderedUpTo, Bool.and_eq_true]
    exact ⟨h0, dagStepsOrderedUpTo_of_forall π k (prevV ++ [dagStepResolvedVars prevV s]) ss fun i _ => by
      have h := hall (i + 1) (by simp; omega)
      simpa only [List.getElem_cons_succ, List.take_succ_cons, dagResolvedVarsRun] using h⟩
private theorem stage_inLk_inDk {n : Nat} {π : VarOrder n} {k : Nat} {steps : List (ResStep n)}
    {i : Nat} (hi : inLkMask π k steps i = true) : inDkMask π k steps i = true := by
  dsimp only [inDkMask]; rcases hs : steps[i]? with _ | s <;> [simp [inLkMask, hs] at hi; simp [hi]]
private theorem stage_kSmall_part {n : Nat} {π : VarOrder n} {k : Nat} {steps : List (ResStep n)}
    {p : Nat} (hp : p < steps.length) (hsm : clausePiSmall π k (steps[p]'hp).clause = true) :
    inLkMask π k steps p = true ∨ inUmLkMask π k steps p = true := by
  by_cases hl : inLkMask π k steps p = true
  · exact Or.inl hl
  · right; dsimp only [inUmLkMask]; rw [List.getElem?_eq_getElem hp]; dsimp only
    rw [hsm, Bool.true_and]; exact Bool.not_eq_true' _ |>.mpr (Bool.eq_false_iff.mpr hl)
private theorem stage_dk_par {n : Nat} {π : VarOrder n} {cnf : CNF n} {k : Nat}
    (P : OrdStageProof π cnf k) {i : Nat} (hi : i < P.steps.length)
    (hdi : inDkMask π k P.steps i = true) {v : Fin n} {iL iR : Nat} {c : Clause n}
    (heq : P.steps[i]'hi = .resolve v iL iR c) : iL < P.steps.length ∧ iR < P.steps.length ∧ iL < i ∧ iR < i ∧
      inDkMask π k P.steps iL = true ∧ inDkMask π k P.steps iR = true ∧ k ≤ (π.toFun v).val := by
  have hb := resStepsValid_parents_lt (prev := []) P.valid hi
  rw [List.getElem?_eq_getElem hi, heq] at hb; simp only [List.length_nil, Nat.zero_add] at hb
  have hiL := Nat.lt_trans hb.1 hi; have hiR := Nat.lt_trans hb.2 hi
  have hno : ¬((∃ hL : iL < P.steps.length, clausePiSmall π k (P.steps[iL]'hL).clause = true) ∨
      (∃ hR : iR < P.steps.length, clausePiSmall π k (P.steps[iR]'hR).clause = true)) := fun hor => by
    obtain ⟨_, hkc, _, _, hL_sm, _⟩ :=
      kSmall_parent_implies P.steps P.valid P.nonempty P.last_nil P.connected P.upTo hi heq hor
    dsimp [inDkMask] at hdi; rw [List.getElem?_eq_getElem hi] at hdi
    rcases Bool.or_eq_true _ _ |>.mp hdi with hns | hlk
    · simp only [heq] at hns; dsimp [ResStep.clause] at hns; simp [hkc] at hns
    · dsimp [inLkMask] at hlk; rw [List.getElem?_eq_getElem hi, heq] at hlk; dsimp at hlk
      rw [List.getElem?_eq_getElem hiL] at hlk; dsimp at hlk; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hlk
      rw [hL_sm] at hlk; cases hlk.2
  have hfL := Bool.eq_false_iff.mpr fun h => hno (Or.inl ⟨hiL, h⟩)
  have hfR := Bool.eq_false_iff.mpr fun h => hno (Or.inr ⟨hiR, h⟩)
  have hdk : ∀ {p : Nat} (hp : p < P.steps.length), clausePiSmall π k (P.steps[p]'hp).clause = false →
      inDkMask π k P.steps p = true := fun hp hf => by dsimp [inDkMask]; rw [List.getElem?_eq_getElem hp]; simp [hf]
  have hv_ge : k ≤ (π.toFun v).val := by
    by_contra hlt; obtain ⟨_, _, _, hsL, _⟩ :=
      kSmall_resolve_lt P.steps P.valid P.nonempty P.last_nil P.connected P.upTo hi heq (Nat.lt_of_not_le hlt)
    rw [hsL] at hfL; cases hfL
  exact ⟨hiL, hiR, hb.1, hb.2, hdk hiL hfL, hdk hiR hfR, hv_ge⟩
private theorem stage_umlk_par {n : Nat} {π : VarOrder n} {cnf : CNF n} {k : Nat}
    (P : OrdStageProof π cnf k) {i : Nat} (hi : i < P.steps.length) (hui : inUmLkMask π k P.steps i = true) :
    ∃ v iL iR c, P.steps[i]'hi = .resolve v iL iR c ∧ iL < i ∧ iR < i ∧ (π.toFun v).val < k ∧
      ∃ (hiL : iL < P.steps.length) (hiR : iR < P.steps.length), clausePiSmall π k (P.steps[iL]'hiL).clause = true ∧
      clausePiSmall π k (P.steps[iR]'hiR).clause = true := by
  dsimp [inUmLkMask] at hui; rw [List.getElem?_eq_getElem hi] at hui; dsimp at hui
  rw [Bool.and_eq_true, Bool.not_eq_true'] at hui; cases hs : P.steps[i]'hi with
  | axiomClause c =>
    exfalso; have hlk : inLkMask π k P.steps i = true := by
      dsimp [inLkMask]; rw [List.getElem?_eq_getElem hi, hs]; rw [hs] at hui; exact hui.1
    rw [hlk] at hui; cases hui.2
  | resolve v iL iR c =>
    have hb := resStepsValid_parents_lt (prev := []) P.valid hi
    rw [List.getElem?_eq_getElem hi, hs] at hb; simp only [List.length_nil, Nat.zero_add] at hb
    have hiL := Nat.lt_trans hb.1 hi; have hsL_sm : clausePiSmall π k (P.steps[iL]'hiL).clause = true := by
      by_contra hnf; have hlk : inLkMask π k P.steps i = true := by
        dsimp [inLkMask]; rw [List.getElem?_eq_getElem hi, hs]; dsimp; rw [List.getElem?_eq_getElem hiL]; dsimp
        simp only [Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨by rw [hs] at hui; exact hui.1, Bool.eq_false_iff.mpr hnf⟩
      rw [hlk] at hui; cases hui.2
    obtain ⟨hv_lt, _, hiL', hiR', hsL', hsR'⟩ :=
      kSmall_parent_implies P.steps P.valid P.nonempty P.last_nil P.connected P.upTo hi hs (Or.inl ⟨hiL, hsL_sm⟩)
    exact ⟨v, iL, iR, c, rfl, hb.1, hb.2, hv_lt, hiL', hiR', hsL', hsR'⟩
private def stageStepToD {n : Nat} (π : VarOrder n) (k : Nat) (steps : List (ResStep n)) : Nat → ResStep n → DStep n
  | _, .axiomClause c => .ax c
  | _, .resolve v iL iR c => .res v (countPMask (inDkMask π k steps) iL) (countPMask (inDkMask π k steps) iR) c
private def stageOrig {n : Nat} (π : VarOrder n) (k : Nat) (steps : List (ResStep n)) : List (DStep n) :=
  compressMaskedAux (inDkMask π k steps) (stageStepToD π k steps) 0 steps []
private def stageGsToDAG {n : Nat} (cnf : CNF n) : DStep n → DAGResStep n
  | .ax c => .axiomClause (findAxClause cnf c)
  | .wk p c => .weaken p c
  | .res v iL iR c => .resolve v iL iR c
private def stageMkB2 {n : Nat} (π : VarOrder n) (k : Nat) (xk1 : Fin n)
    (steps : List (ResStep n)) (diff : List (Option (Nat × Lit n))) (i : Nat) (s : ResStep n) : DAGResStep n :=
  let dIdx := countPMask (inDkMask π k steps) i
  match diff[dIdx]? with
  | some (some (wP, litAdd)) => if litAdd.sign then .resolve xk1 dIdx wP s.clause else .resolve xk1 wP dIdx s.clause
  | _ => .weaken dIdx s.clause
private def stageTargetIdx {n : Nat} (π : VarOrder n) (k : Nat) (steps : List (ResStep n)) (p : Nat) : Nat :=
  let dC := countPMask (inDkMask π k steps) steps.length
  if inLkMask π k steps p then dC + countPMask (inLkMask π k steps) p
  else dC + countPMask (inLkMask π k steps) steps.length + countPMask (inUmLkMask π k steps) p
private def stageMkB3 {n : Nat} (π : VarOrder n) (k : Nat) (steps : List (ResStep n)) : Nat → ResStep n → DAGResStep n
  | _, .axiomClause c => .axiomClause c
  | _, .resolve v iL iR c => .resolve v (stageTargetIdx π k steps iL) (stageTargetIdx π k steps iR) c
private def stagePiTilde {n : Nat} (π : VarOrder n) (cnf : CNF n) (k : Nat) (xk1 : Fin n)
    (steps : List (ResStep n)) : List (DAGResStep n) :=
  let orig := stageOrig π k steps; let elimOut := elimOneVarRun π xk1 orig.length orig (List.replicate orig.length none)
  elimOut.1.map (stageGsToDAG cnf) ++
    compressMaskedAux (inLkMask π k steps) (stageMkB2 π k xk1 steps elimOut.2) 0 steps [] ++
    compressMaskedAux (inUmLkMask π k steps) (stageMkB3 π k steps) 0 steps []
private abbrev stageGs {n : Nat} (π : VarOrder n) (k : Nat) (xk1 : Fin n) (steps : List (ResStep n)) : List (DStep n) :=
  let orig := stageOrig π k steps; (elimOneVarRun π xk1 orig.length orig (List.replicate orig.length none)).1
private abbrev stageDiff {n : Nat} (π : VarOrder n) (k : Nat) (xk1 : Fin n)
    (steps : List (ResStep n)) : List (Option (Nat × Lit n)) :=
  let orig := stageOrig π k steps; (elimOneVarRun π xk1 orig.length orig (List.replicate orig.length none)).2
private abbrev stageDC {n : Nat} (π : VarOrder n) (k : Nat) (steps : List (ResStep n)) : Nat :=
  countPMask (inDkMask π k steps) steps.length
private abbrev stageLkC {n : Nat} (π : VarOrder n) (k : Nat) (steps : List (ResStep n)) : Nat :=
  countPMask (inLkMask π k steps) steps.length
private abbrev stageUmC {n : Nat} (π : VarOrder n) (k : Nat) (steps : List (ResStep n)) : Nat :=
  countPMask (inUmLkMask π k steps) steps.length
private theorem stageOrig_cl {n : Nat} {π : VarOrder n} {k : Nat} {steps : List (ResStep n)}
    {i : Nat} (hi : i < steps.length) (hdi : inDkMask π k steps i = true) :
    ((stageOrig π k steps).getD (countPMask (inDkMask π k steps) i) (.ax [])).clause = (steps[i]'hi).clause := by
  have hp := compressMaskedAux_props (inDkMask π k steps) (stageStepToD π k steps) steps
  dsimp [stageOrig]; rw [getD_eq_of_getElem? (hp.2.1 i hi hdi)]; dsimp [stageStepToD]; cases steps[i]'hi <;> rfl
private theorem stageOrig_valid {n : Nat} {π : VarOrder n} {cnf : CNF n} {k : Nat} (P : OrdStageProof π cnf k) :
    dStepsValid π cnf k [] (stageOrig π k P.steps) = true := by
  let orig := stageOrig π k P.steps
  have hp := compressMaskedAux_props (inDkMask π k P.steps) (stageStepToD π k P.steps) P.steps
  refine dStepsValid_of_forall [] orig fun t ht => ?_; obtain ⟨i, hi, hdi, hcm, hget⟩ := hp.2.2 t ht
  have hsi := resStepsValid_step_prop hi P.valid; have hho_i := resStepsHalfOrdered_step_prop hi P.halfOrdered
  rw [List.nil_append, Option.some.inj ((List.getElem?_eq_getElem ht).symm.trans hget)]; cases hs : P.steps[i]'hi with
  | axiomClause c => rw [hs] at hsi; exact hsi
  | resolve v iL iR c =>
    obtain ⟨hiL, hiR, hbL, hbR, hdL, hdR, hvge⟩ := stage_dk_par P hi hdi hs
    have hside : ∀ {p} (hp' : p < P.steps.length) (hdp : inDkMask π k P.steps p = true) (hpb : p < i),
        let ot := (orig.take t).map DStep.clause
        ot[countPMask (inDkMask π k P.steps) p]? = some (P.steps[p]'hp').clause :=
      fun {p} hp' hdp hpb => by
        have hc_lt : countPMask (inDkMask π k P.steps) p < orig.length := hp.1.symm ▸ countPMask_lt_of_mark hp' hdp
        have hgd : (orig[countPMask (inDkMask π k P.steps) p]'hc_lt).clause = (P.steps[p]'hp').clause := by
          rw [← getD_eq_getElem_of_lt orig hc_lt]; exact stageOrig_cl hp' hdp
        dsimp only; rw [List.getElem?_map, List.getElem?_take_of_lt (hcm ▸ countPMask_lt_of_mark hpb hdp),
          List.getElem?_eq_getElem hc_lt, Option.map_some, hgd]
    rw [hs] at hsi hho_i; dsimp [ResStep.isValid, resStepHalfOrdered, List.nil_append] at hsi hho_i
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_take_of_lt hbL, List.getElem?_take_of_lt hbR,
      List.getElem?_eq_getElem hiL, List.getElem?_eq_getElem hiR] at hsi hho_i
    simp only [Option.map_some, Bool.and_eq_true] at hsi
    dsimp [stageStepToD, dStepValid]; rw [hside hiL hdL hbL, hside hiR hdR hbR]
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨⟨hsi.1.1, of_decide_eq_true hsi.1.2⟩, hvge⟩, hsi.2, hho_i⟩
private structure StagePiTildeParts {n : Nat} (π : VarOrder n) (cnf : CNF n) (k : Nat)
    (xk1 : Fin n) (P : OrdStageProof π cnf k) : Prop where
  orig_len : (stageOrig π k P.steps).length = stageDC π k P.steps
  gs_len : (stageGs π k xk1 P.steps).length = stageDC π k P.steps
  diff_len : (stageDiff π k xk1 P.steps).length = stageDC π k P.steps
  pi_len : (stagePiTilde π cnf k xk1 P.steps).length = stageDC π k P.steps + stageLkC π k P.steps + stageUmC π k P.steps
  gs_val : dStepsValid π cnf (k + 1) [] (stageGs π k xk1 P.steps) = true
  diff_prop : ∀ j < stageDC π k P.steps, match optAt (stageDiff π k xk1 P.steps) j with
    | some d => DiffOptProp π k xk1 (stageOrig π k P.steps) (stageGs π k xk1 P.steps)
        (stageDiff π k xk1 P.steps) j ((stageGs π k xk1 P.steps).getD j (.ax [])).clause d
    | none => False
  b1_cl : ∀ {p : Nat} (_hp : p < stageDC π k P.steps) lt,
    lt ∈ ((stagePiTilde π cnf k xk1 P.steps).getD p (.axiomClause [])).clause ↔
      lt ∈ ((stageGs π k xk1 P.steps).getD p (.ax [])).clause
  b1_get : ∀ {p : Nat} (_hp : p < stageDC π k P.steps),
    optAt (stagePiTilde π cnf k xk1 P.steps) p = some (stageGsToDAG cnf ((stageGs π k xk1 P.steps).getD p (.ax [])))
  b2_get : ∀ {i : Nat} (hi : i < P.steps.length), inLkMask π k P.steps i = true →
    optAt (stagePiTilde π cnf k xk1 P.steps) (stageTargetIdx π k P.steps i) =
      some (stageMkB2 π k xk1 P.steps (stageDiff π k xk1 P.steps) i (P.steps[i]'hi))
  b3_get : ∀ {i : Nat} (hi : i < P.steps.length), inUmLkMask π k P.steps i = true →
    optAt (stagePiTilde π cnf k xk1 P.steps) (stageTargetIdx π k P.steps i) =
      some (stageMkB3 π k P.steps i (P.steps[i]'hi))
  b2_rev : ∀ q, stageDC π k P.steps ≤ q → q < stageDC π k P.steps + stageLkC π k P.steps →
    ∃ i, ∃ (hi : i < P.steps.length), inLkMask π k P.steps i = true ∧ stageTargetIdx π k P.steps i = q ∧
      optAt (stagePiTilde π cnf k xk1 P.steps) q =
        some (stageMkB2 π k xk1 P.steps (stageDiff π k xk1 P.steps) i (P.steps[i]'hi))
  b3_rev : ∀ q, stageDC π k P.steps + stageLkC π k P.steps ≤ q →
      q < stageDC π k P.steps + stageLkC π k P.steps + stageUmC π k P.steps →
    ∃ i, ∃ (hi : i < P.steps.length), inUmLkMask π k P.steps i = true ∧ stageTargetIdx π k P.steps i = q ∧
      optAt (stagePiTilde π cnf k xk1 P.steps) q = some (stageMkB3 π k P.steps i (P.steps[i]'hi))
private theorem stagePiTilde_parts {n : Nat} {π : VarOrder n} {cnf : CNF n} {k : Nat}
    {xk1 : Fin n} (hxk : (π.toFun xk1).val = k) (P : OrdStageProof π cnf k) : StagePiTildeParts π cnf k xk1 P := by
  let orig := stageOrig π k P.steps; let gs := stageGs π k xk1 P.steps
  let diff := stageDiff π k xk1 P.steps; let piTilde := stagePiTilde π cnf k xk1 P.steps
  let dC := stageDC π k P.steps; let lkC := stageLkC π k P.steps; let umC := stageUmC π k P.steps
  have horig_p := compressMaskedAux_props (inDkMask π k P.steps) (stageStepToD π k P.steps) P.steps
  have horig_len : orig.length = dC := horig_p.1
  have helim := elimOneVarRun_props π cnf k xk1 hxk orig (stageOrig_valid P)
  have hgs_len : gs.length = dC := helim.1.trans horig_len
  have hdiff_len : diff.length = dC := helim.2.1.trans horig_len
  have hb2_p := compressMaskedAux_props (inLkMask π k P.steps) (stageMkB2 π k xk1 P.steps diff) P.steps
  have hb3_p := compressMaskedAux_props (inUmLkMask π k P.steps) (stageMkB3 π k P.steps) P.steps
  let b1 := gs.map (stageGsToDAG cnf)
  let b2 := compressMaskedAux (inLkMask π k P.steps) (stageMkB2 π k xk1 P.steps diff) 0 P.steps []
  let b3 := compressMaskedAux (inUmLkMask π k P.steps) (stageMkB3 π k P.steps) 0 P.steps []
  have hb1_len : b1.length = dC := (by simp [b1, hgs_len])
  have hb2_len : b2.length = lkC := hb2_p.1; have hb3_len : b3.length = umC := hb3_p.1
  have hpi_len : piTilde.length = dC + lkC + umC := (by
    change (b1 ++ b2 ++ b3).length = _; simp only [List.length_append, hb1_len, hb2_len, hb3_len])
  have hb1_get : ∀ {p : Nat} (_hp : p < dC), optAt piTilde p = some (stageGsToDAG cnf (gs.getD p (.ax []))) :=
    fun {p} hp => by
      have hpg := hgs_len ▸ hp; rw [getD_eq_getElem_of_lt gs hpg]; change optAt (b1 ++ b2 ++ b3) p = _
      dsimp only [optAt]; rw [List.getElem?_append_left (by rw [List.length_append, hb1_len]; omega),
        List.getElem?_append_left (hb1_len ▸ hp), List.getElem?_map, List.getElem?_eq_getElem hpg, Option.map_some]
  have hb1_cl : ∀ {p : Nat} (_hp : p < dC) lt,
      lt ∈ (piTilde.getD p (.axiomClause [])).clause ↔ lt ∈ (gs.getD p (.ax [])).clause := fun {p} hp lt => by
    have hgp := hgs_len ▸ hp; have hpt : p < piTilde.length := hpi_len ▸ by omega
    rw [getD_eq_getElem_of_lt piTilde hpt, Option.some.inj ((List.getElem?_eq_getElem hpt).symm.trans (hb1_get hp)),
      getD_eq_getElem_of_lt gs hgp]; cases hgs_s : gs[p]'hgp with
    | ax c =>
      have hv := dStepsValid_step_prop hgp helim.2.2.1; rw [hgs_s] at hv
      simp only [dStepValid, Bool.and_eq_true] at hv; exact (clauseSetEq_iff.mp (findAxClause_spec hv.2).2 lt).symm
    | wk _ _ | res _ _ _ _ => rfl
  have hnl_of_um : ∀ {i} (hi : i < P.steps.length), inUmLkMask π k P.steps i = true →
      inLkMask π k P.steps i = false := fun hi hui => by
    by_contra hn; dsimp only [inUmLkMask] at hui
    rw [List.getElem?_eq_getElem hi, Bool.eq_true_of_not_eq_false hn] at hui; simp at hui
  have hb2_get : ∀ {i : Nat} (hi : i < P.steps.length), inLkMask π k P.steps i = true →
      optAt piTilde (stageTargetIdx π k P.steps i) = some (stageMkB2 π k xk1 P.steps diff i (P.steps[i]'hi)) :=
    fun {i} hi hli => by
      have hlt := countPMask_lt_of_mark hi hli
      have hidx : stageTargetIdx π k P.steps i = dC + countPMask (inLkMask π k P.steps) i := by
        dsimp [stageTargetIdx]; simp [hli]; rfl
      change optAt (b1 ++ b2 ++ b3) _ = _; dsimp [optAt]; dsimp [dC, lkC, stageDC, stageLkC] at hidx hlt ⊢
      rw [hidx, List.getElem?_append_left (by
          rw [List.length_append, hb1_len, hb2_len]; dsimp [dC, lkC, stageDC, stageLkC]; omega),
        List.getElem?_append_right (hb1_len ▸ Nat.le_add_right _ _), hb1_len, Nat.add_sub_cancel_left]
      exact hb2_p.2.1 i hi hli
  have hb3_get : ∀ {i : Nat} (hi : i < P.steps.length), inUmLkMask π k P.steps i = true →
      optAt piTilde (stageTargetIdx π k P.steps i) = some (stageMkB3 π k P.steps i (P.steps[i]'hi)) :=
    fun {i} hi hui => by
      have hnl := hnl_of_um hi hui
      have hidx : stageTargetIdx π k P.steps i = dC + lkC + countPMask (inUmLkMask π k P.steps) i := by
        dsimp [stageTargetIdx]; simp [hnl]; rfl
      change optAt (b1 ++ b2 ++ b3) _ = _; dsimp [optAt]
      rw [hidx, List.getElem?_append_right (by rw [List.length_append, hb1_len, hb2_len]; omega),
        List.length_append, hb1_len, hb2_len, show dC + lkC + countPMask (inUmLkMask π k P.steps) i - (dC + lkC) =
          countPMask (inUmLkMask π k P.steps) i by omega]; exact hb3_p.2.1 i hi hui
  exact ⟨horig_len, hgs_len, hdiff_len, hpi_len,
    helim.2.2.1, fun j hj => helim.2.2.2 j (horig_len ▸ hj), hb1_cl, hb1_get, hb2_get, hb3_get,
    fun q hq1 hq2 => by
      obtain ⟨i, hi, hli, hcm, _⟩ := hb2_p.2.2 (q - dC) (by rw [hb2_len]; omega)
      have hqt : stageTargetIdx π k P.steps i = q := by
        dsimp [stageTargetIdx]; simp [hli]; dsimp [dC, stageDC] at hq1 hcm ⊢; omega
      exact ⟨i, hi, hli, hqt, hqt ▸ hb2_get hi hli⟩,
    fun q hq1 hq2 => by
      obtain ⟨i, hi, hui, hcm, _⟩ := hb3_p.2.2 (q - (dC + lkC)) (by rw [hb3_len]; omega); have hnl := hnl_of_um hi hui
      have hqt : stageTargetIdx π k P.steps i = q := by
        dsimp [stageTargetIdx]; simp [hnl]; dsimp [dC, lkC, stageDC, stageLkC] at hq1 hcm ⊢; omega
      exact ⟨i, hi, hui, hqt, hqt ▸ hb3_get hi hui⟩⟩
private theorem stageTargetIdx_cl {n : Nat} {π : VarOrder n} {cnf : CNF n} {k : Nat}
    {xk1 : Fin n} (P : OrdStageProof π cnf k) (hp : StagePiTildeParts π cnf k xk1 P)
    {i : Nat} (hi : i < P.steps.length) (hsm : clausePiSmall π k (P.steps[i]'hi).clause = true) :
    stageTargetIdx π k P.steps i < (stagePiTilde π cnf k xk1 P.steps).length ∧
    (optAt (stagePiTilde π cnf k xk1 P.steps) (stageTargetIdx π k P.steps i)).map DAGResStep.clause =
      some (P.steps[i]'hi).clause := by
  have hpi := hp.pi_len; dsimp only [stageDC, stageLkC, stageUmC] at hpi; let diff := stageDiff π k xk1 P.steps
  rcases stage_kSmall_part hi hsm with hl | hu
  · have hlt := countPMask_lt_of_mark hi hl; refine ⟨by dsimp [stageTargetIdx]; simp only [hl, ↓reduceIte]; omega, ?_⟩
    rw [hp.b2_get hi hl, Option.map_some]; dsimp [stageMkB2]
    rcases diff[countPMask (inDkMask π k P.steps) i]? with _ | (_ | ⟨_, _⟩) <;>
      first | rfl | (dsimp; split_ifs <;> rfl)
  · have hnl : inLkMask π k P.steps i = false := by
      by_contra hn; dsimp [inUmLkMask] at hu
      rw [List.getElem?_eq_getElem hi, Bool.eq_true_of_not_eq_false hn] at hu; simp at hu
    have hlt := countPMask_lt_of_mark hi hu
    refine ⟨by dsimp [stageTargetIdx]; simp only [hnl, Bool.false_eq_true, ↓reduceIte]; omega, ?_⟩
    rw [hp.b3_get hi hu, Option.map_some]; dsimp [stageMkB3]; cases P.steps[i]'hi <;> rfl
private theorem stageB2_res_ok {n : Nat} {π : VarOrder n} {k : Nat} {xk1 : Fin n}
    (hxk : (π.toFun xk1).val = k) {cD cW c : Clause n} {litAdd : Lit n}
    (hlvar : litAdd.var = xk1) (hlneg_w : litNeg litAdd ∈ cW)
    (hsm_w : clausePiSmall π k (cW.filter (fun lt => decide (lt ≠ litNeg litAdd))) = true)
    (hw_sub : ∀ lt ∈ cW, lt = litNeg litAdd ∨ lt ∈ c)
    (hgs_d : ∀ lt, lt ∈ cD ↔ lt ∈ c ++ [litAdd]) (hnin_a : litAdd ∉ c) :
    (litAdd.sign = true → exactResValid cD cW xk1 c = true ∧
      clausePiSmall π (π.toFun xk1).val (cW.filter (fun lt => decide (lt ≠ ⟨xk1, false⟩))) = true) ∧
    (litAdd.sign = false → exactResValid cW cD xk1 c = true ∧
      clausePiSmall π (π.toFun xk1).val (cW.filter (fun lt => decide (lt ≠ ⟨xk1, true⟩))) = true) := by
  have hcases : litAdd = ⟨xk1, true⟩ ∨ litAdd = ⟨xk1, false⟩ := by
    rcases litAdd with ⟨v, (_ | _)⟩ <;> dsimp at hlvar <;> subst hlvar <;> simp
  refine ⟨fun hs => ?_, fun hf => ?_⟩
  · have hA : litAdd = ⟨xk1, true⟩ := hcases.elim id (fun h => by rw [h] at hs; cases hs)
    have hlneg_eq : litNeg litAdd = ⟨xk1, false⟩ := (by rw [hA]; rfl)
    refine ⟨exactResValid_iff.mpr ⟨(hgs_d _).mpr (by rw [hA]; simp), hlneg_eq ▸ hlneg_w, fun lt => ?_⟩,
      hxk.symm ▸ hlneg_eq ▸ hsm_w⟩
    rw [hgs_d lt, hA]; constructor
    · intro hl; exact Or.inl ⟨fun he => absurd (he ▸ hl) (hA ▸ hnin_a), by simp [hl]⟩
    · rintro (⟨hne, hm⟩ | ⟨hne, hm⟩)
      · exact (List.mem_append.mp hm).elim id fun h2 => absurd (List.mem_singleton.mp h2) hne
      · exact (hw_sub lt hm).elim (fun he => absurd he (hlneg_eq ▸ hne)) id
  · have hA : litAdd = ⟨xk1, false⟩ := hcases.elim (fun h => by rw [h] at hf; cases hf) id
    have hlneg_eq : litNeg litAdd = ⟨xk1, true⟩ := (by rw [hA]; rfl)
    refine ⟨exactResValid_iff.mpr ⟨hlneg_eq ▸ hlneg_w, (hgs_d _).mpr (by rw [hA]; simp), fun lt => ?_⟩,
      hxk.symm ▸ hlneg_eq ▸ hsm_w⟩
    rw [hgs_d lt, hA]; constructor
    · intro hl; exact Or.inr ⟨fun he => absurd (he ▸ hl) (hA ▸ hnin_a), by simp [hl]⟩
    · rintro (⟨hne, hm⟩ | ⟨hne, hm⟩)
      · exact (hw_sub lt hm).elim (fun he => absurd he (hlneg_eq ▸ hne)) id
      · exact (List.mem_append.mp hm).elim id fun h2 => absurd (List.mem_singleton.mp h2) hne
private theorem stageTargetIdx_lt_of_umlk {n : Nat} {π : VarOrder n} {k : Nat}
    {steps : List (ResStep n)} {i p q : Nat} (hi : i < steps.length)
    (hui : inUmLkMask π k steps i = true) (hqt : stageTargetIdx π k steps i = q)
    (hpi : p < i) (hpm : p < steps.length) (hsm : clausePiSmall π k (steps[p]'hpm).clause = true) :
    stageTargetIdx π k steps p < q := by
  have hnl : inLkMask π k steps i = false := by
    by_contra hn; dsimp [inUmLkMask] at hui
    rw [List.getElem?_eq_getElem hi, Bool.eq_true_of_not_eq_false hn] at hui; simp at hui
  rw [← hqt]; dsimp [stageTargetIdx]; simp only [hnl, Bool.false_eq_true, ↓reduceIte]; cases hlp : inLkMask π k steps p
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hup := (stage_kSmall_part hpm hsm).elim (fun h => by rw [h] at hlp; cases hlp) id
    have := countPMask_lt_of_mark hpi hup; omega
  · simp only [↓reduceIte]; have := countPMask_lt_of_mark hpm hlp; omega
private theorem stagePiTilde_b1_getElem {n : Nat} {π : VarOrder n} {cnf : CNF n} {k : Nat}
    {xk1 : Fin n} (P : OrdStageProof π cnf k) (hp : StagePiTildeParts π cnf k xk1 P)
    {q : Nat} (hq : q < (stagePiTilde π cnf k xk1 P.steps).length) (hq1 : q < stageDC π k P.steps) :
    let piTilde := stagePiTilde π cnf k xk1 P.steps; let gs := stageGs π k xk1 P.steps
    ∃ hq_gs : q < gs.length, piTilde[q]'hq = stageGsToDAG cnf (gs[q]'hq_gs) := by
  have hq_gs : q < (stageGs π k xk1 P.steps).length := (by rw [hp.gs_len]; exact hq1)
  refine ⟨hq_gs, ?_⟩; rw [← getD_eq_getElem_of_lt (stageGs π k xk1 P.steps) hq_gs]
  exact Option.some.inj ((List.getElem?_eq_getElem hq).symm.trans (hp.b1_get hq1))
private theorem stagePiTilde_b2_unfold {n : Nat} {π : VarOrder n} {cnf : CNF n} {k : Nat}
    {xk1 : Fin n} (P : OrdStageProof π cnf k) (hp : StagePiTildeParts π cnf k xk1 P)
    {q : Nat} (hq : q < (stagePiTilde π cnf k xk1 P.steps).length)
    (hq1 : stageDC π k P.steps ≤ q) (hq2 : q < stageDC π k P.steps + stageLkC π k P.steps) :
    let piTilde := stagePiTilde π cnf k xk1 P.steps; let diff := stageDiff π k xk1 P.steps
    ∃ (i : Nat) (hi : i < P.steps.length), inLkMask π k P.steps i = true ∧ stageTargetIdx π k P.steps i = q ∧
      piTilde[q]'hq = stageMkB2 π k xk1 P.steps diff i (P.steps[i]'hi) ∧
      countPMask (inDkMask π k P.steps) i < stageDC π k P.steps ∧ (match diff[countPMask (inDkMask π k P.steps) i]? with
        | some d => DiffOptProp π k xk1 (stageOrig π k P.steps) (stageGs π k xk1 P.steps)
            diff (countPMask (inDkMask π k P.steps) i)
            ((stageGs π k xk1 P.steps).getD (countPMask (inDkMask π k P.steps) i) (.ax [])).clause d
        | none => False) ∧ ((stageOrig π k P.steps).getD (countPMask (inDkMask π k P.steps) i) (.ax [])).clause =
        (P.steps[i]'hi).clause := by
  obtain ⟨i, hi, hli, hqt, hget2⟩ := hp.b2_rev q hq1 hq2
  have hq_eq := Option.some.inj ((List.getElem?_eq_getElem hq).symm.trans
    (by change optAt (stagePiTilde π cnf k xk1 P.steps) q = _; exact hget2))
  have hdIdx_lt : countPMask (inDkMask π k P.steps) i < stageDC π k P.steps :=
    countPMask_lt_of_mark hi (stage_inLk_inDk hli)
  exact ⟨i, hi, hli, hqt, hq_eq, hdIdx_lt, hp.diff_prop _ hdIdx_lt, stageOrig_cl hi (stage_inLk_inDk hli)⟩
private theorem stagePiTilde_b3_unfold {n : Nat} {π : VarOrder n} {cnf : CNF n} {k : Nat}
    {xk1 : Fin n} (P : OrdStageProof π cnf k) (hp : StagePiTildeParts π cnf k xk1 P)
    {q : Nat} (hq : q < (stagePiTilde π cnf k xk1 P.steps).length)
    (hq2 : stageDC π k P.steps + stageLkC π k P.steps ≤ q) : let piTilde := stagePiTilde π cnf k xk1 P.steps
    ∃ (i : Nat) (hi : i < P.steps.length), inUmLkMask π k P.steps i = true ∧ stageTargetIdx π k P.steps i = q ∧
      piTilde[q]'hq = stageMkB3 π k P.steps i (P.steps[i]'hi) ∧
      ∃ v iL iR c, P.steps[i]'hi = .resolve v iL iR c ∧ iL < i ∧ iR < i ∧ (π.toFun v).val < k ∧
        ∃ (hiL : iL < P.steps.length) (hiR : iR < P.steps.length), clausePiSmall π k (P.steps[iL]'hiL).clause = true ∧
          clausePiSmall π k (P.steps[iR]'hiR).clause = true := by
  have hpi := hp.pi_len; obtain ⟨i, hi, hui, hqt, hget3⟩ := hp.b3_rev q hq2 (hpi ▸ hq)
  have hq_eq := Option.some.inj ((List.getElem?_eq_getElem hq).symm.trans
    (by change optAt (stagePiTilde π cnf k xk1 P.steps) q = _; exact hget3))
  exact ⟨i, hi, hui, hqt, hq_eq, stage_umlk_par P hi hui⟩
private theorem stagePiTilde_valid_halfOrdered {n : Nat} {π : VarOrder n} {cnf : CNF n} {k : Nat}
    {xk1 : Fin n} (hxk : (π.toFun xk1).val = k) (P : OrdStageProof π cnf k) (hp : StagePiTildeParts π cnf k xk1 P) :
    let piTilde := stagePiTilde π cnf k xk1 P.steps
    dagStepsValid cnf [] piTilde = true ∧ dagStepsHalfOrdered π [] piTilde = true := by
  intro piTilde; let gs := stageGs π k xk1 P.steps
  let diff := stageDiff π k xk1 P.steps; let dC := stageDC π k P.steps; let lkC := stageLkC π k P.steps
  have hv_for : ∀ q (hq : q < piTilde.length),
      (piTilde[q]'hq).isValid cnf ((piTilde.take q).map DAGResStep.clause) = true ∧
      dagStepHalfOrdered π ((piTilde.take q).map DAGResStep.clause) (piTilde[q]'hq) = true := by
    intro q hq; let pTake := (piTilde.take q).map DAGResStep.clause
    have hpTake_get : ∀ {p : Nat} (hpq : p < q),
        pTake[p]? = some (piTilde[p]'(Nat.lt_trans hpq hq)).clause := fun hpq => by
      dsimp [pTake]; rw [List.getElem?_map, List.getElem?_take_of_lt hpq,
        List.getElem?_eq_getElem (Nat.lt_trans hpq hq), Option.map_some]
    have hb1_p : ∀ {p} (_ : p < dC) (hpq : p < q) lt,
        lt ∈ pTake.getD p [] ↔ lt ∈ (gs.getD p (.ax [])).clause := fun hpC hpq lt => by
      rw [getD_eq_of_getElem? (hpTake_get hpq), ← getD_eq_getElem_of_lt piTilde (Nat.lt_trans hpq hq)]
      exact hp.b1_cl hpC lt
    have htake_lt : ∀ {a : Nat}, a < q → a < pTake.length := fun _ => by rw [List.length_map, List.length_take]; omega
    by_cases hq1 : q < dC
    · obtain ⟨hq_gs, hget_q⟩ := stagePiTilde_b1_getElem P hp hq hq1; rw [hget_q]; cases hgq : gs[q]'hq_gs with
      | ax c => have hgv := dStepsValid_step_prop hq_gs hp.gs_val; rw [hgq] at hgv
                simp only [dStepValid, Bool.and_eq_true] at hgv; exact ⟨decide_eq_true (findAxClause_spec hgv.2).1, rfl⟩
      | wk p c =>
        obtain ⟨hpar, _, _, hsub⟩ := dStepValid_wk_extract hp.gs_val hq_gs hgq
        dsimp [stageGsToDAG, DAGResStep.isValid, dagStepHalfOrdered]; rw [hpTake_get hpar]
        exact ⟨List.all_eq_true.mpr fun lt hlt => decide_eq_true
          (hsub lt ((hp.b1_cl (Nat.lt_trans hpar hq1) lt).mp (by rwa [getD_eq_getElem_of_lt piTilde]))), rfl⟩
      | res v iL iR c =>
        obtain ⟨hiL, hiR, _, _, _, hex, hho, _⟩ := dStepValid_res_extract hp.gs_val hq_gs hgq; dsimp [stageGsToDAG]
        have hmemL := hb1_p (Nat.lt_trans hiL hq1) hiL; have hmemR := hb1_p (Nat.lt_trans hiR hq1) hiR
        have hep : exactResValid (pTake.getD iL []) (pTake.getD iR []) v c = true :=
          exactResValid_iff.mpr ⟨(hmemL _).mpr (exactResValid_pivots hex).1, (hmemR _).mpr (exactResValid_pivots hex).2,
            fun lt => by rw [exactResValid_mem_iff hex lt, hmemL lt, hmemR lt]⟩
        refine ⟨exactResValid_to_dagStep cnf pTake v iL iR c (htake_lt hiL) (htake_lt hiR) hep, ?_⟩
        have hside : ∀ {idx} (_ : idx < q) {pLit : Lit n}
            (hmem : ∀ lt, lt ∈ pTake.getD idx [] ↔ lt ∈ (gs.getD idx (.ax [])).clause),
            clausePiSmall π (π.toFun v).val
              ((gs.getD idx (.ax [])).clause.filter (fun lt => decide (lt ≠ pLit))) = true →
            clausePiSmall π (π.toFun v).val ((pTake.getD idx []).filter (fun lt => decide (lt ≠ pLit))) = true :=
          fun _ _ hmem hs => clausePiSmall_iff.mpr fun lt hlt => by
            simp only [List.mem_filter, decide_eq_true_eq] at hlt
            exact clausePiSmall_iff.mp hs lt (List.mem_filter.mpr ⟨(hmem lt).mp hlt.1, decide_eq_true hlt.2⟩)
        dsimp [dagStepHalfOrdered]; rw [hpTake_get hiL, hpTake_get hiR, Bool.or_eq_true]
        rw [← getD_eq_of_getElem? (hpTake_get hiL), ← getD_eq_of_getElem? (hpTake_get hiR)]
        exact hho.elim (fun hL => Or.inl (hside hiL hmemL hL)) (fun hR => Or.inr (hside hiR hmemR hR))
    · by_cases hq2 : q < dC + lkC
      · obtain ⟨i, _, _, _, hq_eq, hdIdx_lt, hd_spec, horig_eq_s⟩ :=
          stagePiTilde_b2_unfold P hp hq (Nat.le_of_not_lt hq1) hq2
        let dIdx := countPMask (inDkMask π k P.steps) i; rw [hq_eq]; dsimp [stageMkB2]; cases hdiff : diff[dIdx]? with
        | none => rw [hdiff] at hd_spec; exact False.elim hd_spec
        | some opt => cases opt with
          | none =>
            rw [hdiff] at hd_spec; dsimp [DiffOptProp] at hd_spec
            dsimp [DAGResStep.isValid, dagStepHalfOrdered]; rw [hpTake_get (by omega : dIdx < q)]
            refine ⟨List.all_eq_true.mpr fun lt hlt => decide_eq_true ?_, rfl⟩
            have hlt' := (hp.b1_cl hdIdx_lt lt).mp (by rwa [getD_eq_getElem_of_lt piTilde (by omega)])
            rw [hd_spec, horig_eq_s] at hlt'; exact hlt'
          | some p0 =>
            rcases p0 with ⟨wP, litAdd⟩; rw [hdiff] at hd_spec; dsimp only [DiffOptProp, DiffSomeProp] at hd_spec
            obtain ⟨hwP, _, hlvar, hlneg_w, hsm_w, hw_sub, hgs_d, hnin_a, _⟩ := hd_spec
            rw [horig_eq_s] at hw_sub hgs_d hnin_a; have hwP_lt := Nat.lt_trans hwP hdIdx_lt
            have hdq : dIdx < q := (by omega); have hwq : wP < q := (by omega)
            have hcW_eq := hb1_p hwP_lt hwq; have hb2_ok := stageB2_res_ok hxk hlvar ((hcW_eq _).mpr hlneg_w)
              (clausePiSmall_iff.mpr fun lt hlt => by
                simp only [List.mem_filter, decide_eq_true_eq] at hlt
                exact clausePiSmall_iff.mp hsm_w lt (List.mem_filter.mpr ⟨(hcW_eq lt).mp hlt.1, decide_eq_true hlt.2⟩))
              (fun lt hl => hw_sub lt ((hcW_eq lt).mp hl)) (fun lt => by rw [hb1_p hdIdx_lt hdq lt, hgs_d]) hnin_a
            by_cases hsig : litAdd.sign = true
            · simp only [hsig, ↓reduceIte]
              refine ⟨exactResValid_to_dagStep cnf pTake xk1 dIdx wP _
                (htake_lt hdq) (htake_lt hwq) (hb2_ok.1 hsig).1, ?_⟩
              dsimp [dagStepHalfOrdered]; rw [hpTake_get hdq, hpTake_get hwq, Bool.or_eq_true]
              exact Or.inr (by rw [← getD_eq_of_getElem? (hpTake_get hwq)]; exact (hb2_ok.1 hsig).2)
            · have hsf := Bool.eq_false_iff.mpr hsig; simp only [hsf, Bool.false_eq_true, ↓reduceIte]
              refine ⟨exactResValid_to_dagStep cnf pTake xk1 wP dIdx _
                (htake_lt hwq) (htake_lt hdq) (hb2_ok.2 hsf).1, ?_⟩
              dsimp [dagStepHalfOrdered]; rw [hpTake_get hwq, hpTake_get hdq, Bool.or_eq_true]
              exact Or.inl (by rw [← getD_eq_of_getElem? (hpTake_get hwq)]; exact (hb2_ok.2 hsf).2)
      · obtain ⟨i, hi, hui, hqt, hq_eq, v, iL, iR, c, heq_s, hbL, hbR, _, hiL, hiR, hsmL, hsmR⟩ :=
          stagePiTilde_b3_unfold P hp hq (Nat.le_of_not_lt hq2)
        have hp_get : ∀ {p} (hpi : p < i) (hpm : p < P.steps.length), clausePiSmall π k (P.steps[p]'hpm).clause = true →
            pTake[stageTargetIdx π k P.steps p]? = some (P.steps[p]'hpm).clause := fun hpi hpm hsm_p => by
          rw [hpTake_get (stageTargetIdx_lt_of_umlk hi hui hqt hpi hpm hsm_p)]
          have htg := stageTargetIdx_cl P hp hpm hsm_p; have hm := htg.2; dsimp [optAt] at hm
          rwa [List.getElem?_eq_getElem htg.1, Option.map_some] at hm
        have hpL := hp_get hbL hiL hsmL; have hpR := hp_get hbR hiR hsmR
        have hsi := resStepsValid_step_prop hi P.valid; have hho_i := resStepsHalfOrdered_step_prop hi P.halfOrdered
        rw [heq_s] at hsi hho_i; dsimp [ResStep.isValid, resStepHalfOrdered, List.nil_append] at hsi hho_i
        rw [List.getElem?_map, List.getElem?_map, List.getElem?_take_of_lt hbL, List.getElem?_take_of_lt hbR,
          List.getElem?_eq_getElem hiL, List.getElem?_eq_getElem hiR] at hsi hho_i
        simp only [Option.map_some, Bool.and_eq_true] at hsi; rw [hq_eq, heq_s]; dsimp [stageMkB3]
        refine ⟨exactResValid_to_dagStep cnf pTake v _ _ c
          (htake_lt (stageTargetIdx_lt_of_umlk hi hui hqt hbL hiL hsmL))
          (htake_lt (stageTargetIdx_lt_of_umlk hi hui hqt hbR hiR hsmR))
          (by rw [getD_eq_of_getElem? hpL, getD_eq_of_getElem? hpR]; exact hsi.2), ?_⟩
        dsimp [dagStepHalfOrdered]; rw [hpL, hpR]; exact hho_i
  exact ⟨dagStepsValid_of_forall cnf [] piTilde fun q hq => by simpa using (hv_for q hq).1,
    dagStepsHalfOrdered_of_forall π [] piTilde fun q hq => by simpa using (hv_for q hq).2⟩
private theorem stagePiTilde_rv_bound {n : Nat} {π : VarOrder n} {cnf : CNF n} {k : Nat}
    {xk1 : Fin n} (hxk : (π.toFun xk1).val = k) (P : OrdStageProof π cnf k) (hp : StagePiTildeParts π cnf k xk1 P)
    (q : Nat) (hq : q < (stagePiTilde π cnf k xk1 P.steps).length) :
    let piTilde := stagePiTilde π cnf k xk1 P.steps; let rvTilde := dagResolvedVarsRun [] piTilde
    let dC := countPMask (inDkMask π k P.steps) P.steps.length
    let lkC := countPMask (inLkMask π k P.steps) P.steps.length
    (q < dC → ∀ u ∈ rvTilde.getD q [], k + 1 ≤ (π.toFun u).val) ∧
    (dC ≤ q → q < dC + lkC → ∀ u ∈ rvTilde.getD q [], k ≤ (π.toFun u).val) ∧
    (∀ i (_hi : i < P.steps.length), inUmLkMask π k P.steps i = true →
      q = stageTargetIdx π k P.steps i → ∀ u ∈ rvTilde.getD q [],
        k ≤ (π.toFun u).val ∨ u ∈ (resResolvedVarsRun [] P.steps).getD i []) := by
  let piTilde := stagePiTilde π cnf k xk1 P.steps; let gs := stageGs π k xk1 P.steps
  let diff := stageDiff π k xk1 P.steps; let dC := stageDC π k P.steps; let lkC := stageLkC π k P.steps
  induction q using Nat.strong_induction_on with
  | h q ih =>
    dsimp only; rw [dagResolvedVarsRun_at piTilde hq]
    refine ⟨fun hq1 u hu => ?_, fun hq1 hq2 u hu => ?_, fun i hi hui hqi u hu => ?_⟩
    · obtain ⟨hq_gs, hget_q⟩ := stagePiTilde_b1_getElem P hp hq hq1; rw [hget_q] at hu; cases hgq : gs[q]'hq_gs with
      | ax _ => rw [hgq] at hu; cases hu
      | wk p _ =>
        have hpar := (dStepValid_wk_extract hp.gs_val hq_gs hgq).1; rw [hgq] at hu
        dsimp [stageGsToDAG, dagStepResolvedVars] at hu
        rw [dagResolvedVarsRun_take_getD piTilde hpar (Nat.le_of_lt hq)] at hu
        exact (ih p hpar (Nat.lt_trans hpar hq)).1 (Nat.lt_trans hpar hq1) u hu
      | res v iL iR _ =>
        obtain ⟨hiL, hiR, _, _, hkv, _⟩ := dStepValid_res_extract hp.gs_val hq_gs hgq; rw [hgq] at hu
        dsimp [stageGsToDAG, dagStepResolvedVars] at hu
        rw [dagResolvedVarsRun_take_getD piTilde hiL (Nat.le_of_lt hq),
          dagResolvedVarsRun_take_getD piTilde hiR (Nat.le_of_lt hq)] at hu
        exact (List.mem_cons.mp hu).elim (fun he => he ▸ hkv) fun hm => (List.mem_append.mp hm).elim
          (fun hL => (ih iL hiL (Nat.lt_trans hiL hq)).1 (Nat.lt_trans hiL hq1) u hL)
          (fun hR => (ih iR hiR (Nat.lt_trans hiR hq)).1 (Nat.lt_trans hiR hq1) u hR)
    · obtain ⟨i, hi, _, _, hq_eq, hdIdx_lt, hd_spec, _⟩ := stagePiTilde_b2_unfold P hp hq hq1 hq2
      let dIdx := countPMask (inDkMask π k P.steps) i; rw [hq_eq] at hu; dsimp [stageMkB2] at hu
      cases hdiff : diff[dIdx]? with
      | none => rw [hdiff] at hd_spec; exact False.elim hd_spec
      | some opt => cases opt with
        | none =>
          rw [hdiff] at hu; dsimp [dagStepResolvedVars] at hu; have hdq := Nat.lt_of_lt_of_le hdIdx_lt hq1
          rw [dagResolvedVarsRun_take_getD piTilde hdq (Nat.le_of_lt hq)] at hu
          exact Nat.le_trans (Nat.le_succ _) ((ih _ hdq (Nat.lt_trans hdq hq)).1 hdIdx_lt u hu)
        | some p0 =>
          rcases p0 with ⟨wP, litAdd⟩; rw [hdiff] at hd_spec hu
          dsimp only [DiffOptProp, DiffSomeProp] at hd_spec; dsimp only at hu
          have hwP_lt := Nat.lt_trans hd_spec.1 hdIdx_lt
          have hdq := Nat.lt_of_lt_of_le hdIdx_lt hq1; have hwq := Nat.lt_of_lt_of_le hwP_lt hq1
          have hmrg : ∀ {a b : Nat}, a < dC → b < dC → a < q → b < q → u ∈ xk1 ::
              ((dagResolvedVarsRun [] (piTilde.take q)).getD a [] ++
                (dagResolvedVarsRun [] (piTilde.take q)).getD b []) → k ≤ (π.toFun u).val :=
            fun ha hb haq hbq hm => by
              rw [dagResolvedVarsRun_take_getD piTilde haq (Nat.le_of_lt hq),
                dagResolvedVarsRun_take_getD piTilde hbq (Nat.le_of_lt hq)] at hm
              exact (List.mem_cons.mp hm).elim (fun he => he ▸ Nat.le_of_eq hxk.symm) fun hm' =>
                (List.mem_append.mp hm').elim
                  (fun h1 => Nat.le_trans (Nat.le_succ _) ((ih _ haq (Nat.lt_trans haq hq)).1 ha u h1))
                  (fun h2 => Nat.le_trans (Nat.le_succ _) ((ih _ hbq (Nat.lt_trans hbq hq)).1 hb u h2))
          split_ifs at hu <;> dsimp [dagStepResolvedVars] at hu
          · exact hmrg hdIdx_lt hwP_lt hdq hwq hu
          · exact hmrg hwP_lt hdIdx_lt hwq hdq hu
    · have hq_eq := Option.some.inj ((List.getElem?_eq_getElem hq).symm.trans
        (by change optAt (stagePiTilde π cnf k xk1 P.steps) q = _; rw [hqi]; exact hp.b3_get hi hui))
      obtain ⟨v, iL, iR, c, heq_s, hbL, hbR, _, hiL, hiR, hsmL, hsmR⟩ := stage_umlk_par P hi hui
      rw [hq_eq, heq_s] at hu; dsimp [stageMkB3, dagStepResolvedVars] at hu
      rw [resResolvedVarsRun_at P.steps hi, heq_s]; dsimp [resStepResolvedVars]
      refine (List.mem_cons.mp hu).elim (fun he => he ▸ Or.inr List.mem_cons_self) fun hm => ?_
      have hside : ∀ {p} (_ : p < i) (hpm : p < P.steps.length), clausePiSmall π k (P.steps[p]'hpm).clause = true →
          u ∈ (dagResolvedVarsRun [] (piTilde.take q)).getD (stageTargetIdx π k P.steps p) [] →
          k ≤ (π.toFun u).val ∨ u ∈ (resResolvedVarsRun [] P.steps).getD p [] := fun {p} hp_i hpm hsm_p hu_p => by
        have htp := stageTargetIdx_lt_of_umlk hi hui hqi.symm hp_i hpm hsm_p
        rw [dagResolvedVarsRun_take_getD piTilde htp (Nat.le_of_lt hq)] at hu_p
        rcases stage_kSmall_part hpm hsm_p with hl_p | hu_p'
        · exact Or.inl ((ih _ htp (Nat.lt_trans htp hq)).2.1 (by dsimp [stageTargetIdx, dC, stageDC]; simp [hl_p])
            (by dsimp [stageTargetIdx, dC, lkC, stageDC, stageLkC]; simp [hl_p]; exact countPMask_lt_of_mark hpm hl_p)
            u hu_p)
        · exact (ih _ htp (Nat.lt_trans htp hq)).2.2 p hpm hu_p' rfl u hu_p
      exact (List.mem_append.mp hm).elim
        (fun hL => (hside hbL hiL hsmL hL).elim Or.inl fun hr => Or.inr (List.mem_cons_of_mem _
          (List.mem_append_left _ (by rwa [resResolvedVarsRun_take_getD P.steps hbL (Nat.le_of_lt hi)]))))
        (fun hR => (hside hbR hiR hsmR hR).elim Or.inl fun hr => Or.inr (List.mem_cons_of_mem _
          (List.mem_append_right _ (by rwa [resResolvedVarsRun_take_getD P.steps hbR (Nat.le_of_lt hi)]))))
private theorem stagePiTilde_rv_umlk_side {n : Nat} {π : VarOrder n} {cnf : CNF n} {k : Nat}
    {xk1 : Fin n} (hxk : (π.toFun xk1).val = k) (P : OrdStageProof π cnf k)
    (hp : StagePiTildeParts π cnf k xk1 P) {u : Fin n} {p q : Nat} (hq : q < (stagePiTilde π cnf k xk1 P.steps).length)
    (hpm : p < P.steps.length) (hsm_p : clausePiSmall π k (P.steps[p]'hpm).clause = true)
    (htp : stageTargetIdx π k P.steps p < q)
    (hu_p : u ∈ (dagResolvedVarsRun [] (stagePiTilde π cnf k xk1 P.steps)).getD (stageTargetIdx π k P.steps p) []) :
    k ≤ (π.toFun u).val ∨ u ∈ (resResolvedVarsRun [] P.steps).getD p [] := by
  let dC := stageDC π k P.steps; let lkC := stageLkC π k P.steps; rcases stage_kSmall_part hpm hsm_p with hl_p | hu_p'
  · exact Or.inl ((stagePiTilde_rv_bound hxk P hp _ (Nat.lt_trans htp hq)).2.1
      (by dsimp [stageTargetIdx, dC, stageDC]; simp [hl_p])
      (by dsimp [stageTargetIdx, dC, lkC, stageDC, stageLkC]; simp [hl_p]; exact countPMask_lt_of_mark hpm hl_p)
      u hu_p)
  · exact (stagePiTilde_rv_bound hxk P hp _ (Nat.lt_trans htp hq)).2.2 p hpm hu_p' rfl u hu_p
private theorem stagePiTilde_orderedUpTo {n : Nat} {π : VarOrder n} {cnf : CNF n} {k : Nat}
    {xk1 : Fin n} (hxk : (π.toFun xk1).val = k) (P : OrdStageProof π cnf k) (hp : StagePiTildeParts π cnf k xk1 P) :
    dagStepsOrderedUpTo π (k + 1) [] (stagePiTilde π cnf k xk1 P.steps) = true := by
  let piTilde := stagePiTilde π cnf k xk1 P.steps; let gs := stageGs π k xk1 P.steps
  let diff := stageDiff π k xk1 P.steps; let dC := stageDC π k P.steps; let lkC := stageLkC π k P.steps
  refine dagStepsOrderedUpTo_of_forall π (k + 1) [] piTilde fun q hq => ?_
  have h_b1_ge : ∀ {p₁ p₂ : Nat}, p₁ < dC → p₂ < dC → p₁ < q → p₂ < q →
      ∀ u ∈ (dagResolvedVarsRun [] (piTilde.take q)).getD p₁ [] ++
        (dagResolvedVarsRun [] (piTilde.take q)).getD p₂ [], k + 1 ≤ (π.toFun u).val :=
    fun hp1 hp2 hpq1 hpq2 u hu => by
      rw [List.mem_append, dagResolvedVarsRun_take_getD piTilde hpq1 (Nat.le_of_lt hq),
        dagResolvedVarsRun_take_getD piTilde hpq2 (Nat.le_of_lt hq)] at hu
      exact hu.elim (fun h => (stagePiTilde_rv_bound hxk P hp _ (Nat.lt_trans hpq1 hq)).1 hp1 u h)
        (fun h => (stagePiTilde_rv_bound hxk P hp _ (Nat.lt_trans hpq2 hq)).1 hp2 u h)
  by_cases hq1 : q < dC
  · obtain ⟨hq_gs, hget_q⟩ := stagePiTilde_b1_getElem P hp hq hq1; rw [hget_q]; cases hgq : gs[q]'hq_gs with
    | ax _ | wk _ _ => rfl
    | res v iL iR _ =>
      obtain ⟨hiL, hiR, _⟩ := dStepValid_res_extract hp.gs_val hq_gs hgq
      dsimp [stageGsToDAG, dagStepOrderedUpTo]; rw [List.all_eq_true]; intro u hu
      have := h_b1_ge (Nat.lt_trans hiL hq1) (Nat.lt_trans hiR hq1) hiL hiR u hu
      simp [show ¬(π.toFun u).val < k + 1 by omega]
  · by_cases hq2 : q < dC + lkC
    · obtain ⟨i, _, _, _, hq_eq, hdIdx_lt, hd_spec, _⟩ := stagePiTilde_b2_unfold P hp hq (Nat.le_of_not_lt hq1) hq2
      let dIdx := countPMask (inDkMask π k P.steps) i; rw [hq_eq]; dsimp [stageMkB2]; cases hdiff : diff[dIdx]? with
      | none => rw [hdiff] at hd_spec; exact False.elim hd_spec
      | some opt => cases opt with
        | none => rfl
        | some p0 =>
          rcases p0 with ⟨wP, litAdd⟩; rw [hdiff] at hd_spec; dsimp only [DiffOptProp, DiffSomeProp] at hd_spec
          have hwP_lt := Nat.lt_trans hd_spec.1 hdIdx_lt; have hq1' := Nat.le_of_not_lt hq1
          have hdq := Nat.lt_of_lt_of_le hdIdx_lt hq1'; have hwq := Nat.lt_of_lt_of_le hwP_lt hq1'
          by_cases hsig : litAdd.sign = true
          · simp only [hsig, ↓reduceIte, dagStepOrderedUpTo, List.all_eq_true]; intro u hu
            have := h_b1_ge hdIdx_lt hwP_lt hdq hwq u hu; simp [show ¬(π.toFun u).val < k + 1 by omega]
          · simp only [Bool.eq_false_iff.mpr hsig, Bool.false_eq_true, ↓reduceIte,
              dagStepOrderedUpTo, List.all_eq_true]; intro u hu
            have := h_b1_ge hwP_lt hdIdx_lt hwq hdq u hu; simp [show ¬(π.toFun u).val < k + 1 by omega]
    · obtain ⟨i, hi, hui, hqt, hq_eq, v, iL, iR, c, heq_s, hbL, hbR, _, hiL, hiR, hsmL, hsmR⟩ :=
        stagePiTilde_b3_unfold P hp hq (Nat.le_of_not_lt hq2)
      have hou_i := resStepsOrderedUpTo_step_prop hi P.upTo
      rw [heq_s] at hou_i; dsimp [resStepOrderedUpTo] at hou_i; rw [List.all_eq_true] at hou_i
      rw [hq_eq, heq_s]; dsimp [stageMkB3, dagStepOrderedUpTo]; rw [List.all_eq_true]; intro u hu
      have htL := stageTargetIdx_lt_of_umlk hi hui hqt hbL hiL hsmL
      have htR := stageTargetIdx_lt_of_umlk hi hui hqt hbR hiR hsmR
      rw [List.mem_append, dagResolvedVarsRun_take_getD piTilde htL (Nat.le_of_lt hq),
        dagResolvedVarsRun_take_getD piTilde htR (Nat.le_of_lt hq)] at hu
      have hor : k ≤ (π.toFun u).val ∨ u ∈ (resResolvedVarsRun [] (P.steps.take i)).getD iL [] ++
            (resResolvedVarsRun [] (P.steps.take i)).getD iR [] := hu.elim
          (fun hL => (stagePiTilde_rv_umlk_side hxk P hp hq hiL hsmL htL hL).elim Or.inl fun hr =>
            Or.inr (List.mem_append_left _ (by rwa [resResolvedVarsRun_take_getD P.steps hbL (Nat.le_of_lt hi)])))
          (fun hR => (stagePiTilde_rv_umlk_side hxk P hp hq hiR hsmR htR hR).elim Or.inl fun hr =>
            Or.inr (List.mem_append_right _ (by rwa [resResolvedVarsRun_take_getD P.steps hbR (Nat.le_of_lt hi)])))
      rcases hor with _ | hr_mem
      · simp [show (π.toFun v).val < (π.toFun u).val by omega]
      · have h1 := hou_i u hr_mem
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at h1
        simp [show (π.toFun v).val < (π.toFun u).val by rcases h1 with h | h <;> omega]
private theorem stagePiTilde_ge_dCount_small {n : Nat} {π : VarOrder n} {cnf : CNF n} {k : Nat}
    {xk1 : Fin n} (hxk : (π.toFun xk1).val = k) (P : OrdStageProof π cnf k) (hp : StagePiTildeParts π cnf k xk1 P)
    {y : Nat} (hy : y < (stagePiTilde π cnf k xk1 P.steps).length)
    (hdy : countPMask (inDkMask π k P.steps) P.steps.length ≤ y) : let piTilde := stagePiTilde π cnf k xk1 P.steps
    clausePiSmall π (k + 1) (piTilde[y]'hy).clause = true ∧ (∀ c₀, piTilde[y]'hy = .axiomClause c₀ → False) ∧
    (∀ v iL iR c₀, piTilde[y]'hy = .resolve v iL iR c₀ → ∃ (hiL : iL < piTilde.length) (hiR : iR < piTilde.length),
        clausePiSmall π (k + 1) (piTilde[iL]'hiL).clause = true ∧
        clausePiSmall π (k + 1) (piTilde[iR]'hiR).clause = true) := by
  intro piTilde; let diff := stageDiff π k xk1 P.steps; let dC := stageDC π k P.steps; let lkC := stageLkC π k P.steps
  by_cases hy2 : y < dC + lkC
  · obtain ⟨i, hi, hli, _, hy_eq, hdIdx_lt, hd_spec, horig_eq_s⟩ := stagePiTilde_b2_unfold P hp hy hdy hy2
    have hsm_i : clausePiSmall π k (P.steps[i]'hi).clause = true := by
      dsimp [inLkMask] at hli; rw [List.getElem?_eq_getElem hi] at hli
      cases hs : P.steps[i]'hi <;> rw [hs] at hli <;> simp only [Bool.and_eq_true] at hli ⊢ <;>
        first | exact hli | exact hli.1
    have hsm_i1 := clausePiSmall_mono (Nat.le_succ _) (fun _ h => h) hsm_i
    let dIdx := countPMask (inDkMask π k P.steps) i; rw [hy_eq]; dsimp [stageMkB2]; cases hdiff : diff[dIdx]? with
    | none => rw [hdiff] at hd_spec; exact False.elim hd_spec
    | some opt => cases opt with
      | none => refine ⟨hsm_i1, (fun _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
      | some p0 =>
        rcases p0 with ⟨wP, litAdd⟩; rw [hdiff] at hd_spec; dsimp only [DiffOptProp, DiffSomeProp] at hd_spec
        dsimp only; obtain ⟨hwP, _, hlvar, _, hsm_w, _, hgs_d, _, _⟩ := hd_spec
        rw [horig_eq_s] at hgs_d; have hwP_lt := Nat.lt_trans hwP hdIdx_lt
        have hdIdx_pi : dIdx < piTilde.length := (by dsimp [piTilde]; dsimp [dC, stageDC] at hdIdx_lt; omega)
        have hwP_pi : wP < piTilde.length := (by dsimp [piTilde]; dsimp [dC, stageDC] at hwP_lt; omega)
        have hsm_d : clausePiSmall π (k + 1) (piTilde[dIdx]'hdIdx_pi).clause = true :=
          clausePiSmall_iff.mpr fun lt _ => by
            have h1 := (hp.b1_cl hdIdx_lt lt).mp (by rwa [getD_eq_getElem_of_lt piTilde hdIdx_pi])
            rw [hgs_d, List.mem_append, List.mem_singleton] at h1
            exact h1.elim (clausePiSmall_iff.mp hsm_i1 lt) fun hl => by rw [hl, hlvar, hxk]; exact Nat.lt_succ_self _
        have hsm_w1 : clausePiSmall π (k + 1) (piTilde[wP]'hwP_pi).clause = true := clausePiSmall_iff.mpr fun lt _ => by
          have h1 := (hp.b1_cl hwP_lt lt).mp (by rwa [getD_eq_getElem_of_lt piTilde hwP_pi])
          by_cases he : lt = litNeg litAdd
          · rw [he, show (litNeg litAdd).var = xk1 by simpa [litNeg] using hlvar, hxk]; exact Nat.lt_succ_self _
          · exact Nat.lt_succ_of_lt (clausePiSmall_iff.mp hsm_w lt (List.mem_filter.mpr ⟨h1, decide_eq_true he⟩))
        refine ⟨(by split_ifs <;> exact hsm_i1), (fun _ h => by split_ifs at h), fun _ _ _ _ h => by split_ifs at h <;>
          cases h <;> first | exact ⟨hdIdx_pi, hwP_pi, hsm_d, hsm_w1⟩ | exact ⟨hwP_pi, hdIdx_pi, hsm_w1, hsm_d⟩⟩
  · obtain ⟨i, hi, hui, _, hy_eq, v, iL, iR, c, heq_s, _, _, _, hiL, hiR, hsmL, hsmR⟩ :=
      stagePiTilde_b3_unfold P hp hy (Nat.le_of_not_lt hy2)
    have hsm_i : clausePiSmall π k (P.steps[i]'hi).clause = true := by
      dsimp [inUmLkMask] at hui; rw [List.getElem?_eq_getElem hi, Bool.and_eq_true] at hui; exact hui.1
    have h_side : ∀ {p} (hpm : p < P.steps.length), clausePiSmall π k (P.steps[p]'hpm).clause = true →
        ∃ ht : stageTargetIdx π k P.steps p < piTilde.length,
          clausePiSmall π (k + 1) (piTilde[stageTargetIdx π k P.steps p]'ht).clause = true := fun {p} hpm hsm_p => by
      have htg := stageTargetIdx_cl P hp hpm hsm_p; have hm := htg.2; dsimp [optAt] at hm
      rw [List.getElem?_eq_getElem htg.1, Option.map_some, Option.some.injEq] at hm
      exact ⟨htg.1, by rw [hm]; exact clausePiSmall_mono (Nat.le_succ _) (fun _ h => h) hsm_p⟩
    obtain ⟨htL, hsL_1⟩ := h_side hiL hsmL; obtain ⟨htR, hsR_1⟩ := h_side hiR hsmR
    rw [hy_eq, heq_s]; dsimp [stageMkB3]; have hc_eq : c = (P.steps[i]'hi).clause := by rw [heq_s]; rfl
    refine ⟨hc_eq ▸ clausePiSmall_mono (Nat.le_succ _) (fun _ h => h) hsm_i,
      (fun _ h => by cases h), fun _ _ _ _ h => by cases h; exact ⟨htL, htR, hsL_1, hsR_1⟩⟩
private theorem stageStep_dCount_le {n : Nat} {π : VarOrder n} {cnf : CNF n} {k : Nat} {xk1 : Fin n}
    (hxk : (π.toFun xk1).val = k) (P : OrdStageProof π cnf k) (hp : StagePiTildeParts π cnf k xk1 P)
    {j : Nat} (hinv : ContractDAGInv π (k + 1) false true true cnf (resStepHalfOrdered π)
      (stagePiTilde π cnf k xk1 P.steps) ([] ++ (stagePiTilde π cnf k xk1 P.steps).map DAGResStep.clause)
      (dagResolvedVarsRun [] (stagePiTilde π cnf k xk1 P.steps))
      (contractDAGRun ⟨[], [], [], []⟩ 0 (stagePiTilde π cnf k xk1 P.steps)))
    {out pref : List (ResStep n)}
    (hpref_def : pref = (contractDAGRun ⟨[], [], [], []⟩ 0 (stagePiTilde π cnf k xk1 P.steps)).out.take (j + 1))
    (hpv : resStepsValid cnf [] pref = true) (hpr_map : ∀ q < out.length, ∃ orig, ∃ (horig : orig < pref.length),
      resBackwardReach pref (pref.length - 1) orig = true ∧
      countPMask (resBackwardReach pref (pref.length - 1)) orig = q ∧
      out[q]? = some (remapResStep (countPMask (resBackwardReach pref (pref.length - 1))) (pref[orig]'horig))) :
    countPMask (inDkMask π (k + 1) out) out.length ≤ countPMask (inDkMask π k P.steps) P.steps.length := by
  let piTilde := stagePiTilde π cnf k xk1 P.steps; let st' := contractDAGRun ⟨[], [], [], []⟩ 0 piTilde
  let mark := resBackwardReach pref (pref.length - 1); have hpref_bounds : ∀ i < pref.length, match pref[i]? with
      | some (.resolve _ iL iR _) => iL < i ∧ iR < i | _ => True := fun i hi => by
    have h := resStepsValid_parents_lt (prev := []) hpv hi; rcases hs : pref[i]? with _ | (_ | _) <;>
      rw [hs] at h <;> simp only [List.length_nil, Nat.zero_add] at h <;> exact h
  have hmark_spec := resBackwardReach_spec pref (pref.length - 1) hpref_bounds; let R : Nat → Nat → Prop := fun q y =>
    ∃ j₀ < pref.length, mark j₀ = true ∧ countPMask mark j₀ = q ∧ st'.outSrc[j₀]? = some y
  refine countPMask_le_of_rel (inDkMask π (k + 1) out) out.length (stageDC π k P.steps) R ?_ ?_
  · intro q hq hdkq; obtain ⟨j₀, hj₀, hm₀, hcm₀, hget₀⟩ := hpr_map q hq
    have hj₀_len : j₀ < (j + 1) ⊓ st'.out.length := by have h1 := hj₀; rw [hpref_def, List.length_take] at h1; exact h1
    have hj₀_st : j₀ < st'.out.length := (Nat.lt_min.mp hj₀_len).2
    obtain ⟨y, hy_len, hy_src, hmatch⟩ := hinv.hsrc j₀ hj₀_st; simp only [List.nil_append, List.length_map] at hy_len
    refine ⟨y, ?_, j₀, hj₀, hm₀, hcm₀, hy_src⟩; by_contra hnot_lt
    have hy_sm := stagePiTilde_ge_dCount_small hxk P hp (by simpa [piTilde] using hy_len) (Nat.le_of_not_lt hnot_lt)
    have hpref_eq : pref[j₀]? = st'.out[j₀]? := by rw [hpref_def, List.getElem?_take_of_lt (Nat.lt_min.mp hj₀_len).1]
    have hget_out := Option.some.inj ((List.getElem?_eq_getElem hq).symm.trans hget₀)
    rcases hst0 : st'.out[j₀]? with _ | s0 <;> rcases hpi_y : piTilde[y]? with _ | py <;>
      dsimp [st'] at hst0 <;> rw [hst0] at hmatch
    · cases piTilde[y]? <;> cases hmatch
    · cases piTilde[y]? <;> cases hmatch
    · rw [hpi_y] at hmatch; cases s0 <;> cases hmatch
    · have hs0_eq := Option.some.inj ((List.getElem?_eq_getElem hj₀).symm.trans (hpref_eq.trans hst0))
      have hpy_eq := Option.some.inj ((List.getElem?_eq_getElem hy_len).symm.trans hpi_y); rw [hpi_y] at hmatch
      cases s0 with
      | axiomClause _ => cases py with | axiomClause c₀ => exact hy_sm.2.1 c₀ hpy_eq | _ => cases hmatch
      | resolve v' jL jR c' => cases py with
        | axiomClause _ | weaken _ _ => cases hmatch
        | resolve v₀ iL iR c₀ =>
          obtain ⟨_, _, _, _, _, hsub_c, ⟨cL', cL₀, sL, hgL, hfL, hclL, hsL_sub⟩, _⟩ := hmatch
          obtain ⟨hiL_lt, _, hsm_iL, _⟩ := hy_sm.2.2 v₀ iL iR c₀ hpy_eq
          dsimp [inDkMask] at hdkq; rw [List.getElem?_eq_getElem hq, hget_out, hs0_eq] at hdkq
          rcases Bool.or_eq_true _ _ |>.mp hdkq with hnot_sm | hlkq
          · have hsm_c' := clausePiSmall_mono (Nat.le_refl _) hsub_c (hpy_eq ▸ hy_sm.1)
            rw [remapResStep_clause] at hnot_sm; dsimp [ResStep.clause] at hnot_sm
            rw [hsm_c'] at hnot_sm; cases hnot_sm
          · dsimp [inLkMask] at hlkq; rw [List.getElem?_eq_getElem hq, hget_out, hs0_eq] at hlkq
            dsimp [remapResStep] at hlkq; have hjb := hpref_bounds j₀ hj₀
            rw [List.getElem?_eq_getElem hj₀, hs0_eq] at hjb
            have hmL := (hmark_spec.2.1 hj₀ (by rw [List.getElem?_eq_getElem hj₀, hs0_eq]) hm₀).1
            obtain ⟨jL', hjL', hmL', hcmL', hgetL'⟩ := hpr_map (countPMask mark jL)
              (Nat.lt_trans (countPMask_lt_of_mark hjb.1 hmL) (by rw [hcm₀]; exact hq))
            have hjL_eq : jL' = jL := by
              change countPMask (resBackwardReach pref (pref.length - 1)) jL' =
                countPMask (resBackwardReach pref (pref.length - 1)) jL at hcmL'
              by_contra hne; rcases Nat.lt_or_gt_of_ne hne with hlt | hlt <;>
                [have := countPMask_lt_of_mark hlt hmL'; have := countPMask_lt_of_mark hlt hmL] <;> omega
            subst hjL_eq; rw [hgetL'] at hlkq; dsimp at hlkq
            rw [Bool.and_eq_true, Bool.not_eq_true', remapResStep_clause] at hlkq
            have hjL_st : jL' < st'.out.length := Nat.lt_trans hjb.1 hj₀_st
            have hpref_jL : (pref[jL']'hjL').clause = (st'.out[jL']'hjL_st).clause := congrArg ResStep.clause
              (Option.some.inj ((List.getElem?_eq_getElem hjL').symm.trans (by
                rw [hpref_def, List.getElem?_take_of_lt (Nat.lt_trans hjb.1 (Nat.lt_min.mp hj₀_len).1),
                  List.getElem?_eq_getElem hjL_st])))
            rw [hpref_jL] at hlkq; have hsL_st := List.getElem?_eq_getElem hjL_st; dsimp [st'] at hsL_st
            rw [hsL_st, Option.map_some, Option.some.injEq] at hgL
            have hsL_pi := Option.some.inj (hfL.symm.trans (List.getElem?_eq_getElem hiL_lt))
            have hsm_L : clausePiSmall π (k + 1) (st'.out[jL']'hjL_st).clause = true :=
              clausePiSmall_iff.mpr fun l hl => clausePiSmall_iff.mp hsm_iL l
                (by rw [← hsL_pi, hclL]; exact hsL_sub l (hgL ▸ hl))
            dsimp [st'] at hsm_L; rw [hsm_L] at hlkq; cases hlkq.2
  · intro _ _ y ⟨j₁, _, _, hcm₁, hs₁⟩ ⟨j₂, _, _, hcm₂, hs₂⟩; have hj_eq : j₁ = j₂ := by
      by_contra hne; have hpw := List.pairwise_iff_getElem.mp hinv.hpw
      have h_lt_src : ∀ {a b : Nat}, a < b → st'.outSrc[a]? = some y → st'.outSrc[b]? = some y → False :=
        fun {a b} hab hsa hsb => by
          have ha := (List.getElem?_eq_some_iff.mp (by simpa [st'] using hsa)).1
          have hb := (List.getElem?_eq_some_iff.mp (by simpa [st'] using hsb)).1
          have hlt' := hpw a b (by simpa [st'] using ha) (by simpa [st'] using hb) hab
          rw [Option.some.inj ((List.getElem?_eq_getElem ha).symm.trans hsa),
            Option.some.inj ((List.getElem?_eq_getElem hb).symm.trans hsb)] at hlt'; exact Nat.lt_irrefl y hlt'
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt <;> [exact h_lt_src hlt hs₁ hs₂; exact h_lt_src hlt hs₂ hs₁]
    subst hj_eq; exact hcm₁.symm.trans hcm₂
private def stageStep {n : Nat} {π : VarOrder n} {cnf : CNF n} {k : Nat} (P : OrdStageProof π cnf k) (hk : k < n) :
    { next : OrdStageProof π cnf (k + 1) //
      next.steps.length ≤ P.steps.length + countPMask (inDkMask π k P.steps) P.steps.length ∧
      countPMask (inDkMask π (k + 1) next.steps) next.steps.length ≤
        countPMask (inDkMask π k P.steps) P.steps.length } :=
  let xk1 : Fin n := π.invFun ⟨k, hk⟩; have hxk : (π.toFun xk1).val = k := congrArg Fin.val (π.right_inv ⟨k, hk⟩)
  have hp := stagePiTilde_parts hxk P; let piTilde := stagePiTilde π cnf k xk1 P.steps
  let dC := countPMask (inDkMask π k P.steps) P.steps.length
  let umC := countPMask (inUmLkMask π k P.steps) P.steps.length
  have hm_sum : dC + umC = P.steps.length := inDk_count_add_inUmLk π k P.steps P.steps.length (Nat.le_refl _)
  have hpi_vh := stagePiTilde_valid_halfOrdered hxk P hp; have hpi_up := stagePiTilde_orderedUpTo hxk P hp
  have hm_sub : P.steps.length - 1 < P.steps.length := Nat.sub_lt (List.length_pos_of_ne_nil P.nonempty) Nat.one_pos
  have htg := stageTargetIdx_cl P hp hm_sub (by rw [← List.getLast_eq_getElem P.nonempty, P.last_nil]; rfl)
  have hinv := contractDAGRun_inv π (k + 1) false true true cnf (dagStepHalfOrdered π) (resStepHalfOrdered π)
    (fun _ _ _ _ => rfl) (contractDAG_halfOrdered_res π) piTilde piTilde [] [] ⟨[], [], [], []⟩
    (by simp) (fun _ h => by cases h) (fun _ _ => by simp) rfl
    (contractDAGInv_empty π (k + 1) false true true cnf _ piTilde) hpi_vh.1 (fun h => by cases h)
    (fun _ => by rw [dagStepsPred_halfOrdered]; exact hpi_vh.2) (fun _ => hpi_up)
  let st' := contractDAGRun ⟨[], [], [], []⟩ 0 piTilde
  have ht_cl : (piTilde.map DAGResStep.clause).getD (stageTargetIdx π k P.steps (P.steps.length - 1)) [] = [] := by
    have hm := htg.2; dsimp [optAt] at hm
    rcases hg : piTilde[stageTargetIdx π k P.steps (P.steps.length - 1)]? with _ | _
    · rw [hg] at hm; simp at hm
    · rw [hg, Option.map_some, Option.some.injEq] at hm
      rw [getD_eq_of_getElem? (by rw [List.getElem?_map, hg]; rfl), hm,
        ← List.getLast_eq_getElem P.nonempty, P.last_nil]
  have ht_inv := hinv.hinv (stageTargetIdx π k P.steps (P.steps.length - 1)) (by simp; exact htg.1)
  match hm : st'.nodeMap.getD (stageTargetIdx π k P.steps (P.steps.length - 1)) none with
  | none => False.elim <| by
      simp only [List.nil_append, List.length_nil] at ht_inv; dsimp [st'] at hm
      rw [hm, ht_cl] at ht_inv; simp [NodeEntryInv, isTautology] at ht_inv
  | some (j, c') =>
      have hj_p : j < st'.out.length ∧ st'.out[j]?.map ResStep.clause = some c' ∧ ∀ l ∈ c', l ∈ ([] : Clause n) := by
        simp only [List.nil_append, List.length_nil] at ht_inv; dsimp [st'] at hm
        rw [hm, ht_cl] at ht_inv; exact ⟨ht_inv.1, ht_inv.2.1, ht_inv.2.2.2.2.1⟩
      have hcnil : c' = [] := List.eq_nil_iff_forall_not_mem.mpr fun _ hl => by cases hj_p.2.2 _ hl
      let pref := st'.out.take (j + 1); have hplen : pref.length = j + 1 := by simp [pref, List.length_take]; omega
      have hpne : pref ≠ [] := fun h => by have := congrArg List.length h; rw [hplen] at this; simp at this
      have hplast : (pref.getLast hpne).clause = [] := by
        rw [List.getLast_eq_getElem hpne]; simp only [pref, hplen, Nat.add_sub_cancel, List.getElem_take]
        have hg := hj_p.2.1; rw [List.getElem?_eq_getElem hj_p.1, Option.map_some] at hg
        exact Option.some.inj (hg.trans (congrArg some hcnil))
      have hpv := resStepsValid_take cnf [] st'.out (j + 1) hinv.hv
      have hpho := resStepsHalfOrdered_take π [] st'.out (j + 1)
        (by rw [← resStepsPred_halfOrdered]; exact hinv.hpred rfl)
      have hpup : resStepsOrderedUpTo π (k + 1) [] pref = true := by
        have h1 : resStepsOrderedUpTo π (k + 1) [] (pref ++ st'.out.drop (j + 1)) = true := by
          simpa [pref, List.take_append_drop] using hinv.hou rfl
        rw [resStepsOrderedUpTo_append, Bool.and_eq_true] at h1; exact h1.1
      let out := pruneFilterAux (resBackwardReach pref (pref.length - 1)) 0 pref
      have hpr := prune_halfOrdered_stage π (k + 1) pref hpv hpne hplast hpho hpup
      have hlen_bound : out.length ≤ P.steps.length + dC := by
        have hlk_le := inLk_le_inDk π k P.steps P.steps.length
        have h1 := hpr.2.1; change out.length ≤ pref.length at h1
        have h2 : pref.length ≤ st'.out.length := by simp [pref]
        have h3 : st'.out.length ≤ piTilde.length := (by simpa using hinv.hol); have hpi := hp.pi_len
        dsimp only [piTilde, out, dC, umC, stageDC, stageLkC, stageUmC] at h1 h2 h3 hpi hm_sum hlk_le ⊢; omega
      ⟨⟨out, hpr.2.2.1, hpr.1, hpr.2.2.2.2.2.1, hpr.2.2.2.1, hpr.2.2.2.2.1, hpr.2.2.2.2.2.2.1⟩,
        hlen_bound, stageStep_dCount_le hxk P hp hinv rfl hpv hpr.2.2.2.2.2.2.2⟩
private theorem resStepsOrderedUpTo_zero {n : Nat} (π : VarOrder n) :
    ∀ (prevV : List (List (Fin n))) (ss : List (ResStep n)), resStepsOrderedUpTo π 0 prevV ss = true
  | _, [] => rfl
  | prevV, s :: ss => by
    have hs : resStepOrderedUpTo π 0 prevV s = true := (by cases s <;> simp [resStepOrderedUpTo])
    simp only [resStepsOrderedUpTo, hs, Bool.true_and]; exact resStepsOrderedUpTo_zero π _ ss
/-- **Theorem 2.6 (MPR19 §3.1):** `MPROrdered` `p`-simulates `HalfOrdered` (`|Π_{n-1}| ≤ max n 1 * |Π|`),
completing the bidirectional `p`-equivalence `MPROrdered πFam =_p HalfOrdered πFam`. -/
def halfOrdered_to_mprOrdered {n : Nat} {π : VarOrder n} {cnf : CNF n} (p : HalfOrderedResProof π cnf) :
    { q : MPROrderedResProof π cnf // q.size ≤ max n 1 * p.size } :=
  let hpr0 := prune_halfOrdered_stage π 0 p.steps p.valid p.nonempty p.last_nil p.halfOrdered
    (resStepsOrderedUpTo_zero π [] p.steps)
  let P₀ : OrdStageProof π cnf 0 :=
    ⟨_, hpr0.2.2.1, hpr0.1, hpr0.2.2.2.2.2.1, hpr0.2.2.2.1, hpr0.2.2.2.2.1, hpr0.2.2.2.2.2.2.1⟩
  let rec iter : ∀ k : Nat, k ≤ n →
      { P : OrdStageProof π cnf k // P.steps.length ≤ (k + 1) * P₀.steps.length ∧
        countPMask (inDkMask π k P.steps) P.steps.length ≤ P₀.steps.length }
    | 0, _ => ⟨P₀, by simp, countPMask_le _ _⟩
    | k + 1, hk =>
        let prev := iter k (Nat.le_of_lt hk); let nxt := stageStep prev.1 (by omega)
        ⟨nxt.1, Nat.le_trans nxt.2.1 <| (Nat.add_le_add prev.2.1 prev.2.2).trans_eq (Nat.succ_mul (k + 1) _).symm,
          Nat.le_trans nxt.2.2 prev.2.2⟩
  let resPair := iter (n - 1) (Nat.sub_le n 1); let Pfin := resPair.1
  ⟨⟨⟨Pfin.steps, Pfin.valid, Pfin.nonempty, Pfin.last_nil⟩,
    connected_orderedUpTo_pred_to_piOrdered Pfin.steps Pfin.valid Pfin.nonempty Pfin.last_nil Pfin.connected Pfin.upTo⟩,
   Nat.le_trans resPair.2.1 (Nat.mul_le_mul (by omega) hpr0.2.1)⟩
/-- Exact bidirectional `p`-equivalence `MPROrdered πFam =_p HalfOrdered πFam` (Theorem 2.6). -/
theorem mprOrderedRes_p_equiv_halfOrderedRes (πFam : ∀ n : Nat, VarOrder n) :
    PSimulates (mprOrderedResSystem πFam) (halfOrderedResSystem πFam) ∧
    PSimulates (halfOrderedResSystem πFam) (mprOrderedResSystem πFam) := by
  refine ⟨⟨1, 2, fun {n cnf} p => ?_⟩, halfOrdered_p_simulates_mprOrdered πFam⟩
  obtain ⟨q, hq⟩ := halfOrdered_to_mprOrdered p; dsimp only [mprOrderedResSystem, halfOrderedResSystem]
  refine ⟨q, Nat.le_trans hq ?_⟩; rw [Nat.one_mul, Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
/-! ### Proposition 3.5: `HalfOrdered → CDCL(π-D, DECISION-L)` -/
private structure HO2CDCLTrailInv {n : Nat} (π : VarOrder n) (v : Fin n) (pivLit : Lit n)
    (dSmallIdx : Nat) (bTarget : Fin n → Bool) (k : Nat) (tr : List (TrailEntry n)) : Prop where
  dist : trailDistinctVars tr = true
  entries : ∀ e ∈ tr, (π.toFun e.entryLit.var).val < k ∧ e.entryLit.sign = bTarget e.entryLit.var ∧
    (e.reason?.isSome = true ↔ e.entryLit.var = v) ∧
    (e.entryLit.var = v → e.entryLit = pivLit ∧ e.reason? = some dSmallIdx)
  hasVar : ∀ u : Fin n, trailHasVar tr u = true ↔ (π.toFun u).val < k
  suffInv : ∀ pref e rest, tr = pref ++ e :: rest →
    ∀ w : Fin n, trailHasVar rest w = true ↔ (π.toFun w).val < (π.toFun e.entryLit.var).val
private def ho2cdclTrailStep {n : Nat} (π : VarOrder n) (v : Fin n) (pivLit : Lit n)
    (dSmallIdx : Nat) (bTarget : Fin n → Bool) (k : Nat) (hk : k < n) : MPRAction n :=
  let u := π.invFun ⟨k, hk⟩; if u = v then .unitProp dSmallIdx pivLit else .decide ⟨u, bTarget u⟩
private def ho2cdclTrailRun {n : Nat} (π : VarOrder n) (v : Fin n) (pivLit : Lit n)
    (dSmallIdx : Nat) (bTarget : Fin n → Bool) : (k : Nat) → List (MPRAction n)
  | 0 => []
  | k + 1 => if hk : k < n then
      ho2cdclTrailRun π v pivLit dSmallIdx bTarget k ++ [ho2cdclTrailStep π v pivLit dSmallIdx bTarget k hk] else []
private theorem ho2cdclTrailRun_length {n : Nat} (π : VarOrder n) (v : Fin n) (pivLit : Lit n)
    (dSmallIdx : Nat) (bTarget : Fin n → Bool) :
    ∀ k, k ≤ n → (ho2cdclTrailRun π v pivLit dSmallIdx bTarget k).length = k
  | 0, _ => rfl
  | k + 1, hk => by
    have hkn : k < n := hk; dsimp [ho2cdclTrailRun]
    simp only [hkn, ↓reduceDIte, List.length_append, List.length_singleton]
    rw [ho2cdclTrailRun_length π v pivLit dSmallIdx bTarget k (Nat.le_of_lt hkn)]
private theorem ho2cdcl_not_sat_of_inv {n : Nat} {π : VarOrder n} {v : Fin n} {pivLit : Lit n}
    {dSmallIdx : Nat} {bTarget : Fin n → Bool} {k : Nat} {tr : List (TrailEntry n)}
    (htr : HO2CDCLTrailInv π v pivLit dSmallIdx bTarget k tr) {d : Clause n} (hd : ∀ lt ∈ d, lt.sign ≠ bTarget lt.var) :
    clauseSatisfiedBy d (trailAssign tr) = false := by
  refine clauseSatisfiedBy_eq_false_iff.mpr fun lt hlt heq => ?_; obtain ⟨e, he, hle⟩ := mem_of_trailAssign_some heq
  have hs := (htr.entries e he).2.1; rw [congrArg Lit.var hle, congrArg Lit.sign hle] at hs; exact hd lt hlt hs
private theorem ho2cdcl_unit_at_v {n : Nat} {π : VarOrder n} {v : Fin n} {pivLit : Lit n}
    {c dSmall : Clause n} (hpiv_v : pivLit.var = v) (hpiv_in : pivLit ∈ dSmall)
    (hc_sub : ∀ lt ∈ dSmall, lt = pivLit ∨ lt ∈ c)
    (hho : ∀ lt ∈ dSmall, lt ≠ pivLit → (π.toFun lt.var).val < (π.toFun v).val)
    (bTarget : Fin n → Bool) (hc_false : ∀ lt ∈ c, lt.sign ≠ bTarget lt.var)
    {dSmallIdx : Nat} {tr : List (TrailEntry n)}
    (htr : HO2CDCLTrailInv π v pivLit dSmallIdx bTarget (π.toFun v).val tr) :
    clauseIsUnitUnder dSmall (trailAssign tr) pivLit = true := by
  refine clauseIsUnitUnder_iff.mpr ⟨hpiv_in, trailAssign_none_of_not_hasVar (by
    cases hh : trailHasVar tr pivLit.var with
    | false => rfl
    | true => have hlt_k := (htr.hasVar pivLit.var).mp hh; rw [hpiv_v] at hlt_k; exact absurd hlt_k (Nat.lt_irrefl _)),
    fun lt hlt => by
      by_cases heq : lt = pivLit
      · exact Or.inl heq
      · right; obtain ⟨e, he, hev⟩ := trailHasVar_eq_true.mp ((htr.hasVar lt.var).mpr (hho lt hlt heq))
        have hass := trailAssign_of_mem_distinct htr.dist he; rw [hev] at hass
        have hs := (htr.entries e he).2.1; rw [hev] at hs
        have hne := hc_false lt ((hc_sub lt hlt).elim (fun h => absurd h heq) id); dsimp [Lit.falsifiedBy]; rw [hass]
        cases h1 : lt.sign <;> cases h2 : e.entryLit.sign <;> simp_all⟩
private theorem ho2cdclTrailRun_inv {n} (π : VarOrder n) (v : Fin n) (pivLit : Lit n)
    (hpiv_v : pivLit.var = v) (bTarget : Fin n → Bool) (hpiv_sign : pivLit.sign = bTarget v)
    (dSmallIdx : Nat) (dSmall dBig c : Clause n) (hpiv_in : pivLit ∈ dSmall)
    (hc_sub : ∀ lt ∈ dSmall, lt = pivLit ∨ lt ∈ c)
    (hho : ∀ lt ∈ dSmall, lt ≠ pivLit → (π.toFun lt.var).val < (π.toFun v).val)
    (hc_false : ∀ lt ∈ c, lt.sign ≠ bTarget lt.var) (hbig_false : ∀ lt ∈ dBig, lt.sign ≠ bTarget lt.var)
    (st₀ : MPRState n) (htr0 : st₀.tr = []) (hnil0 : ([] : Clause n) ∉ st₀.db)
    (hsm0 : st₀.db[dSmallIdx]? = some dSmall) (hbig0 : dBig ∈ st₀.db) : ∀ k, k ≤ n →
      let st_k := mprExec st₀ (ho2cdclTrailRun π v pivLit dSmallIdx bTarget k)
      mprStepsAllowed [amendPiD π, amendDecisionL] st₀ (ho2cdclTrailRun π v pivLit dSmallIdx bTarget k) ∧
      st_k.db = st₀.db ∧ st_k.tr.length = k ∧ HO2CDCLTrailInv π v pivLit dSmallIdx bTarget k st_k.tr
  | 0, _ => by dsimp [ho2cdclTrailRun, mprExec]; rw [htr0]; exact ⟨trivial, rfl, rfl,
      ⟨rfl, (fun _ h => by cases h), (fun _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩),
        (fun pref _ _ h => by cases pref <;> cases h)⟩⟩
  | k + 1, hk => by
    have hkn : k < n := hk
    obtain ⟨hall_k, hdb_k, hlen_k, hinv_k⟩ := ho2cdclTrailRun_inv π v pivLit hpiv_v bTarget
      hpiv_sign dSmallIdx dSmall dBig c hpiv_in hc_sub hho hc_false hbig_false
      st₀ htr0 hnil0 hsm0 hbig0 k (Nat.le_of_lt hkn)
    let st_k := mprExec st₀ (ho2cdclTrailRun π v pivLit dSmallIdx bTarget k)
    let act := ho2cdclTrailStep π v pivLit dSmallIdx bTarget k hkn
    have hrun_eq : ho2cdclTrailRun π v pivLit dSmallIdx bTarget (k + 1) =
        ho2cdclTrailRun π v pivLit dSmallIdx bTarget k ++ [act] := by
      dsimp [ho2cdclTrailRun]; simp only [hkn, ↓reduceDIte]; rfl
    have hnt : st_k.isTerminal = false := by
      dsimp [MPRState.isTerminal]; rw [Bool.or_eq_false_iff]
      exact ⟨memBool_false_iff_mpr.mpr (fun hm => hnil0 (hdb_k ▸ hm)),
        List.all_eq_false.mpr ⟨dBig, hdb_k ▸ hbig0, by simpa using ho2cdcl_not_sat_of_inv hinv_k hbig_false⟩⟩
    let u := π.invFun ⟨k, hkn⟩; have hu_rank : (π.toFun u).val = k := congrArg Fin.val (π.right_inv ⟨k, hkn⟩)
    have hu_unass : trailHasVar st_k.tr u = false := by
      cases hh : trailHasVar st_k.tr u with
      | false => rfl
      | true => have hlt := (hinv_k.hasVar u).mp hh; rw [hu_rank] at hlt; exact absurd hlt (Nat.lt_irrefl _)
    have hallow : AllowedAction [amendPiD π, amendDecisionL] st_k act := by
      dsimp [act, ho2cdclTrailStep]; by_cases huv : u = v
      · have huv' : π.invFun ⟨k, hkn⟩ = v := huv; simp only [huv', ↓reduceIte]
        have hkv : k = (π.toFun v).val := by rw [← hu_rank, huv]
        have hunit := ho2cdcl_unit_at_v hpiv_v hpiv_in hc_sub hho bTarget hc_false (hkv ▸ hinv_k)
        refine ⟨hnt, ?_, ?_, fun _ _ h => by cases h⟩
        · dsimp [MPRAction.basicValid]; rw [Bool.and_eq_true, Bool.not_eq_true', hpiv_v, ← huv, hu_unass, hdb_k, hsm0]
          rw [← hkv] at hunit; exact ⟨rfl, hunit⟩
        · intro am ham; simp only [List.mem_cons, List.not_mem_nil, or_false] at ham
          rcases ham with rfl | rfl <;> exact trivial
      · have huv' : π.invFun ⟨k, hkn⟩ ≠ v := huv; simp only [huv', ↓reduceIte]
        refine ⟨hnt, (by dsimp [MPRAction.basicValid]; rw [Bool.not_eq_true']; exact hu_unass),
          ?_, fun _ _ h => by cases h⟩
        intro am ham; simp only [List.mem_cons, List.not_mem_nil, or_false] at ham; rcases ham with rfl | rfl
        · intro w hw; cases hlt : decide ((π.toFun w).val < k) with
          | true => have hh := (hinv_k.hasVar w).mpr (of_decide_eq_true hlt); rw [hw] at hh; cases hh
          | false => have hge : k ≤ (π.toFun w).val := by simp only [decide_eq_false_iff_not, not_lt] at hlt; exact hlt
                     rwa [hu_rank]
        · exact trivial
    rw [hrun_eq, mprStepsAllowed_append, mprExec_append]
    let newE : TrailEntry n :=
      if u = v then ⟨pivLit, currentLevel st_k.tr, some dSmallIdx⟩ else ⟨⟨u, bTarget u⟩, currentLevel st_k.tr + 1, none⟩
    have htr_step : (mprExec st_k [act]).tr = newE :: st_k.tr := by
      dsimp [mprExec, act, ho2cdclTrailStep, newE]; split_ifs <;> rfl
    have hnewE_var : newE.entryLit.var = u := by dsimp [newE]; split_ifs with huv; exact hpiv_v.trans huv.symm; rfl
    have hnewE_sgn : newE.entryLit.sign = bTarget newE.entryLit.var := by
      dsimp [newE]; split_ifs with huv; rw [hpiv_v, hpiv_sign]; rfl
    refine ⟨⟨hall_k, hallow, trivial⟩, (by dsimp [mprExec, act, ho2cdclTrailStep]; split_ifs <;> exact hdb_k),
      (by rw [htr_step, List.length_cons, hlen_k]), ?_⟩; rw [htr_step]
    exact {
      dist := by
        rw [trailDistinctVars, Bool.and_eq_true, Bool.not_eq_true', hnewE_var, hu_unass]; exact ⟨rfl, hinv_k.dist⟩
      entries := fun e he => by
        rcases List.mem_cons.mp he with rfl | hm
        · refine ⟨by rw [hnewE_var, hu_rank]; exact Nat.lt_succ_self _, hnewE_sgn,
            (by dsimp [newE]; split_ifs with huv <;> simp [hpiv_v, huv]),
            fun hev => by dsimp [newE] at hev ⊢; by_cases huv' : u = v <;> simp [huv'] at hev ⊢⟩
        · have hke := hinv_k.entries e hm; exact ⟨Nat.lt_succ_of_lt hke.1, hke.2.1, hke.2.2⟩
      hasVar := fun w => by
        change (decide (newE.entryLit.var = w) || trailHasVar st_k.tr w) = true ↔ _
        rw [Bool.or_eq_true, decide_eq_true_eq, hnewE_var, hinv_k.hasVar]
        exact ⟨fun h => h.elim (fun he => by rw [← he, hu_rank]; exact Nat.lt_succ_self _) Nat.lt_succ_of_lt,
          fun hlt => if hwk : (π.toFun w).val = k then
            Or.inl (((π.left_inv w).symm.trans (congrArg π.invFun (Fin.ext hwk))).symm) else Or.inr (by omega)⟩
      suffInv := fun pref e rest heq w => by
        cases pref with
        | nil => simp only [List.nil_append, List.cons.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
                 rw [hnewE_var, hu_rank]; exact hinv_k.hasVar w
        | cons y ys => simp only [List.cons_append, List.cons.injEq] at heq; exact hinv_k.suffInv ys e rest heq.2 w }
private def buildVLearnSteps {n : Nat} (v : Fin n) (dSmallIdx : Nat) (rC : Clause n) :
    List (TrailEntry n) → Clause n → List (MPRLearnStep n)
  | [], _ => []
  | e :: rest, cur => if e.entryLit.var = v then let nxt := mprResolveUnit cur rC e.entryLit
      some (dSmallIdx, nxt) :: buildVLearnSteps v dSmallIdx rC rest nxt
    else none :: buildVLearnSteps v dSmallIdx rC rest cur
private theorem buildVLearnSteps_length {n : Nat} (v : Fin n) (dSmallIdx : Nat) (rC : Clause n) :
    ∀ tr cur, (buildVLearnSteps v dSmallIdx rC tr cur).length = tr.length
  | [], _ => rfl
  | _ :: _, cur => by dsimp [buildVLearnSteps]; split_ifs <;> simp [buildVLearnSteps_length]
private theorem walk_buildVLearn_no_v {n : Nat} {db : CNF n} {v : Fin n} {dSmallIdx : Nat} {rC : Clause n} :
    ∀ (tr : List (TrailEntry n)) (cur : Clause n), (∀ e ∈ tr, e.entryLit.var ≠ v ∧ e.reason? = none) →
      walkMPRLearn db tr (buildVLearnSteps v dSmallIdx rC tr cur) cur = some cur
  | [], _, _ => rfl
  | e :: rest, cur, h => by
    have he := h e List.mem_cons_self; dsimp [buildVLearnSteps]; simp only [he.1, ↓reduceIte, walkMPRLearn]
    rw [Option.isNone_iff_eq_none.mpr he.2]; simp only [Bool.true_or, ↓reduceIte]
    exact walk_buildVLearn_no_v rest cur fun e' hm => h e' (List.mem_cons_of_mem _ hm)
private theorem walk_buildVLearn_spec {n : Nat} (π : VarOrder n) (v : Fin n) (pivLit : Lit n)
    (hpiv_v : pivLit.var = v) (dSmallIdx : Nat) (dSmall c : Clause n) (hpiv_in : pivLit ∈ dSmall)
    (hc_sub : ∀ lt ∈ dSmall, lt = pivLit ∨ lt ∈ c)
    (hho : ∀ lt ∈ dSmall, lt ≠ pivLit → (π.toFun lt.var).val < (π.toFun v).val)
    (bTarget : Fin n → Bool) (hc_false : ∀ lt ∈ c, lt.sign ≠ bTarget lt.var)
    (db : CNF n) (hsm : db[dSmallIdx]? = some dSmall) :
    ∀ (tr : List (TrailEntry n)) (cur : Clause n),
      trailDistinctVars tr = true → (∃ e ∈ tr, e.entryLit.var = v) → litNeg pivLit ∈ cur →
      (∀ e ∈ tr, e.entryLit.sign = bTarget e.entryLit.var ∧ (e.reason?.isSome = true ↔ e.entryLit.var = v) ∧
        (e.entryLit.var = v → e.entryLit = pivLit ∧ e.reason? = some dSmallIdx)) →
      (∀ pref e rest, tr = pref ++ e :: rest →
        ∀ w : Fin n, trailHasVar rest w = true ↔ (π.toFun w).val < (π.toFun e.entryLit.var).val) →
      walkMPRLearn db tr (buildVLearnSteps v dSmallIdx dSmall tr cur) cur =
        some (mprResolveUnit cur dSmall pivLit) := by
  intro tr; induction tr with
  | nil => rintro cur _ ⟨e, he, _⟩; cases he
  | cons e rest ih =>
    intro cur hd hmem hneg hent hsuff; have hdist_r := trailDistinctVars_tail hd; have he0 := hent e List.mem_cons_self
    by_cases hev : e.entryLit.var = v
    · obtain ⟨helit, her⟩ := he0.2.2 hev
      have hnin_v : ∀ e' ∈ rest, e'.entryLit.var ≠ v := fun e' he' hve' => by
        have hhas := trailHasVar_eq_true.mpr ⟨e', he', hve'.trans hev.symm⟩
        simp only [trailDistinctVars, Bool.and_eq_true, Bool.not_eq_true'] at hd; rw [hhas] at hd; cases hd.1
      have hrest_no : ∀ e' ∈ rest, e'.entryLit.var ≠ v ∧ e'.reason? = none := fun e' he' => by
        have hne := hnin_v e' he'; refine ⟨hne, ?_⟩; cases hr' : e'.reason? with
        | none => rfl
        | some _ => exact absurd ((hent e' (List.mem_cons_of_mem _ he')).2.1.mp (by simp [hr'])) hne
      have hinv_rest : HO2CDCLTrailInv π v pivLit dSmallIdx bTarget (π.toFun v).val rest :=
        { dist := hdist_r
          entries := fun e' he' => by
            have hlt := (hsuff [] e rest rfl e'.entryLit.var).mp (trailHasVar_eq_true.mpr ⟨e', he', rfl⟩)
            rw [hev] at hlt; have hkd := hent e' (List.mem_cons_of_mem _ he'); exact ⟨hlt, hkd.1, hkd.2⟩
          hasVar := fun w => by have h := hsuff [] e rest rfl w; rw [hev] at h; exact h
          suffInv := fun pref' e' rest' heq => hsuff (e :: pref') e' rest' (by simp [heq]) }
      have hunit : clauseIsUnitUnder dSmall (trailAssign rest) e.entryLit = true := by
        rw [helit]; exact ho2cdcl_unit_at_v hpiv_v hpiv_in hc_sub hho bTarget hc_false hinv_rest
      dsimp [buildVLearnSteps]; simp only [hev, ↓reduceIte, walkMPRLearn]; cases hr : e.reason? with
      | none => rw [hr] at her; cases her
      | some _ => dsimp; rw [hsm]; dsimp; rw [helit] at hunit; rw [helit, memBool_iff_mpr.mpr hneg, hunit]
                  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
                  exact walk_buildVLearn_no_v rest (mprResolveUnit cur dSmall pivLit) hrest_no
    · have hnone : e.reason? = none := by
        cases hr : e.reason? with | none => rfl | some _ => exact absurd (he0.2.1.mp (by simp [hr])) hev
      dsimp [buildVLearnSteps]; simp only [hev, ↓reduceIte, walkMPRLearn]
      rw [Option.isNone_iff_eq_none.mpr hnone]; simp only [Bool.true_or, ↓reduceIte]
      have hmem_r : ∃ e' ∈ rest, e'.entryLit.var = v := by
        obtain ⟨e', he', hve'⟩ := hmem
        rcases List.mem_cons.mp he' with rfl | hm; exact absurd hve' hev; exact ⟨e', hm, hve'⟩
      exact ih cur hdist_r hmem_r hneg (fun e' hm => hent e' (List.mem_cons_of_mem _ hm))
        (fun pref' e' rest' heq => hsuff (e :: pref') e' rest' (by simp [heq]))
private theorem ho2cdcl_step_existing {n : Nat} {π : VarOrder n} {cnf : CNF n}
    {prev : List (Clause n)} {st : MPRState n} {s : ResStep n} {ss : List (ResStep n)} {d : Clause n}
    (hprev_ex : ∀ d0 ∈ prev, ∃ d' ∈ st.db, clauseSetEq d' d0 = true)
    (hprev_ok : ∀ d0 ∈ prev, isTautology d0 = false ∧ d0.Nodup) (hs_ok : isTautology s.clause = false ∧ s.clause.Nodup)
    (hv2 : resStepsValid cnf (prev ++ [s.clause]) ss = true)
    (ho2 : resStepsHalfOrdered π (prev ++ [s.clause]) ss = true) (hcnf_db : ∀ ax ∈ cnf, ax ∈ st.db)
    (hlast_s : (ss = [] → s.clause = []) ∧ (∀ hne : ss ≠ [], (ss.getLast hne).clause = []))
    (hss_cases : ss = [] ∨ ss ≠ []) (hd : d ∈ st.db) (heqd : clauseSetEq d s.clause = true)
    (hrec : resStepsValid cnf (prev ++ [s.clause]) ss = true → resStepsHalfOrdered π (prev ++ [s.clause]) ss = true →
      (∀ d0 ∈ prev ++ [s.clause], isTautology d0 = false ∧ d0.Nodup) →
      ((([] : Clause n) ∈ st.db) ∨ (∀ d0 ∈ prev ++ [s.clause], ∃ d' ∈ st.db, clauseSetEq d' d0 = true)) →
      (∀ ax ∈ cnf, ax ∈ st.db) → (∀ hne : ss ≠ [], (ss.getLast hne).clause = []) → (([] : Clause n) ∈ st.db ∨ ss ≠ []) →
      ∃ acts : List (MPRAction n), mprStepsAllowed [amendPiD π, amendDecisionL] st acts ∧
        ([] : Clause n) ∈ (mprExec st acts).db ∧ acts.length ≤ (n + 1) * ss.length) :
    ∃ acts : List (MPRAction n), mprStepsAllowed [amendPiD π, amendDecisionL] st acts ∧
      ([] : Clause n) ∈ (mprExec st acts).db ∧ acts.length ≤ (n + 1) * (ss.length + 1) := by
  have hinv' : (([] : Clause n) ∈ st.db) ∨ ∀ d0 ∈ prev ++ [s.clause], ∃ d' ∈ st.db, clauseSetEq d' d0 = true :=
    Or.inr fun d0 hd0 => (List.mem_append.mp hd0).elim (hprev_ex d0)
      (fun h2 => (List.mem_singleton.mp h2) ▸ ⟨d, hd, heqd⟩)
  have hdone : ([] : Clause n) ∈ st.db ∨ ss ≠ [] := hss_cases.elim
    (fun rfl_s => Or.inl (by
      have hnil := hlast_s.1 rfl_s; rw [hnil] at heqd
      exact (List.eq_nil_iff_forall_not_mem.mpr fun _ hl =>
        by cases (clauseSetEq_iff.mp heqd _).mp hl) ▸ hd)) Or.inr
  obtain ⟨acts, ha, hm, hle⟩ := hrec hv2 ho2 (fun d0 hd0 =>
    (List.mem_append.mp hd0).elim (hprev_ok d0) (fun h => (List.mem_singleton.mp h) ▸ hs_ok))
    hinv' hcnf_db hlast_s.2 hdone
  exact ⟨acts, ha, hm, Nat.le_trans hle (Nat.mul_le_mul_left _ (by simp))⟩
private theorem ho2cdcl_learn_nil_finish {n : Nat} (π : VarOrder n) (st stN : MPRState n)
    (actsB : List (MPRAction n)) (hlen : actsB.length = n) (hr : mprStepsAllowed [amendPiD π, amendDecisionL] st actsB)
    (hstN : stN = mprExec st actsB) (w0 : MPRLearnWitness n)
    (hallow : AllowedAction [amendPiD π, amendDecisionL] stN (.learn w0 0)) (hw0_nil : w0.learned = []) {k : Nat} :
    ∃ acts : List (MPRAction n), mprStepsAllowed [amendPiD π, amendDecisionL] st acts ∧
      ([] : Clause n) ∈ (mprExec st acts).db ∧ acts.length ≤ (n + 1) * (k + 1) := by
  refine ⟨actsB ++ [.learn w0 0], by rw [mprStepsAllowed_append]; exact ⟨hr, hstN ▸ hallow, trivial⟩, ?_, ?_⟩
  · rw [mprExec_append]; dsimp [mprExec, MPRAction.apply]; simp only [List.isEmpty_iff.mpr hw0_nil, ↓reduceIte]
    exact List.mem_append_right _ List.mem_cons_self
  · simp only [List.length_append, List.length_singleton, hlen]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
private theorem ho2cdcl_resolve_step {n : Nat} {π : VarOrder n} {cnf : CNF n}
    {prev : List (Clause n)} {st : MPRState n} {v : Fin n} {c : Clause n} {ss : List (ResStep n)}
    (htr : st.tr = []) (hnil_st : ([] : Clause n) ∉ st.db) (htf_c : isTautology c = false)
    (hex_c : ¬st.db.any (fun d => clauseSetEq d c) = true)
    (hprev_ex : ∀ d ∈ prev, ∃ d' ∈ st.db, clauseSetEq d' d = true) (hcnf_db : ∀ ax ∈ cnf, ax ∈ st.db)
    (hlast_s : (ss = [] → c = []) ∧ (∀ hne : ss ≠ [], (ss.getLast hne).clause = [])) (hss_cases : ss = [] ∨ ss ≠ [])
    (hrec : ∀ st' : MPRState n, st'.tr = [] →
      ((([] : Clause n) ∈ st'.db) ∨ (∀ d0 ∈ prev ++ [c], ∃ d' ∈ st'.db, clauseSetEq d' d0 = true)) →
      (∀ ax ∈ cnf, ax ∈ st'.db) → (([] : Clause n) ∈ st'.db ∨ ss ≠ []) →
      ∃ acts : List (MPRAction n), mprStepsAllowed [amendPiD π, amendDecisionL] st' acts ∧
        ([] : Clause n) ∈ (mprExec st' acts).db ∧ acts.length ≤ (n + 1) * ss.length)
    (dSmIdx dBgIdx : Nat) (dSm dBg : Clause n) (pivLit : Lit n)
    (hsm_eq : st.db[dSmIdx]? = some dSm) (hbg_eq : st.db[dBgIdx]? = some dBg)
    (hpiv_v : pivLit.var = v) (hpiv_sm : pivLit ∈ dSm) (hneg_bg : litNeg pivLit ∈ dBg)
    (htf_sm : isTautology dSm = false) (htf_bg : isTautology dBg = false)
    (hsub_sm : ∀ lt ∈ dSm, lt = pivLit ∨ lt ∈ c) (hsub_bg : ∀ lt ∈ dBg, lt = litNeg pivLit ∨ lt ∈ c)
    (hho_sm : ∀ lt ∈ dSm, lt ≠ pivLit → (π.toFun lt.var).val < (π.toFun v).val)
    (hres_eq : ∀ lt, lt ∈ mprResolveUnit dBg dSm pivLit ↔ lt ∈ c) :
    ∃ acts : List (MPRAction n), mprStepsAllowed [amendPiD π, amendDecisionL] st acts ∧
      ([] : Clause n) ∈ (mprExec st acts).db ∧ acts.length ≤ (n + 1) * (ss.length + 1) := by
  let bTarget : Fin n → Bool := fun u => if u = v then pivLit.sign else !(memBool ⟨u, true⟩ c)
  have hpiv_sgn : pivLit.sign = bTarget v := (by simp [bTarget])
  have hc_false : ∀ lt ∈ c, lt.sign ≠ bTarget lt.var := fun lt hlt heq => by
    have hnev : lt.var ≠ v := fun heqv => by
      have lit_eq : ∀ {p : Lit n}, p.var = v → lt ≠ p → lt = litNeg p := fun {p} hpv hnp => by
        rcases lt with ⟨_, ls⟩; rcases p with ⟨_, ps⟩; dsimp at heqv hpv; subst heqv; subst hpv
        cases ls <;> cases ps <;> first | exact absurd rfl hnp | rfl
      rcases (mem_mprResolveUnit dBg dSm pivLit lt).mp ((hres_eq lt).mpr hlt) with ⟨hn1, hm1⟩ | ⟨hn2, hm2⟩
      · exact isTautology_false_iff.mp htf_bg _ hneg_bg (by rw [← lit_eq (by simp [litNeg, hpiv_v]) hn1]; exact hm1)
      · exact isTautology_false_iff.mp htf_sm pivLit hpiv_sm (by rw [← lit_eq hpiv_v hn2]; exact hm2)
    dsimp [bTarget] at heq; simp only [hnev, ↓reduceIte] at heq; rcases lt with ⟨_, ls⟩; dsimp at heq; cases ls
    · have heq' := heq.symm; rw [Bool.not_eq_false'] at heq'
      exact absurd (memBool_iff_mpr.mp heq') (isTautology_false_iff.mp htf_c _ hlt)
    · rw [memBool_iff_mpr.mpr hlt] at heq; cases heq
  have hbig_false : ∀ lt ∈ dBg, lt.sign ≠ bTarget lt.var := fun lt hlt =>
    (hsub_bg lt hlt).elim (fun he => by rw [he]; simp [litNeg, hpiv_v, hpiv_sgn]) (hc_false lt)
  have hbg_mem : dBg ∈ st.db := List.mem_of_getElem? hbg_eq
  have htr_run := ho2cdclTrailRun_inv π v pivLit hpiv_v bTarget hpiv_sgn dSmIdx dSm dBg c
    hpiv_sm hsub_sm hho_sm hc_false hbig_false st htr hnil_st hsm_eq hbg_mem n (Nat.le_refl n)
  let actsB := ho2cdclTrailRun π v pivLit dSmIdx bTarget n; let stN := mprExec st actsB
  have hactsB_len : actsB.length = n := ho2cdclTrailRun_length π v pivLit dSmIdx bTarget n (Nat.le_refl n)
  have hbig_fN : dBg.falsifiedBy (trailAssign stN.tr) = true := (Clause.falsifiedBy_iff _ _).mpr fun lt hlt => by
    obtain ⟨e, he, hev⟩ := trailHasVar_eq_true.mp ((htr_run.2.2.2.hasVar lt.var).mpr (π.toFun lt.var).isLt)
    have hass := trailAssign_of_mem_distinct htr_run.2.2.2.dist he; rw [hev] at hass
    have hs := (htr_run.2.2.2.entries e he).2.1; rw [hev] at hs; have hne := hbig_false lt hlt
    rw [hass]; cases h1 : lt.sign <;> cases h2 : e.entryLit.sign <;> simp_all
  have hv_inN : ∃ e ∈ stN.tr, e.entryLit.var = v := by
    obtain ⟨e, he, hev⟩ := trailHasVar_eq_true.mp ((htr_run.2.2.2.hasVar v).mpr (π.toFun v).isLt); exact ⟨e, he, hev⟩
  let outC := mprResolveUnit (dedupLits dBg) dSm pivLit
  let w : MPRLearnWitness n :=
    { startIdx := dBgIdx, steps := buildVLearnSteps v dSmIdx dSm stN.tr (dedupLits dBg), learned := outC }
  have hwalk := walk_buildVLearn_spec π v pivLit hpiv_v dSmIdx dSm c hpiv_sm hsub_sm hho_sm bTarget hc_false
    stN.db (htr_run.2.1 ▸ hsm_eq) stN.tr (dedupLits dBg) htr_run.2.2.2.dist hv_inN (mem_dedupLits.mpr hneg_bg)
    (fun e he => (htr_run.2.2.2.entries e he).2) htr_run.2.2.2.suffInv
  have hw_len : w.steps.length = stN.tr.length := buildVLearnSteps_length v dSmIdx dSm stN.tr (dedupLits dBg)
  have hpos_tr : 1 ≤ stN.tr.length := (by rw [htr_run.2.2.1]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) v.isLt)
  have hw_val : w.isValid stN = true := by
    dsimp [MPRLearnWitness.isValid, w, outC]; rw [htr_run.2.1] at hwalk ⊢; rw [hbg_eq]; dsimp
    rw [hw_len, hbig_fN, hwalk]; simp [hpos_tr]
  have hout_eq_c : clauseSetEq outC c = true :=
    clauseSetEq_iff.mpr fun lt => by rw [← hres_eq lt]; simp [outC, mem_mprResolveUnit, mem_dedupLits]
  have hnt_N : stN.isTerminal = false := by
    dsimp [MPRState.isTerminal]; rw [Bool.or_eq_false_iff]
    exact ⟨memBool_false_iff_mpr.mpr fun hm => hnil_st (htr_run.2.1 ▸ hm), List.all_eq_false.mpr
      ⟨dBg, htr_run.2.1 ▸ hbg_mem, by simpa using ho2cdcl_not_sat_of_inv htr_run.2.2.2 hbig_false⟩⟩
  by_cases h0 : ∃ w0 : MPRLearnWitness n,
      w0.isValid stN = true ∧ w0.learned = [] ∧ MPRAction.basicValid stN (.learn w0 0) = true
  · obtain ⟨w0, _, hw0_nil, hbv0⟩ := h0
    refine ho2cdcl_learn_nil_finish π st stN actsB hactsB_len htr_run.1 rfl w0
      ⟨hnt_N, hbv0, ?_, fun _ _ heq hne => by cases heq; exact absurd hw0_nil hne⟩ hw0_nil
    intro am ham; simp only [List.mem_cons, List.not_mem_nil, or_false] at ham
    rcases ham with rfl | rfl; exact trivial; exact fun hne => absurd hw0_nil hne
  · have hbv : MPRAction.basicValid stN (.learn w 0) = true := by
      dsimp [MPRAction.basicValid]; rw [hw_val, Bool.true_and]; split_ifs with he
      · rfl
      · have hne_out : outC ≠ [] := fun h => by simp [w, h] at he
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']; refine ⟨⟨?_, Nat.zero_le _⟩, ?_⟩
        · rw [List.any_eq_false]; intro d hd heqd
          have hany : st.db.any (fun d => clauseSetEq d c) = true :=
            List.any_eq_true.mpr ⟨d, htr_run.2.1 ▸ hd, clauseSetEq_trans heqd hout_eq_c⟩
          exact absurd hany hex_c
        · cases hm : outC.falsifiedBy (trailAssign (trailPrefix 0 stN.tr)) with
          | false => rfl
          | true => cases hout_c : outC with
            | nil => exact absurd hout_c hne_out
            | cons lt _ => have h1 := (Clause.falsifiedBy_iff _ _).mp hm lt (hout_c ▸ List.mem_cons_self)
                           rw [trailPrefix_zero] at h1; cases h1
    have hallow : AllowedAction [amendPiD π, amendDecisionL] stN (.learn w 0) := by
      refine ⟨hnt_N, hbv, ?_, fun w' b' heq _ h0' => by cases heq; exact absurd h0' h0⟩
      intro am ham; simp only [List.mem_cons, List.not_mem_nil, or_false] at ham
      rcases ham with rfl | rfl; exact trivial; exact fun _ => hw_len
    by_cases hout_nil : outC = []
    · exact ho2cdcl_learn_nil_finish π st stN actsB hactsB_len htr_run.1 rfl w hallow hout_nil
    · let st' := (MPRAction.learn w 0).apply stN
      have hne_b : outC.isEmpty = false := by
        cases hout : outC with
        | nil => exact absurd hout hout_nil
        | cons _ _ => rfl
      have hst'_db : st'.db = st.db ++ [outC] := by
        dsimp [st', MPRAction.apply, w]; rw [hne_b]; exact congrArg (· ++ [outC]) htr_run.2.1
      have hst'_tr : st'.tr = [] := by dsimp [st', MPRAction.apply, w]; rw [hne_b]; simp [trailPrefix_zero]
      have hinv' : (([] : Clause n) ∈ st'.db) ∨ ∀ d0 ∈ prev ++ [c], ∃ d' ∈ st'.db, clauseSetEq d' d0 = true :=
        Or.inr fun d0 hd0 => by
          rw [hst'_db]; rcases List.mem_append.mp hd0 with h1 | h2
          · obtain ⟨d', hd', heq'⟩ := hprev_ex d0 h1; exact ⟨d', List.mem_append_left _ hd', heq'⟩
          · obtain rfl := List.mem_singleton.mp h2; exact ⟨outC, List.mem_append_right _ List.mem_cons_self, hout_eq_c⟩
      have hdone : ([] : Clause n) ∈ st'.db ∨ ss ≠ [] := hss_cases.elim
        (fun rfl_s => by exfalso; have hnil := hlast_s.1 rfl_s; rw [hnil] at hout_eq_c
                         exact hout_nil (List.eq_nil_iff_forall_not_mem.mpr fun _ hlt =>
                           by cases (clauseSetEq_iff.mp hout_eq_c _).mp hlt)) Or.inr
      obtain ⟨acts_ss, ha_ss, hm_ss, hle_ss⟩ :=
        hrec st' hst'_tr hinv' (fun ax hax => hst'_db ▸ List.mem_append_left _ (hcnf_db ax hax)) hdone
      exact ⟨actsB ++ [.learn w 0] ++ acts_ss,
        by rw [mprStepsAllowed_append, mprStepsAllowed_append, mprExec_append]
           exact ⟨⟨htr_run.1, hallow, trivial⟩, ha_ss⟩,
        by rw [mprExec_append, mprExec_append]; exact hm_ss,
        by simp only [List.length_append, List.length_singleton, hactsB_len]; rw [Nat.mul_succ]; omega⟩
private theorem halfOrdered_to_orderedCDCLDecision_aux {n : Nat} (π : VarOrder n) (cnf : CNF n) :
    ∀ (rem : List (ResStep n)) (prev : List (Clause n)) (st : MPRState n),
      st.tr = [] → resStepsValid cnf prev rem = true → resStepsHalfOrdered π prev rem = true →
      (∀ d ∈ prev, isTautology d = false ∧ d.Nodup) →
      ((([] : Clause n) ∈ st.db) ∨ (∀ d ∈ prev, ∃ d' ∈ st.db, clauseSetEq d' d = true)) →
      (∀ ax ∈ cnf, ax ∈ st.db) → (∀ hne : rem ≠ [], (rem.getLast hne).clause = []) →
      (([] : Clause n) ∈ st.db ∨ rem ≠ []) →
      ∃ acts : List (MPRAction n), mprStepsAllowed [amendPiD π, amendDecisionL] st acts ∧
        ([] : Clause n) ∈ (mprExec st acts).db ∧ acts.length ≤ (n + 1) * rem.length
  | [], _, st, _, _, _, _, hinv, _, _, hnil =>
      hinv.elim (fun hm => ⟨[], trivial, hm, Nat.zero_le _⟩)
        (fun _ => hnil.elim (fun hm => ⟨[], trivial, hm, Nat.zero_le _⟩) fun hne => absurd rfl hne)
  | s :: ss, prev, st, htr, hv_orig, ho, hprev_ok, hinv, hcnf_db, hlast, _ => by
    by_cases hnil_st : ([] : Clause n) ∈ st.db
    · exact ⟨[], trivial, hnil_st, Nat.zero_le _⟩
    · have hprev_ex := hinv.elim (fun h => absurd h hnil_st) id
      have hs_ok := resStepsValid_props hprev_ok hv_orig s List.mem_cons_self
      have hv := hv_orig; simp only [resStepsValid, resStepsHalfOrdered, Bool.and_eq_true] at hv ho
      have hss_cases : ss = [] ∨ ss ≠ [] := match ss with | [] => Or.inl rfl | _ :: _ => Or.inr (by simp)
      have hlast_s : (ss = [] → s.clause = []) ∧ (∀ hne : ss ≠ [], (ss.getLast hne).clause = []) := by
        have hl0 := hlast (by simp)
        exact ⟨fun hnil => by subst hnil; simpa using hl0, fun hne => by rwa [List.getLast_cons hne] at hl0⟩
      let rec_fn := halfOrdered_to_orderedCDCLDecision_aux π cnf ss (prev ++ [s.clause]); cases s with
      | axiomClause c =>
        have hv1 := hv.1; simp only [ResStep.isValid, Bool.and_eq_true] at hv1
        obtain ⟨ax, hax, heq_c⟩ := List.any_eq_true.mp hv1.2
        exact ho2cdcl_step_existing hprev_ex hprev_ok hs_ok hv.2 ho.2 hcnf_db hlast_s hss_cases
          (hcnf_db ax hax) (clauseSetEq_symm heq_c) (rec_fn st htr)
      | resolve v iL iR c =>
        by_cases hex_c : st.db.any (fun d => clauseSetEq d c) = true
        · obtain ⟨d, hd, heqd⟩ := List.any_eq_true.mp hex_c
          exact ho2cdcl_step_existing hprev_ex hprev_ok hs_ok hv.2 ho.2
            hcnf_db hlast_s hss_cases hd heqd (rec_fn st htr)
        · have hv1 := hv.1; dsimp only [ResStep.isValid] at hv1
          rcases hL : prev[iL]? with _ | cL <;> rcases hR : prev[iR]? with _ | cR <;>
            first | (simp [hL, hR] at hv1; done) | skip
          rw [hL, hR] at hv1; simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hv1
          have hex := hv1.2; obtain ⟨dL, hdL, heqL⟩ := hprev_ex cL (List.mem_of_getElem? hL)
          obtain ⟨dR, hdR, heqR⟩ := hprev_ex cR (List.mem_of_getElem? hR)
          obtain ⟨cL', cR', hL', hR', hho_disj⟩ := resStepHalfOrdered_resolve_iff.mp ho.1
          rw [hL] at hL'; rw [hR] at hR'; cases hL'; cases hR'; have hpivLR := exactResValid_pivots hex
          have htf_dL : isTautology dL = false :=
            (by rw [isTautology_congr heqL]; exact (hprev_ok cL (List.mem_of_getElem? hL)).1)
          have htf_dR : isTautology dR = false :=
            (by rw [isTautology_congr heqR]; exact (hprev_ok cR (List.mem_of_getElem? hR)).1)
          have hside := ho2cdcl_resolve_step (v := v) htr hnil_st hv1.1.1 hex_c hprev_ex hcnf_db hlast_s hss_cases
            (fun st' htr' hi' hdb' hd' => rec_fn st' htr' hv.2 ho.2 (fun d0 hd0 =>
              (List.mem_append.mp hd0).elim (hprev_ok d0) (fun h => (List.mem_singleton.mp h) ▸ hs_ok))
              hi' hdb' hlast_s.2 hd')
          have harm (dSm dBg cSm cBg : Clause n) (hdSm : dSm ∈ st.db) (hdBg : dBg ∈ st.db) (pLit : Lit n)
              (hpv : pLit.var = v) (htfSm : isTautology dSm = false) (htfBg : isTautology dBg = false)
              (heqSm : clauseSetEq dSm cSm = true) (heqBg : clauseSetEq dBg cBg = true)
              (hpSm : pLit ∈ cSm) (hpBg : litNeg pLit ∈ cBg)
              (hresC : ∀ lt, lt ∈ c ↔ (lt ≠ pLit ∧ lt ∈ cSm) ∨ (lt ≠ litNeg pLit ∧ lt ∈ cBg))
              (hhoSm : ∀ lt ∈ cSm, lt ≠ pLit → (π.toFun lt.var).val < (π.toFun v).val) :=
            hside (listFindIdx dSm st.db) (listFindIdx dBg st.db) dSm dBg pLit
              (listFindIdx_spec hdSm) (listFindIdx_spec hdBg) hpv
              ((clauseSetEq_iff.mp heqSm _).mpr hpSm) ((clauseSetEq_iff.mp heqBg _).mpr hpBg) htfSm htfBg
              (fun lt hl => if he : lt = pLit then Or.inl he
                else Or.inr ((hresC lt).mpr (Or.inl ⟨he, (clauseSetEq_iff.mp heqSm lt).mp hl⟩)))
              (fun lt hl => if he : lt = litNeg pLit then Or.inl he
                else Or.inr ((hresC lt).mpr (Or.inr ⟨he, (clauseSetEq_iff.mp heqBg lt).mp hl⟩)))
              (fun lt hl hn => hhoSm lt ((clauseSetEq_iff.mp heqSm lt).mp hl) hn)
              (fun lt => by
                rw [mem_mprResolveUnit, hresC lt]
                simp only [clauseSetEq_iff.mp heqBg lt, clauseSetEq_iff.mp heqSm lt]; tauto)
          rcases hho_disj with hhoL | hhoR
          · exact harm dL dR cL cR hdL hdR ⟨v, true⟩ rfl htf_dL htf_dR heqL heqR hpivLR.1 hpivLR.2
              (fun lt => (exactResValid_mem_iff hex lt)) hhoL
          · exact harm dR dL cR cL hdR hdL ⟨v, false⟩ rfl htf_dR htf_dL heqR heqL hpivLR.2 hpivLR.1
              (fun lt => (exactResValid_mem_iff hex lt).trans Or.comm) hhoR
/-- **Proposition 3.5 (MPR19 §3.2):** every `π`-half-ordered resolution refutation of `cnf`
compiles to a `CDCL(π-D, DECISION-L)` refutation of size at most `(n + 1) * |Π|`. -/
theorem halfOrdered_to_orderedCDCLDecision {n : Nat} {π : VarOrder n} {cnf : CNF n} (p : HalfOrderedResProof π cnf) :
    ∃ q : MPRCDCLRefutation [amendPiD π, amendDecisionL] cnf, q.size ≤ (n + 1) * p.size := by
  obtain ⟨acts, ha, hm, hle⟩ := halfOrdered_to_orderedCDCLDecision_aux π cnf p.steps [] { db := cnf, tr := [] } rfl
    p.valid p.halfOrdered (fun _ h => by cases h) (Or.inr fun _ h => by cases h) (fun _ h => h) (fun _ => p.last_nil)
    (Or.inr p.nonempty); exact ⟨⟨acts, ha, hm⟩, hle⟩
/-- Polynomial simulation of `HalfOrdered` by `CDCL(π-D, DECISION-L)` (`≤ (n + 1) * |Π|`). -/
theorem orderedCDCLDecision_p_simulates_halfOrdered (πFam : ∀ n : Nat, VarOrder n) :
    PSimulates (orderedCDCLDecisionSystem πFam) (halfOrderedResSystem πFam) := by
  refine ⟨1, 2, fun {n cnf} p => ?_⟩; obtain ⟨q, hq⟩ := halfOrdered_to_orderedCDCLDecision p
  dsimp only [orderedCDCLDecisionSystem, halfOrderedResSystem]; refine ⟨q, Nat.le_trans hq ?_⟩
  rw [Nat.one_mul, Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
/-! ### Proposition 3.7: `CDCL(π-D, DECISION-L) → HalfOrdered` (`Lemmas 3.6 & 3.8`, `Eq. (17)`) -/
private def foldU {n : Nat} : List (ResStep n) → Nat → Clause n →
    List (TrailEntry n × Nat) → (Nat → Option (Nat × Clause n)) → List (ResStep n) × Nat × Clause n
  | acc, curIdx, cur, [], _ => (acc, curIdx, cur)
  | acc, curIdx, cur, (e, k) :: rest, uMap =>
      match uMap k with
      | some (uIdx, uC) =>
          if memBool (litNeg e.entryLit) cur then
            let nxt := mprResolveUnit cur uC e.entryLit
            let stp := if e.entryLit.sign then ResStep.resolve e.entryLit.var uIdx curIdx nxt
                       else ResStep.resolve e.entryLit.var curIdx uIdx nxt
            foldU (acc ++ [stp]) acc.length nxt rest uMap
          else foldU acc curIdx cur rest uMap
      | none => foldU acc curIdx cur rest uMap
private theorem foldU_step_valid_ho {n : Nat} (π : VarOrder n) (cnf : CNF n)
    {acc : List (ResStep n)} {curIdx uIdx : Nat} {cur uC : Clause n} {pLit : Lit n}
    (hc_map : optAt (acc.map ResStep.clause) curIdx = some cur)
    (hu_map : optAt (acc.map ResStep.clause) uIdx = some uC)
    (hneg_m : litNeg pLit ∈ cur) (hp_in : pLit ∈ uC)
    (hsm : clausePiSmall π (π.toFun pLit.var).val (uC.filter (fun lt => decide (lt ≠ pLit))) = true)
    (htf : isTautology (mprResolveUnit cur uC pLit) = false) :
    let nxt := mprResolveUnit cur uC pLit
    let stp := if pLit.sign then ResStep.resolve pLit.var uIdx curIdx nxt else ResStep.resolve pLit.var curIdx uIdx nxt
    stp.isValid cnf (acc.map ResStep.clause) = true ∧ resStepHalfOrdered π (acc.map ResStep.clause) stp = true := by
  intro nxt stp; dsimp only [optAt] at hc_map hu_map
  have hnd := nodup_mprResolveUnit cur uC pLit; rcases hl : pLit with ⟨v0, b0⟩; cases b0
  · have hstp : stp = .resolve v0 curIdx uIdx nxt := (by simp [stp, hl])
    have hnx : nxt = mprResolve cur uC v0 := (by simp [nxt, mprResolveUnit, hl])
    refine ⟨?_, (by
      rw [hstp]; exact resStepHalfOrdered_resolve_iff.mpr ⟨cur, uC, hc_map, hu_map, Or.inr fun lt hlt hne =>
        clausePiSmall_iff.mp (by simpa [hl] using hsm) lt (List.mem_filter.mpr ⟨hlt, by simpa [hl] using hne⟩)⟩)⟩
    rw [hstp]; dsimp [ResStep.isValid]; rw [hc_map, hu_map]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    exact ⟨⟨htf, hnd⟩, hnx ▸ exactResValid_exactResolvent (by simpa [litNeg, hl] using hneg_m) (hl ▸ hp_in)⟩
  · have hstp : stp = .resolve v0 uIdx curIdx nxt := (by simp [stp, hl])
    have hnx : nxt = mprResolve uC cur v0 := (by simp [nxt, mprResolveUnit, hl])
    refine ⟨?_, (by
      rw [hstp]; exact resStepHalfOrdered_resolve_iff.mpr ⟨uC, cur, hu_map, hc_map, Or.inl fun lt hlt hne =>
        clausePiSmall_iff.mp (by simpa [hl] using hsm) lt (List.mem_filter.mpr ⟨hlt, by simpa [hl] using hne⟩)⟩)⟩
    rw [hstp]; dsimp [ResStep.isValid]; rw [hu_map, hc_map]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    exact ⟨⟨htf, hnd⟩, hnx ▸ exactResValid_exactResolvent (hl ▸ hp_in) (by simpa [litNeg, hl] using hneg_m)⟩
private theorem foldU_spec {n : Nat} (π : VarOrder n) (cnf : CNF n) (tr : List (TrailEntry n)) (ex : Option (Lit n)) :
    ∀ (rem : List (TrailEntry n × Nat)) (acc : List (ResStep n)) (curIdx : Nat) (cur : Clause n)
      (uMap : Nat → Option (Nat × Clause n)),
      resStepsValid cnf [] acc = true → resStepsHalfOrdered π [] acc = true →
      curIdx < acc.length → acc[curIdx]?.map ResStep.clause = some cur → isTautology cur = false → cur.Nodup →
      (∀ lt ∈ cur, ex = some lt ∨ lt.falsifiedBy (trailAssign tr) = true) →
      (∀ lx, ex = some lx → (∀ q ∈ rem, q.1.entryLit.var ≠ lx.var) ∧
        (∀ q ∈ rem, ∀ uIdx uC, uMap q.2 = some (uIdx, uC) → lx ∉ uC ∧ litNeg lx ∉ uC)) →
      (∀ p ∈ rem, ∀ uIdx uC, uMap p.2 = some (uIdx, uC) →
        uIdx < acc.length ∧ acc[uIdx]?.map ResStep.clause = some uC ∧ p.1.entryLit ∈ uC ∧
        (∀ lt ∈ uC, lt = p.1.entryLit ∨ lt.falsifiedBy (trailAssign tr) = true) ∧
        clausePiSmall π (π.toFun p.1.entryLit.var).val (uC.filter (fun lt => decide (lt ≠ p.1.entryLit))) = true) →
      let res := foldU acc curIdx cur rem uMap
      (∃ extra, res.1 = acc ++ extra ∧ extra.length ≤ rem.length) ∧
      resStepsValid cnf [] res.1 = true ∧ resStepsHalfOrdered π [] res.1 = true ∧
      res.2.1 < res.1.length ∧ res.1[res.2.1]?.map ResStep.clause = some res.2.2 ∧
      (∀ lt ∈ res.2.2, ex = some lt ∨ lt.falsifiedBy (trailAssign tr) = true) ∧ res.2.2.Nodup ∧
      res.2.2 = foldClause (fun j => (uMap j).map Prod.snd) rem cur := by
  intro rem; induction rem with
  | nil =>
    intro acc curIdx cur uMap hv hho hlt hget _ hnd hcf _ _; dsimp only [foldU, foldClause]
    exact ⟨⟨[], by simp, Nat.zero_le _⟩, hv, hho, hlt, hget, hcf, hnd, rfl⟩
  | cons p rest ih =>
    rcases p with ⟨e, k⟩; intro acc curIdx cur uMap hv hho hlt hget htf hnd hcf hex hu; dsimp [foldU, foldClause]
    have hex_rest : ∀ lx, ex = some lx → (∀ q ∈ rest, q.1.entryLit.var ≠ lx.var) ∧
        (∀ q ∈ rest, ∀ uIdx uC, uMap q.2 = some (uIdx, uC) → lx ∉ uC ∧ litNeg lx ∉ uC) :=
      fun lx hx => ⟨fun q hq => (hex lx hx).1 q (List.mem_cons_of_mem _ hq),
        fun q hq => (hex lx hx).2 q (List.mem_cons_of_mem _ hq)⟩
    cases hm : uMap k with
    | none =>
      obtain ⟨⟨exs, hexs, hle⟩, hres⟩ :=
        ih acc curIdx cur uMap hv hho hlt hget htf hnd hcf hex_rest fun q hq => hu q (List.mem_cons_of_mem _ hq)
      exact ⟨⟨exs, hexs, Nat.le_trans hle (Nat.le_succ _)⟩, hres⟩
    | some val =>
      rcases val with ⟨uIdx, uC⟩; have hup := hu (e, k) List.mem_cons_self uIdx uC hm
      by_cases hneg : memBool (litNeg e.entryLit) cur = true
      · simp only [hneg, ↓reduceIte]; let nxt := mprResolveUnit cur uC e.entryLit
        let stp := if e.entryLit.sign then ResStep.resolve e.entryLit.var uIdx curIdx nxt
          else ResStep.resolve e.entryLit.var curIdx uIdx nxt
        have hnxt_cf : ∀ lt ∈ nxt, ex = some lt ∨ lt.falsifiedBy (trailAssign tr) = true := fun lt hlt_m =>
          ((mem_mprResolveUnit cur uC e.entryLit lt).mp hlt_m).elim (fun h => hcf lt h.2)
            (fun h => (hup.2.2.2.1 lt h.2).elim (fun he => absurd he h.1) Or.inr)
        have hu_tf : isTautology uC = false := by cases hgu : acc[uIdx]? with
          | none => rw [hgu] at hup; cases hup.2.1
          | some su => have hmap := hup.2.1; rw [hgu, Option.map_some, Option.some.injEq] at hmap
                       exact hmap ▸ (resStepsValid_props (fun _ h => by cases h) hv su (List.mem_of_getElem? hgu)).1
        have hnxt_tf : isTautology nxt = false := isTautology_false_iff.mpr fun lt hlt1 hlt2 => by
          have chk_neg : ∀ (x : Lit n), x.falsifiedBy (trailAssign tr) = true →
              (litNeg x).falsifiedBy (trailAssign tr) = true → False := fun x hf1 hf2 => by
            have h1 := beq_iff_eq.mp hf1; have h2 := beq_iff_eq.mp hf2; dsimp [litNeg] at h2
            rw [h1] at h2; cases x.sign <;> simp at h2
          rcases (mem_mprResolveUnit cur uC e.entryLit lt).mp hlt1 with ⟨_, hc1⟩ | ⟨hne1, hu1⟩ <;>
            rcases (mem_mprResolveUnit cur uC e.entryLit (litNeg lt)).mp hlt2 with ⟨_, hc2⟩ | ⟨hne2, hu2⟩
          · exact isTautology_false_iff.mp htf lt hc1 hc2
          · exact (hcf lt hc1).elim (fun hx => ((hex lt hx).2 (e, k) List.mem_cons_self uIdx uC hm).2 hu2)
              fun hf1 => chk_neg lt hf1 ((hup.2.2.2.1 _ hu2).elim (fun h => absurd h hne2) id)
          · exact (hcf (litNeg lt) hc2).elim (fun hx => ((hex _ hx).2 (e, k) List.mem_cons_self uIdx uC hm).2
              (by simpa [litNeg_litNeg] using hu1)) fun hf2 =>
              chk_neg lt ((hup.2.2.2.1 _ hu1).elim (fun h => absurd h hne1) id) hf2
          · exact isTautology_false_iff.mp hu_tf lt hu1 hu2
        have hvh := foldU_step_valid_ho π cnf (by dsimp [optAt]; rw [List.getElem?_map, hget])
          (by dsimp [optAt]; rw [List.getElem?_map, hup.2.1]) (memBool_iff_mpr.mp hneg) hup.2.2.1 hup.2.2.2.2 hnxt_tf
        have hv1 : resStepsValid cnf [] (acc ++ [stp]) = true := by
          rw [resStepsValid_append, hv, Bool.true_and, List.nil_append]; exact (Bool.and_eq_true _ _).mpr ⟨hvh.1, rfl⟩
        have hho1 : resStepsHalfOrdered π [] (acc ++ [stp]) = true := by
          rw [resStepsHalfOrdered_append, hho, Bool.true_and, List.nil_append]
          exact (Bool.and_eq_true _ _).mpr ⟨hvh.2, rfl⟩
        have hstpc : stp.clause = nxt := (by dsimp [stp]; split_ifs <;> rfl); let acc1 := acc ++ [stp]
        have hget1 : acc1[acc.length]?.map ResStep.clause = some nxt := by
          dsimp [acc1]; rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; simp [hstpc]
        have hu1 : ∀ q ∈ rest, ∀ j c', uMap q.2 = some (j, c') →
            j < acc1.length ∧ acc1[j]?.map ResStep.clause = some c' ∧ q.1.entryLit ∈ c' ∧
            (∀ lt ∈ c', lt = q.1.entryLit ∨ lt.falsifiedBy (trailAssign tr) = true) ∧
            clausePiSmall π (π.toFun q.1.entryLit.var).val (c'.filter (fun lt => decide (lt ≠ q.1.entryLit))) = true :=
          fun q hq j c' hqm => by
            have hq0 := hu q (List.mem_cons_of_mem _ hq) j c' hqm
            exact ⟨by simp [acc1]; omega,
              by dsimp [acc1]; rw [List.getElem?_append_left hq0.1]; exact hq0.2.1, hq0.2.2⟩
        obtain ⟨⟨exs, hexs, hle⟩, hrec⟩ := ih acc1 acc.length nxt uMap hv1 hho1
          (by simp [acc1]) hget1 hnxt_tf (nodup_mprResolveUnit cur uC e.entryLit) hnxt_cf hex_rest hu1
        exact ⟨⟨stp :: exs, by simpa [acc1, List.append_assoc] using hexs, by simp; omega⟩, hrec⟩
      · have hnf := Bool.eq_false_iff.mpr hneg; simp only [hnf, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨⟨exs, hexs, hle⟩, hres⟩ :=
          ih acc curIdx cur uMap hv hho hlt hget htf hnd hcf hex_rest fun q hq => hu q (List.mem_cons_of_mem _ hq)
        exact ⟨⟨exs, hexs, Nat.le_trans hle (Nat.le_succ _)⟩, hres⟩
private def buildUMapDown {n : Nat} (db : CNF n) (tr : List (TrailEntry n)) (steps : List (MPRLearnStep n))
    (acc : List (ResStep n)) : Nat → List (ResStep n) × (Nat → Option (Nat × Clause n))
  | 0 => (acc, fun _ => none)
  | rem + 1 =>
      let prev := buildUMapDown db tr steps acc rem; let acc1 := prev.1; let uMap1 := prev.2
      let i := steps.length - (rem + 1)
      match tr[i]?, steps[i]? with
      | some _, some (some (rIdx, _)) => match db[rIdx]? with
          | some rC => let rIdxAcc := findClauseIdx acc1 rC; match acc1[rIdxAcc]? with
              | some sAcc =>
                  let folded :=
                    foldU acc1 rIdxAcc sAcc.clause ((zipIdxFrom 0 (tr.take steps.length)).drop (i + 1)) uMap1
                  (folded.1, fun k => if k = i then some (folded.2.1, folded.2.2) else uMap1 k)
              | none => (acc1, uMap1)
          | none => (acc1, uMap1)
      | _, _ => (acc1, uMap1)
private theorem mem_zipIdxFrom_drop_of {α : Type} (xs : List α) {k m q : Nat} {x : α}
    (hkq : k ≤ q) (hqm : q < m) (_hle : m ≤ xs.length) (hx : xs[q]? = some x) :
    (x, q) ∈ (zipIdxFrom 0 (xs.take m)).drop k := by
  rw [zipIdxFrom_drop, Nat.zero_add]; let ys := (xs.take m).drop k
  have hys : ys[q - k]? = some x := by
    dsimp [ys]; rw [List.getElem?_drop, List.getElem?_take_of_lt (by omega : k + (q - k) < m),
      show k + (q - k) = q by omega]; exact hx
  have hm := mem_zipIdxFrom_of_getElem? k ys hys; rwa [show k + (q - k) = q by omega] at hm
private theorem mem_zipIdxFrom_drop_mem {α : Type} {xs : List α} {k m : Nat} {p : α × Nat}
    (hle : m ≤ xs.length) (hp : p ∈ (zipIdxFrom 0 (xs.take m)).drop k) : k ≤ p.2 ∧ p.2 < m ∧ xs[p.2]? = some p.1 := by
  rw [zipIdxFrom_drop, Nat.zero_add] at hp; obtain ⟨h1, h2, h3⟩ := mem_zipIdxFrom k ((xs.take m).drop k) hp
  have h2' : p.2 < m := (by simp only [List.length_drop, List.length_take] at h2; omega)
  refine ⟨h1, h2', ?_⟩; rw [List.getElem?_drop, List.getElem?_take] at h3
  simpa only [show k + (p.2 - k) = p.2 by omega, h2', ↓reduceIte] using h3
private theorem option_map_snd_eq_some {α β : Type} {x : Option (α × β)} {y : β} (h : x.map Prod.snd = some y) :
    ∃ a, x = some (a, y) := by
  cases x with
  | none => cases h
  | some p => exact ⟨p.1, by cases h; rfl⟩
private theorem foldClause_uCl_update_gt {n : Nat} (uMap : Nat → Option (Nat × Clause n))
    (i : Nat) (val : Nat × Clause n) (rem : List (TrailEntry n × Nat)) (init : Clause n) (hge : ∀ p ∈ rem, i < p.2) :
    clauseSetEq (foldClause (fun k => (uMap k).map Prod.snd) rem init)
      (foldClause (fun k => (if k = i then some val else uMap k).map Prod.snd) rem init) = true :=
  foldClause_uCl_congr rem init fun p hp => by
    have hne : p.2 ≠ i := Nat.ne_of_gt (hge p hp); simp only [hne, ↓reduceIte]; cases uMap p.2 with
    | none => exact Or.inl ⟨rfl, rfl⟩
    | some pr => exact Or.inr ⟨pr.2, pr.2, rfl, rfl, clauseSetEq_iff.mpr fun _ => Iff.rfl⟩
private structure UNodeInv {n : Nat} (π : VarOrder n) (db : CNF n) (tr : List (TrailEntry n))
    (steps : List (MPRLearnStep n)) (out : Clause n) (acc : List (ResStep n))
    (uMap : Nat → Option (Nat × Clause n))
    (j uIdx : Nat) (uC : Clause n) (e : TrailEntry n) (rC : Clause n) : Prop where
  hm : uMap j = some (uIdx, uC)
  hlt : uIdx < acc.length
  hget : acc[uIdx]?.map ResStep.clause = some uC
  htr : tr[j]? = some e
  he : e.entryLit ∈ uC
  hdrop : ∀ lt ∈ uC, lt = e.entryLit ∨ lt.falsifiedBy (trailAssign (tr.drop (j + 1))) = true
  hout : ∀ lt ∈ uC, lt = e.entryLit ∨ lt ∈ out
  hpi : clausePiSmall π (π.toFun e.entryLit.var).val (uC.filter (fun lt => decide (lt ≠ e.entryLit))) = true
  helim : ∀ q, j < q → q < steps.length → (∃ p, steps[q]? = some (some p)) →
    ∀ eq, tr[q]? = some eq → litNeg eq.entryLit ∉ uC
  hfc : clauseSetEq uC (foldClause (fun k => (uMap k).map Prod.snd)
    ((zipIdxFrom 0 (tr.take steps.length)).drop (j + 1)) (dedupLits rC)) = true
private theorem uMap_lookup_unode {n : Nat} {π : VarOrder n} {db : CNF n} {tr : List (TrailEntry n)}
    {steps : List (MPRLearnStep n)} {out : Clause n} {acc : List (ResStep n)}
    {uMap : Nat → Option (Nat × Clause n)} {start : Nat}
    (hmap : ∀ j, start ≤ j → j < steps.length → match steps[j]? with
      | some (some (rIdx, _)) =>
          ∃ uIdx uC e rC, db[rIdx]? = some rC ∧ UNodeInv π db tr steps out acc uMap j uIdx uC e rC
      | _ => uMap j = none)
    {q : Nat} (hq1 : start ≤ q) (hq2 : q < steps.length) {eq : TrailEntry n} (htrq : tr[q]? = some eq) :
    (∀ uIdx uC, uMap q = some (uIdx, uC) → ∃ rCq, UNodeInv π db tr steps out acc uMap q uIdx uC eq rCq) ∧
    ((∃ p', steps[q]? = some (some p')) → ∃ uIdx uC, uMap q = some (uIdx, uC)) := by
  have hm := hmap q hq1 hq2; cases hsq : steps[q]? with
  | none => exact absurd hsq (by simp [List.getElem?_eq_getElem hq2])
  | some optq => cases optq with
      | none => rw [hsq] at hm; exact ⟨(fun _ _ hqm => by rw [hm] at hqm; cases hqm), (fun ⟨_, hp'⟩ => by cases hp')⟩
      | some _ =>
        rw [hsq] at hm; obtain ⟨uIdx, uC, e', rCq, _, hu⟩ := hm
        have hqe : e' = eq := Option.some.inj (hu.htr.symm.trans htrq)
        exact ⟨(fun u' c' hqm => by rw [hu.hm] at hqm; cases hqm; exact ⟨rCq, hqe ▸ hu⟩), (fun _ => ⟨uIdx, uC, hu.hm⟩)⟩
private structure BuildUMapInv {n : Nat} (π : VarOrder n) (cnf db : CNF n) (tr : List (TrailEntry n))
    (steps : List (MPRLearnStep n)) (out : Clause n) (acc0 : List (ResStep n))
    (rem : Nat) (res : List (ResStep n) × (Nat → Option (Nat × Clause n))) : Prop where
  hex : ∃ extra, res.1 = acc0 ++ extra ∧ extra.length ≤ rem * steps.length
  hv : resStepsValid cnf [] res.1 = true
  hho : resStepsHalfOrdered π [] res.1 = true
  hnone : ∀ j, j < steps.length - rem ∨ steps.length ≤ j → res.2 j = none
  hmap : ∀ j, steps.length - rem ≤ j → j < steps.length → match steps[j]? with
    | some (some (rIdx, _)) =>
        ∃ uIdx uC e rC, db[rIdx]? = some rC ∧ UNodeInv π db tr steps out res.1 res.2 j uIdx uC e rC
    | _ => res.2 j = none
private theorem buildUMapDown_step_some {n : Nat} (π : VarOrder n) (cnf db : CNF n) (tr : List (TrailEntry n))
    (steps : List (MPRLearnStep n)) (cur0 out : Clause n) (htinv : OrdTrailInv π tr)
    (hle_m : steps.length ≤ tr.length) (hw : walkMPRLearn db tr steps cur0 = some out)
    (hdecL : out ≠ [] → steps.length = tr.length) (acc0 : List (ResStep n)) (rem : Nat) (hrem : rem + 1 ≤ steps.length)
    (ih1 : BuildUMapInv π cnf db tr steps out acc0 rem (buildUMapDown db tr steps acc0 rem))
    (hacc1_db : ∀ c ∈ db, isTautology c = false →
      ∃ s ∈ (buildUMapDown db tr steps acc0 rem).1, clauseSetEq s.clause c = true)
    (rIdx : Nat) (nextC : Clause n) (hsi : steps[steps.length - (rem + 1)]? = some (some (rIdx, nextC))) :
    BuildUMapInv π cnf db tr steps out acc0 (rem + 1) (buildUMapDown db tr steps acc0 (rem + 1)) := by
  let res1 := buildUMapDown db tr steps acc0 rem; let i := steps.length - (rem + 1)
  obtain ⟨ex1, hex1, hex1_len⟩ := ih1.hex
  have hi_lt : i < steps.length := Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.succ_pos rem) hrem) (Nat.succ_pos _)
  have hi_succ : i + 1 = steps.length - rem := by omega
  obtain ⟨e, rC, htr_i, hdb_r, _, hunit_r, hmem_out⟩ := walk_step_mem_out_of_used htinv.1 hw i rIdx nextC hsi
  have htf_r := not_isTautology_of_clauseIsUnitUnder hunit_r
  have hfind := findClauseIdx_spec (hacc1_db rC (List.mem_of_getElem? hdb_r) htf_r)
  obtain ⟨sAcc, hsAcc_get, hsAcc_eq⟩ := hfind.2
  have hstep_def : buildUMapDown db tr steps acc0 (rem + 1) =
      let remEnt := (zipIdxFrom 0 (tr.take steps.length)).drop (i + 1)
      let fld := foldU res1.1 (findClauseIdx res1.1 rC) sAcc.clause remEnt res1.2
      (fld.1, fun k => if k = i then some (fld.2.1, fld.2.2) else res1.2 k) := by
    dsimp only [buildUMapDown, res1, i]; rw [hsi, htr_i]; dsimp; rw [hdb_r]; dsimp; rw [hsAcc_get]
  rw [hstep_def]; dsimp only; let remEnt := (zipIdxFrom 0 (tr.take steps.length)).drop (i + 1)
  have hremEnt_len : remEnt.length ≤ steps.length := by
    simp only [remEnt, List.length_drop, zipIdxFrom_length, List.length_take]; omega
  have hremEnt_mem : ∀ q ∈ remEnt, i + 1 ≤ q.2 ∧ q.2 < steps.length ∧ tr[q.2]? = some q.1 :=
    fun _ hq => mem_zipIdxFrom_drop_mem hle_m hq
  have htf_sAcc : isTautology sAcc.clause = false := (by rw [isTautology_congr hsAcc_eq]; exact htf_r)
  have hsAcc_nd := (resStepsValid_props (fun _ h => by cases h) ih1.hv sAcc (List.mem_of_getElem? hsAcc_get)).2
  have hsAcc_drop : ∀ lt ∈ sAcc.clause, lt = e.entryLit ∨ lt.falsifiedBy (trailAssign (tr.drop (i + 1))) = true :=
    fun lt hlt => (clauseIsUnitUnder_iff.mp hunit_r).2.2 lt ((clauseSetEq_iff.mp hsAcc_eq lt).mp hlt)
  have hcf_sAcc : ∀ lt ∈ sAcc.clause, some e.entryLit = some lt ∨ lt.falsifiedBy (trailAssign tr) = true :=
    fun lt hlt => (hsAcc_drop lt hlt).elim (fun h => Or.inl (congrArg some h.symm))
      (fun hf => Or.inr (lit_falsifiedBy_drop (i + 1) htinv.1 hf))
  have hmap_rem_prop : ∀ q ∈ remEnt, ∀ uIdx uC, res1.2 q.2 = some (uIdx, uC) →
      ∃ rCq, UNodeInv π db tr steps out res1.1 res1.2 q.2 uIdx uC q.1 rCq := fun q hq => by
    obtain ⟨h1, h2, h3⟩ := hremEnt_mem q hq; exact (uMap_lookup_unode ih1.hmap (by omega) h2 h3).1
  have hex_sAcc : ∀ lx, some e.entryLit = some lx → (∀ q ∈ remEnt, q.1.entryLit.var ≠ lx.var) ∧
      (∀ q ∈ remEnt, ∀ uIdx uC, res1.2 q.2 = some (uIdx, uC) → lx ∉ uC ∧ litNeg lx ∉ uC) := by
    intro lx hx; cases hx; refine ⟨fun q hq => ?_, fun q hq uIdx uC hqm => ?_⟩
    · obtain ⟨h1, _, h3⟩ := hremEnt_mem q hq; exact trail_drop_gt_nin htinv.1 h1 e q.1 htr_i h3
    · obtain ⟨h1, _, h3⟩ := hremEnt_mem q hq; obtain ⟨_, hu⟩ := hmap_rem_prop q hq uIdx uC hqm
      have hnin_v : ∀ lt ∈ uC, lt.var ≠ e.entryLit.var := fun lt hlt heqv =>
        (hu.hdrop lt hlt).elim (fun he_q => trail_drop_gt_nin htinv.1 h1 e q.1 htr_i h3 (by rw [← he_q]; exact heqv))
          (fun hf => lit_falsifiedBy_drop_var_ne htinv.1 (by omega : i < q.2 + 1) htr_i hf heqv)
      exact ⟨fun hin => hnin_v _ hin rfl, fun hin => hnin_v _ hin rfl⟩
  have hfold := foldU_spec π cnf tr (some e.entryLit) remEnt res1.1 (findClauseIdx res1.1 rC)
    sAcc.clause res1.2 ih1.hv ih1.hho hfind.1 (by rw [hsAcc_get]; rfl) htf_sAcc hsAcc_nd hcf_sAcc hex_sAcc
    fun q hq uIdx uC hqm => by
      obtain ⟨_, hu⟩ := hmap_rem_prop q hq uIdx uC hqm
      exact ⟨hu.hlt, hu.hget, hu.he, fun lt hlt =>
        (hu.hdrop lt hlt).elim Or.inl (fun hf => Or.inr (lit_falsifiedBy_drop _ htinv.1 hf)), hu.hpi⟩
  let fld := foldU res1.1 (findClauseIdx res1.1 rC) sAcc.clause remEnt res1.2; let uIdx := fld.2.1; let uC := fld.2.2
  have huC_eq_fold : uC = foldClause (fun j => (res1.2 j).map Prod.snd) remEnt sAcc.clause := hfold.2.2.2.2.2.2.2
  have he_in_uC : e.entryLit ∈ uC := huC_eq_fold ▸ foldClause_mem_of_nin_var _ e.entryLit remEnt sAcc.clause
    ((clauseSetEq_iff.mp hsAcc_eq _).mpr (clauseIsUnitUnder_iff.mp hunit_r).1)
    (fun q hq => (hex_sAcc e.entryLit rfl).1 q hq)
  have huC_drop : ∀ lt ∈ uC, lt = e.entryLit ∨ lt.falsifiedBy (trailAssign (tr.drop (i + 1))) = true := by
    rw [huC_eq_fold]; exact foldClause_drop_falsified tr htinv.1 (i + 1) e.entryLit _ remEnt sAcc.clause
      (fun q hq => ⟨(hremEnt_mem q hq).1, (hremEnt_mem q hq).2.2⟩)
      (fun q hq _ hpu => (hmap_rem_prop q hq _ _ (option_map_snd_eq_some hpu).choose_spec).choose_spec.hdrop) hsAcc_drop
  have huC_out : ∀ lt ∈ uC, lt = e.entryLit ∨ lt ∈ out := fun lt hlt =>
    if hlt_e : lt = e.entryLit then Or.inl hlt_e else Or.inr (by
      rw [huC_eq_fold] at hlt
      rcases foldClause_mem_cases _ remEnt sAcc.clause hlt with ⟨hs_m, hno⟩ | ⟨q, hq, uCq, hqu, hm, hne⟩
      · refine hmem_out lt ((clauseSetEq_iff.mp hsAcc_eq lt).mp hs_m) hlt_e fun q hq hqm hp eq htr_q heq_lt => ?_
        obtain ⟨_, _, hm1⟩ := (uMap_lookup_unode ih1.hmap (by omega) hqm htr_q).2 hp
        exact hno (eq, q) (mem_zipIdxFrom_drop_of tr hq (by omega) hle_m htr_q) (by dsimp [res1]; rw [hm1]; simp) heq_lt
      · obtain ⟨uIdx', hqm⟩ := option_map_snd_eq_some hqu
        exact ((hmap_rem_prop q hq uIdx' uCq hqm).choose_spec.hout lt hm).elim (fun h => absurd h hne) id)
  have huC_pi : clausePiSmall π (π.toFun e.entryLit.var).val
      (uC.filter (fun lt => decide (lt ≠ e.entryLit))) = true := by
    refine clausePiSmall_iff.mpr fun lt hlt => ?_; rw [List.mem_filter, decide_eq_true_eq] at hlt
    have hlt_out := (huC_out lt hlt.1).elim (fun h => absurd h hlt.2) id
    have hf_drop := (huC_drop lt hlt.1).elim (fun h => absurd h hlt.2) id
    have hm_tr : steps.length = tr.length := hdecL (fun hn => by rw [hn] at hlt_out; cases hlt_out)
    obtain ⟨ex, hex_m, hexl⟩ := mem_litNeg_of_falsifiedBy_trail hf_drop
    obtain ⟨t, ht_len, htx⟩ := List.getElem_of_mem hex_m; let d := i + 1 + t
    have htx' : tr[d]'(by simp only [List.length_drop] at ht_len; omega) = ex := by
      dsimp [d]; rw [← htx, List.getElem_drop]
    have hd_tr : d < tr.length := (by simp only [List.length_drop] at ht_len; omega)
    have hdec_d := (walk_mem_out_decision htinv.1 hw (hm_tr ▸ hd_tr) hd_tr
      (by rw [htx', hexl, litNeg_litNeg]; exact hlt_out)).2
    have htr_split : tr = tr.take d ++ (tr[d]'hd_tr) :: tr.drop (d + 1) :=
      (List.take_append_drop d tr).symm.trans (congrArg (tr.take d ++ ·) (List.drop_eq_getElem_cons hd_tr))
    have hlt_pi := ordTrail_decision_lt htinv htr_split hdec_d
      (List.mem_of_getElem? (by rw [List.getElem?_take_of_lt (by omega : i < d)]; exact htr_i))
    rwa [show (tr[d]'hd_tr).entryLit.var = lt.var by rw [htx', hexl]; rfl] at hlt_pi
  have huC_elim : ∀ q, i < q → q < steps.length → (∃ p', steps[q]? = some (some p')) →
      ∀ eq, tr[q]? = some eq → litNeg eq.entryLit ∉ uC := fun q hq1 hq2 hp' eq heq => by
    rw [huC_eq_fold]; refine foldClause_used_elim _ (litNeg eq.entryLit) remEnt sAcc.clause ?_ ?_
    · obtain ⟨_, _, hm1⟩ := (uMap_lookup_unode ih1.hmap (by omega) hq2 heq).2 hp'
      exact ⟨(eq, q), mem_zipIdxFrom_drop_of tr hq1 hq2 hle_m heq, rfl, by dsimp [res1]; rw [hm1]; simp⟩
    · intro p0 hp0 uC' hpu; obtain ⟨uIdx', hpm⟩ := option_map_snd_eq_some hpu
      obtain ⟨_, hu⟩ := hmap_rem_prop p0 hp0 uIdx' uC' hpm; obtain ⟨_, _, hq3'⟩ := hremEnt_mem p0 hp0
      by_cases hltq : p0.2 < q; · exact hu.helim q hltq hq2 hp' eq heq
      · by_cases heqq : p0.2 = q
        · have hpe : p0.1 = eq := Option.some.inj ((hq3'.symm).trans (heqq ▸ heq)); intro hin
          rcases hu.hdrop _ hin with he_eq | hf
          · rw [hpe] at he_eq; have hs := congrArg Lit.sign he_eq; dsimp [litNeg] at hs
            cases hb : eq.entryLit.sign <;> rw [hb] at hs <;> cases hs
          · exact lit_falsifiedBy_drop_var_ne htinv.1 (by omega : q < p0.2 + 1) heq hf rfl
        · intro hin; rcases hu.hdrop _ hin with he_eq | hf
          · exact trail_drop_gt_nin htinv.1 (by omega : q < p0.2) eq p0.1 heq hq3'
              (by rw [← congrArg Lit.var he_eq]; rfl)
          · exact lit_falsifiedBy_drop_var_ne htinv.1 (by omega : q < p0.2 + 1) heq hf rfl
  have hres2_len : ∃ extra, fld.1 = acc0 ++ extra ∧ extra.length ≤ (rem + 1) * steps.length := by
    obtain ⟨ex2, hex2, hex2_len⟩ := hfold.1
    exact ⟨ex1 ++ ex2, by rw [hex2, hex1, List.append_assoc], by
      rw [List.length_append, Nat.succ_mul]; exact Nat.add_le_add hex1_len (Nat.le_trans hex2_len hremEnt_len)⟩
  have huC_fc : clauseSetEq uC (foldClause
      (fun k => ((fun j => if j = i then some (uIdx, uC) else res1.2 j) k).map Prod.snd)
      remEnt (dedupLits rC)) = true :=
    clauseSetEq_trans (huC_eq_fold ▸ foldClause_congr _ remEnt (clauseSetEq_iff.mpr fun lt =>
      (clauseSetEq_iff.mp hsAcc_eq lt).trans mem_dedupLits.symm))
      (foldClause_uCl_update_gt res1.2 i (uIdx, uC) remEnt (dedupLits rC) fun p0 hp0 => (hremEnt_mem p0 hp0).1)
  refine ⟨hres2_len, hfold.2.1, hfold.2.2.1, ?_, ?_⟩
  · intro j hj; by_cases hij : j = i
    · exfalso; dsimp [i] at *; omega
    · simp only [hij, ↓reduceIte]; exact ih1.hnone j (hj.imp (fun h => by omega) id)
  · intro j hj1 hj2; by_cases hij : j = i
    · have hij' : j = i := hij; subst j; rw [hsi]
      exact ⟨uIdx, uC, e, rC, hdb_r, ⟨(by simp only [↓reduceIte]; rfl), hfold.2.2.2.1, hfold.2.2.2.2.1,
        htr_i, he_in_uC, huC_drop, huC_out, huC_pi, huC_elim, huC_fc⟩⟩
    · have hm1 := ih1.hmap j (by dsimp [i] at *; omega) hj2; cases hsj : steps[j]? with
      | none => rw [hsj] at hm1; simp only [hij, ↓reduceIte]; exact hm1
      | some optj => cases optj with
          | none => rw [hsj] at hm1; simp only [hij, ↓reduceIte]; exact hm1
          | some _ =>
            rw [hsj] at hm1; obtain ⟨uIdx', uC', ej, rCj, hdb_j, hu⟩ := hm1; obtain ⟨ex2, hex2, _⟩ := hfold.1
            have hfc_j' : clauseSetEq uC' (foldClause
                (fun k => (if k = i then some (uIdx, uC) else res1.2 k).map Prod.snd)
                ((zipIdxFrom 0 (tr.take steps.length)).drop (j + 1)) (dedupLits rCj)) = true :=
              clauseSetEq_trans hu.hfc (foldClause_uCl_update_gt res1.2 i (uIdx, uC) _ (dedupLits rCj)
                fun p0 hp0 => by have hp0_ge := (mem_zipIdxFrom_drop_mem hle_m hp0).1; dsimp [i] at *; omega)
            exact ⟨uIdx', uC', ej, rCj, hdb_j, ⟨(by simp only [hij, ↓reduceIte]; exact hu.hm),
              Nat.lt_of_lt_of_le hu.hlt (by rw [hex2, List.length_append]; exact Nat.le_add_right _ _),
              by rw [hex2, List.getElem?_append_left hu.hlt]; exact hu.hget,
              hu.htr, hu.he, hu.hdrop, hu.hout, hu.hpi, hu.helim, hfc_j'⟩⟩
private theorem buildUMapDown_spec {n : Nat} (π : VarOrder n) (cnf : CNF n)
    (db : CNF n) (tr : List (TrailEntry n)) (steps : List (MPRLearnStep n)) (cur0 out : Clause n)
    (htinv : OrdTrailInv π tr) (hle_m : steps.length ≤ tr.length)
    (hw : walkMPRLearn db tr steps cur0 = some out) (hdecL : out ≠ [] → steps.length = tr.length)
    (acc0 : List (ResStep n)) (hv0 : resStepsValid cnf [] acc0 = true) (hho0 : resStepsHalfOrdered π [] acc0 = true)
    (hdb_acc : ∀ c ∈ db, isTautology c = false → ∃ s ∈ acc0, clauseSetEq s.clause c = true) :
    ∀ rem, rem ≤ steps.length → BuildUMapInv π cnf db tr steps out acc0 rem (buildUMapDown db tr steps acc0 rem) := by
  intro rem; induction rem with
  | zero =>
      intro _; dsimp only [BuildUMapInv, buildUMapDown]
      exact ⟨⟨[], by simp, Nat.zero_le _⟩, hv0, hho0, (fun _ _ => rfl), fun j h1 h2 => by omega⟩
  | succ rem ih =>
      intro hrem; have ih1 := ih (Nat.le_of_lt hrem); let res1 := buildUMapDown db tr steps acc0 rem
      let i := steps.length - (rem + 1); obtain ⟨ex1, hex1, hex1_len⟩ := ih1.hex
      have hi_lt : i < steps.length := Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hrem) (Nat.succ_pos _)
      have hacc1_db : ∀ c ∈ db, isTautology c = false → ∃ s ∈ res1.1, clauseSetEq s.clause c = true :=
        fun c hc htf => by obtain ⟨s, hs, heq⟩ := hdb_acc c hc htf; exact ⟨s, hex1 ▸ List.mem_append_left _ hs, heq⟩
      cases hsi : steps[i]? with
      | none => exact absurd hsi (by simp [List.getElem?_eq_getElem hi_lt])
      | some opt => cases opt with
          | none =>
              have htr_i : tr[i]? = some (tr[i]'(Nat.lt_of_lt_of_le hi_lt hle_m)) := List.getElem?_eq_getElem _
              dsimp only [buildUMapDown]; rw [hsi, htr_i]; dsimp only
              refine ⟨⟨ex1, hex1, Nat.le_trans hex1_len (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩,
                ih1.hv, ih1.hho, (fun j hj => ih1.hnone j (by omega)), fun j hj1 hj2 => ?_⟩
              by_cases hij : j = i
              · subst j; rw [hsi]; exact ih1.hnone i (Or.inl (by omega))
              · exact ih1.hmap j (by omega) hj2
          | some p =>
              exact buildUMapDown_step_some π cnf db tr steps cur0 out htinv hle_m hw hdecL acc0 rem
                hrem ih1 hacc1_db p.1 p.2 hsi
private theorem foldClause_walkMPRLearn_eq {n : Nat} (db : CNF n) (tr : List (TrailEntry n))
    (steps : List (MPRLearnStep n)) (out : Clause n) (uCl : Nat → Option (Clause n))
    (hd : trailDistinctVars tr = true) (hle_m : steps.length ≤ tr.length)
    (hu_spec : ∀ j < steps.length, match steps[j]? with
      | some (some (rIdx, _)) => ∃ e rC uC, tr[j]? = some e ∧ db[rIdx]? = some rC ∧ uCl j = some uC ∧
          (∀ lt ∈ uC, lt = e.entryLit ∨ lt.falsifiedBy (trailAssign (tr.drop (j + 1))) = true) ∧
          (∀ q, j < q → q < steps.length → (∃ p, steps[q]? = some (some p)) →
            ∀ eq, tr[q]? = some eq → litNeg eq.entryLit ∉ uC) ∧
          clauseSetEq uC (foldClause uCl ((zipIdxFrom 0 (tr.take steps.length)).drop (j + 1)) (dedupLits rC)) = true
      | _ => uCl j = none) : ∀ rem, rem ≤ steps.length →
      ∀ cur, walkMPRLearn db (tr.drop (steps.length - rem)) (steps.drop (steps.length - rem)) cur = some out →
        clauseSetEq (foldClause uCl
          ((zipIdxFrom 0 (tr.take steps.length)).drop (steps.length - rem)) cur) out = true := by
  intro rem; induction rem with
  | zero =>
    intro _ cur hw; rw [Nat.sub_zero] at hw ⊢
    have hzip_m : (zipIdxFrom 0 (tr.take steps.length)).drop steps.length = [] := by
      rw [List.drop_eq_nil_iff, zipIdxFrom_length, List.length_take]; omega
    rw [List.drop_length] at hw; simp only [walkMPRLearn] at hw; cases hw; rw [hzip_m]
    exact clauseSetEq_iff.mpr fun _ => Iff.rfl
  | succ rem ih =>
    intro hrem cur hw; let k := steps.length - (rem + 1)
    have hk_lt : k < steps.length := Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hrem) (Nat.succ_pos _)
    have hk_tr : k < tr.length := Nat.lt_of_lt_of_le hk_lt hle_m
    have hk_succ : k + 1 = steps.length - rem := (by omega)
    have hzip_k : (zipIdxFrom 0 (tr.take steps.length)).drop k =
        (tr[k], k) :: (zipIdxFrom 0 (tr.take steps.length)).drop (k + 1) := by
      rw [zipIdxFrom_drop, Nat.zero_add,
        List.drop_eq_getElem_cons (by rw [List.length_take]; omega : k < (tr.take steps.length).length)]
      simp only [zipIdxFrom, List.getElem_take, zipIdxFrom_drop, Nat.zero_add]
    change walkMPRLearn db (tr.drop k) (steps.drop k) cur = some out at hw
    change clauseSetEq (foldClause uCl ((zipIdxFrom 0 (tr.take steps.length)).drop k) cur) out = true
    rw [List.drop_eq_getElem_cons hk_tr, List.drop_eq_getElem_cons hk_lt] at hw; rw [hzip_k]; cases hsk : steps[k]? with
    | none => simp [List.getElem?_eq_getElem hk_lt] at hsk
    | some opt =>
      rw [Option.some.inj ((List.getElem?_eq_getElem hk_lt).symm.trans hsk)] at hw
      have hu_k := hu_spec k hk_lt; rw [hsk] at hu_k; cases opt with
      | none =>
        dsimp [walkMPRLearn] at hw; split_ifs at hw; dsimp [foldClause]; rw [hu_k]; dsimp
        rw [hk_succ]; exact ih (Nat.le_of_lt hrem) cur (hk_succ ▸ hw)
      | some p =>
        rcases p with ⟨rIdx, nextC⟩; obtain ⟨ek, rCk, uCk, htr_k, hdb_k, hu_some, _, hu_elim, hu_fc⟩ := hu_k
        have hek_eq : tr[k] = ek := Option.some.inj ((List.getElem?_eq_getElem hk_tr).symm.trans htr_k)
        dsimp [walkMPRLearn] at hw; cases hrk : (tr[k]'hk_tr).reason? with
        | none => rw [hrk] at hw; cases hw
        | some _ =>
          rw [hrk] at hw; dsimp at hw; rw [hdb_k] at hw; dsimp at hw; split_ifs at hw with hcond
          simp only [Bool.and_eq_true, memBool_iff_mpr, beq_iff_eq] at hcond; rw [hek_eq] at hcond
          dsimp [foldClause]; rw [hu_some, hek_eq]; dsimp; simp only [memBool_iff_mpr.mpr hcond.1.1, ↓reduceIte]
          let rk := (zipIdxFrom 0 (tr.take steps.length)).drop (k + 1)
          have hrk_mem : ∀ p0 ∈ rk, k + 1 ≤ p0.2 ∧ p0.2 < steps.length ∧ tr[p0.2]? = some p0.1 :=
            fun _ hp0 => mem_zipIdxFrom_drop_mem hle_m hp0
          have hsplit : ∀ c₁ : Clause n, clauseSetEq (mprResolveUnit cur c₁ ek.entryLit)
              (cur.filter (fun lt => decide (lt ≠ litNeg ek.entryLit)) ++
                c₁.filter (fun lt => decide (lt ≠ ek.entryLit))) = true := fun _ =>
            clauseSetEq_iff.mpr fun _ => by
              simp only [mem_mprResolveUnit, List.mem_append, List.mem_filter, decide_eq_true_eq]; tauto
          have hnoop : foldClause uCl rk (uCk.filter (fun lt => decide (lt ≠ ek.entryLit))) =
              uCk.filter (fun lt => decide (lt ≠ ek.entryLit)) := by
            refine foldClause_noop uCl rk _ fun p0 hp0 => ?_; obtain ⟨h1, h2, h3⟩ := hrk_mem p0 hp0
            cases hsp0 : steps[p0.2]? with
            | none => simp [List.getElem?_eq_getElem h2] at hsp0
            | some opt0 => cases opt0 with
                | none => have h0 := hu_spec p0.2 h2; rw [hsp0] at h0; exact Or.inl h0
                | some _ => right; intro hm; exact hu_elim p0.2 h1 h2 ⟨_, hsp0⟩ p0.1 h3 (List.mem_filter.mp hm).1
          have hfilt_ne : clauseSetEq (foldClause uCl rk ((dedupLits rCk).filter (fun lt => decide (lt ≠ ek.entryLit))))
              ((foldClause uCl rk (dedupLits rCk)).filter (fun lt => decide (lt ≠ ek.entryLit))) = true := by
            refine foldClause_filter_ne uCl ek.entryLit rk (dedupLits rCk) fun p0 hp0 => ?_
            obtain ⟨h1, h2, h3⟩ := hrk_mem p0 hp0
            refine ⟨fun he => trail_drop_gt_nin hd h1 ek p0.1 htr_k h3 (by rw [← he]; rfl), fun uCq hqu => ?_⟩
            cases hsp0 : steps[p0.2]? with
            | none => simp [List.getElem?_eq_getElem h2] at hsp0
            | some opt0 => cases opt0 with
                | none => have h0 := hu_spec p0.2 h2; rw [hsp0] at h0; rw [h0] at hqu; cases hqu
                | some _ =>
                  have h0 := hu_spec p0.2 h2; rw [hsp0] at h0; obtain ⟨ep0, _, uCq', htrp0, _, hu_eq0, hdrop0, _⟩ := h0
                  rw [hqu] at hu_eq0; cases hu_eq0; rw [h3] at htrp0; cases htrp0; intro hin
                  exact (hdrop0 _ hin).elim
                    (fun he => trail_drop_gt_nin hd h1 ek p0.1 htr_k h3 (congrArg Lit.var he.symm))
                    (fun hf => lit_falsifiedBy_drop_var_ne hd (by omega : k < p0.2 + 1) htr_k hf rfl)
          have hmid : clauseSetEq (foldClause uCl rk (uCk.filter (fun lt => decide (lt ≠ ek.entryLit))))
              (foldClause uCl rk (rCk.filter (fun lt => decide (lt ≠ ek.entryLit)))) = true := by
            rw [hnoop]; have ha : clauseSetEq (uCk.filter (fun lt => decide (lt ≠ ek.entryLit)))
                ((foldClause uCl rk (dedupLits rCk)).filter (fun lt => decide (lt ≠ ek.entryLit))) = true :=
              clauseSetEq_iff.mpr fun lt => by
                dsimp [rk] at hu_fc ⊢; simp only [List.mem_filter, decide_eq_true_eq, clauseSetEq_iff.mp hu_fc lt]
            exact clauseSetEq_trans ha (clauseSetEq_trans (clauseSetEq_symm hfilt_ne)
              (foldClause_congr uCl rk (clauseSetEq_iff.mpr fun lt => by simp only [List.mem_filter, mem_dedupLits])))
          have heq_main : clauseSetEq (foldClause uCl rk (mprResolveUnit cur uCk ek.entryLit))
              (foldClause uCl rk nextC) = true := by
            have hA := clauseSetEq_trans (foldClause_congr uCl rk (hsplit uCk)) (foldClause_append_dist uCl rk _ _)
            have hB := clauseSetEq_trans (foldClause_congr uCl rk (hsplit rCk)) (foldClause_append_dist uCl rk _ _)
            have hAB : clauseSetEq (foldClause uCl rk (cur.filter (fun lt => decide (lt ≠ litNeg ek.entryLit))) ++
                  foldClause uCl rk (uCk.filter (fun lt => decide (lt ≠ ek.entryLit))))
                (foldClause uCl rk (cur.filter (fun lt => decide (lt ≠ litNeg ek.entryLit))) ++
                  foldClause uCl rk (rCk.filter (fun lt => decide (lt ≠ ek.entryLit)))) = true :=
              clauseSetEq_iff.mpr fun lt => by simp only [List.mem_append, clauseSetEq_iff.mp hmid lt]
            exact clauseSetEq_trans (clauseSetEq_trans hA hAB) (clauseSetEq_trans (clauseSetEq_symm hB)
              (foldClause_congr uCl rk (clauseSetEq_iff.mpr fun lt => by rw [hcond.2])))
          exact clauseSetEq_trans heq_main (by simpa [rk, hk_succ] using ih (Nat.le_of_lt hrem) nextC (hk_succ ▸ hw))
private def initialHOAcc {n : Nat} : CNF n → List (ResStep n)
  | [] => []
  | c :: cs => let p := initialHOAcc cs; let d := dedupLits c; if isTautology d then p else p ++ [.axiomClause d]
private theorem initialHOAcc_spec {n : Nat} (π : VarOrder n) : ∀ (cnf sub : CNF n), (∀ c ∈ sub, c ∈ cnf) →
      let acc := initialHOAcc sub; acc.length ≤ sub.length ∧ resStepsValid cnf [] acc = true ∧
      resStepsHalfOrdered π [] acc = true ∧
      ∀ c ∈ sub, isTautology c = false → ∃ s ∈ acc, clauseSetEq s.clause c = true := by
  intro cnf sub hsub; induction sub with
  | nil => exact ⟨Nat.zero_le _, rfl, rfl, fun _ h => by cases h⟩
  | cons c cs ih =>
    obtain ⟨hl, hv, hho, hmem⟩ := ih fun x hx => hsub x (List.mem_cons_of_mem _ hx); dsimp [initialHOAcc]
    by_cases ht : isTautology (dedupLits c) = true
    · simp only [ht, ↓reduceIte]; refine ⟨Nat.le_trans hl (Nat.le_succ _), hv, hho, fun d hd htf => ?_⟩
      rcases List.mem_cons.mp hd with rfl | hm
      · have htf' : isTautology (dedupLits d) = false := by
          rwa [isTautology_congr (clauseSetEq_iff.mpr fun _ => mem_dedupLits)]
        rw [ht] at htf'; cases htf'
      · exact hmem d hm htf
    · have htf_d : isTautology (dedupLits c) = false := Bool.eq_false_iff.mpr ht
      simp only [htf_d, Bool.false_eq_true, ↓reduceIte]
      have hsv : (ResStep.axiomClause (dedupLits c)).isValid cnf ((initialHOAcc cs).map ResStep.clause) = true := by
        simp only [ResStep.isValid, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, htf_d, List.any_eq_true]
        exact ⟨⟨trivial, nodup_dedupLits c⟩, c, hsub c List.mem_cons_self, clauseSetEq_iff.mpr fun _ => mem_dedupLits⟩
      have hv1 : resStepsValid cnf [] (initialHOAcc cs ++ [.axiomClause (dedupLits c)]) = true := by
        rw [resStepsValid_append, hv, Bool.true_and, List.nil_append]; simp [resStepsValid, hsv]
      have hho1 : resStepsHalfOrdered π [] (initialHOAcc cs ++ [.axiomClause (dedupLits c)]) = true := by
        rw [resStepsHalfOrdered_append, hho, Bool.true_and, List.nil_append]
        simp [resStepsHalfOrdered, resStepHalfOrdered]
      refine ⟨by simp only [List.length_append, List.length_cons, List.length_nil]; omega, hv1, hho1, fun d hd _ => ?_⟩
      rcases List.mem_cons.mp hd with rfl | hm
      · exact ⟨.axiomClause (dedupLits d), List.mem_append_right _ List.mem_cons_self,
          clauseSetEq_iff.mpr fun _ => mem_dedupLits⟩
      · obtain ⟨s, hs, heq⟩ := hmem d hm (by assumption); exact ⟨s, List.mem_append_left _ hs, heq⟩
private theorem halfOrderedProof_of_empty {n : Nat} {π : VarOrder n} {cnf : CNF n}
    (acc : List (ResStep n)) (hv : resStepsValid cnf [] acc = true)
    (hho : resStepsHalfOrdered π [] acc = true) (hem : ∃ s ∈ acc, s.clause = []) :
    ∃ p : HalfOrderedResProof π cnf, p.size ≤ acc.length := by
  obtain ⟨s, hs, hnil⟩ := hem; obtain ⟨idx, hlt, hget⟩ := List.getElem_of_mem hs; let pref := acc.take (idx + 1)
  have hplen : pref.length = idx + 1 := (by simp [pref, List.length_take]; omega)
  have hpne : pref ≠ [] := fun h => by have := congrArg List.length h; rw [hplen] at this; simp at this
  have hplast : (pref.getLast hpne).clause = [] := by
    rw [List.getLast_eq_getElem hpne]; simp only [pref, hplen, Nat.add_sub_cancel, List.getElem_take]
    rw [hget]; exact hnil
  have hpho : resStepsHalfOrdered π [] pref = true := by
    have h1 : resStepsHalfOrdered π [] (pref ++ acc.drop (idx + 1)) = true := by
      simpa only [pref, List.take_append_drop] using hho
    rw [resStepsHalfOrdered_append, Bool.and_eq_true] at h1; exact h1.1
  exact ⟨⟨⟨pref, resStepsValid_take cnf [] acc (idx + 1) hv, hpne, hplast⟩, hpho⟩,
    by show pref.length ≤ acc.length; rw [hplen]; omega⟩
private theorem ho_learn_acc_step {n : Nat} (π : VarOrder n) (cnf : CNF n) (st : MPRState n)
    (acc : List (ResStep n)) (htinv : OrdTrailInv π st.tr)
    (hv : resStepsValid cnf [] acc = true) (hho : resStepsHalfOrdered π [] acc = true)
    (hdb : ∀ c ∈ st.db, isTautology c = false → ∃ s ∈ acc, clauseSetEq s.clause c = true)
    (w : MPRLearnWitness n) (backLen : Nat)
    (hallow : AllowedAction [amendPiD π, amendDecisionL] st (.learn w backLen)) :
    ∃ acc1 : List (ResStep n), acc1.length ≤ acc.length + (n + 1) * (n + 1) ∧
      resStepsValid cnf [] acc1 = true ∧ resStepsHalfOrdered π [] acc1 = true ∧
      ∀ c ∈ ((MPRAction.learn w backLen).apply st).db, isTautology c = false →
        ∃ s ∈ acc1, clauseSetEq s.clause c = true := by
  have hbv := hallow.2.1; dsimp [MPRAction.basicValid, MPRLearnWitness.isValid] at hbv
  simp only [Bool.and_eq_true] at hbv; cases hg0 : st.db[w.startIdx]? with
  | none => rw [hg0] at hbv; cases hbv.1.2
  | some c₀ =>
    rw [hg0] at hbv; dsimp at hbv; simp only [Bool.and_eq_true, beq_iff_eq] at hbv
    have hc₀_f : c₀.falsifiedBy (trailAssign st.tr) = true := hbv.1.2.1
    have hw_walk : walkMPRLearn st.db st.tr w.steps (dedupLits c₀) = some w.learned := hbv.1.2.2
    have hle_m : w.steps.length ≤ st.tr.length := walkMPRLearn_length_le hw_walk
    have htr_le : st.tr.length ≤ n := trail_length_le_of_nodup (trailDistinctVars_nodup htinv.1)
    have hdecL : w.learned ≠ [] → w.steps.length = st.tr.length :=
      hallow.2.2.1 amendDecisionL (List.mem_cons_of_mem _ List.mem_cons_self)
    let resU := buildUMapDown st.db st.tr w.steps acc w.steps.length
    have hbu := buildUMapDown_spec π cnf st.db st.tr w.steps (dedupLits c₀) w.learned htinv
      hle_m hw_walk hdecL acc hv hho hdb w.steps.length (Nat.le_refl _)
    have htf_c₀ : isTautology c₀ = false := not_isTautology_of_falsifiedBy hc₀_f
    have hfind0 := findClauseIdx_spec (by
      obtain ⟨s0, hs0, heq0⟩ := hdb c₀ (List.mem_of_getElem? hg0) htf_c₀
      exact ⟨s0, hbu.hex.choose_spec.1 ▸ List.mem_append_left _ hs0, heq0⟩)
    obtain ⟨s₀, hs₀_get, hs₀_eq⟩ := hfind0.2
    have hs₀_f : s₀.clause.falsifiedBy (trailAssign st.tr) = true := (Clause.falsifiedBy_iff _ _).mpr fun lt hlt =>
      (Clause.falsifiedBy_iff _ _).mp hc₀_f lt ((clauseSetEq_iff.mp hs₀_eq lt).mp hlt)
    have hs₀_nd := (resStepsValid_props (fun _ h => by cases h) hbu.hv s₀ (List.mem_of_getElem? hs₀_get)).2
    let allEnt := zipIdxFrom 0 (st.tr.take w.steps.length)
    have hallEnt_mem : ∀ q ∈ allEnt, q.2 < w.steps.length ∧ st.tr[q.2]? = some q.1 := by
      intro q hq; obtain ⟨_, h2, h3⟩ := mem_zipIdxFrom 0 (st.tr.take w.steps.length) hq
      have h2' : q.2 < w.steps.length := (by simp only [List.length_take] at h2; omega)
      refine ⟨h2', ?_⟩; rw [Nat.sub_zero, List.getElem?_take_of_lt h2'] at h3; exact h3
    have hfold0 := foldU_spec π cnf st.tr none allEnt resU.1 (findClauseIdx resU.1 c₀) s₀.clause
      resU.2 hbu.hv hbu.hho hfind0.1 (by rw [hs₀_get]; rfl) (not_isTautology_of_falsifiedBy hs₀_f) hs₀_nd
      (fun lt hlt => Or.inr (beq_iff_eq.mpr ((Clause.falsifiedBy_iff _ _).mp hs₀_f lt hlt))) (fun _ h => by cases h)
      (fun p hp uIdx uC hpm => by
        obtain ⟨h1, h2⟩ := hallEnt_mem p hp; have hm := hbu.hmap p.2 (by simp) h1; cases hsp : w.steps[p.2]? with
        | none => simp [List.getElem?_eq_getElem h1] at hsp
        | some opt => cases opt with
            | none => rw [hsp] at hm; rw [hm] at hpm; cases hpm
            | some _ =>
              rw [hsp] at hm; obtain ⟨_, _, _, _, _, hu⟩ := hm; rw [hu.hm] at hpm; cases hpm
              have hgetp := hu.htr; rw [h2] at hgetp; cases hgetp
              exact ⟨hu.hlt, hu.hget, hu.he, fun lt hlt =>
                (hu.hdrop lt hlt).elim Or.inl (fun hf => Or.inr (lit_falsifiedBy_drop _ htinv.1 hf)), hu.hpi⟩)
    let fld0 := foldU resU.1 (findClauseIdx resU.1 c₀) s₀.clause allEnt resU.2
    have hres_eq_learn : clauseSetEq fld0.2.2 w.learned = true := by
      rw [hfold0.2.2.2.2.2.2.2]; refine clauseSetEq_trans (foldClause_congr _ allEnt
        (clauseSetEq_iff.mpr fun lt => (clauseSetEq_iff.mp hs₀_eq lt).trans mem_dedupLits.symm)) ?_
      have h2 := foldClause_walkMPRLearn_eq st.db st.tr w.steps w.learned
        (fun j => (resU.2 j).map Prod.snd) htinv.1 hle_m (fun j hj => by
          have hm := hbu.hmap j (by simp) hj; cases hsj : w.steps[j]? with
          | none => simp [List.getElem?_eq_getElem hj] at hsj
          | some opt => cases opt with
              | none => rw [hsj] at hm; dsimp [resU]; rw [hm]; rfl
              | some _ =>
                rw [hsj] at hm; obtain ⟨_, uC', e', rCj, hdbj, hu⟩ := hm
                exact ⟨e', rCj, uC', hu.htr, hdbj, by dsimp [resU]; rw [hu.hm]; rfl,
                  hu.hdrop, hu.helim, hu.hfc⟩)
        w.steps.length (Nat.le_refl _) (dedupLits c₀) (by simpa using hw_walk)
      simpa [allEnt] using h2
    have hfld0_len : fld0.1.length ≤ acc.length + (n + 1) * (n + 1) := by
      obtain ⟨ex1, hex1, hex1_len⟩ := hbu.hex; obtain ⟨ex2, hex2, hex2_len⟩ := hfold0.1
      have hall_len : allEnt.length ≤ w.steps.length := by
        dsimp [allEnt]; rw [zipIdxFrom_length, List.length_take]; omega
      rw [hex2, hex1, List.length_append, List.length_append]
      have hmul1 : w.steps.length * w.steps.length ≤ n * n :=
        Nat.mul_le_mul (Nat.le_trans hle_m htr_le) (Nat.le_trans hle_m htr_le)
      have hmul2 : (n + 1) * (n + 1) = n * n + 2 * n + 1 := (by ring); omega
    have hfld0_mem : ∃ s ∈ fld0.1, clauseSetEq s.clause w.learned = true :=
      ⟨fld0.1[fld0.2.1]'hfold0.2.2.2.1, List.getElem_mem _, by
        have hg := hfold0.2.2.2.2.1
        rw [List.getElem?_eq_getElem hfold0.2.2.2.1, Option.map_some, Option.some.injEq] at hg
        rw [hg]; exact hres_eq_learn⟩
    refine ⟨fld0.1, hfld0_len, hfold0.2.1, hfold0.2.2.1, fun c hc htf => ?_⟩
    rcases mprExec_db_cons_or_mem hc with h_old | ⟨_, _, heq_a, h_new⟩
    · obtain ⟨s, hs, heq⟩ := hdb c h_old htf; obtain ⟨_, hex1, _⟩ := hbu.hex; obtain ⟨_, hex2, _⟩ := hfold0.1
      exact ⟨s, by rw [hex2, hex1, List.append_assoc]; exact List.mem_append_left _ hs, heq⟩
    · cases heq_a; rcases h_new with ⟨hw_nil, rfl⟩ | ⟨_, rfl⟩ <;> [exact hw_nil ▸ hfld0_mem; exact hfld0_mem]
private theorem ho_step_tail {n : Nat} (π : VarOrder n) (cnf : CNF n)
    (act : MPRAction n) (rest : List (MPRAction n)) (st : MPRState n) (acc acc1 : List (ResStep n))
    (hle1 : acc1.length ≤ acc.length + (n + 1) * (n + 1))
    (hrec : ∃ acc' : List (ResStep n), acc'.length ≤ acc1.length + (n + 1) * (n + 1) * rest.length ∧
      resStepsValid cnf [] acc' = true ∧ resStepsHalfOrdered π [] acc' = true ∧
      ∀ c ∈ (mprExec (MPRAction.apply st act) rest).db, isTautology c = false →
        ∃ s ∈ acc', clauseSetEq s.clause c = true) :
    ∃ acc' : List (ResStep n), acc'.length ≤ acc.length + (n + 1) * (n + 1) * (act :: rest).length ∧
      resStepsValid cnf [] acc' = true ∧ resStepsHalfOrdered π [] acc' = true ∧
      ∀ c ∈ (mprExec st (act :: rest)).db, isTautology c = false → ∃ s ∈ acc', clauseSetEq s.clause c = true := by
  obtain ⟨acc', hle_r, hv', hho', hdb'⟩ := hrec; refine ⟨acc', ?_, hv', hho', hdb'⟩
  exact Nat.le_trans hle_r <| (Nat.add_le_add_right hle1 _).trans_eq (by simp [List.length_cons, Nat.mul_succ]; omega)
private theorem orderedCDCLDecision_to_halfOrdered_aux {n : Nat} (π : VarOrder n) (cnf : CNF n) :
    ∀ (steps : List (MPRAction n)) (st : MPRState n) (acc : List (ResStep n)),
      mprStepsAllowed [amendPiD π, amendDecisionL] st steps → OrdTrailInv π st.tr →
      resStepsValid cnf [] acc = true → resStepsHalfOrdered π [] acc = true →
      (∀ c ∈ st.db, isTautology c = false → ∃ s ∈ acc, clauseSetEq s.clause c = true) →
      ∃ acc' : List (ResStep n), acc'.length ≤ acc.length + (n + 1) * (n + 1) * steps.length ∧
        resStepsValid cnf [] acc' = true ∧ resStepsHalfOrdered π [] acc' = true ∧
        ∀ c ∈ (mprExec st steps).db, isTautology c = false → ∃ s ∈ acc', clauseSetEq s.clause c = true
  | [], _, acc, _, _, hv, hho, hdb => ⟨acc, by simp, hv, hho, hdb⟩
  | act :: rest, st, acc, ⟨hallow, hrest⟩, htinv, hv, hho, hdb => by
    have htinv' := ordCDCL_step_ordTrailInv htinv hallow.2.1 (hallow.2.2.1 _ List.mem_cons_self)
    let recA := orderedCDCLDecision_to_halfOrdered_aux π cnf rest; cases act with
    | decide l =>
      exact ho_step_tail π cnf (.decide l) rest st acc acc (Nat.le_add_right _ _)
        (recA (MPRAction.apply st (.decide l)) acc hrest htinv' hv hho hdb)
    | unitProp rIdx l =>
      exact ho_step_tail π cnf (.unitProp rIdx l) rest st acc acc (Nat.le_add_right _ _)
        (recA (MPRAction.apply st (.unitProp rIdx l)) acc hrest htinv' hv hho hdb)
    | learn w backLen =>
      obtain ⟨acc1, hle1, hv1, hho1, hdb1⟩ := ho_learn_acc_step π cnf st acc htinv hv hho hdb w backLen hallow
      exact ho_step_tail π cnf (.learn w backLen) rest st acc acc1 hle1
        (recA (MPRAction.apply st (.learn w backLen)) acc1 hrest htinv' hv1 hho1 hdb1)
/-- **Proposition 3.7 (MPR19 §3.2):** every `CDCL(π-D, DECISION-L)` refutation `R` of `cnf`
compiles to a `π`-half-ordered resolution refutation of size at most `|cnf| + (n + 1)^2 * |R|`. -/
theorem orderedCDCLDecision_to_halfOrdered {n : Nat} {π : VarOrder n} {cnf : CNF n}
    (R : MPRCDCLRefutation [amendPiD π, amendDecisionL] cnf) :
    ∃ p : HalfOrderedResProof π cnf, p.size ≤ cnf.length + (n + 1) * (n + 1) * R.size := by
  have hinit := initialHOAcc_spec π cnf cnf fun _ h => h
  obtain ⟨acc', hle, hv', hho', hdb'⟩ := orderedCDCLDecision_to_halfOrdered_aux π cnf R.steps { db := cnf, tr := [] }
    (initialHOAcc cnf) R.valid ⟨rfl, fun pref _ _ heq => by cases pref <;> cases heq⟩ hinit.2.1 hinit.2.2.1 hinit.2.2.2
  obtain ⟨s, hs, hnil⟩ := hdb' [] R.refuted rfl
  have hs_nil : s.clause = [] := List.eq_nil_iff_forall_not_mem.mpr fun lt hlt => by
    have := (clauseSetEq_iff.mp hnil lt).mp hlt; cases this
  obtain ⟨p, hp⟩ := halfOrderedProof_of_empty acc' hv' hho' ⟨s, hs, hs_nil⟩
  exact ⟨p, Nat.le_trans hp (Nat.le_trans hle (Nat.add_le_add_right hinit.1 _))⟩
/-- Polynomial simulation of `CDCL(π-D, DECISION-L)` by `HalfOrdered` (`≤ |cnf| + (n+1)^2 |R|`). -/
theorem halfOrdered_p_simulates_orderedCDCLDecision (πFam : ∀ n : Nat, VarOrder n) :
    PSimulates (halfOrderedResSystem πFam) (orderedCDCLDecisionSystem πFam) := by
  refine ⟨1, 3, fun {n cnf} R => ?_⟩; obtain ⟨p, hp⟩ := orderedCDCLDecision_to_halfOrdered R
  have hcnf := cnf_length_le_cnfSize cnf; let B := R.size + cnfSize cnf + n + 2
  have h1 : (n + 1) * (n + 1) * R.size ≤ B * B * R.size := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
  exact ⟨p, Nat.le_trans hp <| by
    rw [Nat.one_mul, Nat.pow_succ, Nat.pow_two]
    have h2 : cnf.length + (n + 1) * (n + 1) * R.size ≤ B * B * B := by
      nlinarith [h1, show cnf.length ≤ B by omega, show R.size + 1 ≤ B by omega]
    exact h2⟩
/-! ### Theorems 3.4 & 2.13: Exact `CDCL(π-D, DECISION-L) =_p OrderedResProof π.reverse` -/
/-- **Theorem 3.4 (MPR19 §3.2):** `CDCL(π-D, DECISION-L)` is polynomially equivalent to
`π`-half-ordered resolution for every variable-ordering family `πFam`. -/
theorem orderedCDCLDecision_p_equiv_halfOrdered (πFam : ∀ n : Nat, VarOrder n) :
    PSimulates (orderedCDCLDecisionSystem πFam) (halfOrderedResSystem πFam) ∧
    PSimulates (halfOrderedResSystem πFam) (orderedCDCLDecisionSystem πFam) :=
  ⟨orderedCDCLDecision_p_simulates_halfOrdered πFam, halfOrdered_p_simulates_orderedCDCLDecision πFam⟩
/-- **Theorem 2.13 (Fixed-Order, MPR `Ordered`):** `CDCL(π-D, DECISION-L)` is polynomially
equivalent to bottom-up `π`-ordered resolution (`MPROrdered`). -/
theorem orderedCDCLDecision_p_equiv_mprOrdered (πFam : ∀ n : Nat, VarOrder n) :
    PSimulates (orderedCDCLDecisionSystem πFam) (mprOrderedResSystem πFam) ∧
    PSimulates (mprOrderedResSystem πFam) (orderedCDCLDecisionSystem πFam) :=
  ⟨PSimulates.trans (orderedCDCLDecision_p_simulates_halfOrdered πFam) (halfOrdered_p_simulates_mprOrdered πFam),
   PSimulates.trans (mprOrderedRes_p_equiv_halfOrderedRes πFam).1
      (halfOrdered_p_simulates_orderedCDCLDecision πFam)⟩
/-- Fixed-order `OrderedResProof (πFam n).reverse` packaged as a `CNFProofSystem`. -/
def orderedResReverseSystem (πFam : ∀ n : Nat, VarOrder n) : CNFProofSystem :=
  { Proof := fun {n} cnf => OrderedResProof (πFam n).reverse cnf, size := (·.size), sound := (orderedRes_sound ·) }
/-- **Theorem 2.13 (Fixed-Order Bridge to `SubResolutionHierarchyCore.OrderedResProof π.reverse`,
`[MPR-E1]`):** `CDCL(π-D, DECISION-L)` is polynomially equivalent to `OrderedResProof π.reverse`. -/
theorem orderedCDCLDecision_p_equiv_orderedResReverse (πFam : ∀ n : Nat, VarOrder n) :
    PSimulates (orderedCDCLDecisionSystem πFam) (orderedResReverseSystem πFam) ∧
    PSimulates (orderedResReverseSystem πFam) (orderedCDCLDecisionSystem πFam) := by
  have heq := mprOrderedRes_p_equiv_orderedResReverse πFam; have hcm := orderedCDCLDecision_p_equiv_mprOrdered πFam
  have h₁ : PSimulates (mprOrderedResSystem πFam) (orderedResReverseSystem πFam) := ⟨1, 1, fun {n cnf} q => by
      obtain ⟨p, hp⟩ := heq.2 q; refine ⟨p, ?_⟩; show p.size ≤ 1 * (q.size + cnfSize cnf + n + 2) ^ 1
      rw [Nat.pow_one, Nat.one_mul]; omega⟩
  have h₂ : PSimulates (orderedResReverseSystem πFam) (mprOrderedResSystem πFam) := ⟨2, 1, fun {n cnf} p => by
      obtain ⟨q, hq⟩ := heq.1 p; refine ⟨q, ?_⟩; show q.size ≤ 2 * (p.size + cnfSize cnf + n + 2) ^ 1
      rw [Nat.pow_one]; omega⟩
  exact ⟨PSimulates.trans hcm.1 h₁, PSimulates.trans h₂ hcm.2⟩
/-- **Theorem 2.13 (Existential over `π`):** `CDCL(·-D, DECISION-L)` (`orderedCDCLDecisionAnySystem`)
is polynomially equivalent to `SubResolutionHierarchyCore.orderedResSystem`. -/
theorem orderedCDCLDecisionAny_p_equiv_orderedRes : PSimulates orderedCDCLDecisionAnySystem orderedResSystem ∧
    PSimulates orderedResSystem orderedCDCLDecisionAnySystem := by
  refine ⟨⟨1, 2, fun {n cnf} p => ?_⟩, ⟨2, 4, fun {n cnf} p => ?_⟩⟩
  · obtain ⟨π, q⟩ := p
    let q' : OrderedResProof π.reverse.reverse cnf :=
      OrderedResProof.castOrder (fun v => (π.reverse_reverse_toFun v).symm) q
    obtain ⟨m, hm⟩ := orderedResReverse_to_mprOrderedRes q'
    obtain ⟨R, hR⟩ := halfOrdered_to_orderedCDCLDecision (mprOrderedRes_to_halfOrderedRes m)
    refine ⟨⟨π.reverse, R⟩, ?_⟩; show R.size ≤ 1 * (q.size + cnfSize cnf + n + 2) ^ 2
    have hmsz : m.size ≤ q.size := hm; have heq_m : (mprOrderedRes_to_halfOrderedRes m).size = m.size := rfl
    rw [Nat.one_mul, Nat.pow_two]; exact Nat.le_trans hR (Nat.mul_le_mul (by omega) (by omega))
  · obtain ⟨π, R⟩ := p; obtain ⟨ho, hho⟩ := orderedCDCLDecision_to_halfOrdered R
    obtain ⟨m, hm⟩ := halfOrdered_to_mprOrdered ho; obtain ⟨q, qsz⟩ := mprOrderedRes_to_orderedResReverse m
    refine ⟨⟨π.reverse, q⟩, ?_⟩; show q.size ≤ 2 * (R.size + cnfSize cnf + n + 2) ^ 4
    let B := R.size + cnfSize cnf + n + 2; have hcnf := cnf_length_le_cnfSize cnf
    have h1 : (n + 1) * (n + 1) * R.size ≤ B * B * R.size :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
    have hho_B : ho.size ≤ B ^ 3 := by
      rw [show B ^ 3 = B * B * B by ring]
      nlinarith [h1, hho, show cnf.length ≤ B by omega, show R.size + 1 ≤ B by omega]
    have hmn : max n 1 ≤ B := (by omega); rw [show 2 * B ^ 4 = 2 * (B * B ^ 3) by ring]
    exact Nat.le_trans qsz <|
      Nat.le_trans (Nat.mul_le_mul_left 2 hm) (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hmn hho_B))
end PNP.HalfOrderedResSimulationCore
