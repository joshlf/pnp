/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Data.Finset.Basic
import Mathlib.Tactic
import PNP.ResXorExtensibleSpaceCore

/-!
# Width–Space Lower Bounds for Parity Resolution (`Res(⊕)`)

This module formalizes Gryaznov–Ovcharov–Riazanov Section 4 (Atserias–Dalmau Spoiler–Duplicator
width–space correspondence adapted to `Res(⊕)`):

1. **Certified `𝔽₂` Entailment & Tautology Engine (Lemma 4.3):** constructive subset-certificate
   Gaussian elimination (`certRrefBuild`) producing `isLinTautCert` and `isLinWeakenCert` witnesses
   from any semantic entailment over `𝔽₂^n` with zero black-box assumptions.
2. **Width vs. `k`-Winning Strategies (Lemmas 4.1 & 4.2):** bidirectional equivalence between
   the non-existence of width-`k` `Res(⊕)` refutations (`k ≥ r`) and `k`-winning Duplicator
   strategies (`KWinningStrategy`).
3. **Syntactic Simulation of Semantic Weakening (Lemma 4.4):** `+1` clause-space simulation of
   `ResXorSemSpaceProof` by syntactic blackboard `Res(⊕)` (`ResXorSynSpaceProof`) using `taut0`,
   `synWeaken`, `addLit`, and `simplify`.
4. **Width–Space Tradeoff (Lemmas 4.5, 4.6 & Theorem 4.7):** for any `r`-CNF formula `φ`,
   `Space_{Res(⊕)}(φ) ≥ Width_{Res(⊕)}(φ) - r - 1` for both semantic (`ResXorSemSpaceProof`) and
   certified (`ResXorSpaceProof`) blackboard `Res(⊕)`.
-/

namespace PNP.ResXorSpoilerDuplicatorWidthSpace

open PNP.PigeonholeTreeResolution
open PNP.ResXorLinearAlgebraCore
open PNP.ResXorExtensibleSpaceCore

/-! ## Section 1: Linear CNFs, Clause Width, and Proof Width -/

section WidthDefinitions

/-- A linear CNF formula is a list of `𝔽₂` linear clauses. -/
abbrev LinCNF (n : Nat) := List (LinClause n)

/-- Evaluate a `LinCNF` under Boolean assignment `a`. -/
def LinCNF.eval {n : Nat} (lcnf : LinCNF n) (a : F2Vec n) : Bool :=
  lcnf.all fun C => C.eval a

/-- Embed a standard CNF formula into a `LinCNF`. -/
def cnfToLinCNF {n : Nat} (cnf : CNF n) : LinCNF n :=
  cnf.map clauseToLinClause

/-- Exact semantic agreement between `CNF.eval` and `LinCNF.eval`. -/
theorem eval_cnfToLinCNF {n : Nat} (cnf : CNF n) (a : F2Vec n) :
    (cnfToLinCNF cnf).eval a = cnf.eval a := by
  dsimp only [LinCNF.eval, cnfToLinCNF, CNF.eval]
  rw [List.all_map]
  induction cnf with
  | nil => rfl
  | cons C rest ih =>
      simp only [List.all_cons, Function.comp_def, eval_clauseToLinClause]

/-- Width of a linear clause `C` (its number of linear literals). -/
def linClauseWidth {n : Nat} (C : LinClause n) : Nat :=
  C.length

/-- Bounded-width predicate for `LinCNF`: every clause has at most `r` linear literals. -/
def IsLinCNFWidth {n : Nat} (r : Nat) (lcnf : LinCNF n) : Prop :=
  ∀ C ∈ lcnf, C.length ≤ r

/-- Bounded-width predicate for standard `CNF`. -/
def IsCNFWidth {n : Nat} (r : Nat) (cnf : CNF n) : Prop :=
  ∀ C ∈ cnf, C.length ≤ r

/-- Translating an `r`-CNF preserves clause width bound `r` in the resulting `LinCNF`. -/
theorem isCNFWidth_to_linCNF {n : Nat} {r : Nat} {cnf : CNF n} (h : IsCNFWidth r cnf) :
    IsLinCNFWidth r (cnfToLinCNF cnf) := by
  intro C hC
  obtain ⟨C₀, hC0, rfl⟩ := List.mem_map.mp hC
  simpa [clauseToLinClause] using h C₀ hC0

/-- Width of a `DAGResXorProof` (maximum clause length across all derivation steps). -/
def dagResXorWidth {n : Nat} {cnf : CNF n} (π : DAGResXorProof cnf) : Nat :=
  π.steps.foldl (fun m s => max m s.clause.length) 0

/-- Namespace projection alias `.width` for `DAGResXorProof`. -/
def _root_.PNP.ResXorLinearAlgebraCore.DAGResXorProof.width {n : Nat} {cnf : CNF n}
    (π : DAGResXorProof cnf) : Nat :=
  dagResXorWidth π

private theorem foldl_max_ge_init {α : Type} (f : α → Nat) (L : List α) (init : Nat) :
    init ≤ L.foldl (fun m x => max m (f x)) init := by
  induction L generalizing init with
  | nil => exact le_rfl
  | cons x xs ih =>
      simp only [List.foldl_cons]
      exact le_trans (Nat.le_max_left _ _) (ih (max init (f x)))

private theorem mem_foldl_max_le {α : Type} (f : α → Nat) (L : List α) (init : Nat)
    {x : α} (hx : x ∈ L) :
    f x ≤ L.foldl (fun m y => max m (f y)) init := by
  induction L generalizing init with
  | nil => cases hx
  | cons y ys ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | hys
      · exact le_trans (Nat.le_max_right _ _) (foldl_max_ge_init f ys _)
      · exact ih (max init (f y)) hys

/-- Every step clause in `π : DAGResXorProof cnf` has length at most `π.width`. -/
theorem dagResXorProof_step_width_le {n : Nat} {cnf : CNF n} (π : DAGResXorProof cnf)
    {s : DAGResXorStep n} (hs : s ∈ π.steps) : s.clause.length ≤ π.width :=
  mem_foldl_max_le (fun s : DAGResXorStep n => s.clause.length) π.steps 0 hs

/-- Explicit width-bounded `Res(⊕)` derivation tree from a `LinCNF`. -/
inductive WidthResXorTree {n : Nat} (lcnf : LinCNF n) (k : Nat) : LinClause n → Type where
  | axiomClause (C : LinClause n) (hC : C ∈ lcnf) (hw : C.length ≤ k) :
      WidthResXorTree lcnf k C
  | taut (C S : LinClause n) (ht : isLinTautCert C S = true) (hw : C.length ≤ k) :
      WidthResXorTree lcnf k C
  | weaken {C₀ : LinClause n} (C : LinClause n) (W : List (LinLit n × LinClause n))
      (hwCert : isLinWeakenCert C₀ C W = true) (hw : C.length ≤ k)
      (t : WidthResXorTree lcnf k C₀) : WidthResXorTree lcnf k C
  | resolve (l : LinLit n) {C₁ C₂ : LinClause n} (C : LinClause n)
      (h1 : l ∈ C₁) (h2 : l.neg ∈ C₂)
      (hs1 : ∀ e ∈ C₁, e = l ∨ e ∈ C) (hs2 : ∀ e ∈ C₂, e = l.neg ∨ e ∈ C)
      (hw : C.length ≤ k)
      (t₁ : WidthResXorTree lcnf k C₁) (t₂ : WidthResXorTree lcnf k C₂) :
      WidthResXorTree lcnf k C

/-- Predicate expressing that `C` has a width-`k` `Res(⊕)` derivation from `lcnf`. -/
def DerivableWidth {n : Nat} (lcnf : LinCNF n) (k : Nat) (C : LinClause n) : Prop :=
  Nonempty (WidthResXorTree lcnf k C)

/-- Every clause in a `WidthResXorTree lcnf k C` has width at most `k`. -/
theorem WidthResXorTree.width_le {n : Nat} {lcnf : LinCNF n} {k : Nat} :
    {C : LinClause n} → WidthResXorTree lcnf k C → C.length ≤ k
  | _, .axiomClause _ _ hw => hw
  | _, .taut _ _ _ hw => hw
  | _, .weaken _ _ _ hw _ => hw
  | _, .resolve _ _ _ _ _ _ hw _ _ => hw

/-- Soundness of `WidthResXorTree`. -/
theorem WidthResXorTree.sound {n : Nat} {lcnf : LinCNF n} {k : Nat} :
    {C : LinClause n} → WidthResXorTree lcnf k C →
    ∀ a : F2Vec n, lcnf.eval a = true → C.eval a = true
  | _, .axiomClause C hC _, a, ha => List.all_eq_true.mp ha C hC
  | _, .taut _ _ ht _, a, _ => isLinTautCert_sound ht a
  | _, .weaken _ _ hw _ t, a, ha => isLinWeakenCert_sound hw (t.sound a ha)
  | _, .resolve l _ _ _ hs1 hs2 _ t₁ t₂, a, ha => by
      have h1 := t₁.sound a ha
      have h2 := t₂.sound a ha
      cases hl : l.eval a with
      | false =>
          obtain ⟨e, he1, hea⟩ := List.any_eq_true.mp h1
          rcases hs1 e he1 with rfl | heC
          · rw [hl] at hea; cases hea
          · exact List.any_eq_true.mpr ⟨e, heC, hea⟩
      | true =>
          obtain ⟨e, he2, hea⟩ := List.any_eq_true.mp h2
          rcases hs2 e he2 with rfl | heC
          · rw [LinLit.eval_neg, hl] at hea; cases hea
          · exact List.any_eq_true.mpr ⟨e, heC, hea⟩

/-- Constructive compilation of a `WidthResXorTree (cnfToLinCNF cnf) k C` into a `DAGResXorProof`
of width at most `k` whenever `C = []`. -/
private structure WidthCompileRes {n : Nat} (cnf : CNF n) (k : Nat) (C : LinClause n) where
  steps : List (DAGResXorStep n)
  valid : dagResXorStepsValid cnf [] steps = true
  nonempty : steps ≠ []
  last_eq : (steps.getLast nonempty).clause = C
  width_le : ∀ s ∈ steps, s.clause.length ≤ k

private theorem dagResXorStepsValid_append {n : Nat} (cnf : CNF n) :
    ∀ (s₁ s₂ : List (DAGResXorStep n)) (prev : List (LinClause n)),
      dagResXorStepsValid cnf prev s₁ = true →
      dagResXorStepsValid cnf (prev ++ s₁.map DAGResXorStep.clause) s₂ = true →
      dagResXorStepsValid cnf prev (s₁ ++ s₂) = true
  | [], _, prev, _, h2 => by simpa using h2
  | s :: ss, s₂, prev, h1, h2 => by
      dsimp only [dagResXorStepsValid] at h1 ⊢
      obtain ⟨hs, hss⟩ := Bool.and_eq_true_iff.mp h1
      refine Bool.and_eq_true_iff.mpr ⟨hs, ?_⟩
      apply dagResXorStepsValid_append cnf ss s₂ (prev ++ [s.clause]) hss
      simpa [List.append_assoc] using h2

private def shiftStepIndices {n : Nat} (off : Nat) : DAGResXorStep n → DAGResXorStep n
  | .axiomClause C => .axiomClause C
  | .taut C S => .taut C S
  | .weaken idx C W => .weaken (idx + off) C W
  | .resolve l iL iR C => .resolve l (iL + off) (iR + off) C

private theorem shiftStepIndices_clause {n : Nat} (off : Nat) (s : DAGResXorStep n) :
    (shiftStepIndices off s).clause = s.clause := by
  cases s <;> rfl

private theorem shiftStepIndices_isValid {n : Nat} (cnf : CNF n) (pref prev : List (LinClause n))
    (s : DAGResXorStep n) (hs : s.isValid cnf prev = true) :
    (shiftStepIndices pref.length s).isValid cnf (pref ++ prev) = true := by
  cases s with
  | axiomClause C => exact hs
  | taut C S => exact hs
  | weaken idx C W =>
      dsimp only [shiftStepIndices, DAGResXorStep.isValid] at hs ⊢
      rw [Nat.add_comm, List.getElem?_append_right (Nat.le_add_right _ _)]
      simpa [Nat.add_sub_cancel_left] using hs
  | resolve l iL iR C =>
      dsimp only [shiftStepIndices, DAGResXorStep.isValid] at hs ⊢
      rw [Nat.add_comm iL, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_comm iR, List.getElem?_append_right (Nat.le_add_right _ _)]
      simpa [Nat.add_sub_cancel_left] using hs

private theorem shiftSteps_valid {n : Nat} (cnf : CNF n) (pref : List (LinClause n)) :
    ∀ (steps : List (DAGResXorStep n)) (prev : List (LinClause n)),
      dagResXorStepsValid cnf prev steps = true →
      dagResXorStepsValid cnf (pref ++ prev) (steps.map (shiftStepIndices pref.length)) = true
  | [], _, _ => rfl
  | s :: ss, prev, h => by
      dsimp only [List.map_cons, dagResXorStepsValid] at h ⊢
      obtain ⟨hs, hss⟩ := Bool.and_eq_true_iff.mp h
      refine Bool.and_eq_true_iff.mpr ⟨shiftStepIndices_isValid cnf pref prev s hs, ?_⟩
      rw [shiftStepIndices_clause]
      simpa [List.append_assoc] using shiftSteps_valid cnf pref ss (prev ++ [s.clause]) hss

private theorem weakenStep_valid_of_getElem? {n : Nat} {cnf : CNF n} {prev : List (LinClause n)}
    {idx : Nat} {C₀ C : LinClause n} {W : List (LinLit n × LinClause n)}
    (hq : prev[idx]? = some C₀) (hw : isLinWeakenCert C₀ C W = true) :
    (DAGResXorStep.weaken idx C W).isValid cnf prev = true := by
  dsimp only [DAGResXorStep.isValid]
  rw [hq]; exact hw

private theorem resolveStep_valid_of_getElem? {n : Nat} {cnf : CNF n} {prev : List (LinClause n)}
    {l : LinLit n} {iL iR : Nat} {C₁ C₂ C : LinClause n}
    (hqL : prev[iL]? = some C₁) (hqR : prev[iR]? = some C₂)
    (h1 : l ∈ C₁) (h2 : l.neg ∈ C₂)
    (hs1 : ∀ e ∈ C₁, e = l ∨ e ∈ C) (hs2 : ∀ e ∈ C₂, e = l.neg ∨ e ∈ C) :
    (DAGResXorStep.resolve l iL iR C).isValid cnf prev = true := by
  dsimp only [DAGResXorStep.isValid]
  rw [hqL, hqR]
  simp only [Bool.and_eq_true, decide_eq_true h1, decide_eq_true h2,
    List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, true_and]
  exact ⟨hs1, hs2⟩

private noncomputable def compileWidthTree {n : Nat} {cnf : CNF n} {k : Nat} :
    {C : LinClause n} → WidthResXorTree (cnfToLinCNF cnf) k C → WidthCompileRes cnf k C
  | _, .axiomClause C hC hw =>
      let C₀ := (List.mem_map.mp hC).choose
      let hC₀ := (List.mem_map.mp hC).choose_spec
      let s : DAGResXorStep n := .axiomClause C₀
      { steps := [s]
        valid := by
          dsimp only [s, dagResXorStepsValid, DAGResXorStep.isValid]
          exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hC₀.1, rfl⟩
        nonempty := List.cons_ne_nil _ _
        last_eq := by simpa [s, DAGResXorStep.clause] using hC₀.2
        width_le := fun x hx => by
          rcases List.mem_singleton.mp hx with rfl
          dsimp only [s, DAGResXorStep.clause]
          rw [hC₀.2]; exact hw }
  | C, .taut _ S ht hw =>
      let s : DAGResXorStep n := .taut C S
      { steps := [s]
        valid := by simp [s, dagResXorStepsValid, DAGResXorStep.isValid, ht]
        nonempty := List.cons_ne_nil _ _
        last_eq := rfl
        width_le := fun x hx => by rcases List.mem_singleton.mp hx with rfl; exact hw }
  | _, @WidthResXorTree.weaken _ _ _ C₀ C W hwCert hw t =>
      let sub := compileWidthTree t
      let s : DAGResXorStep n := .weaken (sub.steps.length - 1) C W
      have hpos : 0 < sub.steps.length := List.length_pos_of_ne_nil sub.nonempty
      let subClauses := sub.steps.map DAGResXorStep.clause
      have hgetLast : subClauses[sub.steps.length - 1]? = some C₀ := by
        dsimp only [subClauses]
        rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_map,
          ← List.getLast_eq_getElem sub.nonempty, sub.last_eq]
      { steps := sub.steps ++ [s]
        valid := by
          refine dagResXorStepsValid_append cnf sub.steps [s] [] sub.valid ?_
          simp only [List.nil_append, dagResXorStepsValid, Bool.and_true]
          exact weakenStep_valid_of_getElem? hgetLast hwCert
        nonempty := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
        last_eq := by simp [s, DAGResXorStep.clause]
        width_le := fun x hx => by
          rcases List.mem_append.mp hx with h1 | h2
          · exact sub.width_le x h1
          · rcases List.mem_singleton.mp h2 with rfl; exact hw }
  | _, @WidthResXorTree.resolve _ _ _ l C₁ C₂ C h1 h2 hs1 hs2 hw t₁ t₂ =>
      let r₁ := compileWidthTree t₁
      let r₂ := compileWidthTree t₂
      let off := r₁.steps.length
      let r₂' := r₂.steps.map (shiftStepIndices off)
      let iL := off - 1
      let iR := off + r₂.steps.length - 1
      let s : DAGResXorStep n := .resolve l iL iR C
      have hpos1 : 0 < r₁.steps.length := List.length_pos_of_ne_nil r₁.nonempty
      have hpos2 : 0 < r₂.steps.length := List.length_pos_of_ne_nil r₂.nonempty
      let prev12 := (r₁.steps ++ r₂').map DAGResXorStep.clause
      have hgetL : prev12[iL]? = some C₁ := by
        dsimp only [prev12]
        rw [List.map_append, List.getElem?_append_left (by simp [iL, off]; omega),
          List.getElem?_eq_getElem (by simp [iL, off]; omega),
          List.getElem_map, ← List.getLast_eq_getElem r₁.nonempty, r₁.last_eq]
      have hgetR : prev12[iR]? = some C₂ := by
        dsimp only [prev12]
        have hsub : iR - (r₁.steps.map DAGResXorStep.clause).length = r₂.steps.length - 1 := by
          simp [iR, off]; omega
        rw [List.map_append, List.getElem?_append_right (by simp [iR, off]; omega), hsub,
          List.getElem?_eq_getElem (by simp [r₂']; omega),
          List.getElem_map, List.getElem_map, shiftStepIndices_clause,
          ← List.getLast_eq_getElem r₂.nonempty, r₂.last_eq]
      { steps := r₁.steps ++ r₂' ++ [s]
        valid := by
          have h12 : dagResXorStepsValid cnf [] (r₁.steps ++ r₂') = true := by
            refine dagResXorStepsValid_append cnf r₁.steps r₂' [] r₁.valid ?_
            have hsh := shiftSteps_valid cnf (r₁.steps.map DAGResXorStep.clause) r₂.steps [] r₂.valid
            simpa [off, r₂'] using hsh
          refine dagResXorStepsValid_append cnf (r₁.steps ++ r₂') [s] [] h12 ?_
          simp only [List.nil_append, dagResXorStepsValid, Bool.and_true]
          exact resolveStep_valid_of_getElem? hgetL hgetR h1 h2 hs1 hs2
        nonempty := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
        last_eq := by simp [s, DAGResXorStep.clause]
        width_le := fun x hx => by
          rcases List.mem_append.mp hx with h12 | hs
          · rcases List.mem_append.mp h12 with h1' | h2'
            · exact r₁.width_le x h1'
            · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h2'
              rw [shiftStepIndices_clause]; exact r₂.width_le y hy
          · rcases List.mem_singleton.mp hs with rfl; exact hw }

/-- Any width-`k` derivation of `[]` from `cnfToLinCNF cnf` yields a `DAGResXorProof cnf` of
width at most `k`. -/
theorem widthResXorTree_to_dagProof {n : Nat} {cnf : CNF n} {k : Nat}
    (t : WidthResXorTree (cnfToLinCNF cnf) k []) :
    ∃ π : DAGResXorProof cnf, π.width ≤ k := by
  let r := compileWidthTree t
  refine ⟨⟨r.steps, r.valid, r.nonempty, r.last_eq⟩, ?_⟩
  dsimp only [DAGResXorProof.width, dagResXorWidth]
  have haux : ∀ (L : List (DAGResXorStep n)) (init : Nat),
      init ≤ k → (∀ s ∈ L, s.clause.length ≤ k) →
      L.foldl (fun m s => max m s.clause.length) init ≤ k := by
    intro L
    induction L with
    | nil => intro init hi _; exact hi
    | cons s ss ih =>
        intro init hi hL
        simp only [List.foldl_cons]
        exact ih (max init s.clause.length)
          (Nat.max_le.mpr ⟨hi, hL s List.mem_cons_self⟩)
          (fun x hx => hL x (List.mem_cons_of_mem _ hx))
  exact haux r.steps 0 (Nat.zero_le k) r.width_le

end WidthDefinitions

/-! ## Section 2: Certified `𝔽₂` Linear-Combination & Tautology Engine (`GOR '24` `Lem 4.3`) -/

section CertifiedF2Lemma

private theorem linLit_ext {n : Nat} {a b : LinLit n}
    (hv : ∀ i : Fin n, a.vec i = b.vec i) (hr : a.rhs = b.rhs) : a = b := by
  cases a; cases b; simp only [LinLit.mk.injEq]; exact ⟨funext hv, hr⟩

private theorem rrefReduce_spec_local {n : Nat} {B : List (Fin n × LinLit n)} (hB : IsRREF B)
    (e : LinLit n) :
    (∀ pr ∈ B, (rrefReduce B e).vec pr.1 = false) ∧
    (∀ a : F2Vec n, (∀ pr ∈ B, pr.2.eval a = true) → (rrefReduce B e).eval a = e.eval a) := by
  obtain ⟨_, hdiag, hoff⟩ := hB
  have haux : ∀ (L : List (Fin n × LinLit n)) (acc : LinLit n),
      (∀ pr ∈ L, pr ∈ B) →
      (∀ pr ∈ B, pr ∉ L → acc.vec pr.1 = false) →
      (∀ pr ∈ B, (L.foldl (fun a pr => if a.vec pr.1 then a.add pr.2 else a) acc).vec pr.1 = false) ∧
      (∀ a : F2Vec n, (∀ pr ∈ B, pr.2.eval a = true) →
        (L.foldl (fun a pr => if a.vec pr.1 then a.add pr.2 else a) acc).eval a = acc.eval a) := by
    intro L
    induction L with
    | nil => intro acc _ h0; exact ⟨fun pr hpr => h0 pr hpr (by simp), fun _ _ => rfl⟩
    | cons x xs ih =>
        intro acc hsub h0
        have hxB : x ∈ B := hsub x List.mem_cons_self
        let acc' := if acc.vec x.1 then acc.add x.2 else acc
        have h0' : ∀ pr ∈ B, pr ∉ xs → acc'.vec pr.1 = false := by
          intro pr hpr hnotxs
          by_cases hprx : pr.1 = x.1
          · dsimp only [acc']
            cases hv : acc.vec x.1 with
            | false => rw [hprx]; simp [hv]
            | true => simp only [↓reduceIte, LinLit.add, f2Add, hprx, hv, hdiag x hxB]; rfl
          · have hpr_ne : pr ≠ x := fun h => hprx (congrArg Prod.fst h)
            have hnot_cons : pr ∉ x :: xs := fun hm => by
              rcases List.mem_cons.mp hm with rfl | h'
              · exact hpr_ne rfl
              · exact hnotxs h'
            have hacc0 := h0 pr hpr hnot_cons
            dsimp only [acc']
            cases hv : acc.vec x.1 with
            | false => exact hacc0
            | true => simp only [↓reduceIte, LinLit.add, f2Add, hacc0, hoff pr hpr x hxB hprx]; rfl
        obtain ⟨h1, h2⟩ := ih acc' (fun pr hpr => hsub pr (List.mem_cons_of_mem x hpr)) h0'
        refine ⟨h1, fun a ha => ?_⟩
        rw [List.foldl_cons, h2 a ha]
        dsimp only [acc']
        cases acc.vec x.1 with
        | false => rfl
        | true => exact LinLit.eval_add_eq_of_true (ha x hxB)
  exact haux B e (fun _ h => h) (fun _ h hnot => False.elim (hnot h))

private theorem rrefInsert_spec_local {n : Nat} {B : List (Fin n × LinLit n)} (hB : IsRREF B)
    {p : Fin n} {e' : LinLit n}
    (h0 : ∀ pr ∈ B, e'.vec pr.1 = false) (hp : e'.vec p = true) :
    IsRREF (rrefInsert B p e') ∧
    (∀ a : F2Vec n, (∀ pr ∈ rrefInsert B p e', pr.2.eval a = true) ↔
      (e'.eval a = true ∧ ∀ pr ∈ B, pr.2.eval a = true)) := by
  obtain ⟨hnd, hdiag, hoff⟩ := hB
  have hp_not : p ∉ B.map Prod.fst := fun hm => by
    obtain ⟨pr, hpr, hpr1⟩ := List.mem_map.mp hm
    have := h0 pr hpr; rw [hpr1, hp] at this; cases this
  have hfst_map : (rrefInsert B p e').map Prod.fst = p :: B.map Prod.fst := by
    dsimp only [rrefInsert]; rw [List.map_cons, List.map_map]
    congr 1
    clear * -
    induction B with
    | nil => rfl
    | cons x xs ih =>
        simp only [List.map_cons, Function.comp, ih]
        cases x.2.vec p <;> rfl
  refine ⟨⟨hfst_map ▸ List.nodup_cons.mpr ⟨hp_not, hnd⟩, ?_, ?_⟩, fun a => ?_⟩
  · intro pr hpr
    rcases List.mem_cons.mp hpr with rfl | hrest
    · exact hp
    · obtain ⟨q, hqB, rfl⟩ := List.mem_map.mp hrest
      cases hqv : q.2.vec p with
      | false => simp [hdiag q hqB]
      | true => simp only [↓reduceIte, LinLit.add, f2Add, hdiag q hqB, h0 q hqB]; rfl
  · intro pr₁ h1 pr₂ h2 hne
    rcases List.mem_cons.mp h1 with rfl | h1' <;>
      rcases List.mem_cons.mp h2 with rfl | h2'
    · exact False.elim (hne rfl)
    · obtain ⟨q, hqB, rfl⟩ := List.mem_map.mp h2'
      cases hqv : q.2.vec p with
      | false => exact hqv
      | true => simp only [↓reduceIte, LinLit.add, f2Add, hqv, hp]; rfl
    · obtain ⟨q, hqB, rfl⟩ := List.mem_map.mp h1'
      cases hqv : q.2.vec p <;> simp [h0 q hqB]
    · obtain ⟨q₁, hq1, rfl⟩ := List.mem_map.mp h1'
      obtain ⟨q₂, hq2, rfl⟩ := List.mem_map.mp h2'
      have hqne : q₁.1 ≠ q₂.1 := by
        cases h1v : q₁.2.vec p <;> cases h2v : q₂.2.vec p <;> simpa [h1v, h2v] using hne
      have hq1_fst : (if q₁.2.vec p = true then (q₁.1, q₁.2.add e') else q₁).1 = q₁.1 := by
        cases q₁.2.vec p <;> rfl
      rw [hq1_fst]
      cases hq2v : q₂.2.vec p with
      | false => exact hoff q₁ hq1 q₂ hq2 hqne
      | true => simp only [↓reduceIte, LinLit.add, f2Add, hoff q₁ hq1 q₂ hq2 hqne, h0 q₁ hq1]; rfl
  · constructor
    · intro hall
      have he' : e'.eval a = true := hall (p, e') List.mem_cons_self
      refine ⟨he', fun q hqB => ?_⟩
      have hq' := hall _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q, hqB, rfl⟩))
      cases hqv : q.2.vec p with
      | false => simpa [hqv] using hq'
      | true =>
          simp only [hqv, ↓reduceIte] at hq'
          rwa [LinLit.eval_add_eq_of_true he'] at hq'
    · rintro ⟨he', hBall⟩ pr hpr
      rcases List.mem_cons.mp hpr with rfl | hrest
      · exact he'
      · obtain ⟨q, hqB, rfl⟩ := List.mem_map.mp hrest
        cases hqv : q.2.vec p with
        | false => exact hBall q hqB
        | true => simp only [↓reduceIte]; rw [LinLit.eval_add_eq_of_true he']; exact hBall q hqB

private theorem linNegSum_append {n : Nat} (S₁ S₂ : List (LinLit n)) :
    linNegSum (S₁ ++ S₂) = (linNegSum S₁).add (linNegSum S₂) := by
  induction S₁ with
  | nil =>
      dsimp only [List.nil_append, linNegSum, LinLit.add]
      exact linLit_ext (fun i => by simp [f2Add_zero_left]) (by simp)
  | cons d ds ih =>
      simp only [List.cons_append, linNegSum, ih]
      exact linLit_ext (fun i => by simp [LinLit.add, f2Add_assoc])
        (by simp [LinLit.add])

private theorem linNegSum_singleton {n : Nat} (d : LinLit n) :
    linNegSum [d] = d.neg := by
  dsimp only [linNegSum, LinLit.add]
  exact linLit_ext (fun i => by simp [f2Add_zero_right]) (by simp)

private structure CertRow (n : Nat) where
  piv : Fin n
  row : LinLit n
  cert : List (LinLit n)

private def certRrefReduce {n : Nat} (B : List (CertRow n)) (e : LinLit n)
    (cert : List (LinLit n)) : LinLit n × List (LinLit n) :=
  B.foldl (fun acc pr =>
    if acc.1.vec pr.piv then (acc.1.add pr.row, acc.2 ++ pr.cert) else acc) (e, cert)

private def certRrefInsert {n : Nat} (B : List (CertRow n)) (p : Fin n) (e' : LinLit n)
    (cert' : List (LinLit n)) : List (CertRow n) :=
  ⟨p, e', cert'⟩ :: B.map fun pr =>
    if pr.row.vec p then ⟨pr.piv, pr.row.add e', pr.cert ++ cert'⟩ else pr

private def certPlain {n : Nat} (B : List (CertRow n)) : List (Fin n × LinLit n) :=
  B.map fun pr => (pr.piv, pr.row)

private theorem certRrefReduce_eq {n : Nat} (B : List (CertRow n)) (e : LinLit n)
    (cert : List (LinLit n)) :
    (certRrefReduce B e cert).1 = rrefReduce (certPlain B) e := by
  dsimp only [certRrefReduce, rrefReduce, certPlain]
  suffices h : ∀ (L : List (CertRow n)) (acc : LinLit n) (c : List (LinLit n)),
      (L.foldl (fun a pr => if a.1.vec pr.piv then (a.1.add pr.row, a.2 ++ pr.cert) else a) (acc, c)).1 =
        (L.map fun pr => (pr.piv, pr.row)).foldl
          (fun a pr => if a.vec pr.1 then a.add pr.2 else a) acc from h B e cert
  intro L
  induction L with
  | nil => intro _ _; rfl
  | cons x xs ih =>
      intro acc c
      simp only [List.foldl_cons, List.map_cons]
      cases acc.vec x.piv <;> simp [ih]

private theorem certRrefReduce_inv {n : Nat} (C : LinClause n) (B : List (CertRow n))
    (hB_sub : ∀ pr ∈ B, ∀ d ∈ pr.cert, d ∈ C)
    (hB_sum : ∀ pr ∈ B, linNegSum pr.cert = pr.row)
    (e : LinLit n) (cert : List (LinLit n))
    (hsub0 : ∀ d ∈ cert, d ∈ C) (hsum0 : linNegSum cert = e) :
    (∀ d ∈ (certRrefReduce B e cert).2, d ∈ C) ∧
    linNegSum (certRrefReduce B e cert).2 = (certRrefReduce B e cert).1 := by
  dsimp only [certRrefReduce]
  suffices h : ∀ (L : List (CertRow n)), (∀ pr ∈ L, pr ∈ B) →
      ∀ (acc : LinLit n) (c : List (LinLit n)),
        (∀ d ∈ c, d ∈ C) → linNegSum c = acc →
        (∀ d ∈ (L.foldl (fun a pr => if a.1.vec pr.piv then (a.1.add pr.row, a.2 ++ pr.cert) else a)
          (acc, c)).2, d ∈ C) ∧
        linNegSum (L.foldl (fun a pr => if a.1.vec pr.piv then (a.1.add pr.row, a.2 ++ pr.cert) else a)
          (acc, c)).2 =
          (L.foldl (fun a pr => if a.1.vec pr.piv then (a.1.add pr.row, a.2 ++ pr.cert) else a)
            (acc, c)).1 from h B (fun _ hx => hx) e cert hsub0 hsum0
  intro L
  induction L with
  | nil => intro _ acc c hc1 hc2; exact ⟨hc1, hc2⟩
  | cons x xs ih =>
      intro hL acc c hc1 hc2
      simp only [List.foldl_cons]
      have hxB := hL x List.mem_cons_self
      cases hv : acc.vec x.piv
      · exact ih (fun y hy => hL y (List.mem_cons_of_mem _ hy)) acc c hc1 hc2
      · refine ih (fun y hy => hL y (List.mem_cons_of_mem _ hy)) _ _ ?_ ?_
        · intro d hd
          rcases List.mem_append.mp hd with h1 | h2
          · exact hc1 d h1
          · exact hB_sub x hxB d h2
        · rw [linNegSum_append, hc2, hB_sum x hxB]

private inductive CertBuildRes (n : Nat) where
  | taut (S : List (LinLit n))
  | basis (B : List (CertRow n))

private def certRrefBuildAux {n : Nat} (C : LinClause n) :
    List (LinLit n) → List (CertRow n) → CertBuildRes n
  | [], B => .basis B
  | d :: ds, B =>
      let rc := certRrefReduce B d.neg [d]
      match (List.finRange n).find? (fun i => rc.1.vec i) with
      | some p => certRrefBuildAux C ds (certRrefInsert B p rc.1 rc.2)
      | none => if rc.1.rhs then .taut rc.2 else certRrefBuildAux C ds B

private theorem certPlain_insert {n : Nat} (B : List (CertRow n)) (p : Fin n)
    (v : LinLit n) (c : List (LinLit n)) :
    certPlain (certRrefInsert B p v c) = rrefInsert (certPlain B) p v := by
  dsimp only [certPlain, certRrefInsert, rrefInsert]
  rw [List.map_cons, List.map_map, List.map_map]
  congr 1; congr 1
  funext x
  dsimp only [Function.comp_def]
  cases x.row.vec p <;> rfl

private theorem certRrefBuildAux_spec {n : Nat} (C : LinClause n) :
    ∀ (ds : List (LinLit n)) (B0 : List (CertRow n)),
      (∀ d ∈ ds, d ∈ C) →
      IsRREF (certPlain B0) →
      (∀ pr ∈ B0, ∀ d ∈ pr.cert, d ∈ C) →
      (∀ pr ∈ B0, linNegSum pr.cert = pr.row) →
      match certRrefBuildAux C ds B0 with
      | .taut S => isLinTautCert C S = true
      | .basis B =>
          IsRREF (certPlain B) ∧
          (∀ pr ∈ B, ∀ d ∈ pr.cert, d ∈ C) ∧
          (∀ pr ∈ B, linNegSum pr.cert = pr.row) ∧
          ∀ a : F2Vec n, (∀ pr ∈ B, pr.row.eval a = true) ↔
            ((∀ pr ∈ B0, pr.row.eval a = true) ∧ ∀ d ∈ ds, d.neg.eval a = true)
  | [], B0, _, hR0, hSub0, hSum0 =>
      ⟨hR0, hSub0, hSum0, fun a => by simp⟩
  | d :: ds, B0, hds, hR0, hSub0, hSum0 => by
      dsimp only [certRrefBuildAux]
      let rc := certRrefReduce B0 d.neg [d]
      have hdC : d ∈ C := hds d List.mem_cons_self
      have hds' : ∀ x ∈ ds, x ∈ C := fun x hx => hds x (List.mem_cons_of_mem _ hx)
      obtain ⟨hrc_sub, hrc_sum⟩ :=
        certRrefReduce_inv C B0 hSub0 hSum0 d.neg [d]
          (fun x hx => by rcases List.mem_singleton.mp hx with rfl; exact hdC)
          (linNegSum_singleton d)
      have hred_eq : rc.1 = rrefReduce (certPlain B0) d.neg := certRrefReduce_eq B0 d.neg [d]
      obtain ⟨h0_piv, h0_eval⟩ := rrefReduce_spec_local hR0 d.neg
      rw [← hred_eq] at h0_piv h0_eval
      cases hf : (List.finRange n).find? (fun i => rc.1.vec i) with
      | some p =>
          dsimp only
          have hp : rc.1.vec p = true := List.find?_some hf
          have h0_piv' : ∀ pr ∈ certPlain B0, rc.1.vec pr.1 = false := h0_piv
          obtain ⟨hR1, hSat1⟩ := rrefInsert_spec_local hR0 h0_piv' hp
          have hplain : certPlain (certRrefInsert B0 p rc.1 rc.2) = rrefInsert (certPlain B0) p rc.1 :=
            certPlain_insert B0 p rc.1 rc.2
          have hSub1 : ∀ pr ∈ certRrefInsert B0 p rc.1 rc.2, ∀ x ∈ pr.cert, x ∈ C := by
            intro pr hpr x hx
            rcases List.mem_cons.mp hpr with rfl | hrest
            · exact hrc_sub x hx
            · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hrest
              split_ifs at hx
              · rcases List.mem_append.mp hx with h1 | h2
                · exact hSub0 q hq x h1
                · exact hrc_sub x h2
              · exact hSub0 q hq x hx
          have hSum1 : ∀ pr ∈ certRrefInsert B0 p rc.1 rc.2, linNegSum pr.cert = pr.row := by
            intro pr hpr
            rcases List.mem_cons.mp hpr with rfl | hrest
            · exact hrc_sum
            · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hrest
              split_ifs
              · dsimp only
                rw [linNegSum_append, hSum0 q hq, hrc_sum]
              · exact hSum0 q hq
          let B1 := certRrefInsert B0 p rc.1 rc.2
          have hrec := certRrefBuildAux_spec C ds B1 hds' (hplain ▸ hR1) hSub1 hSum1
          cases hres : certRrefBuildAux C ds B1 with
          | taut S =>
              dsimp only
              rw [hres] at hrec
              exact hrec
          | basis B =>
              dsimp only
              rw [hres] at hrec
              obtain ⟨hR, hSu, hSm, hEq⟩ := hrec
              refine ⟨hR, hSu, hSm, fun a => ?_⟩
              rw [hEq a]
              have hSat1' : (∀ pr ∈ B1, pr.row.eval a = true) ↔
                  (rc.1.eval a = true ∧ ∀ pr ∈ B0, pr.row.eval a = true) := by
                have hs := hSat1 a
                change (∀ pr ∈ rrefInsert (certPlain B0) p rc.1, pr.2.eval a = true) ↔ _ at hs
                rw [← hplain] at hs
                simpa [B1, certPlain] using hs
              rw [hSat1']
              have h0_eval' : (∀ pr ∈ B0, pr.row.eval a = true) → rc.1.eval a = d.neg.eval a := by
                intro hB0a
                exact h0_eval a (by simpa [certPlain] using hB0a)
              constructor
              · rintro ⟨⟨hrc, hB0a⟩, hds_a⟩
                refine ⟨hB0a, fun x hx => ?_⟩
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact (h0_eval' hB0a).symm.trans hrc
                · exact hds_a x hx'
              · rintro ⟨hB0a, hall⟩
                exact ⟨⟨(h0_eval' hB0a).trans (hall d List.mem_cons_self), hB0a⟩,
                  fun x hx => hall x (List.mem_cons_of_mem _ hx)⟩
      | none =>
          dsimp only
          have hall0 : ∀ i : Fin n, rc.1.vec i = false := fun i => by
            cases hv : rc.1.vec i with
            | false => rfl
            | true => exact absurd hv (List.find?_eq_none.mp hf i (List.mem_finRange i))
          have hrc_vec : rc.1.vec = f2Zero n := funext hall0
          cases hrhs : rc.1.rhs with
          | true =>
              change isLinTautCert C rc.2 = true
              dsimp only [isLinTautCert]
              rw [Bool.and_eq_true_iff]
              refine ⟨List.all_eq_true.mpr fun x hx => decide_eq_true (hrc_sub x hx),
                decide_eq_true ?_⟩
              rw [hrc_sum]
              exact linLit_ext (fun i => congrFun hrc_vec i) hrhs
          | false =>
              have hrec := certRrefBuildAux_spec C ds B0 hds' hR0 hSub0 hSum0
              have hd_taut : ∀ a : F2Vec n, (∀ pr ∈ B0, pr.row.eval a = true) → d.neg.eval a = true := by
                intro a hB0a
                have h0' := h0_eval a (by simpa [certPlain] using hB0a)
                rw [← h0']
                dsimp only [LinLit.eval]; rw [hrc_vec, f2Dot_zero_left, hrhs]; rfl
              cases hres : certRrefBuildAux C ds B0 with
              | taut S => rw [hres] at hrec; exact hrec
              | basis B =>
                  rw [hres] at hrec
                  obtain ⟨hR, hSu, hSm, hEq⟩ := hrec
                  refine ⟨hR, hSu, hSm, fun a => ?_⟩
                  rw [hEq a]
                  constructor
                  · rintro ⟨hB0a, hds_a⟩
                    refine ⟨hB0a, fun x hx => ?_⟩
                    rcases List.mem_cons.mp hx with rfl | hx'
                    · exact hd_taut a hB0a
                    · exact hds_a x hx'
                  · rintro ⟨hB0a, hall⟩
                    exact ⟨hB0a, fun x hx => hall x (List.mem_cons_of_mem _ hx)⟩

/-- Constructive `𝔽₂` linear-combination extraction relative to a consistent RREF basis `B`:
if every solution of `B` satisfies `e`, then `cert` certifies `linNegSum cert = e`. -/
private theorem cert_from_rref {n : Nat} (C : LinClause n) (B : List (CertRow n))
    (hR : IsRREF (certPlain B))
    (hSub : ∀ pr ∈ B, ∀ d ∈ pr.cert, d ∈ C)
    (hSum : ∀ pr ∈ B, linNegSum pr.cert = pr.row)
    (e : LinLit n)
    (himp : ∀ a : F2Vec n, (∀ pr ∈ B, pr.row.eval a = true) → e.eval a = true) :
    ∃ S : List (LinLit n), (∀ d ∈ S, d ∈ C) ∧ linNegSum S = e := by
  let rc := certRrefReduce B e []
  have hred_eq : rc.1 = rrefReduce (certPlain B) e := certRrefReduce_eq B e []
  obtain ⟨h0_piv, h0_eval⟩ := rrefReduce_spec_local hR e
  rw [← hred_eq] at h0_piv h0_eval
  have hrc_eval : ∀ a : F2Vec n, (∀ pr ∈ B, pr.row.eval a = true) → rc.1.eval a = true := by
    intro a hBa
    rw [h0_eval a (by simpa [certPlain] using hBa)]
    exact himp a hBa
  have hall0 : ∀ q : Fin n, rc.1.vec q = false := by
    intro q
    cases hqv : rc.1.vec q with
    | false => rfl
    | true =>
        exfalso
        have hq_nonpiv : q ∉ (certPlain B).map Prod.fst := fun hm => by
          obtain ⟨pr, hpr, hpr1⟩ := List.mem_map.mp hm
          have h0 := h0_piv pr hpr
          rw [hpr1, hqv] at h0; cases h0
        let a₀ := rrefSolve (certPlain B) (f2Zero n)
        let a₁ := rrefSolve (certPlain B) (f2Unit n q)
        have ha0_B : ∀ pr ∈ B, pr.row.eval a₀ = true := fun pr hpr =>
          rrefSolve_sat hR (f2Zero n) (pr.piv, pr.row) (List.mem_map.mpr ⟨pr, hpr, rfl⟩)
        have ha1_B : ∀ pr ∈ B, pr.row.eval a₁ = true := fun pr hpr =>
          rrefSolve_sat hR (f2Unit n q) (pr.piv, pr.row) (List.mem_map.mpr ⟨pr, hpr, rfl⟩)
        have h0_t : rc.1.eval a₀ = true := hrc_eval a₀ ha0_B
        have h1_t : rc.1.eval a₁ = true := hrc_eval a₁ ha1_B
        have ha0_f : a₀ q = false := by
          dsimp only [a₀]; rw [rrefSolve_nonpivot _ _ hq_nonpiv]; rfl
        have ha1_t : a₁ q = true := by
          dsimp only [a₁]; rw [rrefSolve_nonpivot _ _ hq_nonpiv]; simp [f2Unit]
        have ha_eq : ∀ w : Fin n, w ≠ q → rc.1.vec w = true → a₀ w = a₁ w := by
          intro w hw hvw
          by_cases hwp : w ∈ (certPlain B).map Prod.fst
          · obtain ⟨pr, hpr, hpr1⟩ := List.mem_map.mp hwp
            have h0 := h0_piv pr hpr
            rw [hpr1] at h0; rw [h0] at hvw; cases hvw
          · dsimp only [a₀, a₁]
            rw [rrefSolve_nonpivot _ _ hwp, rrefSolve_nonpivot _ _ hwp]
            simp [f2Zero, f2Unit, hw]
        have hdiff : f2Dot rc.1.vec a₀ = !(f2Dot rc.1.vec a₁) := by
          rw [f2Dot_split_coord rc.1.vec a₀ q, f2Dot_split_coord rc.1.vec a₁ q,
            hqv, Bool.true_and, Bool.true_and, ha0_f, ha1_t]
          have hsub : f2Dot (fun j => if j == q then false else rc.1.vec j) a₀ =
              f2Dot (fun j => if j == q then false else rc.1.vec j) a₁ := by
            refine f2Dot_congr_on_supp fun w hw => ?_
            by_cases hwq : w = q
            · subst hwq; simp at hw
            · have hb : (w == q) = false := beq_false_of_ne hwq
              simp only [hb, Bool.false_eq_true, ↓reduceIte] at hw
              exact ha_eq w hwq hw
          rw [hsub]
          cases f2Dot (fun j => if j == q then false else rc.1.vec j) a₁ <;> rfl
        dsimp only [LinLit.eval] at h0_t h1_t
        rw [hdiff] at h0_t
        have h0_eq : f2Dot rc.1.vec a₁ = !rc.1.rhs := by
          cases hv : f2Dot rc.1.vec a₁ <;> cases hr : rc.1.rhs <;>
            simp [hv, hr] at h0_t ⊢
        have h1_eq : f2Dot rc.1.vec a₁ = rc.1.rhs := by
          cases hv : f2Dot rc.1.vec a₁ <;> cases hr : rc.1.rhs <;>
            simp [hv, hr] at h1_t ⊢
        rw [h1_eq] at h0_eq
        cases hr : rc.1.rhs <;> rw [hr] at h0_eq <;> cases h0_eq
  have hrc_vec : rc.1.vec = f2Zero n := funext hall0
  have hrc_rhs : rc.1.rhs = false := by
    let a₀ := rrefSolve (certPlain B) (f2Zero n)
    have ha0_B : ∀ pr ∈ B, pr.row.eval a₀ = true := fun pr hpr =>
      rrefSolve_sat hR (f2Zero n) (pr.piv, pr.row) (List.mem_map.mpr ⟨pr, hpr, rfl⟩)
    have h0_t := hrc_eval a₀ ha0_B
    dsimp only [LinLit.eval] at h0_t
    rw [hrc_vec, f2Dot_zero_left] at h0_t
    cases hr : rc.1.rhs
    · rfl
    · rw [hr] at h0_t; cases h0_t
  have hrc_zero : rc.1 = ⟨f2Zero n, false⟩ :=
    linLit_ext (fun i => congrFun hrc_vec i) hrc_rhs
  suffices hdiff_sum : (∀ d ∈ rc.2, d ∈ C) ∧ e.add rc.1 = linNegSum rc.2 by
    refine ⟨rc.2, hdiff_sum.1, ?_⟩
    rw [← hdiff_sum.2, hrc_zero]
    exact linLit_ext (fun i => f2Add_zero_right e.vec ▸ rfl) (Bool.xor_false e.rhs)
  clear hrc_eval hall0 hrc_vec hrc_rhs hrc_zero h0_piv h0_eval hred_eq
  dsimp only [rc, certRrefReduce]
  suffices h : ∀ (L : List (CertRow n)), (∀ pr ∈ L, pr ∈ B) →
      ∀ (acc : LinLit n) (c : List (LinLit n)),
        (∀ d ∈ c, d ∈ C) → e.add acc = linNegSum c →
        (∀ d ∈ (L.foldl (fun a pr => if a.1.vec pr.piv then (a.1.add pr.row, a.2 ++ pr.cert) else a)
          (acc, c)).2, d ∈ C) ∧
        e.add (L.foldl (fun a pr => if a.1.vec pr.piv then (a.1.add pr.row, a.2 ++ pr.cert) else a)
          (acc, c)).1 = linNegSum
          (L.foldl (fun a pr => if a.1.vec pr.piv then (a.1.add pr.row, a.2 ++ pr.cert) else a)
            (acc, c)).2 by
    refine h B (fun _ hx => hx) e [] (fun _ hx => by cases hx) ?_
    dsimp only [linNegSum, LinLit.add]
    exact linLit_ext (fun i => by simp [f2Add_self]) (by simp)
  intro L
  induction L with
  | nil => intro _ acc c hc1 hc2; exact ⟨hc1, hc2⟩
  | cons x xs ih =>
      intro hL acc c hc1 hc2
      simp only [List.foldl_cons]
      have hxB := hL x List.mem_cons_self
      cases hv : acc.vec x.piv
      · exact ih (fun y hy => hL y (List.mem_cons_of_mem _ hy)) acc c hc1 hc2
      · refine ih (fun y hy => hL y (List.mem_cons_of_mem _ hy)) _ _ ?_ ?_
        · intro d hd
          rcases List.mem_append.mp hd with h1 | h2
          · exact hc1 d h1
          · exact hSub x hxB d h2
        · rw [linNegSum_append, ← hc2, hSum x hxB]
          exact linLit_ext (fun i => congrFun (f2Add_assoc e.vec acc.vec x.row.vec).symm i)
            (Bool.xor_assoc e.rhs acc.rhs x.row.rhs).symm

/-- **`GOR '24` Lemma 4.3 (Tautology / Unsatisfiability Certificate):** Every tautological
`LinClause n` has an explicit `isLinTautCert` subset witness `S ⊆ C`. -/
theorem f2_unsat_subset_cert {n : Nat} (C : LinClause n)
    (htaut : ∀ a : F2Vec n, C.eval a = true) :
    ∃ S : LinClause n, isLinTautCert C S = true := by
  have hspec := certRrefBuildAux_spec C C [] (fun _ h => h)
    ⟨List.nodup_nil, (fun _ h => by cases h), (fun _ h => by cases h)⟩
    (fun _ h => by cases h) (fun _ h => by cases h)
  cases hres : certRrefBuildAux C C [] with
  | taut S => rw [hres] at hspec; exact ⟨S, hspec⟩
  | basis B =>
      rw [hres] at hspec
      obtain ⟨hR, _, _, hEq⟩ := hspec
      exfalso
      let a := rrefSolve (certPlain B) (f2Zero n)
      have haB : ∀ pr ∈ B, pr.row.eval a = true := fun pr hpr =>
        rrefSolve_sat hR (f2Zero n) (pr.piv, pr.row) (List.mem_map.mpr ⟨pr, hpr, rfl⟩)
      have hallC := ((hEq a).mp haB).2
      obtain ⟨d, hdC, hda⟩ := List.any_eq_true.mp (htaut a)
      have hdF := hallC d hdC
      rw [LinLit.eval_neg, hda] at hdF; cases hdF

/-- **`GOR '24` Lemma 4.3 (Semantic Entailment = Linear Combination):** Whenever `C₀ ⊨ C` over
`𝔽₂^n`, either `C` is a tautology (certified by `isLinTautCert C S = true`), OR there exists an
explicit linear-combination weakening certificate `W` with `isLinWeakenCert C₀ C W = true`. -/
theorem f2_entails_linComb_cert {n : Nat} (C₀ C : LinClause n)
    (hent : ∀ a : F2Vec n, C₀.eval a = true → C.eval a = true) :
    (∃ S : LinClause n, isLinTautCert C S = true) ∨
    (∃ W : List (LinLit n × LinClause n), isLinWeakenCert C₀ C W = true) := by
  have hspec := certRrefBuildAux_spec C C [] (fun _ h => h)
    ⟨List.nodup_nil, (fun _ h => by cases h), (fun _ h => by cases h)⟩
    (fun _ h => by cases h) (fun _ h => by cases h)
  cases hres : certRrefBuildAux C C [] with
  | taut S => rw [hres] at hspec; exact Or.inl ⟨S, hspec⟩
  | basis B =>
      rw [hres] at hspec
      obtain ⟨hR, hSub, hSum, hEq⟩ := hspec
      have hW : ∀ e ∈ C₀, ∃ S : LinClause n, (∀ d ∈ S, d ∈ C) ∧ linNegSum S = e.neg := by
        intro e heC₀
        refine cert_from_rref C B hR hSub hSum e.neg fun a haB => ?_
        have hC_f : C.eval a = false := by
          cases hc : C.eval a with
          | false => rfl
          | true =>
              obtain ⟨d, hdC, hda⟩ := List.any_eq_true.mp hc
              have hdF := ((hEq a).mp haB).2 d hdC
              rw [LinLit.eval_neg, hda] at hdF; cases hdF
        have hC0_f : C₀.eval a = false := by
          cases hc0 : C₀.eval a with
          | false => rfl
          | true => exact absurd (hent a hc0) (by rw [hC_f]; decide)
        have he_f : e.eval a = false := by
          cases hev : e.eval a with
          | false => rfl
          | true =>
              exact absurd (show C₀.eval a = true from List.any_eq_true.mpr ⟨e, heC₀, hev⟩)
                (by rw [hC0_f]; decide)
        rw [LinLit.eval_neg, he_f]; rfl
      classical
      let pickS : LinLit n → LinClause n := fun e =>
        if h : e ∈ C₀ then (hW e h).choose else []
      refine Or.inr ⟨C₀.map (fun e => (e, pickS e)), ?_⟩
      dsimp only [isLinWeakenCert]
      rw [List.all_eq_true]
      intro e he
      have hspecS := (hW e he).choose_spec
      refine List.any_eq_true.mpr ⟨(e, pickS e), List.mem_map.mpr ⟨e, he, rfl⟩, ?_⟩
      simp only [pickS, he, ↓reduceDIte, decide_true, Bool.true_and, Bool.and_eq_true,
        List.all_eq_true, decide_eq_true_eq]
      exact ⟨fun d hd => hspecS.1 d hd, hspecS.2⟩

end CertifiedF2Lemma

/-! ## Section 3: `k`-Winning Strategies and Width Equivalence (`GOR '24` `Lems 4.1 & 4.2`) -/

section WinningStrategyAndWidth

/-- `k`-winning Duplicator strategy (`GOR '24` Definition 2 / §4) for linear CNF `lcnf`. -/
structure KWinningStrategy {n : Nat} (lcnf : LinCNF n) (k : Nat) where
  mem : List (LinLit n) → Prop
  nonempty : mem []
  sat : ∀ {F}, mem F → ∃ a : F2Vec n, ∀ e ∈ F, e.eval a = true
  card_le : ∀ {F}, mem F → F.length ≤ k
  sat_clauses : ∀ {F}, mem F → ∀ C ∈ lcnf, ∃ a : F2Vec n, (∀ e ∈ F, e.eval a = true) ∧ C.eval a = true
  sem_closed : ∀ {F G}, mem F → G.length ≤ k →
    (∀ a : F2Vec n, (∀ e ∈ F, e.eval a = true) → (∀ e ∈ G, e.eval a = true)) → mem G
  extend : ∀ {F}, mem F → F.length < k → ∀ f : F2Vec n, ∃ α : Bool, mem (⟨f, α⟩ :: F)

private theorem f2Dot_zero_right {n : Nat} (u : F2Vec n) : f2Dot u (f2Zero n) = false := by
  rw [f2Dot_comm, f2Dot_zero_left]

private theorem unsat_linLit_eq_zero_one {n : Nat} {e : LinLit n}
    (hunsat : ∀ a : F2Vec n, e.eval a = false) : e = ⟨f2Zero n, true⟩ := by
  have hrhs : e.rhs = true := by
    have h0 := hunsat (f2Zero n)
    dsimp only [LinLit.eval] at h0
    rw [f2Dot_zero_right] at h0
    cases h : e.rhs
    · rw [h] at h0; cases h0
    · rfl
  have hvec : e.vec = f2Zero n := by
    funext i
    have hi := hunsat (f2Unit n i)
    dsimp only [LinLit.eval] at hi
    rw [f2Dot_unit_right, hrhs] at hi
    cases hv : e.vec i
    · rfl
    · rw [hv] at hi; cases hi
  exact linLit_ext (fun i => congrFun hvec i) hrhs

private theorem mem_map_neg_eval_iff {n : Nat} (C : LinClause n) (a : F2Vec n) :
    (∀ e ∈ C.map LinLit.neg, e.eval a = true) ↔ C.eval a = false := by
  constructor
  · intro h
    cases hc : C.eval a with
    | false => rfl
    | true =>
        obtain ⟨d, hd, hda⟩ := List.any_eq_true.mp hc
        have hdn := h d.neg (List.mem_map.mpr ⟨d, hd, rfl⟩)
        rw [LinLit.eval_neg, hda] at hdn; cases hdn
  · intro hc e he
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
    rw [LinLit.eval_neg]
    cases hda : d.eval a with
    | false => rfl
    | true =>
        have hct : C.eval a = true := List.any_eq_true.mpr ⟨d, hd, hda⟩
        rw [hct] at hc; cases hc

private theorem eval_map_neg_eq_false_iff {n : Nat} (F : List (LinLit n)) (a : F2Vec n) :
    LinClause.eval (F.map LinLit.neg) a = false ↔ ∀ e ∈ F, e.eval a = true := by
  dsimp only [LinClause.eval]
  rw [List.any_eq_false]
  constructor
  · intro h e he
    have hn := h e.neg (List.mem_map.mpr ⟨e, he, rfl⟩)
    rw [LinLit.eval_neg] at hn
    cases hv : e.eval a with
    | true => rfl
    | false => exact False.elim (hn (by simp [hv]))
  · intro h d hd
    obtain ⟨e, heF, rfl⟩ := List.mem_map.mp hd
    rw [LinLit.eval_neg, h e heF]
    decide

/-- **`GOR '24` Lemma 4.1:** If `lcnf` is a linear `r`-CNF formula having no `Res(⊕)` refutation
of width at most `k` (with `r ≤ k`), then `lcnf` admits a `k`-winning strategy. -/
theorem no_width_k_imp_winning_strategy {n : Nat} {lcnf : LinCNF n} {r k : Nat}
    (hr : IsLinCNFWidth r lcnf) (hrk : r ≤ k)
    (hnoref : ¬ DerivableWidth lcnf k []) :
    Nonempty (KWinningStrategy lcnf k) := by
  classical
  let mem : List (LinLit n) → Prop := fun F =>
    F.length ≤ k ∧
    (∃ a : F2Vec n, ∀ e ∈ F, e.eval a = true) ∧
    ∀ C : LinClause n, DerivableWidth lcnf k C →
      ∃ a : F2Vec n, (∀ e ∈ F, e.eval a = true) ∧ C.eval a = true
  have hne : mem [] := by
    refine ⟨Nat.zero_le k, ⟨f2Zero n, fun _ h => by cases h⟩, fun C hC => ?_⟩
    by_contra hunsat
    have hallF : ∀ a : F2Vec n, C.eval a = false := fun a => by
      cases hc : C.eval a with
      | false => rfl
      | true => exact False.elim (hunsat ⟨a, (fun _ h => by cases h), hc⟩)
    have he_eq : ∀ e ∈ C, e = ⟨f2Zero n, true⟩ := fun e he => by
      refine unsat_linLit_eq_zero_one fun a => ?_
      cases hea : e.eval a with
      | false => rfl
      | true =>
          have hct : C.eval a = true := List.any_eq_true.mpr ⟨e, he, hea⟩
          rw [hallF a] at hct; cases hct
    let W : List (LinLit n × LinClause n) := C.map fun e => (e, [])
    have hwCert : isLinWeakenCert C [] W = true := by
      dsimp only [isLinWeakenCert]
      rw [List.all_eq_true]
      intro e he
      refine List.any_eq_true.mpr ⟨(e, []), List.mem_map.mpr ⟨e, he, rfl⟩, ?_⟩
      have he0 := he_eq e he
      have heneg : e.neg = linNegSum ([] : LinClause n) := by
        rw [he0]; rfl
      simp [heneg]
    obtain ⟨tC⟩ := hC
    exact hnoref ⟨WidthResXorTree.weaken [] W hwCert (Nat.zero_le k) tC⟩
  have hsat : ∀ {F}, mem F → ∃ a : F2Vec n, ∀ e ∈ F, e.eval a = true := fun h => h.2.1
  have hcard : ∀ {F}, mem F → F.length ≤ k := fun h => h.1
  have hsatC : ∀ {F}, mem F → ∀ C ∈ lcnf,
      ∃ a : F2Vec n, (∀ e ∈ F, e.eval a = true) ∧ C.eval a = true := fun hF C hC => by
    exact hF.2.2 C ⟨WidthResXorTree.axiomClause C hC (le_trans (hr C hC) hrk)⟩
  have hsem : ∀ {F G}, mem F → G.length ≤ k →
      (∀ a : F2Vec n, (∀ e ∈ F, e.eval a = true) → (∀ e ∈ G, e.eval a = true)) → mem G :=
    fun hF hGlen himp => by
      refine ⟨hGlen, ?_, ?_⟩
      · obtain ⟨a, ha⟩ := hF.2.1
        exact ⟨a, himp a ha⟩
      · intro C hC
        obtain ⟨a, haF, haC⟩ := hF.2.2 C hC
        exact ⟨a, himp a haF, haC⟩
  have hext : ∀ {F}, mem F → F.length < k → ∀ f : F2Vec n,
      ∃ α : Bool, mem (⟨f, α⟩ :: F) := by
    intro F hF hFlt f
    by_contra hnone
    have hnotF : ¬ mem (⟨f, false⟩ :: F) := fun h => hnone ⟨false, h⟩
    have hnotT : ¬ mem (⟨f, true⟩ :: F) := fun h => hnone ⟨true, h⟩
    have hder_of_not : ∀ (b : Bool) (hnot : ¬ mem (⟨f, b⟩ :: F)),
        DerivableWidth lcnf k (⟨f, !b⟩ :: F.map LinLit.neg) := by
      intro b hnot
      let D : LinClause n := ⟨f, !b⟩ :: F.map LinLit.neg
      have hDlen : D.length ≤ k := by simp only [D, List.length_cons, List.length_map]; omega
      have hD_false_iff : ∀ a : F2Vec n,
          D.eval a = false ↔ ((⟨f, b⟩ : LinLit n).eval a = true ∧ ∀ e ∈ F, e.eval a = true) :=
        fun a => by
          dsimp only [D, LinClause.eval]
          rw [List.any_cons, Bool.or_eq_false_iff]
          constructor
          · rintro ⟨hf, hFneg⟩
            have hf_t : (⟨f, b⟩ : LinLit n).eval a = true := by
              have hneg : (⟨f, !b⟩ : LinLit n) = (⟨f, b⟩ : LinLit n).neg := rfl
              rw [hneg, LinLit.eval_neg] at hf
              cases hv : (⟨f, b⟩ : LinLit n).eval a with
              | true => rfl
              | false => rw [hv] at hf; cases hf
            exact ⟨hf_t, (eval_map_neg_eq_false_iff F a).mp hFneg⟩
          · rintro ⟨hf_t, hF_t⟩
            refine ⟨?_, (eval_map_neg_eq_false_iff F a).mpr hF_t⟩
            have hneg : (⟨f, !b⟩ : LinLit n) = (⟨f, b⟩ : LinLit n).neg := rfl
            rw [hneg, LinLit.eval_neg, hf_t]; rfl
      by_cases hsat_ext : ∃ a : F2Vec n, ∀ e ∈ ⟨f, b⟩ :: F, e.eval a = true
      · have hbad : ∃ C : LinClause n, DerivableWidth lcnf k C ∧
            ¬ ∃ a : F2Vec n, (∀ e ∈ ⟨f, b⟩ :: F, e.eval a = true) ∧ C.eval a = true := by
          by_contra hok
          refine hnot ⟨(by simp only [List.length_cons]; omega), hsat_ext, fun C hC => ?_⟩
          by_contra hno
          exact hok ⟨C, hC, hno⟩
        obtain ⟨C₀, ⟨t₀⟩, hno⟩ := hbad
        have hent : ∀ a : F2Vec n, C₀.eval a = true → D.eval a = true := fun a hC0 => by
          cases hDa : D.eval a with
          | true => rfl
          | false =>
              obtain ⟨hfb, hFa⟩ := (hD_false_iff a).mp hDa
              exfalso
              refine hno ⟨a, fun e he => ?_, hC0⟩
              rcases List.mem_cons.mp he with rfl | heF
              · exact hfb
              · exact hFa e heF
        rcases f2_entails_linComb_cert C₀ D hent with ⟨S, ht⟩ | ⟨W, hw⟩
        · exact ⟨WidthResXorTree.taut D S ht hDlen⟩
        · exact ⟨WidthResXorTree.weaken D W hw hDlen t₀⟩
      · have htautD : ∀ a : F2Vec n, D.eval a = true := fun a => by
          cases hDa : D.eval a with
          | true => rfl
          | false =>
              obtain ⟨hfb, hFa⟩ := (hD_false_iff a).mp hDa
              exfalso
              refine hsat_ext ⟨a, fun e he => ?_⟩
              rcases List.mem_cons.mp he with rfl | heF
              · exact hfb
              · exact hFa e heF
        obtain ⟨S, ht⟩ := f2_unsat_subset_cert D htautD
        exact ⟨WidthResXorTree.taut D S ht hDlen⟩
    obtain ⟨tF⟩ := hder_of_not false hnotF
    obtain ⟨tT⟩ := hder_of_not true hnotT
    have hres : DerivableWidth lcnf k (F.map LinLit.neg) := by
      refine ⟨WidthResXorTree.resolve ⟨f, true⟩ (F.map LinLit.neg) List.mem_cons_self
        (show (⟨f, true⟩ : LinLit n).neg ∈ ⟨f, false⟩ :: F.map LinLit.neg from
          List.mem_cons_self)
        (fun e he => by
          rcases List.mem_cons.mp he with rfl | he'
          · exact Or.inl rfl
          · exact Or.inr he')
        (fun e he => by
          rcases List.mem_cons.mp he with rfl | he'
          · exact Or.inl rfl
          · exact Or.inr he')
        (by simp; omega) tF tT⟩
    obtain ⟨a, haF, haNeg⟩ := hF.2.2 (F.map LinLit.neg) hres
    obtain ⟨d, hd, hda⟩ := List.any_eq_true.mp haNeg
    obtain ⟨e, heF, rfl⟩ := List.mem_map.mp hd
    have he_t := haF e heF
    rw [LinLit.eval_neg, he_t] at hda
    cases hda
  exact ⟨⟨mem, hne, hsat, hcard, hsatC, hsem, hext⟩⟩

/-- **`GOR '24` Lemma 4.2:** If `lcnf` admits a `(k + 1)`-winning strategy, then `lcnf` has no
`Res(⊕)` refutation of width at most `k`. -/
theorem winning_strategy_imp_no_width_k {n : Nat} {lcnf : LinCNF n} {k : Nat}
    (H : KWinningStrategy lcnf (k + 1)) : ¬ DerivableWidth lcnf k [] := by
  rintro ⟨t⟩
  have hinv : ∀ {C : LinClause n}, WidthResXorTree lcnf k C →
      ∀ F : List (LinLit n), H.mem F →
        ∃ a : F2Vec n, (∀ e ∈ F, e.eval a = true) ∧ C.eval a = true := by
    intro C tC
    induction tC with
    | axiomClause C hC _ =>
        intro F hF
        exact H.sat_clauses hF C hC
    | taut C S ht _ =>
        intro F hF
        obtain ⟨a, haF⟩ := H.sat hF
        exact ⟨a, haF, isLinTautCert_sound ht a⟩
    | weaken C W hwCert _ t₀ ih =>
        intro F hF
        obtain ⟨a, haF, haC0⟩ := ih F hF
        exact ⟨a, haF, isLinWeakenCert_sound hwCert haC0⟩
    | resolve l C h1 h2 hs1 hs2 hw t₁ t₂ ih₁ ih₂ =>
        intro F hF
        by_contra hno
        let G : List (LinLit n) := C.map LinLit.neg
        have hGlen : G.length ≤ k + 1 := by
          dsimp only [G]; rw [List.length_map]; exact Nat.le_trans hw (Nat.le_succ k)
        have hGsem : ∀ a : F2Vec n, (∀ e ∈ F, e.eval a = true) →
            (∀ e ∈ G, e.eval a = true) := fun a haF => by
          refine (mem_map_neg_eval_iff C a).mpr ?_
          cases hCa : C.eval a with
          | false => rfl
          | true => exact False.elim (hno ⟨a, haF, hCa⟩)
        have hG : H.mem G := H.sem_closed hF hGlen hGsem
        have hGlt : G.length < k + 1 := by
          dsimp only [G]; rw [List.length_map]; exact Nat.lt_succ_of_le hw
        obtain ⟨α, hExt⟩ := H.extend hG hGlt l.vec
        by_cases hα : α = l.rhs
        · have hlEq : (⟨l.vec, α⟩ : LinLit n) = l := by cases l; simp at hα; subst hα; rfl
          obtain ⟨a, haExt, haC2⟩ := ih₂ (⟨l.vec, α⟩ :: G) hExt
          have hl_t : l.eval a = true := hlEq ▸ haExt _ List.mem_cons_self
          have hC_f : C.eval a = false :=
            (mem_map_neg_eval_iff C a).mp fun e he => haExt e (List.mem_cons_of_mem _ he)
          obtain ⟨e, he2, hea⟩ := List.any_eq_true.mp haC2
          rcases hs2 e he2 with rfl | heC
          · rw [LinLit.eval_neg, hl_t] at hea; cases hea
          · have hCt : C.eval a = true := List.any_eq_true.mpr ⟨e, heC, hea⟩
            rw [hCt] at hC_f; cases hC_f
        · have hα_neg : α = !l.rhs := by
            cases hαv : α <;> cases hlv : l.rhs
            · exact absurd (by rw [hαv, hlv]) hα
            · rfl
            · rfl
            · exact absurd (by rw [hαv, hlv]) hα
          have hlEq : (⟨l.vec, α⟩ : LinLit n) = l.neg := by
            cases l; dsimp only [LinLit.neg] at *; simp_all
          obtain ⟨a, haExt, haC1⟩ := ih₁ (⟨l.vec, α⟩ :: G) hExt
          have hln_t : l.neg.eval a = true := hlEq ▸ haExt _ List.mem_cons_self
          have hC_f : C.eval a = false :=
            (mem_map_neg_eval_iff C a).mp fun e he => haExt e (List.mem_cons_of_mem _ he)
          obtain ⟨e, he1, hea⟩ := List.any_eq_true.mp haC1
          rcases hs1 e he1 with rfl | heC
          · rw [LinLit.eval_neg] at hln_t
            rw [hea] at hln_t; cases hln_t
          · have hCt : C.eval a = true := List.any_eq_true.mpr ⟨e, heC, hea⟩
            rw [hCt] at hC_f; cases hC_f
  obtain ⟨a, _, hnil⟩ := hinv t [] H.nonempty
  cases hnil

private def nthClause? {n : Nat} (xs : List (LinClause n)) (i : Nat) : Option (LinClause n) :=
  xs[i]?

/-- Compile any `DAGResXorProof cnf` of width `≤ k` into a width-`k` `WidthResXorTree`. -/
theorem dagProof_to_widthTree {n : Nat} {cnf : CNF n} (π : DAGResXorProof cnf) {k : Nat}
    (hw : π.width ≤ k) : DerivableWidth (cnfToLinCNF cnf) k [] := by
  have haux : ∀ (steps : List (DAGResXorStep n)) (prev : List (LinClause n)),
      dagResXorStepsValid cnf prev steps = true →
      (∀ s ∈ steps, s.clause.length ≤ k) →
      (∀ (i : Nat) C, prev[i]? = some C → DerivableWidth (cnfToLinCNF cnf) k C) →
      ∀ (i : Nat) C, nthClause? (prev ++ steps.map DAGResXorStep.clause) i = some C →
        DerivableWidth (cnfToLinCNF cnf) k C := by
    intro steps
    induction steps with
    | nil => intro prev _ _ hprev i C hq; exact hprev i C (by simpa [nthClause?] using hq)
    | cons s ss ih =>
        intro prev hval hlen hprev i C hq
        dsimp only [dagResXorStepsValid] at hval
        obtain ⟨hs, hss⟩ := Bool.and_eq_true_iff.mp hval
        have hs_len : s.clause.length ≤ k := hlen s List.mem_cons_self
        have hs_der : DerivableWidth (cnfToLinCNF cnf) k s.clause := by
          cases s with
          | axiomClause C₀ =>
              have hC : C₀ ∈ cnf := of_decide_eq_true hs
              exact ⟨WidthResXorTree.axiomClause (clauseToLinClause C₀)
                (List.mem_map.mpr ⟨C₀, hC, rfl⟩) hs_len⟩
          | taut C₀ S =>
              exact ⟨WidthResXorTree.taut C₀ S hs hs_len⟩
          | weaken idx C₀ W =>
              dsimp only [DAGResXorStep.isValid] at hs
              cases hq0 : prev[idx]? with
              | none => rw [hq0] at hs; cases hs
              | some D₀ =>
                  rw [hq0] at hs
                  obtain ⟨t₀⟩ := hprev idx D₀ hq0
                  exact ⟨WidthResXorTree.weaken C₀ W hs hs_len t₀⟩
          | resolve l iL iR C₀ =>
              dsimp only [DAGResXorStep.isValid] at hs
              cases hL : prev[iL]? with
              | none => rw [hL] at hs; cases hs
              | some C₁ =>
                  cases hR : prev[iR]? with
                  | none => rw [hL, hR] at hs; cases hs
                  | some C₂ =>
                      rw [hL, hR] at hs
                      obtain ⟨h123, h4⟩ := Bool.and_eq_true_iff.mp hs
                      obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp h123
                      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
                      obtain ⟨t₁⟩ := hprev iL C₁ hL
                      obtain ⟨t₂⟩ := hprev iR C₂ hR
                      exact ⟨WidthResXorTree.resolve l C₀
                        (of_decide_eq_true h1) (of_decide_eq_true h2)
                        (fun e he => by
                          rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h3 e he) with ha | hb
                          · exact Or.inl (of_decide_eq_true ha)
                          · exact Or.inr (of_decide_eq_true hb))
                        (fun e he => by
                          rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h4 e he) with ha | hb
                          · exact Or.inl (of_decide_eq_true ha)
                          · exact Or.inr (of_decide_eq_true hb))
                        hs_len t₁ t₂⟩
        have hprev' : ∀ j D, nthClause? (prev ++ [s.clause]) j = some D →
            DerivableWidth (cnfToLinCNF cnf) k D := fun j D hj => by
          dsimp only [nthClause?] at hj
          by_cases hjlt : j < prev.length
          · rw [List.getElem?_append_left hjlt] at hj; exact hprev j D hj
          · rw [List.getElem?_append_right (Nat.le_of_not_lt hjlt)] at hj
            cases hj_sub : j - prev.length with
            | zero => rw [hj_sub] at hj; cases hj; exact hs_der
            | succ m => rw [hj_sub] at hj; cases hj
        have hq' : nthClause? ((prev ++ [s.clause]) ++ ss.map DAGResXorStep.clause) i = some C := by
          simpa [nthClause?, List.append_assoc] using hq
        exact ih (prev ++ [s.clause]) hss (fun x hx => hlen x (List.mem_cons_of_mem _ hx))
          hprev' i C hq'
  have hlen : ∀ s ∈ π.steps, s.clause.length ≤ k := fun s hs =>
    le_trans (dagResXorProof_step_width_le π hs) hw
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlast_q : nthClause? (([] : List (LinClause n)) ++ π.steps.map DAGResXorStep.clause)
      (π.steps.length - 1) = some [] := by
    dsimp only [nthClause?]
    simp only [List.nil_append]
    let out := π.steps.map DAGResXorStep.clause
    have hlt : π.steps.length - 1 < out.length := by dsimp only [out]; simp; omega
    change out[π.steps.length - 1]? = some []
    rw [List.getElem?_eq_getElem hlt]
    congr 1
    dsimp only [out]
    rw [List.getElem_map, ← List.getLast_eq_getElem π.nonempty]
    exact π.last_nil
  exact haux π.steps [] π.valid hlen (fun _ _ h => by cases h) (π.steps.length - 1) [] hlast_q

/-- Minimum refutation width of `cnf` in `Res(⊕)`. -/
noncomputable def minResXorWidth {n : Nat} (cnf : CNF n) : Nat :=
  sInf { k : Nat | ∃ π : DAGResXorProof cnf, π.width ≤ k }

/-- Every `DAGResXorProof cnf` has width at least `minResXorWidth cnf`. -/
theorem minResXorWidth_le {n : Nat} {cnf : CNF n} (π : DAGResXorProof cnf) :
    minResXorWidth cnf ≤ π.width :=
  Nat.sInf_le ⟨π, le_rfl⟩

/-- No width-`w` `Res(⊕)` derivation of `[]` exists below `minResXorWidth cnf`. -/
theorem not_derivableWidth_of_lt_minResXorWidth {n : Nat} {cnf : CNF n} {w : Nat}
    (hw : w < minResXorWidth cnf) :
    ¬ DerivableWidth (cnfToLinCNF cnf) w [] := by
  intro hder
  obtain ⟨t⟩ := hder
  obtain ⟨π, hπ⟩ := widthResXorTree_to_dagProof t
  exact absurd (minResXorWidth_le π) (Nat.not_le_of_gt (lt_of_le_of_lt hπ hw))

end WinningStrategyAndWidth

/-! ## Section 4: Syntactic Simulation of Semantic Weakening (`GOR '24` `Lem 4.4`) -/

section SyntacticWeakeningSimulation

private theorem getD_eq_getElem {α : Type*} (xs : List α) {i : Nat} (hi : i < xs.length) (d : α) :
    xs.getD i d = xs[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

private theorem getD_append_singleton {α : Type*} (base : List α) (x d : α) :
    (base ++ [x]).getD base.length d = x := by
  have hlt : base.length < (base ++ [x]).length := by simp
  rw [getD_eq_getElem (base ++ [x]) hlt d, List.getElem_append_right le_rfl]
  simp only [Nat.sub_self, List.getElem_singleton]

private theorem set_append_singleton {α : Type*} (base : List α) (x y : α) :
    (base ++ [x]).set base.length y = base ++ [y] := by
  induction base with
  | nil => rfl
  | cons a as ih =>
      dsimp only [List.cons_append, List.length_cons, List.set]
      rw [ih]

private theorem mem_eraseIdx_of_ne {α : Type*} :
    ∀ (xs : List α) (pos : Nat) {e x : α},
      xs[pos]? = some x → e ∈ xs → e ≠ x → e ∈ xs.eraseIdx pos
  | [], _, _, _, hq, _, _ => by cases hq
  | y :: ys, 0, e, x, hq, he, hne => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
      subst hq
      rcases List.mem_cons.mp he with rfl | hys
      · exact absurd rfl hne
      · exact hys
  | y :: ys, k + 1, e, x, hq, he, hne => by
      simp only [List.getElem?_cons_succ] at hq
      dsimp only [List.eraseIdx_cons_succ]
      rcases List.mem_cons.mp he with rfl | hys
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem y (mem_eraseIdx_of_ne ys k hq hys hne)

private theorem linLit_eval_zero_one_false {n : Nat} (a : F2Vec n) :
    (⟨f2Zero n, true⟩ : LinLit n).eval a = false := by
  dsimp only [LinLit.eval]
  rw [f2Dot_zero_left]
  rfl

private theorem linLit_eval_zero_zero_true {n : Nat} (a : F2Vec n) :
    (⟨f2Zero n, false⟩ : LinLit n).eval a = true := by
  dsimp only [LinLit.eval]
  rw [f2Dot_zero_left]
  rfl

private theorem linLit_eval_neg_add_of_false_true {n : Nat} {l₁ l₂ : LinLit n} {a : F2Vec n}
    (h1 : l₁.eval a = false) (h2 : l₂.eval a = true) :
    ((l₁.add l₂).neg).eval a = true := by
  dsimp only [LinLit.eval, LinLit.add, LinLit.neg] at h1 h2 ⊢
  rw [f2Dot_add_left]
  have h1' : f2Dot l₁.vec a = !l₁.rhs := by
    cases h : f2Dot l₁.vec a <;> cases hr : l₁.rhs <;> simp [h, hr] at h1 ⊢
  have h2' : f2Dot l₂.vec a = l₂.rhs := eq_of_beq h2
  rw [h1', h2']
  cases l₁.rhs <;> cases l₂.rhs <;> rfl

private theorem linLit_neg_add_eq {n : Nat} (l₁ l₂ : LinLit n) :
    (l₁.add l₂).neg = l₁.neg.add l₂ := by
  dsimp only [LinLit.add, LinLit.neg]
  refine linLit_ext (fun _ => rfl) ?_
  cases l₁.rhs <;> cases l₂.rhs <;> rfl

private theorem linLit_add_assoc {n : Nat} (a b c : LinLit n) :
    (a.add b).add c = a.add (b.add c) := by
  dsimp only [LinLit.add]
  exact linLit_ext (fun i => congrFun (f2Add_assoc a.vec b.vec c.vec) i)
    (Bool.xor_assoc a.rhs b.rhs c.rhs)

private theorem linLit_add_comm {n : Nat} (a b : LinLit n) :
    a.add b = b.add a := by
  dsimp only [LinLit.add]
  exact linLit_ext (fun i => by simp [f2Add, Bool.xor_comm]) (Bool.xor_comm a.rhs b.rhs)

private theorem linLit_neg_add_self {n : Nat} (e : LinLit n) :
    e.neg.add e = ⟨f2Zero n, true⟩ := by
  dsimp only [LinLit.neg, LinLit.add]
  refine linLit_ext (fun i => by simp [f2Add_self, f2Zero]) ?_
  cases e.rhs <;> rfl

private theorem linLit_true_zero_add_false {n : Nat} :
    (⟨f2Zero n, true⟩ : LinLit n).add ⟨f2Zero n, false⟩ = ⟨f2Zero n, true⟩ := by
  dsimp only [LinLit.add]
  exact linLit_ext (fun i => by simp [f2Add_zero_left]) rfl

/-- Update blackboard `cfg` either by appending `[C]` (`replace = false`) or replacing slot `idx`
in place (`replace = true`). -/
def writeClause {n : Nat} (cfg : List (LinClause n)) (idx : Nat) (replace : Bool)
    (C : LinClause n) : List (LinClause n) :=
  if replace then cfg.set idx C else cfg ++ [C]

/-- Syntactic blackboard parity resolution steps (`GOR '24` §4.1 / Itsykson–Sokolov Prop. 2.6):
axioms, `(0 = 0)` tautology introduction, syntactic literal weakening, `(0 = 1)` simplification,
equation addition, and linear resolution, with optional in-place slot update (`replace`). -/
inductive ResXorSynSpaceStep (n : Nat) where
  | axiomClause (C : Clause n)
  | taut0
  | synWeaken (idx : Nat) (d : LinLit n) (replace : Bool)
  | simplify (idx pos : Nat) (replace : Bool)
  | addLit (idx pos₁ pos₂ : Nat) (replace : Bool)
  | resolve (l : LinLit n) (iL iR : Nat) (C : LinClause n)
  | erase (keep : List Nat)
  deriving DecidableEq

/-- Next configuration produced by a syntactic `ResXorSynSpaceStep`. -/
def ResXorSynSpaceStep.next {n : Nat} (cfg : List (LinClause n)) :
    ResXorSynSpaceStep n → List (LinClause n)
  | .axiomClause C => cfg ++ [clauseToLinClause C]
  | .taut0 => cfg ++ [[⟨f2Zero n, false⟩]]
  | .synWeaken idx d rep => writeClause cfg idx rep (cfg.getD idx [] ++ [d])
  | .simplify idx pos rep => writeClause cfg idx rep ((cfg.getD idx []).eraseIdx pos)
  | .addLit idx pos₁ pos₂ rep =>
      let C₀ := cfg.getD idx []
      let l₁ := C₀.getD pos₁ ⟨f2Zero n, false⟩
      let l₂ := C₀.getD pos₂ ⟨f2Zero n, false⟩
      writeClause cfg idx rep (C₀.set pos₂ ((l₁.add l₂).neg))
  | .resolve _ _ _ C => cfg ++ [C]
  | .erase keep => keep.map (fun i => cfg.getD i [])

/-- Validity predicate for a single syntactic `ResXorSynSpaceStep`. -/
def ResXorSynSpaceStep.Valid {n : Nat} (cnf : CNF n) (cfg : List (LinClause n)) :
    ResXorSynSpaceStep n → Prop
  | .axiomClause C => C ∈ cnf
  | .taut0 => True
  | .synWeaken idx _ _ => idx < cfg.length
  | .simplify idx pos _ => ∃ C₀, cfg[idx]? = some C₀ ∧ C₀[pos]? = some ⟨f2Zero n, true⟩
  | .addLit idx pos₁ pos₂ _ =>
      ∃ C₀, cfg[idx]? = some C₀ ∧ pos₁ ≠ pos₂ ∧ pos₁ < C₀.length ∧ pos₂ < C₀.length
  | .resolve l iL iR C =>
      ∃ C₁ C₂, cfg[iL]? = some C₁ ∧ cfg[iR]? = some C₂ ∧
        l ∈ C₁ ∧ l.neg ∈ C₂ ∧
        (∀ e ∈ C₁, e = l ∨ e ∈ C) ∧ (∀ e ∈ C₂, e = l.neg ∨ e ∈ C)
  | .erase keep => keep.Nodup ∧ ∀ i ∈ keep, i < cfg.length

/-- Execute a sequence of syntactic `Res(⊕)` space steps from `cfg`. -/
def resXorSynSpaceRun {n : Nat} (cfg : List (LinClause n)) :
    List (ResXorSynSpaceStep n) → List (LinClause n)
  | [] => cfg
  | s :: ss => resXorSynSpaceRun (s.next cfg) ss

/-- Trace of all blackboard configurations visited along a syntactic `Res(⊕)` space proof. -/
def resXorSynSpaceTrace {n : Nat} (cfg : List (LinClause n)) :
    List (ResXorSynSpaceStep n) → List (List (LinClause n))
  | [] => [cfg]
  | s :: ss => cfg :: resXorSynSpaceTrace (s.next cfg) ss

/-- Sequential validity of a list of syntactic `Res(⊕)` space steps. -/
def resXorSynSpaceValid {n : Nat} (cnf : CNF n) :
    List (LinClause n) → List (ResXorSynSpaceStep n) → Prop
  | _, [] => True
  | cfg, s :: ss => s.Valid cnf cfg ∧ resXorSynSpaceValid cnf (s.next cfg) ss

/-- Maximum clause space attained along `resXorSynSpaceTrace cfg ss`. -/
def resXorSynTraceClauseSpace {n : Nat} (cfg : List (LinClause n))
    (ss : List (ResXorSynSpaceStep n)) : Nat :=
  (resXorSynSpaceTrace cfg ss).foldl (fun acc m => max acc (cfgResXorClauseSpace m)) 0

/-- Syntactic blackboard `Res(⊕)` refutation of `cnf` starting from `[]`. -/
structure ResXorSynSpaceProof {n : Nat} (cnf : CNF n) where
  steps : List (ResXorSynSpaceStep n)
  valid : resXorSynSpaceValid cnf [] steps
  derives_nil : [] ∈ resXorSynSpaceRun [] steps

/-- Clause space of a syntactic blackboard `Res(⊕)` refutation. -/
def resXorSynClauseSpace {n : Nat} {cnf : CNF n} (π : ResXorSynSpaceProof cnf) : Nat :=
  resXorSynTraceClauseSpace [] π.steps

/-- Concatenation law for `resXorSynSpaceRun`. -/
theorem resXorSynSpaceRun_append {n : Nat} (cfg : List (LinClause n))
    (s₁ s₂ : List (ResXorSynSpaceStep n)) :
    resXorSynSpaceRun cfg (s₁ ++ s₂) = resXorSynSpaceRun (resXorSynSpaceRun cfg s₁) s₂ := by
  induction s₁ generalizing cfg with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, resXorSynSpaceRun, ih]

/-- Concatenation law for `resXorSynSpaceValid`. -/
theorem resXorSynSpaceValid_append {n : Nat} (cnf : CNF n) (cfg : List (LinClause n))
    (s₁ s₂ : List (ResXorSynSpaceStep n)) :
    resXorSynSpaceValid cnf cfg (s₁ ++ s₂) ↔
      (resXorSynSpaceValid cnf cfg s₁ ∧ resXorSynSpaceValid cnf (resXorSynSpaceRun cfg s₁) s₂) := by
  induction s₁ generalizing cfg with
  | nil => simp [resXorSynSpaceValid, resXorSynSpaceRun]
  | cons s ss ih =>
      simp only [List.cons_append, resXorSynSpaceValid, resXorSynSpaceRun, ih, and_assoc]

/-- Trace membership decomposition for concatenated syntactic space steps. -/
theorem mem_resXorSynSpaceTrace_append {n : Nat} (cfg : List (LinClause n))
    (s₁ s₂ : List (ResXorSynSpaceStep n)) {m : List (LinClause n)}
    (hm : m ∈ resXorSynSpaceTrace cfg (s₁ ++ s₂)) :
    m ∈ resXorSynSpaceTrace cfg s₁ ∨
    m ∈ resXorSynSpaceTrace (resXorSynSpaceRun cfg s₁) s₂ := by
  induction s₁ generalizing cfg with
  | nil => exact Or.inr hm
  | cons s ss ih =>
      simp only [List.cons_append, resXorSynSpaceTrace, List.mem_cons] at hm ⊢
      rcases hm with rfl | hm'
      · exact Or.inl (Or.inl rfl)
      · rcases ih (s.next cfg) hm' with h1 | h2
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h2

/-- Every configuration in `resXorSynSpaceTrace [] π.steps` has clause space `≤ resXorSynClauseSpace π`. -/
theorem cfgResXorClauseSpace_le_resXorSynClauseSpace {n : Nat} {cnf : CNF n}
    (π : ResXorSynSpaceProof cnf) {m : List (LinClause n)}
    (hm : m ∈ resXorSynSpaceTrace [] π.steps) :
    cfgResXorClauseSpace m ≤ resXorSynClauseSpace π := by
  dsimp only [resXorSynClauseSpace, resXorSynTraceClauseSpace]
  have hmem : ∀ (xs : List (List (LinClause n))) (init : Nat),
      m ∈ xs → cfgResXorClauseSpace m ≤ xs.foldl (fun acc c => max acc (cfgResXorClauseSpace c)) init := by
    intro xs
    induction xs with
    | nil => intro _ h; cases h
    | cons x rs ih =>
        intro init hx
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hx with rfl | hrs
        · refine le_trans (le_max_right init _) ?_
          clear * -
          suffices hinit : ∀ (L : List (List (LinClause n))) (a : Nat),
              a ≤ L.foldl (fun acc c => max acc (cfgResXorClauseSpace c)) a from
            hinit rs _
          intro L
          induction L with
          | nil => intro _; exact le_rfl
          | cons y ys ihy =>
              intro a; simp only [List.foldl_cons]
              exact le_trans (le_max_left _ _) (ihy _)
        · exact ih (max init (cfgResXorClauseSpace x)) hrs
  exact hmem _ 0 hm

/-- Upper bound on `resXorSynTraceClauseSpace` from uniform per-configuration bounds. -/
theorem resXorSynTraceClauseSpace_le {n : Nat} (cfg : List (LinClause n))
    (ss : List (ResXorSynSpaceStep n)) (B : Nat)
    (h : ∀ m ∈ resXorSynSpaceTrace cfg ss, cfgResXorClauseSpace m ≤ B) :
    resXorSynTraceClauseSpace cfg ss ≤ B := by
  dsimp only [resXorSynTraceClauseSpace]
  have haux : ∀ (xs : List (List (LinClause n))) (init : Nat),
      init ≤ B → (∀ m ∈ xs, cfgResXorClauseSpace m ≤ B) →
      xs.foldl (fun acc m => max acc (cfgResXorClauseSpace m)) init ≤ B := by
    intro xs
    induction xs with
    | nil => intro init hi _; exact hi
    | cons x rs ih =>
        intro init hi hall
        simp only [List.foldl_cons]
        exact ih (max init (cfgResXorClauseSpace x))
          (max_le hi (hall x List.mem_cons_self))
          (fun m hm => hall m (List.mem_cons_of_mem _ hm))
  exact haux _ 0 (Nat.zero_le B) h

private theorem writeClause_mem {n : Nat} (cfg : List (LinClause n)) (idx : Nat) (rep : Bool)
    (newC C : LinClause n) (hC : C ∈ writeClause cfg idx rep newC) :
    C ∈ cfg ∨ C = newC := by
  dsimp only [writeClause] at hC
  cases rep <;> simp only [Bool.false_eq_true, ↓reduceIte] at hC
  · rcases List.mem_append.mp hC with h1 | h2
    · exact Or.inl h1
    · rcases List.mem_singleton.mp h2 with rfl; exact Or.inr rfl
  · obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hC
    rw [List.length_set] at hj
    by_cases hij : j = idx
    · subst hij
      rw [List.getElem_set_self] at hjeq
      exact Or.inr hjeq.symm
    · rw [List.getElem_set_ne (Ne.symm hij)] at hjeq
      exact Or.inl (hjeq ▸ List.getElem_mem hj)

/-- Soundness of a single syntactic `ResXorSynSpaceStep`. -/
theorem resXorSynSpaceStep_sound {n : Nat} {cnf : CNF n} {cfg : List (LinClause n)}
    {s : ResXorSynSpaceStep n} (hs : s.Valid cnf cfg) {a : F2Vec n}
    (ha : cnf.eval a = true) (hcfg : ∀ C ∈ cfg, C.eval a = true) :
    ∀ C ∈ s.next cfg, C.eval a = true := by
  intro C hC
  cases s with
  | axiomClause C₀ =>
      rcases List.mem_append.mp hC with h1 | h2
      · exact hcfg C h1
      · rcases List.mem_singleton.mp h2 with rfl
        rw [eval_clauseToLinClause]
        exact (CNF.eval_eq_true_iff cnf a).mp ha C₀ hs
  | taut0 =>
      rcases List.mem_append.mp hC with h1 | h2
      · exact hcfg C h1
      · rcases List.mem_singleton.mp h2 with rfl
        exact List.any_eq_true.mpr ⟨⟨f2Zero n, false⟩, List.mem_cons_self, linLit_eval_zero_zero_true a⟩
  | synWeaken idx d rep =>
      rcases writeClause_mem cfg idx rep _ C hC with h1 | rfl
      · exact hcfg C h1
      · rw [getD_eq_getElem cfg hs []]
        obtain ⟨e, he, hea⟩ := List.any_eq_true.mp (hcfg _ (List.getElem_mem hs))
        exact List.any_eq_true.mpr ⟨e, List.mem_append_left _ he, hea⟩
  | simplify idx pos rep =>
      rcases writeClause_mem cfg idx rep _ C hC with h1 | rfl
      · exact hcfg C h1
      · obtain ⟨C₀, hget, hpos0⟩ := hs
        have hlt : idx < cfg.length := by
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget; cases hget
        have hC0_eq : cfg[idx]'hlt = C₀ :=
          Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hget)
        rw [getD_eq_getElem cfg hlt [], hC0_eq]
        obtain ⟨e, he0, hea⟩ := List.any_eq_true.mp (hcfg C₀ (List.mem_of_getElem? hget))
        have hne : e ≠ ⟨f2Zero n, true⟩ := fun heq => by
          rw [heq, linLit_eval_zero_one_false] at hea; cases hea
        exact List.any_eq_true.mpr ⟨e, mem_eraseIdx_of_ne C₀ pos hpos0 he0 hne, hea⟩
  | addLit idx pos₁ pos₂ rep =>
      rcases writeClause_mem cfg idx rep _ C hC with h1 | rfl
      · exact hcfg C h1
      · obtain ⟨C₀, hget, hne, hp1, hp2⟩ := hs
        have hlt : idx < cfg.length := by
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget; cases hget
        have hC0_eq : cfg[idx]'hlt = C₀ :=
          Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hget)
        rw [getD_eq_getElem cfg hlt [], hC0_eq]
        have hC0_t := hcfg C₀ (List.mem_of_getElem? hget)
        obtain ⟨e, he0, hea⟩ := List.any_eq_true.mp hC0_t
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he0
        let l₁ := C₀.getD pos₁ ⟨f2Zero n, false⟩
        let l₂ := C₀.getD pos₂ ⟨f2Zero n, false⟩
        let C' : LinClause n := C₀.set pos₂ ((l₁.add l₂).neg)
        change C'.eval a = true
        have hl1_eq : l₁ = C₀[pos₁]'hp1 := getD_eq_getElem C₀ hp1 _
        have hl2_eq : l₂ = C₀[pos₂]'hp2 := getD_eq_getElem C₀ hp2 _
        by_cases hj2 : j = pos₂
        · subst hj2
          cases hl1v : l₁.eval a with
          | true =>
              refine List.any_eq_true.mpr ⟨l₁, ?_, hl1v⟩
              have hget1 : C'[pos₁]'(by simp [C', hp1]) = C₀[pos₁]'hp1 :=
                List.getElem_set_ne (Ne.symm hne) (by simp [hp1])
              rw [hl1_eq, ← hget1]
              exact List.getElem_mem (by simp [C', hp1])
          | false =>
              have hnew_t : ((l₁.add l₂).neg).eval a = true :=
                linLit_eval_neg_add_of_false_true hl1v (hl2_eq ▸ hea)
              refine List.any_eq_true.mpr ⟨(l₁.add l₂).neg, ?_, hnew_t⟩
              have hget2 : C'[j]'(by simp [C', hp2]) = (l₁.add l₂).neg :=
                List.getElem_set_self (by simp [hp2])
              rw [← hget2]
              exact List.getElem_mem (by simp [C', hp2])
        · refine List.any_eq_true.mpr ⟨C₀[j]'hj, ?_, hea⟩
          have hgetj : C'[j]'(by simp [C', hj]) = C₀[j]'hj :=
            List.getElem_set_ne (Ne.symm hj2) (by simp [hj])
          rw [← hgetj]
          exact List.getElem_mem (by simp [C', hj])
  | resolve l iL iR C₀ =>
      rcases List.mem_append.mp hC with h1 | h2
      · exact hcfg C h1
      · rcases List.mem_singleton.mp h2 with rfl
        obtain ⟨C₁, C₂, hL, hR, _, _, h1, h2⟩ := hs
        have hC1 := hcfg C₁ (List.mem_of_getElem? hL)
        have hC2 := hcfg C₂ (List.mem_of_getElem? hR)
        cases hl : l.eval a with
        | false =>
            obtain ⟨e, he1, hea⟩ := List.any_eq_true.mp hC1
            rcases h1 e he1 with rfl | heC
            · rw [hl] at hea; cases hea
            · exact List.any_eq_true.mpr ⟨e, heC, hea⟩
        | true =>
            obtain ⟨e, he2, hea⟩ := List.any_eq_true.mp hC2
            rcases h2 e he2 with rfl | heC
            · rw [LinLit.eval_neg, hl] at hea; cases hea
            · exact List.any_eq_true.mpr ⟨e, heC, hea⟩
  | erase keep =>
      dsimp only [ResXorSynSpaceStep.next] at hC
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hC
      have hlt : i < cfg.length := hs.2 i hi
      rw [getD_eq_getElem cfg hlt []]
      exact hcfg _ (List.getElem_mem hlt)

/-- Soundness of syntactic blackboard `Res(⊕)` (`ResXorSynSpaceProof`). -/
theorem resXorSynSpace_sound {n : Nat} {cnf : CNF n} (π : ResXorSynSpaceProof cnf) :
    cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
      exfalso
      have hrun : ∀ (cfg : List (LinClause n)) (ss : List (ResXorSynSpaceStep n)),
          resXorSynSpaceValid cnf cfg ss →
          (∀ C ∈ cfg, C.eval a = true) →
          ∀ C ∈ resXorSynSpaceRun cfg ss, C.eval a = true := by
        intro cfg ss
        induction ss generalizing cfg with
        | nil => intro _ hcfg C hC; exact hcfg C hC
        | cons s ss ih =>
            intro ⟨hs, hrest⟩ hcfg C hC
            exact ih (s.next cfg) hrest (resXorSynSpaceStep_sound hs ha hcfg) C hC
      have hnil := hrun [] π.steps π.valid (fun _ h => by cases h) [] π.derives_nil
      cases hnil

private def simAppendLitList {n : Nat} (base : List (LinClause n)) (L : List (LinLit n)) :
    List (ResXorSynSpaceStep n) :=
  L.map fun d => .synWeaken base.length d true

private theorem simAppendLitList_spec {n : Nat} (cnf : CNF n) (base : List (LinClause n)) :
    ∀ (L init : List (LinLit n)),
      resXorSynSpaceValid cnf (base ++ [init]) (simAppendLitList base L) ∧
      resXorSynSpaceRun (base ++ [init]) (simAppendLitList base L) = base ++ [init ++ L] ∧
      ∀ m ∈ resXorSynSpaceTrace (base ++ [init]) (simAppendLitList base L),
        cfgResXorClauseSpace m ≤ cfgResXorClauseSpace base + 1
  | [], init => by
      refine ⟨trivial, by simp [simAppendLitList, resXorSynSpaceRun], fun m hm => ?_⟩
      rcases List.mem_singleton.mp hm with rfl
      exact cfgResXorClauseSpace_append_singleton_le base init
  | d :: ds, init => by
      have ih := simAppendLitList_spec cnf base ds (init ++ [d])
      have hsValid : (ResXorSynSpaceStep.synWeaken base.length d true).Valid cnf (base ++ [init]) := by
        simp [ResXorSynSpaceStep.Valid]
      have hsNext : (ResXorSynSpaceStep.synWeaken base.length d true).next (base ++ [init]) =
          base ++ [init ++ [d]] := by
        dsimp only [ResXorSynSpaceStep.next, writeClause]
        simp only [↓reduceIte]
        rw [getD_append_singleton, set_append_singleton]
      refine ⟨⟨hsValid, hsNext ▸ ih.1⟩, ?_, ?_⟩
      · simp only [simAppendLitList, List.map_cons, resXorSynSpaceRun, hsNext]
        have heq : (init ++ [d]) ++ ds = init ++ (d :: ds) := by simp
        rw [← heq]
        exact ih.2.1
      · intro m hm
        simp only [simAppendLitList, List.map_cons, resXorSynSpaceTrace, hsNext, List.mem_cons] at hm
        rcases hm with rfl | hm'
        · exact cfgResXorClauseSpace_append_singleton_le base init
        · exact ih.2.2 m hm'

private noncomputable def simFoldAddSteps {n : Nat} (base : List (LinClause n))
    (fixed : List (LinLit n)) : List (LinLit n) → List (ResXorSynSpaceStep n)
  | [] => []
  | d :: ds =>
      let pos :=
        if h : d ∈ fixed then (List.mem_iff_getElem.mp h).choose else 0
      ResXorSynSpaceStep.addLit base.length (pos + 1) 0 true :: simFoldAddSteps base fixed ds

private theorem simFoldAddSteps_spec {n : Nat} (cnf : CNF n) (base : List (LinClause n))
    (fixed : List (LinLit n)) :
    ∀ (S : List (LinLit n)) (acc : LinLit n),
      (∀ d ∈ S, d ∈ fixed) →
      resXorSynSpaceValid cnf (base ++ [acc :: fixed]) (simFoldAddSteps base fixed S) ∧
      resXorSynSpaceRun (base ++ [acc :: fixed]) (simFoldAddSteps base fixed S) =
        base ++ [((linNegSum S).add acc) :: fixed] ∧
      ∀ m ∈ resXorSynSpaceTrace (base ++ [acc :: fixed]) (simFoldAddSteps base fixed S),
        cfgResXorClauseSpace m ≤ cfgResXorClauseSpace base + 1
  | [], acc => fun _ => by
      have heq : (linNegSum ([] : List (LinLit n))).add acc = acc := by
        dsimp only [linNegSum, LinLit.add]
        exact linLit_ext (fun i => by simp [f2Add_zero_left]) (by simp)
      refine ⟨trivial, by simp [simFoldAddSteps, resXorSynSpaceRun, heq], fun m hm => ?_⟩
      rcases List.mem_singleton.mp hm with rfl
      exact cfgResXorClauseSpace_append_singleton_le base (acc :: fixed)
  | d :: ds, acc => fun hsub => by
      have hd : d ∈ fixed := hsub d List.mem_cons_self
      let hmem := List.mem_iff_getElem.mp hd
      let pos := hmem.choose
      have hpos_lt : pos < fixed.length := hmem.choose_spec.1
      have hpos_eq : fixed[pos]'hpos_lt = d := hmem.choose_spec.2
      let step : ResXorSynSpaceStep n := .addLit base.length (pos + 1) 0 true
      have hsEq : (if h : d ∈ fixed then (List.mem_iff_getElem.mp h).choose else 0) = pos := by
        simp [hd, pos]
      have hsValid : step.Valid cnf (base ++ [acc :: fixed]) := by
        refine ⟨acc :: fixed, ?_, Nat.succ_ne_zero pos, ?_, ?_⟩
        · simp
        · simp [hpos_lt]
        · simp
      have hsNext : step.next (base ++ [acc :: fixed]) = base ++ [(d.neg.add acc) :: fixed] := by
        dsimp only [step, ResXorSynSpaceStep.next, writeClause]
        simp only [↓reduceIte]
        rw [getD_append_singleton, set_append_singleton]
        congr 1; congr 1
        have hl1 : (acc :: fixed).getD (pos + 1) ⟨f2Zero n, false⟩ = d := by
          rw [getD_eq_getElem (acc :: fixed) (by simp [hpos_lt])]
          simpa using hpos_eq
        have hl2 : (acc :: fixed).getD 0 ⟨f2Zero n, false⟩ = acc := rfl
        rw [hl1, hl2, linLit_neg_add_eq]
        rfl
      have ih := simFoldAddSteps_spec cnf base fixed ds (d.neg.add acc)
        (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
      have hsumEq : (linNegSum ds).add (d.neg.add acc) = (linNegSum (d :: ds)).add acc := by
        dsimp only [linNegSum]
        rw [← linLit_add_assoc, linLit_add_comm (linNegSum ds) d.neg, linLit_add_assoc]
      refine ⟨?_, ?_, ?_⟩
      · simp only [simFoldAddSteps, hsEq, resXorSynSpaceValid]
        refine ⟨hsValid, ?_⟩
        change resXorSynSpaceValid cnf (step.next (base ++ [acc :: fixed]))
          (simFoldAddSteps base fixed ds)
        rw [hsNext]; exact ih.1
      · simp only [simFoldAddSteps, hsEq, resXorSynSpaceRun]
        change resXorSynSpaceRun (step.next (base ++ [acc :: fixed]))
          (simFoldAddSteps base fixed ds) = _
        rw [hsNext, ih.2.1, hsumEq]
      · intro m hm
        simp only [simFoldAddSteps, hsEq, resXorSynSpaceTrace, List.mem_cons] at hm
        rcases hm with rfl | hm'
        · exact cfgResXorClauseSpace_append_singleton_le base (acc :: fixed)
        · change m ∈ resXorSynSpaceTrace (step.next (base ++ [acc :: fixed]))
            (simFoldAddSteps base fixed ds) at hm'
          rw [hsNext] at hm'
          exact ih.2.2 m hm'

open Classical in
private noncomputable def simWeakenSteps {n : Nat} (base : List (LinClause n)) (C : LinClause n) :
    List (LinLit n) → List (ResXorSynSpaceStep n)
  | [] => []
  | e :: tail =>
      let S :=
        if h : ∃ S : LinClause n, (∀ d ∈ S, d ∈ C) ∧ linNegSum S = e.neg then h.choose else []
      simFoldAddSteps base (tail ++ C) S ++
      [.simplify base.length 0 true] ++
      simWeakenSteps base C tail

private theorem simWeakenSteps_spec {n : Nat} (cnf : CNF n) (base : List (LinClause n))
    (C : LinClause n) :
    ∀ (rem : List (LinLit n)),
      (∀ e ∈ rem, ∃ S : LinClause n, (∀ d ∈ S, d ∈ C) ∧ linNegSum S = e.neg) →
      resXorSynSpaceValid cnf (base ++ [rem ++ C]) (simWeakenSteps base C rem) ∧
      resXorSynSpaceRun (base ++ [rem ++ C]) (simWeakenSteps base C rem) = base ++ [C] ∧
      ∀ m ∈ resXorSynSpaceTrace (base ++ [rem ++ C]) (simWeakenSteps base C rem),
        cfgResXorClauseSpace m ≤ cfgResXorClauseSpace base + 1
  | [], _ => by
      refine ⟨trivial, by simp [simWeakenSteps, resXorSynSpaceRun], fun m hm => ?_⟩
      rcases List.mem_singleton.mp hm with rfl
      exact cfgResXorClauseSpace_append_singleton_le base C
  | e :: tail, hW => by
      classical
      have he : ∃ S : LinClause n, (∀ d ∈ S, d ∈ C) ∧ linNegSum S = e.neg :=
        hW e List.mem_cons_self
      let S := he.choose
      have hS := he.choose_spec
      have hSeq : (if h : ∃ S : LinClause n, (∀ d ∈ S, d ∈ C) ∧ linNegSum S = e.neg then
          h.choose else []) = S := by
        dsimp only [S]; split_ifs; rfl
      let p1 := simFoldAddSteps base (tail ++ C) S
      let p2 : List (ResXorSynSpaceStep n) := [.simplify base.length 0 true]
      let p3 := simWeakenSteps base C tail
      have hp1 := simFoldAddSteps_spec cnf base (tail ++ C) S e
        (fun d hd => List.mem_append_right _ (hS.1 d hd))
      have hrun1 : resXorSynSpaceRun (base ++ [e :: (tail ++ C)]) p1 =
          base ++ [⟨f2Zero n, true⟩ :: (tail ++ C)] := by
        rw [hp1.2.1, hS.2, linLit_neg_add_self]
      have hp2_val : (ResXorSynSpaceStep.simplify base.length 0 true).Valid cnf
          (base ++ [⟨f2Zero n, true⟩ :: (tail ++ C)]) :=
        ⟨⟨f2Zero n, true⟩ :: (tail ++ C), by simp, rfl⟩
      have hp2_next : (ResXorSynSpaceStep.simplify base.length 0 true).next
          (base ++ [⟨f2Zero n, true⟩ :: (tail ++ C)]) = base ++ [tail ++ C] := by
        dsimp only [ResXorSynSpaceStep.next, writeClause]
        simp only [↓reduceIte]
        rw [getD_append_singleton, set_append_singleton]
        rfl
      have hp3 := simWeakenSteps_spec cnf base C tail
        (fun x hx => hW x (List.mem_cons_of_mem _ hx))
      have h12_val : resXorSynSpaceValid cnf (base ++ [e :: (tail ++ C)]) (p1 ++ p2) := by
        rw [resXorSynSpaceValid_append]
        exact ⟨hp1.1, by rw [hrun1]; exact ⟨hp2_val, trivial⟩⟩
      have h12_run : resXorSynSpaceRun (base ++ [e :: (tail ++ C)]) (p1 ++ p2) =
          base ++ [tail ++ C] := by
        rw [resXorSynSpaceRun_append, hrun1]
        dsimp only [p2, resXorSynSpaceRun]
        rw [hp2_next]
      have h12_tr : ∀ m ∈ resXorSynSpaceTrace (base ++ [e :: (tail ++ C)]) (p1 ++ p2),
          cfgResXorClauseSpace m ≤ cfgResXorClauseSpace base + 1 := by
        intro m hm
        rcases mem_resXorSynSpaceTrace_append _ p1 p2 hm with h1 | h2
        · exact hp1.2.2 m h1
        · rw [hrun1] at h2
          simp only [p2, resXorSynSpaceTrace, hp2_next, List.mem_cons] at h2
          rcases h2 with rfl | rfl | hbad
          · exact cfgResXorClauseSpace_append_singleton_le base _
          · exact cfgResXorClauseSpace_append_singleton_le base _
          · cases hbad
      refine ⟨?_, ?_, ?_⟩
      · simp only [simWeakenSteps, hSeq]
        change resXorSynSpaceValid cnf (base ++ [e :: (tail ++ C)]) ((p1 ++ p2) ++ p3)
        rw [resXorSynSpaceValid_append]
        exact ⟨h12_val, by rw [h12_run]; exact hp3.1⟩
      · simp only [simWeakenSteps, hSeq]
        change resXorSynSpaceRun (base ++ [e :: (tail ++ C)]) ((p1 ++ p2) ++ p3) = base ++ [C]
        rw [resXorSynSpaceRun_append, h12_run]
        exact hp3.2.1
      · intro m hm
        simp only [simWeakenSteps, hSeq] at hm
        change m ∈ resXorSynSpaceTrace (base ++ [e :: (tail ++ C)]) ((p1 ++ p2) ++ p3) at hm
        rcases mem_resXorSynSpaceTrace_append _ (p1 ++ p2) p3 hm with h12 | h3
        · exact h12_tr m h12
        · rw [h12_run] at h3
          exact hp3.2.2 m h3

private noncomputable def simTautSteps {n : Nat} (base : List (LinClause n)) (C : LinClause n)
    (htaut : ∀ a : F2Vec n, C.eval a = true) : List (ResXorSynSpaceStep n) :=
  let S := (f2_unsat_subset_cert C htaut).choose
  [.taut0] ++ simAppendLitList base C ++ simFoldAddSteps base C S ++
    [.simplify base.length 0 true]

private theorem simTautSteps_spec {n : Nat} (cnf : CNF n) (base : List (LinClause n)) (C : LinClause n)
    (htaut : ∀ a : F2Vec n, C.eval a = true) :
    resXorSynSpaceValid cnf base (simTautSteps base C htaut) ∧
    resXorSynSpaceRun base (simTautSteps base C htaut) = base ++ [C] ∧
    ∀ m ∈ resXorSynSpaceTrace base (simTautSteps base C htaut),
      cfgResXorClauseSpace m ≤ cfgResXorClauseSpace base + 1 := by
  let S := (f2_unsat_subset_cert C htaut).choose
  have hS : isLinTautCert C S = true := (f2_unsat_subset_cert C htaut).choose_spec
  have hS_sub : ∀ d ∈ S, d ∈ C := fun d hd => by
    dsimp only [isLinTautCert] at hS
    exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hS).1 d hd)
  have hS_sum : linNegSum S = ⟨f2Zero n, true⟩ := by
    dsimp only [isLinTautCert] at hS
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp hS).2
  let p0 : List (ResXorSynSpaceStep n) := [.taut0]
  let p1 := simAppendLitList base C
  let p2 := simFoldAddSteps base C S
  let p3 : List (ResXorSynSpaceStep n) := [.simplify base.length 0 true]
  have hp0_run : resXorSynSpaceRun base p0 = base ++ [[⟨f2Zero n, false⟩]] := rfl
  have hp1 := simAppendLitList_spec cnf base C [⟨f2Zero n, false⟩]
  have hp2 := simFoldAddSteps_spec cnf base C S ⟨f2Zero n, false⟩ hS_sub
  have hp2_run : resXorSynSpaceRun (base ++ [⟨f2Zero n, false⟩ :: C]) p2 =
      base ++ [⟨f2Zero n, true⟩ :: C] := by
    rw [hp2.2.1, hS_sum, linLit_true_zero_add_false]
  have hp3_val : (ResXorSynSpaceStep.simplify base.length 0 true).Valid cnf
      (base ++ [⟨f2Zero n, true⟩ :: C]) :=
    ⟨⟨f2Zero n, true⟩ :: C, by simp, rfl⟩
  have hp3_next : (ResXorSynSpaceStep.simplify base.length 0 true).next
      (base ++ [⟨f2Zero n, true⟩ :: C]) = base ++ [C] := by
    dsimp only [ResXorSynSpaceStep.next, writeClause]
    simp only [↓reduceIte]
    rw [getD_append_singleton, set_append_singleton]
    rfl
  have h01_val : resXorSynSpaceValid cnf base (p0 ++ p1) := by
    rw [resXorSynSpaceValid_append]
    exact ⟨⟨trivial, trivial⟩, hp0_run ▸ hp1.1⟩
  have h01_run : resXorSynSpaceRun base (p0 ++ p1) = base ++ [⟨f2Zero n, false⟩ :: C] := by
    rw [resXorSynSpaceRun_append, hp0_run, hp1.2.1]; rfl
  have h01_tr : ∀ m ∈ resXorSynSpaceTrace base (p0 ++ p1),
      cfgResXorClauseSpace m ≤ cfgResXorClauseSpace base + 1 := by
    intro m hm
    rcases mem_resXorSynSpaceTrace_append _ p0 p1 hm with h0 | h1
    · simp only [p0, resXorSynSpaceTrace, ResXorSynSpaceStep.next, List.mem_cons] at h0
      rcases h0 with rfl | rfl | hbad
      · exact Nat.le_succ _
      · exact cfgResXorClauseSpace_append_singleton_le base _
      · cases hbad
    · rw [hp0_run] at h1
      exact hp1.2.2 m h1
  have h012_val : resXorSynSpaceValid cnf base (p0 ++ p1 ++ p2) := by
    rw [resXorSynSpaceValid_append]
    exact ⟨h01_val, h01_run ▸ hp2.1⟩
  have h012_run : resXorSynSpaceRun base (p0 ++ p1 ++ p2) = base ++ [⟨f2Zero n, true⟩ :: C] := by
    rw [resXorSynSpaceRun_append, h01_run, hp2_run]
  have h012_tr : ∀ m ∈ resXorSynSpaceTrace base (p0 ++ p1 ++ p2),
      cfgResXorClauseSpace m ≤ cfgResXorClauseSpace base + 1 := by
    intro m hm
    rcases mem_resXorSynSpaceTrace_append _ (p0 ++ p1) p2 hm with h01 | h2
    · exact h01_tr m h01
    · rw [h01_run] at h2
      exact hp2.2.2 m h2
  refine ⟨?_, ?_, ?_⟩
  · change resXorSynSpaceValid cnf base ((p0 ++ p1 ++ p2) ++ p3)
    rw [resXorSynSpaceValid_append]
    exact ⟨h012_val, by rw [h012_run]; exact ⟨hp3_val, trivial⟩⟩
  · change resXorSynSpaceRun base ((p0 ++ p1 ++ p2) ++ p3) = base ++ [C]
    rw [resXorSynSpaceRun_append, h012_run]
    dsimp only [p3, resXorSynSpaceRun]
    exact hp3_next
  · intro m hm
    change m ∈ resXorSynSpaceTrace base ((p0 ++ p1 ++ p2) ++ p3) at hm
    rcases mem_resXorSynSpaceTrace_append _ (p0 ++ p1 ++ p2) p3 hm with h012 | h3
    · exact h012_tr m h012
    · rw [h012_run] at h3
      simp only [p3, resXorSynSpaceTrace, hp3_next, List.mem_cons] at h3
      rcases h3 with rfl | rfl | hbad
      · exact cfgResXorClauseSpace_append_singleton_le base _
      · exact cfgResXorClauseSpace_append_singleton_le base _
      · cases hbad

private def simSimplifyRepeat {n : Nat} (base : List (LinClause n)) :
    Nat → List (ResXorSynSpaceStep n)
  | 0 => []
  | k + 1 => .simplify base.length 0 true :: simSimplifyRepeat base k

private theorem simSimplifyRepeat_spec {n : Nat} (cnf : CNF n) (base : List (LinClause n)) :
    ∀ (L : List (LinLit n)),
      (∀ x ∈ L, x = ⟨f2Zero n, true⟩) →
      resXorSynSpaceValid cnf (base ++ [L]) (simSimplifyRepeat base L.length) ∧
      resXorSynSpaceRun (base ++ [L]) (simSimplifyRepeat base L.length) = base ++ [[]] ∧
      ∀ m ∈ resXorSynSpaceTrace (base ++ [L]) (simSimplifyRepeat base L.length),
        cfgResXorClauseSpace m ≤ cfgResXorClauseSpace base + 1
  | [], _ => by
      refine ⟨trivial, rfl, fun m hm => ?_⟩
      rcases List.mem_singleton.mp hm with rfl
      exact cfgResXorClauseSpace_append_singleton_le base []
  | x :: xs, hx => by
      have hx0 : x = ⟨f2Zero n, true⟩ := hx x List.mem_cons_self
      have hxs : ∀ y ∈ xs, y = ⟨f2Zero n, true⟩ := fun y hy => hx y (List.mem_cons_of_mem _ hy)
      have ih := simSimplifyRepeat_spec cnf base xs hxs
      have hsValid : (ResXorSynSpaceStep.simplify base.length 0 true).Valid cnf (base ++ [x :: xs]) := by
        refine ⟨x :: xs, by simp, ?_⟩
        simp [hx0]
      have hsNext : (ResXorSynSpaceStep.simplify base.length 0 true).next (base ++ [x :: xs]) =
          base ++ [xs] := by
        dsimp only [ResXorSynSpaceStep.next, writeClause]
        simp only [↓reduceIte]
        rw [getD_append_singleton, set_append_singleton]
        rfl
      refine ⟨⟨hsValid, ?_⟩, ?_, ?_⟩
      · simpa [simSimplifyRepeat, hsNext] using ih.1
      · simpa [simSimplifyRepeat, resXorSynSpaceRun, hsNext] using ih.2.1
      · intro m hm
        simp only [List.length_cons, simSimplifyRepeat, resXorSynSpaceTrace, hsNext,
          List.mem_cons] at hm
        rcases hm with rfl | hm'
        · exact cfgResXorClauseSpace_append_singleton_le base _
        · exact ih.2.2 m hm'

private noncomputable def simWeakenNonTautSteps {n : Nat} (cfg : List (LinClause n))
    (idx : Nat) (C₀ C : LinClause n) : List (ResXorSynSpaceStep n) :=
  match C with
  | d₀ :: ds =>
      [.synWeaken idx d₀ false] ++ simAppendLitList cfg ds ++ simWeakenSteps cfg (d₀ :: ds) C₀
  | [] =>
      match C₀ with
      | [] => [.synWeaken idx ⟨f2Zero n, true⟩ false, .simplify cfg.length 0 true]
      | _ :: rest => [.simplify idx 0 false] ++ simSimplifyRepeat cfg rest.length

private theorem simWeakenNonTautSteps_spec {n : Nat} (cnf : CNF n) (cfg : List (LinClause n))
    (idx : Nat) (C₀ C : LinClause n)
    (hlt : idx < cfg.length) (hget : cfg[idx]? = some C₀)
    (hW : ∀ e ∈ C₀, ∃ S : LinClause n, (∀ d ∈ S, d ∈ C) ∧ linNegSum S = e.neg) :
    resXorSynSpaceValid cnf cfg (simWeakenNonTautSteps cfg idx C₀ C) ∧
    resXorSynSpaceRun cfg (simWeakenNonTautSteps cfg idx C₀ C) = cfg ++ [C] ∧
    ∀ m ∈ resXorSynSpaceTrace cfg (simWeakenNonTautSteps cfg idx C₀ C),
      cfgResXorClauseSpace m ≤ cfgResXorClauseSpace cfg + 1 := by
  have hC0_eq : cfg[idx]'hlt = C₀ :=
    Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hget)
  cases C with
  | cons d₀ ds =>
      have hp0_val : (ResXorSynSpaceStep.synWeaken idx d₀ false).Valid cnf cfg := hlt
      have hp0_next : (ResXorSynSpaceStep.synWeaken idx d₀ false).next cfg =
          cfg ++ [C₀ ++ [d₀]] := by
        dsimp only [ResXorSynSpaceStep.next, writeClause]
        rw [getD_eq_getElem cfg hlt [], hC0_eq]; rfl
      have hp1 := simAppendLitList_spec cnf cfg ds (C₀ ++ [d₀])
      have hp2 := simWeakenSteps_spec cnf cfg (d₀ :: ds) C₀ hW
      let q0 : List (ResXorSynSpaceStep n) := [.synWeaken idx d₀ false]
      let q1 := simAppendLitList cfg ds
      let q2 := simWeakenSteps cfg (d₀ :: ds) C₀
      have h01_val : resXorSynSpaceValid cnf cfg (q0 ++ q1) := by
        rw [resXorSynSpaceValid_append]
        exact ⟨⟨hp0_val, trivial⟩, by
          change resXorSynSpaceValid cnf ((ResXorSynSpaceStep.synWeaken idx d₀ false).next cfg) q1
          rw [hp0_next]; exact hp1.1⟩
      have h01_run : resXorSynSpaceRun cfg (q0 ++ q1) = cfg ++ [C₀ ++ (d₀ :: ds)] := by
        rw [resXorSynSpaceRun_append]
        change resXorSynSpaceRun ((ResXorSynSpaceStep.synWeaken idx d₀ false).next cfg) q1 = _
        rw [hp0_next, hp1.2.1]
        congr 1; simp
      have h01_tr : ∀ m ∈ resXorSynSpaceTrace cfg (q0 ++ q1),
          cfgResXorClauseSpace m ≤ cfgResXorClauseSpace cfg + 1 := by
        intro m hm
        rcases mem_resXorSynSpaceTrace_append _ q0 q1 hm with h0 | h1
        · simp only [q0, resXorSynSpaceTrace, hp0_next, List.mem_cons] at h0
          rcases h0 with rfl | rfl | hbad
          · exact Nat.le_succ _
          · exact cfgResXorClauseSpace_append_singleton_le cfg _
          · cases hbad
        · change m ∈ resXorSynSpaceTrace ((ResXorSynSpaceStep.synWeaken idx d₀ false).next cfg) q1 at h1
          rw [hp0_next] at h1
          exact hp1.2.2 m h1
      refine ⟨?_, ?_, ?_⟩
      · change resXorSynSpaceValid cnf cfg ((q0 ++ q1) ++ q2)
        rw [resXorSynSpaceValid_append]
        exact ⟨h01_val, by rw [h01_run]; exact hp2.1⟩
      · change resXorSynSpaceRun cfg ((q0 ++ q1) ++ q2) = cfg ++ [d₀ :: ds]
        rw [resXorSynSpaceRun_append, h01_run]
        exact hp2.2.1
      · intro m hm
        change m ∈ resXorSynSpaceTrace cfg ((q0 ++ q1) ++ q2) at hm
        rcases mem_resXorSynSpaceTrace_append _ (q0 ++ q1) q2 hm with h01 | h2
        · exact h01_tr m h01
        · rw [h01_run] at h2
          exact hp2.2.2 m h2
  | nil =>
      have hC0_zero : ∀ e ∈ C₀, e = ⟨f2Zero n, true⟩ := fun e he => by
        obtain ⟨S, hSub, hSum⟩ := hW e he
        have hSnil : S = [] := by
          cases S with
          | nil => rfl
          | cons d _ => cases (hSub d List.mem_cons_self)
        subst hSnil
        have heneg : e.neg = ⟨f2Zero n, false⟩ := hSum.symm
        exact by rw [← LinLit.neg_neg e, heneg]; rfl
      cases hC0 : C₀ with
      | nil =>
          have hn1 : (ResXorSynSpaceStep.synWeaken idx ⟨f2Zero n, true⟩ false).next cfg =
              cfg ++ [[⟨f2Zero n, true⟩]] := by
            dsimp only [ResXorSynSpaceStep.next, writeClause]
            rw [getD_eq_getElem cfg hlt [], hC0_eq, hC0]; rfl
          have hn2 : (ResXorSynSpaceStep.simplify cfg.length 0 true).next
              (cfg ++ [[⟨f2Zero n, true⟩]]) = cfg ++ [[]] := by
            dsimp only [ResXorSynSpaceStep.next, writeClause]
            simp only [↓reduceIte]
            rw [getD_append_singleton, set_append_singleton]; rfl
          refine ⟨⟨hlt, ?_, trivial⟩, ?_, ?_⟩
          · rw [hn1]; exact ⟨[⟨f2Zero n, true⟩], by simp, rfl⟩
          · dsimp only [simWeakenNonTautSteps, resXorSynSpaceRun]
            rw [hn1, hn2]
          · intro m hm
            dsimp only [simWeakenNonTautSteps] at hm
            simp only [resXorSynSpaceTrace, hn1, hn2, List.mem_cons] at hm
            rcases hm with rfl | rfl | rfl | hbad
            · exact Nat.le_succ _
            · exact cfgResXorClauseSpace_append_singleton_le cfg _
            · exact cfgResXorClauseSpace_append_singleton_le cfg _
            · cases hbad
      | cons e0 rest =>
          have he0 : e0 = ⟨f2Zero n, true⟩ := hC0_zero e0 (hC0 ▸ List.mem_cons_self)
          have hrest0 : ∀ y ∈ rest, y = ⟨f2Zero n, true⟩ := fun y hy =>
            hC0_zero y (hC0 ▸ List.mem_cons_of_mem _ hy)
          have hv0 : (ResXorSynSpaceStep.simplify idx 0 false).Valid cnf cfg :=
            ⟨C₀, hget, by simp [hC0, he0]⟩
          have hn0 : (ResXorSynSpaceStep.simplify idx 0 false).next cfg = cfg ++ [rest] := by
            dsimp only [ResXorSynSpaceStep.next, writeClause]
            rw [getD_eq_getElem cfg hlt [], hC0_eq, hC0]; rfl
          have hrep := simSimplifyRepeat_spec cnf cfg rest hrest0
          let q0 : List (ResXorSynSpaceStep n) := [.simplify idx 0 false]
          let q1 := simSimplifyRepeat cfg rest.length
          refine ⟨?_, ?_, ?_⟩
          · change resXorSynSpaceValid cnf cfg (q0 ++ q1)
            rw [resXorSynSpaceValid_append]
            exact ⟨⟨hv0, trivial⟩, by
              change resXorSynSpaceValid cnf ((ResXorSynSpaceStep.simplify idx 0 false).next cfg) q1
              rw [hn0]; exact hrep.1⟩
          · change resXorSynSpaceRun cfg (q0 ++ q1) = cfg ++ [[]]
            rw [resXorSynSpaceRun_append]
            change resXorSynSpaceRun ((ResXorSynSpaceStep.simplify idx 0 false).next cfg) q1 = _
            rw [hn0, hrep.2.1]
          · intro m hm
            change m ∈ resXorSynSpaceTrace cfg (q0 ++ q1) at hm
            rcases mem_resXorSynSpaceTrace_append _ q0 q1 hm with h0 | h1
            · simp only [q0, resXorSynSpaceTrace, hn0, List.mem_cons] at h0
              rcases h0 with rfl | rfl | hbad
              · exact Nat.le_succ _
              · exact cfgResXorClauseSpace_append_singleton_le cfg _
              · cases hbad
            · change m ∈ resXorSynSpaceTrace ((ResXorSynSpaceStep.simplify idx 0 false).next cfg) q1 at h1
              rw [hn0] at h1
              exact hrep.2.2 m h1

open Classical in
private noncomputable def simSemStep {n : Nat} (cfg : List (LinClause n)) :
    ResXorSemSpaceStep n → List (ResXorSynSpaceStep n)
  | .axiomClause C => [.axiomClause C]
  | .taut C =>
      if h : ∀ a : F2Vec n, C.eval a = true then simTautSteps cfg C h else []
  | .weaken idx C =>
      if h : ∃ C₀, cfg[idx]? = some C₀ ∧ ∀ a : F2Vec n, C₀.eval a = true → C.eval a = true then
        if ht : ∀ a : F2Vec n, C.eval a = true then
          simTautSteps cfg C ht
        else
          simWeakenNonTautSteps cfg idx h.choose C
      else []
  | .resolve l iL iR C => [.resolve l iL iR C]
  | .erase keep => [.erase keep]

private theorem simSemStep_spec {n : Nat} (cnf : CNF n) (cfg : List (LinClause n))
    (s : ResXorSemSpaceStep n) (hs : s.Valid cnf cfg) :
    resXorSynSpaceValid cnf cfg (simSemStep cfg s) ∧
    resXorSynSpaceRun cfg (simSemStep cfg s) = s.next cfg ∧
    ∀ m ∈ resXorSynSpaceTrace cfg (simSemStep cfg s),
      cfgResXorClauseSpace m ≤ cfgResXorClauseSpace cfg + 1 := by
  classical
  cases s with
  | axiomClause C =>
      refine ⟨⟨hs, trivial⟩, rfl, fun m hm => ?_⟩
      simp only [simSemStep, resXorSynSpaceTrace, ResXorSynSpaceStep.next, List.mem_cons] at hm
      rcases hm with rfl | rfl | hbad
      · exact Nat.le_succ _
      · exact cfgResXorClauseSpace_append_singleton_le cfg _
      · cases hbad
  | taut C =>
      dsimp only [simSemStep]
      split_ifs with ht
      · simpa [ResXorSemSpaceStep.next] using simTautSteps_spec cnf cfg C ht
      · exact absurd hs ht
  | weaken idx C =>
      dsimp only [simSemStep]
      split_ifs with hEx ht
      · simpa [ResXorSemSpaceStep.next] using simTautSteps_spec cnf cfg C ht
      · let C₀ := hEx.choose
        have hget : cfg[idx]? = some C₀ := hEx.choose_spec.1
        have hent : ∀ a : F2Vec n, C₀.eval a = true → C.eval a = true := hEx.choose_spec.2
        have hlt : idx < cfg.length := by
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget; cases hget
        have hW : ∀ e ∈ C₀, ∃ S : LinClause n, (∀ d ∈ S, d ∈ C) ∧ linNegSum S = e.neg := by
          rcases f2_entails_linComb_cert C₀ C hent with ⟨S, hSt⟩ | ⟨W, hW⟩
          · exact False.elim (ht fun a => isLinTautCert_sound hSt a)
          · intro e he
            dsimp only [isLinWeakenCert] at hW
            obtain ⟨pr, _, hpr⟩ := List.any_eq_true.mp (List.all_eq_true.mp hW e he)
            obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp hpr
            have h2 := (Bool.and_eq_true_iff.mp h12).2
            exact ⟨pr.2, (fun d hd => of_decide_eq_true (List.all_eq_true.mp h2 d hd)),
              of_decide_eq_true h3⟩
        simpa [ResXorSemSpaceStep.next] using
          simWeakenNonTautSteps_spec cnf cfg idx C₀ C hlt hget hW
      · exact absurd hs hEx
  | resolve l iL iR C =>
      refine ⟨⟨hs, trivial⟩, rfl, fun m hm => ?_⟩
      simp only [simSemStep, resXorSynSpaceTrace, ResXorSynSpaceStep.next, List.mem_cons] at hm
      rcases hm with rfl | rfl | hbad
      · exact Nat.le_succ _
      · exact cfgResXorClauseSpace_append_singleton_le cfg _
      · cases hbad
  | erase keep =>
      refine ⟨⟨hs, trivial⟩, rfl, fun m hm => ?_⟩
      simp only [simSemStep, resXorSynSpaceTrace, ResXorSynSpaceStep.next, List.mem_cons] at hm
      rcases hm with rfl | rfl | hbad
      · exact Nat.le_succ _
      · refine le_trans (cfgResXorClauseSpace_le_of_subset fun C hC => ?_) (Nat.le_succ _)
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hC
        have hlt : i < cfg.length := hs.2 i hi
        rw [getD_eq_getElem cfg hlt []]
        exact List.getElem_mem hlt
      · cases hbad

private noncomputable def simSemSteps {n : Nat} :
    List (LinClause n) → List (ResXorSemSpaceStep n) → List (ResXorSynSpaceStep n)
  | _, [] => []
  | cfg, s :: ss => simSemStep cfg s ++ simSemSteps (s.next cfg) ss

private theorem simSemSteps_spec {n : Nat} (cnf : CNF n) :
    ∀ (cfg : List (LinClause n)) (ss : List (ResXorSemSpaceStep n)),
      resXorSemSpaceValid cnf cfg ss →
      resXorSynSpaceValid cnf cfg (simSemSteps cfg ss) ∧
      resXorSynSpaceRun cfg (simSemSteps cfg ss) = resXorSemSpaceRun cfg ss ∧
      ∀ m ∈ resXorSynSpaceTrace cfg (simSemSteps cfg ss),
        ∃ c ∈ resXorSemSpaceTrace cfg ss, cfgResXorClauseSpace m ≤ cfgResXorClauseSpace c + 1
  | cfg, [], _ => by
      refine ⟨trivial, rfl, fun m hm => ?_⟩
      rcases List.mem_singleton.mp hm with rfl
      exact ⟨m, List.mem_cons_self, Nat.le_succ _⟩
  | cfg, s :: ss, ⟨hs, hrest⟩ => by
      have hstep := simSemStep_spec cnf cfg s hs
      have ih := simSemSteps_spec cnf (s.next cfg) ss hrest
      refine ⟨?_, ?_, ?_⟩
      · simp only [simSemSteps]
        rw [resXorSynSpaceValid_append]
        exact ⟨hstep.1, by rw [hstep.2.1]; exact ih.1⟩
      · simp only [simSemSteps, resXorSemSpaceRun]
        rw [resXorSynSpaceRun_append, hstep.2.1]
        exact ih.2.1
      · intro m hm
        simp only [simSemSteps] at hm
        rcases mem_resXorSynSpaceTrace_append _ (simSemStep cfg s) (simSemSteps (s.next cfg) ss) hm
            with h1 | h2
        · exact ⟨cfg, List.mem_cons_self, hstep.2.2 m h1⟩
        · rw [hstep.2.1] at h2
          obtain ⟨c, hc, hle⟩ := ih.2.2 m h2
          exact ⟨c, List.mem_cons_of_mem _ hc, hle⟩

/-- **`GOR '24` Lemma 4.4 (`Itsykson–Sokolov` Prop. 2.6 Simulation):** Any semantic blackboard
`Res(⊕)` refutation `π` compiles into a purely syntactic blackboard `Res(⊕)` refutation `π'`
using at most `resXorSemClauseSpace π + 1` clause space. -/
noncomputable def resXorSemSpace_to_synSpace {n : Nat} {cnf : CNF n}
    (π : ResXorSemSpaceProof cnf) :
    { π' : ResXorSynSpaceProof cnf // resXorSynClauseSpace π' ≤ resXorSemClauseSpace π + 1 } := by
  have hspec := simSemSteps_spec cnf [] π.steps π.valid
  refine ⟨⟨simSemSteps [] π.steps, hspec.1, by rw [hspec.2.1]; exact π.derives_nil⟩, ?_⟩
  refine resXorSynTraceClauseSpace_le [] (simSemSteps [] π.steps) (resXorSemClauseSpace π + 1) ?_
  intro m hm
  obtain ⟨c, hc, hle⟩ := hspec.2.2 m hm
  exact le_trans hle (Nat.add_le_add_right (cfgResXorClauseSpace_le_resXorSemClauseSpace π hc) 1)

end SyntacticWeakeningSimulation

/-! ## Section 5: Width–Space Tradeoff (`GOR '24` `Lems 4.5, 4.6` & `Thm 4.7`) -/

section WidthSpaceTradeoff

private theorem extend_list_with_strategy {n : Nat} {lcnf : LinCNF n} {M : Nat}
    (H : KWinningStrategy lcnf M) :
    ∀ (L : List (LinLit n)) (F : List (LinLit n)),
      H.mem F → F.length + L.length ≤ M →
      ∃ F_ext : List (LinLit n),
        H.mem F_ext ∧ (∀ e ∈ F, e ∈ F_ext) ∧
        ∀ d ∈ L, ∃ α : Bool, ⟨d.vec, α⟩ ∈ F_ext
  | [], F, hF, _ => ⟨F, hF, (fun _ h => h), (fun _ h => by cases h)⟩
  | d :: ds, F, hF, hlen => by
      have hFlt : F.length < M := by simp only [List.length_cons] at hlen; omega
      obtain ⟨α, hExt⟩ := H.extend hF hFlt d.vec
      have hlen' : (⟨d.vec, α⟩ :: F).length + ds.length ≤ M := by
        simp only [List.length_cons] at hlen ⊢; omega
      obtain ⟨F_ext, hF_ext, hsub, hall⟩ :=
        extend_list_with_strategy H ds (⟨d.vec, α⟩ :: F) hExt hlen'
      refine ⟨F_ext, hF_ext, (fun e he => hsub e (List.mem_cons_of_mem _ he)), ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hds
      · exact ⟨α, hsub ⟨x.vec, α⟩ List.mem_cons_self⟩
      · exact hall x hds

private theorem linLit_eq_of_vec_eq_and_eval_true {n : Nat} {e : LinLit n} {α : Bool}
    {a : F2Vec n} (he : e.eval a = true) (hα : (⟨e.vec, α⟩ : LinLit n).eval a = true) :
    (⟨e.vec, α⟩ : LinLit n) = e := by
  dsimp only [LinLit.eval] at he hα
  have h1 : f2Dot e.vec a = e.rhs := eq_of_beq he
  have h2 : f2Dot e.vec a = α := eq_of_beq hα
  cases e with
  | mk v b =>
      dsimp only at h1 h2
      have hb : α = b := h2.symm.trans h1
      subst hb; rfl

private theorem project_step_witness {n : Nat} {lcnf : LinCNF n} {M : Nat}
    (H : KWinningStrategy lcnf M) (cfg' : List (LinClause n)) (F_ext : List (LinLit n))
    (hExt : H.mem F_ext) (hle : cfgResXorClauseSpace cfg' ≤ M)
    (hwit : ∀ C ∈ cfg', ∃ e : LinLit n,
      e ∈ C ∧ ∀ a : F2Vec n, (∀ g ∈ F_ext, g.eval a = true) → e.eval a = true) :
    ∃ F' : List (LinLit n),
      H.mem F' ∧ F'.length ≤ cfgResXorClauseSpace cfg' ∧ ∀ C ∈ cfg', ∃ e ∈ F', e ∈ C := by
  classical
  let S : Finset (Finset (LinLit n)) := (cfg'.map linClauseSet).toFinset
  have hS : ∀ s ∈ S, ∃ e : LinLit n,
      e ∈ s ∧ ∀ a : F2Vec n, (∀ g ∈ F_ext, g.eval a = true) → e.eval a = true := by
    intro s hs
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
    obtain ⟨e, heC, heSem⟩ := hwit C hC
    exact ⟨e, List.mem_toFinset.mpr heC, heSem⟩
  let chooseE : Finset (LinLit n) → LinLit n := fun s =>
    if h : s ∈ S then (hS s h).choose else ⟨f2Zero n, false⟩
  let F' : List (LinLit n) := S.toList.map chooseE
  have hF'len : F'.length = cfgResXorClauseSpace cfg' := by
    dsimp only [F', cfgResXorClauseSpace, S]
    rw [List.length_map, Finset.length_toList]
  have hF'mem : H.mem F' := by
    refine H.sem_closed hExt (hF'len ▸ hle) fun a haExt e heF' => ?_
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp heF'
    have hsS : s ∈ S := Finset.mem_toList.mp hs
    simpa [chooseE, hsS] using (hS s hsS).choose_spec.2 a haExt
  refine ⟨F', hF'mem, hF'len.le, fun C hC => ?_⟩
  have hsS : linClauseSet C ∈ S := List.mem_toFinset.mpr (List.mem_map.mpr ⟨C, hC, rfl⟩)
  refine ⟨chooseE (linClauseSet C), ?_, ?_⟩
  · exact List.mem_map.mpr ⟨linClauseSet C, Finset.mem_toList.mpr hsS, rfl⟩
  · have hmemS : chooseE (linClauseSet C) ∈ linClauseSet C := by
      simpa [chooseE, hsS] using (hS _ hsS).choose_spec.1
    exact List.mem_toFinset.mp hmemS

/-- **`GOR '24` Lemma 4.5:** If `cnf` is an `r`-CNF formula admitting a `(k + r - 1)`-winning
strategy, then every syntactic blackboard `Res(⊕)` refutation of `cnf` uses clause space at
least `k`. -/
theorem winning_strategy_imp_synSpace_lb {n : Nat} {cnf : CNF n} {r k : Nat}
    (hr : IsCNFWidth r cnf)
    (H : KWinningStrategy (cnfToLinCNF cnf) (k + r - 1))
    (π : ResXorSynSpaceProof cnf) :
    k ≤ resXorSynClauseSpace π := by
  by_cases hk0 : k = 0
  · subst hk0; exact Nat.zero_le _
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hr1 : 1 ≤ r := by
      by_contra hr0
      have hrz : r = 0 := by omega
      subst hrz
      by_cases hne : cnf = []
      · have hsat : cnf.eval (f2Zero n) = true := by simp [hne, CNF.eval]
        have hunsat := resXorSynSpace_sound π (f2Zero n)
        rw [hsat] at hunsat; cases hunsat
      · obtain ⟨C, hC⟩ := List.exists_mem_of_ne_nil cnf hne
        have hClen : C.length = 0 := Nat.eq_zero_of_le_zero (hr C hC)
        have hCnil : C = [] := List.eq_nil_of_length_eq_zero hClen
        subst hCnil
        have hmem : ([] : LinClause n) ∈ cnfToLinCNF cnf :=
          List.mem_map.mpr ⟨[], hC, rfl⟩
        obtain ⟨a, _, hbad⟩ := H.sat_clauses H.nonempty [] hmem
        cases hbad
    by_contra hlt
    have hlt' : resXorSynClauseSpace π < k := Nat.lt_of_not_ge hlt
    have hinv : ∀ (steps : List (ResXorSynSpaceStep n)) (cfg : List (LinClause n))
        (F : List (LinLit n)),
        resXorSynSpaceValid cnf cfg steps →
        (∀ m ∈ resXorSynSpaceTrace cfg steps, cfgResXorClauseSpace m < k) →
        H.mem F → F.length ≤ cfgResXorClauseSpace cfg →
        (∀ C ∈ cfg, ∃ e ∈ F, e ∈ C) →
        ∃ F' : List (LinLit n),
          H.mem F' ∧ F'.length ≤ cfgResXorClauseSpace (resXorSynSpaceRun cfg steps) ∧
          ∀ C ∈ resXorSynSpaceRun cfg steps, ∃ e ∈ F', e ∈ C := by
      intro steps
      induction steps with
      | nil =>
          intro cfg F _ _ hF hFlen hcfg
          exact ⟨F, hF, hFlen, hcfg⟩
      | cons s ss ih =>
          intro cfg F ⟨hs, hrest⟩ htr hF hFlen hcfg
          have hcfg_lt : cfgResXorClauseSpace cfg < k := htr cfg List.mem_cons_self
          have hnext_lt : cfgResXorClauseSpace (s.next cfg) < k :=
            htr (s.next cfg) (List.mem_cons_of_mem _ (by cases ss <;> simp [resXorSynSpaceTrace]))
          have hnext_le_M : cfgResXorClauseSpace (s.next cfg) ≤ k + r - 1 := by omega
          have hstep : ∃ F' : List (LinLit n),
              H.mem F' ∧ F'.length ≤ cfgResXorClauseSpace (s.next cfg) ∧
              ∀ C ∈ s.next cfg, ∃ e ∈ F', e ∈ C := by
            cases s with
            | axiomClause C₀ =>
                have hC0 : C₀ ∈ cnf := hs
                let L := clauseToLinClause C₀
                have hLlen : L.length ≤ r := by simpa [L, clauseToLinClause] using hr C₀ hC0
                have hsum_le : F.length + L.length ≤ k + r - 1 := by omega
                obtain ⟨F_ext, hExt, hFsub, hLext⟩ := extend_list_with_strategy H L F hF hsum_le
                have hLmem : L ∈ cnfToLinCNF cnf := List.mem_map.mpr ⟨C₀, hC0, rfl⟩
                obtain ⟨a, haExt, haL⟩ := H.sat_clauses hExt L hLmem
                obtain ⟨e₀, he0L, he0a⟩ := List.any_eq_true.mp haL
                obtain ⟨α, hαExt⟩ := hLext e₀ he0L
                have he0_eq : (⟨e₀.vec, α⟩ : LinLit n) = e₀ :=
                  linLit_eq_of_vec_eq_and_eval_true he0a (haExt _ hαExt)
                have he0Ext : e₀ ∈ F_ext := he0_eq ▸ hαExt
                refine project_step_witness H (cfg ++ [L]) F_ext hExt hnext_le_M fun C hC => ?_
                rcases List.mem_append.mp hC with h1 | h2
                · obtain ⟨e, heF, heC⟩ := hcfg C h1
                  exact ⟨e, heC, fun a' ha' => ha' e (hFsub e heF)⟩
                · rcases List.mem_singleton.mp h2 with rfl
                  exact ⟨e₀, he0L, fun a' ha' => ha' e₀ he0Ext⟩
            | taut0 =>
                refine project_step_witness H (cfg ++ [[⟨f2Zero n, false⟩]]) F hF hnext_le_M
                  fun C hC => ?_
                rcases List.mem_append.mp hC with h1 | h2
                · obtain ⟨e, heF, heC⟩ := hcfg C h1
                  exact ⟨e, heC, fun a' ha' => ha' e heF⟩
                · rcases List.mem_singleton.mp h2 with rfl
                  exact ⟨⟨f2Zero n, false⟩, List.mem_cons_self,
                    fun a' _ => linLit_eval_zero_zero_true a'⟩
            | synWeaken idx d rep =>
                refine project_step_witness H (writeClause cfg idx rep (cfg.getD idx [] ++ [d]))
                  F hF hnext_le_M fun C hC => ?_
                rcases writeClause_mem cfg idx rep _ C hC with h1 | rfl
                · obtain ⟨e, heF, heC⟩ := hcfg C h1
                  exact ⟨e, heC, fun a' ha' => ha' e heF⟩
                · rw [getD_eq_getElem cfg hs []]
                  obtain ⟨e, heF, heC0⟩ := hcfg _ (List.getElem_mem hs)
                  exact ⟨e, List.mem_append_left _ heC0, fun a' ha' => ha' e heF⟩
            | simplify idx pos rep =>
                obtain ⟨C₀, hget, hpos0⟩ := hs
                have hltIdx : idx < cfg.length := by
                  by_contra hge
                  rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget; cases hget
                have hC0_eq : cfg[idx]'hltIdx = C₀ :=
                  Option.some.inj ((List.getElem?_eq_getElem hltIdx).symm.trans hget)
                refine project_step_witness H
                  (writeClause cfg idx rep ((cfg.getD idx []).eraseIdx pos))
                  F hF hnext_le_M fun C hC => ?_
                rcases writeClause_mem cfg idx rep _ C hC with h1 | rfl
                · obtain ⟨e, heF, heC⟩ := hcfg C h1
                  exact ⟨e, heC, fun a' ha' => ha' e heF⟩
                · rw [getD_eq_getElem cfg hltIdx [], hC0_eq]
                  obtain ⟨e, heF, heC0⟩ := hcfg C₀ (List.mem_of_getElem? hget)
                  obtain ⟨a₀, ha0⟩ := H.sat hF
                  have hne : e ≠ ⟨f2Zero n, true⟩ := fun heq => by
                    have ht := ha0 e heF
                    rw [heq, linLit_eval_zero_one_false] at ht; cases ht
                  exact ⟨e, mem_eraseIdx_of_ne C₀ pos hpos0 heC0 hne, fun a' ha' => ha' e heF⟩
            | addLit idx pos₁ pos₂ rep =>
                obtain ⟨C₀, hget, hne, hp1, hp2⟩ := hs
                have hltIdx : idx < cfg.length := by
                  by_contra hge
                  rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget; cases hget
                have hC0_eq : cfg[idx]'hltIdx = C₀ :=
                  Option.some.inj ((List.getElem?_eq_getElem hltIdx).symm.trans hget)
                let l₁ := C₀.getD pos₁ ⟨f2Zero n, false⟩
                let l₂ := C₀.getD pos₂ ⟨f2Zero n, false⟩
                let newC : LinClause n := C₀.set pos₂ ((l₁.add l₂).neg)
                have hnextEq : (ResXorSynSpaceStep.addLit idx pos₁ pos₂ rep).next cfg =
                    writeClause cfg idx rep newC := by
                  dsimp only [ResXorSynSpaceStep.next]
                  rw [getD_eq_getElem cfg hltIdx [], hC0_eq]
                obtain ⟨e₀, he0F, he0C0⟩ := hcfg C₀ (List.mem_of_getElem? hget)
                by_cases he0new : e₀ ∈ newC
                · refine project_step_witness H _ F hF hnext_le_M fun C hC => ?_
                  rw [hnextEq] at hC
                  rcases writeClause_mem cfg idx rep _ C hC with h1 | rfl
                  · obtain ⟨e, heF, heC⟩ := hcfg C h1
                    exact ⟨e, heC, fun a' ha' => ha' e heF⟩
                  · exact ⟨e₀, he0new, fun a' ha' => ha' e₀ he0F⟩
                · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he0C0
                  have hj2 : j = pos₂ := by
                    by_contra hjne
                    have hgetj : newC[j]'(by simp [newC, hj]) = C₀[j]'hj :=
                      List.getElem_set_ne (Ne.symm hjne) (by simp [hj])
                    exact he0new (hgetj ▸ List.getElem_mem (by simp [newC, hj]))
                  subst hj2
                  have hl1_eq : l₁ = C₀[pos₁]'hp1 := getD_eq_getElem C₀ hp1 _
                  have hl2_eq : l₂ = C₀[j]'hj := getD_eq_getElem C₀ hj _
                  have hFltM : F.length < k + r - 1 := by omega
                  obtain ⟨α, hExt⟩ := H.extend hF hFltM l₁.vec
                  by_cases hα : α = l₁.rhs
                  · have hl1Ext : l₁ ∈ (⟨l₁.vec, α⟩ :: F) := by
                      have hl1Eq : (⟨l₁.vec, α⟩ : LinLit n) = l₁ :=
                        linLit_ext (fun _ => rfl) hα
                      exact hl1Eq ▸ List.mem_cons_self
                    have hl1new : l₁ ∈ newC := by
                      have hget1 : newC[pos₁]'(by simp [newC, hp1]) = C₀[pos₁]'hp1 :=
                        List.getElem_set_ne (Ne.symm hne) (by simp [hp1])
                      exact hl1_eq ▸ hget1 ▸ List.getElem_mem (by simp [newC, hp1])
                    refine project_step_witness H _ (⟨l₁.vec, α⟩ :: F) hExt hnext_le_M
                      fun C hC => ?_
                    rw [hnextEq] at hC
                    rcases writeClause_mem cfg idx rep _ C hC with h1 | rfl
                    · obtain ⟨e, heF, heC⟩ := hcfg C h1
                      exact ⟨e, heC, fun a' ha' => ha' e (List.mem_cons_of_mem _ heF)⟩
                    · exact ⟨l₁, hl1new, fun a' ha' => ha' l₁ hl1Ext⟩
                  · have hα_neg : α = !l₁.rhs := by
                      cases hαv : α <;> cases hlv : l₁.rhs
                      · exact absurd (by rw [hαv, hlv]) hα
                      · rfl
                      · rfl
                      · exact absurd (by rw [hαv, hlv]) hα
                    have hl1negExt : l₁.neg ∈ (⟨l₁.vec, α⟩ :: F) := by
                      have hl1Eq : (⟨l₁.vec, α⟩ : LinLit n) = l₁.neg :=
                        linLit_ext (fun _ => rfl) hα_neg
                      exact hl1Eq ▸ List.mem_cons_self
                    have haddNew : (l₁.add l₂).neg ∈ newC := by
                      have hget2 : newC[j]'(by simp [newC, hj]) = (l₁.add l₂).neg :=
                        List.getElem_set_self (by simp [hj])
                      exact hget2 ▸ List.getElem_mem (by simp [newC, hj])
                    refine project_step_witness H _ (⟨l₁.vec, α⟩ :: F) hExt hnext_le_M
                      fun C hC => ?_
                    rw [hnextEq] at hC
                    rcases writeClause_mem cfg idx rep _ C hC with h1 | rfl
                    · obtain ⟨e, heF, heC⟩ := hcfg C h1
                      exact ⟨e, heC, fun a' ha' => ha' e (List.mem_cons_of_mem _ heF)⟩
                    · refine ⟨(l₁.add l₂).neg, haddNew, fun a' ha' => ?_⟩
                      have hl1f : l₁.eval a' = false := by
                        have hln := ha' l₁.neg hl1negExt
                        rw [LinLit.eval_neg] at hln
                        cases hv : l₁.eval a' <;> simp [hv] at hln ⊢
                      have hl2t : l₂.eval a' = true := by
                        rw [hl2_eq]
                        exact ha' _ (List.mem_cons_of_mem _ he0F)
                      exact linLit_eval_neg_add_of_false_true hl1f hl2t
            | resolve l iL iR C₀ =>
                obtain ⟨C₁, C₂, hL, hR, _, _, hs1, hs2⟩ := hs
                obtain ⟨e₁, he1F, he1C1⟩ := hcfg C₁ (List.mem_of_getElem? hL)
                obtain ⟨e₂, he2F, he2C2⟩ := hcfg C₂ (List.mem_of_getElem? hR)
                obtain ⟨a₀, ha0⟩ := H.sat hF
                have heC0 : ∃ e ∈ F, e ∈ C₀ := by
                  rcases hs1 e₁ he1C1 with rfl | he1C0
                  · rcases hs2 e₂ he2C2 with rfl | he2C0
                    · have ht1 := ha0 e₁ he1F
                      have ht2 := ha0 e₁.neg he2F
                      rw [LinLit.eval_neg, ht1] at ht2; cases ht2
                    · exact ⟨e₂, he2F, he2C0⟩
                  · exact ⟨e₁, he1F, he1C0⟩
                refine project_step_witness H (cfg ++ [C₀]) F hF hnext_le_M fun C hC => ?_
                rcases List.mem_append.mp hC with h1 | h2
                · obtain ⟨e, heF, heC⟩ := hcfg C h1
                  exact ⟨e, heC, fun a' ha' => ha' e heF⟩
                · rcases List.mem_singleton.mp h2 with rfl
                  obtain ⟨e, heF, heC⟩ := heC0
                  exact ⟨e, heC, fun a' ha' => ha' e heF⟩
            | erase keep =>
                refine project_step_witness H (keep.map fun i => cfg.getD i []) F hF hnext_le_M
                  fun C hC => ?_
                obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hC
                have hltIdx : i < cfg.length := hs.2 i hi
                rw [getD_eq_getElem cfg hltIdx []]
                obtain ⟨e, heF, heC⟩ := hcfg _ (List.getElem_mem hltIdx)
                exact ⟨e, heC, fun a' ha' => ha' e heF⟩
          obtain ⟨F', hF', hF'len, hnextCfg⟩ := hstep
          exact ih (s.next cfg) F' hrest
            (fun m hm => htr m (List.mem_cons_of_mem _ hm)) hF' hF'len hnextCfg
    obtain ⟨F', _, _, hfinal⟩ := hinv π.steps [] [] π.valid
      (fun m hm => lt_of_le_of_lt (cfgResXorClauseSpace_le_resXorSynClauseSpace π hm) hlt')
      H.nonempty (Nat.zero_le _) (fun _ h => by cases h)
    obtain ⟨e, _, hnil⟩ := hfinal [] π.derives_nil
    cases hnil

/-- **`GOR '24` Lemma 4.6:** If `cnf` is an `r`-CNF formula admitting a `(k + r - 1)`-winning
strategy, then every semantic blackboard `Res(⊕)` refutation of `cnf` uses clause space at
least `k - 1`. -/
theorem winning_strategy_imp_semSpace_lb {n : Nat} {cnf : CNF n} {r k : Nat}
    (hr : IsCNFWidth r cnf)
    (H : KWinningStrategy (cnfToLinCNF cnf) (k + r - 1))
    (π : ResXorSemSpaceProof cnf) :
    k - 1 ≤ resXorSemClauseSpace π := by
  obtain ⟨π', hπ'⟩ := resXorSemSpace_to_synSpace π
  have hlb := winning_strategy_imp_synSpace_lb hr H π'
  omega

/-- **`GOR '24` Theorem 4.7 (`Space ≥ Width - r - 1`, Cutoff Form):** If `cnf` is an `r`-CNF
formula having no `Res(⊕)` refutation of width `≤ w`, then every semantic blackboard `Res(⊕)`
refutation of `cnf` uses clause space at least `w - r`. -/
theorem resXorSem_space_ge_width_cutoff {n : Nat} {cnf : CNF n} {r w : Nat}
    (hr : IsCNFWidth r cnf)
    (hnoref : ¬ DerivableWidth (cnfToLinCNF cnf) w [])
    (π : ResXorSemSpaceProof cnf) :
    w - r ≤ resXorSemClauseSpace π := by
  by_cases hwr : w < r
  · have hz : w - r = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hwr)
    rw [hz]; exact Nat.zero_le _
  · have hrw : r ≤ w := Nat.le_of_not_lt hwr
    obtain ⟨H⟩ := no_width_k_imp_winning_strategy (isCNFWidth_to_linCNF hr) hrw hnoref
    let k := w - r + 1
    have hkr : k + r - 1 = w := by dsimp only [k]; omega
    have hlb := winning_strategy_imp_semSpace_lb hr (hkr ▸ H) π
    simpa [k] using hlb

/-- **`GOR '24` Theorem 4.7 (`Space ≥ Width - r - 1`, Semantic Blackboard):** For any `r`-CNF
formula `cnf`, every semantic blackboard `Res(⊕)` refutation `π` satisfies
`minResXorWidth cnf - r - 1 ≤ resXorSemClauseSpace π`. -/
theorem resXorSem_space_ge_width_sub_r_sub_one {n : Nat} {cnf : CNF n} {r : Nat}
    (hr : IsCNFWidth r cnf) (π : ResXorSemSpaceProof cnf) :
    minResXorWidth cnf - r - 1 ≤ resXorSemClauseSpace π := by
  by_cases hw0 : minResXorWidth cnf = 0
  · simp [hw0]
  · have hlt : minResXorWidth cnf - 1 < minResXorWidth cnf := by omega
    have hnoref := not_derivableWidth_of_lt_minResXorWidth hlt
    have hlb := resXorSem_space_ge_width_cutoff hr hnoref π
    have heq : minResXorWidth cnf - r - 1 = (minResXorWidth cnf - 1) - r := by omega
    rw [heq]; exact hlb

/-- **`GOR '24` Theorem 4.7 (`Space ≥ Width - r - 1`, Certified Blackboard):** For any `r`-CNF
formula `cnf`, every certified blackboard `Res(⊕)` refutation `π` satisfies
`minResXorWidth cnf - r - 1 ≤ resXorClauseSpace π` (and `w - r ≤ resXorClauseSpace π` when
no width-`w` refutation exists). -/
theorem resXor_space_ge_width_sub_r_sub_one {n : Nat} {cnf : CNF n} {r : Nat}
    (hr : IsCNFWidth r cnf) (π : ResXorSpaceProof cnf) :
    minResXorWidth cnf - r - 1 ≤ resXorClauseSpace π := by
  obtain ⟨π', hπ'⟩ := resXorSpace_to_semSpace π
  rw [← hπ']
  exact resXorSem_space_ge_width_sub_r_sub_one hr π'

/-- Cutoff form of **`GOR '24` Theorem 4.7** for certified `ResXorSpaceProof`. -/
theorem resXor_space_ge_width_cutoff {n : Nat} {cnf : CNF n} {r w : Nat}
    (hr : IsCNFWidth r cnf)
    (hnoref : ¬ DerivableWidth (cnfToLinCNF cnf) w [])
    (π : ResXorSpaceProof cnf) :
    w - r ≤ resXorClauseSpace π := by
  obtain ⟨π', hπ'⟩ := resXorSpace_to_semSpace π
  rw [← hπ']
  exact resXorSem_space_ge_width_cutoff hr hnoref π'

end WidthSpaceTradeoff

end PNP.ResXorSpoilerDuplicatorWidthSpace
