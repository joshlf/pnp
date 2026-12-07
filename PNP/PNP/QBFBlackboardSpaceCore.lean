/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Nat.Log
import PNP.QBFProofComplexityCore
import PNP.QBFCostAndCapacityCore
import PNP.LongDistanceQResCore
import PNP.ResolutionBlackboardSpaceCore

/-!
# Configurational Blackboard Space Core for QBF Resolution Systems

Formalizes configurational blackboard proof space complexity for the core Quantified Boolean
Formula (QBF) resolution systems over closed prenex CNF formulas (`PCNF`), bridging the
sequential QBF proof stack with propositional blackboard space using only
standard Lean 4 axioms (`[propext, Classical.choice, Quot.sound]`, zero `sorry`):

1. **QBF Blackboard Measures (`Section 1`):**
   - Deduplicated clause set `qClauseSet`, clause space `qCfgClauseSpace`, variable space
     `qCfgVarSpace`, total literal space `qCfgTotalSpace`, maximum clause width `qCfgMaxWidth`,
     and long-distance counterparts `ldClauseSet`, `ldCfgClauseSpace`, `ldCfgTotalSpace`.
2. **Operational Space Systems (`Section 2`):**
   - `QResSpaceProof` (`Q-Res` blackboard clause/variable/total space), `QUResSpaceProof`
     (`QU-Res` space), `ForallExpSpaceProof` (`∀Exp+Res` space via `ResConfigProof` over
     `expandedCNF`), and `LDQResSpaceProof` (`LD-Q-Res` space), together with bidirectional
     size-preserving compilers (`toQRes`, `toQURes`, `toForallExpRes`, `toLDQRes`),
     soundness, and causal universal countermodel strategy extraction.
   - Tree-like `Tree-Q-Res` Horton–Strahler space and linear-time compilation into
     `QResSpaceProof` are formalized in `PNP/QBFTreeStrahlerSpaceCore.lean`.
3. **Universal Linear Clause-Space Upper Bounds (`Section 3`):**
   - `qRes_universal_linear_clause_space` and `forallExp_clause_space_ub`: every false `PCNF` `Φ`
     admits both `Q-Res` and `∀Exp+Res` refutations in clause space `≤ numExistVars Φ.qprefix + 2`
     (universal quantifiers add zero permanent blackboard slots).

## References

- Juan Luis Esteban and Jacobo Torán (2001), *Space bounds for resolution*, Inform. and Comput. 171(1), 84–97.
- Michael Alekhnovich, Eli Ben-Sasson, Alexander A. Razborov, and Avi Wigderson (2002),
  *Space complexity in propositional calculus*, SIAM J. Comput. 31(4), 1184–1207.
- Hans Kleine Büning, Marek Karpinski, and Andreas Flögel (1995),
  *Resolution for quantified Boolean formulas*, Inform. and Comput. 117(1), 12–18.
- Mikoláš Janota and Joao Marques-Silva (2015), *Expansion-based QBF solving versus
  Q-resolution*, Theoret. Comput. Sci. 577, 25–42.
- Olaf Beyersdorff, Joshua Blinkhorn, and Luke Hinde (2019),
  *Size, cost, and capacity: A semantic technique for hard random QBFs*,
  Log. Methods Comput. Sci. 15(1:13), 1–27.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace PNP.QBFBlackboardSpaceCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BlackboardProofSpaceCore
open PNP.ResolutionBlackboardSpaceCore
open PNP.QBFProofComplexityCore
open PNP.QBFCostAndCapacityCore
open PNP.LongDistanceQResCore

/-! ## Section 1: QBF Clause Sets, Exact Operations, and Configuration Space Measures -/

/-- Deduplicate a list of `QLit` literals preserving membership. -/
def dedupQLits : QClause → QClause
  | [] => []
  | l :: ls =>
      let r := dedupQLits ls
      if decide (l ∈ r) then r else l :: r

/-- Membership in `dedupQLits c` coincides with membership in `c`. -/
@[simp] theorem mem_dedupQLits {c : QClause} {l : QLit} :
    l ∈ dedupQLits c ↔ l ∈ c := by
  induction c with
  | nil => simp [dedupQLits]
  | cons a ls ih =>
      dsimp only [dedupQLits]
      split
      · rename_i hm
        have hmem : l ∈ dedupQLits ls → l = a ∨ l ∈ ls := fun hx => Or.inr (ih.mp hx)
        constructor
        · intro hx; exact List.mem_cons.mpr (hmem hx)
        · intro hx
          rcases List.mem_cons.mp hx with rfl | hls
          · exact of_decide_eq_true hm
          · exact ih.mpr hls
      · simp only [List.mem_cons, ih]

/-- Deduplicating preserves non-tautological status. -/
theorem isNonTaut_dedupQLits {c : QClause} (hnt : isNonTaut c = true) :
    isNonTaut (dedupQLits c) = true :=
  isNonTaut_of_subset (fun _ hl => mem_dedupQLits.mp hl) hnt

/-- Exact canonical set of distinct `QLit`s in a `QClause`. -/
def qClauseSet (c : QClause) : Finset QLit :=
  c.toFinset

/-- Width (number of distinct literals) of a `QClause`. -/
def qClauseWidth (c : QClause) : Nat :=
  (qClauseSet c).card

/-- Distinct `QLit`s in `qClauseSet c` match list membership. -/
@[simp] theorem mem_qClauseSet {c : QClause} {l : QLit} :
    l ∈ qClauseSet c ↔ l ∈ c :=
  List.mem_toFinset

/-- Empty `qClauseSet` characterizes the empty clause `[]`. -/
@[simp] theorem qClauseSet_eq_empty_iff {c : QClause} :
    qClauseSet c = ∅ ↔ c = [] := by
  constructor
  · intro h
    cases c with
    | nil => rfl
    | cons l ls =>
        have hm : l ∈ qClauseSet (l :: ls) := mem_qClauseSet.mpr List.mem_cons_self
        rw [h] at hm
        cases hm
  · intro h; subst h; rfl

/-- Clause space (`|𝕄|`, distinct clause sets) of a QBF configuration `cfg`. -/
def qCfgClauseSpace (cfg : List QClause) : Nat :=
  (cfg.map qClauseSet).toFinset.card

/-- Total literal space (`∑_{C ∈ 𝕄} |C|`) of a QBF configuration `cfg`. -/
def qCfgTotalSpace (cfg : List QClause) : Nat :=
  ∑ s ∈ (cfg.map qClauseSet).toFinset, s.card

/-- Distinct variable identifiers appearing in a QBF configuration `cfg`. -/
def qCfgVarSet (cfg : List QClause) : Finset Nat :=
  (cfg.flatMap fun c => c.map QLit.var).toFinset

/-- Variable space (`|vars(𝕄)|`) of a QBF configuration `cfg`. -/
def qCfgVarSpace (cfg : List QClause) : Nat :=
  (qCfgVarSet cfg).card

/-- Maximum clause width across a QBF configuration `cfg`. -/
def qCfgMaxWidth (cfg : List QClause) : Nat :=
  cfg.foldl (fun m c => max m (qClauseWidth c)) 0

/-- Membership characterization for `qCfgVarSet cfg`. -/
theorem mem_qCfgVarSet_iff {cfg : List QClause} {v : Nat} :
    v ∈ qCfgVarSet cfg ↔ ∃ c ∈ cfg, ∃ l ∈ c, l.var = v := by
  simp only [qCfgVarSet, List.mem_toFinset, List.mem_flatMap, List.mem_map]

/-- Clause space is bounded above by configuration length `cfg.length`. -/
theorem qCfgClauseSpace_le_length (cfg : List QClause) :
    qCfgClauseSpace cfg ≤ cfg.length := by
  dsimp only [qCfgClauseSpace]
  calc
    (cfg.map qClauseSet).toFinset.card ≤ (cfg.map qClauseSet).length := List.toFinset_card_le _
    _ = cfg.length := List.length_map _

/-- Clause space is at most `qCfgTotalSpace cfg + 1`. -/
theorem qCfgClauseSpace_le_total_add_one (cfg : List QClause) :
    qCfgClauseSpace cfg ≤ qCfgTotalSpace cfg + 1 := by
  dsimp only [qCfgClauseSpace, qCfgTotalSpace]
  let S := (cfg.map qClauseSet).toFinset
  change S.card ≤ (∑ s ∈ S, s.card) + 1
  calc
    S.card = (S.erase ∅).card + (if (∅ : Finset QLit) ∈ S then 1 else 0) := by
        by_cases h : (∅ : Finset QLit) ∈ S
        · have hcpos := Finset.card_pos.mpr ⟨∅, h⟩
          have he := Finset.card_erase_add_one h
          simp [h]; omega
        · simp [h, Finset.erase_eq_of_notMem]
    _ ≤ (∑ s ∈ S.erase ∅, s.card) + 1 := by
        refine Nat.add_le_add ?_ (by split <;> omega)
        calc
          (S.erase ∅).card = ∑ _ ∈ S.erase ∅, 1 := by simp
          _ ≤ ∑ s ∈ S.erase ∅, s.card := by
              apply Finset.sum_le_sum
              intro s hs
              exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hs))
    _ ≤ (∑ s ∈ S, s.card) + 1 := by
        exact Nat.add_le_add_right (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)) 1

/-- Every literal variable in `cfg` contributes at least once to `qCfgTotalSpace cfg`. -/
theorem qCfgVarSpace_le_total (cfg : List QClause) :
    qCfgVarSpace cfg ≤ qCfgTotalSpace cfg := by
  dsimp only [qCfgVarSpace, qCfgTotalSpace]
  have hsub : qCfgVarSet cfg = (cfg.map qClauseSet).toFinset.biUnion (Finset.image QLit.var) := by
    ext v
    simp only [mem_qCfgVarSet_iff, Finset.mem_biUnion, List.mem_toFinset, List.mem_map,
      Finset.mem_image, mem_qClauseSet]
    constructor
    · rintro ⟨c, hc, l, hl, rfl⟩
      exact ⟨qClauseSet c, ⟨c, hc, rfl⟩, l, mem_qClauseSet.mpr hl, rfl⟩
    · rintro ⟨_, ⟨c, hc, rfl⟩, l, hl, rfl⟩
      exact ⟨c, hc, l, mem_qClauseSet.mp hl, rfl⟩
  rw [hsub]
  calc
    ((cfg.map qClauseSet).toFinset.biUnion (Finset.image QLit.var)).card
      ≤ ∑ s ∈ (cfg.map qClauseSet).toFinset, (s.image QLit.var).card := Finset.card_biUnion_le
    _ ≤ ∑ s ∈ (cfg.map qClauseSet).toFinset, s.card :=
        Finset.sum_le_sum fun _ _ => Finset.card_image_le

/-- Every clause in `cfg` has width `≤ qCfgMaxWidth cfg`. -/
theorem qClauseWidth_le_qCfgMaxWidth {cfg : List QClause} {c : QClause} (hc : c ∈ cfg) :
    qClauseWidth c ≤ qCfgMaxWidth cfg := by
  suffices h : ∀ (cs : List QClause) (init : Nat),
      (∀ x ∈ cs, qClauseWidth x ≤ cs.foldl (fun m d => max m (qClauseWidth d)) init) ∧
      init ≤ cs.foldl (fun m d => max m (qClauseWidth d)) init from
    (h cfg 0).1 c hc
  intro cs
  induction cs with
  | nil => intro init; exact ⟨fun _ hx => False.elim (by cases hx), Nat.le_refl init⟩
  | cons d ds ih =>
      intro init
      obtain ⟨ih1, ih2⟩ := ih (max init (qClauseWidth d))
      refine ⟨fun x hx => ?_, Nat.le_trans (Nat.le_max_left _ _) ih2⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right _ _) ih2
      · exact ih1 x hmem

/-- Exact Q-resolution resolvent of `cL` and `cR` on pivot `piv`, dropping `⟨piv, true⟩` from `cL`
and `⟨piv, false⟩` from `cR` and deduplicating literals. -/
def exactQResolvent (cL cR : QClause) (piv : Nat) : QClause :=
  dedupQLits (cL.filter (fun l => decide (l ≠ ⟨piv, true⟩)) ++
    cR.filter (fun l => decide (l ≠ ⟨piv, false⟩)))

/-- Membership characterization for `exactQResolvent`. -/
@[simp] theorem mem_exactQResolvent {cL cR : QClause} {piv : Nat} {l : QLit} :
    l ∈ exactQResolvent cL cR piv ↔
      (l ∈ cL ∧ l ≠ ⟨piv, true⟩) ∨ (l ∈ cR ∧ l ≠ ⟨piv, false⟩) := by
  simp only [exactQResolvent, mem_dedupQLits, List.mem_append, List.mem_filter, decide_eq_true_eq]

/-- Set-level characterization of `qClauseSet (exactQResolvent cL cR piv)`. -/
theorem qClauseSet_exactQResolvent (cL cR : QClause) (piv : Nat) :
    qClauseSet (exactQResolvent cL cR piv) =
      (qClauseSet cL \ {⟨piv, true⟩}) ∪ (qClauseSet cR \ {⟨piv, false⟩}) := by
  ext l
  simp only [qClauseSet, List.mem_toFinset, mem_exactQResolvent, Finset.mem_union,
    Finset.mem_sdiff, Finset.mem_singleton]

/-- Canonical universal reduction of variable `u` from clause `c`. -/
def univReduceClause (u : Nat) (c : QClause) : QClause :=
  dedupQLits (c.filter (fun l => decide (l.var ≠ u)))

/-- Membership characterization for `univReduceClause`. -/
@[simp] theorem mem_univReduceClause {u : Nat} {c : QClause} {l : QLit} :
    l ∈ univReduceClause u c ↔ l ∈ c ∧ l.var ≠ u := by
  simp only [univReduceClause, mem_dedupQLits, List.mem_filter, decide_eq_true_eq]

/-- Universal reduction preserves non-tautological status. -/
theorem isNonTaut_univReduceClause {u : Nat} {c : QClause} (hnt : isNonTaut c = true) :
    isNonTaut (univReduceClause u c) = true :=
  isNonTaut_of_subset (fun _ hl => (mem_univReduceClause.mp hl).1) hnt

/-- Canonical set of distinct `LDLit`s in an `LDClause`. -/
def ldClauseSet (c : LDClause) : Finset LDLit :=
  c.toFinset

/-- Distinct `LDLit` membership matches list membership. -/
@[simp] theorem mem_ldClauseSet {c : LDClause} {l : LDLit} :
    l ∈ ldClauseSet c ↔ l ∈ c :=
  List.mem_toFinset

/-- Clause space (`|𝕄|`) of a long-distance configuration `cfg`. -/
def ldCfgClauseSpace (cfg : List LDClause) : Nat :=
  (cfg.map ldClauseSet).toFinset.card

/-- Total literal space (`∑_{C ∈ 𝕄} |C|`) of a long-distance configuration `cfg`. -/
def ldCfgTotalSpace (cfg : List LDClause) : Nat :=
  ∑ s ∈ (cfg.map ldClauseSet).toFinset, s.card

/-- Long-distance clause space is bounded above by `cfg.length`. -/
theorem ldCfgClauseSpace_le_length (cfg : List LDClause) :
    ldCfgClauseSpace cfg ≤ cfg.length := by
  dsimp only [ldCfgClauseSpace]
  calc
    (cfg.map ldClauseSet).toFinset.card ≤ (cfg.map ldClauseSet).length := List.toFinset_card_le _
    _ = cfg.length := List.length_map _

/-- Long-distance clause space is at most `ldCfgTotalSpace cfg + 1`. -/
theorem ldCfgClauseSpace_le_total_add_one (cfg : List LDClause) :
    ldCfgClauseSpace cfg ≤ ldCfgTotalSpace cfg + 1 := by
  dsimp only [ldCfgClauseSpace, ldCfgTotalSpace]
  let S := (cfg.map ldClauseSet).toFinset
  change S.card ≤ (∑ s ∈ S, s.card) + 1
  calc
    S.card = (S.erase ∅).card + (if (∅ : Finset LDLit) ∈ S then 1 else 0) := by
        by_cases h : (∅ : Finset LDLit) ∈ S
        · have hcpos := Finset.card_pos.mpr ⟨∅, h⟩
          have he := Finset.card_erase_add_one h
          simp [h]; omega
        · simp [h, Finset.erase_eq_of_notMem]
    _ ≤ (∑ s ∈ S.erase ∅, s.card) + 1 := by
        refine Nat.add_le_add ?_ (by split <;> omega)
        calc
          (S.erase ∅).card = ∑ _ ∈ S.erase ∅, 1 := by simp
          _ ≤ ∑ s ∈ S.erase ∅, s.card := by
              apply Finset.sum_le_sum
              intro s hs
              exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hs))
    _ ≤ (∑ s ∈ S, s.card) + 1 :=
        Nat.add_le_add_right (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)) 1

/-! ## Section 2: Blackboard QBF Systems (`Q-Res`, `QU-Res`, `∀Exp+Res`, `LD-Q-Res`) -/

private theorem qbbGetD_eq_getElem {α : Type} (xs : List α) {i : Nat} (hi : i < xs.length) (d : α) :
    xs.getD i d = xs[i]'hi := by
  dsimp only [List.getD]
  rw [List.getElem?_eq_getElem hi]
  rfl

private theorem qbbGetD_append_left {α : Type} (xs ys : List α) {i : Nat} (hi : i < xs.length) (d : α) :
    (xs ++ ys).getD i d = xs.getD i d := by
  rw [qbbGetD_eq_getElem (xs ++ ys) (by simp only [List.length_append]; omega) d,
    qbbGetD_eq_getElem xs hi d, List.getElem_append_left hi]

private theorem qbbGetD_append_self {α : Type} (xs : List α) (x d : α) (ys : List α) :
    (xs ++ [x] ++ ys).getD xs.length d = x := by
  dsimp only [List.getD]
  rw [List.getElem?_append_left (by simp only [List.length_append, List.length_singleton]; omega),
    List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

private theorem mem_qbb_map_getD_of_lt {α : Type} {xs : List α} {keep : List Nat} {d x : α}
    (hlt : ∀ i ∈ keep, i < xs.length) (hx : x ∈ keep.map (fun i => xs.getD i d)) : x ∈ xs := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  rw [qbbGetD_eq_getElem xs (hlt i hi) d]
  exact List.getElem_mem _

private theorem foldl_max_le_qbb {α : Type} (f : α → Nat) (xs : List α) (init B : Nat)
    (hi : init ≤ B) (hall : ∀ x ∈ xs, f x ≤ B) :
    xs.foldl (fun acc x => max acc (f x)) init ≤ B := by
  induction xs generalizing init with
  | nil => exact hi
  | cons x xs ih =>
      exact ih (max init (f x)) (Nat.max_le.mpr ⟨hi, hall x List.mem_cons_self⟩)
        (fun y hy => hall y (List.mem_cons_of_mem _ hy))

private theorem mem_le_foldl_max_qbb {α : Type} (f : α → Nat) {xs : List α} {x : α}
    (hx : x ∈ xs) (init : Nat) :
    f x ≤ xs.foldl (fun acc y => max acc (f y)) init := by
  have hgen : ∀ (ys : List α) (a : Nat), (∀ z ∈ ys, f z ≤ ys.foldl (fun acc y => max acc (f y)) a) ∧
      a ≤ ys.foldl (fun acc y => max acc (f y)) a := by
    intro ys
    induction ys with
    | nil => intro a; exact ⟨(fun _ h => nomatch h), Nat.le_refl a⟩
    | cons y ys ih =>
        intro a
        obtain ⟨ih1, ih2⟩ := ih (max a (f y))
        refine ⟨fun z hz => ?_, Nat.le_trans (Nat.le_max_left _ _) ih2⟩
        rcases List.mem_cons.mp hz with rfl | hm
        · exact Nat.le_trans (Nat.le_max_right _ _) ih2
        · exact ih1 z hm
  exact (hgen xs init).1 x hx

/-- Sequential blackboard transition step for `Q-Res` (`allowUnivPivot = false`) and
`QU-Res` (`allowUnivPivot = true`). -/
inductive QResSpaceStep where
  | download (c : QClause)
  | univRed (u idx : Nat)
  | resolve (piv iL iR : Nat)
  | erase (keep : List Nat)
  deriving DecidableEq, Repr

/-- Apply a single `QResSpaceStep` to active QBF clause configuration `cfg`. -/
def QResSpaceStep.next (cfg : List QClause) : QResSpaceStep → List QClause
  | .download c => cfg ++ [c]
  | .univRed u idx => cfg ++ [univReduceClause u (cfg.getD idx [])]
  | .resolve piv iL iR => cfg ++ [exactQResolvent (cfg.getD iL []) (cfg.getD iR []) piv]
  | .erase keep => keep.map (fun i => cfg.getD i [])

/-- Computable local validity predicate for `QResSpaceStep` against `Φ`. -/
def QResSpaceStep.isValid (allowUnivPivot : Bool) (Φ : PCNF) (cfg : List QClause) :
    QResSpaceStep → Bool
  | .download c => decide (c ∈ Φ.matrix) && isNonTaut c
  | .univRed u idx =>
      match cfg[idx]? with
      | none => false
      | some c₀ =>
          (quantOf Φ.qprefix u == some .univ) &&
          c₀.all (fun l => !(quantOf Φ.qprefix l.var == some .exist) ||
            decide (levelOf Φ.qprefix l.var < levelOf Φ.qprefix u)) &&
          isNonTaut (univReduceClause u c₀)
  | .resolve piv iL iR =>
      let pivotOk :=
        if allowUnivPivot then decide (piv ∈ prefixVars Φ.qprefix)
        else quantOf Φ.qprefix piv == some .exist
      match cfg[iL]?, cfg[iR]? with
      | some cL, some cR =>
          pivotOk &&
          decide (({ var := piv, sign := true } : QLit) ∈ cL) &&
          decide (({ var := piv, sign := false } : QLit) ∈ cR) &&
          isNonTaut (exactQResolvent cL cR piv)
      | _, _ => false
  | .erase keep => decide keep.Nodup && keep.all (fun i => decide (i < cfg.length))

/-- Final configuration reached after executing a sequence of `QResSpaceStep`s. -/
def qResSpaceRun (cfg : List QClause) : List QResSpaceStep → List QClause
  | [] => cfg
  | s :: ss => qResSpaceRun (s.next cfg) ss

/-- Trace of all configurations `[𝕄₀, 𝕄₁, ..., 𝕄_T]` produced by executing `ss` from `cfg`. -/
def qResSpaceTrace (cfg : List QClause) : List QResSpaceStep → List (List QClause)
  | [] => [cfg]
  | s :: ss => cfg :: qResSpaceTrace (s.next cfg) ss

/-- Sequential validity checker for a list of `QResSpaceStep`s. -/
def qResSpaceValid (allowUnivPivot : Bool) (Φ : PCNF) (cfg : List QClause) :
    List QResSpaceStep → Bool
  | [] => true
  | s :: ss => s.isValid allowUnivPivot Φ cfg && qResSpaceValid allowUnivPivot Φ (s.next cfg) ss

/-- `qResSpaceRun` distributes over step concatenation. -/
theorem qResSpaceRun_append (cfg : List QClause) (s₁ s₂ : List QResSpaceStep) :
    qResSpaceRun cfg (s₁ ++ s₂) = qResSpaceRun (qResSpaceRun cfg s₁) s₂ := by
  induction s₁ generalizing cfg with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, qResSpaceRun, ih]

/-- `qResSpaceValid` splits across step concatenation. -/
theorem qResSpaceValid_append (allow : Bool) (Φ : PCNF) (cfg : List QClause)
    (s₁ s₂ : List QResSpaceStep) :
    qResSpaceValid allow Φ cfg (s₁ ++ s₂) =
      (qResSpaceValid allow Φ cfg s₁ && qResSpaceValid allow Φ (qResSpaceRun cfg s₁) s₂) := by
  induction s₁ generalizing cfg with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, qResSpaceValid, qResSpaceRun, ih, Bool.and_assoc]

/-- Trace membership splitting across `s₁ ++ s₂`. -/
theorem mem_qResSpaceTrace_append (cfg : List QClause) (s₁ s₂ : List QResSpaceStep)
    {m : List QClause} (hm : m ∈ qResSpaceTrace cfg (s₁ ++ s₂)) :
    m ∈ qResSpaceTrace cfg s₁ ∨ m ∈ qResSpaceTrace (qResSpaceRun cfg s₁) s₂ := by
  induction s₁ generalizing cfg with
  | nil => exact Or.inr hm
  | cons s ss ih =>
      simp only [List.cons_append, qResSpaceTrace] at hm
      rcases List.mem_cons.mp hm with rfl | hrest
      · exact Or.inl List.mem_cons_self
      · rcases ih (s.next cfg) hrest with h1 | h2
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr h2

/-- `qResSpaceRun cfg ss` always belongs to `qResSpaceTrace cfg ss`. -/
theorem qResSpaceRun_mem_trace (cfg : List QClause) (ss : List QResSpaceStep) :
    qResSpaceRun cfg ss ∈ qResSpaceTrace cfg ss := by
  induction ss generalizing cfg with
  | nil => exact List.mem_cons_self
  | cons s ss ih => exact List.mem_cons_of_mem _ (ih (s.next cfg))

/-- Maximum clause space along `qResSpaceTrace cfg ss`. -/
def qResSpaceTraceClauseSpace (cfg : List QClause) (ss : List QResSpaceStep) : Nat :=
  (qResSpaceTrace cfg ss).foldl (fun acc m => max acc (qCfgClauseSpace m)) 0

/-- Maximum variable space along `qResSpaceTrace cfg ss`. -/
def qResSpaceTraceVarSpace (cfg : List QClause) (ss : List QResSpaceStep) : Nat :=
  (qResSpaceTrace cfg ss).foldl (fun acc m => max acc (qCfgVarSpace m)) 0

/-- Maximum total literal space along `qResSpaceTrace cfg ss`. -/
def qResSpaceTraceTotalSpace (cfg : List QClause) (ss : List QResSpaceStep) : Nat :=
  (qResSpaceTrace cfg ss).foldl (fun acc m => max acc (qCfgTotalSpace m)) 0

/-- Maximum clause width along `qResSpaceTrace cfg ss`. -/
def qResSpaceTraceMaxWidth (cfg : List QClause) (ss : List QResSpaceStep) : Nat :=
  (qResSpaceTrace cfg ss).foldl (fun acc m => max acc (qCfgMaxWidth m)) 0

/-- Uniform upper bound for `qResSpaceTraceClauseSpace`. -/
theorem qResSpaceTraceClauseSpace_le (cfg : List QClause) (ss : List QResSpaceStep) (B : Nat)
    (h : ∀ m ∈ qResSpaceTrace cfg ss, qCfgClauseSpace m ≤ B) :
    qResSpaceTraceClauseSpace cfg ss ≤ B :=
  foldl_max_le_qbb qCfgClauseSpace (qResSpaceTrace cfg ss) 0 B (Nat.zero_le B) h

/-- Uniform upper bound for `qResSpaceTraceVarSpace`. -/
theorem qResSpaceTraceVarSpace_le (cfg : List QClause) (ss : List QResSpaceStep) (B : Nat)
    (h : ∀ m ∈ qResSpaceTrace cfg ss, qCfgVarSpace m ≤ B) :
    qResSpaceTraceVarSpace cfg ss ≤ B :=
  foldl_max_le_qbb qCfgVarSpace (qResSpaceTrace cfg ss) 0 B (Nat.zero_le B) h

/-- Uniform upper bound for `qResSpaceTraceTotalSpace`. -/
theorem qResSpaceTraceTotalSpace_le (cfg : List QClause) (ss : List QResSpaceStep) (B : Nat)
    (h : ∀ m ∈ qResSpaceTrace cfg ss, qCfgTotalSpace m ≤ B) :
    qResSpaceTraceTotalSpace cfg ss ≤ B :=
  foldl_max_le_qbb qCfgTotalSpace (qResSpaceTrace cfg ss) 0 B (Nat.zero_le B) h

/-- Uniform upper bound for `qResSpaceTraceMaxWidth`. -/
theorem qResSpaceTraceMaxWidth_le (cfg : List QClause) (ss : List QResSpaceStep) (B : Nat)
    (h : ∀ m ∈ qResSpaceTrace cfg ss, qCfgMaxWidth m ≤ B) :
    qResSpaceTraceMaxWidth cfg ss ≤ B :=
  foldl_max_le_qbb qCfgMaxWidth (qResSpaceTrace cfg ss) 0 B (Nat.zero_le B) h

/-- Append monotonicity for `qResSpaceTraceClauseSpace`. -/
theorem qResSpaceTraceClauseSpace_append_le (cfg : List QClause) (s₁ s₂ : List QResSpaceStep) {B : Nat}
    (h1 : qResSpaceTraceClauseSpace cfg s₁ ≤ B)
    (h2 : qResSpaceTraceClauseSpace (qResSpaceRun cfg s₁) s₂ ≤ B) :
    qResSpaceTraceClauseSpace cfg (s₁ ++ s₂) ≤ B := by
  apply qResSpaceTraceClauseSpace_le
  intro m hm
  rcases mem_qResSpaceTrace_append cfg s₁ s₂ hm with hL | hR
  · exact Nat.le_trans (mem_le_foldl_max_qbb qCfgClauseSpace hL 0) h1
  · exact Nat.le_trans (mem_le_foldl_max_qbb qCfgClauseSpace hR 0) h2

/-- Append monotonicity for `qResSpaceTraceTotalSpace`. -/
theorem qResSpaceTraceTotalSpace_append_le (cfg : List QClause) (s₁ s₂ : List QResSpaceStep) {B : Nat}
    (h1 : qResSpaceTraceTotalSpace cfg s₁ ≤ B)
    (h2 : qResSpaceTraceTotalSpace (qResSpaceRun cfg s₁) s₂ ≤ B) :
    qResSpaceTraceTotalSpace cfg (s₁ ++ s₂) ≤ B := by
  apply qResSpaceTraceTotalSpace_le
  intro m hm
  rcases mem_qResSpaceTrace_append cfg s₁ s₂ hm with hL | hR
  · exact Nat.le_trans (mem_le_foldl_max_qbb qCfgTotalSpace hL 0) h1
  · exact Nat.le_trans (mem_le_foldl_max_qbb qCfgTotalSpace hR 0) h2

/-- Weakening-free sequential blackboard `Q-Res` refutation of `Φ` starting from `𝕄₀ = []`. -/
structure QResSpaceProof (Φ : PCNF) where
  steps : List QResSpaceStep
  valid : qResSpaceValid false Φ [] steps = true
  derives_nil : [] ∈ qResSpaceRun [] steps

/-- Proof length (step count `T`) of a `QResSpaceProof`. -/
def QResSpaceProof.length {Φ : PCNF} (π : QResSpaceProof Φ) : Nat :=
  π.steps.length

/-- Clause space `max_t |𝕄_t|` of a `QResSpaceProof`. -/
def QResSpaceProof.clauseSpace {Φ : PCNF} (π : QResSpaceProof Φ) : Nat :=
  qResSpaceTraceClauseSpace [] π.steps

/-- Variable space `max_t |vars(𝕄_t)|` of a `QResSpaceProof`. -/
def QResSpaceProof.varSpace {Φ : PCNF} (π : QResSpaceProof Φ) : Nat :=
  qResSpaceTraceVarSpace [] π.steps

/-- Total literal space `max_t ∑_{C ∈ 𝕄_t} |C|` of a `QResSpaceProof`. -/
def QResSpaceProof.totalSpace {Φ : PCNF} (π : QResSpaceProof Φ) : Nat :=
  qResSpaceTraceTotalSpace [] π.steps

/-- Maximum clause width across all configurations of a `QResSpaceProof`. -/
def QResSpaceProof.maxWidth {Φ : PCNF} (π : QResSpaceProof Φ) : Nat :=
  qResSpaceTraceMaxWidth [] π.steps

/-- Every configuration in `qResSpaceTrace [] π.steps` has clause space `≤ π.clauseSpace`. -/
theorem qCfgClauseSpace_le_qResSpace_clauseSpace {Φ : PCNF} (π : QResSpaceProof Φ)
    {m : List QClause} (hm : m ∈ qResSpaceTrace [] π.steps) :
    qCfgClauseSpace m ≤ π.clauseSpace :=
  mem_le_foldl_max_qbb qCfgClauseSpace hm 0

/-- Every configuration in `qResSpaceTrace [] π.steps` has total space `≤ π.totalSpace`. -/
theorem qCfgTotalSpace_le_qResSpace_totalSpace {Φ : PCNF} (π : QResSpaceProof Φ)
    {m : List QClause} (hm : m ∈ qResSpaceTrace [] π.steps) :
    qCfgTotalSpace m ≤ π.totalSpace :=
  mem_le_foldl_max_qbb qCfgTotalSpace hm 0

/-- Every `QResSpaceProof` uses clause space at least `1` (the final empty clause). -/
theorem QResSpaceProof.one_le_clauseSpace {Φ : PCNF} (π : QResSpaceProof Φ) :
    1 ≤ π.clauseSpace := by
  have hmem := qResSpaceRun_mem_trace [] π.steps
  have hle := qCfgClauseSpace_le_qResSpace_clauseSpace π hmem
  have hpos : 1 ≤ qCfgClauseSpace (qResSpaceRun [] π.steps) := by
    dsimp only [qCfgClauseSpace]
    exact Finset.card_pos.mpr ⟨qClauseSet [], List.mem_toFinset.mpr (List.mem_map.mpr ⟨[], π.derives_nil, rfl⟩)⟩
  exact Nat.le_trans hpos hle

/-- Clause space never exceeds `totalSpace + 1` in `QResSpaceProof`. -/
theorem QResSpaceProof.clauseSpace_le_totalSpace_add_one {Φ : PCNF} (π : QResSpaceProof Φ) :
    π.clauseSpace ≤ π.totalSpace + 1 := by
  apply qResSpaceTraceClauseSpace_le
  intro m hm
  exact Nat.le_trans (qCfgClauseSpace_le_total_add_one m)
    (Nat.add_le_add_right (qCfgTotalSpace_le_qResSpace_totalSpace π hm) 1)

/-- Variable space never exceeds total literal space in `QResSpaceProof`. -/
theorem QResSpaceProof.varSpace_le_totalSpace {Φ : PCNF} (π : QResSpaceProof Φ) :
    π.varSpace ≤ π.totalSpace := by
  apply qResSpaceTraceVarSpace_le
  intro m hm
  exact Nat.le_trans (qCfgVarSpace_le_total m) (qCfgTotalSpace_le_qResSpace_totalSpace π hm)

/-- Weakening-free sequential blackboard `QU-Res` refutation of `Φ` starting from `𝕄₀ = []`. -/
structure QUResSpaceProof (Φ : PCNF) where
  steps : List QResSpaceStep
  valid : qResSpaceValid true Φ [] steps = true
  derives_nil : [] ∈ qResSpaceRun [] steps

/-- Proof length (step count `T`) of a `QUResSpaceProof`. -/
def QUResSpaceProof.length {Φ : PCNF} (π : QUResSpaceProof Φ) : Nat :=
  π.steps.length

/-- Clause space `max_t |𝕄_t|` of a `QUResSpaceProof`. -/
def QUResSpaceProof.clauseSpace {Φ : PCNF} (π : QUResSpaceProof Φ) : Nat :=
  qResSpaceTraceClauseSpace [] π.steps

/-- Variable space `max_t |vars(𝕄_t)|` of a `QUResSpaceProof`. -/
def QUResSpaceProof.varSpace {Φ : PCNF} (π : QUResSpaceProof Φ) : Nat :=
  qResSpaceTraceVarSpace [] π.steps

/-- Total literal space `max_t ∑_{C ∈ 𝕄_t} |C|` of a `QUResSpaceProof`. -/
def QUResSpaceProof.totalSpace {Φ : PCNF} (π : QUResSpaceProof Φ) : Nat :=
  qResSpaceTraceTotalSpace [] π.steps

/-- Maximum clause width across all configurations of a `QUResSpaceProof`. -/
def QUResSpaceProof.maxWidth {Φ : PCNF} (π : QUResSpaceProof Φ) : Nat :=
  qResSpaceTraceMaxWidth [] π.steps

/-- Every configuration in `qResSpaceTrace [] π.steps` has clause space `≤ π.clauseSpace`. -/
theorem qCfgClauseSpace_le_quResSpace_clauseSpace {Φ : PCNF} (π : QUResSpaceProof Φ)
    {m : List QClause} (hm : m ∈ qResSpaceTrace [] π.steps) :
    qCfgClauseSpace m ≤ π.clauseSpace :=
  mem_le_foldl_max_qbb qCfgClauseSpace hm 0

/-- Every configuration in `qResSpaceTrace [] π.steps` has total space `≤ π.totalSpace`. -/
theorem qCfgTotalSpace_le_quResSpace_totalSpace {Φ : PCNF} (π : QUResSpaceProof Φ)
    {m : List QClause} (hm : m ∈ qResSpaceTrace [] π.steps) :
    qCfgTotalSpace m ≤ π.totalSpace :=
  mem_le_foldl_max_qbb qCfgTotalSpace hm 0

/-- Every `QUResSpaceProof` uses clause space at least `1`. -/
theorem QUResSpaceProof.one_le_clauseSpace {Φ : PCNF} (π : QUResSpaceProof Φ) :
    1 ≤ π.clauseSpace := by
  have hmem := qResSpaceRun_mem_trace [] π.steps
  have hle := qCfgClauseSpace_le_quResSpace_clauseSpace π hmem
  have hpos : 1 ≤ qCfgClauseSpace (qResSpaceRun [] π.steps) := by
    dsimp only [qCfgClauseSpace]
    exact Finset.card_pos.mpr ⟨qClauseSet [], List.mem_toFinset.mpr (List.mem_map.mpr ⟨[], π.derives_nil, rfl⟩)⟩
  exact Nat.le_trans hpos hle

/-- Clause space never exceeds `totalSpace + 1` in `QUResSpaceProof`. -/
theorem QUResSpaceProof.clauseSpace_le_totalSpace_add_one {Φ : PCNF} (π : QUResSpaceProof Φ) :
    π.clauseSpace ≤ π.totalSpace + 1 := by
  apply qResSpaceTraceClauseSpace_le
  intro m hm
  exact Nat.le_trans (qCfgClauseSpace_le_total_add_one m)
    (Nat.add_le_add_right (qCfgTotalSpace_le_quResSpace_totalSpace π hm) 1)

private theorem qResSpaceStep_false_imp_true {Φ : PCNF} {cfg : List QClause} {s : QResSpaceStep}
    (hv : s.isValid false Φ cfg = true) : s.isValid true Φ cfg = true := by
  cases s with
  | download _ => exact hv
  | univRed _ _ => exact hv
  | erase _ => exact hv
  | resolve piv iL iR =>
      dsimp only [QResSpaceStep.isValid] at hv ⊢
      rcases hL : cfg[iL]? with _ | cL <;> rw [hL] at hv
      · cases hv
      · rcases hR : cfg[iR]? with _ | cR <;> rw [hR] at hv
        · cases hv
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hv
          obtain ⟨⟨⟨hpiv, h1⟩, h2⟩, hnt⟩ := hv
          have hmem : piv ∈ prefixVars Φ.qprefix := by
            generalize Φ.qprefix = P at hpiv
            induction P with
            | nil => cases hpiv
            | cons hd rest ih =>
                rcases hd with ⟨q, w⟩
                dsimp only [quantOf] at hpiv
                by_cases hvw : piv = w
                · subst hvw; exact List.mem_cons_self
                · simp only [hvw, ↓reduceIte] at hpiv
                  exact List.mem_cons_of_mem _ (ih hpiv)
          simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true hmem, h1, h2, hnt, and_self]

private theorem qResSpaceValid_false_imp_true {Φ : PCNF} {steps : List QResSpaceStep} :
    ∀ {cfg : List QClause}, qResSpaceValid false Φ cfg steps = true → qResSpaceValid true Φ cfg steps = true := by
  induction steps with
  | nil => intro _ _; rfl
  | cons s ss ih =>
      intro cfg hv
      simp only [qResSpaceValid, Bool.and_eq_true] at hv ⊢
      exact ⟨qResSpaceStep_false_imp_true hv.1, ih hv.2⟩

/-- Embed any `QResSpaceProof Φ` into `QUResSpaceProof Φ` with identical trace and space bounds. -/
def QResSpaceProof.toQUResSpace {Φ : PCNF} (π : QResSpaceProof Φ) : QUResSpaceProof Φ where
  steps := π.steps
  valid := qResSpaceValid_false_imp_true π.valid
  derives_nil := π.derives_nil

/-- `QResSpaceProof.toQUResSpace` preserves length and every space metric identically. -/
@[simp] theorem qResSpace_simulates_in_quResSpace {Φ : PCNF} (π : QResSpaceProof Φ) :
    π.toQUResSpace.length = π.length ∧
    π.toQUResSpace.clauseSpace = π.clauseSpace ∧
    π.toQUResSpace.varSpace = π.varSpace ∧
    π.toQUResSpace.totalSpace = π.totalSpace :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### Compilers Between `QResSpaceProof`/`QUResSpaceProof` and Sequential `QResProof`/`QUResProof` -/

private theorem qbfStepsValid_append_local (allow : Bool) (Φ : PCNF) (prev : List QClause)
    (s₁ s₂ : List QBFResStep) :
    qbfStepsValid allow Φ prev (s₁ ++ s₂) =
      (qbfStepsValid allow Φ prev s₁ && qbfStepsValid allow Φ (prev ++ s₁.map QBFResStep.clause) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp [qbfStepsValid]
  | cons s ss ih =>
      simp only [List.cons_append, qbfStepsValid, ih, List.map_cons, List.append_assoc,
        List.singleton_append, Bool.and_assoc]
      rfl

private theorem qbfStepsValid_take {allow : Bool} {Φ : PCNF} :
    ∀ (k : Nat) (prev : List QClause) (ss : List QBFResStep), qbfStepsValid allow Φ prev ss = true →
      qbfStepsValid allow Φ prev (ss.take k) = true
  | 0, _, _, _ => rfl
  | _ + 1, _, [], _ => rfl
  | k + 1, prev, s :: ss, hv => by
      simp only [qbfStepsValid, Bool.and_eq_true, List.take_succ_cons] at hv ⊢
      exact ⟨hv.1, qbfStepsValid_take k (prev ++ [s.clause]) ss hv.2⟩

private theorem qResSpaceStep_preserves_nt {allow : Bool} {Φ : PCNF} {cfg : List QClause}
    {s : QResSpaceStep} (hcfg : ∀ c ∈ cfg, isNonTaut c = true)
    (hv : s.isValid allow Φ cfg = true) :
    ∀ c ∈ s.next cfg, isNonTaut c = true := by
  intro c hc
  cases s with
  | download d =>
      dsimp only [QResSpaceStep.next] at hc
      have hnt : isNonTaut d = true := (Bool.and_eq_true_iff.mp hv).2
      rcases List.mem_append.mp hc with h1 | h2
      · exact hcfg c h1
      · obtain rfl := List.mem_singleton.mp h2; exact hnt
  | univRed u idx =>
      dsimp only [QResSpaceStep.next] at hc
      dsimp only [QResSpaceStep.isValid] at hv
      rcases h1 : cfg[idx]? with _ | c₀ <;> rw [h1] at hv
      · cases hv
      · simp only [Bool.and_eq_true] at hv
        rcases List.mem_append.mp hc with hmem | hmem
        · exact hcfg c hmem
        · obtain rfl := List.mem_singleton.mp hmem
          have hlt : idx < cfg.length := by
            by_contra hge
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h1; cases h1
          have hc₀ : cfg.getD idx [] = c₀ := by
            rw [qbbGetD_eq_getElem cfg hlt []]
            exact Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans h1)
          rw [hc₀]
          exact hv.2
  | resolve piv iL iR =>
      dsimp only [QResSpaceStep.next] at hc
      dsimp only [QResSpaceStep.isValid] at hv
      rcases hL : cfg[iL]? with _ | cL <;> rw [hL] at hv
      · cases hv
      · rcases hR : cfg[iR]? with _ | cR <;> rw [hR] at hv
        · cases hv
        · simp only [Bool.and_eq_true] at hv
          rcases List.mem_append.mp hc with hmem | hmem
          · exact hcfg c hmem
          · obtain rfl := List.mem_singleton.mp hmem
            have hiL : iL < cfg.length := by
              by_contra hge
              rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hL; cases hL
            have hiR : iR < cfg.length := by
              by_contra hge
              rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hR; cases hR
            have hcL : cfg.getD iL [] = cL := by
              rw [qbbGetD_eq_getElem cfg hiL []]
              exact Option.some.inj ((List.getElem?_eq_getElem hiL).symm.trans hL)
            have hcR : cfg.getD iR [] = cR := by
              rw [qbbGetD_eq_getElem cfg hiR []]
              exact Option.some.inj ((List.getElem?_eq_getElem hiR).symm.trans hR)
            rw [hcL, hcR]
            exact hv.2
  | erase keep =>
      simp only [QResSpaceStep.isValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
      exact hcfg c (mem_qbb_map_getD_of_lt hv.2 hc)

private def stepQResBBToSeq (cfg : List QClause) (out : List QBFResStep)
    (idxMap : List Nat) : QResSpaceStep → List QBFResStep × List Nat
  | .download c => (out ++ [.axiomClause c], idxMap ++ [out.length])
  | .univRed u idx =>
      let c₀ := cfg.getD idx []
      let k := idxMap.getD idx 0
      (out ++ [.univRed u k (univReduceClause u c₀)], idxMap ++ [out.length])
  | .resolve piv iL iR =>
      let cL := cfg.getD iL []
      let cR := cfg.getD iR []
      let kL := idxMap.getD iL 0
      let kR := idxMap.getD iR 0
      (out ++ [.resolve piv kL kR (exactQResolvent cL cR piv)], idxMap ++ [out.length])
  | .erase keep => (out, keep.map (fun i => idxMap.getD i 0))

private def qResBBToSeqLoop (cfg : List QClause) (out : List QBFResStep)
    (idxMap : List Nat) : List QResSpaceStep → List QBFResStep × List Nat
  | [] => (out, idxMap)
  | s :: ss =>
      let res := stepQResBBToSeq cfg out idxMap s
      qResBBToSeqLoop (s.next cfg) res.1 res.2 ss

private theorem qResBBToSeqLoop_inv (allow : Bool) (Φ : PCNF) :
    ∀ (ss : List QResSpaceStep) (cfg : List QClause) (out : List QBFResStep)
      (idxMap : List Nat),
      qResSpaceValid allow Φ cfg ss = true →
      qbfStepsValid allow Φ [] out = true →
      idxMap.length = cfg.length →
      (∀ i, i < cfg.length → idxMap.getD i 0 < out.length ∧ out[idxMap.getD i 0]?.map QBFResStep.clause = cfg[i]?) →
      let res := qResBBToSeqLoop cfg out idxMap ss
      let cfgFin := qResSpaceRun cfg ss
      qbfStepsValid allow Φ [] res.1 = true ∧
      res.1.length ≤ out.length + ss.length ∧
      res.2.length = cfgFin.length ∧
      (∀ i, i < cfgFin.length → res.2.getD i 0 < res.1.length ∧
        res.1[res.2.getD i 0]?.map QBFResStep.clause = cfgFin[i]?) := by
  intro ss
  induction ss with
  | nil =>
      intro cfg out idxMap _ hout hlen hinv
      exact ⟨hout, Nat.le_refl _, hlen, hinv⟩
  | cons s ss ih =>
      intro cfg out idxMap hsv hout hlen hinv
      simp only [qResSpaceValid, Bool.and_eq_true] at hsv
      let st := stepQResBBToSeq cfg out idxMap s
      let cfg1 := s.next cfg
      have hstep : qbfStepsValid allow Φ [] st.1 = true ∧ st.1.length ≤ out.length + 1 ∧ st.2.length = cfg1.length ∧
          ∀ i, i < cfg1.length → st.2.getD i 0 < st.1.length ∧
            st.1[st.2.getD i 0]?.map QBFResStep.clause = cfg1[i]? := by
        cases s with
        | download c =>
            have hstepVal : (QBFResStep.axiomClause c).isValid allow Φ (out.map QBFResStep.clause) = true :=
              hsv.1
            have hout' : qbfStepsValid allow Φ [] (out ++ [.axiomClause c]) = true := by
              rw [qbfStepsValid_append_local, hout, Bool.true_and, List.nil_append]
              exact Bool.and_eq_true_iff.mpr ⟨hstepVal, rfl⟩
            refine ⟨hout', by simp [st, stepQResBBToSeq],
              by simp [st, stepQResBBToSeq, cfg1, QResSpaceStep.next, hlen], ?_⟩
            intro i hi
            have hi' : i < cfg.length + 1 := by
              simpa [cfg1, QResSpaceStep.next, List.length_append, List.length_singleton] using hi
            by_cases hilt : i < cfg.length
            · dsimp only [st, stepQResBBToSeq]
              rw [qbbGetD_append_left idxMap [out.length] (by rw [hlen]; exact hilt) 0]
              have hi0 := hinv i hilt
              refine ⟨by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
              dsimp only [cfg1, QResSpaceStep.next]
              rw [List.getElem?_append_left hi0.1, hi0.2, List.getElem?_append_left hilt]
            · have heq : i = cfg.length := by omega
              subst heq
              have hge : (idxMap ++ [out.length]).getD cfg.length 0 = out.length := by
                have hln : idxMap.length = cfg.length := hlen
                rw [← hln]; simp [qbbGetD_append_self]
              dsimp only [st, stepQResBBToSeq, cfg1, QResSpaceStep.next]
              rw [hge]
              refine ⟨by simp, ?_⟩
              rw [List.getElem?_append_right (Nat.le_refl out.length), Nat.sub_self,
                List.getElem?_append_right (Nat.le_refl cfg.length), Nat.sub_self]
              rfl
        | univRed u idx =>
            have hs1 := hsv.1
            dsimp only [QResSpaceStep.isValid] at hs1
            rcases hidx_opt : cfg[idx]? with _ | c₀ <;> rw [hidx_opt] at hs1
            · cases hs1
            · have hidx : idx < cfg.length := by
                by_contra hge
                rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hidx_opt; cases hidx_opt
              have hc₀_get : cfg.getD idx [] = c₀ := by
                rw [qbbGetD_eq_getElem cfg hidx []]
                exact Option.some.inj ((List.getElem?_eq_getElem hidx).symm.trans hidx_opt)
              have hinv_idx := hinv idx hidx
              rw [hidx_opt] at hinv_idx
              let k := idxMap.getD idx 0
              let cOut := univReduceClause u (cfg.getD idx [])
              let prevCl := out.map QBFResStep.clause
              have hk_prev : prevCl[k]? = some c₀ := by
                dsimp only [prevCl]; rw [List.getElem?_map]; exact hinv_idx.2
              simp only [Bool.and_eq_true] at hs1
              have hcOut_nt : isNonTaut cOut = true := by
                dsimp only [cOut]; rw [hc₀_get]; exact hs1.2
              have hstepVal : (QBFResStep.univRed u k cOut).isValid allow Φ prevCl = true := by
                dsimp only [QBFResStep.isValid]
                rw [hk_prev]
                simp only [Bool.and_eq_true, hs1.1.1, hs1.1.2, hcOut_nt, true_and, and_true,
                  List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
                refine ⟨fun l hl => ?_, fun l hl => ?_⟩
                · by_cases hlu : l.var = u
                  · exact Or.inl hlu
                  · exact Or.inr (by dsimp only [cOut]; rw [hc₀_get]; exact mem_univReduceClause.mpr ⟨hl, hlu⟩)
                · dsimp only [cOut] at hl; rw [hc₀_get] at hl
                  exact mem_univReduceClause.mp hl
              have hout' : qbfStepsValid allow Φ [] (out ++ [.univRed u k cOut]) = true := by
                rw [qbfStepsValid_append_local, hout, Bool.true_and, List.nil_append]
                exact Bool.and_eq_true_iff.mpr ⟨hstepVal, rfl⟩
              refine ⟨hout', by simp [st, stepQResBBToSeq],
                by simp [st, stepQResBBToSeq, cfg1, QResSpaceStep.next, hlen], ?_⟩
              intro i hi
              have hi' : i < cfg.length + 1 := by
                simpa [cfg1, QResSpaceStep.next, List.length_append, List.length_singleton] using hi
              by_cases hilt : i < cfg.length
              · dsimp only [st, stepQResBBToSeq]
                rw [qbbGetD_append_left idxMap [out.length] (by rw [hlen]; exact hilt) 0]
                have hi0 := hinv i hilt
                refine ⟨by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
                dsimp only [cfg1, QResSpaceStep.next]
                rw [List.getElem?_append_left hi0.1, hi0.2, List.getElem?_append_left hilt]
              · have heq : i = cfg.length := by omega
                subst heq
                have hge : (idxMap ++ [out.length]).getD cfg.length 0 = out.length := by
                  have hln : idxMap.length = cfg.length := hlen
                  rw [← hln]; simp [qbbGetD_append_self]
                dsimp only [st, stepQResBBToSeq, cfg1, QResSpaceStep.next]
                rw [hge]
                refine ⟨by simp, ?_⟩
                rw [List.getElem?_append_right (Nat.le_refl out.length), Nat.sub_self,
                  List.getElem?_append_right (Nat.le_refl cfg.length), Nat.sub_self]
                rfl
        | resolve piv iL iR =>
            have hs1 := hsv.1
            dsimp only [QResSpaceStep.isValid] at hs1
            rcases hL_opt : cfg[iL]? with _ | cL <;> rw [hL_opt] at hs1
            · cases hs1
            · rcases hR_opt : cfg[iR]? with _ | cR <;> rw [hR_opt] at hs1
              · cases hs1
              · have hiL : iL < cfg.length := by
                  by_contra hge
                  rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hL_opt; cases hL_opt
                have hiR : iR < cfg.length := by
                  by_contra hge
                  rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hR_opt; cases hR_opt
                have hcL_get : cfg.getD iL [] = cL := by
                  rw [qbbGetD_eq_getElem cfg hiL []]
                  exact Option.some.inj ((List.getElem?_eq_getElem hiL).symm.trans hL_opt)
                have hcR_get : cfg.getD iR [] = cR := by
                  rw [qbbGetD_eq_getElem cfg hiR []]
                  exact Option.some.inj ((List.getElem?_eq_getElem hiR).symm.trans hR_opt)
                have hinvL := hinv iL hiL; rw [hL_opt] at hinvL
                have hinvR := hinv iR hiR; rw [hR_opt] at hinvR
                let kL := idxMap.getD iL 0
                let kR := idxMap.getD iR 0
                let cOut := exactQResolvent (cfg.getD iL []) (cfg.getD iR []) piv
                let prevCl := out.map QBFResStep.clause
                simp only [Bool.and_eq_true] at hs1
                have hcOut_nt : isNonTaut cOut = true := by
                  dsimp only [cOut]; rw [hcL_get, hcR_get]; exact hs1.2
                have hL_prev : prevCl[kL]? = some cL := by
                  dsimp only [prevCl]; rw [List.getElem?_map]; exact hinvL.2
                have hR_prev : prevCl[kR]? = some cR := by
                  dsimp only [prevCl]; rw [List.getElem?_map]; exact hinvR.2
                have hstepVal : (QBFResStep.resolve piv kL kR cOut).isValid allow Φ prevCl = true := by
                  dsimp only [QBFResStep.isValid]
                  rw [hL_prev, hR_prev]
                  simp only [Bool.and_eq_true, hs1.1.1.1, hs1.1.1.2, hs1.1.2, hcOut_nt, true_and,
                    and_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
                  refine ⟨⟨fun l hl => ?_, fun l hl => ?_⟩, fun l hl => ?_⟩
                  · by_cases hlt : l = ⟨piv, true⟩
                    · exact Or.inl hlt
                    · exact Or.inr (by
                        dsimp only [cOut]; rw [hcL_get, hcR_get]
                        exact mem_exactQResolvent.mpr (Or.inl ⟨hl, hlt⟩))
                  · by_cases hlt : l = ⟨piv, false⟩
                    · exact Or.inl hlt
                    · exact Or.inr (by
                        dsimp only [cOut]; rw [hcL_get, hcR_get]
                        exact mem_exactQResolvent.mpr (Or.inr ⟨hl, hlt⟩))
                  · dsimp only [cOut] at hl; rw [hcL_get, hcR_get] at hl
                    exact mem_exactQResolvent.mp hl
                have hout' : qbfStepsValid allow Φ [] (out ++ [.resolve piv kL kR cOut]) = true := by
                  rw [qbfStepsValid_append_local, hout, Bool.true_and, List.nil_append]
                  exact Bool.and_eq_true_iff.mpr ⟨hstepVal, rfl⟩
                refine ⟨hout', by simp [st, stepQResBBToSeq],
                  by simp [st, stepQResBBToSeq, cfg1, QResSpaceStep.next, hlen], ?_⟩
                intro i hi
                have hi' : i < cfg.length + 1 := by
                  simpa [cfg1, QResSpaceStep.next, List.length_append, List.length_singleton] using hi
                by_cases hilt : i < cfg.length
                · dsimp only [st, stepQResBBToSeq]
                  rw [qbbGetD_append_left idxMap [out.length] (by rw [hlen]; exact hilt) 0]
                  have hi0 := hinv i hilt
                  refine ⟨by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
                  dsimp only [cfg1, QResSpaceStep.next]
                  rw [List.getElem?_append_left hi0.1, hi0.2, List.getElem?_append_left hilt]
                · have heq : i = cfg.length := by omega
                  subst heq
                  have hge : (idxMap ++ [out.length]).getD cfg.length 0 = out.length := by
                    have hln : idxMap.length = cfg.length := hlen
                    rw [← hln]; simp [qbbGetD_append_self]
                  dsimp only [st, stepQResBBToSeq, cfg1, QResSpaceStep.next]
                  rw [hge]
                  refine ⟨by simp, ?_⟩
                  rw [List.getElem?_append_right (Nat.le_refl out.length), Nat.sub_self,
                    List.getElem?_append_right (Nat.le_refl cfg.length), Nat.sub_self]
                  rfl
        | erase keep =>
            simp only [QResSpaceStep.isValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hsv
            refine ⟨hout, Nat.le_succ _,
              by simp [st, stepQResBBToSeq, cfg1, QResSpaceStep.next], ?_⟩
            intro i hi
            have hi' : i < keep.length := by simpa [cfg1, QResSpaceStep.next] using hi
            have hki : keep[i]'hi' < cfg.length := hsv.1.2 _ (List.getElem_mem hi')
            have hinvk := hinv (keep[i]'hi') hki
            refine ⟨?_, ?_⟩
            · dsimp only [st, stepQResBBToSeq]
              rw [qbbGetD_eq_getElem (keep.map (fun j => idxMap.getD j 0)) (by simp [hi']) 0, List.getElem_map]
              exact hinvk.1
            · dsimp only [st, stepQResBBToSeq, cfg1, QResSpaceStep.next]
              rw [qbbGetD_eq_getElem (keep.map (fun j => idxMap.getD j 0)) (by simp [hi']) 0,
                List.getElem_map, List.getElem?_map, List.getElem?_eq_getElem hi', Option.map_some,
                qbbGetD_eq_getElem cfg hki [], ← List.getElem?_eq_getElem hki]
              exact hinvk.2
      have ih' := ih (s.next cfg) st.1 st.2 hsv.2 hstep.1 hstep.2.2.1 hstep.2.2.2
      refine ⟨ih'.1, Nat.le_trans ih'.2.1 (by simp only [List.length_cons]; omega), ih'.2.2.1, ih'.2.2.2⟩

private def findEmptyIdxAux {α : Type} (p : α → Bool) : List α → Nat → Option Nat
  | [], _ => none
  | x :: xs, k => if p x then some k else findEmptyIdxAux p xs (k + 1)

private theorem findEmptyIdxAux_spec {α : Type} (p : α → Bool) (xs : List α) :
    ∀ k j, findEmptyIdxAux p xs k = some j → ∃ hlt : j - k < xs.length, k ≤ j ∧ p (xs[j - k]'hlt) = true := by
  induction xs with
  | nil => intro k j h; cases h
  | cons x xs ih =>
      intro k j h
      dsimp only [findEmptyIdxAux] at h
      split at h
      · rename_i hp
        injection h with hkj
        subst hkj
        exact ⟨by simp, le_refl _, by simpa using hp⟩
      · obtain ⟨hlt, hle, hp⟩ := ih (k + 1) j h
        have hlt' : j - k < (x :: xs).length := by simp only [List.length_cons]; omega
        refine ⟨hlt', by omega, ?_⟩
        have hsub : j - k = (j - (k + 1)) + 1 := by omega
        simpa [hsub] using hp

private theorem findEmptyIdxAux_some_of_exists {α : Type} (p : α → Bool) (xs : List α)
    (hx : ∃ x ∈ xs, p x = true) : ∀ k, (findEmptyIdxAux p xs k).isSome = true := by
  induction xs with
  | nil => rcases hx with ⟨_, h, _⟩; cases h
  | cons x xs ih =>
      intro k
      dsimp only [findEmptyIdxAux]
      split
      · rfl
      · rename_i hnx
        apply ih
        rcases hx with ⟨y, hy, hpy⟩
        rcases List.mem_cons.mp hy with rfl | hrest
        · rw [hpy] at hnx; cases hnx rfl
        · exact ⟨y, hrest, hpy⟩

private structure CompiledSeqQBF (allow : Bool) (Φ : PCNF) (maxLen : Nat) where
  out : List QBFResStep
  valid : qbfStepsValid allow Φ [] out = true
  nonempty : out ≠ []
  last_nil : (out.getLast nonempty).clause = []
  len_le : out.length ≤ maxLen

private def qResBBToSeqProofAux (allow : Bool) (Φ : PCNF) (steps : List QResSpaceStep)
    (hval : qResSpaceValid allow Φ [] steps = true) (hnil : [] ∈ qResSpaceRun [] steps) :
    CompiledSeqQBF allow Φ steps.length :=
  let res := qResBBToSeqLoop [] [] [] steps
  have hinv := qResBBToSeqLoop_inv allow Φ steps [] [] [] hval rfl rfl (fun _ hi => nomatch hi)
  let cfgFinal := qResSpaceRun [] steps
  have hex : ∃ c ∈ cfgFinal, c.isEmpty = true := ⟨[], hnil, rfl⟩
  have hsome := findEmptyIdxAux_some_of_exists (fun c : QClause => c.isEmpty) cfgFinal hex 0
  let iNil := (findEmptyIdxAux (fun c : QClause => c.isEmpty) cfgFinal 0).get hsome
  have hiNil_eq : findEmptyIdxAux (fun c : QClause => c.isEmpty) cfgFinal 0 = some iNil :=
    (Option.some_get hsome).symm
  let hiSpec := findEmptyIdxAux_spec (fun c : QClause => c.isEmpty) cfgFinal 0 iNil hiNil_eq
  have hiNil_lt : iNil < cfgFinal.length := by simpa using hiSpec.1
  have hnil_get : cfgFinal[iNil]'hiNil_lt = [] := by
    have he := hiSpec.2.2
    simp only [List.isEmpty_iff] at he
    exact he
  let kNil := res.2.getD iNil 0
  have hkInv := hinv.2.2.2 iNil hiNil_lt
  have hk_lt : kNil < res.1.length := hkInv.1
  have hk_cl : (res.1[kNil]'hk_lt).clause = [] := by
    have hm := hkInv.2
    rw [List.getElem?_eq_getElem hk_lt, Option.map_some, List.getElem?_eq_getElem hiNil_lt] at hm
    injection hm with hcl
    rw [hcl, hnil_get]
  let out := res.1.take (kNil + 1)
  have hlen : out.length = kNil + 1 := List.length_take_of_le (by omega)
  have hne : out ≠ [] := by
    intro he
    rw [he] at hlen
    cases hlen
  have hlast : (out.getLast hne).clause = [] := by
    rw [List.getLast_eq_getElem hne]
    have hidx : out.length - 1 = kNil := by omega
    have hk_out : kNil < out.length := by omega
    have hget_k : out[kNil]'hk_out = res.1[kNil]'hk_lt := by
      dsimp only [out]
      exact List.getElem_take
    have hget : out[out.length - 1]'(by omega) = out[kNil]'hk_out := by congr 1
    rw [hget, hget_k]
    exact hk_cl
  { out := out
    valid := qbfStepsValid_take (kNil + 1) [] res.1 hinv.1
    nonempty := hne
    last_nil := hlast
    len_le := by
      have hres : res.1.length ≤ steps.length := by simpa [List.length_nil, Nat.zero_add] using hinv.2.1
      omega }

/-- Compile any `QResSpaceProof Φ` into a sequential `QResProof Φ` of size `≤ π.length`
(choice-free `[propext, Quot.sound]`). -/
def QResSpaceProof.toQRes {Φ : PCNF} (π : QResSpaceProof Φ) : QResProof Φ :=
  let r := qResBBToSeqProofAux false Φ π.steps π.valid π.derives_nil
  { steps := r.out
    valid := r.valid
    nonempty := r.nonempty
    last_nil := r.last_nil }



/-- `QResSpaceProof.toQRes` produces a proof of size `≤ π.length`. -/
theorem qResSpace_to_qRes_size_le {Φ : PCNF} (π : QResSpaceProof Φ) :
    π.toQRes.size ≤ π.length :=
  (qResBBToSeqProofAux false Φ π.steps π.valid π.derives_nil).len_le

/-- Compile any `QUResSpaceProof Φ` into a sequential `QUResProof Φ` of size `≤ π.length`
(choice-free `[propext, Quot.sound]`). -/
def QUResSpaceProof.toQURes {Φ : PCNF} (π : QUResSpaceProof Φ) : QUResProof Φ :=
  let r := qResBBToSeqProofAux true Φ π.steps π.valid π.derives_nil
  { steps := r.out
    valid := r.valid
    nonempty := r.nonempty
    last_nil := r.last_nil }

/-- `QUResSpaceProof.toQURes` produces a proof of size `≤ π.length`. -/
theorem quResSpace_to_quRes_size_le {Φ : PCNF} (π : QUResSpaceProof Φ) :
    π.toQURes.size ≤ π.length :=
  (qResBBToSeqProofAux true Φ π.steps π.valid π.derives_nil).len_le

/-- **Soundness of Blackboard `Q-Res` Space (`[propext, Quot.sound]`):**
Every valid `QResSpaceProof Φ` certifies `evalPCNF Φ = false`. -/
theorem qResSpace_sound {Φ : PCNF} (π : QResSpaceProof Φ) : evalPCNF Φ = false :=
  qres_sound π.toQRes

/-- **Soundness of Blackboard `QU-Res` Space (`[propext, Quot.sound]`):**
Every valid `QUResSpaceProof Φ` certifies `evalPCNF Φ = false`. -/
theorem quResSpace_sound {Φ : PCNF} (π : QUResSpaceProof Φ) : evalPCNF Φ = false :=
  qures_sound π.toQURes

/-- **Causal Strategy Extraction for Blackboard `Q-Res`:**
Every `QResSpaceProof Φ` yields an explicit winning universal countermodel strategy for `Φ`. -/
theorem qResSpace_extracts_winning_strategy {Φ : PCNF} (π : QResSpaceProof Φ) :
    (extractQResStrategy π.toQRes).falsifies :=
  qres_extracts_winning_strategy π.toQRes

/-! ### Expansion-Based Blackboard Space (`ForallExpSpaceProof`) -/

/-- Configurational blackboard `∀Exp+Res` refutation of `Φ`: fixes annotated variables
`annVars`, matrix instantiations `instantiations`, and a propositional `ResConfigProof` of the
expanded CNF formula. -/
structure ForallExpSpaceProof (Φ : PCNF) where
  annVars : List AnnVar
  instantiations : List (QClause × List (Nat × Bool))
  configProof : ResConfigProof (expandedCNF Φ annVars instantiations)

/-- Step count (time) of a `ForallExpSpaceProof`. -/
def ForallExpSpaceProof.length {Φ : PCNF} (π : ForallExpSpaceProof Φ) : Nat :=
  π.configProof.length

/-- Clause space `max_t |𝕄_t|` of a `ForallExpSpaceProof`. -/
def ForallExpSpaceProof.clauseSpace {Φ : PCNF} (π : ForallExpSpaceProof Φ) : Nat :=
  π.configProof.clauseSpace

/-- Variable space `max_t |vars(𝕄_t)|` of a `ForallExpSpaceProof`. -/
def ForallExpSpaceProof.varSpace {Φ : PCNF} (π : ForallExpSpaceProof Φ) : Nat :=
  π.configProof.varSpace

/-- Total literal space `max_t ∑_{C ∈ 𝕄_t} |C|` of a `ForallExpSpaceProof`. -/
def ForallExpSpaceProof.totalSpace {Φ : PCNF} (π : ForallExpSpaceProof Φ) : Nat :=
  π.configProof.totalSpace

/-- Maximum clause width across all configurations of a `ForallExpSpaceProof`. -/
def ForallExpSpaceProof.maxWidth {Φ : PCNF} (π : ForallExpSpaceProof Φ) : Nat :=
  π.configProof.maxWidth

/-- Every `ForallExpSpaceProof` uses clause space at least `1`. -/
theorem ForallExpSpaceProof.one_le_clauseSpace {Φ : PCNF} (π : ForallExpSpaceProof Φ) :
    1 ≤ π.clauseSpace :=
  one_le_resConfig_clauseSpace π.configProof

/-- Clause space never exceeds `totalSpace + 1` in `ForallExpSpaceProof`. -/
theorem ForallExpSpaceProof.clauseSpace_le_totalSpace_add_one {Φ : PCNF}
    (π : ForallExpSpaceProof Φ) : π.clauseSpace ≤ π.totalSpace + 1 :=
  resConfig_clauseSpace_le_total_add_one π.configProof

/-- Compile any `ForallExpSpaceProof Φ` into a sequential `ForallExpResProof Φ` of size
`≤ π.length + 1`. -/
def ForallExpSpaceProof.toForallExpRes {Φ : PCNF} (π : ForallExpSpaceProof Φ) :
    ForallExpResProof Φ where
  annVars := π.annVars
  instantiations := π.instantiations
  dagProof := resConfig_to_dagRes π.configProof

/-- Size and width bounds for `ForallExpSpaceProof.toForallExpRes`. -/
theorem forallExpSpace_to_forallExpRes_spec {Φ : PCNF} (π : ForallExpSpaceProof Φ) :
    π.toForallExpRes.size ≤ π.length + 1 :=
  (resConfig_to_dagRes_spec π.configProof).1

/-- **Soundness of Blackboard `∀Exp+Res` Space (`[propext, Quot.sound]`):**
Every valid `ForallExpSpaceProof Φ` certifies `evalPCNF Φ = false`. -/
theorem forallExpSpace_sound {Φ : PCNF} (π : ForallExpSpaceProof Φ) : evalPCNF Φ = false :=
  forallExpRes_sound π.toForallExpRes

/-- Compile any sequential `ForallExpResProof Φ` into a `ForallExpSpaceProof Φ` of step count
`≤ π.size` and clause space `≤ π.size`. -/
def ForallExpResProof.toForallExpSpace {Φ : PCNF} (π : ForallExpResProof Φ) :
    ForallExpSpaceProof Φ :=
  let b := dagRes_to_resConfig_bundle π.dagProof
  { annVars := π.annVars
    instantiations := π.instantiations
    configProof := b.1 }

/-- Step-count and clause-space bounds for `ForallExpResProof.toForallExpSpace`. -/
theorem forallExpRes_to_forallExpSpace_spec {Φ : PCNF} (π : ForallExpResProof Φ) :
    (ForallExpResProof.toForallExpSpace π).length ≤ π.size ∧
    (ForallExpResProof.toForallExpSpace π).clauseSpace ≤ π.size :=
  let b := dagRes_to_resConfig_bundle π.dagProof
  ⟨b.2.1, b.2.2.1⟩

/-! ### Long-Distance Q-Resolution Blackboard Space (`LDQResSpaceProof`) -/

/-- Sequential blackboard transition step for Long-Distance Q-Resolution (`LD-Q-Res`). -/
inductive LDQResSpaceStep where
  | download (c : QClause)
  | univRed (u idx : Nat)
  | ldResolve (piv iL iR : Nat)
  | erase (keep : List Nat)
  deriving DecidableEq, Repr

/-- Apply a single `LDQResSpaceStep` to active `LDClause` blackboard configuration `cfg`. -/
def LDQResSpaceStep.next (cfg : List LDClause) : LDQResSpaceStep → List LDClause
  | .download c => cfg ++ [normLDClause (ldClauseFromQClause c)]
  | .univRed u idx => cfg ++ [(cfg.getD idx []).filter (fun l => l.var != u)]
  | .ldResolve piv iL iR => cfg ++ [ldMergeClauses (cfg.getD iL []) (cfg.getD iR []) piv]
  | .erase keep => keep.map (fun i => cfg.getD i [])

/-- Computable local validity predicate for `LDQResSpaceStep` against `Φ`. -/
def LDQResSpaceStep.isValid (Φ : PCNF) (cfg : List LDClause) : LDQResSpaceStep → Bool
  | .download c => decide (c ∈ Φ.matrix) && isNonTaut c
  | .univRed u idx =>
      match cfg[idx]? with
      | none => false
      | some c₀ =>
          isUnivVar Φ.qprefix u &&
          c₀.all (fun l => !isExistVar Φ.qprefix l.var ||
            decide (levelOf Φ.qprefix l.var < levelOf Φ.qprefix u))
  | .ldResolve piv iL iR =>
      match cfg[iL]?, cfg[iR]? with
      | some cL, some cR =>
          isExistVar Φ.qprefix piv &&
          decide (⟨piv, .pos⟩ ∈ cL) &&
          decide (⟨piv, .neg⟩ ∈ cR) &&
          cL.all (fun l => l.var != piv || l.pol == .pos) &&
          cR.all (fun l => l.var != piv || l.pol == .neg) &&
          ldResolveCompat Φ.qprefix piv cL cR
      | _, _ => false
  | .erase keep => decide keep.Nodup && keep.all (fun i => decide (i < cfg.length))

/-- Final `LDClause` configuration reached after executing `LDQResSpaceStep`s. -/
def ldResSpaceRun (cfg : List LDClause) : List LDQResSpaceStep → List LDClause
  | [] => cfg
  | s :: ss => ldResSpaceRun (s.next cfg) ss

/-- Trace of all `LDClause` configurations `[𝕄₀, ..., 𝕄_T]`. -/
def ldResSpaceTrace (cfg : List LDClause) : List LDQResSpaceStep → List (List LDClause)
  | [] => [cfg]
  | s :: ss => cfg :: ldResSpaceTrace (s.next cfg) ss

/-- Sequential validity checker for `LDQResSpaceStep`s. -/
def ldResSpaceValid (Φ : PCNF) (cfg : List LDClause) : List LDQResSpaceStep → Bool
  | [] => true
  | s :: ss => s.isValid Φ cfg && ldResSpaceValid Φ (s.next cfg) ss

/-- `ldResSpaceRun` distributes over step concatenation. -/
theorem ldResSpaceRun_append (cfg : List LDClause) (s₁ s₂ : List LDQResSpaceStep) :
    ldResSpaceRun cfg (s₁ ++ s₂) = ldResSpaceRun (ldResSpaceRun cfg s₁) s₂ := by
  induction s₁ generalizing cfg with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, ldResSpaceRun, ih]

/-- `ldResSpaceValid` splits across step concatenation. -/
theorem ldResSpaceValid_append (Φ : PCNF) (cfg : List LDClause) (s₁ s₂ : List LDQResSpaceStep) :
    ldResSpaceValid Φ cfg (s₁ ++ s₂) =
      (ldResSpaceValid Φ cfg s₁ && ldResSpaceValid Φ (ldResSpaceRun cfg s₁) s₂) := by
  induction s₁ generalizing cfg with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, ldResSpaceValid, ldResSpaceRun, ih, Bool.and_assoc]

/-- Trace membership splitting across `s₁ ++ s₂`. -/
theorem mem_ldResSpaceTrace_append (cfg : List LDClause) (s₁ s₂ : List LDQResSpaceStep)
    {m : List LDClause} (hm : m ∈ ldResSpaceTrace cfg (s₁ ++ s₂)) :
    m ∈ ldResSpaceTrace cfg s₁ ∨ m ∈ ldResSpaceTrace (ldResSpaceRun cfg s₁) s₂ := by
  induction s₁ generalizing cfg with
  | nil => exact Or.inr hm
  | cons s ss ih =>
      simp only [List.cons_append, ldResSpaceTrace] at hm
      rcases List.mem_cons.mp hm with rfl | hrest
      · exact Or.inl List.mem_cons_self
      · rcases ih (s.next cfg) hrest with h1 | h2
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr h2

/-- `ldResSpaceRun cfg ss` always belongs to `ldResSpaceTrace cfg ss`. -/
theorem ldResSpaceRun_mem_trace (cfg : List LDClause) (ss : List LDQResSpaceStep) :
    ldResSpaceRun cfg ss ∈ ldResSpaceTrace cfg ss := by
  induction ss generalizing cfg with
  | nil => exact List.mem_cons_self
  | cons s ss ih => exact List.mem_cons_of_mem _ (ih (s.next cfg))

/-- Maximum clause space along `ldResSpaceTrace cfg ss`. -/
def ldResSpaceTraceClauseSpace (cfg : List LDClause) (ss : List LDQResSpaceStep) : Nat :=
  (ldResSpaceTrace cfg ss).foldl (fun acc m => max acc (ldCfgClauseSpace m)) 0

/-- Maximum total literal space along `ldResSpaceTrace cfg ss`. -/
def ldResSpaceTraceTotalSpace (cfg : List LDClause) (ss : List LDQResSpaceStep) : Nat :=
  (ldResSpaceTrace cfg ss).foldl (fun acc m => max acc (ldCfgTotalSpace m)) 0

/-- Uniform upper bound for `ldResSpaceTraceClauseSpace`. -/
theorem ldResSpaceTraceClauseSpace_le (cfg : List LDClause) (ss : List LDQResSpaceStep) (B : Nat)
    (h : ∀ m ∈ ldResSpaceTrace cfg ss, ldCfgClauseSpace m ≤ B) :
    ldResSpaceTraceClauseSpace cfg ss ≤ B :=
  foldl_max_le_qbb ldCfgClauseSpace (ldResSpaceTrace cfg ss) 0 B (Nat.zero_le B) h

/-- Uniform upper bound for `ldResSpaceTraceTotalSpace`. -/
theorem ldResSpaceTraceTotalSpace_le (cfg : List LDClause) (ss : List LDQResSpaceStep) (B : Nat)
    (h : ∀ m ∈ ldResSpaceTrace cfg ss, ldCfgTotalSpace m ≤ B) :
    ldResSpaceTraceTotalSpace cfg ss ≤ B :=
  foldl_max_le_qbb ldCfgTotalSpace (ldResSpaceTrace cfg ss) 0 B (Nat.zero_le B) h

/-- Sequential blackboard `LD-Q-Res` refutation of `Φ` starting from `𝕄₀ = []`. -/
structure LDQResSpaceProof (Φ : PCNF) where
  steps : List LDQResSpaceStep
  valid : ldResSpaceValid Φ [] steps = true
  derives_nil : [] ∈ ldResSpaceRun [] steps

/-- Step count (time) of an `LDQResSpaceProof`. -/
def LDQResSpaceProof.length {Φ : PCNF} (π : LDQResSpaceProof Φ) : Nat :=
  π.steps.length

/-- Clause space `max_t |𝕄_t|` of an `LDQResSpaceProof`. -/
def LDQResSpaceProof.clauseSpace {Φ : PCNF} (π : LDQResSpaceProof Φ) : Nat :=
  ldResSpaceTraceClauseSpace [] π.steps

/-- Total literal space `max_t ∑_{C ∈ 𝕄_t} |C|` of an `LDQResSpaceProof`. -/
def LDQResSpaceProof.totalSpace {Φ : PCNF} (π : LDQResSpaceProof Φ) : Nat :=
  ldResSpaceTraceTotalSpace [] π.steps

/-- Every configuration in `ldResSpaceTrace [] π.steps` has clause space `≤ π.clauseSpace`. -/
theorem ldCfgClauseSpace_le_ldResSpace_clauseSpace {Φ : PCNF} (π : LDQResSpaceProof Φ)
    {m : List LDClause} (hm : m ∈ ldResSpaceTrace [] π.steps) :
    ldCfgClauseSpace m ≤ π.clauseSpace :=
  mem_le_foldl_max_qbb ldCfgClauseSpace hm 0

/-- Every configuration in `ldResSpaceTrace [] π.steps` has total space `≤ π.totalSpace`. -/
theorem ldCfgTotalSpace_le_ldResSpace_totalSpace {Φ : PCNF} (π : LDQResSpaceProof Φ)
    {m : List LDClause} (hm : m ∈ ldResSpaceTrace [] π.steps) :
    ldCfgTotalSpace m ≤ π.totalSpace :=
  mem_le_foldl_max_qbb ldCfgTotalSpace hm 0

/-- Every `LDQResSpaceProof` uses clause space at least `1`. -/
theorem LDQResSpaceProof.one_le_clauseSpace {Φ : PCNF} (π : LDQResSpaceProof Φ) :
    1 ≤ π.clauseSpace := by
  have hmem := ldResSpaceRun_mem_trace [] π.steps
  have hle := ldCfgClauseSpace_le_ldResSpace_clauseSpace π hmem
  have hpos : 1 ≤ ldCfgClauseSpace (ldResSpaceRun [] π.steps) := by
    dsimp only [ldCfgClauseSpace]
    exact Finset.card_pos.mpr ⟨ldClauseSet [], List.mem_toFinset.mpr (List.mem_map.mpr ⟨[], π.derives_nil, rfl⟩)⟩
  exact Nat.le_trans hpos hle

/-- Clause space never exceeds `totalSpace + 1` in `LDQResSpaceProof`. -/
theorem LDQResSpaceProof.clauseSpace_le_totalSpace_add_one {Φ : PCNF} (π : LDQResSpaceProof Φ) :
    π.clauseSpace ≤ π.totalSpace + 1 := by
  apply ldResSpaceTraceClauseSpace_le
  intro m hm
  exact Nat.le_trans (ldCfgClauseSpace_le_total_add_one m)
    (Nat.add_le_add_right (ldCfgTotalSpace_le_ldResSpace_totalSpace π hm) 1)

private theorem ldStepsValid_append_local (Φ : PCNF) (prev : List LDClause) (s₁ s₂ : List LDStep) :
    ldStepsValid Φ prev (s₁ ++ s₂) =
      (ldStepsValid Φ prev s₁ && ldStepsValid Φ (prev ++ s₁.map LDStep.clause) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp [ldStepsValid]
  | cons s ss ih =>
      simp only [List.cons_append, ldStepsValid, ih, List.map_cons, List.append_assoc,
        List.singleton_append, Bool.and_assoc]
      rfl

private theorem ldStepsValid_take {Φ : PCNF} :
    ∀ (k : Nat) (prev : List LDClause) (ss : List LDStep), ldStepsValid Φ prev ss = true →
      ldStepsValid Φ prev (ss.take k) = true
  | 0, _, _, _ => rfl
  | _ + 1, _, [], _ => rfl
  | k + 1, prev, s :: ss, hv => by
      simp only [ldStepsValid, Bool.and_eq_true, List.take_succ_cons] at hv ⊢
      exact ⟨hv.1, ldStepsValid_take k (prev ++ [s.clause]) ss hv.2⟩

private def stepLDQResBBToSeq (cfg : List LDClause) (out : List LDStep)
    (idxMap : List Nat) : LDQResSpaceStep → List LDStep × List Nat
  | .download c => (out ++ [.axiomClause c], idxMap ++ [out.length])
  | .univRed u idx =>
      let c₀ := cfg.getD idx []
      let k := idxMap.getD idx 0
      (out ++ [.univRed u k (c₀.filter (fun l => l.var != u))], idxMap ++ [out.length])
  | .ldResolve piv iL iR =>
      let cL := cfg.getD iL []
      let cR := cfg.getD iR []
      let kL := idxMap.getD iL 0
      let kR := idxMap.getD iR 0
      (out ++ [.ldResolve piv kL kR (ldMergeClauses cL cR piv)], idxMap ++ [out.length])
  | .erase keep => (out, keep.map (fun i => idxMap.getD i 0))

private def ldResBBToSeqLoop (cfg : List LDClause) (out : List LDStep)
    (idxMap : List Nat) : List LDQResSpaceStep → List LDStep × List Nat
  | [] => (out, idxMap)
  | s :: ss =>
      let res := stepLDQResBBToSeq cfg out idxMap s
      ldResBBToSeqLoop (s.next cfg) res.1 res.2 ss

private theorem ldResBBToSeqLoop_inv (Φ : PCNF) :
    ∀ (ss : List LDQResSpaceStep) (cfg : List LDClause) (out : List LDStep)
      (idxMap : List Nat),
      ldResSpaceValid Φ cfg ss = true →
      ldStepsValid Φ [] out = true →
      idxMap.length = cfg.length →
      (∀ i, i < cfg.length → idxMap.getD i 0 < out.length ∧ out[idxMap.getD i 0]?.map LDStep.clause = cfg[i]?) →
      let res := ldResBBToSeqLoop cfg out idxMap ss
      let cfgFin := ldResSpaceRun cfg ss
      ldStepsValid Φ [] res.1 = true ∧
      res.1.length ≤ out.length + ss.length ∧
      res.2.length = cfgFin.length ∧
      (∀ i, i < cfgFin.length → res.2.getD i 0 < res.1.length ∧
        res.1[res.2.getD i 0]?.map LDStep.clause = cfgFin[i]?) := by
  intro ss
  induction ss with
  | nil =>
      intro cfg out idxMap _ hout hlen hinv
      exact ⟨hout, Nat.le_refl _, hlen, hinv⟩
  | cons s ss ih =>
      intro cfg out idxMap hsv hout hlen hinv
      simp only [ldResSpaceValid, Bool.and_eq_true] at hsv
      let st := stepLDQResBBToSeq cfg out idxMap s
      let cfg1 := s.next cfg
      have hstep : ldStepsValid Φ [] st.1 = true ∧ st.1.length ≤ out.length + 1 ∧ st.2.length = cfg1.length ∧
          ∀ i, i < cfg1.length → st.2.getD i 0 < st.1.length ∧ st.1[st.2.getD i 0]?.map LDStep.clause = cfg1[i]? := by
        cases s with
        | download c =>
            have hstepVal : (LDStep.axiomClause c).isValid Φ (out.map LDStep.clause) = true := hsv.1
            have hout' : ldStepsValid Φ [] (out ++ [.axiomClause c]) = true := by
              rw [ldStepsValid_append_local, hout, Bool.true_and, List.nil_append]
              exact Bool.and_eq_true_iff.mpr ⟨hstepVal, rfl⟩
            refine ⟨hout', by simp [st, stepLDQResBBToSeq],
              by simp [st, stepLDQResBBToSeq, cfg1, LDQResSpaceStep.next, hlen], ?_⟩
            intro i hi
            have hi' : i < cfg.length + 1 := by
              simpa [cfg1, LDQResSpaceStep.next, List.length_append, List.length_singleton] using hi
            by_cases hilt : i < cfg.length
            · dsimp only [st, stepLDQResBBToSeq]
              rw [qbbGetD_append_left idxMap [out.length] (by rw [hlen]; exact hilt) 0]
              have hi0 := hinv i hilt
              refine ⟨by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
              dsimp only [cfg1, LDQResSpaceStep.next]
              rw [List.getElem?_append_left hi0.1, hi0.2, List.getElem?_append_left hilt]
            · have heq : i = cfg.length := by omega
              subst heq
              have hge : (idxMap ++ [out.length]).getD cfg.length 0 = out.length := by
                have hln : idxMap.length = cfg.length := hlen
                rw [← hln]; simp [qbbGetD_append_self]
              dsimp only [st, stepLDQResBBToSeq, cfg1, LDQResSpaceStep.next]
              rw [hge]
              refine ⟨by simp, ?_⟩
              rw [List.getElem?_append_right (Nat.le_refl out.length), Nat.sub_self,
                List.getElem?_append_right (Nat.le_refl cfg.length), Nat.sub_self]
              rfl
        | univRed u idx =>
            have hs1 := hsv.1
            dsimp only [LDQResSpaceStep.isValid] at hs1
            rcases hidx_opt : cfg[idx]? with _ | c₀ <;> rw [hidx_opt] at hs1
            · cases hs1
            · have hidx : idx < cfg.length := by
                by_contra hge
                rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hidx_opt; cases hidx_opt
              have hc₀_get : cfg.getD idx [] = c₀ := by
                rw [qbbGetD_eq_getElem cfg hidx []]
                exact Option.some.inj ((List.getElem?_eq_getElem hidx).symm.trans hidx_opt)
              have hinv_idx := hinv idx hidx
              rw [hidx_opt] at hinv_idx
              let k := idxMap.getD idx 0
              let cOut := (cfg.getD idx []).filter (fun l => l.var != u)
              let prevCl := out.map LDStep.clause
              have hk_prev : prevCl[k]? = some c₀ := by
                dsimp only [prevCl]; rw [List.getElem?_map]; exact hinv_idx.2
              have hstepVal : (LDStep.univRed u k cOut).isValid Φ prevCl = true := by
                dsimp only [LDStep.isValid]
                rw [hk_prev, Bool.and_eq_true]
                exact ⟨hs1, decide_eq_true (congrArg (List.filter _) hc₀_get)⟩
              have hout' : ldStepsValid Φ [] (out ++ [.univRed u k cOut]) = true := by
                rw [ldStepsValid_append_local, hout, Bool.true_and, List.nil_append]
                exact Bool.and_eq_true_iff.mpr ⟨hstepVal, rfl⟩
              refine ⟨hout', by simp [st, stepLDQResBBToSeq],
                by simp [st, stepLDQResBBToSeq, cfg1, LDQResSpaceStep.next, hlen], ?_⟩
              intro i hi
              have hi' : i < cfg.length + 1 := by
                simpa [cfg1, LDQResSpaceStep.next, List.length_append, List.length_singleton] using hi
              by_cases hilt : i < cfg.length
              · dsimp only [st, stepLDQResBBToSeq]
                rw [qbbGetD_append_left idxMap [out.length] (by rw [hlen]; exact hilt) 0]
                have hi0 := hinv i hilt
                refine ⟨by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
                dsimp only [cfg1, LDQResSpaceStep.next]
                rw [List.getElem?_append_left hi0.1, hi0.2, List.getElem?_append_left hilt]
              · have heq : i = cfg.length := by omega
                subst heq
                have hge : (idxMap ++ [out.length]).getD cfg.length 0 = out.length := by
                  have hln : idxMap.length = cfg.length := hlen
                  rw [← hln]; simp [qbbGetD_append_self]
                dsimp only [st, stepLDQResBBToSeq, cfg1, LDQResSpaceStep.next]
                rw [hge]
                refine ⟨by simp, ?_⟩
                rw [List.getElem?_append_right (Nat.le_refl out.length), Nat.sub_self,
                  List.getElem?_append_right (Nat.le_refl cfg.length), Nat.sub_self]
                rfl
        | ldResolve piv iL iR =>
            have hs1 := hsv.1
            dsimp only [LDQResSpaceStep.isValid] at hs1
            rcases hL_opt : cfg[iL]? with _ | cL <;> rw [hL_opt] at hs1
            · cases hs1
            · rcases hR_opt : cfg[iR]? with _ | cR <;> rw [hR_opt] at hs1
              · cases hs1
              · have hiL : iL < cfg.length := by
                  by_contra hge
                  rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hL_opt; cases hL_opt
                have hiR : iR < cfg.length := by
                  by_contra hge
                  rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hR_opt; cases hR_opt
                have hcL_get : cfg.getD iL [] = cL := by
                  rw [qbbGetD_eq_getElem cfg hiL []]
                  exact Option.some.inj ((List.getElem?_eq_getElem hiL).symm.trans hL_opt)
                have hcR_get : cfg.getD iR [] = cR := by
                  rw [qbbGetD_eq_getElem cfg hiR []]
                  exact Option.some.inj ((List.getElem?_eq_getElem hiR).symm.trans hR_opt)
                have hinvL := hinv iL hiL; rw [hL_opt] at hinvL
                have hinvR := hinv iR hiR; rw [hR_opt] at hinvR
                let kL := idxMap.getD iL 0
                let kR := idxMap.getD iR 0
                let cOut := ldMergeClauses (cfg.getD iL []) (cfg.getD iR []) piv
                let prevCl := out.map LDStep.clause
                have hL_prev : prevCl[kL]? = some cL := by
                  dsimp only [prevCl]; rw [List.getElem?_map]; exact hinvL.2
                have hR_prev : prevCl[kR]? = some cR := by
                  dsimp only [prevCl]; rw [List.getElem?_map]; exact hinvR.2
                have hstepVal : (LDStep.ldResolve piv kL kR cOut).isValid Φ prevCl = true := by
                  dsimp only [LDStep.isValid]
                  rw [hL_prev, hR_prev, Bool.and_eq_true]
                  exact ⟨hs1, decide_eq_true (by dsimp only [cOut]; rw [hcL_get, hcR_get])⟩
                have hout' : ldStepsValid Φ [] (out ++ [.ldResolve piv kL kR cOut]) = true := by
                  rw [ldStepsValid_append_local, hout, Bool.true_and, List.nil_append]
                  exact Bool.and_eq_true_iff.mpr ⟨hstepVal, rfl⟩
                refine ⟨hout', by simp [st, stepLDQResBBToSeq],
                  by simp [st, stepLDQResBBToSeq, cfg1, LDQResSpaceStep.next, hlen], ?_⟩
                intro i hi
                have hi' : i < cfg.length + 1 := by
                  simpa [cfg1, LDQResSpaceStep.next, List.length_append, List.length_singleton] using hi
                by_cases hilt : i < cfg.length
                · dsimp only [st, stepLDQResBBToSeq]
                  rw [qbbGetD_append_left idxMap [out.length] (by rw [hlen]; exact hilt) 0]
                  have hi0 := hinv i hilt
                  refine ⟨by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
                  dsimp only [cfg1, LDQResSpaceStep.next]
                  rw [List.getElem?_append_left hi0.1, hi0.2, List.getElem?_append_left hilt]
                · have heq : i = cfg.length := by omega
                  subst heq
                  have hge : (idxMap ++ [out.length]).getD cfg.length 0 = out.length := by
                    have hln : idxMap.length = cfg.length := hlen
                    rw [← hln]; simp [qbbGetD_append_self]
                  dsimp only [st, stepLDQResBBToSeq, cfg1, LDQResSpaceStep.next]
                  rw [hge]
                  refine ⟨by simp, ?_⟩
                  rw [List.getElem?_append_right (Nat.le_refl out.length), Nat.sub_self,
                    List.getElem?_append_right (Nat.le_refl cfg.length), Nat.sub_self]
                  rfl
        | erase keep =>
            simp only [LDQResSpaceStep.isValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hsv
            refine ⟨hout, Nat.le_succ _,
              by simp [st, stepLDQResBBToSeq, cfg1, LDQResSpaceStep.next], ?_⟩
            intro i hi
            have hi' : i < keep.length := by simpa [cfg1, LDQResSpaceStep.next] using hi
            have hki : keep[i]'hi' < cfg.length := hsv.1.2 _ (List.getElem_mem hi')
            have hinvk := hinv (keep[i]'hi') hki
            refine ⟨?_, ?_⟩
            · dsimp only [st, stepLDQResBBToSeq]
              rw [qbbGetD_eq_getElem (keep.map (fun j => idxMap.getD j 0)) (by simp [hi']) 0, List.getElem_map]
              exact hinvk.1
            · dsimp only [st, stepLDQResBBToSeq, cfg1, LDQResSpaceStep.next]
              rw [qbbGetD_eq_getElem (keep.map (fun j => idxMap.getD j 0)) (by simp [hi']) 0,
                List.getElem_map, List.getElem?_map, List.getElem?_eq_getElem hi', Option.map_some,
                qbbGetD_eq_getElem cfg hki [], ← List.getElem?_eq_getElem hki]
              exact hinvk.2
      have ih' := ih (s.next cfg) st.1 st.2 hsv.2 hstep.1 hstep.2.2.1 hstep.2.2.2
      refine ⟨ih'.1, Nat.le_trans ih'.2.1 (by simp only [List.length_cons]; omega), ih'.2.2.1, ih'.2.2.2⟩

private structure CompiledSeqLDQ (Φ : PCNF) (maxLen : Nat) where
  out : List LDStep
  valid : ldStepsValid Φ [] out = true
  nonempty : out ≠ []
  last_nil : (out.getLast nonempty).clause = []
  len_le : out.length ≤ maxLen

private def ldResBBToSeqProofAux (Φ : PCNF) (steps : List LDQResSpaceStep)
    (hval : ldResSpaceValid Φ [] steps = true) (hnil : [] ∈ ldResSpaceRun [] steps) :
    CompiledSeqLDQ Φ steps.length :=
  let res := ldResBBToSeqLoop [] [] [] steps
  have hinv := ldResBBToSeqLoop_inv Φ steps [] [] [] hval rfl rfl (fun _ hi => nomatch hi)
  let cfgFinal := ldResSpaceRun [] steps
  have hex : ∃ c ∈ cfgFinal, c.isEmpty = true := ⟨[], hnil, rfl⟩
  have hsome := findEmptyIdxAux_some_of_exists (fun c : LDClause => c.isEmpty) cfgFinal hex 0
  let iNil := (findEmptyIdxAux (fun c : LDClause => c.isEmpty) cfgFinal 0).get hsome
  have hiNil_eq : findEmptyIdxAux (fun c : LDClause => c.isEmpty) cfgFinal 0 = some iNil :=
    (Option.some_get hsome).symm
  let hiSpec := findEmptyIdxAux_spec (fun c : LDClause => c.isEmpty) cfgFinal 0 iNil hiNil_eq
  have hiNil_lt : iNil < cfgFinal.length := by simpa using hiSpec.1
  have hnil_get : cfgFinal[iNil]'hiNil_lt = [] := by
    have he := hiSpec.2.2
    simp only [List.isEmpty_iff] at he
    exact he
  let kNil := res.2.getD iNil 0
  have hkInv := hinv.2.2.2 iNil hiNil_lt
  have hk_lt : kNil < res.1.length := hkInv.1
  have hk_cl : (res.1[kNil]'hk_lt).clause = [] := by
    have hm := hkInv.2
    rw [List.getElem?_eq_getElem hk_lt, Option.map_some, List.getElem?_eq_getElem hiNil_lt] at hm
    injection hm with hcl
    rw [hcl, hnil_get]
  let out := res.1.take (kNil + 1)
  have hlen : out.length = kNil + 1 := List.length_take_of_le (by omega)
  have hne : out ≠ [] := by
    intro he; rw [he] at hlen; cases hlen
  have hlast : (out.getLast hne).clause = [] := by
    rw [List.getLast_eq_getElem hne]
    have hidx : out.length - 1 = kNil := by omega
    have hk_out : kNil < out.length := by omega
    have hget_k : out[kNil]'hk_out = res.1[kNil]'hk_lt := by
      dsimp only [out]; exact List.getElem_take
    have hget : out[out.length - 1]'(by omega) = out[kNil]'hk_out := by congr 1
    rw [hget, hget_k]
    exact hk_cl
  { out := out
    valid := ldStepsValid_take (kNil + 1) [] res.1 hinv.1
    nonempty := hne
    last_nil := hlast
    len_le := by
      have hres : res.1.length ≤ steps.length := by simpa [List.length_nil, Nat.zero_add] using hinv.2.1
      omega }

/-- Compile any `LDQResSpaceProof Φ` into a sequential `LDQResProof Φ` of size `≤ π.length`
(choice-free `[propext, Quot.sound]`). -/
def LDQResSpaceProof.toLDQRes {Φ : PCNF} (π : LDQResSpaceProof Φ) : LDQResProof Φ :=
  let r := ldResBBToSeqProofAux Φ π.steps π.valid π.derives_nil
  { steps := r.out
    nonempty := r.nonempty
    valid := r.valid
    concludes_empty := r.last_nil }

/-- Size bound `π.toLDQRes.size ≤ π.length` for `LDQResSpaceProof.toLDQRes`. -/
theorem ldQResSpace_to_ldQRes_size_le {Φ : PCNF} (π : LDQResSpaceProof Φ) :
    π.toLDQRes.size ≤ π.length :=
  (ldResBBToSeqProofAux Φ π.steps π.valid π.derives_nil).len_le

/-- **Soundness of Blackboard `LD-Q-Res` Space (`[propext, Quot.sound]`):**
Every valid `LDQResSpaceProof Φ` certifies `evalPCNF Φ = false`. -/
theorem ldQResSpace_sound {Φ : PCNF} (π : LDQResSpaceProof Φ) : evalPCNF Φ = false :=
  ldQRes_sound π.toLDQRes

/-- **Causal Strategy Extraction for Blackboard `LD-Q-Res`:**
Every `LDQResSpaceProof Φ` yields an explicit winning universal countermodel strategy for `Φ`. -/
theorem ldQResSpace_extracts_winning_strategy {Φ : PCNF} (π : LDQResSpaceProof Φ) :
    (extractLDQResStrategy π.toLDQRes).falsifies :=
  ldQRes_extracts_winning_strategy π.toLDQRes

/-! ## Section 3: Universal Linear Clause-Space Upper Bounds (`Q-Res` and `∀Exp+Res`) -/

/-- Number of existential variables in quantifier prefix `P`. -/
def numExistVars (P : Prefix) : Nat :=
  (P.filter (fun p => p.1 == .exist)).length

/-- Existential variable count never exceeds total prefix length. -/
theorem numExistVars_le_length (P : Prefix) : numExistVars P ≤ P.length :=
  List.length_filter_le _ _

/-- `numExistVars` is additive over prefix concatenation. -/
theorem numExistVars_append (P₁ P₂ : Prefix) :
    numExistVars (P₁ ++ P₂) = numExistVars P₁ + numExistVars P₂ := by
  simp [numExistVars, List.filter_append]

private theorem clause_eval_false_iff {c : QClause} {ρ : QAssign} :
    c.eval ρ = false ↔ ∀ l ∈ c, l.eval ρ = false := by
  simp [QClause.eval, List.any_eq_false]

private theorem nonTaut_of_clause_eval_false {c : QClause} {ρ : QAssign}
    (hf : c.eval ρ = false) : isNonTaut c = true := by
  dsimp only [isNonTaut]
  rw [Bool.not_eq_true']
  by_contra ht
  simp only [Bool.not_eq_false, isTautology, List.any_eq_true, decide_eq_true_eq] at ht
  obtain ⟨l, hl, hcomp⟩ := ht
  rw [clause_eval_false_iff] at hf
  have h1 : l.eval ρ = false := hf l hl
  have h2 : ({ var := l.var, sign := !l.sign } : QLit).eval ρ = false := hf _ hcomp
  dsimp only [QLit.eval] at h1 h2
  cases hrv : ρ l.var <;> cases hs : l.sign <;> simp [hrv, hs] at h1 h2

private theorem quantOf_append_mid (P₁ : Prefix) (q : Quant) (v : Nat) (P₂ : Prefix)
    (hnd : (prefixVars (P₁ ++ (q, v) :: P₂)).Nodup) :
    quantOf (P₁ ++ (q, v) :: P₂) v = some q := by
  have hnd' : (prefixVars P₁ ++ v :: prefixVars P₂).Nodup := by
    simpa [prefixVars, List.map_append] using hnd
  have hvNot : v ∉ prefixVars P₁ := fun hv =>
    (List.nodup_append.mp hnd').2.2 v hv v List.mem_cons_self rfl
  rw [quantOf_append_right hvNot]
  simp [quantOf]

private theorem levelOf_prefix_lt (P₁ : Prefix) (q : Quant) (v : Nat) (P₂ : Prefix)
    (hnd : (prefixVars (P₁ ++ (q, v) :: P₂)).Nodup) {w : Nat} (hw : w ∈ prefixVars P₁) :
    levelOf (P₁ ++ (q, v) :: P₂) w < levelOf (P₁ ++ (q, v) :: P₂) v := by
  have hnd' : (prefixVars P₁ ++ v :: prefixVars P₂).Nodup := by
    simpa [prefixVars, List.map_append] using hnd
  have hvNot : v ∉ prefixVars P₁ := fun hv =>
    (List.nodup_append.mp hnd').2.2 v hv v List.mem_cons_self rfl
  rw [levelOf_append_left hw, levelOf_append_right hvNot]
  have hlt := levelOf_lt_length_iff_mem_vars.mpr hw
  have hzero : levelOf ((q, v) :: P₂) v = 0 := by simp [levelOf]
  omega

private theorem mem_prefixVars_of_append_single {P : Prefix} {q : Quant} {v w : Nat}
    (hw : w ∈ prefixVars (P ++ [(q, v)])) (hne : w ≠ v) : w ∈ prefixVars P := by
  simp only [prefixVars, List.map_append, List.map_cons, List.map_nil, List.mem_append,
    List.mem_singleton] at hw
  rcases hw with h | rfl
  · exact h
  · exact absurd rfl hne

private theorem clause_eval_update_false_of_not_mem {ρ : QAssign} {c : QClause} {v : Nat} {b : Bool}
    (hf : c.eval (updateAssign ρ v b) = false) (hno : ({ var := v, sign := !b } : QLit) ∉ c) :
    (∀ l ∈ c, l.var ≠ v) ∧ c.eval ρ = false := by
  rw [clause_eval_false_iff] at hf
  have hne : ∀ l ∈ c, l.var ≠ v := by
    intro l hl hlv
    have hlFalse := hf l hl
    dsimp only [QLit.eval, updateAssign] at hlFalse
    simp only [hlv, ↓reduceIte] at hlFalse
    have hsign : l.sign = !b := by cases b <;> cases hs : l.sign <;> simp [hs] at hlFalse ⊢
    have hql : l = { var := v, sign := !b } := by cases l; simp_all
    exact hno (hql ▸ hl)
  refine ⟨hne, clause_eval_false_iff.mpr fun l hl => ?_⟩
  have hlFalse := hf l hl
  dsimp only [QLit.eval, updateAssign] at hlFalse
  simp only [hne l hl, ↓reduceIte] at hlFalse
  exact hlFalse

private theorem univReduceClause_eval_false {u : Nat} {ρ : QAssign} {c : QClause} {b : Bool}
    (hf : c.eval (updateAssign ρ u b) = false) :
    (univReduceClause u c).eval ρ = false ∧ ∀ l ∈ univReduceClause u c, l.var ≠ u ∧ l ∈ c := by
  have hall : ∀ l ∈ univReduceClause u c, l.var ≠ u ∧ l ∈ c := fun l hl => by
    have hm := mem_univReduceClause.mp hl
    exact ⟨hm.2, hm.1⟩
  rw [clause_eval_false_iff] at hf
  refine ⟨clause_eval_false_iff.mpr fun l hl => ?_, hall⟩
  obtain ⟨hne, hlIn⟩ := hall l hl
  have hlFalse := hf l hlIn
  dsimp only [QLit.eval, updateAssign] at hlFalse
  simp only [hne, ↓reduceIte] at hlFalse
  exact hlFalse

private theorem exactQResolvent_eval_false {ρ : QAssign} {cF cT : QClause} {x : Nat}
    (hfF : cF.eval (updateAssign ρ x false) = false)
    (hfT : cT.eval (updateAssign ρ x true) = false) :
    (exactQResolvent cF cT x).eval ρ = false ∧
    ∀ l ∈ exactQResolvent cF cT x, l.var ≠ x ∧ (l ∈ cF ∨ l ∈ cT) := by
  rw [clause_eval_false_iff] at hfF hfT
  have hmem : ∀ l ∈ exactQResolvent cF cT x, l.var ≠ x ∧ (l ∈ cF ∨ l ∈ cT) := by
    intro l hl
    rw [mem_exactQResolvent] at hl
    rcases hl with ⟨hlF, hne⟩ | ⟨hlT, hne⟩
    · refine ⟨fun hlv => ?_, Or.inl hlF⟩
      have hlFalse := hfF l hlF
      dsimp only [QLit.eval, updateAssign] at hlFalse
      simp only [hlv, ↓reduceIte] at hlFalse
      have hsign : l.sign = true := by cases hs : l.sign <;> simp [hs] at hlFalse ⊢
      exact hne (by cases l; simp_all)
    · refine ⟨fun hlv => ?_, Or.inr hlT⟩
      have hlFalse := hfT l hlT
      dsimp only [QLit.eval, updateAssign] at hlFalse
      simp only [hlv, ↓reduceIte] at hlFalse
      have hsign : l.sign = false := by cases hs : l.sign <;> simp [hs] at hlFalse ⊢
      exact hne (by cases l; simp_all)
  refine ⟨clause_eval_false_iff.mpr fun l hl => ?_, hmem⟩
  obtain ⟨hne, hsrc⟩ := hmem l hl
  rcases hsrc with hlF | hlT
  · have h := hfF l hlF
    dsimp only [QLit.eval, updateAssign] at h
    simp only [hne, ↓reduceIte] at h
    exact h
  · have h := hfT l hlT
    dsimp only [QLit.eval, updateAssign] at h
    simp only [hne, ↓reduceIte] at h
    exact h

private theorem map_getD_range_id_qbb {α : Type} :
    ∀ (xs : List α) (d : α), (List.range xs.length).map (fun k => xs.getD k d) = xs
  | [], _ => rfl
  | x :: xs, d => by
      have ih := map_getD_range_id_qbb xs d
      have hsucc : (List.range (x :: xs).length).map (fun k => (x :: xs).getD k d) =
          x :: (List.range xs.length).map (fun k => xs.getD k d) := by
        rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
      rw [hsucc, ih]

private theorem erase_range_snoc_nodup (n m : Nat) (h : n ≤ m) :
    (List.range n ++ [m]).Nodup := by
  refine List.nodup_append.mpr ⟨List.nodup_range, List.nodup_singleton m, fun a ha b hb heq => ?_⟩
  simp only [List.mem_range] at ha
  simp only [List.mem_singleton] at hb
  omega

private theorem erase_range_snoc_map {α : Type} (base ext : List α) (d x : α)
    (k : Nat) (_hk : k < ext.length) (hx : ext.getD k d = x) :
    (List.range base.length ++ [base.length + k]).map (fun i => (base ++ ext).getD i d) = base ++ [x] := by
  rw [List.map_append, List.map_cons, List.map_nil]
  congr 1
  · have hcongr : (List.range base.length).map (fun i => (base ++ ext).getD i d) =
        (List.range base.length).map (fun i => base.getD i d) := by
      apply List.map_congr_left; intro i hi
      exact qbbGetD_append_left base ext (List.mem_range.mp hi) d
    rw [hcongr, map_getD_range_id_qbb]
  · have hget : (base ++ ext).getD (base.length + k) d = ext.getD k d := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    rw [hget, hx]

private def qResLinearPlan (Φ : PCNF) : Prefix → QAssign → Nat → List QResSpaceStep × QClause
  | [], ρ, _ =>
      match Φ.matrix.find? (fun c => !c.eval ρ) with
      | some c₀ => ([.download c₀], c₀)
      | none => ([], [])
  | (.univ, u) :: R', ρ, nBase =>
      let b : Bool :=
        if evalPrefixAux R' Φ.matrix (updateAssign ρ u false) = false then false else true
      let r := qResLinearPlan Φ R' (updateAssign ρ u b) nBase
      if ({ var := u, sign := !b } : QLit) ∈ r.2 then
        let red := univReduceClause u r.2
        let keep := List.range nBase ++ [nBase + 1]
        (r.1 ++ [.univRed u nBase, .erase keep], red)
      else r
  | (.exist, x) :: R', ρ, nBase =>
      let rT := qResLinearPlan Φ R' (updateAssign ρ x true) nBase
      if ({ var := x, sign := false } : QLit) ∈ rT.2 then
        let rF := qResLinearPlan Φ R' (updateAssign ρ x false) (nBase + 1)
        if ({ var := x, sign := true } : QLit) ∈ rF.2 then
          let res := exactQResolvent rF.2 rT.2 x
          let keep := List.range nBase ++ [nBase + 2]
          (rT.1 ++ rF.1 ++ [.resolve x (nBase + 1) nBase, .erase keep], res)
        else
          (rT.1 ++ rF.1 ++ [.erase (List.range nBase ++ [nBase + 1])], rF.2)
      else rT

private theorem qResLinear_base_spec {Φ : PCNF} {pref : Prefix} {ρ : QAssign} {base : List QClause}
    (hpref : Φ.qprefix = pref ++ []) (hfalse : evalPrefixAux [] Φ.matrix ρ = false) :
    let res := qResLinearPlan Φ [] ρ base.length
    qResSpaceValid false Φ base res.1 = true ∧
    qResSpaceRun base res.1 = base ++ [res.2] ∧
    isNonTaut res.2 = true ∧
    (∀ l ∈ res.2, l.var ∈ prefixVars pref) ∧
    res.2.eval ρ = false ∧
    (∀ m ∈ qResSpaceTrace base res.1, m.length ≤ base.length + numExistVars [] + 2) := by
  match hopt : Φ.matrix.find? (fun c => !c.eval ρ) with
  | none =>
      exfalso
      have hnone : ∀ c ∈ Φ.matrix, c.eval ρ = true := by
        intro c hc
        have hnf := List.find?_eq_none.mp hopt c hc
        cases hcE : c.eval ρ <;> simp [hcE] at hnf ⊢
      have hmat : evalMatrix Φ.matrix ρ = true := List.all_eq_true.mpr hnone
      have hfalse' : evalMatrix Φ.matrix ρ = false := hfalse
      rw [hmat] at hfalse'; cases hfalse'
  | some c₀ =>
      have hmem : c₀ ∈ Φ.matrix := List.mem_of_find?_eq_some hopt
      have hpred : (!c₀.eval ρ) = true :=
        List.find?_some (p := fun c : QClause => !c.eval ρ) hopt
      have hev : c₀.eval ρ = false := by cases hb : c₀.eval ρ <;> simp [hb] at hpred ⊢
      have hnt : isNonTaut c₀ = true := nonTaut_of_clause_eval_false hev
      have hvars : ∀ l ∈ c₀, l.var ∈ prefixVars pref := fun l hl => by
        have := Φ.wf_matrix c₀ hmem l hl
        simpa [hpref, List.append_nil] using this
      dsimp only [qResLinearPlan]; rw [hopt]
      refine ⟨by simp [qResSpaceValid, QResSpaceStep.isValid, hmem, hnt],
        by simp [qResSpaceRun, QResSpaceStep.next], hnt, hvars, hev, fun m hm => ?_⟩
      simp only [qResSpaceTrace, QResSpaceStep.next, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;>
        (try simp only [List.length_append, List.length_cons, List.length_nil]) <;>
        omega

private theorem qResLinear_univ_step {Φ : PCNF} {u : Nat} {R' pref : Prefix} {ρ : QAssign}
    {base : List QClause} {b : Bool} {ss' : List QResSpaceStep} {c' : QClause}
    (hpref : Φ.qprefix = pref ++ (.univ, u) :: R')
    (hval' : qResSpaceValid false Φ base ss' = true)
    (hrun' : qResSpaceRun base ss' = base ++ [c'])
    (hc'vars : ∀ l ∈ c', l.var ∈ prefixVars (pref ++ [(.univ, u)]))
    (hc'ev : c'.eval (updateAssign ρ u b) = false)
    (htr' : ∀ m ∈ qResSpaceTrace base ss', m.length ≤ base.length + numExistVars R' + 2) :
    let res :=
      if ({ var := u, sign := !b } : QLit) ∈ c' then
        let red := univReduceClause u c'
        let keep := List.range base.length ++ [base.length + 1]
        (ss' ++ [.univRed u base.length, .erase keep], red)
      else (ss', c')
    qResSpaceValid false Φ base res.1 = true ∧
    qResSpaceRun base res.1 = base ++ [res.2] ∧
    isNonTaut res.2 = true ∧
    (∀ l ∈ res.2, l.var ∈ prefixVars pref) ∧
    res.2.eval ρ = false ∧
    (∀ m ∈ qResSpaceTrace base res.1,
      m.length ≤ base.length + numExistVars ((.univ, u) :: R') + 2) := by
  have hnum : numExistVars ((.univ, u) :: R') = numExistVars R' := by simp [numExistVars]
  by_cases hql : ({ var := u, sign := !b } : QLit) ∈ c'
  · simp only [hql, ↓reduceIte]
    let red := univReduceClause u c'
    let keep := List.range base.length ++ [base.length + 1]
    have hredEv := univReduceClause_eval_false (u := u) hc'ev
    have hredNt : isNonTaut red = true := nonTaut_of_clause_eval_false hredEv.1
    have hnd : (prefixVars (pref ++ (.univ, u) :: R')).Nodup := by
      rw [← hpref]; exact Φ.wf_prefix
    have huQ : quantOf Φ.qprefix u = some .univ := by
      rw [hpref]; exact quantOf_append_mid pref .univ u R' hnd
    have hall : c'.all (fun l => !(quantOf Φ.qprefix l.var == some .exist) ||
        decide (levelOf Φ.qprefix l.var < levelOf Φ.qprefix u)) = true := by
      apply List.all_eq_true.mpr; intro l hl
      by_cases hlu : l.var = u
      · simp [hlu, huQ]
      · have hlt : levelOf Φ.qprefix l.var < levelOf Φ.qprefix u := by
          rw [hpref]
          exact levelOf_prefix_lt pref .univ u R' hnd
            (mem_prefixVars_of_append_single (hc'vars l hl) hlu)
        simp [hlt]
    let cfg1 := base ++ [c']
    have hget : cfg1[base.length]? = some c' := by
      dsimp only [cfg1]
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    have hstep1V : (QResSpaceStep.univRed u base.length).isValid false Φ (base ++ [c']) = true := by
      change (QResSpaceStep.univRed u base.length).isValid false Φ cfg1 = true
      simp only [QResSpaceStep.isValid, hget, huQ, beq_self_eq_true, hall]
      exact hredNt
    have hnext1 : (QResSpaceStep.univRed u base.length).next (base ++ [c']) = base ++ [c', red] := by
      change cfg1 ++ [univReduceClause u (cfg1.getD base.length [])] = base ++ [c', red]
      rw [List.getD_eq_getElem?_getD, hget, Option.getD_some]
      dsimp only [cfg1, red]; rw [List.append_assoc]; rfl
    have hkeepAll : keep.all (fun i => decide (i < (base ++ [c', red]).length)) = true := by
      apply List.all_eq_true.mpr; intro i hi
      simp only [keep, List.mem_append, List.mem_range, List.mem_singleton] at hi
      simp only [List.length_append, List.length_cons, List.length_nil, decide_eq_true_eq]
      omega
    have hstep2V : (QResSpaceStep.erase keep).isValid false Φ (base ++ [c', red]) = true := by
      simp only [QResSpaceStep.isValid, Bool.and_eq_true]
      exact ⟨decide_eq_true (erase_range_snoc_nodup base.length (base.length + 1) (Nat.le_succ _)),
        hkeepAll⟩
    have hnext2 : (QResSpaceStep.erase keep).next (base ++ [c', red]) = base ++ [red] := by
      dsimp only [QResSpaceStep.next, keep]
      exact erase_range_snoc_map base [c', red] [] red 1 (by simp) rfl
    have hredVars : ∀ l ∈ red, l.var ∈ prefixVars pref := fun l hl =>
      mem_prefixVars_of_append_single (hc'vars l (hredEv.2 l hl).2) (hredEv.2 l hl).1
    dsimp only [red, keep] at hstep1V hnext1 hstep2V hnext2
    refine ⟨(by rw [qResSpaceValid_append, hval', hrun']; simp [qResSpaceValid, hstep1V, hnext1, hstep2V]),
      (by rw [qResSpaceRun_append, hrun']; simp [qResSpaceRun, hnext1, hnext2]),
      hredNt, hredVars, hredEv.1, fun m hm => ?_⟩
    rcases mem_qResSpaceTrace_append base ss' [.univRed u base.length, .erase keep] hm with h1 | h2
    · have := htr' m h1; omega
    · dsimp only [red, keep] at h2; rw [hrun'] at h2
      simp only [qResSpaceTrace, hnext1, hnext2, List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl | rfl <;>
        (try simp only [List.length_append, List.length_cons, List.length_nil]) <;>
        omega
  · simp only [hql, ↓reduceIte]
    have hcl := clause_eval_update_false_of_not_mem hc'ev hql
    have hcVars : ∀ l ∈ c', l.var ∈ prefixVars pref := fun l hl =>
      mem_prefixVars_of_append_single (hc'vars l hl) (hcl.1 l hl)
    have hcNt : isNonTaut c' = true := nonTaut_of_clause_eval_false hcl.2
    exact ⟨hval', hrun', hcNt, hcVars, hcl.2, fun m hm => by have := htr' m hm; omega⟩

private theorem qResLinear_exist_step {Φ : PCNF} {x : Nat} {R' pref : Prefix} {ρ : QAssign}
    {base : List QClause} {ssT : List QResSpaceStep} {cT : QClause}
    (hpref : Φ.qprefix = pref ++ (.exist, x) :: R')
    (hvalT : qResSpaceValid false Φ base ssT = true)
    (hrunT : qResSpaceRun base ssT = base ++ [cT])
    (hntT : isNonTaut cT = true)
    (hvarsT : ∀ l ∈ cT, l.var ∈ prefixVars (pref ++ [(.exist, x)]))
    (hevT : cT.eval (updateAssign ρ x true) = false)
    (htrT : ∀ m ∈ qResSpaceTrace base ssT, m.length ≤ base.length + numExistVars R' + 2)
    (ihF : ({ var := x, sign := false } : QLit) ∈ cT →
      let rF := qResLinearPlan Φ R' (updateAssign ρ x false) (base.length + 1)
      qResSpaceValid false Φ (base ++ [cT]) rF.1 = true ∧
      qResSpaceRun (base ++ [cT]) rF.1 = base ++ [cT] ++ [rF.2] ∧
      isNonTaut rF.2 = true ∧
      (∀ l ∈ rF.2, l.var ∈ prefixVars (pref ++ [(.exist, x)])) ∧
      rF.2.eval (updateAssign ρ x false) = false ∧
      (∀ m ∈ qResSpaceTrace (base ++ [cT]) rF.1,
        m.length ≤ (base ++ [cT]).length + numExistVars R' + 2)) :
    let res :=
      if ({ var := x, sign := false } : QLit) ∈ cT then
        let rF := qResLinearPlan Φ R' (updateAssign ρ x false) (base.length + 1)
        if ({ var := x, sign := true } : QLit) ∈ rF.2 then
          let res := exactQResolvent rF.2 cT x
          let keep := List.range base.length ++ [base.length + 2]
          (ssT ++ rF.1 ++ [.resolve x (base.length + 1) base.length, .erase keep], res)
        else
          (ssT ++ rF.1 ++ [.erase (List.range base.length ++ [base.length + 1])], rF.2)
      else (ssT, cT)
    qResSpaceValid false Φ base res.1 = true ∧
    qResSpaceRun base res.1 = base ++ [res.2] ∧
    isNonTaut res.2 = true ∧
    (∀ l ∈ res.2, l.var ∈ prefixVars pref) ∧
    res.2.eval ρ = false ∧
    (∀ m ∈ qResSpaceTrace base res.1,
      m.length ≤ base.length + numExistVars ((.exist, x) :: R') + 2) := by
  have hnum : numExistVars ((.exist, x) :: R') = numExistVars R' + 1 := by
    simp [numExistVars, Nat.add_comm]
  by_cases hLitT : ({ var := x, sign := false } : QLit) ∈ cT
  · simp only [hLitT, ↓reduceIte]
    obtain ⟨hvalF, hrunF0, hntF, hvarsF, hevF, htrF⟩ := ihF hLitT
    let rF := qResLinearPlan Φ R' (updateAssign ρ x false) (base.length + 1)
    let ssF := rF.1
    let cF := rF.2
    have hrunF : qResSpaceRun (base ++ [cT]) ssF = base ++ [cT, cF] := by
      simpa [List.append_assoc] using hrunF0
    by_cases hLitF : ({ var := x, sign := true } : QLit) ∈
        (qResLinearPlan Φ R' (updateAssign ρ x false) (base.length + 1)).2
    · simp only [hLitF, ↓reduceIte]
      have hLitF' : ({ var := x, sign := true } : QLit) ∈ cF := hLitF
      let res := exactQResolvent cF cT x
      let keep := List.range base.length ++ [base.length + 2]
      have hresEv := exactQResolvent_eval_false hevF hevT
      have hresNt : isNonTaut res = true := nonTaut_of_clause_eval_false hresEv.1
      have hnd : (prefixVars (pref ++ (.exist, x) :: R')).Nodup := by
        rw [← hpref]; exact Φ.wf_prefix
      have hxQ : quantOf Φ.qprefix x = some .exist := by
        rw [hpref]; exact quantOf_append_mid pref .exist x R' hnd
      let cfg1 := base ++ [cT, cF]
      have hgF : cfg1[base.length + 1]? = some cF := by
        dsimp only [cfg1]
        have h1 : (base ++ [cT]) ++ [cF] = base ++ [cT, cF] := List.append_assoc _ _ _
        rw [← h1, List.getElem?_append_right (by simp),
          show base.length + 1 - (base ++ [cT]).length = 0 by simp]; rfl
      have hgT : cfg1[base.length]? = some cT := by
        dsimp only [cfg1]
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      have hdF : cfg1.getD (base.length + 1) [] = cF := by
        rw [List.getD_eq_getElem?_getD, hgF, Option.getD_some]
      have hdT : cfg1.getD base.length [] = cT := by
        rw [List.getD_eq_getElem?_getD, hgT, Option.getD_some]
      have hstep1V :
          (QResSpaceStep.resolve x (base.length + 1) base.length).isValid false Φ (base ++ [cT, cF]) =
            true := by
        change (QResSpaceStep.resolve x (base.length + 1) base.length).isValid false Φ cfg1 = true
        simp only [QResSpaceStep.isValid, hgF, hgT, hxQ, beq_self_eq_true, decide_eq_true hLitF',
          decide_eq_true hLitT, Bool.true_and]
        exact hresNt
      have hnext1 :
          (QResSpaceStep.resolve x (base.length + 1) base.length).next (base ++ [cT, cF]) =
            base ++ [cT, cF, res] := by
        change (QResSpaceStep.resolve x (base.length + 1) base.length).next cfg1 = base ++ [cT, cF, res]
        dsimp only [QResSpaceStep.next, res]
        rw [hdF, hdT]; dsimp only [cfg1]; rw [List.append_assoc]; rfl
      have hkeepAll : keep.all (fun i => decide (i < (base ++ [cT, cF, res]).length)) = true := by
        apply List.all_eq_true.mpr; intro i hi
        simp only [keep, List.mem_append, List.mem_range, List.mem_singleton] at hi
        simp only [List.length_append, List.length_cons, List.length_nil, decide_eq_true_eq]
        omega
      have hstep2V : (QResSpaceStep.erase keep).isValid false Φ (base ++ [cT, cF, res]) = true := by
        simp only [QResSpaceStep.isValid, Bool.and_eq_true]
        exact ⟨decide_eq_true (erase_range_snoc_nodup base.length (base.length + 2) (by omega)),
          hkeepAll⟩
      have hnext2 : (QResSpaceStep.erase keep).next (base ++ [cT, cF, res]) = base ++ [res] := by
        dsimp only [QResSpaceStep.next, keep]
        exact erase_range_snoc_map base [cT, cF, res] [] res 2 (by simp) rfl
      have hresVars : ∀ l ∈ res, l.var ∈ prefixVars pref := fun l hl => by
        obtain ⟨hne, hsrc⟩ := hresEv.2 l hl
        rcases hsrc with hlF | hlT
        · exact mem_prefixVars_of_append_single (hvarsF l hlF) hne
        · exact mem_prefixVars_of_append_single (hvarsT l hlT) hne
      dsimp only [res, keep] at hstep1V hnext1 hstep2V hnext2
      refine ⟨(by dsimp only [ssF, cF, rF] at hvalF hrunF hstep1V hnext1 hstep2V
                  rw [qResSpaceValid_append, qResSpaceValid_append, hvalT, hrunT,
                    hvalF, qResSpaceRun_append, hrunT, hrunF]
                  simp [qResSpaceValid, hstep1V, hnext1, hstep2V]),
        (by dsimp only [ssF, cF, rF] at hrunF hnext1 hnext2
            rw [qResSpaceRun_append, qResSpaceRun_append, hrunT, hrunF]
            simp [qResSpaceRun, hnext1, hnext2]),
        hresNt, hresVars, hresEv.1, fun m hm => ?_⟩
      rcases mem_qResSpaceTrace_append base (ssT ++ ssF)
          [.resolve x (base.length + 1) base.length, .erase keep] hm with h12 | h3
      · rcases mem_qResSpaceTrace_append base ssT ssF h12 with h1 | h2
        · have := htrT m h1; omega
        · rw [hrunT] at h2; have := htrF m h2; simp at this; omega
      · dsimp only [res, keep] at h3; rw [qResSpaceRun_append, hrunT, hrunF] at h3
        simp only [qResSpaceTrace, hnext1, hnext2, List.mem_cons, List.not_mem_nil, or_false] at h3
        rcases h3 with rfl | rfl | rfl <;>
          (try simp only [List.length_append, List.length_cons, List.length_nil]) <;>
          omega
    · simp only [hLitF, ↓reduceIte]
      have hLitF' : ({ var := x, sign := true } : QLit) ∉ cF := hLitF
      let keep := List.range base.length ++ [base.length + 1]
      have hkeepAll : keep.all (fun i => decide (i < (base ++ [cT, cF]).length)) = true := by
        apply List.all_eq_true.mpr; intro i hi
        simp only [keep, List.mem_append, List.mem_range, List.mem_singleton] at hi
        simp only [List.length_append, List.length_cons, List.length_nil, decide_eq_true_eq]
        omega
      have hstepV : (QResSpaceStep.erase keep).isValid false Φ (base ++ [cT, cF]) = true := by
        simp only [QResSpaceStep.isValid, Bool.and_eq_true]
        exact ⟨decide_eq_true (erase_range_snoc_nodup base.length (base.length + 1) (Nat.le_succ _)),
          hkeepAll⟩
      have hnext : (QResSpaceStep.erase keep).next (base ++ [cT, cF]) = base ++ [cF] := by
        dsimp only [QResSpaceStep.next, keep]
        exact erase_range_snoc_map base [cT, cF] [] cF 1 (by simp) rfl
      have hcl := clause_eval_update_false_of_not_mem hevF hLitF'
      have hcFVars : ∀ l ∈ cF, l.var ∈ prefixVars pref := fun l hl =>
        mem_prefixVars_of_append_single (hvarsF l hl) (hcl.1 l hl)
      dsimp only [keep] at hstepV hnext
      refine ⟨(by dsimp only [ssF, cF, rF] at hvalF hrunF hstepV
                  rw [qResSpaceValid_append, qResSpaceValid_append, hvalT, hrunT,
                    hvalF, qResSpaceRun_append, hrunT, hrunF]
                  simp [qResSpaceValid, hstepV]),
        (by dsimp only [ssF, cF, rF] at hrunF hnext
            rw [qResSpaceRun_append, qResSpaceRun_append, hrunT, hrunF]
            simp [qResSpaceRun, hnext]),
        hntF, hcFVars, hcl.2, fun m hm => ?_⟩
      rcases mem_qResSpaceTrace_append base (ssT ++ ssF) [.erase keep] hm with h12 | h3
      · rcases mem_qResSpaceTrace_append base ssT ssF h12 with h1 | h2
        · have := htrT m h1; omega
        · rw [hrunT] at h2; have := htrF m h2; simp at this; omega
      · dsimp only [keep] at h3; rw [qResSpaceRun_append, hrunT, hrunF] at h3
        simp only [qResSpaceTrace, hnext, List.mem_cons, List.not_mem_nil, or_false] at h3
        rcases h3 with rfl | rfl <;>
          (try simp only [List.length_append, List.length_cons, List.length_nil]) <;>
          omega
  · simp only [hLitT, ↓reduceIte]
    have hcl := clause_eval_update_false_of_not_mem hevT hLitT
    have hcTVars : ∀ l ∈ cT, l.var ∈ prefixVars pref := fun l hl =>
      mem_prefixVars_of_append_single (hvarsT l hl) (hcl.1 l hl)
    exact ⟨hvalT, hrunT, hntT, hcTVars, hcl.2, fun m hm => by have := htrT m hm; omega⟩

private theorem qResLinearPlan_spec (Φ : PCNF) :
    ∀ (R pref : Prefix) (ρ : QAssign) (base : List QClause),
      Φ.qprefix = pref ++ R →
      evalPrefixAux R Φ.matrix ρ = false →
      let res := qResLinearPlan Φ R ρ base.length
      qResSpaceValid false Φ base res.1 = true ∧
      qResSpaceRun base res.1 = base ++ [res.2] ∧
      isNonTaut res.2 = true ∧
      (∀ l ∈ res.2, l.var ∈ prefixVars pref) ∧
      res.2.eval ρ = false ∧
      (∀ m ∈ qResSpaceTrace base res.1, m.length ≤ base.length + numExistVars R + 2)
  | [], _, _, _, hpref, hfalse => qResLinear_base_spec hpref hfalse
  | (.univ, u) :: R', pref, ρ, base, hpref, hfalse => by
      let b : Bool :=
        if evalPrefixAux R' Φ.matrix (updateAssign ρ u false) = false then false else true
      have hbFalse : evalPrefixAux R' Φ.matrix (updateAssign ρ u b) = false := by
        dsimp only [b]; split
        · assumption
        · next hne =>
          simp only [evalPrefixAux, Bool.and_eq_false_iff] at hfalse
          rcases hfalse with hF | hT
          · exact absurd hF hne
          · exact hT
      have hpref' : Φ.qprefix = (pref ++ [(.univ, u)]) ++ R' := by
        rw [hpref, List.append_assoc]; rfl
      obtain ⟨h1, h2, _, h4, h5, h6⟩ :=
        qResLinearPlan_spec Φ R' (pref ++ [(.univ, u)]) (updateAssign ρ u b) base hpref' hbFalse
      exact qResLinear_univ_step hpref h1 h2 h4 h5 h6
  | (.exist, x) :: R', pref, ρ, base, hpref, hfalse => by
      have hExBoth : evalPrefixAux R' Φ.matrix (updateAssign ρ x false) = false ∧
          evalPrefixAux R' Φ.matrix (updateAssign ρ x true) = false := by
        simpa [evalPrefixAux, Bool.or_eq_false_iff] using hfalse
      have hpref' : Φ.qprefix = (pref ++ [(.exist, x)]) ++ R' := by
        rw [hpref, List.append_assoc]; rfl
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
        qResLinearPlan_spec Φ R' (pref ++ [(.exist, x)]) (updateAssign ρ x true) base hpref' hExBoth.2
      exact qResLinear_exist_step hpref h1 h2 h3 h4 h5 h6 (fun _ => by
        have ih := qResLinearPlan_spec Φ R' (pref ++ [(.exist, x)]) (updateAssign ρ x false)
          (base ++ [(qResLinearPlan Φ R' (updateAssign ρ x true) base.length).2]) hpref' hExBoth.1
        simpa [List.length_append] using ih)

/-- **Universal Linear Clause-Space Upper Bound for `Q-Res`:**
every false `PCNF` `Φ` admits a blackboard `QResSpaceProof Φ` with
`clauseSpace ≤ numExistVars Φ.qprefix + 2 ≤ Φ.qprefix.length + 2` (universal quantifiers add zero
permanent blackboard slots). -/
theorem qRes_universal_linear_clause_space {Φ : PCNF} (hfalse : evalPCNF Φ = false) :
    ∃ π : QResSpaceProof Φ,
      π.clauseSpace ≤ numExistVars Φ.qprefix + 2 ∧
      π.clauseSpace ≤ Φ.qprefix.length + 2 := by
  obtain ⟨hval, hrun, _, hvars, _, htr⟩ :=
    qResLinearPlan_spec Φ Φ.qprefix [] (fun _ => false) [] rfl hfalse
  let r := qResLinearPlan Φ Φ.qprefix (fun _ => false) 0
  have hnil : r.2 = [] := by
    cases hcOut : r.2 with
    | nil => rfl
    | cons lt _ =>
        have hv := hvars lt (hcOut ▸ List.mem_cons_self)
        simp [prefixVars] at hv
  have hder : [] ∈ qResSpaceRun [] r.1 := by
    change [] ∈ qResSpaceRun [] (qResLinearPlan Φ Φ.qprefix (fun _ => false) ([] : List QClause).length).1
    rw [hrun]; change [] ∈ [] ++ [r.2]; rw [hnil]; exact List.mem_singleton.mpr rfl
  let π : QResSpaceProof Φ := ⟨r.1, hval, hder⟩
  have hcs : π.clauseSpace ≤ numExistVars Φ.qprefix + 2 := by
    dsimp only [QResSpaceProof.clauseSpace, π]
    apply qResSpaceTraceClauseSpace_le
    intro m hm
    exact Nat.le_trans (qCfgClauseSpace_le_length m) (by simpa using htr m hm)
  exact ⟨π, hcs, Nat.le_trans hcs (Nat.add_le_add_right (numExistVars_le_length _) 2)⟩

private def collectExpInsts (Φ : PCNF) :
    Prefix → List (Nat × Bool) → QAssign → List AnnVar × List (QClause × List (Nat × Bool))
  | [], uMap, ρ =>
      match Φ.matrix.find? (fun c => !c.eval ρ) with
      | some c => ([], [(c, uMap)])
      | none => ([], [])
  | (.univ, u) :: R', uMap, ρ =>
      let b : Bool :=
        if evalPrefixAux R' Φ.matrix (updateAssign ρ u false) = false then false else true
      collectExpInsts Φ R' ((u, b) :: uMap) (updateAssign ρ u b)
  | (.exist, x) :: R', uMap, ρ =>
      let resT := collectExpInsts Φ R' uMap (updateAssign ρ x true)
      let resF := collectExpInsts Φ R' uMap (updateAssign ρ x false)
      (annotOf Φ.qprefix x uMap :: (resT.1 ++ resF.1), resT.2 ++ resF.2)

private def UMapAgrees (P : Prefix) (uMap : List (Nat × Bool)) (ρ : QAssign) : Prop :=
  ∀ u ∈ prefixVars P, quantOf P u = some .univ → lookupUAssign uMap u = ρ u

private def AllExistAnnIn (Φ : PCNF) (P : Prefix) (uMap : List (Nat × Bool))
    (annVars : List AnnVar) : Prop :=
  ∀ y ∈ prefixVars P, quantOf Φ.qprefix y = some .exist → annotOf Φ.qprefix y uMap ∈ annVars

private theorem precUnivVars_subset_prefix {Φ : PCNF} (pref R : Prefix)
    (hpref : Φ.qprefix = pref ++ R) {y u : Nat} (hy : y ∈ prefixVars pref)
    (hu : u ∈ precUnivVars Φ.qprefix y) : u ∈ prefixVars pref := by
  simp only [precUnivVars, List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hu
  rcases hu with ⟨⟨q, w⟩, ⟨_, ⟨_, hlt⟩⟩, rfl⟩
  rw [hpref, levelOf_append_left hy] at hlt
  have hltP := Nat.lt_trans hlt (levelOf_lt_length_iff_mem_vars.mpr hy)
  by_contra huNot
  rw [levelOf_append_right huNot] at hltP
  omega

private theorem annotOf_cons_univ {Φ : PCNF} (pref R : Prefix) (hpref : Φ.qprefix = pref ++ R)
    {y u : Nat} (hy : y ∈ prefixVars pref) (huNot : u ∉ prefixVars pref)
    (b : Bool) (uMap : List (Nat × Bool)) :
    annotOf Φ.qprefix y ((u, b) :: uMap) = annotOf Φ.qprefix y uMap := by
  dsimp only [annotOf]
  congr 1
  apply List.map_congr_left
  intro w hw
  have hwP := precUnivVars_subset_prefix pref R hpref hy hw
  have hne : w ≠ u := fun heq => huNot (heq ▸ hwP)
  have hneUw : (u == w) = false := beq_false_of_ne (Ne.symm hne)
  dsimp only [lookupUAssign, List.find?]
  rw [hneUw]

private theorem uMapAgrees_univ {pref : Prefix} {u : Nat} {b : Bool}
    {uMap : List (Nat × Bool)} {ρ : QAssign}
    (huNot : u ∉ prefixVars pref)
    (hag : UMapAgrees pref uMap ρ) :
    UMapAgrees (pref ++ [(.univ, u)]) ((u, b) :: uMap) (updateAssign ρ u b) := by
  intro w hw hq
  by_cases hwu : w = u
  · subst hwu; simp [lookupUAssign, updateAssign]
  · have hwP := mem_prefixVars_of_append_single hw hwu
    rw [quantOf_append_left hwP] at hq
    dsimp only [lookupUAssign, List.find?, updateAssign]
    have hne : (u == w) = false := beq_false_of_ne (Ne.symm hwu)
    simp only [hne, hwu, ↓reduceIte]
    exact hag w hwP hq

private theorem uMapAgrees_exist {pref : Prefix} {x : Nat} {b : Bool}
    {uMap : List (Nat × Bool)} {ρ : QAssign}
    (hxNot : x ∉ prefixVars pref) (hag : UMapAgrees pref uMap ρ) :
    UMapAgrees (pref ++ [(.exist, x)]) uMap (updateAssign ρ x b) := by
  intro w hw hq
  have hne : w ≠ x := fun heq => by
    subst heq; rw [quantOf_append_right hxNot] at hq; simp [quantOf] at hq
  have hwP := mem_prefixVars_of_append_single hw hne
  rw [quantOf_append_left hwP] at hq
  dsimp only [updateAssign]
  simp only [hne, ↓reduceIte]
  exact hag w hwP hq

private theorem indexOfAnnVar?_exists_of_mem :
    ∀ (annVars : List AnnVar) (av : AnnVar), av ∈ annVars →
      ∃ idx : Fin annVars.length, indexOfAnnVar? annVars av = some idx
  | [], _, hmem => nomatch hmem
  | w :: ws, av, hmem => by
      by_cases hwa : w = av
      · exact ⟨⟨0, Nat.zero_lt_succ _⟩, by simp [indexOfAnnVar?, hwa]⟩
      · obtain ⟨idx', hidx'⟩ := indexOfAnnVar?_exists_of_mem ws av (by
          rcases List.mem_cons.mp hmem with rfl | hw
          · exact absurd rfl hwa
          · exact hw)
        exact ⟨⟨idx'.val + 1, Nat.succ_lt_succ idx'.isLt⟩, by simp [indexOfAnnVar?, hwa, hidx']⟩

private theorem expandExistLits_of_mem {P : Prefix} {annVars : List AnnVar} {uMap : List (Nat × Bool)} :
    ∀ (c : QClause), (∀ l ∈ c, quantOf P l.var = some .exist → annotOf P l.var uMap ∈ annVars) →
      ∃ cProp : Clause annVars.length, expandExistLits P annVars c uMap = some cProp ∧
        ∀ lt ∈ cProp, ∃ l ∈ c, quantOf P l.var = some .exist ∧
          indexOfAnnVar? annVars (annotOf P l.var uMap) = some lt.var ∧ lt.sign = l.sign
  | [], _ => ⟨[], rfl, fun _ h => nomatch h⟩
  | l :: ls, hc => by
      obtain ⟨cRest, hcRest, hrestSpec⟩ :=
        expandExistLits_of_mem ls (fun l' hl' hq => hc l' (List.mem_cons_of_mem l hl') hq)
      dsimp only [expandExistLits]
      cases hq : quantOf P l.var == some .exist with
      | false =>
          simp only [hq, Bool.false_eq_true, ↓reduceIte]
          exact ⟨cRest, hcRest, fun lt hlt => by
            obtain ⟨l', hl', hrest⟩ := hrestSpec lt hlt
            exact ⟨l', List.mem_cons_of_mem l hl', hrest⟩⟩
      | true =>
          have hqE : quantOf P l.var = some .exist := eq_of_beq hq
          obtain ⟨idx, hidx⟩ := indexOfAnnVar?_exists_of_mem annVars (annotOf P l.var uMap)
            (hc l List.mem_cons_self hqE)
          refine ⟨⟨idx, l.sign⟩ :: cRest, by simp [hq, hidx, hcRest], fun lt hlt => ?_⟩
          rcases List.mem_cons.mp hlt with rfl | htl
          · exact ⟨l, List.mem_cons_self, hqE, hidx, rfl⟩
          · obtain ⟨l', hl', hrest⟩ := hrestSpec lt htl
            exact ⟨l', List.mem_cons_of_mem l hl', hrest⟩

private def LitConsistent (Φ : PCNF) (pref : Prefix) (uMap : List (Nat × Bool)) (ρ : QAssign)
    {annVars : List AnnVar} (lt : Lit annVars.length) : Prop :=
  let y := (annVars[lt.var.val]'lt.var.isLt).var
  y ∈ prefixVars pref ∧ quantOf Φ.qprefix y = some .exist ∧
  indexOfAnnVar? annVars (annotOf Φ.qprefix y uMap) = some lt.var ∧ ρ y = !lt.sign

private def forallExpLinearPlan (Φ : PCNF) (annVars : List AnnVar) :
    Prefix → List (Nat × Bool) → QAssign → Nat →
      List (ResConfigStep annVars.length) × Clause annVars.length
  | [], uMap, ρ, _ =>
      match Φ.matrix.find? (fun c => !c.eval ρ) with
      | some c₀ =>
          match expandExistLits Φ.qprefix annVars c₀ uMap with
          | some cProp => ([.download cProp], cProp)
          | none => ([], [])
      | none => ([], [])
  | (.univ, u) :: R', uMap, ρ, nBase =>
      let b : Bool :=
        if evalPrefixAux R' Φ.matrix (updateAssign ρ u false) = false then false else true
      forallExpLinearPlan Φ annVars R' ((u, b) :: uMap) (updateAssign ρ u b) nBase
  | (.exist, x) :: R', uMap, ρ, nBase =>
      match indexOfAnnVar? annVars (annotOf Φ.qprefix x uMap) with
      | none => ([], [])
      | some idx =>
          let rT := forallExpLinearPlan Φ annVars R' uMap (updateAssign ρ x true) nBase
          if ({ var := idx, sign := false } : Lit annVars.length) ∈ rT.2 then
            let rF := forallExpLinearPlan Φ annVars R' uMap (updateAssign ρ x false) (nBase + 1)
            if ({ var := idx, sign := true } : Lit annVars.length) ∈ rF.2 then
              let res := exactResolvent rF.2 rT.2 idx
              let keep := List.range nBase ++ [nBase + 2]
              (rT.1 ++ rF.1 ++ [.resolve idx (nBase + 1) nBase, .erase keep], res)
            else
              (rT.1 ++ rF.1 ++ [.erase (List.range nBase ++ [nBase + 1])], rF.2)
          else rT

private theorem forallExpLinear_base_spec {Φ : PCNF} {annVars : List AnnVar}
    {insts : List (QClause × List (Nat × Bool))} {pref : Prefix} {uMap : List (Nat × Bool)}
    {ρ : QAssign} {base : List (Clause annVars.length)}
    (hpref : Φ.qprefix = pref ++ []) (hfalse : evalPrefixAux [] Φ.matrix ρ = false)
    (hag : UMapAgrees pref uMap ρ) (hexAnn : AllExistAnnIn Φ pref uMap annVars)
    (hinstSub : ∀ inst ∈ (collectExpInsts Φ [] uMap ρ).2, inst ∈ insts) :
    let res := forallExpLinearPlan Φ annVars [] uMap ρ base.length
    resConfigValid (expandedCNF Φ annVars insts) base res.1 = true ∧
    resConfigRun base res.1 = base ++ [res.2] ∧
    (∀ lt ∈ res.2, LitConsistent Φ pref uMap ρ lt) ∧
    (∀ m ∈ resConfigTrace base res.1, m.length ≤ base.length + numExistVars [] + 2) := by
  match hopt : Φ.matrix.find? (fun c => !c.eval ρ) with
  | none =>
      exfalso
      have hnone : ∀ c ∈ Φ.matrix, c.eval ρ = true := fun c hc => by
        have hnf := List.find?_eq_none.mp hopt c hc
        cases hcE : c.eval ρ <;> simp [hcE] at hnf ⊢
      have hmat : evalMatrix Φ.matrix ρ = true := List.all_eq_true.mpr hnone
      have hfalse' : evalMatrix Φ.matrix ρ = false := hfalse
      rw [hmat] at hfalse'; cases hfalse'
  | some c₀ =>
      have hc₀Mem : c₀ ∈ Φ.matrix := List.mem_of_find?_eq_some hopt
      have hpred : (!c₀.eval ρ) = true :=
        List.find?_some (p := fun c : QClause => !c.eval ρ) hopt
      have hc₀Ev : c₀.eval ρ = false := by cases hb : c₀.eval ρ <;> simp [hb] at hpred ⊢
      have hc₀EvAll : ∀ l ∈ c₀, l.eval ρ = false := clause_eval_false_iff.mp hc₀Ev
      have hinstMem : (c₀, uMap) ∈ insts := by
        apply hinstSub
        simp only [collectExpInsts, hopt, List.mem_singleton]
      have hc₀Vars : ∀ l ∈ c₀, l.var ∈ prefixVars pref := fun l hl => by
        have := Φ.wf_matrix c₀ hc₀Mem l hl; simpa [hpref, List.append_nil] using this
      have huLit : univLitsFalsified Φ.qprefix c₀ uMap = true := by
        apply List.all_eq_true.mpr; intro l hl
        cases hq : quantOf Φ.qprefix l.var == some .univ with
        | false => simp
        | true =>
            have hqU : quantOf Φ.qprefix l.var = some .univ := eq_of_beq hq
            have hqP : quantOf pref l.var = some .univ := by
              rwa [hpref, quantOf_append_left (hc₀Vars l hl)] at hqU
            have hlu := hag l.var (hc₀Vars l hl) hqP
            have hlFalse := hc₀EvAll l hl
            dsimp only [QLit.eval] at hlFalse
            simp [hlu]
            cases hr : ρ l.var <;> cases hs : l.sign <;> simp [hr, hs] at hlFalse ⊢
      obtain ⟨cProp, hcPropExp, hcPropSpec⟩ :=
        expandExistLits_of_mem (P := Φ.qprefix) (annVars := annVars) (uMap := uMap) c₀
          (fun l hl hq => hexAnn l.var (hc₀Vars l hl) hq)
      have hcPropMem : cProp ∈ expandedCNF Φ annVars insts := by
        simp only [expandedCNF, List.mem_filterMap]
        exact ⟨(c₀, uMap), hinstMem, by simp [expandAxiom, hc₀Mem, huLit, hcPropExp]⟩
      have hcPropCons : ∀ lt ∈ cProp, LitConsistent Φ pref uMap ρ lt := by
        intro lt hlt
        obtain ⟨l, hl, hqE, hidx, hsign⟩ := hcPropSpec lt hlt
        have hge := indexOfAnnVar?_getElem hidx
        have hlFalse := hc₀EvAll l hl
        dsimp only [LitConsistent]
        rw [hge]; dsimp only [annotOf]
        refine ⟨hc₀Vars l hl, hqE, hidx, ?_⟩
        dsimp only [QLit.eval] at hlFalse
        rw [hsign]
        cases hr : ρ l.var <;> cases hs : l.sign <;> simp [hr, hs] at hlFalse ⊢
      dsimp only [forallExpLinearPlan]; simp only [hopt, hcPropExp]
      refine ⟨by simp [resConfigValid, ResConfigStep.isValid, hcPropMem],
        by simp [resConfigRun, ResConfigStep.next], hcPropCons, fun m hm => ?_⟩
      simp only [resConfigTrace, ResConfigStep.next, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;>
        (try simp only [List.length_append, List.length_cons, List.length_nil]) <;>
        omega

private theorem forallExpLinear_exist_step {Φ : PCNF} {annVars : List AnnVar}
    {insts : List (QClause × List (Nat × Bool))} {x : Nat} {R' pref : Prefix}
    {uMap : List (Nat × Bool)} {ρ : QAssign} {base : List (Clause annVars.length)}
    {idx : Fin annVars.length} {ssT : List (ResConfigStep annVars.length)}
    {cT : Clause annVars.length}
    (_hpref : Φ.qprefix = pref ++ (.exist, x) :: R')
    (hidxEq : indexOfAnnVar? annVars (annotOf Φ.qprefix x uMap) = some idx)
    (hvalT : resConfigValid (expandedCNF Φ annVars insts) base ssT = true)
    (hrunT : resConfigRun base ssT = base ++ [cT])
    (hconsT : ∀ lt ∈ cT, LitConsistent Φ (pref ++ [(.exist, x)]) uMap (updateAssign ρ x true) lt)
    (htrT : ∀ m ∈ resConfigTrace base ssT, m.length ≤ base.length + numExistVars R' + 2)
    (ihF : ({ var := idx, sign := false } : Lit annVars.length) ∈ cT →
      let rF := forallExpLinearPlan Φ annVars R' uMap (updateAssign ρ x false) (base.length + 1)
      resConfigValid (expandedCNF Φ annVars insts) (base ++ [cT]) rF.1 = true ∧
      resConfigRun (base ++ [cT]) rF.1 = base ++ [cT] ++ [rF.2] ∧
      (∀ lt ∈ rF.2, LitConsistent Φ (pref ++ [(.exist, x)]) uMap (updateAssign ρ x false) lt) ∧
      (∀ m ∈ resConfigTrace (base ++ [cT]) rF.1,
        m.length ≤ (base ++ [cT]).length + numExistVars R' + 2)) :
    let res :=
      if ({ var := idx, sign := false } : Lit annVars.length) ∈ cT then
        let rF := forallExpLinearPlan Φ annVars R' uMap (updateAssign ρ x false) (base.length + 1)
        if ({ var := idx, sign := true } : Lit annVars.length) ∈ rF.2 then
          let res := exactResolvent rF.2 cT idx
          let keep := List.range base.length ++ [base.length + 2]
          (ssT ++ rF.1 ++ [.resolve idx (base.length + 1) base.length, .erase keep], res)
        else
          (ssT ++ rF.1 ++ [.erase (List.range base.length ++ [base.length + 1])], rF.2)
      else (ssT, cT)
    resConfigValid (expandedCNF Φ annVars insts) base res.1 = true ∧
    resConfigRun base res.1 = base ++ [res.2] ∧
    (∀ lt ∈ res.2, LitConsistent Φ pref uMap ρ lt) ∧
    (∀ m ∈ resConfigTrace base res.1,
      m.length ≤ base.length + numExistVars ((.exist, x) :: R') + 2) := by
  have hnum : numExistVars ((.exist, x) :: R') = numExistVars R' + 1 := by
    simp [numExistVars, Nat.add_comm]
  by_cases hLitT : ({ var := idx, sign := false } : Lit annVars.length) ∈ cT
  · simp only [hLitT, ↓reduceIte]
    obtain ⟨hvalF, hrunF0, hconsF, htrF⟩ := ihF hLitT
    let rF := forallExpLinearPlan Φ annVars R' uMap (updateAssign ρ x false) (base.length + 1)
    let ssF := rF.1
    let cF := rF.2
    have hrunF : resConfigRun (base ++ [cT]) ssF = base ++ [cT, cF] := by
      simpa [List.append_assoc] using hrunF0
    by_cases hLitF : ({ var := idx, sign := true } : Lit annVars.length) ∈
        (forallExpLinearPlan Φ annVars R' uMap (updateAssign ρ x false) (base.length + 1)).2
    · simp only [hLitF, ↓reduceIte]
      have hLitF' : ({ var := idx, sign := true } : Lit annVars.length) ∈ cF := hLitF
      let res := exactResolvent cF cT idx
      let keep := List.range base.length ++ [base.length + 2]
      let cfg1 := base ++ [cT, cF]
      have hgF : cfg1[base.length + 1]? = some cF := by
        dsimp only [cfg1]
        have h1 : (base ++ [cT]) ++ [cF] = base ++ [cT, cF] := List.append_assoc _ _ _
        rw [← h1, List.getElem?_append_right (by simp),
          show base.length + 1 - (base ++ [cT]).length = 0 by simp]; rfl
      have hgT : cfg1[base.length]? = some cT := by
        dsimp only [cfg1]
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      have hstep1V : (ResConfigStep.resolve idx (base.length + 1) base.length).isValid
          (expandedCNF Φ annVars insts) (base ++ [cT, cF]) = true := by
        change (ResConfigStep.resolve idx (base.length + 1) base.length).isValid
          (expandedCNF Φ annVars insts) cfg1 = true
        simp [ResConfigStep.isValid, hgF, hgT, hLitF', hLitT]
      have hnext1 : (ResConfigStep.resolve idx (base.length + 1) base.length).next (base ++ [cT, cF]) =
          base ++ [cT, cF, res] := by
        change (ResConfigStep.resolve idx (base.length + 1) base.length).next cfg1 = base ++ [cT, cF, res]
        dsimp only [ResConfigStep.next, res]
        have hdF : cfg1.getD (base.length + 1) [] = cF := by
          rw [List.getD_eq_getElem?_getD, hgF, Option.getD_some]
        have hdT : cfg1.getD base.length [] = cT := by
          rw [List.getD_eq_getElem?_getD, hgT, Option.getD_some]
        rw [hdF, hdT]; dsimp only [cfg1]; rw [List.append_assoc]; rfl
      have hkeepAll : keep.all (fun i => decide (i < (base ++ [cT, cF, res]).length)) = true := by
        apply List.all_eq_true.mpr; intro i hi
        simp only [keep, List.mem_append, List.mem_range, List.mem_singleton] at hi
        simp only [List.length_append, List.length_cons, List.length_nil, decide_eq_true_eq]
        omega
      have hstep2V : (ResConfigStep.erase keep).isValid (expandedCNF Φ annVars insts)
          (base ++ [cT, cF, res]) = true := by
        simp only [ResConfigStep.isValid, Bool.and_eq_true]
        exact ⟨decide_eq_true (erase_range_snoc_nodup base.length (base.length + 2) (by omega)),
          hkeepAll⟩
      have hnext2 : (ResConfigStep.erase keep).next (base ++ [cT, cF, res]) = base ++ [res] := by
        dsimp only [ResConfigStep.next, keep]
        exact erase_range_snoc_map base [cT, cF, res] [] res 2 (by simp) rfl
      have hresCons : ∀ lt ∈ res, LitConsistent Φ pref uMap ρ lt := by
        intro lt hlt
        rcases (mem_exactResolvent cF cT idx lt).mp hlt with ⟨hlF, hne⟩ | ⟨hlT, hne⟩
        · have hlc := hconsF lt hlF
          dsimp only [LitConsistent] at hlc ⊢
          rcases hlc with ⟨hy, hq, hidx, hrv⟩
          have hyx : (annVars[lt.var.val]'lt.var.isLt).var ≠ x := fun heq => by
            rw [heq, hidxEq] at hidx
            have hvEq : lt.var = idx := Option.some.inj hidx.symm
            dsimp only [updateAssign] at hrv
            simp only [heq, ↓reduceIte] at hrv
            have hsEq : lt.sign = true := by cases hs : lt.sign <;> simp [hs] at hrv ⊢
            exact hne (by cases lt; simp_all)
          dsimp only [updateAssign] at hrv
          simp only [hyx, ↓reduceIte] at hrv
          exact ⟨mem_prefixVars_of_append_single hy hyx, hq, hidx, hrv⟩
        · have hlc := hconsT lt hlT
          dsimp only [LitConsistent] at hlc ⊢
          rcases hlc with ⟨hy, hq, hidx, hrv⟩
          have hyx : (annVars[lt.var.val]'lt.var.isLt).var ≠ x := fun heq => by
            rw [heq, hidxEq] at hidx
            have hvEq : lt.var = idx := Option.some.inj hidx.symm
            dsimp only [updateAssign] at hrv
            simp only [heq, ↓reduceIte] at hrv
            have hsEq : lt.sign = false := by cases hs : lt.sign <;> simp [hs] at hrv ⊢
            exact hne (by cases lt; simp_all)
          dsimp only [updateAssign] at hrv
          simp only [hyx, ↓reduceIte] at hrv
          exact ⟨mem_prefixVars_of_append_single hy hyx, hq, hidx, hrv⟩
      dsimp only [res, keep] at hstep1V hnext1 hstep2V hnext2
      refine ⟨(by dsimp only [ssF, cF, rF] at hvalF hrunF hstep1V hnext1 hstep2V
                  rw [resConfigValid_append, resConfigValid_append, hvalT, hrunT,
                    hvalF, resConfigRun_append, hrunT, hrunF]
                  simp [resConfigValid, hstep1V, hnext1, hstep2V]),
        (by dsimp only [ssF, cF, rF] at hrunF hnext1 hnext2
            rw [resConfigRun_append, resConfigRun_append, hrunT, hrunF]
            simp [resConfigRun, hnext1, hnext2]),
        hresCons, fun m hm => ?_⟩
      rcases mem_resConfigTrace_append base (ssT ++ ssF)
          [.resolve idx (base.length + 1) base.length, .erase keep] hm with h12 | h3
      · rcases mem_resConfigTrace_append base ssT ssF h12 with h1 | h2
        · have := htrT m h1; omega
        · rw [hrunT] at h2; have := htrF m h2; simp at this; omega
      · dsimp only [res, keep] at h3; rw [resConfigRun_append, hrunT, hrunF] at h3
        simp only [resConfigTrace, hnext1, hnext2, List.mem_cons, List.not_mem_nil, or_false] at h3
        rcases h3 with rfl | rfl | rfl <;>
          (try simp only [List.length_append, List.length_cons, List.length_nil]) <;>
          omega
    · simp only [hLitF, ↓reduceIte]
      have hLitF' : ({ var := idx, sign := true } : Lit annVars.length) ∉ cF := hLitF
      let keep := List.range base.length ++ [base.length + 1]
      have hkeepAll : keep.all (fun i => decide (i < (base ++ [cT, cF]).length)) = true := by
        apply List.all_eq_true.mpr; intro i hi
        simp only [keep, List.mem_append, List.mem_range, List.mem_singleton] at hi
        simp only [List.length_append, List.length_cons, List.length_nil, decide_eq_true_eq]
        omega
      have hstepV : (ResConfigStep.erase keep).isValid (expandedCNF Φ annVars insts)
          (base ++ [cT, cF]) = true := by
        simp only [ResConfigStep.isValid, Bool.and_eq_true]
        exact ⟨decide_eq_true (erase_range_snoc_nodup base.length (base.length + 1) (Nat.le_succ _)),
          hkeepAll⟩
      have hnext : (ResConfigStep.erase keep).next (base ++ [cT, cF]) = base ++ [cF] := by
        dsimp only [ResConfigStep.next, keep]
        exact erase_range_snoc_map base [cT, cF] [] cF 1 (by simp) rfl
      have hcFCons : ∀ lt ∈ cF, LitConsistent Φ pref uMap ρ lt := fun lt hlt => by
        have hlc := hconsF lt hlt
        dsimp only [LitConsistent] at hlc ⊢
        rcases hlc with ⟨hy, hq, hidx, hrv⟩
        have hyx : (annVars[lt.var.val]'lt.var.isLt).var ≠ x := fun heq => by
          rw [heq, hidxEq] at hidx
          have hvEq : lt.var = idx := Option.some.inj hidx.symm
          dsimp only [updateAssign] at hrv
          simp only [heq, ↓reduceIte] at hrv
          have hsEq : lt.sign = true := by cases hs : lt.sign <;> simp [hs] at hrv ⊢
          exact hLitF' (by cases lt; simp_all)
        dsimp only [updateAssign] at hrv
        simp only [hyx, ↓reduceIte] at hrv
        exact ⟨mem_prefixVars_of_append_single hy hyx, hq, hidx, hrv⟩
      dsimp only [keep] at hstepV hnext
      refine ⟨(by dsimp only [ssF, cF, rF] at hvalF hrunF hstepV
                  rw [resConfigValid_append, resConfigValid_append, hvalT, hrunT,
                    hvalF, resConfigRun_append, hrunT, hrunF]
                  simp [resConfigValid, hstepV]),
        (by dsimp only [ssF, cF, rF] at hrunF hnext
            rw [resConfigRun_append, resConfigRun_append, hrunT, hrunF]
            simp [resConfigRun, hnext]),
        hcFCons, fun m hm => ?_⟩
      rcases mem_resConfigTrace_append base (ssT ++ ssF) [.erase keep] hm with h12 | h3
      · rcases mem_resConfigTrace_append base ssT ssF h12 with h1 | h2
        · have := htrT m h1; omega
        · rw [hrunT] at h2; have := htrF m h2; simp at this; omega
      · dsimp only [keep] at h3; rw [resConfigRun_append, hrunT, hrunF] at h3
        simp only [resConfigTrace, hnext, List.mem_cons, List.not_mem_nil, or_false] at h3
        rcases h3 with rfl | rfl <;>
          (try simp only [List.length_append, List.length_cons, List.length_nil]) <;>
          omega
  · simp only [hLitT, ↓reduceIte]
    have hcTCons : ∀ lt ∈ cT, LitConsistent Φ pref uMap ρ lt := fun lt hlt => by
      have hlc := hconsT lt hlt
      dsimp only [LitConsistent] at hlc ⊢
      rcases hlc with ⟨hy, hq, hidx, hrv⟩
      have hyx : (annVars[lt.var.val]'lt.var.isLt).var ≠ x := fun heq => by
        rw [heq, hidxEq] at hidx
        have hvEq : lt.var = idx := Option.some.inj hidx.symm
        dsimp only [updateAssign] at hrv
        simp only [heq, ↓reduceIte] at hrv
        have hsEq : lt.sign = false := by cases hs : lt.sign <;> simp [hs] at hrv ⊢
        exact hLitT (by cases lt; simp_all)
      dsimp only [updateAssign] at hrv
      simp only [hyx, ↓reduceIte] at hrv
      exact ⟨mem_prefixVars_of_append_single hy hyx, hq, hidx, hrv⟩
    exact ⟨hvalT, hrunT, hcTCons, fun m hm => by have := htrT m hm; omega⟩

private theorem forallExpLinearPlan_spec (Φ : PCNF) (annVars : List AnnVar)
    (insts : List (QClause × List (Nat × Bool))) :
    ∀ (R pref : Prefix) (uMap : List (Nat × Bool)) (ρ : QAssign)
      (base : List (Clause annVars.length)),
      Φ.qprefix = pref ++ R →
      evalPrefixAux R Φ.matrix ρ = false →
      UMapAgrees pref uMap ρ →
      AllExistAnnIn Φ pref uMap annVars →
      (∀ av ∈ (collectExpInsts Φ R uMap ρ).1, av ∈ annVars) →
      (∀ inst ∈ (collectExpInsts Φ R uMap ρ).2, inst ∈ insts) →
      let res := forallExpLinearPlan Φ annVars R uMap ρ base.length
      resConfigValid (expandedCNF Φ annVars insts) base res.1 = true ∧
      resConfigRun base res.1 = base ++ [res.2] ∧
      (∀ lt ∈ res.2, LitConsistent Φ pref uMap ρ lt) ∧
      (∀ m ∈ resConfigTrace base res.1, m.length ≤ base.length + numExistVars R + 2)
  | [], _, _, _, _, hpref, hfalse, hag, hexAnn, _, hinstSub =>
      forallExpLinear_base_spec hpref hfalse hag hexAnn hinstSub
  | (.univ, u) :: R', pref, uMap, ρ, base, hpref, hfalse, hag, hexAnn, havSub, hinstSub => by
      let b : Bool :=
        if evalPrefixAux R' Φ.matrix (updateAssign ρ u false) = false then false else true
      have hbFalse : evalPrefixAux R' Φ.matrix (updateAssign ρ u b) = false := by
        dsimp only [b]; split
        · assumption
        · next hne =>
          simp only [evalPrefixAux, Bool.and_eq_false_iff] at hfalse
          rcases hfalse with hF | hT
          · exact absurd hF hne
          · exact hT
      have hnd : (prefixVars (pref ++ (.univ, u) :: R')).Nodup := by rw [← hpref]; exact Φ.wf_prefix
      have hnd' : (prefixVars pref ++ u :: prefixVars R').Nodup := by
        simpa [prefixVars, List.map_append] using hnd
      have huNot : u ∉ prefixVars pref := fun hu =>
        (List.nodup_append.mp hnd').2.2 u hu u List.mem_cons_self rfl
      have hpref' : Φ.qprefix = (pref ++ [(.univ, u)]) ++ R' := by rw [hpref, List.append_assoc]; rfl
      have hag' := uMapAgrees_univ (b := b) huNot hag
      have hexAnn' : AllExistAnnIn Φ (pref ++ [(.univ, u)]) ((u, b) :: uMap) annVars := by
        intro y hy hq
        have hyu : y ≠ u := fun heq => by
          rw [heq, hpref, quantOf_append_mid pref .univ u R' hnd] at hq; cases hq
        have hyP := mem_prefixVars_of_append_single hy hyu
        rw [annotOf_cons_univ pref ((.univ, u) :: R') hpref hyP huNot b uMap]
        exact hexAnn y hyP hq
      have havSub' : ∀ av ∈ (collectExpInsts Φ R' ((u, b) :: uMap) (updateAssign ρ u b)).1, av ∈ annVars :=
        fun av hav => havSub av (by simpa [collectExpInsts, b] using hav)
      have hinstSub' : ∀ i ∈ (collectExpInsts Φ R' ((u, b) :: uMap) (updateAssign ρ u b)).2, i ∈ insts :=
        fun i hi => hinstSub i (by simpa [collectExpInsts, b] using hi)
      obtain ⟨hval, hrun, hcons, htr⟩ := forallExpLinearPlan_spec Φ annVars insts R'
        (pref ++ [(.univ, u)]) ((u, b) :: uMap) (updateAssign ρ u b) base hpref' hbFalse hag'
        hexAnn' havSub' hinstSub'
      have hcOutCons : ∀ lt ∈ (forallExpLinearPlan Φ annVars R' ((u, b) :: uMap)
          (updateAssign ρ u b) base.length).2, LitConsistent Φ pref uMap ρ lt := fun lt hlt => by
        have hlc := hcons lt hlt
        dsimp only [LitConsistent] at hlc ⊢
        rcases hlc with ⟨hy, hq, hidx, hrv⟩
        have hyu : (annVars[lt.var.val]'lt.var.isLt).var ≠ u := fun heq => by
          rw [heq, hpref, quantOf_append_mid pref .univ u R' hnd] at hq; cases hq
        have hyP := mem_prefixVars_of_append_single hy hyu
        rw [annotOf_cons_univ pref ((.univ, u) :: R') hpref hyP huNot b uMap] at hidx
        dsimp only [updateAssign] at hrv
        simp only [hyu, ↓reduceIte] at hrv
        exact ⟨hyP, hq, hidx, hrv⟩
      have hnum : numExistVars ((.univ, u) :: R') = numExistVars R' := by simp [numExistVars]
      exact ⟨hval, hrun, hcOutCons, fun m hm => by have := htr m hm; omega⟩
  | (.exist, x) :: R', pref, uMap, ρ, base, hpref, hfalse, hag, hexAnn, havSub, hinstSub => by
      have hExBoth : evalPrefixAux R' Φ.matrix (updateAssign ρ x false) = false ∧
          evalPrefixAux R' Φ.matrix (updateAssign ρ x true) = false := by
        simpa [evalPrefixAux, Bool.or_eq_false_iff] using hfalse
      have hnd : (prefixVars (pref ++ (.exist, x) :: R')).Nodup := by rw [← hpref]; exact Φ.wf_prefix
      have hnd' : (prefixVars pref ++ x :: prefixVars R').Nodup := by
        simpa [prefixVars, List.map_append] using hnd
      have hxNot : x ∉ prefixVars pref := fun hx =>
        (List.nodup_append.mp hnd').2.2 x hx x List.mem_cons_self rfl
      have hpref' : Φ.qprefix = (pref ++ [(.exist, x)]) ++ R' := by rw [hpref, List.append_assoc]; rfl
      have havHere : annotOf Φ.qprefix x uMap ∈ annVars :=
        havSub _ (by simp [collectExpInsts])
      have hexAnn' : AllExistAnnIn Φ (pref ++ [(.exist, x)]) uMap annVars := fun y hy hq => by
        by_cases hyx : y = x
        · subst hyx; exact havHere
        · exact hexAnn y (mem_prefixVars_of_append_single hy hyx) hq
      have havSubT : ∀ av ∈ (collectExpInsts Φ R' uMap (updateAssign ρ x true)).1, av ∈ annVars :=
        fun av hav => havSub av (by simp [collectExpInsts, hav])
      have havSubF : ∀ av ∈ (collectExpInsts Φ R' uMap (updateAssign ρ x false)).1, av ∈ annVars :=
        fun av hav => havSub av (by simp [collectExpInsts, hav])
      have hinstSubT : ∀ i ∈ (collectExpInsts Φ R' uMap (updateAssign ρ x true)).2, i ∈ insts :=
        fun i hi => hinstSub i (by simp [collectExpInsts, hi])
      have hinstSubF : ∀ i ∈ (collectExpInsts Φ R' uMap (updateAssign ρ x false)).2, i ∈ insts :=
        fun i hi => hinstSub i (by simp [collectExpInsts, hi])
      obtain ⟨idx, hidxEq⟩ := indexOfAnnVar?_exists_of_mem annVars (annotOf Φ.qprefix x uMap) havHere
      obtain ⟨hvalT, hrunT, hconsT, htrT⟩ := forallExpLinearPlan_spec Φ annVars insts R'
        (pref ++ [(.exist, x)]) uMap (updateAssign ρ x true) base hpref' hExBoth.2
        (uMapAgrees_exist hxNot hag) hexAnn' havSubT hinstSubT
      dsimp only [forallExpLinearPlan]; rw [hidxEq]
      exact forallExpLinear_exist_step hpref hidxEq hvalT hrunT hconsT htrT (fun _ => by
        have ih := forallExpLinearPlan_spec Φ annVars insts R' (pref ++ [(.exist, x)]) uMap
          (updateAssign ρ x false)
          (base ++ [(forallExpLinearPlan Φ annVars R' uMap (updateAssign ρ x true) base.length).2])
          hpref' hExBoth.1 (uMapAgrees_exist hxNot hag) hexAnn' havSubF hinstSubF
        simpa [List.length_append] using ih)

/-- **Universal Linear Clause-Space Upper Bound for `∀Exp+Res`:**
every false `PCNF` `Φ` admits a blackboard `ForallExpSpaceProof Φ` with
`clauseSpace ≤ numExistVars Φ.qprefix + 2 ≤ Φ.qprefix.length + 2` (universal branching adds zero
blackboard slots or resolution steps). -/
theorem forallExp_clause_space_ub {Φ : PCNF} (hfalse : evalPCNF Φ = false) :
    ∃ π : ForallExpSpaceProof Φ,
      π.clauseSpace ≤ numExistVars Φ.qprefix + 2 ∧
      π.clauseSpace ≤ Φ.qprefix.length + 2 := by
  let col := collectExpInsts Φ Φ.qprefix [] (fun _ => false)
  obtain ⟨hval, hrun, hcons, htr⟩ := forallExpLinearPlan_spec Φ col.1 col.2 Φ.qprefix [] []
    (fun _ => false) [] rfl hfalse (fun _ hu _ => nomatch hu) (fun _ hy _ => nomatch hy)
    (fun _ h => h) (fun _ h => h)
  let r := forallExpLinearPlan Φ col.1 Φ.qprefix [] (fun _ => false) 0
  have hnil : r.2 = [] := by
    cases hcOut : r.2 with
    | nil => rfl
    | cons lt _ =>
        have hv := (hcons lt (hcOut ▸ List.mem_cons_self)).1
        simp [prefixVars] at hv
  have hder : [] ∈ resConfigRun [] r.1 := by
    change [] ∈ resConfigRun [] (forallExpLinearPlan Φ col.1 Φ.qprefix [] (fun _ => false)
      ([] : List (Clause col.1.length)).length).1
    rw [hrun]; change [] ∈ [] ++ [r.2]; rw [hnil]; exact List.mem_singleton.mpr rfl
  let π : ForallExpSpaceProof Φ := ⟨col.1, col.2, ⟨r.1, hval, hder⟩⟩
  have hcs : π.clauseSpace ≤ numExistVars Φ.qprefix + 2 := by
    dsimp only [ForallExpSpaceProof.clauseSpace, ResConfigProof.clauseSpace, π]
    apply resConfigTraceClauseSpace_le
    intro m hm
    exact Nat.le_trans (cfgResClauseSpace_le_length m) (by simpa using htr m hm)
  exact ⟨π, hcs, Nat.le_trans hcs (Nat.add_le_add_right (numExistVars_le_length _) 2)⟩

end PNP.QBFBlackboardSpaceCore


