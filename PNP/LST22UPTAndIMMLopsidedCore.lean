/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LST22TreebiasDirichletCore
import PNP.LSTConstantDepthConversionCore
import Mathlib.GroupTheory.Perm.Basic

/-!
# Unique Parse Trees (`Lemma 12–13`), Generalized Dyadic Words & `MatchPoly` Rank (`Theorem 3` Pt 1)

This module formalizes Section 2 and the setup for Section 2.2 of Nutan Limaye, Srikanth
Srinivasan, and Sébastien Tavenas, *On the Partial Derivative Method Applied to Lopsided
Set-Multilinear Polynomials* (*CCC* 2022, LIPIcs Vol. 234, Art. 32,
`https://doi.org/10.4230/LIPIcs.CCC.2022.32`; ECCC Report TR22-090,
`https://eccc.weizmann.ac.il/report/2022/090/`):

1. **Set-Multilinear Formulas, `UPT` Decomposition (`Lemma 12`), & Rank Upper Bound (`Lemma 13`,
   `Theorem 3` Part 1):**
   - Defines `SetMultilinFormula R w` with `blockSet`, `eval`, `leafCount`, `prodDepth`, and
     `WellFormed`, plus verified DAG-to-formula conversions `setMultilinCircuit_to_formula` and
     `constDepthCircuit_to_setMultilinFormula`.
   - Defines `filterByTree` and `IsUPTFor`, proving `lst22_lemma12_upt_decomp` (`≤ d ^ (3 * d)`
     canonical `UPT` terms via `card_allValidCanonicalTreesOn_le`), `lst22_lemma13_upt_relRank_ub`,
     and `Theorem 3` Part 1 (`lst22_theorem3_part1_formula`, `_constDepth`, `_circuit`).
2. **Generalized Dyadic Words, Bitwise Matching, & Full-Rank Submatrix (`Claim 15` Core):**
   - Defines `GenWordVar b := (i : Fin d) × Fin (2 ^ b i)` with `GenFormula`, `IsGenUPTFor`,
     embedding `GenFormula.toSetMultilin` (`genImbalPDMatrix_rank_le_imbalPDMatrix`), bit-index
     equivalence `bitsEquivFin` and `AllBit b`, matching `ValidMatch b S`, `matchPoly F b S M τ`,
     and exact full-rank theorem `matchPoly_genImbalPDMatrix_rank`.

The inductive `Claim 15` construction, `Lemma 14`, pure-`ℚ` `Theorem 3` Part 2, and the inline
greedy-permuted `IMM` projection (`Lemma 7`) follow in `PNP.LST22DyadicTightnessAndIMMLem7Core`.
-/

set_option autoImplicit false

namespace PNP.LST22UPTAndIMMLopsidedCore

open scoped BigOperators
open Matrix
open PNP.IteratedMatrixMultCore
open PNP.PartialDerivMatrixRankBounds
open PNP.LSTSetMultilinearImbalancedCore
open PNP.LSTConstantDepthConversionCore
open PNP.LST22TreebiasDirichletCore

/-! ## Section 1: Set-Multilinear Formulas, `UPT` Decomposition (`Lemma 12`), & `Theorem 3` Part 1 -/

/-- Auxiliary length bound: pairwise disjoint nonempty subsets of `S` have count at most `S.card`. -/
theorem pairwise_disjoint_nonempty_length_le {α : Type*} [DecidableEq α] :
    ∀ (l : List (Finset α)) (S : Finset α),
      (∀ t ∈ l, t.Nonempty ∧ t ⊆ S) →
      l.Pairwise Disjoint →
      l.length ≤ S.card
  | [], _, _, _ => Nat.zero_le _
  | a :: tl, S, hall, hpw => by
      rcases List.pairwise_cons.mp hpw with ⟨hdisj, hpw_tl⟩
      have ha := hall a List.mem_cons_self
      have hsub_tl : ∀ t ∈ tl, t.Nonempty ∧ t ⊆ S \ a := by
        intro t ht
        have ht0 := hall t (List.mem_cons_of_mem a ht)
        refine ⟨ht0.1, Finset.subset_sdiff.mpr ⟨ht0.2, (hdisj t ht).symm⟩⟩
      have hih := pairwise_disjoint_nonempty_length_le tl (S \ a) hsub_tl hpw_tl
      have hcard_sdiff : (S \ a).card + a.card = S.card := by
        rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_left, Finset.sdiff_union_self_eq_union,
          Finset.union_eq_left.mpr ha.2]
      have ha_pos : 1 ≤ a.card := Finset.card_pos.mpr ha.1
      simp only [List.length_cons]
      omega

/-- Inductive tree representation of a set-multilinear algebraic formula over word signature `w`. -/
inductive SetMultilinFormula (R : Type) {d : Nat} (w : WordSig d) where
  | const (c : R)
  | var (i : Fin d) (a : Fin (4 ^ (w i).natAbs))
  | smul (c : R) (S : Finset (Fin d)) (arg : SetMultilinFormula R w)
  | sum (S : Finset (Fin d)) (inputs : List (SetMultilinFormula R w))
  | prod (S : Finset (Fin d)) (inputs : List (SetMultilinFormula R w))

/-- Structural induction principle for `SetMultilinFormula`. -/
@[elab_as_elim]
theorem SetMultilinFormula.ind {R : Type} {d : Nat} {w : WordSig d}
    {motive : SetMultilinFormula R w → Prop}
    (const : ∀ c, motive (.const c))
    (var : ∀ i a, motive (.var i a))
    (smul : ∀ c S f, motive f → motive (.smul c S f))
    (sum : ∀ S ts, (∀ t ∈ ts, motive t) → motive (.sum S ts))
    (prod : ∀ S fs, (∀ f ∈ fs, motive f) → motive (.prod S fs)) :
    ∀ f, motive f
  | .const c => const c
  | .var i a => var i a
  | .smul c S f => smul c S f (SetMultilinFormula.ind const var smul sum prod f)
  | .sum S ts => sum S ts (fun t _ => SetMultilinFormula.ind const var smul sum prod t)
  | .prod S fs => prod S fs (fun f _ => SetMultilinFormula.ind const var smul sum prod f)
  termination_by f => sizeOf f
  decreasing_by
    all_goals
      simp_wf
      try have := List.sizeOf_lt_of_mem ‹_›
      try omega

/-- Syntactic variable-block subset computed by a `SetMultilinFormula`. -/
def SetMultilinFormula.blockSet {R : Type} {d : Nat} {w : WordSig d} :
    SetMultilinFormula R w → Finset (Fin d)
  | .const _ => ∅
  | .var i _ => {i}
  | .smul _ S _ => S
  | .sum S _ => S
  | .prod S _ => S

/-- `blockSet` of `.const` is `∅`. -/
@[simp] theorem SetMultilinFormula.blockSet_const {R : Type} {d : Nat} {w : WordSig d} (c : R) :
    (SetMultilinFormula.const (w := w) c).blockSet = ∅ := rfl

/-- `blockSet` of `.var i a` is `{i}`. -/
@[simp] theorem SetMultilinFormula.blockSet_var {R : Type} {d : Nat} {w : WordSig d}
    (i : Fin d) (a : Fin (4 ^ (w i).natAbs)) :
    (SetMultilinFormula.var (R := R) (w := w) i a).blockSet = {i} := rfl

/-- `blockSet` of `.smul c S f` is `S`. -/
@[simp] theorem SetMultilinFormula.blockSet_smul {R : Type} {d : Nat} {w : WordSig d}
    (c : R) (S : Finset (Fin d)) (f : SetMultilinFormula R w) :
    (SetMultilinFormula.smul c S f).blockSet = S := rfl

/-- `blockSet` of `.sum S ts` is `S`. -/
@[simp] theorem SetMultilinFormula.blockSet_sum {R : Type} {d : Nat} {w : WordSig d}
    (S : Finset (Fin d)) (ts : List (SetMultilinFormula R w)) :
    (SetMultilinFormula.sum S ts).blockSet = S := rfl

/-- `blockSet` of `.prod S fs` is `S`. -/
@[simp] theorem SetMultilinFormula.blockSet_prod {R : Type} {d : Nat} {w : WordSig d}
    (S : Finset (Fin d)) (fs : List (SetMultilinFormula R w)) :
    (SetMultilinFormula.prod S fs).blockSet = S := rfl

/-- Formal polynomial computed by a `SetMultilinFormula`. -/
noncomputable def SetMultilinFormula.eval {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d} :
    SetMultilinFormula R w → MvPolynomial (WordVar w) R
  | .const c => MvPolynomial.C c
  | .var i a => MvPolynomial.X ⟨i, a⟩
  | .smul c _ f => c • f.eval
  | .sum _ ts => (ts.map SetMultilinFormula.eval).sum
  | .prod _ fs => (fs.map SetMultilinFormula.eval).prod
  termination_by f => sizeOf f
  decreasing_by
    all_goals
      simp_wf
      try have := List.sizeOf_lt_of_mem ‹_›
      try omega

/-- Evaluation of `.const c`. -/
@[simp] theorem SetMultilinFormula.eval_const {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d}
    (c : R) : (SetMultilinFormula.const (w := w) c).eval = MvPolynomial.C c := by
  rw [SetMultilinFormula.eval]

/-- Evaluation of `.var i a`. -/
@[simp] theorem SetMultilinFormula.eval_var {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d}
    (i : Fin d) (a : Fin (4 ^ (w i).natAbs)) :
    (SetMultilinFormula.var (R := R) (w := w) i a).eval = MvPolynomial.X ⟨i, a⟩ := by
  rw [SetMultilinFormula.eval]

/-- Evaluation of `.smul c S f`. -/
@[simp] theorem SetMultilinFormula.eval_smul {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d}
    (c : R) (S : Finset (Fin d)) (f : SetMultilinFormula R w) :
    (SetMultilinFormula.smul c S f).eval = c • f.eval := by
  rw [SetMultilinFormula.eval]

/-- Evaluation of `.sum S ts`. -/
@[simp] theorem SetMultilinFormula.eval_sum {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d}
    (S : Finset (Fin d)) (ts : List (SetMultilinFormula R w)) :
    (SetMultilinFormula.sum S ts).eval = (ts.map SetMultilinFormula.eval).sum := by
  rw [SetMultilinFormula.eval]

/-- Evaluation of `.prod S fs`. -/
@[simp] theorem SetMultilinFormula.eval_prod {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d}
    (S : Finset (Fin d)) (fs : List (SetMultilinFormula R w)) :
    (SetMultilinFormula.prod S fs).eval = (fs.map SetMultilinFormula.eval).prod := by
  rw [SetMultilinFormula.eval]

/-- Leaf count of a `SetMultilinFormula` (total variable/constant leaves in the formula tree). -/
def SetMultilinFormula.leafCount {R : Type} {d : Nat} {w : WordSig d} :
    SetMultilinFormula R w → Nat
  | .const _ => 1
  | .var _ _ => 1
  | .smul _ _ f => f.leafCount
  | .sum _ ts => (ts.map SetMultilinFormula.leafCount).sum
  | .prod _ fs => (fs.map SetMultilinFormula.leafCount).sum
  termination_by f => sizeOf f
  decreasing_by
    all_goals
      simp_wf
      try have := List.sizeOf_lt_of_mem ‹_›
      try omega

/-- Leaf count of `.const c` is `1`. -/
@[simp] theorem SetMultilinFormula.leafCount_const {R : Type} {d : Nat} {w : WordSig d} (c : R) :
    (SetMultilinFormula.const (w := w) c).leafCount = 1 := by
  rw [SetMultilinFormula.leafCount]

/-- Leaf count of `.var i a` is `1`. -/
@[simp] theorem SetMultilinFormula.leafCount_var {R : Type} {d : Nat} {w : WordSig d}
    (i : Fin d) (a : Fin (4 ^ (w i).natAbs)) :
    (SetMultilinFormula.var (R := R) (w := w) i a).leafCount = 1 := by
  rw [SetMultilinFormula.leafCount]

/-- Leaf count of `.smul c S f` is `f.leafCount`. -/
@[simp] theorem SetMultilinFormula.leafCount_smul {R : Type} {d : Nat} {w : WordSig d}
    (c : R) (S : Finset (Fin d)) (f : SetMultilinFormula R w) :
    (SetMultilinFormula.smul c S f).leafCount = f.leafCount := by
  rw [SetMultilinFormula.leafCount]

/-- Leaf count of `.sum S ts`. -/
@[simp] theorem SetMultilinFormula.leafCount_sum {R : Type} {d : Nat} {w : WordSig d}
    (S : Finset (Fin d)) (ts : List (SetMultilinFormula R w)) :
    (SetMultilinFormula.sum S ts).leafCount = (ts.map SetMultilinFormula.leafCount).sum := by
  rw [SetMultilinFormula.leafCount]

/-- Leaf count of `.prod S fs`. -/
@[simp] theorem SetMultilinFormula.leafCount_prod {R : Type} {d : Nat} {w : WordSig d}
    (S : Finset (Fin d)) (fs : List (SetMultilinFormula R w)) :
    (SetMultilinFormula.prod S fs).leafCount = (fs.map SetMultilinFormula.leafCount).sum := by
  rw [SetMultilinFormula.leafCount]

/-- Product-depth (maximum nesting of `.prod` nodes) of a `SetMultilinFormula`. -/
def SetMultilinFormula.prodDepth {R : Type} {d : Nat} {w : WordSig d} :
    SetMultilinFormula R w → Nat
  | .const _ => 0
  | .var _ _ => 0
  | .smul _ _ f => f.prodDepth
  | .sum _ ts => listMax (ts.map SetMultilinFormula.prodDepth)
  | .prod _ fs => listMax (fs.map SetMultilinFormula.prodDepth) + 1
  termination_by f => sizeOf f
  decreasing_by
    all_goals
      simp_wf
      try have := List.sizeOf_lt_of_mem ‹_›
      try omega

/-- Product-depth of `.const c` is `0`. -/
@[simp] theorem SetMultilinFormula.prodDepth_const {R : Type} {d : Nat} {w : WordSig d} (c : R) :
    (SetMultilinFormula.const (w := w) c).prodDepth = 0 := by
  rw [SetMultilinFormula.prodDepth]

/-- Product-depth of `.var i a` is `0`. -/
@[simp] theorem SetMultilinFormula.prodDepth_var {R : Type} {d : Nat} {w : WordSig d}
    (i : Fin d) (a : Fin (4 ^ (w i).natAbs)) :
    (SetMultilinFormula.var (R := R) (w := w) i a).prodDepth = 0 := by
  rw [SetMultilinFormula.prodDepth]

/-- Product-depth of `.smul c S f` is `f.prodDepth`. -/
@[simp] theorem SetMultilinFormula.prodDepth_smul {R : Type} {d : Nat} {w : WordSig d}
    (c : R) (S : Finset (Fin d)) (f : SetMultilinFormula R w) :
    (SetMultilinFormula.smul c S f).prodDepth = f.prodDepth := by
  rw [SetMultilinFormula.prodDepth]

/-- Product-depth of `.sum S ts`. -/
@[simp] theorem SetMultilinFormula.prodDepth_sum {R : Type} {d : Nat} {w : WordSig d}
    (S : Finset (Fin d)) (ts : List (SetMultilinFormula R w)) :
    (SetMultilinFormula.sum S ts).prodDepth = listMax (ts.map SetMultilinFormula.prodDepth) := by
  rw [SetMultilinFormula.prodDepth]

/-- Product-depth of `.prod S fs`. -/
@[simp] theorem SetMultilinFormula.prodDepth_prod {R : Type} {d : Nat} {w : WordSig d}
    (S : Finset (Fin d)) (fs : List (SetMultilinFormula R w)) :
    (SetMultilinFormula.prod S fs).prodDepth = listMax (fs.map SetMultilinFormula.prodDepth) + 1 := by
  rw [SetMultilinFormula.prodDepth]

/-- Local and recursive set-multilinear well-formedness of a `SetMultilinFormula`. -/
def SetMultilinFormula.WellFormed {R : Type} {d : Nat} {w : WordSig d} :
    SetMultilinFormula R w → Prop
  | .const _ => True
  | .var _ _ => True
  | .smul _ S f => f.WellFormed ∧ f.blockSet = S
  | .sum S ts => ∀ t ∈ ts, t.WellFormed ∧ t.blockSet = S
  | .prod S fs =>
      (∀ f ∈ fs, f.WellFormed ∧ f.blockSet.Nonempty) ∧
      fs.Pairwise (fun a b => Disjoint a.blockSet b.blockSet) ∧
      fs.foldr (fun f acc => f.blockSet ∪ acc) ∅ = S
  termination_by f => sizeOf f
  decreasing_by
    all_goals
      simp_wf
      try have := List.sizeOf_lt_of_mem ‹_›
      try omega

/-- `.const` is well-formed. -/
@[simp] theorem SetMultilinFormula.wellFormed_const {R : Type} {d : Nat} {w : WordSig d} (c : R) :
    (SetMultilinFormula.const (w := w) c).WellFormed := by
  rw [SetMultilinFormula.WellFormed]; trivial

/-- `.var` is well-formed. -/
@[simp] theorem SetMultilinFormula.wellFormed_var {R : Type} {d : Nat} {w : WordSig d}
    (i : Fin d) (a : Fin (4 ^ (w i).natAbs)) :
    (SetMultilinFormula.var (R := R) (w := w) i a).WellFormed := by
  rw [SetMultilinFormula.WellFormed]; trivial

/-- Well-formedness of `.smul`. -/
@[simp] theorem SetMultilinFormula.wellFormed_smul {R : Type} {d : Nat} {w : WordSig d}
    (c : R) (S : Finset (Fin d)) (f : SetMultilinFormula R w) :
    (SetMultilinFormula.smul c S f).WellFormed ↔ f.WellFormed ∧ f.blockSet = S := by
  rw [SetMultilinFormula.WellFormed]

/-- Well-formedness of `.sum`. -/
@[simp] theorem SetMultilinFormula.wellFormed_sum {R : Type} {d : Nat} {w : WordSig d}
    (S : Finset (Fin d)) (ts : List (SetMultilinFormula R w)) :
    (SetMultilinFormula.sum S ts).WellFormed ↔ ∀ t ∈ ts, t.WellFormed ∧ t.blockSet = S := by
  rw [SetMultilinFormula.WellFormed]

/-- Well-formedness of `.prod`. -/
@[simp] theorem SetMultilinFormula.wellFormed_prod {R : Type} {d : Nat} {w : WordSig d}
    (S : Finset (Fin d)) (fs : List (SetMultilinFormula R w)) :
    (SetMultilinFormula.prod S fs).WellFormed ↔
      (∀ f ∈ fs, f.WellFormed ∧ f.blockSet.Nonempty) ∧
      fs.Pairwise (fun a b => Disjoint a.blockSet b.blockSet) ∧
      fs.foldr (fun f acc => f.blockSet ∪ acc) ∅ = S := by
  rw [SetMultilinFormula.WellFormed]

/-- Every well-formed `SetMultilinFormula` evaluates to a polynomial set-multilinear on `f.blockSet`. -/
theorem SetMultilinFormula.eval_isSetMultilinearOn {R : Type} [CommSemiring R] {d : Nat}
    {w : WordSig d} :
    ∀ f : SetMultilinFormula R w, f.WellFormed → IsSetMultilinearOn w f.blockSet f.eval := by
  intro f
  induction f using SetMultilinFormula.ind with
  | const c => intro _; simpa using isSetMultilinearOn_C w c
  | var i a => intro _; simpa using isSetMultilinearOn_X (R := R) w i a
  | smul c S g ih =>
      intro hw
      rw [SetMultilinFormula.wellFormed_smul] at hw
      simp only [SetMultilinFormula.blockSet_smul, SetMultilinFormula.eval_smul]
      rw [← hw.2]
      exact isSetMultilinearOn_smul c (ih hw.1)
  | sum S ts ih =>
      intro hw
      rw [SetMultilinFormula.wellFormed_sum] at hw
      simp only [SetMultilinFormula.blockSet_sum, SetMultilinFormula.eval_sum]
      have haux : ∀ (ls : List (SetMultilinFormula R w)),
          (∀ t ∈ ls, IsSetMultilinearOn w t.blockSet t.eval) →
          (∀ t ∈ ls, t.blockSet = S) →
          IsSetMultilinearOn w S (ls.map SetMultilinFormula.eval).sum := by
        intro ls hls_sm hls_bs
        induction ls with
        | nil => simpa using isSetMultilinearOn_zero w S
        | cons t tl iht =>
            simp only [List.map_cons, List.sum_cons]
            refine isSetMultilinearOn_add ?_ (iht (fun x hx => hls_sm x (List.mem_cons_of_mem t hx))
              (fun x hx => hls_bs x (List.mem_cons_of_mem t hx)))
            rw [← hls_bs t List.mem_cons_self]
            exact hls_sm t List.mem_cons_self
      exact haux ts (fun t ht => ih t ht (hw t ht).1) (fun t ht => (hw t ht).2)
  | prod S fs ih =>
      intro hw
      rw [SetMultilinFormula.wellFormed_prod] at hw
      rcases hw with ⟨hw_mem, hpw, hfold⟩
      simp only [SetMultilinFormula.blockSet_prod, SetMultilinFormula.eval_prod]
      rw [← hfold]
      have haux : ∀ (ls : List (SetMultilinFormula R w)),
          (∀ f ∈ ls, IsSetMultilinearOn w f.blockSet f.eval) →
          ls.Pairwise (fun a b => Disjoint a.blockSet b.blockSet) →
          IsSetMultilinearOn w (ls.foldr (fun f acc => f.blockSet ∪ acc) ∅)
            (ls.map SetMultilinFormula.eval).prod := by
        intro ls hls_sm hls_pw
        induction ls with
        | nil => simpa [MvPolynomial.C_1] using isSetMultilinearOn_C (R := R) w (1 : R)
        | cons a tl iht =>
            simp only [List.foldr_cons, List.map_cons, List.prod_cons]
            rcases List.pairwise_cons.mp hls_pw with ⟨hdisj_a, hpw_tl⟩
            have hdisj_u : Disjoint a.blockSet (tl.foldr (fun f acc => f.blockSet ∪ acc) ∅) := by
              clear hls_sm hls_pw hpw_tl iht
              induction tl with
              | nil => simp
              | cons b bs ihb =>
                  simp only [List.foldr_cons]
                  exact Finset.disjoint_union_right.mpr ⟨hdisj_a b List.mem_cons_self,
                    ihb (fun x hx => hdisj_a x (List.mem_cons_of_mem b hx))⟩
            exact isSetMultilinearOn_mul hdisj_u (hls_sm a List.mem_cons_self)
              (iht (fun x hx => hls_sm x (List.mem_cons_of_mem a hx)) hpw_tl)
      exact haux fs (fun f hf => ih f hf (hw_mem f hf).1) hpw

private theorem list_attach_map_eq {α β : Type*} (l : List α) (f : α → β)
    (g : {x // x ∈ l} → β) (hg : ∀ x, g x = f x.1) :
    l.attach.map g = l.map f := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, hg]
      congr 1
      exact ih (fun x => f x.1) (fun _ => rfl)

private theorem list_sum_map_le_mul {α : Type*} (l : List α) (f : α → Nat) (M : Nat)
    (h : ∀ x ∈ l, f x ≤ M) : (l.map f).sum ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      rw [Nat.add_comm (as.length * M) M]
      exact Nat.add_le_add (h a List.mem_cons_self)
        (ih fun x hx => h x (List.mem_cons_of_mem a hx))

/-- Convert a well-formed `SetMultilinAlgCircuit` wire into a `SetMultilinFormula` using
`evalWire_in_nonSum_span` and `pairwise_disjoint_nonempty_length_le`. -/
theorem setMultilinCircuit_to_formula {R : Type} [CommRing R] {d : Nat} {w : WordSig d}
    (C : SetMultilinAlgCircuit R w) (hWF : C.WellFormed) :
    ∀ δ : Nat, ∀ i : Nat, i < C.gates.length → C.wireProdDepth i ≤ δ →
      ∃ F : SetMultilinFormula R w,
        F.WellFormed ∧
        F.blockSet = C.wireSet i ∧
        F.eval = C.evalWire i ∧
        F.prodDepth ≤ δ ∧
        F.leafCount ≤ (max 1 d) ^ δ * C.size ^ (δ + 1) := by
  classical
  intro δ
  induction δ with
  | zero =>
      intro i hi hpd
      obtain ⟨coeffs, hsupp, heq⟩ := C.evalWire_in_nonSum_span hWF i hi
      let active : List (Fin C.gates.length) :=
        (List.finRange C.gates.length).filter (fun k => decide (coeffs k ≠ 0))
      have hterm : ∀ k ∈ active,
          ∃ T : SetMultilinFormula R w,
            T.WellFormed ∧ T.blockSet = C.wireSet i ∧
            T.eval = coeffs k • C.evalWire k.val ∧ T.prodDepth = 0 ∧ T.leafCount = 1 := by
        intro k hk
        have hk_ne : coeffs k ≠ 0 := by
          have := (List.mem_filter.mp hk).2
          simpa using this
        have hs := hsupp k hk_ne
        have hpd0 : C.wireProdDepth k.val = 0 := Nat.eq_zero_of_le_zero (hs.2.2.trans hpd)
        have hge_k := C.evalWire_eq_gate hWF k.isLt
        have hpd_k := C.wireProdDepth_eq_gate hWF k.isLt
        have hws_k : C.wireSet k.val = (C.gates[k.val]'k.isLt).blockSet := by
          simp [SetMultilinAlgCircuit.wireSet, k.isLt]
        cases hg : C.gates[k.val]'k.isLt with
        | const c =>
            have hS : C.wireSet i = ∅ := by rw [← hs.2.1, hws_k, hg]; rfl
            refine ⟨.smul (coeffs k) (C.wireSet i) (.const c), ?_, rfl, ?_, by simp, by simp⟩
            · simp [hS]
            · simp only [SetMultilinFormula.eval_smul, SetMultilinFormula.eval_const]
              rw [hge_k, hg]; rfl
        | var idx a =>
            have hS : C.wireSet i = {idx} := by rw [← hs.2.1, hws_k, hg]; rfl
            refine ⟨.smul (coeffs k) (C.wireSet i) (.var idx a), ?_, rfl, ?_, by simp, by simp⟩
            · simp [hS]
            · simp only [SetMultilinFormula.eval_smul, SetMultilinFormula.eval_var]
              rw [hge_k, hg]; rfl
        | smul _ _ _ =>
            have hns := hs.1; rw [hg] at hns; simp [SetMultilinGate.isSum] at hns
        | sum _ _ =>
            have hns := hs.1; rw [hg] at hns; simp [SetMultilinGate.isSum] at hns
        | prod _ _ =>
            rw [hg] at hpd_k
            simp only [setMultilinGateProdDepth] at hpd_k
            omega
      choose termFn hterm_spec using hterm
      let ts : List (SetMultilinFormula R w) := active.attach.map (fun ⟨k, hk⟩ => termFn k hk)
      refine ⟨.sum (C.wireSet i) ts, ?_, rfl, ?_, ?_, ?_⟩
      · rw [SetMultilinFormula.wellFormed_sum]
        intro t ht
        rcases List.mem_map.mp ht with ⟨⟨k, hk⟩, _, rfl⟩
        exact ⟨(hterm_spec k hk).1, (hterm_spec k hk).2.1⟩
      · simp only [SetMultilinFormula.eval_sum, ts, List.map_map, Function.comp_def]
        have hmap : (active.attach.map fun x => (termFn x.1 x.2).eval) =
            active.map (fun k => coeffs k • C.evalWire k.val) := by
          have h1 : (active.attach.map fun x => (termFn x.1 x.2).eval) =
              active.attach.map (fun x => coeffs x.1 • C.evalWire x.1.val) :=
            List.map_congr_left fun x _ => (hterm_spec x.1 x.2).2.2.1
          rw [h1]
          clear hterm_spec ts h1
          induction active with
          | nil => simp
          | cons a as ih => simp [List.attach_cons]
        rw [hmap, heq]
        have hsum_active : (active.map fun k => coeffs k • C.evalWire k.val).sum =
            ∑ k : Fin C.gates.length, coeffs k • C.evalWire k.val := by
          have hlist : (∑ k : Fin C.gates.length, coeffs k • C.evalWire k.val) =
              ((List.finRange C.gates.length).map fun k => coeffs k • C.evalWire k.val).sum := by
            rw [← List.toFinset_finRange C.gates.length,
              ← List.sum_toFinset _ (List.nodup_finRange C.gates.length)]
          rw [hlist]
          clear hterm_spec ts hmap hlist heq hsupp hpd
          dsimp only [active]
          induction (List.finRange C.gates.length) with
          | nil => simp
          | cons a as ih =>
              simp only [List.filter_cons]
              by_cases ha : coeffs a ≠ 0
              · rw [ite_eq_left (decide_eq_true ha),
                  List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
              · push Not at ha
                have hnd : ¬ (decide (coeffs a ≠ 0) = true) := by simp [ha]
                rw [ite_eq_right hnd, ih,
                  List.map_cons, List.sum_cons, ha, zero_smul, zero_add]
        exact hsum_active
      · simp only [SetMultilinFormula.prodDepth_sum, ts]
        refine listMax_le_iff.mpr fun x hx => ?_
        rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
        rcases List.mem_map.mp ht with ⟨⟨k, hk⟩, _, rfl⟩
        exact le_of_eq (hterm_spec k hk).2.2.2.1
      · simp only [SetMultilinFormula.leafCount_sum, ts, List.map_map, Function.comp_def]
        have hmap_lc : (active.attach.map fun x => (termFn x.1 x.2).leafCount) =
            active.attach.map (fun _ => 1) :=
          List.map_congr_left fun x _ => (hterm_spec x.1 x.2).2.2.2.2
        rw [hmap_lc]
        have hlen_act : active.length ≤ C.gates.length := by
          dsimp only [active]
          exact (List.length_filter_le _ _).trans_eq (List.length_finRange)
        have hsum1 : (active.attach.map fun _ => 1).sum = active.length := by
          clear hterm_spec ts hmap_lc hlen_act
          induction active with
          | nil => simp
          | cons a as ih => simp [List.attach_cons, Nat.add_comm]
        rw [hsum1, pow_zero, one_mul, pow_one]
        unfold SetMultilinAlgCircuit.size
        omega
  | succ δ' ih =>
      intro i hi hpd
      obtain ⟨coeffs, hsupp, heq⟩ := C.evalWire_in_nonSum_span hWF i hi
      let active : List (Fin C.gates.length) :=
        (List.finRange C.gates.length).filter (fun k => decide (coeffs k ≠ 0))
      have hterm : ∀ k ∈ active,
          ∃ T : SetMultilinFormula R w,
            T.WellFormed ∧ T.blockSet = C.wireSet i ∧
            T.eval = coeffs k • C.evalWire k.val ∧ T.prodDepth ≤ δ' + 1 ∧
            T.leafCount ≤ max 1 d * ((max 1 d) ^ δ' * C.size ^ (δ' + 1)) := by
        intro k hk
        have hk_ne : coeffs k ≠ 0 := by
          have := (List.mem_filter.mp hk).2
          simpa using this
        have hs := hsupp k hk_ne
        have hpd_le : C.wireProdDepth k.val ≤ δ' + 1 := hs.2.2.trans hpd
        have hge_k := C.evalWire_eq_gate hWF k.isLt
        have hpd_k := C.wireProdDepth_eq_gate hWF k.isLt
        have hgw_k := hWF.1 k.val k.isLt
        have hws_k : C.wireSet k.val = (C.gates[k.val]'k.isLt).blockSet := by
          simp [SetMultilinAlgCircuit.wireSet, k.isLt]
        have hc_ge1 : 1 ≤ C.size := by unfold SetMultilinAlgCircuit.size; omega
        have hmax_ge1 : 1 ≤ max 1 d := le_max_left 1 d
        have hpow_ge1 : 1 ≤ (max 1 d) ^ δ' * C.size ^ (δ' + 1) :=
          Nat.mul_pos (Nat.one_le_pow _ _ hmax_ge1) (Nat.one_le_pow _ _ hc_ge1)
        cases hg : C.gates[k.val]'k.isLt with
        | const c =>
            have hS : C.wireSet i = ∅ := by rw [← hs.2.1, hws_k, hg]; rfl
            refine ⟨.smul (coeffs k) (C.wireSet i) (.const c), by simp [hS], rfl, ?_,
              by simp, ?_⟩
            · simp only [SetMultilinFormula.eval_smul, SetMultilinFormula.eval_const]
              rw [hge_k, hg]; rfl
            · simp only [SetMultilinFormula.leafCount_smul, SetMultilinFormula.leafCount_const]
              exact Nat.mul_pos hmax_ge1 hpow_ge1
        | var idx a =>
            have hS : C.wireSet i = {idx} := by rw [← hs.2.1, hws_k, hg]; rfl
            refine ⟨.smul (coeffs k) (C.wireSet i) (.var idx a), by simp [hS], rfl, ?_,
              by simp, ?_⟩
            · simp only [SetMultilinFormula.eval_smul, SetMultilinFormula.eval_var]
              rw [hge_k, hg]; rfl
            · simp only [SetMultilinFormula.leafCount_smul, SetMultilinFormula.leafCount_var]
              exact Nat.mul_pos hmax_ge1 hpow_ge1
        | smul _ _ _ =>
            have hns := hs.1; rw [hg] at hns; simp [SetMultilinGate.isSum] at hns
        | sum _ _ =>
            have hns := hs.1; rw [hg] at hns; simp [SetMultilinGate.isSum] at hns
        | prod S inputs =>
            rw [hg] at hge_k hpd_k hgw_k
            have hS_eq : C.wireSet i = S := by rw [← hs.2.1, hws_k, hg]; rfl
            have hfac : ∀ j ∈ inputs,
                ∃ G : SetMultilinFormula R w,
                  G.WellFormed ∧ G.blockSet = C.wireSet j ∧
                  G.eval = C.evalWire j ∧ G.prodDepth ≤ δ' ∧
                  G.leafCount ≤ (max 1 d) ^ δ' * C.size ^ (δ' + 1) := by
              intro j hj
              have hj_lt : j < C.gates.length := (hgw_k.1 j hj).1.trans k.isLt
              have hj_pd : C.wireProdDepth j ≤ δ' := by
                have h1 : natAt C.wireProdDepths j ≤
                    listMax (inputs.map (natAt C.wireProdDepths)) :=
                  le_listMax (List.mem_map.mpr ⟨j, hj, rfl⟩)
                unfold SetMultilinAlgCircuit.wireProdDepth at hpd_le hpd_k
                rw [setMultilinGateProdDepth] at hpd_k
                have hpd_k' : natAt C.wireProdDepths k.val =
                    listMax (inputs.map (natAt C.wireProdDepths)) + 1 := hpd_k
                change natAt C.wireProdDepths j ≤ δ'
                omega
              exact ih j hj_lt hj_pd
            choose facFn hfac_spec using hfac
            let gs : List (SetMultilinFormula R w) := inputs.attach.map (fun ⟨j, hj⟩ => facFn j hj)
            have hgs_len : inputs.length ≤ d := by
              have hpw_ws : (inputs.map C.wireSet).Pairwise Disjoint :=
                List.pairwise_map.mpr hgw_k.2.1
              have hall_ws : ∀ t ∈ inputs.map C.wireSet, t.Nonempty ∧ t ⊆ Finset.univ := by
                intro t ht
                rcases List.mem_map.mp ht with ⟨j, hj, rfl⟩
                exact ⟨(hgw_k.1 j hj).2, Finset.subset_univ _⟩
              have hlen := pairwise_disjoint_nonempty_length_le (inputs.map C.wireSet)
                Finset.univ hall_ws hpw_ws
              simpa using hlen
            refine ⟨.smul (coeffs k) (C.wireSet i) (.prod S gs), ?_, rfl, ?_, ?_, ?_⟩
            · rw [SetMultilinFormula.wellFormed_smul]
              refine ⟨?_, hS_eq.symm⟩
              rw [SetMultilinFormula.wellFormed_prod]
              refine ⟨fun g hg_mem => ?_, ?_, ?_⟩
              · rcases List.mem_map.mp hg_mem with ⟨⟨j, hj⟩, _, rfl⟩
                have hsj := hfac_spec j hj
                exact ⟨hsj.1, by rw [hsj.2.1]; exact (hgw_k.1 j hj).2⟩
              · dsimp only [gs]
                rw [List.pairwise_map]
                have hatt : inputs.attach.Pairwise (fun a b => Disjoint (C.wireSet a.1) (C.wireSet b.1)) := by
                  have hpw_in := hgw_k.2.1
                  have aux : ∀ (l : List Nat), l.Pairwise (fun a b => Disjoint (C.wireSet a) (C.wireSet b)) →
                      l.attach.Pairwise (fun a b => Disjoint (C.wireSet a.1) (C.wireSet b.1)) := by
                    intro l
                    induction l with
                    | nil => intro _; exact .nil
                    | cons a as iha =>
                        intro hpw_l
                        rw [List.attach_cons, List.pairwise_cons]
                        rcases List.pairwise_cons.mp hpw_l with ⟨ha_disj, has_pw⟩
                        refine ⟨fun b hb => ?_, ?_⟩
                        · rcases List.mem_map.mp hb with ⟨x, _, rfl⟩
                          exact ha_disj x.1 x.2
                        · rw [List.pairwise_map]
                          exact iha has_pw
                  exact aux inputs hpw_in
                refine List.Pairwise.imp_of_mem (fun {a b} _ _ hab => ?_) hatt
                rw [(hfac_spec a.1 a.2).2.1, (hfac_spec b.1 b.2).2.1]
                exact hab
              · rw [← hgw_k.2.2]
                dsimp only [gs]
                have hfold : ∀ (ls : List Nat) (hls : ∀ j ∈ ls, j ∈ inputs),
                    ((ls.attach.map fun x => facFn x.1 (hls x.1 x.2)).foldr
                      (fun f acc => f.blockSet ∪ acc) ∅) =
                      ls.foldr (fun j acc => C.wireSet j ∪ acc) ∅ := by
                  intro ls
                  induction ls with
                  | nil => intro _; simp
                  | cons a as iha =>
                      intro hls
                      simp only [List.attach_cons, List.map_cons, List.map_map,
                        Function.comp_def, List.foldr_cons]
                      rw [(hfac_spec a (hls a List.mem_cons_self)).2.1]
                      congr 1
                      exact iha (fun y hy => hls y (List.mem_cons_of_mem a hy))
                exact hfold inputs (fun _ h => h)
            · simp only [SetMultilinFormula.eval_smul, SetMultilinFormula.eval_prod]
              rw [hge_k]
              simp only [evalSetMultilinGate]
              change coeffs k • (gs.map SetMultilinFormula.eval).prod =
                coeffs k • (inputs.map C.evalWire).prod
              congr 1
              dsimp only [gs]
              have hprod : ∀ (ls : List Nat) (hls : ∀ j ∈ ls, j ∈ inputs),
                  (ls.attach.map fun x => facFn x.1 (hls x.1 x.2)).map SetMultilinFormula.eval =
                    ls.map C.evalWire := by
                intro ls hls
                rw [List.map_map]
                have aux : ∀ (l : List Nat) (f : {x // x ∈ l} → MvPolynomial (WordVar w) R)
                    (hf : ∀ x, f x = C.evalWire x.1), l.attach.map f = l.map C.evalWire := by
                  intro l
                  induction l with
                  | nil => intro _ _; simp
                  | cons a as iha =>
                      intro f hf
                      simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, hf]
                      congr 1
                      exact iha (fun x => C.evalWire x.1) (fun _ => rfl)
                exact aux ls _ (fun x => (hfac_spec x.1 (hls x.1 x.2)).2.2.1)
              rw [hprod inputs (fun _ h => h)]
            · simp only [SetMultilinFormula.prodDepth_smul, SetMultilinFormula.prodDepth_prod]
              have hmax_pd : listMax (gs.map SetMultilinFormula.prodDepth) ≤ δ' := by
                refine listMax_le_iff.mpr fun x hx => ?_
                rcases List.mem_map.mp hx with ⟨g, hg_mem, rfl⟩
                rcases List.mem_map.mp hg_mem with ⟨⟨j, hj⟩, _, rfl⟩
                exact (hfac_spec j hj).2.2.2.1
              omega
            · simp only [SetMultilinFormula.leafCount_smul, SetMultilinFormula.leafCount_prod]
              have hsum_lc : (gs.map SetMultilinFormula.leafCount).sum ≤
                  gs.length * ((max 1 d) ^ δ' * C.size ^ (δ' + 1)) := by
                refine list_sum_map_le_mul gs SetMultilinFormula.leafCount _ fun g hg_mem => ?_
                rcases List.mem_map.mp hg_mem with ⟨⟨j, hj⟩, _, rfl⟩
                exact (hfac_spec j hj).2.2.2.2
              have hgs_len_eq : gs.length = inputs.length := by
                simp [gs, List.length_attach]
              calc (gs.map SetMultilinFormula.leafCount).sum
                  ≤ gs.length * ((max 1 d) ^ δ' * C.size ^ (δ' + 1)) := hsum_lc
                _ ≤ max 1 d * ((max 1 d) ^ δ' * C.size ^ (δ' + 1)) :=
                    Nat.mul_le_mul_right _ (by rw [hgs_len_eq]; exact hgs_len.trans (le_max_right 1 d))
      choose termFn hterm_spec using hterm
      let ts : List (SetMultilinFormula R w) := active.attach.map (fun ⟨k, hk⟩ => termFn k hk)
      refine ⟨.sum (C.wireSet i) ts, ?_, rfl, ?_, ?_, ?_⟩
      · rw [SetMultilinFormula.wellFormed_sum]
        intro t ht
        rcases List.mem_map.mp ht with ⟨⟨k, hk⟩, _, rfl⟩
        exact ⟨(hterm_spec k hk).1, (hterm_spec k hk).2.1⟩
      · simp only [SetMultilinFormula.eval_sum, ts, List.map_map, Function.comp_def]
        have hmap : (active.attach.map fun x => (termFn x.1 x.2).eval) =
            active.map (fun k => coeffs k • C.evalWire k.val) := by
          have h1 : (active.attach.map fun x => (termFn x.1 x.2).eval) =
              active.attach.map (fun x => coeffs x.1 • C.evalWire x.1.val) :=
            List.map_congr_left fun x _ => (hterm_spec x.1 x.2).2.2.1
          rw [h1]
          clear hterm_spec ts h1
          induction active with
          | nil => simp
          | cons a as ih => simp [List.attach_cons]
        rw [hmap, heq]
        have hsum_active : (active.map fun k => coeffs k • C.evalWire k.val).sum =
            ∑ k : Fin C.gates.length, coeffs k • C.evalWire k.val := by
          have hlist : (∑ k : Fin C.gates.length, coeffs k • C.evalWire k.val) =
              ((List.finRange C.gates.length).map fun k => coeffs k • C.evalWire k.val).sum := by
            rw [← List.toFinset_finRange C.gates.length,
              ← List.sum_toFinset _ (List.nodup_finRange C.gates.length)]
          rw [hlist]
          clear hterm_spec ts hmap hlist heq hsupp hpd
          dsimp only [active]
          induction (List.finRange C.gates.length) with
          | nil => simp
          | cons a as ih =>
              simp only [List.filter_cons]
              by_cases ha : coeffs a ≠ 0
              · rw [ite_eq_left (decide_eq_true ha),
                  List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
              · push Not at ha
                have hnd : ¬ (decide (coeffs a ≠ 0) = true) := by simp [ha]
                rw [ite_eq_right hnd, ih,
                  List.map_cons, List.sum_cons, ha, zero_smul, zero_add]
        exact hsum_active
      · simp only [SetMultilinFormula.prodDepth_sum, ts]
        refine listMax_le_iff.mpr fun x hx => ?_
        rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
        rcases List.mem_map.mp ht with ⟨⟨k, hk⟩, _, rfl⟩
        exact (hterm_spec k hk).2.2.2.1
      · simp only [SetMultilinFormula.leafCount_sum, ts, List.map_map, Function.comp_def]
        have hsum_lc : (active.attach.map fun x => (termFn x.1 x.2).leafCount).sum ≤
            active.length * (max 1 d * ((max 1 d) ^ δ' * C.size ^ (δ' + 1))) := by
          have h1 := list_sum_map_le_mul active.attach
            (fun x => (termFn x.1 x.2).leafCount) (max 1 d * ((max 1 d) ^ δ' * C.size ^ (δ' + 1)))
            (fun x _ => (hterm_spec x.1 x.2).2.2.2.2)
          simpa [List.map_map, Function.comp_def, List.length_attach] using h1
        have hlen_act : active.length ≤ C.size := by
          dsimp only [active]
          have h1 : (List.filter (fun k => decide (coeffs k ≠ 0))
              (List.finRange C.gates.length)).length ≤ C.gates.length :=
            (List.length_filter_le _ _).trans_eq List.length_finRange
          unfold SetMultilinAlgCircuit.size
          omega
        calc (active.attach.map fun x => (termFn x.1 x.2).leafCount).sum
            ≤ active.length * (max 1 d * ((max 1 d) ^ δ' * C.size ^ (δ' + 1))) := hsum_lc
          _ ≤ C.size * (max 1 d * ((max 1 d) ^ δ' * C.size ^ (δ' + 1))) :=
              Nat.mul_le_mul_right _ hlen_act
          _ = (max 1 d) ^ (δ' + 1) * C.size ^ (δ' + 1 + 1) := by
              rw [pow_succ (max 1 d) δ', pow_succ C.size (δ' + 1)]; ring

/-- Convert a well-formed `ConstDepthAlgCircuit F n` (via `lst_depthDelta_to_setMultilinear`) into
a set-multilinear formula of product-depth `≤ 2 * C.prodDepth` computing `setMultilinPart` of the
projected circuit output. -/
theorem constDepthCircuit_to_setMultilinFormula {F : Type} [Field F] {n d : Nat} {w : WordSig d}
    (hinv : HasInvertibleUpTo F d) (φ : Fin n → Option (WordVar w))
    (C : ConstDepthAlgCircuit F n) (hWF : C.WellFormed) :
    ∃ Fml : SetMultilinFormula F w,
      Fml.WellFormed ∧
      Fml.blockSet = Finset.univ ∧
      Fml.eval = setMultilinPart w Finset.univ (MvPolynomial.aeval (optVarEval φ) C.eval) ∧
      Fml.prodDepth ≤ 2 * C.prodDepth ∧
      Fml.leafCount ≤ (max 1 d) ^ (2 * C.prodDepth) *
        (lstConvOverhead d * C.wireSize) ^ (2 * C.prodDepth + 1) := by
  obtain ⟨C_sm, hWF_sm, hpd_sm, hws_sm, heval_sm, hsize_sm⟩ :=
    lst_depthDelta_to_setMultilinear hinv φ C hWF
  rcases hWF_sm.2 with h0 | hout_lt
  · have hC0 : C_sm.eval = 0 := by
      simp only [SetMultilinAlgCircuit.eval, SetMultilinAlgCircuit.evalWire, polyAt]
      have hlen : C_sm.wireVals = [] := List.eq_nil_of_length_eq_zero (by
        simp [SetMultilinAlgCircuit.wireVals, evalSetMultilinPrefix_length, h0])
      simp [hlen]
    refine ⟨.sum Finset.univ [], by simp, rfl, ?_, by simp [listMax], by simp⟩
    rw [← heval_sm, hC0]; simp
  · obtain ⟨Fml, hFml_wf, hFml_bs, hFml_ev, hFml_pd, hFml_lc⟩ :=
      setMultilinCircuit_to_formula C_sm hWF_sm (2 * C.prodDepth) C_sm.out hout_lt hpd_sm
    refine ⟨Fml, hFml_wf, hFml_bs.trans hws_sm, hFml_ev.trans heval_sm, hFml_pd, ?_⟩
    exact hFml_lc.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsize_sm _))

/-- Minimum element of a `Finset (Fin d)`, defaulting to `⟨0, hd⟩` when empty. -/
def minFinset {d : Nat} (hd : 0 < d) (S : Finset (Fin d)) : Fin d :=
  if h : S.Nonempty then S.min' h else ⟨0, hd⟩

/-- For any `T.ValidOn S` with `0 < d`, `T.minLeaf hd = minFinset hd T.leafSet`. -/
theorem WTree.minLeaf_eq_minFinset {d : Nat} (hd : 0 < d) {S : Finset (Fin d)}
    {T : WTree (Fin d)} (hV : T.ValidOn S) :
    T.minLeaf hd = minFinset hd T.leafSet := by
  have hne : T.leafSet.Nonempty := by
    have hll := WTree.leafList_ne_nil_of_nonEmpty hV.1
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hll
    exact ⟨x, List.mem_toFinset.mpr hx⟩
  have hspec := WTree.minLeaf_spec hd hV.1
  unfold minFinset
  rw [dite_eq_left hne]
  exact le_antisymm (hspec.2 _ (Finset.min'_mem T.leafSet hne))
    (Finset.min'_le T.leafSet _ hspec.1)

private theorem list_pairwise_perm {α : Type} {r : α → α → Prop}
    (hsym : ∀ a b, r a b → r b a) {l₁ l₂ : List α} (hp : l₁.Perm l₂) (h : l₂.Pairwise r) :
    l₁.Pairwise r := by
  induction hp with
  | nil => exact .nil
  | cons x hsub ih =>
      rw [List.pairwise_cons] at h ⊢
      exact ⟨fun b hb => h.1 b (hsub.mem_iff.mp hb), ih h.2⟩
  | swap x y l =>
      rw [List.pairwise_cons] at h
      rcases h with ⟨h1, hpw2⟩
      rw [List.pairwise_cons] at hpw2
      rcases hpw2 with ⟨h2, hl⟩
      refine List.pairwise_cons.mpr
        ⟨?_, List.pairwise_cons.mpr ⟨fun c hc => h1 c (List.mem_cons_of_mem y hc), hl⟩⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact hsym _ _ (h1 y List.mem_cons_self)
      · exact h2 c hc'
  | trans _ _ ih₁₂ ih₂₃ => exact ih₁₂ (ih₂₃ h)

private theorem list_foldr_union_perm {α β : Type} [DecidableEq β] (f : α → Finset β)
    {l₁ l₂ : List α} (hp : l₁.Perm l₂) :
    l₁.foldr (fun x acc => f x ∪ acc) ∅ = l₂.foldr (fun x acc => f x ∪ acc) ∅ := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [List.foldr_cons]; rw [ih]
  | swap x y l =>
      simp only [List.foldr_cons]
      rw [← Finset.union_assoc, Finset.union_comm (f y) (f x), Finset.union_assoc]
  | trans _ _ ih₁₂ ih₂₃ => exact ih₁₂.trans ih₂₃

/-- Sort a list of formulas canonically by `minFinset hd ·.blockSet`. -/
def sortByMinBlock {R : Type} {d : Nat} {w : WordSig d} (hd : 0 < d)
    (fs : List (SetMultilinFormula R w)) : List (SetMultilinFormula R w) :=
  fs.mergeSort (fun a b => decide (minFinset hd a.blockSet ≤ minFinset hd b.blockSet))

/-- `sortByMinBlock hd fs` is a permutation of `fs`. -/
theorem sortByMinBlock_perm {R : Type} {d : Nat} {w : WordSig d} (hd : 0 < d)
    (fs : List (SetMultilinFormula R w)) : (sortByMinBlock hd fs).Perm fs :=
  List.mergeSort_perm _ _

/-- `sortByMinBlock` orders nonempty pairwise-disjoint formulas strictly by `minFinset`. -/
theorem sortByMinBlock_pairwise_lt {R : Type} {d : Nat} {w : WordSig d} (hd : 0 < d)
    {fs : List (SetMultilinFormula R w)}
    (hne : ∀ f ∈ fs, f.blockSet.Nonempty)
    (hpw : fs.Pairwise (fun a b => Disjoint a.blockSet b.blockSet)) :
    ((sortByMinBlock hd fs).map (fun f => minFinset hd f.blockSet)).Pairwise (· < ·) := by
  have hperm := sortByMinBlock_perm hd fs
  have hle : (sortByMinBlock hd fs).Pairwise
      (fun a b => minFinset hd a.blockSet ≤ minFinset hd b.blockSet) := by
    have hms := List.pairwise_mergeSort (l := fs)
      (le := fun a b => decide (minFinset hd a.blockSet ≤ minFinset hd b.blockSet))
      (fun _ _ _ => by simp only [decide_eq_true_eq]; exact le_trans)
      (fun a b => by
        rcases le_total (minFinset hd a.blockSet) (minFinset hd b.blockSet) with h | h <;> simp [h])
    exact List.Pairwise.imp (fun {a b} h => of_decide_eq_true h) hms
  have hpw_s : (sortByMinBlock hd fs).Pairwise (fun a b => Disjoint a.blockSet b.blockSet) :=
    list_pairwise_perm (fun _ _ h => h.symm) hperm hpw
  rw [List.pairwise_map]
  refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
  have hle_ij := List.pairwise_iff_getElem.mp hle i j hi hj hij
  have hdisj_ij := List.pairwise_iff_getElem.mp hpw_s i j hi hj hij
  have hne_i := hne _ (hperm.mem_iff.mp (List.getElem_mem hi))
  have hne_j := hne _ (hperm.mem_iff.mp (List.getElem_mem hj))
  let xs := sortByMinBlock hd fs
  have hm_i : minFinset hd xs[i].blockSet ∈ xs[i].blockSet := by
    unfold minFinset; rw [dite_eq_left hne_i]; exact Finset.min'_mem _ hne_i
  have hm_j : minFinset hd xs[j].blockSet ∈ xs[j].blockSet := by
    unfold minFinset; rw [dite_eq_left hne_j]; exact Finset.min'_mem _ hne_j
  have hneq : minFinset hd xs[i].blockSet ≠ minFinset hd xs[j].blockSet := fun heq =>
    Finset.disjoint_left.mp hdisj_ij hm_i (heq ▸ hm_j)
  exact lt_of_le_of_ne hle_ij hneq

private theorem sizeOf_perm_cons2_lt {R : Type} {d : Nat} {w : WordSig d}
    (S : Finset (Fin d)) (g1 g2 : SetMultilinFormula R w) (gs' : List (SetMultilinFormula R w))
    {l : List (SetMultilinFormula R w)} (hp : l.Perm (g1 :: g2 :: gs'))
    (k : Nat) (hk : k < l.length) :
    sizeOf (l[k]'hk) < 1 + sizeOf S + (1 + sizeOf g1 + (1 + sizeOf g2 + sizeOf gs')) := by
  have h1 := List.sizeOf_lt_of_mem (hp.mem_iff.mp (List.getElem_mem hk))
  have h2 : sizeOf (g1 :: g2 :: gs') = 1 + sizeOf g1 + (1 + sizeOf g2 + sizeOf gs') := rfl
  omega

/-- Filter a `SetMultilinFormula R w` to the Unique Parse Tree component matching canonical tree `T`,
contracting unary `.prod S [g]` nodes cleanly (`Lemma 12`). -/
def filterByTree {R : Type} {d : Nat} {w : WordSig d} (hd : 0 < d) (T : WTree (Fin d)) :
    SetMultilinFormula R w → SetMultilinFormula R w
  | .const c => .const c
  | .var i a => if T = .leaf i then .var i a else .sum {i} []
  | .smul c S f => .smul c S (filterByTree hd T f)
  | .sum S ts => .sum S (ts.map (filterByTree hd T))
  | .prod S fs =>
      match fs with
      | [] => .prod S []
      | [g] => filterByTree hd T g
      | g1 :: g2 :: gs' =>
          let fs_s := sortByMinBlock hd (g1 :: g2 :: gs')
          match T with
          | .leaf _ => .sum S []
          | .node cs =>
              if hlen : cs.length = fs_s.length then
                if _hsets : ∀ k : Fin cs.length,
                    cs[k].leafSet = (fs_s[k.val]'(hlen ▸ k.isLt)).blockSet then
                  .prod S (List.ofFn fun k : Fin cs.length =>
                    filterByTree hd cs[k] (fs_s[k.val]'(hlen ▸ k.isLt)))
                else .sum S []
              else .sum S []
  termination_by f => sizeOf f
  decreasing_by
    all_goals
      try simp_wf
      try have := List.sizeOf_lt_of_mem ‹_›
      try omega
    · exact sizeOf_perm_cons2_lt S g1 g2 gs' (sortByMinBlock_perm hd (g1 :: g2 :: gs')) k.val
        (k.isLt.trans_eq hlen)

/-- `filterByTree hd T f` preserves `blockSet` whenever `f.WellFormed`. -/
theorem filterByTree_blockSet {R : Type} {d : Nat} {w : WordSig d} (hd : 0 < d) :
    ∀ (T : WTree (Fin d)) (f : SetMultilinFormula R w),
      f.WellFormed → (filterByTree hd T f).blockSet = f.blockSet := by
  intro T f
  induction f using SetMultilinFormula.ind generalizing T with
  | const c => intro _; rw [filterByTree]
  | var i a =>
      intro _
      rw [filterByTree]
      split_ifs <;> rfl
  | smul c S f ih => intro _; rw [filterByTree]; rfl
  | sum S ts ih => intro _; rw [filterByTree]; rfl
  | prod S fs ih =>
      intro hw
      rw [SetMultilinFormula.wellFormed_prod] at hw
      cases fs with
      | nil => rw [filterByTree]
      | cons g gs =>
          cases gs with
          | nil =>
              rw [filterByTree]
              have hbs : g.blockSet = S := by
                have := hw.2.2; simp at this; exact this
              exact (ih g List.mem_cons_self T (hw.1 g List.mem_cons_self).1).trans hbs
          | cons g2 gs' =>
              cases T with
              | leaf _ => rw [filterByTree]; rfl
              | node cs =>
                  rw [filterByTree]
                  split_ifs <;> rfl

/-- `filterByTree hd T f` preserves `WellFormed`. -/
theorem filterByTree_wellFormed {R : Type} {d : Nat} {w : WordSig d} (hd : 0 < d) :
    ∀ (T : WTree (Fin d)) (f : SetMultilinFormula R w),
      f.WellFormed → (filterByTree hd T f).WellFormed := by
  intro T f
  induction f using SetMultilinFormula.ind generalizing T with
  | const c => intro hw; rw [filterByTree]; exact hw
  | var i a =>
      intro _
      rw [filterByTree]
      split_ifs <;> simp
  | smul c S f ih =>
      intro hw
      rw [SetMultilinFormula.wellFormed_smul] at hw
      rw [filterByTree, SetMultilinFormula.wellFormed_smul]
      exact ⟨ih T hw.1, (filterByTree_blockSet hd T f hw.1).trans hw.2⟩
  | sum S ts ih =>
      intro hw
      rw [SetMultilinFormula.wellFormed_sum] at hw
      rw [filterByTree, SetMultilinFormula.wellFormed_sum]
      intro t ht
      rcases List.mem_map.mp ht with ⟨orig, horig, rfl⟩
      exact ⟨ih orig horig T (hw orig horig).1,
        (filterByTree_blockSet hd T orig (hw orig horig).1).trans (hw orig horig).2⟩
  | prod S fs ih =>
      intro hw
      have hw_copy := hw
      rw [SetMultilinFormula.wellFormed_prod] at hw
      cases hfs : fs with
      | nil => subst hfs; rw [filterByTree]; exact hw_copy
      | cons g gs =>
          cases hgs : gs with
          | nil =>
              rw [filterByTree]
              exact ih g (by simp [hfs]) T (hw.1 g (by simp [hfs])).1
          | cons g2 gs' =>
              subst hfs hgs
              cases T with
              | leaf _ => rw [filterByTree]; simp
              | node cs =>
                  rw [filterByTree]
                  split_ifs with hlen hsets
                  · rw [SetMultilinFormula.wellFormed_prod]
                    set fs_s := sortByMinBlock hd (g :: g2 :: gs')
                    have hperm := sortByMinBlock_perm hd (g :: g2 :: gs')
                    have hmem_fn : ∀ k : Fin cs.length,
                        fs_s[k.val]'(hlen ▸ k.isLt) ∈ g :: g2 :: gs' := fun k =>
                      hperm.mem_iff.mp (List.getElem_mem (hlen ▸ k.isLt))
                    have hpw_s : fs_s.Pairwise (fun a b => Disjoint a.blockSet b.blockSet) :=
                      list_pairwise_perm (fun _ _ h => h.symm) hperm hw.2.1
                    refine ⟨fun f' hf' => ?_, ?_, ?_⟩
                    · rcases List.mem_ofFn.mp hf' with ⟨k, rfl⟩
                      have hmem := hmem_fn k
                      have hwf_k := (hw.1 _ hmem).1
                      have hne_k := (hw.1 _ hmem).2
                      exact ⟨ih _ hmem cs[k] hwf_k,
                        by rw [filterByTree_blockSet hd cs[k] _ hwf_k]; exact hne_k⟩
                    · rw [List.pairwise_iff_getElem]
                      intro i j hi hj hij
                      simp only [List.length_ofFn] at hi hj
                      simp only [List.getElem_ofFn]
                      have hwf_i := (hw.1 _ (hmem_fn ⟨i, hi⟩)).1
                      have hwf_j := (hw.1 _ (hmem_fn ⟨j, hj⟩)).1
                      rw [filterByTree_blockSet hd _ _ hwf_i, filterByTree_blockSet hd _ _ hwf_j]
                      exact List.pairwise_iff_getElem.mp hpw_s i j (hlen ▸ hi) (hlen ▸ hj) hij
                    · have hfold_s : fs_s.foldr (fun f acc => f.blockSet ∪ acc) ∅ = S :=
                        (list_foldr_union_perm SetMultilinFormula.blockSet hperm).trans hw.2.2
                      rw [← hfold_s]
                      have hfin_eq : (List.ofFn fun k : Fin cs.length =>
                          (filterByTree hd cs[k] (fs_s[k.val]'(hlen ▸ k.isLt))).blockSet) =
                          fs_s.map SetMultilinFormula.blockSet := by
                        apply List.ext_getElem
                        · simp [hlen]
                        · intro m hm1 hm2
                          rw [List.length_ofFn] at hm1
                          simp only [List.getElem_ofFn, List.getElem_map]
                          exact filterByTree_blockSet hd cs[m] _ (hw.1 _ (hmem_fn ⟨m, hm1⟩)).1
                      have hfold_map : ∀ (l : List (SetMultilinFormula R w)),
                          l.foldr (fun f acc => f.blockSet ∪ acc) ∅ =
                            (l.map SetMultilinFormula.blockSet).foldr (· ∪ ·) ∅ := fun l => by
                        induction l with | nil => rfl | cons a as iha => simp [iha]
                      rw [hfold_map, hfold_map]
                      rw [List.map_ofFn]
                      change (List.ofFn fun k : Fin cs.length =>
                          (filterByTree hd cs[k] (fs_s[k.val]'(hlen ▸ k.isLt))).blockSet).foldr
                            (· ∪ ·) ∅ =
                        (fs_s.map SetMultilinFormula.blockSet).foldr (· ∪ ·) ∅
                      rw [hfin_eq]
                  · simp
                  · simp

/-- `filterByTree` does not increase `leafCount`. -/
theorem filterByTree_leafCount_le {R : Type} {d : Nat} {w : WordSig d} (hd : 0 < d) :
    ∀ (T : WTree (Fin d)) (f : SetMultilinFormula R w),
      (filterByTree hd T f).leafCount ≤ f.leafCount := by
  intro T f
  induction f using SetMultilinFormula.ind generalizing T with
  | const c => rw [filterByTree]
  | var i a => rw [filterByTree]; split_ifs <;> simp
  | smul c S f ih =>
      simp only [filterByTree, SetMultilinFormula.leafCount_smul]
      exact ih T
  | sum S ts ih =>
      rw [filterByTree, SetMultilinFormula.leafCount_sum, SetMultilinFormula.leafCount_sum,
        List.map_map]
      have haux : ∀ (ls : List (SetMultilinFormula R w)),
          (∀ t ∈ ls, (filterByTree hd T t).leafCount ≤ t.leafCount) →
          (ls.map (fun t => (filterByTree hd T t).leafCount)).sum ≤
            (ls.map SetMultilinFormula.leafCount).sum := fun ls hls => by
        induction ls with
        | nil => simp
        | cons a as iha =>
            simp only [List.map_cons, List.sum_cons]
            exact Nat.add_le_add (hls a List.mem_cons_self)
              (iha fun x hx => hls x (List.mem_cons_of_mem a hx))
      exact haux ts (fun t ht => ih t ht T)
  | prod S fs ih =>
      cases hfs : fs with
      | nil => rw [filterByTree]
      | cons g gs =>
          cases hgs : gs with
          | nil =>
              rw [filterByTree]
              simpa [hfs, hgs] using ih g (by simp [hfs]) T
          | cons g2 gs' =>
              subst hfs hgs
              cases T with
              | leaf _ => rw [filterByTree]; simp
              | node cs =>
                  rw [filterByTree]
                  split_ifs with hlen hsets
                  · set fs_s := sortByMinBlock hd (g :: g2 :: gs')
                    have hperm := sortByMinBlock_perm hd (g :: g2 :: gs')
                    have hmem_fn : ∀ k : Fin cs.length,
                        fs_s[k.val]'(hlen ▸ k.isLt) ∈ g :: g2 :: gs' := fun k =>
                      hperm.mem_iff.mp (List.getElem_mem (hlen ▸ k.isLt))
                    simp only [SetMultilinFormula.leafCount_prod]
                    have hsum_le : ((List.ofFn fun k : Fin cs.length =>
                        filterByTree hd cs[k] (fs_s[k.val]'(hlen ▸ k.isLt))).map
                          SetMultilinFormula.leafCount).sum ≤
                        (fs_s.map SetMultilinFormula.leafCount).sum := by
                      rw [List.map_ofFn, List.sum_ofFn]
                      have hsum_fs : (fs_s.map SetMultilinFormula.leafCount).sum =
                          ∑ k : Fin cs.length, (fs_s[k.val]'(hlen ▸ k.isLt)).leafCount := by
                        have hof : fs_s = List.ofFn (fun k : Fin cs.length =>
                            fs_s[k.val]'(hlen ▸ k.isLt)) := by
                          apply List.ext_getElem
                          · simp [hlen]
                          · intro m hm1 hm2
                            simp [hlen]
                        nth_rw 1 [hof]
                        rw [List.map_ofFn, List.sum_ofFn]
                        rfl
                      rw [hsum_fs]
                      refine Finset.sum_le_sum fun k _ => ?_
                      exact ih _ (hmem_fn k) cs[k]
                    have hperm_lc : (fs_s.map SetMultilinFormula.leafCount).sum =
                        ((g :: g2 :: gs').map SetMultilinFormula.leafCount).sum :=
                      (hperm.map SetMultilinFormula.leafCount).sum_eq
                    rw [hperm_lc] at hsum_le
                    simpa [SetMultilinFormula.leafCount_prod] using hsum_le
                  · simp
                  · simp

/-- `filterByTree` does not increase `prodDepth`. -/
theorem filterByTree_prodDepth_le {R : Type} {d : Nat} {w : WordSig d} (hd : 0 < d) :
    ∀ (T : WTree (Fin d)) (f : SetMultilinFormula R w),
      (filterByTree hd T f).prodDepth ≤ f.prodDepth := by
  intro T f
  induction f using SetMultilinFormula.ind generalizing T with
  | const c => rw [filterByTree]
  | var i a => rw [filterByTree]; split_ifs <;> simp [listMax]
  | smul c S f ih =>
      simp only [filterByTree, SetMultilinFormula.prodDepth_smul]
      exact ih T
  | sum S ts ih =>
      rw [filterByTree, SetMultilinFormula.prodDepth_sum, SetMultilinFormula.prodDepth_sum,
        List.map_map]
      refine listMax_le_iff.mpr fun x hx => ?_
      rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
      exact (ih t ht T).trans (le_listMax (List.mem_map.mpr ⟨t, ht, rfl⟩))
  | prod S fs ih =>
      cases hfs : fs with
      | nil => rw [filterByTree]
      | cons g gs =>
          cases hgs : gs with
          | nil =>
              rw [filterByTree]
              simp only [SetMultilinFormula.prodDepth_prod, List.map_cons, List.map_nil, listMax]
              have hg_pd := ih g (by simp [hfs]) T
              omega
          | cons g2 gs' =>
              subst hfs hgs
              cases T with
              | leaf _ => rw [filterByTree]; simp [listMax]
              | node cs =>
                  rw [filterByTree]
                  split_ifs with hlen hsets
                  · set fs_s := sortByMinBlock hd (g :: g2 :: gs')
                    have hperm := sortByMinBlock_perm hd (g :: g2 :: gs')
                    have hmem_fn : ∀ k : Fin cs.length,
                        fs_s[k.val]'(hlen ▸ k.isLt) ∈ g :: g2 :: gs' := fun k =>
                      hperm.mem_iff.mp (List.getElem_mem (hlen ▸ k.isLt))
                    simp only [SetMultilinFormula.prodDepth_prod]
                    have hmax_le : listMax ((List.ofFn fun k : Fin cs.length =>
                        filterByTree hd cs[k] (fs_s[k.val]'(hlen ▸ k.isLt))).map
                          SetMultilinFormula.prodDepth) ≤
                        listMax ((g :: g2 :: gs').map SetMultilinFormula.prodDepth) := by
                      refine listMax_le_iff.mpr fun x hx => ?_
                      rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
                      rcases List.mem_ofFn.mp ht with ⟨k, rfl⟩
                      have hmem := hmem_fn k
                      exact (ih _ hmem cs[k]).trans (le_listMax (List.mem_map.mpr ⟨_, hmem, rfl⟩))
                    dsimp only [fs_s] at hmax_le
                    omega
                  · simp [listMax]
                  · simp [listMax]

/-- Unique Parse Tree (`UPT`) predicate relative to `WTree` `T`: every leaf is `.leaf i` matching
`T`, `.smul`/`.sum` preserve `T`, unary `.prod` contracts, and `≥ 2`-ary `.prod` children match `T`'s
children in order. -/
def IsUPTFor {R : Type} {d : Nat} {w : WordSig d} (T : WTree (Fin d)) :
    SetMultilinFormula R w → Prop
  | .const _ => False
  | .var i _ => T = .leaf i
  | .smul _ _ f => IsUPTFor T f
  | .sum _ ts => ∀ t ∈ ts, IsUPTFor T t
  | .prod S fs =>
      match fs with
      | [] => False
      | [g] => IsUPTFor T g
      | g1 :: g2 :: gs' =>
          let fs_l := g1 :: g2 :: gs'
          ∃ cs, T = .node cs ∧ ∃ hlen : cs.length = fs_l.length,
            ∀ k : Fin cs.length,
              cs[k.val].leafSet = (fs_l[k.val]'(k.isLt.trans_eq hlen)).blockSet ∧
              IsUPTFor cs[k.val] (fs_l[k.val]'(k.isLt.trans_eq hlen))
  termination_by f => sizeOf f
  decreasing_by
    all_goals
      try simp_wf
      try have := List.sizeOf_lt_of_mem ‹_›
      try omega
    · exact sizeOf_perm_cons2_lt S g1 g2 gs' .rfl k.val (k.isLt.trans_eq hlen)

/-- `IsUPTFor` characterization for `.var`. -/
@[simp] theorem isUPTFor_var {R : Type} {d : Nat} {w : WordSig d} (T : WTree (Fin d))
    (i : Fin d) (a : Fin (4 ^ (w i).natAbs)) :
    IsUPTFor T (SetMultilinFormula.var (R := R) (w := w) i a) ↔ T = .leaf i := by
  rw [IsUPTFor]

/-- `IsUPTFor` characterization for `.smul`. -/
@[simp] theorem isUPTFor_smul {R : Type} {d : Nat} {w : WordSig d} (T : WTree (Fin d))
    (c : R) (S : Finset (Fin d)) (f : SetMultilinFormula R w) :
    IsUPTFor T (SetMultilinFormula.smul c S f) ↔ IsUPTFor T f := by
  rw [IsUPTFor]

/-- `IsUPTFor` characterization for `.sum`. -/
@[simp] theorem isUPTFor_sum {R : Type} {d : Nat} {w : WordSig d} (T : WTree (Fin d))
    (S : Finset (Fin d)) (ts : List (SetMultilinFormula R w)) :
    IsUPTFor T (SetMultilinFormula.sum S ts) ↔ ∀ t ∈ ts, IsUPTFor T t := by
  rw [IsUPTFor]

/-- Characterization of `IsUPTFor` for `.prod S fs` with `2 ≤ fs.length`. -/
private theorem isUPTFor_prod_of_length_ge2 {R : Type} {d : Nat} {w : WordSig d}
    (T : WTree (Fin d)) (S : Finset (Fin d)) :
    ∀ (fs : List (SetMultilinFormula R w)), 2 ≤ fs.length →
      (IsUPTFor T (.prod S fs) ↔
        ∃ cs, T = .node cs ∧ ∃ hlen : cs.length = fs.length,
          ∀ k : Fin cs.length,
            cs[k.val].leafSet = (fs[k.val]'(k.isLt.trans_eq hlen)).blockSet ∧
            IsUPTFor cs[k.val] (fs[k.val]'(k.isLt.trans_eq hlen)))
  | [], h => by simp at h
  | [_], h => by simp at h
  | _ :: _ :: _, _ => by rw [IsUPTFor]

/-- `filterByTree hd T f` always satisfies `IsUPTFor T` whenever `f.WellFormed` and
`f.blockSet.Nonempty` (so `.const` and empty `.prod` never appear). -/
theorem filterByTree_isUPTFor {R : Type} {d : Nat} {w : WordSig d} (hd : 0 < d) :
    ∀ (f : SetMultilinFormula R w) (T : WTree (Fin d)),
      f.WellFormed → f.blockSet.Nonempty → IsUPTFor T (filterByTree hd T f) := by
  intro f
  induction f using SetMultilinFormula.ind with
  | const c =>
      intro _ _ hne; simp at hne
  | var i a =>
      intro T _ _
      rw [filterByTree]
      by_cases h : T = .leaf i
      · simp [h]
      · simp [h]
  | smul c S f ih =>
      intro T hw hne
      rw [SetMultilinFormula.wellFormed_smul] at hw
      rw [SetMultilinFormula.blockSet_smul] at hne
      rw [filterByTree, isUPTFor_smul]
      exact ih T hw.1 (hw.2.symm ▸ hne)
  | sum S ts ih =>
      intro T hw hne
      rw [SetMultilinFormula.wellFormed_sum] at hw
      rw [SetMultilinFormula.blockSet_sum] at hne
      rw [filterByTree, isUPTFor_sum]
      intro t ht
      rcases List.mem_map.mp ht with ⟨orig, horig, rfl⟩
      exact ih orig horig T (hw orig horig).1 ((hw orig horig).2.symm ▸ hne)
  | prod S fs ih =>
      intro T hw hne
      rw [SetMultilinFormula.wellFormed_prod] at hw
      rw [SetMultilinFormula.blockSet_prod] at hne
      cases hfs : fs with
      | nil =>
          exfalso
          have h0 := hw.2.2
          simp [hfs] at h0
          subst h0; simp at hne
      | cons g gs =>
          cases hgs : gs with
          | nil =>
              rw [filterByTree]
              exact ih g (by simp [hfs]) T (hw.1 g (by simp [hfs])).1 (hw.1 g (by simp [hfs])).2
          | cons g2 gs' =>
              subst hfs hgs
              cases T with
              | leaf _ => rw [filterByTree]; simp
              | node cs =>
                  rw [filterByTree]
                  split_ifs with hlen hsets
                  · set fs_s := sortByMinBlock hd (g :: g2 :: gs')
                    have hperm := sortByMinBlock_perm hd (g :: g2 :: gs')
                    have hmem_fn : ∀ k : Fin cs.length,
                        fs_s[k.val]'(hlen ▸ k.isLt) ∈ g :: g2 :: gs' := fun k =>
                      hperm.mem_iff.mp (List.getElem_mem (hlen ▸ k.isLt))
                    set outList := List.ofFn fun k : Fin cs.length =>
                      filterByTree hd cs[k] (fs_s[k.val]'(hlen ▸ k.isLt))
                    have hout_len : 2 ≤ outList.length := by
                      have := hperm.length_eq
                      simp [outList, hlen, fs_s] at this ⊢
                      omega
                    rw [isUPTFor_prod_of_length_ge2 (.node cs) S outList hout_len]
                    refine ⟨cs, rfl, by simp [outList], fun k => ?_⟩
                    simp only [outList, List.getElem_ofFn]
                    have hmem := hmem_fn k
                    have hwf_m := (hw.1 _ hmem).1
                    have hne_m := (hw.1 _ hmem).2
                    refine ⟨?_, ih _ hmem cs[k] hwf_m hne_m⟩
                    rw [filterByTree_blockSet hd cs[k] _ hwf_m]
                    exact hsets k
                  · simp
                  · simp

private theorem list_foldr_blockSet_eq_iUnion {R : Type} {d : Nat} {w : WordSig d}
    (l : List (SetMultilinFormula R w)) :
    l.foldr (fun f acc => f.blockSet ∪ acc) ∅ =
      (Finset.univ : Finset (Fin l.length)).biUnion (fun k => l[k.val].blockSet) := by
  induction l with
  | nil => simp
  | cons a as ih =>
      ext x
      simp only [List.foldr_cons, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
        true_and, Fin.exists_fin_succ, List.length_cons]
      constructor
      · rintro (ha | has)
        · exact Or.inl ha
        · rw [ih, Finset.mem_biUnion] at has
          rcases has with ⟨k, _, hk⟩
          exact Or.inr ⟨k, hk⟩
      · rintro (ha | ⟨k, hk⟩)
        · exact Or.inl ha
        · exact Or.inr (by rw [ih, Finset.mem_biUnion]; exact ⟨k, Finset.mem_univ _, hk⟩)

/-- **`Lemma 12` (`lst22_lemma12_upt_decomp`):**
Every well-formed `SetMultilinFormula R w` on a nonempty block set `S` of product-depth `≤ Δ` equals
the sum of `(filterByTree hd T f).eval` over the `≤ d ^ (3 * d)` canonical reduced trees
`T ∈ allValidCanonicalTreesOn hd S Δ`. -/
theorem lst22_lemma12_upt_decomp {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d}
    (hd : 0 < d) (Δ : Nat) :
    ∀ f : SetMultilinFormula R w, f.WellFormed → f.blockSet.Nonempty → f.prodDepth ≤ Δ →
      f.eval = ∑ T ∈ allValidCanonicalTreesOn hd f.blockSet Δ, (filterByTree hd T f).eval := by
  intro f
  induction f using SetMultilinFormula.ind generalizing Δ with
  | const c => intro _ hne _; simp at hne
  | var i a =>
      intro _ _ _
      simp only [SetMultilinFormula.blockSet_var, SetMultilinFormula.eval_var]
      have hleaf_mem : WTree.leaf i ∈ allValidCanonicalTreesOn hd ({i} : Finset (Fin d)) Δ := by
        rw [mem_allValidCanonicalTreesOn]
        exact ⟨⟨by simp, by simp, by simp⟩, by simp, by simp, by simp⟩
      rw [Finset.sum_eq_single (WTree.leaf i)]
      · simp [filterByTree]
      · intro T _ hne
        rw [filterByTree, ite_eq_right hne]
        simp
      · intro hnot; exact absurd hleaf_mem hnot
  | smul c S f ih =>
      intro hw hne hpd
      rw [SetMultilinFormula.wellFormed_smul] at hw
      rw [SetMultilinFormula.blockSet_smul] at hne
      rw [SetMultilinFormula.prodDepth_smul] at hpd
      simp only [SetMultilinFormula.eval_smul, SetMultilinFormula.blockSet_smul]
      rw [← hw.2, ih Δ hw.1 (hw.2.symm ▸ hne) hpd, Finset.smul_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [filterByTree, SetMultilinFormula.eval_smul]
  | sum S ts ih =>
      intro hw hne hpd
      rw [SetMultilinFormula.wellFormed_sum] at hw
      rw [SetMultilinFormula.blockSet_sum] at hne
      rw [SetMultilinFormula.prodDepth_sum] at hpd
      simp only [SetMultilinFormula.eval_sum, SetMultilinFormula.blockSet_sum]
      have hts_eq : (ts.map SetMultilinFormula.eval).sum =
          (ts.attach.map fun x => x.1.eval).sum :=
        congrArg List.sum (list_attach_map_eq ts SetMultilinFormula.eval _ (fun _ => rfl)).symm
      have hts_f : ∀ T, ((ts.map (filterByTree hd T)).map SetMultilinFormula.eval).sum =
          (ts.attach.map fun x => (filterByTree hd T x.1).eval).sum := fun T => by
        rw [List.map_map]
        exact congrArg List.sum
          (list_attach_map_eq ts (SetMultilinFormula.eval ∘ filterByTree hd T) _
            (fun _ => rfl)).symm
      rw [hts_eq]
      have hattach : ∀ (ls : List {x : SetMultilinFormula R w // x ∈ ts}),
          (ls.map fun x => x.1.eval).sum =
            ∑ T ∈ allValidCanonicalTreesOn hd S Δ,
              (ls.map fun x => (filterByTree hd T x.1).eval).sum := by
        intro ls
        induction ls with
        | nil => simp
        | cons x xs iha =>
            simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
            have hx := ih x.1 x.2 Δ (hw x.1 x.2).1 ((hw x.1 x.2).2.symm ▸ hne)
              ((le_listMax (List.mem_map.mpr ⟨x.1, x.2, rfl⟩)).trans hpd)
            rw [(hw x.1 x.2).2] at hx
            rw [hx, iha]
      rw [hattach ts.attach]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [filterByTree, SetMultilinFormula.eval_sum, ← hts_f T]
  | prod S fs ih =>
      intro hw hne hpd
      rw [SetMultilinFormula.wellFormed_prod] at hw
      rw [SetMultilinFormula.blockSet_prod] at hne
      rw [SetMultilinFormula.prodDepth_prod] at hpd
      simp only [SetMultilinFormula.eval_prod, SetMultilinFormula.blockSet_prod]
      cases hfs : fs with
      | nil =>
          exfalso
          have h0 := hw.2.2; simp [hfs] at h0; subst h0; simp at hne
      | cons g gs =>
          cases hgs : gs with
          | nil =>
              subst hfs hgs
              have hbs : g.blockSet = S := by
                have := hw.2.2; simp at this; exact this
              have hpd_g : g.prodDepth ≤ Δ := by
                simp only [List.map_cons, List.map_nil, listMax] at hpd
                omega
              have h1 := ih g List.mem_cons_self Δ (hw.1 g List.mem_cons_self).1
                (hw.1 g List.mem_cons_self).2 hpd_g
              rw [hbs] at h1
              simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
              rw [h1]
              refine Finset.sum_congr rfl fun T _ => ?_
              conv_rhs => rw [filterByTree]
          | cons g2 gs' =>
              have hΔ1 : 1 ≤ Δ := by omega
              set fs_s := sortByMinBlock hd (g :: g2 :: gs')
              have hperm : fs_s.Perm (g :: g2 :: gs') := sortByMinBlock_perm hd _
              have hmem_fn : ∀ k : Fin fs_s.length, fs_s[k.val] ∈ g :: g2 :: gs' := fun k =>
                hperm.mem_iff.mp (List.getElem_mem k.isLt)
              have hprod_perm : ((g :: g2 :: gs').map SetMultilinFormula.eval).prod =
                  (fs_s.map SetMultilinFormula.eval).prod :=
                (hperm.symm.map SetMultilinFormula.eval).prod_eq
              rw [hprod_perm]
              have hprod_ofFn : (fs_s.map SetMultilinFormula.eval).prod =
                  ∏ k : Fin fs_s.length, fs_s[k.val].eval := by
                have hof : fs_s = List.ofFn (fun k : Fin fs_s.length => fs_s[k.val]) := by
                  apply List.ext_getElem <;> simp
                nth_rw 1 [hof]
                rw [List.map_ofFn, List.prod_ofFn]
                rfl
              rw [hprod_ofFn]
              have hih_each : ∀ k : Fin fs_s.length,
                  fs_s[k.val].eval =
                    ∑ c ∈ allValidCanonicalTreesOn hd fs_s[k.val].blockSet (Δ - 1),
                      (filterByTree hd c fs_s[k.val]).eval := by
                intro k
                have hm := hmem_fn k
                have hm_fs : fs_s[k.val] ∈ fs := by rw [hfs, hgs]; exact hm
                have hhw := hw.1 _ hm_fs
                have hpd_k : fs_s[k.val].prodDepth ≤ Δ - 1 := by
                  have hle : fs_s[k.val].prodDepth ≤ listMax (fs.map SetMultilinFormula.prodDepth) :=
                    le_listMax (List.mem_map.mpr ⟨fs_s[k.val], hm_fs, rfl⟩)
                  have hpd' : listMax (fs.map SetMultilinFormula.prodDepth) + 1 ≤ Δ := hpd
                  omega
                exact ih _ hm_fs (Δ - 1) hhw.1 hhw.2 hpd_k
              simp_rw [hih_each]
              let childFam : Fin fs_s.length → Finset (WTree (Fin d)) := fun k =>
                allValidCanonicalTreesOn hd fs_s[k.val].blockSet (Δ - 1)
              have hcoe : ∀ k : Fin fs_s.length,
                  (∑ c ∈ allValidCanonicalTreesOn hd fs_s[k.val].blockSet (Δ - 1),
                      (filterByTree hd c fs_s[k.val]).eval) =
                    ∑ c : ↥(childFam k), (filterByTree hd c.1 fs_s[k.val]).eval := fun k =>
                (Finset.sum_coe_sort (childFam k) fun c => (filterByTree hd c fs_s[k.val]).eval).symm
              simp_rw [hcoe]
              rw [Fintype.prod_sum]
              let mkNode : (∀ k : Fin fs_s.length, ↥(childFam k)) → WTree (Fin d) :=
                fun ch => .node (List.ofFn fun k => (ch k).1)
              have hmk_inj : ∀ ch₁ ch₂ : (∀ k : Fin fs_s.length, ↥(childFam k)),
                  mkNode ch₁ = mkNode ch₂ → ch₁ = ch₂ := by
                intro ch₁ ch₂ heq
                have hlist := WTree.node.inj heq
                funext k
                have hk := congrArg (fun l : List (WTree (Fin d)) => l[k.val]?) hlist
                simp only [List.getElem?_ofFn, k.isLt, ↓reduceDIte, Option.some.injEq] at hk
                exact Subtype.ext hk
              have hpw_s : fs_s.Pairwise (fun a b => Disjoint a.blockSet b.blockSet) :=
                list_pairwise_perm (fun _ _ h => h.symm) hperm
                  (by simpa [hfs, hgs] using hw.2.1)
              have hfold_s : fs_s.foldr (fun f acc => f.blockSet ∪ acc) ∅ = S := by
                have hfold0 : (g :: g2 :: gs').foldr (fun f acc => f.blockSet ∪ acc) ∅ = S := by
                  simpa [hfs, hgs] using hw.2.2
                exact (list_foldr_union_perm SetMultilinFormula.blockSet hperm).trans hfold0
              have hmk_mem : ∀ ch : (∀ k : Fin fs_s.length, ↥(childFam k)),
                  mkNode ch ∈ allValidCanonicalTreesOn hd S Δ := by
                intro ch
                rw [mem_allValidCanonicalTreesOn]
                have hch_spec : ∀ k : Fin fs_s.length,
                    ValidCanonicalTreeOn hd fs_s[k.val].blockSet (Δ - 1) (ch k).1 := fun k =>
                  (mem_allValidCanonicalTreesOn hd).mp (ch k).2
                have hlen2 : 2 ≤ fs_s.length := by
                  have := hperm.length_eq; simp at this; omega
                refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
                · rw [WTree.nonEmptyChildren_node]
                  refine ⟨by intro h; have hl0 := congrArg List.length h
                             rw [List.length_nil, List.length_ofFn] at hl0; omega,
                    fun c hc => ?_⟩
                  rcases List.mem_ofFn.mp hc with ⟨k, rfl⟩
                  exact (hch_spec k).1.1
                · rw [WTree.leafList_node, List.nodup_flatten]
                  refine ⟨fun l hl => ?_, ?_⟩
                  · rcases List.mem_map.mp hl with ⟨c, hc, rfl⟩
                    rcases List.mem_ofFn.mp hc with ⟨k, rfl⟩
                    exact (hch_spec k).1.2.1
                  · rw [List.pairwise_map, List.pairwise_iff_getElem]
                    intro i j hi hj hij
                    simp only [List.length_ofFn] at hi hj
                    simp only [List.getElem_ofFn]
                    have hdisj_bs := List.pairwise_iff_getElem.mp hpw_s i j hi hj hij
                    intro x hx1 hx2
                    have hx1' : x ∈ fs_s[i].blockSet := by
                      rw [← (hch_spec ⟨i, hi⟩).1.2.2]
                      exact List.mem_toFinset.mpr hx1
                    have hx2' : x ∈ fs_s[j].blockSet := by
                      rw [← (hch_spec ⟨j, hj⟩).1.2.2]
                      exact List.mem_toFinset.mpr hx2
                    exact Finset.disjoint_left.mp hdisj_bs hx1' hx2'
                · rw [WTree.leafList_node, ← hfold_s]
                  have hmap_ll : (List.ofFn fun k : Fin fs_s.length => (ch k).1).map WTree.leafList =
                      List.ofFn fun k : Fin fs_s.length => (ch k).1.leafList := List.map_ofFn
                  have hflat_eq : ((List.ofFn fun k : Fin fs_s.length =>
                      (ch k).1.leafList).flatten.toFinset) =
                      (Finset.univ : Finset (Fin fs_s.length)).biUnion (fun k => (ch k).1.leafSet) := by
                    ext x
                    simp [WTree.leafSet, List.mem_flatten, List.mem_ofFn]
                  have hfold_eq : fs_s.foldr (fun f acc => f.blockSet ∪ acc) ∅ =
                      (Finset.univ : Finset (Fin fs_s.length)).biUnion (fun k => fs_s[k.val].blockSet) :=
                    list_foldr_blockSet_eq_iUnion fs_s
                  rw [hmap_ll, hflat_eq, hfold_eq]
                  refine Finset.biUnion_congr rfl fun k _ => (hch_spec k).1.2.2
                · rw [WTree.reduced_node]
                  refine ⟨by simp; exact hlen2, fun c hc => ?_⟩
                  rcases List.mem_ofFn.mp hc with ⟨k, rfl⟩
                  exact (hch_spec k).2.1
                · rw [WTree.sorted_node]
                  refine ⟨?_, fun c hc => ?_⟩
                  · have hml : ((List.ofFn fun k : Fin fs_s.length => (ch k).1).map
                        (WTree.minLeaf hd)) =
                        fs_s.map (fun f => minFinset hd f.blockSet) := by
                      rw [List.map_ofFn]
                      apply List.ext_getElem
                      · simp
                      · intro m hm1 hm2
                        simp only [List.length_ofFn] at hm1
                        simp only [List.getElem_ofFn, List.getElem_map, Function.comp_def]
                        have hml1 := WTree.minLeaf_eq_minFinset hd (hch_spec ⟨m, hm1⟩).1
                        have hls1 : (ch ⟨m, hm1⟩).1.leafSet = fs_s[m].blockSet :=
                          (hch_spec ⟨m, hm1⟩).1.2.2
                        rw [hml1, hls1]
                    rw [hml]
                    exact sortByMinBlock_pairwise_lt hd
                      (fun f hf => (hw.1 f (by simpa [hfs, hgs] using hf)).2)
                      (by simpa [hfs, hgs] using hw.2.1)
                  · rcases List.mem_ofFn.mp hc with ⟨k, rfl⟩
                    exact (hch_spec k).2.2.1
                · rw [WTree.depth_node]
                  have hmax : listMax ((List.ofFn fun k : Fin fs_s.length => (ch k).1).map
                      WTree.depth) ≤ Δ - 1 := by
                    refine listMax_le_iff.mpr fun x hx => ?_
                    rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
                    rcases List.mem_ofFn.mp hc with ⟨k, rfl⟩
                    exact (hch_spec k).2.2.2
                  omega
              have hmk_eval : ∀ ch : (∀ k : Fin fs_s.length, ↥(childFam k)),
                  (filterByTree hd (mkNode ch) (.prod S (g :: g2 :: gs'))).eval =
                    ∏ k : Fin fs_s.length, (filterByTree hd (ch k).1 fs_s[k.val]).eval := by
                intro ch
                dsimp only [mkNode]
                rw [filterByTree]
                let cs_ch : List (WTree (Fin d)) := List.ofFn fun k : Fin fs_s.length => (ch k).1
                have hlen_c : cs_ch.length = fs_s.length := List.length_ofFn
                have hsets_c : ∀ k : Fin cs_ch.length,
                    cs_ch[k].leafSet = (fs_s[k.val]'(hlen_c ▸ k.isLt)).blockSet := fun k => by
                  simp only [cs_ch, Fin.getElem_fin, List.getElem_ofFn]
                  have hV := ((mem_allValidCanonicalTreesOn hd).mp (ch ⟨k.val, hlen_c ▸ k.isLt⟩).2).1
                  exact hV.2.2
                rw [dite_eq_left hlen_c, dite_eq_left hsets_c]
                simp only [SetMultilinFormula.eval_prod]
                have hlist_eq : (List.ofFn fun k : Fin cs_ch.length =>
                    filterByTree hd cs_ch[k] (fs_s[k.val]'(hlen_c ▸ k.isLt))) =
                    List.ofFn fun k : Fin fs_s.length => filterByTree hd (ch k).1 fs_s[k.val] := by
                  apply List.ext_getElem
                  · simp [hlen_c]
                  · intro m hm1 hm2
                    simp only [cs_ch, Fin.getElem_fin, List.getElem_ofFn]
                rw [hlist_eq, List.map_ofFn, List.prod_ofFn]
                rfl
              have hmk_miss : ∀ T ∈ allValidCanonicalTreesOn hd S Δ,
                  T ∉ (Finset.univ.image mkNode) →
                  (filterByTree hd T (.prod S (g :: g2 :: gs'))).eval = 0 := by
                intro T hT hnot
                by_contra hne0
                have hTV := (mem_allValidCanonicalTreesOn hd).mp hT
                cases T with
                | leaf i => simp [filterByTree] at hne0
                | node cs =>
                    rw [filterByTree] at hne0
                    split_ifs at hne0 with hlen_c hsets_c
                    · apply hnot
                      rw [Finset.mem_image]
                      have hcs_v := WTree.validOn_children hTV.1
                      have hcs_r := ((WTree.reduced_node cs).mp hTV.2.1).2
                      have hcs_s := ((WTree.sorted_node hd cs).mp hTV.2.2.1).2
                      have hcs_d : ∀ c ∈ cs, c.depth ≤ Δ - 1 := fun c hc => by
                        have hdT := hTV.2.2.2
                        rw [WTree.depth_node] at hdT
                        have hle : c.depth ≤ listMax (cs.map WTree.depth) :=
                          le_listMax (List.mem_map.mpr ⟨c, hc, rfl⟩)
                        omega
                      have hkc : ∀ k : Fin fs_s.length, k.val < cs.length := fun k => by
                        rw [hlen_c]; exact k.isLt
                      let ch : ∀ k : Fin fs_s.length, ↥(childFam k) := fun k =>
                        ⟨cs[k.val]'(hkc k), (mem_allValidCanonicalTreesOn hd).mpr
                          ⟨by
                            have hc := List.getElem_mem (hkc k)
                            have hvc := (hcs_v.2.1 _ hc).1
                            have hs_eq : (cs[k.val]'(hkc k)).leafSet = fs_s[k.val].blockSet := by
                              simpa [Fin.getElem_fin] using hsets_c ⟨k.val, hkc k⟩
                            rw [hs_eq] at hvc
                            exact hvc,
                           hcs_r _ (List.getElem_mem _),
                           hcs_s _ (List.getElem_mem _),
                           hcs_d _ (List.getElem_mem _)⟩⟩
                      refine ⟨ch, Finset.mem_univ _, ?_⟩
                      dsimp only [mkNode]
                      congr 1
                      apply List.ext_getElem
                      · rw [List.length_ofFn]; exact hlen_c.symm
                      · intro m hm1 hm2
                        simp [ch]
                    · simp at hne0
                    · simp at hne0
              calc ∑ ch : (∀ k : Fin fs_s.length, ↥(childFam k)),
                    ∏ k : Fin fs_s.length, (filterByTree hd (ch k).1 fs_s[k.val]).eval
                  = ∑ ch : (∀ k : Fin fs_s.length, ↥(childFam k)),
                      (filterByTree hd (mkNode ch) (.prod S (g :: g2 :: gs'))).eval :=
                      Finset.sum_congr rfl fun ch _ => (hmk_eval ch).symm
                _ = ∑ T ∈ Finset.univ.image mkNode,
                      (filterByTree hd T (.prod S (g :: g2 :: gs'))).eval := by
                      have himg := Finset.sum_image
                        (f := fun T => (filterByTree hd T (.prod S (g :: g2 :: gs'))).eval)
                        (s := (Finset.univ : Finset (∀ k : Fin fs_s.length, ↥(childFam k))))
                        (g := mkNode) (fun a _ b _ h => hmk_inj a b h)
                      exact himg.symm
                _ = ∑ T ∈ allValidCanonicalTreesOn hd S Δ,
                      (filterByTree hd T (.prod S (g :: g2 :: gs'))).eval := by
                      refine Finset.sum_subset ?_ fun T hT hnot => hmk_miss T hT hnot
                      intro T hT
                      rcases Finset.mem_image.mp hT with ⟨ch, _, rfl⟩
                      exact hmk_mem ch

private theorem int_list_sum_natAbs_le_local (l : List ℤ) :
    l.sum.natAbs ≤ (l.map Int.natAbs).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.sum_cons, List.map_cons]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem exists_mem_eq_listMax :
    ∀ {l : List Nat}, l ≠ [] → ∃ x ∈ l, listMax l = x
  | [], h => absurd rfl h
  | [x], _ => ⟨x, List.mem_cons_self, by simp [listMax]⟩
  | x :: y :: rest, _ => by
      obtain ⟨m, hm_mem, hm_eq⟩ := exists_mem_eq_listMax (List.cons_ne_nil y rest)
      rw [listMax, hm_eq]
      by_cases hxm : x ≤ m
      · refine ⟨m, List.mem_cons_of_mem x hm_mem, max_eq_right hxm⟩
      · refine ⟨x, List.mem_cons_self, max_eq_left (Nat.le_of_not_ge hxm)⟩

private theorem list_single_le_sum : ∀ {l : List Nat} {x : Nat}, x ∈ l → x ≤ l.sum
  | [], _, h => by cases h
  | a :: as, x, h => by
      simp only [List.sum_cons]
      rcases List.mem_cons.mp h with rfl | hmem
      · omega
      · have := list_single_le_sum hmem; omega

private theorem isSetMultilinearOn_list_foldr_prod {R : Type} [CommSemiring R] {d : Nat}
    {w : WordSig d} :
    ∀ ls : List (SetMultilinFormula R w),
      (∀ g ∈ ls, g.WellFormed) →
      ls.Pairwise (fun a b => Disjoint a.blockSet b.blockSet) →
      IsSetMultilinearOn w (ls.foldr (fun g acc => g.blockSet ∪ acc) ∅)
        (ls.map SetMultilinFormula.eval).prod
  | [], _, _ => by
      simpa [MvPolynomial.C_1] using isSetMultilinearOn_C (R := R) w (1 : R)
  | a :: as, hwf, hpw => by
      rw [List.pairwise_cons] at hpw
      simp only [List.foldr_cons, List.map_cons, List.prod_cons]
      have hdisj : Disjoint a.blockSet (as.foldr (fun g acc => g.blockSet ∪ acc) ∅) := by
        have hdisj_list := hpw.1
        clear hwf hpw
        induction as with
        | nil => simp
        | cons b bs ihb =>
            simp only [List.foldr_cons]
            exact Finset.disjoint_union_right.mpr
              ⟨hdisj_list b List.mem_cons_self,
               ihb (fun x hx => hdisj_list x (List.mem_cons_of_mem b hx))⟩
      exact isSetMultilinearOn_mul hdisj
        (SetMultilinFormula.eval_isSetMultilinearOn a (hwf a List.mem_cons_self))
        (isSetMultilinearOn_list_foldr_prod as
          (fun g hg => hwf g (List.mem_cons_of_mem a hg)) hpw.2)

private theorem list_prod_relRank_le (F : Type) [Field F] {d : Nat} {w : WordSig d} :
    ∀ ls : List (SetMultilinFormula F w),
      (∀ g ∈ ls, g.WellFormed) →
      ls.Pairwise (fun a b => Disjoint a.blockSet b.blockSet) →
      evalImbalancedRelRank F w (ls.foldr (fun g acc => g.blockSet ∪ acc) ∅)
          (ls.map SetMultilinFormula.eval).prod ≤
        (ls.map (fun g => evalImbalancedRelRank F w g.blockSet g.eval)).prod
  | [], _, _ => by
      simp only [List.foldr_nil, List.map_nil, List.prod_nil]
      exact evalImbalancedRelRank_le_one_any F w ∅ 1
  | a :: as, hwf, hpw => by
      rw [List.pairwise_cons] at hpw
      simp only [List.foldr_cons, List.map_cons, List.prod_cons]
      have hdisj : Disjoint a.blockSet (as.foldr (fun g acc => g.blockSet ∪ acc) ∅) := by
        have hdisj_list := hpw.1
        clear hwf hpw
        induction as with
        | nil => simp
        | cons b bs ihb =>
            simp only [List.foldr_cons]
            exact Finset.disjoint_union_right.mpr
              ⟨hdisj_list b List.mem_cons_self,
               ihb (fun x hx => hdisj_list x (List.mem_cons_of_mem b hx))⟩
      have hmul := evalImbalancedRelRank_mul_le F hdisj
        (SetMultilinFormula.eval_isSetMultilinearOn a (hwf a List.mem_cons_self))
        (isSetMultilinearOn_list_foldr_prod as
          (fun g hg => hwf g (List.mem_cons_of_mem a hg)) hpw.2)
      have hih := list_prod_relRank_le F as
        (fun g hg => hwf g (List.mem_cons_of_mem a hg)) hpw.2
      exact hmul.trans (mul_le_mul_of_nonneg_left hih (evalImbalancedRelRank_nonneg _ _ _ _))

/-- **`Lemma 13` (`lst22_lemma13_upt_relRank_ub`):**
For any field `F`, word signature `w : WordSig d`, valid parse tree `T.ValidOn f.blockSet`, and
well-formed UPT formula `f` with `IsUPTFor T f` and `f.blockSet.Nonempty`,
`evalImbalancedRelRank F w f.blockSet f.eval ≤
  (f.leafCount : ℚ) * (1 / 2 : ℚ) ^ (T.natPathBias w + (signedWeight w f.blockSet).natAbs)`. -/
theorem lst22_lemma13_upt_relRank_ub (F : Type) [Field F] {d : Nat} {w : WordSig d} :
    ∀ (f : SetMultilinFormula F w) (T : WTree (Fin d)),
      f.WellFormed → f.blockSet.Nonempty → IsUPTFor T f → T.ValidOn f.blockSet →
      evalImbalancedRelRank F w f.blockSet f.eval ≤
        (f.leafCount : ℚ) * (1 / 2 : ℚ) ^ (T.natPathBias w + (signedWeight w f.blockSet).natAbs) := by
  intro f
  induction f using SetMultilinFormula.ind with
  | const c => intro _ _ hne _ _; simp at hne
  | var i a =>
      intro T _ _ hupt _
      rw [isUPTFor_var] at hupt
      subst hupt
      simp only [SetMultilinFormula.blockSet_var, SetMultilinFormula.eval_var,
        SetMultilinFormula.leafCount_var, WTree.natPathBias_leaf, zero_add, Nat.cast_one, one_mul]
      exact evalImbalancedRelRank_le_imbalance_any F w {i} _
  | smul c S f ih =>
      intro T hw hne hupt hV
      rw [SetMultilinFormula.wellFormed_smul] at hw
      rw [SetMultilinFormula.blockSet_smul] at hne hV
      rw [isUPTFor_smul] at hupt
      simp only [SetMultilinFormula.blockSet_smul, SetMultilinFormula.eval_smul,
        SetMultilinFormula.leafCount_smul]
      rw [← hw.2]
      exact (evalImbalancedRelRank_smul_le F w f.blockSet c f.eval).trans
        (ih T hw.1 (hw.2.symm ▸ hne) hupt (hw.2 ▸ hV))
  | sum S ts ih =>
      intro T hw hne hupt hV
      rw [SetMultilinFormula.wellFormed_sum] at hw
      rw [SetMultilinFormula.blockSet_sum] at hne hV
      rw [isUPTFor_sum] at hupt
      simp only [SetMultilinFormula.blockSet_sum, SetMultilinFormula.eval_sum,
        SetMultilinFormula.leafCount_sum]
      have hts_eval : (ts.map SetMultilinFormula.eval).sum =
          (ts.attach.map fun x => x.1.eval).sum := by
        clear ih hw hupt
        induction ts with | nil => simp | cons a as _ => simp [List.attach_cons]
      have hts_lc : (ts.map SetMultilinFormula.leafCount).sum =
          (ts.attach.map fun x => x.1.leafCount).sum := by
        clear ih hw hupt
        induction ts with | nil => simp | cons a as _ => simp [List.attach_cons]
      rw [hts_eval, hts_lc, Nat.cast_list_sum, List.map_map]
      have hlist : ∀ (ls : List {x : SetMultilinFormula F w // x ∈ ts}),
          evalImbalancedRelRank F w S (ls.map fun x => x.1.eval).sum ≤
            (ls.map fun x => (x.1.leafCount : ℚ)).sum *
              (1 / 2 : ℚ) ^ (T.natPathBias w + (signedWeight w S).natAbs) := by
        intro ls
        induction ls with
        | nil =>
            simp only [List.map_nil, List.sum_nil, evalImbalancedRelRank_zero, zero_mul, le_rfl]
        | cons x xs iha =>
            simp only [List.map_cons, List.sum_cons, add_mul]
            have hx_hw := hw x.1 x.2
            have hx_sub := ih x.1 x.2 T hx_hw.1 (hx_hw.2.symm ▸ hne) (hupt x.1 x.2)
              (hx_hw.2.symm ▸ hV)
            rw [hx_hw.2] at hx_sub
            exact (evalImbalancedRelRank_add_le F w S x.1.eval _).trans (add_le_add hx_sub iha)
      exact hlist ts.attach
  | prod S fs ih =>
      intro T hw hne hupt hV
      rw [SetMultilinFormula.wellFormed_prod] at hw
      rw [SetMultilinFormula.blockSet_prod] at hne hV
      cases hfs : fs with
      | nil =>
          exfalso
          have h0 := hw.2.2; simp [hfs] at h0; subst h0; simp at hne
      | cons g gs =>
          cases hgs : gs with
          | nil =>
              have hbs : g.blockSet = S := by
                have := hw.2.2; simp [hfs, hgs] at this; exact this
              subst hfs hgs
              simp only [IsUPTFor] at hupt
              simp only [SetMultilinFormula.blockSet_prod, SetMultilinFormula.eval_prod,
                List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
                SetMultilinFormula.leafCount_prod, List.sum_cons, List.sum_nil, add_zero]
              rw [← hbs]
              exact ih g List.mem_cons_self T (hw.1 g List.mem_cons_self).1
                (hw.1 g List.mem_cons_self).2 hupt (hbs ▸ hV)
          | cons g2 gs' =>
              subst hfs hgs
              simp only [IsUPTFor] at hupt
              rcases hupt with ⟨cs, rfl, hlen, hget⟩
              have hlen' : cs.length = (g :: g2 :: gs').length := hlen
              simp only [SetMultilinFormula.blockSet_prod, SetMultilinFormula.eval_prod,
                SetMultilinFormula.leafCount_prod]
              have hcs_ne : cs ≠ [] := by
                intro h0; subst h0; simp at hlen'
              have hmap_ne : cs.map (WTree.natPathBias w) ≠ [] := by
                cases cs with | nil => exact absurd rfl hcs_ne | cons _ _ => simp
              obtain ⟨m_val, hm_mem, hm_eq⟩ := exists_mem_eq_listMax hmap_ne
              rcases List.mem_map.mp hm_mem with ⟨c_star, hc_star_mem, rfl⟩
              obtain ⟨kidx, hkidx_lt, hkidx_eq⟩ := List.mem_iff_getElem.mp hc_star_mem
              let kstar : Fin cs.length := ⟨kidx, hkidx_lt⟩
              have hpb_star : listMax (cs.map (WTree.natPathBias w)) = cs[kstar.val].natPathBias w := by
                simpa [kstar, hkidx_eq] using hm_eq
              have hV_ch := WTree.validOn_children hV
              let fs_l : List (SetMultilinFormula F w) := g :: g2 :: gs'
              have hlen'' : cs.length = fs_l.length := hlen
              have hk_lt : ∀ k : Fin cs.length, k.val < fs_l.length := fun k => by
                rw [← hlen'']; exact k.isLt
              have hk_spec : ∀ k : Fin cs.length,
                  cs[k.val].leafSet = (fs_l[k.val]'(hk_lt k)).blockSet ∧
                  IsUPTFor cs[k.val] (fs_l[k.val]'(hk_lt k)) ∧
                  cs[k.val].ValidOn (fs_l[k.val]'(hk_lt k)).blockSet := fun k => by
                have hg2 := hget k
                have hvc := (hV_ch.2.1 cs[k.val] (List.getElem_mem k.isLt)).1
                refine ⟨hg2.1, hg2.2, ?_⟩
                change cs[k.val].ValidOn cs[k.val].leafSet at hvc
                rw [← hg2.1]
                exact hvc
              have hmul := list_prod_relRank_le F fs_l
                (fun f' hf' => (hw.1 f' hf').1) hw.2.1
              rw [hw.2.2] at hmul
              have hprod_fin :
                  (fs_l.map fun f' => evalImbalancedRelRank F w f'.blockSet f'.eval).prod =
                    ∏ k : Fin cs.length,
                      evalImbalancedRelRank F w
                        (fs_l[k.val]'(hk_lt k)).blockSet
                        (fs_l[k.val]'(hk_lt k)).eval := by
                have hof : fs_l =
                    List.ofFn (fun k : Fin cs.length =>
                      fs_l[k.val]'(hk_lt k)) := by
                  apply List.ext_getElem
                  · rw [List.length_ofFn, hlen'']
                  · intro m hm1 hm2
                    simp
                nth_rw 1 [hof]
                rw [List.map_ofFn, List.prod_ofFn]
                rfl
              rw [hprod_fin] at hmul
              let r : Fin cs.length → ℚ := fun k =>
                evalImbalancedRelRank F w
                  (fs_l[k.val]'(hk_lt k)).blockSet
                  (fs_l[k.val]'(hk_lt k)).eval
              have hr_nn : ∀ k : Fin cs.length, 0 ≤ r k := fun k => evalImbalancedRelRank_nonneg _ _ _ _
              have hsplit : ∏ k : Fin cs.length, r k =
                  r kstar * ∏ k ∈ Finset.univ.erase kstar, r k :=
                (Finset.mul_prod_erase Finset.univ r (Finset.mem_univ kstar)).symm
              have hstar_bd : r kstar ≤
                  ((fs_l[kstar.val]'(hk_lt kstar)).leafCount : ℚ) *
                    (1 / 2 : ℚ) ^ (cs[kstar.val].natPathBias w +
                      (cs[kstar.val].natSumVal w).natAbs) := by
                have hf_mem := List.getElem_mem (hk_lt kstar)
                have hsub := ih _ hf_mem cs[kstar.val] (hw.1 _ hf_mem).1 (hw.1 _ hf_mem).2
                  (hk_spec kstar).2.1 (hk_spec kstar).2.2
                have hsgn := WTree.natSumVal_eq_signedWeight w (hk_spec kstar).2.2
                rwa [← hsgn] at hsub
              have hother_bd : ∀ k : Fin cs.length,
                  r k ≤ (1 / 2 : ℚ) ^ (cs[k.val].natSumVal w).natAbs := fun k => by
                have h1 := evalImbalancedRelRank_le_imbalance_any F w
                  (fs_l[k.val]'(hk_lt k)).blockSet
                  (fs_l[k.val]'(hk_lt k)).eval
                have hsgn := WTree.natSumVal_eq_signedWeight w (hk_spec k).2.2
                rwa [← hsgn] at h1
              have hprod_other : ∏ k ∈ Finset.univ.erase kstar, r k ≤
                  ∏ k ∈ Finset.univ.erase kstar, (1 / 2 : ℚ) ^ (cs[k.val].natSumVal w).natAbs := by
                clear ih hmul hsplit hstar_bd hk_spec hV_ch
                induction (Finset.univ.erase kstar) using Finset.induction_on with
                | empty => simp
                | insert a s ha ihs =>
                    rw [Finset.prod_insert ha, Finset.prod_insert ha]
                    exact mul_le_mul (hother_bd a) ihs (Finset.prod_nonneg fun k _ => hr_nn k)
                      (by positivity)
              have hprod_pow : ∀ (s : Finset (Fin cs.length)),
                  ∏ k ∈ s, (1 / 2 : ℚ) ^ (cs[k.val].natSumVal w).natAbs =
                    (1 / 2 : ℚ) ^ ∑ k ∈ s, (cs[k.val].natSumVal w).natAbs := fun s => by
                clear ih hmul hsplit hstar_bd hother_bd hprod_other hk_spec hV_ch
                induction s using Finset.induction_on with
                | empty => simp
                | insert a t ha iht => rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add, iht]
              rw [hprod_pow] at hprod_other
              have hcomb : ∏ k : Fin cs.length, r k ≤
                  ((fs_l[kstar.val]'(hk_lt kstar)).leafCount : ℚ) *
                    (1 / 2 : ℚ) ^ (cs[kstar.val].natPathBias w +
                      ((cs[kstar.val].natSumVal w).natAbs +
                        ∑ k ∈ Finset.univ.erase kstar, (cs[k.val].natSumVal w).natAbs)) := by
                rw [hsplit]
                refine (mul_le_mul hstar_bd hprod_other
                  (Finset.prod_nonneg fun k _ => hr_nn k) (by positivity)).trans ?_
                rw [mul_assoc, ← pow_add]
                exact le_of_eq (by ring)
              have hsum_abs_eq : (cs[kstar.val].natSumVal w).natAbs +
                  ∑ k ∈ Finset.univ.erase kstar, (cs[k.val].natSumVal w).natAbs =
                  (cs.map fun c => (c.natSumVal w).natAbs).sum := by
                rw [Finset.add_sum_erase Finset.univ
                  (fun k : Fin cs.length => (cs[k.val].natSumVal w).natAbs) (Finset.mem_univ kstar)]
                have hof : cs = List.ofFn (fun k : Fin cs.length => cs[k.val]) := by
                  apply List.ext_getElem <;> simp
                conv_rhs => rw [hof, List.map_ofFn, List.sum_ofFn]
                rfl
              have htri : (cs.map (WTree.natSumVal w)).sum.natAbs ≤
                  (cs.map fun c => (c.natSumVal w).natAbs).sum := by
                have h1 := int_list_sum_natAbs_le_local (cs.map (WTree.natSumVal w))
                simpa [List.map_map, Function.comp_def] using h1
              have hexp_eq : cs[kstar.val].natPathBias w +
                  ((cs[kstar.val].natSumVal w).natAbs +
                    ∑ k ∈ Finset.univ.erase kstar, (cs[k.val].natSumVal w).natAbs) =
                  (WTree.node cs).natPathBias w + (signedWeight w S).natAbs := by
                rw [hsum_abs_eq, ← hpb_star, WTree.natPathBias_node]
                have hroot := WTree.natSumVal_eq_signedWeight w hV
                rw [WTree.natSumVal_node] at hroot
                rw [← hroot]
                omega
              have hlc_le : (fs_l[kstar.val]'(hk_lt kstar)).leafCount ≤
                  (fs_l.map SetMultilinFormula.leafCount).sum :=
                list_single_le_sum (List.mem_map.mpr
                  ⟨_, List.getElem_mem (hk_lt kstar), rfl⟩)
              rw [hexp_eq] at hcomb
              exact hmul.trans (hcomb.trans
                (mul_le_mul_of_nonneg_right (by exact_mod_cast hlc_le) (by positivity)))

/-- **`Theorem 3` (`lst22_theorem3_part1_formula`):**
Every well-formed `SetMultilinFormula F w` on `Finset.univ` of product-depth `≤ Δ` satisfies
`evalImbalancedRelRank F w Finset.univ Fml.eval ≤ (d ^ (3 * d) * Fml.leafCount : ℚ) *
  (1 / 2 : ℚ) ^ (Tstar.natPathBias w + (signedWeight w Finset.univ).natAbs)` whenever
`treeBias Δ (fun i => (w i : ℚ)) = Tstar.pathBias (fun i => (w i : ℚ))` with
`ValidCanonicalTreeOn hd Finset.univ Δ Tstar`. -/
theorem lst22_theorem3_part1_formula (F : Type) [Field F] {d : Nat} (hd : 0 < d) (Δ : Nat)
    (w : WordSig d) (Fml : SetMultilinFormula F w)
    (hWF : Fml.WellFormed) (hS : Fml.blockSet = Finset.univ) (hpd : Fml.prodDepth ≤ Δ)
    {Tstar : WTree (Fin d)} (hVT : ValidCanonicalTreeOn hd Finset.univ Δ Tstar)
    (hTB : treeBias Δ (fun i => (w i : ℚ)) = Tstar.pathBias (fun i => (w i : ℚ))) :
    evalImbalancedRelRank F w Finset.univ Fml.eval ≤
      ((d ^ (3 * d) * Fml.leafCount : Nat) : ℚ) *
        (1 / 2 : ℚ) ^ (Tstar.natPathBias w + (signedWeight w Finset.univ).natAbs) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hdecomp := lst22_lemma12_upt_decomp hd Δ Fml hWF (hS ▸ Finset.univ_nonempty) hpd
  rw [hS] at hdecomp
  rw [hdecomp]
  have hsum := evalImbalancedRelRank_finset_sum_le F w Finset.univ
    (allValidCanonicalTreesOn hd Finset.univ Δ) (fun T => (filterByTree hd T Fml).eval)
  have heach : ∀ T ∈ allValidCanonicalTreesOn hd Finset.univ Δ,
      evalImbalancedRelRank F w Finset.univ (filterByTree hd T Fml).eval ≤
        (Fml.leafCount : ℚ) *
          (1 / 2 : ℚ) ^ (Tstar.natPathBias w + (signedWeight w Finset.univ).natAbs) := by
    intro T hT
    have hTV := (mem_allValidCanonicalTreesOn hd).mp hT
    have hfw := filterByTree_wellFormed hd T Fml hWF
    have hbs := filterByTree_blockSet hd T Fml hWF
    have hne : (filterByTree hd T Fml).blockSet.Nonempty := by
      rw [hbs, hS]; exact Finset.univ_nonempty
    have hupt := filterByTree_isUPTFor hd Fml T hWF (hS ▸ Finset.univ_nonempty)
    have h13 := lst22_lemma13_upt_relRank_ub F (filterByTree hd T Fml) T hfw hne hupt
      (by rw [hbs, hS]; exact hTV.1)
    rw [hbs, hS] at h13
    have hpb_nat : Tstar.natPathBias w ≤ T.natPathBias w := by
      by_cases hΔ : 1 ≤ Δ
      · have hpb_q : (Tstar.natPathBias w : ℚ) ≤ (T.natPathBias w : ℚ) := by
          rw [WTree.natPathBias_cast, WTree.natPathBias_cast, ← hTB]
          exact treeBias_le_of_valid hd hΔ (fun i => (w i : ℚ)) hTV.1 hTV.2.1 hTV.2.2.2
        exact_mod_cast hpb_q
      · have hΔ0 : Δ = 0 := by omega
        have hTstar0 : Tstar.natPathBias w = 0 := by
          have hd0 := hVT.2.2.2
          rw [hΔ0] at hd0
          cases Tstar with | leaf _ => simp | node _ => simp at hd0
        omega
    have hpow_le : (1 / 2 : ℚ) ^ (T.natPathBias w + (signedWeight w Finset.univ).natAbs) ≤
        (1 / 2 : ℚ) ^ (Tstar.natPathBias w + (signedWeight w Finset.univ).natAbs) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hlc_le : ((filterByTree hd T Fml).leafCount : ℚ) ≤ (Fml.leafCount : ℚ) := by
      exact_mod_cast filterByTree_leafCount_le hd T Fml
    exact h13.trans (mul_le_mul hlc_le hpow_le (by positivity) (by positivity))
  refine hsum.trans ?_
  calc ∑ T ∈ allValidCanonicalTreesOn hd Finset.univ Δ,
          evalImbalancedRelRank F w Finset.univ (filterByTree hd T Fml).eval
      ≤ ∑ _T ∈ allValidCanonicalTreesOn hd Finset.univ Δ,
          (Fml.leafCount : ℚ) *
            (1 / 2 : ℚ) ^ (Tstar.natPathBias w + (signedWeight w Finset.univ).natAbs) :=
        Finset.sum_le_sum fun T hT => heach T hT
    _ = ((allValidCanonicalTreesOn hd Finset.univ Δ).card : ℚ) *
          ((Fml.leafCount : ℚ) *
            (1 / 2 : ℚ) ^ (Tstar.natPathBias w + (signedWeight w Finset.univ).natAbs)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((d ^ (3 * d) : Nat) : ℚ) *
          ((Fml.leafCount : ℚ) *
            (1 / 2 : ℚ) ^ (Tstar.natPathBias w + (signedWeight w Finset.univ).natAbs)) := by
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast card_allValidCanonicalTreesOn_le hd Finset.univ Δ) (by positivity)
    _ = ((d ^ (3 * d) * Fml.leafCount : Nat) : ℚ) *
          (1 / 2 : ℚ) ^ (Tstar.natPathBias w + (signedWeight w Finset.univ).natAbs) := by
        push_cast; ring

/-- **`Theorem 3` (`lst22_theorem3_part1_constDepth`):**
Constant-depth algebraic circuit corollary of `Theorem 3` Part 1 via
`constDepthCircuit_to_setMultilinFormula`. -/
theorem lst22_theorem3_part1_constDepth (F : Type) [Field F] {n d : Nat} (hd : 0 < d)
    (hinv : HasInvertibleUpTo F d) (w : WordSig d) (φ : Fin n → Option (WordVar w))
    (C : ConstDepthAlgCircuit F n) (hWF : C.WellFormed)
    {Tstar : WTree (Fin d)} (hVT : ValidCanonicalTreeOn hd Finset.univ (2 * C.prodDepth) Tstar)
    (hTB : treeBias (2 * C.prodDepth) (fun i => (w i : ℚ)) = Tstar.pathBias (fun i => (w i : ℚ))) :
    evalImbalancedRelRank F w Finset.univ
        (setMultilinPart w Finset.univ (MvPolynomial.aeval (optVarEval φ) C.eval)) ≤
      ((d ^ (3 * d) * ((max 1 d) ^ (2 * C.prodDepth) *
          (lstConvOverhead d * C.wireSize) ^ (2 * C.prodDepth + 1)) : Nat) : ℚ) *
        (1 / 2 : ℚ) ^ (Tstar.natPathBias w + (signedWeight w Finset.univ).natAbs) := by
  obtain ⟨Fml, hFml_wf, hFml_bs, hFml_ev, hFml_pd, hFml_lc⟩ :=
    constDepthCircuit_to_setMultilinFormula hinv φ C hWF
  rw [← hFml_ev]
  have h1 := lst22_theorem3_part1_formula F hd (2 * C.prodDepth) w Fml hFml_wf hFml_bs hFml_pd hVT hTB
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact_mod_cast Nat.mul_le_mul_left (d ^ (3 * d)) hFml_lc

/-- Set-multilinear DAG circuit corollary of `Theorem 3` Part 1 via `setMultilinCircuit_to_formula`. -/
theorem lst22_theorem3_part1_circuit (F : Type) [Field F] {d : Nat} (hd : 0 < d) (Δ : Nat)
    (w : WordSig d) (C : SetMultilinAlgCircuit F w) (hWF : C.WellFormed)
    (hout : C.out < C.gates.length) (hws : C.wireSet C.out = Finset.univ)
    (hpd : C.wireProdDepth C.out ≤ Δ)
    {Tstar : WTree (Fin d)} (hVT : ValidCanonicalTreeOn hd Finset.univ Δ Tstar)
    (hTB : treeBias Δ (fun i => (w i : ℚ)) = Tstar.pathBias (fun i => (w i : ℚ))) :
    evalImbalancedRelRank F w Finset.univ C.eval ≤
      ((d ^ (3 * d) * ((max 1 d) ^ Δ * C.size ^ (Δ + 1)) : Nat) : ℚ) *
        (1 / 2 : ℚ) ^ (Tstar.natPathBias w + (signedWeight w Finset.univ).natAbs) := by
  obtain ⟨Fml, hFml_wf, hFml_bs, hFml_ev, hFml_pd, hFml_lc⟩ :=
    setMultilinCircuit_to_formula C hWF Δ C.out hout hpd
  have h1 := lst22_theorem3_part1_formula F hd Δ w Fml hFml_wf (hFml_bs.trans hws) hFml_pd hVT hTB
  rw [hFml_ev] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact_mod_cast Nat.mul_le_mul_left (d ^ (3 * d)) hFml_lc

/-! ## Section 2: Generalized Dyadic Formulas, `Claim 15`, `Lemma 14`, & `Theorem 3` Part 2 -/

/-- Variable space over signed integer bit-lengths `b : Fin d → ℤ`: block `i` has size
`2 ^ (b i).natAbs`. When `b = fun i => 2 * w i`, this identifies with `WordVar w`. -/
abbrev GenWordVar {d : Nat} (b : Fin d → ℤ) : Type :=
  (i : Fin d) × Fin (2 ^ (b i).natAbs)

/-- Indices in `S` with strictly positive bit-length (`0 < b i`). -/
def genPosIndices {d : Nat} (b : Fin d → ℤ) (S : Finset (Fin d)) : Finset (Fin d) :=
  S.filter (fun i => 0 < b i)

/-- Indices in `S` with strictly negative bit-length (`b i < 0`). -/
def genNegIndices {d : Nat} (b : Fin d → ℤ) (S : Finset (Fin d)) : Finset (Fin d) :=
  S.filter (fun i => b i < 0)

/-- Total positive bit-length over `S`. -/
def genPosBits {d : Nat} (b : Fin d → ℤ) (S : Finset (Fin d)) : Nat :=
  ∑ i ∈ genPosIndices b S, (b i).natAbs

/-- Total negative bit-length over `S`. -/
def genNegBits {d : Nat} (b : Fin d → ℤ) (S : Finset (Fin d)) : Nat :=
  ∑ i ∈ genNegIndices b S, (b i).natAbs

/-- Positive-block choice tuple over `S` for bit-lengths `b`. -/
abbrev GenPosMono {d : Nat} (b : Fin d → ℤ) (S : Finset (Fin d)) : Type :=
  ∀ i : ↥(genPosIndices b S), Fin (2 ^ (b i.1).natAbs)

/-- Negative-block choice tuple over `S` for bit-lengths `b`. -/
abbrev GenNegMono {d : Nat} (b : Fin d → ℤ) (S : Finset (Fin d)) : Type :=
  ∀ i : ↥(genNegIndices b S), Fin (2 ^ (b i.1).natAbs)

/-- Total signed bit sum over `S`. -/
def genSignedWeight {d : Nat} (b : Fin d → ℤ) (S : Finset (Fin d)) : ℤ :=
  ∑ i ∈ S, b i

/-- Signed-bit weight identity `genSignedWeight b S = (genPosBits b S : ℤ) - (genNegBits b S : ℤ)`. -/
theorem genSignedWeight_eq_sub {d : Nat} (b : Fin d → ℤ) (S : Finset (Fin d)) :
    genSignedWeight b S = (genPosBits b S : ℤ) - (genNegBits b S : ℤ) := by
  classical
  unfold genSignedWeight genPosBits genNegBits genPosIndices genNegIndices
  have hdisj : Disjoint (S.filter fun i => 0 < b i) (S.filter fun i => b i < 0) :=
    Finset.disjoint_left.mpr fun i h1 h2 => by
      have hp := (Finset.mem_filter.mp h1).2
      have hn := (Finset.mem_filter.mp h2).2
      omega
  have hsub : (S.filter (fun i => 0 < b i) ∪ S.filter (fun i => b i < 0)) ⊆ S :=
    Finset.union_subset (Finset.filter_subset _ S) (Finset.filter_subset _ S)
  have hzero : ∑ i ∈ S, b i =
      ∑ i ∈ (S.filter (fun i => 0 < b i) ∪ S.filter (fun i => b i < 0)), b i := by
    symm
    refine Finset.sum_subset hsub fun i hi hnotin => ?_
    have h1 : ¬ (0 < b i) := fun h => hnotin (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, h⟩))
    have h2 : ¬ (b i < 0) := fun h => hnotin (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, h⟩))
    omega
  rw [hzero, Finset.sum_union hdisj]
  simp only [Nat.cast_sum]
  have hpos : ∑ i ∈ S.filter (fun i => 0 < b i), b i =
      ∑ i ∈ S.filter (fun i => 0 < b i), ((b i).natAbs : ℤ) :=
    Finset.sum_congr rfl fun i hi => by have := (Finset.mem_filter.mp hi).2; omega
  have hneg : ∑ i ∈ S.filter (fun i => b i < 0), b i =
      -(∑ i ∈ S.filter (fun i => b i < 0), ((b i).natAbs : ℤ)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi => by have := (Finset.mem_filter.mp hi).2; omega
  rw [hpos, hneg]
  ring

/-- `Fintype.card (GenPosMono b S) = 2 ^ genPosBits b S`. -/
theorem card_genPosMono {d : Nat} (b : Fin d → ℤ) (S : Finset (Fin d)) :
    Fintype.card (GenPosMono b S) = 2 ^ genPosBits b S := by
  classical
  unfold GenPosMono genPosBits
  rw [Fintype.card_pi]
  simp_rw [Fintype.card_fin]
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  exact Finset.sum_coe_sort (genPosIndices b S) fun i => (b i).natAbs

/-- `Fintype.card (GenNegMono b S) = 2 ^ genNegBits b S`. -/
theorem card_genNegMono {d : Nat} (b : Fin d → ℤ) (S : Finset (Fin d)) :
    Fintype.card (GenNegMono b S) = 2 ^ genNegBits b S := by
  classical
  unfold GenNegMono genNegBits
  rw [Fintype.card_pi]
  simp_rw [Fintype.card_fin]
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  exact Finset.sum_coe_sort (genNegIndices b S) fun i => (b i).natAbs

/-- Monomial exponent tuple in `GenWordVar b →₀ Nat` obtained from choice `(p, q)` on `S`
(defaulting to `0` at any index with `b i = 0`). -/
noncomputable def combineGenMono {d : Nat} (b : Fin d → ℤ) (S : Finset (Fin d))
    (p : GenPosMono b S) (q : GenNegMono b S) : GenWordVar b →₀ Nat :=
  ∑ i ∈ S, Finsupp.single (⟨i,
    if hp : i ∈ genPosIndices b S then p ⟨i, hp⟩
    else if hn : i ∈ genNegIndices b S then q ⟨i, hn⟩
    else ⟨0, by positivity⟩⟩ : GenWordVar b) 1

/-- `combineGenMono b S` is injective in `(p, q)`. -/
theorem combineGenMono_injective {d : Nat} (b : Fin d → ℤ) (S : Finset (Fin d)) :
    Function.Injective (fun pq : GenPosMono b S × GenNegMono b S =>
      combineGenMono b S pq.1 pq.2) := by
  classical
  rintro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ heq
  have hp_eq : p₁ = p₂ := by
    ext i
    have hpt := congrArg (fun m : GenWordVar b →₀ Nat => m ⟨i.1, p₁ i⟩) heq
    unfold combineGenMono at hpt
    rw [Finsupp.finsetSum_apply, Finsupp.finsetSum_apply] at hpt
    have hiS : i.1 ∈ S := (Finset.mem_filter.mp i.2).1
    rw [Finset.sum_eq_single i.1, Finset.sum_eq_single i.1] at hpt
    · simp only [i.2, ↓reduceDIte, Finsupp.single_apply, ↓reduceIte] at hpt
      by_contra hne
      have h2 : ¬ ((⟨i.1, p₂ i⟩ : GenWordVar b) = ⟨i.1, p₁ i⟩) := fun h =>
        hne (congrArg Fin.val (eq_of_heq (Sigma.mk.inj h).2).symm)
      rw [ite_eq_right h2] at hpt
      omega
    · intro j _ hji
      simp only [Finsupp.single_apply]
      rw [ite_eq_right fun h => hji (congrArg Sigma.fst h)]
    · intro hnot; exact absurd hiS hnot
    · intro j _ hji
      simp only [Finsupp.single_apply]
      rw [ite_eq_right fun h => hji (congrArg Sigma.fst h)]
    · intro hnot; exact absurd hiS hnot
  have hq_eq : q₁ = q₂ := by
    ext i
    have hpt := congrArg (fun m : GenWordVar b →₀ Nat => m ⟨i.1, q₁ i⟩) heq
    unfold combineGenMono at hpt
    rw [Finsupp.finsetSum_apply, Finsupp.finsetSum_apply] at hpt
    have hiS : i.1 ∈ S := (Finset.mem_filter.mp i.2).1
    have hnp : i.1 ∉ genPosIndices b S := fun hp => by
      have h1 := (Finset.mem_filter.mp hp).2
      have h2 := (Finset.mem_filter.mp i.2).2
      omega
    rw [Finset.sum_eq_single i.1, Finset.sum_eq_single i.1] at hpt
    · simp only [hnp, ↓reduceDIte, i.2, Finsupp.single_apply, ↓reduceIte] at hpt
      by_contra hne
      have h2 : ¬ ((⟨i.1, q₂ i⟩ : GenWordVar b) = ⟨i.1, q₁ i⟩) := fun h =>
        hne (congrArg Fin.val (eq_of_heq (Sigma.mk.inj h).2).symm)
      rw [ite_eq_right h2] at hpt
      omega
    · intro j _ hji
      simp only [Finsupp.single_apply]
      rw [ite_eq_right fun h => hji (congrArg Sigma.fst h)]
    · intro hnot; exact absurd hiS hnot
    · intro j _ hji
      simp only [Finsupp.single_apply]
      rw [ite_eq_right fun h => hji (congrArg Sigma.fst h)]
    · intro hnot; exact absurd hiS hnot
  exact Prod.ext hp_eq hq_eq

/-- Partial-derivative matrix `genImbalPDMatrix F b S f` for arbitrary dyadic bit-lengths `b`. -/
noncomputable def genImbalPDMatrix (F : Type) [CommSemiring F] {d : Nat} (b : Fin d → ℤ)
    (S : Finset (Fin d)) (f : MvPolynomial (GenWordVar b) F) :
    Matrix (GenPosMono b S) (GenNegMono b S) F :=
  Matrix.of fun p q => f.coeff (combineGenMono b S p q)

/-- Set-multilinear formula syntax over dyadic variables `GenWordVar b` (with `.var`, `.sum`,
`.prod`, matching canonical `UPT` parse trees directly). -/
inductive GenFormula (R : Type) {d : Nat} (b : Fin d → ℤ) where
  | var (i : Fin d) (a : Fin (2 ^ (b i).natAbs))
  | sum (S : Finset (Fin d)) (ts : List (GenFormula R b))
  | prod (S : Finset (Fin d)) (fs : List (GenFormula R b))

/-- Syntactic variable-block subset computed by a `GenFormula R b`. -/
def GenFormula.blockSet {R : Type} {d : Nat} {b : Fin d → ℤ} :
    GenFormula R b → Finset (Fin d)
  | .var i _ => {i}
  | .sum S _ => S
  | .prod S _ => S

/-- `blockSet` of `GenFormula.var`. -/
@[simp] theorem GenFormula.blockSet_var {R : Type} {d : Nat} {b : Fin d → ℤ}
    (i : Fin d) (a : Fin (2 ^ (b i).natAbs)) :
    (GenFormula.var (R := R) (b := b) i a).blockSet = {i} := rfl

/-- `blockSet` of `GenFormula.sum`. -/
@[simp] theorem GenFormula.blockSet_sum {R : Type} {d : Nat} {b : Fin d → ℤ}
    (S : Finset (Fin d)) (ts : List (GenFormula R b)) :
    (GenFormula.sum S ts).blockSet = S := rfl

/-- `blockSet` of `GenFormula.prod`. -/
@[simp] theorem GenFormula.blockSet_prod {R : Type} {d : Nat} {b : Fin d → ℤ}
    (S : Finset (Fin d)) (fs : List (GenFormula R b)) :
    (GenFormula.prod S fs).blockSet = S := rfl

/-- Polynomial evaluated by a `GenFormula R b`. -/
noncomputable def GenFormula.eval {R : Type} [CommSemiring R] {d : Nat} {b : Fin d → ℤ} :
    GenFormula R b → MvPolynomial (GenWordVar b) R
  | .var i a => MvPolynomial.X ⟨i, a⟩
  | .sum _ ts => (ts.map GenFormula.eval).sum
  | .prod _ fs => (fs.map GenFormula.eval).prod
  termination_by f => sizeOf f
  decreasing_by
    all_goals
      simp_wf
      try have := List.sizeOf_lt_of_mem ‹_›
      try omega

/-- Evaluation of `GenFormula.var`. -/
@[simp] theorem GenFormula.eval_var {R : Type} [CommSemiring R] {d : Nat} {b : Fin d → ℤ}
    (i : Fin d) (a : Fin (2 ^ (b i).natAbs)) :
    (GenFormula.var (R := R) (b := b) i a).eval = MvPolynomial.X ⟨i, a⟩ := by
  rw [GenFormula.eval]

/-- Evaluation of `GenFormula.sum`. -/
@[simp] theorem GenFormula.eval_sum {R : Type} [CommSemiring R] {d : Nat} {b : Fin d → ℤ}
    (S : Finset (Fin d)) (ts : List (GenFormula R b)) :
    (GenFormula.sum S ts).eval = (ts.map GenFormula.eval).sum := by
  rw [GenFormula.eval]

/-- Evaluation of `GenFormula.prod`. -/
@[simp] theorem GenFormula.eval_prod {R : Type} [CommSemiring R] {d : Nat} {b : Fin d → ℤ}
    (S : Finset (Fin d)) (fs : List (GenFormula R b)) :
    (GenFormula.prod S fs).eval = (fs.map GenFormula.eval).prod := by
  rw [GenFormula.eval]

/-- Leaf count of a `GenFormula R b`. -/
def GenFormula.leafCount {R : Type} {d : Nat} {b : Fin d → ℤ} : GenFormula R b → Nat
  | .var _ _ => 1
  | .sum _ ts => (ts.map GenFormula.leafCount).sum
  | .prod _ fs => (fs.map GenFormula.leafCount).sum
  termination_by f => sizeOf f
  decreasing_by
    all_goals
      simp_wf
      try have := List.sizeOf_lt_of_mem ‹_›
      try omega

/-- Leaf count of `GenFormula.var`. -/
@[simp] theorem GenFormula.leafCount_var {R : Type} {d : Nat} {b : Fin d → ℤ}
    (i : Fin d) (a : Fin (2 ^ (b i).natAbs)) :
    (GenFormula.var (R := R) (b := b) i a).leafCount = 1 := by
  rw [GenFormula.leafCount]

/-- Leaf count of `GenFormula.sum`. -/
@[simp] theorem GenFormula.leafCount_sum {R : Type} {d : Nat} {b : Fin d → ℤ}
    (S : Finset (Fin d)) (ts : List (GenFormula R b)) :
    (GenFormula.leafCount (.sum S ts)) = (ts.map GenFormula.leafCount).sum := by
  rw [GenFormula.leafCount]

/-- Leaf count of `GenFormula.prod`. -/
@[simp] theorem GenFormula.leafCount_prod {R : Type} {d : Nat} {b : Fin d → ℤ}
    (S : Finset (Fin d)) (fs : List (GenFormula R b)) :
    (GenFormula.leafCount (.prod S fs)) = (fs.map GenFormula.leafCount).sum := by
  rw [GenFormula.leafCount]

/-- Product-depth of a `GenFormula R b`. -/
def GenFormula.prodDepth {R : Type} {d : Nat} {b : Fin d → ℤ} : GenFormula R b → Nat
  | .var _ _ => 0
  | .sum _ ts => listMax (ts.map GenFormula.prodDepth)
  | .prod _ fs => listMax (fs.map GenFormula.prodDepth) + 1
  termination_by f => sizeOf f
  decreasing_by
    all_goals
      simp_wf
      try have := List.sizeOf_lt_of_mem ‹_›
      try omega

/-- Product-depth of `GenFormula.var`. -/
@[simp] theorem GenFormula.prodDepth_var {R : Type} {d : Nat} {b : Fin d → ℤ}
    (i : Fin d) (a : Fin (2 ^ (b i).natAbs)) :
    (GenFormula.var (R := R) (b := b) i a).prodDepth = 0 := by
  rw [GenFormula.prodDepth]

/-- Product-depth of `GenFormula.sum`. -/
@[simp] theorem GenFormula.prodDepth_sum {R : Type} {d : Nat} {b : Fin d → ℤ}
    (S : Finset (Fin d)) (ts : List (GenFormula R b)) :
    (GenFormula.sum S ts).prodDepth = listMax (ts.map GenFormula.prodDepth) := by
  rw [GenFormula.prodDepth]

/-- Product-depth of `GenFormula.prod`. -/
@[simp] theorem GenFormula.prodDepth_prod {R : Type} {d : Nat} {b : Fin d → ℤ}
    (S : Finset (Fin d)) (fs : List (GenFormula R b)) :
    (GenFormula.prod S fs).prodDepth = listMax (fs.map GenFormula.prodDepth) + 1 := by
  rw [GenFormula.prodDepth]

/-- Set-multilinear well-formedness of `GenFormula R b`. -/
def GenFormula.WellFormed {R : Type} {d : Nat} {b : Fin d → ℤ} : GenFormula R b → Prop
  | .var _ _ => True
  | .sum S ts => ∀ t ∈ ts, t.WellFormed ∧ t.blockSet = S
  | .prod S fs =>
      (∀ f ∈ fs, f.WellFormed ∧ f.blockSet.Nonempty) ∧
      fs.Pairwise (fun a b => Disjoint a.blockSet b.blockSet) ∧
      fs.foldr (fun f acc => f.blockSet ∪ acc) ∅ = S
  termination_by f => sizeOf f
  decreasing_by
    all_goals
      simp_wf
      try have := List.sizeOf_lt_of_mem ‹_›
      try omega

/-- `.var` is well-formed. -/
@[simp] theorem GenFormula.wellFormed_var {R : Type} {d : Nat} {b : Fin d → ℤ}
    (i : Fin d) (a : Fin (2 ^ (b i).natAbs)) :
    (GenFormula.var (R := R) (b := b) i a).WellFormed := by
  rw [GenFormula.WellFormed]; trivial

/-- Well-formedness of `GenFormula.sum`. -/
@[simp] theorem GenFormula.wellFormed_sum {R : Type} {d : Nat} {b : Fin d → ℤ}
    (S : Finset (Fin d)) (ts : List (GenFormula R b)) :
    (GenFormula.sum S ts).WellFormed ↔ ∀ t ∈ ts, t.WellFormed ∧ t.blockSet = S := by
  rw [GenFormula.WellFormed]

/-- Well-formedness of `GenFormula.prod`. -/
@[simp] theorem GenFormula.wellFormed_prod {R : Type} {d : Nat} {b : Fin d → ℤ}
    (S : Finset (Fin d)) (fs : List (GenFormula R b)) :
    (GenFormula.prod S fs).WellFormed ↔
      (∀ f ∈ fs, f.WellFormed ∧ f.blockSet.Nonempty) ∧
      fs.Pairwise (fun a b => Disjoint a.blockSet b.blockSet) ∧
      fs.foldr (fun f acc => f.blockSet ∪ acc) ∅ = S := by
  rw [GenFormula.WellFormed]

/-- `GenFormula` induction principle handling nested `List` children cleanly. -/
@[elab_as_elim]
theorem GenFormula.ind {R : Type} {d : Nat} {b : Fin d → ℤ}
    {motive : GenFormula R b → Prop}
    (var : ∀ i a, motive (.var i a))
    (sum : ∀ S ts, (∀ t ∈ ts, motive t) → motive (.sum S ts))
    (prod : ∀ S fs, (∀ f ∈ fs, motive f) → motive (.prod S fs)) :
    ∀ f : GenFormula R b, motive f
  | .var i a => var i a
  | .sum S ts => sum S ts fun t _ => GenFormula.ind var sum prod t
  | .prod S fs => prod S fs fun f _ => GenFormula.ind var sum prod f
  termination_by f => sizeOf f
  decreasing_by
    all_goals
      simp_wf
      try have := List.sizeOf_lt_of_mem ‹_›
      try omega

/-- Rigid `UPT` tree-match predicate for `GenFormula R b` relative to a reduced tree `T`. -/
def IsGenUPTFor {R : Type} {d : Nat} {b : Fin d → ℤ} (T : WTree (Fin d)) :
    GenFormula R b → Prop
  | .var i _ => T = .leaf i
  | .sum _ ts => ∀ t ∈ ts, IsGenUPTFor T t
  | .prod _ fs =>
      ∃ cs, T = .node cs ∧ ∃ hlen : cs.length = fs.length,
        ∀ k : Fin cs.length,
          cs[k.val].leafSet = (fs[k.val]'(k.isLt.trans_eq hlen)).blockSet ∧
          IsGenUPTFor cs[k.val] (fs[k.val]'(k.isLt.trans_eq hlen))
  termination_by f => sizeOf f
  decreasing_by
    all_goals
      simp_wf
      try have := List.sizeOf_lt_of_mem ‹_›
      try have := List.sizeOf_lt_of_mem (List.getElem_mem (k.isLt.trans_eq hlen))
      try omega

/-- Cast a dyadic block value `Fin (2 ^ (b i).natAbs)` into `Fin (4 ^ (w i).natAbs)` when
`(b i).natAbs ≤ 2 * (w i).natAbs`. -/
def genBitLift {d : Nat} {b : Fin d → ℤ} {w : WordSig d}
    (hle : ∀ i : Fin d, (b i).natAbs ≤ 2 * (w i).natAbs)
    (i : Fin d) (a : Fin (2 ^ (b i).natAbs)) : Fin (4 ^ (w i).natAbs) :=
  Fin.castLE ((Nat.pow_le_pow_right (by norm_num) (hle i)).trans_eq (by
    rw [pow_mul]; norm_num)) a

/-- Map `GenWordVar b` injectively into `WordVar w` whenever `(b i).natAbs ≤ 2 * (w i).natAbs`. -/
def genVarLift {d : Nat} {b : Fin d → ℤ} {w : WordSig d}
    (hle : ∀ i : Fin d, (b i).natAbs ≤ 2 * (w i).natAbs) :
    GenWordVar b → WordVar w := fun ⟨i, a⟩ =>
  ⟨i, genBitLift hle i a⟩

/-- `genVarLift` is injective. -/
theorem genVarLift_injective {d : Nat} {b : Fin d → ℤ} {w : WordSig d}
    (hle : ∀ i : Fin d, (b i).natAbs ≤ 2 * (w i).natAbs) :
    Function.Injective (genVarLift hle) := by
  rintro ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ heq
  have hi : i₁ = i₂ := congrArg Sigma.fst heq
  subst hi
  have ha : genBitLift hle i₁ a₁ = genBitLift hle i₁ a₂ := eq_of_heq (Sigma.mk.inj heq).2
  have hv : a₁.val = a₂.val := by simpa [genBitLift] using congrArg Fin.val ha
  exact congrArg (Sigma.mk i₁) (Fin.ext hv)

/-- Compile a `GenFormula R b` into a `SetMultilinFormula R w` under `hle`. -/
def GenFormula.toSetMultilin {R : Type} {d : Nat} {b : Fin d → ℤ} {w : WordSig d}
    (hle : ∀ i : Fin d, (b i).natAbs ≤ 2 * (w i).natAbs) :
    GenFormula R b → SetMultilinFormula R w
  | .var i a => .var i (genBitLift hle i a)
  | .sum S ts => .sum S (ts.map (GenFormula.toSetMultilin hle))
  | .prod S fs => .prod S (fs.map (GenFormula.toSetMultilin hle))
  termination_by f => sizeOf f
  decreasing_by
    all_goals
      simp_wf
      try have := List.sizeOf_lt_of_mem ‹_›
      try omega

/-- `GenFormula.toSetMultilin` on `.var`. -/
@[simp] theorem GenFormula.toSetMultilin_var {R : Type} {d : Nat} {b : Fin d → ℤ} {w : WordSig d}
    (hle : ∀ i : Fin d, (b i).natAbs ≤ 2 * (w i).natAbs)
    (i : Fin d) (a : Fin (2 ^ (b i).natAbs)) :
    (GenFormula.var (R := R) (b := b) i a).toSetMultilin hle =
      .var i (genBitLift hle i a) := by
  rw [GenFormula.toSetMultilin]

/-- `GenFormula.toSetMultilin` on `.sum`. -/
@[simp] theorem GenFormula.toSetMultilin_sum {R : Type} {d : Nat} {b : Fin d → ℤ} {w : WordSig d}
    (hle : ∀ i : Fin d, (b i).natAbs ≤ 2 * (w i).natAbs)
    (S : Finset (Fin d)) (ts : List (GenFormula R b)) :
    (GenFormula.sum S ts).toSetMultilin hle =
      .sum S (ts.map (GenFormula.toSetMultilin hle)) := by
  rw [GenFormula.toSetMultilin]

/-- `GenFormula.toSetMultilin` on `.prod`. -/
@[simp] theorem GenFormula.toSetMultilin_prod {R : Type} {d : Nat} {b : Fin d → ℤ} {w : WordSig d}
    (hle : ∀ i : Fin d, (b i).natAbs ≤ 2 * (w i).natAbs)
    (S : Finset (Fin d)) (fs : List (GenFormula R b)) :
    (GenFormula.prod S fs).toSetMultilin hle =
      .prod S (fs.map (GenFormula.toSetMultilin hle)) := by
  rw [GenFormula.toSetMultilin]

/-- `GenFormula.toSetMultilin` preserves `blockSet`. -/
@[simp] theorem GenFormula.toSetMultilin_blockSet {R : Type} {d : Nat} {b : Fin d → ℤ}
    {w : WordSig d} (hle : ∀ i : Fin d, (b i).natAbs ≤ 2 * (w i).natAbs) :
    ∀ f : GenFormula R b, (f.toSetMultilin hle).blockSet = f.blockSet
  | .var _ _ => by rw [GenFormula.toSetMultilin_var]; rfl
  | .sum _ _ => by rw [GenFormula.toSetMultilin_sum]; rfl
  | .prod _ _ => by rw [GenFormula.toSetMultilin_prod]; rfl

/-- `GenFormula.toSetMultilin` preserves `leafCount`. -/
@[simp] theorem GenFormula.toSetMultilin_leafCount {R : Type} {d : Nat} {b : Fin d → ℤ}
    {w : WordSig d} (hle : ∀ i : Fin d, (b i).natAbs ≤ 2 * (w i).natAbs) :
    ∀ f : GenFormula R b, (f.toSetMultilin hle).leafCount = f.leafCount
  | .var _ _ => by rw [GenFormula.toSetMultilin_var, GenFormula.leafCount]; simp
  | .sum _ ts => by
      simp only [GenFormula.toSetMultilin_sum, SetMultilinFormula.leafCount_sum,
        GenFormula.leafCount_sum, List.map_map, Function.comp_def]
      congr 1
      exact List.map_congr_left fun t _ => GenFormula.toSetMultilin_leafCount hle t
  | .prod _ fs => by
      simp only [GenFormula.toSetMultilin_prod, SetMultilinFormula.leafCount_prod,
        GenFormula.leafCount_prod, List.map_map, Function.comp_def]
      congr 1
      exact List.map_congr_left fun f _ => GenFormula.toSetMultilin_leafCount hle f
  termination_by f => sizeOf f
  decreasing_by
    all_goals
      simp_wf
      try have := List.sizeOf_lt_of_mem ‹_›
      try omega

/-- `GenFormula.toSetMultilin` preserves `prodDepth`. -/
@[simp] theorem GenFormula.toSetMultilin_prodDepth {R : Type} {d : Nat} {b : Fin d → ℤ}
    {w : WordSig d} (hle : ∀ i : Fin d, (b i).natAbs ≤ 2 * (w i).natAbs) :
    ∀ f : GenFormula R b, (f.toSetMultilin hle).prodDepth = f.prodDepth
  | .var _ _ => by rw [GenFormula.toSetMultilin_var, GenFormula.prodDepth]; simp
  | .sum _ ts => by
      simp only [GenFormula.toSetMultilin_sum, SetMultilinFormula.prodDepth_sum,
        GenFormula.prodDepth_sum, List.map_map, Function.comp_def]
      apply congrArg listMax
      exact List.map_congr_left fun t _ => GenFormula.toSetMultilin_prodDepth hle t
  | .prod _ fs => by
      simp only [GenFormula.toSetMultilin_prod, SetMultilinFormula.prodDepth_prod,
        GenFormula.prodDepth_prod, List.map_map, Function.comp_def]
      apply congrArg (· + 1)
      apply congrArg listMax
      exact List.map_congr_left fun f _ => GenFormula.toSetMultilin_prodDepth hle f
  termination_by f => sizeOf f
  decreasing_by
    all_goals
      simp_wf
      try have := List.sizeOf_lt_of_mem ‹_›
      try omega

/-- `GenFormula.toSetMultilin` preserves `WellFormed`. -/
theorem GenFormula.toSetMultilin_wellFormed {R : Type} {d : Nat} {b : Fin d → ℤ}
    {w : WordSig d} (hle : ∀ i : Fin d, (b i).natAbs ≤ 2 * (w i).natAbs) :
    ∀ f : GenFormula R b, f.WellFormed → (f.toSetMultilin hle).WellFormed := by
  intro f
  induction f using GenFormula.ind with
  | var i a => intro _; rw [GenFormula.toSetMultilin_var]; exact SetMultilinFormula.wellFormed_var i _
  | sum S ts ih =>
      intro hw
      rw [GenFormula.wellFormed_sum] at hw
      rw [GenFormula.toSetMultilin_sum, SetMultilinFormula.wellFormed_sum]
      intro t ht
      rcases List.mem_map.mp ht with ⟨t0, ht0, rfl⟩
      exact ⟨ih t0 ht0 (hw t0 ht0).1,
        (GenFormula.toSetMultilin_blockSet hle t0).trans (hw t0 ht0).2⟩
  | prod S fs ih =>
      intro hw
      rw [GenFormula.wellFormed_prod] at hw
      rw [GenFormula.toSetMultilin_prod, SetMultilinFormula.wellFormed_prod]
      refine ⟨?_, ?_, ?_⟩
      · intro f' hf'
        rcases List.mem_map.mp hf' with ⟨f0, hf0, rfl⟩
        exact ⟨ih f0 hf0 (hw.1 f0 hf0).1,
          by rw [GenFormula.toSetMultilin_blockSet]; exact (hw.1 f0 hf0).2⟩
      · rw [List.pairwise_map]
        exact List.Pairwise.imp (fun {x y} hdisj => by
          simpa [GenFormula.toSetMultilin_blockSet] using hdisj) hw.2.1
      · rw [← hw.2.2]
        clear ih hw
        induction fs with
        | nil => rfl
        | cons a as iha => simp [iha]

/-- `GenFormula.toSetMultilin` evaluates to `MvPolynomial.rename (genVarLift hle) f.eval`. -/
theorem GenFormula.toSetMultilin_eval {R : Type} [CommSemiring R] {d : Nat} {b : Fin d → ℤ}
    {w : WordSig d} (hle : ∀ i : Fin d, (b i).natAbs ≤ 2 * (w i).natAbs) :
    ∀ f : GenFormula R b,
      (f.toSetMultilin hle).eval = MvPolynomial.rename (genVarLift hle) f.eval := by
  intro f
  induction f using GenFormula.ind with
  | var i a =>
      rw [GenFormula.toSetMultilin_var, SetMultilinFormula.eval_var, GenFormula.eval_var,
        MvPolynomial.rename_X]
      rfl
  | sum S ts ih =>
      simp only [GenFormula.toSetMultilin_sum, SetMultilinFormula.eval_sum, GenFormula.eval_sum,
        map_list_sum, List.map_map, Function.comp_def]
      congr 1
      exact List.map_congr_left fun t ht => ih t ht
  | prod S fs ih =>
      simp only [GenFormula.toSetMultilin_prod, SetMultilinFormula.eval_prod, GenFormula.eval_prod,
        map_list_prod, List.map_map, Function.comp_def]
      congr 1
      exact List.map_congr_left fun g hg => ih g hg

/-- Embedding `GenPosMono b S` into `PosMono w S` when `(b i).natAbs ≤ 2 * (w i).natAbs` and
positive signs agree (`∀ i, 0 < b i → 0 < w i`), padding extra coordinates with `0`. -/
def liftPosMono {d : Nat} {b : Fin d → ℤ} {w : WordSig d} {S : Finset (Fin d)}
    (hle : ∀ i : Fin d, (b i).natAbs ≤ 2 * (w i).natAbs)
    (_hpos : ∀ i : Fin d, 0 < b i → 0 < w i) :
    GenPosMono b S → PosMono w S := fun p i =>
  if hp : i.1 ∈ genPosIndices b S then genBitLift hle i.1 (p ⟨i.1, hp⟩) else ⟨0, by positivity⟩

/-- Embedding `GenNegMono b S` into `NegMono w S` when `(b i).natAbs ≤ 2 * (w i).natAbs` and
negative signs agree (`∀ i, b i < 0 → w i < 0`), padding extra coordinates with `0`. -/
def liftNegMono {d : Nat} {b : Fin d → ℤ} {w : WordSig d} {S : Finset (Fin d)}
    (hle : ∀ i : Fin d, (b i).natAbs ≤ 2 * (w i).natAbs)
    (_hneg : ∀ i : Fin d, b i < 0 → w i < 0) :
    GenNegMono b S → NegMono w S := fun q i =>
  if hn : i.1 ∈ genNegIndices b S then genBitLift hle i.1 (q ⟨i.1, hn⟩) else ⟨0, by positivity⟩

/-- Whenever `IsNonzeroWord w`, `hle : (b i).natAbs ≤ 2 * (w i).natAbs`, and signs agree,
`genImbalPDMatrix F b S f` embeds literally as a submatrix of
`imbalPDMatrix w S (MvPolynomial.rename (genVarLift hle) f)`. -/
theorem genImbalPDMatrix_eq_submatrix_imbalPDMatrix (F : Type) [Field F] {d : Nat}
    {b : Fin d → ℤ} {w : WordSig d} {S : Finset (Fin d)}
    (hw_nz : IsNonzeroWord w)
    (hle : ∀ i : Fin d, (b i).natAbs ≤ 2 * (w i).natAbs)
    (hpos : ∀ i : Fin d, 0 < b i → 0 < w i)
    (hneg : ∀ i : Fin d, b i < 0 → w i < 0)
    (f : MvPolynomial (GenWordVar b) F) :
    genImbalPDMatrix F b S f =
      (imbalPDMatrix w S (MvPolynomial.rename (genVarLift hle) f)).submatrix
        (liftPosMono hle hpos) (liftNegMono hle hneg) := by
  classical
  have hcoeff_rename : ∀ (g : MvPolynomial (GenWordVar b) F) (μ : GenWordVar b →₀ Nat),
      (MvPolynomial.rename (genVarLift hle) g).coeff (μ.mapDomain (genVarLift hle)) =
        g.coeff μ := by
    intro g μ
    induction g using MvPolynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
        rw [map_add]
        change (MvPolynomial.lcoeff F (μ.mapDomain (genVarLift hle)))
          (MvPolynomial.rename (genVarLift hle) p₁ + MvPolynomial.rename (genVarLift hle) p₂) =
          (MvPolynomial.lcoeff F μ) (p₁ + p₂)
        rw [map_add, map_add]
        exact congrArg₂ (· + ·) ih₁ ih₂
    | monomial ν c =>
        simp only [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial]
        have hinj : Function.Injective (Finsupp.mapDomain (genVarLift hle) :
            (GenWordVar b →₀ Nat) → (WordVar w →₀ Nat)) :=
          Finsupp.mapDomain_injective (genVarLift_injective hle)
        by_cases h : ν = μ
        · subst h; simp
        · have hne : ν.mapDomain (genVarLift hle) ≠ μ.mapDomain (genVarLift hle) :=
            fun heq => h (hinj heq)
          rw [ite_eq_right h, ite_eq_right hne]
  ext p q
  simp only [genImbalPDMatrix, Matrix.submatrix_apply, imbalPDMatrix, Matrix.of_apply]
  have hmap_eq : (combineGenMono b S p q).mapDomain (genVarLift hle) =
      combineWordMono w S (liftPosMono hle hpos p) (liftNegMono hle hneg q) := by
    ext ⟨i, a⟩
    have hcoeff_sum : ((combineGenMono b S p q).mapDomain (genVarLift hle)) ⟨i, a⟩ =
        ∑ j ∈ S, (Finsupp.single (genVarLift hle ⟨j,
          if hp : j ∈ genPosIndices b S then p ⟨j, hp⟩
          else if hn : j ∈ genNegIndices b S then q ⟨j, hn⟩
          else ⟨0, by positivity⟩⟩) 1) ⟨i, a⟩ := by
      unfold combineGenMono
      rw [Finsupp.mapDomain_finsetSum, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finsupp.mapDomain_single]
    rw [hcoeff_sum, combineWordMono, Finsupp.add_apply, posMonoExp_apply, negMonoExp_apply]
    have hsig : ∀ i (x y : Fin (4 ^ (w i).natAbs)),
        ((⟨i, x⟩ : WordVar w) = ⟨i, y⟩) ↔ x = y := fun i x y =>
      ⟨fun h => eq_of_heq (Sigma.mk.inj h).2, fun h => h ▸ rfl⟩
    by_cases hiS : i ∈ S
    · rw [Finset.sum_eq_single i]
      · simp only [Finsupp.single_apply]
        by_cases hbp : i ∈ genPosIndices b S
        · have hwp : i ∈ posIndices w S :=
            Finset.mem_filter.mpr ⟨hiS, hpos i (Finset.mem_filter.mp hbp).2⟩
          have hwn : i ∉ negIndices w S := fun hn => by
            have h1 := (Finset.mem_filter.mp hwp).2
            have h2 := (Finset.mem_filter.mp hn).2
            omega
          simp only [hbp, ↓reduceDIte, hwp, hwn, add_zero, genVarLift, liftPosMono, hsig]
        · by_cases hbn : i ∈ genNegIndices b S
          · have hwn : i ∈ negIndices w S :=
              Finset.mem_filter.mpr ⟨hiS, hneg i (Finset.mem_filter.mp hbn).2⟩
            have hwp : i ∉ posIndices w S := fun hp => by
              have h1 := (Finset.mem_filter.mp hp).2
              have h2 := (Finset.mem_filter.mp hwn).2
              omega
            simp only [hbp, hbn, ↓reduceDIte, hwp, hwn, zero_add, genVarLift, liftNegMono, hsig]
          · have hwi_nz := hw_nz i
            rcases lt_or_gt_of_ne hwi_nz with hwn_lt | hwp_gt
            · have hwn : i ∈ negIndices w S := Finset.mem_filter.mpr ⟨hiS, hwn_lt⟩
              have hwp : i ∉ posIndices w S := fun hp => by
                have := (Finset.mem_filter.mp hp).2; omega
              simp only [hbp, hbn, ↓reduceDIte, hwp, hwn, zero_add, genVarLift, liftNegMono,
                genBitLift, hsig]
              rfl
            · have hwp : i ∈ posIndices w S := Finset.mem_filter.mpr ⟨hiS, hwp_gt⟩
              have hwn : i ∉ negIndices w S := fun hn => by
                have := (Finset.mem_filter.mp hn).2; omega
              simp only [hbp, hbn, ↓reduceDIte, hwp, hwn, add_zero, genVarLift, liftPosMono,
                genBitLift, hsig]
              rfl
      · intro j _ hji
        simp only [Finsupp.single_apply, genVarLift]
        rw [ite_eq_right fun h => hji (congrArg Sigma.fst h)]
      · intro hnot; exact absurd hiS hnot
    · have hwp : i ∉ posIndices w S := fun hp => hiS (Finset.mem_filter.mp hp).1
      have hwn : i ∉ negIndices w S := fun hn => hiS (Finset.mem_filter.mp hn).1
      simp only [hwp, hwn, ↓reduceDIte, add_zero]
      refine Finset.sum_eq_zero fun j hj => ?_
      simp only [Finsupp.single_apply, genVarLift]
      rw [ite_eq_right fun h => hiS (by have hj' : j = i := congrArg Sigma.fst h; exact hj' ▸ hj)]
  rw [← hmap_eq, hcoeff_rename]

/-- Rank monotonicity from `genImbalPDMatrix F b S f` to `imbalPDMatrix w S`. -/
theorem genImbalPDMatrix_rank_le_imbalPDMatrix (F : Type) [Field F] {d : Nat}
    {b : Fin d → ℤ} {w : WordSig d} {S : Finset (Fin d)}
    (hw_nz : IsNonzeroWord w)
    (hle : ∀ i : Fin d, (b i).natAbs ≤ 2 * (w i).natAbs)
    (hpos : ∀ i : Fin d, 0 < b i → 0 < w i)
    (hneg : ∀ i : Fin d, b i < 0 → w i < 0)
    (f : MvPolynomial (GenWordVar b) F) :
    (genImbalPDMatrix F b S f).rank ≤
      (imbalPDMatrix w S (MvPolynomial.rename (genVarLift hle) f)).rank := by
  rw [genImbalPDMatrix_eq_submatrix_imbalPDMatrix F hw_nz hle hpos hneg f]
  exact Matrix.rank_submatrix_le _ _ _

/-- Binary equivalence `(Bool ≃ Fin 2)`. -/
def boolEquivFinTwo : Bool ≃ Fin 2 where
  toFun := fun b => if b then ⟨1, by omega⟩ else ⟨0, by omega⟩
  invFun := fun k => decide (k.val = 1)
  left_inv := fun b => by cases b <;> rfl
  right_inv := fun k => by fin_cases k <;> rfl

/-- Bit-vector equivalence `(Fin m → Bool) ≃ Fin (2 ^ m)` constructed recursively via `Fin.snoc`
and `finProdFinEquiv`. -/
def bitsEquivFin : ∀ m : Nat, (Fin m → Bool) ≃ Fin (2 ^ m)
  | 0 =>
      { toFun := fun _ => ⟨0, by simp⟩
        invFun := fun _ i => i.elim0
        left_inv := fun f => funext fun i => i.elim0
        right_inv := fun k => by fin_cases k; rfl }
  | m + 1 =>
      let split : (Fin (m + 1) → Bool) ≃ (Fin m → Bool) × Bool :=
        { toFun := fun f => (Fin.init f, f (Fin.last m))
          invFun := fun gb => Fin.snoc gb.1 gb.2
          left_inv := fun f => Fin.snoc_init_self f
          right_inv := fun ⟨g, b⟩ => by
            ext x
            · simp
            · simp }
      (split.trans (Equiv.prodCongr (bitsEquivFin m) boolEquivFinTwo)).trans
        (finProdFinEquiv.trans (finCongr (by ring)))

/-- Global bit-coordinate type `AllBit b := (i : Fin d) × Fin (b i).natAbs`. -/
abbrev AllBit {d : Nat} (b : Fin d → ℤ) : Type :=
  (i : Fin d) × Fin (b i).natAbs

/-- All bit coordinates belonging to variable blocks in `S`. -/
def bitSet {d : Nat} (b : Fin d → ℤ) (S : Finset (Fin d)) : Finset (AllBit b) :=
  Finset.univ.filter fun p => p.1 ∈ S

/-- Positive bit coordinates belonging to blocks in `S`. -/
def posBitSet {d : Nat} (b : Fin d → ℤ) (S : Finset (Fin d)) : Finset (AllBit b) :=
  Finset.univ.filter fun p => p.1 ∈ S ∧ 0 < b p.1

/-- Negative bit coordinates belonging to blocks in `S`. -/
def negBitSet {d : Nat} (b : Fin d → ℤ) (S : Finset (Fin d)) : Finset (AllBit b) :=
  Finset.univ.filter fun p => p.1 ∈ S ∧ b p.1 < 0

/-- `posBitSet` and `negBitSet` are disjoint. -/
theorem disjoint_posBitSet_negBitSet {d : Nat} (b : Fin d → ℤ) (S : Finset (Fin d)) :
    Disjoint (posBitSet b S) (negBitSet b S) :=
  Finset.disjoint_left.mpr fun p h1 h2 => by
    have hp := (Finset.mem_filter.mp h1).2.2
    have hn := (Finset.mem_filter.mp h2).2.2
    omega

/-- Every bit coordinate has nonzero weight `b p.1 ≠ 0`, so `bitSet = posBitSet ∪ negBitSet`. -/
theorem bitSet_eq_pos_union_neg {d : Nat} (b : Fin d → ℤ) (S : Finset (Fin d)) :
    bitSet b S = posBitSet b S ∪ negBitSet b S := by
  ext p
  simp only [bitSet, posBitSet, negBitSet, Finset.mem_union, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · intro hp
    have hnz : b p.1 ≠ 0 := fun h0 => by
      have hnat : (b p.1).natAbs = 0 := by rw [h0]; rfl
      have hlt := p.2.isLt
      omega
    rcases lt_or_gt_of_ne hnz with hlt | hgt
    · exact Or.inr ⟨hp, hlt⟩
    · exact Or.inl ⟨hp, hgt⟩
  · rintro (h | h) <;> exact h.1

/-- `posBitSet b S` has cardinality `genPosBits b S`. -/
theorem card_posBitSet {d : Nat} (b : Fin d → ℤ) (S : Finset (Fin d)) :
    (posBitSet b S).card = genPosBits b S := by
  classical
  unfold posBitSet genPosBits genPosIndices
  let e : ↥(Finset.univ.filter fun p : AllBit b => p.1 ∈ S ∧ 0 < b p.1) ≃
      (Σ i : ↥(S.filter fun i => 0 < b i), Fin (b i.1).natAbs) :=
    { toFun := fun ⟨⟨i, j⟩, h⟩ => ⟨⟨i, Finset.mem_filter.mpr (Finset.mem_filter.mp h).2⟩, j⟩
      invFun := fun ⟨⟨i, hi⟩, j⟩ => ⟨⟨i, j⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mp hi⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_sigma]
  simpa using Finset.sum_coe_sort (S.filter fun i => 0 < b i) (fun i => (b i).natAbs)

/-- `negBitSet b S` has cardinality `genNegBits b S`. -/
theorem card_negBitSet {d : Nat} (b : Fin d → ℤ) (S : Finset (Fin d)) :
    (negBitSet b S).card = genNegBits b S := by
  classical
  unfold negBitSet genNegBits genNegIndices
  let e : ↥(Finset.univ.filter fun p : AllBit b => p.1 ∈ S ∧ b p.1 < 0) ≃
      (Σ i : ↥(S.filter fun i => b i < 0), Fin (b i.1).natAbs) :=
    { toFun := fun ⟨⟨i, j⟩, h⟩ => ⟨⟨i, Finset.mem_filter.mpr (Finset.mem_filter.mp h).2⟩, j⟩
      invFun := fun ⟨⟨i, hi⟩, j⟩ => ⟨⟨i, j⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mp hi⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_sigma]
  simpa using Finset.sum_coe_sort (S.filter fun i => b i < 0) (fun i => (b i).natAbs)

/-- Bit assignment on `bitSet b S`. -/
abbrev AssignOn {d : Nat} (b : Fin d → ℤ) (S : Finset (Fin d)) : Type :=
  ↥(bitSet b S) → Bool

/-- Extend `a : AssignOn b S` to all of `AllBit b` by `false` outside `bitSet b S`. -/
def assignExt {d : Nat} {b : Fin d → ℤ} {S : Finset (Fin d)} (a : AssignOn b S) :
    AllBit b → Bool := fun p =>
  if h : p ∈ bitSet b S then a ⟨p, h⟩ else false

/-- Monomial in `MvPolynomial (GenWordVar b) R` associated to `g : AllBit b → Bool` on `S`. -/
noncomputable def bitsToMonom (R : Type) [CommSemiring R] {d : Nat} (b : Fin d → ℤ)
    (S : Finset (Fin d)) (g : AllBit b → Bool) : MvPolynomial (GenWordVar b) R :=
  ∏ i ∈ S, MvPolynomial.X (⟨i, bitsEquivFin (b i).natAbs (fun j => g ⟨i, j⟩)⟩ : GenWordVar b)

/-- `bitsToMonom` depends only on the values of `g` on `bitSet b S`. -/
theorem bitsToMonom_congr (R : Type) [CommSemiring R] {d : Nat} (b : Fin d → ℤ)
    (S : Finset (Fin d)) {g₁ g₂ : AllBit b → Bool}
    (hg : ∀ p ∈ bitSet b S, g₁ p = g₂ p) :
    bitsToMonom R b S g₁ = bitsToMonom R b S g₂ := by
  refine Finset.prod_congr rfl fun i hi => ?_
  have hfn : (fun j : Fin (b i).natAbs => g₁ ⟨i, j⟩) = fun j => g₂ ⟨i, j⟩ := by
    ext j
    exact hg ⟨i, j⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  rw [hfn]

/-- `bitsToMonom` splits multiplicatively over disjoint unions `S₁ ∪ S₂`. -/
theorem bitsToMonom_union (R : Type) [CommSemiring R] {d : Nat} (b : Fin d → ℤ)
    {S₁ S₂ : Finset (Fin d)} (h : Disjoint S₁ S₂) (g : AllBit b → Bool) :
    bitsToMonom R b (S₁ ∪ S₂) g = bitsToMonom R b S₁ g * bitsToMonom R b S₂ g :=
  Finset.prod_union h

/-- `bitsToMonom` splits over any finite disjoint `biUnion` partition. -/
theorem bitsToMonom_biUnion (R : Type) [CommSemiring R] {d : Nat} {ι : Type} [DecidableEq ι]
    (b : Fin d → ℤ) (s : Finset ι) (f : ι → Finset (Fin d))
    (hdisj : (s : Set ι).PairwiseDisjoint f) (g : AllBit b → Bool) :
    bitsToMonom R b (s.biUnion f) g = ∏ k ∈ s, bitsToMonom R b (f k) g :=
  Finset.prod_biUnion hdisj

/-- Valid `Claim 15` matching data `(Jpos, Jneg, π, πInv)` on subset `S`. -/
structure ValidMatch {d : Nat} (b : Fin d → ℤ) (S : Finset (Fin d)) where
  jPos : Finset (AllBit b)
  jNeg : Finset (AllBit b)
  π : AllBit b → AllBit b
  πInv : AllBit b → AllBit b
  jPos_sub : jPos ⊆ posBitSet b S
  jNeg_sub : jNeg ⊆ negBitSet b S
  map_pos : ∀ x ∈ jPos, π x ∈ jNeg ∧ πInv (π x) = x
  map_neg : ∀ y ∈ jNeg, πInv y ∈ jPos ∧ π (πInv y) = y
  saturate_pos : genNegBits b S ≤ genPosBits b S → jNeg = negBitSet b S
  saturate_neg : genPosBits b S ≤ genNegBits b S → jPos = posBitSet b S

/-- Bijective card equality `jPos.card = jNeg.card` for every `ValidMatch`. -/
theorem ValidMatch.card_eq {d : Nat} {b : Fin d → ℤ} {S : Finset (Fin d)} (M : ValidMatch b S) :
    M.jPos.card = M.jNeg.card :=
  Finset.card_bij (fun x _ => M.π x) (fun x hx => (M.map_pos x hx).1)
    (fun x₁ hx₁ x₂ hx₂ heq => by
      have h1 := (M.map_pos x₁ hx₁).2
      have h2 := (M.map_pos x₂ hx₂).2
      rw [← h1, ← h2, heq])
    (fun y hy => ⟨M.πInv y, (M.map_neg y hy).1, (M.map_neg y hy).2⟩)

/-- Matching predicate for `g : AllBit b → Bool` relative to `M : ValidMatch b S` and `τ`. -/
def MatchCond {d : Nat} {b : Fin d → ℤ} {S : Finset (Fin d)} (M : ValidMatch b S)
    (τ : AllBit b → Bool) (g : AllBit b → Bool) : Prop :=
  (∀ x ∈ M.jPos, g x = g (M.π x)) ∧
  (if genNegBits b S ≤ genPosBits b S then
      ∀ x ∈ posBitSet b S \ M.jPos, g x = τ x
    else
      ∀ y ∈ negBitSet b S \ M.jNeg, g y = τ y)

/-- `Claim 15` target polynomial `P(S, M, τ)` summing `bitsToMonom` over all `a : AssignOn b S`
satisfying `MatchCond M τ (assignExt a)`. -/
noncomputable def matchPoly (R : Type) [CommSemiring R] {d : Nat} (b : Fin d → ℤ)
    (S : Finset (Fin d)) (M : ValidMatch b S) (τ : AllBit b → Bool) :
    MvPolynomial (GenWordVar b) R :=
  open Classical in
  ∑ a : AssignOn b S,
    if MatchCond M τ (assignExt a) then bitsToMonom R b S (assignExt a) else 0

/-- Convert `(p, q) : GenPosMono b S × GenNegMono b S` into `AssignOn b S`. -/
def pairToAssign {d : Nat} {b : Fin d → ℤ} {S : Finset (Fin d)}
    (pq : GenPosMono b S × GenNegMono b S) : AssignOn b S := fun ⟨u, hu⟩ =>
  if hp : u ∈ posBitSet b S then
    let hi : u.1 ∈ genPosIndices b S :=
      Finset.mem_filter.mpr (Finset.mem_filter.mp hp).2
    (bitsEquivFin (b u.1).natAbs).symm (pq.1 ⟨u.1, hi⟩) u.2
  else
    let hi : u.1 ∈ genNegIndices b S := by
      have hsub := bitSet_eq_pos_union_neg b S
      rw [hsub, Finset.mem_union] at hu
      rcases hu with h1 | h2
      · exact absurd h1 hp
      · exact Finset.mem_filter.mpr (Finset.mem_filter.mp h2).2
    (bitsEquivFin (b u.1).natAbs).symm (pq.2 ⟨u.1, hi⟩) u.2

/-- Convert `a : AssignOn b S` back into `GenPosMono b S × GenNegMono b S`. -/
def assignToPair {d : Nat} {b : Fin d → ℤ} {S : Finset (Fin d)}
    (a : AssignOn b S) : GenPosMono b S × GenNegMono b S :=
  (fun i => bitsEquivFin (b i.1).natAbs fun j =>
     assignExt a ⟨i.1, j⟩,
   fun i => bitsEquivFin (b i.1).natAbs fun j =>
     assignExt a ⟨i.1, j⟩)

/-- `pairToAssign` and `assignToPair` form an exact equivalence `GenPosMono × GenNegMono ≃ AssignOn`. -/
def pairEquivAssign {d : Nat} (b : Fin d → ℤ) (S : Finset (Fin d)) :
    (GenPosMono b S × GenNegMono b S) ≃ AssignOn b S where
  toFun := pairToAssign
  invFun := assignToPair
  left_inv := fun ⟨p, q⟩ => by
    ext i
    · simp only [assignToPair]
      have harg : (fun j => assignExt (pairToAssign (p, q)) ⟨i.1, j⟩) =
          (bitsEquivFin (b i.1).natAbs).symm (p i) := by
        ext j
        have hiS := (Finset.mem_filter.mp i.2).1
        have hip := (Finset.mem_filter.mp i.2).2
        have hmem_bit : (⟨i.1, j⟩ : AllBit b) ∈ bitSet b S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiS⟩
        have hmem_pos : (⟨i.1, j⟩ : AllBit b) ∈ posBitSet b S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiS, hip⟩
        simp [assignExt, hmem_bit, pairToAssign, hmem_pos]
      simp [harg]
    · simp only [assignToPair]
      have harg : (fun j => assignExt (pairToAssign (p, q)) ⟨i.1, j⟩) =
          (bitsEquivFin (b i.1).natAbs).symm (q i) := by
        ext j
        have hiS := (Finset.mem_filter.mp i.2).1
        have hin := (Finset.mem_filter.mp i.2).2
        have hmem_bit : (⟨i.1, j⟩ : AllBit b) ∈ bitSet b S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiS⟩
        have hnot_pos : (⟨i.1, j⟩ : AllBit b) ∉ posBitSet b S := fun hp => by
          have hpos : 0 < b i.1 := (Finset.mem_filter.mp hp).2.2
          omega
        simp [assignExt, hmem_bit, pairToAssign, hnot_pos]
      simp [harg]
  right_inv := fun a => by
    ext ⟨u, hu⟩
    dsimp only [pairToAssign, assignToPair]
    by_cases hp : u ∈ posBitSet b S
    · simp only [hp, ↓reduceDIte, Equiv.symm_apply_apply]
      have hmem : (⟨u.1, u.2⟩ : AllBit b) ∈ bitSet b S := hu
      simp [assignExt, hmem]
    · simp only [hp, ↓reduceDIte, Equiv.symm_apply_apply]
      have hmem : (⟨u.1, u.2⟩ : AllBit b) ∈ bitSet b S := hu
      simp [assignExt, hmem]

/-- `bitsToMonom F b S (assignExt (pairToAssign (p, q)))` is literally the single monomial
`MvPolynomial.monomial (combineGenMono b S p q) 1`. -/
theorem bitsToMonom_pairToAssign (R : Type) [CommSemiring R] {d : Nat} (b : Fin d → ℤ)
    (S : Finset (Fin d)) (p : GenPosMono b S) (q : GenNegMono b S) :
    bitsToMonom R b S (assignExt (pairToAssign (p, q))) =
      MvPolynomial.monomial (combineGenMono b S p q) 1 := by
  classical
  have hprod_eq : ∀ s : Finset (Fin d), ∀ f : Fin d → GenWordVar b,
      (∏ i ∈ s, MvPolynomial.X (R := R) (f i)) =
        MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (f i) 1) 1 := fun s f => by
    induction s using Finset.induction_on with
    | empty => simp [MvPolynomial.monomial_zero']
    | insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
        rw [show (MvPolynomial.X (R := R) (f a)) =
          MvPolynomial.monomial (Finsupp.single (f a) 1) 1 from rfl,
          MvPolynomial.monomial_mul_monomial, one_mul]
  unfold bitsToMonom combineGenMono
  rw [hprod_eq S _]
  refine congr_arg (fun μ => MvPolynomial.monomial μ (1 : R)) ?_
  refine Finset.sum_congr rfl fun i hi => ?_
  congr 1
  refine Sigma.ext rfl (heq_of_eq ?_)
  by_cases hp : i ∈ genPosIndices b S
  · simp only [hp, ↓reduceDIte]
    have harg : (fun j : Fin (b i).natAbs =>
        assignExt (pairToAssign (p, q)) ⟨i, j⟩) =
        (bitsEquivFin (b i).natAbs).symm (p ⟨i, hp⟩) := by
      ext j
      have hpos : (⟨i, j⟩ : AllBit b) ∈ posBitSet b S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, (Finset.mem_filter.mp hp).2⟩
      simp [assignExt, bitSet, hi, pairToAssign, hpos]
    simp [harg]
  · by_cases hn : i ∈ genNegIndices b S
    · simp only [hp, hn, ↓reduceDIte]
      have harg : (fun j : Fin (b i).natAbs =>
          assignExt (pairToAssign (p, q)) ⟨i, j⟩) =
          (bitsEquivFin (b i).natAbs).symm (q ⟨i, hn⟩) := by
        ext j
        have hnp : (⟨i, j⟩ : AllBit b) ∉ posBitSet b S := fun h => by
          have hpos : 0 < b i := (Finset.mem_filter.mp h).2.2
          exact hp (Finset.mem_filter.mpr ⟨hi, hpos⟩)
        simp [assignExt, bitSet, hi, pairToAssign, hnp]
      simp [harg]
    · simp only [hp, hn, ↓reduceDIte]
      have hbi0 : b i = 0 := by
        have hnp : ¬ (0 < b i) := fun h => hp (Finset.mem_filter.mpr ⟨hi, h⟩)
        have hnn : ¬ (b i < 0) := fun h => hn (Finset.mem_filter.mpr ⟨hi, h⟩)
        omega
      apply Fin.ext
      have h1 : ((bitsEquivFin (b i).natAbs) fun j =>
          assignExt (pairToAssign (p, q)) ⟨i, j⟩).val < 1 := by
        simpa [hbi0] using ((bitsEquivFin (b i).natAbs) fun j =>
          assignExt (pairToAssign (p, q)) ⟨i, j⟩).isLt
      change ((bitsEquivFin (b i).natAbs) fun j =>
          assignExt (pairToAssign (p, q)) ⟨i, j⟩).val = 0
      omega

private theorem pairToAssign_pos_only {d : Nat} (b : Fin d → ℤ) (S : Finset (Fin d))
    (p : GenPosMono b S) (q₁ q₂ : GenNegMono b S) {u : AllBit b} (hp : u ∈ posBitSet b S) :
    assignExt (pairToAssign (p, q₁)) u = assignExt (pairToAssign (p, q₂)) u := by
  have hu : u ∈ bitSet b S := by
    rw [bitSet_eq_pos_union_neg]; exact Finset.mem_union_left _ hp
  simp [assignExt, hu, pairToAssign, hp]

private theorem pairToAssign_neg_only {d : Nat} (b : Fin d → ℤ) (S : Finset (Fin d))
    (p₁ p₂ : GenPosMono b S) (q : GenNegMono b S) {u : AllBit b} (hn : u ∈ negBitSet b S) :
    assignExt (pairToAssign (p₁, q)) u = assignExt (pairToAssign (p₂, q)) u := by
  have hu : u ∈ bitSet b S := by
    rw [bitSet_eq_pos_union_neg]; exact Finset.mem_union_right _ hn
  have hnp : u ∉ posBitSet b S :=
    Finset.disjoint_right.mp (disjoint_posBitSet_negBitSet b S) hn
  simp [assignExt, hu, pairToAssign, hnp]

private theorem assignExt_eq_of_pos_neg {d : Nat} (b : Fin d → ℤ) (S : Finset (Fin d))
    {a₁ a₂ : AssignOn b S}
    (hpos : ∀ u ∈ posBitSet b S, assignExt a₁ u = assignExt a₂ u)
    (hneg : ∀ v ∈ negBitSet b S, assignExt a₁ v = assignExt a₂ v) :
    a₁ = a₂ := by
  ext ⟨u, hu⟩
  have hu' : u ∈ posBitSet b S ∪ negBitSet b S := bitSet_eq_pos_union_neg b S ▸ hu
  have h1 : a₁ ⟨u, hu⟩ = assignExt a₁ u := by simp [assignExt, hu]
  have h2 : a₂ ⟨u, hu⟩ = assignExt a₂ u := by simp [assignExt, hu]
  rw [h1, h2]
  rcases Finset.mem_union.mp hu' with hp | hn
  · exact hpos u hp
  · exact hneg u hn

/-- **`Claim 15` Submatrix Full-Rank Theorem:**
For any field `F`, subset `S`, `M : ValidMatch b S`, and `τ : AllBit b → Bool`,
`genImbalPDMatrix F b S (matchPoly F b S M τ)` has exact full rank
`min (2 ^ genPosBits b S) (2 ^ genNegBits b S)` via an explicit identity submatrix. -/
theorem matchPoly_genImbalPDMatrix_rank (F : Type) [Field F] {d : Nat} (b : Fin d → ℤ)
    (S : Finset (Fin d)) (M : ValidMatch b S) (τ : AllBit b → Bool) :
    (genImbalPDMatrix F b S (matchPoly F b S M τ)).rank =
      min (2 ^ genPosBits b S) (2 ^ genNegBits b S) := by
  classical
  have hrow_ub : (genImbalPDMatrix F b S (matchPoly F b S M τ)).rank ≤ 2 ^ genPosBits b S := by
    calc (genImbalPDMatrix F b S _).rank ≤ Fintype.card (GenPosMono b S) :=
          matrix_rank_le_card_height _
      _ = 2 ^ genPosBits b S := card_genPosMono b S
  have hcol_ub : (genImbalPDMatrix F b S (matchPoly F b S M τ)).rank ≤ 2 ^ genNegBits b S := by
    calc (genImbalPDMatrix F b S _).rank ≤ Fintype.card (GenNegMono b S) :=
          Matrix.rank_le_card_width _
      _ = 2 ^ genNegBits b S := card_genNegMono b S
  have hcoeff_matchPoly : ∀ (p : GenPosMono b S) (q : GenNegMono b S),
      (matchPoly F b S M τ).coeff (combineGenMono b S p q) =
        if MatchCond M τ (assignExt (pairToAssign (p, q))) then 1 else 0 := by
    intro p q
    unfold matchPoly
    rw [MvPolynomial.coeff_sum]
    have hsingle : ∀ a : AssignOn b S,
        (if MatchCond M τ (assignExt a) then bitsToMonom F b S (assignExt a) else 0).coeff
          (combineGenMono b S p q) =
          if a = pairToAssign (p, q) then
            (if MatchCond M τ (assignExt (pairToAssign (p, q))) then 1 else 0)
          else 0 := by
      intro a
      obtain ⟨⟨p', q'⟩, rfl⟩ := (pairEquivAssign b S).surjective a
      have ha_coe : (pairEquivAssign b S) (p', q') = pairToAssign (p', q') := rfl
      rw [ha_coe]
      by_cases hpq : (p', q') = (p, q)
      · have hpq_a : pairToAssign (p', q') = pairToAssign (p, q) := congrArg pairToAssign hpq
        rw [hpq_a, ite_eq_left rfl]
        by_cases hm : MatchCond M τ (assignExt (pairToAssign (p, q)))
        · rw [ite_eq_left hm, ite_eq_left hm, bitsToMonom_pairToAssign,
            MvPolynomial.coeff_monomial, ite_eq_left rfl]
        · rw [ite_eq_right hm, ite_eq_right hm]; simp
      · have ha_ne : pairToAssign (p', q') ≠ pairToAssign (p, q) :=
          fun h => hpq ((pairEquivAssign b S).injective h)
        have hm_ne : combineGenMono b S p' q' ≠ combineGenMono b S p q :=
          fun h => hpq (combineGenMono_injective b S h)
        rw [ite_eq_right ha_ne]
        by_cases hm : MatchCond M τ (assignExt (pairToAssign (p', q')))
        · rw [ite_eq_left hm, bitsToMonom_pairToAssign, MvPolynomial.coeff_monomial,
            ite_eq_right hm_ne]
        · rw [ite_eq_right hm]; rfl
    simp_rw [hsingle]
    rw [Finset.sum_eq_single (pairToAssign (p, q))]
    · exact ite_eq_left rfl
    · intro a _ ha; exact ite_eq_right ha
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  by_cases hpn : genNegBits b S ≤ genPosBits b S
  · rw [min_eq_right (Nat.pow_le_pow_right (by omega) hpn)]
    have hsat := M.saturate_pos hpn
    let qZeroPos : GenPosMono b S := fun _ => ⟨0, by positivity⟩
    let matchedAssign : GenNegMono b S → AssignOn b S := fun q ⟨u, _⟩ =>
      if u ∈ posBitSet b S then
        if u ∈ M.jPos then
          assignExt (pairToAssign (qZeroPos, q)) (M.π u)
        else τ u
      else
        assignExt (pairToAssign (qZeroPos, q)) u
    let matchedPos : GenNegMono b S → GenPosMono b S := fun q =>
      ((pairEquivAssign b S).symm (matchedAssign q)).1
    have h_mp_eq : ∀ q : GenNegMono b S,
        pairToAssign (matchedPos q, q) = matchedAssign q := fun q => by
      refine assignExt_eq_of_pos_neg b S (fun u hu => ?_) (fun v hv => ?_)
      · let pq := (pairEquivAssign b S).symm (matchedAssign q)
        have hpq_r : pairToAssign pq = matchedAssign q := (pairEquivAssign b S).apply_symm_apply _
        rw [pairToAssign_pos_only b S pq.1 q pq.2 hu, hpq_r]
      · have hv_bit : v ∈ bitSet b S := by
          rw [bitSet_eq_pos_union_neg]; exact Finset.mem_union_right _ hv
        have hv_np : v ∉ posBitSet b S :=
          Finset.disjoint_right.mp (disjoint_posBitSet_negBitSet b S) hv
        rw [pairToAssign_neg_only b S (matchedPos q) qZeroPos q hv]
        simp [assignExt, hv_bit, matchedAssign, hv_np]
    have h_inj_mp : Function.Injective matchedPos := by
      intro q₁ q₂ heq
      have h_pair_eq : pairToAssign (qZeroPos, q₁) = pairToAssign (qZeroPos, q₂) := by
        refine assignExt_eq_of_pos_neg b S (fun u hu =>
            pairToAssign_pos_only b S qZeroPos q₁ q₂ hu) (fun v hv => ?_)
        have hv' : v ∈ M.jNeg := hsat ▸ hv
        obtain ⟨hx_jp, hx_pi⟩ := M.map_neg v hv'
        have hx_pos := M.jPos_sub hx_jp
        have hx_bit : M.πInv v ∈ bitSet b S := by
          rw [bitSet_eq_pos_union_neg]; exact Finset.mem_union_left _ hx_pos
        have h1 := pairToAssign_pos_only b S (matchedPos q₁) q₁ q₂ hx_pos
        have h2 : assignExt (pairToAssign (matchedPos q₁, q₂)) (M.πInv v) =
            assignExt (pairToAssign (matchedPos q₂, q₂)) (M.πInv v) := by rw [heq]
        have heq_a := h1.trans h2
        rw [h_mp_eq q₁, h_mp_eq q₂] at heq_a
        simp [assignExt, hx_bit, matchedAssign, hx_pos, hx_jp, hx_pi] at heq_a
        exact heq_a
      exact congrArg Prod.snd ((pairEquivAssign b S).injective h_pair_eq)
    have hmatch_iff : ∀ p : GenPosMono b S, ∀ q : GenNegMono b S,
        MatchCond M τ (assignExt (pairToAssign (p, q))) ↔ p = matchedPos q := by
      intro p q
      constructor
      · intro ⟨hπ, hτ⟩
        rw [ite_eq_left hpn] at hτ
        have hass_eq : pairToAssign (p, q) = matchedAssign q := by
          refine assignExt_eq_of_pos_neg b S (fun u hu => ?_) (fun v hv => ?_)
          · have hu_bit : u ∈ bitSet b S := by
              rw [bitSet_eq_pos_union_neg]; exact Finset.mem_union_left _ hu
            simp only [assignExt, hu_bit, ↓reduceDIte, matchedAssign, ite_eq_left hu]
            by_cases hx : u ∈ M.jPos
            · rw [ite_eq_left hx]
              have hpi := hπ u hx
              have hneg := pairToAssign_neg_only b S p qZeroPos q (M.jNeg_sub (M.map_pos u hx).1)
              have hpi_bit : M.π u ∈ bitSet b S := by
                rw [bitSet_eq_pos_union_neg]
                exact Finset.mem_union_right _ (M.jNeg_sub (M.map_pos u hx).1)
              have hfin := hpi.trans hneg
              simpa [assignExt, hu_bit, hpi_bit] using hfin
            · rw [ite_eq_right hx]
              have htu := hτ u (Finset.mem_sdiff.mpr ⟨hu, hx⟩)
              simpa [assignExt, hu_bit] using htu
          · have hv_bit : v ∈ bitSet b S := by
              rw [bitSet_eq_pos_union_neg]; exact Finset.mem_union_right _ hv
            have hv_np : v ∉ posBitSet b S :=
              Finset.disjoint_right.mp (disjoint_posBitSet_negBitSet b S) hv
            have hno := pairToAssign_neg_only b S p qZeroPos q hv
            simpa [assignExt, hv_bit, matchedAssign, hv_np] using hno
        rw [← h_mp_eq q] at hass_eq
        exact congrArg Prod.fst ((pairEquivAssign b S).injective hass_eq)
      · rintro rfl
        rw [h_mp_eq q]
        refine ⟨fun x hx => ?_, ?_⟩
        · have hx_pos := M.jPos_sub hx
          have hx_bit : x ∈ bitSet b S := by
            rw [bitSet_eq_pos_union_neg]; exact Finset.mem_union_left _ hx_pos
          have hπ_neg := M.jNeg_sub (M.map_pos x hx).1
          have hπ_bit : M.π x ∈ bitSet b S := by
            rw [bitSet_eq_pos_union_neg]; exact Finset.mem_union_right _ hπ_neg
          have hπ_np : M.π x ∉ posBitSet b S :=
            Finset.disjoint_right.mp (disjoint_posBitSet_negBitSet b S) hπ_neg
          simp [assignExt, hx_bit, hπ_bit, matchedAssign, hx_pos, hx, hπ_np]
        · rw [ite_eq_left hpn]
          intro x hx
          have hx_pos := (Finset.mem_sdiff.mp hx).1
          have hx_not := (Finset.mem_sdiff.mp hx).2
          have hx_bit : x ∈ bitSet b S := by
            rw [bitSet_eq_pos_union_neg]; exact Finset.mem_union_left _ hx_pos
          simp [assignExt, hx_bit, matchedAssign, hx_pos, hx_not]
    have hsub : (genImbalPDMatrix F b S (matchPoly F b S M τ)).submatrix matchedPos id =
        (1 : Matrix (GenNegMono b S) (GenNegMono b S) F) := by
      ext q₁ q₂
      simp only [genImbalPDMatrix, Matrix.submatrix_apply, Matrix.of_apply, id_eq, Matrix.one_apply]
      rw [hcoeff_matchPoly, hmatch_iff]
      by_cases hq : q₁ = q₂
      · subst hq; simp
      · have hm : matchedPos q₁ ≠ matchedPos q₂ := fun h => hq (h_inj_mp h)
        simp [hq, hm]
    have hlb : 2 ^ genNegBits b S ≤ (genImbalPDMatrix F b S (matchPoly F b S M τ)).rank := by
      calc 2 ^ genNegBits b S = Fintype.card (GenNegMono b S) := (card_genNegMono b S).symm
        _ = (1 : Matrix (GenNegMono b S) (GenNegMono b S) F).rank := Matrix.rank_one.symm
        _ = ((genImbalPDMatrix F b S (matchPoly F b S M τ)).submatrix matchedPos id).rank := by
            rw [hsub]
        _ ≤ (genImbalPDMatrix F b S (matchPoly F b S M τ)).rank := Matrix.rank_submatrix_le _ _ _
    exact le_antisymm hcol_ub hlb
  · have hnp : genPosBits b S ≤ genNegBits b S := by omega
    rw [min_eq_left (Nat.pow_le_pow_right (by omega) hnp)]
    have hsat := M.saturate_neg hnp
    let pZeroNeg : GenNegMono b S := fun _ => ⟨0, by positivity⟩
    let matchedAssign : GenPosMono b S → AssignOn b S := fun p ⟨u, _⟩ =>
      if u ∈ posBitSet b S then
        assignExt (pairToAssign (p, pZeroNeg)) u
      else if u ∈ M.jNeg then
        assignExt (pairToAssign (p, pZeroNeg)) (M.πInv u)
      else τ u
    let matchedNeg : GenPosMono b S → GenNegMono b S := fun p =>
      ((pairEquivAssign b S).symm (matchedAssign p)).2
    have h_mn_eq : ∀ p : GenPosMono b S,
        pairToAssign (p, matchedNeg p) = matchedAssign p := fun p => by
      refine assignExt_eq_of_pos_neg b S (fun u hu => ?_) (fun v hv => ?_)
      · have hu_bit : u ∈ bitSet b S := by
          rw [bitSet_eq_pos_union_neg]; exact Finset.mem_union_left _ hu
        rw [pairToAssign_pos_only b S p (matchedNeg p) pZeroNeg hu]
        simp [assignExt, hu_bit, matchedAssign, hu]
      · let pq := (pairEquivAssign b S).symm (matchedAssign p)
        have hpq_r : pairToAssign pq = matchedAssign p := (pairEquivAssign b S).apply_symm_apply _
        rw [pairToAssign_neg_only b S p pq.1 (matchedNeg p) hv, hpq_r]
    have h_inj_mn : Function.Injective matchedNeg := by
      intro p₁ p₂ heq
      have h_pair_eq : pairToAssign (p₁, pZeroNeg) = pairToAssign (p₂, pZeroNeg) := by
        refine assignExt_eq_of_pos_neg b S (fun u hu => ?_) (fun v hv =>
            pairToAssign_neg_only b S p₁ p₂ pZeroNeg hv)
        have hu' : u ∈ M.jPos := hsat ▸ hu
        obtain ⟨hy_jn, hy_pi⟩ := M.map_pos u hu'
        have hy_neg := M.jNeg_sub hy_jn
        have hy_bit : M.π u ∈ bitSet b S := by
          rw [bitSet_eq_pos_union_neg]; exact Finset.mem_union_right _ hy_neg
        have hy_np : M.π u ∉ posBitSet b S :=
          Finset.disjoint_right.mp (disjoint_posBitSet_negBitSet b S) hy_neg
        have h1 := pairToAssign_neg_only b S p₁ p₂ (matchedNeg p₁) hy_neg
        have h2 : assignExt (pairToAssign (p₂, matchedNeg p₁)) (M.π u) =
            assignExt (pairToAssign (p₂, matchedNeg p₂)) (M.π u) := by rw [heq]
        have heq_a := h1.trans h2
        rw [h_mn_eq p₁, h_mn_eq p₂] at heq_a
        simp [assignExt, hy_bit, matchedAssign, hy_np, hy_jn, hy_pi] at heq_a
        exact heq_a
      exact congrArg Prod.fst ((pairEquivAssign b S).injective h_pair_eq)
    have hmatch_iff : ∀ p : GenPosMono b S, ∀ q : GenNegMono b S,
        MatchCond M τ (assignExt (pairToAssign (p, q))) ↔ q = matchedNeg p := by
      intro p q
      constructor
      · intro ⟨hπ, hτ⟩
        rw [ite_eq_right hpn] at hτ
        have hass_eq : pairToAssign (p, q) = matchedAssign p := by
          refine assignExt_eq_of_pos_neg b S (fun u hu => ?_) (fun v hv => ?_)
          · have hu_bit : u ∈ bitSet b S := by
              rw [bitSet_eq_pos_union_neg]; exact Finset.mem_union_left _ hu
            have hpo := pairToAssign_pos_only b S p q pZeroNeg hu
            simpa [assignExt, hu_bit, matchedAssign, hu] using hpo
          · have hv_bit : v ∈ bitSet b S := by
              rw [bitSet_eq_pos_union_neg]; exact Finset.mem_union_right _ hv
            have hv_np : v ∉ posBitSet b S :=
              Finset.disjoint_right.mp (disjoint_posBitSet_negBitSet b S) hv
            simp only [assignExt, hv_bit, ↓reduceDIte, matchedAssign, ite_eq_right hv_np]
            by_cases hy : v ∈ M.jNeg
            · rw [ite_eq_left hy]
              have hx_jn := (M.map_neg v hy).1
              have hx_pos := M.jPos_sub hx_jn
              have hx_bit : M.πInv v ∈ bitSet b S := by
                rw [bitSet_eq_pos_union_neg]; exact Finset.mem_union_left _ hx_pos
              have hp1 := hπ (M.πInv v) hx_jn
              rw [(M.map_neg v hy).2] at hp1
              have hpo := pairToAssign_pos_only b S p q pZeroNeg hx_pos
              have hfin := hp1.symm.trans hpo
              simpa [assignExt, hv_bit, hx_bit] using hfin
            · rw [ite_eq_right hy]
              have htv := hτ v (Finset.mem_sdiff.mpr ⟨hv, hy⟩)
              simpa [assignExt, hv_bit] using htv
        rw [← h_mn_eq p] at hass_eq
        exact congrArg Prod.snd ((pairEquivAssign b S).injective hass_eq)
      · rintro rfl
        rw [h_mn_eq p]
        refine ⟨fun x hx => ?_, ?_⟩
        · have hy_jn := (M.map_pos x hx).1
          have hx_pos := M.jPos_sub hx
          have hy_neg := M.jNeg_sub hy_jn
          have hx_bit : x ∈ bitSet b S := by
            rw [bitSet_eq_pos_union_neg]; exact Finset.mem_union_left _ hx_pos
          have hy_bit : M.π x ∈ bitSet b S := by
            rw [bitSet_eq_pos_union_neg]; exact Finset.mem_union_right _ hy_neg
          have hy_np : M.π x ∉ posBitSet b S :=
            Finset.disjoint_right.mp (disjoint_posBitSet_negBitSet b S) hy_neg
          simp [assignExt, hx_bit, hy_bit, matchedAssign, hx_pos, hy_np, hy_jn,
            (M.map_pos x hx).2]
        · rw [ite_eq_right hpn]
          intro y hy
          have hy_neg := (Finset.mem_sdiff.mp hy).1
          have hy_not := (Finset.mem_sdiff.mp hy).2
          have hy_bit : y ∈ bitSet b S := by
            rw [bitSet_eq_pos_union_neg]; exact Finset.mem_union_right _ hy_neg
          have hy_np : y ∉ posBitSet b S :=
            Finset.disjoint_right.mp (disjoint_posBitSet_negBitSet b S) hy_neg
          simp [assignExt, hy_bit, matchedAssign, hy_np, hy_not]
    have hsub : (genImbalPDMatrix F b S (matchPoly F b S M τ)).submatrix id matchedNeg =
        (1 : Matrix (GenPosMono b S) (GenPosMono b S) F) := by
      ext p₁ p₂
      simp only [genImbalPDMatrix, Matrix.submatrix_apply, Matrix.of_apply, id_eq, Matrix.one_apply]
      rw [hcoeff_matchPoly, hmatch_iff]
      by_cases hp : p₁ = p₂
      · subst hp; simp
      · have hm : matchedNeg p₁ ≠ matchedNeg p₂ := fun h => hp (h_inj_mn h)
        simp [hp, hm.symm]
    have hlb : 2 ^ genPosBits b S ≤ (genImbalPDMatrix F b S (matchPoly F b S M τ)).rank := by
      calc 2 ^ genPosBits b S = Fintype.card (GenPosMono b S) := (card_genPosMono b S).symm
        _ = (1 : Matrix (GenPosMono b S) (GenPosMono b S) F).rank := Matrix.rank_one.symm
        _ = ((genImbalPDMatrix F b S (matchPoly F b S M τ)).submatrix id matchedNeg).rank := by
            rw [hsub]
        _ ≤ (genImbalPDMatrix F b S (matchPoly F b S M τ)).rank := Matrix.rank_submatrix_le _ _ _
    exact le_antisymm hrow_ub hlb

end PNP.LST22UPTAndIMMLopsidedCore
