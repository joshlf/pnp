/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Parikh66CFGSemilinearCore
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.Nodup

/-!
# Parikh's Tree Decomposition Lemma and Finite Semilinear Basis

This module proves the combinatorial centerpiece of Rohit J. Parikh's theorem (*On Context-Free
Languages*, Journal of the ACM 13(4):570–581, 1966, `doi:10.1145/321356.321364`): every parse
tree with interior nonterminal set `U ⊆ V` decomposes into a bounded-height base tree with the
exact same interior nonterminal set `U` plus a finite list of bounded-height `U`-pump trees,
and conversely grafting any finite list of `U`-pump trees into a base tree with `interiorNTs = U`
yields a valid parse tree with exact additive Parikh vector and `interiorNTs = U`.

## Main definitions and results

1. **Spine factorization and deepest descent (`ctxSpineLabels`, `ctxFactorRepeatInSpine`,
   `treeDescendDeepest`):**
   - Any tree context whose spine contains a repeated nonterminal factors as
     `outer.comp (pump.ctx.comp inner)` with `0 < pump.size` and `0 < inner.holeDepth`.
   - Walking `d < t.height` steps down deepest children splits `t = c.plug sub` with
     `c.holeDepth = d` and `sub.height = t.height - d`.
2. **Parikh's Tree Decomposition Lemma (`parikh66_tree_decomposition`):**
   - Height bounds `baseHeightBound U = (U.card + 1) * U.card` and `pumpHeightBound U = 2 * U.card`.
   - Preserving pump extraction (`exists_interiorNT_preserving_pump`): any parse tree with
     `t.interiorNTs = U` and `t.height > baseHeightBound U` contains a proper pump whose excision
     preserves `interiorNTs = U`.
   - Tall pump decomposition (`pumpDecomposeBounded`): any proper `U`-pump decomposes into
     finitely many `U`-pumps of height `≤ pumpHeightBound U` with exact additive Parikh vectors.
   - Bidirectional decomposition theorem (`parikh66_tree_decomposition_forward`,
     `parikh66_tree_decomposition_backward`, `parikh66_tree_decomposition`).
3. **Explicit finite linear-set basis (`cfgSemilinearBasis`, `parikhImage_eq_cfgSemilinearBasis`):**
   - Exact finite `Finset` enumeration of bounded-height parse-tree Parikh vectors
     (`boundedTreesWithNTs`, `baseVectors`) and bounded-height pump Parikh vectors
     (`boundedCtxWithNTs`, `periodVectors`).
   - Exact identity `parikhImage G = (cfgSemilinearBasis G).toSet` summing over all subsets
     `U ⊆ V` containing `G.start`.
-/

namespace PNP.Parikh66TreeDecompositionCore

open PNP.Parikh66CFGSemilinearCore
open scoped BigOperators

/-! ## Section 1: Spine Labels, Context Factorization, and Deepest Descent -/

mutual
  /-- Nonterminal labels along the spine of a tree context, from root down to (excluding) the
  hole. -/
  def ctxSpineLabels {k : ℕ} {V : Type} {G : ParikhCFG k V} {B A : V} :
      TreeCtx G B A → List V
    | .hole => []
    | .node _ ch => A :: forestCtxSpineLabels ch

  /-- Nonterminal labels along the spine of a forest context. -/
  def forestCtxSpineLabels {k : ℕ} {V : Type} {G : ParikhCFG k V}
      {B : V} {rhs : List (GrammarSymbol k V)} : ForestCtx G B rhs → List V
    | .consTerm tl => forestCtxSpineLabels tl
    | .consHere hd _ => ctxSpineLabels hd
    | .consThere _ tl => forestCtxSpineLabels tl
end

mutual
  /-- The number of spine labels equals the hole depth. -/
  theorem ctxSpineLabels_length {k : ℕ} {V : Type} {G : ParikhCFG k V} {B A : V}
      (c : TreeCtx G B A) : (ctxSpineLabels c).length = c.holeDepth := by
    cases c with
    | hole => rfl
    | node _ ch =>
        simp only [ctxSpineLabels, List.length_cons, TreeCtx.holeDepth]
        rw [forestCtxSpineLabels_length]

  /-- Forest-context analogue of `ctxSpineLabels_length`. -/
  theorem forestCtxSpineLabels_length {k : ℕ} {V : Type} {G : ParikhCFG k V}
      {B : V} {rhs : List (GrammarSymbol k V)} (fc : ForestCtx G B rhs) :
      (forestCtxSpineLabels fc).length = fc.holeDepth := by
    cases fc with
    | consTerm tl => exact forestCtxSpineLabels_length tl
    | consHere hd _ => exact ctxSpineLabels_length hd
    | consThere _ tl => exact forestCtxSpineLabels_length tl
end

mutual
  /-- Every nonterminal on a tree context's spine belongs to `c.interiorNTs`. -/
  theorem ctx_mem_interiorNTs_of_mem_spineLabels {k : ℕ} {V : Type} [DecidableEq V]
      {G : ParikhCFG k V} {B A X : V} (c : TreeCtx G B A) (hX : X ∈ ctxSpineLabels c) :
      X ∈ c.interiorNTs := by
    cases c with
    | hole => simp [ctxSpineLabels] at hX
    | node _ ch =>
        simp only [ctxSpineLabels, List.mem_cons] at hX
        simp only [TreeCtx.interiorNTs, Finset.mem_insert]
        rcases hX with rfl | hch
        · exact Or.inl rfl
        · exact Or.inr (forestCtx_mem_interiorNTs_of_mem_spineLabels ch hch)

  /-- Forest-context analogue of `ctx_mem_interiorNTs_of_mem_spineLabels`. -/
  theorem forestCtx_mem_interiorNTs_of_mem_spineLabels {k : ℕ} {V : Type} [DecidableEq V]
      {G : ParikhCFG k V} {B X : V} {rhs : List (GrammarSymbol k V)}
      (fc : ForestCtx G B rhs) (hX : X ∈ forestCtxSpineLabels fc) : X ∈ fc.interiorNTs := by
    cases fc with
    | consTerm tl => exact forestCtx_mem_interiorNTs_of_mem_spineLabels tl hX
    | consHere hd _ =>
        exact Finset.mem_union_left _ (ctx_mem_interiorNTs_of_mem_spineLabels hd hX)
    | consThere _ tl =>
        exact Finset.mem_union_right _ (forestCtx_mem_interiorNTs_of_mem_spineLabels tl hX)
end

mutual
  /-- If `X` appears on the spine of `c : TreeCtx G B A`, then `c` factors as
  `outer.comp inner` at a genuine node labeled `X` (`0 < inner.holeDepth`). -/
  theorem ctxFactorAtSpineMem {k : ℕ} {V : Type} {G : ParikhCFG k V} {B A X : V}
      (c : TreeCtx G B A) (hX : X ∈ ctxSpineLabels c) :
      ∃ (outer : TreeCtx G X A) (inner : TreeCtx G B X),
        outer.comp inner = c ∧ 0 < inner.holeDepth := by
    cases c with
    | hole => simp [ctxSpineLabels] at hX
    | node hrule ch =>
        simp only [ctxSpineLabels, List.mem_cons] at hX
        rcases hX with rfl | hch
        · exact ⟨.hole, .node hrule ch, rfl, Nat.succ_pos _⟩
        · rcases forestCtxFactorAtSpineMem ch hch with ⟨outerF, inner, hcomp, hpos⟩
          exact ⟨.node hrule outerF, inner, by simp [TreeCtx.comp, hcomp], hpos⟩

  /-- Forest-context analogue of `ctxFactorAtSpineMem`. -/
  theorem forestCtxFactorAtSpineMem {k : ℕ} {V : Type} {G : ParikhCFG k V}
      {B X : V} {rhs : List (GrammarSymbol k V)}
      (fc : ForestCtx G B rhs) (hX : X ∈ forestCtxSpineLabels fc) :
      ∃ (outerF : ForestCtx G X rhs) (inner : TreeCtx G B X),
        outerF.comp inner = fc ∧ 0 < inner.holeDepth := by
    cases fc with
    | consTerm tl =>
        rcases forestCtxFactorAtSpineMem tl hX with ⟨outerF, inner, hcomp, hpos⟩
        exact ⟨.consTerm outerF, inner, by simp [ForestCtx.comp, hcomp], hpos⟩
    | consHere hd tl =>
        rcases ctxFactorAtSpineMem hd hX with ⟨outer, inner, hcomp, hpos⟩
        exact ⟨.consHere outer tl, inner, by simp [ForestCtx.comp, hcomp], hpos⟩
    | consThere hd tl =>
        rcases forestCtxFactorAtSpineMem tl hX with ⟨outerF, inner, hcomp, hpos⟩
        exact ⟨.consThere hd outerF, inner, by simp [ForestCtx.comp, hcomp], hpos⟩
end

mutual
  /-- If `ctxSpineLabels c` has a repeated nonterminal, `c` factors as
  `outer.comp (pump.ctx.comp inner)` with a proper pump `pump` and `0 < inner.holeDepth`. -/
  theorem ctxFactorRepeatInSpine {k : ℕ} {V : Type} {G : ParikhCFG k V} {B A : V}
      (c : TreeCtx G B A) (hdup : ¬ (ctxSpineLabels c).Nodup) :
      ∃ (D : V) (outer : TreeCtx G D A) (pump : PumpTree G D) (inner : TreeCtx G B D),
        outer.comp (pump.ctx.comp inner) = c ∧ 0 < inner.holeDepth := by
    cases c with
    | hole =>
        exact absurd List.nodup_nil hdup
    | node hrule ch =>
        simp only [ctxSpineLabels, List.nodup_cons, not_and] at hdup
        by_cases hmem : A ∈ forestCtxSpineLabels ch
        · rcases forestCtxFactorAtSpineMem ch hmem with ⟨midF, inner, hcomp, hpos⟩
          let p : PumpTree G A := ⟨.node hrule midF, by simp [TreeCtx.size]⟩
          refine ⟨A, .hole, p, inner, ?_, hpos⟩
          simp [TreeCtx.comp, p, hcomp]
        · have hchdup : ¬ (forestCtxSpineLabels ch).Nodup := fun hnd => hdup hmem hnd
          rcases forestCtxFactorRepeatInSpine ch hchdup with
            ⟨D, outerF, pump, inner, hcomp, hpos⟩
          exact ⟨D, .node hrule outerF, pump, inner, by simp [TreeCtx.comp, hcomp], hpos⟩

  /-- Forest-context analogue of `ctxFactorRepeatInSpine`. -/
  theorem forestCtxFactorRepeatInSpine {k : ℕ} {V : Type} {G : ParikhCFG k V}
      {B : V} {rhs : List (GrammarSymbol k V)}
      (fc : ForestCtx G B rhs) (hdup : ¬ (forestCtxSpineLabels fc).Nodup) :
      ∃ (D : V) (outerF : ForestCtx G D rhs) (pump : PumpTree G D) (inner : TreeCtx G B D),
        outerF.comp (pump.ctx.comp inner) = fc ∧ 0 < inner.holeDepth := by
    cases fc with
    | consTerm tl =>
        rcases forestCtxFactorRepeatInSpine tl hdup with
          ⟨D, outerF, pump, inner, hcomp, hpos⟩
        exact ⟨D, .consTerm outerF, pump, inner, by simp [ForestCtx.comp, hcomp], hpos⟩
    | consHere hd tl =>
        rcases ctxFactorRepeatInSpine hd hdup with
          ⟨D, outer, pump, inner, hcomp, hpos⟩
        exact ⟨D, .consHere outer tl, pump, inner, by simp [ForestCtx.comp, hcomp], hpos⟩
    | consThere hd tl =>
        rcases forestCtxFactorRepeatInSpine tl hdup with
          ⟨D, outerF, pump, inner, hcomp, hpos⟩
        exact ⟨D, .consThere hd outerF, pump, inner, by simp [ForestCtx.comp, hcomp], hpos⟩
end

/-- Pigeonhole principle for lists contained in a `Finset`: if `U.card < xs.length` and every
element of `xs` lies in `U`, then `xs` is not `Nodup`. -/
theorem not_nodup_of_card_lt_length {V : Type} [DecidableEq V]
    {U : Finset V} {xs : List V} (hsub : ∀ x ∈ xs, x ∈ U) (hlen : U.card < xs.length) :
    ¬ xs.Nodup := by
  intro hnd
  have hsubFin : xs.toFinset ⊆ U := by
    intro x hx
    exact hsub x (List.mem_toFinset.mp hx)
  have hcard : xs.toFinset.card ≤ U.card := Finset.card_le_card hsubFin
  rw [List.toFinset_card_of_nodup hnd] at hcard
  omega

/-- If `c.interiorNTs ⊆ U` and `U.card < c.holeDepth`, then `c` factors with a proper pump and
a strictly positive-depth inner remainder. -/
theorem ctxFactorOfCardLtHoleDepth {k : ℕ} {V : Type} [DecidableEq V]
    {G : ParikhCFG k V} {B A : V} {U : Finset V}
    (c : TreeCtx G B A) (hU : c.interiorNTs ⊆ U) (hlt : U.card < c.holeDepth) :
    ∃ (D : V) (outer : TreeCtx G D A) (pump : PumpTree G D) (inner : TreeCtx G B D),
      outer.comp (pump.ctx.comp inner) = c ∧ 0 < inner.holeDepth := by
  have hdup : ¬ (ctxSpineLabels c).Nodup := by
    apply not_nodup_of_card_lt_length (U := U)
    · intro x hx
      exact hU (ctx_mem_interiorNTs_of_mem_spineLabels c hx)
    · rw [ctxSpineLabels_length]
      exact hlt
  exact ctxFactorRepeatInSpine c hdup

mutual
  /-- Composing any tree context with the empty context `.hole` on the right is the identity. -/
  theorem ctxCompHole {k : ℕ} {V : Type} {G : ParikhCFG k V} {B A : V}
      (c : TreeCtx G B A) : c.comp .hole = c := by
    cases c with
    | hole => rfl
    | node hrule ch =>
        simp only [TreeCtx.comp]
        rw [forestCtxCompHole]

  /-- Forest-context analogue of `ctxCompHole`. -/
  theorem forestCtxCompHole {k : ℕ} {V : Type} {G : ParikhCFG k V}
      {B : V} {rhs : List (GrammarSymbol k V)} (fc : ForestCtx G B rhs) :
      fc.comp .hole = fc := by
    cases fc with
    | consTerm tl =>
        simp only [ForestCtx.comp]
        rw [forestCtxCompHole]
    | consHere hd tl =>
        simp only [ForestCtx.comp]
        rw [ctxCompHole]
    | consThere hd tl =>
        simp only [ForestCtx.comp]
        rw [forestCtxCompHole]
end

/-- If `c.interiorNTs ⊆ U` and `U.card ≤ c.holeDepth`, then `c` factors with a proper pump
(including possibly repeating the hole label `B` itself, in which case `inner` may be `.hole`). -/
theorem ctxFactorOfCardLeHoleDepth {k : ℕ} {V : Type} [DecidableEq V]
    {G : ParikhCFG k V} {B A : V} {U : Finset V}
    (c : TreeCtx G B A) (hU : c.interiorNTs ⊆ U) (hle : U.card ≤ c.holeDepth) :
    ∃ (D : V) (outer : TreeCtx G D A) (pump : PumpTree G D) (inner : TreeCtx G B D),
      outer.comp (pump.ctx.comp inner) = c := by
  have hdup : ¬ (B :: ctxSpineLabels c).Nodup := by
    apply not_nodup_of_card_lt_length (U := U)
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hU c.hole_mem_interiorNTs
      · exact hU (ctx_mem_interiorNTs_of_mem_spineLabels c hx)
    · simp only [List.length_cons, ctxSpineLabels_length]
      omega
  simp only [List.nodup_cons, not_and] at hdup
  by_cases hB : B ∈ ctxSpineLabels c
  · rcases ctxFactorAtSpineMem c hB with ⟨outer, pumpCtx, hcomp, hpos⟩
    have hpsize : 0 < pumpCtx.size := (pumpCtx.size_pos_iff_holeDepth_pos).mpr hpos
    refine ⟨B, outer, ⟨pumpCtx, hpsize⟩, .hole, ?_⟩
    rw [ctxCompHole]
    exact hcomp
  · have hsp : ¬ (ctxSpineLabels c).Nodup := fun hnd => hdup hB hnd
    rcases ctxFactorRepeatInSpine c hsp with ⟨D, outer, pump, inner, hcomp, _⟩
    exact ⟨D, outer, pump, inner, hcomp⟩

/-- Every parse forest of positive height contains a nonterminal child achieving the full forest
height, exposed via a depth-`0` forest context. -/
theorem forestExistsDeepestChild {k : ℕ} {V : Type} {G : ParikhCFG k V}
    {rhs : List (GrammarSymbol k V)} (f : ParseForest G rhs) (hpos : 0 < f.height) :
    ∃ (B : V) (fc : ForestCtx G B rhs) (child : ParseTree G B),
      fc.plug child = f ∧ fc.holeDepth = 0 ∧ child.height = f.height := by
  cases f with
  | nil => simp [ParseForest.height] at hpos
  | consTerm tl =>
      rcases forestExistsDeepestChild tl hpos with ⟨B, fc, child, hplug, hdep, hh⟩
      exact ⟨B, .consTerm fc, child, by simp [ForestCtx.plug, hplug], hdep, hh⟩
  | consNonterm hd tl =>
      simp only [ParseForest.height] at hpos ⊢
      by_cases hle : tl.height ≤ hd.height
      · refine ⟨_, .consHere .hole tl, hd, rfl, rfl, ?_⟩
        omega
      · have htl : 0 < tl.height := by omega
        rcases forestExistsDeepestChild tl htl with ⟨B, fc, child, hplug, hdep, hh⟩
        refine ⟨B, .consThere hd fc, child, by simp [ForestCtx.plug, hplug], hdep, ?_⟩
        omega

/-- Walking `d < t.height` steps down deepest children splits `t` into a depth-`d` context `c`
and a subtree `sub` of height `t.height - d`. -/
theorem treeDescendDeepest {k : ℕ} {V : Type} {G : ParikhCFG k V} :
    ∀ (d : ℕ) {A : V} (t : ParseTree G A), d < t.height →
      ∃ (B : V) (c : TreeCtx G B A) (sub : ParseTree G B),
        c.plug sub = t ∧ c.holeDepth = d ∧ sub.height = t.height - d := by
  intro d
  induction d with
  | zero =>
      intro A t _
      exact ⟨A, .hole, t, rfl, rfl, by simp⟩
  | succ d ih =>
      intro A t hlt
      cases t with
      | node hrule ch =>
          simp only [ParseTree.height] at hlt ⊢
          have hchpos : 0 < ch.height := by omega
          rcases forestExistsDeepestChild ch hchpos with ⟨B', fc, child, hplug, hdep, hh⟩
          have hdlt : d < child.height := by omega
          rcases ih child hdlt with ⟨B, c₂, sub, hplug2, hdep2, hh2⟩
          refine ⟨B, (TreeCtx.node hrule fc).comp c₂, sub, ?_, ?_, ?_⟩
          · rw [TreeCtx.plug_comp, hplug2]
            simp [TreeCtx.plug, hplug]
          · rw [TreeCtx.holeDepth_comp]
            simp only [TreeCtx.holeDepth, hdep, hdep2]
            omega
          · omega

/-! ## Section 2: Parikh's Tree Decomposition Lemma -/

/-- Height bound for base trees with interior nonterminal set `U`: `(|U| + 1) · |U|`. -/
def baseHeightBound {V : Type} (U : Finset V) : ℕ :=
  (U.card + 1) * U.card

/-- Height bound for elementary pump trees with interior nonterminals in `U`: `2 · |U|`. -/
def pumpHeightBound {V : Type} (U : Finset V) : ℕ :=
  2 * U.card

/-- Core induction for preserving a target nonterminal subset `S ⊆ t.interiorNTs` while excising
a proper pump tree: whenever `t.height > (m + 1) · |U|` and `|S| ≤ m`, `t` contains a proper pump
whose excision keeps every nonterminal of `S`. -/
theorem exists_preserving_pump_of_height_gt {k : ℕ} {V : Type} [DecidableEq V]
    {G : ParikhCFG k V} {U : Finset V} :
    ∀ (m : ℕ) {A : V} (t : ParseTree G A) (S : Finset V),
      t.interiorNTs ⊆ U → S ⊆ t.interiorNTs → S.card ≤ m →
      (m + 1) * U.card < t.height →
      ∃ (B : V) (c : TreeCtx G B A) (p : PumpTree G B) (sub : ParseTree G B),
        c.plug (p.ctx.plug sub) = t ∧ S ⊆ (c.plug sub).interiorNTs := by
  intro m
  induction m with
  | zero =>
      intro A t S hU hSt hScard hht
      have hSempty : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hScard)
      have hUpos : 0 < U.card := Finset.card_pos.mpr ⟨A, hU t.root_mem_interiorNTs⟩
      have hlt : U.card < t.height := by simpa using hht
      rcases treeDescendDeepest U.card t hlt with ⟨B₁, c₁, t₁, hplug, hdep, _⟩
      have hc₁U : c₁.interiorNTs ⊆ U := by
        intro x hx
        apply hU
        rw [← hplug, TreeCtx.interiorNTs_plug]
        exact Finset.mem_union_left _ hx
      rcases ctxFactorOfCardLeHoleDepth c₁ hc₁U (by omega) with
        ⟨D, outer, pump, inner, hcomp⟩
      refine ⟨D, outer, pump, inner.plug t₁, ?_, ?_⟩
      · rw [← hplug, ← hcomp, TreeCtx.plug_comp, TreeCtx.plug_comp]
      · simp [hSempty]
  | succ m ih =>
      intro A t S hU hSt hScard hht
      have hUpos : 0 < U.card := Finset.card_pos.mpr ⟨A, hU t.root_mem_interiorNTs⟩
      have hlt : U.card < t.height := by nlinarith
      rcases treeDescendDeepest U.card t hlt with ⟨B₁, c₁, t₁, hplug, hdep, hht₁⟩
      have hc₁U : c₁.interiorNTs ⊆ U := by
        intro x hx
        apply hU
        rw [← hplug, TreeCtx.interiorNTs_plug]
        exact Finset.mem_union_left _ hx
      have ht₁U : t₁.interiorNTs ⊆ U := by
        intro x hx
        apply hU
        rw [← hplug, TreeCtx.interiorNTs_plug]
        exact Finset.mem_union_right _ hx
      by_cases hsub : S ⊆ t₁.interiorNTs
      · rcases ctxFactorOfCardLeHoleDepth c₁ hc₁U (by omega) with
          ⟨D, outer, pump, inner, hcomp⟩
        refine ⟨D, outer, pump, inner.plug t₁, ?_, ?_⟩
        · rw [← hplug, ← hcomp, TreeCtx.plug_comp, TreeCtx.plug_comp]
        · intro x hx
          rw [TreeCtx.interiorNTs_plug, TreeCtx.interiorNTs_plug]
          exact Finset.mem_union_right _ (Finset.mem_union_right _ (hsub hx))
      · let S' : Finset V := S ∩ t₁.interiorNTs
        have hS'ssub : S' ⊂ S := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.inter_subset_left, ?_⟩
          intro heq
          apply hsub
          intro x hx
          have hx' : x ∈ S' := heq ▸ hx
          exact (Finset.mem_inter.mp hx').2
        have hS'card : S'.card ≤ m := by
          have := Finset.card_lt_card hS'ssub
          omega
        have hS'sub : S' ⊆ t₁.interiorNTs := Finset.inter_subset_right
        have ht₁ht : (m + 1) * U.card < t₁.height := by
          rw [hht₁]
          have : (m + 1 + 1) * U.card = (m + 1) * U.card + U.card := Nat.succ_mul (m + 1) U.card
          omega
        rcases ih t₁ S' ht₁U hS'sub hS'card ht₁ht with ⟨B, c₂, p, sub, hplug2, hpres2⟩
        refine ⟨B, c₁.comp c₂, p, sub, ?_, ?_⟩
        · rw [TreeCtx.plug_comp, hplug2, hplug]
        · intro x hx
          rw [TreeCtx.plug_comp, TreeCtx.interiorNTs_plug]
          by_cases hxt₁ : x ∈ t₁.interiorNTs
          · exact Finset.mem_union_right _ (hpres2 (Finset.mem_inter.mpr ⟨hx, hxt₁⟩))
          · have hxt : x ∈ c₁.interiorNTs ∪ t₁.interiorNTs := by
              rw [← TreeCtx.interiorNTs_plug, hplug]
              exact hSt hx
            rcases Finset.mem_union.mp hxt with hxc₁ | hxt₁'
            · exact Finset.mem_union_left _ hxc₁
            · exact absurd hxt₁' hxt₁

/-- Any parse tree with `t.interiorNTs ⊆ U` and height `> U.card` contains a proper pump tree. -/
theorem exists_pump_of_height_gt_card {k : ℕ} {V : Type} [DecidableEq V]
    {G : ParikhCFG k V} {A : V} {U : Finset V}
    (t : ParseTree G A) (hU : t.interiorNTs ⊆ U) (hht : U.card < t.height) :
    ∃ (B : V) (c : TreeCtx G B A) (p : PumpTree G B) (sub : ParseTree G B),
      c.plug (p.ctx.plug sub) = t := by
  have hht' : (0 + 1) * U.card < t.height := by simpa using hht
  rcases exists_preserving_pump_of_height_gt 0 t ∅ hU (Finset.empty_subset _) (by simp) hht' with
    ⟨B, c, p, sub, hplug, _⟩
  exact ⟨B, c, p, sub, hplug⟩

/-- Any parse tree with `t.interiorNTs = U` and `t.height > baseHeightBound U` contains a proper
pump tree whose excision leaves `interiorNTs` identically equal to `U`. -/
theorem exists_interiorNT_preserving_pump {k : ℕ} {V : Type} [DecidableEq V]
    {G : ParikhCFG k V} {A : V} {U : Finset V}
    (t : ParseTree G A) (hU : t.interiorNTs = U) (hht : baseHeightBound U < t.height) :
    ∃ (B : V) (c : TreeCtx G B A) (p : PumpTree G B) (sub : ParseTree G B),
      c.plug (p.ctx.plug sub) = t ∧ (c.plug sub).interiorNTs = U := by
  have hsub : t.interiorNTs ⊆ U := by rw [hU]
  have hUt : U ⊆ t.interiorNTs := by rw [hU]
  rcases exists_preserving_pump_of_height_gt U.card t U hsub hUt (le_refl _) hht with
    ⟨B, c, p, sub, hplug, hpres⟩
  refine ⟨B, c, p, sub, hplug, Finset.Subset.antisymm ?_ hpres⟩
  intro x hx
  rw [← hU, ← hplug, TreeCtx.interiorNTs_plug, TreeCtx.interiorNTs_plug]
  rw [TreeCtx.interiorNTs_plug] at hx
  rcases Finset.mem_union.mp hx with h1 | h2
  · exact Finset.mem_union_left _ h1
  · exact Finset.mem_union_right _ (Finset.mem_union_right _ h2)

/-- Parikh vector of a forest context (sum of its left and right yields). -/
def forestCtxParikhVec {k : ℕ} {V : Type} {G : ParikhCFG k V}
    {B : V} {rhs : List (GrammarSymbol k V)} (fc : ForestCtx G B rhs) : ParikhVec k :=
  PNP.Parikh66CFGSemilinearCore.parikhVec fc.yieldLeft +
    PNP.Parikh66CFGSemilinearCore.parikhVec fc.yieldRight

/-- If a parse forest has `f.interiorNTs ⊆ U` and `f.height > U.card`, a proper `U`-pump can be
excised from one of its subtrees with exact size and Parikh-vector additivity. -/
theorem forestExciseOfHeightGt {k : ℕ} {V : Type} [DecidableEq V]
    {G : ParikhCFG k V} {rhs : List (GrammarSymbol k V)} {U : Finset V}
    (f : ParseForest G rhs) (hU : f.interiorNTs ⊆ U) (hht : U.card < f.height) :
    ∃ (f' : ParseForest G rhs) (D : V) (q : PumpTree G D),
      f'.size + q.size = f.size ∧
      parikhVec f'.yield + q.parikhVec = parikhVec f.yield ∧
      f'.interiorNTs ⊆ U ∧ q.interiorNTs ⊆ U := by
  cases f with
  | nil => simp [ParseForest.height] at hht
  | consTerm tl =>
      rcases forestExciseOfHeightGt tl hU hht with ⟨tl', D, q, hsz, hpv, htl'U, hqU⟩
      refine ⟨.consTerm tl', D, q, hsz, ?_, htl'U, hqU⟩
      simp only [ParseForest.yield, parikhVec_cons]
      rw [← hpv, add_assoc]
  | consNonterm hd tl =>
      have hhdU : hd.interiorNTs ⊆ U :=
        Finset.Subset.trans Finset.subset_union_left hU
      have htlU : tl.interiorNTs ⊆ U :=
        Finset.Subset.trans Finset.subset_union_right hU
      simp only [ParseForest.height] at hht
      by_cases hhd : U.card < hd.height
      · rcases exists_pump_of_height_gt_card hd hhdU hhd with ⟨D, c, q, sub, hplug⟩
        let hd' := c.plug sub
        refine ⟨.consNonterm hd' tl, D, q, ?_, ?_, ?_, ?_⟩
        · have hsz : hd'.size + q.size = hd.size := by
            rw [← hplug]
            simp only [hd', TreeCtx.size_plug, PumpTree.size]
            omega
          simp only [ParseForest.size]
          omega
        · have hpv : parikhVec hd'.yield + q.parikhVec = parikhVec hd.yield := by
            rw [← hplug]
            simp only [hd', parikhVec_plug, PumpTree.parikhVec]
            abel
          simp only [ParseForest.yield, parikhVec_append]
          rw [← hpv]
          abel
        · apply Finset.union_subset _ htlU
          intro x hx
          apply hhdU
          rw [← hplug, TreeCtx.interiorNTs_plug, TreeCtx.interiorNTs_plug]
          rw [TreeCtx.interiorNTs_plug] at hx
          rcases Finset.mem_union.mp hx with h1 | h2
          · exact Finset.mem_union_left _ h1
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ h2)
        · intro x hx
          apply hhdU
          rw [← hplug, TreeCtx.interiorNTs_plug, TreeCtx.interiorNTs_plug]
          exact Finset.mem_union_right _ (Finset.mem_union_left _ hx)
      · have htl : U.card < tl.height := by omega
        rcases forestExciseOfHeightGt tl htlU htl with ⟨tl', D, q, hsz, hpv, htl'U, hqU⟩
        refine ⟨.consNonterm hd tl', D, q, ?_, ?_, Finset.union_subset hhdU htl'U, hqU⟩
        · simp only [ParseForest.size]; omega
        · simp only [ParseForest.yield, parikhVec_append]
          rw [← hpv, add_assoc]

mutual
  /-- If a tree context has `c.interiorNTs ⊆ U` and `c.height > c.holeDepth + U.card`, then a
  proper `U`-pump can be excised from a side subtree while preserving `c.holeDepth`. -/
  theorem ctxExciseSideOfHeightGt {k : ℕ} {V : Type} [DecidableEq V]
      {G : ParikhCFG k V} {B A : V} {U : Finset V}
      (c : TreeCtx G B A) (hU : c.interiorNTs ⊆ U) (hht : c.holeDepth + U.card < c.height) :
      ∃ (c' : TreeCtx G B A) (D : V) (q : PumpTree G D),
        c'.holeDepth = c.holeDepth ∧
        c'.size + q.size = c.size ∧
        c'.parikhVec + q.parikhVec = c.parikhVec ∧
        c'.interiorNTs ⊆ U ∧ q.interiorNTs ⊆ U := by
    cases c with
    | hole =>
        simp [TreeCtx.height, TreeCtx.holeDepth] at hht
    | node hrule ch =>
        have hAU : A ∈ U := hU (Finset.mem_insert_self A _)
        have hchU : ch.interiorNTs ⊆ U :=
          Finset.Subset.trans (Finset.subset_insert A _) hU
        simp only [TreeCtx.height, TreeCtx.holeDepth] at hht
        have hchht : ch.holeDepth + U.card < ch.height := by omega
        rcases forestCtxExciseSideOfHeightGt ch hchU hchht with
          ⟨ch', D, q, hdep, hsz, hpv, hch'U, hqU⟩
        refine ⟨.node hrule ch', D, q, ?_, ?_, hpv, Finset.insert_subset hAU hch'U, hqU⟩
        · simp [TreeCtx.holeDepth, hdep]
        · simp only [TreeCtx.size]; omega

  /-- Forest-context analogue of `ctxExciseSideOfHeightGt`. -/
  theorem forestCtxExciseSideOfHeightGt {k : ℕ} {V : Type} [DecidableEq V]
      {G : ParikhCFG k V} {B : V} {rhs : List (GrammarSymbol k V)} {U : Finset V}
      (fc : ForestCtx G B rhs) (hU : fc.interiorNTs ⊆ U)
      (hht : fc.holeDepth + U.card < fc.height) :
      ∃ (fc' : ForestCtx G B rhs) (D : V) (q : PumpTree G D),
        fc'.holeDepth = fc.holeDepth ∧
        fc'.size + q.size = fc.size ∧
        forestCtxParikhVec fc' + q.parikhVec = forestCtxParikhVec fc ∧
        fc'.interiorNTs ⊆ U ∧ q.interiorNTs ⊆ U := by
    cases fc with
    | consTerm tl =>
        rcases forestCtxExciseSideOfHeightGt tl hU hht with
          ⟨tl', D, q, hdep, hsz, hpv, htl'U, hqU⟩
        refine ⟨.consTerm tl', D, q, hdep, hsz, ?_, htl'U, hqU⟩
        simp only [forestCtxParikhVec, ForestCtx.yieldLeft, ForestCtx.yieldRight, parikhVec_cons]
        have : parikhVec tl'.yieldLeft + parikhVec tl'.yieldRight + q.parikhVec =
            parikhVec tl.yieldLeft + parikhVec tl.yieldRight := hpv
        calc singleVec _ + parikhVec tl'.yieldLeft + parikhVec tl'.yieldRight + q.parikhVec
            = singleVec _ + (parikhVec tl'.yieldLeft + parikhVec tl'.yieldRight + q.parikhVec) := by
                abel
          _ = singleVec _ + (parikhVec tl.yieldLeft + parikhVec tl.yieldRight) := by rw [this]
          _ = singleVec _ + parikhVec tl.yieldLeft + parikhVec tl.yieldRight := by abel
    | consHere hd tl =>
        have hhdU : hd.interiorNTs ⊆ U := Finset.Subset.trans Finset.subset_union_left hU
        have htlU : tl.interiorNTs ⊆ U := Finset.Subset.trans Finset.subset_union_right hU
        simp only [ForestCtx.height, ForestCtx.holeDepth] at hht
        by_cases hhd : hd.holeDepth + U.card < hd.height
        · rcases ctxExciseSideOfHeightGt hd hhdU hhd with
            ⟨hd', D, q, hdep, hsz, hpv, hhd'U, hqU⟩
          refine ⟨.consHere hd' tl, D, q, hdep, ?_, ?_, Finset.union_subset hhd'U htlU, hqU⟩
          · simp only [ForestCtx.size]; omega
          · simp only [forestCtxParikhVec, ForestCtx.yieldLeft, ForestCtx.yieldRight,
              parikhVec_append]
            have : parikhVec hd'.yieldLeft + parikhVec hd'.yieldRight + q.parikhVec =
                parikhVec hd.yieldLeft + parikhVec hd.yieldRight := hpv
            calc parikhVec hd'.yieldLeft + (parikhVec hd'.yieldRight + parikhVec tl.yield) +
                  q.parikhVec
                = (parikhVec hd'.yieldLeft + parikhVec hd'.yieldRight + q.parikhVec) +
                  parikhVec tl.yield := by abel
              _ = (parikhVec hd.yieldLeft + parikhVec hd.yieldRight) + parikhVec tl.yield := by
                    rw [this]
              _ = parikhVec hd.yieldLeft + (parikhVec hd.yieldRight + parikhVec tl.yield) := by
                    abel
        · have htl : U.card < tl.height := by omega
          rcases forestExciseOfHeightGt tl htlU htl with
            ⟨tl', D, q, hsz, hpv, htl'U, hqU⟩
          refine ⟨.consHere hd tl', D, q, rfl, ?_, ?_, Finset.union_subset hhdU htl'U, hqU⟩
          · simp only [ForestCtx.size]; omega
          · simp only [forestCtxParikhVec, ForestCtx.yieldLeft, ForestCtx.yieldRight,
              parikhVec_append]
            calc parikhVec hd.yieldLeft + (parikhVec hd.yieldRight + parikhVec tl'.yield) +
                  q.parikhVec
                = parikhVec hd.yieldLeft + parikhVec hd.yieldRight +
                  (parikhVec tl'.yield + q.parikhVec) := by abel
              _ = parikhVec hd.yieldLeft + parikhVec hd.yieldRight + parikhVec tl.yield := by
                    rw [hpv]
              _ = parikhVec hd.yieldLeft + (parikhVec hd.yieldRight + parikhVec tl.yield) := by
                    abel
    | consThere hd tl =>
        have hhdU : hd.interiorNTs ⊆ U := Finset.Subset.trans Finset.subset_union_left hU
        have htlU : tl.interiorNTs ⊆ U := Finset.Subset.trans Finset.subset_union_right hU
        simp only [ForestCtx.height, ForestCtx.holeDepth] at hht
        by_cases htl : tl.holeDepth + U.card < tl.height
        · rcases forestCtxExciseSideOfHeightGt tl htlU htl with
            ⟨tl', D, q, hdep, hsz, hpv, htl'U, hqU⟩
          refine ⟨.consThere hd tl', D, q, hdep, ?_, ?_, Finset.union_subset hhdU htl'U, hqU⟩
          · simp only [ForestCtx.size]; omega
          · simp only [forestCtxParikhVec, ForestCtx.yieldLeft, ForestCtx.yieldRight,
              parikhVec_append]
            have : parikhVec tl'.yieldLeft + parikhVec tl'.yieldRight + q.parikhVec =
                parikhVec tl.yieldLeft + parikhVec tl.yieldRight := hpv
            calc parikhVec hd.yield + parikhVec tl'.yieldLeft + parikhVec tl'.yieldRight +
                  q.parikhVec
                = parikhVec hd.yield +
                  (parikhVec tl'.yieldLeft + parikhVec tl'.yieldRight + q.parikhVec) := by abel
              _ = parikhVec hd.yield + (parikhVec tl.yieldLeft + parikhVec tl.yieldRight) := by
                    rw [this]
              _ = parikhVec hd.yield + parikhVec tl.yieldLeft + parikhVec tl.yieldRight := by abel
        · have hhd : U.card < hd.height := by omega
          rcases exists_pump_of_height_gt_card hd hhdU hhd with ⟨D, c, q, sub, hplug⟩
          let hd' := c.plug sub
          have hhd'U : hd'.interiorNTs ⊆ U := by
            intro x hx
            apply hhdU
            rw [← hplug, TreeCtx.interiorNTs_plug, TreeCtx.interiorNTs_plug]
            rw [TreeCtx.interiorNTs_plug] at hx
            rcases Finset.mem_union.mp hx with h1 | h2
            · exact Finset.mem_union_left _ h1
            · exact Finset.mem_union_right _ (Finset.mem_union_right _ h2)
          have hqU : q.interiorNTs ⊆ U := by
            intro x hx
            apply hhdU
            rw [← hplug, TreeCtx.interiorNTs_plug, TreeCtx.interiorNTs_plug]
            exact Finset.mem_union_right _ (Finset.mem_union_left _ hx)
          refine ⟨.consThere hd' tl, D, q, rfl, ?_, ?_, Finset.union_subset hhd'U htlU, hqU⟩
          · have hsz : hd'.size + q.size = hd.size := by
              rw [← hplug]
              simp only [hd', TreeCtx.size_plug, PumpTree.size]
              omega
            simp only [ForestCtx.size]; omega
          · have hpv : parikhVec hd'.yield + q.parikhVec = parikhVec hd.yield := by
              rw [← hplug]
              simp only [hd', parikhVec_plug, PumpTree.parikhVec]
              abel
            simp only [forestCtxParikhVec, ForestCtx.yieldLeft, ForestCtx.yieldRight,
              parikhVec_append]
            calc parikhVec hd'.yield + parikhVec tl.yieldLeft + parikhVec tl.yieldRight +
                  q.parikhVec
                = (parikhVec hd'.yield + q.parikhVec) + parikhVec tl.yieldLeft +
                  parikhVec tl.yieldRight := by abel
              _ = parikhVec hd.yield + parikhVec tl.yieldLeft + parikhVec tl.yieldRight := by
                    rw [hpv]
end

/-- Every proper `U`-pump of height `> pumpHeightBound U = 2 · |U|` splits into two strictly
smaller proper `U`-pumps with exact size and Parikh-vector additivity. -/
theorem pumpSplitOfHeightGt {k : ℕ} {V : Type} [DecidableEq V]
    {G : ParikhCFG k V} {A : V} {U : Finset V}
    (p : PumpTree G A) (hU : p.interiorNTs ⊆ U) (hht : pumpHeightBound U < p.height) :
    ∃ (p' : PumpTree G A) (D : V) (q : PumpTree G D),
      p'.size + q.size = p.size ∧
      p'.parikhVec + q.parikhVec = p.parikhVec ∧
      p'.interiorNTs ⊆ U ∧ q.interiorNTs ⊆ U := by
  by_cases hdep : U.card < p.holeDepth
  · rcases ctxFactorOfCardLtHoleDepth p.ctx hU hdep with
      ⟨D, outer, q, inner, hcomp, hinnerPos⟩
    let c' : TreeCtx G A A := outer.comp inner
    have hc'pos : 0 < c'.size := by
      have hd : 0 < c'.holeDepth := by
        rw [TreeCtx.holeDepth_comp]
        omega
      exact (c'.size_pos_iff_holeDepth_pos).mpr hd
    let p' : PumpTree G A := ⟨c', hc'pos⟩
    refine ⟨p', D, q, ?_, ?_, ?_, ?_⟩
    · have hsz : p.ctx.size = outer.size + q.ctx.size + inner.size := by
        rw [← hcomp, TreeCtx.size_comp, TreeCtx.size_comp]
        omega
      simp only [p', c', PumpTree.size, TreeCtx.size_comp]
      omega
    · have hpv : p.ctx.parikhVec = outer.parikhVec + q.ctx.parikhVec + inner.parikhVec := by
        rw [← hcomp, TreeCtx.parikhVec_comp, TreeCtx.parikhVec_comp]
        abel
      simp only [p', c', PumpTree.parikhVec, TreeCtx.parikhVec_comp, hpv]
      abel
    · intro x hx
      apply hU
      change x ∈ p.ctx.interiorNTs
      rw [← hcomp, TreeCtx.interiorNTs_comp, TreeCtx.interiorNTs_comp]
      simp only [p', c', PumpTree.interiorNTs, TreeCtx.interiorNTs_comp, Finset.mem_union] at hx
      rcases hx with h1 | h2
      · exact Finset.mem_union_left _ h1
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ h2)
    · intro x hx
      apply hU
      change x ∈ p.ctx.interiorNTs
      rw [← hcomp, TreeCtx.interiorNTs_comp, TreeCtx.interiorNTs_comp]
      exact Finset.mem_union_right _ (Finset.mem_union_left _ hx)
  · have hside : p.ctx.holeDepth + U.card < p.ctx.height := by
      unfold pumpHeightBound at hht
      have : p.holeDepth ≤ U.card := by omega
      change p.ctx.holeDepth ≤ U.card at this
      change 2 * U.card < p.ctx.height at hht
      omega
    rcases ctxExciseSideOfHeightGt p.ctx hU hside with
      ⟨c', D, q, hdepEq, hsz, hpv, hc'U, hqU⟩
    have hc'pos : 0 < c'.size := by
      have hpdep : 0 < p.ctx.holeDepth := (p.ctx.size_pos_iff_holeDepth_pos).mp p.nonempty
      rw [← hdepEq] at hpdep
      exact (c'.size_pos_iff_holeDepth_pos).mpr hpdep
    exact ⟨⟨c', hc'pos⟩, D, q, hsz, hpv, hc'U, hqU⟩

/-- Every proper `U`-pump decomposes into a finite list of bounded-height `U`-pumps
(`height ≤ pumpHeightBound U`, `interiorNTs ⊆ U`) whose Parikh vectors sum to `p.parikhVec`. -/
theorem pumpDecomposeBounded {k : ℕ} {V : Type} [DecidableEq V]
    {G : ParikhCFG k V} {U : Finset V} :
    ∀ (sz : ℕ) {A : V} (p : PumpTree G A), p.size ≤ sz → p.interiorNTs ⊆ U →
      ∃ ps : List (Σ B : V, PumpTree G B),
        (∀ x ∈ ps, x.2.height ≤ pumpHeightBound U ∧ x.2.interiorNTs ⊆ U) ∧
        p.parikhVec = (ps.map (fun x => x.2.parikhVec)).sum := by
  intro sz
  induction sz with
  | zero =>
      intro A p hsz _
      have := p.nonempty
      change 0 < p.size at this
      omega
  | succ sz ih =>
      intro A p hsz hU
      by_cases hht : p.height ≤ pumpHeightBound U
      · refine ⟨[⟨A, p⟩], ?_, by simp⟩
        intro x hx
        rw [List.mem_singleton.mp hx]
        exact ⟨hht, hU⟩
      · have hgt : pumpHeightBound U < p.height := by omega
        rcases pumpSplitOfHeightGt p hU hgt with ⟨p', D, q, hsumSz, hsumPv, hp'U, hqU⟩
        have hp'pos : 0 < p'.size := p'.nonempty
        have hqpos : 0 < q.size := q.nonempty
        have hp'le : p'.size ≤ sz := by omega
        have hqle : q.size ≤ sz := by omega
        rcases ih p' hp'le hp'U with ⟨ps₁, hps₁, hpv₁⟩
        rcases ih q hqle hqU with ⟨ps₂, hps₂, hpv₂⟩
        refine ⟨ps₁ ++ ps₂, ?_, ?_⟩
        · intro x hx
          rcases List.mem_append.mp hx with h1 | h2
          · exact hps₁ x h1
          · exact hps₂ x h2
        · rw [List.map_append, List.sum_append, ← hpv₁, ← hpv₂, hsumPv]

/-- Forward direction of Parikh's Tree Decomposition Lemma: every parse tree `t` with
`t.interiorNTs = U` decomposes into a base tree `t₀` of height `≤ baseHeightBound U` with
`t₀.interiorNTs = U` plus a finite list of bounded `U`-pumps (`height ≤ pumpHeightBound U`,
`interiorNTs ⊆ U`) whose Parikh vectors add to `parikhVec t.yield`. -/
theorem parikh66_tree_decomposition_forward {k : ℕ} {V : Type} [DecidableEq V]
    {G : ParikhCFG k V} {U : Finset V} :
    ∀ (sz : ℕ) {A : V} (t : ParseTree G A), t.size ≤ sz → t.interiorNTs = U →
      ∃ (t₀ : ParseTree G A) (ps : List (Σ B : V, PumpTree G B)),
        t₀.height ≤ baseHeightBound U ∧
        t₀.interiorNTs = U ∧
        (∀ x ∈ ps, x.2.height ≤ pumpHeightBound U ∧ x.2.interiorNTs ⊆ U) ∧
        parikhVec t.yield = parikhVec t₀.yield + (ps.map (fun x => x.2.parikhVec)).sum := by
  intro sz
  induction sz with
  | zero =>
      intro A t hsz _
      have := t.size_pos
      omega
  | succ sz ih =>
      intro A t hsz hU
      by_cases hht : t.height ≤ baseHeightBound U
      · exact ⟨t, [], hht, hU, by simp, by simp⟩
      · have hgt : baseHeightBound U < t.height := by omega
        rcases exists_interiorNT_preserving_pump t hU hgt with ⟨B, c, p, sub, hplug, ht'U⟩
        let t' : ParseTree G A := c.plug sub
        have hpU : p.interiorNTs ⊆ U := by
          intro x hx
          rw [← hU, ← hplug, TreeCtx.interiorNTs_plug, TreeCtx.interiorNTs_plug]
          exact Finset.mem_union_right _ (Finset.mem_union_left _ hx)
        have ht'sz : t'.size ≤ sz := by
          have hszEq : t.size = t'.size + p.size := by
            rw [← hplug]
            simp only [t', TreeCtx.size_plug, PumpTree.size]
            omega
          have hppos : 0 < p.size := p.nonempty
          omega
        rcases ih t' ht'sz ht'U with ⟨t₀, ps₁, ht₀ht, ht₀U, hps₁, hpv₁⟩
        rcases pumpDecomposeBounded p.size p (le_refl _) hpU with ⟨ps₂, hps₂, hpv₂⟩
        refine ⟨t₀, ps₁ ++ ps₂, ht₀ht, ht₀U, ?_, ?_⟩
        · intro x hx
          rcases List.mem_append.mp hx with h1 | h2
          · exact hps₁ x h1
          · exact hps₂ x h2
        · have hpvT : parikhVec t.yield = parikhVec t'.yield + p.parikhVec := by
            rw [← hplug]
            simp only [t', parikhVec_plug, PumpTree.parikhVec]
            abel
          rw [hpvT, hpv₁, hpv₂, List.map_append, List.sum_append, add_assoc]

/-- Iteratively graft a finite list of pump trees into a parse tree `t₀`. -/
def graftPumpList {k : ℕ} {V : Type} [DecidableEq V] {G : ParikhCFG k V} {A : V}
    (t₀ : ParseTree G A) : List (Σ B : V, PumpTree G B) → ParseTree G A
  | [] => t₀
  | ⟨_, p⟩ :: ps => graftPump (graftPumpList t₀ ps) p

/-- Backward direction of Parikh's Tree Decomposition Lemma: grafting any finite list of `U`-pumps
into a base tree `t₀` with `t₀.interiorNTs = U` produces a valid parse tree with `interiorNTs = U`
(hence `⊆ U`) and exact additive Parikh vector. -/
theorem parikh66_tree_decomposition_backward {k : ℕ} {V : Type} [DecidableEq V]
    {G : ParikhCFG k V} {A : V} {U : Finset V}
    (t₀ : ParseTree G A) (ht₀ : t₀.interiorNTs = U)
    (ps : List (Σ B : V, PumpTree G B))
    (hps : ∀ x ∈ ps, x.2.interiorNTs ⊆ U) :
    (graftPumpList t₀ ps).interiorNTs = U ∧
      parikhVec (graftPumpList t₀ ps).yield =
        parikhVec t₀.yield + (ps.map (fun x => x.2.parikhVec)).sum := by
  induction ps with
  | nil =>
      exact ⟨ht₀, by simp [graftPumpList]⟩
  | cons x ps ih =>
      rcases x with ⟨B, p⟩
      have hpU : p.interiorNTs ⊆ U := hps ⟨B, p⟩ (List.mem_cons_self ..)
      have hps' : ∀ y ∈ ps, y.2.interiorNTs ⊆ U :=
        fun y hy => hps y (List.mem_cons_of_mem _ hy)
      rcases ih hps' with ⟨hnts, hpv⟩
      have hB : B ∈ (graftPumpList t₀ ps).interiorNTs := by
        rw [hnts]
        exact hpU p.ctx.root_mem_interiorNTs
      refine ⟨?_, ?_⟩
      · simp only [graftPumpList]
        rw [interiorNTs_graftPump _ p hB, hnts]
        exact Finset.union_eq_left.mpr hpU
      · simp only [graftPumpList, List.map_cons, List.sum_cons]
        rw [parikhVec_graftPump _ p hB, hpv]
        abel

/-- **Parikh's Tree Decomposition Lemma (Parikh 1966):** for every subset `U ⊆ V` of nonterminals
and root `A`, a Parikh vector `v` is realized by a parse tree `t : ParseTree G A` with
`t.interiorNTs = U` if and only if `v` equals `parikhVec t₀.yield` plus the Parikh sum of a finite
list of bounded-height `U`-pumps for some base tree `t₀` with `t₀.height ≤ baseHeightBound U` and
`t₀.interiorNTs = U`. -/
theorem parikh66_tree_decomposition {k : ℕ} {V : Type} [DecidableEq V]
    {G : ParikhCFG k V} {A : V} {U : Finset V} {v : ParikhVec k} :
    (∃ t : ParseTree G A, t.interiorNTs = U ∧ parikhVec t.yield = v) ↔
      ∃ (t₀ : ParseTree G A) (ps : List (Σ B : V, PumpTree G B)),
        t₀.height ≤ baseHeightBound U ∧
        t₀.interiorNTs = U ∧
        (∀ x ∈ ps, x.2.height ≤ pumpHeightBound U ∧ x.2.interiorNTs ⊆ U) ∧
        v = parikhVec t₀.yield + (ps.map (fun x => x.2.parikhVec)).sum := by
  constructor
  · rintro ⟨t, hU, rfl⟩
    exact parikh66_tree_decomposition_forward t.size t (le_refl _) hU
  · rintro ⟨t₀, ps, _, ht₀U, hps, rfl⟩
    have hpsSub : ∀ x ∈ ps, x.2.interiorNTs ⊆ U := fun x hx => (hps x hx).2
    rcases parikh66_tree_decomposition_backward t₀ ht₀U ps hpsSub with ⟨hnts, hpv⟩
    exact ⟨graftPumpList t₀ ps, hnts, hpv⟩

/-! ## Section 3: Explicit Finite Semilinear Basis `cfgSemilinearBasis G` -/

/-- One step of enumerating `(interiorNTs, parikhVec)` pairs for parse forests matching `rhs`,
given the finite enumeration `treesAtH` of subtrees at height bound `H`. -/
def boundedForestWithNTsStep {k : ℕ} {V : Type} [DecidableEq V]
    (treesAtH : V → Finset (Finset V × ParikhVec k)) :
    List (GrammarSymbol k V) → Finset (Finset V × ParikhVec k)
  | [] => {(∅, 0)}
  | .term a :: rest =>
      (boundedForestWithNTsStep treesAtH rest).image (fun p => (p.1, singleVec a + p.2))
  | .nonterm B :: rest =>
      (treesAtH B ×ˢ boundedForestWithNTsStep treesAtH rest).image
        (fun p => (p.1.1 ∪ p.2.1, p.1.2 + p.2.2))

/-- Exact finite enumeration of `(t.interiorNTs, parikhVec t.yield)` for all `ParseTree G A` of
height at most `H`. -/
def boundedTreesWithNTs {k : ℕ} {V : Type} [DecidableEq V]
    (G : ParikhCFG k V) : ℕ → V → Finset (Finset V × ParikhVec k)
  | 0, _ => ∅
  | H + 1, A =>
      G.prods.toFinset.biUnion fun prod =>
        if prod.lhs = A then
          (boundedForestWithNTsStep (boundedTreesWithNTs G H) prod.rhs).image
            (fun p => (insert A p.1, p.2))
        else ∅

/-- Characterization of `boundedForestWithNTsStep` assuming exactness of `treesAtH`. -/
theorem mem_boundedForestWithNTsStep {k : ℕ} {V : Type} [DecidableEq V]
    {G : ParikhCFG k V} {H : ℕ} {treesAtH : V → Finset (Finset V × ParikhVec k)}
    (htrees : ∀ (B : V) (nts : Finset V) (v : ParikhVec k),
      (nts, v) ∈ treesAtH B ↔
        ∃ t : ParseTree G B, t.height ≤ H ∧ t.interiorNTs = nts ∧ parikhVec t.yield = v)
    (rhs : List (GrammarSymbol k V)) (nts : Finset V) (v : ParikhVec k) :
    (nts, v) ∈ boundedForestWithNTsStep treesAtH rhs ↔
      ∃ f : ParseForest G rhs, f.height ≤ H ∧ f.interiorNTs = nts ∧ parikhVec f.yield = v := by
  induction rhs generalizing nts v with
  | nil =>
      simp only [boundedForestWithNTsStep, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨.nil, Nat.zero_le _, rfl, rfl⟩
      · rintro ⟨f, _, hnts, hpv⟩
        cases f with
        | nil => exact ⟨hnts.symm, hpv.symm⟩
  | cons sym rest ih =>
      cases sym with
      | term a =>
          simp only [boundedForestWithNTsStep, Finset.mem_image, Prod.exists]
          constructor
          · rintro ⟨nts', v', hmem, heq⟩
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            rcases (ih nts' v').mp hmem with ⟨tl, hht, hnts, hpv⟩
            exact ⟨.consTerm tl, hht, hnts, by simp [ParseForest.yield, hpv]⟩
          · rintro ⟨f, hht, hnts, hpv⟩
            cases f with
            | consTerm tl =>
                refine ⟨tl.interiorNTs, parikhVec tl.yield, ?_, ?_⟩
                · exact (ih _ _).mpr ⟨tl, hht, rfl, rfl⟩
                · exact Prod.ext hnts (by simpa [ParseForest.yield] using hpv)
      | nonterm B =>
          simp only [boundedForestWithNTsStep, Finset.mem_image, Finset.mem_product, Prod.exists]
          constructor
          · rintro ⟨n₁, v₁, n₂, v₂, ⟨h1, h2⟩, heq⟩
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            rcases (htrees B n₁ v₁).mp h1 with ⟨hd, hht1, hnts1, hpv1⟩
            rcases (ih n₂ v₂).mp h2 with ⟨tl, hht2, hnts2, hpv2⟩
            refine ⟨.consNonterm hd tl, max_le hht1 hht2, ?_, ?_⟩
            · simp [ParseForest.interiorNTs, hnts1, hnts2]
            · simp [ParseForest.yield, hpv1, hpv2]
          · rintro ⟨f, hht, hnts, hpv⟩
            cases f with
            | consNonterm hd tl =>
                simp only [ParseForest.height, max_le_iff] at hht
                refine ⟨hd.interiorNTs, parikhVec hd.yield, tl.interiorNTs, parikhVec tl.yield,
                  ⟨(htrees B _ _).mpr ⟨hd, hht.1, rfl, rfl⟩,
                   (ih _ _).mpr ⟨tl, hht.2, rfl, rfl⟩⟩, ?_⟩
                exact Prod.ext hnts (by simpa [ParseForest.yield] using hpv)

/-- `boundedTreesWithNTs G H A` enumerates the exact `(interiorNTs, parikhVec)` pairs of all
`ParseTree G A` of height `≤ H`. -/
theorem mem_boundedTreesWithNTs {k : ℕ} {V : Type} [DecidableEq V]
    (G : ParikhCFG k V) :
    ∀ (H : ℕ) (A : V) (nts : Finset V) (v : ParikhVec k),
      (nts, v) ∈ boundedTreesWithNTs G H A ↔
        ∃ t : ParseTree G A, t.height ≤ H ∧ t.interiorNTs = nts ∧ parikhVec t.yield = v := by
  intro H
  induction H with
  | zero =>
      intro A nts v
      simp only [boundedTreesWithNTs, Finset.notMem_empty, false_iff, not_exists, not_and]
      intro t hht _ _
      have := t.height_pos
      omega
  | succ H ih =>
      intro A nts v
      simp only [boundedTreesWithNTs, Finset.mem_biUnion, List.mem_toFinset]
      constructor
      · rintro ⟨prod, hprod, hmem⟩
        by_cases hlhs : prod.lhs = A
        · simp only [hlhs, ↓reduceIte, Finset.mem_image, Prod.exists] at hmem
          rcases hmem with ⟨nts', v', hf, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          rcases (mem_boundedForestWithNTsStep ih prod.rhs nts' v').mp hf with
            ⟨ch, hht, hnts, hpv⟩
          have hrule : CFGProd.mk A prod.rhs ∈ G.prods := by
            rcases prod with ⟨lhs, rhs⟩
            dsimp at hlhs
            subst hlhs
            exact hprod
          refine ⟨.node hrule ch, Nat.succ_le_succ hht, ?_, hpv⟩
          simp [ParseTree.interiorNTs, hnts]
        · simp [hlhs] at hmem
      · rintro ⟨t, hht, hnts, hpv⟩
        cases t with
        | node hrule ch =>
            rename_i rhs
            refine ⟨CFGProd.mk A rhs, hrule, ?_⟩
            simp only [↓reduceIte, Finset.mem_image, Prod.exists]
            refine ⟨ch.interiorNTs, parikhVec ch.yield, ?_, ?_⟩
            · exact (mem_boundedForestWithNTsStep ih rhs _ _).mpr
                ⟨ch, Nat.le_of_succ_le_succ hht, rfl, rfl⟩
            · exact Prod.ext hnts hpv

/-- One step of enumerating `(interiorNTs, parikhVec)` pairs for `ForestCtx G B rhs`, given the
`H`-bounded tree-context and parse-tree tables. -/
def boundedForestCtxWithNTsStep {k : ℕ} {V : Type} [DecidableEq V]
    (ctxAtH : V → Finset (Finset V × ParikhVec k × Bool))
    (treesAtH : V → Finset (Finset V × ParikhVec k)) :
    List (GrammarSymbol k V) → Finset (Finset V × ParikhVec k)
  | [] => ∅
  | .term a :: rest =>
      (boundedForestCtxWithNTsStep ctxAtH treesAtH rest).image (fun p => (p.1, singleVec a + p.2))
  | .nonterm X :: rest =>
      ((ctxAtH X ×ˢ boundedForestWithNTsStep treesAtH rest).image
        (fun p => (p.1.1 ∪ p.2.1, p.1.2.1 + p.2.2))) ∪
      ((treesAtH X ×ˢ boundedForestCtxWithNTsStep ctxAtH treesAtH rest).image
        (fun p => (p.1.1 ∪ p.2.1, p.1.2 + p.2.2)))

/-- Exact finite enumeration of `(c.interiorNTs, c.parikhVec, decide (0 < c.size))` for all
`TreeCtx G B A` of height at most `H`. -/
def boundedCtxWithNTs {k : ℕ} {V : Type} [DecidableEq V]
    (G : ParikhCFG k V) : ℕ → V → V → Finset (Finset V × ParikhVec k × Bool)
  | 0, B, A =>
      if A = B then {({B}, 0, false)} else ∅
  | H + 1, B, A =>
      (if A = B then {({B}, 0, false)} else ∅) ∪
      G.prods.toFinset.biUnion fun prod =>
        if prod.lhs = A then
          (boundedForestCtxWithNTsStep (boundedCtxWithNTs G H B)
            (boundedTreesWithNTs G H) prod.rhs).image
            (fun p => (insert A p.1, p.2, true))
        else ∅

/-- Characterization of `boundedForestCtxWithNTsStep` assuming exactness of `ctxAtH` and
`treesAtH`. -/
theorem mem_boundedForestCtxWithNTsStep {k : ℕ} {V : Type} [DecidableEq V]
    {G : ParikhCFG k V} {H : ℕ} {B : V}
    {ctxAtH : V → Finset (Finset V × ParikhVec k × Bool)}
    {treesAtH : V → Finset (Finset V × ParikhVec k)}
    (hctx : ∀ (X : V) (nts : Finset V) (v : ParikhVec k) (pos : Bool),
      (nts, v, pos) ∈ ctxAtH X ↔
        ∃ c : TreeCtx G B X,
          c.height ≤ H ∧ c.interiorNTs = nts ∧ c.parikhVec = v ∧ decide (0 < c.size) = pos)
    (htrees : ∀ (X : V) (nts : Finset V) (v : ParikhVec k),
      (nts, v) ∈ treesAtH X ↔
        ∃ t : ParseTree G X, t.height ≤ H ∧ t.interiorNTs = nts ∧ parikhVec t.yield = v)
    (rhs : List (GrammarSymbol k V)) (nts : Finset V) (v : ParikhVec k) :
    (nts, v) ∈ boundedForestCtxWithNTsStep ctxAtH treesAtH rhs ↔
      ∃ fc : ForestCtx G B rhs,
        fc.height ≤ H ∧ fc.interiorNTs = nts ∧ forestCtxParikhVec fc = v := by
  induction rhs generalizing nts v with
  | nil =>
      simp only [boundedForestCtxWithNTsStep, Finset.notMem_empty, false_iff, not_exists]
      intro fc
      nomatch fc
  | cons sym rest ih =>
      cases sym with
      | term a =>
          simp only [boundedForestCtxWithNTsStep, Finset.mem_image, Prod.exists]
          constructor
          · rintro ⟨nts', v', hmem, heq⟩
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            rcases (ih nts' v').mp hmem with ⟨tl, hht, hnts, hpv⟩
            refine ⟨.consTerm tl, hht, hnts, ?_⟩
            simp only [forestCtxParikhVec, ForestCtx.yieldLeft, ForestCtx.yieldRight,
              parikhVec_cons] at hpv ⊢
            rw [← hpv, add_assoc]
          · rintro ⟨fc, hht, hnts, hpv⟩
            cases fc with
            | consTerm tl =>
                refine ⟨tl.interiorNTs, forestCtxParikhVec tl, (ih _ _).mpr ⟨tl, hht, rfl, rfl⟩, ?_⟩
                apply Prod.ext hnts
                simp only [forestCtxParikhVec, ForestCtx.yieldLeft, ForestCtx.yieldRight,
                  parikhVec_cons] at hpv ⊢
                rw [← hpv, add_assoc]
      | nonterm X =>
          simp only [boundedForestCtxWithNTsStep, Finset.mem_union, Finset.mem_image,
            Finset.mem_product, Prod.exists]
          constructor
          · rintro (⟨n₁, v₁, pos, n₂, v₂, ⟨h1, h2⟩, heq⟩ | ⟨n₁, v₁, n₂, v₂, ⟨h1, h2⟩, heq⟩)
            · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
              rcases (hctx X n₁ v₁ pos).mp h1 with ⟨hd, hht1, hnts1, hpv1, _⟩
              rcases (mem_boundedForestWithNTsStep htrees rest n₂ v₂).mp h2 with
                ⟨tl, hht2, hnts2, hpv2⟩
              refine ⟨.consHere hd tl, max_le hht1 hht2, ?_, ?_⟩
              · simp [ForestCtx.interiorNTs, hnts1, hnts2]
              · simp only [forestCtxParikhVec, ForestCtx.yieldLeft, ForestCtx.yieldRight,
                  parikhVec_append]
                rw [← hpv1, ← hpv2]
                simp only [TreeCtx.parikhVec]
                abel
            · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
              rcases (htrees X n₁ v₁).mp h1 with ⟨hd, hht1, hnts1, hpv1⟩
              rcases (ih n₂ v₂).mp h2 with ⟨tl, hht2, hnts2, hpv2⟩
              refine ⟨.consThere hd tl, max_le hht1 hht2, ?_, ?_⟩
              · simp [ForestCtx.interiorNTs, hnts1, hnts2]
              · simp only [forestCtxParikhVec, ForestCtx.yieldLeft, ForestCtx.yieldRight,
                  parikhVec_append]
                rw [← hpv1, ← hpv2]
                simp only [forestCtxParikhVec]
                abel
          · rintro ⟨fc, hht, hnts, hpv⟩
            cases fc with
            | consHere hd tl =>
                left
                simp only [ForestCtx.height, max_le_iff] at hht
                refine ⟨hd.interiorNTs, hd.parikhVec, decide (0 < hd.size),
                  tl.interiorNTs, parikhVec tl.yield,
                  ⟨(hctx X _ _ _).mpr ⟨hd, hht.1, rfl, rfl, rfl⟩,
                   (mem_boundedForestWithNTsStep htrees rest _ _).mpr ⟨tl, hht.2, rfl, rfl⟩⟩, ?_⟩
                apply Prod.ext hnts
                simp only [forestCtxParikhVec, ForestCtx.yieldLeft, ForestCtx.yieldRight,
                  TreeCtx.parikhVec, parikhVec_append] at hpv ⊢
                rw [← hpv]
                abel
            | consThere hd tl =>
                right
                simp only [ForestCtx.height, max_le_iff] at hht
                refine ⟨hd.interiorNTs, parikhVec hd.yield, tl.interiorNTs, forestCtxParikhVec tl,
                  ⟨(htrees X _ _).mpr ⟨hd, hht.1, rfl, rfl⟩,
                   (ih _ _).mpr ⟨tl, hht.2, rfl, rfl⟩⟩, ?_⟩
                apply Prod.ext hnts
                simp only [forestCtxParikhVec, ForestCtx.yieldLeft, ForestCtx.yieldRight,
                  parikhVec_append] at hpv ⊢
                rw [← hpv]
                abel

/-- `boundedCtxWithNTs G H B A` enumerates the exact `(interiorNTs, parikhVec, 0 < size)` triples
of all `TreeCtx G B A` of height `≤ H`. -/
theorem mem_boundedCtxWithNTs {k : ℕ} {V : Type} [DecidableEq V]
    (G : ParikhCFG k V) (B : V) :
    ∀ (H : ℕ) (A : V) (nts : Finset V) (v : ParikhVec k) (pos : Bool),
      (nts, v, pos) ∈ boundedCtxWithNTs G H B A ↔
        ∃ c : TreeCtx G B A,
          c.height ≤ H ∧ c.interiorNTs = nts ∧ c.parikhVec = v ∧ decide (0 < c.size) = pos := by
  intro H
  induction H with
  | zero =>
      intro A nts v pos
      simp only [boundedCtxWithNTs]
      by_cases hAB : A = B
      · subst hAB
        simp only [↓reduceIte, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, rfl, rfl⟩
          exact ⟨.hole, le_refl _, rfl, by simp [TreeCtx.parikhVec, TreeCtx.yieldLeft,
            TreeCtx.yieldRight], rfl⟩
        · rintro ⟨c, hht, hnts, hpv, hpos⟩
          cases c with
          | hole =>
              refine ⟨hnts.symm, ?_, hpos.symm⟩
              simpa [TreeCtx.parikhVec, TreeCtx.yieldLeft, TreeCtx.yieldRight] using hpv.symm
          | node _ _ =>
              simp [TreeCtx.height] at hht
      · simp only [hAB, ↓reduceIte, Finset.notMem_empty, false_iff, not_exists, not_and]
        intro c hht _ _ _
        cases c with
        | hole => exact absurd rfl hAB
        | node _ _ => simp [TreeCtx.height] at hht
  | succ H ih =>
      intro A nts v pos
      simp only [boundedCtxWithNTs, Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset]
      constructor
      · rintro (hhole | ⟨prod, hprod, hmem⟩)
        · by_cases hAB : A = B
          · subst hAB
            simp only [↓reduceIte, Finset.mem_singleton, Prod.mk.injEq] at hhole
            rcases hhole with ⟨rfl, rfl, rfl⟩
            exact ⟨.hole, Nat.zero_le _, rfl,
              by simp [TreeCtx.parikhVec, TreeCtx.yieldLeft, TreeCtx.yieldRight], rfl⟩
          · simp [hAB] at hhole
        · by_cases hlhs : prod.lhs = A
          · simp only [hlhs, ↓reduceIte, Finset.mem_image, Prod.exists] at hmem
            rcases hmem with ⟨nts', v', hfc, heq⟩
            rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
            rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
            rcases (mem_boundedForestCtxWithNTsStep ih (mem_boundedTreesWithNTs G H)
              prod.rhs nts' v').mp hfc with ⟨ch, hht, hnts, hpv⟩
            have hrule : CFGProd.mk A prod.rhs ∈ G.prods := by
              rcases prod with ⟨lhs, rhs⟩
              dsimp at hlhs
              subst hlhs
              exact hprod
            refine ⟨.node hrule ch, Nat.succ_le_succ hht, ?_, hpv, ?_⟩
            · simp [TreeCtx.interiorNTs, hnts]
            · simp [TreeCtx.size]
          · simp [hlhs] at hmem
      · rintro ⟨c, hht, hnts, hpv, hpos⟩
        cases c with
        | hole =>
            left
            simp only [↓reduceIte, Finset.mem_singleton, Prod.mk.injEq]
            refine ⟨hnts.symm, ?_, hpos.symm⟩
            simpa [TreeCtx.parikhVec, TreeCtx.yieldLeft, TreeCtx.yieldRight] using hpv.symm
        | node hrule ch =>
            rename_i rhs
            right
            refine ⟨CFGProd.mk A rhs, hrule, ?_⟩
            simp only [↓reduceIte, Finset.mem_image, Prod.exists]
            refine ⟨ch.interiorNTs, forestCtxParikhVec ch, ?_, ?_⟩
            · exact (mem_boundedForestCtxWithNTsStep ih (mem_boundedTreesWithNTs G H) rhs _ _).mpr
                ⟨ch, Nat.le_of_succ_le_succ hht, rfl, rfl⟩
            · refine Prod.ext hnts (Prod.ext hpv ?_)
              simpa [TreeCtx.size] using hpos

/-- Explicit finite set of base Parikh vectors for start trees with `interiorNTs = U` and
height `≤ baseHeightBound U`. -/
def baseVectors {k : ℕ} {V : Type} [DecidableEq V]
    (G : ParikhCFG k V) (U : Finset V) : Finset (ParikhVec k) :=
  ((boundedTreesWithNTs G (baseHeightBound U) G.start).filter (fun p => p.1 = U)).image Prod.snd

/-- Membership characterization for `baseVectors G U`. -/
theorem mem_baseVectors {k : ℕ} {V : Type} [DecidableEq V]
    (G : ParikhCFG k V) (U : Finset V) (v : ParikhVec k) :
    v ∈ baseVectors G U ↔
      ∃ t : ParseTree G G.start,
        t.height ≤ baseHeightBound U ∧ t.interiorNTs = U ∧ parikhVec t.yield = v := by
  simp only [baseVectors, Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨nts, w, ⟨hmem, rfl⟩, rfl⟩
    exact (mem_boundedTreesWithNTs G _ G.start nts w).mp hmem
  · rintro ⟨t, hht, hnts, hpv⟩
    exact ⟨U, v, ⟨(mem_boundedTreesWithNTs G _ G.start U v).mpr ⟨t, hht, hnts, hpv⟩, rfl⟩, rfl⟩

/-- Explicit finite set of period Parikh vectors for bounded-height proper `U`-pumps
(`height ≤ pumpHeightBound U`, `interiorNTs ⊆ U`). -/
def periodVectors {k : ℕ} {V : Type} [DecidableEq V]
    (G : ParikhCFG k V) (U : Finset V) : Finset (ParikhVec k) :=
  U.biUnion fun B =>
    ((boundedCtxWithNTs G (pumpHeightBound U) B B).filter
      (fun p => p.2.2 = true ∧ p.1 ⊆ U)).image (fun p => p.2.1)

/-- Membership characterization for `periodVectors G U`. -/
theorem mem_periodVectors {k : ℕ} {V : Type} [DecidableEq V]
    (G : ParikhCFG k V) (U : Finset V) (v : ParikhVec k) :
    v ∈ periodVectors G U ↔
      ∃ (B : V) (p : PumpTree G B),
        p.height ≤ pumpHeightBound U ∧ p.interiorNTs ⊆ U ∧ p.parikhVec = v := by
  simp only [periodVectors, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨B, _, nts, w, pos, ⟨hmem, hpos, hsub⟩, rfl⟩
    rcases (mem_boundedCtxWithNTs G B _ B nts w pos).mp hmem with ⟨c, hht, rfl, rfl, hdec⟩
    have hcpos : 0 < c.size := of_decide_eq_true (hdec.trans hpos)
    exact ⟨B, ⟨c, hcpos⟩, hht, hsub, rfl⟩
  · rintro ⟨B, p, hht, hsub, rfl⟩
    have hBU : B ∈ U := hsub p.ctx.root_mem_interiorNTs
    refine ⟨B, hBU, p.interiorNTs, p.parikhVec, true, ⟨?_, rfl, hsub⟩, rfl⟩
    exact (mem_boundedCtxWithNTs G B _ B _ _ true).mpr
      ⟨p.ctx, hht, rfl, rfl, decide_eq_true p.nonempty⟩

/-- Explicit finite semilinear basis of a context-free grammar `G`, formed by taking every
subset `U ⊆ V` containing `G.start` and pairing each bounded base vector `b ∈ baseVectors G U`
with the bounded period set `periodVectors G U`. -/
def cfgSemilinearBasis {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (G : ParikhCFG k V) : SemilinearSet k :=
  ((Finset.univ : Finset (Finset V)).filter (fun U => G.start ∈ U)).biUnion fun U =>
    (baseVectors G U).image (fun b => LinearSet.mk b (periodVectors G U))

/-- Exact finite linear-set decomposition of `parikhImage G` via `cfgSemilinearBasis G`. -/
theorem parikhImage_eq_cfgSemilinearBasis {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (G : ParikhCFG k V) :
    parikhImage G = (cfgSemilinearBasis G).toSet := by
  ext v
  rw [mem_parikhImage_iff, SemilinearSet.mem_toSet]
  simp only [cfgSemilinearBasis, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image]
  constructor
  · rintro ⟨t, rfl⟩
    let U := t.interiorNTs
    have hstart : G.start ∈ U := t.root_mem_interiorNTs
    rcases parikh66_tree_decomposition_forward t.size t (le_refl _) rfl with
      ⟨t₀, ps, ht₀ht, ht₀U, hps, hpv⟩
    refine ⟨⟨parikhVec t₀.yield, periodVectors G U⟩,
      ⟨U, hstart, parikhVec t₀.yield, (mem_baseVectors G U _).mpr ⟨t₀, ht₀ht, ht₀U, rfl⟩, rfl⟩,
      ?_⟩
    rw [LinearSet.mem_toSet_iff_exists_list]
    refine ⟨ps.map (fun x => x.2.parikhVec), ?_, hpv⟩
    intro q hq
    rcases List.mem_map.mp hq with ⟨⟨B, p⟩, hpMem, rfl⟩
    rcases hps ⟨B, p⟩ hpMem with ⟨hpht, hpU⟩
    exact (mem_periodVectors G U _).mpr ⟨B, p, hpht, hpU, rfl⟩
  · rintro ⟨L, ⟨U, _, b, hb, rfl⟩, hv⟩
    rcases (mem_baseVectors G U b).mp hb with ⟨t₀, _, ht₀U, rfl⟩
    rw [LinearSet.mem_toSet_iff_exists_list] at hv
    rcases hv with ⟨qs, hqs, rfl⟩
    have hlift : ∀ (rs : List (ParikhVec k)), (∀ r ∈ rs, r ∈ periodVectors G U) →
        ∃ ps : List (Σ B : V, PumpTree G B),
          (∀ x ∈ ps, x.2.interiorNTs ⊆ U) ∧ rs = ps.map (fun x => x.2.parikhVec) := by
      intro rs
      induction rs with
      | nil => intro _; exact ⟨[], by simp, rfl⟩
      | cons r rs ih =>
          intro hrs
          rcases (mem_periodVectors G U r).mp (hrs r (List.mem_cons_self ..)) with
            ⟨B, p, _, hpU, hpv⟩
          rcases ih (fun s hs => hrs s (List.mem_cons_of_mem _ hs)) with ⟨ps, hps, heq⟩
          refine ⟨⟨B, p⟩ :: ps, ?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact hpU
            · exact hps x hx'
          · simp [hpv, heq]
    rcases hlift qs hqs with ⟨ps, hps, rfl⟩
    rcases parikh66_tree_decomposition_backward t₀ ht₀U ps hps with ⟨_, hpv⟩
    exact ⟨graftPumpList t₀ ps, hpv⟩

end PNP.Parikh66TreeDecompositionCore

