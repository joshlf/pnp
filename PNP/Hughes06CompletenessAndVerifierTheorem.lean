/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Hughes06SkewFibAndSoundnessCore
import PNP.FregeTreeAndDepthCore
import PNP.DeepInferenceCalculusOfStructuresCore

/-!
# Hughes (2006) Combinatorial Proofs: Completeness, Bridges, and Cook–Reckhow Verifier

This module formalizes Sections 2 and 6 (Lemma 1, Theorem 4 Combinatorial Completeness,
Theorem 2, Theorem 1, bridges to Frege/`KS`/`SKS`, and the polynomial-time Cook–Reckhow verifier
via Kotzig fusion decompositions) of Dominic J. D. Hughes, *"Proofs Without Syntax"*,
*Annals of Mathematics* 164(3):1065–1076 (2006).

Key components:
1. **Syntax-to-graph translation & Lemma 1:** polarity-aware NNF compilation `ksOfBForm`,
   binary tree positions `TreePos`, `graphOfKSForm`, `graphOfBForm`, exact De Morgan graph
   duality (`graphOfKSForm_dual_eq_compl`), `IsCombProp (graphOfKSForm φ)`, and `Lemma 1`
   (`ksForm_valid_iff_graph_true`, `bForm_valid_iff_graph_true`).
2. **Combinatorial completeness (`Theorem 4`, `Theorem 2`, `Theorem 1`):** constructive proof of
   `combProof_complete` using Seinsche splitting, `Lemma 9` (`join_union_true_iff`), `Lemma 7`
   (`fusion_preserves_nice`), and `Theorem 3` (`combProof_sound`), yielding `combProp_true_iff_combProof`,
   `ksForm_taut_iff_combProof`, `bForm_taut_iff_combProof`, and two-way bridges with `TreeFregeProof`,
   `DAGFregeProof`, `KSProof`, `KSPlusProof`, `CutFreeSKSProof`, and `SKSProof`.
3. **Constructive Cook–Reckhow polynomial-time verifier (`[Hughes06-E4]`):** `HasKotzigFusionDecomp`,
   equivalence `isNice_iff_hasKotzigFusionDecomp`, computable polynomial-time `checkNicePoly` and
   `verifyCombProof`, and soundness/completeness `verifyCombProof_iff`.
4. **Concrete witnesses & negative controls:** Peirce's Law (`((p ⇒ q) ⇒ p) ⇒ p`) witness, `p ∧ ¬p`
   refutation (`NC-M3`), `P₄` (`NC-M1`), `C₄` (`NC-M2`), `K₂ ∨ K₂` (`NC-M4`), and `{tt, ff}` (`[E1]`).
-/

namespace PNP.Hughes06

open PNP.FregeTreeAndDepth (BForm TreeFregeProof DAGFregeProof treeFrege_sound dagFrege_sound)
open PNP.DeepInference (KSForm KSProof KSPlusProof CutFreeSKSProof SKSProof
  ks_sound ksPlus_sound cutFreeSKS_sound sks_sound ks_complete sks_complete)

/-! ## Section 1: Formula Translations (`BForm ↔ KSForm`), `graphOfKSForm`, and Lemma 1 -/

/-- Polarity-aware compilation of classical `BForm` into negation normal form `KSForm`:
`ksOfBForm true φ` preserves truth, and `ksOfBForm false φ` computes its negation. -/
def ksOfBForm : Bool → BForm → KSForm
  | true, .var n => .pos n
  | false, .var n => .neg n
  | true, .bot => .ff
  | false, .bot => .tt
  | true, .top => .tt
  | false, .top => .ff
  | pol, .neg φ => ksOfBForm (!pol) φ
  | true, .and φ ψ => .and (ksOfBForm true φ) (ksOfBForm true ψ)
  | false, .and φ ψ => .or (ksOfBForm false φ) (ksOfBForm false ψ)
  | true, .or φ ψ => .or (ksOfBForm true φ) (ksOfBForm true ψ)
  | false, .or φ ψ => .and (ksOfBForm false φ) (ksOfBForm false ψ)
  | true, .imp φ ψ => .or (ksOfBForm false φ) (ksOfBForm true ψ)
  | false, .imp φ ψ => .and (ksOfBForm true φ) (ksOfBForm false ψ)

/-- Semantic correctness of `ksOfBForm` under arbitrary truth assignments `α : Nat → Bool`. -/
theorem ksOfBForm_eval (pol : Bool) (φ : BForm) (α : Nat → Bool) :
    (ksOfBForm pol φ).eval α = if pol then φ.bEval α else !(φ.bEval α) := by
  induction φ generalizing pol with
  | var _ | bot | top => cases pol <;> rfl
  | neg φ ih => cases pol <;> dsimp only [ksOfBForm, BForm.bEval] <;> simp [ih]
  | and φ ψ ih₁ ih₂ =>
      cases pol <;> dsimp only [ksOfBForm, KSForm.eval, BForm.bEval]
      · rw [ih₁ false, ih₂ false]; simp
      · rw [ih₁ true, ih₂ true]; simp
  | or φ ψ ih₁ ih₂ =>
      cases pol <;> dsimp only [ksOfBForm, KSForm.eval, BForm.bEval]
      · rw [ih₁ false, ih₂ false]; simp
      · rw [ih₁ true, ih₂ true]; simp
  | imp φ ψ ih₁ ih₂ =>
      cases pol <;> dsimp only [ksOfBForm, KSForm.eval, BForm.bEval]
      · rw [ih₁ true, ih₂ false]; simp [Bool.not_or]
      · rw [ih₁ false, ih₂ true]; simp

/-- A `BForm` is a tautology iff its NNF compilation `ksOfBForm true φ` evaluates to `true` everywhere. -/
theorem bForm_isTautology_iff_ksOfBForm (φ : BForm) :
    φ.IsTautology ↔ ∀ α : Nat → Bool, (ksOfBForm true φ).eval α = true :=
  ⟨fun h α => by rw [ksOfBForm_eval true φ α]; exact h α,
   fun h α => by have h' := h α; rwa [ksOfBForm_eval true φ α] at h'⟩

/-- Tree-addressed vertex positions for formula-derived combinatorial propositions. -/
inductive TreePos : Type where
  | here : TreePos | left : TreePos → TreePos | right : TreePos → TreePos
  deriving DecidableEq, Repr

private def isLeftPos : TreePos → Bool | .left _ => true | _ => false

private theorem nodup_map_left_right (l₁ l₂ : List TreePos) (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) :
    (l₁.map TreePos.left ++ l₂.map TreePos.right).Nodup := by
  rw [List.nodup_append]
  refine ⟨nodup_map_of_inj (fun _ _ h => TreePos.left.inj h) h₁,
    nodup_map_of_inj (fun _ _ h => TreePos.right.inj h) h₂, fun x hx₁ y hy₂ heq => ?_⟩
  obtain ⟨_, _, ha⟩ := List.mem_map.mp hx₁; obtain ⟨_, _, hb⟩ := List.mem_map.mp hy₂
  rw [← ha, ← hb] at heq; cases heq

private def singleAtomGraph (a : Atom) : LabelledCGraph TreePos where
  graph := { verts := [TreePos.here], nodup := nodup_singleton TreePos.here,
             adj := fun _ _ => false, symm := fun _ _ => rfl, loopless := fun _ => rfl }
  label := fun _ => a

private def binCombGraph (isJoin : Bool) (G₁ G₂ : LabelledCGraph TreePos) : LabelledCGraph TreePos where
  graph :=
    { verts := G₁.graph.verts.map .left ++ G₂.graph.verts.map .right
      nodup := nodup_map_left_right G₁.graph.verts G₂.graph.verts G₁.graph.nodup G₂.graph.nodup
      adj
        | .left u, .left v => G₁.graph.adj u v
        | .right u, .right v => G₂.graph.adj u v
        | .left _, .right _ | .right _, .left _ => isJoin
        | _, _ => false
      symm u v := by cases u <;> cases v <;> dsimp only <;> first
        | rfl | exact G₁.graph.symm _ _ | exact G₂.graph.symm _ _
      loopless u := by cases u <;> dsimp only <;> first
        | rfl | exact G₁.graph.loopless _ | exact G₂.graph.loopless _ }
  label | .left p => G₁.label p | .right p => G₂.label p | .here => .ff

/-- Syntax-to-graph translation mapping each `KSForm` to a labelled cograph `LabelledCGraph TreePos`,
turning leaves into singletons, `∨` into disjoint union, and `∧` into complete join. -/
def graphOfKSForm : KSForm → LabelledCGraph TreePos
  | .tt => singleAtomGraph .tt | .ff => singleAtomGraph .ff
  | .pos x => singleAtomGraph (.pos x) | .neg x => singleAtomGraph (.neg x)
  | .and φ ψ => binCombGraph true (graphOfKSForm φ) (graphOfKSForm ψ)
  | .or φ ψ => binCombGraph false (graphOfKSForm φ) (graphOfKSForm ψ)

/-- Syntax-to-graph translation for classical binary formulas `BForm` via `ksOfBForm true`. -/
def graphOfBForm (φ : BForm) : LabelledCGraph TreePos := graphOfKSForm (ksOfBForm true φ)

/-- Every formula graph `graphOfKSForm φ` has a non-empty vertex list. -/
theorem graphOfKSForm_verts_ne : ∀ φ : KSForm, (graphOfKSForm φ).verts ≠ []
  | .tt | .ff | .pos _ | .neg _ => by simp [graphOfKSForm, singleAtomGraph, LabelledCGraph.verts]
  | .and φ ψ | .or φ ψ => fun h0 => by
      have h1 := graphOfKSForm_verts_ne φ
      cases hvs : (graphOfKSForm φ).graph.verts with
      | nil => exact h1 hvs
      | cons _ _ => simp [graphOfKSForm, binCombGraph, LabelledCGraph.verts, hvs] at h0

private theorem mem_binComb_left (b : Bool) (G₁ G₂ : LabelledCGraph TreePos) (p : TreePos) :
    TreePos.left p ∈ (binCombGraph b G₁ G₂).graph.verts ↔ p ∈ G₁.graph.verts := by
  simp only [binCombGraph, List.mem_append, List.mem_map]
  exact ⟨fun h => h.elim (fun ⟨_, ha, he⟩ => TreePos.left.inj he ▸ ha) (fun ⟨_, _, h⟩ => by cases h),
    fun hp => Or.inl ⟨p, hp, rfl⟩⟩

private theorem mem_binComb_right (b : Bool) (G₁ G₂ : LabelledCGraph TreePos) (p : TreePos) :
    TreePos.right p ∈ (binCombGraph b G₁ G₂).graph.verts ↔ p ∈ G₂.graph.verts := by
  simp only [binCombGraph, List.mem_append, List.mem_map]
  exact ⟨fun h => h.elim (fun ⟨_, _, h⟩ => by cases h) (fun ⟨_, ha, he⟩ => TreePos.right.inj he ▸ ha),
    fun hp => Or.inr ⟨p, hp, rfl⟩⟩

private theorem mem_binComb_cases (b : Bool) (G₁ G₂ : LabelledCGraph TreePos) {v : TreePos}
    (hv : v ∈ (binCombGraph b G₁ G₂).graph.verts) :
    (∃ p ∈ G₁.graph.verts, v = .left p) ∨ (∃ q ∈ G₂.graph.verts, v = .right q) := by
  simp only [binCombGraph, List.mem_append, List.mem_map] at hv
  exact hv.elim (fun ⟨a, ha, he⟩ => Or.inl ⟨a, ha, he.symm⟩) (fun ⟨b', hb', he⟩ => Or.inr ⟨b', hb', he.symm⟩)

private theorem binCombGraph_dual_aux (b : Bool) (φ ψ : KSForm)
    (h1 : (graphOfKSForm φ.dual).verts = (graphOfKSForm φ).verts ∧
      (∀ u ∈ (graphOfKSForm φ).verts, (graphOfKSForm φ.dual).label u = ((graphOfKSForm φ).dual).label u) ∧
      (∀ u ∈ (graphOfKSForm φ).verts, ∀ v ∈ (graphOfKSForm φ).verts,
        (graphOfKSForm φ.dual).graph.adj u v = ((graphOfKSForm φ).dual).graph.adj u v))
    (h2 : (graphOfKSForm ψ.dual).verts = (graphOfKSForm ψ).verts ∧
      (∀ u ∈ (graphOfKSForm ψ).verts, (graphOfKSForm ψ.dual).label u = ((graphOfKSForm ψ).dual).label u) ∧
      (∀ u ∈ (graphOfKSForm ψ).verts, ∀ v ∈ (graphOfKSForm ψ).verts,
        (graphOfKSForm ψ.dual).graph.adj u v = ((graphOfKSForm ψ).dual).graph.adj u v)) :
    (binCombGraph (!b) (graphOfKSForm φ.dual) (graphOfKSForm ψ.dual)).verts =
      (binCombGraph b (graphOfKSForm φ) (graphOfKSForm ψ)).verts ∧
    (∀ u ∈ (binCombGraph b (graphOfKSForm φ) (graphOfKSForm ψ)).verts,
      (binCombGraph (!b) (graphOfKSForm φ.dual) (graphOfKSForm ψ.dual)).label u =
        ((binCombGraph b (graphOfKSForm φ) (graphOfKSForm ψ)).dual).label u) ∧
    (∀ u ∈ (binCombGraph b (graphOfKSForm φ) (graphOfKSForm ψ)).verts,
      ∀ v ∈ (binCombGraph b (graphOfKSForm φ) (graphOfKSForm ψ)).verts,
      (binCombGraph (!b) (graphOfKSForm φ.dual) (graphOfKSForm ψ.dual)).graph.adj u v =
        ((binCombGraph b (graphOfKSForm φ) (graphOfKSForm ψ)).dual).graph.adj u v) := by
  refine ⟨by simp [binCombGraph, LabelledCGraph.verts, h1.1, h2.1], fun u hu => ?_, fun u hu v hv => ?_⟩
  · rcases mem_binComb_cases b (graphOfKSForm φ) (graphOfKSForm ψ) hu with ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩
    · simpa [binCombGraph, LabelledCGraph.dual] using h1.2.1 p hp
    · simpa [binCombGraph, LabelledCGraph.dual] using h2.2.1 q hq
  · dsimp only [LabelledCGraph.dual, CGraph.compl]
    by_cases huv : u = v
    · subst huv; simp [(binCombGraph (!b) (graphOfKSForm φ.dual) (graphOfKSForm ψ.dual)).graph.loopless u]
    · rw [beq_false_of_ne huv]
      rcases mem_binComb_cases b (graphOfKSForm φ) (graphOfKSForm ψ) hu with ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩ <;>
      rcases mem_binComb_cases b (graphOfKSForm φ) (graphOfKSForm ψ) hv with ⟨p', hp', rfl⟩ | ⟨q', hq', rfl⟩
      · have ha := h1.2.2 p hp p' hp'; dsimp only [LabelledCGraph.dual, CGraph.compl] at ha
        rw [beq_false_of_ne (fun h => huv (by rw [h]))] at ha; simpa [binCombGraph] using ha
      · cases b <;> rfl
      · cases b <;> rfl
      · have ha := h2.2.2 q hq q' hq'; dsimp only [LabelledCGraph.dual, CGraph.compl] at ha
        rw [beq_false_of_ne (fun h => huv (by rw [h]))] at ha; simpa [binCombGraph] using ha

/-- De Morgan duality on `KSForm` matches graph-complement + label duality on `graphOfKSForm`. -/
theorem graphOfKSForm_dual_eq_compl : ∀ φ : KSForm,
    (graphOfKSForm φ.dual).verts = (graphOfKSForm φ).verts ∧
    (∀ u ∈ (graphOfKSForm φ).verts, (graphOfKSForm φ.dual).label u = ((graphOfKSForm φ).dual).label u) ∧
    (∀ u ∈ (graphOfKSForm φ).verts, ∀ v ∈ (graphOfKSForm φ).verts,
      (graphOfKSForm φ.dual).graph.adj u v = ((graphOfKSForm φ).dual).graph.adj u v)
  | .tt | .ff | .pos _ | .neg _ => ⟨rfl,
      fun u hu => by have h : u = .here := by simpa [graphOfKSForm, singleAtomGraph, LabelledCGraph.verts] using hu
                     subst h; rfl,
      fun u hu v hv => by
        have h1 : u = .here := by simpa [graphOfKSForm, singleAtomGraph, LabelledCGraph.verts] using hu
        have h2 : v = .here := by simpa [graphOfKSForm, singleAtomGraph, LabelledCGraph.verts] using hv
        subst h1; subst h2; rfl⟩
  | .and φ ψ => binCombGraph_dual_aux true φ ψ (graphOfKSForm_dual_eq_compl φ) (graphOfKSForm_dual_eq_compl ψ)
  | .or φ ψ => binCombGraph_dual_aux false φ ψ (graphOfKSForm_dual_eq_compl φ) (graphOfKSForm_dual_eq_compl ψ)

private theorem isP4Free_induce_left_right (b : Bool) (G₁ G₂ : LabelledCGraph TreePos)
    (hp1 : IsP4Free G₁.graph) (hp2 : IsP4Free G₂.graph) : IsP4Free (binCombGraph b G₁ G₂).graph := by
  let G := (binCombGraph b G₁ G₂).graph
  have liftP4 : ∀ {f : TreePos → TreePos} {P : TreePos → Bool}, (∀ a b, f a = f b → a = b) →
      ∀ (G₀ : LabelledCGraph TreePos), IsP4Free G₀.graph →
        (∀ z, z ∈ (G.induce P).verts → ∃ p ∈ G₀.graph.verts, z = f p) →
        (∀ a b, (G.induce P).adj (f a) (f b) = G₀.graph.adj a b) → IsP4Free (G.induce P) := by
    intro f P _ G₀ hp₀ hunp hadj v w x y ⟨hv, hw, hx, hy, h1, h2, h3, h4, h5, h6, e1, e2, e3, n1, n2, n3⟩
    obtain ⟨p1, hp1v, rfl⟩ := hunp v hv; obtain ⟨p2, hp2v, rfl⟩ := hunp w hw
    obtain ⟨p3, hp3v, rfl⟩ := hunp x hx; obtain ⟨p4, hp4v, rfl⟩ := hunp y hy
    rw [hadj] at e1 e2 e3 n1 n2 n3
    exact hp₀ _ _ _ _ ⟨hp1v, hp2v, hp3v, hp4v, fun h => h1 (congrArg f h), fun h => h2 (congrArg f h),
      fun h => h3 (congrArg f h), fun h => h4 (congrArg f h), fun h => h5 (congrArg f h),
      fun h => h6 (congrArg f h), e1, e2, e3, n1, n2, n3⟩
  have hinjL : IsP4Free (G.induce isLeftPos) := liftP4 (fun _ _ h => TreePos.left.inj h) G₁ hp1 (fun z hz => by
    have hz' := List.mem_filter.mp hz
    rcases mem_binComb_cases b G₁ G₂ hz'.1 with ⟨p, hp, rfl⟩ | ⟨_, _, rfl⟩
    · exact ⟨p, hp, rfl⟩
    · simp [isLeftPos] at hz') (fun _ _ => rfl)
  have hinjR : IsP4Free (G.induce (fun z => !(isLeftPos z))) :=
    liftP4 (fun _ _ h => TreePos.right.inj h) G₂ hp2 (fun z hz => by
      have hz' := List.mem_filter.mp hz
      rcases mem_binComb_cases b G₁ G₂ hz'.1 with ⟨_, _, rfl⟩ | ⟨q, hq, rfl⟩
      · simp [isLeftPos] at hz'
      · exact ⟨q, hq, rfl⟩) (fun _ _ => rfl)
  refine isP4Free_of_split G isLeftPos ?_ hinjL hinjR
  have hcross : ∀ u ∈ G.verts, ∀ v ∈ G.verts, isLeftPos u ≠ isLeftPos v → G.adj u v = b := fun u hu v hv huv => by
    rcases mem_binComb_cases b G₁ G₂ hu with ⟨p, _, rfl⟩ | ⟨q, _, rfl⟩ <;>
    rcases mem_binComb_cases b G₁ G₂ hv with ⟨p', _, rfl⟩ | ⟨q', _, rfl⟩ <;>
      first | rfl | exact absurd rfl huv
  cases b
  · exact Or.inl hcross
  · exact Or.inr hcross

/-- Every formula graph `graphOfKSForm φ` is `P₄`-free (`IsCombProp`). -/
theorem graphOfKSForm_isP4Free : ∀ φ : KSForm, IsP4Free (graphOfKSForm φ).graph
  | .tt | .ff | .pos _ | .neg _ => fun v w x y h4 => by
      rcases h4 with ⟨hv, hw, _, _, hvw, _⟩
      have hv' : v = .here := by simpa [graphOfKSForm, singleAtomGraph] using hv
      have hw' : w = .here := by simpa [graphOfKSForm, singleAtomGraph] using hw
      exact hvw (hv'.trans hw'.symm)
  | .and φ ψ =>
      isP4Free_induce_left_right true (graphOfKSForm φ) (graphOfKSForm ψ)
        (graphOfKSForm_isP4Free φ) (graphOfKSForm_isP4Free ψ)
  | .or φ ψ =>
      isP4Free_induce_left_right false (graphOfKSForm φ) (graphOfKSForm ψ)
        (graphOfKSForm_isP4Free φ) (graphOfKSForm_isP4Free ψ)

/-- Every formula graph `graphOfKSForm φ` is a valid combinatorial proposition (`IsCombProp`). -/
theorem graphOfKSForm_isCombProp (φ : KSForm) : IsCombProp (graphOfKSForm φ) :=
  graphOfKSForm_isP4Free φ

private theorem isClause_binComb_or (G₁ G₂ : LabelledCGraph TreePos) (c : TreePos → Bool) :
    IsClause (binCombGraph false G₁ G₂).graph c ↔
      IsClause G₁.graph (fun p => c (.left p)) ∧ IsClause G₂.graph (fun q => c (.right q)) := by
  let G := (binCombGraph false G₁ G₂).graph
  constructor
  · intro ⟨hst, hmax⟩
    refine ⟨⟨fun u hu v hv h1 h2 => hst (.left u) ((mem_binComb_left _ _ _ _).mpr hu)
        (.left v) ((mem_binComb_left _ _ _ _).mpr hv) h1 h2, fun u hu hcu => ?_⟩,
      ⟨fun u hu v hv h1 h2 => hst (.right u) ((mem_binComb_right _ _ _ _).mpr hu)
        (.right v) ((mem_binComb_right _ _ _ _).mpr hv) h1 h2, fun u hu hcu => ?_⟩⟩
    · obtain ⟨w, hw, hcw, hadj⟩ := hmax (.left u) ((mem_binComb_left _ _ _ _).mpr hu) hcu
      rcases mem_binComb_cases false G₁ G₂ hw with ⟨v, hv, rfl⟩ | ⟨_, _, rfl⟩
      · exact ⟨v, hv, hcw, hadj⟩
      · simp [binCombGraph] at hadj
    · obtain ⟨w, hw, hcw, hadj⟩ := hmax (.right u) ((mem_binComb_right _ _ _ _).mpr hu) hcu
      rcases mem_binComb_cases false G₁ G₂ hw with ⟨_, _, rfl⟩ | ⟨v, hv, rfl⟩
      · simp [binCombGraph] at hadj
      · exact ⟨v, hv, hcw, hadj⟩
  · intro ⟨⟨hs1, hm1⟩, ⟨hs2, hm2⟩⟩
    refine ⟨fun u hu v hv hcu hcv => ?_, fun u hu hcu => ?_⟩
    · rcases mem_binComb_cases false G₁ G₂ hu with ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩ <;>
      rcases mem_binComb_cases false G₁ G₂ hv with ⟨p', hp', rfl⟩ | ⟨q', hq', rfl⟩
      · exact hs1 p hp p' hp' hcu hcv
      · rfl
      · rfl
      · exact hs2 q hq q' hq' hcu hcv
    · rcases mem_binComb_cases false G₁ G₂ hu with ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩
      · obtain ⟨v, hv, hcv, hadj⟩ := hm1 p hp hcu; exact ⟨.left v, (mem_binComb_left _ _ _ _).mpr hv, hcv, hadj⟩
      · obtain ⟨v, hv, hcv, hadj⟩ := hm2 q hq hcu; exact ⟨.right v, (mem_binComb_right _ _ _ _).mpr hv, hcv, hadj⟩

private theorem falsifying_singleAtom_iff (a : Atom) (α : Nat → Bool) :
    (∃ c : TreePos → Bool, IsClause (singleAtomGraph a).graph c ∧
      ∀ v ∈ (singleAtomGraph a).verts, c v = true → ((singleAtomGraph a).label v).eval α = false) ↔
    a.eval α = false := by
  refine ⟨fun ⟨c, hc, hfal⟩ => ?_, fun h => ⟨fun _ => true,
    ⟨fun _ _ _ _ _ _ => rfl, fun _ _ hc => by cases hc⟩, fun u hu _ => by
      have hu' : u = .here := by simpa [singleAtomGraph, LabelledCGraph.verts] using hu
      subst hu'; exact h⟩⟩
  obtain ⟨u, hu, hcu⟩ := clause_nonempty_of_verts_ne _ (by simp [singleAtomGraph]) c hc
  have hu' : u = .here := by simpa [singleAtomGraph] using hu
  subst hu'; exact hfal .here hu hcu

private theorem falsifying_and_aux {G₁ G₂ Gs : LabelledCGraph TreePos} {f : TreePos → TreePos}
    {c₀ cLift : TreePos → Bool} {α : Nat → Bool}
    (hc₀ : IsClause Gs.graph c₀) (hfal : ∀ p ∈ Gs.verts, c₀ p = true → (Gs.label p).eval α = false)
    (hne : Gs.verts ≠ []) (hmem : ∀ p, f p ∈ (binCombGraph true G₁ G₂).verts ↔ p ∈ Gs.verts)
    (hcases : ∀ {v}, v ∈ (binCombGraph true G₁ G₂).verts → (∃ p ∈ Gs.verts, v = f p) ∨
      (cLift v = false ∧ ∀ p ∈ Gs.verts, (binCombGraph true G₁ G₂).graph.adj v (f p) = true))
    (hlift : ∀ p, cLift (f p) = c₀ p)
    (hadj_f : ∀ a b, (binCombGraph true G₁ G₂).graph.adj (f a) (f b) = Gs.graph.adj a b)
    (hlbl_f : ∀ p, (binCombGraph true G₁ G₂).label (f p) = Gs.label p) :
    ∃ c : TreePos → Bool, IsClause (binCombGraph true G₁ G₂).graph c ∧
      ∀ v ∈ (binCombGraph true G₁ G₂).verts, c v = true →
        ((binCombGraph true G₁ G₂).label v).eval α = false := by
  obtain ⟨p₀, hp₀, _⟩ := clause_nonempty_of_verts_ne _ hne c₀ hc₀
  refine ⟨cLift, ⟨fun u hu v hv hcu hcv => ?_, fun u hu hcu => ?_⟩, fun v hv hcv => ?_⟩
  · rcases hcases hu with ⟨p, hp, rfl⟩ | ⟨h0, _⟩
    · rcases hcases hv with ⟨p', hp', rfl⟩ | ⟨h0, _⟩
      · rw [hadj_f]; exact hc₀.1 p hp p' hp' (by rwa [hlift] at hcu) (by rwa [hlift] at hcv)
      · rw [h0] at hcv; cases hcv
    · rw [h0] at hcu; cases hcu
  · rcases hcases hu with ⟨p, hp, rfl⟩ | ⟨_, hall⟩
    · obtain ⟨p', hp', _, hadj⟩ := hc₀.2 p hp (by rwa [hlift] at hcu)
      exact ⟨f p', (hmem p').mpr hp', by rwa [hlift], by rwa [hadj_f]⟩
    · exact ⟨f p₀, (hmem p₀).mpr hp₀, by rwa [hlift], hall p₀ hp₀⟩
  · rcases hcases hv with ⟨p, hp, rfl⟩ | ⟨h0, _⟩
    · rw [hlbl_f]; exact hfal p hp (by rwa [hlift] at hcv)
    · rw [h0] at hcv; cases hcv

private theorem falsifying_and_branch {φ ψ : KSForm} {α : Nat → Bool} (isLeft : Bool)
    (hsub : ∃ c : TreePos → Bool, IsClause (graphOfKSForm (if isLeft then φ else ψ)).graph c ∧
      ∀ v ∈ (graphOfKSForm (if isLeft then φ else ψ)).verts, c v = true →
        ((graphOfKSForm (if isLeft then φ else ψ)).label v).eval α = false) :
    ∃ c : TreePos → Bool, IsClause (graphOfKSForm (.and φ ψ)).graph c ∧
      ∀ v ∈ (graphOfKSForm (.and φ ψ)).verts, c v = true →
        ((graphOfKSForm (.and φ ψ)).label v).eval α = false := by
  let G₁ := graphOfKSForm φ; let G₂ := graphOfKSForm ψ
  cases isLeft with
  | true =>
      obtain ⟨c₁, hc1, hfal1⟩ := hsub
      exact falsifying_and_aux (cLift := fun z => match z with | .left p => c₁ p | _ => false)
        hc1 hfal1 (graphOfKSForm_verts_ne φ) (mem_binComb_left true G₁ G₂)
        (fun hv => (mem_binComb_cases true G₁ G₂ hv).elim Or.inl
          (fun ⟨_, _, he⟩ => Or.inr ⟨he ▸ rfl, fun _ _ => by subst he; rfl⟩))
        (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
  | false =>
      obtain ⟨c₂, hc2, hfal2⟩ := hsub
      exact falsifying_and_aux (cLift := fun z => match z with | .right q => c₂ q | _ => false)
        hc2 hfal2 (graphOfKSForm_verts_ne ψ) (mem_binComb_right true G₁ G₂)
        (fun hv => (mem_binComb_cases true G₁ G₂ hv).elim
          (fun ⟨_, _, he⟩ => Or.inr ⟨he ▸ rfl, fun _ _ => by subst he; rfl⟩) Or.inl)
        (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)

private theorem falsifying_clause_iff_eval_false : ∀ (φ : KSForm) (α : Nat → Bool),
    (∃ c : TreePos → Bool, IsClause (graphOfKSForm φ).graph c ∧
      ∀ v ∈ (graphOfKSForm φ).verts, c v = true → ((graphOfKSForm φ).label v).eval α = false) ↔
    φ.eval α = false
  | .tt, α => by dsimp only [graphOfKSForm, KSForm.eval]; exact falsifying_singleAtom_iff .tt α
  | .ff, α => by dsimp only [graphOfKSForm, KSForm.eval]; exact falsifying_singleAtom_iff .ff α
  | .pos x, α => by dsimp only [graphOfKSForm, KSForm.eval]; exact falsifying_singleAtom_iff (.pos x) α
  | .neg x, α => by dsimp only [graphOfKSForm, KSForm.eval]; exact falsifying_singleAtom_iff (.neg x) α
  | .and φ ψ, α => by
      have ih1 := falsifying_clause_iff_eval_false φ α; have ih2 := falsifying_clause_iff_eval_false ψ α
      let G₁ := graphOfKSForm φ; let G₂ := graphOfKSForm ψ
      refine ⟨fun ⟨c, ⟨hst, hmax⟩, hfal⟩ => ?_, fun hev => ?_⟩
      · obtain ⟨w, hw, hcw⟩ := clause_nonempty_of_verts_ne _ (graphOfKSForm_verts_ne (.and φ ψ)) c ⟨hst, hmax⟩
        rcases mem_binComb_cases true G₁ G₂ hw with ⟨p₀, _, rfl⟩ | ⟨q₀, _, rfl⟩
        · have noR : ∀ q ∈ G₂.graph.verts, c (.right q) = false := fun q hq => by
            cases hcq : c (.right q) with | false => rfl | true =>
              have := hst (.left p₀) hw (.right q) ((mem_binComb_right _ _ _ _).mpr hq) hcw hcq
              simp [graphOfKSForm, binCombGraph] at this
          have hc1 : IsClause G₁.graph (fun p => c (.left p)) :=
            ⟨fun u hu v hv => hst (.left u) ((mem_binComb_left _ _ _ _).mpr hu)
                (.left v) ((mem_binComb_left _ _ _ _).mpr hv), fun u hu hcu => by
              obtain ⟨z, hz, hcz, hadj⟩ := hmax (.left u) ((mem_binComb_left _ _ _ _).mpr hu) hcu
              rcases mem_binComb_cases true G₁ G₂ hz with ⟨v, hv, rfl⟩ | ⟨q, hq, rfl⟩
              · exact ⟨v, hv, hcz, hadj⟩
              · rw [noR q hq] at hcz; cases hcz⟩
          dsimp only [KSForm.eval]; rw [ih1.mp ⟨_, hc1, fun p hp => hfal _ ((mem_binComb_left _ _ _ _).mpr hp)⟩]; rfl
        · have noL : ∀ p ∈ G₁.graph.verts, c (.left p) = false := fun p hp => by
            cases hcp : c (.left p) with | false => rfl | true =>
              have := hst (.right q₀) hw (.left p) ((mem_binComb_left _ _ _ _).mpr hp) hcw hcp
              simp [graphOfKSForm, binCombGraph] at this
          have hc2 : IsClause G₂.graph (fun q => c (.right q)) :=
            ⟨fun u hu v hv => hst (.right u) ((mem_binComb_right _ _ _ _).mpr hu)
                (.right v) ((mem_binComb_right _ _ _ _).mpr hv), fun u hu hcu => by
              obtain ⟨z, hz, hcz, hadj⟩ := hmax (.right u) ((mem_binComb_right _ _ _ _).mpr hu) hcu
              rcases mem_binComb_cases true G₁ G₂ hz with ⟨p, hp, rfl⟩ | ⟨v, hv, rfl⟩
              · rw [noL p hp] at hcz; cases hcz
              · exact ⟨v, hv, hcz, hadj⟩⟩
          dsimp only [KSForm.eval]
          rw [ih2.mp ⟨_, hc2, fun q hq => hfal _ ((mem_binComb_right _ _ _ _).mpr hq)⟩, Bool.and_false]
      · dsimp only [KSForm.eval] at hev
        exact (Bool.and_eq_false_iff.mp hev).elim
          (fun h => falsifying_and_branch true (ih1.mpr h)) (fun h => falsifying_and_branch false (ih2.mpr h))
  | .or φ ψ, α => by
      have ih1 := falsifying_clause_iff_eval_false φ α; have ih2 := falsifying_clause_iff_eval_false ψ α
      let G₁ := graphOfKSForm φ; let G₂ := graphOfKSForm ψ
      refine ⟨fun ⟨c, hc, hfal⟩ => ?_, fun hev => ?_⟩
      · have hcs := (isClause_binComb_or G₁ G₂ c).mp hc
        dsimp only [KSForm.eval]
        rw [ih1.mp ⟨_, hcs.1, fun p hp => hfal _ ((mem_binComb_left _ _ _ _).mpr hp)⟩,
          ih2.mp ⟨_, hcs.2, fun q hq => hfal _ ((mem_binComb_right _ _ _ _).mpr hq)⟩]; rfl
      · dsimp only [KSForm.eval] at hev; have hpair := Bool.or_eq_false_iff.mp hev
        obtain ⟨c₁, hc1, hfal1⟩ := ih1.mpr hpair.1; obtain ⟨c₂, hc2, hfal2⟩ := ih2.mpr hpair.2
        refine ⟨fun z => match z with | .left p => c₁ p | .right q => c₂ q | .here => false,
          (isClause_binComb_or G₁ G₂ _).mpr ⟨hc1, hc2⟩, fun v hv hcv => ?_⟩
        rcases mem_binComb_cases false G₁ G₂ hv with ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩
        · exact hfal1 p hp hcv
        · exact hfal2 q hq hcv

/-- **Hughes (2006) Lemma 1 (`ksForm_valid_iff_graph_true`):**
A `KSForm` `φ` is valid under all truth assignments iff `graphOfKSForm φ` is a true labelled cograph. -/
theorem ksForm_valid_iff_graph_true (φ : KSForm) :
    (∀ α : Nat → Bool, φ.eval α = true) ↔ IsTrueGraph (graphOfKSForm φ) := by
  refine ⟨fun hval c hc => Classical.byContradiction fun hnt => ?_, fun ht α => ?_⟩
  · obtain ⟨ρ, hfal⟩ := exists_falsifying_eval_of_not_isTrueClause (graphOfKSForm φ) c hnt
    have hev := (falsifying_clause_iff_eval_false φ ρ).mp ⟨c, hc, hfal⟩
    rw [hval ρ] at hev; cases hev
  · cases hev : φ.eval α with
    | true => rfl
    | false =>
        obtain ⟨c, hc, hfal⟩ := (falsifying_clause_iff_eval_false φ α).mpr hev
        rcases ht c hc with ⟨u, hu, hcu, hlab⟩ | ⟨u, hu, v, hv, hcu, hcv, _, hdual⟩
        · have hf := hfal u hu hcu; rw [hlab] at hf; cases hf
        · have hfu := hfal u hu hcu; have hfv := hfal v hv hcv; rw [hdual, Atom.eval_dual, hfu] at hfv; cases hfv

/-- **Hughes (2006) Lemma 1 for classical `BForm` (`bForm_valid_iff_graph_true`):**
A binary propositional formula `φ` is a tautology iff `graphOfBForm φ` is true. -/
theorem bForm_valid_iff_graph_true (φ : BForm) :
    φ.IsTautology ↔ IsTrueGraph (graphOfBForm φ) :=
  (bForm_isTautology_iff_ksOfBForm φ).trans (ksForm_valid_iff_graph_true (ksOfBForm true φ))


/-! ## Section 2: Combinatorial Completeness (`Theorem 4`, `Theorem 2`, `Theorem 1`) & Bridges -/

private theorem atom_dual_ne_self (a : Atom) : a.dual ≠ a := by
  cases a <;> intro h <;> cases h

private theorem length_filter_lt_of_false {α : Type} :
    ∀ (xs : List α) (p : α → Bool) (x : α), x ∈ xs → p x = false → (xs.filter p).length < xs.length
  | [], _, _, hx, _ => nomatch hx
  | y :: ys, p, x, hx, hpx => by
      rcases List.mem_cons.mp hx with rfl | hys
      · simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        exact Nat.lt_succ_of_le (List.length_filter_le p ys)
      · have ih := length_filter_lt_of_false ys p x hys hpx
        rw [List.filter_cons]; cases p y <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

private theorem list_map_filter_comm {α β : Type} (f : α → β) (p : β → Bool) :
    ∀ xs : List α, (xs.map f).filter p = (xs.filter (fun x => p (f x))).map f
  | [] => rfl
  | x :: xs => by
      cases hp : p (f x) <;> simp only [List.map_cons, List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte]
      · exact list_map_filter_comm f p xs
      · exact congrArg (f x :: ·) (list_map_filter_comm f p xs)

private def finSumToFin {k₁ k₂ : Nat} : Fin k₁ ⊕ Fin k₂ → Fin (k₁ + k₂)
  | .inl i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right k₁ k₂)⟩
  | .inr j => ⟨k₁ + j.val, Nat.add_lt_add_left j.isLt k₁⟩

private def finToFinSum {k₁ k₂ : Nat} (x : Fin (k₁ + k₂)) : Fin k₁ ⊕ Fin k₂ :=
  if h : x.val < k₁ then .inl ⟨x.val, h⟩ else .inr ⟨x.val - k₁, by omega⟩

private theorem finSum_left_inv {k₁ k₂ : Nat} : ∀ x : Fin k₁ ⊕ Fin k₂, finToFinSum (finSumToFin x) = x
  | .inl i => by dsimp only [finSumToFin, finToFinSum]; simp only [i.isLt, ↓reduceDIte]
  | .inr j => by
      dsimp only [finSumToFin, finToFinSum]
      have hnot : ¬ (k₁ + j.val < k₁) := by omega
      simp only [hnot, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)

private theorem finSum_right_inv {k₁ k₂ : Nat} (x : Fin (k₁ + k₂)) : finSumToFin (finToFinSum x) = x := by
  dsimp only [finToFinSum]
  by_cases h : x.val < k₁
  · simp only [h, ↓reduceDIte, finSumToFin]
  · simp only [h, ↓reduceDIte, finSumToFin]; exact Fin.ext (by dsimp; omega)

/-- Transport of a `ColoredCGraph V₁` across a bijection `(toFun, invFun)` onto `V₂`. -/
def ColoredCGraph.mapBij {V₁ V₂ : Type} (C : ColoredCGraph V₁)
    (toFun : V₁ → V₂) (invFun : V₂ → V₁) (left_inv : ∀ u, invFun (toFun u) = u)
    (_right_inv : ∀ v, toFun (invFun v) = v) : ColoredCGraph V₂ where
  graph :=
    { verts := C.graph.verts.map toFun
      nodup := nodup_map_of_inj (fun a b h => by have h' := congrArg invFun h; rwa [left_inv a, left_inv b] at h')
        C.graph.nodup
      adj := fun u v => C.graph.adj (invFun u) (invFun v)
      symm := fun u v => C.graph.symm (invFun u) (invFun v)
      loopless := fun u => C.graph.loopless (invFun u) }
  color := fun u => C.color (invFun u)

private theorem mem_mapBij_iff {V₁ V₂ : Type} (C : ColoredCGraph V₁) (toFun : V₁ → V₂) (invFun : V₂ → V₁)
    (left_inv : ∀ u, invFun (toFun u) = u) (right_inv : ∀ v, toFun (invFun v) = v) (y : V₂) :
    y ∈ (C.mapBij toFun invFun left_inv right_inv).graph.verts ↔ invFun y ∈ C.graph.verts := by
  dsimp only [ColoredCGraph.mapBij]; rw [List.mem_map]
  exact ⟨fun ⟨a, ha, e⟩ => e ▸ (left_inv a).symm ▸ ha, fun hy => ⟨invFun y, hy, right_inv y⟩⟩

private theorem mapBij_colorClass_length {V₁ V₂ : Type} (C : ColoredCGraph V₁) (toFun : V₁ → V₂) (invFun : V₂ → V₁)
    (left_inv : ∀ u, invFun (toFun u) = u) (right_inv : ∀ v, toFun (invFun v) = v) (c : Nat) :
    ((C.mapBij toFun invFun left_inv right_inv).colorClass c).length = (C.colorClass c).length := by
  dsimp only [ColoredCGraph.colorClass, ColoredCGraph.mapBij]; rw [list_map_filter_comm]
  have hfn : (fun x => C.color (invFun (toFun x)) == c) = (fun x => C.color x == c) := funext fun x => by rw [left_inv]
  rw [hfn, List.length_map]

private theorem mapBij_isNice {V₁ V₂ : Type} (C : ColoredCGraph V₁) (toFun : V₁ → V₂) (invFun : V₂ → V₁)
    (left_inv : ∀ u, invFun (toFun u) = u) (right_inv : ∀ v, toFun (invFun v) = v)
    (hn : C.IsNice) : (C.mapBij toFun invFun left_inv right_inv).IsNice := by
  let C' := C.mapBij toFun invFun left_inv right_inv
  have mem_iff := mem_mapBij_iff C toFun invFun left_inv right_inv
  have inj_i : ∀ a b : V₂, invFun a = invFun b → a = b := fun a b h => by
    have h' := congrArg toFun h; rwa [right_inv a, right_inv b] at h'
  have inv_to : ∀ x : V₁, toFun x ∈ C'.graph.verts ↔ x ∈ C.graph.verts :=
    fun x => by rw [mem_iff (toFun x), left_inv x]
  refine ⟨⟨fun h0 => hn.1.1 (List.map_eq_nil_iff.mp h0), fun v w x y ⟨hv, hw, hx, hy, h1, h2, h3, h4, h5, h6,
      e1, e2, e3, n1, n2, n3⟩ => hn.1.2 _ _ _ _ ⟨(mem_iff v).mp hv, (mem_iff w).mp hw, (mem_iff x).mp hx,
      (mem_iff y).mp hy, fun h => h1 (inj_i _ _ h), fun h => h2 (inj_i _ _ h), fun h => h3 (inj_i _ _ h),
      fun h => h4 (inj_i _ _ h), fun h => h5 (inj_i _ _ h), fun h => h6 (inj_i _ _ h), e1, e2, e3, n1, n2, n3⟩⟩,
    fun c => by rw [mapBij_colorClass_length]; exact hn.2.1 c, fun U hU hm => ?_⟩
  let U' : V₁ → Bool := fun u => U (toFun u)
  have hU' : C.IsUnionOfTwoClasses U' :=
    ⟨(let ⟨u, hu, hUu⟩ := hU.1; ⟨invFun u, (mem_iff u).mp hu, by dsimp only [U']; rw [right_inv u]; exact hUu⟩),
     fun a ha b hb hcol => by
       dsimp only [U']
       refine hU.2.1 _ ((inv_to a).mpr ha) _ ((inv_to b).mpr hb)
         (by dsimp only [ColoredCGraph.mapBij]; rw [left_inv a, left_inv b]; exact hcol),
     fun u hu hUu => by
       have h2 := hU.2.2 _ ((inv_to u).mpr hu) hUu
       rw [mapBij_colorClass_length] at h2; dsimp only [ColoredCGraph.mapBij] at h2; rwa [left_inv u] at h2⟩
  have hm' : ColoredCGraph.InducesMatching C.graph U' :=
    ⟨(let ⟨w, hw, hUw⟩ := hm.1; ⟨invFun w, (mem_iff w).mp hw, by dsimp only [U']; rw [right_inv w]; exact hUw⟩),
     fun w hw hUw => by
       obtain ⟨w', hw', hUw', hadj, huniq⟩ := hm.2 (toFun w) ((inv_to w).mpr hw) hUw
       refine ⟨invFun w', (mem_iff w').mp hw', by dsimp only [U']; rw [right_inv w']; exact hUw',
         (by dsimp only [C', ColoredCGraph.mapBij] at hadj; rwa [left_inv w] at hadj), fun z hz hUz hadjz => ?_⟩
       have hzeq := huniq (toFun z) ((inv_to z).mpr hz) hUz
         (by dsimp only [C', ColoredCGraph.mapBij]; rwa [left_inv w, left_inv z])
       rw [← hzeq, left_inv z]⟩
  exact hn.2.2 U' hU' hm'

private theorem mapBij_isCombProof {V₁ V₂ W : Type} (C : ColoredCGraph V₁) (G : LabelledCGraph W) (h : V₁ → W)
    (toFun : V₁ → V₂) (invFun : V₂ → V₁) (left_inv : ∀ u, invFun (toFun u) = u)
    (right_inv : ∀ v, toFun (invFun v) = v) (hp : IsCombProof C G h) :
    IsCombProof (C.mapBij toFun invFun left_inv right_inv) G (fun v => h (invFun v)) := by
  have mem_iff := mem_mapBij_iff C toFun invFun left_inv right_inv
  refine ⟨mapBij_isNice C toFun invFun left_inv right_inv hp.1,
    ⟨⟨fun u hu => hp.2.1.1.1 _ ((mem_iff u).mp hu),
      fun u hu v hv => hp.2.1.1.2 _ ((mem_iff u).mp hu) _ ((mem_iff v).mp hv)⟩,
     fun v hv w' hw' hadj => by
       obtain ⟨u, hu, hC, hn⟩ := hp.2.1.2 _ ((mem_iff v).mp hv) w' hw' hadj
       exact ⟨toFun u, (mem_iff (toFun u)).mpr (by rw [left_inv]; exact hu),
         by dsimp only [ColoredCGraph.mapBij]; rwa [left_inv u], by dsimp only; rwa [left_inv u]⟩⟩,
    ⟨fun v hv hlen => by rw [mapBij_colorClass_length] at hlen; exact hp.2.2.1 _ ((mem_iff v).mp hv) hlen,
     fun u hu v hv huv hcol => hp.2.2.2 _ ((mem_iff u).mp hu) _ ((mem_iff v).mp hv)
       (fun heq => huv (by have h' := congrArg toFun heq; rwa [right_inv u, right_inv v] at h')) hcol⟩⟩

private theorem isCombProof_of_induce_portion {V W : Type} (C : ColoredCGraph V) (G : LabelledCGraph W) (h : V → W)
    (P : W → Bool) (hport : ColoredCGraph.IsPortion G.graph P) (hp : IsCombProof C (G.induce P) h) :
    IsCombProof C G h := by
  refine ⟨hp.1, ⟨⟨fun u hu => (List.mem_filter.mp (hp.2.1.1.1 u hu)).1, hp.2.1.1.2⟩,
    fun v hv w' hw' hadj => ?_⟩, hp.2.2⟩
  have hPhv := (List.mem_filter.mp (hp.2.1.1.1 v hv)).2
  have hPw' : P w' = true := by cases hP : P w' with
    | true => rfl
    | false => have := hport (h v) (List.mem_filter.mp (hp.2.1.1.1 v hv)).1 w' hw' (by rw [hPhv, hP]; decide)
               rw [this] at hadj; cases hadj
  exact hp.2.1.2 v hv w' (List.mem_filter.mpr ⟨hw', hPw'⟩) hadj

private theorem hasEdge_or_edgeless {V : Type} (G : CGraph V) :
    (∀ u ∈ G.verts, ∀ v ∈ G.verts, G.adj u v = false) ∨ ∃ u ∈ G.verts, ∃ v ∈ G.verts, G.adj u v = true := by
  cases hany : G.verts.any (fun u => G.verts.any (fun v => G.adj u v)) with
  | false =>
      exact Or.inl fun u hu v hv => Bool.eq_false_iff.mpr
        (List.any_eq_false.mp (Bool.eq_false_iff.mpr (List.any_eq_false.mp hany u hu)) v hv)
  | true =>
      obtain ⟨u, hu, hvu⟩ := List.any_eq_true.mp hany; obtain ⟨v, hv, hadj⟩ := List.any_eq_true.mp hvu
      exact Or.inr ⟨u, hu, v, hv, hadj⟩

private theorem fusion_join_skewFib {V₁ V₂ W : Type} [DecidableEq V₁] [DecidableEq V₂] [DecidableEq W]
    (C₁ : ColoredCGraph V₁) (C₂ : ColoredCGraph V₂) (G : LabelledCGraph W)
    (h₁ : V₁ → W) (h₂ : V₂ → W) (P₁ P₂ Q : W → Bool)
    (hpart : ∀ w ∈ G.verts,
      (P₁ w = true ∧ P₂ w = false ∧ Q w = false) ∨
      (P₁ w = false ∧ P₂ w = true ∧ Q w = false) ∨
      (P₁ w = false ∧ P₂ w = false ∧ Q w = true))
    (hPQ : ∀ u ∈ G.verts, ∀ v ∈ G.verts, P₁ u = true → P₂ v = true → G.graph.adj u v = true)
    (hQ0 : ∀ u ∈ G.verts, ∀ v ∈ G.verts, (P₁ u = true ∨ P₂ u = true) → Q v = true → G.graph.adj u v = false)
    (hp₁ : IsCombProof C₁ (G.induce (fun w => P₁ w || Q w)) h₁)
    (hp₂ : IsCombProof C₂ (G.induce (fun w => P₂ w || Q w)) h₂)
    (hnonQ₁ : ¬ IsTrueGraph (G.induce Q))
    (hp4Q : IsP4Free (G.induce Q).graph) :
    IsCombProof (C₁.fusion C₂ (fun u => P₁ (h₁ u)) (fun v => P₂ (h₂ v))) G (Sum.elim h₁ h₂) := by
  let p₁ : V₁ → Bool := fun u => P₁ (h₁ u)
  let p₂ : V₂ → Bool := fun v => P₂ (h₂ v)
  let C := C₁.fusion C₂ p₁ p₂
  let h : V₁ ⊕ V₂ → W := Sum.elim h₁ h₂
  have hm1 : ∀ u ∈ C₁.graph.verts, h₁ u ∈ G.verts ∧ (P₁ (h₁ u) || Q (h₁ u)) = true :=
    fun u hu => List.mem_filter.mp (hp₁.2.1.1.1 u hu)
  have hm2 : ∀ v ∈ C₂.graph.verts, h₂ v ∈ G.verts ∧ (P₂ (h₂ v) || Q (h₂ v)) = true :=
    fun v hv => List.mem_filter.mp (hp₂.2.1.1.1 v hv)
  have hQ_of_not_P₁ : ∀ u ∈ C₁.graph.verts, P₁ (h₁ u) = false → Q (h₁ u) = true :=
    fun u hu hnf => by have ho := (hm1 u hu).2; simp [hnf] at ho; exact ho
  have hQ_of_not_P₂ : ∀ v ∈ C₂.graph.verts, P₂ (h₂ v) = false → Q (h₂ v) = true :=
    fun v hv hnf => by have ho := (hm2 v hv).2; simp [hnf] at ho; exact ho
  let join_port_side : ∀ {VA : Type} (CA : ColoredCGraph VA) (hA : VA → W) (PA : W → Bool),
      (∀ u ∈ CA.graph.verts, hA u ∈ G.verts ∧ (PA (hA u) || Q (hA u)) = true) →
      (∀ u ∈ CA.graph.verts, ∀ v ∈ CA.graph.verts, CA.graph.adj u v = true → G.graph.adj (hA u) (hA v) = true) →
      (∀ u ∈ G.verts, ∀ v ∈ G.verts, PA u = true → Q v = true → G.graph.adj u v = false) →
      ColoredCGraph.IsPortion CA.graph (fun u => PA (hA u)) := fun CA hA PA hmA homA hPQ0 u hu v hv huv => by
    cases hadj : CA.graph.adj u v with
    | false => rfl
    | true =>
        exfalso; have hadjG := homA u hu v hv hadj
        have hQA : ∀ x ∈ CA.graph.verts, PA (hA x) = false → Q (hA x) = true :=
          fun x hx hnf => by have := (hmA x hx).2; simp [hnf] at this; exact this
        cases hpu : PA (hA u) <;> cases hpv : PA (hA v) <;>
          first | exact absurd (hpu.trans hpv.symm) huv
                | (rw [G.graph.symm, hPQ0 _ (hmA v hv).1 _ (hmA u hu).1 hpv (hQA u hu hpu)] at hadjG; cases hadjG)
                | (rw [hPQ0 _ (hmA u hu).1 _ (hmA v hv).1 hpu (hQA v hv hpv)] at hadjG; cases hadjG)
  let join_hex_side : ∀ {VA : Type} [DecidableEq VA] (CA : ColoredCGraph VA) (hA : VA → W) (PA : W → Bool),
      IsCombProof CA (G.induce (fun w => PA w || Q w)) hA →
      (∀ u ∈ CA.graph.verts, PA (hA u) = false → Q (hA u) = true) → ∃ u ∈ CA.graph.verts, PA (hA u) = true :=
    fun CA hA PA hpA hQA => Classical.byContradiction fun hne =>
      let hmA : ∀ u ∈ CA.graph.verts, hA u ∈ G.verts ∧ (PA (hA u) || Q (hA u)) = true :=
        fun u hu => List.mem_filter.mp (hpA.2.1.1.1 u hu)
      hnonQ₁ (combProof_sound CA (G.induce Q) hA hp4Q ⟨hpA.1, ⟨⟨fun u hu => List.mem_filter.mpr
        ⟨(hmA u hu).1, hQA u hu (Bool.eq_false_iff.mpr fun ht => hne ⟨u, hu, ht⟩)⟩, hpA.2.1.1.2⟩,
        fun v hv w' hw' hadj => hpA.2.1.2 v hv w'
          (List.mem_filter.mpr ⟨(List.mem_filter.mp hw').1, by simp [(List.mem_filter.mp hw').2]⟩) hadj⟩, hpA.2.2⟩)
  have hport₁ := join_port_side C₁ h₁ P₁ hm1 hp₁.2.1.1.2 (fun u hu v hv h1 => hQ0 u hu v hv (Or.inl h1))
  have hport₂ := join_port_side C₂ h₂ P₂ hm2 hp₂.2.1.1.2 (fun u hu v hv h2 => hQ0 u hu v hv (Or.inr h2))
  have hex₁ := join_hex_side C₁ h₁ P₁ hp₁ hQ_of_not_P₁; have hex₂ := join_hex_side C₂ h₂ P₂ hp₂ hQ_of_not_P₂
  have hnice : C.IsNice := ColoredCGraph.fusion_preserves_nice C₁ C₂ p₁ p₂ hp₁.1 hp₂.1 hport₁ hport₂
  have hmem_inl : ∀ u, Sum.inl u ∈ C.graph.verts ↔ u ∈ C₁.graph.verts :=
    fun u => by simp [C, ColoredCGraph.fusion]
  have hmem_inr : ∀ v, Sum.inr v ∈ C.graph.verts ↔ v ∈ C₂.graph.verts :=
    fun v => by simp [C, ColoredCGraph.fusion]
  have hcolClass1 : ∀ u, C.colorClass (2 * C₁.color u) = (C₁.colorClass (C₁.color u)).map Sum.inl := fun u => by
    dsimp only [C, ColoredCGraph.colorClass, ColoredCGraph.fusion]
    rw [List.filter_append, list_map_filter_comm, list_map_filter_comm]; dsimp only
    rw [show C₂.graph.verts.filter _ = [] from List.filter_eq_nil_iff.mpr
      (fun _ _ hb => by have := beq_iff_eq.mp hb; omega), List.map_nil, List.append_nil]
    congr 1; refine List.filter_congr fun x _ => ?_
    by_cases h : C₁.color x = C₁.color u
    · simp [h]
    · simp [beq_false_of_ne h, beq_false_of_ne (by omega : 2 * C₁.color x ≠ 2 * C₁.color u)]
  have hcolClass2 : ∀ v, C.colorClass (2 * C₂.color v + 1) = (C₂.colorClass (C₂.color v)).map Sum.inr := fun v => by
    dsimp only [C, ColoredCGraph.colorClass, ColoredCGraph.fusion]
    rw [List.filter_append, list_map_filter_comm, list_map_filter_comm]; dsimp only
    rw [List.filter_eq_nil_iff.mpr (fun _ _ hb => by have := beq_iff_eq.mp hb; omega), List.map_nil, List.nil_append]
    congr 1; refine List.filter_congr fun x _ => ?_
    by_cases h : C₂.color x = C₂.color v
    · simp [h]
    · simp [beq_false_of_ne h, beq_false_of_ne (by omega : 2 * C₂.color x + 1 ≠ 2 * C₂.color v + 1)]
  let skew_side : ∀ {VA VB : Type} (CA : ColoredCGraph VA) (CB : ColoredCGraph VB)
      (hA : VA → W) (hB : VB → W) (PA PB : W → Bool),
      (∀ u ∈ CA.graph.verts, hA u ∈ G.verts ∧ (PA (hA u) || Q (hA u)) = true) →
      (∀ u ∈ CA.graph.verts, PA (hA u) = false → Q (hA u) = true) →
      (∀ w ∈ G.verts, (PA w = true ∧ PB w = false ∧ Q w = false) ∨
        (PA w = false ∧ PB w = true ∧ Q w = false) ∨ (PA w = false ∧ PB w = false ∧ Q w = true)) →
      (∀ u ∈ G.verts, ∀ v ∈ G.verts, (PA u = true ∨ PB u = true) → Q v = true → G.graph.adj u v = false) →
      IsCombProof CA (G.induce (fun w => PA w || Q w)) hA →
      IsCombProof CB (G.induce (fun w => PB w || Q w)) hB →
      (∃ x ∈ CB.graph.verts, PB (hB x) = true) →
      ColoredCGraph.IsPortion CB.graph (fun v => PB (hB v)) →
      ∀ u ∈ CA.graph.verts, ∀ w' ∈ G.verts, G.graph.adj (hA u) w' = true →
      (∃ u' ∈ CA.graph.verts, CA.graph.adj u u' = true ∧ G.graph.adj (hA u') w' = false) ∨
      (∃ v' ∈ CB.graph.verts, PA (hA u) = true ∧ PB (hB v') = true ∧ G.graph.adj (hB v') w' = false) :=
    fun CA CB hA hB PA PB hmA hQA hAB hQ0' hpA hpB hexB hptB u huA w' hw' hadj => by
      have hPA_of : (PA w' = true ∨ PB w' = true) → PA (hA u) = true := fun hor => by
        cases hpu : PA (hA u)
        · rw [G.graph.symm, hQ0' w' hw' (hA u) (hmA u huA).1 hor (hQA u huA hpu)] at hadj; cases hadj
        · rfl
      rcases hAB w' hw' with ⟨hwPA, _, _⟩ | ⟨_, hwPB, _⟩ | ⟨_, _, hwQ⟩
      · obtain ⟨u', hu', hC, hn⟩ := hpA.2.1.2 u huA w' (List.mem_filter.mpr ⟨hw', by simp [hwPA]⟩) hadj
        exact Or.inl ⟨u', hu', hC, hn⟩
      · have hPAu := hPA_of (Or.inr hwPB); obtain ⟨x₀, hx₀, hPBx₀⟩ := hexB
        cases hadjx₀ : G.graph.adj (hB x₀) w' with
        | false => exact Or.inr ⟨x₀, hx₀, hPAu, hPBx₀, hadjx₀⟩
        | true =>
            obtain ⟨y, hy, hadjCB, hnon⟩ := hpB.2.1.2 x₀ hx₀ w' (List.mem_filter.mpr ⟨hw', by simp [hwPB]⟩) hadjx₀
            have hPBy : PB (hB y) = true := by
              cases hyB : PB (hB y)
              · have hbad := hptB x₀ hx₀ y hy (by dsimp only; rw [hPBx₀, hyB]; decide)
                rw [hbad] at hadjCB; cases hadjCB
              · rfl
            exact Or.inr ⟨y, hy, hPAu, hPBy, hnon⟩
      · obtain ⟨u', hu', hC, hn⟩ := hpA.2.1.2 u huA w' (List.mem_filter.mpr ⟨hw', by simp [hwQ]⟩) hadj
        exact Or.inl ⟨u', hu', hC, hn⟩
  refine ⟨hnice, ⟨⟨fun x hx => by cases x with
      | inl u => exact (hm1 u ((hmem_inl u).mp hx)).1 | inr v => exact (hm2 v ((hmem_inr v).mp hx)).1,
    fun x hx y hy hadj => by cases x with
      | inl u => cases y with
          | inl _ => exact hp₁.2.1.1.2 _ ((hmem_inl _).mp hx) _ ((hmem_inl _).mp hy) hadj
          | inr _ => rcases Bool.and_eq_true _ _ |>.mp hadj with ⟨a, b⟩
                     exact hPQ _ (hm1 _ ((hmem_inl _).mp hx)).1 _ (hm2 _ ((hmem_inr _).mp hy)).1 a b
      | inr v => cases y with
          | inl _ => rcases Bool.and_eq_true _ _ |>.mp hadj with ⟨a, b⟩
                     exact (G.graph.symm _ _).trans
                       (hPQ _ (hm1 _ ((hmem_inl _).mp hy)).1 _ (hm2 _ ((hmem_inr _).mp hx)).1 a b)
          | inr _ => exact hp₂.2.1.1.2 _ ((hmem_inr _).mp hx) _ ((hmem_inr _).mp hy) hadj⟩,
    fun x hx w' hw' hadj => by cases x with
      | inl u =>
          rcases skew_side C₁ C₂ h₁ h₂ P₁ P₂ hm1 hQ_of_not_P₁ hpart hQ0 hp₁ hp₂ hex₂ hport₂
              u ((hmem_inl u).mp hx) w' hw' hadj with ⟨u', hu', hC, hn⟩ | ⟨v', hv', ha, hb, hn⟩
          · exact ⟨.inl u', (hmem_inl u').mpr hu', hC, hn⟩
          · exact ⟨.inr v', (hmem_inr v').mpr hv',
              by change (p₁ u && p₂ v') = true; rw [Bool.and_eq_true]; exact ⟨ha, hb⟩, hn⟩
      | inr v =>
          have hpart' : ∀ w ∈ G.verts, (P₂ w = true ∧ P₁ w = false ∧ Q w = false) ∨
              (P₂ w = false ∧ P₁ w = true ∧ Q w = false) ∨ (P₂ w = false ∧ P₁ w = false ∧ Q w = true) :=
            fun w hw => (hpart w hw).elim (fun ⟨a, b, c⟩ => Or.inr (Or.inl ⟨b, a, c⟩))
              (fun hh => hh.elim (fun ⟨a, b, c⟩ => Or.inl ⟨b, a, c⟩) (fun ⟨a, b, c⟩ => Or.inr (Or.inr ⟨b, a, c⟩)))
          rcases skew_side C₂ C₁ h₂ h₁ P₂ P₁ hm2 hQ_of_not_P₂ hpart' (fun u hu v hv hor => hQ0 u hu v hv hor.symm)
              hp₂ hp₁ hex₁ hport₁ v ((hmem_inr v).mp hx) w' hw' hadj with ⟨v', hv', hC, hn⟩ | ⟨u', hu', hb, ha, hn⟩
          · exact ⟨.inr v', (hmem_inr v').mpr hv', hC, hn⟩
          · exact ⟨.inl u', (hmem_inl u').mpr hu',
              by change (p₁ u' && p₂ v) = true; rw [Bool.and_eq_true]; exact ⟨ha, hb⟩, hn⟩⟩,
    ⟨fun x hx hlen => by cases x with
      | inl u => change (C.colorClass (2 * C₁.color u)).length = 1 at hlen
                 rw [hcolClass1 u, List.length_map] at hlen; exact hp₁.2.2.1 u ((hmem_inl u).mp hx) hlen
      | inr v => change (C.colorClass (2 * C₂.color v + 1)).length = 1 at hlen
                 rw [hcolClass2 v, List.length_map] at hlen; exact hp₂.2.2.1 v ((hmem_inr v).mp hx) hlen,
    fun x hx y hy hne hcol => by cases x with
      | inl u => cases y with
          | inl _ => exact hp₁.2.2.2 _ ((hmem_inl _).mp hx) _ ((hmem_inl _).mp hy) (fun h => hne (by rw [h]))
                       (by dsimp only [C, ColoredCGraph.fusion] at hcol; omega)
          | inr _ => dsimp only [C, ColoredCGraph.fusion] at hcol; omega
      | inr v => cases y with
          | inl _ => dsimp only [C, ColoredCGraph.fusion] at hcol; omega
          | inr _ => exact hp₂.2.2.2 _ ((hmem_inr _).mp hx) _ ((hmem_inr _).mp hy) (fun h => hne (by rw [h]))
                       (by dsimp only [C, ColoredCGraph.fusion] at hcol; omega)⟩⟩

private def edgelessColored (k : Nat) : ColoredCGraph (Fin k) where
  graph := { verts := List.finRange k, nodup := List.nodup_finRange k,
             adj := fun _ _ => false, symm := fun _ _ => rfl, loopless := fun _ => rfl }
  color := fun _ => 0

private theorem edgelessColored_isNice (k : Nat) (hk : 0 < k) (hle : k ≤ 2) : (edgelessColored k).IsNice := by
  have hne : (edgelessColored k).graph.verts ≠ [] := fun h0 => by
    have := congrArg List.length h0; simp [edgelessColored] at this; omega
  refine ⟨⟨hne, fun a _ _ _ h4 => ?_⟩, fun c => ?_, fun _ _ hm => ?_⟩
  · rcases h4 with ⟨_, _, _, _, _, _, _, _, _, _, e1, _⟩; cases e1
  · dsimp only [edgelessColored, ColoredCGraph.colorClass]
    have hfl := List.length_filter_le (fun _ : Fin k => (0 == c)) (List.finRange k)
    simp only [List.length_finRange] at hfl; omega
  · obtain ⟨a, _, hUa⟩ := hm.1; obtain ⟨_, _, _, hadja, _⟩ := hm.2 a (List.mem_finRange a) hUa; cases hadja

private theorem isP4Free_component {V : Type} (G K : CGraph V)
    (hKs : K.IsConnected ∧ (∀ v ∈ K.verts, v ∈ G.verts) ∧
      (∀ u ∈ K.verts, ∀ v ∈ G.verts, G.adj u v = true → v ∈ K.verts) ∧
      (∀ u v, K.adj u v = G.adj u v)) (hp4 : IsP4Free G) : IsP4Free K := fun v w x y h4 => by
  rcases h4 with ⟨hv, hw, hx, hy, h1, h2, h3, h5, h6, h7, evw, ewx, exy, nvx, nvy, nwy⟩
  rw [hKs.2.2.2] at evw ewx exy nvx nvy nwy
  exact hp4 v w x y ⟨hKs.2.1 v hv, hKs.2.1 w hw, hKs.2.1 x hx, hKs.2.1 y hy,
    h1, h2, h3, h5, h6, h7, evw, ewx, exy, nvx, nvy, nwy⟩

private theorem seinsche_connected_join {V : Type} [DecidableEq V] (K : CGraph V)
    (hconn : K.IsConnected) (hp4 : IsP4Free K) (hge2 : 2 ≤ K.verts.length) :
    ∃ WK : V → Bool, (∃ u ∈ K.verts, WK u = true) ∧ (∃ v ∈ K.verts, WK v = false) ∧
      (∀ u ∈ K.verts, ∀ v ∈ K.verts, WK u ≠ WK v → K.adj u v = true) := by
  obtain ⟨WK, h1, h2, hsplit⟩ := seinsche_split K.verts.length K (Nat.le_refl _) hp4 hge2
  rcases hsplit with hunion | hjoin
  · exfalso; obtain ⟨a, ha, b, hb, hWa, hWb, hadj⟩ := ((CGraph.isConnected_iff_no_cut K).mp hconn).2 WK h1 h2
    have hbad := hunion a ha b hb (by rw [hWa, hWb]; decide); rw [hbad] at hadj; cases hadj
  · exact ⟨WK, h1, h2, hjoin⟩

private theorem combProof_complete_aux {W : Type} [DecidableEq W] :
    ∀ (n : Nat) (G : LabelledCGraph W), G.verts.length ≤ n → IsP4Free G.graph → IsTrueGraph G →
      ∃ (k : Nat) (C : ColoredCGraph (Fin k)) (h : Fin k → W), IsCombProof C G h
  | 0, G, hlen, _, htrue =>
      absurd htrue (isTrueGraph_empty_false G (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)))
  | n + 1, G, hlen, hp4, htrue => by
      by_cases h0 : G.verts = []
      · exact absurd htrue (isTrueGraph_empty_false G h0)
      · rcases hasEdge_or_edgeless G.graph with hno_edge | ⟨u₀, hu₀, v₀, hv₀, hadj0⟩
        · have hcl : IsClause G.graph (fun _ => true) :=
            ⟨fun u hu v hv _ _ => hno_edge u hu v hv, fun _ _ hf => by cases hf⟩
          rcases htrue (fun _ => true) hcl with ⟨u, hu, _, hlab⟩ | ⟨u, hu, v, hv, _, _, hlit, hdual⟩
          · exact ⟨1, edgelessColored 1, fun _ => u, edgelessColored_isNice 1 (by omega) (by omega),
              ⟨⟨fun _ _ => hu, fun _ _ _ _ hadj => by cases hadj⟩,
               fun _ _ w' hw' hadj => absurd (hno_edge u hu w' hw') (by rw [hadj]; decide)⟩,
              ⟨fun _ _ _ => hlab, fun a _ b _ hab _ => absurd (Subsingleton.elim a b) hab⟩⟩
          · have huv : u ≠ v := fun heq => atom_dual_ne_self (G.label u) (by rw [← hdual, heq])
            let h : Fin 2 → W := fun i => if i.val = 0 then u else v
            have hmem : ∀ i : Fin 2, h i ∈ G.verts :=
              fun i => by cases i using Fin.cases with | zero => exact hu | succ _ => exact hv
            refine ⟨2, edgelessColored 2, h, edgelessColored_isNice 2 (by omega) (by omega),
              ⟨⟨fun i _ => hmem i, fun _ _ _ _ hadj => by cases hadj⟩,
               fun a _ w' hw' hadj => absurd (hno_edge (h a) (hmem a) w' hw') (by rw [hadj]; decide)⟩,
              ⟨(fun a _ hlen1 => by
                  have h2 : (edgelessColored 2).colorClass ((edgelessColored 2).color a) = List.finRange 2 :=
                    List.filter_eq_self.mpr (fun _ _ => rfl)
                  rw [h2, List.length_finRange] at hlen1; cases hlen1),
               (fun a _ b _ hab _ => ?_)⟩⟩
            cases a using Fin.cases with
            | zero => cases b using Fin.cases with
                | zero => exact absurd rfl hab | succ j => rw [Subsingleton.elim j 0]; exact ⟨hlit, hdual⟩
            | succ i => cases b using Fin.cases with
                | zero => rw [Subsingleton.elim i 0]; refine ⟨by simp [h, hdual, Atom.isLiteral_dual, hlit], ?_⟩
                          dsimp only [h]; simp [hdual, Atom.dual_dual]
                | succ j => exact absurd (congrArg Fin.succ (Subsingleton.elim i j)) hab
        · have hspec := G.graph.components_spec; obtain ⟨K, hK, hu₀K⟩ := hspec.2.1 u₀ hu₀; have hKs := hspec.1 K hK
          have hv₀K : v₀ ∈ K.verts := hKs.2.2.1 u₀ hu₀K v₀ hv₀ hadj0
          have huv₀ : u₀ ≠ v₀ := fun heq => by rw [heq, G.graph.loopless] at hadj0; cases hadj0
          have hKge2 : 2 ≤ K.verts.length := by
            have := length_le_of_nodup_subset
              (List.nodup_cons.mpr ⟨fun h => huv₀ (List.mem_singleton.mp h), nodup_singleton v₀⟩)
              (fun z hz => (List.mem_cons.mp hz).elim (fun r => r ▸ hu₀K) (fun r => List.mem_singleton.mp r ▸ hv₀K))
            simp at this; exact this
          obtain ⟨WK, ⟨w₁, hw₁K, hWK₁⟩, ⟨w₂, hw₂K, hWK₂⟩, hWKjoin⟩ :=
            seinsche_connected_join K hKs.1 (isP4Free_component G.graph K hKs hp4) hKge2
          let P₁ : W → Bool := fun w => decide (w ∈ K.verts) && WK w
          let P₂ : W → Bool := fun w => decide (w ∈ K.verts) && !(WK w)
          let Q : W → Bool := fun w => !(decide (w ∈ K.verts))
          have hpart : ∀ w ∈ G.verts, (P₁ w = true ∧ P₂ w = false ∧ Q w = false) ∨
              (P₁ w = false ∧ P₂ w = true ∧ Q w = false) ∨ (P₁ w = false ∧ P₂ w = false ∧ Q w = true) :=
            fun w _ => by dsimp only [P₁, P₂, Q]; cases decide (w ∈ K.verts) <;> cases WK w <;> simp
          have hPQ : ∀ u ∈ G.verts, ∀ v ∈ G.verts, P₁ u = true → P₂ v = true → G.graph.adj u v = true :=
            fun u _ v _ huP hvP => by
              simp only [P₁, P₂, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at huP hvP
              rw [← hKs.2.2.2 u v]; exact hWKjoin u huP.1 v hvP.1 (by rw [huP.2, hvP.2]; decide)
          have hQ0 : ∀ u ∈ G.verts, ∀ v ∈ G.verts, (P₁ u = true ∨ P₂ u = true) → Q v = true →
              G.graph.adj u v = false := fun u _ v hv huPQ hvQ => by
            have huK : u ∈ K.verts :=
              huPQ.elim (fun h1 => by simp [P₁] at h1; exact h1.1) (fun h2 => by simp [P₂] at h2; exact h2.1)
            have hvK : v ∉ K.verts := by simp [Q] at hvQ; exact hvQ
            cases hadj : G.graph.adj u v with
            | false => rfl | true => exact absurd (hKs.2.2.1 u huK v hv hadj) hvK
          have len_lt_ind : ∀ (p : W → Bool) (x : W), x ∈ G.verts → p x = false → (G.induce p).verts.length ≤ n :=
            fun p x hx hpx => by
              have hlt := length_filter_lt_of_false G.verts p x hx hpx
              dsimp only [LabelledCGraph.verts, LabelledCGraph.induce, CGraph.induce] at hlen hlt ⊢; omega
          by_cases hQt : IsTrueGraph (G.induce Q)
          · obtain ⟨k, C, h, hpQ⟩ := combProof_complete_aux n (G.induce Q)
              (len_lt_ind Q w₁ (hKs.2.1 w₁ hw₁K) (by simp [Q, hw₁K])) (isP4Free_induce G.graph Q hp4) hQt
            have hQport : ColoredCGraph.IsPortion G.graph Q := fun u hu v hv huv => by
              have hnotQ : ∀ z ∈ G.verts, Q z = false → P₁ z = true ∨ P₂ z = true := fun z hz hQz =>
                (hpart z hz).elim (fun h => Or.inl h.1)
                  (fun h => h.elim (fun h => Or.inr h.2.1) (fun h => by rw [h.2.2] at hQz; cases hQz))
              cases hQu : Q u <;> cases hQv : Q v
              · exact absurd (hQu.trans hQv.symm) huv
              · exact hQ0 u hu v hv (hnotQ u hu hQu) hQv
              · exact (G.graph.symm _ _).trans (hQ0 v hv u hu (hnotQ v hv hQv) hQu)
              · exact absurd (hQu.trans hQv.symm) huv
            exact ⟨k, C, h, isCombProof_of_induce_portion C G h Q hQport hpQ⟩
          · obtain ⟨ht1, ht2⟩ := (join_union_true_iff G P₁ P₂ Q hpart
              ⟨w₁, hKs.2.1 w₁ hw₁K, by simp [P₁, hw₁K, hWK₁]⟩
              ⟨w₂, hKs.2.1 w₂ hw₂K, by simp [P₂, hw₂K, hWK₂]⟩ hPQ hQ0).mp htrue
            obtain ⟨k₁, C₁, h₁, hp₁⟩ := combProof_complete_aux n (G.induce (fun w => P₁ w || Q w))
              (len_lt_ind _ w₂ (hKs.2.1 w₂ hw₂K) (by simp [P₁, Q, hw₂K, hWK₂]))
              (isP4Free_induce G.graph _ hp4) ht1
            obtain ⟨k₂, C₂, h₂, hp₂⟩ := combProof_complete_aux n (G.induce (fun w => P₂ w || Q w))
              (len_lt_ind _ w₁ (hKs.2.1 w₁ hw₁K) (by simp [P₂, Q, hw₁K, hWK₁]))
              (isP4Free_induce G.graph _ hp4) ht2
            have hp_sum :=
              fusion_join_skewFib C₁ C₂ G h₁ h₂ P₁ P₂ Q hpart hPQ hQ0 hp₁ hp₂ hQt (isP4Free_induce G.graph Q hp4)
            exact ⟨k₁ + k₂, (C₁.fusion C₂ (fun u => P₁ (h₁ u)) (fun v => P₂ (h₂ v))).mapBij
                finSumToFin finToFinSum finSum_left_inv finSum_right_inv,
              fun x => Sum.elim h₁ h₂ (finToFinSum x),
              mapBij_isCombProof _ G (Sum.elim h₁ h₂) finSumToFin finToFinSum finSum_left_inv finSum_right_inv hp_sum⟩

/-- **Hughes (2006) Theorem 4 (`combProof_complete`):**
Every true combinatorial proposition `G` (`IsCombProp G` and `IsTrueGraph G`) admits a finite
combinatorial proof `h : C → G` on `Fin k`. -/
theorem combProof_complete {W : Type} [DecidableEq W] (G : LabelledCGraph W)
    (_hc : IsCombProp G) (ht : IsTrueGraph G) :
    ∃ (k : Nat) (C : ColoredCGraph (Fin k)) (h : Fin k → W), IsCombProof C G h :=
  combProof_complete_aux G.verts.length G (Nat.le_refl _) _hc ht

/-- **Hughes (2006) Theorem 2 (`combProp_true_iff_combProof`):**
A combinatorial proposition `G` is true iff it admits a combinatorial proof `h : C → G`. -/
theorem combProp_true_iff_combProof {W : Type} [DecidableEq W] (G : LabelledCGraph W)
    (hc : IsCombProp G) :
    IsTrueGraph G ↔ ∃ (k : Nat) (C : ColoredCGraph (Fin k)) (h : Fin k → W), IsCombProof C G h :=
  ⟨fun ht => combProof_complete G hc ht,
   fun ⟨_, C, h, hp⟩ => combProof_sound C G h hc hp⟩

/-- **Hughes (2006) Theorem 1 for `KSForm` (`ksForm_taut_iff_combProof`):**
A negation-normal-form formula `φ : KSForm` is valid iff `graphOfKSForm φ` has a combinatorial proof. -/
theorem ksForm_taut_iff_combProof (φ : KSForm) :
    (∀ α : Nat → Bool, φ.eval α = true) ↔
      ∃ (k : Nat) (C : ColoredCGraph (Fin k)) (h : Fin k → TreePos),
        IsCombProof C (graphOfKSForm φ) h :=
  (ksForm_valid_iff_graph_true φ).trans (combProp_true_iff_combProof (graphOfKSForm φ)
    (graphOfKSForm_isCombProp φ))

/-- **Hughes (2006) Theorem 1 for classical `BForm` (`bForm_taut_iff_combProof`):**
A classical binary formula `φ : BForm` is a tautology iff `graphOfBForm φ` has a combinatorial proof. -/
theorem bForm_taut_iff_combProof (φ : BForm) :
    φ.IsTautology ↔
      ∃ (k : Nat) (C : ColoredCGraph (Fin k)) (h : Fin k → TreePos),
        IsCombProof C (graphOfBForm φ) h :=
  (bForm_isTautology_iff_ksOfBForm φ).trans (ksForm_taut_iff_combProof (ksOfBForm true φ))

/-- Every tree-like Hilbert Frege proof compiles to a combinatorial proof of `graphOfBForm φ`. -/
theorem treeFrege_imp_combProof {φ : BForm} (π : TreeFregeProof φ) :
    ∃ (k : Nat) (C : ColoredCGraph (Fin k)) (h : Fin k → TreePos),
      IsCombProof C (graphOfBForm φ) h :=
  (bForm_taut_iff_combProof φ).mp (treeFrege_sound π)

/-- Every DAG Hilbert Frege proof compiles to a combinatorial proof of `graphOfBForm φ`. -/
theorem dagFrege_imp_combProof {φ : BForm} (π : DAGFregeProof φ) :
    ∃ (k : Nat) (C : ColoredCGraph (Fin k)) (h : Fin k → TreePos),
      IsCombProof C (graphOfBForm φ) h :=
  (bForm_taut_iff_combProof φ).mp (dagFrege_sound π)

/-- Every pure cut-free `KS` derivation yields a combinatorial proof of `graphOfKSForm φ`. -/
theorem ksProof_imp_combProof {φ : KSForm} (π : KSProof φ) :
    ∃ (k : Nat) (C : ColoredCGraph (Fin k)) (h : Fin k → TreePos),
      IsCombProof C (graphOfKSForm φ) h :=
  (ksForm_taut_iff_combProof φ).mp (ks_sound π)

/-- Every `KS⁺` derivation yields a combinatorial proof of `graphOfKSForm φ`. -/
theorem ksPlusProof_imp_combProof {φ : KSForm} (π : KSPlusProof φ) :
    ∃ (k : Nat) (C : ColoredCGraph (Fin k)) (h : Fin k → TreePos),
      IsCombProof C (graphOfKSForm φ) h :=
  (ksForm_taut_iff_combProof φ).mp (ksPlus_sound π)

/-- Every cut-free `SKS` derivation yields a combinatorial proof of `graphOfKSForm φ`. -/
theorem cutFreeSKSProof_imp_combProof {φ : KSForm} (π : CutFreeSKSProof φ) :
    ∃ (k : Nat) (C : ColoredCGraph (Fin k)) (h : Fin k → TreePos),
      IsCombProof C (graphOfKSForm φ) h :=
  (ksForm_taut_iff_combProof φ).mp (cutFreeSKS_sound π)

/-- Every full `SKS` derivation yields a combinatorial proof of `graphOfKSForm φ`. -/
theorem sksProof_imp_combProof {φ : KSForm} (π : SKSProof φ) :
    ∃ (k : Nat) (C : ColoredCGraph (Fin k)) (h : Fin k → TreePos),
      IsCombProof C (graphOfKSForm φ) h :=
  (ksForm_taut_iff_combProof φ).mp (sks_sound π)

/-- Every combinatorial proof of `graphOfKSForm φ` translates back to a pure cut-free `KS` proof. -/
noncomputable def combProof_imp_ksProof {V : Type} [DecidableEq V] (φ : KSForm)
    (C : ColoredCGraph V) (h : V → TreePos) (hp : IsCombProof C (graphOfKSForm φ) h) : KSProof φ :=
  ks_complete φ ((ksForm_valid_iff_graph_true φ).mpr
    (combProof_sound C (graphOfKSForm φ) h (graphOfKSForm_isP4Free φ) hp))

/-- Every combinatorial proof of `graphOfKSForm φ` translates back to an `SKS` proof. -/
noncomputable def combProof_imp_sksProof {V : Type} [DecidableEq V] (φ : KSForm)
    (C : ColoredCGraph V) (h : V → TreePos) (hp : IsCombProof C (graphOfKSForm φ) h) : SKSProof φ :=
  sks_complete φ ((ksForm_valid_iff_graph_true φ).mpr
    (combProof_sound C (graphOfKSForm φ) h (graphOfKSForm_isP4Free φ) hp))

/-! ## Section 3: Kotzig Fusion Decompositions and Computable Cook–Reckhow Verifier (`[Hughes06-E4]`) -/

/-- **Hughes (2006) Kotzig Fusion Decomposition (`HasKotzigFusionDecomp`):**
Inductive decomposition of a coloured cograph into `≤ 2`-vertex edgeless single-class leaves via
nontrivial colour-respecting portion fusions (`[Hughes06-E4]`). -/
inductive HasKotzigFusionDecomp {V : Type} : ColoredCGraph V → Prop where
  | base (C : ColoredCGraph V) :
      IsCograph C.graph →
      C.ClassAtMostTwo →
      C.numClasses = 1 →
      (∀ u ∈ C.graph.verts, ∀ v ∈ C.graph.verts, C.graph.adj u v = false) →
      HasKotzigFusionDecomp C
  | fuse (C : ColoredCGraph V) (W p₁ p₂ : V → Bool) :
      C.IsColorUnion W →
      (∃ u ∈ C.graph.verts, W u = true) →
      (∃ v ∈ C.graph.verts, W v = false) →
      ColoredCGraph.IsPortion (C.induce W).graph p₁ →
      ColoredCGraph.IsPortion (C.induce (fun v => !(W v))).graph p₂ →
      (∀ u ∈ C.graph.verts, ∀ v ∈ C.graph.verts, W u = true → W v = false →
        C.graph.adj u v = (p₁ u && p₂ v)) →
      HasKotzigFusionDecomp (C.induce W) →
      HasKotzigFusionDecomp (C.induce (fun v => !(W v))) →
      HasKotzigFusionDecomp C

private theorem two_in_colorClass_all_or {V : Type} [DecidableEq V] (C : ColoredCGraph V)
    (hcat : C.ClassAtMostTwo) {u v : V} (hu : u ∈ C.graph.verts) (hv : v ∈ C.graph.verts)
    (huv : u ≠ v) (hcol : C.color u = C.color v) :
    (C.colorClass (C.color u)).length = 2 ∧ ∀ z ∈ C.graph.verts, C.color z = C.color u → z = u ∨ z = v := by
  have hnd2 : [u, v].Nodup := List.nodup_cons.mpr ⟨fun h => huv (List.mem_singleton.mp h), nodup_singleton v⟩
  have hge2 : [u, v].length ≤ (C.colorClass (C.color u)).length :=
    length_le_of_nodup_subset hnd2 fun z hz => (List.mem_cons.mp hz).elim
      (fun r => by rw [r]; exact List.mem_filter.mpr ⟨hu, by simp⟩)
      (fun r => by rw [List.mem_singleton.mp r]; exact List.mem_filter.mpr ⟨hv, by simp [hcol]⟩)
  have hle2 := hcat (C.color u); simp only [List.length_cons, List.length_nil] at hge2
  refine ⟨by omega, fun z hz hzc => Classical.byContradiction fun hne => ?_⟩
  have hnd3 : [u, v, z].Nodup := List.nodup_cons.mpr
    ⟨fun h => (List.mem_cons.mp h).elim huv (fun h2 => hne (Or.inl (List.mem_singleton.mp h2).symm)),
     List.nodup_cons.mpr ⟨fun h => hne (Or.inr (List.mem_singleton.mp h).symm), nodup_singleton z⟩⟩
  have hge3 : [u, v, z].length ≤ (C.colorClass (C.color u)).length :=
    length_le_of_nodup_subset hnd3 fun w hw => (List.mem_cons.mp hw).elim
      (fun r => by rw [r]; exact List.mem_filter.mpr ⟨hu, by simp⟩) fun hw' => (List.mem_cons.mp hw').elim
        (fun r => by rw [r]; exact List.mem_filter.mpr ⟨hv, by simp [hcol]⟩)
        (fun r => by rw [List.mem_singleton.mp r]; exact List.mem_filter.mpr ⟨hz, by simp [hzc]⟩)
  simp only [List.length_cons, List.length_nil] at hge3; omega

private theorem nice_adj_ne_color {V : Type} [DecidableEq V] (C : ColoredCGraph V) (hn : C.IsNice)
    {u v : V} (hu : u ∈ C.graph.verts) (hv : v ∈ C.graph.verts) (hadj : C.graph.adj u v = true) :
    C.color u ≠ C.color v := fun hcol => by
  have huv : u ≠ v := fun he => by rw [he, C.graph.loopless] at hadj; cases hadj
  obtain ⟨hlen2, hall⟩ := two_in_colorClass_all_or C hn.2.1 hu hv huv hcol
  let U : V → Bool := fun z => C.color z == C.color u
  exact hn.2.2 U ⟨⟨u, hu, by simp [U]⟩, fun a _ b _ h => by simp [U, h],
    fun z _ hUz => by dsimp only [U] at hUz; rw [beq_iff_eq.mp hUz]; exact hlen2⟩
    ⟨⟨u, hu, by simp [U]⟩, fun w hw hUw => (hall w hw (beq_iff_eq.mp hUw)).elim
      (fun hwu => ⟨v, hv, by simp [U, hcol], hwu ▸ hadj, fun z hz hUz hadjz =>
        (hall z hz (beq_iff_eq.mp hUz)).elim (fun hzu => by rw [hwu, hzu, C.graph.loopless] at hadjz; cases hadjz) id⟩)
      (fun hwv => ⟨u, hu, by simp [U], hwv ▸ (C.graph.symm v u).trans hadj, fun z hz hUz hadjz =>
        (hall z hz (beq_iff_eq.mp hUz)).elim id (fun hzv => by rw [hwv, hzv, C.graph.loopless] at hadjz; cases hadjz)⟩)⟩

private theorem isNice_of_fusion_induce {V : Type} [DecidableEq V] (C : ColoredCGraph V)
    (W p₁ p₂ : V → Bool) (hUW : C.IsColorUnion W)
    (hne₁ : ∃ u ∈ C.graph.verts, W u = true) (_hne₂ : ∃ v ∈ C.graph.verts, W v = false)
    (hp₁ : ColoredCGraph.IsPortion (C.induce W).graph p₁)
    (hp₂ : ColoredCGraph.IsPortion (C.induce (fun v => !(W v))).graph p₂)
    (hadj_cross : ∀ u ∈ C.graph.verts, ∀ v ∈ C.graph.verts, W u = true → W v = false →
      C.graph.adj u v = (p₁ u && p₂ v))
    (hn₁ : (C.induce W).IsNice) (hn₂ : (C.induce (fun v => !(W v))).IsNice) : C.IsNice := by
  let C₁ := C.induce W; let C₂ := C.induce (fun v => !(W v)); let F := C₁.fusion C₂ p₁ p₂
  have hF : F.IsNice := ColoredCGraph.fusion_preserves_nice C₁ C₂ p₁ p₂ hn₁ hn₂ hp₁ hp₂
  let emb : V → V ⊕ V := fun v => if W v then .inl v else .inr v; let proj : V ⊕ V → V := Sum.elim id id
  have hleft : ∀ v, proj (emb v) = v := fun v => by dsimp only [emb, proj]; cases W v <;> rfl
  have hemb_mem : ∀ v ∈ C.graph.verts, emb v ∈ F.graph.verts := fun v hv => by
    dsimp only [F, C₁, C₂, ColoredCGraph.fusion, ColoredCGraph.induce, CGraph.induce, emb]
    rw [List.mem_append, List.mem_map, List.mem_map]
    cases hWv : W v
    · exact Or.inr ⟨v, List.mem_filter.mpr ⟨hv, by simp [hWv]⟩, rfl⟩
    · exact Or.inl ⟨v, List.mem_filter.mpr ⟨hv, hWv⟩, rfl⟩
  have hproj_mem : ∀ x ∈ F.graph.verts, proj x ∈ C.graph.verts := fun x hx => by
    dsimp only [F, C₁, C₂, ColoredCGraph.fusion, ColoredCGraph.induce, CGraph.induce, proj] at hx ⊢
    rcases List.mem_append.mp hx with h | h <;> obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h <;>
      exact (List.mem_filter.mp ha).1
  have hemb_adj : ∀ u ∈ C.graph.verts, ∀ v ∈ C.graph.verts, F.graph.adj (emb u) (emb v) = C.graph.adj u v :=
    fun u hu v hv => by
      dsimp only [F, C₁, C₂, ColoredCGraph.fusion, ColoredCGraph.induce, CGraph.induce, emb]
      cases hWu : W u <;> cases hWv : W v <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact (C.graph.symm u v).trans (hadj_cross v hv u hu hWv hWu) |>.symm
      · exact (hadj_cross u hu v hv hWu hWv).symm
  have hemb_proj : ∀ x ∈ F.graph.verts, emb (proj x) = x := fun x hx => by
    dsimp only [F, C₁, C₂, ColoredCGraph.fusion, ColoredCGraph.induce, CGraph.induce, emb, proj] at hx ⊢
    rcases List.mem_append.mp hx with h | h <;> obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    · simp [(List.mem_filter.mp ha).2]
    · have hWa := (List.mem_filter.mp ha).2; simp at hWa; simp [hWa]
  have hcol_iff : ∀ u ∈ C.graph.verts, ∀ v ∈ C.graph.verts,
      (F.color (emb u) == F.color (emb v)) = (C.color u == C.color v) := fun u hu v hv => by
    dsimp only [F, C₁, C₂, ColoredCGraph.fusion, ColoredCGraph.induce, emb]
    cases hWu : W u <;> cases hWv : W v <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      by_cases h : C.color u = C.color v
    · simp [h]
    · simp [beq_false_of_ne h, beq_false_of_ne (by omega : 2 * C.color u + 1 ≠ 2 * C.color v + 1)]
    · have hbad := hUW u hu v hv h; rw [hWu, hWv] at hbad; cases hbad
    · simp [beq_false_of_ne h, beq_false_of_ne (by omega : 2 * C.color u + 1 ≠ 2 * C.color v)]
    · have hbad := hUW u hu v hv h; rw [hWu, hWv] at hbad; cases hbad
    · simp [beq_false_of_ne h, beq_false_of_ne (by omega : 2 * C.color u ≠ 2 * C.color v + 1)]
    · simp [h]
    · simp [beq_false_of_ne h, beq_false_of_ne (by omega : 2 * C.color u ≠ 2 * C.color v)]
  have inj_e : ∀ a b, emb a = emb b → a = b :=
    fun a b h => by have h' := congrArg proj h; rwa [hleft a, hleft b] at h'
  letI : BEq (V ⊕ V) := instBEqOfDecidableEq
  haveI : LawfulBEq (V ⊕ V) := { eq_of_beq := of_decide_eq_true, rfl := decide_eq_true rfl }
  refine ⟨⟨(fun h0 => by obtain ⟨u, hu, _⟩ := hne₁; rw [h0] at hu; cases hu), fun v w x y h4 => ?_⟩,
    fun c => ?_, fun U hU hm => ?_⟩
  · rcases h4 with ⟨hv, hw, hx, hy, h1, h2, h3, h5, h6, h7, evw, ewx, exy, nvx, nvy, nwy⟩
    rw [← hemb_adj v hv w hw] at evw; rw [← hemb_adj w hw x hx] at ewx; rw [← hemb_adj x hx y hy] at exy
    rw [← hemb_adj v hv x hx] at nvx; rw [← hemb_adj v hv y hy] at nvy; rw [← hemb_adj w hw y hy] at nwy
    exact hF.1.2 _ _ _ _ ⟨hemb_mem v hv, hemb_mem w hw, hemb_mem x hx, hemb_mem y hy, fun h => h1 (inj_e _ _ h),
      fun h => h2 (inj_e _ _ h), fun h => h3 (inj_e _ _ h), fun h => h5 (inj_e _ _ h),
      fun h => h6 (inj_e _ _ h), fun h => h7 (inj_e _ _ h), evw, ewx, exy, nvx, nvy, nwy⟩
  · by_cases hex : ∃ u ∈ C.graph.verts, C.color u = c
    · obtain ⟨u, hu, rfl⟩ := hex
      have hle : ((C.colorClass (C.color u)).map emb).length ≤ (F.colorClass (F.color (emb u))).length :=
        length_le_of_nodup_subset (nodup_map_of_inj inj_e (nodup_filter _ C.graph.nodup)) fun x hx => by
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx; obtain ⟨haV, hac⟩ := List.mem_filter.mp ha
          exact List.mem_filter.mpr ⟨hemb_mem a haV, by rw [hcol_iff a haV u hu]; exact hac⟩
      rw [List.length_map] at hle; exact Nat.le_trans hle (hF.2.1 (F.color (emb u)))
    · have hemp : C.colorClass c = [] := List.filter_eq_nil_iff.mpr fun u hu hb => hex ⟨u, hu, beq_iff_eq.mp hb⟩
      rw [hemp]; simp
  · let U' : V ⊕ V → Bool := fun x => U (proj x)
    have hU' : F.IsUnionOfTwoClasses U' :=
      ⟨(let ⟨u, hu, hUu⟩ := hU.1; ⟨emb u, hemb_mem u hu, by dsimp only [U']; rw [hleft u]; exact hUu⟩),
       fun x hx y hy hcol => by
         have hpx := hproj_mem x hx; have hpy := hproj_mem y hy; dsimp only [U']
         refine hU.2.1 _ hpx _ hpy (beq_iff_eq.mp ?_)
         rw [← hcol_iff _ hpx _ hpy, hemb_proj x hx, hemb_proj y hy, hcol]; simp,
       fun x hx hUx => by
         have hpx := hproj_mem x hx
         have hge2 : ((C.colorClass (C.color (proj x))).map emb).length ≤ (F.colorClass (F.color x)).length :=
           length_le_of_nodup_subset (nodup_map_of_inj inj_e (nodup_filter _ C.graph.nodup)) fun y hy => by
             obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy; obtain ⟨haV, hac⟩ := List.mem_filter.mp ha
             exact List.mem_filter.mpr
               ⟨hemb_mem a haV, by rw [← hemb_proj x hx, hcol_iff a haV (proj x) hpx]; exact hac⟩
         rw [List.length_map, hU.2.2 (proj x) hpx hUx] at hge2; have := hF.2.1 (F.color x); omega⟩
    have hm' : ColoredCGraph.InducesMatching F.graph U' :=
      ⟨(let ⟨w, hw, hUw⟩ := hm.1; ⟨emb w, hemb_mem w hw, by dsimp only [U']; rw [hleft w]; exact hUw⟩),
       fun x hx hUx => by
         obtain ⟨w', hw', hUw', hadj, huniq⟩ := hm.2 (proj x) (hproj_mem x hx) hUx
         refine ⟨emb w', hemb_mem w' hw', by dsimp only [U']; rw [hleft w']; exact hUw',
           (by rw [← hemb_proj x hx, hemb_adj _ (hproj_mem x hx) w' hw']; exact hadj),
           fun z hz hUz hadjz => by
             have hpz := hproj_mem z hz
             rw [← hemb_proj z hz, huniq _ hpz hUz
               (by rw [← hemb_adj _ (hproj_mem x hx) _ hpz, hemb_proj x hx, hemb_proj z hz]; exact hadjz)]⟩⟩
    exact hF.2.2 U' hU' hm'

private theorem nice_one_class_edgeless {V : Type} [DecidableEq V] (C : ColoredCGraph V) (hn : C.IsNice)
    (h1 : C.numClasses = 1) :
    ∀ u ∈ C.graph.verts, ∀ v ∈ C.graph.verts, C.graph.adj u v = false := by
  intro u hu v hv
  cases hadj : C.graph.adj u v with
  | false => rfl
  | true =>
      exfalso
      have hne := nice_adj_ne_color C hn hu hv hadj
      have hcu : C.color u ∈ C.colorsOf := mem_dedupList.mpr (List.mem_map.mpr ⟨u, hu, rfl⟩)
      have hcv : C.color v ∈ C.colorsOf := mem_dedupList.mpr (List.mem_map.mpr ⟨v, hv, rfl⟩)
      dsimp only [ColoredCGraph.numClasses] at h1
      cases hcs : C.colorsOf with
      | nil => simp [hcs] at h1
      | cons c cs => cases cs with
          | nil =>
              rw [hcs, List.mem_singleton] at hcu hcv
              exact hne (hcu.trans hcv.symm)
          | cons _ _ => simp [hcs] at h1

private theorem colorsOf_ne_nil_of_verts_ne {V : Type} [DecidableEq V] (C : ColoredCGraph V)
    (hne : C.graph.verts ≠ []) : C.colorsOf ≠ [] := by
  intro h0
  cases hvs : C.graph.verts with
  | nil => exact hne hvs
  | cons u _ =>
      have hmem : C.color u ∈ C.colorsOf :=
        mem_dedupList.mpr (List.mem_map.mpr ⟨u, hvs ▸ List.mem_cons_self, rfl⟩)
      rw [h0] at hmem; cases hmem

private theorem isNice_of_one_class {V : Type} (C : ColoredCGraph V)
    (hcog : IsCograph C.graph) (hcat : C.ClassAtMostTwo)
    (hno : ∀ u ∈ C.graph.verts, ∀ v ∈ C.graph.verts, C.graph.adj u v = false) : C.IsNice :=
  ⟨hcog, hcat, fun _ _ hm => by
    obtain ⟨w, hw, hUw⟩ := hm.1
    obtain ⟨w', hw', _, hadj, _⟩ := hm.2 w hw hUw
    rw [hno w hw w' hw'] at hadj; cases hadj⟩

private theorem hasKotzigFusionDecomp_aux {V : Type} [DecidableEq V] :
    ∀ (n : Nat) (C : ColoredCGraph V), C.numClasses ≤ n → C.IsNice → HasKotzigFusionDecomp C
  | 0, C, hle, hn => by
      have h0 : C.colorsOf = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hle)
      exact absurd h0 (colorsOf_ne_nil_of_verts_ne C hn.1.1)
  | 1, C, hle, hn => by
      have h1 : C.numClasses = 1 := by
        have hne := colorsOf_ne_nil_of_verts_ne C hn.1.1
        cases hcs : C.colorsOf with
        | nil => exact absurd hcs hne
        | cons _ cs => cases cs with
            | nil => simp [ColoredCGraph.numClasses, hcs]
            | cons _ _ => dsimp only [ColoredCGraph.numClasses] at hle; rw [hcs] at hle; simp at hle
      exact HasKotzigFusionDecomp.base C hn.1 hn.2.1 h1 (nice_one_class_edgeless C hn h1)
  | n + 2, C, hle, hn => by
      by_cases hle' : C.numClasses ≤ n + 1
      · exact hasKotzigFusionDecomp_aux (n + 1) C hle' hn
      · have hge2 : 2 ≤ C.numClasses := by omega
        obtain ⟨W, p₁, p₂, hUW, hne₁, hne₂, hn₁, hn₂, _, hlt₁, _, hlt₂, hp₁, hp₂, hcross⟩ :=
          C.nice_exists_nontrivial_fusion hn hge2
        exact HasKotzigFusionDecomp.fuse C W p₁ p₂ hUW hne₁ hne₂ hp₁ hp₂ hcross
          (hasKotzigFusionDecomp_aux (n + 1) (C.induce W) (by omega) hn₁)
          (hasKotzigFusionDecomp_aux (n + 1) (C.induce (fun v => !(W v))) (by omega) hn₂)

private theorem isNice_of_hasKotzigFusionDecomp {V : Type} [DecidableEq V] {C : ColoredCGraph V}
    (hd : HasKotzigFusionDecomp C) : C.IsNice := by
  induction hd with
  | base C hcog hcat _ hno => exact isNice_of_one_class C hcog hcat hno
  | fuse C W p₁ p₂ hUW hne₁ hne₂ hp₁ hp₂ hcross _ _ ih₁ ih₂ =>
      exact isNice_of_fusion_induce C W p₁ p₂ hUW hne₁ hne₂ hp₁ hp₂ hcross ih₁ ih₂

/-- **Hughes (2006) Fusion Decomposition Equivalence (`[Hughes06-E4]`):**
A coloured graph `C` is nice iff it admits a Kotzig fusion decomposition `HasKotzigFusionDecomp C`. -/
theorem isNice_iff_hasKotzigFusionDecomp {V : Type} [DecidableEq V] (C : ColoredCGraph V) :
    C.IsNice ↔ HasKotzigFusionDecomp C :=
  ⟨fun hn => hasKotzigFusionDecomp_aux C.numClasses C (Nat.le_refl _) hn, isNice_of_hasKotzigFusionDecomp⟩

/-- Computable check for `ClassAtMostTwo C`. -/
def classAtMostTwoBool {V : Type} (C : ColoredCGraph V) : Bool :=
  C.graph.verts.all (fun u => decide ((C.colorClass (C.color u)).length ≤ 2))

/-- `classAtMostTwoBool C = true` iff `C.ClassAtMostTwo`. -/
theorem classAtMostTwoBool_iff {V : Type} (C : ColoredCGraph V) :
    classAtMostTwoBool C = true ↔ C.ClassAtMostTwo := by
  simp only [classAtMostTwoBool, ColoredCGraph.ClassAtMostTwo, List.all_eq_true, decide_eq_true_eq]
  refine ⟨fun h c => ?_, fun h u _ => h (C.color u)⟩
  by_cases hex : ∃ u ∈ C.graph.verts, C.color u = c
  · obtain ⟨u, hu, rfl⟩ := hex; exact h u hu
  · have hemp : C.colorClass c = [] := List.filter_eq_nil_iff.mpr fun u hu hb => hex ⟨u, hu, beq_iff_eq.mp hb⟩
    rw [hemp]; simp

/-- Computable check for `C.IsColorUnion W`. -/
def isColorUnionBool {V : Type} (C : ColoredCGraph V) (W : V → Bool) : Bool :=
  C.graph.verts.all (fun u => C.graph.verts.all (fun v => if C.color u == C.color v then W u == W v else true))

/-- `isColorUnionBool C W = true` iff `C.IsColorUnion W`. -/
theorem isColorUnionBool_iff {V : Type} (C : ColoredCGraph V) (W : V → Bool) :
    isColorUnionBool C W = true ↔ C.IsColorUnion W := by
  simp only [isColorUnionBool, ColoredCGraph.IsColorUnion, List.all_eq_true]
  exact ⟨fun h u hu v hv hc => by have hb := h u hu v hv; simp [hc] at hb; exact hb,
    fun h u hu v hv => by by_cases hc : C.color u = C.color v <;> simp [hc] <;> exact h u hu v hv hc⟩

/-- Computable check for `IsPortion G p`. -/
def isPortionBool {V : Type} (G : CGraph V) (p : V → Bool) : Bool :=
  G.verts.all (fun u => G.verts.all (fun v => if p u != p v then !(G.adj u v) else true))

/-- `isPortionBool G p = true` iff `ColoredCGraph.IsPortion G p`. -/
theorem isPortionBool_iff {V : Type} (G : CGraph V) (p : V → Bool) :
    isPortionBool G p = true ↔ ColoredCGraph.IsPortion G p := by
  simp only [isPortionBool, ColoredCGraph.IsPortion, List.all_eq_true]
  exact ⟨fun h u hu v hv huv => by have hb := h u hu v hv; simp [bne_iff_ne.mpr huv] at hb; exact hb,
    fun h u hu v hv => if huv : p u = p v then by simp [huv] else by simp [bne_iff_ne.mpr huv, h u hu v hv huv]⟩

/-- Computable check for graph homomorphism `IsGraphHom G H h`. -/
def isGraphHomBool {V W : Type} [DecidableEq W] (G : CGraph V) (H : CGraph W) (h : V → W) : Bool :=
  G.verts.all (fun u => decide (h u ∈ H.verts)) &&
  G.verts.all (fun u => G.verts.all (fun v => if G.adj u v then H.adj (h u) (h v) else true))

/-- `isGraphHomBool G H h = true` iff `IsGraphHom G H h`. -/
theorem isGraphHomBool_iff {V W : Type} [DecidableEq W] (G : CGraph V) (H : CGraph W) (h : V → W) :
    isGraphHomBool G H h = true ↔ IsGraphHom G H h := by
  simp only [isGraphHomBool, IsGraphHom, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨hm, he⟩ => ⟨hm, fun u hu v hv hadj => by have hb := he u hu v hv; rwa [hadj] at hb⟩,
    fun ⟨hm, he⟩ => ⟨hm, fun u hu v hv => if hadj : G.adj u v = true
      then by simp [hadj, he u hu v hv hadj] else by simp [hadj]⟩⟩

/-- Computable check for skew fibration `IsSkewFibration G H h`. -/
def isSkewFibBool {V W : Type} [DecidableEq W] (G : CGraph V) (H : CGraph W) (h : V → W) : Bool :=
  isGraphHomBool G H h && G.verts.all (fun v => H.verts.all (fun w' =>
    if H.adj (h v) w' then G.verts.any (fun u => G.adj v u && !(H.adj (h u) w')) else true))

/-- `isSkewFibBool G H h = true` iff `IsSkewFibration G H h`. -/
theorem isSkewFibBool_iff {V W : Type} [DecidableEq W] (G : CGraph V) (H : CGraph W) (h : V → W) :
    isSkewFibBool G H h = true ↔ IsSkewFibration G H h := by
  simp only [isSkewFibBool, IsSkewFibration, Bool.and_eq_true, isGraphHomBool_iff, List.all_eq_true]
  exact ⟨fun ⟨hhom, hsf⟩ => ⟨hhom, fun v hv w' hw' hadj => by
      have hb := hsf v hv w' hw'; rw [hadj] at hb; simpa [List.any_eq_true, Bool.not_eq_true'] using hb⟩,
    fun ⟨hhom, hsf⟩ => ⟨hhom, fun v hv w' hw' => if hadj : H.adj (h v) w' = true
      then by simpa [hadj, List.any_eq_true, Bool.not_eq_true'] using hsf v hv w' hw' hadj else by simp [hadj]⟩⟩

/-- Computable check for `IsAxiomatic C G h` (`1`-class to `.tt`; `2`-class to complementary literals). -/
def isAxiomaticBool {V W : Type} [DecidableEq V] (C : ColoredCGraph V) (G : LabelledCGraph W) (h : V → W) : Bool :=
  C.graph.verts.all (fun v => if (C.colorClass (C.color v)).length == 1 then G.label (h v) == Atom.tt else true) &&
  C.graph.verts.all (fun u => C.graph.verts.all (fun v =>
    if (u != v) && (C.color u == C.color v) then (G.label (h u)).isLiteral && (G.label (h v) == (G.label (h u)).dual)
    else true))

/-- `isAxiomaticBool C G h = true` iff `IsAxiomatic C G h`. -/
theorem isAxiomaticBool_iff {V W : Type} [DecidableEq V] (C : ColoredCGraph V)
    (G : LabelledCGraph W) (h : V → W) : isAxiomaticBool C G h = true ↔ IsAxiomatic C G h := by
  simp only [isAxiomaticBool, IsAxiomatic, Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun ⟨h1, h2⟩ => ⟨fun v hv hl => by have hb := h1 v hv; simp [hl] at hb; exact hb,
      fun u hu v hv huv hcol => by have hb := h2 u hu v hv; simp [bne_iff_ne.mpr huv, hcol] at hb; exact hb⟩,
    fun ⟨h1, h2⟩ => ⟨fun v hv => by
        by_cases hl : (C.colorClass (C.color v)).length = 1
        · simp [hl, h1 v hv hl]
        · simp [beq_false_of_ne hl],
      fun u hu v hv => by
        by_cases hc : u ≠ v ∧ C.color u = C.color v
        · obtain ⟨hl, hd⟩ := h2 u hu v hv hc.1 hc.2; simp [bne_iff_ne.mpr hc.1, hc.2, hl, hd]
        · exact if huv : u = v then by subst huv; simp
          else by simp [bne_iff_ne.mpr huv, beq_false_of_ne (fun hc' => hc ⟨huv, hc'⟩)]⟩⟩

private theorem induce_isNice_of_colorUnion {V : Type} [DecidableEq V] (C : ColoredCGraph V)
    (hn : C.IsNice) (W : V → Bool) (hUW : C.IsColorUnion W)
    (hne : ∃ u ∈ C.graph.verts, W u = true) : (C.induce W).IsNice := by
  let C' := C.induce W
  have hmem : ∀ v, v ∈ C'.graph.verts ↔ v ∈ C.graph.verts ∧ W v = true := fun _ => List.mem_filter
  have hcol_sub : ∀ c, (C'.colorClass c).length ≤ (C.colorClass c).length := fun c =>
    length_le_of_nodup_subset (nodup_filter _ (nodup_filter _ C.graph.nodup)) fun z hz =>
      let ⟨hz1, hz2⟩ := List.mem_filter.mp hz; List.mem_filter.mpr ⟨((hmem z).mp hz1).1, hz2⟩
  have hcol_eq : ∀ u ∈ C'.graph.verts, (C'.colorClass (C'.color u)).length = (C.colorClass (C.color u)).length :=
    fun u hu => by
      have hu' := (hmem u).mp hu; have hle1 := hcol_sub (C.color u)
      have hle2 : (C.colorClass (C.color u)).length ≤ (C'.colorClass (C.color u)).length :=
        length_le_of_nodup_subset (nodup_filter _ C.graph.nodup) fun z hz => by
          obtain ⟨hzV, hzc⟩ := List.mem_filter.mp hz
          exact List.mem_filter.mpr ⟨(hmem z).mpr ⟨hzV, (hUW z hzV u hu'.1 (beq_iff_eq.mp hzc)).trans hu'.2⟩, hzc⟩
      dsimp only [C', ColoredCGraph.induce] at hle1 hle2 ⊢; omega
  refine ⟨⟨(fun h0 => by obtain ⟨u, hu, hWu⟩ := hne; have hu' := (hmem u).mpr ⟨hu, hWu⟩; rw [h0] at hu'; cases hu'),
    isP4Free_induce C.graph W hn.1.2⟩, fun c => Nat.le_trans (hcol_sub c) (hn.2.1 c), fun U hU hm => ?_⟩
  let U' : V → Bool := fun v => W v && U v
  have hU' : C.IsUnionOfTwoClasses U' :=
    ⟨(let ⟨u, hu, hUu⟩ := hU.1; have hu' := (hmem u).mp hu; ⟨u, hu'.1, by simp [U', hu'.2, hUu]⟩),
     fun a ha b hb hcol => by
       have hWa := hUW a ha b hb hcol; dsimp only [U']
       by_cases hWa_v : W a = true
       · have hWb_v : W b = true := hWa.symm.trans hWa_v
         simp only [hWa_v, hWb_v, Bool.true_and]
         exact hU.2.1 a ((hmem a).mpr ⟨ha, hWa_v⟩) b ((hmem b).mpr ⟨hb, hWb_v⟩) hcol
       · have hWa_f := Bool.eq_false_iff.mpr hWa_v; simp only [hWa_f, hWa.symm.trans hWa_f, Bool.false_and],
     fun u hu hUu' => by
       simp only [U', Bool.and_eq_true] at hUu'
       rw [← hcol_eq u ((hmem u).mpr ⟨hu, hUu'.1⟩)]
       exact hU.2.2 u ((hmem u).mpr ⟨hu, hUu'.1⟩) hUu'.2⟩
  have hm' : ColoredCGraph.InducesMatching C.graph U' :=
    ⟨(let ⟨w, hw, hUw⟩ := hm.1; have hw' := (hmem w).mp hw; ⟨w, hw'.1, by simp [U', hw'.2, hUw]⟩),
     fun w hw hUw => by
       simp only [U', Bool.and_eq_true] at hUw
       obtain ⟨w', hw', hUw', hadj, huniq⟩ := hm.2 w ((hmem w).mpr ⟨hw, hUw.1⟩) hUw.2
       have hw'' := (hmem w').mp hw'
       exact ⟨w', hw''.1, by simp [U', hw''.2, hUw'], hadj, fun z hz hUz hadjz => by
         simp only [U', Bool.and_eq_true] at hUz; exact huniq z ((hmem z).mpr ⟨hz, hUz.1⟩) hUz.2 hadjz⟩⟩
  exact hn.2.2 U' hU' hm'

private def dedupCompsAux {V : Type} [DecidableEq V] : Nat → List (CGraph V) → List (CGraph V)
  | 0, _ | _ + 1, [] => []
  | n + 1, K :: Ks => K :: dedupCompsAux n (Ks.filter (fun K' => K'.verts != K.verts))

private def dedupCompsPoly {V : Type} [DecidableEq V] (Ks : List (CGraph V)) : List (CGraph V) :=
  dedupCompsAux Ks.length Ks

private theorem dedupCompsAux_mem {V : Type} [DecidableEq V] :
    ∀ (n : Nat) (Ks : List (CGraph V)) (K : CGraph V), Ks.length ≤ n → K ∈ dedupCompsAux n Ks → K ∈ Ks
  | 0, [], _, _, h | _ + 1, [], _, _, h => nomatch h
  | 0, _ :: _, _, hle, _ => by simp at hle
  | n + 1, K' :: Ks, K, hle, h => by
      dsimp only [dedupCompsAux] at h
      rcases List.mem_cons.mp h with rfl | h'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_filter.mp (dedupCompsAux_mem n _ K
          (Nat.le_trans (List.length_filter_le _ _) (by simp at hle; omega)) h')).1

private theorem ex_dedupCompsAux {V : Type} [DecidableEq V] :
    ∀ (n : Nat) (Ks : List (CGraph V)) (K : CGraph V),
      Ks.length ≤ n → K ∈ Ks → ∃ K' ∈ dedupCompsAux n Ks, K'.verts = K.verts
  | 0, [], _, _, h | _ + 1, [], _, _, h => nomatch h
  | 0, _ :: _, _, hle, _ => by simp at hle
  | n + 1, K' :: Ks, K, hle, h => by
      by_cases heq : K.verts = K'.verts
      · exact ⟨K', List.mem_cons_self, heq.symm⟩
      · rcases List.mem_cons.mp h with rfl | hKs
        · exact absurd rfl heq
        · have hfl : (Ks.filter (fun K'' => K''.verts != K'.verts)).length ≤ n :=
            Nat.le_trans (List.length_filter_le _ _) (by simp at hle; omega)
          obtain ⟨K₀, hK₀, hK₀v⟩ := ex_dedupCompsAux n (Ks.filter (fun K'' => K''.verts != K'.verts))
            K hfl (List.mem_filter.mpr ⟨hKs, bne_iff_ne.mpr heq⟩)
          exact ⟨K₀, List.mem_cons_of_mem _ hK₀, hK₀v⟩

private theorem dedupCompsAux_nodup_verts {V : Type} [DecidableEq V] :
    ∀ (n : Nat) (Ks : List (CGraph V)), Ks.length ≤ n → ((dedupCompsAux n Ks).map CGraph.verts).Nodup
  | 0, [], _ | _ + 1, [], _ => List.nodup_nil
  | 0, _ :: _, hle => by simp at hle
  | n + 1, K :: Ks, hle => by
      have hfl : (Ks.filter (fun K'' => K''.verts != K.verts)).length ≤ n :=
        Nat.le_trans (List.length_filter_le _ _) (by simp at hle; omega)
      dsimp only [dedupCompsAux, List.map_cons]
      refine List.nodup_cons.mpr ⟨fun hm => ?_,
        dedupCompsAux_nodup_verts n (Ks.filter (fun K'' => K''.verts != K.verts)) hfl⟩
      obtain ⟨K', hK', hK'v⟩ := List.mem_map.mp hm
      exact bne_iff_ne.mp (List.mem_filter.mp (dedupCompsAux_mem n _ K' hfl hK')).2 hK'v

private theorem list_nodup_getElem_ne {α : Type} :
    ∀ (L : List α), L.Nodup → ∀ (i j : Nat) (hi : i < L.length) (hj : j < L.length), i ≠ j → L[i] ≠ L[j]
  | [], _, _, _, hi, _, _ => by simp at hi
  | _ :: _, _, 0, 0, _, _, hij => absurd rfl hij
  | _ :: xs, hnd, 0, j + 1, _, hj, _ => fun heq => by
      rw [List.nodup_cons] at hnd; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
      exact hnd.1 (heq ▸ List.getElem_mem (by simp at hj; omega : j < xs.length))
  | _ :: xs, hnd, i + 1, 0, hi, _, _ => fun heq => by
      rw [List.nodup_cons] at hnd; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
      exact hnd.1 (heq.symm ▸ List.getElem_mem (by simp at hi; omega : i < xs.length))
  | _ :: xs, hnd, i + 1, j + 1, hi, hj, hij => list_nodup_getElem_ne xs (List.nodup_cons.mp hnd).2 i j
      (by simp at hi; omega) (by simp at hj; omega) (fun h => hij (congrArg Nat.succ h))

private theorem getElem_verts_ne_of_nodup {V : Type} {L : List (CGraph V)}
    (hnd : (L.map CGraph.verts).Nodup) {i j : Nat} (hi : i < L.length) (hj : j < L.length)
    (hij : i ≠ j) : (L[i]).verts ≠ (L[j]).verts := by
  have hne := list_nodup_getElem_ne (L.map CGraph.verts) hnd i j (by simp [hi]) (by simp [hj]) hij
  simpa using hne

private theorem walk_preserves_cut {V : Type} (G : CGraph V) (P : V → Bool)
    (hcut : ∀ a ∈ G.verts, ∀ b ∈ G.verts, P a ≠ P b → G.adj a b = false) : ∀ {u v : V}, G.Walk u v → P u = P v
  | _, _, .nil _ => rfl
  | u, _, @CGraph.Walk.cons _ _ _ b _ hu hadj rest => by
      have hPb : P u = P b := by cases hPu : P u <;> cases hPb' : P b <;> first | rfl |
        (have hf := hcut u hu b rest.start_mem (by rw [hPu, hPb']; decide); rw [hf] at hadj; cases hadj)
      exact hPb.trans (walk_preserves_cut G P hcut rest)

private def splitPairPoly {V : Type} [DecidableEq V] (K : CGraph V) : List V × List V :=
  match K.verts with
  | [] => ([], [])
  | x :: _ =>
      let A := K.compl.reachFrom x
      (K.verts.filter (fun v => decide (v ∈ A)), K.verts.filter (fun v => !(decide (v ∈ A))))

private theorem splitPairPoly_spec {V : Type} [DecidableEq V] (K : CGraph V)
    (hconn : K.IsConnected) (hp4 : IsP4Free K) (hge2 : 2 ≤ K.verts.length) :
    (splitPairPoly K).1 ≠ [] ∧ (splitPairPoly K).2 ≠ [] ∧
    (∀ v, v ∈ (splitPairPoly K).1 ↔ v ∈ K.verts ∧ v ∉ (splitPairPoly K).2) ∧
    (∀ v ∈ (splitPairPoly K).1, v ∈ K.verts) ∧ (∀ v ∈ (splitPairPoly K).2, v ∈ K.verts) ∧
    (∀ a ∈ (splitPairPoly K).1, ∀ b ∈ (splitPairPoly K).2, K.adj a b = true) := by
  cases hvs : K.verts with
  | nil => simp [hvs] at hge2
  | cons x xs =>
      have hx : x ∈ K.verts := hvs ▸ List.mem_cons_self; let A := K.compl.reachFrom x
      have hxA : x ∈ A := K.compl.self_mem_reachFrom hx
      obtain ⟨WK, hWK1, hWK2, hWKjoin⟩ := seinsche_connected_join K hconn hp4 hge2
      have hcut_compl : ∀ a ∈ K.compl.verts, ∀ b ∈ K.compl.verts, WK a ≠ WK b → K.compl.adj a b = false :=
        fun a ha b hb hne => by dsimp only [CGraph.compl]; rw [beq_false_of_ne (fun h => hne (congrArg WK h)),
          hWKjoin a ha b hb hne]; rfl
      obtain ⟨y, hyK, hyW⟩ : ∃ y ∈ K.verts, WK y ≠ WK x := by
        cases hWx : WK x
        · obtain ⟨u, hu, hWu⟩ := hWK1; exact ⟨u, hu, by rw [hWu]; decide⟩
        · obtain ⟨v, hv, hWv⟩ := hWK2; exact ⟨v, hv, by rw [hWv]; decide⟩
      have hy_nA : y ∉ A := fun hyA => by
        obtain ⟨_, ⟨w⟩⟩ := (K.compl.mem_reachFrom_iff_walk x y).mp hyA
        exact hyW (walk_preserves_cut K.compl WK hcut_compl w).symm
      have hsp1 : (splitPairPoly K).1 = (x :: xs).filter (fun v => decide (v ∈ A)) := by
        dsimp only [splitPairPoly]; rw [hvs]
      have hsp2 : (splitPairPoly K).2 = (x :: xs).filter (fun v => !(decide (v ∈ A))) := by
        dsimp only [splitPairPoly]; rw [hvs]
      rw [hsp1, hsp2]
      refine ⟨(by intro h0; have hm : x ∈ (x :: xs).filter (fun v => decide (v ∈ A)) :=
          List.mem_filter.mpr ⟨hvs ▸ hx, decide_eq_true hxA⟩; rw [h0] at hm; cases hm),
        (by intro h0; have hm : y ∈ (x :: xs).filter (fun v => !(decide (v ∈ A))) :=
          List.mem_filter.mpr ⟨hvs ▸ hyK, by simp [hy_nA]⟩; rw [h0] at hm; cases hm),
        ?_, fun _ hv => (List.mem_filter.mp hv).1, fun _ hv => (List.mem_filter.mp hv).1, fun a ha b hb => ?_⟩
      · intro v; simp only [List.mem_filter, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
        exact ⟨fun ⟨hv, hvA⟩ => ⟨hvs ▸ hv, fun hp => hp.2 hvA⟩,
          fun ⟨hv, hnf⟩ => ⟨hvs ▸ hv, Classical.byContradiction fun hna => hnf ⟨hvs ▸ hv, hna⟩⟩⟩
      · have ha' := List.mem_filter.mp ha; have hb' := List.mem_filter.mp hb
        have haA : a ∈ A := of_decide_eq_true ha'.2; have hbA : b ∉ A := by simpa using hb'.2
        have hab : a ≠ b := fun heq => hbA (heq ▸ haA)
        cases hadj : K.adj a b with
        | true => rfl
        | false =>
            exfalso
            have hadj_c : K.compl.adj a b = true := by
              dsimp only [CGraph.compl]; rw [beq_false_of_ne hab, hadj]; rfl
            exact hbA (K.compl.reachFrom_closed haA (hvs ▸ hb'.1) hadj_c)

private def bridgeHalfAt {V : Type} [DecidableEq V] (nonTriv : List (CGraph V))
    (a : Fin (2 * nonTriv.length)) : List V :=
  let K := nonTriv[a.val / 2]'(by omega)
  if a.val % 2 = 0 then (splitPairPoly K).1 else (splitPairPoly K).2

private def bridgeMate (k : Nat) (a : Fin (2 * k)) : Fin (2 * k) :=
  if hmod : a.val % 2 = 0 then ⟨a.val + 1, by omega⟩ else ⟨a.val - 1, by omega⟩

private def findColorBridge {V : Type} (C : ColoredCGraph V) (A B : List V) : Option (V × V) :=
  (A.flatMap (fun u => B.map (fun v => (u, v)))).find? (fun p => C.color p.1 == C.color p.2)

private def bridgeColEdge {V : Type} [DecidableEq V] (C : ColoredCGraph V) (nonTriv : List (CGraph V))
    (a b : Fin (2 * nonTriv.length)) : Bool :=
  (findColorBridge C (bridgeHalfAt nonTriv a) (bridgeHalfAt nonTriv b)).isSome ||
  (findColorBridge C (bridgeHalfAt nonTriv b) (bridgeHalfAt nonTriv a)).isSome

private def bridgeFinGraph {V : Type} [DecidableEq V] (C : ColoredCGraph V)
    (nonTriv : List (CGraph V)) : FinGraph (2 * nonTriv.length) where
  adj a b := decide (a ≠ b) &&
    (decide (a.val / 2 = b.val / 2) || bridgeColEdge C nonTriv a b)
  symm a b := by
    by_cases hab : a = b
    · subst hab; simp
    · have hdeq : decide (a.val / 2 = b.val / 2) = decide (b.val / 2 = a.val / 2) := by
        by_cases h : a.val / 2 = b.val / 2 <;> simp [h, Ne.symm]
      dsimp only [bridgeColEdge]
      rw [decide_eq_true hab, decide_eq_true (Ne.symm hab), hdeq]
      congr 2; exact Bool.or_comm _ _
  loopless a := by simp

private def findBridgeSplit {V : Type} [DecidableEq V] (C : ColoredCGraph V) :
    Option ((V → Bool) × (V → Bool) × (V → Bool)) :=
  let nonTriv := dedupCompsPoly (C.graph.components.filter (fun K => decide (2 ≤ K.verts.length)))
  if nonTriv.isEmpty then
    match C.graph.verts with
    | [] => none
    | v₀ :: _ => some (fun z => C.color z == C.color v₀, fun _ => false, fun _ => false)
  else
    let n := 2 * nonTriv.length
    let G := bridgeFinGraph C nonTriv
    let m := bridgeMate nonTriv.length
    match (List.finRange n).find?
        (fun x => !(decide (m x ∈ (G.eraseEdge x (m x)).toCGraph.reachFrom x))) with
    | none => none
    | some xB =>
        let R_G := (G.eraseEdge xB (m xB)).toCGraph.reachFrom xB
        let findHalf : V → Option (Fin n) := fun v =>
          (List.finRange n).find? (fun a => decide (v ∈ bridgeHalfAt nonTriv a))
        let W : V → Bool := fun v => match findHalf v with
          | some a => decide (a ∈ R_G)
          | none => match (List.finRange n).find?
                (fun a => (bridgeHalfAt nonTriv a).any (fun u => C.color u == C.color v)) with
              | some a => decide (a ∈ R_G)
              | none => true
        some (W, fun u => decide (u ∈ bridgeHalfAt nonTriv xB),
          fun v => decide (v ∈ bridgeHalfAt nonTriv (m xB)))
/-- Recursive fuel-bounded nice-colouring checker via Kotzig fusion decompositions (`[Hughes06-E4]`). -/
def checkFusionStep {V : Type} [DecidableEq V] : Nat → ColoredCGraph V → Bool
  | 0, _ => false
  | fuel + 1, C =>
      if C.graph.verts.isEmpty then false
      else if C.numClasses == 1 then
        decide (C.graph.verts.length ≤ 2) &&
        C.graph.verts.all (fun u => C.graph.verts.all (fun v => !(C.graph.adj u v)))
      else if 2 ≤ C.numClasses then
        match findBridgeSplit C with
        | none => false
        | some (W, p₁, p₂) =>
            isColorUnionBool C W &&
            C.graph.verts.any W &&
            C.graph.verts.any (fun v => !(W v)) &&
            isPortionBool (C.induce W).graph p₁ &&
            isPortionBool (C.induce (fun v => !(W v))).graph p₂ &&
            C.graph.verts.all (fun u => C.graph.verts.all (fun v =>
              if W u && !(W v) then C.graph.adj u v == (p₁ u && p₂ v) else true)) &&
            checkFusionStep fuel (C.induce W) &&
            checkFusionStep fuel (C.induce (fun v => !(W v)))
      else false

/-- Computable polynomial-time check (`O(|V|^4)`) for `C.IsNice` (`[Hughes06-E4]`). -/
def checkNicePoly {V : Type} [DecidableEq V] (C : ColoredCGraph V) : Bool :=
  !(C.graph.verts.isEmpty) && isP4FreeBool C.graph && classAtMostTwoBool C &&
    checkFusionStep C.graph.verts.length C

/-- Constructive polynomial-time Cook–Reckhow verifier (`O((|V(C)| + |V(P)|)^4)`) for
combinatorial proofs `h : C → P` (`[Hughes06-E4]`). -/
def verifyCombProof {V W : Type} [DecidableEq V] [DecidableEq W]
    (C : ColoredCGraph V) (P : LabelledCGraph W) (h : V → W) : Bool :=
  isP4FreeBool P.graph && checkNicePoly C && isSkewFibBool C.graph P.graph h &&
    isAxiomaticBool C P h

private theorem two_classes_of_ne_one {V : Type} [DecidableEq V] (C : ColoredCGraph V)
    (hne : C.graph.verts ≠ []) (h1 : C.numClasses ≠ 1) : 2 ≤ C.numClasses := by
  have hc := colorsOf_ne_nil_of_verts_ne C hne
  cases hcs : C.colorsOf with
  | nil => exact absurd hcs hc
  | cons _ cs => cases cs with
      | nil => exact absurd (by simp [ColoredCGraph.numClasses, hcs] : C.numClasses = 1) h1
      | cons _ _ => simp [ColoredCGraph.numClasses, hcs]

private theorem hasKotzigFusionDecomp_of_checkFusionStep {V : Type} [DecidableEq V] :
    ∀ (fuel : Nat) (C : ColoredCGraph V),
      IsP4Free C.graph → C.ClassAtMostTwo → checkFusionStep fuel C = true → HasKotzigFusionDecomp C
  | 0, _, _, _, hc => by simp [checkFusionStep] at hc
  | fuel + 1, C, hp4, hcat, hc => by
      dsimp only [checkFusionStep] at hc
      cases hemp : C.graph.verts.isEmpty with
      | true => simp [hemp] at hc
      | false =>
          have hne : C.graph.verts ≠ [] := fun h0 => by simp [h0] at hemp
          simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hc
          by_cases h1 : C.numClasses = 1
          · simp only [h1, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
              List.all_eq_true, Bool.not_eq_true'] at hc
            exact HasKotzigFusionDecomp.base C ⟨hne, hp4⟩ hcat h1 hc.2
          · have hge2 := two_classes_of_ne_one C hne h1
            simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte, hge2] at hc
            cases hsp : findBridgeSplit C with
            | none => simp [hsp] at hc
            | some sp =>
                rcases sp with ⟨W, p₁, p₂⟩; simp only [hsp, Bool.and_eq_true] at hc
                rcases hc with ⟨⟨⟨⟨⟨⟨⟨hUWb, h1b⟩, h2b⟩, hp1b⟩, hp2b⟩, hcrb⟩, hr1⟩, hr2⟩
                obtain ⟨u, hu, hWu⟩ := List.any_eq_true.mp h1b; obtain ⟨v, hv, hWv⟩ := List.any_eq_true.mp h2b
                have hcat_sub : ∀ q : V → Bool, (C.induce q).ClassAtMostTwo := fun q c => Nat.le_trans
                  (length_le_of_nodup_subset (nodup_filter _ (nodup_filter _ C.graph.nodup))
                    fun z hz => let ⟨hz1, hz2⟩ := List.mem_filter.mp hz
                      List.mem_filter.mpr ⟨(List.mem_filter.mp hz1).1, hz2⟩) (hcat c)
                exact HasKotzigFusionDecomp.fuse C W p₁ p₂ ((isColorUnionBool_iff C W).mp hUWb) ⟨u, hu, hWu⟩
                  ⟨v, hv, by simpa using hWv⟩ ((isPortionBool_iff _ p₁).mp hp1b) ((isPortionBool_iff _ p₂).mp hp2b)
                  (fun a ha b hb hWa hWb => by
                    have hb' := List.all_eq_true.mp (List.all_eq_true.mp hcrb a ha) b hb
                    simp [hWa, hWb] at hb'; exact hb')
                  (hasKotzigFusionDecomp_of_checkFusionStep fuel _ (isP4Free_induce C.graph W hp4) (hcat_sub W) hr1)
                  (hasKotzigFusionDecomp_of_checkFusionStep fuel _
                    (isP4Free_induce C.graph _ hp4) (hcat_sub _) hr2)

private theorem list_mem_getElem' {α : Type} :
    ∀ (xs : List α) {x : α}, x ∈ xs → ∃ (i : Nat) (hi : i < xs.length), xs[i]'hi = x
  | [], _, h => nomatch h
  | y :: ys, x, h => (List.mem_cons.mp h).elim (fun he => ⟨0, by simp, he.symm⟩)
      (fun h' => let ⟨i, hi, heq⟩ := list_mem_getElem' ys h'; ⟨i + 1, by simp; omega, heq⟩)

private theorem list_find?_pred' {α : Type} (p : α → Bool) :
    ∀ (xs : List α) {a : α}, xs.find? p = some a → p a = true
  | [], _, h => by cases h
  | x :: xs, a, h => by
      dsimp only [List.find?] at h
      cases hpx : p x with
      | true => simp [hpx] at h; rw [← h, hpx]
      | false => simp [hpx] at h; exact list_find?_pred' p xs h

private theorem findColorBridge_some_of_ex {V : Type} (C : ColoredCGraph V) (A B : List V)
    (hex : ∃ u ∈ A, ∃ v ∈ B, C.color u = C.color v) :
    ∃ u v, findColorBridge C A B = some (u, v) ∧ u ∈ A ∧ v ∈ B ∧ C.color u = C.color v := by
  let L := A.flatMap (fun u => B.map (fun v => (u, v)))
  obtain ⟨u₀, hu₀, v₀, hv₀, hcol₀⟩ := hex
  have hmem : (u₀, v₀) ∈ L := List.mem_flatMap.mpr ⟨u₀, hu₀, List.mem_map.mpr ⟨v₀, hv₀, rfl⟩⟩
  cases hf : findColorBridge C A B with
  | none =>
      have hnone := List.find?_eq_none.mp hf (u₀, v₀) hmem
      simp [hcol₀] at hnone
  | some p =>
      have hp := list_find?_pred' (fun q : V × V => C.color q.1 == C.color q.2) L hf
      obtain ⟨u, hu, hvm⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some hf)
      obtain ⟨v, hv, huv⟩ := List.mem_map.mp hvm
      rw [← huv] at hp
      exact ⟨p.1, p.2, rfl, huv ▸ hu, huv ▸ hv, beq_iff_eq.mp (by rw [← huv]; exact hp)⟩

private theorem findBridgeSplit_spec {V : Type} [DecidableEq V] (C : ColoredCGraph V)
    (hn : C.IsNice) (hge2 : 2 ≤ C.numClasses) :
    ∃ W p₁ p₂ : V → Bool,
      findBridgeSplit C = some (W, p₁, p₂) ∧
      C.IsColorUnion W ∧ (∃ u ∈ C.graph.verts, W u = true) ∧ (∃ v ∈ C.graph.verts, W v = false) ∧
      ColoredCGraph.IsPortion (C.induce W).graph p₁ ∧
      ColoredCGraph.IsPortion (C.induce (fun v => !(W v))).graph p₂ ∧
      (∀ u ∈ C.graph.verts, ∀ v ∈ C.graph.verts, W u = true → W v = false →
        C.graph.adj u v = (p₁ u && p₂ v)) ∧
      (C.induce W).IsNice ∧ (C.induce (fun v => !(W v))).IsNice := by
  have hspec := C.graph.components_spec
  let flt := C.graph.components.filter (fun K => decide (2 ≤ K.verts.length))
  let nonTriv := dedupCompsPoly flt
  have comp_of_adj : ∀ u v, u ∈ C.graph.verts → v ∈ C.graph.verts → C.graph.adj u v = true →
      ∃ K ∈ C.graph.components, K ∈ flt ∧ u ∈ K.verts ∧ v ∈ K.verts := fun u v hu hv hadj => by
    obtain ⟨K, hK, huK⟩ := hspec.2.1 u hu; have hvK := (hspec.1 K hK).2.2.1 u huK v hv hadj
    have huv : u ≠ v := fun h => by rw [h, C.graph.loopless] at hadj; cases hadj
    have hge := length_le_of_nodup_subset
      (List.nodup_cons.mpr ⟨fun h => huv (List.mem_singleton.mp h), nodup_singleton v⟩)
      (fun z hz => (List.mem_cons.mp hz).elim (fun r => r ▸ huK) (fun r => List.mem_singleton.mp r ▸ hvK))
    simp at hge; exact ⟨K, hK, List.mem_filter.mpr ⟨hK, decide_eq_true hge⟩, huK, hvK⟩
  cases hnt : nonTriv with
  | nil =>
      have hno_edge : ∀ u ∈ C.graph.verts, ∀ v ∈ C.graph.verts, C.graph.adj u v = false := fun u hu v hv => by
        cases hadj : C.graph.adj u v with
        | false => rfl
        | true => obtain ⟨K, _, hflt, _, _⟩ := comp_of_adj u v hu hv hadj
                  obtain ⟨K', hK', _⟩ := ex_dedupCompsAux flt.length flt K (Nat.le_refl _) hflt
                  have hK'm : K' ∈ nonTriv := hK'; rw [hnt] at hK'm; cases hK'm
      cases hvs : C.graph.verts with
      | nil => exact absurd hvs hn.1.1
      | cons v₀ vs =>
          have hv₀ : v₀ ∈ C.graph.verts := hvs ▸ List.mem_cons_self
          obtain ⟨v₁, hv₁, hne_c⟩ : ∃ v₁ ∈ C.graph.verts, C.color v₁ ≠ C.color v₀ := by
            have hlen : 2 ≤ C.colorsOf.length := hge2
            cases hcs : C.colorsOf with
            | nil => simp [hcs] at hlen
            | cons c0 cs => cases cs with
                | nil => simp [hcs] at hlen
                | cons c1 _ =>
                    have hnd : C.colorsOf.Nodup := nodup_dedupList _; rw [hcs, List.nodup_cons] at hnd
                    by_cases hc0 : C.color v₀ = c0
                    · obtain ⟨v₁, hv₁, hv₁c⟩ :=
                        List.mem_map.mp (mem_dedupList.mp (by rw [hcs]; simp : c1 ∈ C.colorsOf))
                      exact ⟨v₁, hv₁, fun h => hnd.1 (by rw [← hv₁c, h, hc0]; exact List.mem_cons_self)⟩
                    · obtain ⟨v₁, hv₁, hv₁c⟩ :=
                        List.mem_map.mp (mem_dedupList.mp (by rw [hcs]; simp : c0 ∈ C.colorsOf))
                      exact ⟨v₁, hv₁, fun h => hc0 (h ▸ hv₁c)⟩
          let W : V → Bool := fun z => C.color z == C.color v₀
          have hUW : C.IsColorUnion W := fun _ _ _ _ h => by simp [W, h]
          have hW_n : C.IsColorUnion (fun z => !(W z)) := fun a ha b hb h => by simp [hUW a ha b hb h]
          have hnt0 : (dedupCompsPoly (C.graph.components.filter
              (fun K => decide (2 ≤ K.verts.length)))).isEmpty = true := by
            change nonTriv.isEmpty = true; rw [hnt]; rfl
          exact ⟨W, fun _ => false, fun _ => false, by dsimp only [findBridgeSplit, W]; rw [hnt0]; simp [hvs],
            hUW, ⟨v₀, hvs ▸ hv₀, by simp [W]⟩, ⟨v₁, hvs ▸ hv₁, beq_false_of_ne hne_c⟩,
            fun _ _ _ _ h => absurd rfl h, fun _ _ _ _ h => absurd rfl h,
            fun u hu v hv _ _ => by rw [hno_edge u (hvs ▸ hu) v (hvs ▸ hv)]; rfl,
            induce_isNice_of_colorUnion C hn W hUW ⟨v₀, hvs ▸ hv₀, by simp [W]⟩,
            induce_isNice_of_colorUnion C hn _ hW_n ⟨v₁, hvs ▸ hv₁, by simp [W, beq_false_of_ne hne_c]⟩⟩
  | cons K₀ Ks =>
      have hnt_nd : (nonTriv.map CGraph.verts).Nodup := dedupCompsAux_nodup_verts flt.length flt (Nat.le_refl _)
      have hK_split : ∀ K ∈ nonTriv, (splitPairPoly K).1 ≠ [] ∧ (splitPairPoly K).2 ≠ [] ∧
          (∀ v, v ∈ (splitPairPoly K).1 ↔ v ∈ K.verts ∧ v ∉ (splitPairPoly K).2) ∧
          (∀ v ∈ (splitPairPoly K).1, v ∈ K.verts) ∧ (∀ v ∈ (splitPairPoly K).2, v ∈ K.verts) ∧
          (∀ a ∈ (splitPairPoly K).1, ∀ b ∈ (splitPairPoly K).2, C.graph.adj a b = true) := fun K hK => by
        have hK_flt := List.mem_filter.mp (dedupCompsAux_mem flt.length flt K (Nat.le_refl _) hK)
        have hKs := hspec.1 K hK_flt.1
        obtain ⟨h1, h2, hpart, hAK, hBK, hadj⟩ := splitPairPoly_spec K hKs.1
          (isP4Free_component C.graph K hKs hn.1.2) (of_decide_eq_true hK_flt.2)
        exact ⟨h1, h2, hpart, hAK, hBK, fun a ha b hb => hKs.2.2.2 a b ▸ hadj a ha b hb⟩
      let k := nonTriv.length; let n := 2 * k
      have hk_pos : 0 < k := by simp [k, hnt]
      have hn_pos : 0 < n := by omega
      let compOf : Fin n → CGraph V := fun a => nonTriv[a.val / 2]'(by omega)
      let halfAt := bridgeHalfAt nonTriv; let m := bridgeMate nonTriv.length; let G := bridgeFinGraph C nonTriv
      have hcomp_mem : ∀ a : Fin n, compOf a ∈ nonTriv := fun a => List.getElem_mem _
      have hca_of : ∀ a : Fin n, compOf a ∈ C.graph.components :=
        fun a => (List.mem_filter.mp (dedupCompsAux_mem flt.length flt _ (Nat.le_refl _) (hcomp_mem a))).1
      have half_even : ∀ a : Fin n, a.val % 2 = 0 → halfAt a = (splitPairPoly (compOf a)).1 :=
        fun a h => by simp [halfAt, bridgeHalfAt, compOf, h]
      have half_odd : ∀ a : Fin n, a.val % 2 ≠ 0 → halfAt a = (splitPairPoly (compOf a)).2 :=
        fun a h => by simp [halfAt, bridgeHalfAt, compOf, h]
      have halfAt_ne : ∀ a : Fin n, halfAt a ≠ [] := fun a => by
        have hs := hK_split _ (hcomp_mem a)
        by_cases hmod : a.val % 2 = 0
        · rw [half_even a hmod]; exact hs.1
        · rw [half_odd a hmod]; exact hs.2.1
      have halfAt_sub_K : ∀ a : Fin n, ∀ v ∈ halfAt a, v ∈ (compOf a).verts := fun a v hv => by
        have hs := hK_split _ (hcomp_mem a)
        by_cases hmod : a.val % 2 = 0
        · rw [half_even a hmod] at hv; exact hs.2.2.2.1 v hv
        · rw [half_odd a hmod] at hv; exact hs.2.2.2.2.1 v hv
      have halfAt_sub_C : ∀ a : Fin n, ∀ v ∈ halfAt a, v ∈ C.graph.verts :=
        fun a v hv => (hspec.1 _ (hca_of a)).2.1 v (halfAt_sub_K a v hv)
      have hdiv : ∀ a : Fin n, (m a).val / 2 = a.val / 2 :=
        fun a => by dsimp only [m, bridgeMate]; split <;> (dsimp; omega)
      have hmod : ∀ a : Fin n, (m a).val % 2 = 1 - a.val % 2 :=
        fun a => by dsimp only [m, bridgeMate]; split <;> (dsimp; omega)
      have hinv : ∀ a : Fin n, m (m a) = a := fun a => Fin.ext (by
        dsimp only [m, bridgeMate]
        by_cases h : a.val % 2 = 0 <;> simp only [h, ↓reduceDIte] <;> split <;> dsimp <;> omega)
      have hne_m : ∀ a : Fin n, m a ≠ a := fun a h => by
        have := congrArg Fin.val h; dsimp only [m, bridgeMate] at this
        by_cases hm : a.val % 2 = 0 <;> simp [hm] at this <;> omega
      have h_of_div : ∀ a b : Fin n, a.val / 2 = b.val / 2 → a = b ∨ b = m a := fun a b hdiv' => by
        by_cases heq : a.val = b.val
        · exact Or.inl (Fin.ext heq)
        · exact Or.inr (Fin.ext (by dsimp only [m, bridgeMate]; by_cases hm : a.val % 2 = 0 <;> simp [hm] <;> omega))
      have halfAt_disj : ∀ a b : Fin n, a ≠ b → ∀ z, z ∈ halfAt a → z ∉ halfAt b := fun a b hab z hza hzb => by
        by_cases hdv : a.val / 2 = b.val / 2
        · have hs := hK_split _ (hcomp_mem a); have hne := Fin.val_ne_of_ne hab
          have hce : compOf b = compOf a := by dsimp only [compOf]; simp [hdv]
          by_cases hma : a.val % 2 = 0
          · rw [half_even a hma] at hza; rw [half_odd b (by omega), hce] at hzb; exact ((hs.2.2.1 z).mp hza).2 hzb
          · rw [half_odd a hma] at hza; rw [half_even b (by omega), hce] at hzb; exact ((hs.2.2.1 z).mp hzb).2 hza
        · exact (hspec.2.2 (compOf a) (compOf b) (hca_of a) (hca_of b)).elim
            (getElem_verts_ne_of_nodup hnt_nd (by omega) (by omega) hdv)
            (fun hdj => hdj z (halfAt_sub_K a z hza) (halfAt_sub_K b z hzb))
      have halfAt_adj_m : ∀ a : Fin n, ∀ u ∈ halfAt a, ∀ v ∈ halfAt (m a), C.graph.adj u v = true :=
        fun a u hu v hv => by
          have hs := hK_split _ (hcomp_mem a)
          have hce : compOf (m a) = compOf a := by dsimp only [compOf]; simp [hdiv a]
          by_cases hma : a.val % 2 = 0
          · rw [half_even a hma] at hu; rw [half_odd (m a) (by rw [hmod a, hma]; decide), hce] at hv
            exact hs.2.2.2.2.2 u hu v hv
          · rw [half_odd a hma] at hu; rw [half_even (m a) (by rw [hmod a]; omega), hce] at hv
            exact (C.graph.symm v u) ▸ hs.2.2.2.2.2 v hv u hu
      have hcolEdge_iff : ∀ a b : Fin n,
          bridgeColEdge C nonTriv a b = true ↔ ∃ u ∈ halfAt a, ∃ v ∈ halfAt b, C.color u = C.color v :=
        fun a b => ⟨fun h => by
          have ext : ∀ x y, findColorBridge C (halfAt x) (halfAt y) ≠ none →
              ∃ u ∈ halfAt x, ∃ v ∈ halfAt y, C.color u = C.color v := fun x y hne => by
            cases hf : findColorBridge C (halfAt x) (halfAt y) with
            | none => exact absurd hf hne
            | some _ => have hp := list_find?_pred' (fun q : V × V => C.color q.1 == C.color q.2) _ hf
                        obtain ⟨u, hu, hm⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some hf)
                        obtain ⟨v, hv, huv⟩ := List.mem_map.mp hm; rw [← huv] at hp
                        exact ⟨u, hu, v, hv, beq_iff_eq.mp hp⟩
          rcases (Bool.or_eq_true _ _).mp h with h1 | h2
          · exact ext a b (fun hf => by simp [halfAt, hf] at h1)
          · obtain ⟨v, hv, u, hu, hc⟩ := ext b a (fun hf => by simp [halfAt, hf] at h2); exact ⟨u, hu, v, hv, hc.symm⟩,
        fun hex => by obtain ⟨_, _, heq, _⟩ := findColorBridge_some_of_ex C (halfAt a) (halfAt b) hex
                      dsimp only [bridgeColEdge]; rw [Bool.or_eq_true]; exact Or.inl (by rw [heq]; rfl)⟩
      have hpm : IsPerfectMatching G m :=
        ⟨hinv, hne_m, fun a => by dsimp only [G, bridgeFinGraph]; simp [(hne_m a).symm, (hdiv a).symm]⟩
      have huniq : ∀ m' : Fin n → Fin n, IsPerfectMatching G m' → ∀ a : Fin n, m' a = m a :=
        fun m' hm' a₀ => Classical.byContradiction fun ha₀_ne => by
          let S : Fin n → Bool := fun a => !(m' a == m a)
          have hS_a₀ : S a₀ = true := by simp [S, ha₀_ne]
          have hS_m : ∀ a, S a = true → S (m a) = true := fun a hSa => by
            simp only [S, Bool.not_eq_true', beq_eq_false_iff_ne] at hSa ⊢
            intro h; rw [hinv a] at h; have h1 := congrArg m' h; rw [hm'.1 (m a)] at h1; exact hSa h1.symm
          have hS_m' : ∀ a, S a = true → S (m' a) = true := fun a hSa => by
            simp only [S, Bool.not_eq_true', beq_eq_false_iff_ne] at hSa ⊢
            intro h; rw [hm'.1 a] at h; exact hSa ((hinv (m' a)).symm.trans (congrArg m h.symm))
          have hS_col : ∀ a, S a = true → ∃ u ∈ halfAt a, ∃ v ∈ halfAt (m' a), C.color u = C.color v :=
            fun a hSa => by
              have hdv : a.val / 2 ≠ (m' a).val / 2 := fun hdv => by
                simp only [S, Bool.not_eq_true', beq_eq_false_iff_ne] at hSa
                exact (h_of_div a (m' a) hdv).elim (fun h1 => hm'.2.1 a h1.symm) hSa
              have hadj := hm'.2.2 a; dsimp only [G, bridgeFinGraph] at hadj; rw [Bool.and_eq_true] at hadj
              exact (Bool.or_eq_true _ _).mp hadj.2 |>.elim
                (fun h => absurd (of_decide_eq_true h) hdv) (hcolEdge_iff a (m' a)).mp
          have hdflt : V := by cases hvs : C.graph.verts with | nil => exact absurd hvs hn.1.1 | cons v _ => exact v
          let pickV : Fin n → V := fun a =>
            if a.val < (m' a).val then (findColorBridge C (halfAt a) (halfAt (m' a))).elim hdflt Prod.fst
            else (findColorBridge C (halfAt (m' a)) (halfAt a)).elim hdflt Prod.snd
          have hpick : ∀ a, S a = true → pickV a ∈ halfAt a ∧ C.color (pickV a) = C.color (pickV (m' a)) :=
            fun a hSa => by
              by_cases hlt : a.val < (m' a).val
              · obtain ⟨u, v, heq, hu, _, hc⟩ := findColorBridge_some_of_ex C (halfAt a) (halfAt (m' a)) (hS_col a hSa)
                have hp1 : pickV a = u := by dsimp [pickV]; rw [ite_eq_left_iff.mpr (fun h => absurd hlt h), heq]; rfl
                have hp2 : pickV (m' a) = v := by
                  dsimp only [pickV]; rw [hm'.1 a, ite_eq_right_iff.mpr (fun h => False.elim (by omega)), heq]; rfl
                exact ⟨hp1 ▸ hu, by rw [hp1, hp2, hc]⟩
              · have hlt' : (m' a).val < a.val := by have := Fin.val_ne_of_ne (hm'.2.1 a); omega
                obtain ⟨u, v, heq, _, hv, hc⟩ :=
                  findColorBridge_some_of_ex C (halfAt (m' a)) (halfAt (m' (m' a))) (hS_col _ (hS_m' a hSa))
                rw [hm'.1 a] at heq hv
                have hp1 : pickV a = v := by
                  dsimp only [pickV]; rw [ite_eq_right_iff.mpr (fun h => absurd h hlt), heq]; rfl
                have hp2 : pickV (m' a) = u := by
                  dsimp only [pickV]; rw [hm'.1 a, ite_eq_left_iff.mpr (fun h => absurd hlt' h), heq]; rfl
                exact ⟨hp1 ▸ hv, by rw [hp1, hp2, hc]⟩
          let U : V → Bool := fun v => (List.finRange n).any (fun a => S a && (pickV a == v))
          have hU_of : ∀ a, S a = true → U (pickV a) = true :=
            fun a hSa => List.any_eq_true.mpr ⟨a, List.mem_finRange a, by simp [hSa]⟩
          have hU_elim : ∀ v, U v = true → ∃ a : Fin n, S a = true ∧ pickV a = v := fun v hUv => by
            obtain ⟨a, _, ha⟩ := List.any_eq_true.mp hUv
            simp only [Bool.and_eq_true, beq_iff_eq] at ha; exact ⟨a, ha.1, ha.2⟩
          have hU_pair : ∀ u, U u = true → ∃ v ∈ C.graph.verts, v ≠ u ∧ C.color u = C.color v ∧ U v = true :=
            fun u hUu => by
              obtain ⟨a, hSa, rfl⟩ := hU_elim u hUu; have hps := hpick a hSa; have hps' := hpick (m' a) (hS_m' a hSa)
              exact ⟨pickV (m' a), halfAt_sub_C _ _ hps'.1,
                fun h => halfAt_disj (m' a) a (hm'.2.1 a) _ (h ▸ hps'.1) hps.1, hps.2, hU_of _ (hS_m' a hSa)⟩
          have hU_union : C.IsUnionOfTwoClasses U :=
            ⟨⟨pickV a₀, halfAt_sub_C a₀ _ (hpick a₀ hS_a₀).1, hU_of a₀ hS_a₀⟩, fun u hu v hv hcol => by
               have hdir : ∀ x ∈ C.graph.verts, ∀ y ∈ C.graph.verts,
                   C.color x = C.color y → U x = true → U y = true := fun x hx y hy hxy hUx => by
                 obtain ⟨_, hmaC, hne, hcam, hUma⟩ := hU_pair x hUx
                 exact ((two_in_colorClass_all_or C hn.2.1 hx hmaC hne.symm hcam).2 y hy hxy.symm).elim
                   (fun e => e ▸ hUx) (fun e => e ▸ hUma)
               cases hUx : U u <;> cases hUy : U v
               · rfl
               · exact absurd (hdir v hv u hu hcol.symm hUy) (by simp [hUx])
               · exact absurd (hdir u hu v hv hcol hUx) (by simp [hUy])
               · rfl,
             fun u hu hUu => by
               obtain ⟨_, hmaC, hne, hcam, _⟩ := hU_pair u hUu
               exact (two_in_colorClass_all_or C hn.2.1 hu hmaC hne.symm hcam).1⟩
          have hmU : ColoredCGraph.InducesMatching C.graph U :=
            ⟨⟨pickV a₀, halfAt_sub_C a₀ _ (hpick a₀ hS_a₀).1, hU_of a₀ hS_a₀⟩, fun w hw hUw => by
              obtain ⟨a, hSa, rfl⟩ := hU_elim w hUw; have hSma := hS_m a hSa
              refine ⟨pickV (m a), halfAt_sub_C _ _ (hpick _ hSma).1, hU_of _ hSma,
                halfAt_adj_m a _ (hpick a hSa).1 _ (hpick _ hSma).1, fun z hz hUz hadjz => ?_⟩
              obtain ⟨b, hSb, rfl⟩ := hU_elim z hUz
              have hKb := (hspec.1 _ (hca_of a)).2.2.1 _ (halfAt_sub_K a _ (hpick a hSa).1) _ hz hadjz
              have hdv : a.val / 2 = b.val / 2 := Classical.byContradiction fun hd =>
                (hspec.2.2 (compOf a) (compOf b) (hca_of a) (hca_of b)).elim
                  (getElem_verts_ne_of_nodup hnt_nd (by omega) (by omega) hd)
                  (fun hdj => hdj _ hKb (halfAt_sub_K b _ (hpick b hSb).1))
              rcases h_of_div a b hdv with rfl | hbm
              · exfalso; rw [C.graph.loopless] at hadjz; cases hadjz
              · rw [hbm]⟩
          exact hn.2.2 U hU_union hmU
      obtain ⟨x₀, _, hno_walk₀⟩ := kotzig_unique_pm_has_bridge G m ⟨hpm, huniq⟩ hn_pos
      obtain ⟨xB, hfind_xB, hmxB_nR⟩ : ∃ xB : Fin n,
          (List.finRange n).find? (fun x => !(decide (m x ∈ (G.eraseEdge x (m x)).toCGraph.reachFrom x))) = some xB ∧
          m xB ∉ (G.eraseEdge xB (m xB)).toCGraph.reachFrom xB := by
        cases hf : (List.finRange n).find?
            (fun x => !(decide (m x ∈ (G.eraseEdge x (m x)).toCGraph.reachFrom x))) with
        | none => have hx₀ : (!(decide (m x₀ ∈ (G.eraseEdge x₀ (m x₀)).toCGraph.reachFrom x₀))) = true := by
                    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
                    exact fun hm => hno_walk₀ ((CGraph.mem_reachFrom_iff_walk _ x₀ (m x₀)).mp hm).2
                  exact absurd hx₀ (List.find?_eq_none.mp hf x₀ (List.mem_finRange x₀))
        | some xB => exact ⟨xB, rfl, by simpa using list_find?_pred' _ (List.finRange n) hf⟩
      let G' := (G.eraseEdge xB (m xB)).toCGraph; let R_G := G'.reachFrom xB
      have hxB_R : xB ∈ R_G := CGraph.self_mem_reachFrom G' (List.mem_finRange xB)
      have hRG_mate : ∀ a : Fin n, a ≠ xB → a ≠ m xB → (a ∈ R_G ↔ m a ∈ R_G) := fun a h1 h2 => by
        have hadj : G'.adj a (m a) = true := by
          dsimp only [G', FinGraph.toCGraph, FinGraph.eraseEdge]; rw [Bool.and_eq_true, Bool.not_eq_true']
          simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
          exact ⟨hpm.2.2 a, Or.inl h1, Or.inl h2⟩
        exact ⟨fun ha => CGraph.reachFrom_closed G' ha (List.mem_finRange _) hadj,
          fun hma => CGraph.reachFrom_closed G' hma (List.mem_finRange _) (G'.symm a (m a) ▸ hadj)⟩
      have hRG_div_eq : ∀ a b : Fin n, a.val / 2 = b.val / 2 → a.val / 2 ≠ xB.val / 2 → (a ∈ R_G ↔ b ∈ R_G) :=
        fun a b hdv hne_xB => (h_of_div a b hdv).elim (fun h => h ▸ Iff.rfl) (fun h => h ▸
          hRG_mate a (fun he => hne_xB (he ▸ rfl)) (fun he => hne_xB (he ▸ hdiv xB)))
      have hRG_no_cross_col : ∀ a b : Fin n, decide (a ∈ R_G) ≠ decide (b ∈ R_G) →
          ∀ u ∈ halfAt a, ∀ v ∈ halfAt b, C.color u ≠ C.color v := fun a b hne u hu v hv hcol => by
        have hG_ab : G.adj a b = true := by
          dsimp only [G, bridgeFinGraph]; rw [Bool.and_eq_true]
          exact ⟨decide_eq_true (fun h => hne (h ▸ rfl)),
            (Bool.or_eq_true _ _).mpr (Or.inr ((hcolEdge_iff a b).mpr ⟨u, hu, v, hv, hcol⟩))⟩
        have hG'_ab : G'.adj a b = false := by
          cases h : G'.adj a b with
          | false => rfl
          | true =>
              exfalso; by_cases haR : a ∈ R_G
              · exact hne (by rw [decide_eq_true haR,
                  decide_eq_true (CGraph.reachFrom_closed G' haR (List.mem_finRange b) h)])
              · by_cases hb : b ∈ R_G
                · exact haR (CGraph.reachFrom_closed G' hb (List.mem_finRange a) (G'.symm a b ▸ h))
                · exact hne (by simp [haR, hb])
        have hpair : (a = xB ∧ b = m xB) ∨ (a = m xB ∧ b = xB) := by
          dsimp only [G', FinGraph.toCGraph, FinGraph.eraseEdge] at hG'_ab
          rw [hG_ab, Bool.true_and, Bool.not_eq_false'] at hG'_ab
          simpa [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using hG'_ab
        have hC_uv : C.graph.adj u v = true := by
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact halfAt_adj_m a u hu v hv
          · exact (C.graph.symm v u) ▸ halfAt_adj_m b v hv u hu
        exact nice_adj_ne_color C hn (halfAt_sub_C a u hu) (halfAt_sub_C b v hv) hC_uv hcol
      let findHalf : V → Option (Fin n) := fun v => (List.finRange n).find? (fun a => decide (v ∈ halfAt a))
      let W : V → Bool := fun v => match findHalf v with
        | some a => decide (a ∈ R_G)
        | none => match (List.finRange n).find? (fun a => (halfAt a).any (fun u => C.color u == C.color v)) with
            | some a => decide (a ∈ R_G) | none => true
      have hfh_mem : ∀ {z a}, findHalf z = some a → z ∈ halfAt a := fun {z a} h =>
        of_decide_eq_true (list_find?_pred' (fun c => decide (z ∈ halfAt c)) (List.finRange n) h)
      have hcb_mem : ∀ {v b}, (List.finRange n).find?
          (fun a => (halfAt a).any (fun w => C.color w == C.color v)) = some b →
          ∃ w ∈ halfAt b, C.color w = C.color v := fun {v b} h => by
        obtain ⟨w, hw, hc⟩ := List.any_eq_true.mp
          (list_find?_pred' (fun a => (halfAt a).any (fun w => C.color w == C.color v)) (List.finRange n) h)
        exact ⟨w, hw, beq_iff_eq.mp hc⟩
      have hfindHalf_of : ∀ a : Fin n, ∀ v ∈ halfAt a, findHalf v = some a := fun a v hv => by
        cases hf : findHalf v with
        | none => have hf0 := List.find?_eq_none.mp hf a (List.mem_finRange a); simp [hv] at hf0
        | some b =>
            by_cases hab : b = a
            · rw [hab]
            · exact absurd hv (halfAt_disj b a hab v (hfh_mem hf))
      have hW_half : ∀ a : Fin n, ∀ v ∈ halfAt a, W v = decide (a ∈ R_G) :=
        fun a v hv => by dsimp only [W]; rw [hfindHalf_of a v hv]
      have hfindHalf_none : ∀ v, findHalf v = none → ∀ a : Fin n, v ∉ halfAt a := fun v hnone a hva => by
        have := List.find?_eq_none.mp hnone a (List.mem_finRange a); simp [hva] at this
      have hW_some_none : ∀ u ∈ C.graph.verts, ∀ v ∈ C.graph.verts, C.color u = C.color v →
          ∀ a : Fin n, u ∈ halfAt a → findHalf v = none → W v = decide (a ∈ R_G) := fun u hu v hv hcol a hu_a hfv => by
        have hv_none := hfindHalf_none v hfv; dsimp only [W]; rw [hfv]
        cases hfv2 : (List.finRange n).find? (fun b => (halfAt b).any (fun w => C.color w == C.color v)) with
        | none => have hfa := List.find?_eq_none.mp hfv2 a (List.mem_finRange a)
                  have hany : (halfAt a).any (fun w => C.color w == C.color v) = true :=
                    List.any_eq_true.mpr ⟨u, hu_a, by simp [hcol]⟩
                  simp [hany] at hfa
        | some b =>
            obtain ⟨w, hw_b, hcol_wv⟩ := hcb_mem hfv2
            by_cases hab : b = a
            · rw [hab]
            · have hall := (two_in_colorClass_all_or C hn.2.1 (halfAt_sub_C a u hu_a) (halfAt_sub_C b w hw_b)
                (fun h => halfAt_disj a b (fun e => hab e.symm) u hu_a (h ▸ hw_b))
                (hcol.trans hcol_wv.symm)).2 v hv hcol.symm
              rcases hall with rfl | rfl
              · exact absurd hu_a (hv_none a)
              · exact absurd hw_b (hv_none b)
      have hUW : C.IsColorUnion W := fun u hu v hv hcol => by
        cases hfu : findHalf u with
        | some a =>
            have hu_a := hfh_mem hfu
            cases hfv : findHalf v with
            | some b => by_cases hW : decide (a ∈ R_G) = decide (b ∈ R_G)
                        · rw [hW_half a u hu_a, hW_half b v (hfh_mem hfv), hW]
                        · exact absurd hcol (hRG_no_cross_col a b hW u hu_a v (hfh_mem hfv))
            | none => rw [hW_half a u hu_a, hW_some_none u hu v hv hcol a hu_a hfv]
        | none =>
            cases hfv : findHalf v with
            | some b => rw [hW_some_none v hv u hu hcol.symm b (hfh_mem hfv) hfu, hW_half b v (hfh_mem hfv)]
            | none => by_cases huv : u = v
                      · rw [huv]
                      · have hu_none := hfindHalf_none u hfu; have hv_none := hfindHalf_none v hfv
                        have hnone2 : ∀ z ∈ C.graph.verts, findHalf z = none → C.color z = C.color u →
                            (List.finRange n).find?
                              (fun a => (halfAt a).any (fun w => C.color w == C.color z)) = none := fun z _ _ hzc => by
                          cases hf : (List.finRange n).find?
                              (fun a => (halfAt a).any (fun w => C.color w == C.color z)) with
                          | none => rfl
                          | some a => obtain ⟨w, hw_a, hcol_wz⟩ := hcb_mem hf
                                      exact ((two_in_colorClass_all_or C hn.2.1 hu hv huv hcol).2 w
                                        (halfAt_sub_C a w hw_a) (hcol_wz.trans hzc)).elim
                                        (fun e => absurd hw_a (e ▸ hu_none a)) (fun e => absurd hw_a (e ▸ hv_none a))
                        dsimp only [W]; rw [hfu, hfv, hnone2 u hu hfu rfl, hnone2 v hv hfv hcol.symm]
      have pick_half : ∀ a : Fin n, ∃ u, u ∈ halfAt a := fun a => by
        cases h : halfAt a with | nil => exact absurd h (halfAt_ne a) | cons x _ => exact ⟨x, List.mem_cons_self⟩
      obtain ⟨u₀, hu₀⟩ := pick_half xB; obtain ⟨v₀, hv₀⟩ := pick_half (m xB)
      have hWu₀ : W u₀ = true := by rw [hW_half xB u₀ hu₀]; exact decide_eq_true hxB_R
      have hWv₀ : W v₀ = false := by rw [hW_half (m xB) v₀ hv₀]; exact decide_eq_false hmxB_nR
      have hU_nW : C.IsColorUnion (fun v => !(W v)) := fun a ha b hb h => by simp [hUW a ha b hb h]
      let p₁ : V → Bool := fun u => decide (u ∈ halfAt xB); let p₂ : V → Bool := fun v => decide (v ∈ halfAt (m xB))
      have hcomp_split : ∀ a : Fin n, ∀ z ∈ (compOf a).verts, z ∈ halfAt a ∨ z ∈ halfAt (m a) := fun a z hz => by
        have hs := hK_split _ (hcomp_mem a); have hce : compOf (m a) = compOf a := by dsimp only [compOf]; simp [hdiv a]
        by_cases hz1 : z ∈ (splitPairPoly (compOf a)).1 <;> by_cases hma : a.val % 2 = 0
        · rw [half_even a hma]; exact Or.inl hz1
        · rw [half_even (m a) (by rw [hmod a]; omega), hce]; exact Or.inr hz1
        · rw [half_odd (m a) (by rw [hmod a, hma]; decide), hce]
          exact Or.inr (Classical.byContradiction fun h2 => hz1 ((hs.2.2.1 z).mpr ⟨hz, h2⟩))
        · rw [half_odd a hma]; exact Or.inl (Classical.byContradiction fun h2 => hz1 ((hs.2.2.1 z).mpr ⟨hz, h2⟩))
      have hportion_half : ∀ (W' : V → Bool) (x₀ : Fin n), (∀ z ∈ halfAt (m x₀), W' z = false) →
          ColoredCGraph.IsPortion (C.induce W').graph (fun u => decide (u ∈ halfAt x₀)) :=
        fun W' x₀ hopp u hu v hv hpuv => by
          have hsub : ∀ a b, b ∈ (C.induce W').graph.verts → decide (a ∈ halfAt x₀) = true →
              decide (b ∈ halfAt x₀) = false → C.graph.adj a b = false := fun a b hb hpa hpb => by
            have hb' := List.mem_filter.mp hb
            cases hadj : C.graph.adj a b with
            | false => rfl
            | true =>
              have hK := (hspec.1 _ (hca_of x₀)).2.2.1 a (halfAt_sub_K x₀ a (of_decide_eq_true hpa)) b hb'.1 hadj
              rcases hcomp_split x₀ b hK with hb1 | hb2
              · exact absurd (decide_eq_true hb1) (by simp [hpb])
              · rw [hopp b hb2] at hb'; cases hb'.2
          dsimp only [ColoredCGraph.induce, CGraph.induce]
          cases hpu : decide (u ∈ halfAt x₀) <;> cases hpv : decide (v ∈ halfAt x₀) <;>
            first | exact absurd (hpu.trans hpv.symm) hpuv
                  | exact (C.graph.symm u v).trans (hsub v u hu hpv hpu) | exact hsub u v hv hpu hpv
      refine ⟨W, p₁, p₂, ?_, hUW, ⟨u₀, halfAt_sub_C _ _ hu₀, hWu₀⟩, ⟨v₀, halfAt_sub_C _ _ hv₀, hWv₀⟩,
        hportion_half W xB (fun z hz => by rw [hW_half (m xB) z hz]; exact decide_eq_false hmxB_nR),
        hportion_half (fun v => !(W v)) (m xB) (fun z hz => by
          rw [hinv xB] at hz; rw [hW_half xB z hz, decide_eq_true hxB_R]; rfl),
        fun u hu v hv hWu hWv => ?_,
        induce_isNice_of_colorUnion C hn W hUW ⟨u₀, halfAt_sub_C _ _ hu₀, hWu₀⟩,
        induce_isNice_of_colorUnion C hn _ hU_nW ⟨v₀, halfAt_sub_C _ _ hv₀, by simp [hWv₀]⟩⟩
      · have hntf : (dedupCompsPoly (C.graph.components.filter
            (fun K => decide (2 ≤ K.verts.length)))).isEmpty = false := by change nonTriv.isEmpty = false; rw [hnt]; rfl
        dsimp only [findBridgeSplit]; rw [hntf]; simp only [Bool.false_eq_true, ↓reduceIte]
        change (match (List.finRange n).find?
            (fun x => !(decide (m x ∈ (G.eraseEdge x (m x)).toCGraph.reachFrom x))) with
          | none => none | some xB => some _) = _; rw [hfind_xB]
      · by_cases hboth : p₁ u = true ∧ p₂ v = true
        · simp only [hboth.1, hboth.2, Bool.and_self]
          exact halfAt_adj_m xB u (of_decide_eq_true hboth.1) v (of_decide_eq_true hboth.2)
        · have hfalse : (p₁ u && p₂ v) = false := by
            cases h1 : p₁ u <;> cases h2 : p₂ v <;> first | rfl | exact absurd ⟨h1, h2⟩ hboth
          rw [hfalse]; cases hadj : C.graph.adj u v with
          | false => rfl
          | true =>
              exfalso; obtain ⟨K, _, hflt, huK, hvK⟩ := comp_of_adj u v hu hv hadj
              obtain ⟨K', hK', hK'v⟩ := ex_dedupCompsAux flt.length flt K (Nat.le_refl _) hflt
              obtain ⟨i, hi, hi_eq⟩ := list_mem_getElem' nonTriv hK'; let a0 : Fin n := ⟨2 * i, by omega⟩
              have ha_of : ∀ z ∈ K.verts, ∃ a : Fin n, a.val / 2 = i ∧ z ∈ halfAt a ∧ W z = decide (a ∈ R_G) :=
                fun z hz => by
                  have hca0 : compOf a0 = K' := by
                    dsimp only [compOf, a0]; simp only [Nat.mul_div_right _ (by omega : 0 < 2)]; exact hi_eq
                  rcases hcomp_split a0 z (hca0 ▸ hK'v ▸ hz) with hz1 | hz2
                  · exact ⟨a0, by simp [a0], hz1, hW_half a0 z hz1⟩
                  · exact ⟨m a0, by rw [hdiv a0]; simp [a0], hz2, hW_half (m a0) z hz2⟩
              obtain ⟨au, hau_div, hau_h, hau_W⟩ := ha_of u huK; obtain ⟨av, hav_div, hav_h, hav_W⟩ := ha_of v hvK
              have hau_T : au ∈ R_G := of_decide_eq_true (hau_W ▸ hWu)
              have hav_F : av ∉ R_G := by have := hav_W ▸ hWv; simpa using this
              by_cases hixB : i = xB.val / 2
              · have hau_eq : au = xB := (h_of_div xB au (by rw [hau_div, hixB])).elim Eq.symm
                  (fun h => by rw [h] at hau_T; exact absurd hau_T hmxB_nR)
                have hav_eq : av = m xB := (h_of_div xB av (by rw [hav_div, hixB])).elim
                  (fun h => by rw [h] at hxB_R; exact absurd hxB_R hav_F) id
                exact hboth ⟨decide_eq_true (hau_eq ▸ hau_h), decide_eq_true (hav_eq ▸ hav_h)⟩
              · exact hav_F ((hRG_div_eq au av (hau_div.trans hav_div.symm) (hau_div.symm ▸ hixB)).mp hau_T)

private theorem checkFusionStep_of_isNice {V : Type} [DecidableEq V] :
    ∀ (fuel : Nat) (C : ColoredCGraph V), C.graph.verts.length ≤ fuel → C.IsNice → checkFusionStep fuel C = true
  | 0, C, hlen, hn => absurd (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)) hn.1.1
  | fuel + 1, C, hlen, hn => by
      have hemp : C.graph.verts.isEmpty = false := by
        cases hvs : C.graph.verts with | nil => exact absurd hvs hn.1.1 | cons _ _ => rfl
      dsimp only [checkFusionStep]; rw [hemp]; simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : C.numClasses = 1
      · simp only [h1, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
          List.all_eq_true, Bool.not_eq_true']
        refine ⟨?_, nice_one_class_edgeless C hn h1⟩
        cases hvs : C.graph.verts with
        | nil => simp
        | cons u _ =>
            have hu : u ∈ C.graph.verts := hvs ▸ List.mem_cons_self
            have heq : C.colorClass (C.color u) = C.graph.verts := List.filter_eq_self.mpr fun v hv =>
              beq_iff_eq.mpr (by
                have hcv : C.color v ∈ C.colorsOf := mem_dedupList.mpr (List.mem_map.mpr ⟨v, hv, rfl⟩)
                have hcu : C.color u ∈ C.colorsOf := mem_dedupList.mpr (List.mem_map.mpr ⟨u, hu, rfl⟩)
                dsimp only [ColoredCGraph.numClasses] at h1
                cases hcs' : C.colorsOf with
                | nil => simp [hcs'] at h1
                | cons _ cs => cases cs with
                    | nil => rw [hcs', List.mem_singleton] at hcv hcu; exact hcv.trans hcu.symm
                    | cons _ _ => simp [hcs'] at h1)
            have hle := hn.2.1 (C.color u); rw [heq, hvs] at hle; exact hle
      · have hge2 := two_classes_of_ne_one C hn.1.1 h1
        simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte, hge2]
        obtain ⟨W, p₁, p₂, hsp, hUW, ⟨u₀, hu₀, hWu₀⟩, ⟨v₀, hv₀, hWv₀⟩, hp₁, hp₂, hcross, hn₁, hn₂⟩ :=
          findBridgeSplit_spec C hn hge2
        have hlen₁ : (C.induce W).graph.verts.length ≤ fuel := by
          have := length_filter_lt_of_false C.graph.verts W v₀ hv₀ hWv₀
          dsimp only [ColoredCGraph.induce, CGraph.induce] at this ⊢; omega
        have hlen₂ : (C.induce (fun z => !(W z))).graph.verts.length ≤ fuel := by
          have := length_filter_lt_of_false C.graph.verts (fun z => !(W z)) u₀ hu₀ (by simp [hWu₀])
          dsimp only [ColoredCGraph.induce, CGraph.induce] at this ⊢; omega
        rw [hsp]; simp only [Bool.and_eq_true]
        refine ⟨⟨⟨⟨⟨⟨⟨(isColorUnionBool_iff C W).mpr hUW, List.any_eq_true.mpr ⟨u₀, hu₀, hWu₀⟩⟩,
          List.any_eq_true.mpr ⟨v₀, hv₀, by simp [hWv₀]⟩⟩, (isPortionBool_iff _ p₁).mpr hp₁⟩,
          (isPortionBool_iff _ p₂).mpr hp₂⟩, List.all_eq_true.mpr fun a ha => List.all_eq_true.mpr fun b hb => ?_⟩,
          checkFusionStep_of_isNice fuel _ hlen₁ hn₁⟩, checkFusionStep_of_isNice fuel _ hlen₂ hn₂⟩
        cases hWa : W a <;> cases hWb : W b <;> simp [hWa, hWb, fun h1 h2 => hcross a ha b hb h1 h2]

/-- `checkNicePoly C = true` iff `C` is a nice coloured cograph (`[Hughes06-E4]`). -/
theorem checkNicePoly_iff_isNice {V : Type} [DecidableEq V] (C : ColoredCGraph V) :
    checkNicePoly C = true ↔ C.IsNice := by
  simp only [checkNicePoly, Bool.and_eq_true, Bool.not_eq_true', isP4FreeBool_iff, classAtMostTwoBool_iff]
  constructor
  · rintro ⟨⟨⟨hemp, hp4⟩, hcat⟩, hc⟩
    have hne : C.graph.verts ≠ [] := fun h0 => by simp [h0] at hemp
    exact (isNice_iff_hasKotzigFusionDecomp C).mpr
      (hasKotzigFusionDecomp_of_checkFusionStep C.graph.verts.length C hp4 hcat hc)
  · intro hn; refine ⟨⟨⟨?_, hn.1.2⟩, hn.2.1⟩, checkFusionStep_of_isNice C.graph.verts.length C (Nat.le_refl _) hn⟩
    cases hvs : C.graph.verts with | nil => exact absurd hvs hn.1.1 | cons _ _ => rfl

/-- **Cook–Reckhow Verifier Soundness and Completeness (`[Hughes06-E4]`):**
`verifyCombProof C P h = true` iff `P` is a combinatorial proposition (`IsCombProp P`) and
`h : C → P` is a combinatorial proof (`IsCombProof C P h`). -/
theorem verifyCombProof_iff {V W : Type} [DecidableEq V] [DecidableEq W]
    (C : ColoredCGraph V) (P : LabelledCGraph W) (h : V → W) :
    verifyCombProof C P h = true ↔ IsCombProp P ∧ IsCombProof C P h := by
  simp only [verifyCombProof, IsCombProp, IsCombProof, Bool.and_eq_true,
    isP4FreeBool_iff, checkNicePoly_iff_isNice, isSkewFibBool_iff, isAxiomaticBool_iff, and_assoc]

/-! ## Section 4: Concrete Witnesses (Peirce's Law) & Negative Controls (`NC-M1..NC-M4`, `[E1]`) -/

/-- Classical binary formula for Peirce's Law `((p ⇒ q) ⇒ p) ⇒ p`. -/
def peirceBForm (p q : Nat) : BForm := .imp (.imp (.imp (.var p) (.var q)) (.var p)) (.var p)

/-- Nice 4-vertex coloured cograph witness (`K₂ ⊔ K₁ ⊔ K₁`, classes `{0, 2}` and `{1, 3}`)
for Hughes (2006) Figure 1 Peirce's Law. -/
def peirceC : ColoredCGraph (Fin 4) where
  color i := i.val % 2
  graph :=
    { verts := List.finRange 4, nodup := List.nodup_finRange 4
      adj i j := decide ((i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0))
      symm i j := by revert i j; decide, loopless i := by revert i; decide }

/-- Vertex homomorphism `Fin 4 → TreePos` mapping `peirceC` onto `graphOfBForm (peirceBForm 0 1)`. -/
def peirceH : Fin 4 → TreePos
  | 0 => .left (.left (.left .here)) | 1 => .left (.right .here) | 2 => .right .here | 3 => .right .here

/-- Kernel-checked verifier receipt for Peirce's Law (`verifyCombProof = true` by `rfl`). -/
theorem peirce_verified : verifyCombProof peirceC (graphOfBForm (peirceBForm 0 1)) peirceH = true := rfl

/-- Explicit combinatorial proof `IsCombProof peirceC (graphOfBForm (peirceBForm 0 1)) peirceH`. -/
theorem peirce_isCombProof : IsCombProof peirceC (graphOfBForm (peirceBForm 0 1)) peirceH :=
  ((verifyCombProof_iff peirceC (graphOfBForm (peirceBForm 0 1)) peirceH).mp peirce_verified).2

/-- Semantic corollary: Peirce's Law `((p ⇒ q) ⇒ p) ⇒ p` is a classical tautology via `bForm_taut_iff_combProof`. -/
theorem peirce_isTautology : (peirceBForm 0 1).IsTautology :=
  (bForm_taut_iff_combProof (peirceBForm 0 1)).mpr ⟨4, peirceC, peirceH, peirce_isCombProof⟩

/-- `NC-M1`: The 4-vertex induced path graph `P₄` (`0 - 1 - 2 - 3`). -/
def p4CGraph : CGraph (Fin 4) :=
  { verts := List.finRange 4, nodup := List.nodup_finRange 4, symm := fun i j => by revert i j; decide,
    loopless := fun i => by revert i; decide, adj := fun i j => decide (i.val + 1 = j.val ∨ j.val + 1 = i.val) }

/-- `NC-M1`: `p4CGraph` violates `IsP4Free`. -/
theorem nc_m1_not_p4Free : ¬ IsP4Free p4CGraph := fun hp4 => by
  have hf : isP4FreeBool p4CGraph = false := rfl; rw [← isP4FreeBool_iff] at hp4; cases hf.symm.trans hp4

/-- `NC-M1`: The verifier rejects every candidate proof targeting `p4CGraph`. -/
theorem nc_m1_verify_false {V : Type} [DecidableEq V] (C : ColoredCGraph V) (h : V → Fin 4) :
    verifyCombProof C ⟨p4CGraph, fun _ => .tt⟩ h = false := by
  have hf : isP4FreeBool p4CGraph = false := rfl; simp [verifyCombProof, hf]

/-- `NC-M2`: The 4-cycle `C₄` (`0 - 1 - 2 - 3 - 0`) as a `FinGraph 4`. -/
def c4FinGraph : FinGraph 4 :=
  { adj := fun i j => decide ((i.val + 1) % 4 = j.val ∨ (j.val + 1) % 4 = i.val),
    symm := fun i j => by revert i j; decide, loopless := fun i => by revert i; decide }

/-- First perfect matching `{0-1, 2-3}` of `C₄`. -/
def c4PM1 : Fin 4 → Fin 4 | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2

/-- Second perfect matching `{0-3, 1-2}` of `C₄`. -/
def c4PM2 : Fin 4 → Fin 4 | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0

/-- `c4PM1` is a valid perfect matching in `c4FinGraph`. -/
theorem nc_m2_pm1 : IsPerfectMatching c4FinGraph c4PM1 := ⟨by decide, by decide, by decide⟩

/-- `c4PM2` is a valid perfect matching in `c4FinGraph`. -/
theorem nc_m2_pm2 : IsPerfectMatching c4FinGraph c4PM2 := ⟨by decide, by decide, by decide⟩

/-- `NC-M2`: `c4FinGraph` has non-unique perfect matchings (`c4PM1 ≠ c4PM2`). -/
theorem nc_m2_not_unique : ¬ IsUniquePM c4FinGraph c4PM1 := fun ⟨_, hu⟩ => by cases hu c4PM2 nc_m2_pm2 0

/-- `NC-M2`: No matching edge `(x, c4PM1 x)` in `C₄` is a bridge (`Kotzig` requires uniqueness). -/
theorem nc_m2_no_bridge : ∀ x : Fin 4, ¬ IsBridge c4FinGraph x (c4PM1 x) :=
  have ha : ∀ x : Fin 4,
      let G' := (c4FinGraph.eraseEdge x (c4PM1 x)).toCGraph
      G'.adj x (c4PM2 x) = true ∧ G'.adj (c4PM2 x) (c4PM1 (c4PM2 x)) = true ∧
        G'.adj (c4PM1 (c4PM2 x)) (c4PM1 x) = true := by decide
  fun x ⟨_, hno⟩ => hno ⟨.cons (List.mem_finRange x) (ha x).1 (.cons (List.mem_finRange _) (ha x).2.1
    (.cons (List.mem_finRange _) (ha x).2.2 (.nil (List.mem_finRange _))))⟩

/-- `NC-M3`: The unsatisfiable contradiction `p₀ ∧ ¬p₀`. -/
def pAndNotPForm : KSForm := .and (.pos 0) (.neg 0)

/-- `NC-M3`: `graphOfKSForm pAndNotPForm` is not a true proposition (`¬ IsTrueGraph`). -/
theorem nc_m3_not_true : ¬ IsTrueGraph (graphOfKSForm pAndNotPForm) := fun ht => by
  cases (ksForm_valid_iff_graph_true pAndNotPForm).mpr ht (fun _ => false)

/-- `NC-M3`: No finite combinatorial proof of `p₀ ∧ ¬p₀` exists (`combProof_sound`). -/
theorem nc_m3_no_combProof :
    ¬ ∃ (k : Nat) (C : ColoredCGraph (Fin k)) (h : Fin k → TreePos), IsCombProof C (graphOfKSForm pAndNotPForm) h :=
  fun ⟨_, C, h, hp⟩ => nc_m3_not_true (combProof_sound C _ h (graphOfKSForm_isCombProp pAndNotPForm) hp)

/-- `NC-M3`: The Cook–Reckhow verifier returns `false` for every `(C, h)` on `p₀ ∧ ¬p₀`. -/
theorem nc_m3_verify_false (k : Nat) (C : ColoredCGraph (Fin k)) (h : Fin k → TreePos) :
    verifyCombProof C (graphOfKSForm pAndNotPForm) h = false := Bool.eq_false_iff.mpr fun ht =>
  nc_m3_no_combProof ⟨k, C, h, ((verifyCombProof_iff C (graphOfKSForm pAndNotPForm) h).mp ht).2⟩

/-- `NC-M4`: Non-nice `K₂ ∨ K₂` (`0-1, 2-3`) with cross-matching color classes `{0, 2}` and `{1, 3}`. -/
def k2UnionK2C : ColoredCGraph (Fin 4) where
  color i := i.val % 2
  graph :=
    { verts := List.finRange 4, nodup := List.nodup_finRange 4
      adj i j := decide ((i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) ∨
        (i.val = 2 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 2))
      symm i j := by revert i j; decide, loopless i := by revert i; decide }

/-- `NC-M4`: `k2UnionK2C` is rejected as not nice (`checkNicePoly k2UnionK2C = false`). -/
theorem nc_m4_not_nice : ¬ k2UnionK2C.IsNice := fun hn => by
  have hf : checkNicePoly k2UnionK2C = false := rfl; rw [← checkNicePoly_iff_isNice] at hn; cases hf.symm.trans hn

/-- `NC-M4`: The verifier rejects every map out of `k2UnionK2C`. -/
theorem nc_m4_verify_false {W : Type} [DecidableEq W] (P : LabelledCGraph W) (h : Fin 4 → W) :
    verifyCombProof k2UnionK2C P h = false := by
  have hf : checkNicePoly k2UnionK2C = false := rfl; simp [verifyCombProof, hf]

/-- `[E1]`: Two-vertex edgeless single-colour graph `{0, 1}`. -/
def constPairC : ColoredCGraph (Fin 2) where
  color _ := 0
  graph :=
    { verts := List.finRange 2, nodup := List.nodup_finRange 2
      adj _ _ := false, symm _ _ := rfl, loopless _ := rfl }

/-- `[E1]`: Two-vertex labelled graph mapping `0 ↦ .tt` and `1 ↦ .ff`. -/
def constPairG : LabelledCGraph (Fin 2) where
  graph := constPairC.graph; label i := if i.val = 0 then .tt else .ff

/-- `[E1]`: `{.tt, .ff}` is rejected as non-axiomatic (`Atom.tt.isLiteral = false`). -/
theorem e1_const_pair_not_axiomatic : ¬ IsAxiomatic constPairC constPairG id := fun ha => by
  have hf : isAxiomaticBool constPairC constPairG id = false := rfl
  rw [← isAxiomaticBool_iff] at ha; cases hf.symm.trans ha

/-- `[E1]`: The verifier rejects `{.tt, .ff}` by `rfl`. -/
theorem e1_const_pair_verify_false : verifyCombProof constPairC constPairG id = false := rfl

end PNP.Hughes06
