/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.Bryant86OrderingSeparationTheorem
import PNP.DM02KnowledgeCompilationMapCore
import PNP.XCD12SDDCanonicityAndApplyCore
import PNP.VBD15Bova16SDDExponentialSeparationsTheorem
import PNP.BF21StructuredDDNNFAndSimpleSmoothCore
import PNP.BF21FixedVtreeHWBSeparationCore
import PNP.BF21StructDDNNFToSDDSimulationCore

/-!
# Bollig–Farenholtz (BF21) Structured `d-DNNF` & `SDD` Compilation Atlas

Capstone atlas integrating the Bollig–Farenholtz (`BF21`, arXiv:1912.01430) structured `d-DNNF` and
Sentential Decision Diagram (`SDD`) results into the Darwiche–Marquis (`DM02`) compilation-map
succinctness order:

1. **Concrete Compilation Languages (`≤_s`):**
   - `structDDNNFLang`: structured `d-DNNF` respecting a shared valid vtree `T` (`edgeSize`).
   - `compStructDDNNFLang`: complementary structured `d-DNNF` pairs `(D, ¬D)` sharing a single
     valid vtree `T`.
   - `sddAuxLang`: `SDD` over `n + aux` variables (`aux ≤ n`) whose semantics depend only on the
     `n` primary inputs.
2. **Bidirectional Polynomial Equivalence (`compStructDDNNFLang ≡_s sddAuxLang`):**
   - **Forward (`BF21 Theorem 1`):** `sddAux_le_compStructDDNNF` via `bf21_theorem1_general_poly`
     with `≤ n - 2` auxiliary variables and degree-6 polynomial size bound `5184 * (|D| + |¬D| +
     n + 1)^6`.
   - **Reverse:** `compStructDDNNF_le_sddAux` via `sddNot_spec`, `sddToDDNNF_isStructDDNNF`,
     auxiliary-variable literal elimination (`elimAuxNNF`), `simpleStructDDNNF_spec`, vtree
     restriction (`restrictVtree`), and variable-domain truncation (`truncNNF`) in quadratic size
     `10 * (|S| + n + 1)^2`.
3. **Compilation Map & Separation Summary:**
   - Full chain `d-DNNF ≤_s structDDNNF ≤_s compStructDDNNF ≡_s SDD_{+aux} ≤_s SDD ≤_s SDD_c <_s OBDD`.
   - Fixed-vtree exponential separation (`bf21_prop4_fixed_vtree_separation` via `HWB`).
   - Errata & boundary capstone (`[BF21-BUG-A]`, `[BF21-E1]`, `[BF21-BUG-B]`, `Fact 2`, `Lemma 1`,
     `Lemma 2`, `Corollary 1`, and `Theorem 1`).
-/

set_option autoImplicit false

namespace PNP.BF21StructuredDDNNFAtlas

open PNP.Bryant86OrderingSeparationTheorem
open PNP.DM02KnowledgeCompilationMapCore
open PNP.XCD12SDDCanonicityAndApplyCore
open PNP.VBD15Bova16SDDExponentialSeparationsTheorem
open PNP.BF21StructuredDDNNFAndSimpleSmoothCore
open PNP.BF21FixedVtreeHWBSeparationCore
open PNP.BF21StructDDNNFToSDDSimulationCore

/-! ## Section 1: Concrete Structured Compilation Languages & Core Inclusions -/

/-- Representation wrapper for structured `d-DNNF` across all `n : Nat`. -/
structure StructDDNNFRep (n : Nat) where
  -- Optional vtree (required for `n > 0`).
  vtree : Option (Vtree n)
  -- Underlying concrete structured `d-DNNF` DAG.
  nnf : NNF n

/-- Structured `d-DNNF` compilation language sized by `edgeSize`. -/
def structDDNNFLang : CompilationLanguage where
  Rep := StructDDNNFRep
  valid := fun {n} r =>
    if n = 0 then ∃ b : Bool, r.nnf = ⟨[.const b], 0⟩
    else ∃ T : Vtree n, r.vtree = some T ∧ IsStructDDNNF T r.nnf
  eval := fun r x => evalNNF r.nnf x
  size := fun r => r.nnf.edgeSize

/-- Representation wrapper for complementary structured `d-DNNF` pairs `(D, ¬D)` wrt a single
valid vtree `T`. -/
structure CompStructDDNNFRep (n : Nat) where
  -- Optional shared vtree (required for `n > 0`).
  vtree : Option (Vtree n)
  -- Positive structured `d-DNNF` DAG representing `f`.
  pos : NNF n
  -- Complementary structured `d-DNNF` DAG representing `¬f` wrt the same vtree.
  neg : NNF n

/-- Complementary structured `d-DNNF` compilation language (`(D, ¬D)` wrt a shared vtree). -/
def compStructDDNNFLang : CompilationLanguage where
  Rep := CompStructDDNNFRep
  valid := fun {n} r =>
    if n = 0 then ∃ b : Bool, r.pos = ⟨[.const b], 0⟩ ∧ r.neg = ⟨[.const (!b)], 0⟩
    else ∃ T : Vtree n, r.vtree = some T ∧
      IsStructDDNNF T r.pos ∧ IsStructDDNNF T r.neg ∧
      ∀ x : Fin n → Bool, evalNNF r.neg x = !evalNNF r.pos x
  eval := fun r x => evalNNF r.pos x
  size := fun r => r.pos.edgeSize + r.neg.edgeSize

/-- Representation wrapper for an `SDD` over `n + aux` variables (`aux ≤ n`) whose semantics
depend only on the primary `n` inputs. -/
structure SDDAuxRep (n : Nat) where
  -- Number of auxiliary variables (`aux ≤ n`).
  aux : Nat
  -- Optional vtree over `n + aux` variables (required for `n > 0`).
  vtree : Option (Vtree (n + aux))
  -- Underlying concrete `SDD` DAG over `n + aux` variables.
  sdd : SDD (n + aux)

/-- Auxiliary-variable `SDD` compilation language (`SDD_{+aux}`, `aux ≤ n`). -/
def sddAuxLang : CompilationLanguage where
  Rep := SDDAuxRep
  valid := fun {n} r =>
    if n = 0 then r.aux = 0 ∧ ∃ b : Bool, r.sdd = ⟨[.const b], 0⟩
    else r.aux ≤ n ∧ ∃ V : Vtree (n + r.aux), r.vtree = some V ∧
      IsSDDRespecting V r.sdd ∧
      ∀ y₁ y₂ : Fin (n + r.aux) → Bool,
        (∀ i : Fin n,
          y₁ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n r.aux)⟩ =
          y₂ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n r.aux)⟩) →
        evalSDD r.sdd y₁ = evalSDD r.sdd y₂
  eval := fun r x => evalSDD r.sdd (liftAssign r.aux x)
  size := fun r => r.sdd.size

/-- Every valid `structDDNNFLang` representation is a valid `d-DNNF`: `d-DNNF ≤_s structDDNNF`. -/
theorem ddnnf_le_structDDNNF : AtLeastAsSuccinct ddnnfLang structDDNNFLang := by
  refine ⟨1, 1, fun n r hr => ?_⟩
  by_cases hn : n = 0
  · simp only [structDDNNFLang, hn, ↓reduceIte] at hr
    rcases hr with ⟨b, hb⟩
    have hwf : WellFormed r.nnf := by
      rw [hb]; refine ⟨Nat.zero_lt_one, fun i nd hi c hc => ?_⟩
      cases i with
      | zero => simp at hi; subst hi; simp [NNFNode.children] at hc
      | succ _ => simp at hi
    refine ⟨r.nnf, ⟨hwf, fun i ks hi => by rw [hb] at hi; cases i <;> simp at hi,
      fun i ks hi => by rw [hb] at hi; cases i <;> simp at hi⟩, fun _ => rfl, ?_⟩
    simp only [ddnnfLang, structDDNNFLang, Nat.pow_one, Nat.one_mul]; omega
  · simp only [structDDNNFLang, hn, ↓reduceIte] at hr
    rcases hr with ⟨T, _, hst⟩
    exact ⟨r.nnf, hst.1, fun _ => rfl, by simp only [ddnnfLang, structDDNNFLang, Nat.pow_one]; omega⟩

/-- Projection from a complementary pair `(D, ¬D)` to `D`: `structDDNNF ≤_s compStructDDNNF`. -/
theorem structDDNNF_le_compStructDDNNF : AtLeastAsSuccinct structDDNNFLang compStructDDNNFLang := by
  refine ⟨1, 1, fun n r hr => ?_⟩
  refine ⟨⟨r.vtree, r.pos⟩, ?_, fun _ => rfl, ?_⟩
  · by_cases hn : n = 0
    · simp only [structDDNNFLang, compStructDDNNFLang, hn, ↓reduceIte] at hr ⊢
      rcases hr with ⟨b, hp, _⟩; exact ⟨b, hp⟩
    · simp only [structDDNNFLang, compStructDDNNFLang, hn, ↓reduceIte] at hr ⊢
      rcases hr with ⟨T, hv, hp, _⟩; exact ⟨T, hv, hp⟩
  · simp only [structDDNNFLang, compStructDDNNFLang, Nat.pow_one]; omega

/-- Linear-size embedding `structDDNNF ≤_s SDD` via `sddToDDNNF_isStructDDNNF`. -/
theorem structDDNNF_le_sdd : AtLeastAsSuccinct structDDNNFLang sddLang := by
  refine ⟨4, 1, fun n r hr => ?_⟩
  by_cases hn : n = 0
  · simp only [sddLang, hn, ↓reduceIte] at hr
    rcases hr with ⟨b, hsdd⟩
    let G0 : NNF n := ⟨[.const b], 0⟩
    refine ⟨⟨none, G0⟩, by simp [structDDNNFLang, hn, G0], fun x => ?_, by
      simp [structDDNNFLang, sddLang, G0, NNF.edgeSize, NNFNode.arity]; omega⟩
    simp only [structDDNNFLang, evalNNF, sddLang, hsdd, evalSDD]
    rw [evalAt_const _ _ (show G0.nodes[0]? = some (.const b) from rfl),
      evalSDDAt_const _ _ (show ([SDDNode.const b] : List (SDDNode n))[0]? = some (.const b) from rfl)]
  · simp only [sddLang, hn, ↓reduceIte] at hr
    rcases hr with ⟨v, _, hresp⟩
    rcases sddToDDNNF_isStructDDNNF hresp with ⟨hst, _, he, hev⟩
    refine ⟨⟨some v, sddToDDNNF r.sdd⟩, ?_, hev, ?_⟩
    · simp only [structDDNNFLang, hn, ↓reduceIte]; exact ⟨v, rfl, hst⟩
    · simp only [structDDNNFLang, sddLang, Nat.pow_one]; omega

/-- Corollary: `structDDNNF ≤_s SDD_c`. -/
theorem structDDNNF_le_sddc : AtLeastAsSuccinct structDDNNFLang sddcLang :=
  atLeastAsSuccinct_trans structDDNNF_le_sdd sdd_le_sddc

/-- Corollary: `structDDNNF ≤_s OBDD`. -/
theorem structDDNNF_le_obdd : AtLeastAsSuccinct structDDNNFLang obddLang :=
  atLeastAsSuccinct_trans structDDNNF_le_sdd sdd_le_obdd

/-- Zero-auxiliary-variable inclusion `SDD_{+aux} ≤_s SDD`. -/
theorem sddAux_le_sdd : AtLeastAsSuccinct sddAuxLang sddLang := by
  refine ⟨1, 1, fun n r hr => ?_⟩
  refine ⟨⟨0, r.vtree, r.sdd⟩, ?_, fun x => ?_, by simp [sddAuxLang, sddLang]; omega⟩
  · by_cases hn : n = 0
    · simp only [sddLang, sddAuxLang, hn, ↓reduceIte] at hr ⊢; exact ⟨trivial, hr⟩
    · simp only [sddLang, sddAuxLang, hn, ↓reduceIte] at hr ⊢
      rcases hr with ⟨v, hv, hresp⟩
      exact ⟨Nat.zero_le n, v, hv, hresp, fun y₁ y₂ hEq => by
        congr 1; funext i; exact hEq i⟩
  · simp only [sddAuxLang, sddLang]
    have hl : liftAssign 0 x = x := by
      funext i; have hi : i.val < n := i.isLt; simp [liftAssign, hi]
    rw [hl]

/-- Corollary: `SDD_{+aux} ≤_s SDD_c`. -/
theorem sddAux_le_sddc : AtLeastAsSuccinct sddAuxLang sddcLang :=
  atLeastAsSuccinct_trans sddAux_le_sdd sdd_le_sddc

/-- Corollary: `SDD_{+aux} ≤_s OBDD`. -/
theorem sddAux_le_obdd : AtLeastAsSuccinct sddAuxLang obddLang :=
  atLeastAsSuccinct_trans sddAux_le_sdd sdd_le_obdd

/-! ## Section 2: `BF21 Theorem 1` & Reverse Simulation (`compStructDDNNF ≡_s SDD_{+aux}`) -/

/-- **Bollig–Farenholtz (`BF21`) Theorem 1 in the Compilation Map (`SDD_{+aux} ≤_s
compStructDDNNF`):** every complementary structured `d-DNNF` pair `(D, ¬D)` wrt a valid vtree `T`
compiles into an equivalent `SDD` using `≤ n - 2` auxiliary variables and polynomial size. -/
theorem sddAux_le_compStructDDNNF : AtLeastAsSuccinct sddAuxLang compStructDDNNFLang := by
  refine ⟨5184, 6, fun n r hr => ?_⟩
  by_cases hn : n = 0
  · simp only [compStructDDNNFLang, hn, ↓reduceIte] at hr
    rcases hr with ⟨b, hp, _⟩
    refine ⟨⟨0, none, ⟨[.const b], 0⟩⟩, by simp [sddAuxLang, hn], fun x => ?_, by
      simp [sddAuxLang, compStructDDNNFLang, hp, SDD.size, SDD.nodeCount, SDD.decompSize,
        SDDNode.decompSize]
      exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega))⟩
    simp only [sddAuxLang, compStructDDNNFLang, evalSDD, evalNNF, hp]
    rw [evalSDDAt_const _ _ rfl, evalAt_const _ _ rfl]
  · simp only [compStructDDNNFLang, hn, ↓reduceIte] at hr
    rcases hr with ⟨T, _, hD, hDb, hcomp⟩
    rcases bf21_theorem1_general_poly hD hDb hcomp with ⟨S, hSresp, hAux, hSev, _, hSsz⟩
    refine ⟨⟨vtreeAuxCount T, some (augmentVtree T), S⟩, ?_, fun x => ?_, ?_⟩
    · simp only [sddAuxLang, hn, ↓reduceIte]
      refine ⟨Nat.le_trans hAux (Nat.sub_le n 2), augmentVtree T, rfl, hSresp, fun y₁ y₂ hEq => ?_⟩
      rw [hSev y₁, hSev y₂, show projAssign y₁ = projAssign y₂ from funext fun i => hEq i]
    · change evalSDD S (liftAssign (vtreeAuxCount T) x) = evalNNF r.pos x
      rw [hSev, projAssign_liftAssign]
    · simp only [sddAuxLang, compStructDDNNFLang]
      have hszD : r.pos.size ≤ r.pos.edgeSize := Nat.le_add_right _ _
      have hszDb : r.neg.size ≤ r.neg.edgeSize := Nat.le_add_right _ _
      exact le_trans hSsz (Nat.mul_le_mul_left 5184 (Nat.pow_le_pow_left (by omega) 6))

/-- Auxiliary-variable elimination on an NNF node: replaces `lit w pos` with `n ≤ w.val` by
`const (!pos)` matching `liftAssign m x w = false`. -/
private def elimAuxNode (n m : Nat) : NNFNode (n + m) → NNFNode (n + m)
  | .lit w pos => if w.val < n then .lit w pos else .const (!pos)
  | nd => nd

/-- Auxiliary-variable elimination on an NNF DAG over `n + m` variables. -/
private def elimAuxNNF (n m : Nat) (G : NNF (n + m)) : NNF (n + m) :=
  ⟨G.nodes.map (elimAuxNode n m), G.root⟩

/-- `elimAuxNNF` preserves vertex count and `edgeSize`. -/
private theorem elimAuxNNF_edgeSize (n m : Nat) (G : NNF (n + m)) :
    (elimAuxNNF n m G).size = G.size ∧ (elimAuxNNF n m G).edgeSize = G.edgeSize := by
  have har : (G.nodes.map (elimAuxNode n m)).map NNFNode.arity = G.nodes.map NNFNode.arity := by
    rw [List.map_map]; apply List.map_congr_left
    intro nd _
    cases nd with
    | lit _ _ => simp [elimAuxNode, NNFNode.arity]; split_ifs <;> rfl
    | const _ | andNode _ | orNode _ => rfl
  simp only [elimAuxNNF, NNF.size, NNF.edgeSize, List.length_map, har]; exact ⟨trivial, trivial⟩

/-- Any out-of-bounds vertex evaluates to `false` under `evalAt`. -/
private theorem evalAt_none {n : Nat} (nodes : List (NNFNode n)) (x : Fin n → Bool) {i : Nat}
    (h : nodes[i]? = none) : evalAt nodes x i = false := by
  rw [evalAt, h]

/-- Every vertex's `varsAt` in `elimAuxNNF n m G` is a subset of its `varsAt` in `G` and contains
only indices `< n`. -/
private theorem elimAuxNNF_varsAt {n m : Nat} {G : NNF (n + m)} (hwf : WellFormed G) :
    ∀ i : Nat, varsAt (elimAuxNNF n m G).nodes i ⊆ varsAt G.nodes i ∧
      ∀ w ∈ varsAt (elimAuxNNF n m G).nodes i, w.val < n := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hget : (elimAuxNNF n m G).nodes[i]? = (G.nodes[i]?).map (elimAuxNode n m) := by
      simp [elimAuxNNF, List.getElem?_map]
    cases hgi : G.nodes[i]? with
    | none =>
      rw [hgi] at hget; rw [varsAt, hget, varsAt, hgi]
      exact ⟨Finset.Subset.refl _, fun _ hx => by simp at hx⟩
    | some nd =>
      have hlt : ∀ c ∈ nd.children, c < i := hwf.2 i nd hgi
      cases nd with
      | const b =>
        rw [varsAt_const _ (by rw [hget, hgi]; rfl), varsAt_const _ hgi]
        exact ⟨Finset.Subset.refl _, fun _ h => by simp at h⟩
      | lit w pos =>
        by_cases hw : w.val < n
        · have h1 : (elimAuxNNF n m G).nodes[i]? = some (.lit w pos) := by
            rw [hget, hgi]; simp [elimAuxNode, hw]
          rw [varsAt_lit _ h1, varsAt_lit _ hgi]
          exact ⟨Finset.Subset.refl _, fun u hu => by simp only [Finset.mem_singleton] at hu; subst hu; exact hw⟩
        · have h1 : (elimAuxNNF n m G).nodes[i]? = some (.const (!pos)) := by
            rw [hget, hgi]; simp [elimAuxNode, hw]
          rw [varsAt_const _ h1]
          exact ⟨Finset.empty_subset _, fun _ h => by simp at h⟩
      | andNode kids =>
        have h1 : (elimAuxNNF n m G).nodes[i]? = some (.andNode kids) := by rw [hget, hgi]; rfl
        rw [varsAt_andNode h1 hlt, varsAt_andNode hgi hlt]
        refine ⟨fun w hw => ?_, fun w hw => ?_⟩
        · rcases (mem_unionFinsets kids _ w).1 hw with ⟨c, hc, hwc⟩
          exact (mem_unionFinsets kids _ w).2 ⟨c, hc, (ih c (hlt c hc)).1 hwc⟩
        · rcases (mem_unionFinsets kids _ w).1 hw with ⟨c, hc, hwc⟩
          exact (ih c (hlt c hc)).2 w hwc
      | orNode kids =>
        have h1 : (elimAuxNNF n m G).nodes[i]? = some (.orNode kids) := by rw [hget, hgi]; rfl
        rw [varsAt_orNode h1 hlt, varsAt_orNode hgi hlt]
        refine ⟨fun w hw => ?_, fun w hw => ?_⟩
        · rcases (mem_unionFinsets kids _ w).1 hw with ⟨c, hc, hwc⟩
          exact (mem_unionFinsets kids _ w).2 ⟨c, hc, (ih c (hlt c hc)).1 hwc⟩
        · rcases (mem_unionFinsets kids _ w).1 hw with ⟨c, hc, hwc⟩
          exact (ih c (hlt c hc)).2 w hwc

/-- `elimAuxNNF` agrees with `G` on every `liftAssign m x` at every vertex `i`. -/
private theorem elimAuxNNF_eval_lift {n m : Nat} {G : NNF (n + m)} (hwf : WellFormed G)
    (x : Fin n → Bool) (i : Nat) :
    evalAt (elimAuxNNF n m G).nodes (liftAssign m x) i = evalAt G.nodes (liftAssign m x) i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hget : (elimAuxNNF n m G).nodes[i]? = (G.nodes[i]?).map (elimAuxNode n m) := by
      simp [elimAuxNNF, List.getElem?_map]
    cases hgi : G.nodes[i]? with
    | none => rw [evalAt_none _ _ (by rw [hget, hgi]; rfl), evalAt_none _ _ hgi]
    | some nd =>
      have hlt : ∀ c ∈ nd.children, c < i := hwf.2 i nd hgi
      cases nd with
      | const b =>
        have h1 : (elimAuxNNF n m G).nodes[i]? = some (.const b) := by rw [hget, hgi]; rfl
        rw [evalAt_const _ _ h1, evalAt_const _ _ hgi]
      | lit w pos =>
        by_cases hw : w.val < n
        · have h1 : (elimAuxNNF n m G).nodes[i]? = some (.lit w pos) := by
            rw [hget, hgi]; simp [elimAuxNode, hw]
          rw [evalAt_lit _ _ h1, evalAt_lit _ _ hgi]
        · have h1 : (elimAuxNNF n m G).nodes[i]? = some (.const (!pos)) := by
            rw [hget, hgi]; simp [elimAuxNode, hw]
          rw [evalAt_const _ _ h1, evalAt_lit _ _ hgi]; simp [liftAssign, hw]
      | andNode kids =>
        have h1 : (elimAuxNNF n m G).nodes[i]? = some (.andNode kids) := by rw [hget, hgi]; rfl
        rw [evalAt_andNode h1 hlt, evalAt_andNode hgi hlt, Bool.eq_iff_iff]
        simp only [List.all_eq_true]
        exact ⟨fun h c hc => (ih c (hlt c hc)).symm.trans (h c hc),
          fun h c hc => (ih c (hlt c hc)).trans (h c hc)⟩
      | orNode kids =>
        have h1 : (elimAuxNNF n m G).nodes[i]? = some (.orNode kids) := by rw [hget, hgi]; rfl
        rw [evalAt_orNode h1 hlt, evalAt_orNode hgi hlt, Bool.eq_iff_iff]
        simp only [List.any_eq_true]
        exact ⟨fun ⟨c, hc, hv⟩ => ⟨c, hc, (ih c (hlt c hc)).symm.trans hv⟩,
          fun ⟨c, hc, hv⟩ => ⟨c, hc, (ih c (hlt c hc)).trans hv⟩⟩

/-- `elimAuxNNF n m G` preserves `IsStructDDNNF V` and equals `evalNNF G` on all assignments
when `evalNNF G` ignores coordinates `≥ n`. -/
private theorem elimAuxNNF_isStructDDNNF {n m : Nat} {V : Vtree (n + m)} {G : NNF (n + m)}
    (hG : IsStructDDNNF V G)
    (hind : ∀ y₁ y₂ : Fin (n + m) → Bool,
      (∀ i : Fin n,
        y₁ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n m)⟩ =
        y₂ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n m)⟩) →
      evalNNF G y₁ = evalNNF G y₂) :
    IsStructDDNNF V (elimAuxNNF n m G) ∧
    (∀ y : Fin (n + m) → Bool, evalNNF (elimAuxNNF n m G) y = evalNNF G y) ∧
    (∀ i : Nat, ∀ w ∈ varsAt (elimAuxNNF n m G).nodes i, w.val < n) := by
  have hwf : WellFormed (elimAuxNNF n m G) := by
    refine ⟨by simpa [elimAuxNNF] using hG.1.1.1, fun i nd hi c hc => ?_⟩
    rw [show (elimAuxNNF n m G).nodes[i]? = (G.nodes[i]?).map (elimAuxNode n m) by
      simp [elimAuxNNF, List.getElem?_map]] at hi
    cases hgi : G.nodes[i]? with
    | none => rw [hgi] at hi; cases hi
    | some nd0 =>
      rw [hgi, Option.map_some, Option.some.injEq] at hi; subst hi
      have hch : nd0.children = (elimAuxNode n m nd0).children := by
        cases nd0 with
        | lit _ _ => simp [elimAuxNode, NNFNode.children]; split_ifs <;> rfl
        | const _ | andNode _ | orNode _ => rfl
      exact hG.1.1.2 i nd0 hgi c (hch ▸ hc)
  have hbin : BinaryAndNNF (elimAuxNNF n m G) := by
    intro i ks hi
    rw [show (elimAuxNNF n m G).nodes[i]? = (G.nodes[i]?).map (elimAuxNode n m) by
      simp [elimAuxNNF, List.getElem?_map]] at hi
    cases hgi : G.nodes[i]? with
    | none => rw [hgi] at hi; cases hi
    | some nd0 =>
      rw [hgi, Option.map_some, Option.some.injEq] at hi
      cases nd0 <;> simp [elimAuxNode] at hi
      · split_ifs at hi
      · exact hG.2.1 i ks (hi ▸ hgi)
  have hresp : RespectsVtree V (elimAuxNNF n m G) := by
    refine ⟨hG.2.2.1, fun i w pos hi => ?_, fun i l r hi => ?_⟩
    · rw [show (elimAuxNNF n m G).nodes[i]? = (G.nodes[i]?).map (elimAuxNode n m) by
        simp [elimAuxNNF, List.getElem?_map]] at hi
      cases hgi : G.nodes[i]? with
      | none => rw [hgi] at hi; cases hi
      | some nd0 =>
        rw [hgi, Option.map_some, Option.some.injEq] at hi
        cases nd0 <;> simp [elimAuxNode] at hi
        split_ifs at hi with hw
        rcases hi with ⟨rfl, rfl⟩; exact hG.2.2.2.1 i _ _ hgi
    · rw [show (elimAuxNNF n m G).nodes[i]? = (G.nodes[i]?).map (elimAuxNode n m) by
        simp [elimAuxNNF, List.getElem?_map]] at hi
      cases hgi : G.nodes[i]? with
      | none => rw [hgi] at hi; cases hi
      | some nd0 =>
        rw [hgi, Option.map_some, Option.some.injEq] at hi
        cases nd0 <;> simp [elimAuxNode] at hi
        · split_ifs at hi
        · rcases hi with rfl
          rcases hG.2.2.2.2 i l r hgi with ⟨vL, vR, hsub, hlr | hlr⟩
          · exact ⟨vL, vR, hsub, Or.inl ⟨(elimAuxNNF_varsAt hG.1.1 l).1.trans hlr.1,
              (elimAuxNNF_varsAt hG.1.1 r).1.trans hlr.2⟩⟩
          · exact ⟨vL, vR, hsub, Or.inr ⟨(elimAuxNNF_varsAt hG.1.1 l).1.trans hlr.1,
              (elimAuxNNF_varsAt hG.1.1 r).1.trans hlr.2⟩⟩
  have heqProj : ∀ y : Fin (n + m) → Bool, ∀ i : Nat,
      evalAt (elimAuxNNF n m G).nodes y i = evalAt (elimAuxNNF n m G).nodes (liftAssign m (projAssign y)) i := by
    intro y i
    apply evalAt_eq_of_agree_on_varsAt
    intro w hw
    have hlt := (elimAuxNNF_varsAt hG.1.1 i).2 w hw
    simp [liftAssign, projAssign, hlt]
  have hdet : IsDeterministic (elimAuxNNF n m G) := by
    intro i kids hi p q hpq y ⟨hp, hq⟩
    rw [show (elimAuxNNF n m G).nodes[i]? = (G.nodes[i]?).map (elimAuxNode n m) by
      simp [elimAuxNNF, List.getElem?_map]] at hi
    cases hgi : G.nodes[i]? with
    | none => rw [hgi] at hi; cases hi
    | some nd0 =>
      rw [hgi, Option.map_some, Option.some.injEq] at hi
      cases nd0 with
      | const _ | andNode _ => simp [elimAuxNode] at hi
      | lit _ _ => simp [elimAuxNode] at hi; split_ifs at hi
      | orNode ks =>
        simp [elimAuxNode] at hi; rcases hi with rfl
        have hp' : evalAt G.nodes (liftAssign m (projAssign y)) ks[p] = true := by
          rw [← elimAuxNNF_eval_lift hG.1.1, ← heqProj y]; exact hp
        have hq' : evalAt G.nodes (liftAssign m (projAssign y)) ks[q] = true := by
          rw [← elimAuxNNF_eval_lift hG.1.1, ← heqProj y]; exact hq
        exact hG.1.2.2 i ks hgi p q hpq (liftAssign m (projAssign y)) ⟨hp', hq'⟩
  refine ⟨⟨⟨hwf, isDecomposable_of_respectsVtree hbin hresp, hdet⟩, hbin, hresp⟩, fun y => ?_,
    fun i w hw => (elimAuxNNF_varsAt hG.1.1 i).2 w hw⟩
  change evalAt (elimAuxNNF n m G).nodes y G.root = evalNNF G y
  rw [heqProj y G.root, elimAuxNNF_eval_lift hG.1.1]
  exact hind (liftAssign m (projAssign y)) y fun i => by simp [liftAssign, projAssign, i.isLt]

/-- Clamps an index `Fin (n + m)` onto `Fin n` (exact on all `< n` indices). -/
private def truncVar (n m : Nat) (hpos : 0 < n) (w : Fin (n + m)) : Fin n :=
  if h : w.val < n then ⟨w.val, h⟩ else ⟨0, hpos⟩

/-- Restricts/casts a vtree over `n + m` variables onto `Fin n`. -/
private def truncVtree (n m : Nat) (hpos : 0 < n) : Vtree (n + m) → Vtree n
  | .leaf w => .leaf (truncVar n m hpos w)
  | .node l r => .node (truncVtree n m hpos l) (truncVtree n m hpos r)

/-- Maps an NNF node over `n + m` variables onto `Fin n`. -/
private def truncNNFNode (n m : Nat) (hpos : 0 < n) : NNFNode (n + m) → NNFNode n
  | .const b => .const b
  | .lit w pos => .lit (truncVar n m hpos w) pos
  | .andNode kids => .andNode kids
  | .orNode kids => .orNode kids

/-- Maps an NNF DAG over `n + m` variables onto `Fin n`. -/
private def truncNNF (n m : Nat) (hpos : 0 < n) (G : NNF (n + m)) : NNF n :=
  ⟨G.nodes.map (truncNNFNode n m hpos), G.root⟩

/-- `truncNNF` preserves vertex count and `edgeSize`. -/
private theorem truncNNF_edgeSize (n m : Nat) (hpos : 0 < n) (G : NNF (n + m)) :
    (truncNNF n m hpos G).size = G.size ∧ (truncNNF n m hpos G).edgeSize = G.edgeSize := by
  have har : (G.nodes.map (truncNNFNode n m hpos)).map NNFNode.arity = G.nodes.map NNFNode.arity := by
    rw [List.map_map]; apply List.map_congr_left
    intro nd _; cases nd <;> rfl
  simp only [truncNNF, NNF.size, NNF.edgeSize, List.length_map, har]; exact ⟨trivial, trivial⟩

/-- Variable membership characterization of `truncVtree`. -/
private theorem mem_truncVtree_vars (n m : Nat) (hpos : 0 < n) (V : Vtree (n + m)) (u : Fin n) :
    u ∈ (truncVtree n m hpos V).vars ↔ ∃ w ∈ V.vars, truncVar n m hpos w = u := by
  induction V with
  | leaf w =>
    simp [truncVtree, Vtree.vars, eq_comm]
  | node l r ihl ihr =>
    simp only [truncVtree, Vtree.vars, Finset.mem_union, ihl, ihr]
    constructor
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · exact ⟨w, Or.inl hw, rfl⟩
      · exact ⟨w, Or.inr hw, rfl⟩
    · rintro ⟨w, hw | hw, rfl⟩
      · exact Or.inl ⟨w, hw, rfl⟩
      · exact Or.inr ⟨w, hw, rfl⟩

/-- `truncVtree` preserves validity when all variables in `V` are `< n`. -/
private theorem truncVtree_isValid (n m : Nat) (hpos : 0 < n) {V : Vtree (n + m)}
    (hV : V.IsValid) (hlt : ∀ w ∈ V.vars, w.val < n) :
    (truncVtree n m hpos V).IsValid := by
  induction V with
  | leaf w => trivial
  | node l r ihl ihr =>
    refine ⟨ihl hV.1 fun w hw => hlt w (by rw [Vtree.vars]; exact Finset.mem_union_left _ hw),
      ihr hV.2.1 fun w hw => hlt w (by rw [Vtree.vars]; exact Finset.mem_union_right _ hw), ?_⟩
    rw [Finset.disjoint_left]
    intro u huL huR
    rcases (mem_truncVtree_vars n m hpos l u).1 huL with ⟨w1, hw1, hE1⟩
    rcases (mem_truncVtree_vars n m hpos r u).1 huR with ⟨w2, hw2, hE2⟩
    have h1 : w1.val < n := hlt w1 (by rw [Vtree.vars]; exact Finset.mem_union_left _ hw1)
    have h2 : w2.val < n := hlt w2 (by rw [Vtree.vars]; exact Finset.mem_union_right _ hw2)
    have hweq : w1 = w2 := by
      have hval : (truncVar n m hpos w1).val = (truncVar n m hpos w2).val :=
        congrArg Fin.val (hE1.trans hE2.symm)
      simp only [truncVar, h1, h2, ↓reduceDIte] at hval
      exact Fin.ext hval
    subst hweq
    exact Finset.disjoint_left.1 hV.2.2 hw1 hw2

/-- `truncVtree` preserves the `Vtree.Subtree` relation. -/
private theorem truncVtree_subtree (n m : Nat) (hpos : 0 < n) {u V : Vtree (n + m)}
    (h : u.Subtree V) : (truncVtree n m hpos u).Subtree (truncVtree n m hpos V) := by
  induction V with
  | leaf _ =>
    rcases h with rfl; exact Vtree.Subtree.refl _
  | node l r ihl ihr =>
    rcases h with rfl | hl | hr
    · exact Vtree.Subtree.refl _
    · exact Or.inr (Or.inl (ihl hl))
    · exact Or.inr (Or.inr (ihr hr))

/-- Variable support characterization of `truncNNF` at any vertex `i`. -/
private theorem mem_truncNNF_varsAt {n m : Nat} (hpos : 0 < n) {G : NNF (n + m)}
    (hwf : WellFormed G) (i : Nat) (u : Fin n) :
    u ∈ varsAt (truncNNF n m hpos G).nodes i ↔
      ∃ w ∈ varsAt G.nodes i, truncVar n m hpos w = u := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hget : (truncNNF n m hpos G).nodes[i]? = (G.nodes[i]?).map (truncNNFNode n m hpos) := by
      simp [truncNNF, List.getElem?_map]
    cases hgi : G.nodes[i]? with
    | none => rw [hgi] at hget; rw [varsAt, hget, varsAt, hgi]; simp
    | some nd =>
      have hlt : ∀ c ∈ nd.children, c < i := hwf.2 i nd hgi
      cases nd with
      | const b =>
        rw [varsAt_const _ (by rw [hget, hgi]; rfl), varsAt_const _ hgi]; simp
      | lit w pos =>
        rw [varsAt_lit _ (by rw [hget, hgi]; rfl), varsAt_lit _ hgi]
        simp [eq_comm]
      | andNode kids =>
        rw [varsAt_andNode (by rw [hget, hgi]; rfl) hlt, varsAt_andNode hgi hlt,
          mem_unionFinsets]
        constructor
        · rintro ⟨c, hc, hwc⟩
          rcases (ih c (hlt c hc)).1 hwc with ⟨w, hw, rfl⟩
          exact ⟨w, (mem_unionFinsets kids _ w).2 ⟨c, hc, hw⟩, rfl⟩
        · rintro ⟨w, hw, rfl⟩
          rcases (mem_unionFinsets kids _ w).1 hw with ⟨c, hc, hwc⟩
          exact ⟨c, hc, (ih c (hlt c hc)).2 ⟨w, hwc, rfl⟩⟩
      | orNode kids =>
        rw [varsAt_orNode (by rw [hget, hgi]; rfl) hlt, varsAt_orNode hgi hlt,
          mem_unionFinsets]
        constructor
        · rintro ⟨c, hc, hwc⟩
          rcases (ih c (hlt c hc)).1 hwc with ⟨w, hw, rfl⟩
          exact ⟨w, (mem_unionFinsets kids _ w).2 ⟨c, hc, hw⟩, rfl⟩
        · rintro ⟨w, hw, rfl⟩
          rcases (mem_unionFinsets kids _ w).1 hw with ⟨c, hc, hwc⟩
          exact ⟨c, hc, (ih c (hlt c hc)).2 ⟨w, hwc, rfl⟩⟩

/-- Exact evaluation correspondence for `truncNNF`. -/
private theorem truncNNF_evalAt {n m : Nat} (hpos : 0 < n) {G : NNF (n + m)}
    (hwf : WellFormed G) (x : Fin n → Bool) (i : Nat) :
    evalAt (truncNNF n m hpos G).nodes x i =
      evalAt G.nodes (fun w => x (truncVar n m hpos w)) i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hget : (truncNNF n m hpos G).nodes[i]? = (G.nodes[i]?).map (truncNNFNode n m hpos) := by
      simp [truncNNF, List.getElem?_map]
    cases hgi : G.nodes[i]? with
    | none => rw [evalAt_none _ _ (by rw [hget, hgi]; rfl), evalAt_none _ _ hgi]
    | some nd =>
      have hlt : ∀ c ∈ nd.children, c < i := hwf.2 i nd hgi
      cases nd with
      | const b =>
        have h1 : (truncNNF n m hpos G).nodes[i]? = some (.const b) := by rw [hget, hgi]; rfl
        rw [evalAt_const _ _ h1, evalAt_const _ _ hgi]
      | lit w pos =>
        have h1 : (truncNNF n m hpos G).nodes[i]? = some (.lit (truncVar n m hpos w) pos) := by
          rw [hget, hgi]; rfl
        rw [evalAt_lit _ _ h1, evalAt_lit _ _ hgi]
      | andNode kids =>
        have h1 : (truncNNF n m hpos G).nodes[i]? = some (.andNode kids) := by rw [hget, hgi]; rfl
        rw [evalAt_andNode h1 hlt, evalAt_andNode hgi hlt, Bool.eq_iff_iff]
        simp only [List.all_eq_true]
        exact ⟨fun h c hc => (ih c (hlt c hc)).symm.trans (h c hc),
          fun h c hc => (ih c (hlt c hc)).trans (h c hc)⟩
      | orNode kids =>
        have h1 : (truncNNF n m hpos G).nodes[i]? = some (.orNode kids) := by rw [hget, hgi]; rfl
        rw [evalAt_orNode h1 hlt, evalAt_orNode hgi hlt, Bool.eq_iff_iff]
        simp only [List.any_eq_true]
        exact ⟨fun ⟨c, hc, hv⟩ => ⟨c, hc, (ih c (hlt c hc)).symm.trans hv⟩,
          fun ⟨c, hc, hv⟩ => ⟨c, hc, (ih c (hlt c hc)).trans hv⟩⟩

/-- `truncNNF` preserves `IsStructDDNNF` and root evaluation on `< n` variables. -/
private theorem truncNNF_isStructDDNNF {n m : Nat} (hpos : 0 < n) {V : Vtree (n + m)}
    {G : NNF (n + m)} (hG : IsStructDDNNF V G) (hVlt : ∀ w ∈ V.vars, w.val < n)
    (hGlt : ∀ i : Nat, ∀ w ∈ varsAt G.nodes i, w.val < n) :
    IsStructDDNNF (truncVtree n m hpos V) (truncNNF n m hpos G) ∧
    ∀ x : Fin n → Bool, evalNNF (truncNNF n m hpos G) x = evalNNF G (liftAssign m x) := by
  have hwf : WellFormed (truncNNF n m hpos G) := by
    refine ⟨by simpa [truncNNF] using hG.1.1.1, fun i nd hi c hc => ?_⟩
    rw [show (truncNNF n m hpos G).nodes[i]? = (G.nodes[i]?).map (truncNNFNode n m hpos) by
      simp [truncNNF, List.getElem?_map]] at hi
    cases hgi : G.nodes[i]? with
    | none => rw [hgi] at hi; cases hi
    | some nd0 =>
      rw [hgi, Option.map_some, Option.some.injEq] at hi; subst hi
      have hch : nd0.children = (truncNNFNode n m hpos nd0).children := by cases nd0 <;> rfl
      exact hG.1.1.2 i nd0 hgi c (hch ▸ hc)
  have hbin : BinaryAndNNF (truncNNF n m hpos G) := by
    intro i ks hi
    rw [show (truncNNF n m hpos G).nodes[i]? = (G.nodes[i]?).map (truncNNFNode n m hpos) by
      simp [truncNNF, List.getElem?_map]] at hi
    cases hgi : G.nodes[i]? with
    | none => rw [hgi] at hi; cases hi
    | some nd0 =>
      rw [hgi, Option.map_some, Option.some.injEq] at hi
      cases nd0 <;> simp [truncNNFNode] at hi
      exact hG.2.1 i ks (hi ▸ hgi)
  have hresp : RespectsVtree (truncVtree n m hpos V) (truncNNF n m hpos G) := by
    refine ⟨truncVtree_isValid n m hpos hG.2.2.1 hVlt, fun i u pos hi => ?_, fun i l r hi => ?_⟩
    · rw [show (truncNNF n m hpos G).nodes[i]? = (G.nodes[i]?).map (truncNNFNode n m hpos) by
        simp [truncNNF, List.getElem?_map]] at hi
      cases hgi : G.nodes[i]? with
      | none => rw [hgi] at hi; cases hi
      | some nd0 =>
        rw [hgi, Option.map_some, Option.some.injEq] at hi
        cases nd0 with
        | lit w pos0 =>
          simp [truncNNFNode] at hi; rcases hi with ⟨rfl, rfl⟩
          exact (mem_truncVtree_vars n m hpos V _).2 ⟨w, hG.2.2.2.1 i w pos0 hgi, rfl⟩
        | const _ | andNode _ | orNode _ => simp [truncNNFNode] at hi
    · rw [show (truncNNF n m hpos G).nodes[i]? = (G.nodes[i]?).map (truncNNFNode n m hpos) by
        simp [truncNNF, List.getElem?_map]] at hi
      cases hgi : G.nodes[i]? with
      | none => rw [hgi] at hi; cases hi
      | some nd0 =>
        rw [hgi, Option.map_some, Option.some.injEq] at hi
        cases nd0 with
        | andNode ks =>
          simp [truncNNFNode] at hi; rcases hi with rfl
          rcases hG.2.2.2.2 i l r hgi with ⟨vL, vR, hsub, hlr | hlr⟩
          · refine ⟨truncVtree n m hpos vL, truncVtree n m hpos vR,
              truncVtree_subtree n m hpos hsub, Or.inl ⟨fun u hu => ?_, fun u hu => ?_⟩⟩
            · rcases (mem_truncNNF_varsAt hpos hG.1.1 l u).1 hu with ⟨w, hw, rfl⟩
              exact (mem_truncVtree_vars n m hpos vL _).2 ⟨w, hlr.1 hw, rfl⟩
            · rcases (mem_truncNNF_varsAt hpos hG.1.1 r u).1 hu with ⟨w, hw, rfl⟩
              exact (mem_truncVtree_vars n m hpos vR _).2 ⟨w, hlr.2 hw, rfl⟩
          · refine ⟨truncVtree n m hpos vL, truncVtree n m hpos vR,
              truncVtree_subtree n m hpos hsub, Or.inr ⟨fun u hu => ?_, fun u hu => ?_⟩⟩
            · rcases (mem_truncNNF_varsAt hpos hG.1.1 l u).1 hu with ⟨w, hw, rfl⟩
              exact (mem_truncVtree_vars n m hpos vR _).2 ⟨w, hlr.1 hw, rfl⟩
            · rcases (mem_truncNNF_varsAt hpos hG.1.1 r u).1 hu with ⟨w, hw, rfl⟩
              exact (mem_truncVtree_vars n m hpos vL _).2 ⟨w, hlr.2 hw, rfl⟩
        | const _ | lit _ _ | orNode _ => simp [truncNNFNode] at hi
  have hdet : IsDeterministic (truncNNF n m hpos G) := by
    intro i kids hi p q hpq x ⟨hp, hq⟩
    rw [show (truncNNF n m hpos G).nodes[i]? = (G.nodes[i]?).map (truncNNFNode n m hpos) by
      simp [truncNNF, List.getElem?_map]] at hi
    cases hgi : G.nodes[i]? with
    | none => rw [hgi] at hi; cases hi
    | some nd0 =>
      rw [hgi, Option.map_some, Option.some.injEq] at hi
      cases nd0 with
      | orNode ks =>
        simp [truncNNFNode] at hi; rcases hi with rfl
        rw [truncNNF_evalAt hpos hG.1.1 x] at hp hq
        exact hG.1.2.2 i ks hgi p q hpq (fun w => x (truncVar n m hpos w)) ⟨hp, hq⟩
      | const _ | lit _ _ | andNode _ => simp [truncNNFNode] at hi
  refine ⟨⟨⟨hwf, isDecomposable_of_respectsVtree hbin hresp, hdet⟩, hbin, hresp⟩, fun x => ?_⟩
  change evalAt (truncNNF n m hpos G).nodes x G.root = evalAt G.nodes (liftAssign m x) G.root
  rw [truncNNF_evalAt hpos hG.1.1]
  apply evalAt_eq_of_agree_on_varsAt
  intro w hw
  have hwlt : w.val < n := hGlt G.root w hw
  simp [truncVar, liftAssign, hwlt]

/-- Compiles any valid `SDDAuxRep n` (`n > 0`) into a complementary structured `d-DNNF` pair
`(D, ¬D)` of quadratic `edgeSize` `≤ 10 * (r.sdd.size + n + 1)^2`. -/
private theorem sddAux_to_compStruct_pos {n : Nat} (hpos : 0 < n) (r : SDDAuxRep n)
    (hm : r.aux ≤ n) (V : Vtree (n + r.aux)) (hresp : IsSDDRespecting V r.sdd)
    (hind : ∀ y₁ y₂ : Fin (n + r.aux) → Bool,
      (∀ i : Fin n,
        y₁ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n r.aux)⟩ =
        y₂ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n r.aux)⟩) →
      evalSDD r.sdd y₁ = evalSDD r.sdd y₂) :
    ∃ r' : CompStructDDNNFRep n,
      (∃ T : Vtree n, r'.vtree = some T ∧ IsStructDDNNF T r'.pos ∧ IsStructDDNNF T r'.neg ∧
        ∀ x : Fin n → Bool, evalNNF r'.neg x = !evalNNF r'.pos x) ∧
      (∀ x : Fin n → Bool, evalNNF r'.pos x = evalSDD r.sdd (liftAssign r.aux x)) ∧
      r'.pos.edgeSize + r'.neg.edgeSize ≤ 10 * (r.sdd.size + n + 1) ^ 2 := by
  let hns := sddNot_spec hresp
  rcases sddToDDNNF_isStructDDNNF hresp with ⟨hG0, hG0Sz, _, hG0Ev⟩
  rcases sddToDDNNF_isStructDDNNF hns.1 with ⟨hGb0, hGb0Sz, _, hGb0Ev⟩
  let G1 := elimAuxNNF n r.aux (sddToDDNNF r.sdd)
  let Gb1 := elimAuxNNF n r.aux (sddToDDNNF (sddNot r.sdd))
  have hG1Spec := elimAuxNNF_isStructDDNNF hG0 fun y₁ y₂ hEq => by
    rw [hG0Ev y₁, hG0Ev y₂]; exact hind y₁ y₂ hEq
  have hGb1Spec := elimAuxNNF_isStructDDNNF hGb0 fun y₁ y₂ hEq => by
    rw [hGb0Ev y₁, hGb0Ev y₂, hns.2.2 y₁, hns.2.2 y₂, hind y₁ y₂ hEq]
  let G2 := simpleStructDDNNF G1
  let Gb2 := simpleStructDDNNF Gb1
  rcases simpleStructDDNNF_spec hG1Spec.1 with ⟨hG2St, hG2Si, hG2Sz, hG2Ed, hG2Ev, hG2Vars⟩
  rcases simpleStructDDNNF_spec hGb1Spec.1 with ⟨hGb2St, hGb2Si, hGb2Sz, hGb2Ed, hGb2Ev, hGb2Vars⟩
  have hG2comp : ∀ y, evalNNF Gb2 y = !evalNNF G2 y := fun y => by
    rw [hGb2Ev y, hGb1Spec.2.1 y, hGb0Ev y, hns.2.2 y, ← hG0Ev y, ← hG1Spec.2.1 y, ← hG2Ev y]
  have hszBnd : G2.edgeSize + Gb2.edgeSize ≤ 10 * (r.sdd.size + n + 1) ^ 2 := by
    have h1 : G1.size ≤ r.sdd.size := by rw [(elimAuxNNF_edgeSize n r.aux _).1]; exact hG0Sz
    have h2 : Gb1.size ≤ 2 * r.sdd.size := by
      rw [(elimAuxNNF_edgeSize n r.aux _).1]; exact le_trans hGb0Sz (by rw [hns.2.1])
    have hG2B : G2.edgeSize ≤ (r.sdd.size + 1) ^ 2 :=
      le_trans hG2Ed (by nlinarith)
    have hGb2B : Gb2.edgeSize ≤ (2 * r.sdd.size + 1) ^ 2 :=
      le_trans hGb2Ed (by nlinarith)
    have hp1 : r.sdd.size + 1 ≤ r.sdd.size + n + 1 := by omega
    have hp2 : 2 * r.sdd.size + 1 ≤ 2 * (r.sdd.size + n + 1) := by omega
    calc G2.edgeSize + Gb2.edgeSize
        ≤ (r.sdd.size + 1) ^ 2 + (2 * r.sdd.size + 1) ^ 2 := add_le_add hG2B hGb2B
      _ ≤ (r.sdd.size + n + 1) ^ 2 + (2 * (r.sdd.size + n + 1)) ^ 2 :=
          add_le_add (Nat.pow_le_pow_left hp1 2) (Nat.pow_le_pow_left hp2 2)
      _ = 5 * (r.sdd.size + n + 1) ^ 2 := by ring
      _ ≤ 10 * (r.sdd.size + n + 1) ^ 2 := by nlinarith [Nat.pow_pos (by omega : 0 < r.sdd.size + n + 1) (n := 2)]
  have hconstCase : ∀ b : Bool, (∀ y, evalNNF G2 y = b) →
      ∃ r' : CompStructDDNNFRep n,
        (∃ T : Vtree n, r'.vtree = some T ∧ IsStructDDNNF T r'.pos ∧ IsStructDDNNF T r'.neg ∧
          ∀ x : Fin n → Bool, evalNNF r'.neg x = !evalNNF r'.pos x) ∧
        (∀ x : Fin n → Bool, evalNNF r'.pos x = evalSDD r.sdd (liftAssign r.aux x)) ∧
        r'.pos.edgeSize + r'.neg.edgeSize ≤ 10 * (r.sdd.size + n + 1) ^ 2 := fun b hEqB => by
    let T0 := rightLinearVtree (Equiv.refl (Fin n)) hpos
    have hT0 : T0.IsValid := rightLinearVtreeFrom_isValid (Equiv.refl (Fin n)) 0 hpos
    let mkC : Bool → NNF n := fun c => ⟨[.const c], 0⟩
    have hmkC : ∀ c : Bool, IsStructDDNNF T0 (mkC c) := fun c =>
      ⟨⟨⟨Nat.zero_lt_one, fun i nd hi ch hc => by cases i <;> simp [mkC] at hi; subst hi; cases hc⟩,
        fun i ks hi => by cases i <;> simp [mkC] at hi,
        fun i ks hi => by cases i <;> simp [mkC] at hi⟩,
       fun i ks hi => by cases i <;> simp [mkC] at hi,
       ⟨hT0, fun i w pos hi => by cases i <;> simp [mkC] at hi,
        fun i l r hi => by cases i <;> simp [mkC] at hi⟩⟩
    refine ⟨⟨some T0, mkC b, mkC (!b)⟩, ⟨T0, rfl, hmkC b, hmkC (!b), fun x => by
      simp only [evalNNF, mkC]; rw [evalAt_const _ _ rfl, evalAt_const _ _ rfl]⟩, fun x => ?_, ?_⟩
    · simp only [evalNNF, mkC]; rw [evalAt_const _ _ rfl]
      rw [← hEqB (liftAssign r.aux x), hG2Ev, hG1Spec.2.1, hG0Ev]
    · simp [mkC, NNF.edgeSize, NNFNode.arity]
      have : 1 ≤ (r.sdd.size + n + 1) ^ 2 := Nat.pow_pos (by omega)
      omega
  by_cases hC1 : ∃ b : Bool, G2 = ⟨[.const b], 0⟩
  · rcases hC1 with ⟨b, hb⟩
    exact hconstCase b fun y => by rw [hb, evalNNF, evalAt_const _ _ rfl]
  · by_cases hC2 : ∃ b : Bool, Gb2 = ⟨[.const b], 0⟩
    · rcases hC2 with ⟨b, hb⟩
      exact hconstCase (!b) fun y => by
        rw [← Bool.not_not (evalNNF G2 y), ← hG2comp y, hb, evalNNF, evalAt_const _ _ rfl]
    · rcases isSimpleNNF_props hG2Si hC1 with ⟨_, hRe2, hNe2, _⟩
      rcases isSimpleNNF_props hGb2Si hC2 with ⟨_, hReb2, hNeb2, _⟩
      let Sorig : Finset (Fin (n + r.aux)) := Finset.univ.filter (fun w => w.val < n)
      have hreachVars : ∀ {G : NNF (n + r.aux)}, WellFormed G → ∀ s j : Nat,
          s < G.nodes.length → j ∈ nnfReachableFrom G.nodes s → varsAt G.nodes j ⊆ varsAt G.nodes s := by
        intro G hwf s j hs hj
        induction s using Nat.strong_induction_on with
        | h s ih =>
          rw [nnfReachableFrom] at hj
          cases hgs : G.nodes[s]? with
          | none => rw [hgs] at hj; simp only [List.mem_singleton] at hj; subst hj; exact Finset.Subset.refl _
          | some nd =>
            have hstep : j = s ∨ ∃ c ∈ nd.children, c < s ∧ j ∈ nnfReachableFrom G.nodes c := by
              cases nd <;> rw [hgs] at hj <;>
                simp only [List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at hj
              · exact Or.inl hj
              · exact Or.inl hj
              · rcases hj with rfl | ⟨c, hc, hjc⟩; exact Or.inl rfl
                split_ifs at hjc with hcs; exact Or.inr ⟨c, hc, hcs, hjc⟩; cases hjc
              · rcases hj with rfl | ⟨c, hc, hjc⟩; exact Or.inl rfl
                split_ifs at hjc with hcs; exact Or.inr ⟨c, hc, hcs, hjc⟩; cases hjc
            rcases hstep with rfl | ⟨c, hc, hcs, hjc⟩
            · exact Finset.Subset.refl _
            · exact (ih c hcs (lt_trans hcs hs) hjc).trans (varsAt_child_subset hwf hgs hc)
      have hG2lt : ∀ i : Nat, ∀ w ∈ varsAt G2.nodes i, w.val < n := fun i w hw => by
        by_cases hi : i < G2.nodes.length
        · have hsub := hreachVars hG2St.1.1 G2.root i hG2St.1.1.1 (hRe2 i hi)
          exact hG1Spec.2.2 G1.root w (hG2Vars (hsub hw))
        · exfalso
          have hnone : G2.nodes[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hi)
          rw [varsAt, hnone] at hw; cases hw
      have hGb2lt : ∀ i : Nat, ∀ w ∈ varsAt Gb2.nodes i, w.val < n := fun i w hw => by
        by_cases hi : i < Gb2.nodes.length
        · have hsub := hreachVars hGb2St.1.1 Gb2.root i hGb2St.1.1.1 (hReb2 i hi)
          exact hGb1Spec.2.2 Gb1.root w (hGb2Vars (hsub hw))
        · exfalso
          have hnone : Gb2.nodes[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hi)
          rw [varsAt, hnone] at hw; cases hw
      have hnonemptyInter : ¬Disjoint Sorig V.vars := by
        intro hdisj
        rcases hNe2 G2.root hG2St.1.1.1 with ⟨w0, hw0⟩
        have hw0S : w0 ∈ Sorig := Finset.mem_filter.2 ⟨Finset.mem_univ _, hG2lt G2.root w0 hw0⟩
        have hw0V : w0 ∈ V.vars := varsAt_subset_vtree_of_respects hG2St.1.1 hG2St.2.1 hG2St.2.2 G2.root hw0
        exact Finset.disjoint_left.1 hdisj hw0S hw0V
      cases hresV : restrictVtree Sorig V with
      | none =>
        exact absurd ((restrictVtree_eq_none_iff Sorig V).1 hresV) hnonemptyInter
      | some V0 =>
        have hV0 := restrictVtree_isValid_and_vars Sorig V hresp.1 hresV
        have hV0lt : ∀ w ∈ V0.vars, w.val < n := fun w hw => by
          rw [hV0.2] at hw; exact (Finset.mem_filter.1 (Finset.mem_inter.1 hw).1).2
        have hG2V0 := isStructDDNNF_restrictVtree hG2St hresV
          (fun i w hw => Finset.mem_filter.2 ⟨Finset.mem_univ _, hG2lt i w hw⟩)
          fun i l r hi => by
            have hiLt : i < G2.nodes.length := by
              by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hi; cases hi
            have hch := hG2St.1.1.2 i _ hi
            exact ⟨hNe2 l (lt_trans (hch l (List.mem_cons_self ..)) hiLt),
              hNe2 r (lt_trans (hch r (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hiLt)⟩
        have hGb2V0 := isStructDDNNF_restrictVtree hGb2St hresV
          (fun i w hw => Finset.mem_filter.2 ⟨Finset.mem_univ _, hGb2lt i w hw⟩)
          fun i l r hi => by
            have hiLt : i < Gb2.nodes.length := by
              by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hi; cases hi
            have hch := hGb2St.1.1.2 i _ hi
            exact ⟨hNeb2 l (lt_trans (hch l (List.mem_cons_self ..)) hiLt),
              hNeb2 r (lt_trans (hch r (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hiLt)⟩
        have hT2 := truncNNF_isStructDDNNF hpos hG2V0 hV0lt hG2lt
        have hTb2 := truncNNF_isStructDDNNF hpos hGb2V0 hV0lt hGb2lt
        refine ⟨⟨some (truncVtree n r.aux hpos V0), truncNNF n r.aux hpos G2, truncNNF n r.aux hpos Gb2⟩,
          ⟨truncVtree n r.aux hpos V0, rfl, hT2.1, hTb2.1, fun x => ?_⟩, fun x => ?_, ?_⟩
        · rw [hTb2.2 x, hT2.2 x, hG2comp (liftAssign r.aux x)]
        · rw [hT2.2 x, hG2Ev, hG1Spec.2.1, hG0Ev]
        · rw [(truncNNF_edgeSize n r.aux hpos G2).2, (truncNNF_edgeSize n r.aux hpos Gb2).2]
          exact hszBnd

/-- **Reverse Simulation (`compStructDDNNF ≤_s SDD_{+aux}`):** every `SDD` with `aux ≤ n`
auxiliary variables whose evaluation ignores auxiliary inputs compiles into a complementary pair of
structured `d-DNNF`s wrt a single valid vtree `T` of quadratic size `≤ 10 * (|S| + n + 1)^2`. -/
theorem compStructDDNNF_le_sddAux : AtLeastAsSuccinct compStructDDNNFLang sddAuxLang := by
  refine ⟨10, 2, fun n r hr => ?_⟩
  by_cases hn : n = 0
  · subst hn
    simp only [sddAuxLang, ↓reduceIte] at hr
    rcases hr with ⟨_, b, hsdd⟩
    let pos0 : NNF 0 := ⟨[.const b], 0⟩
    let neg0 : NNF 0 := ⟨[.const (!b)], 0⟩
    refine ⟨⟨none, pos0, neg0⟩, ?_, fun x => ?_, ?_⟩
    · simp only [compStructDDNNFLang, ↓reduceIte]; exact ⟨b, rfl, rfl⟩
    · simp only [compStructDDNNFLang, evalNNF, sddAuxLang, evalSDD, pos0, hsdd]
      rw [evalAt_const _ _ rfl, evalSDDAt_const _ _ rfl]
    · simp [compStructDDNNFLang, sddAuxLang, pos0, neg0, hsdd, NNF.edgeSize, NNFNode.arity,
        SDD.size, SDD.nodeCount, SDD.decompSize, SDDNode.decompSize]
  · simp only [sddAuxLang, hn, ↓reduceIte] at hr
    rcases hr with ⟨hm, V, _, hresp, hind⟩
    rcases sddAux_to_compStruct_pos (Nat.pos_of_ne_zero hn) r hm V hresp hind with
      ⟨r', hv, hev, hsz⟩
    refine ⟨r', ?_, hev, hsz⟩
    simp only [compStructDDNNFLang, hn, ↓reduceIte]; exact hv

/-- **Main Equivalence (`Bollig–Farenholtz Theorem 1`):** complementary structured `d-DNNF` pairs
and auxiliary-variable `SDD`s are polynomially equivalent (`compStructDDNNF ≡_s SDD_{+aux}`). -/
theorem compStructDDNNF_equiv_sddAux : SuccinctnessEquiv compStructDDNNFLang sddAuxLang :=
  ⟨compStructDDNNF_le_sddAux, sddAux_le_compStructDDNNF⟩

/-! ## Section 3: Fixed-Vtree Separation (`Prop 4`), Compilation Atlas, & Errata Capstone -/

/-- **Fixed-Vtree Separation (`Bollig–Farenholtz §3 Proposition 4`):** on the split vtree
`hwbSplitVtree k`, hidden weighted bit (`HWB_{10k}`) and its complement both admit `O(n^3)`
structured `d-DNNF`s, whereas every `SDD` respecting `hwbSplitVtree k` requires size `≥ 2^(2k)`. -/
theorem bf21_prop4_fixed_vtree_separation (k : Nat) (hk : 1 ≤ k) :
    let T := hwbSplitVtree k hk
    (∃ Ghwb : NNF (10 * k), IsStructDDNNF T Ghwb ∧
      (∀ x : Fin (10 * k) → Bool, evalNNF Ghwb x = hwb (10 * k) x) ∧
      Ghwb.edgeSize ≤ 7 * (10 * k) ^ 3) ∧
    (∃ Gnot : NNF (10 * k), IsStructDDNNF T Gnot ∧
      (∀ x : Fin (10 * k) → Bool, evalNNF Gnot x = !hwb (10 * k) x) ∧
      Gnot.edgeSize ≤ 7 * (10 * k) ^ 3) ∧
    (∀ G : SDD (10 * k), IsSDDRespecting T G →
      ((∀ x, evalSDD G x = hwb (10 * k) x) ∨ (∀ x, evalSDD G x = !hwb (10 * k) x)) →
      2 ^ (2 * k) ≤ G.size ∧ 2 ^ (10 * k / 5 - 1) ≤ G.size) := by
  rcases bf21_prop4_fixed_vtree_hwb_and_not_hwb k hk with ⟨⟨G1, hG1⟩, ⟨G2, hG2⟩, hLB⟩
  exact ⟨⟨G1, hG1.1, hG1.2.1, hG1.2.2.2⟩, ⟨G2, hG2.1, hG2.2.1, hG2.2.2.2⟩, hLB⟩

/-- **Unified `BF21` Compilation Atlas:** integrates structured `d-DNNF`, complementary structured
`d-DNNF`, auxiliary-variable `SDD`, canonical `SDD_c`, and `OBDD` in the `DM02` succinctness order. -/
theorem bf21_compilation_atlas_summary :
    AtLeastAsSuccinct ddnnfLang structDDNNFLang ∧
    AtLeastAsSuccinct structDDNNFLang compStructDDNNFLang ∧
    AtLeastAsSuccinct structDDNNFLang sddLang ∧
    SuccinctnessEquiv compStructDDNNFLang sddAuxLang ∧
    AtLeastAsSuccinct sddAuxLang sddLang ∧
    AtLeastAsSuccinct sddLang sddcLang ∧
    StrictlyMoreSuccinct sddcLang obddLang ∧
    StrictlyMoreSuccinct sddLang obddLang :=
  ⟨ddnnf_le_structDDNNF, structDDNNF_le_compStructDDNNF, structDDNNF_le_sdd,
   compStructDDNNF_equiv_sddAux, sddAux_le_sdd, sdd_le_sddc,
   bova16_sddc_strictly_more_succinct_obdd, bova16_sdd_strictly_more_succinct_obdd⟩

/-- **Errata, Refutation Witnesses, and Simulation Core Capstone:** bundles all verified `BF21`
errata counterexamples (`[BF21-BUG-A]`, `[BF21-E1]`, `[BF21-BUG-B]`) together with the direct
`Fact 2`, `Lemma 1`, `Lemma 2 / Corollary 1`, and `Theorem 1` statements. -/
theorem bf21_errata_and_simulation_capstone :
    (let T : Vtree 4 := .node (.node (.leaf 0) (.node (.leaf 1) (.leaf 2))) (.leaf 3)
     let v : Vtree 4 := .node (.leaf 1) (.leaf 2)
     let D : NNF 4 :=
       ⟨[.lit 3 false, .lit 1 false, .lit 1 true, .orNode [1, 2], .andNode [0, 3],
         .lit 3 true, .andNode [5, 1], .orNode [4, 6]], 7⟩
     let Dbar : NNF 4 := ⟨[.lit 1 true, .lit 3 true, .andNode [0, 1]], 2⟩
     let p : Fin 4 → Bool := fun i => decide (i = 3)
     let y : Fin 4 → Bool := fun i => decide (i = 1)
     IsStructDDNNF T D ∧ IsSmooth D ∧ AllReachableNNF D ∧ IsSimpleNNF D ∧
     IsStructDDNNF T Dbar ∧ IsSmooth Dbar ∧ AllReachableNNF Dbar ∧ IsSimpleNNF Dbar ∧
     (∀ x : Fin 4 → Bool, evalNNF Dbar x = !evalNNF D x) ∧
     ¬IsVtreeCompleteSmooth T D ∧ ¬IsVtreeCompleteSmooth T Dbar ∧
     frontierNodes T Dbar v p = [] ∧
     evalNNF Dbar (BF21StructuredDDNNFAndSimpleSmoothCore.spliceAssign v.vars y p) = true) ∧
    (let T : Vtree 2 := .node (.leaf 0) (.leaf 1)
     let D : NNF 2 := ⟨[.lit 0 true, .lit 1 false, .lit 1 true, .orNode [1, 2], .andNode [0, 3]], 4⟩
     let Dcollapsed : NNF 2 := ⟨[.lit 0 true], 0⟩
     let p : Fin 2 → Bool := fun _ => true
     IsVtreeCompleteSmooth T D ∧ NoNestedOrNNF D ∧
     (∀ x : Fin 2 → Bool, evalNNF Dcollapsed x = evalNNF D x) ∧
     frontierNodes T D T p = [D.root] ∧
     ¬IsVtreeCompleteSmooth T Dcollapsed ∧ frontierNodes T Dcollapsed T p = []) ∧
    (∀ (k : Nat) (hk : 1 ≤ k),
      let Gbug := buildHWBDDNNF k hk true false
      IsStructDDNNF (hwbSplitVtree k hk) Gbug ∧
      (∀ x : Fin (10 * k) → Bool, 0 < hammingWeight x → evalNNF Gbug x = !hwb (10 * k) x) ∧
      evalNNF Gbug (fun _ => false) = false ∧
      !hwb (10 * k) (fun _ => false) = true) ∧
    (∀ f : (Fin 2 → Bool) → Bool,
      ∃ S : SDD 2, IsSDDRespecting (.node (.leaf 0) (.leaf 1)) S ∧
        S.nodeCount ≤ 5 ∧ S.size ≤ 7 ∧ ∀ x : Fin 2 → Bool, evalSDD S x = f x) ∧
    (∀ {n : Nat} {T : Vtree n} {D Dbar : NNF n},
      IsStructDDNNF T D → IsStructDDNNF T Dbar →
      (∀ x : Fin n → Bool, evalNNF Dbar x = !evalNNF D x) →
      ∃ S : SDD (n + vtreeAuxCount T),
        IsSDDRespecting (augmentVtree T) S ∧
        vtreeAuxCount T ≤ n - 2 ∧
        (∀ x : Fin (n + vtreeAuxCount T) → Bool, evalSDD S x = evalNNF D (projAssign x)) ∧
        S.size ≤ 5184 * n ^ 2 * (D.size + Dbar.size + 1) ^ 4 ∧
        S.size ≤ 5184 * (D.size + Dbar.size + n + 1) ^ 6) :=
  ⟨bf21_bugA_incomplete_smooth_refutation, bf21_e1_tautology_collapse_counterexample,
   bf21_bugB_complement_missing_zero_weight_refutation, bf21_fact2_two_var_sdd,
   fun hD hDb hcomp => bf21_theorem1_general_poly hD hDb hcomp⟩

end PNP.BF21StructuredDDNNFAtlas
