/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Kucera23BCTAndMVSDNNFCore
import PNP.Kucera23BCTToSDNNFTheorem
import PNP.Kucera23SDNNFToBCTTheorem
import PNP.Kucera23TreewidthBCGCompilationTheorem

/-!
# Kučera (CP 2023) Binary Constraint Trees and Structured Decomposability Atlas

This module integrates the complete formalization of Petr Kučera, *"Binary Constraint Trees and
Structured Decomposability"* (*29th International Conference on Principles and Practice of
Constraint Programming (CP 2023)*, LIPIcs Vol. 280, Art. 22, pp. 22:1–22:19,
`https://doi.org/10.4230/LIPIcs.CP.2023.22`), providing:

1. **Boolean (`d = 2`) Bridge into `DM02` and `BF21`:**
   - Lossless translations `mvToDM02` and `dm02ToMV` preserving vertex count, edge size,
     topological well-formedness, variable support, evaluation, smoothness, binary conjunctions,
     v-tree respect, and determinism (`mvToDM02_isStructDDNNF_of_det`).
   - Direct Boolean specializations `theorem9_bool_dm02_bridge` and `theorem14_bool_dm02_bridge`,
     plus the 1-certificate bridge `mvIsMinimalCert_iff_bf21_cert1`.
2. **Machine-Checked Paper Examples and Boundary Witnesses:**
   - `Example 2` (negated alldifferent on 3 ternary variables), `Example 3`/`Example 10`
     (`max(x₁, x₂) < x₃`), and `Example 25` (Figure 5, 5-variable BCG of treewidth `2`).
   - Mixed dead/live branch smoothness failure under unfiltered compilation versus smooth
     dead-branch-filtered `compileBCT`.
   - Non-deterministic smooth SDNNF `(x₀ = 0 ∧ x₁ = 0) ∨ (x₀ = 0 ∧ x₁ = 0)` having `1` model
     but `2` distinct minimal certificates and `2` distinct `sdnnfToBCT` solutions.
   - Unreachable `∧`-gate leak blocked by reachability restriction on `Λ(t)`.
   - Disconnected `2 * K₂` (`tw = 1, d = 3`) showing `edgeRelCard = 81 > 27 = 3^(2*1+1)` across
     empty-intersection bags versus per-component `Theorem 23`.
   - Section 6 determinism loss under variable forgetting (`compileBCT` deterministic, forgotten
     `forgetVarsMVNNF` non-deterministic).
3. **Unified Atlas Package:**
   - `Kucera23BCTStructuredDecompPackage` and `kucera23_bct_structured_decomp_atlas`.
-/

set_option autoImplicit false

namespace PNP.Kucera23BCTStructuredDecompAtlas

open PNP.DM02KnowledgeCompilationMapCore
open PNP.XCD12SDDCanonicityAndApplyCore
open PNP.BF21StructuredDDNNFAndSimpleSmoothCore
open PNP.Colnet24TopDownDecisionDNNFCore
open PNP.Kucera23BCTAndMVSDNNFCore
open PNP.Kucera23BCTToSDNNFTheorem
open PNP.Kucera23SDNNFToBCTTheorem
open PNP.Kucera23TreewidthBCGCompilationTheorem

/-! ## Section 1: Boolean (`d = 2`) Bridge into `DM02` and `BF21` -/

private theorem list_all_congr {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ a ∈ l, p a = q a) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a _ ih =>
    simp only [List.all_cons, h a (List.mem_cons_self ..), ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

private theorem list_any_congr {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ a ∈ l, p a = q a) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a _ ih =>
    simp only [List.any_cons, h a (List.mem_cons_self ..), ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

private theorem getElem?_map_eq_some {α β : Type} {l : List α} {f : α → β} {i : Nat} {y : β}
    (h : (l.map f)[i]? = some y) : ∃ x, l[i]? = some x ∧ f x = y := by
  rw [List.getElem?_map] at h; cases hx : l[i]? with
  | none => simp [hx] at h
  | some x => simp only [hx, Option.map_some, Option.some.injEq] at h; exact ⟨x, rfl, h⟩

/-- A multivalued `MVNNF` is Boolean-valued when every literal value lies in `{0, 1}`. -/
def mvIsBoolValued {n : Nat} (G : MVNNF n) : Prop :=
  ∀ i : Nat, ∀ v : Fin n, ∀ a : Nat, G.nodes[i]? = some (.lit v a) → a < 2

/-- Embeds a Boolean assignment `Fin n → Bool` into `{0, 1} ⊆ Nat`. -/
def boolAssignToNat {n : Nat} (x : Fin n → Bool) : Fin n → Nat := fun v => if x v then 1 else 0

/-- Projects a finite-domain assignment back to `Bool`. -/
def natAssignToBool {n : Nat} (τ : Fin n → Nat) : Fin n → Bool := fun v => τ v != 0

/-- Translates an `MVNNFNode` to a Boolean `DM02.NNFNode`. -/
def mvNodeToDM02 {n : Nat} : MVNNFNode n → NNFNode n
  | .const b => .const b | .lit v a => .lit v (a != 0)
  | .andNode ks => .andNode ks | .orNode ks => .orNode ks

/-- Translates a Boolean `DM02.NNFNode` to a `{0, 1}`-valued `MVNNFNode`. -/
def dm02NodeToMV {n : Nat} : NNFNode n → MVNNFNode n
  | .const b => .const b | .lit v p => .lit v (if p then 1 else 0)
  | .andNode ks => .andNode ks | .orNode ks => .orNode ks

/-- Translates an `MVNNF` DAG to a Boolean `DM02.NNF` DAG. -/
def mvToDM02 {n : Nat} (G : MVNNF n) : NNF n := ⟨G.nodes.map mvNodeToDM02, G.root⟩

/-- Translates a Boolean `DM02.NNF` DAG to a `{0, 1}`-valued `MVNNF` DAG. -/
def dm02ToMV {n : Nat} (G : NNF n) : MVNNF n := ⟨G.nodes.map dm02NodeToMV, G.root⟩

/-- `mvToDM02` preserves vertex count identically. -/
theorem mvToDM02_size {n : Nat} (G : MVNNF n) : (mvToDM02 G).size = G.size := by
  simp [mvToDM02, MVNNF.size, NNF.size]

/-- `mvToDM02` preserves total edge size identically. -/
theorem mvToDM02_edgeSize {n : Nat} (G : MVNNF n) : (mvToDM02 G).edgeSize = G.edgeSize := by
  have har : ∀ nd : MVNNFNode n, (mvNodeToDM02 nd).arity = nd.arity := fun nd => by cases nd <;> rfl
  have hm : (G.nodes.map mvNodeToDM02).map NNFNode.arity = G.nodes.map MVNNFNode.arity := by
    simp only [List.map_map]; exact List.map_congr_left fun x _ => har x
  simp [mvToDM02, MVNNF.edgeSize, MVNNF.size, MVNNF.numEdges, NNF.edgeSize, hm]

/-- `mvToDM02` preserves topological well-formedness. -/
theorem mvToDM02_wellFormed {n : Nat} {G : MVNNF n} (hwf : MVWellFormed G) :
    WellFormed (mvToDM02 G) := by
  refine ⟨by simpa [mvToDM02] using hwf.1, fun i nd hnd c hc => ?_⟩
  rcases getElem?_map_eq_some hnd with ⟨orig, horig, rfl⟩
  have hch : (mvNodeToDM02 orig).children = orig.children := by cases orig <;> rfl
  rw [hch] at hc; exact hwf.2 i orig horig c hc

/-- `mvToDM02` preserves vertex variable support identically. -/
theorem mvToDM02_varsAt {n : Nat} (nodes : List (MVNNFNode n)) (i : Nat) :
    varsAt (nodes.map mvNodeToDM02) i = mvVarsAt nodes i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [varsAt, mvVarsAt, List.getElem?_map]; cases hnd : nodes[i]? with
    | none => rfl
    | some nd =>
      cases nd with
      | const _ | lit _ _ => rfl
      | andNode _ => exact unionFinsets_congr fun c _ => by by_cases hci : c < i <;> simp [hci, ih]
      | orNode _ => exact unionFinsets_congr fun c _ => by by_cases hci : c < i <;> simp [hci, ih]

/-- `mvToDM02` preserves Boolean evaluation on `{0, 1}`-valued `MVNNF` DAGs. -/
theorem mvToDM02_evalAt {n : Nat} {G : MVNNF n} (hbool : mvIsBoolValued G) (x : Fin n → Bool)
    (i : Nat) : evalAt (mvToDM02 G).nodes x i = mvEvalAt G.nodes (boolAssignToNat x) i := by
  change evalAt (G.nodes.map mvNodeToDM02) x i = mvEvalAt G.nodes (boolAssignToNat x) i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [evalAt, mvEvalAt, List.getElem?_map]; cases hnd : G.nodes[i]? with
    | none => rfl
    | some nd =>
      cases nd with
      | const _ => rfl
      | lit v a =>
        have ha : a < 2 := hbool i v a hnd
        simp only [Option.map_some, mvNodeToDM02, boolAssignToNat]
        rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;>
          (by_cases hxv : x v = true <;> simp [hxv])
      | andNode _ => exact list_all_congr fun c _ => by by_cases hci : c < i <;> simp [hci, ih]
      | orNode _ => exact list_any_congr fun c _ => by by_cases hci : c < i <;> simp [hci, ih]

/-- Root evaluation bridge for `{0, 1}`-valued `MVNNF` DAGs into `DM02.evalNNF`. -/
theorem mvToDM02_eval {n : Nat} {G : MVNNF n} (hbool : mvIsBoolValued G) (x : Fin n → Bool) :
    evalNNF (mvToDM02 G) x = mvEval G (boolAssignToNat x) := mvToDM02_evalAt hbool x G.root

/-- Smooth structured `MVNNF`s translate to `DM02.IsSDNNF` respecting `T` in `BF21`
(without falsely requiring determinism). -/
theorem mvToDM02_isSDNNF_of_smooth {n : Nat} {T : Vtree n} {G : MVNNF n}
    (hs : MVIsSmoothSDNNF T G) :
    IsSDNNF (mvToDM02 G) ∧ BinaryAndNNF (mvToDM02 G) ∧ RespectsVtree T (mvToDM02 G) ∧
      varsNNF (mvToDM02 G) = mvVarsNNF G := by
  have hbin : BinaryAndNNF (mvToDM02 G) := fun i kids hnd => by
    rcases getElem?_map_eq_some hnd with ⟨orig, ho, heq⟩
    cases orig <;> simp [mvNodeToDM02] at heq; subst heq; exact hs.1.2.1 i _ ho
  have hresp : RespectsVtree T (mvToDM02 G) :=
    ⟨hs.1.2.2.1, fun i w _ hnd => by
        rcases getElem?_map_eq_some hnd with ⟨orig, ho, heq⟩
        cases orig <;> simp [mvNodeToDM02] at heq
        exact hs.1.2.2.2.1 i w _ (by simpa [heq.1] using ho),
      fun i l r hnd => by
        rcases getElem?_map_eq_some hnd with ⟨orig, ho, heq⟩
        cases orig <;> simp [mvNodeToDM02] at heq; subst heq
        rcases hs.1.2.2.2.2 i l r ho with ⟨vL, vR, hsub, hdir⟩
        exact ⟨vL, vR, hsub, by simpa [mvToDM02, mvToDM02_varsAt] using hdir⟩⟩
  have hsm : IsSmooth (mvToDM02 G) := fun i kids hnd c hc => by
    rcases getElem?_map_eq_some hnd with ⟨orig, ho, heq⟩
    cases orig <;> simp [mvNodeToDM02] at heq; subst heq
    simpa [mvToDM02, mvToDM02_varsAt] using hs.2 i _ ho c hc
  exact ⟨⟨mvToDM02_wellFormed hs.1.1, isDecomposable_of_respectsVtree hbin hresp, hsm⟩, hbin, hresp,
    mvToDM02_varsAt G.nodes G.root⟩

/-- Deterministic smooth structured `{0, 1}`-valued `MVNNF`s land directly in
`BF21.IsStructDDNNF` and `DM02.IsSDDNNF`. -/
theorem mvToDM02_isStructDDNNF_of_det {n : Nat} {T : Vtree n} {G : MVNNF n}
    (hbool : mvIsBoolValued G) (hs : MVIsSmoothSDNNF T G) (hdet : MVIsDeterministic G) :
    IsStructDDNNF T (mvToDM02 G) ∧ IsSDDNNF (mvToDM02 G) := by
  obtain ⟨hsdnnf, hbin, hresp, _⟩ := mvToDM02_isSDNNF_of_smooth hs
  have hdet' : IsDeterministic (mvToDM02 G) := fun i kids hnd p q hpq x ⟨hp, hq⟩ => by
    rcases getElem?_map_eq_some hnd with ⟨orig, ho, heq⟩
    cases orig <;> simp [mvNodeToDM02] at heq; subst heq
    rw [mvToDM02_evalAt hbool] at hp hq; exact hdet i _ ho p q hpq (boolAssignToNat x) ⟨hp, hq⟩
  exact ⟨⟨⟨hsdnnf.1, hsdnnf.2.1, hdet'⟩, hbin, hresp⟩, ⟨hsdnnf.1, hsdnnf.2.1, hdet', hsdnnf.2.2⟩⟩

/-- `dm02ToMV` yields a `{0, 1}`-valued `MVNNF` preserving size, support, and Boolean semantics. -/
theorem dm02ToMV_props {n : Nat} (G : NNF n) :
    mvIsBoolValued (dm02ToMV G) ∧ (dm02ToMV G).size = G.size ∧
    (∀ i, mvVarsAt (dm02ToMV G).nodes i = varsAt G.nodes i) ∧
    (∀ x i, mvEvalAt (dm02ToMV G).nodes (boolAssignToNat x) i = evalAt G.nodes x i) := by
  have hbool : mvIsBoolValued (dm02ToMV G) := fun i v a hnd => by
    rcases getElem?_map_eq_some hnd with ⟨orig, _, heq⟩
    cases orig <;> simp [dm02NodeToMV] at heq; rcases heq with ⟨_, rfl⟩; split <;> omega
  have hvars : ∀ i, mvVarsAt (dm02ToMV G).nodes i = varsAt G.nodes i := fun i => by
    change mvVarsAt (G.nodes.map dm02NodeToMV) i = varsAt G.nodes i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      rw [mvVarsAt, varsAt, List.getElem?_map]; cases ho : G.nodes[i]? with
      | none => rfl
      | some nd =>
        cases nd with
        | const _ | lit _ _ => rfl
        | andNode _ => exact unionFinsets_congr fun c _ => by by_cases hci : c < i <;> simp [hci, ih]
        | orNode _ => exact unionFinsets_congr fun c _ => by by_cases hci : c < i <;> simp [hci, ih]
  have heval : ∀ x i, mvEvalAt (dm02ToMV G).nodes (boolAssignToNat x) i = evalAt G.nodes x i := fun x i => by
    change mvEvalAt (G.nodes.map dm02NodeToMV) (boolAssignToNat x) i = evalAt G.nodes x i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      rw [mvEvalAt, evalAt, List.getElem?_map]; cases ho : G.nodes[i]? with
      | none => rfl
      | some nd =>
        cases nd with
        | const _ => rfl
        | lit v pos =>
          simp only [Option.map_some, dm02NodeToMV, boolAssignToNat]
          cases pos <;> (by_cases hxv : x v = true <;> simp [hxv])
        | andNode _ => exact list_all_congr fun c _ => by by_cases hci : c < i <;> simp [hci, ih]
        | orNode _ => exact list_any_congr fun c _ => by by_cases hci : c < i <;> simp [hci, ih]
  exact ⟨hbool, by simp [dm02ToMV, MVNNF.size, NNF.size], hvars, heval⟩

/-- `dm02ToMV` preserves smoothness, binary conjunctions, and v-tree respect. -/
theorem dm02ToMV_isSmoothSDNNF {n : Nat} {T : Vtree n} {G : NNF n}
    (hs : IsSDNNF G) (hbin : BinaryAndNNF G) (hresp : RespectsVtree T G) :
    MVIsSmoothSDNNF T (dm02ToMV G) := by
  have hvars := (dm02ToMV_props G).2.2.1
  refine ⟨⟨⟨by simpa [dm02ToMV] using hs.1.1, fun i nd hnd c hc => ?_⟩, fun i kids hnd => ?_,
    ⟨hresp.1, fun i w a hnd => ?_, fun i l r hnd => ?_⟩⟩, fun i kids hnd c hc => ?_⟩
  · rcases getElem?_map_eq_some hnd with ⟨orig, ho, rfl⟩
    have hch : (dm02NodeToMV orig).children = orig.children := by cases orig <;> rfl
    rw [hch] at hc; exact hs.1.2 i orig ho c hc
  · rcases getElem?_map_eq_some hnd with ⟨orig, ho, heq⟩
    cases orig <;> simp [dm02NodeToMV] at heq; subst heq; exact hbin i _ ho
  · rcases getElem?_map_eq_some hnd with ⟨orig, ho, heq⟩
    cases orig <;> simp [dm02NodeToMV] at heq; exact hresp.2.1 i w _ (by simpa [heq.1] using ho)
  · rcases getElem?_map_eq_some hnd with ⟨orig, ho, heq⟩
    cases orig <;> simp [dm02NodeToMV] at heq; subst heq
    rcases hresp.2.2 i l r ho with ⟨vL, vR, hsub, hdir⟩; exact ⟨vL, vR, hsub, by simpa [hvars] using hdir⟩
  · rcases getElem?_map_eq_some hnd with ⟨orig, ho, heq⟩
    cases orig <;> simp [dm02NodeToMV] at heq; subst heq; simpa [hvars] using hs.2.2 i _ ho c hc

/-- Boolean (`d = 2`) specialization of `Theorem 9` bridging directly into `DM02.IsSDNNF`,
`BF21.BinaryAndNNF`, `BF21.RespectsVtree`, and `BF21.IsStructDDNNF` (before forgetting). -/
theorem theorem9_bool_dm02_bridge {n m : Nat} (hn : 0 < n) (orig : Fin n ↪ Fin m) (P : BCT m)
    (hbool : ∀ i : Fin m, ∀ a ∈ P.csp.dom i, a < 2) :
    let Dp := compileBCT P; let D := forgetVarsMVNNF Dp orig
    let T' := restrictVtreeToOrig hn orig (bctVtree P.tree)
    IsStructDDNNF (bctVtree P.tree) (mvToDM02 Dp) ∧ IsSDDNNF (mvToDM02 Dp) ∧
    IsSDNNF (mvToDM02 D) ∧ BinaryAndNNF (mvToDM02 D) ∧ RespectsVtree T' (mvToDM02 D) ∧
    (∀ x : Fin n → Bool, evalNNF (mvToDM02 D) x = true ↔
      ∃ σ : Fin m → Nat, P.csp.IsSolution σ ∧ ∀ j : Fin n, σ (orig j) = if x j then 1 else 0) ∧
    ((∃ σ, P.csp.IsSolution σ) → varsNNF (mvToDM02 D) = Finset.univ) := by
  have hdom2 : P.csp.DomBounded 2 := fun i =>
    le_trans (Finset.card_le_card (fun a ha => by have := hbool i a ha; simp; omega : P.csp.dom i ⊆ {0, 1}))
      (by decide)
  rcases lemmas11_13_compileBCT P with ⟨hsmP, hdetP, hlitP, _, _⟩
  rcases theorem9_bctConstraint_to_sdnnf hn orig P hdom2 with ⟨_, hsmD, hlitD, hevalD, _, _, _, hneD⟩
  have hDpBool : mvIsBoolValued (compileBCT P) := fun idx v a hnd => hbool v a (hlitP idx v a hnd)
  have hDBool : mvIsBoolValued (forgetVarsMVNNF (compileBCT P) orig) :=
    fun idx j a hnd => hbool (orig j) a (hlitD idx j a hnd)
  rcases mvToDM02_isStructDDNNF_of_det hDpBool hsmP hdetP with ⟨hStr, hSDD⟩
  rcases mvToDM02_isSDNNF_of_smooth hsmD with ⟨hSD, hBin, hResp, hVars⟩
  exact ⟨hStr, hSDD, hSD, hBin, hResp,
    fun x => by rw [mvToDM02_eval hDBool x, hevalD (boolAssignToNat x)]; rfl,
    fun hsol => by rw [hVars, (hneD hsol).2.2]⟩

/-- Boolean (`d = 2`) specialization of `Theorem 14` / `Theorem 21`: any constant-free,
non-empty-or Boolean `DM02.IsSDNNF` respecting a full valid v-tree `T` (`varsNNF G = Finset.univ`)
has a polynomial-size BCT encoding on `2n - 1` variables with `∑ |dom| ≤ G.size`. -/
theorem theorem14_bool_dm02_bridge {n : Nat} {T : Vtree n} (hT : T.IsFull) {G : NNF n}
    (hs : IsSDNNF G) (hbin : BinaryAndNNF G) (hresp : RespectsVtree T G)
    (hnc : ∀ (i : Nat) (b : Bool), G.nodes[i]? ≠ some (.const b))
    (hneo : ∀ (i : Nat) (ks : List Nat), G.nodes[i]? = some (.orNode ks) → ks ≠ [])
    (hroot : varsNNF G = Finset.univ) :
    let P := sdnnfToBCT T (dm02ToMV G)
    let orig := vtreeLeafEmbed T hT
    vtreeSize T = 2 * n - 1 ∧
    (∑ k : Fin (vtreeSize T), (P.csp.dom k).card ≤ G.size) ∧
    (∀ x : Fin n → Bool, evalNNF G x = true ↔
      ∃ σ : Fin (vtreeSize T) → Nat, P.csp.IsSolution σ ∧
        ∀ j : Fin n, σ (orig j) = if x j then 1 else 0) := by
  have hp := dm02ToMV_props G
  have hsm := dm02ToMV_isSmoothSDNNF hs hbin hresp
  have hncM : MVNoConst (dm02ToMV G) := fun i b hnd => by
    rcases getElem?_map_eq_some hnd with ⟨orig, ho, heq⟩
    cases orig <;> simp [dm02NodeToMV] at heq; exact hnc i _ (by simpa [heq] using ho)
  have hneoM : MVNonEmptyOr (dm02ToMV G) := fun i ks hnd => by
    rcases getElem?_map_eq_some hnd with ⟨orig, ho, heq⟩
    cases orig <;> simp [dm02NodeToMV] at heq; subst heq; exact hneo i _ ho
  have hrootM : mvVarsNNF (dm02ToMV G) = Finset.univ := by
    change mvVarsAt (dm02ToMV G).nodes G.root = Finset.univ
    rw [hp.2.2.1 G.root]; exact hroot
  rcases theorem21_sdnnf_to_bct hT hsm hncM hneoM hrootM with ⟨hsz, hrep, hsum, _, _, _⟩
  refine ⟨hsz, hp.2.1 ▸ hsum, fun x => ?_⟩
  change evalAt G.nodes x G.root = true ↔ _
  rw [← hp.2.2.2 x G.root]; exact hrep (boolAssignToNat x)

/-- Exact bridge between `BF21.IsCertificate1` and `MVIsMinimalCert` on constant-free Boolean NNFs:
a vertex set `C` is a minimal `MVNNF` certificate iff it is a `BF21` 1-certificate whose vertices
are all reachable from the root inside `C`. -/
theorem mvIsMinimalCert_iff_bf21_cert1 {n : Nat} {G : NNF n}
    (hnc : ∀ (i : Nat) (b : Bool), G.nodes[i]? ≠ some (.const b))
    (x : Fin n → Bool) (C : Finset Nat) :
    MVIsMinimalCert (dm02ToMV G) (boolAssignToNat x) C ↔
      IsCertificate1 G x C ∧ ∀ i ∈ C, MVReachIn C (dm02ToMV G).nodes G.root i := by
  constructor
  · rintro ⟨hr, hloc, hreach⟩
    refine ⟨⟨hr, fun i hi => ?_⟩, hreach⟩
    rcases hloc i hi with ⟨hlt, hmatch⟩
    refine ⟨by simpa [dm02ToMV] using hlt, ?_⟩
    cases hnd : G.nodes[i]? with
    | none => simp [dm02ToMV, hnd] at hmatch
    | some nd =>
      have hnd' : (dm02ToMV G).nodes[i]? = some (dm02NodeToMV nd) := by
        simp [dm02ToMV, List.getElem?_map, hnd]
      rw [hnd'] at hmatch
      cases nd with
      | const b => exact False.elim (hnc i b hnd)
      | lit w pos =>
        simp only [dm02NodeToMV, boolAssignToNat] at hmatch
        cases pos <;> (by_cases hxw : x w = true <;> simp [hxw] at hmatch ⊢)
      | andNode kids =>
        cases kids with
        | nil => simp [dm02NodeToMV] at hmatch
        | cons _ r1 =>
          cases r1 with
          | nil => simp [dm02NodeToMV] at hmatch
          | cons _ r2 => cases r2 with | nil => exact hmatch | cons _ _ => simp [dm02NodeToMV] at hmatch
      | orNode _ => exact hmatch
  · rintro ⟨⟨hr, hloc⟩, hreach⟩
    refine ⟨hr, fun i hi => ?_, hreach⟩
    rcases hloc i hi with ⟨hlt, hmatch⟩
    refine ⟨by simpa [dm02ToMV] using hlt, ?_⟩
    cases hnd : G.nodes[i]? with
    | none => rw [hnd] at hmatch; exact False.elim hmatch
    | some nd =>
      have hnd' : (dm02ToMV G).nodes[i]? = some (dm02NodeToMV nd) := by
        simp [dm02ToMV, List.getElem?_map, hnd]
      rw [hnd']; rw [hnd] at hmatch
      cases nd with
      | const b => exact False.elim (hnc i b hnd)
      | lit _ _ => simp only [dm02NodeToMV, boolAssignToNat]; rw [hmatch]
      | andNode kids =>
        cases kids with
        | nil => exact False.elim hmatch
        | cons _ r1 =>
          cases r1 with
          | nil => exact False.elim hmatch
          | cons _ r2 => cases r2 with | nil => exact hmatch | cons _ _ => exact False.elim hmatch
      | orNode _ => exact hmatch

/-! ## Section 2: Concrete Paper Examples and Adversarial Boundary Witnesses -/

private def mkBCT {m : Nat} (T : ConstraintTree m) (dom : Fin m → Finset Nat)
    (rel : Fin m → Fin m → Nat → Nat → Bool)
    (hrel : ∀ i j a b, rel i j a b = rel j i b a) : BCT m where
  csp :=
    ⟨dom, fun i j => decide (T.parent i = some j ∨ T.parent j = some i),
     fun _ _ => by apply Bool.eq_iff_iff.2; simp only [decide_eq_true_eq]; exact Or.comm,
     fun i => by rw [Bool.eq_false_iff]; intro h; rw [decide_eq_true_eq, or_self] at h
                 exact Nat.lt_irrefl i.val (T.parent_lt h),
     rel, fun i j a b _ => hrel i j a b⟩
  tree := T
  adj_eq_tree := fun _ _ => by simp

private theorem vtree2_isFull : (Vtree.node (.leaf 0) (.leaf 1) : Vtree 2).IsFull :=
  ⟨⟨trivial, trivial, by decide⟩, by dsimp [Vtree.CoversAll, Vtree.vars]; decide⟩

/-- **Example 2 (`Kučera 2023`):** Star BCT on `m = 4` ternary variables (`0` = hidden witness `y`,
`1, 2, 3` = original variables `x₁, x₂, x₃`) with constraints `y ≠ xᵢ` representing the negation of
`alldifferent(x₁, x₂, x₃)` on `{0, 1, 2}`. -/
def example2_notAlldiffBCT : BCT 4 :=
  mkBCT ⟨by omega, fun i => if i.val = 0 then none else some ⟨0, by omega⟩, rfl,
      fun i hi => ⟨⟨0, by omega⟩, by simp [hi], Nat.pos_of_ne_zero hi⟩⟩
    (fun _ => {0, 1, 2}) (fun _ _ a b => decide (a ≠ b))
    (fun _ _ a b => by apply Bool.eq_iff_iff.2; simp only [decide_eq_true_eq]; exact ne_comm)

/-- Embedding of the 3 original variables `{x₁, x₂, x₃}` into `example2_notAlldiffBCT`. -/
def example2_orig : Fin 3 ↪ Fin 4 :=
  ⟨fun j => ⟨j.val + 1, by omega⟩, fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩

/-- Verification of `Example 2`: `example2_notAlldiffBCT` represents `¬ alldifferent(x₁, x₂, x₃)`
on `{0, 1, 2}^3`. -/
theorem example2_notAlldiff_spec :
    BCTConstraintRepresents example2_orig example2_notAlldiffBCT
      (fun τ => (∀ j : Fin 3, τ j ∈ ({0, 1, 2} : Finset Nat)) ∧
        ¬ (τ 0 ≠ τ 1 ∧ τ 0 ≠ τ 2 ∧ τ 1 ≠ τ 2)) := by
  intro τ; constructor
  · rintro ⟨hdom, hnot⟩
    have h0 := hdom 0; have h1 := hdom 1; have h2 := hdom 2
    have hex : ∃ y ∈ ({0, 1, 2} : Finset Nat), y ≠ τ 0 ∧ y ≠ τ 1 ∧ y ≠ τ 2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1 h2 ⊢
      rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
        first | exact False.elim (hnot (by omega)) | exact ⟨0, by omega⟩ | exact ⟨1, by omega⟩ | exact ⟨2, by omega⟩
    rcases hex with ⟨y, hy, hy0, hy1, hy2⟩
    let σ : Fin 4 → Nat := fun k => match k with | ⟨0, _⟩ => y | ⟨1, _⟩ => τ 0 | ⟨2, _⟩ => τ 1 | ⟨3, _⟩ => τ 2
    refine ⟨σ, ⟨fun k => ?_, fun i j hadj => ?_⟩, fun j => by
      rcases j with ⟨j, hj⟩; match j with | 0 | 1 | 2 => rfl | _ + 3 => omega⟩
    · rcases k with ⟨k, hk⟩; match k with
      | 0 => simpa [σ, example2_notAlldiffBCT, mkBCT] using hy
      | 1 => simpa [σ, example2_notAlldiffBCT, mkBCT] using h0
      | 2 => simpa [σ, example2_notAlldiffBCT, mkBCT] using h1
      | 3 => simpa [σ, example2_notAlldiffBCT, mkBCT] using h2
      | _ + 4 => omega
    · rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
      match i, j with
      | 0, 1 => simpa [σ, example2_notAlldiffBCT, mkBCT] using hy0
      | 0, 2 => simpa [σ, example2_notAlldiffBCT, mkBCT] using hy1
      | 0, 3 => simpa [σ, example2_notAlldiffBCT, mkBCT] using hy2
      | 1, 0 => simpa [σ, example2_notAlldiffBCT, mkBCT] using hy0.symm
      | 2, 0 => simpa [σ, example2_notAlldiffBCT, mkBCT] using hy1.symm
      | 3, 0 => simpa [σ, example2_notAlldiffBCT, mkBCT] using hy2.symm
      | 0, 0 | 1, 1 | 1, 2 | 1, 3 | 2, 1 | 2, 2 | 2, 3 | 3, 1 | 3, 2 | 3, 3 =>
        simp [example2_notAlldiffBCT, mkBCT] at hadj
      | _ + 4, _ | _, _ + 4 => omega
  · rintro ⟨σ, ⟨hdom, hrel⟩, hproj⟩
    have h0 : σ 1 = τ 0 := hproj 0; have h1 : σ 2 = τ 1 := hproj 1; have h2 : σ 3 = τ 2 := hproj 2
    have hd0 := hdom 0; have hd1 := hdom 1; have hd2 := hdom 2; have hd3 := hdom 3
    have r1 := hrel 0 1 (by decide); have r2 := hrel 0 2 (by decide); have r3 := hrel 0 3 (by decide)
    simp only [example2_notAlldiffBCT, mkBCT, Finset.mem_insert, Finset.mem_singleton,
      decide_eq_true_eq] at hd0 hd1 hd2 hd3 r1 r2 r3
    refine ⟨fun j => ?_, fun hne => by omega⟩
    rcases j with ⟨j, hj⟩; match j with
    | 0 => simp [← h0, hd1] | 1 => simp [← h1, hd2] | 2 => simp [← h2, hd3] | _ + 3 => omega

/-- **Example 3 (`Kučera 2023`, Fig. 1):** 4-variable BCT (`0 = z₄`, `1 = z₃` hidden, `2 = z₁`,
`3 = z₂`) with domains `{0, 1, 2}` and constraints `z₃ < z₄`, `z₁ ≤ z₃`, `z₂ ≤ z₃` encoding
`max(x₁, x₂) < x₃`. -/
def example3_maxLtBCT : BCT 4 :=
  mkBCT ⟨by omega, fun i => match i.val with | 0 => none | 1 => some ⟨0, by omega⟩ | _ => some ⟨1, by omega⟩,
      rfl, fun i hi => by
        rcases i with ⟨i, hi'⟩; dsimp at hi
        match i with
        | 0 => exact absurd rfl hi
        | 1 => exact ⟨⟨0, by omega⟩, rfl, Nat.zero_lt_one⟩
        | 2 => exact ⟨⟨1, by omega⟩, rfl, Nat.lt_succ_self 1⟩
        | 3 => exact ⟨⟨1, by omega⟩, rfl, show (1 : Nat) < 3 by omega⟩
        | _ + 4 => omega⟩
    (fun _ => {0, 1, 2})
    (fun i j a b =>
      if (i.val == 0 && j.val == 1) then decide (b < a)
      else if (i.val == 1 && j.val == 0) then decide (a < b)
      else if (i.val == 1 && (j.val == 2 || j.val == 3)) then decide (b ≤ a)
      else if ((i.val == 2 || i.val == 3) && j.val == 1) then decide (a ≤ b)
      else false)
    (fun i j a b => by
      rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
      match i, j with
      | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
      | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 => simp
      | _ + 4, _ | _, _ + 4 => omega)

/-- Embedding of `(x₁, x₂, x₃) = (z₁, z₂, z₄)` into `example3_maxLtBCT`. -/
def example3_orig : Fin 3 ↪ Fin 4 :=
  ⟨fun j => match j with | ⟨0, _⟩ => ⟨2, by omega⟩ | ⟨1, _⟩ => ⟨3, by omega⟩ | ⟨2, _⟩ => ⟨0, by omega⟩,
   fun i j h => by
     rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
     match i, j with
     | 0, 0 | 1, 1 | 2, 2 => rfl
     | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 => simp at h
     | _ + 3, _ | _, _ + 3 => omega⟩

/-- Verification of `Example 3` & `Example 10`: compiling `example3_maxLtBCT` yields a smooth
deterministic SDNNF `compileBCT`, and forgetting `z₃` yields a smooth SDNNF representing
`max(x₁, x₂) < x₃` on `{0, 1, 2}^3` with at most `31` nodes and `48` edges. -/
theorem example3_maxLt_spec :
    let Dp := compileBCT example3_maxLtBCT
    let D := forgetVarsMVNNF Dp example3_orig
    let T' := restrictVtreeToOrig (by omega) example3_orig (bctVtree example3_maxLtBCT.tree)
    MVIsDeterministic Dp ∧ MVIsSmoothSDNNF T' D ∧ D.size ≤ 31 ∧ D.numEdges ≤ 48 ∧
    (∀ τ : Fin 3 → Nat, mvEval D τ = true ↔
      (∀ j : Fin 3, τ j ∈ ({0, 1, 2} : Finset Nat)) ∧ max (τ 0) (τ 1) < τ 2) := by
  have hd3 : example3_maxLtBCT.csp.DomBounded 3 := fun i => by decide +revert
  have hdet := (lemmas11_13_compileBCT example3_maxLtBCT).2.1
  rcases theorem9_bctConstraint_to_sdnnf (by omega) example3_orig example3_maxLtBCT hd3 with
    ⟨_, hsm, _, heval, hsz, _, hedge, _⟩
  refine ⟨hdet, hsm, by simpa using hsz, by simpa using hedge, fun τ => ?_⟩
  rw [heval τ]; constructor
  · rintro ⟨σ, ⟨hdom, hrel⟩, hproj⟩
    have h0 : σ 2 = τ 0 := hproj 0; have h1 : σ 3 = τ 1 := hproj 1; have h2 : σ 0 = τ 2 := hproj 2
    have r01 := hrel 0 1 (by decide); have r12 := hrel 1 2 (by decide); have r13 := hrel 1 3 (by decide)
    simp [example3_maxLtBCT, mkBCT] at r01 r12 r13
    refine ⟨fun j => ?_, by omega⟩
    rcases j with ⟨j, hj⟩; match j with
    | 0 => exact h0 ▸ hdom 2 | 1 => exact h1 ▸ hdom 3 | 2 => exact h2 ▸ hdom 0 | _ + 3 => omega
  · rintro ⟨hdom, hlt⟩
    let z3 := max (τ 0) (τ 1)
    have h0 := hdom 0; have h1 := hdom 1; have h2 := hdom 2
    have hz3 : z3 ∈ ({0, 1, 2} : Finset Nat) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1 ⊢; omega
    let σ : Fin 4 → Nat := fun k => match k with | ⟨0, _⟩ => τ 2 | ⟨1, _⟩ => z3 | ⟨2, _⟩ => τ 0 | ⟨3, _⟩ => τ 1
    refine ⟨σ, ⟨fun k => ?_, fun i j hadj => ?_⟩, fun j => by
      rcases j with ⟨j, hj⟩; match j with | 0 | 1 | 2 => rfl | _ + 3 => omega⟩
    · rcases k with ⟨k, hk⟩; match k with
      | 0 => simpa [σ, example3_maxLtBCT, mkBCT] using h2
      | 1 => simpa [σ, example3_maxLtBCT, mkBCT] using hz3
      | 2 => simpa [σ, example3_maxLtBCT, mkBCT] using h0
      | 3 => simpa [σ, example3_maxLtBCT, mkBCT] using h1
      | _ + 4 => omega
    · rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
      match i, j with
      | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 1, 3 | 3, 1 => simp [σ, z3, example3_maxLtBCT, mkBCT]; try omega
      | 0, 0 | 0, 2 | 0, 3 | 1, 1 | 2, 0 | 2, 2 | 2, 3 | 3, 0 | 3, 2 | 3, 3 =>
        simp [example3_maxLtBCT, mkBCT] at hadj
      | _ + 4, _ | _, _ + 4 => omega

/-- **Example 25 (`Kučera 2023`, Fig. 5a):** 5-variable binary CSP on `{z₁..z₅}` (`0..4`) with
edges `{0,1}, {0,2}, {1,2}, {1,3}, {1,4}, {2,4}, {3,4}` and Boolean domains `{0, 1}`. -/
def example25_bcg : BinaryCSP 5 where
  dom := fun _ => {0, 1}
  adj i j :=
    let a := min i.val j.val; let b := max i.val j.val
    (a == 0 && b == 1) || (a == 0 && b == 2) || (a == 1 && b == 2) ||
    (a == 1 && b == 3) || (a == 1 && b == 4) || (a == 2 && b == 4) || (a == 3 && b == 4)
  adj_symm i j := by decide +revert
  adj_loopless i := by decide +revert
  rel _ _ a b := decide (a ≠ b)
  rel_symm _ _ a b _ := by apply Bool.eq_iff_iff.2; simp only [decide_eq_true_eq]; exact ne_comm

/-- **Example 25 (`Kučera 2023`, Fig. 5b):** 3-bag path tree decomposition
`t₁ = {0, 1, 2}`, `t₂ = {1, 2, 4}`, `t₃ = {1, 3, 4}` of width `3` (`tw = 2`). -/
def example25_td : TreeDecomp (cspGraph example25_bcg) Finset.univ where
  numNodes := 3
  tree := ⟨by omega, fun t => match t.val with | 0 => none | 1 => some ⟨0, by omega⟩ | _ => some ⟨1, by omega⟩,
    rfl, fun t ht => by
      rcases t with ⟨t, ht'⟩; dsimp at ht
      match t with
      | 0 => exact absurd rfl ht
      | 1 => exact ⟨⟨0, by omega⟩, rfl, Nat.zero_lt_one⟩
      | 2 => exact ⟨⟨1, by omega⟩, rfl, Nat.lt_succ_self 1⟩
      | _ + 3 => omega⟩
  bag t := match t.val with | 0 => {0, 1, 2} | 1 => {1, 2, 4} | _ => {1, 3, 4}
  bag_subset _ := Finset.subset_univ _
  topNode v := match v.val with | 0 | 1 | 2 => ⟨0, by omega⟩ | 4 => ⟨1, by omega⟩ | _ => ⟨2, by omega⟩
  topNode_mem v _ := by decide +revert
  mem_bag_le_topNode v _ t ht := by
    rcases v with ⟨v, hv⟩; rcases t with ⟨t, ht'⟩
    match v, t with
    | 0, 0 | 1, 0 | 2, 0 | 4, 1 | 3, 2 => exact .refl _
    | 1, 1 | 2, 1 | 4, 2 => exact .step rfl (.refl _)
    | 1, 2 => exact .step rfl (.step rfl (.refl _))
    | 0, 1 | 0, 2 | 2, 2 | 3, 0 | 3, 1 | 4, 0 => simp at ht
    | _ + 5, _ | _, _ + 3 => omega
  mem_bag_parent v _ t p ht hne hp := by
    rcases v with ⟨v, hv⟩; rcases t with ⟨t, ht'⟩; rcases p with ⟨p, hp'⟩
    match v, t, p with
    | 1, 1, 0 | 2, 1, 0 | 1, 2, 1 | 4, 2, 1 => simp [Fin.ext_iff]
    | 0, 0, _ | 1, 0, _ | 2, 0, _ | 3, 0, _ | 4, 0, _
    | 0, 1, 1 | 0, 1, 2 | 1, 1, 1 | 1, 1, 2 | 2, 1, 1 | 2, 1, 2
    | 3, 1, 1 | 3, 1, 2 | 4, 1, 1 | 4, 1, 2
    | 0, 2, 0 | 0, 2, 2 | 1, 2, 0 | 1, 2, 2 | 2, 2, 0 | 2, 2, 2
    | 3, 2, 0 | 3, 2, 2 | 4, 2, 0 | 4, 2, 2 => simp at hp
    | 0, 1, 0 | 3, 1, 0 | 0, 2, 1 | 2, 2, 1 => simp at ht
    | 4, 1, 0 | 3, 2, 1 => exact absurd rfl hne
    | _ + 5, _, _ | _, _ + 3, _ | _, _, _ + 3 => omega
  cover_edges u _ v _ hadj := by
    rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
    match u, v with
    | 0, 1 | 1, 0 | 0, 2 | 2, 0 | 1, 2 | 2, 1 => exact ⟨0, by simp [Fin.ext_iff], by simp [Fin.ext_iff]⟩
    | 1, 4 | 4, 1 | 2, 4 | 4, 2 => exact ⟨1, by simp [Fin.ext_iff], by simp [Fin.ext_iff]⟩
    | 1, 3 | 3, 1 | 3, 4 | 4, 3 => exact ⟨2, by simp [Fin.ext_iff], by simp [Fin.ext_iff]⟩
    | 0, 0 | 0, 3 | 0, 4 | 1, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 2 | 3, 3 | 4, 0 | 4, 4 =>
      simp [cspGraph, example25_bcg] at hadj
    | _ + 5, _ | _, _ + 5 => omega

/-- Verification of `Example 25`: `example25_td` is irredundant with width `3` (`tw = 2`), and
`bcgToBCT` produces an `8`-variable BCT encoding with domain bound `8 = 2^3`. -/
theorem example25_spec :
    IsIrredundantTD example25_td ∧ example25_td.width = 3 ∧
    (bcgToBCT example25_bcg example25_td).csp.DomBounded (2 ^ 3) ∧
    (∀ σ : Fin 5 → Nat, example25_bcg.IsSolution σ ↔
      ∃ σ' : Fin 8 → Nat, (bcgToBCT example25_bcg example25_td).csp.IsSolution σ' ∧
        ∀ i : Fin 5, σ' (bcgVarEmbed example25_td i) = σ i) := by
  have hirr : IsIrredundantTD example25_td := fun t p hp => by
    revert t p hp; decide
  have hw : example25_td.width = 3 := by decide
  have hdom : example25_bcg.DomBounded 2 := fun i => by decide +revert
  have hne : ∀ t : Fin 3, (example25_td.bag t).Nonempty := fun ⟨t, ht⟩ =>
    ⟨1, by match t with | 0 | 1 | 2 => simp [example25_td] | _ + 3 => omega⟩
  exact ⟨hirr, hw, bcgToBCT_domBounded hdom example25_td (by omega) hne,
    lemma27_bcg_to_bct_correct example25_bcg example25_td⟩

/-- **Mixed Dead/Live Branch Smoothness Witness (`[P2-2]`):** On a 2-variable BCT where `z₀ = 1`
has no support in `z₁` while `z₀ = 0` has support `z₁ = 0`, an unfiltered disjunction combining a
dead `.const false` branch with a live `∧`-branch violates `MVIsSmooth`, whereas dead-branch-filtered
`compileBCT` yields a smooth deterministic SDNNF. -/
theorem witness_mixed_dead_live_smoothness :
    let P : BCT 2 := mkBCT ⟨by omega, fun i => if i.val = 0 then none else some ⟨0, by omega⟩, rfl,
        fun i hi => ⟨⟨0, by omega⟩, by simp [hi], Nat.pos_of_ne_zero hi⟩⟩
      (fun _ => {0, 1}) (fun _ _ a b => a == 0 && b == 0)
      (fun _ _ a b => by cases a <;> cases b <;> rfl)
    let D_naive : MVNNF 2 := ⟨[.const false, .lit 0 0, .lit 1 0, .andNode [1, 2], .orNode [0, 3]], 4⟩
    ¬ MVIsSmooth D_naive ∧
    MVIsSmoothSDNNF (bctVtree P.tree) (compileBCT P) ∧
    MVIsDeterministic (compileBCT P) ∧ MVNoConst (compileBCT P) ∧ MVNonEmptyOr (compileBCT P) := by
  let P : BCT 2 := mkBCT ⟨by omega, fun i => if i.val = 0 then none else some ⟨0, by omega⟩, rfl,
      fun i hi => ⟨⟨0, by omega⟩, by simp [hi], Nat.pos_of_ne_zero hi⟩⟩
    (fun _ => {0, 1}) (fun _ _ a b => a == 0 && b == 0)
    (fun _ _ a b => by cases a <;> cases b <;> rfl)
  have hsol : ∃ σ, P.csp.IsSolution σ :=
    ⟨fun _ => 0, fun i => by decide +revert, fun i j _ => by decide +revert⟩
  rcases lemmas11_13_compileBCT P with ⟨hsm, hdet, _, _, hne⟩
  rcases hne hsol with ⟨hnc, hneo, _, _⟩
  refine ⟨fun hsmN => ?_, hsm, hdet, hnc, hneo⟩
  let nds : List (MVNNFNode 2) := [.const false, .lit 0 0, .lit 1 0, .andNode [1, 2], .orNode [0, 3]]
  have h0 := hsmN 4 [0, 3] rfl 0 (List.mem_cons_self ..)
  have h3 := hsmN 4 [0, 3] rfl 3 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hv0 : mvVarsAt nds 0 = ∅ := mvVarsAt_const nds (by rfl)
  have hv1 : mvVarsAt nds 1 = {0} := mvVarsAt_lit nds (by rfl)
  have hv2 : mvVarsAt nds 2 = {1} := mvVarsAt_lit nds (by rfl)
  have hv3 : mvVarsAt nds 3 = {0, 1} := by
    rw [mvVarsAt_and2 (l := 1) (r := 2) (by rfl) (by omega) (by omega), hv1, hv2]; decide
  have heq : (∅ : Finset (Fin 2)) = {0, 1} := by rw [← hv0, ← hv3]; exact h0.trans h3.symm
  exact (by decide : (∅ : Finset (Fin 2)) ≠ {0, 1}) heq

/-- **Certificate-vs-Model Surjection Witness (`[P2-3]`):** The smooth constant-free SDNNF
`(x₀ = 0 ∧ x₁ = 0) ∨ (x₀ = 0 ∧ x₁ = 0)` (with two distinct `∧`-gates `2` and `3`) has `1` model
`(0, 0)`, yet `2` distinct minimal certificates and `2` distinct `sdnnfToBCT` solutions projecting
to `(0, 0)` (establishing that `sdnnfToBCT` bijects with `CertSkeleton`, not with models). -/
theorem witness_nondet_cert_vs_model :
    let T : Vtree 2 := .node (.leaf 0) (.leaf 1)
    let D : MVNNF 2 := ⟨[.lit 0 0, .lit 1 0, .andNode [0, 1], .andNode [0, 1], .orNode [2, 3]], 4⟩
    T.IsFull ∧ MVIsSmoothSDNNF T D ∧ MVNoConst D ∧ MVNonEmptyOr D ∧
    mvVarsNNF D = Finset.univ ∧ MVNoNestedOr D ∧ MVUniqueLitPerVal D ∧
    (∀ τ : Fin 2 → Nat, mvEval D τ = true ↔ τ 0 = 0 ∧ τ 1 = 0) ∧
    (∃ C₁ C₂ : Finset Nat, C₁ ≠ C₂ ∧
      MVIsMinimalCert D (fun _ => 0) C₁ ∧ MVIsMinimalCert D (fun _ => 0) C₂) ∧
    (∃ σ₁ σ₂ : Fin (vtreeSize T) → Nat, σ₁ ≠ σ₂ ∧
      (sdnnfToBCT T D).csp.IsSolution σ₁ ∧ (sdnnfToBCT T D).csp.IsSolution σ₂ ∧
      (∀ w : Fin 2, σ₁ (vtreeLeafEmbed T vtree2_isFull w) = 0 ∧
        σ₂ (vtreeLeafEmbed T vtree2_isFull w) = 0)) := by
  let T : Vtree 2 := .node (.leaf 0) (.leaf 1)
  let D : MVNNF 2 := ⟨[.lit 0 0, .lit 1 0, .andNode [0, 1], .andNode [0, 1], .orNode [2, 3]], 4⟩
  have hT : T.IsFull := vtree2_isFull
  have hwf : MVWellFormed D := ⟨by decide, fun i nd hnd c hc => by
    match i with
    | 0 | 1 => simp [D] at hnd; subst hnd; simp [MVNNFNode.children] at hc
    | 2 | 3 => simp [D] at hnd; subst hnd; simp [MVNNFNode.children] at hc; omega
    | 4 => simp [D] at hnd; subst hnd; simp [MVNNFNode.children] at hc; omega
    | _ + 5 => simp [D] at hnd⟩
  have hv0 : mvVarsAt D.nodes 0 = {0} := mvVarsAt_lit D.nodes (by rfl)
  have hv1 : mvVarsAt D.nodes 1 = {1} := mvVarsAt_lit D.nodes (by rfl)
  have hv2 : mvVarsAt D.nodes 2 = {0, 1} := by
    rw [mvVarsAt_and2 (l := 0) (r := 1) (by rfl) (by omega) (by omega), hv0, hv1]; decide
  have hv3 : mvVarsAt D.nodes 3 = {0, 1} := by
    rw [mvVarsAt_and2 (l := 0) (r := 1) (by rfl) (by omega) (by omega), hv0, hv1]; decide
  have hv4 : mvVarsAt D.nodes 4 = {0, 1} :=
    mvVarsAt_orNode_const (by rfl) (by simp) (by intro c hc; simp at hc; omega)
      (fun c hc => by simp at hc; rcases hc with rfl | rfl; exact hv2; exact hv3)
  have hrootV : mvVarsNNF D = Finset.univ := by
    change mvVarsAt D.nodes 4 = Finset.univ; rw [hv4]; decide
  have hbin : MVBinaryAnd D := fun i ks hnd => by
    match i with | 0 | 1 | 4 | _ + 5 => simp [D] at hnd | 2 | 3 => simp [D] at hnd; exact ⟨0, 1, hnd.symm⟩
  have hresp : MVRespectsVtree T D :=
    ⟨hT.1, fun _ w _ _ => by rw [hT.2]; exact Finset.mem_univ w,
     fun i l r hnd => by
       match i with
       | 0 | 1 | 4 | _ + 5 => simp [D] at hnd
       | 2 | 3 =>
         simp [D] at hnd; rcases hnd with ⟨rfl, rfl⟩
         exact ⟨.leaf 0, .leaf 1, Vtree.Subtree.refl T, Or.inl ⟨by rw [hv0]; decide, by rw [hv1]; decide⟩⟩⟩
  have hsm : MVIsSmooth D := fun i ks hnd c hc => by
    match i with
    | 0 | 1 | 2 | 3 | _ + 5 => simp [D] at hnd
    | 4 =>
      simp [D] at hnd; subst hnd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> simp [hv2, hv3, hv4]
  have hnc : MVNoConst D := fun i _ hnd => by match i with | 0 | 1 | 2 | 3 | 4 | _ + 5 => simp [D] at hnd
  have hneo : MVNonEmptyOr D := fun i _ hnd => by
    match i with | 0 | 1 | 2 | 3 | _ + 5 => simp [D] at hnd | 4 => simp [D] at hnd; subst hnd; simp
  have hnoNest : MVNoNestedOr D := fun i ks hnd c hc ⟨ks', hnd'⟩ => by
    match i with
    | 0 | 1 | 2 | 3 | _ + 5 => simp [D] at hnd
    | 4 =>
      simp [D] at hnd; subst hnd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> simp [D] at hnd'
  have huniqLit : MVUniqueLitPerVal D := fun i j _ _ h1 h2 => by
    match i with
    | 0 => simp [D] at h1; rcases h1 with ⟨rfl, rfl⟩; match j with | 0 => rfl | 1 | 2 | 3 | 4 | _ + 5 => simp [D] at h2
    | 1 => simp [D] at h1; rcases h1 with ⟨rfl, rfl⟩; match j with | 1 => rfl | 0 | 2 | 3 | 4 | _ + 5 => simp [D] at h2
    | 2 | 3 | 4 | _ + 5 => simp [D] at h1
  have hC1 : MVIsMinimalCert D (fun _ => 0) {4, 2, 0, 1} := by
    refine ⟨by decide, fun i hi => ?_, fun i hi => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact ⟨by decide, ⟨2, ⟨by decide, by decide⟩, fun c ⟨hc1, hc2⟩ => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc1
          rcases hc1 with rfl | rfl; rfl; simp at hc2⟩⟩
      · exact ⟨by decide, by decide, by decide⟩
      · exact ⟨by decide, rfl⟩
      · exact ⟨by decide, rfl⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact .refl (by decide)
      · exact .step (c := 2) (by decide) (by rfl) (by decide) (.refl (by decide))
      · exact .step (c := 2) (by decide) (by rfl) (by decide)
          (.step (c := 0) (by decide) (by rfl) (by decide) (.refl (by decide)))
      · exact .step (c := 2) (by decide) (by rfl) (by decide)
          (.step (c := 1) (by decide) (by rfl) (by decide) (.refl (by decide)))
  have hC2 : MVIsMinimalCert D (fun _ => 0) {4, 3, 0, 1} := by
    refine ⟨by decide, fun i hi => ?_, fun i hi => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact ⟨by decide, ⟨3, ⟨by decide, by decide⟩, fun c ⟨hc1, hc2⟩ => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc1
          rcases hc1 with rfl | rfl; simp at hc2; rfl⟩⟩
      · exact ⟨by decide, by decide, by decide⟩
      · exact ⟨by decide, rfl⟩
      · exact ⟨by decide, rfl⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact .refl (by decide)
      · exact .step (c := 3) (by decide) (by rfl) (by decide) (.refl (by decide))
      · exact .step (c := 3) (by decide) (by rfl) (by decide)
          (.step (c := 0) (by decide) (by rfl) (by decide) (.refl (by decide)))
      · exact .step (c := 3) (by decide) (by rfl) (by decide)
          (.step (c := 1) (by decide) (by rfl) (by decide) (.refl (by decide)))
  have hsmFull : MVIsSmoothSDNNF T D := ⟨⟨hwf, hbin, hresp⟩, hsm⟩
  rcases mvIsMinimalCert_to_treeCert hwf.2 hC1 with ⟨⟨S1, hS1sub⟩⟩
  rcases mvIsMinimalCert_to_treeCert hwf.2 hC2 with ⟨⟨S2, hS2sub⟩⟩
  rcases lemma20_cert_to_bct hT hsmFull hnc hneo hrootV S1 with ⟨σ₁, hsol1, hproj1, hnode1⟩
  rcases lemma20_cert_to_bct hT hsmFull hnc hneo hrootV S2 with ⟨σ₂, hsol2, hproj2, hnode2⟩
  have hneσ : σ₁ ≠ σ₂ := fun heq => by
    have hm1 := (hnode1 ⟨0, by decide⟩ (.leaf 0) (.leaf 1) (vtreeSubtreeAt_zero T)).1
    have hm2 := (hnode2 ⟨0, by decide⟩ (.leaf 0) (.leaf 1) (vtreeSubtreeAt_zero T)).1
    have h1 := hS1sub _ hm1; have h2 := hS2sub _ hm2
    have hand1 := (hnode1 ⟨0, by decide⟩ (.leaf 0) (.leaf 1) (vtreeSubtreeAt_zero T)).2.1
    rw [heq] at h1
    have hv1' : σ₂ ⟨0, by decide⟩ = 2 ∨ σ₂ ⟨0, by decide⟩ = 3 := by
      rcases hand1 with ⟨_, _, hnd⟩; rw [heq] at hnd
      match h : σ₂ ⟨0, by decide⟩ with
      | 0 | 1 | 4 | _ + 5 => rw [h] at hnd; simp [D] at hnd
      | 2 => exact Or.inl rfl
      | 3 => exact Or.inr rfl
    rcases hv1' with hval | hval <;> rw [hval] at h1 h2 <;> simp at h1 h2
  refine ⟨hT, hsmFull, hnc, hneo, hrootV, hnoNest, huniqLit,
    fun τ => by
      have he0 : mvEvalAt D.nodes τ 0 = decide (τ 0 = 0) := mvEvalAt_lit D.nodes τ (by rfl)
      have he1 : mvEvalAt D.nodes τ 1 = decide (τ 1 = 0) := mvEvalAt_lit D.nodes τ (by rfl)
      have he2 : mvEvalAt D.nodes τ 2 = (decide (τ 0 = 0) && decide (τ 1 = 0)) := by
        rw [mvEvalAt_andNode (by rfl) (fun c hc => by simp at hc; omega)]; simp [he0, he1]
      have he3 : mvEvalAt D.nodes τ 3 = (decide (τ 0 = 0) && decide (τ 1 = 0)) := by
        rw [mvEvalAt_andNode (by rfl) (fun c hc => by simp at hc; omega)]; simp [he0, he1]
      change mvEvalAt D.nodes τ 4 = true ↔ _
      rw [mvEvalAt_orNode (by rfl) (fun c hc => by simp at hc; omega)]
      simp [he2, he3],
    ⟨{4, 2, 0, 1}, {4, 3, 0, 1}, by decide, hC1, hC2⟩,
    ⟨σ₁, σ₂, hneσ, hsol1, hsol2, fun w => ⟨hproj1 w, hproj2 w⟩⟩⟩

/-- **Unreachable `∧`-Gate Leak Guard Witness (`[E1]`):** When a smooth SDNNF `D` contains an
unreachable dead `∧`-gate `(x₀ = 1 ∧ x₁ = 1)` alongside its reachable root `(x₀ = 0 ∧ x₁ = 0)`,
the reachability-guarded `sdnnfToBCT T D` blocks `(1, 1)` from `sol(sdnnfToBCT T D)[x]`. -/
theorem witness_unreachable_and_blocked :
    let T : Vtree 2 := .node (.leaf 0) (.leaf 1)
    let D : MVNNF 2 := ⟨[.lit 0 0, .lit 1 0, .andNode [0, 1], .lit 0 1, .lit 1 1, .andNode [3, 4]], 2⟩
    ¬ MVReach D.nodes D.root 5 ∧
    5 ∉ (sdnnfToBCT T D).csp.dom ⟨0, by decide⟩ ∧
    ¬ (∃ σ : Fin (vtreeSize T) → Nat, (sdnnfToBCT T D).csp.IsSolution σ ∧
      σ (vtreeLeafEmbed T vtree2_isFull 0) = 1 ∧ σ (vtreeLeafEmbed T vtree2_isFull 1) = 1) := by
  let T : Vtree 2 := .node (.leaf 0) (.leaf 1)
  let D : MVNNF 2 := ⟨[.lit 0 0, .lit 1 0, .andNode [0, 1], .lit 0 1, .lit 1 1, .andNode [3, 4]], 2⟩
  have hwf : MVWFPrefix D.nodes := fun i nd hnd c hc => by
    match i with
    | 0 | 1 | 3 | 4 => simp [D] at hnd; subst hnd; simp [MVNNFNode.children] at hc
    | 2 | 5 => simp [D] at hnd; subst hnd; simp [MVNNFNode.children] at hc; omega
    | _ + 6 => simp [D] at hnd
  have hnotR : ¬ MVReach D.nodes D.root 5 := fun hr => by
    have := mvReach_le hwf hr; simp [D] at this
  refine ⟨hnotR, fun hmem => hnotR ((sdnnfToBCT_mem_dom_node hwf (vtreeSubtreeAt_zero T) 5).1 hmem).2.1,
    fun ⟨σ, hsol, h0, _⟩ => ?_⟩
  have hd0 := hsol.1 (vtreeLeafEmbed T vtree2_isFull 0)
  rw [h0] at hd0
  rcases (sdnnfToBCT_mem_dom_leaf hwf (vtreeSubtreeAt_leafPos vtree2_isFull 0) 1).1 hd0 with ⟨v, _, hrv, hndv⟩
  have hvle : v ≤ 2 := mvReach_le hwf hrv
  match v with
  | 0 | 1 | 2 => simp [D] at hndv
  | _ + 3 => omega

/-- **Disconnected `2 * K₂` Cross-Component Edge Blowup Witness (`[P2-4]`):** On two disjoint `K₂`
components (`m = 4, d = 3, tw = 1`) with a 2-bag tree decomposition `{0, 1} — {2, 3}` whose bags
have empty intersection, the naive cross-component `(T1)` edge of `bcgToBCT` has relation size
`81 > 27 = 3 ^ (2 * 1 + 1)`, while per-component `theorem23_bcg_to_sdnnf` guarantees `size ≤ 217`
and `numEdges ≤ 648`. -/
def disconnected2K2CSP : BinaryCSP 4 where
  dom := fun _ => {0, 1, 2}
  adj i j := decide ((i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) ∨
                     (i.val = 2 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 2))
  adj_symm i j := by decide +revert
  adj_loopless i := by decide +revert
  rel _ _ _ _ := true
  rel_symm _ _ _ _ _ := rfl

/-- Two-bag tree decomposition `{0, 1} — {2, 3}` of `disconnected2K2CSP` with width `2` (`tw = 1`)
and empty bag intersection. -/
def disconnected2K2TD : TreeDecomp (cspGraph disconnected2K2CSP) Finset.univ where
  numNodes := 2
  tree := ⟨by omega, fun t => if t.val = 0 then none else some ⟨0, by omega⟩, rfl,
    fun t ht => ⟨⟨0, by omega⟩, by simp [ht], Nat.pos_of_ne_zero ht⟩⟩
  bag t := if t.val = 0 then {0, 1} else {2, 3}
  bag_subset _ := Finset.subset_univ _
  topNode v := if v.val < 2 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  topNode_mem v _ := by decide +revert
  mem_bag_le_topNode v _ t ht := by
    rcases v with ⟨v, hv⟩; rcases t with ⟨t, ht'⟩
    match v, t with
    | 0, 0 | 1, 0 | 2, 1 | 3, 1 => exact .refl _
    | 0, 1 | 1, 1 | 2, 0 | 3, 0 => simp at ht
    | _ + 4, _ | _, _ + 2 => omega
  mem_bag_parent v _ t p ht hne hp := by
    rcases v with ⟨v, hv⟩; rcases t with ⟨t, ht'⟩; rcases p with ⟨p, hp'⟩
    match v, t, p with
    | 0, 1, 0 | 1, 1, 0 => simp at ht
    | 2, 1, 0 | 3, 1, 0 => exact absurd rfl hne
    | 0, 0, _ | 1, 0, _ | 2, 0, _ | 3, 0, _ | 0, 1, 1 | 1, 1, 1 | 2, 1, 1 | 3, 1, 1 => simp at hp
    | _ + 4, _, _ | _, _ + 2, _ | _, _, _ + 2 => omega
  cover_edges u _ v _ hadj := by
    rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
    match u, v with
    | 0, 1 | 1, 0 => exact ⟨0, by simp [Fin.ext_iff], by simp [Fin.ext_iff]⟩
    | 2, 3 | 3, 2 => exact ⟨1, by simp [Fin.ext_iff], by simp [Fin.ext_iff]⟩
    | 0, 0 | 0, 2 | 0, 3 | 1, 1 | 1, 2 | 1, 3 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 3 =>
      simp [cspGraph, disconnected2K2CSP] at hadj
    | _ + 4, _ | _, _ + 4 => omega

/-- Verification of the disconnected `2 * K₂` witness (`[P2-4]`): the empty-intersection `(T1)`
edge has `edgeRelCard = 81 > 27 = 3 ^ (2 * 1 + 1)`, while `theorem23_bcg_to_sdnnf` compiles
within `217` nodes and `648` edges. -/
theorem witness_disconnected_2K2 :
    disconnected2K2TD.width = 2 ∧
    disconnected2K2TD.bag ⟨0, Nat.zero_lt_two⟩ ∩ disconnected2K2TD.bag ⟨1, Nat.one_lt_two⟩ = ∅ ∧
    (bcgToBCT disconnected2K2CSP disconnected2K2TD).csp.edgeRelCard ⟨0, by omega⟩ ⟨1, by omega⟩ = 81 ∧
    3 ^ (2 * 1 + 1) <
      (bcgToBCT disconnected2K2CSP disconnected2K2TD).csp.edgeRelCard ⟨0, by omega⟩ ⟨1, by omega⟩ ∧
    (∃ (T' : Vtree 4) (D : MVNNF 4),
      T'.IsFull ∧ MVIsSmoothSDNNF T' D ∧
      (∀ τ, mvEval D τ = true ↔ disconnected2K2CSP.IsSolution τ) ∧
      D.size ≤ 217 ∧ D.numEdges ≤ 648) := by
  have hedge81 :
      (bcgToBCT disconnected2K2CSP disconnected2K2TD).csp.edgeRelCard ⟨0, by omega⟩ ⟨1, by omega⟩ = 81 := by
    decide
  have hd3 : disconnected2K2CSP.DomBounded 3 := fun i => by decide +revert
  rcases theorem23_bcg_to_sdnnf (tw := 1) (by omega) (Function.Embedding.refl (Fin 4))
      disconnected2K2CSP hd3 disconnected2K2TD (by decide) with ⟨T', D, hTf, hsm, hev, hsz, hed⟩
  refine ⟨by decide, by decide, hedge81, by omega, T', D, hTf, hsm, fun τ => ?_, by omega, by omega⟩
  rw [hev τ]
  exact ⟨fun ⟨σ, hsol, hag⟩ => (show σ = τ from funext hag) ▸ hsol, fun hsol => ⟨τ, hsol, fun _ => rfl⟩⟩

/-- **Section 6 Determinism Loss Under Forgetting Witness:** Forgetting a hidden variable `z₀ ∈ {0, 1}`
from the deterministic compiled SDNNF `compileBCT P` of a 2-variable BCT yields a non-deterministic
smooth SDNNF (`forgetVarsMVNNF`), formally witnessing Section 6 of Kučera (CP 2023). -/
theorem witness_sec6_forgetting_loses_determinism :
    let P : BCT 2 := mkBCT ⟨by omega, fun i => if i.val = 0 then none else some ⟨0, by omega⟩, rfl,
        fun i hi => ⟨⟨0, by omega⟩, by simp [hi], Nat.pos_of_ne_zero hi⟩⟩
      (fun i => if i.val = 0 then {0, 1} else {0}) (fun _ _ _ _ => true) (fun _ _ _ _ => rfl)
    let orig : Fin 1 ↪ Fin 2 := ⟨fun _ => ⟨1, by omega⟩, fun i j _ => Fin.ext (by omega)⟩
    MVIsDeterministic (compileBCT P) ∧ ¬ MVIsDeterministic (forgetVarsMVNNF (compileBCT P) orig) := by
  let P : BCT 2 := mkBCT ⟨by omega, fun i => if i.val = 0 then none else some ⟨0, by omega⟩, rfl,
      fun i hi => ⟨⟨0, by omega⟩, by simp [hi], Nat.pos_of_ne_zero hi⟩⟩
    (fun i => if i.val = 0 then {0, 1} else {0}) (fun _ _ _ _ => true) (fun _ _ _ _ => rfl)
  let orig : Fin 1 ↪ Fin 2 := ⟨fun _ => ⟨1, by omega⟩, fun i j _ => Fin.ext (by omega)⟩
  refine ⟨(lemmas11_13_compileBCT P).2.1, fun hdet => ?_⟩
  let D := forgetVarsMVNNF (compileBCT P) orig
  have hroot : D.nodes[D.root]? = some (.orNode [1, 2]) := by decide
  have hnd0 : D.nodes[0]? = some (.lit 0 0) := by decide
  have hnd1 : D.nodes[1]? = some (.orNode [0]) := by decide
  have hnd2 : D.nodes[2]? = some (.orNode [0]) := by decide
  have hev0 : mvEvalAt D.nodes (fun _ => 0) 0 = true := by rw [mvEvalAt_lit D.nodes _ hnd0]; rfl
  have hev1 : mvEvalAt D.nodes (fun _ => 0) 1 = true := by
    rw [mvEvalAt_orNode hnd1 (fun c hc => by simp at hc; omega)]; simp [hev0]
  have hev2 : mvEvalAt D.nodes (fun _ => 0) 2 = true := by
    rw [mvEvalAt_orNode hnd2 (fun c hc => by simp at hc; omega)]; simp [hev0]
  exact hdet D.root [1, 2] hroot ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (fun _ => 0) ⟨hev1, hev2⟩

/-! ## Section 3: Unified Paper Atlas Package -/

/-- Complete formalization atlas package for Kučera (CP 2023), *"Binary Constraint Trees and
Structured Decomposability"* (`doi:10.4230/LIPIcs.CP.2023.22`), bundling `Theorems 9, 14, 21, 23,
and 24`, Boolean `DM02`/`BF21` bridges, inline redundancy reduction, and all paper/boundary
witnesses. -/
structure Kucera23BCTStructuredDecompPackage : Prop where
  -- Theorem 9: BCT-to-SDNNF compilation with `(3m - 2)d + 1` nodes and `(2m - 1)d + s` edges.
  thm9_bct_to_sdnnf : ∀ {n m d : Nat} (hn : 0 < n) (orig : Fin n ↪ Fin m) (P : BCT m),
    P.csp.DomBounded d →
    let T' := restrictVtreeToOrig hn orig (bctVtree P.tree)
    let D := forgetVarsMVNNF (compileBCT P) orig
    T'.IsFull ∧ MVIsSmoothSDNNF T' D ∧
    (∀ τ : Fin n → Nat, mvEval D τ = true ↔
      ∃ σ : Fin m → Nat, P.csp.IsSolution σ ∧ ∀ j : Fin n, σ (orig j) = τ j) ∧
    D.size ≤ (3 * m - 2) * d + 1 ∧ D.numEdges ≤ (2 * m - 1) * d + P.treeRelSize
  -- Section 6 Determinism: Before forgetting, `compileBCT P` is deterministic.
  sec6_compileBCT_det : ∀ {m : Nat} (P : BCT m), MVIsDeterministic (compileBCT P)
  -- Theorems 14 & 21: Polynomial SDNNF-to-BCT equivalence with exact `CertSkeleton` bijection.
  thm14_21_sdnnf_to_bct : ∀ {n : Nat} {T : Vtree n} {D : MVNNF n} (hT : T.IsFull),
    MVIsSmoothSDNNF T D → MVNoConst D → MVNonEmptyOr D → mvVarsNNF D = Finset.univ →
    let P := sdnnfToBCT T D
    vtreeSize T = 2 * n - 1 ∧
    BCTConstraintRepresents (vtreeLeafEmbed T hT) P (fun τ => mvEval D τ = true) ∧
    (∑ k : Fin (vtreeSize T), (P.csp.dom k).card ≤ D.size) ∧
    Nonempty ({ σ : Fin (vtreeSize T) → Nat // P.csp.IsSolution σ } ≃ CertSkeleton T D)
  -- Theorem 24: Treewidth-parameterized BCG-to-BCT encoding (`m' ≤ 2m`, `|dom| ≤ d^(tw+1)`).
  thm24_bcg_to_bct : ∀ {n m d tw : Nat}, 0 < n → ∀ (orig : Fin n ↪ Fin m) (P : BinaryCSP m),
    P.DomBounded d → ∀ (TD : TreeDecomp (cspGraph P) Finset.univ), TD.width ≤ tw + 1 →
    ∃ (m' : Nat) (orig' : Fin n ↪ Fin m') (P' : BCT m'),
      m' ≤ 2 * m ∧ P'.csp.DomBounded (d ^ (tw + 1)) ∧
      BCTConstraintRepresents orig' P'
        (fun τ => ∃ σ : Fin m → Nat, P.IsSolution σ ∧ ∀ j : Fin n, σ (orig j) = τ j)
  -- Theorem 23: Per-component BCG-to-SDNNF compilation (`≤ 6md^(tw+1)+1` nodes, `≤ 6md^(2tw+1)` edges).
  thm23_bcg_to_sdnnf : ∀ {n m d tw : Nat}, 0 < n → ∀ (orig : Fin n ↪ Fin m) (P : BinaryCSP m),
    P.DomBounded d → ∀ (TD : TreeDecomp (cspGraph P) Finset.univ), TD.width ≤ tw + 1 →
    ∃ (T' : Vtree n) (D : MVNNF n),
      T'.IsFull ∧ MVIsSmoothSDNNF T' D ∧
      (∀ τ : Fin n → Nat, mvEval D τ = true ↔
        ∃ σ : Fin m → Nat, P.IsSolution σ ∧ ∀ j : Fin n, σ (orig j) = τ j) ∧
      D.size ≤ 6 * m * d ^ (tw + 1) + 1 ∧ D.numEdges ≤ 6 * m * d ^ (2 * tw + 1)
  -- Boolean `DM02`/`BF21` Bridge (Theorem 9): Boolean BCTs compile into `DM02.IsSDNNF` / `BF21.IsStructDDNNF`.
  bool_bridge_thm9 : ∀ {n m : Nat}, 0 < n → ∀ (orig : Fin n ↪ Fin m) (P : BCT m),
    (∀ i : Fin m, ∀ a ∈ P.csp.dom i, a < 2) →
    IsStructDDNNF (bctVtree P.tree) (mvToDM02 (compileBCT P)) ∧
    IsSDNNF (mvToDM02 (forgetVarsMVNNF (compileBCT P) orig))
  -- Boolean `DM02`/`BF21` Bridge (Theorem 14): Constant-free Boolean `IsSDNNF`s encode to `2n - 1` BCTs.
  bool_bridge_thm14 : ∀ {n : Nat} {T : Vtree n} {G : NNF n}, T.IsFull →
    IsSDNNF G → BinaryAndNNF G → RespectsVtree T G →
    (∀ (i : Nat) (b : Bool), G.nodes[i]? ≠ some (.const b)) →
    (∀ (i : Nat) (ks : List Nat), G.nodes[i]? = some (.orNode ks) → ks ≠ []) →
    varsNNF G = Finset.univ →
    ∑ k : Fin (vtreeSize T), ((sdnnfToBCT T (dm02ToMV G)).csp.dom k).card ≤ G.size
  -- Concrete Paper Examples (`Examples 2, 3/10, 25`): Verified on explicit finite instances.
  paper_examples :
    BCTConstraintRepresents example2_orig example2_notAlldiffBCT
      (fun τ => (∀ j : Fin 3, τ j ∈ ({0, 1, 2} : Finset Nat)) ∧ ¬ (τ 0 ≠ τ 1 ∧ τ 0 ≠ τ 2 ∧ τ 1 ≠ τ 2)) ∧
    (forgetVarsMVNNF (compileBCT example3_maxLtBCT) example3_orig).size ≤ 31 ∧
    IsIrredundantTD example25_td ∧ example25_td.width = 3
  -- Boundary Witnesses: Dead/live smoothness, cert-vs-model multiplicity, unreachable gate guard,
  -- disconnected `2 * K₂` blowup, and Section 6 determinism loss under forgetting.
  boundary_witnesses :
    (∃ D : MVNNF 2, ¬ MVIsSmooth D) ∧
    (∃ (T : Vtree 2) (D : MVNNF 2) (C₁ C₂ : Finset Nat),
      C₁ ≠ C₂ ∧ MVIsSmoothSDNNF T D ∧ MVIsMinimalCert D (fun _ => 0) C₁ ∧ MVIsMinimalCert D (fun _ => 0) C₂) ∧
    (∃ (P : BCT 2) (orig : Fin 1 ↪ Fin 2),
      MVIsDeterministic (compileBCT P) ∧ ¬ MVIsDeterministic (forgetVarsMVNNF (compileBCT P) orig))

/-- Master theorem assembling the complete `Kucera23BCTStructuredDecompPackage`. -/
theorem kucera23_bct_structured_decomp_atlas : Kucera23BCTStructuredDecompPackage where
  thm9_bct_to_sdnnf := fun hn orig P hd => by
    rcases theorem9_bctConstraint_to_sdnnf hn orig P hd with ⟨h1, h2, _, h3, h4, h5, _, _⟩
    exact ⟨h1, h2, h3, h4, h5⟩
  sec6_compileBCT_det := fun P => (lemmas11_13_compileBCT P).2.1
  thm14_21_sdnnf_to_bct := fun hT hsm hnc hneo hroot => by
    rcases theorem21_sdnnf_to_bct hT hsm hnc hneo hroot with ⟨h1, h2, h3, _, _, h6⟩
    exact ⟨h1, h2, h3, h6⟩
  thm24_bcg_to_bct := fun hn orig P hd TD htw => theorem24_bcg_to_bct hn orig P hd TD htw
  thm23_bcg_to_sdnnf := fun hn orig P hd TD htw => theorem23_bcg_to_sdnnf hn orig P hd TD htw
  bool_bridge_thm9 := fun hn orig P hbool => by
    rcases theorem9_bool_dm02_bridge hn orig P hbool with ⟨h1, _, h3, _, _, _, _⟩
    exact ⟨h1, h3⟩
  bool_bridge_thm14 := fun hT hs hbin hresp hnc hneo hroot =>
    (theorem14_bool_dm02_bridge hT hs hbin hresp hnc hneo hroot).2.1
  paper_examples :=
    ⟨example2_notAlldiff_spec, example3_maxLt_spec.2.2.1, example25_spec.1, example25_spec.2.1⟩
  boundary_witnesses :=
    ⟨⟨⟨[.const false, .lit 0 0, .lit 1 0, .andNode [1, 2], .orNode [0, 3]], 4⟩,
        witness_mixed_dead_live_smoothness.1⟩,
     by rcases witness_nondet_cert_vs_model.2.2.2.2.2.2.2.2.1 with ⟨C₁, C₂, hne, h1, h2⟩
        exact ⟨.node (.leaf 0) (.leaf 1),
          ⟨[.lit 0 0, .lit 1 0, .andNode [0, 1], .andNode [0, 1], .orNode [2, 3]], 4⟩,
          C₁, C₂, hne, witness_nondet_cert_vs_model.2.1, h1, h2⟩,
     ⟨mkBCT ⟨by omega, fun i => if i.val = 0 then none else some ⟨0, by omega⟩, rfl,
          fun i hi => ⟨⟨0, by omega⟩, by simp [hi], Nat.pos_of_ne_zero hi⟩⟩
        (fun i => if i.val = 0 then {0, 1} else {0}) (fun _ _ _ _ => true) (fun _ _ _ _ => rfl),
      ⟨fun _ => ⟨1, by omega⟩, fun i j _ => Fin.ext (by omega)⟩,
      witness_sec6_forgetting_loses_determinism⟩⟩

end PNP.Kucera23BCTStructuredDecompAtlas
