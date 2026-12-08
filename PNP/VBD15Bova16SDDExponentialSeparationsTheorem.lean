/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Bryant86CanonicityAndApplyCore
import PNP.Bryant86OBDDCore
import PNP.Bryant86OrderingSeparationTheorem
import PNP.DM02KnowledgeCompilationMapCore
import PNP.XCD12SDDCanonicityAndApplyCore

/-!
# Van den Broeck–Darwiche (`2015`) & Bova (`2016`) SDD Exponential Separation Theorems

This module formalizes two landmark exponential separation theorems for Sentential Decision Diagrams
(`SDD`) respecting variable trees (`Vtree`), directly building on the concrete compilation languages
and canonicity/compilation core of `PNP.DM02KnowledgeCompilationMapCore` and
`PNP.XCD12SDDCanonicityAndApplyCore`, and bridging Bryant's order-independent `HWB_n` lower bound
in `PNP.Bryant86OrderingSeparationTheorem`:

1. **Van den Broeck & Darwiche (*AAAI* '15, `doi:10.1609/aaai.v29i1.9423`, Thm 3 & Supp. Thms 6–7):**
   - **Theorem 3 (Same-Vtree Uncompressed vs. Compressed Exponential Separation):** for every
     `n ≥ 1`, over `3 * n + 1` variables and a fixed full valid vtree `vbdVtree n hn`, the Boolean
     function `vbdBaseFn n` (`f^b_n(x, y) = ⋁_{i < n} (x_i ∧ β_i(y))`) admits an **uncompressed**
     SDD respecting `vbdVtree n hn` of quadratic size `≤ 150 * n ^ 2`, yet **every compressed** SDD
     (trimmed or untrimmed) respecting `vbdVtree n hn` computing `vbdBaseFn n` has size `≥ 2 ^ n`.
   - **Supplementary Theorem 6 (Exponential Blowup of Conditioning `CD` on Compressed SDDs):**
     the companion function `vbdCompFn n` (`f^c_n`) admits an explicit **compressed, trimmed** SDD
     respecting `vbdVtree n hn` of quadratic size `≤ 150 * n ^ 2`, yet conditioning the single
     variable `z := true` yields `vbdBaseFn n`, forcing size `≥ 2 ^ n` in every compressed SDD
     respecting `vbdVtree n hn`.
   - **Supplementary Theorem 7 (Exponential Blowup of Bounded Conjunction / `APPLY` on Compressed
     SDDs):** conjoining the `≤ 150 * n ^ 2` compressed trimmed SDD for `vbdCompFn n` with the
     single literal `z` yields `vbdBaseFn n ∧ z`, which retains an uncompressed SDD of size
     `≤ 150 * n ^ 2` respecting `vbdVtree n hn`, yet forces size `≥ 2 ^ n` in **every** compressed
     SDD respecting `vbdVtree n hn`.
2. **Simone Bova (*AAAI* '16, `doi:10.1609/aaai.v30i1.10107`, `SDD_c <_s OBDD`):**
   - Using the Generalized Hidden Weighted Bit function `generalizedHWB n` on `2 * n` variables
     (`x_0..x_{n-1}`, `y_0..y_{n-1}`):
     - **Cubic Compressed Trimmed `SDD_c` Upper Bound (`bova16_ghwb_sddc_cubic_ub`):** for every
       `n ≥ 2`, `generalizedHWB n` admits a compressed, trimmed SDD respecting the balanced two-half
       vtree `bovaVtree n` of size `≤ 30 * n ^ 3`.
     - **Order-Independent Exponential `OBDD` Lower Bound (`bova16_ghwb_obdd_exp_lb`):** for EVERY
       `n` and EVERY variable ordering `π : Equiv.Perm (Fin (2 * n))`, restricting `y_j := true`
       projects any well-ordered OBDD for `generalizedHWB n` without size increase onto Bryant's
       verbatim `hwb n`, yielding `Nat.choose (n / 5) (n / 10) ≤ G.size` and `2 ^ (n / 6) ≤ G.size`.
     - **Strict Succinctness (`bova16_sddc_strictly_more_succinct_obdd`):** `SDD_c <_s OBDD` and
       `SDD <_s OBDD` in the Darwiche–Marquis polynomial succinctness preorder.

## Prior Art Credit & Scope Boundary

This formalization credits external mechanized results on general `d-DNNF` negation separation
(`complexitylib` `DDNNFNegation`) and arithmetic `DNNF` circuits (`alanoursland/arithmetic_ddnnf`),
and proves the distinct vtree-structured `SDD` separations of Van den Broeck–Darwiche (2015) and
Bova (2016) (`SDD_c <_s OBDD`, rather than `SDD` vs. `d-DNNF`).
-/

set_option autoImplicit false

namespace PNP.VBD15Bova16SDDExponentialSeparationsTheorem

open PNP.Bryant86OBDDCore
open PNP.Bryant86CanonicityAndApplyCore
open PNP.Bryant86OrderingSeparationTheorem
open PNP.DM02KnowledgeCompilationMapCore
open PNP.XCD12SDDCanonicityAndApplyCore

/-! ## Section 1: Reusable SDD Algebra (`mapVars`, Trivial Leaves & Partition Assembly) -/

/-- Renames leaf variables of a `Vtree m` along a variable embedding `ι : Fin m → Fin n`. -/
def mapVarsVtree {m n : Nat} (ι : Fin m → Fin n) : Vtree m → Vtree n
  | .leaf v => .leaf (ι v)
  | .node l r => .node (mapVarsVtree ι l) (mapVarsVtree ι r)

/-- Exact variable set of `mapVarsVtree ι v`. -/
theorem mapVarsVtree_vars {m n : Nat} (ι : Fin m → Fin n) (v : Vtree m) :
    (mapVarsVtree ι v).vars = v.vars.image ι := by
  induction v with
  | leaf w => simp [mapVarsVtree, Vtree.vars]
  | node l r ihl ihr => simp [mapVarsVtree, Vtree.vars, ihl, ihr, Finset.image_union]

/-- An injective variable embedding preserves `Vtree.IsValid`. -/
theorem mapVarsVtree_isValid {m n : Nat} {ι : Fin m → Fin n} (hι : Function.Injective ι)
    {v : Vtree m} (hv : v.IsValid) : (mapVarsVtree ι v).IsValid := by
  induction v with
  | leaf _ => trivial
  | node l r ihl ihr =>
    refine ⟨ihl hv.1, ihr hv.2.1, ?_⟩
    rw [mapVarsVtree_vars, mapVarsVtree_vars, Finset.disjoint_left]
    intro y hyL hyR
    rcases Finset.mem_image.1 hyL with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.1 hyR with ⟨b, hb, hab⟩
    exact Finset.disjoint_left.1 hv.2.2 ha ((hι hab.symm) ▸ hb)

/-- `mapVarsVtree` preserves `Vtree.Subtree`. -/
theorem mapVarsVtree_subtree {m n : Nat} (ι : Fin m → Fin n) {u v : Vtree m} (h : u.Subtree v) :
    (mapVarsVtree ι u).Subtree (mapVarsVtree ι v) := by
  induction v with
  | leaf _ => simp [Vtree.Subtree] at h; subst h; exact Vtree.Subtree.refl _
  | node l r ihl ihr =>
    rcases h with rfl | hl | hr
    · exact Vtree.Subtree.refl _
    · exact Or.inr (Or.inl (ihl hl))
    · exact Or.inr (Or.inr (ihr hr))

/-- Renames variables inside an `SDDNode m` along `ι : Fin m → Fin n`. -/
def mapVarsSDDNode {m n : Nat} (ι : Fin m → Fin n) : SDDNode m → SDDNode n
  | .const b => .const b
  | .lit v pos => .lit (ι v) pos
  | .decomp u elems => .decomp (mapVarsVtree ι u) elems

/-- Renames variables inside a concrete `SDD m` along `ι : Fin m → Fin n`. -/
def mapVarsSDD {m n : Nat} (ι : Fin m → Fin n) (G : SDD m) : SDD n :=
  ⟨G.nodes.map (mapVarsSDDNode ι), G.root⟩

/-- `mapVarsSDD` preserves SDD size identically. -/
theorem mapVarsSDD_size {m n : Nat} (ι : Fin m → Fin n) (G : SDD m) :
    (mapVarsSDD ι G).size = G.size := by
  have hD : ((G.nodes.map (mapVarsSDDNode ι)).map SDDNode.decompSize) =
      G.nodes.map SDDNode.decompSize := by
    rw [List.map_map]; apply List.map_congr_left; intro nd _
    cases nd <;> simp [mapVarsSDDNode, SDDNode.decompSize]
  unfold mapVarsSDD SDD.size SDD.nodeCount SDD.decompSize
  simp only [List.length_map, hD]

/-- Exact vertex evaluation of `mapVarsSDD ι G`. -/
theorem evalSDDAt_mapVars {m n : Nat} (ι : Fin m → Fin n) (nodes : List (SDDNode m))
    (x : Fin n → Bool) (i : Nat) :
    evalSDDAt (nodes.map (mapVarsSDDNode ι)) x i = evalSDDAt nodes (fun j => x (ι j)) i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [evalSDDAt, evalSDDAt, List.getElem?_map]
    cases hnd : nodes[i]? with
    | none => rfl
    | some nd =>
      simp only [Option.map_some]
      cases nd with
      | const _ | lit _ _ => rfl
      | decomp u elems =>
        simp only [mapVarsSDDNode]
        apply Bool.eq_iff_iff.2; simp only [List.any_eq_true]
        have hterm : ∀ e ∈ elems,
            ((if h1 : e.1 < i then evalSDDAt (nodes.map (mapVarsSDDNode ι)) x e.1 else false) &&
             (if h2 : e.2 < i then evalSDDAt (nodes.map (mapVarsSDDNode ι)) x e.2 else false)) =
            ((if h1 : e.1 < i then evalSDDAt nodes (fun j => x (ι j)) e.1 else false) &&
             (if h2 : e.2 < i then evalSDDAt nodes (fun j => x (ι j)) e.2 else false)) := fun e _ => by
          by_cases h1 : e.1 < i
          · by_cases h2 : e.2 < i
            · simp only [h1, h2, ↓reduceDIte, ih e.1 h1, ih e.2 h2]
            · simp [h1, h2]
          · simp [h1]
        exact ⟨fun ⟨e, he, hv⟩ => ⟨e, he, (hterm e he) ▸ hv⟩,
          fun ⟨e, he, hv⟩ => ⟨e, he, (hterm e he).symm ▸ hv⟩⟩

/-- Extends an assignment `x : Fin m → Bool` along an injective embedding `ι : Fin m → Fin n`. -/
noncomputable def extendAssign {m n : Nat} (ι : Fin m → Fin n) (x : Fin m → Bool) : Fin n → Bool :=
  fun k => if h : ∃ j : Fin m, ι j = k then x (Classical.choose h) else false

/-- `extendAssign ι x` agrees with `x` on the image of an injective map `ι`. -/
theorem extendAssign_apply {m n : Nat} {ι : Fin m → Fin n} (hι : Function.Injective ι)
    (x : Fin m → Bool) (j : Fin m) : extendAssign ι x (ι j) = x j := by
  unfold extendAssign
  have hex : ∃ j' : Fin m, ι j' = ι j := ⟨j, rfl⟩
  simp only [hex, ↓reduceDIte]
  exact congrArg x (hι (Classical.choose_spec hex))

/-- Full preservation specification of `mapVarsSDD`: an injective embedding preserves
`IsSDDRespecting`, `IsCompressedSDD`, `IsTrimmedSDD`, `size`, and pulls back evaluation via `ι`. -/
theorem mapVarsSDD_spec {m n : Nat} {ι : Fin m → Fin n} (hι : Function.Injective ι)
    {v : Vtree m} {G : SDD m} (h : IsSDDRespecting v G) :
    IsSDDRespecting (mapVarsVtree ι v) (mapVarsSDD ι G) ∧
    (IsCompressedSDD G → IsCompressedSDD (mapVarsSDD ι G)) ∧
    (IsTrimmedSDD G → IsTrimmedSDD (mapVarsSDD ι G)) ∧
    (mapVarsSDD ι G).size = G.size ∧
    ∀ x : Fin n → Bool, evalSDD (mapVarsSDD ι G) x = evalSDD G (fun j => x (ι j)) := by
  have hwf : (mapVarsSDD ι G).WellFormed := by
    refine ⟨by simpa [mapVarsSDD] using h.2.1.1, fun i u elems hnd e he => ?_⟩
    change (G.nodes.map (mapVarsSDDNode ι))[i]? = some (.decomp u elems) at hnd
    rw [List.getElem?_map] at hnd
    cases h0 : G.nodes[i]? with
    | none => simp [h0] at hnd
    | some nd =>
      simp only [h0, Option.map_some, Option.some.injEq] at hnd
      cases nd with
      | const _ | lit _ _ => simp [mapVarsSDDNode] at hnd
      | decomp u0 elems0 =>
        simp only [mapVarsSDDNode, SDDNode.decomp.injEq] at hnd
        obtain ⟨_, rfl⟩ := hnd; exact h.2.1.2 i u0 elems0 h0 e he
  have hresp : ∀ i (w : Vtree m), RespectsSubtree G.nodes w i →
      RespectsSubtree (G.nodes.map (mapVarsSDDNode ι)) (mapVarsVtree ι w) i := by
    intro i; induction i using Nat.strong_induction_on with
    | h i ih =>
      intro w hr; have hr' := hr; rw [RespectsSubtree] at hr'
      rw [RespectsSubtree, List.getElem?_map]
      cases h0 : G.nodes[i]? with
      | none => simp [h0] at hr'
      | some nd =>
        simp only [h0] at hr'; simp only [Option.map_some]
        cases nd with
        | const _ => trivial
        | lit var pos =>
          simp only [mapVarsSDDNode, mapVarsVtree_vars]; exact Finset.mem_image_of_mem ι hr'
        | decomp u elems =>
          rcases hr' with ⟨hsub, l, r, rfl, helems, hpart⟩
          simp only [mapVarsSDDNode]
          refine ⟨mapVarsVtree_subtree ι hsub, mapVarsVtree ι l, mapVarsVtree ι r, rfl, fun e he => ?_,
            ?_, ?_, ?_⟩
          · rcases helems e he with ⟨hp, hs, hpl, hsr⟩
            exact ⟨hp, hs, ih e.1 hp l hpl, ih e.2 hs r hsr⟩
          · intro e he; rcases hpart.1 e he with ⟨x, hx⟩
            refine ⟨extendAssign ι x, ?_⟩
            rw [evalSDDAt_mapVars]
            have hfn : (fun j => extendAssign ι x (ι j)) = x := funext (extendAssign_apply hι x)
            rwa [hfn]
          · intro a b hab x
            rw [evalSDDAt_mapVars, evalSDDAt_mapVars]
            exact hpart.2.1 a b hab (fun j => x (ι j))
          · intro x
            rcases hpart.2.2 (fun j => x (ι j)) with ⟨e, he, hx⟩
            exact ⟨e, he, by rw [evalSDDAt_mapVars]; exact hx⟩
  refine ⟨⟨mapVarsVtree_isValid hι h.1, hwf, hresp G.root v h.2.2⟩, ?_, ?_,
    mapVarsSDD_size ι G, fun x => evalSDDAt_mapVars ι G.nodes x G.root⟩
  · intro hcomp i u elems hnd a b hab
    change (G.nodes.map (mapVarsSDDNode ι))[i]? = some (.decomp u elems) at hnd
    rw [List.getElem?_map] at hnd
    cases h0 : G.nodes[i]? with
    | none => simp [h0] at hnd
    | some nd =>
      simp only [h0, Option.map_some, Option.some.injEq] at hnd
      cases nd with
      | const _ | lit _ _ => simp [mapVarsSDDNode] at hnd
      | decomp u0 elems0 =>
        simp only [mapVarsSDDNode, SDDNode.decomp.injEq] at hnd; obtain ⟨_, rfl⟩ := hnd
        rcases hcomp i u0 elems0 h0 a b hab with ⟨x, hx⟩
        refine ⟨extendAssign ι x, ?_⟩
        change evalSDDAt (G.nodes.map (mapVarsSDDNode ι)) _ _ ≠
          evalSDDAt (G.nodes.map (mapVarsSDDNode ι)) _ _
        rw [evalSDDAt_mapVars, evalSDDAt_mapVars]
        have hfn : (fun j => extendAssign ι x (ι j)) = x := funext (extendAssign_apply hι x)
        rwa [hfn]
  · intro htrim i u elems hnd
    change (G.nodes.map (mapVarsSDDNode ι))[i]? = some (.decomp u elems) at hnd
    rw [List.getElem?_map] at hnd
    cases h0 : G.nodes[i]? with
    | none => simp [h0] at hnd
    | some nd =>
      simp only [h0, Option.map_some, Option.some.injEq] at hnd
      cases nd with
      | const _ | lit _ _ => simp [mapVarsSDDNode] at hnd
      | decomp u0 elems0 =>
        simp only [mapVarsSDDNode, SDDNode.decomp.injEq] at hnd; obtain ⟨_, rfl⟩ := hnd
        rcases htrim i u0 elems0 h0 with ⟨hlen2, e, he, x, y, hxy⟩
        refine ⟨hlen2, e, he, extendAssign ι x, extendAssign ι y, ?_⟩
        change evalSDDAt (G.nodes.map (mapVarsSDDNode ι)) _ _ ≠
          evalSDDAt (G.nodes.map (mapVarsSDDNode ι)) _ _
        rw [evalSDDAt_mapVars, evalSDDAt_mapVars]
        have hfx : (fun j => extendAssign ι x (ι j)) = x := funext (extendAssign_apply hι x)
        have hfy : (fun j => extendAssign ι y (ι j)) = y := funext (extendAssign_apply hι y)
        rwa [hfx, hfy]

/-- `RespectsSubtree` is monotone upwards along `Vtree.Subtree`. -/
theorem respectsSubtree_of_subtree {n : Nat} {nodes : List (SDDNode n)} {u v : Vtree n} {i : Nat}
    (hsub : u.Subtree v) (h : RespectsSubtree nodes u i) : RespectsSubtree nodes v i := by
  have h' := h; rw [RespectsSubtree] at h'; rw [RespectsSubtree]
  cases hnd : nodes[i]? with
  | none => simp [hnd] at h'
  | some nd =>
    simp only [hnd] at h' ⊢
    cases nd with
    | const _ => trivial
    | lit var _ => exact hsub.vars_subset h'
    | decomp w elems =>
      rcases h' with ⟨hwu, l, r, rfl, helems, hpart⟩
      exact ⟨hwu.trans hsub, l, r, rfl, helems, hpart⟩

/-- Single-node constant SDD. -/
def sddConst (n : Nat) (b : Bool) : SDD n :=
  ⟨[.const b], 0⟩

/-- Single-node literal SDD. -/
def sddLit {n : Nat} (v : Fin n) (pos : Bool) : SDD n :=
  ⟨[.lit v pos], 0⟩

/-- Complete specification of `sddConst`. -/
theorem sddConst_spec {n : Nat} {v : Vtree n} (hv : v.IsValid) (b : Bool) :
    IsSDDRespecting v (sddConst n b) ∧ IsCompressedSDD (sddConst n b) ∧
    IsTrimmedSDD (sddConst n b) ∧ (sddConst n b).size = 1 ∧
    ∀ x : Fin n → Bool, evalSDD (sddConst n b) x = b := by
  refine ⟨⟨hv, ⟨by simp [sddConst], fun i _ _ hnd => by cases i <;> simp [sddConst] at hnd⟩,
    by rw [RespectsSubtree]; simp [sddConst]⟩,
    fun i _ _ hnd => by cases i <;> simp [sddConst] at hnd,
    fun i _ _ hnd => by cases i <;> simp [sddConst] at hnd,
    by simp [sddConst, SDD.size, SDD.nodeCount, SDD.decompSize, SDDNode.decompSize],
    fun x => evalSDDAt_const _ _ (show (sddConst n b).nodes[0]? = some (.const b) from rfl)⟩

/-- Complete specification of `sddLit`. -/
theorem sddLit_spec {n : Nat} {v : Vtree n} (hv : v.IsValid) {var : Fin n} (hvar : var ∈ v.vars)
    (pos : Bool) :
    IsSDDRespecting v (sddLit var pos) ∧ IsCompressedSDD (sddLit var pos) ∧
    IsTrimmedSDD (sddLit var pos) ∧ (sddLit var pos).size = 1 ∧
    ∀ x : Fin n → Bool, evalSDD (sddLit var pos) x = (if pos then x var else !x var) := by
  refine ⟨⟨hv, ⟨by simp [sddLit], fun i _ _ hnd => by cases i <;> simp [sddLit] at hnd⟩,
    by rw [RespectsSubtree]; simpa [sddLit] using hvar⟩,
    fun i _ _ hnd => by cases i <;> simp [sddLit] at hnd,
    fun i _ _ hnd => by cases i <;> simp [sddLit] at hnd,
    by simp [sddLit, SDD.size, SDD.nodeCount, SDD.decompSize, SDDNode.decompSize],
    fun x => evalSDDAt_lit _ _ (show (sddLit var pos).nodes[0]? = some (.lit var pos) from rfl)⟩

/-- Helper appending a list of `(primeSDD, subSDD)` pairs into a flat shifted node table and
collecting their shifted root index pairs. -/
def appendSDDPairs {n : Nat} (acc : List (SDDNode n)) :
    List (SDD n × SDD n) → List (SDDNode n) × List (Nat × Nat)
  | [] => (acc, [])
  | (P, S) :: rest =>
      let offP := acc.length
      let acc1 := acc ++ P.nodes.map (shiftSDDNode offP)
      let offS := acc1.length
      let acc2 := acc1 ++ S.nodes.map (shiftSDDNode offS)
      let (acc3, restElems) := appendSDDPairs acc2 rest
      (acc3, (offP + P.root, offS + S.root) :: restElems)

/-- **Disjoint-Table Partition Assembler:** combines a list of `(prime, sub)` SDDs respecting `l`
and `r` into a single root decomposition node respecting `.node l r`. -/
def assembleDecompSDD {n : Nat} (l r : Vtree n) (pairs : List (SDD n × SDD n)) : SDD n :=
  let (acc, elems) := appendSDDPairs [] pairs
  ⟨acc ++ [.decomp (.node l r) elems], acc.length⟩

/-- Helper lemma: shifting a node table preserves evaluation, `WellFormed`, `RespectsSubtree`,
`IsCompressedSDD`, and `IsTrimmedSDD` when appended after an existing prefix `acc`. -/
private theorem append_shifted_sdd_spec {n : Nat} (acc : List (SDDNode n)) (G : SDD n) :
    let off := acc.length
    let ns := acc ++ G.nodes.map (shiftSDDNode off)
    ns.length = off + G.nodes.length ∧
    (ns.map SDDNode.decompSize).sum = (acc.map SDDNode.decompSize).sum + G.decompSize ∧
    (∀ i, i < G.nodes.length → ∀ x, evalSDDAt ns x (off + i) = evalSDDAt G.nodes x i) ∧
    (∀ i u elems, off ≤ i → ns[i]? = some (.decomp u elems) →
      ∃ j, j < G.nodes.length ∧ i = off + j ∧ ∃ elems0, G.nodes[j]? = some (.decomp u elems0) ∧
        elems = elems0.map (fun e => (off + e.1, off + e.2))) ∧
    (∀ i, i < G.nodes.length → ∀ w : Vtree n, RespectsSubtree G.nodes w i →
      RespectsSubtree ns w (off + i)) := by
  let off := acc.length
  let ns := acc ++ G.nodes.map (shiftSDDNode off)
  have hgetS : ∀ j (hj : j < G.nodes.length), ns[off + j]? = some (shiftSDDNode off (G.nodes[j]'hj)) :=
    fun j hj => by
      simp only [ns, off, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some]
  have hshD : ((G.nodes.map (shiftSDDNode off)).map SDDNode.decompSize).sum = G.decompSize := by
    unfold SDD.decompSize; rw [List.map_map]; congr 1
    exact List.map_congr_left fun nd _ => by cases nd <;> simp [shiftSDDNode, SDDNode.decompSize]
  have heval : ∀ i, i < G.nodes.length → ∀ x, evalSDDAt ns x (off + i) = evalSDDAt G.nodes x i := by
    intro i; induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi x; rw [evalSDDAt, evalSDDAt, hgetS i hi, List.getElem?_eq_getElem hi]
      cases hgi : G.nodes[i]'hi with
      | const _ | lit _ _ => rfl
      | decomp u elems =>
        simp only [shiftSDDNode, List.any_map]
        have hterm : ∀ e ∈ elems,
            ((if h1 : off + e.1 < off + i then evalSDDAt ns x (off + e.1) else false) &&
             (if h2 : off + e.2 < off + i then evalSDDAt ns x (off + e.2) else false)) =
            ((if h1 : e.1 < i then evalSDDAt G.nodes x e.1 else false) &&
             (if h2 : e.2 < i then evalSDDAt G.nodes x e.2 else false)) := fun e _ => by
          by_cases h1 : e.1 < i
          · by_cases h2 : e.2 < i
            · have h1' : off + e.1 < off + i := by omega
              have h2' : off + e.2 < off + i := by omega
              simp only [h1, h2, h1', h2', ↓reduceDIte, ih e.1 h1 (Nat.lt_trans h1 hi) x,
                ih e.2 h2 (Nat.lt_trans h2 hi) x]
            · have h2' : ¬(off + e.2 < off + i) := by omega
              simp [h1, h2, h2']
          · have h1' : ¬(off + e.1 < off + i) := by omega
            simp [h1, h1']
        apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Function.comp_apply]
        exact ⟨fun ⟨e, he, hv⟩ => ⟨e, he, (hterm e he) ▸ hv⟩,
          fun ⟨e, he, hv⟩ => ⟨e, he, (hterm e he).symm ▸ hv⟩⟩
  have hdec : ∀ i u elems, off ≤ i → ns[i]? = some (.decomp u elems) →
      ∃ j, j < G.nodes.length ∧ i = off + j ∧ ∃ elems0, G.nodes[j]? = some (.decomp u elems0) ∧
        elems = elems0.map (fun e => (off + e.1, off + e.2)) := by
    intro i u elems hge hnd
    have hiLt : i < off + G.nodes.length := by
      by_contra h; rw [List.getElem?_eq_none (by simp [ns, off]; omega)] at hnd; cases hnd
    have hieq : i = off + (i - off) := by omega
    rw [hieq, hgetS (i - off) (by omega), Option.some.injEq] at hnd
    cases hgi : G.nodes[i - off]'(by omega) with
    | const _ | lit _ _ => rw [hgi] at hnd; simp [shiftSDDNode] at hnd
    | decomp u0 elems0 =>
      rw [hgi] at hnd; simp only [shiftSDDNode, SDDNode.decomp.injEq] at hnd; obtain ⟨rfl, rfl⟩ := hnd
      exact ⟨i - off, by omega, hieq, elems0, by rw [List.getElem?_eq_getElem (by omega), hgi], rfl⟩
  have hresp : ∀ i, i < G.nodes.length → ∀ w : Vtree n, RespectsSubtree G.nodes w i →
      RespectsSubtree ns w (off + i) := by
    intro i; induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi w hr; have hr' := hr; rw [RespectsSubtree, List.getElem?_eq_getElem hi] at hr'
      rw [RespectsSubtree, hgetS i hi]
      cases hgi : G.nodes[i]'hi with
      | const _ => trivial
      | lit _ _ => simp only [hgi] at hr'; exact hr'
      | decomp u elems =>
        simp only [hgi] at hr'; rcases hr' with ⟨hsub, l, r, rfl, helems, hpart⟩
        simp only [shiftSDDNode]
        refine ⟨hsub, l, r, rfl, fun e he => ?_, ?_, ?_, ?_⟩
        · rcases List.mem_map.1 he with ⟨e0, he0, rfl⟩
          rcases helems e0 he0 with ⟨hp, hs, hpl, hsr⟩
          exact ⟨by omega, by omega, ih e0.1 hp (Nat.lt_trans hp hi) l hpl,
            ih e0.2 hs (Nat.lt_trans hs hi) r hsr⟩
        · intro e he; rcases List.mem_map.1 he with ⟨e0, he0, rfl⟩
          rcases hpart.1 e0 he0 with ⟨x, hx⟩; rcases helems e0 he0 with ⟨hp, _, _, _⟩
          exact ⟨x, by rw [heval e0.1 (Nat.lt_trans hp hi) x]; exact hx⟩
        · intro a b hab x
          have ha0 : a.val < elems.length := by simpa using a.isLt
          have hb0 : b.val < elems.length := by simpa using b.isLt
          rcases helems elems[a.val] (List.getElem_mem ha0) with ⟨hpa, _, _, _⟩
          rcases helems elems[b.val] (List.getElem_mem hb0) with ⟨hpb, _, _, _⟩
          change ¬(evalSDDAt ns x ((elems.map fun e => (off + e.1, off + e.2))[a.val]'a.isLt).1 = true ∧
            evalSDDAt ns x ((elems.map fun e => (off + e.1, off + e.2))[b.val]'b.isLt).1 = true)
          rw [List.getElem_map, List.getElem_map]; dsimp only
          rw [heval _ (Nat.lt_trans hpa hi) x, heval _ (Nat.lt_trans hpb hi) x]
          exact hpart.2.1 ⟨a.val, ha0⟩ ⟨b.val, hb0⟩ hab x
        · intro x; rcases hpart.2.2 x with ⟨e0, he0, hx⟩; rcases helems e0 he0 with ⟨hp, _, _, _⟩
          exact ⟨(off + e0.1, off + e0.2), List.mem_map.2 ⟨e0, he0, rfl⟩,
            by rw [heval e0.1 (Nat.lt_trans hp hi) x]; exact hx⟩
  refine ⟨?_, ?_, heval, hdec, hresp⟩
  · change (acc ++ G.nodes.map (shiftSDDNode off)).length = off + G.nodes.length
    simp [off]
  · change ((acc ++ G.nodes.map (shiftSDDNode off)).map SDDNode.decompSize).sum =
      (acc.map SDDNode.decompSize).sum + G.decompSize
    rw [List.map_append, List.sum_append, hshD]

/-- Inductive invariant for `appendSDDPairs`. -/
private theorem appendSDDPairs_spec {n : Nat} {l r : Vtree n} (acc : List (SDDNode n))
    (pairs : List (SDD n × SDD n))
    (haccWf : ∀ (i : Nat) (u : Vtree n) (elems : List (Nat × Nat)),
      acc[i]? = some (.decomp u elems) → ∀ e ∈ elems, e.1 < i ∧ e.2 < i)
    (haccComp : ∀ (i : Nat) (u : Vtree n) (elems : List (Nat × Nat)),
      acc[i]? = some (.decomp u elems) →
      ∀ a b : Fin elems.length, a.val < b.val → ∃ x, evalSDDAt acc x elems[a].2 ≠ evalSDDAt acc x elems[b].2)
    (haccTrim : ∀ (i : Nat) (u : Vtree n) (elems : List (Nat × Nat)),
      acc[i]? = some (.decomp u elems) →
      2 ≤ elems.length ∧ ∃ e ∈ elems, ∃ x y, evalSDDAt acc x e.2 ≠ evalSDDAt acc y e.2)
    (hrespP : ∀ ps ∈ pairs, IsSDDRespecting l ps.1 ∧ IsSDDRespecting r ps.2)
    (hcompP : ∀ ps ∈ pairs, IsCompressedSDD ps.1 ∧ IsCompressedSDD ps.2)
    (htrimP : ∀ ps ∈ pairs, IsTrimmedSDD ps.1 ∧ IsTrimmedSDD ps.2) :
    let res := appendSDDPairs acc pairs
    (∃ ext, res.1 = acc ++ ext) ∧
    res.1.length + (res.1.map SDDNode.decompSize).sum =
      acc.length + (acc.map SDDNode.decompSize).sum +
        (pairs.map fun ps => ps.1.size + ps.2.size).sum ∧
    res.2.length = pairs.length ∧
    (∀ (i : Nat) (u : Vtree n) (elems : List (Nat × Nat)),
      res.1[i]? = some (.decomp u elems) → ∀ e ∈ elems, e.1 < i ∧ e.2 < i) ∧
    (∀ (i : Nat) (u : Vtree n) (elems : List (Nat × Nat)),
      res.1[i]? = some (.decomp u elems) →
      ∀ a b : Fin elems.length, a.val < b.val → ∃ x, evalSDDAt res.1 x elems[a].2 ≠ evalSDDAt res.1 x elems[b].2) ∧
    (∀ (i : Nat) (u : Vtree n) (elems : List (Nat × Nat)),
      res.1[i]? = some (.decomp u elems) →
      2 ≤ elems.length ∧ ∃ e ∈ elems, ∃ x y, evalSDDAt res.1 x e.2 ≠ evalSDDAt res.1 y e.2) ∧
    (∀ (k : Fin pairs.length) (hk : k.val < res.2.length),
      let e := res.2[k.val]'hk
      e.1 < res.1.length ∧ e.2 < res.1.length ∧
      RespectsSubtree res.1 l e.1 ∧ RespectsSubtree res.1 r e.2 ∧
      (∀ x, evalSDDAt res.1 x e.1 = evalSDD (pairs[k.val]'k.isLt).1 x) ∧
      (∀ x, evalSDDAt res.1 x e.2 = evalSDD (pairs[k.val]'k.isLt).2 x)) := by
  induction pairs generalizing acc with
  | nil =>
    refine ⟨⟨[], by simp [appendSDDPairs]⟩, by simp [appendSDDPairs], rfl, haccWf, haccComp, haccTrim,
      fun k => Fin.elim0 k⟩
  | cons ps rest ih =>
    rcases ps with ⟨P, S⟩
    have hPSr := hrespP (P, S) (List.mem_cons_self ..); dsimp only at hPSr
    have hPSc := hcompP (P, S) (List.mem_cons_self ..); dsimp only at hPSc
    have hPSt := htrimP (P, S) (List.mem_cons_self ..); dsimp only at hPSt
    have hstepOne : ∀ (base : List (SDDNode n)) (G : SDD n),
        (∀ (i : Nat) (u : Vtree n) (elems : List (Nat × Nat)),
          base[i]? = some (.decomp u elems) → ∀ e ∈ elems, e.1 < i ∧ e.2 < i) →
        (∀ (i : Nat) (u : Vtree n) (elems : List (Nat × Nat)),
          base[i]? = some (.decomp u elems) →
          ∀ a b : Fin elems.length, a.val < b.val → ∃ x, evalSDDAt base x elems[a].2 ≠ evalSDDAt base x elems[b].2) →
        (∀ (i : Nat) (u : Vtree n) (elems : List (Nat × Nat)),
          base[i]? = some (.decomp u elems) →
          2 ≤ elems.length ∧ ∃ e ∈ elems, ∃ x y, evalSDDAt base x e.2 ≠ evalSDDAt base y e.2) →
        G.WellFormed → IsCompressedSDD G → IsTrimmedSDD G →
        let ns := base ++ G.nodes.map (shiftSDDNode base.length)
        (∀ (i : Nat) (u : Vtree n) (elems : List (Nat × Nat)),
          ns[i]? = some (.decomp u elems) → ∀ e ∈ elems, e.1 < i ∧ e.2 < i) ∧
        (∀ (i : Nat) (u : Vtree n) (elems : List (Nat × Nat)),
          ns[i]? = some (.decomp u elems) →
          ∀ a b : Fin elems.length, a.val < b.val → ∃ x, evalSDDAt ns x elems[a].2 ≠ evalSDDAt ns x elems[b].2) ∧
        (∀ (i : Nat) (u : Vtree n) (elems : List (Nat × Nat)),
          ns[i]? = some (.decomp u elems) →
          2 ≤ elems.length ∧ ∃ e ∈ elems, ∃ x y, evalSDDAt ns x e.2 ≠ evalSDDAt ns y e.2) := by
      intro base G hbw hbc hbt hgw hgc hgt
      rcases append_shifted_sdd_spec base G with ⟨_, _, hevG, hdecG, _⟩
      set ns := base ++ G.nodes.map (shiftSDDNode base.length)
      refine ⟨fun i u elems hnd e he => ?_, fun i u elems hnd a b hab => ?_, fun i u elems hnd => ?_⟩
      · by_cases hi : i < base.length
        · rw [List.getElem?_append_left hi] at hnd; exact hbw i u elems hnd e he
        · rcases hdecG i u elems (by omega) hnd with ⟨j, _, rfl, elems0, hnd0, rfl⟩
          rcases List.mem_map.1 he with ⟨e0, he0, rfl⟩
          have := hgw.2 j u elems0 hnd0 e0 he0; omega
      · by_cases hi : i < base.length
        · rw [List.getElem?_append_left hi] at hnd
          rcases hbc i u elems hnd a b hab with ⟨x, hx⟩
          have ha := (hbw i u elems hnd elems[a] (List.getElem_mem a.isLt)).2
          have hb := (hbw i u elems hnd elems[b] (List.getElem_mem b.isLt)).2
          exact ⟨x, by rw [evalSDDAt_append_prefix base _ x _ (Nat.lt_trans ha hi),
            evalSDDAt_append_prefix base _ x _ (Nat.lt_trans hb hi)]; exact hx⟩
        · rcases hdecG i u elems (by omega) hnd with ⟨j, hj, rfl, elems0, hnd0, rfl⟩
          have ha0 : a.val < elems0.length := by simpa using a.isLt
          have hb0 : b.val < elems0.length := by simpa using b.isLt
          rcases hgc j u elems0 hnd0 ⟨a.val, ha0⟩ ⟨b.val, hb0⟩ hab with ⟨x, hx⟩
          have hsa := (hgw.2 j u elems0 hnd0 elems0[a.val] (List.getElem_mem ha0)).2
          have hsb := (hgw.2 j u elems0 hnd0 elems0[b.val] (List.getElem_mem hb0)).2
          refine ⟨x, ?_⟩
          change evalSDDAt ns x ((elems0.map fun e => (base.length + e.1, base.length + e.2))[a.val]'a.isLt).2 ≠
            evalSDDAt ns x ((elems0.map fun e => (base.length + e.1, base.length + e.2))[b.val]'b.isLt).2
          rw [List.getElem_map, List.getElem_map]; dsimp only
          rw [hevG _ (Nat.lt_trans hsa hj) x, hevG _ (Nat.lt_trans hsb hj) x]; exact hx
      · by_cases hi : i < base.length
        · rw [List.getElem?_append_left hi] at hnd
          rcases hbt i u elems hnd with ⟨hlen2, e, he, x, y, hxy⟩
          have hse := (hbw i u elems hnd e he).2
          exact ⟨hlen2, e, he, x, y, by rw [evalSDDAt_append_prefix base _ x _ (Nat.lt_trans hse hi),
            evalSDDAt_append_prefix base _ y _ (Nat.lt_trans hse hi)]; exact hxy⟩
        · rcases hdecG i u elems (by omega) hnd with ⟨j, hj, rfl, elems0, hnd0, rfl⟩
          rcases hgt j u elems0 hnd0 with ⟨hlen2, e, he, x, y, hxy⟩
          have hse := (hgw.2 j u elems0 hnd0 e he).2
          refine ⟨by simpa using hlen2, (base.length + e.1, base.length + e.2),
            List.mem_map.2 ⟨e, he, rfl⟩, x, y, ?_⟩
          change evalSDDAt ns x (base.length + e.2) ≠ evalSDDAt ns y (base.length + e.2)
          rw [hevG _ (Nat.lt_trans hse hj) x, hevG _ (Nat.lt_trans hse hj) y]; exact hxy
    let offP := acc.length
    let acc1 := acc ++ P.nodes.map (shiftSDDNode offP)
    let offS := acc1.length
    let acc2 := acc1 ++ S.nodes.map (shiftSDDNode offS)
    have hPsp := append_shifted_sdd_spec acc P
    have hSsp := append_shifted_sdd_spec acc1 S
    obtain ⟨h1w, h1c, h1t⟩ := hstepOne acc P haccWf haccComp haccTrim hPSr.1.2.1 hPSc.1 hPSt.1
    obtain ⟨h2w, h2c, h2t⟩ := hstepOne acc1 S h1w h1c h1t hPSr.2.2.1 hPSc.2 hPSt.2
    have hih := ih acc2 h2w h2c h2t
      (fun q hq => hrespP q (List.mem_cons_of_mem _ hq))
      (fun q hq => hcompP q (List.mem_cons_of_mem _ hq))
      (fun q hq => htrimP q (List.mem_cons_of_mem _ hq))
    rcases hres : appendSDDPairs acc2 rest with ⟨acc3, elems3⟩
    rw [hres] at hih
    rcases hih with ⟨⟨ext3, hext3⟩, hsz3, hlen3, hwf3, hcomp3, htrim3, hmem3⟩
    dsimp only at hext3 hsz3 hlen3 hwf3 hcomp3 htrim3 hmem3
    have hstepA : appendSDDPairs acc ((P, S) :: rest) =
        (acc3, (offP + P.root, offS + S.root) :: elems3) := by
      simp only [appendSDDPairs]
      change (let (a3, r3) := appendSDDPairs acc2 rest; (a3, (offP + P.root, offS + S.root) :: r3)) = _
      rw [hres]
    rw [hstepA]; dsimp only
    have hPsize : P.size = P.nodes.length + P.decompSize := rfl
    have hSsize : S.size = S.nodes.length + S.decompSize := rfl
    have h1len : acc1.length = offP + P.nodes.length := hPsp.1
    have h1d : (acc1.map SDDNode.decompSize).sum = (acc.map SDDNode.decompSize).sum + P.decompSize := hPsp.2.1
    have h2len : acc2.length = offS + S.nodes.length := hSsp.1
    have h2d : (acc2.map SDDNode.decompSize).sum = (acc1.map SDDNode.decompSize).sum + S.decompSize := hSsp.2.1
    have hszStep : acc2.length + (acc2.map SDDNode.decompSize).sum =
        acc.length + (acc.map SDDNode.decompSize).sum + (P.size + S.size) := by omega
    refine ⟨⟨P.nodes.map (shiftSDDNode offP) ++ S.nodes.map (shiftSDDNode offS) ++ ext3,
        by rw [hext3]; simp [acc2, acc1, List.append_assoc]⟩,
      by simp only [List.map_cons, List.sum_cons]; omega,
      by simp [hlen3], hwf3, hcomp3, htrim3, fun k hk => ?_⟩
    rcases k with ⟨idx, hidx⟩
    cases idx with
    | zero =>
      have hpLt1 : offP + P.root < acc1.length := by have := hPSr.1.2.1.1; omega
      have hsLt2 : offS + S.root < acc2.length := by have := hPSr.2.2.1.1; omega
      have hpLt2 : offP + P.root < acc2.length := by omega
      have hacc3Eq1 : acc3 = acc1 ++ (S.nodes.map (shiftSDDNode offS) ++ ext3) := by
        rw [hext3]; simp [acc2, List.append_assoc]
      change (offP + P.root) < acc3.length ∧ (offS + S.root) < acc3.length ∧
        RespectsSubtree acc3 l (offP + P.root) ∧ RespectsSubtree acc3 r (offS + S.root) ∧
        (∀ x, evalSDDAt acc3 x (offP + P.root) = evalSDD P x) ∧
        (∀ x, evalSDDAt acc3 x (offS + S.root) = evalSDD S x)
      refine ⟨by rw [hext3, List.length_append]; omega, by rw [hext3, List.length_append]; omega,
        ?_, ?_, fun x => ?_, fun x => ?_⟩
      · rw [hacc3Eq1]
        exact (hPsp.2.2.2.2 P.root hPSr.1.2.1.1 l hPSr.1.2.2).append_prefix hpLt1
      · rw [hext3]
        exact (hSsp.2.2.2.2 S.root hPSr.2.2.1.1 r hPSr.2.2.2).append_prefix hsLt2
      · rw [hacc3Eq1, evalSDDAt_append_prefix acc1 _ x _ hpLt1]
        exact hPsp.2.2.1 P.root hPSr.1.2.1.1 x
      · rw [hext3, evalSDDAt_append_prefix acc2 _ x _ hsLt2]
        exact hSsp.2.2.1 S.root hPSr.2.2.1.1 x
    | succ idx' =>
      exact hmem3 ⟨idx', Nat.lt_of_succ_lt_succ hidx⟩ (Nat.lt_of_succ_lt_succ hk)

/-- **Master Specification of `assembleDecompSDD`:** assembles `(prime, sub)` pairs into a single
root decomposition node respecting `.node l r`, preserving compression and trimming whenever the
subs are pairwise distinct and at least one sub is non-constant! -/
theorem assembleDecompSDD_spec {n : Nat} {l r : Vtree n} (hvlr : (Vtree.node l r).IsValid)
    (pairs : List (SDD n × SDD n))
    (hrespP : ∀ ps ∈ pairs, IsSDDRespecting l ps.1 ∧ IsSDDRespecting r ps.2)
    (hcompP : ∀ ps ∈ pairs, IsCompressedSDD ps.1 ∧ IsCompressedSDD ps.2)
    (htrimP : ∀ ps ∈ pairs, IsTrimmedSDD ps.1 ∧ IsTrimmedSDD ps.2)
    (hcons : ∀ ps ∈ pairs, ∃ x, evalSDD ps.1 x = true)
    (hexcl : ∀ a b : Fin pairs.length, a.val < b.val →
      ∀ x, ¬(evalSDD pairs[a].1 x = true ∧ evalSDD pairs[b].1 x = true))
    (hexh : ∀ x : Fin n → Bool, ∃ ps ∈ pairs, evalSDD ps.1 x = true) :
    let G := assembleDecompSDD l r pairs
    IsSDDRespecting (.node l r) G ∧
    G.size = 1 + pairs.length + (pairs.map fun ps => ps.1.size + ps.2.size).sum ∧
    (∀ x, evalSDD G x = pairs.any (fun ps => evalSDD ps.1 x && evalSDD ps.2 x)) ∧
    ((∀ a b : Fin pairs.length, a.val < b.val →
        ∃ x, evalSDD pairs[a].2 x ≠ evalSDD pairs[b].2 x) → IsCompressedSDD G) ∧
    ((2 ≤ pairs.length ∧ ∃ ps ∈ pairs, ∃ x y, evalSDD ps.2 x ≠ evalSDD ps.2 y) →
        IsTrimmedSDD G) := by
  have happ := appendSDDPairs_spec ([] : List (SDDNode n)) pairs
    (by intro _ _ _ h; cases h) (by intro _ _ _ h; cases h) (by intro _ _ _ h; cases h)
    hrespP hcompP htrimP
  rcases hres : appendSDDPairs [] pairs with ⟨acc, elems⟩
  rw [hres] at happ
  rcases happ with ⟨_, hsz, hlenE, hwfA, hcompA, htrimA, hmemA⟩
  dsimp only at hsz hlenE hwfA hcompA htrimA hmemA
  simp only [List.length_nil, List.map_nil, List.sum_nil, Nat.zero_add] at hsz
  let ns := acc ++ [SDDNode.decomp (.node l r) elems]
  have hGeq : assembleDecompSDD l r pairs = ⟨ns, acc.length⟩ := by simp [assembleDecompSDD, hres, ns]
  have hgetRoot : ns[acc.length]? = some (.decomp (.node l r) elems) := by simp [ns]
  have hltRoot : ∀ e ∈ elems, e.1 < acc.length ∧ e.2 < acc.length := fun e he => by
    rcases List.getElem_of_mem he with ⟨k, hk, rfl⟩
    have hm := hmemA ⟨k, by omega⟩ hk; exact ⟨hm.1, hm.2.1⟩
  have hwf : (assembleDecompSDD l r pairs).WellFormed := by
    rw [hGeq]; refine ⟨by simp [ns], fun i u es hnd e he => ?_⟩
    by_cases hi : i < acc.length
    · rw [List.getElem?_append_left hi] at hnd; exact hwfA i u es hnd e he
    · have hieq : i = acc.length := by
        by_contra hne; rw [List.getElem?_eq_none (by simp [ns]; omega)] at hnd; cases hnd
      subst hieq; rw [hgetRoot, Option.some.injEq, SDDNode.decomp.injEq] at hnd
      obtain ⟨_, rfl⟩ := hnd; exact hltRoot e he
  have hrespRoot : RespectsSubtree ns (.node l r) acc.length := by
    rw [RespectsSubtree, hgetRoot]
    refine ⟨Vtree.Subtree.refl _, l, r, rfl, fun e he => ?_, ?_, ?_, ?_⟩
    · rcases List.getElem_of_mem he with ⟨k, hk, rfl⟩
      have hm := hmemA ⟨k, by omega⟩ hk
      exact ⟨hm.1, hm.2.1, hm.2.2.1.append_prefix hm.1, hm.2.2.2.1.append_prefix hm.2.1⟩
    · intro e he; rcases List.getElem_of_mem he with ⟨k, hk, rfl⟩
      have hkP : k < pairs.length := by omega
      have hm := hmemA ⟨k, hkP⟩ hk
      rcases hcons pairs[k] (List.getElem_mem hkP) with ⟨x, hx⟩
      exact ⟨x, by rw [evalSDDAt_append_prefix acc _ x _ hm.1, hm.2.2.2.2.1 x]; exact hx⟩
    · intro a b hab x
      have haP : a.val < pairs.length := by omega
      have hbP : b.val < pairs.length := by omega
      have hma := hmemA ⟨a.val, haP⟩ a.isLt
      have hmb := hmemA ⟨b.val, hbP⟩ b.isLt
      change ¬(evalSDDAt ns x (elems[a.val]'a.isLt).1 = true ∧ evalSDDAt ns x (elems[b.val]'b.isLt).1 = true)
      rw [evalSDDAt_append_prefix acc _ x _ hma.1, evalSDDAt_append_prefix acc _ x _ hmb.1,
        hma.2.2.2.2.1 x, hmb.2.2.2.2.1 x]
      exact hexcl ⟨a.val, haP⟩ ⟨b.val, hbP⟩ hab x
    · intro x; rcases hexh x with ⟨ps, hps, hx⟩
      rcases List.getElem_of_mem hps with ⟨k, hk, rfl⟩
      have hkE : k < elems.length := by omega
      have hm := hmemA ⟨k, hk⟩ hkE
      exact ⟨elems[k], List.getElem_mem hkE,
        by rw [evalSDDAt_append_prefix acc _ x _ hm.1, hm.2.2.2.2.1 x]; exact hx⟩
  have hszG : (assembleDecompSDD l r pairs).size =
      1 + pairs.length + (pairs.map fun ps => ps.1.size + ps.2.size).sum := by
    rw [hGeq]; change ns.length + (ns.map SDDNode.decompSize).sum = _
    simp only [ns, List.length_append, List.length_singleton, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, SDDNode.decompSize, hlenE]
    omega
  have hevG : ∀ x, evalSDD (assembleDecompSDD l r pairs) x =
      pairs.any (fun ps => evalSDD ps.1 x && evalSDD ps.2 x) := fun x => by
    rw [hGeq]; change evalSDDAt ns x acc.length = _
    rw [evalSDDAt_decomp hgetRoot hltRoot]
    apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.and_eq_true]
    constructor
    · rintro ⟨e, he, hp, hs⟩; rcases List.getElem_of_mem he with ⟨k, hk, rfl⟩
      have hkP : k < pairs.length := by omega
      have hm := hmemA ⟨k, hkP⟩ hk
      rw [evalSDDAt_append_prefix acc _ x _ hm.1, hm.2.2.2.2.1 x] at hp
      rw [evalSDDAt_append_prefix acc _ x _ hm.2.1, hm.2.2.2.2.2 x] at hs
      exact ⟨pairs[k], List.getElem_mem hkP, hp, hs⟩
    · rintro ⟨ps, hps, hp, hs⟩; rcases List.getElem_of_mem hps with ⟨k, hk, rfl⟩
      have hkE : k < elems.length := by omega
      have hm := hmemA ⟨k, hk⟩ hkE
      refine ⟨elems[k], List.getElem_mem hkE, ?_, ?_⟩
      · rw [evalSDDAt_append_prefix acc _ x _ hm.1, hm.2.2.2.2.1 x]; exact hp
      · rw [evalSDDAt_append_prefix acc _ x _ hm.2.1, hm.2.2.2.2.2 x]; exact hs
  refine ⟨⟨hvlr, hwf, by rw [hGeq]; exact hrespRoot⟩, hszG, hevG, ?_, ?_⟩
  · intro hdist; rw [hGeq]; intro i u es hnd a b hab
    by_cases hi : i < acc.length
    · rw [List.getElem?_append_left hi] at hnd
      rcases hcompA i u es hnd a b hab with ⟨x, hx⟩
      have ha := (hwfA i u es hnd es[a] (List.getElem_mem a.isLt)).2
      have hb := (hwfA i u es hnd es[b] (List.getElem_mem b.isLt)).2
      exact ⟨x, by change evalSDDAt ns x _ ≠ evalSDDAt ns x _; rw [
        evalSDDAt_append_prefix acc _ x _ (Nat.lt_trans ha hi),
        evalSDDAt_append_prefix acc _ x _ (Nat.lt_trans hb hi)]; exact hx⟩
    · have hieq : i = acc.length := by
        by_contra hne; rw [List.getElem?_eq_none (by simp [ns]; omega)] at hnd; cases hnd
      subst hieq; rw [hgetRoot, Option.some.injEq, SDDNode.decomp.injEq] at hnd
      obtain ⟨_, rfl⟩ := hnd
      have haP : a.val < pairs.length := by omega
      have hbP : b.val < pairs.length := by omega
      have hma := hmemA ⟨a.val, haP⟩ a.isLt; have hmb := hmemA ⟨b.val, hbP⟩ b.isLt
      rcases hdist ⟨a.val, haP⟩ ⟨b.val, hbP⟩ hab with ⟨x, hx⟩
      exact ⟨x, by
        change evalSDDAt ns x (elems[a.val]'a.isLt).2 ≠ evalSDDAt ns x (elems[b.val]'b.isLt).2
        rw [evalSDDAt_append_prefix acc _ x _ hma.2.1, evalSDDAt_append_prefix acc _ x _ hmb.2.1,
          hma.2.2.2.2.2 x, hmb.2.2.2.2.2 x]; exact hx⟩
  · rintro ⟨hlen2, ps, hps, x, y, hxy⟩; rw [hGeq]; intro i u es hnd
    by_cases hi : i < acc.length
    · rw [List.getElem?_append_left hi] at hnd
      rcases htrimA i u es hnd with ⟨hl, e, he, x0, y0, hxy0⟩
      have hse := (hwfA i u es hnd e he).2
      exact ⟨hl, e, he, x0, y0, by
        change evalSDDAt ns x0 _ ≠ evalSDDAt ns y0 _
        rw [evalSDDAt_append_prefix acc _ x0 _ (Nat.lt_trans hse hi),
          evalSDDAt_append_prefix acc _ y0 _ (Nat.lt_trans hse hi)]; exact hxy0⟩
    · have hieq : i = acc.length := by
        by_contra hne; rw [List.getElem?_eq_none (by simp [ns]; omega)] at hnd; cases hnd
      subst hieq; rw [hgetRoot, Option.some.injEq, SDDNode.decomp.injEq] at hnd
      obtain ⟨_, rfl⟩ := hnd
      rcases List.getElem_of_mem hps with ⟨k, hk, rfl⟩
      have hkE : k < elems.length := by omega
      have hm := hmemA ⟨k, hk⟩ hkE
      refine ⟨by omega, elems[k], List.getElem_mem hkE, x, y, ?_⟩
      change evalSDDAt ns x (elems[k]'hkE).2 ≠ evalSDDAt ns y (elems[k]'hkE).2
      rw [evalSDDAt_append_prefix acc _ x _ hm.2.1, evalSDDAt_append_prefix acc _ y _ hm.2.1,
        hm.2.2.2.2.2 x, hm.2.2.2.2.2 y]; exact hxy

/-! ## Section 2: Van den Broeck & Darwiche (`AAAI` '15) — Theorems 3, Supp. 6 & Supp. 7 -/

/-- Index of variable `x_i` (`0 ≤ i < n`) inside the `3 * n + 1` VBD variable space. -/
def vbdX {n : Nat} (i : Fin n) : Fin (3 * n + 1) := ⟨i.val, by omega⟩

/-- Index of variable `y_i` (`0 ≤ i < n`) inside the `3 * n + 1` VBD variable space. -/
def vbdY {n : Nat} (i : Fin n) : Fin (3 * n + 1) := ⟨n + i.val, by omega⟩

/-- Index of the conditioning / conjunction switch variable `z` (`2 * n`). -/
def vbdZ (n : Nat) : Fin (3 * n + 1) := ⟨2 * n, by omega⟩

/-- Index of variable `w_i` (`0 ≤ i < n`) at `2 * n + 1 + i`. -/
def vbdW {n : Nat} (i : Fin n) : Fin (3 * n + 1) := ⟨2 * n + 1 + i.val, by omega⟩

/-- Right-subtree variable embedding `R = {z, w_0, ..., w_{n-1}}` from `Fin (n + 1)`. -/
def vbdR {n : Nat} (j : Fin (n + 1)) : Fin (3 * n + 1) := ⟨2 * n + j.val, by omega⟩

/-- `vbdX`, `vbdY`, and `vbdR` are all injective variable embeddings. -/
theorem vbd_injective (n : Nat) :
    Function.Injective (@vbdX n) ∧ Function.Injective (@vbdY n) ∧ Function.Injective (@vbdR n) :=
  ⟨fun a b h => Fin.ext (by simpa [vbdX] using congrArg Fin.val h),
   fun a b h => Fin.ext (by have := congrArg Fin.val h; simp [vbdY] at this; omega),
   fun a b h => Fin.ext (by have := congrArg Fin.val h; simp [vbdR] at this; omega)⟩

/-- Left-left VBD vtree `vA` over `x_0..x_{n-1}`. -/
def vbdVA (n : Nat) (hn : 0 < n) : Vtree (3 * n + 1) :=
  mapVarsVtree vbdX (rightLinearVtree (Equiv.refl (Fin n)) hn)

/-- Left-right VBD vtree `vB` over `y_0..y_{n-1}`. -/
def vbdVB (n : Nat) (hn : 0 < n) : Vtree (3 * n + 1) :=
  mapVarsVtree vbdY (rightLinearVtree (Equiv.refl (Fin n)) hn)

/-- Right VBD vtree `vR` over `z, w_0..w_{n-1}`. -/
def vbdVR (n : Nat) : Vtree (3 * n + 1) :=
  mapVarsVtree vbdR (rightLinearVtree (Equiv.refl (Fin (n + 1))) (Nat.succ_pos n))

/-- Combined left VBD vtree `vL = .node vA vB` over `{x_0..x_{n-1}, y_0..y_{n-1}}`. -/
def vbdVL (n : Nat) (hn : 0 < n) : Vtree (3 * n + 1) :=
  .node (vbdVA n hn) (vbdVB n hn)

/-- Full VBD '15 vtree `((vA, vB), vR)` over all `3 * n + 1` variables. -/
def vbdVtree (n : Nat) (hn : 0 < n) : Vtree (3 * n + 1) :=
  .node (vbdVL n hn) (vbdVR n)

/-- Exact variable sets of `vbdVA`, `vbdVB`, `vbdVR` and fullness of `vbdVtree`. -/
theorem vbdVtree_spec (n : Nat) (hn : 0 < n) :
    (vbdVA n hn).vars = Finset.univ.filter (fun v : Fin (3 * n + 1) => v.val < n) ∧
    (vbdVB n hn).vars = Finset.univ.filter (fun v : Fin (3 * n + 1) => n ≤ v.val ∧ v.val < 2 * n) ∧
    (vbdVR n).vars = Finset.univ.filter (fun v : Fin (3 * n + 1) => 2 * n ≤ v.val) ∧
    (vbdVtree n hn).IsFull := by
  have hA : (vbdVA n hn).vars = Finset.univ.filter (fun v : Fin (3 * n + 1) => v.val < n) := by
    rw [vbdVA, mapVarsVtree_vars, (rightLinearVtree_spec (Equiv.refl (Fin n)) hn).1.2]
    ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨i, hi⟩ => by subst hi; exact i.isLt, fun hv => ⟨⟨v.val, hv⟩, Fin.ext rfl⟩⟩
  have hB : (vbdVB n hn).vars =
      Finset.univ.filter (fun v : Fin (3 * n + 1) => n ≤ v.val ∧ v.val < 2 * n) := by
    rw [vbdVB, mapVarsVtree_vars, (rightLinearVtree_spec (Equiv.refl (Fin n)) hn).1.2]
    ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨i, hi⟩ => by subst hi; simp [vbdY]; omega,
      fun ⟨h1, h2⟩ => ⟨⟨v.val - n, by omega⟩, Fin.ext (by simp [vbdY]; omega)⟩⟩
  have hR : (vbdVR n).vars = Finset.univ.filter (fun v : Fin (3 * n + 1) => 2 * n ≤ v.val) := by
    rw [vbdVR, mapVarsVtree_vars, (rightLinearVtree_spec (Equiv.refl (Fin (n + 1))) (Nat.succ_pos n)).1.2]
    ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨j, hj⟩ => by subst hj; simp [vbdR],
      fun hv => ⟨⟨v.val - 2 * n, by omega⟩, Fin.ext (by simp [vbdR]; omega)⟩⟩
  refine ⟨hA, hB, hR, ⟨⟨⟨mapVarsVtree_isValid (vbd_injective n).1
      (rightLinearVtree_spec _ hn).1.1,
    mapVarsVtree_isValid (vbd_injective n).2.1 (rightLinearVtree_spec _ hn).1.1, ?_⟩,
    mapVarsVtree_isValid (vbd_injective n).2.2 (rightLinearVtree_spec _ (Nat.succ_pos n)).1.1, ?_⟩, ?_⟩⟩
  · rw [hA, hB, Finset.disjoint_left]; intro v h1 h2; simp at h1 h2; omega
  · rw [vbdVL, Vtree.vars, hA, hB, hR, Finset.disjoint_left]; intro v h1 h2; simp at h1 h2; omega
  · unfold Vtree.CoversAll; rw [vbdVtree, vbdVL, Vtree.vars, Vtree.vars, hA, hB, hR]
    ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega

/-- First-true selector `β_i(y) := y_i ∧ ⋀_{j < i} ¬y_j` over `y : Fin n → Bool`. -/
def beta (n : Nat) (i : Fin n) (y : Fin n → Bool) : Bool :=
  y i && (List.finRange n).all fun j => if j.val < i.val then !y j else true

/-- All-false residual selector `β_none(y) := ⋀_{j < n} ¬y_j` over `y : Fin n → Bool`. -/
def betaNone (n : Nat) (y : Fin n → Bool) : Bool :=
  (List.finRange n).all fun j => !y j

/-- Exact characterization of `beta` and `betaNone`. -/
theorem beta_iff {n : Nat} (i : Fin n) (y : Fin n → Bool) :
    beta n i y = true ↔ y i = true ∧ ∀ j : Fin n, j.val < i.val → y j = false := by
  unfold beta; simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · rintro ⟨hyi, hall⟩; refine ⟨hyi, fun j hj => ?_⟩
    have h := hall j; simp [hj] at h; exact h
  · rintro ⟨hyi, hall⟩; refine ⟨hyi, fun j => ?_⟩
    by_cases hj : j.val < i.val <;> simp [hj]
    exact hall j hj

/-- Exact characterization of `betaNone`. -/
theorem betaNone_iff {n : Nat} (y : Fin n → Bool) :
    betaNone n y = true ↔ ∀ j : Fin n, y j = false := by
  unfold betaNone; simp

/-- One-hot indicator `e_i` satisfies `beta n i` and falsifies all other selectors. -/
theorem beta_oneHot {n : Nat} (i j : Fin n) :
    beta n j (fun k => decide (k = i)) = decide (j = i) := by
  by_cases hji : j = i
  · subst hji; simp only [decide_true]
    exact (beta_iff j _).2 ⟨by simp, fun k hk => by simp; intro h; subst h; omega⟩
  · rw [decide_eq_false hji, Bool.eq_false_iff]; intro h
    have hy := ((beta_iff j _).1 h).1; simp [hji] at hy

/-- Exhaustiveness and mutual exclusivity of `{beta n i | i : Fin n} ∪ {betaNone n}`. -/
theorem beta_partition (n : Nat) (y : Fin n → Bool) :
    (∀ i j : Fin n, i ≠ j → ¬(beta n i y = true ∧ beta n j y = true)) ∧
    (∀ i : Fin n, ¬(beta n i y = true ∧ betaNone n y = true)) ∧
    ((∃ i : Fin n, beta n i y = true) ∨ betaNone n y = true) := by
  refine ⟨fun i j hne ⟨hi, hj⟩ => ?_, fun i ⟨hi, hn⟩ => ?_, ?_⟩
  · have hi' := (beta_iff i y).1 hi; have hj' := (beta_iff j y).1 hj
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · have := hj'.2 i hlt; rw [hi'.1] at this; cases this
    · have := hi'.2 j hgt; rw [hj'.1] at this; cases this
  · have := (betaNone_iff y).1 hn i; rw [((beta_iff i y).1 hi).1] at this; cases this
  · classical
    by_cases hex : ∃ k : Nat, ∃ hk : k < n, y ⟨k, hk⟩ = true
    · left
      let k := Nat.find hex
      have hkSpec := Nat.find_spec hex
      rcases hkSpec with ⟨hkLt, hyk⟩
      refine ⟨⟨k, hkLt⟩, (beta_iff ⟨k, hkLt⟩ y).2 ⟨hyk, fun j hj => ?_⟩⟩
      by_contra hne; have hyt : y j = true := by cases h : y j <;> simp_all
      exact Nat.find_min hex hj ⟨j.isLt, hyt⟩
    · right; rw [betaNone_iff]; intro j
      by_contra hne; have hyt : y j = true := by cases h : y j <;> simp_all
      exact hex ⟨j.val, j.isLt, hyt⟩

/-- **VBD '15 Base Function `f^b_n(x, y)`:** `⋁_{i < n} (x_i ∧ β_i(y))`. -/
def vbdBaseFn (n : Nat) (a : Fin (3 * n + 1) → Bool) : Bool :=
  (List.finRange n).any fun i => a (vbdX i) && beta n i (fun j => a (vbdY j))

/-- **VBD '15 Companion Function `f^c_n(x, y, z, w)`:**
`⋁_{i < n} [(x_i ∧ β_i(y) ∧ (z ∨ w_i)) ∨ (¬x_i ∧ β_i(y) ∧ (¬z ∧ w_i))]`. -/
def vbdCompFn (n : Nat) (a : Fin (3 * n + 1) → Bool) : Bool :=
  (List.finRange n).any fun i =>
    (a (vbdX i) && beta n i (fun j => a (vbdY j)) && (a (vbdZ n) || a (vbdW i))) ||
    (!a (vbdX i) && beta n i (fun j => a (vbdY j)) && (!a (vbdZ n) && a (vbdW i)))

/-- Conditioning `vbdCompFn n` on `z := true` recovers `vbdBaseFn n` identically! -/
theorem vbdCompFn_update_z_true (n : Nat) (a : Fin (3 * n + 1) → Bool) :
    vbdCompFn n (Function.update a (vbdZ n) true) = vbdBaseFn n a := by
  unfold vbdCompFn vbdBaseFn
  have hneqX : ∀ i : Fin n, vbdX i ≠ vbdZ n := fun i h => by
    have := congrArg Fin.val h; simp [vbdX, vbdZ] at this; omega
  have hneqY : ∀ i : Fin n, vbdY i ≠ vbdZ n := fun i h => by
    have := congrArg Fin.val h; simp [vbdY, vbdZ] at this; omega
  congr 1; funext i
  have hYfn : (fun j : Fin n => Function.update a (vbdZ n) true (vbdY j)) = fun j => a (vbdY j) :=
    funext fun j => Function.update_of_ne (hneqY j) _ _
  rw [Function.update_of_ne (hneqX i), Function.update_self, hYfn]
  simp

/-- Conjoining `vbdCompFn n` with the literal `z` equals `vbdBaseFn n ∧ z` identically! -/
theorem vbdCompFn_and_z (n : Nat) (a : Fin (3 * n + 1) → Bool) :
    (vbdCompFn n a && a (vbdZ n)) = (vbdBaseFn n a && a (vbdZ n)) := by
  cases hz : a (vbdZ n)
  · simp
  · simp only [Bool.and_true]
    have haEq : a = Function.update a (vbdZ n) true := by
      funext u
      by_cases h : u = vbdZ n
      · subst h; simp [hz]
      · simp [h]
    conv_lhs => rw [haEq]
    exact vbdCompFn_update_z_true n a

/-- Linear `O(n)` well-ordered OBDD for `beta n i` under `Equiv.refl (Fin n)`:
vertices `0` (`sink false`), `1` (`sink true`), and `2 + j` (`j ≤ i`) branching on variable `j`. -/
def betaOBDD (n : Nat) (i : Fin n) : OBDD n :=
  let branches := (List.range (i.val + 1)).map fun j =>
    if hj : j < n then
      if j = i.val then BDDNode.branch ⟨j, hj⟩ 0 1
      else BDDNode.branch ⟨j, hj⟩ (2 + (j + 1)) 0
    else .sink false
  ⟨[.sink false, .sink true] ++ branches, 2⟩

/-- Specification of `betaOBDD n i`: `WellOrdered (Equiv.refl (Fin n))`, size `≤ n + 3`, exact
evaluation `beta n i`. -/
theorem betaOBDD_spec (n : Nat) (i : Fin n) :
    WellOrdered (Equiv.refl (Fin n)) (betaOBDD n i) ∧
    (betaOBDD n i).size ≤ n + 3 ∧
    ∀ y : Fin n → Bool, evalOBDD (betaOBDD n i) y = beta n i y := by
  set nodes := (betaOBDD n i).nodes
  have hlen : nodes.length = i.val + 3 := by simp [nodes, betaOBDD]
  have hget0 : nodes[0]? = some (.sink false) := by simp [nodes, betaOBDD]
  have hget1 : nodes[1]? = some (.sink true) := by simp [nodes, betaOBDD]
  have hgetB : ∀ j (hj : j ≤ i.val),
      nodes[2 + j]? = some (if j = i.val then .branch ⟨j, by omega⟩ 0 1
        else .branch ⟨j, by omega⟩ (2 + (j + 1)) 0) := fun j hj => by
    have hjR : j < i.val + 1 := by omega
    have hjN : j < n := by omega
    have hle : ([BDDNode.sink false, BDDNode.sink true] : List (BDDNode n)).length ≤ 2 + j := by simp
    simp only [nodes, betaOBDD, List.getElem?_append_right hle,
      List.length_cons, List.length_nil, Nat.add_sub_cancel_left, List.getElem?_map,
      List.getElem?_range hjR, Option.map_some, hjN, ↓reduceDIte]
  have hwo : WellOrdered (Equiv.refl (Fin n)) (betaOBDD n i) := by
    refine ⟨by change 2 < nodes.length; omega, fun u hu v lo hi hnd => ?_⟩
    change u < nodes.length at hu; change nodes[u] = .branch v lo hi at hnd
    change lo < nodes.length ∧ hi < nodes.length ∧
      (Equiv.refl (Fin n) |>.symm v).val < idxRank (Equiv.refl (Fin n)) nodes lo ∧
      (Equiv.refl (Fin n) |>.symm v).val < idxRank (Equiv.refl (Fin n)) nodes hi
    have hnd? : nodes[u]? = some (.branch v lo hi) := by rw [List.getElem?_eq_getElem hu, hnd]
    match u with
    | 0 => rw [hget0] at hnd?; cases hnd?
    | 1 => rw [hget1] at hnd?; cases hnd?
    | k + 2 =>
      have hk : k ≤ i.val := by omega
      have hgk := hgetB k hk
      have h2k : 2 + k = k + 2 := by omega
      rw [h2k, hnd?, Option.some.injEq] at hgk
      by_cases hki : k = i.val
      · simp only [hki, ↓reduceIte, BDDNode.branch.injEq] at hgk
        rcases hgk with ⟨rfl, rfl, rfl⟩
        exact ⟨by omega, by omega, by rw [idxRank, hget0]; simp [nodeRank],
          by rw [idxRank, hget1]; simp [nodeRank]⟩
      · simp only [hki, ↓reduceIte, BDDNode.branch.injEq] at hgk
        rcases hgk with ⟨rfl, rfl, rfl⟩
        have hk1 : k + 1 ≤ i.val := by omega
        have hnext := hgetB (k + 1) hk1
        exact ⟨by omega, by omega, by rw [idxRank, hnext]; split_ifs <;> simp [nodeRank],
          by rw [idxRank, hget0]; simp [nodeRank]; omega⟩
  have hev : ∀ y : Fin n → Bool, ∀ (d : Nat) (j : Nat), j + d = i.val →
      evalNode nodes (2 + j) y =
        (y i && (List.finRange n).all fun k => if j ≤ k.val ∧ k.val < i.val then !y k else true) := by
    intro y d; induction d with
    | zero =>
      intro j hj; have hji : j = i.val := by omega
      subst hji
      have hnd := hgetB i.val (Nat.le_refl _); simp only [↓reduceIte] at hnd
      rw [evalNode_branch hwo.nodes_wo hnd y, evalNode_sink _ _ _ hget0, evalNode_sink _ _ _ hget1]
      have hall : ((List.finRange n).all fun k => if i.val ≤ k.val ∧ k.val < i.val then !y k else true) = true := by
        rw [List.all_eq_true]; intro k _; split_ifs <;> [omega; rfl]
      rw [hall, Bool.and_true]; cases y i <;> rfl
    | succ d ih =>
      intro j hj
      have hji : j ≠ i.val := by omega
      have hjN : j < n := by omega
      have hnd := hgetB j (by omega); simp only [hji, ↓reduceIte] at hnd
      rw [evalNode_branch hwo.nodes_wo hnd y, evalNode_sink _ _ _ hget0, ih (j + 1) (by omega)]
      cases hyj : y ⟨j, hjN⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        apply Bool.eq_iff_iff.2
        simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies]
        constructor
        · rintro ⟨hyi, hall⟩; refine ⟨hyi, fun k => ?_⟩
          split_ifs with hk
          · by_cases hkj : k.val = j
            · have : k = ⟨j, hjN⟩ := Fin.ext hkj; subst this; simp [hyj]
            · have h1 := hall k; split_ifs at h1 with hk2
              · exact h1
              · omega
          · rfl
        · rintro ⟨hyi, hall⟩; refine ⟨hyi, fun k => ?_⟩
          split_ifs with hk
          · have h1 := hall k; split_ifs at h1 with hk2
            · exact h1
            · omega
          · rfl
      · simp only [↓reduceIte]; symm; rw [Bool.eq_false_iff]; intro h
        simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies] at h
        have h1 := h.2 ⟨j, hjN⟩
        split_ifs at h1 with hk
        · simp [hyj] at h1
        · exact hk ⟨Nat.le_refl _, show j < i.val by omega⟩
  refine ⟨hwo, by change nodes.length ≤ n + 3; omega, fun y => ?_⟩
  have h0 := hev y i.val 0 (by omega)
  change evalNode nodes (2 + 0) y = beta n i y
  rw [h0]; unfold beta; congr 1; congr 1; funext k; simp

/-- Linear `O(n)` well-ordered OBDD for `betaNone n` under `Equiv.refl (Fin n)`. -/
def betaNoneOBDD (n : Nat) : OBDD n :=
  let branches := (List.range n).map fun j =>
    if hj : j < n then
      if j + 1 = n then BDDNode.branch ⟨j, hj⟩ 1 0
      else BDDNode.branch ⟨j, hj⟩ (2 + (j + 1)) 0
    else .sink false
  ⟨[.sink false, .sink true] ++ branches, if n = 0 then 1 else 2⟩

/-- Specification of `betaNoneOBDD n`: `WellOrdered (Equiv.refl (Fin n))`, size `≤ n + 2`, exact
evaluation `betaNone n`. -/
theorem betaNoneOBDD_spec (n : Nat) (hn : 0 < n) :
    WellOrdered (Equiv.refl (Fin n)) (betaNoneOBDD n) ∧
    (betaNoneOBDD n).size ≤ n + 2 ∧
    ∀ y : Fin n → Bool, evalOBDD (betaNoneOBDD n) y = betaNone n y := by
  set nodes := (betaNoneOBDD n).nodes
  have hlen : nodes.length = n + 2 := by simp [nodes, betaNoneOBDD]
  have hget0 : nodes[0]? = some (.sink false) := by simp [nodes, betaNoneOBDD]
  have hget1 : nodes[1]? = some (.sink true) := by simp [nodes, betaNoneOBDD]
  have hgetB : ∀ j (hj : j < n),
      nodes[2 + j]? = some (if j + 1 = n then .branch ⟨j, hj⟩ 1 0
        else .branch ⟨j, hj⟩ (2 + (j + 1)) 0) := fun j hj => by
    have hle : ([BDDNode.sink false, BDDNode.sink true] : List (BDDNode n)).length ≤ 2 + j := by simp
    simp only [nodes, betaNoneOBDD, List.getElem?_append_right hle,
      List.length_cons, List.length_nil, Nat.add_sub_cancel_left, List.getElem?_map,
      List.getElem?_range hj, Option.map_some, hj, ↓reduceDIte]
  have hwo : WellOrdered (Equiv.refl (Fin n)) (betaNoneOBDD n) := by
    refine ⟨by change (if n = 0 then 1 else 2) < nodes.length; simp [show n ≠ 0 by omega]; omega,
      fun u hu v lo hi hnd => ?_⟩
    change u < nodes.length at hu; change nodes[u] = .branch v lo hi at hnd
    change lo < nodes.length ∧ hi < nodes.length ∧
      (Equiv.refl (Fin n) |>.symm v).val < idxRank (Equiv.refl (Fin n)) nodes lo ∧
      (Equiv.refl (Fin n) |>.symm v).val < idxRank (Equiv.refl (Fin n)) nodes hi
    have hnd? : nodes[u]? = some (.branch v lo hi) := by rw [List.getElem?_eq_getElem hu, hnd]
    match u with
    | 0 => rw [hget0] at hnd?; cases hnd?
    | 1 => rw [hget1] at hnd?; cases hnd?
    | k + 2 =>
      have hk : k < n := by omega
      have hgk := hgetB k hk; have h2k : 2 + k = k + 2 := by omega
      rw [h2k, hnd?, Option.some.injEq] at hgk
      by_cases hlast : k + 1 = n
      · simp only [hlast, ↓reduceIte, BDDNode.branch.injEq] at hgk
        rcases hgk with ⟨rfl, rfl, rfl⟩
        exact ⟨by omega, by omega, by rw [idxRank, hget1]; simp [nodeRank]; exact hk,
          by rw [idxRank, hget0]; simp [nodeRank]; exact hk⟩
      · simp only [hlast, ↓reduceIte, BDDNode.branch.injEq] at hgk
        rcases hgk with ⟨rfl, rfl, rfl⟩
        have hnext := hgetB (k + 1) (by omega)
        exact ⟨by omega, by omega, by rw [idxRank, hnext]; split_ifs <;> simp [nodeRank],
          by rw [idxRank, hget0]; simp [nodeRank]; exact hk⟩
  have hev : ∀ y : Fin n → Bool, ∀ (d : Nat) (j : Nat), j + d + 1 = n →
      evalNode nodes (2 + j) y =
        (List.finRange n).all fun k => if j ≤ k.val then !y k else true := by
    intro y d; induction d with
    | zero =>
      intro j hj; have hjN : j < n := by omega
      have hnd := hgetB j hjN; simp only [show j + 1 = n by omega, ↓reduceIte] at hnd
      rw [evalNode_branch hwo.nodes_wo hnd y, evalNode_sink _ _ _ hget0, evalNode_sink _ _ _ hget1]
      cases hyj : y ⟨j, hjN⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]; symm
        rw [List.all_eq_true]; intro k _
        split_ifs with hk
        · have : k = ⟨j, hjN⟩ := Fin.ext (show k.val = j by omega); subst this; simp [hyj]
        · rfl
      · simp only [↓reduceIte]; symm; rw [Bool.eq_false_iff]; intro h
        rw [List.all_eq_true] at h
        have h1 := h ⟨j, hjN⟩ (List.mem_finRange _); simp [hyj] at h1
    | succ d ih =>
      intro j hj; have hjN : j < n := by omega
      have hnd := hgetB j hjN; simp only [show j + 1 ≠ n by omega, ↓reduceIte] at hnd
      rw [evalNode_branch hwo.nodes_wo hnd y, evalNode_sink _ _ _ hget0, ih (j + 1) (by omega)]
      cases hyj : y ⟨j, hjN⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        apply Bool.eq_iff_iff.2; simp only [List.all_eq_true, List.mem_finRange, true_implies]
        constructor
        · intro hall k; split_ifs with hk
          · by_cases hkj : k.val = j
            · have : k = ⟨j, hjN⟩ := Fin.ext hkj; subst this; simp [hyj]
            · have h1 := hall k; split_ifs at h1 with hk2
              · exact h1
              · omega
          · rfl
        · intro hall k; split_ifs with hk
          · have h1 := hall k; split_ifs at h1 with hk2
            · exact h1
            · omega
          · rfl
      · simp only [↓reduceIte]; symm; rw [Bool.eq_false_iff]; intro h
        rw [List.all_eq_true] at h
        have h1 := h ⟨j, hjN⟩ (List.mem_finRange _); simp [hyj] at h1
  refine ⟨hwo, by change nodes.length ≤ n + 2; omega, fun y => ?_⟩
  change evalNode nodes (if n = 0 then 1 else 2) y = betaNone n y
  simp only [show n ≠ 0 by omega, ↓reduceIte]
  have h0 := hev y (n - 1) 0 (by omega)
  rw [h0]; simp [betaNone]

/-- 4-node well-ordered OBDD over `Fin (n + 1)` computing `z ∨ w_i` (`isOr = true`) or
`¬z ∧ w_i` (`isOr = false`), where `0` is `z` and `i.val + 1` is `w_i`. -/
def vbdSubOBDD (n : Nat) (i : Fin n) (isOr : Bool) : OBDD (n + 1) :=
  let vZ : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
  let vW : Fin (n + 1) := ⟨i.val + 1, by omega⟩
  ⟨[.sink false, .sink true, .branch vW 0 1, if isOr then .branch vZ 2 1 else .branch vZ 2 0], 3⟩

/-- Specification of `vbdSubOBDD`: `WellOrdered (Equiv.refl (Fin (n + 1)))`, size `4`, exact eval. -/
theorem vbdSubOBDD_spec (n : Nat) (i : Fin n) (isOr : Bool) :
    WellOrdered (Equiv.refl (Fin (n + 1))) (vbdSubOBDD n i isOr) ∧
    (vbdSubOBDD n i isOr).size = 4 ∧
    ∀ r : Fin (n + 1) → Bool, evalOBDD (vbdSubOBDD n i isOr) r =
      (if isOr then r ⟨0, Nat.succ_pos n⟩ || r ⟨i.val + 1, by omega⟩
       else !r ⟨0, Nat.succ_pos n⟩ && r ⟨i.val + 1, by omega⟩) := by
  have hwo : WellOrdered (Equiv.refl (Fin (n + 1))) (vbdSubOBDD n i isOr) := by
    refine ⟨by simp [vbdSubOBDD], fun u hu v lo hi hnd => ?_⟩
    have hu4 : u < 4 := by simpa [vbdSubOBDD] using hu
    match u with
    | 0 | 1 => simp [vbdSubOBDD] at hnd
    | 2 =>
      simp [vbdSubOBDD] at hnd; rcases hnd with ⟨rfl, rfl, rfl⟩
      exact ⟨by simp [vbdSubOBDD], by simp [vbdSubOBDD],
        by simp [vbdSubOBDD, idxRank, nodeRank], by simp [vbdSubOBDD, idxRank, nodeRank]⟩
    | 3 =>
      cases isOr
      · simp [vbdSubOBDD] at hnd; rcases hnd with ⟨rfl, rfl, rfl⟩
        exact ⟨by simp [vbdSubOBDD], by simp [vbdSubOBDD],
          by simp [vbdSubOBDD, idxRank, nodeRank], by simp [vbdSubOBDD, idxRank, nodeRank]⟩
      · simp [vbdSubOBDD] at hnd; rcases hnd with ⟨rfl, rfl, rfl⟩
        exact ⟨by simp [vbdSubOBDD], by simp [vbdSubOBDD],
          by simp [vbdSubOBDD, idxRank, nodeRank], by simp [vbdSubOBDD, idxRank, nodeRank]⟩
    | _ + 4 => omega
  refine ⟨hwo, rfl, fun r => ?_⟩
  have h2 : evalNode (vbdSubOBDD n i isOr).nodes 2 r = r ⟨i.val + 1, by omega⟩ := by
    rw [evalNode_branch hwo.nodes_wo (u := 2) (v := ⟨i.val + 1, by omega⟩) (lo := 0) (hi := 1)
      (by simp [vbdSubOBDD]), evalNode_sink _ 1 true (by simp [vbdSubOBDD]),
      evalNode_sink _ 0 false (by simp [vbdSubOBDD])]
    cases r ⟨i.val + 1, by omega⟩ <;> rfl
  cases isOr
  · change evalNode (vbdSubOBDD n i false).nodes 3 r = _
    rw [evalNode_branch hwo.nodes_wo (u := 3) (v := ⟨0, Nat.succ_pos n⟩) (lo := 2) (hi := 0)
      (by simp [vbdSubOBDD]), evalNode_sink _ 0 false (by simp [vbdSubOBDD]), h2]
    cases r ⟨0, Nat.succ_pos n⟩ <;> simp
  · change evalNode (vbdSubOBDD n i true).nodes 3 r = _
    rw [evalNode_branch hwo.nodes_wo (u := 3) (v := ⟨0, Nat.succ_pos n⟩) (lo := 2) (hi := 1)
      (by simp [vbdSubOBDD]), evalNode_sink _ 1 true (by simp [vbdSubOBDD]), h2]
    cases r ⟨0, Nat.succ_pos n⟩ <;> simp

/-- Helper compiling a `WellOrdered (Equiv.refl (Fin m))` OBDD via `reduceOBDD` and
`robddToCompressedTrimmedSDD`, then lifting its variables via `ι : Fin m → Fin n`. -/
def compileOBDDToLiftedSDD {m n : Nat} (ι : Fin m → Fin n) (G : OBDD m) : SDD n :=
  mapVarsSDD ι (robddToCompressedTrimmedSDD (Equiv.refl (Fin m)) (reduceOBDD (Equiv.refl (Fin m)) G))

/-- Specification of `compileOBDDToLiftedSDD`. -/
theorem compileOBDDToLiftedSDD_spec {m n : Nat} (hm : 0 < m) {ι : Fin m → Fin n}
    (hι : Function.Injective ι) {G : OBDD m} (hwo : WellOrdered (Equiv.refl (Fin m)) G) :
    let S := compileOBDDToLiftedSDD ι G
    IsSDDRespecting (mapVarsVtree ι (rightLinearVtree (Equiv.refl (Fin m)) hm)) S ∧
    IsCompressedSDD S ∧ IsTrimmedSDD S ∧ S.size ≤ 5 * G.size ∧
    ∀ x : Fin n → Bool, evalSDD S x = evalOBDD G (fun j => x (ι j)) := by
  set R := reduceOBDD (Equiv.refl (Fin m)) G
  have hred := reduceOBDD_isReduced hwo
  have hszR : R.size ≤ G.size := reduceOBDD_size_le hwo
  have hevR := reduceOBDD_eval hwo
  have hs := robddToCompressedTrimmedSDD_spec hm (Equiv.refl (Fin m)) R hred
  have hmS := mapVarsSDD_spec hι hs.1
  refine ⟨hmS.1, hmS.2.1 hs.2.1, hmS.2.2.1 hs.2.2.1, ?_, fun x => ?_⟩
  · change (mapVarsSDD ι (robddToCompressedTrimmedSDD _ R)).size ≤ 5 * G.size
    rw [hmS.2.2.2.1]; have := hs.2.2.2.1; omega
  · exact (hmS.2.2.2.2 x).trans ((hs.2.2.2.2 _).trans (hevR _))

/-- Compressed trimmed SDD respecting `vbdVL n hn` for `x_i ∧ β_i(y)` (`pos = true`) or
`¬x_i ∧ β_i(y)` (`pos = false`). -/
def vbdPrimeSDD (n : Nat) (hn : 0 < n) (i : Fin n) (pos : Bool) : SDD (3 * n + 1) :=
  assembleDecompSDD (vbdVA n hn) (vbdVB n hn)
    [(sddLit (vbdX i) pos, compileOBDDToLiftedSDD vbdY (betaOBDD n i)),
     (sddLit (vbdX i) (!pos), sddConst (3 * n + 1) false)]

/-- Specification of `vbdPrimeSDD`: compressed, trimmed, respects `vbdVL n hn`, size `≤ 5 * n + 21`. -/
theorem vbdPrimeSDD_spec (n : Nat) (hn : 0 < n) (i : Fin n) (pos : Bool) :
    let P := vbdPrimeSDD n hn i pos
    IsSDDRespecting (vbdVL n hn) P ∧ IsCompressedSDD P ∧ IsTrimmedSDD P ∧
    P.size ≤ 5 * n + 21 ∧
    ∀ a : Fin (3 * n + 1) → Bool, evalSDD P a =
      ((if pos then a (vbdX i) else !a (vbdX i)) && beta n i (fun j => a (vbdY j))) := by
  have hvt := (vbdVtree_spec n hn).2.2.2.1.1
  have hxMem : vbdX i ∈ (vbdVA n hn).vars := by
    rw [(vbdVtree_spec n hn).1]; simp [vbdX]
  have hL1 := sddLit_spec hvt.1 hxMem pos
  have hL2 := sddLit_spec hvt.1 hxMem (!pos)
  have hC := sddConst_spec hvt.2.1 false
  have hB0 := betaOBDD_spec n i
  have hB := compileOBDDToLiftedSDD_spec hn (vbd_injective n).2.1 hB0.1
  let ps2 : List (SDD (3 * n + 1) × SDD (3 * n + 1)) :=
    [(sddLit (vbdX i) pos, compileOBDDToLiftedSDD vbdY (betaOBDD n i)),
     (sddLit (vbdX i) (!pos), sddConst (3 * n + 1) false)]
  have ha := assembleDecompSDD_spec hvt ps2
    (fun ps hps => by simp [ps2] at hps; rcases hps with rfl | rfl; exact ⟨hL1.1, hB.1⟩; exact ⟨hL2.1, hC.1⟩)
    (fun ps hps => by simp [ps2] at hps; rcases hps with rfl | rfl; exact ⟨hL1.2.1, hB.2.1⟩; exact ⟨hL2.2.1, hC.2.1⟩)
    (fun ps hps => by
      simp [ps2] at hps; rcases hps with rfl | rfl; exact ⟨hL1.2.2.1, hB.2.2.1⟩; exact ⟨hL2.2.2.1, hC.2.2.1⟩)
    (fun ps hps => by
      simp [ps2] at hps; rcases hps with rfl | rfl
      · exact ⟨fun _ => pos, by rw [hL1.2.2.2.2]; cases pos <;> rfl⟩
      · exact ⟨fun _ => !pos, by rw [hL2.2.2.2.2]; cases pos <;> rfl⟩)
    (fun a b hab x => by
      have ha0 : a.val = 0 := by have := a.isLt; have := b.isLt; simp [ps2] at *; omega
      have hb1 : b.val = 1 := by have := a.isLt; have := b.isLt; simp [ps2] at *; omega
      have haE : ps2[a].1 = sddLit (vbdX i) pos := by change ps2[a.val].1 = _; simp [ps2, ha0]
      have hbE : ps2[b].1 = sddLit (vbdX i) (!pos) := by change ps2[b.val].1 = _; simp [ps2, hb1]
      rw [haE, hbE, hL1.2.2.2.2, hL2.2.2.2.2]; cases pos <;> cases x (vbdX i) <;> simp)
    (fun x => by
      cases hxv : x (vbdX i) <;> cases pos
      · exact ⟨_, List.mem_cons_self .., by rw [hL1.2.2.2.2]; simp [hxv]⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), by rw [hL2.2.2.2.2]; simp [hxv]⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), by rw [hL2.2.2.2.2]; simp [hxv]⟩
      · exact ⟨_, List.mem_cons_self .., by rw [hL1.2.2.2.2]; simp [hxv]⟩)
  -- Witness `beta n i` is non-constant (true on `e_i`, false on all-false).
  let aT : Fin (3 * n + 1) → Bool := fun k => decide (k = vbdY i)
  let aF : Fin (3 * n + 1) → Bool := fun _ => false
  have hBT : evalSDD (compileOBDDToLiftedSDD vbdY (betaOBDD n i)) aT = true := by
    rw [hB.2.2.2.2, hB0.2.2]
    have hfn : (fun j : Fin n => aT (vbdY j)) = fun j => decide (j = i) :=
      funext fun j => by simp [aT, (vbd_injective n).2.1.eq_iff]
    rw [hfn, beta_oneHot]; simp
  have hBF : evalSDD (compileOBDDToLiftedSDD vbdY (betaOBDD n i)) aF = false := by
    rw [hB.2.2.2.2, hB0.2.2]; simp [aF, beta]
  refine ⟨ha.1, ha.2.2.2.1 ?_, ha.2.2.2.2 ⟨by simp [ps2], _, List.mem_cons_self .., aT, aF, by rw [hBT, hBF]; decide⟩,
    ?_, fun a => ?_⟩
  · intro a b hab
    have ha0 : a.val = 0 := by have := a.isLt; have := b.isLt; simp [ps2] at *; omega
    have hb1 : b.val = 1 := by have := a.isLt; have := b.isLt; simp [ps2] at *; omega
    have haE : ps2[a].2 = compileOBDDToLiftedSDD vbdY (betaOBDD n i) := by change ps2[a.val].2 = _; simp [ps2, ha0]
    have hbE : ps2[b].2 = sddConst (3 * n + 1) false := by change ps2[b.val].2 = _; simp [ps2, hb1]
    exact ⟨aT, by rw [haE, hbE, hBT, hC.2.2.2.2]; decide⟩
  · change (assembleDecompSDD _ _ _).size ≤ 5 * n + 21
    rw [ha.2.1]; simp only [ps2, List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, hL1.2.2.2.1, hL2.2.2.2.1, hC.2.2.2.1]
    have := hB.2.2.2.1; have := hB0.2.1; omega
  · change evalSDD (assembleDecompSDD _ _ _) a = _
    rw [ha.2.2.1 a]; simp only [ps2, List.any_cons, List.any_nil, Bool.or_false,
      hL1.2.2.2.2, hL2.2.2.2.2, hC.2.2.2.2, Bool.and_false, hB.2.2.2.2, hB0.2.2]

/-- One `(prime, sub)` pair at index `k : Fin (2 * n + 1)` for `vbdCompFn n` (`f^c_n`). -/
def vbdCompPairAt (n : Nat) (hn : 0 < n) (k : Fin (2 * n + 1)) : SDD (3 * n + 1) × SDD (3 * n + 1) :=
  if h : k.val < 2 * n then
    let i : Fin n := ⟨k.val / 2, by omega⟩
    let pos : Bool := (k.val % 2 == 0)
    (vbdPrimeSDD n hn i pos, compileOBDDToLiftedSDD vbdR (vbdSubOBDD n i pos))
  else
    (compileOBDDToLiftedSDD vbdY (betaNoneOBDD n), sddConst (3 * n + 1) false)

/-- The `2 * n + 1` `(prime, sub)` pairs defining `vbdCompFn n` (`f^c_n`) at root `vbdVtree n hn`. -/
def vbdCompPairs (n : Nat) (hn : 0 < n) : List (SDD (3 * n + 1) × SDD (3 * n + 1)) :=
  List.ofFn (vbdCompPairAt n hn)

/-- **Explicit Quadratic-Size Compressed, Trimmed SDD for `vbdCompFn n` (`f^c_n`):**
respects `vbdVtree n hn` with size `≤ 120 * n ^ 2`. -/
def vbdCompressedSDD (n : Nat) (hn : 0 < n) : SDD (3 * n + 1) :=
  assembleDecompSDD (vbdVL n hn) (vbdVR n) (vbdCompPairs n hn)

/-- One `(prime, sub)` pair at index `k : Fin (2 * n + 1)` for `vbdBaseFn n ∧ z` (uncompressed). -/
def vbdUncompressedConjPairAt (n : Nat) (hn : 0 < n) (k : Fin (2 * n + 1)) :
    SDD (3 * n + 1) × SDD (3 * n + 1) :=
  if h : k.val < 2 * n then
    let i : Fin n := ⟨k.val / 2, by omega⟩
    if k.val % 2 = 0 then (vbdPrimeSDD n hn i true, sddLit (vbdZ n) true)
    else (vbdPrimeSDD n hn i false, sddConst (3 * n + 1) false)
  else
    (compileOBDDToLiftedSDD vbdY (betaNoneOBDD n), sddConst (3 * n + 1) false)

/-- **Explicit Quadratic-Size Uncompressed SDD for `vbdBaseFn n ∧ z`** respecting `vbdVtree n hn`. -/
def vbdUncompressedConjSDD (n : Nat) (hn : 0 < n) : SDD (3 * n + 1) :=
  assembleDecompSDD (vbdVL n hn) (vbdVR n) (List.ofFn (vbdUncompressedConjPairAt n hn))

/-- Helper: uniform sum bound `((List.ofFn f).map g).sum ≤ m * B` when every `g (f k) ≤ B`. -/
private theorem sum_map_ofFn_le {α : Type} {m : Nat} (f : Fin m → α) (g : α → Nat) (B : Nat)
    (hB : ∀ k : Fin m, g (f k) ≤ B) : ((List.ofFn f).map g).sum ≤ m * B := by
  have haux : ∀ (ls : List α), (∀ a ∈ ls, g a ≤ B) → (ls.map g).sum ≤ ls.length * B := by
    intro ls; induction ls with
    | nil => intro _; simp
    | cons a t ih =>
      intro h; simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := h a (List.mem_cons_self ..)
      have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      nlinarith
  have := haux (List.ofFn f) (fun a ha => by rcases List.mem_ofFn.1 ha with ⟨k, rfl⟩; exact hB k)
  simpa [List.length_ofFn] using this

/-- Shared prime-partition proof for the `2 * n + 1` primes of `vbdCompPairAt` / `vbdUncompressedConjPairAt`. -/
private theorem vbd_primes_partition (n : Nat) (hn : 0 < n) :
    (∀ k : Fin (2 * n + 1), IsSDDRespecting (vbdVL n hn) (vbdCompPairAt n hn k).1 ∧
      IsCompressedSDD (vbdCompPairAt n hn k).1 ∧ IsTrimmedSDD (vbdCompPairAt n hn k).1 ∧
      (vbdCompPairAt n hn k).1.size ≤ 5 * n + 21) ∧
    (∀ k : Fin (2 * n + 1), ∃ a, evalSDD (vbdCompPairAt n hn k).1 a = true) ∧
    (∀ a b : Fin (2 * n + 1), a.val < b.val →
      ∀ x, ¬(evalSDD (vbdCompPairAt n hn a).1 x = true ∧ evalSDD (vbdCompPairAt n hn b).1 x = true)) ∧
    (∀ x, ∃ k : Fin (2 * n + 1), evalSDD (vbdCompPairAt n hn k).1 x = true) := by
  have hvtL := (vbdVtree_spec n hn).2.2.2.1.1
  have hBN0 := betaNoneOBDD_spec n hn
  have hBN := compileOBDDToLiftedSDD_spec hn (vbd_injective n).2.1 hBN0.1
  have hBNresp : IsSDDRespecting (vbdVL n hn) (compileOBDDToLiftedSDD vbdY (betaNoneOBDD n)) :=
    ⟨hvtL, hBN.1.2.1, respectsSubtree_of_subtree (Or.inr (Or.inr (Vtree.Subtree.refl _))) hBN.1.2.2⟩
  have hevAt : ∀ (k : Fin (2 * n + 1)) (x : Fin (3 * n + 1) → Bool),
      evalSDD (vbdCompPairAt n hn k).1 x =
        if h : k.val < 2 * n then
          (if k.val % 2 == 0 then x (vbdX ⟨k.val / 2, by omega⟩) else !x (vbdX ⟨k.val / 2, by omega⟩)) &&
            beta n ⟨k.val / 2, by omega⟩ (fun j => x (vbdY j))
        else betaNone n (fun j => x (vbdY j)) := fun k x => by
    by_cases h : k.val < 2 * n
    · simp only [vbdCompPairAt, h, ↓reduceDIte]
      exact (vbdPrimeSDD_spec n hn ⟨k.val / 2, by omega⟩ (k.val % 2 == 0)).2.2.2.2 x
    · simp only [vbdCompPairAt, h, ↓reduceDIte]
      exact (hBN.2.2.2.2 x).trans (hBN0.2.2 _)
  refine ⟨fun k => ?_, fun k => ?_, fun a b hab x ⟨ha, hb⟩ => ?_, fun x => ?_⟩
  · by_cases h : k.val < 2 * n
    · simp only [vbdCompPairAt, h, ↓reduceDIte]
      have hp := vbdPrimeSDD_spec n hn ⟨k.val / 2, by omega⟩ (k.val % 2 == 0)
      exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
    · simp only [vbdCompPairAt, h, ↓reduceDIte]
      have h1 := hBN.2.2.2.1; have h2 := hBN0.2.1
      exact ⟨hBNresp, hBN.2.1, hBN.2.2.1, by omega⟩
  · by_cases h : k.val < 2 * n
    · let i : Fin n := ⟨k.val / 2, by omega⟩
      let pos : Bool := (k.val % 2 == 0)
      let a : Fin (3 * n + 1) → Bool := fun u =>
        if u = vbdX i then pos else if u = vbdY i then true else false
      refine ⟨a, ?_⟩; rw [hevAt k a]; simp only [h, ↓reduceDIte]
      have hYfn : (fun j : Fin n => a (vbdY j)) = fun j => decide (j = i) := funext fun j => by
        have hne : vbdY j ≠ vbdX i := fun heq => by
          have := congrArg Fin.val heq; simp [vbdX, vbdY] at this; omega
        simp [a, hne, (vbd_injective n).2.1.eq_iff]
      rw [hYfn, beta_oneHot]; simp only [a, i, pos, ↓reduceIte, decide_true, Bool.and_true]
      cases (k.val % 2 == 0) <;> rfl
    · refine ⟨fun _ => false, ?_⟩; rw [hevAt k]; simp [h, betaNone]
  · rw [hevAt a x] at ha; rw [hevAt b x] at hb
    have hbp := beta_partition n (fun j => x (vbdY j))
    by_cases ha2 : a.val < 2 * n
    · simp only [ha2, ↓reduceDIte, Bool.and_eq_true] at ha
      by_cases hb2 : b.val < 2 * n
      · simp only [hb2, ↓reduceDIte, Bool.and_eq_true] at hb
        by_cases hdiv : a.val / 2 = b.val / 2
        · have ha0 : a.val % 2 = 0 := by omega
          have hfin : (⟨a.val / 2, by omega⟩ : Fin n) = ⟨b.val / 2, by omega⟩ := Fin.ext hdiv
          rw [hfin] at ha
          have haT : x (vbdX ⟨b.val / 2, by omega⟩) = true := by simpa [ha0] using ha.1
          have hbF : !x (vbdX ⟨b.val / 2, by omega⟩) = true := by
            simpa [beq_eq_false_iff_ne.2 (show b.val % 2 ≠ 0 by omega)] using hb.1
          rw [haT] at hbF; cases hbF
        · exact hbp.1 ⟨a.val / 2, by omega⟩ ⟨b.val / 2, by omega⟩ (fun heq => hdiv (congrArg Fin.val heq))
            ⟨ha.2, hb.2⟩
      · simp only [hb2, ↓reduceDIte] at hb
        exact hbp.2.1 ⟨a.val / 2, by omega⟩ ⟨ha.2, hb⟩
    · omega
  · rcases (beta_partition n (fun j => x (vbdY j))).2.2 with ⟨i, hi⟩ | hnone
    · cases hxi : x (vbdX i)
      · refine ⟨⟨2 * i.val + 1, by omega⟩, ?_⟩
        rw [hevAt]; simp only [show 2 * i.val + 1 < 2 * n by omega, ↓reduceDIte,
          beq_eq_false_iff_ne.2 (show (2 * i.val + 1) % 2 ≠ 0 by omega), Bool.false_eq_true, ↓reduceIte]
        have hdiv : (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin n) = i := Fin.ext (show (2 * i.val + 1) / 2 = i.val by omega)
        simp [hdiv, hxi, hi]
      · refine ⟨⟨2 * i.val, by omega⟩, ?_⟩
        rw [hevAt]; simp only [show 2 * i.val < 2 * n by omega, ↓reduceDIte,
          beq_iff_eq.2 (show (2 * i.val) % 2 = 0 by omega), ↓reduceIte]
        simp [hxi, hi]
    · refine ⟨⟨2 * n, by omega⟩, ?_⟩; rw [hevAt]; simp [hnone]

/-- **Complete Specification of `vbdCompressedSDD n hn`:**
for every `n ≥ 1`, `vbdCompressedSDD n hn` is a **compressed, trimmed** SDD respecting
`vbdVtree n hn` of quadratic size `≤ 150 * n ^ 2` computing `vbdCompFn n`! -/
theorem vbdCompressedSDD_spec (n : Nat) (hn : 0 < n) :
    let G := vbdCompressedSDD n hn
    IsSDDRespecting (vbdVtree n hn) G ∧ IsCompressedSDD G ∧ IsTrimmedSDD G ∧
    G.size ≤ 150 * n ^ 2 ∧
    ∀ a : Fin (3 * n + 1) → Bool, evalSDD G a = vbdCompFn n a := by
  have hvt := (vbdVtree_spec n hn).2.2.2.1
  have hpr := vbd_primes_partition n hn
  have hC := sddConst_spec hvt.2.1 false
  have hsubSpec : ∀ k : Fin (2 * n + 1),
      IsSDDRespecting (vbdVR n) (vbdCompPairAt n hn k).2 ∧
      IsCompressedSDD (vbdCompPairAt n hn k).2 ∧
      IsTrimmedSDD (vbdCompPairAt n hn k).2 ∧
      (vbdCompPairAt n hn k).2.size ≤ 20 ∧
      ∀ a, evalSDD (vbdCompPairAt n hn k).2 a =
        if h : k.val < 2 * n then
          if k.val % 2 == 0 then a (vbdZ n) || a (vbdW ⟨k.val / 2, by omega⟩)
          else !a (vbdZ n) && a (vbdW ⟨k.val / 2, by omega⟩)
        else false := fun k => by
    by_cases h : k.val < 2 * n
    · simp only [vbdCompPairAt, h, ↓reduceDIte]
      have h0 := vbdSubOBDD_spec n ⟨k.val / 2, by omega⟩ (k.val % 2 == 0)
      have h1 := compileOBDDToLiftedSDD_spec (Nat.succ_pos n) (vbd_injective n).2.2 h0.1
      refine ⟨h1.1, h1.2.1, h1.2.2.1, by have := h1.2.2.2.1; rw [h0.2.1] at this; omega, fun a => ?_⟩
      rw [h1.2.2.2.2 a, h0.2.2]
      have hZ : vbdR (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = vbdZ n := Fin.ext (by simp [vbdR, vbdZ])
      have hW : vbdR (⟨k.val / 2 + 1, by omega⟩ : Fin (n + 1)) = vbdW ⟨k.val / 2, by omega⟩ :=
        Fin.ext (by simp [vbdR, vbdW]; omega)
      rw [hZ, hW]
    · simp only [vbdCompPairAt, h, ↓reduceDIte]
      exact ⟨hC.1, hC.2.1, hC.2.2.1, by rw [hC.2.2.2.1]; omega, fun a => hC.2.2.2.2 a⟩
  have ha := assembleDecompSDD_spec hvt (vbdCompPairs n hn)
    (fun ps hps => by rcases List.mem_ofFn.1 hps with ⟨k, rfl⟩; exact ⟨(hpr.1 k).1, (hsubSpec k).1⟩)
    (fun ps hps => by rcases List.mem_ofFn.1 hps with ⟨k, rfl⟩; exact ⟨(hpr.1 k).2.1, (hsubSpec k).2.1⟩)
    (fun ps hps => by rcases List.mem_ofFn.1 hps with ⟨k, rfl⟩; exact ⟨(hpr.1 k).2.2.1, (hsubSpec k).2.2.1⟩)
    (fun ps hps => by rcases List.mem_ofFn.1 hps with ⟨k, rfl⟩; exact hpr.2.1 k)
    (fun a b hab x => by
      have haL : a.val < 2 * n + 1 := by simpa [vbdCompPairs] using a.isLt
      have hbL : b.val < 2 * n + 1 := by simpa [vbdCompPairs] using b.isLt
      have hga : (vbdCompPairs n hn)[a] = vbdCompPairAt n hn ⟨a.val, haL⟩ :=
        List.getElem_ofFn (h := a.isLt)
      have hgb : (vbdCompPairs n hn)[b] = vbdCompPairAt n hn ⟨b.val, hbL⟩ :=
        List.getElem_ofFn (h := b.isLt)
      rw [hga, hgb]; exact hpr.2.2.1 ⟨a.val, haL⟩ ⟨b.val, hbL⟩ hab x)
    (fun x => by
      rcases hpr.2.2.2 x with ⟨k, hk⟩
      exact ⟨vbdCompPairAt n hn k, List.mem_ofFn.2 ⟨k, rfl⟩, hk⟩)
  -- Pairwise distinctness of all `2 * n + 1` subs (`z ∨ w_i`, `¬z ∧ w_i`, `false`).
  have hcomp : IsCompressedSDD (vbdCompressedSDD n hn) := ha.2.2.2.1 fun a b hab => by
    have haL : a.val < 2 * n + 1 := by simpa [vbdCompPairs] using a.isLt
    have hbL : b.val < 2 * n + 1 := by simpa [vbdCompPairs] using b.isLt
    have hga : (vbdCompPairs n hn)[a] = vbdCompPairAt n hn ⟨a.val, haL⟩ := List.getElem_ofFn (h := a.isLt)
    have hgb : (vbdCompPairs n hn)[b] = vbdCompPairAt n hn ⟨b.val, hbL⟩ := List.getElem_ofFn (h := b.isLt)
    rw [hga, hgb]
    have ha2 : a.val < 2 * n := by omega
    by_cases hb2 : b.val < 2 * n
    · by_cases hap : a.val % 2 = 0
      · by_cases hbp : b.val % 2 = 0
        · -- Both `z ∨ w_i` and `z ∨ w_j` with `i ≠ j`: set `z = false, w_i = true`, rest `false`.
          let i : Fin n := ⟨a.val / 2, by omega⟩
          let j : Fin n := ⟨b.val / 2, by omega⟩
          have hij : i ≠ j := fun h => by have := congrArg Fin.val h; dsimp [i, j] at this; omega
          let x : Fin (3 * n + 1) → Bool := fun u => decide (u = vbdW i)
          refine ⟨x, ?_⟩
          rw [(hsubSpec ⟨a.val, haL⟩).2.2.2.2 x, (hsubSpec ⟨b.val, hbL⟩).2.2.2.2 x]
          simp only [ha2, hb2, ↓reduceDIte, beq_iff_eq.2 hap, beq_iff_eq.2 hbp, ↓reduceIte]
          have hzx : x (vbdZ n) = false := by simp [x, vbdZ, vbdW, Fin.ext_iff]; omega
          have hwi : x (vbdW i) = true := by simp [x]
          have hwj : x (vbdW j) = false := by
            simp [x, vbdW, Fin.ext_iff]; intro h; exact hij (Fin.ext (by omega))
          change (x (vbdZ n) || x (vbdW i)) ≠ (x (vbdZ n) || x (vbdW j))
          rw [hzx, hwi, hwj]; decide
        · -- `z ∨ w_i` vs `¬z ∧ w_j`: set `z = true`.
          refine ⟨fun _ => true, ?_⟩
          rw [(hsubSpec ⟨a.val, haL⟩).2.2.2.2, (hsubSpec ⟨b.val, hbL⟩).2.2.2.2]
          simp [ha2, hb2, beq_iff_eq.2 hap, beq_eq_false_iff_ne.2 hbp]
      · by_cases hbp : b.val % 2 = 0
        · -- `¬z ∧ w_i` vs `z ∨ w_j`: set `z = true`.
          refine ⟨fun _ => true, ?_⟩
          rw [(hsubSpec ⟨a.val, haL⟩).2.2.2.2, (hsubSpec ⟨b.val, hbL⟩).2.2.2.2]
          simp [ha2, hb2, beq_eq_false_iff_ne.2 hap, beq_iff_eq.2 hbp]
        · -- Both `¬z ∧ w_i` and `¬z ∧ w_j` with `i ≠ j`: set `z = false, w_i = true`, rest `false`.
          let i : Fin n := ⟨a.val / 2, by omega⟩
          let j : Fin n := ⟨b.val / 2, by omega⟩
          have hij : i ≠ j := fun h => by have := congrArg Fin.val h; dsimp [i, j] at this; omega
          let x : Fin (3 * n + 1) → Bool := fun u => decide (u = vbdW i)
          refine ⟨x, ?_⟩
          rw [(hsubSpec ⟨a.val, haL⟩).2.2.2.2 x, (hsubSpec ⟨b.val, hbL⟩).2.2.2.2 x]
          simp only [ha2, hb2, ↓reduceDIte, beq_eq_false_iff_ne.2 hap, beq_eq_false_iff_ne.2 hbp,
            Bool.false_eq_true, ↓reduceIte]
          have hzx : x (vbdZ n) = false := by simp [x, vbdZ, vbdW, Fin.ext_iff]; omega
          have hwi : x (vbdW i) = true := by simp [x]
          have hwj : x (vbdW j) = false := by
            simp [x, vbdW, Fin.ext_iff]; intro h; exact hij (Fin.ext (by omega))
          change (!x (vbdZ n) && x (vbdW i)) ≠ (!x (vbdZ n) && x (vbdW j))
          rw [hzx, hwi, hwj]; decide
    · -- `a < 2*n` vs `b = 2*n` (`false`): set `w_i = true, z = false`.
      let i : Fin n := ⟨a.val / 2, by omega⟩
      let x : Fin (3 * n + 1) → Bool := fun u => decide (u = vbdW i)
      refine ⟨x, ?_⟩
      rw [(hsubSpec ⟨a.val, haL⟩).2.2.2.2 x, (hsubSpec ⟨b.val, hbL⟩).2.2.2.2 x]
      simp only [ha2, hb2, ↓reduceDIte]
      have hzx : x (vbdZ n) = false := by simp [x, vbdZ, vbdW, Fin.ext_iff]; omega
      have hwi : x (vbdW i) = true := by simp [x]
      change (if a.val % 2 == 0 then x (vbdZ n) || x (vbdW i) else !x (vbdZ n) && x (vbdW i)) ≠ false
      split_ifs <;> simp [hzx, hwi]
  -- Trimming: `2 ≤ 2 * n + 1` and sub `0` (`z ∨ w_0`) is non-constant (`true` on all-true, `false` on all-false).
  have htrim : IsTrimmedSDD (vbdCompressedSDD n hn) := ha.2.2.2.2 ⟨by simp [vbdCompPairs]; omega,
    vbdCompPairAt n hn ⟨0, by omega⟩, List.mem_ofFn.2 ⟨⟨0, by omega⟩, rfl⟩,
    fun _ => true, fun _ => false, by
      rw [(hsubSpec ⟨0, by omega⟩).2.2.2.2, (hsubSpec ⟨0, by omega⟩).2.2.2.2]
      simp [show 0 < 2 * n by omega]⟩
  -- Size bound `≤ 150 * n ^ 2`.
  have hsz : (vbdCompressedSDD n hn).size ≤ 150 * n ^ 2 := by
    change (assembleDecompSDD _ _ _).size ≤ 150 * n ^ 2
    rw [ha.2.1]; simp only [vbdCompPairs, List.length_ofFn]
    have hsum := sum_map_ofFn_le (vbdCompPairAt n hn) (fun ps => ps.1.size + ps.2.size) (5 * n + 41)
      fun k => by have := (hpr.1 k).2.2.2; have := (hsubSpec k).2.2.2.1; omega
    nlinarith
  -- Exact evaluation `= vbdCompFn n`.
  have hev : ∀ a : Fin (3 * n + 1) → Bool, evalSDD (vbdCompressedSDD n hn) a = vbdCompFn n a := fun a => by
    change evalSDD (assembleDecompSDD _ _ _) a = vbdCompFn n a
    rw [ha.2.2.1 a]; unfold vbdCompFn
    apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.and_eq_true, vbdCompPairs, List.mem_ofFn,
      List.mem_finRange, true_and]
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, hp, hs⟩
      rw [(hsubSpec k).2.2.2.2 a] at hs
      by_cases hk2 : k.val < 2 * n
      · simp only [hk2, ↓reduceDIte] at hs
        have hpe := (vbdPrimeSDD_spec n hn ⟨k.val / 2, by omega⟩ (k.val % 2 == 0)).2.2.2.2 a
        have hpEq : (vbdCompPairAt n hn k).1 = vbdPrimeSDD n hn ⟨k.val / 2, by omega⟩ (k.val % 2 == 0) := by
          simp [vbdCompPairAt, hk2]
        rw [hpEq, hpe] at hp
        refine ⟨⟨k.val / 2, by omega⟩, ?_⟩
        cases hpar : (k.val % 2 == 0) <;> simp only [hpar, Bool.false_eq_true, ↓reduceIte] at hp hs
        · rw [Bool.or_eq_true]; right; simp [hp, hs]
        · rw [Bool.or_eq_true]; left; simp [hp, hs]
      · simp [hk2] at hs
    · rintro ⟨i, hi⟩; rw [Bool.or_eq_true] at hi
      rcases hi with hT | hF
      · simp only [Bool.and_eq_true] at hT
        refine ⟨vbdCompPairAt n hn ⟨2 * i.val, by omega⟩, ⟨⟨2 * i.val, by omega⟩, rfl⟩, ?_, ?_⟩
        · have hpEq : (vbdCompPairAt n hn ⟨2 * i.val, by omega⟩).1 = vbdPrimeSDD n hn i true := by
            simp only [vbdCompPairAt, show 2 * i.val < 2 * n by omega, ↓reduceDIte,
              beq_iff_eq.2 (show (2 * i.val) % 2 = 0 by omega)]
            have hdiv : (⟨(2 * i.val) / 2, by omega⟩ : Fin n) = i := Fin.ext (show (2 * i.val) / 2 = i.val by omega)
            rw [hdiv]
          rw [hpEq, (vbdPrimeSDD_spec n hn i true).2.2.2.2 a]; simp [hT.1]
        · rw [(hsubSpec ⟨2 * i.val, by omega⟩).2.2.2.2 a]
          simp only [show 2 * i.val < 2 * n by omega, ↓reduceDIte,
            beq_iff_eq.2 (show (2 * i.val) % 2 = 0 by omega), ↓reduceIte]
          have hdiv : (⟨(2 * i.val) / 2, by omega⟩ : Fin n) = i := Fin.ext (show (2 * i.val) / 2 = i.val by omega)
          rw [hdiv]; exact hT.2
      · simp only [Bool.and_eq_true] at hF
        refine ⟨vbdCompPairAt n hn ⟨2 * i.val + 1, by omega⟩, ⟨⟨2 * i.val + 1, by omega⟩, rfl⟩, ?_, ?_⟩
        · have hpEq : (vbdCompPairAt n hn ⟨2 * i.val + 1, by omega⟩).1 = vbdPrimeSDD n hn i false := by
            simp only [vbdCompPairAt, show 2 * i.val + 1 < 2 * n by omega, ↓reduceDIte,
              beq_eq_false_iff_ne.2 (show (2 * i.val + 1) % 2 ≠ 0 by omega)]
            have hdiv : (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin n) = i :=
              Fin.ext (show (2 * i.val + 1) / 2 = i.val by omega)
            rw [hdiv]
          rw [hpEq, (vbdPrimeSDD_spec n hn i false).2.2.2.2 a]; simp [hF.1]
        · rw [(hsubSpec ⟨2 * i.val + 1, by omega⟩).2.2.2.2 a]
          simp only [show 2 * i.val + 1 < 2 * n by omega, ↓reduceDIte,
            beq_eq_false_iff_ne.2 (show (2 * i.val + 1) % 2 ≠ 0 by omega), Bool.false_eq_true, ↓reduceIte]
          have hdiv : (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin n) = i :=
            Fin.ext (show (2 * i.val + 1) / 2 = i.val by omega)
          rw [hdiv]; simp [hF.2]
  exact ⟨ha.1, hcomp, htrim, hsz, hev⟩

/-- **Complete Specification of `vbdUncompressedConjSDD n hn`:**
for every `n ≥ 1`, `vbdUncompressedConjSDD n hn` is an uncompressed SDD respecting `vbdVtree n hn`
of quadratic size `≤ 150 * n ^ 2` computing `fun a => vbdBaseFn n a && a (vbdZ n)`. -/
theorem vbdUncompressedConjSDD_spec (n : Nat) (hn : 0 < n) :
    let G := vbdUncompressedConjSDD n hn
    IsSDDRespecting (vbdVtree n hn) G ∧ G.size ≤ 150 * n ^ 2 ∧
    ∀ a : Fin (3 * n + 1) → Bool, evalSDD G a = (vbdBaseFn n a && a (vbdZ n)) := by
  have hvt := (vbdVtree_spec n hn).2.2.2.1
  have hpr := vbd_primes_partition n hn
  have hzMem : vbdZ n ∈ (vbdVR n).vars := by rw [(vbdVtree_spec n hn).2.2.1]; simp [vbdZ]
  have hZ := sddLit_spec hvt.2.1 hzMem true
  have hC := sddConst_spec hvt.2.1 false
  have hprimeEq : ∀ k : Fin (2 * n + 1), (vbdUncompressedConjPairAt n hn k).1 = (vbdCompPairAt n hn k).1 := by
    intro k; unfold vbdUncompressedConjPairAt vbdCompPairAt
    split_ifs with h1 h2 <;> simp_all
  have hsubSpec : ∀ k : Fin (2 * n + 1),
      IsSDDRespecting (vbdVR n) (vbdUncompressedConjPairAt n hn k).2 ∧
      IsCompressedSDD (vbdUncompressedConjPairAt n hn k).2 ∧
      IsTrimmedSDD (vbdUncompressedConjPairAt n hn k).2 ∧
      (vbdUncompressedConjPairAt n hn k).2.size = 1 ∧
      ∀ a, evalSDD (vbdUncompressedConjPairAt n hn k).2 a =
        if k.val < 2 * n ∧ k.val % 2 = 0 then a (vbdZ n) else false := fun k => by
    by_cases h1 : k.val < 2 * n
    · by_cases h2 : k.val % 2 = 0
      · simp only [vbdUncompressedConjPairAt, h1, h2, ↓reduceDIte, ↓reduceIte, and_self]
        exact ⟨hZ.1, hZ.2.1, hZ.2.2.1, hZ.2.2.2.1, fun a => by simpa using hZ.2.2.2.2 a⟩
      · simp only [vbdUncompressedConjPairAt, h1, h2, ↓reduceDIte, ↓reduceIte, and_false]
        exact ⟨hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, fun a => hC.2.2.2.2 a⟩
    · simp only [vbdUncompressedConjPairAt, h1, ↓reduceDIte, false_and, ↓reduceIte]
      exact ⟨hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, fun a => hC.2.2.2.2 a⟩
  have ha := assembleDecompSDD_spec hvt (List.ofFn (vbdUncompressedConjPairAt n hn))
    (fun ps hps => by rcases List.mem_ofFn.1 hps with ⟨k, rfl⟩; rw [hprimeEq k]; exact ⟨(hpr.1 k).1, (hsubSpec k).1⟩)
    (fun ps hps => by
      rcases List.mem_ofFn.1 hps with ⟨k, rfl⟩; rw [hprimeEq k]; exact ⟨(hpr.1 k).2.1, (hsubSpec k).2.1⟩)
    (fun ps hps => by
      rcases List.mem_ofFn.1 hps with ⟨k, rfl⟩; rw [hprimeEq k]; exact ⟨(hpr.1 k).2.2.1, (hsubSpec k).2.2.1⟩)
    (fun ps hps => by rcases List.mem_ofFn.1 hps with ⟨k, rfl⟩; rw [hprimeEq k]; exact hpr.2.1 k)
    (fun a b hab x => by
      have haL : a.val < 2 * n + 1 := by simpa using a.isLt
      have hbL : b.val < 2 * n + 1 := by simpa using b.isLt
      have hga : (List.ofFn (vbdUncompressedConjPairAt n hn))[a] =
          vbdUncompressedConjPairAt n hn ⟨a.val, haL⟩ := List.getElem_ofFn (h := a.isLt)
      have hgb : (List.ofFn (vbdUncompressedConjPairAt n hn))[b] =
          vbdUncompressedConjPairAt n hn ⟨b.val, hbL⟩ := List.getElem_ofFn (h := b.isLt)
      rw [hga, hgb, hprimeEq, hprimeEq]
      exact hpr.2.2.1 ⟨a.val, haL⟩ ⟨b.val, hbL⟩ hab x)
    (fun x => by
      rcases hpr.2.2.2 x with ⟨k, hk⟩
      exact ⟨vbdUncompressedConjPairAt n hn k, List.mem_ofFn.2 ⟨k, rfl⟩, by rw [hprimeEq k]; exact hk⟩)
  refine ⟨ha.1, ?_, fun a => ?_⟩
  · change (assembleDecompSDD _ _ _).size ≤ 150 * n ^ 2
    rw [ha.2.1]; simp only [List.length_ofFn]
    have hsum := sum_map_ofFn_le (vbdUncompressedConjPairAt n hn) (fun ps => ps.1.size + ps.2.size) (5 * n + 22)
      fun k => by rw [hprimeEq k]; have := (hpr.1 k).2.2.2; have := (hsubSpec k).2.2.2.1; omega
    nlinarith
  · change evalSDD (assembleDecompSDD _ _ _) a = (vbdBaseFn n a && a (vbdZ n))
    rw [ha.2.2.1 a]; unfold vbdBaseFn
    apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.and_eq_true, List.mem_ofFn,
      List.mem_finRange, true_and]
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, hp, hs⟩
      rw [(hsubSpec k).2.2.2.2 a] at hs
      by_cases hcond : k.val < 2 * n ∧ k.val % 2 = 0
      · simp only [hcond.1, hcond.2, and_self, ↓reduceIte] at hs
        rw [hprimeEq k] at hp
        have hpEq : (vbdCompPairAt n hn k).1 = vbdPrimeSDD n hn ⟨k.val / 2, by omega⟩ true := by
          simp [vbdCompPairAt, hcond.1, beq_iff_eq.2 hcond.2]
        rw [hpEq, (vbdPrimeSDD_spec n hn ⟨k.val / 2, by omega⟩ true).2.2.2.2 a] at hp
        simp only [↓reduceIte, Bool.and_eq_true] at hp
        exact ⟨⟨⟨k.val / 2, by omega⟩, hp⟩, hs⟩
      · simp [hcond] at hs
    · rintro ⟨⟨i, hxi, hbi⟩, hza⟩
      refine ⟨vbdUncompressedConjPairAt n hn ⟨2 * i.val, by omega⟩, ⟨⟨2 * i.val, by omega⟩, rfl⟩, ?_, ?_⟩
      · rw [hprimeEq]
        have hpEq : (vbdCompPairAt n hn ⟨2 * i.val, by omega⟩).1 = vbdPrimeSDD n hn i true := by
          simp only [vbdCompPairAt, show 2 * i.val < 2 * n by omega, ↓reduceDIte,
            beq_iff_eq.2 (show (2 * i.val) % 2 = 0 by omega)]
          have hdiv : (⟨(2 * i.val) / 2, by omega⟩ : Fin n) = i := Fin.ext (show (2 * i.val) / 2 = i.val by omega)
          rw [hdiv]
        rw [hpEq, (vbdPrimeSDD_spec n hn i true).2.2.2.2 a]; simp [hxi, hbi]
      · rw [(hsubSpec ⟨2 * i.val, by omega⟩).2.2.2.2 a]
        simp [show 2 * i.val < 2 * n by omega, hza]

/-- **Core Exponential Cofactor Lower Bound for `vbdBaseFn n` on `vbdVL n hn`:**
any vertex `idx` in ANY SDD `G` (compressed or uncompressed) respecting `vbdVL n hn = .node vA vB`
that computes `vbdBaseFn n` forces `2 ^ n ≤ G.size`! -/
theorem vbd_baseFn_vl_lb {n : Nat} (hn : 0 < n) {G : SDD (3 * n + 1)} {idx : Nat}
    (hresp : RespectsSubtree G.nodes (vbdVL n hn) idx)
    (heval : ∀ a : Fin (3 * n + 1) → Bool, evalSDDAt G.nodes a idx = vbdBaseFn n a) :
    2 ^ n ≤ G.size := by
  have hvtL := (vbdVtree_spec n hn).2.2.2.1.1
  have hA := (vbdVtree_spec n hn).1
  have hB := (vbdVtree_spec n hn).2.1
  -- Both `vbdX 0 ∈ vA.vars` and `vbdY 0 ∈ vB.vars` are essential for `vbdBaseFn n`.
  have hx0Ess : IsEssential (vbdBaseFn n) (vbdX ⟨0, hn⟩) := by
    let a0 : Fin (3 * n + 1) → Bool := fun u => decide (u = vbdY ⟨0, hn⟩)
    refine ⟨a0, ?_⟩
    have hval : ∀ b : Bool, vbdBaseFn n (Function.update a0 (vbdX ⟨0, hn⟩) b) = b := fun b => by
      unfold vbdBaseFn
      have hY : (fun j : Fin n => Function.update a0 (vbdX ⟨0, hn⟩) b (vbdY j)) =
          fun j => decide (j = ⟨0, hn⟩) := funext fun j => by
        have hne : vbdY j ≠ vbdX ⟨0, hn⟩ := fun h => by
          have := congrArg Fin.val h; simp [vbdX, vbdY] at this; omega
        rw [Function.update_of_ne hne]; simp [a0, (vbd_injective n).2.1.eq_iff]
      rw [show (List.finRange n).any (fun i => Function.update a0 (vbdX ⟨0, hn⟩) b (vbdX i) &&
          beta n i (fun j => Function.update a0 (vbdX ⟨0, hn⟩) b (vbdY j))) =
        (List.finRange n).any (fun i => Function.update a0 (vbdX ⟨0, hn⟩) b (vbdX i) &&
          decide (i = ⟨0, hn⟩)) from by congr 1; funext i; rw [hY, beta_oneHot]]
      apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
        decide_eq_true_eq]
      exact ⟨fun ⟨i, hi, heqi⟩ => by subst heqi; simpa using hi,
        fun hb => ⟨⟨0, hn⟩, by simpa using hb, rfl⟩⟩
    rw [hval false, hval true]; decide
  have hy0Ess : IsEssential (vbdBaseFn n) (vbdY ⟨0, hn⟩) := by
    let a0 : Fin (3 * n + 1) → Bool := fun u => decide (u = vbdX ⟨0, hn⟩)
    refine ⟨a0, ?_⟩
    have hF : vbdBaseFn n (Function.update a0 (vbdY ⟨0, hn⟩) false) = false := by
      unfold vbdBaseFn; rw [Bool.eq_false_iff]; intro h
      simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true] at h
      rcases h with ⟨i, _, hbi⟩
      have hyi := ((beta_iff i _).1 hbi).1
      by_cases hi0 : i = ⟨0, hn⟩
      · subst hi0; simp at hyi
      · have hne : vbdY i ≠ vbdY ⟨0, hn⟩ := fun h => hi0 ((vbd_injective n).2.1 h)
        rw [Function.update_of_ne hne] at hyi
        have hne2 : vbdY i ≠ vbdX ⟨0, hn⟩ := fun h => by
          have := congrArg Fin.val h; simp [vbdX, vbdY] at this; omega
        simp [a0, hne2] at hyi
    have hT : vbdBaseFn n (Function.update a0 (vbdY ⟨0, hn⟩) true) = true := by
      unfold vbdBaseFn; simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]
      refine ⟨⟨0, hn⟩, ?_, (beta_iff ⟨0, hn⟩ _).2 ⟨by simp, fun j hj => absurd hj (Nat.not_lt_zero _)⟩⟩
      have hne : vbdX ⟨0, hn⟩ ≠ vbdY ⟨0, hn⟩ := fun h => by
        have := congrArg Fin.val h; simp [vbdX, vbdY] at this; omega
      rw [Function.update_of_ne hne]; simp [a0]
    rw [hF, hT]; decide
  have hfEq : (fun a => evalSDDAt G.nodes a idx) = vbdBaseFn n := funext heval
  have hresp' := hresp; rw [RespectsSubtree] at hresp'
  cases hnd : G.nodes[idx]? with
  | none => simp [hnd] at hresp'
  | some nd =>
    simp only [hnd] at hresp'
    cases nd with
    | const b =>
      rcases hx0Ess with ⟨x, hx⟩; rw [← hfEq] at hx; dsimp only at hx
      rw [evalSDDAt_const _ _ hnd, evalSDDAt_const _ _ hnd] at hx; exact absurd rfl hx
    | lit var pos =>
      have hess : essVars (vbdBaseFn n) = {var} :=
        (essVars_singleton_iff_lit _ var).2 ⟨pos, fun x => (heval x).symm.trans (evalSDDAt_lit _ _ hnd)⟩
      have h1 : vbdX ⟨0, hn⟩ = var := Finset.mem_singleton.1 (hess ▸ (mem_essVars _ _).2 hx0Ess)
      have h2 : vbdY ⟨0, hn⟩ = var := Finset.mem_singleton.1 (hess ▸ (mem_essVars _ _).2 hy0Ess)
      have h3 := congrArg Fin.val (h1.trans h2.symm); simp [vbdX, vbdY] at h3; omega
    | decomp u elems =>
      rcases hresp' with ⟨hsub, l, r, rfl, helems, hpart⟩
      have hdepU : DependsOnlyOn (vbdBaseFn n) (Vtree.node l r).vars := by
        rw [← hfEq]; exact RespectsSubtree.dependsOnlyOn (by
          rw [RespectsSubtree, hnd]; exact ⟨Vtree.Subtree.refl _, l, r, rfl, helems, hpart⟩)
      have hcov := essVars_subset_of_dependsOnlyOn hdepU
      have hx0U : vbdX ⟨0, hn⟩ ∈ (Vtree.node l r).vars := hcov ((mem_essVars _ _).2 hx0Ess)
      have hy0U : vbdY ⟨0, hn⟩ ∈ (Vtree.node l r).vars := hcov ((mem_essVars _ _).2 hy0Ess)
      have hxeq : Vtree.node l r = vbdVL n hn := by
        rcases hsub with heq | hL | hR
        · exact heq
        · have hyA : vbdY ⟨0, hn⟩ ∈ (vbdVA n hn).vars := hL.vars_subset hy0U
          rw [hA] at hyA; simp [vbdY] at hyA
        · have hxB : vbdX ⟨0, hn⟩ ∈ (vbdVB n hn).vars := hR.vars_subset hx0U
          rw [hB] at hxB; simp only [Finset.mem_filter, Finset.mem_univ, true_and, vbdX] at hxB; omega
      cases hxeq
      -- Apply `partition_size_ge_distinct_cofactors` with the `2 ^ n` assignments `x : Fin n → Bool`!
      let wit : (Fin n → Bool) → (Fin (3 * n + 1) → Bool) := fun x u =>
        if h : u.val < n then x ⟨u.val, h⟩ else false
      have hinj : Function.Injective fun x : Fin n → Bool =>
          cofactorOn (vbdVA n hn).vars (fun a => evalSDDAt G.nodes a idx) (wit x) := by
        intro x₁ x₂ heq; funext i
        let yOne : Fin (3 * n + 1) → Bool := fun u => decide (u = vbdY i)
        have hval : ∀ x : Fin n → Bool,
            cofactorOn (vbdVA n hn).vars (fun a => evalSDDAt G.nodes a idx) (wit x) yOne = x i := fun x => by
          change evalSDDAt G.nodes (spliceAssign (vbdVA n hn).vars (wit x) yOne) idx = x i
          rw [heval]; unfold vbdBaseFn
          have hYfn : (fun j : Fin n => spliceAssign (vbdVA n hn).vars (wit x) yOne (vbdY j)) =
              fun j => decide (j = i) := funext fun j => by
            have hnotA : vbdY j ∉ (vbdVA n hn).vars := by rw [hA]; simp [vbdY]
            simp [spliceAssign, hnotA, yOne, (vbd_injective n).2.1.eq_iff]
          have hXfn : ∀ j : Fin n, spliceAssign (vbdVA n hn).vars (wit x) yOne (vbdX j) = x j := fun j => by
            have hinA : vbdX j ∈ (vbdVA n hn).vars := by rw [hA]; simp [vbdX]
            simp only [spliceAssign, hinA, ↓reduceIte]; simp [wit, vbdX]
          have hrew : ((List.finRange n).any fun j =>
              spliceAssign (vbdVA n hn).vars (wit x) yOne (vbdX j) &&
              beta n j (fun k => spliceAssign (vbdVA n hn).vars (wit x) yOne (vbdY k))) =
              ((List.finRange n).any fun j => x j && decide (j = i)) := by
            congr 1; funext j; rw [hXfn j, hYfn, beta_oneHot]
          rw [hrew]; apply Bool.eq_iff_iff.2
          simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨fun ⟨j, hj, hji⟩ => by subst hji; exact hj, fun hxi => ⟨i, hxi, rfl⟩⟩
        have h1 := congrFun heq yOne; dsimp only at h1; rwa [hval x₁, hval x₂] at h1
      have hcard := partition_size_ge_distinct_cofactors hvtL.2.2 hnd
        (fun e he => by rcases helems e he with ⟨hp, hs, _, _⟩; exact ⟨hp, hs⟩)
        (fun e he => by rcases helems e he with ⟨_, _, hpl, _⟩; exact hpl.dependsOnlyOn)
        (fun e he => by rcases helems e he with ⟨_, _, _, hsr⟩; exact hsr.dependsOnlyOn)
        hpart wit hinj
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
      have hidxLt : idx < G.nodes.length := by
        by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hnd; cases hnd
      have hmem : SDDNode.decomp (vbdVL n hn) elems ∈ G.nodes := by
        rw [List.getElem?_eq_getElem hidxLt, Option.some.injEq] at hnd
        exact hnd ▸ List.getElem_mem hidxLt
      have hleSum : elems.length ≤ G.decompSize := by
        exact List.le_sum_of_mem (List.mem_map.2 ⟨SDDNode.decomp (vbdVL n hn) elems, hmem, rfl⟩)
      unfold SDD.size; omega

/-- Helper: in any compressed SDD respecting `vbdVtree n hn` computing `f` with `vbdBaseFn n`-like
cofactor separation, if `f` equals `vbdBaseFn n` or `vbdBaseFn n ∧ z`, then `2 ^ n ≤ G.size`! -/
private theorem vbd_compressed_on_vtree_lb {n : Nat} (hn : 0 < n) {G : SDD (3 * n + 1)}
    (hresp : IsSDDRespecting (vbdVtree n hn) G) (hcomp : IsCompressedSDD G)
    (withZ : Bool)
    (heval : ∀ a, evalSDD G a = if withZ then vbdBaseFn n a && a (vbdZ n) else vbdBaseFn n a) :
    2 ^ n ≤ G.size := by
  have hvt := (vbdVtree_spec n hn).2.2.2.1
  have hA := (vbdVtree_spec n hn).1; have hB := (vbdVtree_spec n hn).2.1
  have hR := (vbdVtree_spec n hn).2.2.1
  have hdepBase : DependsOnlyOn (vbdBaseFn n) (vbdVL n hn).vars := fun a b hab => by
    unfold vbdBaseFn; congr 1; funext i
    have hx : a (vbdX i) = b (vbdX i) := hab _ (Finset.mem_union_left _ (by rw [hA]; simp [vbdX]))
    have hy : (fun j => a (vbdY j)) = fun j => b (vbdY j) := funext fun j =>
      hab _ (Finset.mem_union_right _ (by rw [hB]; simp [vbdY]; omega))
    rw [hx, hy]
  -- Witness `vbdX 0` and `vbdY 0` are essential for `evalSDD G` (setting `z = true`).
  have haBaseT : vbdBaseFn n (fun _ => true) = true := by
    unfold vbdBaseFn; simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.true_and]
    exact ⟨⟨0, hn⟩, (beta_iff ⟨0, hn⟩ _).2 ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩⟩
  have haBaseF : vbdBaseFn n (fun _ => false) = false := by
    unfold vbdBaseFn; simp [beta]
  have hx0Ess : IsEssential (evalSDD G) (vbdX ⟨0, hn⟩) := by
    let a0 : Fin (3 * n + 1) → Bool := fun u => decide (u = vbdY ⟨0, hn⟩ ∨ u = vbdZ n)
    refine ⟨a0, ?_⟩
    have hval : ∀ b : Bool, evalSDD G (Function.update a0 (vbdX ⟨0, hn⟩) b) = b := fun b => by
      rw [heval]
      have hzT : Function.update a0 (vbdX ⟨0, hn⟩) b (vbdZ n) = true := by
        have hne : vbdZ n ≠ vbdX ⟨0, hn⟩ := fun h => by
          have := congrArg Fin.val h; simp [vbdZ, vbdX] at this; omega
        rw [Function.update_of_ne hne]; simp [a0]
      have hY : (fun j : Fin n => Function.update a0 (vbdX ⟨0, hn⟩) b (vbdY j)) =
          fun j => decide (j = ⟨0, hn⟩) := funext fun j => by
        have hne1 : vbdY j ≠ vbdX ⟨0, hn⟩ := fun h => by
          have := congrArg Fin.val h; simp [vbdY, vbdX] at this; omega
        have hne2 : vbdY j ≠ vbdZ n := fun h => by
          have := congrArg Fin.val h; simp [vbdY, vbdZ] at this; omega
        rw [Function.update_of_ne hne1]; simp [a0, hne2, (vbd_injective n).2.1.eq_iff]
      have hBval : vbdBaseFn n (Function.update a0 (vbdX ⟨0, hn⟩) b) = b := by
        unfold vbdBaseFn
        rw [show (List.finRange n).any (fun i => Function.update a0 (vbdX ⟨0, hn⟩) b (vbdX i) &&
            beta n i (fun j => Function.update a0 (vbdX ⟨0, hn⟩) b (vbdY j))) =
          (List.finRange n).any (fun i => Function.update a0 (vbdX ⟨0, hn⟩) b (vbdX i) &&
            decide (i = ⟨0, hn⟩)) from by congr 1; funext i; rw [hY, beta_oneHot]]
        apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, List.mem_finRange, true_and,
          Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨fun ⟨i, hi, heqi⟩ => by subst heqi; simpa using hi,
          fun hb => ⟨⟨0, hn⟩, by simpa using hb, rfl⟩⟩
      cases withZ <;> simp [hBval, hzT]
    rw [hval false, hval true]; decide
  have hy0Ess : IsEssential (evalSDD G) (vbdY ⟨0, hn⟩) := by
    let a0 : Fin (3 * n + 1) → Bool := fun u => decide (u = vbdX ⟨0, hn⟩ ∨ u = vbdZ n)
    refine ⟨a0, ?_⟩
    have hzF : Function.update a0 (vbdY ⟨0, hn⟩) false (vbdZ n) = true := by
      have hne : vbdZ n ≠ vbdY ⟨0, hn⟩ := fun h => by
        have := congrArg Fin.val h; simp [vbdZ, vbdY] at this; omega
      rw [Function.update_of_ne hne]; simp [a0]
    have hzT : Function.update a0 (vbdY ⟨0, hn⟩) true (vbdZ n) = true := by
      have hne : vbdZ n ≠ vbdY ⟨0, hn⟩ := fun h => by
        have := congrArg Fin.val h; simp [vbdZ, vbdY] at this; omega
      rw [Function.update_of_ne hne]; simp [a0]
    have hBF : vbdBaseFn n (Function.update a0 (vbdY ⟨0, hn⟩) false) = false := by
      unfold vbdBaseFn; rw [Bool.eq_false_iff]; intro h
      simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true] at h
      rcases h with ⟨i, _, hbi⟩; have hyi := ((beta_iff i _).1 hbi).1
      by_cases hi0 : i = ⟨0, hn⟩
      · subst hi0; simp at hyi
      · rw [Function.update_of_ne (fun h => hi0 ((vbd_injective n).2.1 h))] at hyi
        have hne1 : vbdY i ≠ vbdX ⟨0, hn⟩ := fun h => by
          have := congrArg Fin.val h; simp [vbdY, vbdX] at this; omega
        have hne2 : vbdY i ≠ vbdZ n := fun h => by
          have := congrArg Fin.val h; simp [vbdY, vbdZ] at this; omega
        simp [a0, hne1, hne2] at hyi
    have hBT : vbdBaseFn n (Function.update a0 (vbdY ⟨0, hn⟩) true) = true := by
      unfold vbdBaseFn; simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]
      refine ⟨⟨0, hn⟩, ?_, (beta_iff ⟨0, hn⟩ _).2 ⟨by simp, fun j hj => absurd hj (Nat.not_lt_zero _)⟩⟩
      have hne : vbdX ⟨0, hn⟩ ≠ vbdY ⟨0, hn⟩ := fun h => by
        have := congrArg Fin.val h; simp [vbdX, vbdY] at this; omega
      rw [Function.update_of_ne hne]; simp [a0]
    rw [heval, heval]; cases withZ <;> simp [hBF, hBT, hzF, hzT]
  -- Inspect root node of `G` respecting `vbdVtree n hn = .node (vbdVL n hn) (vbdVR n)`.
  have hhr := hresp.2.2; rw [RespectsSubtree] at hhr
  cases hnd : G.nodes[G.root]? with
  | none => simp [hnd] at hhr
  | some nd =>
    simp only [hnd] at hhr
    cases nd with
    | const b =>
      rcases hx0Ess with ⟨x, hx⟩; unfold evalSDD at hx
      rw [evalSDDAt_const _ _ hnd, evalSDDAt_const _ _ hnd] at hx; exact absurd rfl hx
    | lit var pos =>
      have hess : essVars (evalSDD G) = {var} :=
        (essVars_singleton_iff_lit _ var).2 ⟨pos, fun x => evalSDDAt_lit _ _ hnd⟩
      have h1 : vbdX ⟨0, hn⟩ = var := Finset.mem_singleton.1 (hess ▸ (mem_essVars _ _).2 hx0Ess)
      have h2 : vbdY ⟨0, hn⟩ = var := Finset.mem_singleton.1 (hess ▸ (mem_essVars _ _).2 hy0Ess)
      have h3 := congrArg Fin.val (h1.trans h2.symm); simp [vbdX, vbdY] at h3; omega
    | decomp u elems =>
      rcases hhr with ⟨hsub, l, r, rfl, helems, hpart⟩
      rcases hsub with heqRoot | hsubL | hsubR
      · -- Case 1: Root decomposes at `vbdVtree n hn = .node (vbdVL n hn) (vbdVR n)`.
        cases heqRoot
        -- Pick the prime `e ∈ elems` holding at `fun _ => true` (where `vbdBaseFn = true`).
        rcases hpart.2.2 (fun _ => true) with ⟨e, he, hpeT⟩
        have hlt : ∀ e' ∈ elems, e'.1 < G.root ∧ e'.2 < G.root := fun e' he' => by
          rcases helems e' he' with ⟨hp, hs, _, _⟩; exact ⟨hp, hs⟩
        have hdepP : ∀ e' ∈ elems, DependsOnlyOn (fun x => evalSDDAt G.nodes x e'.1) (vbdVL n hn).vars :=
          fun e' he' => by rcases helems e' he' with ⟨_, _, hpl, _⟩; exact hpl.dependsOnlyOn
        have hdepS : ∀ e' ∈ elems, DependsOnlyOn (fun x => evalSDDAt G.nodes x e'.2) (vbdVR n).vars :=
          fun e' he' => by rcases helems e' he' with ⟨_, _, _, hsr⟩; exact hsr.dependsOnlyOn
        -- Compute the `vbdVL`-cofactor of `evalSDD G` at any `a`:
        have hcofFormula : ∀ a y, cofactorOn (vbdVL n hn).vars (fun x => evalSDDAt G.nodes x G.root) a y =
            if vbdBaseFn n a then (if withZ then y (vbdZ n) else true) else false := fun a y => by
          change evalSDD G (spliceAssign (vbdVL n hn).vars a y) = _
          rw [heval, dependsOnlyOn_splice_left hdepBase a y]
          have hzNotL : vbdZ n ∉ (vbdVL n hn).vars :=
            Finset.disjoint_right.1 hvt.2.2 (by rw [hR]; simp [vbdZ])
          simp only [spliceAssign, hzNotL, ↓reduceIte]
          cases vbdBaseFn n a <;> cases withZ <;> simp
        -- The sub `e.2` equals the cofactor at `fun _ => true`, i.e., `fun y => if withZ then y vbdZ else true`!
        have hsubE : (fun y => evalSDDAt G.nodes y e.2) = fun y => if withZ then y (vbdZ n) else true := by
          rw [← partition_cofactor_eq_sub hvt.2.2 hnd hlt hdepP hdepS hpart he hpeT]
          funext y; rw [hcofFormula (fun _ => true) y, haBaseT]; simp
        -- By compression, prime `e.1` computes `vbdBaseFn n` identically!
        have hprimeEqBase : ∀ a, evalSDDAt G.nodes a e.1 = vbdBaseFn n a := fun a => by
          apply Bool.eq_iff_iff.2
          rw [compressed_partition_prime_iff_cofactor hvt.2.2 hnd hlt hdepP hdepS hpart
            (hcomp G.root _ elems hnd) he a, hsubE]
          constructor
          · intro hfn; have h1 := congrFun hfn (fun _ => true)
            rw [hcofFormula a (fun _ => true)] at h1
            cases hb : vbdBaseFn n a <;> cases withZ <;> simp [hb] at h1 ⊢
          · intro hba; funext y; rw [hcofFormula a y, hba]; simp
        rcases helems e he with ⟨_, _, hpl, _⟩
        exact vbd_baseFn_vl_lb hn hpl hprimeEqBase
      · -- Case 2: Root decomposes inside `vbdVL n hn` -> `evalSDD G` cannot depend on `vbdZ` (`withZ = false`)!
        have hdepL : DependsOnlyOn (evalSDD G) (vbdVL n hn).vars :=
          (respectsSubtree_of_subtree hsubL (by
            rw [RespectsSubtree, hnd]; exact ⟨Vtree.Subtree.refl _, l, r, rfl, helems, hpart⟩)).dependsOnlyOn
        cases withZ
        · exact vbd_baseFn_vl_lb hn (respectsSubtree_of_subtree hsubL (by
            rw [RespectsSubtree, hnd]; exact ⟨Vtree.Subtree.refl _, l, r, rfl, helems, hpart⟩))
            (fun a => by simpa [evalSDD] using heval a)
        · -- Contradiction: `vbdBaseFn ∧ z` depends on `z ∉ vbdVL.vars`!
          have heq := hdepL (fun _ => true) (Function.update (fun _ => true) (vbdZ n) false) fun v hv => by
            have hne : v ≠ vbdZ n := fun h => by
              subst h; exact Finset.disjoint_left.1 hvt.2.2 hv (by rw [hR]; simp [vbdZ])
            simp [Function.update_of_ne hne]
          rw [heval, heval] at heq; simp [haBaseT] at heq
      · -- Case 3: Root decomposes inside `vbdVR n` -> impossible since `vbdX 0 ∈ essVars` is not in `vbdVR.vars`!
        have hdepR : DependsOnlyOn (evalSDD G) (vbdVR n).vars :=
          (respectsSubtree_of_subtree hsubR (by
            rw [RespectsSubtree, hnd]; exact ⟨Vtree.Subtree.refl _, l, r, rfl, helems, hpart⟩)).dependsOnlyOn
        have hx0R : vbdX ⟨0, hn⟩ ∈ (vbdVR n).vars :=
          essVars_subset_of_dependsOnlyOn hdepR ((mem_essVars _ _).2 hx0Ess)
        rw [hR] at hx0R; simp [vbdX] at hx0R; omega

/-- **Flagship Theorem 1 (Van den Broeck & Darwiche, *AAAI* '15, Theorem 3):**
for every `n ≥ 1`, over the fixed full valid vtree `vbdVtree n hn`, the Boolean function `vbdBaseFn n`
admits an **uncompressed** SDD of quadratic size `≤ 150 * n ^ 2`, yet **every compressed** SDD
(trimmed or untrimmed) respecting `vbdVtree n hn` computing `vbdBaseFn n` has size `≥ 2 ^ n`! -/
theorem vbd15_thm3_uncompressed_vs_compressed_same_vtree (n : Nat) (hn : 0 < n) :
    (∃ U : SDD (3 * n + 1),
      IsSDDRespecting (vbdVtree n hn) U ∧ U.size ≤ 150 * n ^ 2 ∧
      ∀ a, evalSDD U a = vbdBaseFn n a) ∧
    (∀ C : SDD (3 * n + 1),
      IsSDDRespecting (vbdVtree n hn) C → IsCompressedSDD C →
      (∀ a, evalSDD C a = vbdBaseFn n a) → 2 ^ n ≤ C.size) := by
  have hcomp := vbdCompressedSDD_spec n hn
  have hcond := sddConditionUncompressed_spec hcomp.1 (vbdZ n) true
  refine ⟨⟨sddConditionUncompressed (vbdCompressedSDD n hn) (vbdZ n) true, hcond.1,
      hcond.2.1.trans hcomp.2.2.2.1, fun a => (hcond.2.2 a).trans
        ((hcomp.2.2.2.2 _).trans (vbdCompFn_update_z_true n a))⟩,
    fun C hC hcC hevC => vbd_compressed_on_vtree_lb hn hC hcC false (fun a => by simpa using hevC a)⟩

/-- **Flagship Theorem 2 (Van den Broeck & Darwiche, *AAAI* '15, Supplementary Theorem 6):**
conditioning (`CD`) a single variable `z := true` on the `≤ 150 * n ^ 2` **compressed, trimmed** SDD
`vbdCompressedSDD n hn` causes an exponential `2 ^ n` blowup if compression is maintained on the
same vtree `vbdVtree n hn`! -/
theorem vbd15_supp_thm6_conditioning_blowup (n : Nat) (hn : 0 < n) :
    (∃ G : SDD (3 * n + 1),
      IsSDDRespecting (vbdVtree n hn) G ∧ IsCompressedSDD G ∧ IsTrimmedSDD G ∧
      G.size ≤ 150 * n ^ 2 ∧
      ∀ C : SDD (3 * n + 1),
        IsSDDRespecting (vbdVtree n hn) C → IsCompressedSDD C →
        (∀ a, evalSDD C a = evalSDD G (Function.update a (vbdZ n) true)) →
        2 ^ n ≤ C.size) := by
  have hcomp := vbdCompressedSDD_spec n hn
  refine ⟨vbdCompressedSDD n hn, hcomp.1, hcomp.2.1, hcomp.2.2.1, hcomp.2.2.2.1,
    fun C hC hcC hevC => vbd_compressed_on_vtree_lb hn hC hcC false (fun a => ?_)⟩
  simpa using (hevC a).trans ((hcomp.2.2.2.2 _).trans (vbdCompFn_update_z_true n a))

/-- **Flagship Theorem 3 (Van den Broeck & Darwiche, *AAAI* '15, Supplementary Theorem 7):**
conjoining (`APPLY` with `&&`) the `≤ 150 * n ^ 2` **compressed, trimmed** SDD `vbdCompressedSDD n hn`
with the 1-node literal SDD `sddLit (vbdZ n) true` admits a `≤ 150 * n ^ 2` uncompressed SDD on
`vbdVtree n hn`, yet forces size `≥ 2 ^ n` in **every** compressed SDD respecting `vbdVtree n hn`! -/
theorem vbd15_supp_thm7_apply_conjunction_blowup (n : Nat) (hn : 0 < n) :
    (∃ G L U : SDD (3 * n + 1),
      IsSDDRespecting (vbdVtree n hn) G ∧ IsCompressedSDD G ∧ IsTrimmedSDD G ∧
      G.size ≤ 150 * n ^ 2 ∧
      IsSDDRespecting (vbdVtree n hn) L ∧ IsCompressedSDD L ∧ IsTrimmedSDD L ∧ L.size = 1 ∧
      IsSDDRespecting (vbdVtree n hn) U ∧ U.size ≤ 150 * n ^ 2 ∧
      (∀ a, evalSDD U a = (evalSDD G a && evalSDD L a)) ∧
      ∀ C : SDD (3 * n + 1),
        IsSDDRespecting (vbdVtree n hn) C → IsCompressedSDD C →
        (∀ a, evalSDD C a = (evalSDD G a && evalSDD L a)) →
        2 ^ n ≤ C.size) := by
  have hvt := (vbdVtree_spec n hn).2.2.2.1
  have hzMem : vbdZ n ∈ (vbdVtree n hn).vars :=
    Finset.mem_union_right _ (by rw [(vbdVtree_spec n hn).2.2.1]; simp [vbdZ])
  have hL := sddLit_spec hvt hzMem true
  have hG := vbdCompressedSDD_spec n hn
  have hU := vbdUncompressedConjSDD_spec n hn
  refine ⟨vbdCompressedSDD n hn, sddLit (vbdZ n) true, vbdUncompressedConjSDD n hn,
    hG.1, hG.2.1, hG.2.2.1, hG.2.2.2.1, hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1,
    hU.1, hU.2.1, fun a => ?_, fun C hC hcC hevC => vbd_compressed_on_vtree_lb hn hC hcC true (fun a => ?_)⟩
  · rw [hU.2.2 a, hG.2.2.2.2 a, hL.2.2.2.2 a]; exact (vbdCompFn_and_z n a).symm
  · simpa using (hevC a).trans (by rw [hG.2.2.2.2 a, hL.2.2.2.2 a]; exact vbdCompFn_and_z n a)

/-! ## Section 3: Simone Bova (`AAAI` '16) — Strict Exponential Separation `SDD_c <_s OBDD` -/

/-- Index of left-half input bit `x_i` (`0 ≤ i < n`) in `Fin (2 * n)`. -/
def bovaX {n : Nat} (i : Fin n) : Fin (2 * n) := ⟨i.val, by omega⟩

/-- Index of right-half selector bit `y_i` (`0 ≤ i < n`) in `Fin (2 * n)`. -/
def bovaY {n : Nat} (i : Fin n) : Fin (2 * n) := ⟨n + i.val, by omega⟩

/-- Injectivity of `bovaX` and `bovaY`. -/
theorem bova_injective (n : Nat) :
    Function.Injective (@bovaX n) ∧ Function.Injective (@bovaY n) :=
  ⟨fun a b h => Fin.ext (by simpa [bovaX] using congrArg Fin.val h),
   fun a b h => Fin.ext (by have := congrArg Fin.val h; simp [bovaY] at this; omega)⟩

/-- **Bova (`2016`) Generalized Hidden Weighted Bit (`generalizedHWB n`):**
over `2 * n` Boolean inputs `(x_0..x_{n-1}, y_0..y_{n-1})`, lets `w = hammingWeight x`, returns
`false` when `w = 0`, and otherwise returns `(x_{w - 1} == y_{w - 1})`. -/
def generalizedHWB (n : Nat) (z : Fin (2 * n) → Bool) : Bool :=
  let x : Fin n → Bool := fun i => z (bovaX i)
  let w := hammingWeight x
  if h : 0 < w then
    let k : Fin n := ⟨w - 1, by have := hammingWeight_le x; omega⟩
    x k == z (bovaY k)
  else false

/-- Pads `x : Fin n → Bool` with `y_j = true` for all `j : Fin n`. -/
def padYTrue {n : Nat} (x : Fin n → Bool) : Fin (2 * n) → Bool :=
  fun u => if h : u.val < n then x ⟨u.val, h⟩ else true

/-- Restricting `y_j := true` for all `j` reduces `generalizedHWB n` identically to Bryant's `hwb n`! -/
theorem generalizedHWB_padYTrue (n : Nat) (x : Fin n → Bool) :
    generalizedHWB n (padYTrue x) = hwb n x := by
  have hX1 : ∀ i : Fin n, padYTrue x (bovaX i) = x i := fun i => by simp [padYTrue, bovaX]
  have hY : ∀ i : Fin n, padYTrue x (bovaY i) = true := fun i => by
    have hnot : ¬(n + i.val < n) := by omega
    simp [padYTrue, bovaY, hnot]
  unfold generalizedHWB hwb
  simp only [hX1, hY, beq_true]

/-- Left half vtree `bovaVX` over `x_0..x_{n-1}`. -/
def bovaVX (n : Nat) (hn : 0 < n) : Vtree (2 * n) :=
  mapVarsVtree bovaX (rightLinearVtree (Equiv.refl (Fin n)) hn)

/-- Right half vtree `bovaVY` over `y_0..y_{n-1}`. -/
def bovaVY (n : Nat) (hn : 0 < n) : Vtree (2 * n) :=
  mapVarsVtree bovaY (rightLinearVtree (Equiv.refl (Fin n)) hn)

/-- Balanced two-half Bova '16 vtree `(bovaVX, bovaVY)` over all `2 * n` variables. -/
def bovaVtree (n : Nat) (hn : 0 < n) : Vtree (2 * n) :=
  .node (bovaVX n hn) (bovaVY n hn)

/-- Variable sets and fullness of `bovaVtree n hn`. -/
theorem bovaVtree_spec (n : Nat) (hn : 0 < n) :
    (bovaVX n hn).vars = Finset.univ.filter (fun u : Fin (2 * n) => u.val < n) ∧
    (bovaVY n hn).vars = Finset.univ.filter (fun u : Fin (2 * n) => n ≤ u.val) ∧
    (bovaVtree n hn).IsFull := by
  have hX : (bovaVX n hn).vars = Finset.univ.filter (fun u : Fin (2 * n) => u.val < n) := by
    rw [bovaVX, mapVarsVtree_vars, (rightLinearVtree_spec (Equiv.refl (Fin n)) hn).1.2]
    ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨i, hi⟩ => by subst hi; exact i.isLt, fun hu => ⟨⟨u.val, hu⟩, Fin.ext rfl⟩⟩
  have hY : (bovaVY n hn).vars = Finset.univ.filter (fun u : Fin (2 * n) => n ≤ u.val) := by
    rw [bovaVY, mapVarsVtree_vars, (rightLinearVtree_spec (Equiv.refl (Fin n)) hn).1.2]
    ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨i, hi⟩ => by subst hi; simp [bovaY],
      fun hu => ⟨⟨u.val - n, by omega⟩, Fin.ext (by simp [bovaY]; omega)⟩⟩
  refine ⟨hX, hY, ⟨⟨mapVarsVtree_isValid (bova_injective n).1 (rightLinearVtree_spec _ hn).1.1,
    mapVarsVtree_isValid (bova_injective n).2 (rightLinearVtree_spec _ hn).1.1, ?_⟩, ?_⟩⟩
  · rw [hX, hY, Finset.disjoint_left]; intro u h1 h2; simp at h1 h2; omega
  · unfold Vtree.CoversAll; rw [bovaVtree, Vtree.vars, hX, hY]
    ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega

/-! ### Cubic-Size Compressed Trimmed `SDD_c` for `generalizedHWB n` -/

/-- Suffix Hamming weight over indices `j ≥ i`. -/
def suffixWeight {n : Nat} (x : Fin n → Bool) (i : Nat) : Nat :=
  (Finset.univ.filter fun j : Fin n => i ≤ j.val ∧ x j = true).card

/-- `suffixWeight x 0 = hammingWeight x`. -/
theorem suffixWeight_zero {n : Nat} (x : Fin n → Bool) : suffixWeight x 0 = hammingWeight x := by
  unfold suffixWeight hammingWeight; congr 1; ext j; simp

/-- `suffixWeight x i = 0` for `n ≤ i`. -/
theorem suffixWeight_ge {n : Nat} (x : Fin n → Bool) {i : Nat} (hi : n ≤ i) : suffixWeight x i = 0 := by
  unfold suffixWeight; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _ h; have := j.isLt; omega

/-- One-step recurrence for `suffixWeight`. -/
theorem suffixWeight_step {n : Nat} (x : Fin n → Bool) {i : Nat} (hi : i < n) :
    suffixWeight x i = (if x ⟨i, hi⟩ then 1 else 0) + suffixWeight x (i + 1) := by
  unfold suffixWeight
  cases hxi : x ⟨i, hi⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hle, hxj⟩
      refine ⟨?_, hxj⟩
      by_contra hlt; have heq : j = ⟨i, hi⟩ := Fin.ext (show j.val = i by omega)
      subst heq; rw [hxi] at hxj; cases hxj
    · rintro ⟨hle, hxj⟩; exact ⟨by omega, hxj⟩
  · simp only [↓reduceIte]
    have hnot : (⟨i, hi⟩ : Fin n) ∉ Finset.univ.filter (fun j : Fin n => i + 1 ≤ j.val ∧ x j = true) := by
      simp
    have hins : Finset.univ.filter (fun j : Fin n => i ≤ j.val ∧ x j = true) =
        insert ⟨i, hi⟩ (Finset.univ.filter (fun j : Fin n => i + 1 ≤ j.val ∧ x j = true)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨hle, hxj⟩
        by_cases heq : j.val = i
        · left; exact Fin.ext heq
        · right; exact ⟨by omega, hxj⟩
      · rintro (rfl | ⟨hle, hxj⟩)
        · exact ⟨Nat.le_refl _, hxi⟩
        · exact ⟨by omega, hxj⟩
    rw [hins, Finset.card_insert_of_notMem hnot]; omega

/-- Quadratic `O(n²)` layered DP `OBDD n` under `Equiv.refl (Fin n)` deciding
`hammingWeight x = targetW ∧ match fix with | none => true | some (k, b) => x k == b`. -/
def weightBitOBDD (n : Nat) (targetW : Nat) (fix : Option (Fin n × Bool)) : OBDD n :=
  let nextChild (iNext cNext : Nat) : Nat :=
    if iNext = n then (if cNext = targetW then 1 else 0)
    else if cNext ≤ n then 2 + iNext * (n + 1) + cNext else 0
  let branches := (List.range (n * (n + 1))).map fun idx =>
    let i := idx / (n + 1)
    let c := idx % (n + 1)
    if hi : i < n then
      let v : Fin n := ⟨i, hi⟩
      let lo := match fix with
        | some (k, true) => if k.val = i then 0 else nextChild (i + 1) c
        | _ => nextChild (i + 1) c
      let hiC := match fix with
        | some (k, false) => if k.val = i then 0 else nextChild (i + 1) (c + 1)
        | _ => nextChild (i + 1) (c + 1)
      BDDNode.branch v lo hiC
    else .sink false
  ⟨[.sink false, .sink true] ++ branches, if n = 0 then (if targetW = 0 then 1 else 0) else 2⟩

/-- Specification of `weightBitOBDD`: `WellOrdered (Equiv.refl (Fin n))`, size `= 2 + n * (n + 1)`,
and exact evaluation for every `n > 0` and `targetW ≤ n`. -/
theorem weightBitOBDD_spec (n : Nat) (hn : 0 < n) (targetW : Nat) (htW : targetW ≤ n)
    (fix : Option (Fin n × Bool)) :
    WellOrdered (Equiv.refl (Fin n)) (weightBitOBDD n targetW fix) ∧
    (weightBitOBDD n targetW fix).size = 2 + n * (n + 1) ∧
    ∀ x : Fin n → Bool, evalOBDD (weightBitOBDD n targetW fix) x =
      (decide (hammingWeight x = targetW) &&
        match fix with | none => true | some (k, b) => x k == b) := by
  set nodes := (weightBitOBDD n targetW fix).nodes
  let nextChild (iNext cNext : Nat) : Nat :=
    if iNext = n then (if cNext = targetW then 1 else 0)
    else if cNext ≤ n then 2 + iNext * (n + 1) + cNext else 0
  have hlen : nodes.length = 2 + n * (n + 1) := by simp [nodes, weightBitOBDD]; omega
  have hget0 : nodes[0]? = some (.sink false) := by simp [nodes, weightBitOBDD]
  have hget1 : nodes[1]? = some (.sink true) := by simp [nodes, weightBitOBDD]
  have hgetGrid : ∀ (i c : Nat) (hi : i < n) (hc : c ≤ n),
      let lo := match fix with
        | some (k, true) => if k.val = i then 0 else nextChild (i + 1) c
        | _ => nextChild (i + 1) c
      let hiC := match fix with
        | some (k, false) => if k.val = i then 0 else nextChild (i + 1) (c + 1)
        | _ => nextChild (i + 1) (c + 1)
      nodes[2 + i * (n + 1) + c]? = some (.branch ⟨i, hi⟩ lo hiC) := fun i c hi hc => by
    have hidxLt : i * (n + 1) + c < n * (n + 1) := by
      have hmul : (i + 1) * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right (n + 1) (Nat.succ_le_of_lt hi)
      nlinarith
    have hle : ([BDDNode.sink false, BDDNode.sink true] : List (BDDNode n)).length ≤ 2 + (i * (n + 1) + c) := by
      simp
    have hlen2 : ([BDDNode.sink false, BDDNode.sink true] : List (BDDNode n)).length = 2 := rfl
    have hdiv : (i * (n + 1) + c) / (n + 1) = i := by
      rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt (by omega)]; omega
    have hmod : (i * (n + 1) + c) % (n + 1) = c := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have h2eq : 2 + i * (n + 1) + c = 2 + (i * (n + 1) + c) := by omega
    rw [h2eq]
    simp only [nodes, weightBitOBDD, List.getElem?_append_right hle, hlen2,
      Nat.add_sub_cancel_left, List.getElem?_map,
      List.getElem?_range hidxLt, Option.map_some, hdiv, hmod, hi, ↓reduceDIte, nextChild]
  have hnextOk : ∀ (i cNext : Nat) (hi : i < n),
      nextChild (i + 1) cNext < nodes.length ∧ i < idxRank (Equiv.refl (Fin n)) nodes (nextChild (i + 1) cNext) := by
    intro i cNext hi; dsimp only [nextChild]
    by_cases hlast : i + 1 = n
    · simp only [hlast, ↓reduceIte]
      split_ifs <;> refine ⟨by omega, ?_⟩
      · rw [idxRank, hget1]; simp [nodeRank]; exact hi
      · rw [idxRank, hget0]; simp [nodeRank]; exact hi
    · simp only [hlast, ↓reduceIte]
      by_cases hc : cNext ≤ n
      · simp only [hc, ↓reduceIte]
        have hi1 : i + 1 < n := by omega
        have hmul : (i + 2) * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right (n + 1) (by omega)
        refine ⟨by nlinarith, ?_⟩
        rw [idxRank, hgetGrid (i + 1) cNext hi1 hc]; simp [nodeRank]
      · simp only [hc, ↓reduceIte]
        exact ⟨by omega, by rw [idxRank, hget0]; simp [nodeRank]; exact hi⟩
  have hwo : WellOrdered (Equiv.refl (Fin n)) (weightBitOBDD n targetW fix) := by
    have hn0 : n ≠ 0 := by omega
    have hrootLt : (if n = 0 then (if targetW = 0 then 1 else 0) else 2) < nodes.length := by
      simp only [hn0, ↓reduceIte]; have : 1 * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right _ hn; omega
    refine ⟨hrootLt, fun u hu v lo hiC hnd => ?_⟩
    change u < nodes.length at hu; change nodes[u] = .branch v lo hiC at hnd
    change lo < nodes.length ∧ hiC < nodes.length ∧
      (Equiv.refl (Fin n) |>.symm v).val < idxRank (Equiv.refl (Fin n)) nodes lo ∧
      (Equiv.refl (Fin n) |>.symm v).val < idxRank (Equiv.refl (Fin n)) nodes hiC
    have hnd? : nodes[u]? = some (.branch v lo hiC) := by rw [List.getElem?_eq_getElem hu, hnd]
    match u with
    | 0 => rw [hget0] at hnd?; cases hnd?
    | 1 => rw [hget1] at hnd?; cases hnd?
    | idx + 2 =>
      have hidxLt : idx < n * (n + 1) := by omega
      let i := idx / (n + 1); let c := idx % (n + 1)
      have hi : i < n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidxLt)
      have hc : c ≤ n := by have := Nat.mod_lt idx (show 0 < n + 1 by omega); omega
      have hidxEq : idx + 2 = 2 + i * (n + 1) + c := by
        have hd := Nat.div_add_mod idx (n + 1); dsimp only [i, c]; nlinarith
      rw [hidxEq, hgetGrid i c hi hc, Option.some.injEq, BDDNode.branch.injEq] at hnd?
      rcases hnd? with ⟨rfl, rfl, rfl⟩
      have h0ok : 0 < nodes.length ∧ i < idxRank (Equiv.refl (Fin n)) nodes 0 :=
        ⟨by omega, by rw [idxRank, hget0]; simp [nodeRank]; exact hi⟩
      let lo := match fix with
        | some (k, true) => if k.val = i then 0 else nextChild (i + 1) c
        | _ => nextChild (i + 1) c
      let hiC := match fix with
        | some (k, false) => if k.val = i then 0 else nextChild (i + 1) (c + 1)
        | _ => nextChild (i + 1) (c + 1)
      have hloOk : lo < nodes.length ∧ i < idxRank (Equiv.refl (Fin n)) nodes lo := by
        dsimp only [lo]
        cases fix with
        | none => exact hnextOk i c hi
        | some p =>
          rcases p with ⟨k, b⟩
          cases b with
          | false => exact hnextOk i c hi
          | true => dsimp only; split_ifs; exact h0ok; exact hnextOk i c hi
      have hhiOk : hiC < nodes.length ∧ i < idxRank (Equiv.refl (Fin n)) nodes hiC := by
        dsimp only [hiC]
        cases fix with
        | none => exact hnextOk i (c + 1) hi
        | some p =>
          rcases p with ⟨k, b⟩
          cases b with
          | false => dsimp only; split_ifs; exact h0ok; exact hnextOk i (c + 1) hi
          | true => exact hnextOk i (c + 1) hi
      exact ⟨hloOk.1, hhiOk.1, by simpa using hloOk.2, by simpa using hhiOk.2⟩
  -- Backward induction on remaining layers `d = n - i`.
  let fixOk (x : Fin n → Bool) (i : Nat) : Bool :=
    Option.elim fix true fun p => if i ≤ p.1.val then x p.1 == p.2 else true
  have hevGrid : ∀ (x : Fin n → Bool) (d i c : Nat), i + d = n → i < n → c ≤ n →
      evalNode nodes (2 + i * (n + 1) + c) x =
        (decide (c + suffixWeight x i = targetW) && fixOk x i) := by
    intro x d; induction d with
    | zero => intro i _ hEq hi; omega
    | succ d ih =>
      intro i c hEq hi hc
      have hnd := hgetGrid i c hi hc
      let lo := match fix with
        | some (k, true) => if k.val = i then 0 else nextChild (i + 1) c
        | _ => nextChild (i + 1) c
      let hiC := match fix with
        | some (k, false) => if k.val = i then 0 else nextChild (i + 1) (c + 1)
        | _ => nextChild (i + 1) (c + 1)
      have hnd' : nodes[2 + i * (n + 1) + c]? = some (.branch ⟨i, hi⟩ lo hiC) := hnd
      rw [evalNode_branch hwo.nodes_wo hnd' x, suffixWeight_step x hi]
      have hnextEval : ∀ (c' : Nat), evalNode nodes (nextChild (i + 1) c') x =
          (decide (c' + suffixWeight x (i + 1) = targetW) && fixOk x (i + 1)) := by
        intro c'; dsimp only [nextChild]
        by_cases hlast : i + 1 = n
        · simp only [hlast, ↓reduceIte]
          rw [suffixWeight_ge x (by omega), Nat.add_zero]
          have hfixT : fixOk x n = true := by
            dsimp only [fixOk]
            cases fix with
            | none => rfl
            | some p => simp [show ¬(n ≤ p.1.val) by have := p.1.isLt; omega]
          rw [hfixT, Bool.and_true]
          split_ifs with heqW
          · rw [evalNode_sink _ 1 true hget1]; simp [heqW]
          · rw [evalNode_sink _ 0 false hget0]; simp [heqW]
        · simp only [hlast, ↓reduceIte]
          by_cases hc' : c' ≤ n
          · simp only [hc', ↓reduceIte]; exact ih (i + 1) c' (by omega) (by omega) hc'
          · simp only [hc', ↓reduceIte]; rw [evalNode_sink _ 0 false hget0]
            simp [show c' + suffixWeight x (i + 1) ≠ targetW by omega]
      have hfixCases : fix = none ∨ ∃ k b, fix = some (k, b) := by
        cases fix with
        | none => exact Or.inl rfl
        | some p => exact Or.inr ⟨p.1, p.2, rfl⟩
      cases hxi : x ⟨i, hi⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        rcases hfixCases with hfix | ⟨k, b, hfix⟩
        · have hlo : lo = nextChild (i + 1) c := by dsimp only [lo]; rw [hfix]
          rw [hlo, hnextEval c]; simp only [fixOk, hfix, Option.elim]
        · cases b
          · have hlo : lo = nextChild (i + 1) c := by dsimp only [lo]; rw [hfix]
            rw [hlo, hnextEval c]; simp only [fixOk, hfix, Option.elim]
            by_cases hki : k.val = i
            · have hkEq : k = ⟨i, hi⟩ := Fin.ext hki; subst hkEq
              simp [hxi]
            · have hiff : (i ≤ k.val) ↔ (i + 1 ≤ k.val) := by omega
              simp [hiff]
          · by_cases hki : k.val = i
            · have hlo : lo = 0 := by dsimp only [lo]; rw [hfix]; simp [hki]
              rw [hlo, evalNode_sink _ 0 false hget0]; simp only [fixOk, hfix, Option.elim]
              have hkEq : k = ⟨i, hi⟩ := Fin.ext hki; subst hkEq
              simp [hxi]
            · have hlo : lo = nextChild (i + 1) c := by dsimp only [lo]; rw [hfix]; simp [hki]
              rw [hlo, hnextEval c]; simp only [fixOk, hfix, Option.elim]
              have hiff : (i ≤ k.val) ↔ (i + 1 ≤ k.val) := by omega
              simp [hiff]
      · simp only [↓reduceIte]
        have hsumEq : c + (1 + suffixWeight x (i + 1)) = (c + 1) + suffixWeight x (i + 1) := by omega
        rw [hsumEq]
        rcases hfixCases with hfix | ⟨k, b, hfix⟩
        · have hhi : hiC = nextChild (i + 1) (c + 1) := by dsimp only [hiC]; rw [hfix]
          rw [hhi, hnextEval (c + 1)]; simp only [fixOk, hfix, Option.elim]
        · cases b
          · by_cases hki : k.val = i
            · have hhi : hiC = 0 := by dsimp only [hiC]; rw [hfix]; simp [hki]
              rw [hhi, evalNode_sink _ 0 false hget0]; simp only [fixOk, hfix, Option.elim]
              have hkEq : k = ⟨i, hi⟩ := Fin.ext hki; subst hkEq
              simp [hxi]
            · have hhi : hiC = nextChild (i + 1) (c + 1) := by dsimp only [hiC]; rw [hfix]; simp [hki]
              rw [hhi, hnextEval (c + 1)]; simp only [fixOk, hfix, Option.elim]
              have hiff : (i ≤ k.val) ↔ (i + 1 ≤ k.val) := by omega
              simp [hiff]
          · have hhi : hiC = nextChild (i + 1) (c + 1) := by dsimp only [hiC]; rw [hfix]
            rw [hhi, hnextEval (c + 1)]; simp only [fixOk, hfix, Option.elim]
            by_cases hki : k.val = i
            · have hkEq : k = ⟨i, hi⟩ := Fin.ext hki; subst hkEq
              simp [hxi]
            · have hiff : (i ≤ k.val) ↔ (i + 1 ≤ k.val) := by omega
              simp [hiff]
  refine ⟨hwo, hlen, fun x => ?_⟩
  change evalNode nodes (if n = 0 then (if targetW = 0 then 1 else 0) else 2) x = _
  simp only [show n ≠ 0 by omega, ↓reduceIte]
  have h0 := hevGrid x n 0 0 (by omega) hn (Nat.zero_le n)
  simp only [Nat.zero_mul, Nat.add_zero, Nat.zero_add, suffixWeight_zero] at h0
  rw [h0]; dsimp only [fixOk]; cases fix with
  | none => rfl
  | some p => rcases p with ⟨k, b⟩; simp

/-- One `(prime, sub)` pair at index `r : Fin (2 * n)` for `generalizedHWB n` (`2 ≤ n`). -/
def bovaPairAt (n : Nat) (hn : 2 ≤ n) (r : Fin (2 * n)) : SDD (2 * n) × SDD (2 * n) :=
  if r.val = 0 then
    (compileOBDDToLiftedSDD bovaX (weightBitOBDD n 0 none), sddConst (2 * n) false)
  else if h : r.val < 2 * n - 1 then
    let k : Fin n := ⟨(r.val - 1) / 2, by omega⟩
    let b : Bool := ((r.val - 1) % 2 == 0)
    (compileOBDDToLiftedSDD bovaX (weightBitOBDD n (k.val + 1) (some (k, b))), sddLit (bovaY k) b)
  else
    let k : Fin n := ⟨n - 1, by omega⟩
    (compileOBDDToLiftedSDD bovaX (weightBitOBDD n n (some (k, true))), sddLit (bovaY k) true)

/-- **Bova (`2016`) Explicit Cubic-Size Compressed, Trimmed SDD for `generalizedHWB n`:**
for every `2 ≤ n`, respects `bovaVtree n` with size `≤ 30 * n ^ 3`. -/
def bovaCompressedSDD (n : Nat) (hn : 2 ≤ n) : SDD (2 * n) :=
  assembleDecompSDD (bovaVX n (by omega)) (bovaVY n (by omega)) (List.ofFn (bovaPairAt n hn))

/-- Helper: Hamming weight of `fun j : Fin n => decide (j.val < m)` equals `m` whenever `m ≤ n`. -/
private theorem hammingWeight_prefix (n m : Nat) (hm : m ≤ n) :
    hammingWeight (fun j : Fin n => decide (j.val < m)) = m := by
  unfold hammingWeight
  have hcard : (Finset.univ.filter fun j : Fin n => decide (j.val < m) = true).card =
      (Finset.univ : Finset (Fin m)).card := by
    refine Finset.card_bij (fun j hj => (⟨j.val, by simp at hj; exact hj⟩ : Fin m))
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ heq => Fin.ext (congrArg (Fin.val : Fin m → Nat) heq)) ?_
    intro k _; exact ⟨⟨k.val, by omega⟩, by simp, Fin.ext rfl⟩
  rw [hcard, Finset.card_univ, Fintype.card_fin]

/-- Helper: Hamming weight of `fun j : Fin n => decide (j.val < k + 2 ∧ j.val ≠ k)` equals `k + 1`
whenever `k + 1 < n`. -/
private theorem hammingWeight_prefix_skip (n k : Nat) (hk : k + 1 < n) :
    hammingWeight (fun j : Fin n => decide (j.val < k + 2 ∧ j.val ≠ k)) = k + 1 := by
  unfold hammingWeight
  have hA := hammingWeight_prefix n (k + 2) (by omega)
  unfold hammingWeight at hA
  have hmem : (⟨k, by omega⟩ : Fin n) ∈ Finset.univ.filter (fun j : Fin n => decide (j.val < k + 2) = true) := by
    simp
  have herase : (Finset.univ.filter fun j : Fin n => decide (j.val < k + 2 ∧ j.val ≠ k) = true) =
      (Finset.univ.filter fun j : Fin n => decide (j.val < k + 2) = true).erase ⟨k, by omega⟩ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, Finset.mem_erase]
    exact ⟨fun ⟨h1, h2⟩ => ⟨fun h => h2 (congrArg Fin.val h), h1⟩,
      fun ⟨h1, h2⟩ => ⟨h2, fun h => h1 (Fin.ext h)⟩⟩
  rw [herase, Finset.card_erase_of_mem hmem, hA]; omega

/-- **Flagship Theorem 4 (Bova, *AAAI* '16 — Cubic Compressed Trimmed `SDD_c` Upper Bound for
`generalizedHWB n`):** for every `2 ≤ n`, `bovaCompressedSDD n hn` is a **compressed, trimmed** SDD
respecting `bovaVtree n` of cubic size `≤ 30 * n ^ 3` computing `generalizedHWB n`! -/
theorem bova16_ghwb_sddc_cubic_ub (n : Nat) (hn : 2 ≤ n) :
    let G := bovaCompressedSDD n hn
    IsSDDRespecting (bovaVtree n (by omega)) G ∧ IsCompressedSDD G ∧ IsTrimmedSDD G ∧
    G.size ≤ 30 * n ^ 3 ∧
    ∀ z : Fin (2 * n) → Bool, evalSDD G z = generalizedHWB n z := by
  have hpos : 0 < n := by omega
  have hvt := (bovaVtree_spec n hpos).2.2.1
  have hYvars := (bovaVtree_spec n hpos).2.1
  have hC := sddConst_spec hvt.2.1 false
  have hyMem : ∀ k : Fin n, bovaY k ∈ (bovaVY n hpos).vars := fun k => by rw [hYvars]; simp [bovaY]
  have hpairSpec : ∀ r : Fin (2 * n),
      IsSDDRespecting (bovaVX n hpos) (bovaPairAt n hn r).1 ∧
      IsCompressedSDD (bovaPairAt n hn r).1 ∧ IsTrimmedSDD (bovaPairAt n hn r).1 ∧
      (bovaPairAt n hn r).1.size ≤ 5 * (2 + n * (n + 1)) ∧
      IsSDDRespecting (bovaVY n hpos) (bovaPairAt n hn r).2 ∧
      IsCompressedSDD (bovaPairAt n hn r).2 ∧ IsTrimmedSDD (bovaPairAt n hn r).2 ∧
      (bovaPairAt n hn r).2.size = 1 ∧
      (∀ z : Fin (2 * n) → Bool,
        let x : Fin n → Bool := fun j => z (bovaX j)
        evalSDD (bovaPairAt n hn r).1 z =
          if r.val = 0 then decide (hammingWeight x = 0)
          else if h : r.val < 2 * n - 1 then
            decide (hammingWeight x = (r.val - 1) / 2 + 1) &&
              (x ⟨(r.val - 1) / 2, by omega⟩ == ((r.val - 1) % 2 == 0))
          else decide (hammingWeight x = n) && x ⟨n - 1, by omega⟩) ∧
      (∀ z : Fin (2 * n) → Bool,
        evalSDD (bovaPairAt n hn r).2 z =
          if r.val = 0 then false
          else if h : r.val < 2 * n - 1 then
            if (r.val - 1) % 2 == 0 then z (bovaY ⟨(r.val - 1) / 2, by omega⟩)
            else !z (bovaY ⟨(r.val - 1) / 2, by omega⟩)
          else z (bovaY ⟨n - 1, by omega⟩)) := fun r => by
    by_cases h0 : r.val = 0
    · simp only [bovaPairAt, h0, ↓reduceIte]
      have hwb0 := weightBitOBDD_spec n hpos 0 (Nat.zero_le n) none
      have hc0 := compileOBDDToLiftedSDD_spec hpos (bova_injective n).1 hwb0.1
      refine ⟨hc0.1, hc0.2.1, hc0.2.2.1, by rw [← hwb0.2.1]; exact hc0.2.2.2.1,
        hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, fun z => ?_, fun z => hC.2.2.2.2 z⟩
      rw [hc0.2.2.2.2 z, hwb0.2.2]; simp
    · by_cases hlt : r.val < 2 * n - 1
      · simp only [bovaPairAt, h0, hlt, ↓reduceIte, ↓reduceDIte]
        let k : Fin n := ⟨(r.val - 1) / 2, by omega⟩
        let b : Bool := ((r.val - 1) % 2 == 0)
        have hwb0 := weightBitOBDD_spec n hpos (k.val + 1) (by dsimp [k]; omega) (some (k, b))
        have hc0 := compileOBDDToLiftedSDD_spec hpos (bova_injective n).1 hwb0.1
        have hL := sddLit_spec hvt.2.1 (hyMem k) b
        refine ⟨hc0.1, hc0.2.1, hc0.2.2.1, by rw [← hwb0.2.1]; exact hc0.2.2.2.1,
          hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, fun z => ?_, fun z => hL.2.2.2.2 z⟩
        rw [hc0.2.2.2.2 z, hwb0.2.2]
      · simp only [bovaPairAt, h0, hlt, ↓reduceIte, ↓reduceDIte]
        let k : Fin n := ⟨n - 1, by omega⟩
        have hwb0 := weightBitOBDD_spec n hpos n (Nat.le_refl n) (some (k, true))
        have hc0 := compileOBDDToLiftedSDD_spec hpos (bova_injective n).1 hwb0.1
        have hL := sddLit_spec hvt.2.1 (hyMem k) true
        refine ⟨hc0.1, hc0.2.1, hc0.2.2.1, by rw [← hwb0.2.1]; exact hc0.2.2.2.1,
          hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, fun z => ?_, fun z => by simpa using hL.2.2.2.2 z⟩
        rw [hc0.2.2.2.2 z, hwb0.2.2]; simp [k]
  -- Partition properties of the `2 * n` primes.
  have hcons : ∀ ps ∈ List.ofFn (bovaPairAt n hn), ∃ z, evalSDD ps.1 z = true := by
    intro ps hps; rcases List.mem_ofFn.1 hps with ⟨r, rfl⟩
    by_cases h0 : r.val = 0
    · refine ⟨fun _ => false, ?_⟩
      rw [(hpairSpec r).2.2.2.2.2.2.2.2.1]; simp [h0, hammingWeight]
    · by_cases hlt : r.val < 2 * n - 1
      · let k : Nat := (r.val - 1) / 2
        have hk : k + 1 < n := by dsimp [k]; omega
        by_cases hpar : (r.val - 1) % 2 = 0
        · let x : Fin n → Bool := fun j => decide (j.val < k + 1)
          refine ⟨padYTrue x, ?_⟩
          rw [(hpairSpec r).2.2.2.2.2.2.2.2.1]
          simp only [h0, hlt, ↓reduceIte, ↓reduceDIte, beq_iff_eq.2 hpar, beq_true]
          have hX1 : ∀ j : Fin n, padYTrue x (bovaX j) = x j := fun j => by simp [padYTrue, bovaX]
          have hX : (fun j : Fin n => padYTrue x (bovaX j)) = x := funext hX1
          rw [hX, hammingWeight_prefix n (k + 1) (by omega), hX1]; simp [x, k]
        · let x : Fin n → Bool := fun j => decide (j.val < k + 2 ∧ j.val ≠ k)
          refine ⟨padYTrue x, ?_⟩
          rw [(hpairSpec r).2.2.2.2.2.2.2.2.1]
          simp only [h0, hlt, ↓reduceIte, ↓reduceDIte, beq_eq_false_iff_ne.2 hpar, beq_false]
          have hX1 : ∀ j : Fin n, padYTrue x (bovaX j) = x j := fun j => by simp [padYTrue, bovaX]
          have hX : (fun j : Fin n => padYTrue x (bovaX j)) = x := funext hX1
          rw [hX, hammingWeight_prefix_skip n k hk, hX1]; simp [x, k]
      · refine ⟨fun _ => true, ?_⟩
        rw [(hpairSpec r).2.2.2.2.2.2.2.2.1]
        simp only [h0, hlt, ↓reduceIte, ↓reduceDIte, Bool.and_true, decide_eq_true_eq]
        unfold hammingWeight; simp
  have hexcl : ∀ a b : Fin (List.ofFn (bovaPairAt n hn)).length, a.val < b.val →
      ∀ z, ¬(evalSDD (List.ofFn (bovaPairAt n hn))[a].1 z = true ∧
             evalSDD (List.ofFn (bovaPairAt n hn))[b].1 z = true) := by
    intro a b hab z ⟨ha, hb⟩
    have haL : a.val < 2 * n := by simpa using a.isLt
    have hbL : b.val < 2 * n := by simpa using b.isLt
    have hga : (List.ofFn (bovaPairAt n hn))[a] = bovaPairAt n hn ⟨a.val, haL⟩ := List.getElem_ofFn (h := a.isLt)
    have hgb : (List.ofFn (bovaPairAt n hn))[b] = bovaPairAt n hn ⟨b.val, hbL⟩ := List.getElem_ofFn (h := b.isLt)
    rw [hga, (hpairSpec ⟨a.val, haL⟩).2.2.2.2.2.2.2.2.1 z] at ha
    rw [hgb, (hpairSpec ⟨b.val, hbL⟩).2.2.2.2.2.2.2.2.1 z] at hb
    set x : Fin n → Bool := fun j => z (bovaX j)
    have hb0 : b.val ≠ 0 := by omega
    by_cases ha0 : a.val = 0
    · simp only [ha0, ↓reduceIte, decide_eq_true_eq] at ha
      by_cases hblt : b.val < 2 * n - 1
      · simp only [hb0, hblt, ↓reduceIte, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at hb; omega
      · simp only [hb0, hblt, ↓reduceIte, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at hb; omega
    · have halt : a.val < 2 * n - 1 := by omega
      simp only [ha0, halt, ↓reduceIte, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at ha
      by_cases hblt : b.val < 2 * n - 1
      · simp only [hb0, hblt, ↓reduceIte, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at hb
        have hdivEq : (a.val - 1) / 2 = (b.val - 1) / 2 := by omega
        have hap : (a.val - 1) % 2 = 0 := by omega
        have hbp : (b.val - 1) % 2 = 1 := by omega
        have hfin : (⟨(a.val - 1) / 2, by omega⟩ : Fin n) = ⟨(b.val - 1) / 2, by omega⟩ := Fin.ext hdivEq
        have haT := ha.2; have hbF := hb.2
        rw [hfin, beq_iff_eq.2 hap, beq_true] at haT
        rw [beq_eq_false_iff_ne.2 (by omega : (b.val - 1) % 2 ≠ 0), beq_false] at hbF
        rw [haT] at hbF; cases hbF
      · simp only [hb0, hblt, ↓reduceIte, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at hb; omega
  have hexh : ∀ z : Fin (2 * n) → Bool, ∃ ps ∈ List.ofFn (bovaPairAt n hn), evalSDD ps.1 z = true := by
    intro z; let x : Fin n → Bool := fun j => z (bovaX j); let w := hammingWeight x
    have hwLe : w ≤ n := hammingWeight_le x
    by_cases hw0 : w = 0
    · refine ⟨bovaPairAt n hn ⟨0, by omega⟩, List.mem_ofFn.2 ⟨⟨0, by omega⟩, rfl⟩, ?_⟩
      rw [(hpairSpec ⟨0, by omega⟩).2.2.2.2.2.2.2.2.1 z]
      simp only [↓reduceIte, decide_eq_true_eq]; exact hw0
    · by_cases hwn : w = n
      · refine ⟨bovaPairAt n hn ⟨2 * n - 1, by omega⟩, List.mem_ofFn.2 ⟨⟨2 * n - 1, by omega⟩, rfl⟩, ?_⟩
        rw [(hpairSpec ⟨2 * n - 1, by omega⟩).2.2.2.2.2.2.2.2.1 z]
        simp only [show 2 * n - 1 ≠ 0 by omega, show ¬(2 * n - 1 < 2 * n - 1) by omega,
          ↓reduceIte, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨hwn, ?_⟩
        -- Since `hammingWeight x = n`, every bit of `x` is `true`!
        have hallT : Finset.univ.filter (fun j : Fin n => x j = true) = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hwn)
        have hm := (Finset.ext_iff.1 hallT ⟨n - 1, by omega⟩).2 (Finset.mem_univ _)
        simpa using hm
      · let k : Fin n := ⟨w - 1, by omega⟩
        cases hxk : x k
        · let r : Fin (2 * n) := ⟨2 * k.val + 2, by dsimp [k]; omega⟩
          refine ⟨bovaPairAt n hn r, List.mem_ofFn.2 ⟨r, rfl⟩, ?_⟩
          rw [(hpairSpec r).2.2.2.2.2.2.2.2.1 z]
          simp only [r, show 2 * k.val + 2 ≠ 0 by omega, show 2 * k.val + 2 < 2 * n - 1 by dsimp [k]; omega,
            ↓reduceIte, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq,
            beq_eq_false_iff_ne.2 (show (2 * k.val + 2 - 1) % 2 ≠ 0 by omega), beq_false]
          have hdiv : (⟨(2 * k.val + 2 - 1) / 2, by omega⟩ : Fin n) = k :=
            Fin.ext (show (2 * k.val + 2 - 1) / 2 = k.val by omega)
          exact ⟨by change w = _; dsimp only [k]; omega, by rw [hdiv]; change (!x k) = true; rw [hxk]; rfl⟩
        · let r : Fin (2 * n) := ⟨2 * k.val + 1, by dsimp [k]; omega⟩
          refine ⟨bovaPairAt n hn r, List.mem_ofFn.2 ⟨r, rfl⟩, ?_⟩
          rw [(hpairSpec r).2.2.2.2.2.2.2.2.1 z]
          simp only [r, show 2 * k.val + 1 ≠ 0 by omega, show 2 * k.val + 1 < 2 * n - 1 by dsimp [k]; omega,
            ↓reduceIte, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq,
            beq_iff_eq.2 (show (2 * k.val + 1 - 1) % 2 = 0 by omega), beq_true]
          have hdiv : (⟨(2 * k.val + 1 - 1) / 2, by omega⟩ : Fin n) = k :=
            Fin.ext (show (2 * k.val + 1 - 1) / 2 = k.val by omega)
          exact ⟨by change w = _; dsimp only [k]; omega, by rw [hdiv]; exact hxk⟩
  have ha := assembleDecompSDD_spec hvt (List.ofFn (bovaPairAt n hn))
    (fun ps hps => by rcases List.mem_ofFn.1 hps with ⟨r, rfl⟩; exact ⟨(hpairSpec r).1, (hpairSpec r).2.2.2.2.1⟩)
    (fun ps hps => by rcases List.mem_ofFn.1 hps with ⟨r, rfl⟩; exact ⟨(hpairSpec r).2.1, (hpairSpec r).2.2.2.2.2.1⟩)
    (fun ps hps => by
      rcases List.mem_ofFn.1 hps with ⟨r, rfl⟩; exact ⟨(hpairSpec r).2.2.1, (hpairSpec r).2.2.2.2.2.2.1⟩)
    hcons hexcl hexh
  -- Compression: all `2 * n` subs (`false`, `y_k`, `¬y_k`, `y_{n-1}`) are pairwise distinct!
  have hcomp : IsCompressedSDD (bovaCompressedSDD n hn) := ha.2.2.2.1 fun a b hab => by
    have haL : a.val < 2 * n := by simpa using a.isLt
    have hbL : b.val < 2 * n := by simpa using b.isLt
    have hga : (List.ofFn (bovaPairAt n hn))[a] = bovaPairAt n hn ⟨a.val, haL⟩ := List.getElem_ofFn (h := a.isLt)
    have hgb : (List.ofFn (bovaPairAt n hn))[b] = bovaPairAt n hn ⟨b.val, hbL⟩ := List.getElem_ofFn (h := b.isLt)
    rw [hga, hgb]
    have hsubEq : ∀ (r : Fin (2 * n)) (z : Fin (2 * n) → Bool),
        evalSDD (bovaPairAt n hn r).2 z =
          if r.val = 0 then false
          else if h : r.val < 2 * n - 1 then
            if (r.val - 1) % 2 == 0 then z (bovaY ⟨(r.val - 1) / 2, by omega⟩)
            else !z (bovaY ⟨(r.val - 1) / 2, by omega⟩)
          else z (bovaY ⟨n - 1, by omega⟩) := fun r z => (hpairSpec r).2.2.2.2.2.2.2.2.2 z
    have hb0 : b.val ≠ 0 := by omega
    by_cases ha0 : a.val = 0
    · by_cases hblt : b.val < 2 * n - 1
      · by_cases hbp : (b.val - 1) % 2 = 0
        · refine ⟨fun _ => true, ?_⟩
          rw [hsubEq, hsubEq]; simp [ha0, hb0, hblt, beq_iff_eq.2 hbp]
        · refine ⟨fun _ => false, ?_⟩
          rw [hsubEq, hsubEq]; simp [ha0, hb0, hblt, beq_eq_false_iff_ne.2 hbp]
      · refine ⟨fun _ => true, ?_⟩; rw [hsubEq, hsubEq]; simp [ha0, hb0, hblt]
    · have halt : a.val < 2 * n - 1 := by omega
      let ka : Fin n := ⟨(a.val - 1) / 2, by omega⟩
      by_cases hblt : b.val < 2 * n - 1
      · let kb : Fin n := ⟨(b.val - 1) / 2, by omega⟩
        by_cases hap : (a.val - 1) % 2 = 0
        · by_cases hbp : (b.val - 1) % 2 = 0
          · -- `y_{ka}` vs `y_{kb}` with `ka ≠ kb`.
            have hne : ka ≠ kb := fun h => by have := congrArg Fin.val h; dsimp [ka, kb] at this; omega
            refine ⟨fun u => decide (u = bovaY ka), ?_⟩
            rw [hsubEq, hsubEq]
            simp only [ha0, hb0, halt, hblt, ↓reduceIte, ↓reduceDIte, beq_iff_eq.2 hap, beq_iff_eq.2 hbp]
            change decide (bovaY ka = bovaY ka) ≠ decide (bovaY kb = bovaY ka)
            simp [(bova_injective n).2.eq_iff, hne.symm]
          · -- `y_{ka}` vs `¬y_{kb}`: on all-false, `false ≠ true`!
            refine ⟨fun _ => false, ?_⟩
            rw [hsubEq, hsubEq]
            simp [ha0, hb0, halt, hblt, beq_iff_eq.2 hap, beq_eq_false_iff_ne.2 hbp]
        · by_cases hbp : (b.val - 1) % 2 = 0
          · -- `¬y_{ka}` vs `y_{kb}`: on all-false, `true ≠ false`!
            refine ⟨fun _ => false, ?_⟩
            rw [hsubEq, hsubEq]
            simp [ha0, hb0, halt, hblt, beq_eq_false_iff_ne.2 hap, beq_iff_eq.2 hbp]
          · -- `¬y_{ka}` vs `¬y_{kb}` with `ka ≠ kb`.
            have hne : ka ≠ kb := fun h => by have := congrArg Fin.val h; dsimp [ka, kb] at this; omega
            refine ⟨fun u => decide (u = bovaY ka), ?_⟩
            rw [hsubEq, hsubEq]
            simp only [ha0, hb0, halt, hblt, ↓reduceIte, ↓reduceDIte,
              beq_eq_false_iff_ne.2 hap, beq_eq_false_iff_ne.2 hbp, Bool.false_eq_true]
            change (!decide (bovaY ka = bovaY ka)) ≠ (!decide (bovaY kb = bovaY ka))
            simp [(bova_injective n).2.eq_iff, hne.symm]
      · -- `a < 2*n - 1` vs `b = 2*n - 1` (`y_{n-1}`), where `ka < n - 1`!
        let kn : Fin n := ⟨n - 1, by omega⟩
        have hne : ka ≠ kn := fun h => by have := congrArg Fin.val h; dsimp [ka, kn] at this; omega
        by_cases hap : (a.val - 1) % 2 = 0
        · refine ⟨fun u => decide (u = bovaY ka), ?_⟩
          rw [hsubEq, hsubEq]
          simp only [ha0, hb0, halt, hblt, ↓reduceIte, ↓reduceDIte, beq_iff_eq.2 hap]
          change decide (bovaY ka = bovaY ka) ≠ decide (bovaY kn = bovaY ka)
          simp [(bova_injective n).2.eq_iff, hne.symm]
        · refine ⟨fun _ => false, ?_⟩
          rw [hsubEq, hsubEq]; simp [ha0, hb0, halt, hblt, beq_eq_false_iff_ne.2 hap]
  -- Trimming: `2 ≤ 2 * n` and last sub `y_{n-1}` is non-constant (`true` on all-true, `false` on all-false).
  have htrim : IsTrimmedSDD (bovaCompressedSDD n hn) := ha.2.2.2.2 ⟨by simp; omega,
    bovaPairAt n hn ⟨2 * n - 1, by omega⟩, List.mem_ofFn.2 ⟨⟨2 * n - 1, by omega⟩, rfl⟩,
    fun _ => true, fun _ => false, by
      rw [(hpairSpec ⟨2 * n - 1, by omega⟩).2.2.2.2.2.2.2.2.2,
          (hpairSpec ⟨2 * n - 1, by omega⟩).2.2.2.2.2.2.2.2.2]
      simp [show 2 * n - 1 ≠ 0 by omega]⟩
  -- Cubic size bound `≤ 30 * n ^ 3`.
  have hsz : (bovaCompressedSDD n hn).size ≤ 30 * n ^ 3 := by
    change (assembleDecompSDD _ _ _).size ≤ 30 * n ^ 3
    rw [ha.2.1]; simp only [List.length_ofFn]
    have hsum := sum_map_ofFn_le (bovaPairAt n hn) (fun ps => ps.1.size + ps.2.size)
      (5 * (2 + n * (n + 1)) + 1)
      fun r => by have := (hpairSpec r).2.2.2.1; have := (hpairSpec r).2.2.2.2.2.2.2.1; omega
    have hcube : n ^ 3 = n * n * n := by ring
    nlinarith
  -- Exact evaluation `= generalizedHWB n`.
  have hev : ∀ z : Fin (2 * n) → Bool, evalSDD (bovaCompressedSDD n hn) z = generalizedHWB n z := fun z => by
    change evalSDD (assembleDecompSDD _ _ _) z = generalizedHWB n z
    rw [ha.2.2.1 z]; unfold generalizedHWB; dsimp only
    have hwLe : hammingWeight (fun i => z (bovaX i)) ≤ n := hammingWeight_le _
    by_cases hwPos : 0 < hammingWeight (fun i => z (bovaX i))
    · simp only [hwPos, ↓reduceDIte]
      apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, List.mem_ofFn, Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨_, ⟨r, rfl⟩, hp, hs⟩
        rw [(hpairSpec r).2.2.2.2.2.2.2.2.1 z] at hp
        rw [(hpairSpec r).2.2.2.2.2.2.2.2.2 z] at hs
        by_cases h0 : r.val = 0
        · simp [h0] at hs
        · by_cases hlt : r.val < 2 * n - 1
          · simp only [h0, hlt, ↓reduceIte, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at hp hs
            have hkEq : (⟨hammingWeight (fun i => z (bovaX i)) - 1, by omega⟩ : Fin n) =
                ⟨(r.val - 1) / 2, by omega⟩ :=
              Fin.ext (show hammingWeight (fun i => z (bovaX i)) - 1 = (r.val - 1) / 2 by omega)
            rw [hkEq]
            cases hpar : ((r.val - 1) % 2 == 0) <;> simp only [hpar, Bool.false_eq_true, ↓reduceIte] at hp hs
            · have hxf : z (bovaX ⟨(r.val - 1) / 2, by omega⟩) = false := by simpa using hp.2
              have hyf : z (bovaY ⟨(r.val - 1) / 2, by omega⟩) = false := by simpa using hs
              rw [hxf, hyf]
            · have hxt : z (bovaX ⟨(r.val - 1) / 2, by omega⟩) = true := by simpa using hp.2
              rw [hxt, hs]
          · simp only [h0, hlt, ↓reduceIte, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at hp hs
            have hkEq : (⟨hammingWeight (fun i => z (bovaX i)) - 1, by omega⟩ : Fin n) =
                ⟨n - 1, by omega⟩ :=
              Fin.ext (show hammingWeight (fun i => z (bovaX i)) - 1 = n - 1 by omega)
            rw [hkEq, hp.2, hs]
      · intro hgh
        by_cases hwn : hammingWeight (fun i => z (bovaX i)) = n
        · have hallT : Finset.univ.filter (fun j : Fin n => z (bovaX j) = true) = Finset.univ :=
            Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hwn)
          have hxn : z (bovaX ⟨n - 1, by omega⟩) = true := by
            have := (Finset.ext_iff.1 hallT ⟨n - 1, by omega⟩).2 (Finset.mem_univ _); simpa using this
          have hkEq : (⟨hammingWeight (fun i => z (bovaX i)) - 1, by omega⟩ : Fin n) =
              ⟨n - 1, by omega⟩ :=
            Fin.ext (show hammingWeight (fun i => z (bovaX i)) - 1 = n - 1 by omega)
          rw [hkEq, hxn] at hgh
          refine ⟨bovaPairAt n hn ⟨2 * n - 1, by omega⟩, ⟨⟨2 * n - 1, by omega⟩, rfl⟩, ?_, ?_⟩
          · rw [(hpairSpec ⟨2 * n - 1, by omega⟩).2.2.2.2.2.2.2.2.1 z]
            simp only [show 2 * n - 1 ≠ 0 by omega, show ¬(2 * n - 1 < 2 * n - 1) by omega,
              ↓reduceIte, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨hwn, hxn⟩
          · rw [(hpairSpec ⟨2 * n - 1, by omega⟩).2.2.2.2.2.2.2.2.2 z]
            simp [show 2 * n - 1 ≠ 0 by omega, hgh.symm]
        · let k : Fin n := ⟨hammingWeight (fun i => z (bovaX i)) - 1, by omega⟩
          cases hxk : z (bovaX k)
          · have hyk : z (bovaY k) = false := hgh.symm.trans hxk
            let r : Fin (2 * n) := ⟨2 * k.val + 2, by dsimp [k]; omega⟩
            have hdiv : (⟨(r.val - 1) / 2, by dsimp [r, k]; omega⟩ : Fin n) = k :=
              Fin.ext (show (2 * k.val + 2 - 1) / 2 = k.val by omega)
            refine ⟨bovaPairAt n hn r, ⟨r, rfl⟩, ?_, ?_⟩
            · rw [(hpairSpec r).2.2.2.2.2.2.2.2.1 z]
              simp only [r, show 2 * k.val + 2 ≠ 0 by omega, show 2 * k.val + 2 < 2 * n - 1 by dsimp [k]; omega,
                ↓reduceIte, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq,
                beq_eq_false_iff_ne.2 (show (2 * k.val + 2 - 1) % 2 ≠ 0 by omega), beq_false]
              exact ⟨by dsimp [k]; omega, by rw [hdiv, hxk]; rfl⟩
            · rw [(hpairSpec r).2.2.2.2.2.2.2.2.2 z]
              simp only [r, show 2 * k.val + 2 ≠ 0 by omega, show 2 * k.val + 2 < 2 * n - 1 by dsimp [k]; omega,
                ↓reduceIte, ↓reduceDIte, beq_eq_false_iff_ne.2 (show (2 * k.val + 2 - 1) % 2 ≠ 0 by omega),
                Bool.false_eq_true]
              rw [hdiv, hyk]; rfl
          · have hyk : z (bovaY k) = true := hgh.symm.trans hxk
            let r : Fin (2 * n) := ⟨2 * k.val + 1, by dsimp [k]; omega⟩
            have hdiv : (⟨(r.val - 1) / 2, by dsimp [r, k]; omega⟩ : Fin n) = k :=
              Fin.ext (show (2 * k.val + 1 - 1) / 2 = k.val by omega)
            refine ⟨bovaPairAt n hn r, ⟨r, rfl⟩, ?_, ?_⟩
            · rw [(hpairSpec r).2.2.2.2.2.2.2.2.1 z]
              simp only [r, show 2 * k.val + 1 ≠ 0 by omega, show 2 * k.val + 1 < 2 * n - 1 by dsimp [k]; omega,
                ↓reduceIte, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq,
                beq_iff_eq.2 (show (2 * k.val + 1 - 1) % 2 = 0 by omega), beq_true]
              exact ⟨by dsimp [k]; omega, by rw [hdiv]; exact hxk⟩
            · rw [(hpairSpec r).2.2.2.2.2.2.2.2.2 z]
              simp only [r, show 2 * k.val + 1 ≠ 0 by omega, show 2 * k.val + 1 < 2 * n - 1 by dsimp [k]; omega,
                ↓reduceIte, ↓reduceDIte, beq_iff_eq.2 (show (2 * k.val + 1 - 1) % 2 = 0 by omega)]
              rw [hdiv]; exact hyk
    · simp only [hwPos, ↓reduceDIte, Bool.eq_false_iff, ne_eq, List.any_eq_true, List.mem_ofFn,
        Bool.and_eq_true, not_exists, not_and]
      rintro _ ⟨r, rfl⟩ hp hs
      rw [(hpairSpec r).2.2.2.2.2.2.2.2.1 z] at hp
      rw [(hpairSpec r).2.2.2.2.2.2.2.2.2 z] at hs
      by_cases h0 : r.val = 0
      · simp [h0] at hs
      · by_cases hlt : r.val < 2 * n - 1
        · simp only [h0, hlt, ↓reduceIte, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at hp; omega
        · simp only [h0, hlt, ↓reduceIte, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at hp; omega
  exact ⟨ha.1, hcomp, htrim, hsz, hev⟩

/-! ### Order-Independent Exponential `OBDD` Lower Bound on `generalizedHWB n` -/

/-- Relative rank of `x_i` among `{x_0..x_{n-1}}` under an arbitrary ordering `π : Equiv.Perm (Fin (2 * n))`. -/
def rankX {n : Nat} (π : Equiv.Perm (Fin (2 * n))) (i : Fin n) : Nat :=
  (Finset.univ.filter fun j : Fin n => (π.symm (bovaX j)).val < (π.symm (bovaX i)).val).card

/-- `rankX π i < n` for every `i : Fin n`. -/
theorem rankX_lt {n : Nat} (π : Equiv.Perm (Fin (2 * n))) (i : Fin n) : rankX π i < n := by
  have hsub : (Finset.univ.filter fun j : Fin n => (π.symm (bovaX j)).val < (π.symm (bovaX i)).val) ⊆
      Finset.univ.erase i := by
    intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact Finset.mem_erase.2 ⟨fun heq => by subst heq; omega, Finset.mem_univ _⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hle
  unfold rankX; have := i.isLt; omega

/-- `rankX` strictly preserves the relative `π`-order on `x`-variables. -/
theorem rankX_lt_of_rank_lt {n : Nat} (π : Equiv.Perm (Fin (2 * n))) {i₁ i₂ : Fin n}
    (hlt : (π.symm (bovaX i₁)).val < (π.symm (bovaX i₂)).val) : rankX π i₁ < rankX π i₂ := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun j hj => ?_, fun heq => ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
  · have hmem : i₁ ∈ Finset.univ.filter (fun j : Fin n => (π.symm (bovaX j)).val < (π.symm (bovaX i₂)).val) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩
    rw [← heq] at hmem; simp at hmem

/-- Induced variable ordering `permX π : Equiv.Perm (Fin n)` preserving the relative `π`-order
of `x_0..x_{n-1}`. -/
noncomputable def permX {n : Nat} (π : Equiv.Perm (Fin (2 * n))) : Equiv.Perm (Fin n) :=
  let f : Fin n → Fin n := fun i => ⟨rankX π i, rankX_lt π i⟩
  have hinj : Function.Injective f := fun a b hab => by
    by_contra hne
    have hval : rankX π a = rankX π b := congrArg Fin.val hab
    have hneP : (π.symm (bovaX a)).val ≠ (π.symm (bovaX b)).val := fun h =>
      hne ((bova_injective n).1 (π.symm.injective (Fin.ext h)))
    rcases Nat.lt_or_gt_of_ne hneP with hlt | hgt
    · have := rankX_lt_of_rank_lt π hlt; omega
    · have := rankX_lt_of_rank_lt π hgt; omega
  (Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj)).symm

/-- `permX π` strictly preserves the `π`-ordering of `x`-variables! -/
theorem permX_rank_lt {n : Nat} (π : Equiv.Perm (Fin (2 * n))) {i₁ i₂ : Fin n}
    (hlt : (π.symm (bovaX i₁)).val < (π.symm (bovaX i₂)).val) :
    ((permX π).symm i₁).val < ((permX π).symm i₂).val := by
  change rankX π i₁ < rankX π i₂
  exact rankX_lt_of_rank_lt π hlt

/-- Follows `hi` branches of `y`-variables (setting `y_j := true`) until reaching a sink or `x`-branch. -/
def followYTrue {n : Nat} (nodes : List (BDDNode (2 * n))) : Nat → Nat → Nat
  | 0, u => u
  | fuel + 1, u =>
      match nodes[u]? with
      | some (.branch v _ hi) => if v.val < n then u else followYTrue nodes fuel hi
      | _ => u

/-- Projects a `(2 * n)`-variable OBDD onto `Fin n` by fixing `y_j := true` without increasing size! -/
def projectYTrue {n : Nat} (G : OBDD (2 * n)) : OBDD n :=
  let res := followYTrue G.nodes (2 * n + 1)
  ⟨G.nodes.map fun nd => match nd with
    | .sink b => .sink b
    | .branch v lo hi => if h : v.val < n then .branch ⟨v.val, h⟩ (res lo) (res hi) else .sink false,
   res G.root⟩

/-- Complete specification of `projectYTrue`: preserves size identically, is `WellOrdered (permX π)`,
and evaluates identically to `evalOBDD G (padYTrue x)`. -/
theorem projectYTrue_spec {n : Nat} (π : Equiv.Perm (Fin (2 * n))) (G : OBDD (2 * n))
    (hwo : WellOrdered π G) :
    WellOrdered (permX π) (projectYTrue G) ∧
    (projectYTrue G).size = G.size ∧
    ∀ x : Fin n → Bool, evalOBDD (projectYTrue G) x = evalOBDD G (padYTrue x) := by
  have hfollow : ∀ (k u : Nat), u < G.nodes.length → 2 * n - idxRank π G.nodes u ≤ k →
      ∀ (fuel : Nat), 2 * n - idxRank π G.nodes u ≤ fuel →
        let r := followYTrue G.nodes fuel u
        r < G.nodes.length ∧
        idxRank π G.nodes u ≤ idxRank π G.nodes r ∧
        (∀ v lo hi, G.nodes[r]? = some (.branch v lo hi) → v.val < n) ∧
        (∀ x : Fin n → Bool, evalNode G.nodes r (padYTrue x) = evalNode G.nodes u (padYTrue x)) := by
    intro k; induction k with
    | zero =>
      intro u hu hle fuel _
      have hrank : idxRank π G.nodes u = 2 * n := by have := idxRank_le π G.nodes u; omega
      have hnotBr : ∀ v lo hi, G.nodes[u]? ≠ some (.branch v lo hi) := fun v lo hi h => by
        have : idxRank π G.nodes u = (π.symm v).val := by simp [idxRank, h, nodeRank]
        have := (π.symm v).isLt; omega
      have hfix : followYTrue G.nodes fuel u = u := by
        cases fuel with
        | zero => rfl
        | succ f =>
          unfold followYTrue
          cases hnd : G.nodes[u]? with
          | none => rfl
          | some nd => cases nd with
            | sink _ => rfl
            | branch v lo hi => exact absurd hnd (hnotBr v lo hi)
      rw [hfix]; exact ⟨hu, Nat.le_refl _, fun v lo hi h => absurd h (hnotBr v lo hi), fun _ => rfl⟩
    | succ k ih =>
      intro u hu hle fuel hfuel
      cases hnd : G.nodes[u]? with
      | none => rw [List.getElem?_eq_getElem hu] at hnd; cases hnd
      | some nd =>
        cases nd with
        | sink b =>
          have hfix : followYTrue G.nodes fuel u = u := by cases fuel <;> simp [followYTrue, hnd]
          rw [hfix]; refine ⟨hu, Nat.le_refl _, fun _ _ _ h => ?_, fun _ => rfl⟩
          rw [hnd] at h; cases h
        | branch v lo hi =>
          by_cases hv : v.val < n
          · have hfix : followYTrue G.nodes fuel u = u := by cases fuel <;> simp [followYTrue, hnd, hv]
            rw [hfix]; exact ⟨hu, Nat.le_refl _, fun v' _ _ h => by
              rw [hnd, Option.some.injEq, BDDNode.branch.injEq] at h; rcases h with ⟨rfl, _, _⟩; exact hv,
              fun _ => rfl⟩
          · have hrankU : idxRank π G.nodes u = (π.symm v).val := by simp [idxRank, hnd, nodeRank]
            have hlt2n : (π.symm v).val < 2 * n := (π.symm v).isLt
            have hfuelPos : 0 < fuel := by omega
            cases fuel with
            | zero => omega
            | succ fuel' =>
              have hstep : followYTrue G.nodes (fuel' + 1) u = followYTrue G.nodes fuel' hi := by
                simp [followYTrue, hnd, hv]
              rw [hstep]
              have hgu : G.nodes[u] = .branch v lo hi := by
                rw [List.getElem?_eq_getElem hu, Option.some.injEq] at hnd; exact hnd
              have hchild := hwo.nodes_wo u hu v lo hi hgu
              have hih := ih hi hchild.2.1 (by omega) fuel' (by omega)
              refine ⟨hih.1, by omega, hih.2.2.1, fun x => ?_⟩
              rw [hih.2.2.2 x, evalNode_branch hwo.nodes_wo hnd (padYTrue x)]
              simp [padYTrue, hv]
  have hresSpec : ∀ u, u < G.nodes.length →
      let r := followYTrue G.nodes (2 * n + 1) u
      r < G.nodes.length ∧ idxRank π G.nodes u ≤ idxRank π G.nodes r ∧
      (∀ v lo hi, G.nodes[r]? = some (.branch v lo hi) → v.val < n) ∧
      (∀ x : Fin n → Bool, evalNode G.nodes r (padYTrue x) = evalNode G.nodes u (padYTrue x)) := fun u hu =>
    hfollow (2 * n) u hu (by omega) (2 * n + 1) (by omega)
  let res := followYTrue G.nodes (2 * n + 1)
  set pNodes := (projectYTrue G).nodes
  have hlenP : pNodes.length = G.nodes.length := by simp [pNodes, projectYTrue]
  have hwoP : WellOrdered (permX π) (projectYTrue G) := by
    refine ⟨by rw [hlenP]; exact (hresSpec G.root hwo.root_lt).1, fun u hu v lo hi hnd => ?_⟩
    change u < pNodes.length at hu; change pNodes[u] = .branch v lo hi at hnd
    change lo < pNodes.length ∧ hi < pNodes.length ∧
      ((permX π).symm v).val < idxRank (permX π) pNodes lo ∧
      ((permX π).symm v).val < idxRank (permX π) pNodes hi
    have huG : u < G.nodes.length := by omega
    have hnd? : pNodes[u]? = some (.branch v lo hi) := by rw [List.getElem?_eq_getElem hu, hnd]
    simp only [pNodes, projectYTrue, List.getElem?_map, List.getElem?_eq_getElem huG, Option.map_some,
      Option.some.injEq] at hnd?
    cases hgu : G.nodes[u]'huG with
    | sink _ => rw [hgu] at hnd?; cases hnd?
    | branch v0 lo0 hi0 =>
      rw [hgu] at hnd?
      by_cases hv0 : v0.val < n
      · simp only [hv0, ↓reduceDIte, BDDNode.branch.injEq] at hnd?
        rcases hnd? with ⟨rfl, rfl, rfl⟩
        have hchild := hwo.nodes_wo u huG v0 lo0 hi0 hgu
        have hloR := hresSpec lo0 hchild.1
        have hhiR := hresSpec hi0 hchild.2.1
        have hv0Eq : bovaX ⟨v0.val, hv0⟩ = v0 := Fin.ext rfl
        have hrankChild : ∀ c (hc : c < G.nodes.length),
            (π.symm v0).val < idxRank π G.nodes c →
            ((permX π).symm ⟨v0.val, hv0⟩).val < idxRank (permX π) pNodes (res c) := by
          intro c hc hltC
          have hcR := hresSpec c hc
          have hgetP : pNodes[res c]? = (G.nodes[res c]?).map fun nd => match nd with
              | .sink b => .sink b
              | .branch v' l' h' =>
                  if h'v : v'.val < n then .branch ⟨v'.val, h'v⟩ (res l') (res h') else .sink false := by
            simp [pNodes, projectYTrue, res]
          rw [idxRank, hgetP]
          cases hgc : G.nodes[res c]? with
          | none => rw [List.getElem?_eq_getElem hcR.1] at hgc; cases hgc
          | some ndc =>
            simp only [Option.map_some]
            cases ndc with
            | sink _ => simp [nodeRank]
            | branch vc lc hc' =>
              have hvc : vc.val < n := hcR.2.2.1 vc lc hc' hgc
              simp only [hvc, ↓reduceDIte, nodeRank]
              have hrcEq : idxRank π G.nodes (res c) = (π.symm vc).val := by simp [idxRank, hgc, nodeRank]
              have hrcLe : idxRank π G.nodes c ≤ idxRank π G.nodes (res c) := hcR.2.1
              have hvcEq : bovaX ⟨vc.val, hvc⟩ = vc := Fin.ext rfl
              exact permX_rank_lt π (by rw [hv0Eq, hvcEq]; omega)
        exact ⟨by rw [hlenP]; exact hloR.1, by rw [hlenP]; exact hhiR.1,
          hrankChild lo0 hchild.1 hchild.2.2.1, hrankChild hi0 hchild.2.1 hchild.2.2.2⟩
      · simp only [hv0, ↓reduceDIte] at hnd?; cases hnd?
  have hevP : ∀ (k : Nat) (u : Nat), u < G.nodes.length → 2 * n - idxRank π G.nodes u ≤ k →
      (∀ v lo hi, G.nodes[u]? = some (.branch v lo hi) → v.val < n) →
      ∀ x : Fin n → Bool, evalNode pNodes u x = evalNode G.nodes u (padYTrue x) := by
    intro k; induction k with
    | zero =>
      intro u hu hle _ x
      have hrank : idxRank π G.nodes u = 2 * n := by have := idxRank_le π G.nodes u; omega
      cases hnd : G.nodes[u]? with
      | none => rw [List.getElem?_eq_getElem hu] at hnd; cases hnd
      | some nd => cases nd with
        | sink b =>
          have hndP : pNodes[u]? = some (.sink b) := by simp [pNodes, projectYTrue, hnd]
          rw [evalNode_sink _ _ _ hndP, evalNode_sink _ _ _ hnd]
        | branch v _ _ =>
          have : idxRank π G.nodes u = (π.symm v).val := by simp [idxRank, hnd, nodeRank]
          have := (π.symm v).isLt; omega
    | succ k ih =>
      intro u hu hle hnotY x
      cases hnd : G.nodes[u]? with
      | none => rw [List.getElem?_eq_getElem hu] at hnd; cases hnd
      | some nd => cases nd with
        | sink b =>
          have hndP : pNodes[u]? = some (.sink b) := by simp [pNodes, projectYTrue, hnd]
          rw [evalNode_sink _ _ _ hndP, evalNode_sink _ _ _ hnd]
        | branch v lo hi =>
          have hv : v.val < n := hnotY v lo hi hnd
          have hndP : pNodes[u]? = some (.branch ⟨v.val, hv⟩ (res lo) (res hi)) := by
            simp [pNodes, projectYTrue, hnd, hv, res]
          have hgu : G.nodes[u] = .branch v lo hi := by
            rw [List.getElem?_eq_getElem hu, Option.some.injEq] at hnd; exact hnd
          have hchild := hwo.nodes_wo u hu v lo hi hgu
          have hrankU : idxRank π G.nodes u = (π.symm v).val := by simp [idxRank, hnd, nodeRank]
          have hloR := hresSpec lo hchild.1
          have hhiR := hresSpec hi hchild.2.1
          have hloLe : idxRank π G.nodes lo ≤ idxRank π G.nodes (res lo) := hloR.2.1
          have hhiLe : idxRank π G.nodes hi ≤ idxRank π G.nodes (res hi) := hhiR.2.1
          rw [evalNode_branch hwoP.nodes_wo hndP x, evalNode_branch hwo.nodes_wo hnd (padYTrue x)]
          have hpadV : padYTrue x v = x ⟨v.val, hv⟩ := by simp [padYTrue, hv]
          rw [hpadV]
          cases x ⟨v.val, hv⟩
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact (ih (res lo) hloR.1 (by omega) hloR.2.2.1 x).trans (hloR.2.2.2 x)
          · simp only [↓reduceIte]
            exact (ih (res hi) hhiR.1 (by omega) hhiR.2.2.1 x).trans (hhiR.2.2.2 x)
  refine ⟨hwoP, hlenP, fun x => ?_⟩
  have hrootR := hresSpec G.root hwo.root_lt
  change evalNode pNodes (res G.root) x = evalNode G.nodes G.root (padYTrue x)
  exact (hevP (2 * n) (res G.root) hrootR.1 (by omega) hrootR.2.2.1 x).trans (hrootR.2.2.2 x)

/-- **Flagship Theorem 5 (Bova, *AAAI* '16 — Order-Independent Exponential `OBDD` Lower Bound on
`generalizedHWB n`):** for EVERY `n : Nat`, EVERY variable ordering `π : Equiv.Perm (Fin (2 * n))`,
and EVERY well-ordered OBDD `G` computing `generalizedHWB n`, BOTH
`Nat.choose (n / 5) (n / 10) ≤ G.size` and `2 ^ (n / 6) ≤ G.size` hold! -/
theorem bova16_ghwb_obdd_exp_lb (n : Nat) (π : Equiv.Perm (Fin (2 * n))) (G : OBDD (2 * n))
    (hwo : WellOrdered π G) (heval : ∀ z, evalOBDD G z = generalizedHWB n z) :
    Nat.choose (n / 5) (n / 10) ≤ G.size ∧ 2 ^ (n / 6) ≤ G.size := by
  have hp := projectYTrue_spec π G hwo
  have hevHwb : ∀ x : Fin n → Bool, evalOBDD (projectYTrue G) x = hwb n x := fun x =>
    (hp.2.2 x).trans ((heval (padYTrue x)).trans (generalizedHWB_padYTrue n x))
  rw [← hp.2.1]
  exact ⟨bryant91_hwb_choose_lb n (permX π) (projectYTrue G) hp.1 hevHwb,
    bryant91_hwb_exp_lb n (permX π) (projectYTrue G) hp.1 hevHwb⟩

/-- **Flagship Theorem 6 (Bova, *AAAI* '16 — Strict Succinctness `SDD_c <_s OBDD`):**
in the Darwiche–Marquis polynomial succinctness preorder, compressed trimmed Sentential Decision
Diagrams (`sddcLang`) are **strictly exponentially more succinct** than Ordered Binary Decision
Diagrams (`obddLang`)! -/
theorem bova16_sddc_strictly_more_succinct_obdd :
    StrictlyMoreSuccinct sddcLang obddLang := by
  refine ⟨sddc_le_obdd, fun h => ?_⟩
  rcases h with ⟨C, d, hbound⟩
  rcases exists_nat_pow_gt_poly C 198 198 (3 * d) with ⟨m, hm⟩
  let n := 6 * m + 6
  have hn2 : 2 ≤ n := by omega
  have hpos : 0 < n := by omega
  have hS := bova16_ghwb_sddc_cubic_ub n hn2
  let r : SDDRep (2 * n) := ⟨some (bovaVtree n hpos), bovaCompressedSDD n hn2⟩
  have hrValid : sddcLang.valid r := by
    simp only [sddcLang, show 2 * n ≠ 0 by omega, ↓reduceIte]
    exact ⟨bovaVtree n hpos, rfl, hS.1, hS.2.1, hS.2.2.1⟩
  rcases hbound (2 * n) r hrValid with ⟨G, hGwo, hGev, hGsz⟩
  have hlb := (bova16_ghwb_obdd_exp_lb n G.order G.bdd hGwo (fun z => (hGev z).trans (hS.2.2.2.2 z))).2
  have hdiv6 : n / 6 = m + 1 := by dsimp [n]; omega
  have hpowM : 2 ^ m ≤ 2 ^ (n / 6) := by rw [hdiv6]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have hinner : (bovaCompressedSDD n hn2).size + 2 * n + 1 ≤ (198 * m + 198 + 1) ^ 3 := by
    have h1 : (bovaCompressedSDD n hn2).size ≤ 30 * n ^ 3 := hS.2.2.2.1
    have h2 : 30 * n ^ 3 + 2 * n + 1 ≤ 33 * n ^ 3 := by
      have : 1 ≤ n ^ 2 := by nlinarith
      have : n ^ 3 = n * n ^ 2 := by ring
      nlinarith
    have h3 : 33 * n ^ 3 ≤ (33 * n) ^ 3 := by
      have : (33 * n) ^ 3 = 33 * 33 * 33 * n ^ 3 := by ring
      nlinarith
    have h4 : 33 * n ≤ 198 * m + 198 + 1 := by dsimp [n]; omega
    exact le_trans (by omega) (le_trans h2 (le_trans h3 (Nat.pow_le_pow_left h4 3)))
  have hpowD : ((bovaCompressedSDD n hn2).size + 2 * n + 1) ^ d ≤ (198 * m + 198 + 1) ^ (3 * d) := by
    calc ((bovaCompressedSDD n hn2).size + 2 * n + 1) ^ d
        ≤ ((198 * m + 198 + 1) ^ 3) ^ d := Nat.pow_le_pow_left hinner d
      _ = (198 * m + 198 + 1) ^ (3 * d) := (Nat.pow_mul _ 3 d).symm
  have hGsz' : G.bdd.size ≤ C * ((bovaCompressedSDD n hn2).size + 2 * n + 1) ^ d := hGsz
  have hmul : C * ((bovaCompressedSDD n hn2).size + 2 * n + 1) ^ d ≤ C * (198 * m + 198 + 1) ^ (3 * d) :=
    Nat.mul_le_mul_left C hpowD
  omega

/-- Corollary: general (uncompressed) `SDD` is also strictly exponentially more succinct than `OBDD`. -/
theorem bova16_sdd_strictly_more_succinct_obdd :
    StrictlyMoreSuccinct sddLang obddLang :=
  ⟨sdd_le_obdd, fun h => bova16_sddc_strictly_more_succinct_obdd.2 (atLeastAsSuccinct_trans h sdd_le_sddc)⟩

/-! ## Section 4: Kernel-Verified Concrete Witnesses (`n = 2` VBD & `n = 4` Bova) -/

/-- Concrete kernel-verified sanity witness for both Van den Broeck–Darwiche (`n = 2`, `7` vars)
and Bova (`n = 4`, `8` vars): confirms exact sizes, non-vacuity, and exact evaluation on witness
assignments. -/
theorem witness_vbd15_bova16_concrete :
    (vbdCompressedSDD 2 (by decide)).size ≤ 600 ∧
    (bovaCompressedSDD 4 (by decide)).size ≤ 1920 ∧
    vbdCompFn 2 (fun _ => true) = true ∧
    vbdBaseFn 2 (fun _ => true) = true ∧
    generalizedHWB 4 (fun _ => true) = true ∧
    generalizedHWB 4 (fun _ => false) = false := by
  have hv := (vbdCompressedSDD_spec 2 (by decide)).2.2.2.1
  have hb := (bova16_ghwb_sddc_cubic_ub 4 (by decide)).2.2.2.1
  exact ⟨by omega, by omega, by decide, by decide, by decide, by decide⟩

end PNP.VBD15Bova16SDDExponentialSeparationsTheorem
