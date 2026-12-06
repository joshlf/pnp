/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.UV11NC0SyntheticDataHardnessCore
import PNP.PropositionalRamseyCore

/-!
# Littlestone Dimension, Tree Ramsey Extraction (`ALMM '19`), & DP Lower Bounds

This module formalizes the forward combinatorial and differential-privacy lower-bound direction
linking infinite/large Littlestone dimension (`Ldim`) to `(E, δ)`-differentially private PAC
impossibility (Alon–Livni–Malliaris–Moran *STOC '19*; paired with the finite-`Ldim` converse in
`PNP.BLMPrivatePACStableHistCore`):

1. **Mistake Trees, Threshold Sequences, & Tree Splitting (Section 1):**
   - `MistakeTree X d`, `ShattersTree`, `HasLdimAtLeast`, `ThresholdSeq`, binary-search
     shattering (`threshold_shatters_mistakeTree`), choice-free `decide` witness
     `threshold3_ldim2_decide`, hypothesis splitting `shattered_tree_split_union`, and node
     monochromatic extraction `monochromatic_subtree_minor`.
2. **Two-Phase `ALMM '19` Tree Ramsey (`almm_ldim_to_threshold`) & Spine Ramsey Bridge (Section 2):**
   - Extracts uniform cross-subtree constant structures (`UniformShatter`, `buildUniformTree`)
     without recursive depth blowup, then extracts a `k`-threshold sequence
     (`almm_ldim_to_threshold`), bridged with `PropositionalRamseyCore.{ramseyNumber_spec,
     diagRamseyNumber_bounds}` via `spine_ramsey_monochromatic_clique_or_indep`.
3. **Hypergraph Ramsey, Interior-Point Lower Bound, & Subsampling Amplification (Section 3):**
   - Pure finite Erdős–Rado `hyperRamsey_spec`, `interior_point_dp_impossibility` (`Tower` /
     `log* K` impossibility), `privacy_amplification_by_subsampling`, proper `Tower` DP PAC
     impossibility `almm_threshold_to_dp_impossible_proper`, and universal improper DP packing
     impossibility `almm_threshold_to_dp_impossible_improper`.

## Attribution & Prior Art

- Credits `https://github.com/cslib-community/cslib-frontier` (`Littlestone.lean`) for online
  mistake-tree foundations and complements its standalone Littlestone infrastructure with
  `ALMM '19` threshold Ramsey extraction and `BLM '20` / `ABLMM '22` DP Private PAC equivalence.
- References Alon–Livni–Malliaris–Moran (*STOC '19* `doi:10.1145/3313276.3316312`,
  `arXiv:1806.00949`), Bun–Livni–Moran (*FOCS '20* `doi:10.1109/focs46700.2020.00044`), and
  Alon–Bun–Livni–Malliaris–Moran (*J. ACM* '22 `doi:10.1145/3526074`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ALMMRamseyPrivatePACLittlestoneCore

open PNP
open PNP.FiniteSearch
open PNP.TardosBUVDPFingerprintingCore
open PNP.UV11NC0SyntheticDataHardnessCore
open PNP.PropositionalRamseyCore

/-! ## Section 1: Mistake Trees, Threshold Sequences, & Subtree Splitting -/

/-- Complete binary mistake tree of depth `d` labeled by query points in `X`. -/
inductive MistakeTree (X : Type) : Nat → Type where
  -- Empty leaf tree at depth `0`.
  | leaf : MistakeTree X 0
  -- Internal node querying `root : X` with `false`-branch `left` and `true`-branch `right`.
  | node {d : Nat} (root : X) (left right : MistakeTree X d) : MistakeTree X (d + 1)

/-- Transport a `MistakeTree` across an equality of depth indices. -/
private def castTree {X : Type} {a b : Nat} (h : a = b) (T : MistakeTree X a) : MistakeTree X b :=
  h ▸ T

/-- List of all internal query points appearing in a `MistakeTree`. -/
def MistakeTree.nodes {X : Type} : {d : Nat} → MistakeTree X d → List X
  | _, .leaf => []
  | _, .node x L R => x :: (L.nodes ++ R.nodes)

private theorem castTree_nodes {X : Type} {a b : Nat} (h : a = b) (T : MistakeTree X a) :
    (castTree h T).nodes = T.nodes := by
  subst h; rfl

/-- Truncate a `MistakeTree` of depth `d + k` to depth `d` by keeping its left spine. -/
def MistakeTree.trunc {X : Type} : (d k : Nat) → MistakeTree X (d + k) → MistakeTree X d
  | _, 0, T => T
  | d, k + 1, .node _ L _ => MistakeTree.trunc d k L

/-- Truncation keeps all internal nodes within the original tree's node list. -/
theorem MistakeTree.trunc_nodes_subset {X : Type} :
    ∀ (d k : Nat) (T : MistakeTree X (d + k)) {x : X},
      x ∈ (T.trunc d k).nodes → x ∈ T.nodes
  | _, 0, _, _, hx => hx
  | d, k + 1, .node r L _, x, hx => by
      change x ∈ (L.trunc d k).nodes at hx
      exact List.mem_cons_of_mem r (List.mem_append_left _ (trunc_nodes_subset d k L hx))

/-- Computable shattering predicate for a hypothesis list `H` on a `MistakeTree`. -/
def shattersTreeBool {X : Type} (H : List (X → Bool)) : {d : Nat} → MistakeTree X d → Bool
  | 0, .leaf => !H.isEmpty
  | _ + 1, .node x L R =>
      shattersTreeBool (H.filter fun h => !h x) L &&
      shattersTreeBool (H.filter fun h => h x) R

@[simp] private theorem shattersTreeBool_node {X : Type} (H : List (X → Bool)) {d : Nat}
    (x : X) (L R : MistakeTree X d) :
    shattersTreeBool H (.node x L R) =
      (shattersTreeBool (H.filter fun h => !h x) L && shattersTreeBool (H.filter fun h => h x) R) :=
  rfl

/-- `ShattersTree H T` holds when every root-to-leaf path in `T` is realized by some `h ∈ H`. -/
def ShattersTree {X : Type} (H : List (X → Bool)) {d : Nat} (T : MistakeTree X d) : Prop :=
  shattersTreeBool H T = true

private theorem castTree_shatters {X : Type} {a b : Nat} (h : a = b) (H : List (X → Bool))
    (T : MistakeTree X a) : ShattersTree H (castTree h T) ↔ ShattersTree H T := by
  subst h; rfl

/-- `HasLdimAtLeast H d` means `H` shatters a complete binary `MistakeTree` of depth `d`. -/
def HasLdimAtLeast {X : Type} (H : List (X → Bool)) (d : Nat) : Prop :=
  ∃ T : MistakeTree X d, ShattersTree H T

/-- Monotonicity of `ShattersTree` under hypothesis list inclusion. -/
theorem shattersTree_mono {X : Type} {H₁ H₂ : List (X → Bool)}
    (hsub : ∀ h, h ∈ H₁ → h ∈ H₂) :
    ∀ {d : Nat} {T : MistakeTree X d}, ShattersTree H₁ T → ShattersTree H₂ T
  | 0, .leaf, h => by
      dsimp only [ShattersTree, shattersTreeBool] at h ⊢
      cases H₁ with
      | nil => simp at h
      | cons hd _ =>
          have hmem : hd ∈ H₂ := hsub hd List.mem_cons_self
          cases H₂ with
          | nil => cases hmem
          | cons _ _ => rfl
  | d + 1, .node x L R, h => by
      dsimp only [ShattersTree] at h ⊢
      rw [shattersTreeBool_node, Bool.and_eq_true] at h ⊢
      exact ⟨shattersTree_mono (fun f hf => List.mem_filter.mpr
          ⟨hsub f (List.mem_filter.mp hf).1, (List.mem_filter.mp hf).2⟩) h.1,
        shattersTree_mono (fun f hf => List.mem_filter.mpr
          ⟨hsub f (List.mem_filter.mp hf).1, (List.mem_filter.mp hf).2⟩) h.2⟩

/-- Truncating a shattered `MistakeTree` preserves shattering at the smaller depth. -/
theorem shattersTree_trunc {X : Type} :
    ∀ (d k : Nat) (H : List (X → Bool)) (T : MistakeTree X (d + k)),
      ShattersTree H T → ShattersTree H (T.trunc d k)
  | _, 0, _, _, h => h
  | d, k + 1, H, .node x L _, h => by
      change ShattersTree H (L.trunc d k)
      dsimp only [ShattersTree] at h
      rw [shattersTreeBool_node, Bool.and_eq_true] at h
      exact shattersTree_trunc d k H L
        (shattersTree_mono (fun f hf => (List.mem_filter.mp hf).1) h.1)

private def truncLe {X : Type} {d₁ d₂ : Nat} (hle : d₁ ≤ d₂) (T : MistakeTree X d₂) :
    MistakeTree X d₁ :=
  (castTree (show d₂ = d₁ + (d₂ - d₁) by omega) T).trunc d₁ (d₂ - d₁)

private theorem truncLe_nodes_subset {X : Type} {d₁ d₂ : Nat} (hle : d₁ ≤ d₂)
    (T : MistakeTree X d₂) {x : X} (hx : x ∈ (truncLe hle T).nodes) : x ∈ T.nodes := by
  have h1 := MistakeTree.trunc_nodes_subset d₁ (d₂ - d₁) (castTree (by omega) T) hx
  rw [castTree_nodes] at h1; exact h1

private theorem shattersTree_truncLe {X : Type} {d₁ d₂ : Nat} (hle : d₁ ≤ d₂)
    (H : List (X → Bool)) (T : MistakeTree X d₂) (h : ShattersTree H T) :
    ShattersTree H (truncLe hle T) := by
  refine shattersTree_trunc d₁ (d₂ - d₁) H (castTree (by omega) T) ?_
  rw [castTree_shatters]; exact h

/-- Strict `k`-threshold sequence: `k` points `xs` and `k + 1` hypotheses `hs` satisfying
`hs i (xs j) = decide (j.val < i.val)`. -/
structure ThresholdSeq (X : Type) (H : List (X → Bool)) (k : Nat) where
  -- Strictly ordered witness points `x₀, ..., x_{k-1}`.
  xs : Fin k → X
  -- Threshold hypotheses `h₀, ..., hₖ`.
  hs : Fin (k + 1) → (X → Bool)
  -- Membership of every threshold hypothesis in `H`.
  mem : ∀ i : Fin (k + 1), hs i ∈ H
  -- Threshold indicator matrix `hᵢ(xⱼ) = true ↔ j < i`.
  spec : ∀ (i : Fin (k + 1)) (j : Fin k), hs i (xs j) = decide (j.val < i.val)

private def buildThreshTree {X : Type} {K : Nat} (xs : Fin K → X) :
    (lo d : Nat) → lo + 2 ^ d ≤ K + 1 → MistakeTree X d
  | _, 0, _ => .leaf
  | lo, d + 1, hbd =>
      have hpow : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
      have hpow2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by
        rw [Nat.pow_succ]; omega
      have hmid_lt : lo + 2 ^ d - 1 < K := by omega
      have hL : lo + 2 ^ d ≤ K + 1 := by omega
      have hR : (lo + 2 ^ d) + 2 ^ d ≤ K + 1 := by omega
      .node (xs ⟨lo + 2 ^ d - 1, hmid_lt⟩)
        (buildThreshTree xs lo d hL)
        (buildThreshTree xs (lo + 2 ^ d) d hR)

private theorem buildThreshTree_shatters {X : Type} {K : Nat}
    (xs : Fin K → X) (hs : Fin (K + 1) → (X → Bool))
    (hspec : ∀ (i : Fin (K + 1)) (j : Fin K), hs i (xs j) = decide (j.val < i.val)) :
    ∀ (d lo : Nat) (hbd : lo + 2 ^ d ≤ K + 1) (V : List (X → Bool)),
      (∀ (i : Nat) (hi : lo ≤ i ∧ i < lo + 2 ^ d),
        hs ⟨i, by omega⟩ ∈ V) →
      ShattersTree V (buildThreshTree xs lo d hbd)
  | 0, lo, hbd, V, hmem => by
      dsimp only [buildThreshTree, ShattersTree, shattersTreeBool]
      have h0 : hs ⟨lo, by omega⟩ ∈ V := hmem lo ⟨le_refl lo, by simp⟩
      cases V with
      | nil => cases h0
      | cons _ _ => rfl
  | d + 1, lo, hbd, V, hmem => by
      dsimp only [buildThreshTree, ShattersTree]
      rw [shattersTreeBool_node, Bool.and_eq_true]
      have hpow : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
      have hpow2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
      constructor
      · apply buildThreshTree_shatters xs hs hspec d lo _ (V.filter fun h =>
          !h (xs ⟨lo + 2 ^ d - 1, by omega⟩))
        intro i hi
        refine List.mem_filter.mpr ⟨hmem i ⟨hi.1, by omega⟩, ?_⟩
        rw [hspec ⟨i, by omega⟩ ⟨lo + 2 ^ d - 1, by omega⟩]
        simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
        omega
      · apply buildThreshTree_shatters xs hs hspec d (lo + 2 ^ d) _ (V.filter fun h =>
          h (xs ⟨lo + 2 ^ d - 1, by omega⟩))
        intro i hi
        refine List.mem_filter.mpr ⟨hmem i ⟨by omega, by omega⟩, ?_⟩
        rw [hspec ⟨i, by omega⟩ ⟨lo + 2 ^ d - 1, by omega⟩]
        simp only [decide_eq_true_eq]
        omega

/-- Binary-search shattering: a `(2 ^ d - 1)`-threshold sequence shatters a mistake tree
of depth `d`. -/
theorem threshold_shatters_mistakeTree {X : Type} {H : List (X → Bool)} (d : Nat)
    (ts : ThresholdSeq X H (2 ^ d - 1)) : HasLdimAtLeast H d := by
  have hpow : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  have hbd : 0 + 2 ^ d ≤ (2 ^ d - 1) + 1 := by omega
  refine ⟨buildThreshTree ts.xs 0 d hbd,
    buildThreshTree_shatters ts.xs ts.hs ts.spec d 0 hbd H fun i hi => ?_⟩
  exact ts.mem ⟨i, by omega⟩

/-- Choice-free `decide` witness verifying that `4` threshold hypotheses on `3` points
(`2^2 - 1 = 3`) shatter a complete depth-`2` `MistakeTree` (`Ldim ≥ 2`). -/
theorem threshold3_ldim2_decide :
    let h0 : Fin 3 → Bool := fun j => decide (j.val < 0)
    let h1 : Fin 3 → Bool := fun j => decide (j.val < 1)
    let h2 : Fin 3 → Bool := fun j => decide (j.val < 2)
    let h3 : Fin 3 → Bool := fun j => decide (j.val < 3)
    let T : MistakeTree (Fin 3) 2 :=
      .node ⟨1, by decide⟩ (.node ⟨0, by decide⟩ .leaf .leaf) (.node ⟨2, by decide⟩ .leaf .leaf)
    shattersTreeBool [h0, h1, h2, h3] T = true := by
  decide

/-- If `H₁ ++ H₂` shatters a mistake tree of depth `a + b`, then either `H₁` shatters a depth-`a`
subtree minor or `H₂` shatters a depth-`b` subtree minor. -/
theorem shattered_tree_split_union {X : Type} (H₁ H₂ : List (X → Bool)) :
    ∀ (a b : Nat) (T : MistakeTree X (a + b)),
      ShattersTree (H₁ ++ H₂) T →
      (∃ T₁ : MistakeTree X a, ShattersTree H₁ T₁ ∧ ∀ x ∈ T₁.nodes, x ∈ T.nodes) ∨
      (∃ T₂ : MistakeTree X b, ShattersTree H₂ T₂ ∧ ∀ x ∈ T₂.nodes, x ∈ T.nodes)
  | 0, b, T, h => by
      cases H₁ with
      | nil =>
          right
          have hsub : ∀ f, f ∈ ([] : List (X → Bool)) ++ H₂ → f ∈ H₂ := fun f hf => by simpa using hf
          have heq : b = 0 + b := by omega
          refine ⟨castTree heq.symm T, (castTree_shatters _ _ _).mpr (shattersTree_mono hsub h),
            fun x hx => by rw [castTree_nodes] at hx; exact hx⟩
      | cons f rest =>
          left
          refine ⟨.leaf, ?_, fun _ hx => by simp [MistakeTree.nodes] at hx⟩
          simp [ShattersTree, shattersTreeBool]
  | a + 1, 0, T, h => by
      cases H₂ with
      | nil =>
          left
          have hsub : ∀ f, f ∈ H₁ ++ [] → f ∈ H₁ := fun f hf => by simpa using hf
          refine ⟨T.trunc (a + 1) 0, shattersTree_mono hsub h, fun _ hx => hx⟩
      | cons f rest =>
          right
          refine ⟨.leaf, ?_, fun _ hx => by simp [MistakeTree.nodes] at hx⟩
          simp [ShattersTree, shattersTreeBool]
  | a + 1, b + 1, .node r L R, h => by
      dsimp only [ShattersTree] at h
      rw [shattersTreeBool_node, Bool.and_eq_true] at h
      have hL_eq : (H₁ ++ H₂).filter (fun f => !f r) =
          H₁.filter (fun f => !f r) ++ H₂.filter (fun f => !f r) := by rw [List.filter_append]
      have hR_eq : (H₁ ++ H₂).filter (fun f => f r) =
          H₁.filter (fun f => f r) ++ H₂.filter (fun f => f r) := by rw [List.filter_append]
      have hL_cast : (a + 1) + b = a + (b + 1) := by omega
      have hL' : ShattersTree (H₁.filter (fun f => !f r) ++ H₂.filter (fun f => !f r))
          (castTree hL_cast L) := by
        rw [castTree_shatters, ← hL_eq]; exact h.1
      have hR' : ShattersTree (H₁.filter (fun f => f r) ++ H₂.filter (fun f => f r))
          (castTree hL_cast R) := by
        rw [castTree_shatters, ← hR_eq]; exact h.2
      rcases shattered_tree_split_union (H₁.filter (fun f => !f r)) (H₂.filter (fun f => !f r))
          a (b + 1) (castTree hL_cast L) hL' with ⟨TL, hTL_s, hTL_n⟩ | ⟨TR2, hTR2_s, hTR2_n⟩
      · rcases shattered_tree_split_union (H₁.filter (fun f => f r)) (H₂.filter (fun f => f r))
            a (b + 1) (castTree hL_cast R) hR' with ⟨TR, hTR_s, hTR_n⟩ | ⟨TR2, hTR2_s, hTR2_n⟩
        · left
          refine ⟨.node r TL TR, ?_, fun x hx => ?_⟩
          · dsimp only [ShattersTree]; rw [shattersTreeBool_node, Bool.and_eq_true]; exact ⟨hTL_s, hTR_s⟩
          · simp only [MistakeTree.nodes, List.mem_cons, List.mem_append] at hx ⊢
            rcases hx with rfl | hx | hx
            · left; rfl
            · right; left; have := hTL_n x hx; rw [castTree_nodes] at this; exact this
            · right; right; have := hTR_n x hx; rw [castTree_nodes] at this; exact this
        · right
          refine ⟨TR2, shattersTree_mono (fun f hf => (List.mem_filter.mp hf).1) hTR2_s,
            fun x hx => ?_⟩
          have := hTR2_n x hx; rw [castTree_nodes] at this
          exact List.mem_cons_of_mem r (List.mem_append_right _ this)
      · right
        refine ⟨TR2, shattersTree_mono (fun f hf => (List.mem_filter.mp hf).1) hTR2_s,
          fun x hx => ?_⟩
        have := hTR2_n x hx; rw [castTree_nodes] at this
        exact List.mem_cons_of_mem r (List.mem_append_left _ this)

/-- Predicate stating every internal node `x` of `T` satisfies `c x = col`. -/
def AllNodesColor {X : Type} (c : X → Bool) (col : Bool) : {d : Nat} → MistakeTree X d → Prop
  | _, .leaf => True
  | _, .node r L R => c r = col ∧ AllNodesColor c col L ∧ AllNodesColor c col R

private theorem allNodesColor_leaf {X : Type} (c : X → Bool) (col : Bool) (T : MistakeTree X 0) :
    AllNodesColor c col T := by
  cases T; trivial

private theorem allNodesColor_trunc {X : Type} (c : X → Bool) (col : Bool) :
    ∀ (d k : Nat) (T : MistakeTree X (d + k)),
      AllNodesColor c col T → AllNodesColor c col (T.trunc d k)
  | _, 0, _, h => h
  | d, k + 1, .node _ L _, h => allNodesColor_trunc c col d k L h.2.1

/-- Coloring every internal node of a shattered depth-`(a + b + 1)` tree with `c : X → Bool`
yields either a `false`-monochromatic depth-`(a + 1)` shattered subtree or a `true`-monochromatic
depth-`(b + 1)` shattered subtree. -/
theorem monochromatic_subtree_minor {X : Type} (c : X → Bool) :
    ∀ (a b : Nat) (H : List (X → Bool)) (T : MistakeTree X (a + b + 1)),
      ShattersTree H T →
      (∃ T₁ : MistakeTree X (a + 1), ShattersTree H T₁ ∧ AllNodesColor c false T₁ ∧
          ∀ x ∈ T₁.nodes, x ∈ T.nodes) ∨
      (∃ T₂ : MistakeTree X (b + 1), ShattersTree H T₂ ∧ AllNodesColor c true T₂ ∧
          ∀ x ∈ T₂.nodes, x ∈ T.nodes)
  | 0, 0, H, .node r L R, h => by
      dsimp only [ShattersTree] at h
      cases hc : c r
      · left
        refine ⟨.node r L R, ?_, ⟨hc, allNodesColor_leaf c false L, allNodesColor_leaf c false R⟩,
          fun _ hx => hx⟩
        dsimp only [ShattersTree]; exact h
      · right
        refine ⟨.node r L R, ?_, ⟨hc, allNodesColor_leaf c true L, allNodesColor_leaf c true R⟩,
          fun _ hx => hx⟩
        dsimp only [ShattersTree]; exact h
  | a + 1, 0, H, .node r L R, h => by
      dsimp only [ShattersTree] at h
      rw [shattersTreeBool_node, Bool.and_eq_true] at h
      cases hc : c r
      · have hcast : (a + 1) + 0 = a + 0 + 1 := by omega
        rcases monochromatic_subtree_minor c a 0 (H.filter fun f => !f r) (castTree hcast L)
            (by rw [castTree_shatters]; exact h.1) with
            ⟨TL, hTL_s, hTL_c, hTL_n⟩ | ⟨TR2, hTR2_s, hTR2_c, hTR2_n⟩
        · rcases monochromatic_subtree_minor c a 0 (H.filter fun f => f r) (castTree hcast R)
              (by rw [castTree_shatters]; exact h.2) with
              ⟨TR, hTR_s, hTR_c, hTR_n⟩ | ⟨TR2, hTR2_s, hTR2_c, hTR2_n⟩
          · left
            refine ⟨.node r TL TR, ?_, ⟨hc, hTL_c, hTR_c⟩, fun x hx => ?_⟩
            · dsimp only [ShattersTree]; rw [shattersTreeBool_node, Bool.and_eq_true]; exact ⟨hTL_s, hTR_s⟩
            · simp only [MistakeTree.nodes, List.mem_cons, List.mem_append] at hx ⊢
              rcases hx with rfl | hx | hx
              · left; rfl
              · right; left; have := hTL_n x hx; rw [castTree_nodes] at this; exact this
              · right; right; have := hTR_n x hx; rw [castTree_nodes] at this; exact this
          · right
            refine ⟨TR2, shattersTree_mono (fun f hf => (List.mem_filter.mp hf).1) hTR2_s,
              hTR2_c, fun x hx => ?_⟩
            have := hTR2_n x hx; rw [castTree_nodes] at this
            exact List.mem_cons_of_mem r (List.mem_append_right _ this)
        · right
          refine ⟨TR2, shattersTree_mono (fun f hf => (List.mem_filter.mp hf).1) hTR2_s,
            hTR2_c, fun x hx => ?_⟩
          have := hTR2_n x hx; rw [castTree_nodes] at this
          exact List.mem_cons_of_mem r (List.mem_append_left _ this)
      · right
        have hL0 := shattersTree_truncLe (Nat.zero_le _) (H.filter fun f => !f r) L h.1
        have hR0 := shattersTree_truncLe (Nat.zero_le _) (H.filter fun f => f r) R h.2
        refine ⟨.node r (truncLe (Nat.zero_le _) L) (truncLe (Nat.zero_le _) R), ?_,
          ⟨hc, allNodesColor_leaf c true _, allNodesColor_leaf c true _⟩, fun x hx => ?_⟩
        · dsimp only [ShattersTree]; rw [shattersTreeBool_node, Bool.and_eq_true]; exact ⟨hL0, hR0⟩
        · simp only [MistakeTree.nodes, List.mem_cons, List.mem_append] at hx ⊢
          rcases hx with rfl | hx | hx
          · left; rfl
          · right; left; exact truncLe_nodes_subset (Nat.zero_le _) L hx
          · right; right; exact truncLe_nodes_subset (Nat.zero_le _) R hx
  | 0, b + 1, H, .node r L R, h => by
      dsimp only [ShattersTree] at h
      rw [shattersTreeBool_node, Bool.and_eq_true] at h
      cases hc : c r
      · left
        have hL0 := shattersTree_truncLe (Nat.zero_le _) (H.filter fun f => !f r) L h.1
        have hR0 := shattersTree_truncLe (Nat.zero_le _) (H.filter fun f => f r) R h.2
        refine ⟨.node r (truncLe (Nat.zero_le _) L) (truncLe (Nat.zero_le _) R), ?_,
          ⟨hc, allNodesColor_leaf c false _, allNodesColor_leaf c false _⟩, fun x hx => ?_⟩
        · dsimp only [ShattersTree]; rw [shattersTreeBool_node, Bool.and_eq_true]; exact ⟨hL0, hR0⟩
        · simp only [MistakeTree.nodes, List.mem_cons, List.mem_append] at hx ⊢
          rcases hx with rfl | hx | hx
          · left; rfl
          · right; left; exact truncLe_nodes_subset (Nat.zero_le _) L hx
          · right; right; exact truncLe_nodes_subset (Nat.zero_le _) R hx
      · have hcast : 0 + (b + 1) = 0 + b + 1 := by omega
        rcases monochromatic_subtree_minor c 0 b (H.filter fun f => !f r) (castTree hcast L)
            (by rw [castTree_shatters]; exact h.1) with
            ⟨TL1, hTL1_s, hTL1_c, hTL1_n⟩ | ⟨TL, hTL_s, hTL_c, hTL_n⟩
        · left
          refine ⟨TL1, shattersTree_mono (fun f hf => (List.mem_filter.mp hf).1) hTL1_s,
            hTL1_c, fun x hx => ?_⟩
          have := hTL1_n x hx; rw [castTree_nodes] at this
          exact List.mem_cons_of_mem r (List.mem_append_left _ this)
        · rcases monochromatic_subtree_minor c 0 b (H.filter fun f => f r) (castTree hcast R)
              (by rw [castTree_shatters]; exact h.2) with
              ⟨TR1, hTR1_s, hTR1_c, hTR1_n⟩ | ⟨TR, hTR_s, hTR_c, hTR_n⟩
          · left
            refine ⟨TR1, shattersTree_mono (fun f hf => (List.mem_filter.mp hf).1) hTR1_s,
              hTR1_c, fun x hx => ?_⟩
            have := hTR1_n x hx; rw [castTree_nodes] at this
            exact List.mem_cons_of_mem r (List.mem_append_right _ this)
          · right
            refine ⟨.node r TL TR, ?_, ⟨hc, hTL_c, hTR_c⟩, fun x hx => ?_⟩
            · dsimp only [ShattersTree]; rw [shattersTreeBool_node, Bool.and_eq_true]; exact ⟨hTL_s, hTR_s⟩
            · simp only [MistakeTree.nodes, List.mem_cons, List.mem_append] at hx ⊢
              rcases hx with rfl | hx | hx
              · left; rfl
              · right; left; have := hTL_n x hx; rw [castTree_nodes] at this; exact this
              · right; right; have := hTR_n x hx; rw [castTree_nodes] at this; exact this
  | a + 1, b + 1, H, .node r L R, h => by
      dsimp only [ShattersTree] at h
      rw [shattersTreeBool_node, Bool.and_eq_true] at h
      cases hc : c r
      · have hcast : (a + 1) + (b + 1) = a + (b + 1) + 1 := by omega
        rcases monochromatic_subtree_minor c a (b + 1) (H.filter fun f => !f r) (castTree hcast L)
            (by rw [castTree_shatters]; exact h.1) with
            ⟨TL, hTL_s, hTL_c, hTL_n⟩ | ⟨TR2, hTR2_s, hTR2_c, hTR2_n⟩
        · rcases monochromatic_subtree_minor c a (b + 1) (H.filter fun f => f r) (castTree hcast R)
              (by rw [castTree_shatters]; exact h.2) with
              ⟨TR, hTR_s, hTR_c, hTR_n⟩ | ⟨TR2, hTR2_s, hTR2_c, hTR2_n⟩
          · left
            refine ⟨.node r TL TR, ?_, ⟨hc, hTL_c, hTR_c⟩, fun x hx => ?_⟩
            · dsimp only [ShattersTree]; rw [shattersTreeBool_node, Bool.and_eq_true]; exact ⟨hTL_s, hTR_s⟩
            · simp only [MistakeTree.nodes, List.mem_cons, List.mem_append] at hx ⊢
              rcases hx with rfl | hx | hx
              · left; rfl
              · right; left; have := hTL_n x hx; rw [castTree_nodes] at this; exact this
              · right; right; have := hTR_n x hx; rw [castTree_nodes] at this; exact this
          · right
            refine ⟨TR2, shattersTree_mono (fun f hf => (List.mem_filter.mp hf).1) hTR2_s,
              hTR2_c, fun x hx => ?_⟩
            have := hTR2_n x hx; rw [castTree_nodes] at this
            exact List.mem_cons_of_mem r (List.mem_append_right _ this)
        · right
          refine ⟨TR2, shattersTree_mono (fun f hf => (List.mem_filter.mp hf).1) hTR2_s,
            hTR2_c, fun x hx => ?_⟩
          have := hTR2_n x hx; rw [castTree_nodes] at this
          exact List.mem_cons_of_mem r (List.mem_append_left _ this)
      · have hcast : (a + 1) + (b + 1) = (a + 1) + b + 1 := by omega
        rcases monochromatic_subtree_minor c (a + 1) b (H.filter fun f => !f r) (castTree hcast L)
            (by rw [castTree_shatters]; exact h.1) with
            ⟨TL1, hTL1_s, hTL1_c, hTL1_n⟩ | ⟨TL, hTL_s, hTL_c, hTL_n⟩
        · left
          refine ⟨TL1, shattersTree_mono (fun f hf => (List.mem_filter.mp hf).1) hTL1_s,
            hTL1_c, fun x hx => ?_⟩
          have := hTL1_n x hx; rw [castTree_nodes] at this
          exact List.mem_cons_of_mem r (List.mem_append_left _ this)
        · rcases monochromatic_subtree_minor c (a + 1) b (H.filter fun f => f r) (castTree hcast R)
              (by rw [castTree_shatters]; exact h.2) with
              ⟨TR1, hTR1_s, hTR1_c, hTR1_n⟩ | ⟨TR, hTR_s, hTR_c, hTR_n⟩
          · left
            refine ⟨TR1, shattersTree_mono (fun f hf => (List.mem_filter.mp hf).1) hTR1_s,
              hTR1_c, fun x hx => ?_⟩
            have := hTR1_n x hx; rw [castTree_nodes] at this
            exact List.mem_cons_of_mem r (List.mem_append_right _ this)
          · right
            refine ⟨.node r TL TR, ?_, ⟨hc, hTL_c, hTR_c⟩, fun x hx => ?_⟩
            · dsimp only [ShattersTree]; rw [shattersTreeBool_node, Bool.and_eq_true]; exact ⟨hTL_s, hTR_s⟩
            · simp only [MistakeTree.nodes, List.mem_cons, List.mem_append] at hx ⊢
              rcases hx with rfl | hx | hx
              · left; rfl
              · right; left; have := hTL_n x hx; rw [castTree_nodes] at this; exact this
              · right; right; have := hTR_n x hx; rw [castTree_nodes] at this; exact this

/-! ## Section 2: `ALMM '19` Tree Ramsey (`Ldim → Threshold`) & Spine Ramsey Bridge -/

/-- Binary root-to-leaf path of length `M` inside a `MistakeTree`. -/
inductive TreePath : Nat → Type where
  -- Empty path at depth `0`.
  | nil : TreePath 0
  -- Branching step `b` (`false` = left, `true` = right) followed by tail path.
  | go (b : Bool) {M : Nat} : TreePath M → TreePath (M + 1)

/-- Canonical all-`false` default `TreePath M`. -/
def defaultTreePath : (M : Nat) → TreePath M
  | 0 => .nil
  | M + 1 => .go false (defaultTreePath M)

/-- List of all `2 ^ M` root-to-leaf paths of depth `M`. -/
def allTreePaths : (M : Nat) → List (TreePath M)
  | 0 => [.nil]
  | M + 1 => (allTreePaths M).map (.go false) ++ (allTreePaths M).map (.go true)

/-- Every `TreePath M` belongs to `allTreePaths M`. -/
theorem mem_allTreePaths : ∀ {M : Nat} (p : TreePath M), p ∈ allTreePaths M
  | 0, .nil => List.mem_cons_self
  | _, .go false p => List.mem_append_left _ (List.mem_map.mpr ⟨p, mem_allTreePaths p, rfl⟩)
  | _, .go true p => List.mem_append_right _ (List.mem_map.mpr ⟨p, mem_allTreePaths p, rfl⟩)

/-- Uniform cross-subtree shattering: every internal split `.node z L R` has every left-leaf
hypothesis `lf (.go false p)` constant on all right-subtree nodes `R.nodes`, and every
right-leaf hypothesis `lf (.go true q)` constant at each left-subtree node `x ∈ L.nodes`. -/
def UniformShatter {X : Type} (H : List (X → Bool)) :
    {M : Nat} → MistakeTree X M → (TreePath M → (X → Bool)) → Prop
  | 0, .leaf, lf => lf .nil ∈ H
  | _, .node z L R, lf =>
      (∀ p, lf (.go false p) z = false) ∧
      (∀ p, lf (.go true p) z = true) ∧
      UniformShatter (H.filter fun h => !h z) L (fun p => lf (.go false p)) ∧
      UniformShatter (H.filter fun h => h z) R (fun p => lf (.go true p)) ∧
      (∀ p, ∃ bw : Bool, ∀ y ∈ R.nodes, lf (.go false p) y = bw) ∧
      (∀ x ∈ L.nodes, ∃ bv : Bool, ∀ q, lf (.go true q) x = bv)

/-- Uniformly shattered trees are shattered by the list of their leaf hypotheses. -/
theorem uniformShatter_shatters {X : Type} :
    ∀ {M : Nat} {H : List (X → Bool)} {U : MistakeTree X M} {lf : TreePath M → (X → Bool)},
      UniformShatter H U lf →
      ShattersTree ((allTreePaths M).map lf) U ∧ ∀ p, lf p ∈ H
  | 0, H, .leaf, lf, h => by
      refine ⟨by simp [ShattersTree, shattersTreeBool, allTreePaths], fun p => by cases p; exact h⟩
  | M + 1, H, .node z L R, lf, h => by
      rcases h with ⟨hLf, hRt, huL, huR, _, _⟩
      obtain ⟨hsL, hmL⟩ := uniformShatter_shatters huL
      obtain ⟨hsR, hmR⟩ := uniformShatter_shatters huR
      · refine ⟨?_, fun p => by
          cases p with
          | go b p' =>
              cases b
              · exact (List.mem_filter.mp (hmL p')).1
              · exact (List.mem_filter.mp (hmR p')).1⟩
        dsimp only [ShattersTree]
        rw [shattersTreeBool_node, Bool.and_eq_true]
        constructor
        · refine shattersTree_mono (fun f hf => ?_) hsL
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
          refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨.go false p, mem_allTreePaths _, rfl⟩, ?_⟩
          simp [hLf p]
        · refine shattersTree_mono (fun f hf => ?_) hsR
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
          refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨.go true p, mem_allTreePaths _, rfl⟩, ?_⟩
          exact hRt p

/-- Monotonicity of `UniformShatter` under hypothesis-list inclusion. -/
theorem uniformShatter_mono {X : Type} :
    ∀ {M : Nat} {H₁ H₂ : List (X → Bool)} {U : MistakeTree X M} {lf : TreePath M → (X → Bool)},
      (∀ h ∈ H₁, h ∈ H₂) → UniformShatter H₁ U lf → UniformShatter H₂ U lf
  | 0, _, _, .leaf, _, hsub, h => hsub _ h
  | _ + 1, _, _, .node z L R, _, hsub, h => by
      rcases h with ⟨h1, h2, hL, hR, h5, h6⟩
      exact ⟨h1, h2,
        uniformShatter_mono (fun f hf => List.mem_filter.mpr
          ⟨hsub f (List.mem_filter.mp hf).1, (List.mem_filter.mp hf).2⟩) hL,
        uniformShatter_mono (fun f hf => List.mem_filter.mpr
          ⟨hsub f (List.mem_filter.mp hf).1, (List.mem_filter.mp hf).2⟩) hR,
        h5, h6⟩

private theorem allNodesColor_mem {X : Type} {c : X → Bool} {col : Bool} :
    ∀ {d : Nat} {T : MistakeTree X d}, AllNodesColor c col T → ∀ x ∈ T.nodes, c x = col
  | _, .leaf, _, _, hx => by simp [MistakeTree.nodes] at hx
  | _, .node r L R, h, x, hx => by
      dsimp only [AllNodesColor] at h
      rcases h with ⟨hr, hL, hR⟩
      simp only [MistakeTree.nodes, List.mem_cons, List.mem_append] at hx
      rcases hx with rfl | hx | hx
      · exact hr
      · exact allNodesColor_mem hL x hx
      · exact allNodesColor_mem hR x hx

private theorem split_by_nodes {X : Type} :
    ∀ (ps : List X) (d : Nat) (H : List (X → Bool)) (T : MistakeTree X (d * 2 ^ ps.length)),
      ShattersTree H T →
      ∃ (H' : List (X → Bool)) (T' : MistakeTree X d),
        (∀ h ∈ H', h ∈ H) ∧
        (∀ x ∈ ps, ∃ b : Bool, ∀ h ∈ H', h x = b) ∧
        ShattersTree H' T' ∧
        ∀ y ∈ T'.nodes, y ∈ T.nodes
  | [], d, H, T, h => by
      have heq : d * 2 ^ ([] : List X).length = d := by simp
      refine ⟨H, castTree heq T, (fun _ hf => hf), (fun _ hx => by cases hx), ?_, ?_⟩
      · rw [castTree_shatters]; exact h
      · intro y hy; rw [castTree_nodes] at hy; exact hy
  | x :: ps, d, H, T, h => by
      have hsub : ∀ f ∈ H, f ∈ (H.filter fun h => !h x) ++ (H.filter fun h => h x) := fun f hf => by
        cases hfx : f x
        · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hf, by simp [hfx]⟩)
        · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hf, hfx⟩)
      have heq : d * 2 ^ (x :: ps).length = d * 2 ^ ps.length + d * 2 ^ ps.length := by
        simp only [List.length_cons, Nat.pow_succ]; ring
      have hsh : ShattersTree ((H.filter fun h => !h x) ++ (H.filter fun h => h x))
          (castTree heq T) := by
        rw [castTree_shatters]; exact shattersTree_mono hsub h
      rcases shattered_tree_split_union (H.filter fun h => !h x) (H.filter fun h => h x)
          (d * 2 ^ ps.length) (d * 2 ^ ps.length) (castTree heq T) hsh with
          ⟨T1, hT1_s, hT1_n⟩ | ⟨T2, hT2_s, hT2_n⟩
      · obtain ⟨H', T', hH'sub, hconst, hT's, hT'n⟩ := split_by_nodes ps d _ T1 hT1_s
        refine ⟨H', T', fun f hf => (List.mem_filter.mp (hH'sub f hf)).1, fun y hy => ?_, hT's,
          fun z hz => ?_⟩
        · rcases List.mem_cons.mp hy with rfl | hy'
          · exact ⟨false, fun f hf => by
              have := (List.mem_filter.mp (hH'sub f hf)).2; simpa using this⟩
          · exact hconst y hy'
        · have hz1 := hT1_n z (hT'n z hz); rw [castTree_nodes] at hz1; exact hz1
      · obtain ⟨H', T', hH'sub, hconst, hT's, hT'n⟩ := split_by_nodes ps d _ T2 hT2_s
        refine ⟨H', T', fun f hf => (List.mem_filter.mp (hH'sub f hf)).1, fun y hy => ?_, hT's,
          fun z hz => ?_⟩
        · rcases List.mem_cons.mp hy with rfl | hy'
          · exact ⟨true, fun f hf => by
              have := (List.mem_filter.mp (hH'sub f hf)).2; exact this⟩
          · exact hconst y hy'
        · have hz1 := hT2_n z (hT'n z hz); rw [castTree_nodes] at hz1; exact hz1

/-- Depth inflation factor for extracting `hs.length`-fold monochromatic subtrees. -/
def monoDepth (d : Nat) : Nat → Nat
  | 0 => d
  | m + 1 => 2 * monoDepth d m + 1

private theorem mono_by_hyps {X : Type} :
    ∀ (hs : List (X → Bool)) (d : Nat) (H : List (X → Bool))
      (T : MistakeTree X (monoDepth d hs.length)),
      ShattersTree H T →
      ∃ T' : MistakeTree X d,
        ShattersTree H T' ∧
        (∀ h ∈ hs, ∃ b : Bool, ∀ y ∈ T'.nodes, h y = b) ∧
        ∀ y ∈ T'.nodes, y ∈ T.nodes
  | [], d, H, T, h => ⟨T, h, (fun _ hh => by cases hh), (fun _ hy => hy)⟩
  | h :: hs, d, H, T, hsh => by
      have heq : monoDepth d (h :: hs).length = monoDepth d hs.length + monoDepth d hs.length + 1 := by
        simp only [List.length_cons, monoDepth]; omega
      rcases monochromatic_subtree_minor h (monoDepth d hs.length) (monoDepth d hs.length) H
          (castTree heq T) (by rw [castTree_shatters]; exact hsh) with
          ⟨T1, hT1_s, hT1_c, hT1_n⟩ | ⟨T1, hT1_s, hT1_c, hT1_n⟩
      · have hT1_tr := shattersTree_trunc (monoDepth d hs.length) 1 H T1 hT1_s
        have hT1_tc := allNodesColor_trunc h false (monoDepth d hs.length) 1 T1 hT1_c
        obtain ⟨T', hT's, hconst, hT'n⟩ := mono_by_hyps hs d H (T1.trunc _ 1) hT1_tr
        refine ⟨T', hT's, fun g hg => ?_, fun y hy => ?_⟩
        · rcases List.mem_cons.mp hg with rfl | hg'
          · exact ⟨false, fun y hy => allNodesColor_mem hT1_tc y (hT'n y hy)⟩
          · exact hconst g hg'
        · have hy1 := hT1_n y (MistakeTree.trunc_nodes_subset _ 1 T1 (hT'n y hy))
          rw [castTree_nodes] at hy1; exact hy1
      · have hT1_tr := shattersTree_trunc (monoDepth d hs.length) 1 H T1 hT1_s
        have hT1_tc := allNodesColor_trunc h true (monoDepth d hs.length) 1 T1 hT1_c
        obtain ⟨T', hT's, hconst, hT'n⟩ := mono_by_hyps hs d H (T1.trunc _ 1) hT1_tr
        refine ⟨T', hT's, fun g hg => ?_, fun y hy => ?_⟩
        · rcases List.mem_cons.mp hg with rfl | hg'
          · exact ⟨true, fun y hy => allNodesColor_mem hT1_tc y (hT'n y hy)⟩
          · exact hconst g hg'
        · have hy1 := hT1_n y (MistakeTree.trunc_nodes_subset _ 1 T1 (hT'n y hy))
          rw [castTree_nodes] at hy1; exact hy1

private theorem mistree_nodes_length {X : Type} :
    ∀ {d : Nat} (T : MistakeTree X d), T.nodes.length = 2 ^ d - 1
  | 0, .leaf => rfl
  | d + 1, .node _ L R => by
      simp only [MistakeTree.nodes, List.length_cons, List.length_append,
        mistree_nodes_length L, mistree_nodes_length R, Nat.pow_succ]
      have hpow : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
      omega

private theorem allTreePaths_length : ∀ M : Nat, (allTreePaths M).length = 2 ^ M
  | 0 => rfl
  | M + 1 => by
      simp only [allTreePaths, List.length_append, List.length_map, allTreePaths_length M,
        Nat.pow_succ]
      omega

/-- Required input tree depth `uDepth M` sufficient to extract a depth-`M` `UniformShatter` subtree. -/
def uDepth : Nat → Nat
  | 0 => 0
  | M + 1 => uDepth M + monoDepth (uDepth M) (2 ^ M) * 2 ^ (2 ^ M) + 1

private theorem buildUniformTree_aux {X : Type} :
    ∀ (M : Nat) (H : List (X → Bool)) (T : MistakeTree X (uDepth M)),
      ShattersTree H T →
      ∃ (U : MistakeTree X M) (lf : TreePath M → (X → Bool)),
        UniformShatter H U lf ∧ ∀ x ∈ U.nodes, x ∈ T.nodes
  | 0, H, T, h => by
      dsimp only [uDepth] at T h
      cases T with
      | leaf =>
          dsimp only [ShattersTree, shattersTreeBool] at h
          cases H with
          | nil => simp at h
          | cons f _ =>
              refine ⟨.leaf, fun _ => f, List.mem_cons_self, fun _ hx => by
                simp [MistakeTree.nodes] at hx⟩
  | M + 1, H, T, h => by
      dsimp only [uDepth] at T h
      cases T
      case node z L R =>
      dsimp only [ShattersTree] at h
      rw [shattersTreeBool_node, Bool.and_eq_true] at h
      have hL_le : uDepth M ≤ uDepth M + monoDepth (uDepth M) (2 ^ M) * 2 ^ (2 ^ M) := by omega
      have hL_tr := shattersTree_truncLe hL_le (H.filter fun f => !f z) L h.1
      obtain ⟨UL, lfL, huL, hUL_n⟩ :=
        buildUniformTree_aux M (H.filter fun f => !f z) (truncLe hL_le L) hL_tr
      have hUL_len : UL.nodes.length ≤ 2 ^ M := by
        rw [mistree_nodes_length]; exact Nat.sub_le _ _
      have hpow_le : 2 ^ UL.nodes.length ≤ 2 ^ (2 ^ M) :=
        Nat.pow_le_pow_right (by decide) hUL_len
      have hR_le1 : monoDepth (uDepth M) (2 ^ M) * 2 ^ UL.nodes.length ≤
          uDepth M + monoDepth (uDepth M) (2 ^ M) * 2 ^ (2 ^ M) :=
        le_trans (Nat.mul_le_mul_left _ hpow_le) (Nat.le_add_left _ _)
      have hR_tr1 := shattersTree_truncLe hR_le1 (H.filter fun f => f z) R h.2
      obtain ⟨HR1, R1, hHR1_sub, hR1_const, hR1_s, hR1_n⟩ :=
        split_by_nodes UL.nodes (monoDepth (uDepth M) (2 ^ M)) (H.filter fun f => f z)
          (truncLe hR_le1 R) hR_tr1
      let hsL := (allTreePaths M).map lfL
      have hhsL_len : hsL.length = 2 ^ M := by simp [hsL, allTreePaths_length]
      have hR1_le : monoDepth (uDepth M) hsL.length ≤ monoDepth (uDepth M) (2 ^ M) := by
        rw [hhsL_len]
      have hR1_tr := shattersTree_truncLe hR1_le HR1 R1 hR1_s
      obtain ⟨R2, hR2_s, hR2_const, hR2_n⟩ :=
        mono_by_hyps hsL (uDepth M) HR1 (truncLe hR1_le R1) hR1_tr
      obtain ⟨UR, lfR, huR, hUR_n⟩ := buildUniformTree_aux M HR1 R2 hR2_s
      let lf : TreePath (M + 1) → (X → Bool) := fun p =>
        match p with
        | .go false p' => lfL p'
        | .go true p' => lfR p'
      have hUR_in_R : ∀ y ∈ UR.nodes, y ∈ R.nodes := fun y hy =>
        truncLe_nodes_subset hR_le1 R (hR1_n y (truncLe_nodes_subset hR1_le R1 (hR2_n y (hUR_n y hy))))
      have hUR_in_R2 : ∀ y ∈ UR.nodes, y ∈ R2.nodes := hUR_n
      refine ⟨.node z UL UR, lf, ?_, fun x hx => ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro p
          have hmem := (uniformShatter_shatters huL).2 p
          have := (List.mem_filter.mp hmem).2
          simpa [lf] using this
        · intro p
          have hmem := hHR1_sub _ ((uniformShatter_shatters huR).2 p)
          exact (List.mem_filter.mp hmem).2
        · exact huL
        · exact uniformShatter_mono hHR1_sub huR
        · intro p
          have hmem : lfL p ∈ hsL := List.mem_map.mpr ⟨p, mem_allTreePaths p, rfl⟩
          obtain ⟨bw, hbw⟩ := hR2_const (lfL p) hmem
          exact ⟨bw, fun y hy => hbw y (hUR_in_R2 y hy)⟩
        · intro x hx
          obtain ⟨bv, hbv⟩ := hR1_const x hx
          exact ⟨bv, fun q => hbv (lfR q) ((uniformShatter_shatters huR).2 q)⟩
      · simp only [MistakeTree.nodes, List.mem_cons, List.mem_append] at hx ⊢
        rcases hx with rfl | hx | hx
        · left; rfl
        · right; left; exact truncLe_nodes_subset hL_le L (hUL_n x hx)
        · right; right; exact hUR_in_R x hx

/-- Extract a depth-`M` uniformly shattered subtree minor from any shattered tree of depth
`uDepth M`. -/
theorem buildUniformTree {X : Type} (M : Nat) (H : List (X → Bool)) (T : MistakeTree X (uDepth M))
    (h : ShattersTree H T) :
    ∃ (U : MistakeTree X M) (lf : TreePath M → (X → Bool)),
      UniformShatter H U lf ∧ ∀ x ∈ U.nodes, x ∈ T.nodes :=
  buildUniformTree_aux M H T h

/-- Required Littlestone mistake-tree depth `almmDepth k` forcing a `k`-threshold sequence
(`ALMM '19` Tree Ramsey bound). -/
def almmDepth : Nat → Nat
  | 0 => 0
  | k + 1 => uDepth (4 * almmDepth k + 3)

private theorem almm_ldim_to_threshold_aux {X : Type} :
    ∀ (k : Nat) (H : List (X → Bool)) (T : MistakeTree X (almmDepth k)),
      ShattersTree H T →
      ∃ ts : ThresholdSeq X H k, ∀ j : Fin k, ts.xs j ∈ T.nodes
  | 0, H, T, h => by
      dsimp only [almmDepth] at T h
      cases T with
      | leaf =>
          dsimp only [ShattersTree, shattersTreeBool] at h
          cases H with
          | nil => simp at h
          | cons f _ =>
              exact ⟨⟨Fin.elim0, fun _ => f, fun _ => List.mem_cons_self, fun _ j => Fin.elim0 j⟩,
                fun j => Fin.elim0 j⟩
  | k + 1, H, T, h => by
      dsimp only [almmDepth] at T h
      obtain ⟨U, lf, hu, hU_n⟩ := buildUniformTree (4 * almmDepth k + 3) H T h
      cases U with
      | node z0 UL UR =>
          rcases hu with ⟨hLf, hRt, huL, huR, hbw, hbv⟩
          have h4 : 4 * almmDepth k + 2 = (2 * almmDepth k + 1) + (2 * almmDepth k + 1) := by omega
          have hUR_root : ∃ zR : X, zR ∈ UR.nodes := by
            cases UR with
            | node zR _ _ => exact ⟨zR, List.mem_cons_self⟩
          obtain ⟨zR, hzR⟩ := hUR_root
          let HL := (allTreePaths (4 * almmDepth k + 2)).map (fun p => lf (.go false p))
          let HR := (allTreePaths (4 * almmDepth k + 2)).map (fun p => lf (.go true p))
          obtain ⟨hsUL, hmUL⟩ := uniformShatter_shatters huL
          obtain ⟨hsUR, hmUR⟩ := uniformShatter_shatters huR
          have hHL_sh : ShattersTree ((HL.filter fun f => !f zR) ++ (HL.filter fun f => f zR))
              (castTree h4 UL) := by
            have hsub : ∀ f ∈ HL, f ∈ (HL.filter fun f => !f zR) ++ (HL.filter fun f => f zR) :=
              fun f hf => by
                cases hfz : f zR
                · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hf, by simp [hfz]⟩)
                · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hf, hfz⟩)
            rw [castTree_shatters]; exact shattersTree_mono hsub hsUL
          have hHL_bw : ∃ (bw : Bool) (U1L : MistakeTree X (2 * almmDepth k + 1)),
              ShattersTree (HL.filter fun f => f zR == bw) U1L ∧
              ∀ x ∈ U1L.nodes, x ∈ UL.nodes := by
            rcases shattered_tree_split_union (HL.filter fun f => !f zR) (HL.filter fun f => f zR)
                (2 * almmDepth k + 1) (2 * almmDepth k + 1) (castTree h4 UL) hHL_sh with
                ⟨U1, hU1_s, hU1_n⟩ | ⟨U2, hU2_s, hU2_n⟩
            · refine ⟨false, U1, shattersTree_mono (fun f hf => ?_) hU1_s, fun x hx => ?_⟩
              · obtain ⟨hf1, hf2⟩ := List.mem_filter.mp hf
                exact List.mem_filter.mpr ⟨hf1, by simpa using hf2⟩
              · have := hU1_n x hx; rw [castTree_nodes] at this; exact this
            · refine ⟨true, U2, shattersTree_mono (fun f hf => ?_) hU2_s, fun x hx => ?_⟩
              · obtain ⟨hf1, hf2⟩ := List.mem_filter.mp hf
                exact List.mem_filter.mpr ⟨hf1, by simpa using hf2⟩
              · have := hU2_n x hx; rw [castTree_nodes] at this; exact this
          obtain ⟨bw, U1L, hU1L_s, hU1L_n⟩ := hHL_bw
          let HL' := HL.filter fun f => f zR == bw
          have h2 : 2 * almmDepth k + 1 = almmDepth k + almmDepth k + 1 := by omega
          let v : X → Bool := lf (.go true (defaultTreePath (4 * almmDepth k + 2)))
          have hv_U2L : ∃ (bv : Bool) (U2L : MistakeTree X (almmDepth k + 1)),
              ShattersTree HL' U2L ∧ AllNodesColor v bv U2L ∧ ∀ x ∈ U2L.nodes, x ∈ UL.nodes := by
            rcases monochromatic_subtree_minor v (almmDepth k) (almmDepth k) HL' (castTree h2 U1L)
                (by rw [castTree_shatters]; exact hU1L_s) with
                ⟨U2, hU2_s, hU2_c, hU2_n⟩ | ⟨U2, hU2_s, hU2_c, hU2_n⟩
            · refine ⟨false, U2, hU2_s, hU2_c, fun x hx => ?_⟩
              have := hU2_n x hx; rw [castTree_nodes] at this; exact hU1L_n x this
            · refine ⟨true, U2, hU2_s, hU2_c, fun x hx => ?_⟩
              have := hU2_n x hx; rw [castTree_nodes] at this; exact hU1L_n x this
          obtain ⟨bv, U2L, hU2L_s, hU2L_c, hU2L_n⟩ := hv_U2L
          let U3L := U2L.trunc (almmDepth k) 1
          have hU3L_s : ShattersTree HL' U3L := shattersTree_trunc (almmDepth k) 1 HL' U2L hU2L_s
          have hU3L_c : AllNodesColor v bv U3L := allNodesColor_trunc v bv (almmDepth k) 1 U2L hU2L_c
          have hU3L_n : ∀ x ∈ U3L.nodes, x ∈ UL.nodes := fun x hx =>
            hU2L_n x (MistakeTree.trunc_nodes_subset (almmDepth k) 1 U2L hx)
          have hR_le : almmDepth k ≤ 4 * almmDepth k + 2 := by omega
          let U3R := truncLe hR_le UR
          have hU3R_s : ShattersTree HR U3R := shattersTree_truncLe hR_le HR UR hsUR
          have hU3R_n : ∀ y ∈ U3R.nodes, y ∈ UR.nodes := fun y hy => truncLe_nodes_subset hR_le UR hy
          obtain ⟨tsL, htsL_n⟩ := almm_ldim_to_threshold_aux k HL' U3L hU3L_s
          obtain ⟨tsR, htsR_n⟩ := almm_ldim_to_threshold_aux k HR U3R hU3R_s
          have hL_in_H : ∀ i : Fin (k + 1), tsL.hs i ∈ H := fun i => by
            have hm1 := (List.mem_filter.mp (tsL.mem i)).1
            obtain ⟨p, _, hp⟩ := List.mem_map.mp hm1
            rw [← hp]; exact (List.mem_filter.mp (hmUL p)).1
          have hR_in_H : ∀ i : Fin (k + 1), tsR.hs i ∈ H := fun i => by
            obtain ⟨p, _, hp⟩ := List.mem_map.mp (tsR.mem i)
            rw [← hp]; exact (List.mem_filter.mp (hmUR p)).1
          have hL_z0 : ∀ i : Fin (k + 1), tsL.hs i z0 = false := fun i => by
            have hm1 := (List.mem_filter.mp (tsL.mem i)).1
            obtain ⟨p, _, hp⟩ := List.mem_map.mp hm1
            rw [← hp]; exact hLf p
          have hR_z0 : ∀ i : Fin (k + 1), tsR.hs i z0 = true := fun i => by
            obtain ⟨p, _, hp⟩ := List.mem_map.mp (tsR.mem i)
            rw [← hp]; exact hRt p
          have hL_on_R : ∀ (i : Fin (k + 1)) (y : X), y ∈ UR.nodes → tsL.hs i y = bw := fun i y hy => by
            obtain ⟨hm1, hm2⟩ := List.mem_filter.mp (tsL.mem i)
            obtain ⟨p, _, hp⟩ := List.mem_map.mp hm1
            rw [← hp] at hm2 ⊢
            obtain ⟨c, hc⟩ := hbw p
            have h1 : lf (.go false p) zR = c := hc zR hzR
            have h2' : lf (.go false p) y = c := hc y hy
            have h3 : c = bw := by simpa [h1] using hm2
            rw [h2', h3]
          have hR_on_L : ∀ (x : X), x ∈ U3L.nodes → ∀ i : Fin (k + 1), tsR.hs i x = bv := fun x hx i => by
            obtain ⟨p, _, hp⟩ := List.mem_map.mp (tsR.mem i)
            rw [← hp]
            obtain ⟨c, hc⟩ := hbv x (hU3L_n x hx)
            have h1 := hc (defaultTreePath (4 * almmDepth k + 2))
            have h2' := hc p
            have h3 : v x = bv := allNodesColor_mem hU3L_c x hx
            dsimp only [v] at h3
            rw [h2', ← h1, h3]
          have hL_in_T : ∀ j : Fin k, tsL.xs j ∈ T.nodes := fun j =>
            hU_n _ (List.mem_cons_of_mem z0 (List.mem_append_left _ (hU3L_n _ (htsL_n j))))
          have hR_in_T : ∀ j : Fin k, tsR.xs j ∈ T.nodes := fun j =>
            hU_n _ (List.mem_cons_of_mem z0 (List.mem_append_right _ (hU3R_n _ (htsR_n j))))
          have hz0_in_T : z0 ∈ T.nodes := hU_n z0 List.mem_cons_self
          cases hbw_v : bw <;> cases hbv_v : bv
          · refine ⟨⟨Fin.cases z0 tsR.xs, Fin.cases (tsL.hs 0) tsR.hs, ?_, ?_⟩, ?_⟩
            · intro i; cases i using Fin.cases with
              | zero => exact hL_in_H 0
              | succ i' => exact hR_in_H i'
            · intro i j; cases i using Fin.cases with
              | zero =>
                  cases j using Fin.cases with
                  | zero => simpa using hL_z0 0
                  | succ j' =>
                      simpa [hbw_v] using hL_on_R 0 (tsR.xs j') (hU3R_n _ (htsR_n j'))
              | succ i' =>
                  cases j using Fin.cases with
                  | zero => simpa using hR_z0 i'
                  | succ j' => simpa using tsR.spec i' j'
            · intro j; cases j using Fin.cases with
              | zero => exact hz0_in_T
              | succ j' => exact hR_in_T j'
          · cases k with
            | zero =>
                refine ⟨⟨fun _ => z0, Fin.cases (tsL.hs 0) (fun _ => tsR.hs 0), ?_, ?_⟩, ?_⟩
                · intro i; cases i using Fin.cases with
                  | zero => exact hL_in_H 0
                  | succ _ => exact hR_in_H 0
                · intro i j; cases i using Fin.cases with
                  | zero => simpa using hL_z0 0
                  | succ _ =>
                      have hj0 : j = 0 := Fin.ext (by omega)
                      subst hj0; exact hR_z0 0
                · intro _; exact hz0_in_T
            | succ k' =>
                let xs : Fin (k' + 2) → X := fun j =>
                  if hj : j.val < k' + 1 then tsL.xs ⟨j.val, hj⟩ else tsR.xs ⟨0, by omega⟩
                let hs : Fin (k' + 3) → (X → Bool) := fun i =>
                  if hi : i.val ≤ k' + 1 then tsL.hs ⟨i.val, by omega⟩
                  else tsR.hs ⟨1, by omega⟩
                refine ⟨⟨xs, hs, ?_, ?_⟩, ?_⟩
                · intro i; dsimp only [hs]; split
                  · exact hL_in_H _
                  · exact hR_in_H _
                · intro i j; dsimp only [xs, hs]
                  by_cases hi : i.val ≤ k' + 1 <;> by_cases hj : j.val < k' + 1 <;>
                    simp only [hi, hj, ↓reduceDIte]
                  · exact tsL.spec _ _
                  · have hf1 : decide (j.val < i.val) = false :=
                      decide_eq_false (by have := j.isLt; omega)
                    rw [hf1, ← hbw_v]
                    exact hL_on_R _ _ (hU3R_n _ (htsR_n _))
                  · have ht1 : decide (j.val < i.val) = true := decide_eq_true (by omega)
                    rw [ht1, ← hbv_v]
                    exact hR_on_L _ (htsL_n _) _
                  · have hspec := tsR.spec ⟨1, by omega⟩ ⟨0, by omega⟩
                    have hi2 : i.val = k' + 2 := by have := i.isLt; omega
                    have hj1 : j.val = k' + 1 := by have := j.isLt; omega
                    have hji : decide (j.val < i.val) = true := decide_eq_true (by omega)
                    simpa [hji] using hspec
                · intro j; dsimp only [xs]; split
                  · exact hL_in_T _
                  · exact hR_in_T _
          · cases k with
            | zero =>
                refine ⟨⟨fun _ => z0, Fin.cases (tsL.hs 0) (fun _ => tsR.hs 0), ?_, ?_⟩, ?_⟩
                · intro i; cases i using Fin.cases with
                  | zero => exact hL_in_H 0
                  | succ _ => exact hR_in_H 0
                · intro i j; cases i using Fin.cases with
                  | zero => simpa using hL_z0 0
                  | succ _ =>
                      have hj0 : j = 0 := Fin.ext (by omega)
                      subst hj0; exact hR_z0 0
                · intro _; exact hz0_in_T
            | succ k' =>
                let xs : Fin (k' + 2) → X := fun j =>
                  if hj : j.val < k' + 1 then tsR.xs ⟨j.val, hj⟩ else tsL.xs ⟨0, by omega⟩
                let hs : Fin (k' + 3) → (X → Bool) := fun i =>
                  if hi : i.val ≤ k' + 1 then tsR.hs ⟨i.val, by omega⟩
                  else tsL.hs ⟨1, by omega⟩
                refine ⟨⟨xs, hs, ?_, ?_⟩, ?_⟩
                · intro i; dsimp only [hs]; split
                  · exact hR_in_H _
                  · exact hL_in_H _
                · intro i j; dsimp only [xs, hs]
                  by_cases hi : i.val ≤ k' + 1 <;> by_cases hj : j.val < k' + 1 <;>
                    simp only [hi, hj, ↓reduceDIte]
                  · exact tsR.spec _ _
                  · have hf1 : decide (j.val < i.val) = false :=
                      decide_eq_false (by have := j.isLt; omega)
                    rw [hf1, ← hbv_v]
                    exact hR_on_L _ (htsL_n _) _
                  · have ht1 : decide (j.val < i.val) = true := decide_eq_true (by omega)
                    rw [ht1, ← hbw_v]
                    exact hL_on_R _ _ (hU3R_n _ (htsR_n _))
                  · have hspec := tsL.spec ⟨1, by omega⟩ ⟨0, by omega⟩
                    have hi2 : i.val = k' + 2 := by have := i.isLt; omega
                    have hj1 : j.val = k' + 1 := by have := j.isLt; omega
                    have hji : decide (j.val < i.val) = true := decide_eq_true (by omega)
                    simpa [hji] using hspec
                · intro j; dsimp only [xs]; split
                  · exact hR_in_T _
                  · exact hL_in_T _
          · let xs : Fin (k + 1) → X := fun j =>
              if hj : j.val < k then tsL.xs ⟨j.val, hj⟩ else z0
            let hs : Fin (k + 2) → (X → Bool) := fun i =>
              if hi : i.val ≤ k then tsL.hs ⟨i.val, by omega⟩ else tsR.hs 0
            refine ⟨⟨xs, hs, ?_, ?_⟩, ?_⟩
            · intro i; dsimp only [hs]; split
              · exact hL_in_H _
              · exact hR_in_H 0
            · intro i j; dsimp only [xs, hs]
              by_cases hi : i.val ≤ k <;> by_cases hj : j.val < k <;>
                simp only [hi, hj, ↓reduceDIte]
              · exact tsL.spec _ _
              · have hjk : j.val = k := by have := j.isLt; omega
                have hf1 : decide (j.val < i.val) = false := decide_eq_false (by omega)
                rw [hf1]; exact hL_z0 _
              · have ht1 : decide (j.val < i.val) = true := decide_eq_true (by omega)
                rw [ht1, ← hbv_v]; exact hR_on_L _ (htsL_n _) _
              · have hjk : j.val = k := by have := j.isLt; omega
                have hik : i.val = k + 1 := by have := i.isLt; omega
                have ht1 : decide (j.val < i.val) = true := decide_eq_true (by omega)
                rw [ht1]; exact hR_z0 0
            · intro j; dsimp only [xs]; split
              · exact hL_in_T _
              · exact hz0_in_T

/-- **`ALMM '19` Tree Ramsey Extraction (`almm_ldim_to_threshold`):**
Any hypothesis class `H` shattering a mistake tree of depth `almmDepth k` contains a strict
`k`-threshold sequence `(xs, hs)`. -/
theorem almm_ldim_to_threshold {X : Type} (k : Nat) (H : List (X → Bool))
    (hld : HasLdimAtLeast H (almmDepth k)) : Nonempty (ThresholdSeq X H k) := by
  obtain ⟨T, hT⟩ := hld
  obtain ⟨ts, _⟩ := almm_ldim_to_threshold_aux k H T hT
  exact ⟨ts⟩

/-- Anti-threshold sequence (`k` points and `k + 1` hypotheses with flipped orientation
`hs i (xs j) = decide (i.val ≤ j.val)`). -/
structure AntiThresholdSeq (X : Type) (H : List (X → Bool)) (k : Nat) where
  -- Witness points `x₀, ..., x_{k-1}`.
  xs : Fin k → X
  -- Anti-threshold hypotheses `h₀, ..., hₖ`.
  hs : Fin (k + 1) → (X → Bool)
  -- Membership in `H`.
  mem : ∀ i : Fin (k + 1), hs i ∈ H
  -- Anti-threshold matrix `hᵢ(xⱼ) = true ↔ i ≤ j`.
  spec : ∀ (i : Fin (k + 1)) (j : Fin k), hs i (xs j) = decide (i.val ≤ j.val)

/-- Singleton selector sequence (`k` points and `k` hypotheses with `hs i (xs j) = decide (i = j)`). -/
structure SingletonSelectorSeq (X : Type) (H : List (X → Bool)) (k : Nat) where
  -- Witness points `x₀, ..., x_{k-1}`.
  xs : Fin k → X
  -- Singleton-selector hypotheses `h₀, ..., h_{k-1}`.
  hs : Fin k → (X → Bool)
  -- Membership in `H`.
  mem : ∀ i : Fin k, hs i ∈ H
  -- Diagonal indicator matrix `hᵢ(xⱼ) = true ↔ i = j`.
  spec : ∀ (i j : Fin k), hs i (xs j) = decide (i.val = j.val)

private theorem extract_left_spine {X : Type} :
    ∀ (m : Nat) (V : List (X → Bool)) (U : MistakeTree X m),
      ShattersTree V U →
      ∃ (xs : Fin m → X) (gs : Fin (m + 1) → (X → Bool)),
        (∀ i, gs i ∈ V) ∧
        (∀ (j : Fin m) (i : Fin (m + 1)), j.val < i.val → gs i (xs j) = false) ∧
        (∀ i : Fin m, gs i.castSucc (xs i) = true)
  | 0, V, .leaf, hU => by
      dsimp only [ShattersTree, shattersTreeBool] at hU
      cases V with
      | nil => simp at hU
      | cons f _ =>
          exact ⟨Fin.elim0, fun _ => f, fun _ => List.mem_cons_self,
            fun j _ _ => Fin.elim0 j, fun i => Fin.elim0 i⟩
  | m + 1, V, .node x L R, hU => by
      dsimp only [ShattersTree] at hU
      rw [shattersTreeBool_node, Bool.and_eq_true] at hU
      obtain ⟨xsL, gsL, hmL, hltL, heqL⟩ := extract_left_spine m _ L hU.1
      have hR_ne : ∃ f, f ∈ V.filter (fun f => f x) := by
        have h0 := shattersTree_truncLe (Nat.zero_le m) (V.filter fun f => f x) R hU.2
        cases hf : V.filter (fun f => f x) with
        | nil =>
            rw [hf] at h0
            cases htr : truncLe (Nat.zero_le m) R with
            | leaf => rw [htr] at h0; simp [ShattersTree, shattersTreeBool] at h0
        | cons f _ => exact ⟨f, List.mem_cons_self⟩
      obtain ⟨fR, hfR⟩ := hR_ne
      refine ⟨Fin.cases x xsL, Fin.cases fR gsL, ?_, ?_, ?_⟩
      · intro i; cases i using Fin.cases with
        | zero => exact (List.mem_filter.mp hfR).1
        | succ i' => exact (List.mem_filter.mp (hmL i')).1
      · intro j i hji
        cases j using Fin.cases with
        | zero =>
            cases i using Fin.cases with
            | zero => exact absurd hji (Nat.lt_irrefl 0)
            | succ i' =>
                have hf := (List.mem_filter.mp (hmL i')).2
                simpa using hf
        | succ j' =>
            cases i using Fin.cases with
            | zero => simp at hji
            | succ i' => exact hltL j' i' (Nat.succ_lt_succ_iff.mp hji)
      · intro i; cases i using Fin.cases with
        | zero => exact (List.mem_filter.mp hfR).2
        | succ i' => exact heqL i'

/-- **`PropositionalRamseyCore` Spine Bridge (`spine_ramsey_monochromatic_clique_or_indep`):**
A `diagRamseyNumber (k + 1)`-long left spine of a shattered tree induces a complete graph
coloring via cross-pairs `(i < j)` (coloring `true` iff right-branch witness `gs i` labels
`xs j` as `true`), so `diagRamseyNumber_bounds` / `ramseyNumber_spec` extracts either a
`k`-anti-threshold sequence or a `k`-singleton selector (`Ldim = 1`), demonstrating why full
tree-level `ALMM '19` Ramsey (`almm_ldim_to_threshold`) is needed to unify orientation. -/
theorem spine_ramsey_monochromatic_clique_or_indep {X : Type} {H : List (X → Bool)}
    {k : Nat} (hk : 3 ≤ k)
    (T : MistakeTree X (diagRamseyNumber (k + 1))) (hT : ShattersTree H T) :
    Nonempty (AntiThresholdSeq X H k) ∨ Nonempty (SingletonSelectorSeq X H k) := by
  have hk4 : 4 ≤ k + 1 := by omega
  have hunsat := (diagRamseyNumber_bounds (k := k + 1) hk4).2.2.2.2.1
  let N := diagRamseyNumber (k + 1)
  obtain ⟨xs, gs, hm_gs, hbelow, hdiag⟩ := extract_left_spine N H T hT
  let σ : Assignment (ramseyNumVars N) := fun e =>
    let uv := (decodeEdgeVar e).1
    gs uv.1.castSucc (xs uv.2)
  have hfalse : (diagRamseyCNF (k + 1) N).eval σ = false := hunsat σ
  have hnot : ¬ (diagRamseyCNF (k + 1) N).eval σ = true := by rw [hfalse]; decide
  dsimp only [diagRamseyCNF] at hnot
  rw [eval_ramseyCNF_eq_true_iff] at hnot
  have heither : (∃ S : List (Fin N), S.length = k + 1 ∧ IsMonochromaticList σ true S) ∨
      (∃ T' : List (Fin N), T'.length = k + 1 ∧ IsMonochromaticList σ false T') := by
    by_contra hnone
    push Not at hnone
    exact hnot ⟨fun ⟨S, hS1, hS2⟩ => hnone.1 S hS1 hS2, fun ⟨T', hT1, hT2⟩ => hnone.2 T' hT1 hT2⟩
  have hpw_fin : (List.finRange N).Pairwise (fun u v : Fin N => u.val < v.val) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp [hij]
  have sortSub : ∀ (S : List (Fin N)), S.length = k + 1 → S.Nodup →
      ∃ f : Fin (k + 1) → Fin N, (∀ a b : Fin (k + 1), a.val < b.val → (f a).val < (f b).val) ∧
        ∀ a, f a ∈ S := fun S hlen hnd => by
    let S' := (List.finRange N).filter (fun u => decide (u ∈ S))
    have hmem : ∀ u : Fin N, u ∈ S' ↔ u ∈ S := fun u => by simp [S', List.mem_finRange]
    have hnd' : S'.Nodup := (List.nodup_finRange N).filter _
    have hperm : S'.Perm S := (List.perm_ext_iff_of_nodup hnd' hnd).mpr hmem
    have hlen' : S'.length = k + 1 := hperm.length_eq.trans hlen
    have hpw : S'.Pairwise (fun u v : Fin N => u.val < v.val) := hpw_fin.filter _
    refine ⟨fun a => S'[a.val]'(by omega), fun a b hab => ?_, fun a => (hmem _).mp (List.getElem_mem _)⟩
    exact List.pairwise_iff_getElem.mp hpw a.val b.val (by omega) (by omega) hab
  rcases heither with ⟨S, hSlen, hSnd, hShom⟩ | ⟨S, hSlen, hSnd, hShom⟩
  · obtain ⟨f, hf_mono, hf_mem⟩ := sortSub S hSlen hSnd
    left
    refine ⟨⟨fun j => xs (f j.castSucc), fun i => gs (f i).castSucc, fun i => hm_gs _, fun i j => ?_⟩⟩
    rcases Nat.lt_trichotomy i.val j.val with hij | hij | hij
    · have hflt : (f i).val < (f j.castSucc).val := hf_mono i j.castSucc hij
      have hne : f i ≠ f j.castSucc := fun he => Nat.ne_of_lt hflt (congrArg Fin.val he)
      have hge := hShom (f i) (hf_mem i) (f j.castSucc) (hf_mem j.castSucc) hne
      rw [graphEdge_of_lt σ hflt] at hge
      have h1 : (decodeEdgeVar (edgeVar (f i) (f j.castSucc) hflt)).1 = (f i, f j.castSucc) :=
        decodeEdgeVar_edgeVar _ _ hflt
      have hev : gs (f i).castSucc (xs (f j.castSucc)) = true := by
        simpa [σ, h1] using hge
      rw [hev, decide_eq_true (by omega)]
    · have hfeq : f i = f j.castSucc := congrArg f (Fin.ext hij)
      rw [hfeq, hdiag (f j.castSucc), decide_eq_true (by omega)]
    · have hfgt : (f j.castSucc).val < (f i).val := hf_mono j.castSucc i hij
      have hfb := hbelow (f j.castSucc) (f i).castSucc (by simpa using hfgt)
      rw [hfb, decide_eq_false (by omega)]
  · obtain ⟨f, hf_mono, hf_mem⟩ := sortSub S hSlen hSnd
    right
    refine ⟨⟨fun j => xs (f j.castSucc), fun i => gs (f i.castSucc).castSucc,
      fun i => hm_gs _, fun i j => ?_⟩⟩
    rcases Nat.lt_trichotomy i.val j.val with hij | hij | hij
    · have hflt : (f i.castSucc).val < (f j.castSucc).val := hf_mono i.castSucc j.castSucc hij
      have hne : f i.castSucc ≠ f j.castSucc := fun he => Nat.ne_of_lt hflt (congrArg Fin.val he)
      have hge := hShom (f i.castSucc) (hf_mem i.castSucc) (f j.castSucc) (hf_mem j.castSucc) hne
      rw [graphEdge_of_lt σ hflt] at hge
      have h1 : (decodeEdgeVar (edgeVar (f i.castSucc) (f j.castSucc) hflt)).1 =
          (f i.castSucc, f j.castSucc) := decodeEdgeVar_edgeVar _ _ hflt
      have hev : gs (f i.castSucc).castSucc (xs (f j.castSucc)) = false := by
        simpa [σ, h1] using hge
      rw [hev, decide_eq_false (by omega)]
    · have hfeq : f i.castSucc = f j.castSucc := congrArg f (Fin.ext hij)
      rw [hfeq, hdiag (f j.castSucc), decide_eq_true hij]
    · have hfgt : (f j.castSucc).val < (f i.castSucc).val := hf_mono j.castSucc i.castSucc hij
      have hfb := hbelow (f j.castSucc) (f i.castSucc).castSucc (by simpa using hfgt)
      rw [hfb, decide_eq_false (by omega)]

/-! ## Section 3: Hypergraph Ramsey, Interior-Point Lower Bound, & Subsampling Amplification -/

/-- Peeling iteration size bound for the Erdős–Rado stepping-up recursion. -/
def erPool (c m : Nat) (sub : Nat → Nat) : Nat → Nat
  | 0 => 0
  | step + 1 => sub (erPool c m sub step) + 1

/-- Constructive finite hypergraph Ramsey bound `hyperRamsey r c m`: any `c`-coloring of
`r`-element sublists of an `N`-element ordered pool with `N ≥ hyperRamsey r c m` admits a
monochromatic `m`-element sub-pool. -/
def hyperRamsey : Nat → Nat → Nat → Nat
  | 0, _, m => m
  | 1, c, m => if m = 0 then 0 else c * (m - 1) + 1
  | r + 2, c, m => if m = 0 then 0 else erPool c m (hyperRamsey (r + 1) c) (c * (m - 1) + 1)

private theorem kSublists_sublist {α : Type} :
    ∀ {r : Nat} {a b : List α}, a.Sublist b → ∀ S ∈ kSublists r a, S ∈ kSublists r b
  | 0, _, _, _, S, hS => by simpa [kSublists] using hS
  | r + 1, _, _, hab, S, hS => by
      induction hab generalizing S with
      | slnil => simp [kSublists] at hS
      | cons y h ih =>
          dsimp only [kSublists]
          exact List.mem_append_right _ (ih S hS)
      | cons_cons y h ih =>
          simp only [kSublists, List.mem_append, List.mem_map] at hS ⊢
          rcases hS with ⟨S', hS', rfl⟩ | hS'
          · left; exact ⟨S', kSublists_sublist h S' hS', rfl⟩
          · right; exact ih S hS'

private theorem ratSum_perm {α : Type} :
    ∀ {l₁ l₂ : List α}, l₁.Perm l₂ → ∀ F : α → ℚ, ratSum l₁ F = ratSum l₂ F
  | _, _, List.Perm.nil, _ => rfl
  | _, _, List.Perm.cons x h, F => by
      simp only [ratSum_cons, ratSum_perm h F]
  | _, _, List.Perm.swap x y l, F => by
      simp only [ratSum_cons]; ring
  | _, _, List.Perm.trans h1 h2, F =>
      (ratSum_perm h1 F).trans (ratSum_perm h2 F)

private theorem ratSum_ite_eq {α : Type} [DecidableEq α] (i : α) (v : ℚ) :
    ∀ L : List α, L.Nodup → i ∈ L → ratSum L (fun j => if j = i then v else 0) = v
  | [], _, hmem => by cases hmem
  | a :: rest, hnd, hmem => by
      rw [ratSum_cons]
      rcases List.mem_cons.mp hmem with rfl | hm'
      · have hz : ratSum rest (fun j => if j = i then v else 0) = 0 := by
          calc ratSum rest (fun j => if j = i then v else 0)
              = ratSum rest (fun _ => 0) :=
                ratSum_congr fun b hb => by
                  have hbi : b ≠ i := fun he => (List.nodup_cons.mp hnd).1 (he ▸ hb)
                  simp [hbi]
            _ = 0 := by rw [ratSum_const]; ring
        simp [hz]
      · have hne : a ≠ i := fun he => (List.nodup_cons.mp hnd).1 (he ▸ hm')
        simp [hne, ratSum_ite_eq i v rest (List.nodup_cons.mp hnd).2 hm']

private theorem ratSum_finRange_ite_eq {m : Nat} (i : Fin m) (v : ℚ) :
    ratSum (List.finRange m) (fun j => if j = i then v else 0) = v :=
  ratSum_ite_eq i v (List.finRange m) (List.nodup_finRange m) (List.mem_finRange i)

private theorem ratSum_disjoint_le_one {α : Type} (P : α → Bool)
    (hdisj : ∀ a b : α, a ≠ b → P a = true → P b = false) :
    ∀ L : List α, L.Nodup → ratSum L (fun a => if P a then (1 : ℚ) else 0) ≤ 1
  | [], _ => by simp
  | a :: rest, hnd => by
      rw [ratSum_cons]
      by_cases ha : P a = true
      · have hz : ratSum rest (fun b => if P b then (1 : ℚ) else 0) = 0 := by
          calc ratSum rest (fun b => if P b then (1 : ℚ) else 0)
              = ratSum rest (fun _ => 0) :=
                ratSum_congr fun b hb => by
                  have hab : a ≠ b := fun he => (List.nodup_cons.mp hnd).1 (he ▸ hb)
                  simp [hdisj a b hab ha]
            _ = 0 := by rw [ratSum_const]; ring
        simp [ha, hz]
      · simp [ha, ratSum_disjoint_le_one P hdisj rest (List.nodup_cons.mp hnd).2]

private theorem finRange_succ_list (n : Nat) :
    List.finRange (n + 1) = 0 :: (List.finRange n).map Fin.succ := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  cases i with
  | zero => apply Fin.ext; simp [List.getElem_finRange]
  | succ k => simp [List.getElem_finRange]

private theorem getElem_cons_zero {α : Type} (u : α) (rest : List α) {i : Nat}
    (hi : i < (u :: rest).length) (h0 : i = 0) :
    let l := u :: rest
    l[i]'hi = u := by
  subst h0; rfl

private theorem getElem_cons_succ {α : Type} (u : α) (rest : List α) {i : Nat}
    (hi : i < (u :: rest).length) (h0 : 0 < i) :
    let l := u :: rest
    l[i]'hi = rest[i - 1]'(by simp only [List.length_cons] at hi; omega) := by
  cases i with
  | zero => omega
  | succ k => rfl

private theorem filter_fin_length_sum {α : Type} {c : Nat} (f : α → Fin c) :
    ∀ l : List α,
      ratSum (List.finRange c) (fun c0 => ((l.filter fun x => f x == c0).length : ℚ)) =
        (l.length : ℚ)
  | [] => by simp [ratSum_const]
  | x :: l => by
      have hstep : ∀ c0 : Fin c,
          (((x :: l).filter fun y => f y == c0).length : ℚ) =
          ((l.filter fun y => f y == c0).length : ℚ) + (if c0 = f x then 1 else 0) :=
        fun c0 => by
          dsimp only [List.filter]
          by_cases hfx : f x = c0
          · have hb : (f x == c0) = true := beq_iff_eq.mpr hfx
            simp [hb, hfx.symm, add_comm]
          · have hb : (f x == c0) = false := beq_false_of_ne hfx
            have hne : c0 ≠ f x := Ne.symm hfx
            simp [hb, hne]
      rw [ratSum_congr fun c0 _ => hstep c0, ratSum_add, filter_fin_length_sum f l,
        ratSum_finRange_ite_eq (f x) 1]
      simp

private theorem pigeonhole_fin_filter {α : Type} {c : Nat} (f : α → Fin c)
    (l : List α) (m : Nat) (hlen : c * m + 1 ≤ l.length) :
    ∃ c0 : Fin c, m + 1 ≤ (l.filter fun x => f x == c0).length := by
  have hsum := filter_fin_length_sum f l
  by_contra hnone
  push Not at hnone
  have hle : ratSum (List.finRange c) (fun c0 => ((l.filter fun x => f x == c0).length : ℚ)) ≤
      (c * m : ℚ) := by
    calc ratSum _ _ ≤ ratSum (List.finRange c) (fun _ => (m : ℚ)) :=
          ratSum_le_ratSum fun c0 _ => by exact_mod_cast Nat.le_of_lt_succ (hnone c0)
      _ = (c * m : ℚ) := by rw [ratSum_const, List.length_finRange]
  have hq : (c * m + 1 : ℚ) ≤ (l.length : ℚ) := by exact_mod_cast hlen
  linarith

private def GoodStepChain (r c : Nat) (col : List Nat → Fin c) : List (Nat × Fin c) → Prop
  | [] => True
  | (x, γ) :: rest =>
      GoodStepChain r c col rest ∧ ∀ S ∈ kSublists r (rest.map Prod.fst), col (x :: S) = γ

private theorem goodStepChain_mono {r c : Nat} {col : List Nat → Fin c} :
    ∀ (cols : List (Nat × Fin c)) (c0 : Fin c),
      GoodStepChain r c col cols →
      ∀ S ∈ kSublists (r + 1) ((cols.filter fun p => p.2 == c0).map Prod.fst), col S = c0
  | [], _, _, S, hS => by simp [kSublists] at hS
  | (x, γ) :: rest, c0, ⟨hc, hstep⟩, S, hS => by
      by_cases hγ : γ = c0
      · subst hγ
        simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.map_cons] at hS
        simp only [kSublists, List.mem_append, List.mem_map] at hS
        rcases hS with ⟨S', hS', rfl⟩ | hS'
        · have hsub : ((rest.filter fun p => p.2 == γ).map Prod.fst).Sublist (rest.map Prod.fst) :=
            List.Sublist.map _ List.filter_sublist
          exact hstep S' (kSublists_sublist hsub S' hS')
        · exact goodStepChain_mono rest γ hc S hS'
      · have hb : (γ == c0) = false := beq_false_of_ne hγ
        simp only [List.filter_cons, hb, Bool.false_eq_true, ↓reduceIte] at hS
        exact goodStepChain_mono rest c0 hc S hS

private theorem kSublists1_all_eq {c : Nat} (col : List Nat → Fin c) (c0 : Fin c) :
    ∀ l : List Nat, (∀ x ∈ l, col [x] = c0) → ∀ S ∈ kSublists 1 l, col S = c0
  | [], _, S, hS => by simp [kSublists] at hS
  | a :: rest, hmem, S, hS => by
      simp only [kSublists, List.mem_append, List.mem_map] at hS
      rcases hS with ⟨S', hS', rfl⟩ | hS'
      · simp only [kSublists, List.mem_singleton] at hS'; subst hS'
        exact hmem a List.mem_cons_self
      · exact kSublists1_all_eq col c0 rest (fun x hx => hmem x (List.mem_cons_of_mem a hx)) S hS'

/-- **Constructive Hypergraph Ramsey Theorem (`hyperRamsey_spec`):**
Any `c`-coloring (`1 ≤ c`) of `r`-sublists of a pool `pool` of length `≥ hyperRamsey r c m`
contains a monochromatic sublist `U.Sublist pool` of length `m`. -/
theorem hyperRamsey_spec :
    ∀ (r c m : Nat), 1 ≤ c → ∀ (pool : List Nat), hyperRamsey r c m ≤ pool.length →
      ∀ col : List Nat → Fin c,
        ∃ (U : List Nat) (c0 : Fin c),
          U.length = m ∧ U.Sublist pool ∧ ∀ S ∈ kSublists r U, col S = c0
  | 0, c, m, hc, pool, hlen, col => by
      dsimp only [hyperRamsey] at hlen
      refine ⟨pool.take m, col [], ?_, List.take_sublist _ _, fun S hS => ?_⟩
      · exact List.length_take_of_le hlen
      · simp only [kSublists, List.mem_singleton] at hS; subst hS; rfl
  | 1, c, 0, hc, pool, _, col =>
      ⟨[], ⟨0, hc⟩, rfl, List.nil_sublist _, fun S hS => by simp [kSublists] at hS⟩
  | 1, c, m + 1, _, pool, hlen, col => by
      dsimp only [hyperRamsey] at hlen
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hlen
      obtain ⟨c0, hge⟩ := pigeonhole_fin_filter (fun x => col [x]) pool m hlen
      let sub := (pool.filter fun x => col [x] == c0).take (m + 1)
      refine ⟨sub, c0, List.length_take_of_le hge,
        List.Sublist.trans (List.take_sublist _ _) List.filter_sublist, fun S hS => ?_⟩
      exact kSublists1_all_eq col c0 sub (fun x hx =>
        beq_iff_eq.mp (List.mem_filter.mp (List.take_subset _ _ hx)).2) S hS
  | r + 2, c, 0, hc, pool, _, col =>
      ⟨[], ⟨0, hc⟩, rfl, List.nil_sublist _, fun S hS => by simp [kSublists] at hS⟩
  | r + 2, c, m + 1, hc, pool, hlen, col => by
      dsimp only [hyperRamsey] at hlen
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hlen
      have peel : ∀ (step : Nat) (P : List Nat),
          erPool c (m + 1) (hyperRamsey (r + 1) c) step ≤ P.length →
          ∃ cols : List (Nat × Fin c),
            cols.length = step ∧ (cols.map Prod.fst).Sublist P ∧
            GoodStepChain (r + 1) c col cols := by
        intro step
        induction step with
        | zero => intro P _; exact ⟨[], rfl, List.nil_sublist _, trivial⟩
        | succ step ih =>
            intro P hPlen
            dsimp only [erPool] at hPlen
            cases P with
            | nil => simp at hPlen
            | cons x tail =>
                have htl : hyperRamsey (r + 1) c (erPool c (m + 1) (hyperRamsey (r + 1) c) step) ≤
                    tail.length := by simp at hPlen; omega
                obtain ⟨U1, γ, hU1_len, hU1_sub, hU1_col⟩ :=
                  hyperRamsey_spec (r + 1) c _ hc tail htl (fun S => col (x :: S))
                obtain ⟨cols, hcols_len, hcols_sub, hcols_gd⟩ := ih U1 (hU1_len ▸ le_refl _)
                refine ⟨(x, γ) :: cols, by simp [hcols_len], ?_, ⟨hcols_gd, fun S hS => ?_⟩⟩
                · exact List.Sublist.cons_cons x (List.Sublist.trans hcols_sub hU1_sub)
                · exact hU1_col S (kSublists_sublist hcols_sub S hS)
      obtain ⟨cols, hcols_len, hcols_sub, hcols_gd⟩ := peel (c * m + 1) pool hlen
      obtain ⟨c0, hge⟩ := pigeonhole_fin_filter Prod.snd cols m (hcols_len ▸ le_refl _)
      let picked := (cols.filter fun p => p.2 == c0).take (m + 1)
      let U := picked.map Prod.fst
      refine ⟨U, c0, ?_, ?_, fun S hS => ?_⟩
      · rw [List.length_map]; exact List.length_take_of_le hge
      · exact List.Sublist.trans (List.Sublist.map _ (List.Sublist.trans (List.take_sublist _ _)
          List.filter_sublist)) hcols_sub
      · have hsub_U : U.Sublist ((cols.filter fun p => p.2 == c0).map Prod.fst) :=
          List.Sublist.map _ (List.take_sublist _ _)
        exact goodStepChain_mono cols c0 hcols_gd S (kSublists_sublist hsub_U S hS)

private theorem mem_kSublists_map_getElem {α : Type} :
    ∀ {U : List α} {r : Nat} (g : Fin r → Fin U.length),
      (∀ a b : Fin r, a.val < b.val → (g a).val < (g b).val) →
      (List.finRange r).map (fun a => U[(g a).val]) ∈ kSublists r U := by
  intro U
  induction U with
  | nil =>
      intro r g _
      cases r with
      | zero => simp [kSublists]
      | succ r' => exact absurd (g 0).isLt (by simp)
  | cons u rest ih =>
      intro r g hg
      cases r with
      | zero => simp [kSublists]
      | succ r' =>
          dsimp only [kSublists]
          let l := u :: rest
          have hlen_eq : l.length = rest.length + 1 := rfl
          by_cases h0 : (g 0).val = 0
          · apply List.mem_append_left
            rw [List.mem_map]
            have hg_succ : ∀ a : Fin r', 0 < (g a.succ).val := fun a => by
              have := hg 0 a.succ (by simp); omega
            let g' : Fin r' → Fin rest.length := fun a =>
              ⟨(g a.succ).val - 1, by
                have hpos := hg_succ a
                have hlt := (g a.succ).isLt
                have hlen : (u :: rest).length = rest.length + 1 := List.length_cons
                omega⟩
            refine ⟨(List.finRange r').map (fun a => rest[(g' a).val]), ih g' (fun a b hab => by
              have := hg a.succ b.succ (by simp [hab])
              have ha := hg_succ a; have hb := hg_succ b
              dsimp only [g']; omega), ?_⟩
            rw [finRange_succ_list r', List.map_cons, List.map_map]
            have hhd := getElem_cons_zero u rest (g 0).isLt h0
            dsimp only at hhd
            rw [hhd]
            congr 1
            refine List.map_congr_left fun a _ => ?_
            dsimp only [Function.comp_def, g']
            exact (getElem_cons_succ u rest (g a.succ).isLt (hg_succ a)).symm
          · apply List.mem_append_right
            have hg_pos : ∀ a : Fin (r' + 1), 0 < (g a).val := fun a => by
              by_cases ha0 : a.val = 0
              · rw [show a = 0 from Fin.ext ha0]; exact Nat.pos_of_ne_zero h0
              · have := hg 0 a (Nat.pos_of_ne_zero ha0); omega
            let g' : Fin (r' + 1) → Fin rest.length := fun a =>
              ⟨(g a).val - 1, by
                have hpos := hg_pos a
                have hlt := (g a).isLt
                have hlen : (u :: rest).length = rest.length + 1 := List.length_cons
                omega⟩
            convert ih g' (fun a b hab => by
              have := hg a b hab; have ha := hg_pos a; have hb := hg_pos b
              dsimp only [g']; omega) using 1
            refine List.map_congr_left fun a _ => ?_
            dsimp only [g']
            exact getElem_cons_succ u rest (g a).isLt (hg_pos a)

/-- Convenience wrapper for `hyperRamsey_spec` over `Fin N` strictly monotone tuples. -/
theorem hyperRamsey_fin_spec (r c m N : Nat) (hc : 1 ≤ c) (hle : hyperRamsey r c m ≤ N)
    (col : (Fin r → Fin N) → Fin c) :
    ∃ (f : Fin m → Fin N) (c0 : Fin c),
      (∀ a b : Fin m, a.val < b.val → (f a).val < (f b).val) ∧
      ∀ (g : Fin r → Fin m), (∀ a b : Fin r, a.val < b.val → (g a).val < (g b).val) →
        col (fun a => f (g a)) = c0 := by
  cases m with
  | zero =>
      cases r with
      | zero =>
          exact ⟨Fin.elim0, col Fin.elim0, fun a => Fin.elim0 a, fun g _ => by
            congr 1⟩
      | succ r' =>
          exact ⟨Fin.elim0, ⟨0, hc⟩, fun a => Fin.elim0 a, fun g _ => Fin.elim0 (g 0)⟩
  | succ m' =>
      have hm_le : hyperRamsey r c (m' + 1) ≤ (List.range N).length := by
        simpa [List.length_range] using hle
      have hN : 1 ≤ N := by
        cases r with
        | zero => dsimp only [hyperRamsey] at hle; omega
        | succ r' =>
            cases r' with
            | zero =>
                dsimp only [hyperRamsey] at hle
                simp only [Nat.succ_ne_zero, ↓reduceIte] at hle
                omega
            | succ r'' =>
                dsimp only [hyperRamsey] at hle
                simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hle
                have hgt : 0 < erPool c (m' + 1) (hyperRamsey (r'' + 1) c) (c * m' + 1) := by
                  dsimp only [erPool]; omega
                omega
      let colList : List Nat → Fin c := fun S =>
        col fun a => ⟨min (N - 1) (S.getD a.val 0), by omega⟩
      obtain ⟨U, c0, hU_len, hU_sub, hU_col⟩ :=
        hyperRamsey_spec r c (m' + 1) hc (List.range N) hm_le colList
      have hrange_pw : (List.range N).Pairwise (· < ·) :=
        List.pairwise_iff_getElem.mpr fun a b ha hb hab => by
          simpa [List.getElem_range] using hab
      have hU_pw : U.Pairwise (· < ·) := hrange_pw.sublist hU_sub
      have hU_lt : ∀ x ∈ U, x < N := fun x hx => List.mem_range.mp (hU_sub.subset hx)
      let f : Fin (m' + 1) → Fin N := fun a =>
        ⟨U[a.val]'(by rw [hU_len]; exact a.isLt), hU_lt _ (List.getElem_mem _)⟩
      refine ⟨f, c0, fun a b hab => ?_, fun g hg => ?_⟩
      · exact List.pairwise_iff_getElem.mp hU_pw a.val b.val (by omega) (by omega) hab
      · let g' : Fin r → Fin U.length := fun a => ⟨(g a).val, by rw [hU_len]; exact (g a).isLt⟩
        have hmem := mem_kSublists_map_getElem g' hg
        have hc0 := hU_col _ hmem
        dsimp only [colList] at hc0
        rw [← hc0]
        congr 1; funext a; apply Fin.ext; dsimp only [f]
        have hu : U[(g' a).val] ≤ N - 1 := by
          have := hU_lt (U[(g' a).val]) (List.getElem_mem _)
          omega
        have hget : ((List.finRange r).map fun a => U[(g' a).val]).getD a.val 0 = U[(g' a).val] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some,
            List.getElem_map]
          congr 2; apply Fin.ext; simp [List.getElem_finRange]
        rw [hget]
        exact (min_eq_right hu).symm

/-- Generic single-row dataset adjacency on `Fin n → Row`. -/
def RowAdjacentAt {n : Nat} {Row : Type} (i : Fin n) (Z Z' : Fin n → Row) : Prop :=
  ∀ r : Fin n, r ≠ i → Z r = Z' r

/-- Generic `(E, δ)`-differential privacy for mechanisms `M : (Fin n → Row) → FinDist Out`. -/
def IsDatasetDP {n : Nat} {Row Out : Type} (M : (Fin n → Row) → FinDist Out) (E δ : ℚ) : Prop :=
  ∀ (i : Fin n) (Z Z' : Fin n → Row), RowAdjacentAt i Z Z' → IsApproxDPPair (M Z) (M Z') E δ

/-- Post-processing under deterministic map preserves `IsDatasetDP`. -/
theorem isDatasetDP_map {n : Nat} {Row Out Out' : Type}
    {M : (Fin n → Row) → FinDist Out} {E δ : ℚ} (hdp : IsDatasetDP M E δ) (g : Out → Out') :
    IsDatasetDP (fun Z => finDistMap g (M Z)) E δ := fun i Z Z' hadj =>
  isApproxDPPair_map (hdp i Z Z' hadj) g

private theorem nodup_sublist_length_le {α : Type} [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: rest, l₂, hnd, hsub => by
      have ha : a ∈ l₂ := hsub a List.mem_cons_self
      have hsub' : ∀ x ∈ rest, x ∈ l₂.erase a := fun x hx =>
        (List.mem_erase_of_ne (fun he => by subst he; exact (List.nodup_cons.mp hnd).1 hx)).mpr
          (hsub x (List.mem_cons_of_mem a hx))
      have hle := nodup_sublist_length_le (List.nodup_cons.mp hnd).2 hsub'
      have hlen := List.length_erase_of_mem ha
      have hpos := List.length_pos_of_mem ha
      have hlen_l1 : (a :: rest).length = rest.length + 1 := rfl
      omega

/-- Group privacy over `≤ k` row modifications: `IsApproxDPPair` scales to
`(E ^ k, (k : ℚ) * E ^ k * δ)` for `1 ≤ E` and `0 ≤ δ`. -/
theorem isDatasetDP_hamming_le {n : Nat} {Row Out : Type} [DecidableEq Row]
    {M : (Fin n → Row) → FinDist Out} {E δ : ℚ}
    (hdp : IsDatasetDP M E δ) (hE : 1 ≤ E) (hδ : 0 ≤ δ) :
    ∀ (k : Nat) (Z Z' : Fin n → Row),
      ((List.finRange n).filter fun r => decide (Z r ≠ Z' r)).length ≤ k →
      IsApproxDPPair (M Z) (M Z') (E ^ k) ((k : ℚ) * E ^ k * δ)
  | 0, Z, Z', hlen => by
      have heq : Z = Z' := funext fun r => by
        by_contra hne
        have hm : r ∈ (List.finRange n).filter fun r => decide (Z r ≠ Z' r) :=
          List.mem_filter.mpr ⟨List.mem_finRange r, decide_eq_true hne⟩
        have hpos : 0 < ((List.finRange n).filter fun r => decide (Z r ≠ Z' r)).length :=
          List.length_pos_of_mem hm
        omega
      subst heq
      intro P
      have h0 : 0 ≤ (M Z).prob P := (finDistProb_bounds (M Z) P).1
      simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero, le_refl]
  | k + 1, Z, Z', hlen => by
      cases hflt : ((List.finRange n).filter fun r => decide (Z r ≠ Z' r)) with
      | nil =>
          have heq : Z = Z' := funext fun r => by
            by_contra hne
            have hm : r ∈ (List.finRange n).filter fun r => decide (Z r ≠ Z' r) :=
              List.mem_filter.mpr ⟨List.mem_finRange r, decide_eq_true hne⟩
            rw [hflt] at hm; cases hm
          subst heq
          intro P
          have h0 : 0 ≤ (M Z).prob P := (finDistProb_bounds (M Z) P).1
          have hep : 1 ≤ E ^ (k + 1) := one_le_pow₀ hE
          have hmul : 0 ≤ ((k + 1 : Nat) : ℚ) * E ^ (k + 1) * δ := by positivity
          nlinarith
      | cons i0 rest =>
          let Zmid : Fin n → Row := fun r => if r = i0 then Z' i0 else Z r
          have hadj : RowAdjacentAt i0 Z Zmid := fun r hr => by simp [Zmid, hr]
          have hnot : i0 ∉ (List.finRange n).filter fun r => decide (Zmid r ≠ Z' r) := by
            intro hm
            have hne := decide_eq_true_eq.mp (List.mem_filter.mp hm).2
            simp [Zmid] at hne
          have hsub_rest : ((List.finRange n).filter fun r => decide (Zmid r ≠ Z' r)).length ≤ k := by
            have hnodup : ((List.finRange n).filter fun r => decide (Zmid r ≠ Z' r)).Nodup :=
              (List.nodup_finRange n).filter _
            have hin : ∀ x ∈ ((List.finRange n).filter fun r => decide (Zmid r ≠ Z' r)),
                x ∈ rest := fun x hx => by
              have hxm : x ∈ (List.finRange n).filter fun r => decide (Z r ≠ Z' r) := by
                refine List.mem_filter.mpr ⟨List.mem_finRange x, decide_eq_true ?_⟩
                have hxne := decide_eq_true_eq.mp (List.mem_filter.mp hx).2
                intro heq; apply hxne
                by_cases hxi : x = i0
                · subst hxi; simp [Zmid]
                · simp [Zmid, hxi, heq]
              rw [hflt] at hxm
              rcases List.mem_cons.mp hxm with rfl | hxr
              · exact absurd hx hnot
              · exact hxr
            have hlen_lt : ((List.finRange n).filter fun r => decide (Zmid r ≠ Z' r)).length ≤
                rest.length := nodup_sublist_length_le hnodup hin
            rw [hflt] at hlen; simp only [List.length_cons] at hlen; omega
          have hmid := isDatasetDP_hamming_le hdp hE hδ k Zmid Z' hsub_rest
          intro P
          have h1 := hdp i0 Z Zmid hadj P
          have h2 := hmid P
          have hE0 : 0 ≤ E := by linarith
          have hep : 1 ≤ E ^ (k + 1) := one_le_pow₀ hE
          calc (M Z).prob P ≤ E * (M Zmid).prob P + δ := h1
            _ ≤ E * (E ^ k * (M Z').prob P + (k : ℚ) * E ^ k * δ) + δ := by gcongr
            _ = E ^ (k + 1) * (M Z').prob P + ((k : ℚ) * E ^ (k + 1) + 1) * δ := by
                rw [pow_succ']; ring
            _ ≤ E ^ (k + 1) * (M Z').prob P + ((k + 1 : Nat) : ℚ) * E ^ (k + 1) * δ := by
                push_cast
                have hle : 1 * δ ≤ E ^ (k + 1) * δ := mul_le_mul_of_nonneg_right hep hδ
                linarith

/-- Uniform distribution over `Fin m` (`1 ≤ m`). -/
def unifFinDist (m : Nat) (hm : 1 ≤ m) : FinDist (Fin m) where
  weights := (List.finRange m).map fun i => (i, 1 / (m : ℚ))
  nonneg := fun p hp => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
    positivity
  sum_eq_one := by
    rw [ratSum_map, ratSum_const, List.length_finRange]
    have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    field_simp [hm0]

private theorem unifFinDist_expect (m : Nat) (hm : 1 ≤ m) (F : Fin m → ℚ) :
    (unifFinDist m hm).expect F = (1 / (m : ℚ)) * ratSum (List.finRange m) F := by
  dsimp only [FinDist.expect, unifFinDist]
  rw [ratSum_map, ratSum_mul_left]

/-- Distribution of `n` i.i.d. uniform draws from `Fin m`. -/
def iidFinVecDist (m : Nat) (hm : 1 ≤ m) : (n : Nat) → FinDist (Fin n → Fin m)
  | 0 => FinDist.pure Fin.elim0
  | n + 1 => finDistBind (unifFinDist m hm) fun i => finDistMap (consFin i) (iidFinVecDist m hm n)

private theorem iidFinVecDist_succ_expect (m : Nat) (hm : 1 ≤ m) (n : Nat)
    (F : (Fin (n + 1) → Fin m) → ℚ) :
    (iidFinVecDist m hm (n + 1)).expect F =
      (1 / (m : ℚ)) * ratSum (List.finRange m) (fun i =>
        (iidFinVecDist m hm n).expect (fun v => F (consFin i v))) := by
  dsimp only [iidFinVecDist]
  rw [finDistExpect_bind, unifFinDist_expect]
  congr 1
  refine ratSum_congr fun i _ => ?_
  rw [finDistExpect_map]

private theorem ratSum_finRange_bijective {m : Nat} (σ : Fin m → Fin m) (hbij : Function.Bijective σ)
    (F : Fin m → ℚ) :
    ratSum (List.finRange m) (fun i => F (σ i)) = ratSum (List.finRange m) F := by
  have hperm : ((List.finRange m).map σ).Perm (List.finRange m) := by
    refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange m).map hbij.1)
      (List.nodup_finRange m)).mpr fun y => ?_
    simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
    exact hbij.2 y
  rw [← ratSum_map (List.finRange m) σ F]
  exact ratSum_perm hperm F

/-- Subsampling mechanism: draws `n` i.i.d. rows from `Z : Fin m → Row` and applies `L`. -/
def subsampleMech {m n : Nat} (hm : 1 ≤ m) {Row Out : Type}
    (L : (Fin n → Row) → FinDist Out) (Z : Fin m → Row) : FinDist Out :=
  finDistBind (iidFinVecDist m hm n) fun idx => L (fun a => Z (idx a))

/-- `subsampleMech` is invariant under arbitrary row permutations `σ` of `Z`. -/
theorem subsampleMech_perm {m n : Nat} (hm : 1 ≤ m) {Row Out : Type}
    (L : (Fin n → Row) → FinDist Out) (Z : Fin m → Row) (σ : Fin m → Fin m)
    (hbij : Function.Bijective σ) :
    ∀ P : Out → Bool,
      (subsampleMech hm L (fun i => Z (σ i))).prob P = (subsampleMech hm L Z).prob P := by
  intro P
  dsimp only [subsampleMech]
  rw [finDistProb_bind, finDistProb_bind]
  have hexp : ∀ (k : Nat) (F : (Fin k → Fin m) → ℚ),
      (iidFinVecDist m hm k).expect (fun idx => F (fun a => σ (idx a))) =
      (iidFinVecDist m hm k).expect F := fun k => by
    induction k with
    | zero =>
        intro F
        dsimp only [iidFinVecDist, FinDist.expect, FinDist.pure]
        simp only [ratSum_cons, ratSum_nil, add_zero, one_mul]
        congr 1; funext a; exact Fin.elim0 a
    | succ k ih =>
        intro F
        rw [iidFinVecDist_succ_expect, iidFinVecDist_succ_expect]
        congr 1
        have h1 : ratSum (List.finRange m) (fun i => (iidFinVecDist m hm k).expect
              (fun v => F (fun a => σ (consFin i v a)))) =
            ratSum (List.finRange m) (fun i => (iidFinVecDist m hm k).expect
              (fun v => F (consFin (σ i) (fun a => σ (v a))))) := by
          refine ratSum_congr fun i _ => congrArg (iidFinVecDist m hm k).expect ?_
          funext v; congr 1; funext a; cases a using Fin.cases <;> rfl
        rw [h1]
        have h2 : ratSum (List.finRange m) (fun i => (iidFinVecDist m hm k).expect
              (fun v => F (consFin (σ i) (fun a => σ (v a))))) =
            ratSum (List.finRange m) (fun i => (iidFinVecDist m hm k).expect
              (fun v => F (consFin (σ i) v))) :=
          ratSum_congr fun i _ => ih (fun v => F (consFin (σ i) v))
        rw [h2]
        exact ratSum_finRange_bijective σ hbij (fun i => (iidFinVecDist m hm k).expect
          (fun v => F (consFin i v)))
  exact hexp n (fun idx => (L (fun a => Z (idx a))).prob P)

private def hitCount {n m : Nat} (i : Fin m) (idx : Fin n → Fin m) : Nat :=
  ((List.finRange n).filter fun a => idx a == i).length

private theorem hitCount_consFin {n m : Nat} (i j : Fin m) (v : Fin n → Fin m) :
    hitCount i (consFin j v) = hitCount i v + (if j = i then 1 else 0) := by
  dsimp only [hitCount]
  rw [finRange_succ_list n, List.filter_cons]
  have hmap : ∀ l : List (Fin n),
      (l.map Fin.succ).filter (fun a => consFin j v a == i) =
      (l.filter fun a => v a == i).map Fin.succ := fun l => by
    induction l with
    | nil => rfl
    | cons a rest ih =>
        dsimp only [List.map, List.filter]
        have heq : (consFin j v a.succ == i) = (v a == i) := rfl
        rw [heq]
        cases h : v a == i <;> simp [h, ih]
  rw [hmap (List.finRange n)]
  by_cases hji : j = i
  · subst hji; simp [consFin, add_comm]
  · have hbf : (consFin j v 0 == i) = false := beq_false_of_ne hji
    simp [hbf, hji]

private theorem iidFinVecDist_hitGe1_le (m : Nat) (hm : 1 ≤ m) (i : Fin m) :
    ∀ n : Nat,
      (iidFinVecDist m hm n).prob (fun idx => decide (1 ≤ hitCount i idx)) ≤ (n : ℚ) / (m : ℚ)
  | 0 => by
      dsimp only [FinDist.prob, iidFinVecDist, FinDist.expect, FinDist.pure, hitCount]
      simp [List.finRange_zero]
  | n + 1 => by
      dsimp only [FinDist.prob]
      rw [iidFinVecDist_succ_expect]
      have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
      have ih := iidFinVecDist_hitGe1_le m hm i n
      have hcon : ratSum (List.finRange m) (fun j => (iidFinVecDist m hm n).expect (fun v =>
            if decide (1 ≤ hitCount i (consFin j v)) then (1 : ℚ) else 0)) ≤
          (n + 1 : ℚ) := by
        have hpt : ∀ j : Fin m, (iidFinVecDist m hm n).expect (fun v =>
              if decide (1 ≤ hitCount i (consFin j v)) then (1 : ℚ) else 0) ≤
            (if j = i then 1 else (n : ℚ) / (m : ℚ)) := fun j => by
          by_cases hji : j = i
          · subst hji; simp only [↓reduceIte]
            exact (finDistProb_bounds (iidFinVecDist m hm n) _).2
          · simp only [hji, ↓reduceIte]
            have hdec : (fun (v : Fin n → Fin m) => decide (1 ≤ hitCount i (consFin j v))) =
                fun (v : Fin n → Fin m) => decide (1 ≤ hitCount i v) := by
              funext v; rw [hitCount_consFin]; simp [hji]
            change (iidFinVecDist m hm n).prob (fun v => decide (1 ≤ hitCount i (consFin j v))) ≤ _
            rw [hdec]
            exact ih
        have hle := ratSum_le_ratSum (l := List.finRange m) fun j _ => hpt j
        have hsum_ite : ratSum (List.finRange m) (fun j =>
              if j = i then (1 : ℚ) else (n : ℚ) / (m : ℚ)) =
            1 + ((m - 1 : Nat) : ℚ) * ((n : ℚ) / (m : ℚ)) := by
          have h1 : ∀ j : Fin m, (if j = i then (1 : ℚ) else (n : ℚ) / (m : ℚ)) =
              (n : ℚ) / (m : ℚ) + (if j = i then 1 - (n : ℚ) / (m : ℚ) else 0) := fun j => by
            split <;> ring
          rw [ratSum_congr fun j _ => h1 j, ratSum_add, ratSum_const, List.length_finRange,
            ratSum_finRange_ite_eq i (1 - (n : ℚ) / (m : ℚ))]
          have hm1 : ((m - 1 : Nat) : ℚ) = (m : ℚ) - 1 := by
            cases m with
            | zero => omega
            | succ m' => simp
          rw [hm1]; field_simp [ne_of_gt hm_pos]; ring
        have hm1_le : ((m - 1 : Nat) : ℚ) ≤ (m : ℚ) := by exact_mod_cast Nat.sub_le m 1
        have hn0 : 0 ≤ (n : ℚ) / (m : ℚ) := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hm1_le hn0,
          show ((m : ℚ) * ((n : ℚ) / (m : ℚ))) = (n : ℚ) by field_simp [ne_of_gt hm_pos]]
      calc (1 / (m : ℚ)) * ratSum (List.finRange m) _ ≤ (1 / (m : ℚ)) * (n + 1 : ℚ) := by
            gcongr
        _ = ((n + 1 : Nat) : ℚ) / (m : ℚ) := by push_cast; ring

private theorem iidFinVecDist_hitGe2_le (m : Nat) (hm : 1 ≤ m) (i : Fin m) :
    ∀ n : Nat,
      (iidFinVecDist m hm n).prob (fun idx => decide (2 ≤ hitCount i idx)) ≤
        ((n * n : Nat) : ℚ) / ((m * m : Nat) : ℚ)
  | 0 => by
      dsimp only [FinDist.prob, iidFinVecDist, FinDist.expect, FinDist.pure, hitCount]
      simp [List.finRange_zero]
  | n + 1 => by
      dsimp only [FinDist.prob]
      rw [iidFinVecDist_succ_expect]
      have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
      have ih := iidFinVecDist_hitGe2_le m hm i n
      have h1 := iidFinVecDist_hitGe1_le m hm i n
      have hpt : ∀ j : Fin m, (iidFinVecDist m hm n).expect (fun v =>
            if decide (2 ≤ hitCount i (consFin j v)) then (1 : ℚ) else 0) ≤
          (if j = i then (n : ℚ) / (m : ℚ) else ((n * n : Nat) : ℚ) / ((m * m : Nat) : ℚ)) :=
        fun j => by
          by_cases hji : j = i
          · simp only [hji, ↓reduceIte]
            have hdec : (fun (v : Fin n → Fin m) => decide (2 ≤ hitCount i (consFin i v))) =
                fun (v : Fin n → Fin m) => decide (1 ≤ hitCount i v) := by
              funext v; rw [hitCount_consFin]; simp
            change (iidFinVecDist m hm n).prob (fun v => decide (2 ≤ hitCount i (consFin i v))) ≤ _
            rw [hdec]
            exact h1
          · simp only [hji, ↓reduceIte]
            have hdec : (fun (v : Fin n → Fin m) => decide (2 ≤ hitCount i (consFin j v))) =
                fun (v : Fin n → Fin m) => decide (2 ≤ hitCount i v) := by
              funext v; rw [hitCount_consFin]; simp [hji]
            change (iidFinVecDist m hm n).prob (fun v => decide (2 ≤ hitCount i (consFin j v))) ≤ _
            rw [hdec]
            exact ih
      have hle := ratSum_le_ratSum (l := List.finRange m) fun j _ => hpt j
      have hsum_ite : ratSum (List.finRange m) (fun j =>
            if j = i then (n : ℚ) / (m : ℚ) else ((n * n : Nat) : ℚ) / ((m * m : Nat) : ℚ)) ≤
          (n : ℚ) / (m : ℚ) + (m : ℚ) * (((n * n : Nat) : ℚ) / ((m * m : Nat) : ℚ)) := by
        have hsp : ∀ j : Fin m, (if j = i then (n : ℚ) / (m : ℚ) else
              ((n * n : Nat) : ℚ) / ((m * m : Nat) : ℚ)) ≤
            ((n * n : Nat) : ℚ) / ((m * m : Nat) : ℚ) +
              (if j = i then (n : ℚ) / (m : ℚ) else 0) := fun j => by
          split <;> linarith [show (0 : ℚ) ≤ ((n * n : Nat) : ℚ) / ((m * m : Nat) : ℚ) by positivity,
            show (0 : ℚ) ≤ (n : ℚ) / (m : ℚ) by positivity]
        calc ratSum _ _ ≤ ratSum (List.finRange m) (fun j =>
              ((n * n : Nat) : ℚ) / ((m * m : Nat) : ℚ) +
                (if j = i then (n : ℚ) / (m : ℚ) else 0)) := ratSum_le_ratSum fun j _ => hsp j
          _ = (m : ℚ) * (((n * n : Nat) : ℚ) / ((m * m : Nat) : ℚ)) +
              ratSum (List.finRange m) (fun j => if j = i then (n : ℚ) / (m : ℚ) else 0) := by
              rw [ratSum_add, ratSum_const, List.length_finRange]
          _ = (n : ℚ) / (m : ℚ) + (m : ℚ) * (((n * n : Nat) : ℚ) / ((m * m : Nat) : ℚ)) := by
              rw [ratSum_finRange_ite_eq i ((n : ℚ) / (m : ℚ))]; ring
      have htot : (1 / (m : ℚ)) * ((n : ℚ) / (m : ℚ) +
            (m : ℚ) * (((n * n : Nat) : ℚ) / ((m * m : Nat) : ℚ))) ≤
          (((n + 1) * (n + 1) : Nat) : ℚ) / ((m * m : Nat) : ℚ) := by
        push_cast
        have hmne : (m : ℚ) ≠ 0 := ne_of_gt hm_pos
        have hnn : 0 ≤ (n : ℚ) := Nat.cast_nonneg n
        have hm2_pos : 0 < (m : ℚ) * (m : ℚ) := mul_pos hm_pos hm_pos
        rw [show (1 / (m : ℚ)) * ((n : ℚ) / (m : ℚ) + (m : ℚ) * ((n : ℚ) * (n : ℚ) / ((m : ℚ) * (m : ℚ)))) =
            ((n : ℚ) + (n : ℚ) * (n : ℚ)) / ((m : ℚ) * (m : ℚ)) by field_simp [hmne]]
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hm2_pos)
      calc (1 / (m : ℚ)) * ratSum _ _ ≤ (1 / (m : ℚ)) * ((n : ℚ) / (m : ℚ) +
            (m : ℚ) * (((n * n : Nat) : ℚ) / ((m * m : Nat) : ℚ))) := by
            gcongr; exact le_trans hle hsum_ite
        _ ≤ (((n + 1) * (n + 1) : Nat) : ℚ) / ((m * m : Nat) : ℚ) := htot

/-- **Privacy Amplification by Subsampling (`privacy_amplification_by_subsampling`):**
Subsampling `n` i.i.d. rows from an `m`-row dataset (`2 ≤ m`) amplifies any `(E, δ)`-DP mechanism
(`0 ≤ E, 0 ≤ δ`) to `((1 + n * E / (m - 1)), (n / (m - 1)) * δ + n^2 / m^2)`-DP. -/
theorem privacy_amplification_by_subsampling {m n : Nat} (hm : 2 ≤ m) {Row Out : Type}
    (L : (Fin n → Row) → FinDist Out) {E δ : ℚ}
    (hdp : IsDatasetDP L E δ) (hE : 0 ≤ E) (hδ : 0 ≤ δ) :
    IsDatasetDP (subsampleMech (by omega : 1 ≤ m) L)
      (1 + (n : ℚ) * E / ((m - 1 : Nat) : ℚ))
      ((n : ℚ) / ((m - 1 : Nat) : ℚ) * δ + ((n * n : Nat) : ℚ) / ((m * m : Nat) : ℚ)) := by
  have hm1_pos : (0 : ℚ) < ((m - 1 : Nat) : ℚ) := by exact_mod_cast (by omega : 1 ≤ m - 1)
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 1 ≤ m)
  intro i Z Z' hadj P
  let e0 : (k : Nat) → (Fin k → Fin m) → ℚ := fun k idx =>
    if hitCount i idx = 0 then 1 else 0
  let e1 : (k : Nat) → (Fin k → Fin m) → ℚ := fun k idx =>
    if hitCount i idx = 1 then 1 else 0
  let e2 : (k : Nat) → (Fin k → Fin m) → ℚ := fun k idx =>
    if 2 ≤ hitCount i idx then 1 else 0
  have hpart : ∀ (k : Nat) (idx : Fin k → Fin m),
      e0 k idx + e1 k idx + e2 k idx = 1 := fun k idx => by
    dsimp only [e0, e1, e2]
    rcases Nat.lt_trichotomy (hitCount i idx) 1 with h0 | h1 | hgt
    · have hc0 : hitCount i idx = 0 := by omega
      simp [hc0]
    · simp [h1]
    · have hc2 : 2 ≤ hitCount i idx := by omega
      have h0 : hitCount i idx ≠ 0 := by omega
      have h1' : hitCount i idx ≠ 1 := by omega
      simp [h0, h1', hc2]
  have he1_le : ∀ (k : Nat) (M : (Fin k → Row) → FinDist Out),
      IsDatasetDP M E δ →
      ((m - 1 : Nat) : ℚ) * (iidFinVecDist m (by omega) k).expect
        (fun idx => e1 k idx * (M (fun a => Z (idx a))).prob P) ≤
      (k : ℚ) * E * (iidFinVecDist m (by omega) k).expect
        (fun idx => e0 k idx * (M (fun a => Z' (idx a))).prob P) + (k : ℚ) * δ := by
    intro k
    induction k with
    | zero =>
        intro M _
        dsimp only [iidFinVecDist, FinDist.expect, FinDist.pure, e1, hitCount]
        simp [List.finRange_zero]
    | succ k ih =>
        intro M hM
        rw [iidFinVecDist_succ_expect, iidFinVecDist_succ_expect]
        have hmne : (m : ℚ) ≠ 0 := ne_of_gt hm_pos
        have hm1_eq : ((m - 1 : Nat) : ℚ) = (m : ℚ) - 1 := by
          cases m with
          | zero => omega
          | succ m' => simp
        have hLHS_split : ratSum (List.finRange m) (fun j => (iidFinVecDist m (by omega) k).expect
              (fun v => e1 (k + 1) (consFin j v) * (M (fun a => Z (consFin j v a))).prob P)) =
            (iidFinVecDist m (by omega) k).expect
              (fun v => e0 k v * (M (consFin (Z i) (fun a => Z (v a)))).prob P) +
            ratSum (List.finRange m) (fun j => if j = i then 0 else
              (iidFinVecDist m (by omega) k).expect
                (fun v => e1 k v * (M (consFin (Z j) (fun a => Z (v a)))).prob P)) := by
          have hitem : ∀ j : Fin m, (iidFinVecDist m (by omega) k).expect
                (fun v => e1 (k + 1) (consFin j v) * (M (fun a => Z (consFin j v a))).prob P) =
              (if j = i then (iidFinVecDist m (by omega) k).expect
                (fun v => e0 k v * (M (consFin (Z i) (fun a => Z (v a)))).prob P) else 0) +
              (if j = i then 0 else (iidFinVecDist m (by omega) k).expect
                (fun v => e1 k v * (M (consFin (Z j) (fun a => Z (v a)))).prob P)) := fun j => by
            have hzc : ∀ v : Fin k → Fin m,
                (fun a => Z (consFin j v a)) = consFin (Z j) (fun a => Z (v a)) := fun v =>
              funext fun a => by cases a using Fin.cases <;> rfl
            by_cases hji : j = i
            · subst hji; simp only [↓reduceIte, add_zero]
              congr 1; funext v; rw [hzc v]
              dsimp only [e1, e0]
              rw [hitCount_consFin]; simp
            · simp only [hji, ↓reduceIte, zero_add]
              congr 1; funext v; rw [hzc v]
              dsimp only [e1]
              rw [hitCount_consFin]; simp [hji]
          rw [ratSum_congr fun j _ => hitem j, ratSum_add,
            ratSum_finRange_ite_eq i ((iidFinVecDist m (by omega) k).expect
              (fun v => e0 k v * (M (consFin (Z i) (fun a => Z (v a)))).prob P))]
        have hRHS_e0 : ratSum (List.finRange m) (fun j => (iidFinVecDist m (by omega) k).expect
              (fun v => e0 (k + 1) (consFin j v) * (M (fun a => Z' (consFin j v a))).prob P)) =
            ratSum (List.finRange m) (fun j => if j = i then 0 else
              (iidFinVecDist m (by omega) k).expect
                (fun v => e0 k v * (M (consFin (Z' j) (fun a => Z' (v a)))).prob P)) := by
          refine ratSum_congr fun j _ => ?_
          have hzc : ∀ v : Fin k → Fin m,
              (fun a => Z' (consFin j v a)) = consFin (Z' j) (fun a => Z' (v a)) := fun v =>
            funext fun a => by cases a using Fin.cases <;> rfl
          by_cases hji : j = i
          · subst hji; simp only [↓reduceIte]
            calc (iidFinVecDist m (by omega) k).expect (fun v =>
                  e0 (k + 1) (consFin j v) * _) =
                (iidFinVecDist m (by omega) k).expect (fun _ => (0 : ℚ)) := by
                  congr 1; funext v; dsimp only [e0]; rw [hitCount_consFin]; simp
              _ = 0 := (iidFinVecDist m (by omega) k).expect_const 0
          · simp only [hji, ↓reduceIte]
            congr 1; funext v; rw [hzc v]; dsimp only [e0]; rw [hitCount_consFin]; simp [hji]
        have hi_bd : ((m - 1 : Nat) : ℚ) * (iidFinVecDist m (by omega) k).expect
              (fun v => e0 k v * (M (consFin (Z i) (fun a => Z (v a)))).prob P) ≤
            E * ratSum (List.finRange m) (fun j => if j = i then 0 else
              (iidFinVecDist m (by omega) k).expect
                (fun v => e0 k v * (M (consFin (Z' j) (fun a => Z' (v a)))).prob P)) +
            ((m - 1 : Nat) : ℚ) * δ := by
          have hsum_dp : ratSum (List.finRange m) (fun j => if j = i then 0 else
                (iidFinVecDist m (by omega) k).expect
                  (fun v => e0 k v * (M (consFin (Z i) (fun a => Z (v a)))).prob P)) ≤
              ratSum (List.finRange m) (fun j => if j = i then 0 else
                (E * (iidFinVecDist m (by omega) k).expect
                  (fun v => e0 k v * (M (consFin (Z' j) (fun a => Z' (v a)))).prob P) + δ)) := by
            refine ratSum_le_ratSum fun j _ => ?_
            by_cases hji : j = i
            · simp [hji]
            · simp only [hji, ↓reduceIte]
              have hexp_dp : (iidFinVecDist m (by omega) k).expect
                    (fun v => e0 k v * (M (consFin (Z i) (fun a => Z (v a)))).prob P) ≤
                  E * (iidFinVecDist m (by omega) k).expect
                    (fun v => e0 k v * (M (consFin (Z' j) (fun a => Z' (v a)))).prob P) + δ := by
                have hpt : ∀ v : Fin k → Fin m,
                    e0 k v * (M (consFin (Z i) (fun a => Z (v a)))).prob P ≤
                    E * (e0 k v * (M (consFin (Z' j) (fun a => Z' (v a)))).prob P) + δ := fun v => by
                  dsimp only [e0]
                  by_cases hv : hitCount i v = 0
                  · simp only [hv, ↓reduceIte, one_mul]
                    have hz_eq : (fun a => Z (v a)) = (fun a => Z' (v a)) := funext fun a => by
                      apply hadj
                      intro hvi
                      have hm : a ∈ (List.finRange k).filter fun a => v a == i :=
                        List.mem_filter.mpr ⟨List.mem_finRange a, beq_iff_eq.mpr hvi⟩
                      have hpos := List.length_pos_of_mem hm
                      dsimp only [hitCount] at hv; omega
                    rw [hz_eq]
                    exact hM 0 (consFin (Z i) (fun a => Z' (v a)))
                      (consFin (Z' j) (fun a => Z' (v a)))
                      (fun r hr => by
                        cases r using Fin.cases with
                        | zero => exact absurd rfl hr
                        | succ r' => rfl) P
                  · simp only [hv, ↓reduceIte, zero_mul, mul_zero, zero_add]; exact hδ
                calc (iidFinVecDist m (by omega) k).expect _ ≤
                      (iidFinVecDist m (by omega) k).expect (fun v =>
                        E * (e0 k v * (M (consFin (Z' j) (fun a => Z' (v a)))).prob P) + δ) :=
                      (iidFinVecDist m (by omega) k).expect_le_expect fun p _ => hpt p.1
                  _ = _ := by
                      rw [(iidFinVecDist m (by omega) k).expect_add,
                        (iidFinVecDist m (by omega) k).expect_smul,
                        (iidFinVecDist m (by omega) k).expect_const]
              exact hexp_dp
          have hcnt : ratSum (List.finRange m) (fun j => if j = i then (0 : ℚ) else 1) =
              ((m - 1 : Nat) : ℚ) := by
            have h1 : ∀ j : Fin m, (if j = i then (0 : ℚ) else 1) = 1 - (if j = i then 1 else 0) :=
              fun j => by split <;> ring
            rw [ratSum_congr fun j _ => h1 j, ratSum_sub, ratSum_const, List.length_finRange,
              ratSum_finRange_ite_eq i 1, mul_one, ← hm1_eq]
          have hL_eq : ratSum (List.finRange m) (fun j => if j = i then 0 else
                (iidFinVecDist m (by omega) k).expect
                  (fun v => e0 k v * (M (consFin (Z i) (fun a => Z (v a)))).prob P)) =
              ((m - 1 : Nat) : ℚ) * (iidFinVecDist m (by omega) k).expect
                (fun v => e0 k v * (M (consFin (Z i) (fun a => Z (v a)))).prob P) := by
            have hsc : ∀ j : Fin m, (if j = i then (0 : ℚ) else
                  (iidFinVecDist m (by omega) k).expect
                    (fun v => e0 k v * (M (consFin (Z i) (fun a => Z (v a)))).prob P)) =
                (if j = i then (0 : ℚ) else 1) *
                  (iidFinVecDist m (by omega) k).expect
                    (fun v => e0 k v * (M (consFin (Z i) (fun a => Z (v a)))).prob P) :=
              fun j => by split <;> ring
            rw [ratSum_congr fun j _ => hsc j, ← ratSum_mul_right, hcnt]
          have hR_eq : ratSum (List.finRange m) (fun j => if j = i then 0 else
                (E * (iidFinVecDist m (by omega) k).expect
                  (fun v => e0 k v * (M (consFin (Z' j) (fun a => Z' (v a)))).prob P) + δ)) =
              E * ratSum (List.finRange m) (fun j => if j = i then 0 else
                (iidFinVecDist m (by omega) k).expect
                  (fun v => e0 k v * (M (consFin (Z' j) (fun a => Z' (v a)))).prob P)) +
              ((m - 1 : Nat) : ℚ) * δ := by
            have hsp : ∀ j : Fin m, (if j = i then (0 : ℚ) else
                  (E * (iidFinVecDist m (by omega) k).expect
                    (fun v => e0 k v * (M (consFin (Z' j) (fun a => Z' (v a)))).prob P) + δ)) =
                E * (if j = i then (0 : ℚ) else
                  (iidFinVecDist m (by omega) k).expect
                    (fun v => e0 k v * (M (consFin (Z' j) (fun a => Z' (v a)))).prob P)) +
                (if j = i then (0 : ℚ) else 1) * δ := fun j => by split <;> ring
            rw [ratSum_congr fun j _ => hsp j, ratSum_add, ← ratSum_mul_left, ← ratSum_mul_right, hcnt]
          rw [← hL_eq, ← hR_eq]; exact hsum_dp
        have htail_bd : ((m - 1 : Nat) : ℚ) * ratSum (List.finRange m) (fun j => if j = i then 0 else
              (iidFinVecDist m (by omega) k).expect
                (fun v => e1 k v * (M (consFin (Z j) (fun a => Z (v a)))).prob P)) ≤
            (k : ℚ) * E * ratSum (List.finRange m) (fun j => if j = i then 0 else
              (iidFinVecDist m (by omega) k).expect
                (fun v => e0 k v * (M (consFin (Z' j) (fun a => Z' (v a)))).prob P)) +
            (m : ℚ) * ((k : ℚ) * δ) := by
          have hpt : ∀ j : Fin m,
              ((m - 1 : Nat) : ℚ) * (if j = i then 0 else
                (iidFinVecDist m (by omega) k).expect
                  (fun v => e1 k v * (M (consFin (Z j) (fun a => Z (v a)))).prob P)) ≤
              (k : ℚ) * E * (if j = i then 0 else
                (iidFinVecDist m (by omega) k).expect
                  (fun v => e0 k v * (M (consFin (Z' j) (fun a => Z' (v a)))).prob P)) +
              (k : ℚ) * δ := fun j => by
            by_cases hji : j = i
            · simp only [hji, ↓reduceIte, mul_zero, zero_add]; positivity
            · simp only [hji, ↓reduceIte]
              have hZ_eq : Z j = Z' j := hadj j hji
              let Mj : (Fin k → Row) → FinDist Out := fun w => M (consFin (Z j) w)
              have hMj : IsDatasetDP Mj E δ := fun a w w' haw =>
                hM a.succ (consFin (Z j) w) (consFin (Z j) w') fun r hr => by
                  cases r using Fin.cases with
                  | zero => rfl
                  | succ r' => exact haw r' fun h => hr (congrArg Fin.succ h)
              have hij := ih Mj hMj
              simpa [Mj, hZ_eq] using hij
          have hs := ratSum_le_ratSum (l := List.finRange m) fun j _ => hpt j
          rw [← ratSum_mul_left, ratSum_add, ← ratSum_mul_left, ratSum_const, List.length_finRange] at hs
          exact hs
        rw [hLHS_split, hRHS_e0]
        have hm1_div : ((m - 1 : Nat) : ℚ) / (m : ℚ) ≤ 1 := by
          rw [hm1_eq, div_le_one hm_pos]; linarith
        have h1m : 0 ≤ (1 / (m : ℚ)) := by positivity
        calc ((m - 1 : Nat) : ℚ) * ((1 / (m : ℚ)) * ((iidFinVecDist m (by omega) k).expect
                (fun v => e0 k v * (M (consFin (Z i) (fun a => Z (v a)))).prob P) +
              ratSum (List.finRange m) (fun j => if j = i then 0 else
                (iidFinVecDist m (by omega) k).expect
                  (fun v => e1 k v * (M (consFin (Z j) (fun a => Z (v a)))).prob P))))
            = (1 / (m : ℚ)) * (
                ((m - 1 : Nat) : ℚ) * (iidFinVecDist m (by omega) k).expect
                  (fun v => e0 k v * (M (consFin (Z i) (fun a => Z (v a)))).prob P) +
                ((m - 1 : Nat) : ℚ) * ratSum (List.finRange m) (fun j => if j = i then 0 else
                  (iidFinVecDist m (by omega) k).expect
                    (fun v => e1 k v * (M (consFin (Z j) (fun a => Z (v a)))).prob P))) := by ring
          _ ≤ (1 / (m : ℚ)) * (
                (E * ratSum (List.finRange m) (fun j => if j = i then 0 else
                  (iidFinVecDist m (by omega) k).expect
                    (fun v => e0 k v * (M (consFin (Z' j) (fun a => Z' (v a)))).prob P)) +
                  ((m - 1 : Nat) : ℚ) * δ) +
                ((k : ℚ) * E * ratSum (List.finRange m) (fun j => if j = i then 0 else
                  (iidFinVecDist m (by omega) k).expect
                    (fun v => e0 k v * (M (consFin (Z' j) (fun a => Z' (v a)))).prob P)) +
                  (m : ℚ) * ((k : ℚ) * δ))) := by gcongr
          _ = ((k + 1 : Nat) : ℚ) * E * ((1 / (m : ℚ)) * ratSum (List.finRange m) (fun j =>
                if j = i then 0 else (iidFinVecDist m (by omega) k).expect
                  (fun v => e0 k v * (M (consFin (Z' j) (fun a => Z' (v a)))).prob P))) +
              (((m - 1 : Nat) : ℚ) / (m : ℚ) + (k : ℚ)) * δ := by push_cast; field_simp [hmne]; ring
          _ ≤ ((k + 1 : Nat) : ℚ) * E * ((1 / (m : ℚ)) * ratSum (List.finRange m) (fun j =>
                if j = i then 0 else (iidFinVecDist m (by omega) k).expect
                  (fun v => e0 k v * (M (consFin (Z' j) (fun a => Z' (v a)))).prob P))) +
              ((k + 1 : Nat) : ℚ) * δ := by
              push_cast
              have hle : (((m - 1 : Nat) : ℚ) / (m : ℚ) + (k : ℚ)) * δ ≤ (1 + (k : ℚ)) * δ :=
                mul_le_mul_of_nonneg_right (by linarith) hδ
              linarith
  dsimp only [subsampleMech]
  rw [finDistProb_bind, finDistProb_bind]
  have hZ_decomp : (iidFinVecDist m (by omega) n).expect (fun idx => (L (fun a => Z (idx a))).prob P) =
      (iidFinVecDist m (by omega) n).expect (fun idx => e0 n idx * (L (fun a => Z (idx a))).prob P) +
      (iidFinVecDist m (by omega) n).expect (fun idx => e1 n idx * (L (fun a => Z (idx a))).prob P) +
      (iidFinVecDist m (by omega) n).expect (fun idx => e2 n idx * (L (fun a => Z (idx a))).prob P) := by
    rw [← (iidFinVecDist m (by omega) n).expect_add, ← (iidFinVecDist m (by omega) n).expect_add]
    congr 1; funext idx
    calc (L (fun a => Z (idx a))).prob P = 1 * (L (fun a => Z (idx a))).prob P := (one_mul _).symm
      _ = (e0 n idx + e1 n idx + e2 n idx) * (L (fun a => Z (idx a))).prob P := by rw [hpart]
      _ = _ := by ring
  have he0_eq : (iidFinVecDist m (by omega) n).expect
        (fun idx => e0 n idx * (L (fun a => Z (idx a))).prob P) =
      (iidFinVecDist m (by omega) n).expect
        (fun idx => e0 n idx * (L (fun a => Z' (idx a))).prob P) := by
    congr 1; funext idx
    dsimp only [e0]
    by_cases hv : hitCount i idx = 0
    · simp only [hv, ↓reduceIte, one_mul]
      have hz_eq : (fun a => Z (idx a)) = (fun a => Z' (idx a)) := funext fun a => by
        apply hadj; intro hvi
        have hm' : a ∈ (List.finRange n).filter fun a => idx a == i :=
          List.mem_filter.mpr ⟨List.mem_finRange a, beq_iff_eq.mpr hvi⟩
        have hpos := List.length_pos_of_mem hm'
        dsimp only [hitCount] at hv; omega
      rw [hz_eq]
    · simp [hv]
  have he0_le : (iidFinVecDist m (by omega) n).expect
        (fun idx => e0 n idx * (L (fun a => Z' (idx a))).prob P) ≤
      (iidFinVecDist m (by omega) n).expect (fun idx => (L (fun a => Z' (idx a))).prob P) := by
    refine (iidFinVecDist m (by omega) n).expect_le_expect fun p _ => ?_
    dsimp only [e0]
    have hb := (finDistProb_bounds (L (fun a => Z' (p.1 a))) P).1
    split <;> linarith
  have he1_fin : (iidFinVecDist m (by omega) n).expect
        (fun idx => e1 n idx * (L (fun a => Z (idx a))).prob P) ≤
      ((n : ℚ) * E / ((m - 1 : Nat) : ℚ)) * (iidFinVecDist m (by omega) n).expect
        (fun idx => (L (fun a => Z' (idx a))).prob P) +
      ((n : ℚ) / ((m - 1 : Nat) : ℚ)) * δ := by
    have hraw := he1_le n L hdp
    have hdiv := (le_div_iff₀' hm1_pos).mpr (by
      calc ((m - 1 : Nat) : ℚ) * _ ≤ (n : ℚ) * E * (iidFinVecDist m (by omega) n).expect
              (fun idx => e0 n idx * (L (fun a => Z' (idx a))).prob P) + (n : ℚ) * δ := hraw
        _ ≤ (n : ℚ) * E * (iidFinVecDist m (by omega) n).expect
              (fun idx => (L (fun a => Z' (idx a))).prob P) + (n : ℚ) * δ := by
            have hnE : 0 ≤ (n : ℚ) * E := mul_nonneg (Nat.cast_nonneg n) hE
            gcongr)
    calc _ ≤ _ := hdiv
      _ = ((n : ℚ) * E / ((m - 1 : Nat) : ℚ)) * (iidFinVecDist m (by omega) n).expect
            (fun idx => (L (fun a => Z' (idx a))).prob P) +
          ((n : ℚ) / ((m - 1 : Nat) : ℚ)) * δ := by ring
  have he2_fin : (iidFinVecDist m (by omega) n).expect
        (fun idx => e2 n idx * (L (fun a => Z (idx a))).prob P) ≤
      ((n * n : Nat) : ℚ) / ((m * m : Nat) : ℚ) := by
    have h1 : (iidFinVecDist m (by omega) n).expect
          (fun idx => e2 n idx * (L (fun a => Z (idx a))).prob P) ≤
        (iidFinVecDist m (by omega) n).prob (fun idx => decide (2 ≤ hitCount i idx)) := by
      dsimp only [FinDist.prob]
      refine (iidFinVecDist m (by omega) n).expect_le_expect fun p _ => ?_
      dsimp only [e2]
      have hb := (finDistProb_bounds (L (fun a => Z (p.1 a))) P).2
      dsimp only [FinDist.prob] at hb
      by_cases h2 : 2 ≤ hitCount i p.1
      · simp [h2, hb]
      · simp [h2]
    exact le_trans h1 (iidFinVecDist_hitGe2_le m (by omega) i n)
  rw [hZ_decomp, he0_eq]
  linarith

/-- Membership of `u` inside the closed interval `[min z, max z]` over `z : Fin m → Fin K`. -/
def inInterval {m K : Nat} (z : Fin m → Fin K) (u : Fin K) : Bool :=
  (List.finRange m).any (fun i => decide (z i ≤ u)) &&
  (List.finRange m).any (fun i => decide (u ≤ z i))

private def inBucket {m K : Nat} (hm : 2 ≤ m) (z : Fin m → Fin K)
    (j : Fin (m - 1)) (u : Fin K) : Bool :=
  if j.val = 0 then decide (z ⟨0, by omega⟩ ≤ u && u ≤ z ⟨1, by omega⟩)
  else decide (z ⟨j.val, by omega⟩ < u && u ≤ z ⟨j.val + 1, by omega⟩)

/-- **`ALMM '19` Interior-Point DP Lower Bound (`interior_point_dp_impossibility`):**
No `(E, δ)`-DP mechanism `M : (Fin m → Fin K) → FinDist (Fin K)` (`m ≥ 2`, `1 ≤ E`,
`16 * E * m * δ ≤ 1`) can output `u ∈ [min z, max z]` with probability `≥ 7 / 8` when
`K ≥ hyperRamsey m (m - 1) (m + 2 * (ratCeil (2 * E ^ 2 * m) + 1))`. -/
theorem interior_point_dp_impossibility {m K : Nat} (hm : 2 ≤ m) {E δ : ℚ}
    (hE : 1 ≤ E) (hδ0 : 0 ≤ δ) (hδ : 16 * E * (m : ℚ) * δ ≤ 1)
    (hK : hyperRamsey m (m - 1) (m + 2 * (ratCeil (2 * E ^ 2 * (m : ℚ)) + 1)) ≤ K)
    (M : (Fin m → Fin K) → FinDist (Fin K)) (hdp : IsDatasetDP M E δ)
    (hacc : ∀ z : Fin m → Fin K, 7 / 8 ≤ (M z).prob (inInterval z)) : False := by
  let T : Nat := ratCeil (2 * E ^ 2 * (m : ℚ)) + 1
  have h1c : 1 ≤ m - 1 := by omega
  let col : (Fin m → Fin K) → Fin (m - 1) := fun z =>
    let best := (List.finRange (m - 1)).foldl
      (fun (acc : Fin (m - 1)) (j : Fin (m - 1)) =>
        if (M z).prob (inBucket hm z acc) ≤ (M z).prob (inBucket hm z j) then j else acc)
      ⟨0, h1c⟩
    best
  obtain ⟨f, jstar, hf_mono, hjstar⟩ := hyperRamsey_fin_spec m (m - 1) (m + 2 * T) K h1c hK col
  have hbest_ge : ∀ z : Fin m → Fin K, 7 / 8 ≤ (M z).prob (inInterval z) →
      (∀ i j : Fin m, i.val < j.val → (z i).val < (z j).val) →
      7 / (8 * (m : ℚ)) ≤ (M z).prob (inBucket hm z (col z)) := by
    intro z hz hmono
    have hcov : (M z).prob (inInterval z) ≤
        ratSum (List.finRange (m - 1)) (fun j => (M z).prob (inBucket hm z j)) := by
      have hsub : ∀ u : Fin K, inInterval z u = true →
          (List.finRange (m - 1)).any (fun j => inBucket hm z j u) = true := by
        intro u hu
        dsimp only [inInterval] at hu
        rw [Bool.and_eq_true, List.any_eq_true, List.any_eq_true] at hu
        obtain ⟨⟨i1, _, hi1⟩, ⟨i2, _, hi2⟩⟩ := hu
        have hmin : (z ⟨0, by omega⟩).val ≤ u.val := by
          have := decide_eq_true_eq.mp hi1
          have h0i : (z ⟨0, by omega⟩).val ≤ (z i1).val := by
            by_cases h0 : i1.val = 0
            · rw [show i1 = ⟨0, by omega⟩ from Fin.ext h0]
            · exact Nat.le_of_lt (hmono ⟨0, by omega⟩ i1 (Nat.pos_of_ne_zero h0))
          exact le_trans h0i this
        have hmax : u.val ≤ (z ⟨m - 1, by omega⟩).val := by
          have := decide_eq_true_eq.mp hi2
          have him : (z i2).val ≤ (z ⟨m - 1, by omega⟩).val := by
            by_cases hm1 : i2.val = m - 1
            · rw [show i2 = ⟨m - 1, by omega⟩ from Fin.ext hm1]
            · have hi2_lt : i2.val < m := i2.isLt
              exact Nat.le_of_lt (hmono i2 ⟨m - 1, by omega⟩ (show i2.val < m - 1 from by omega))
          exact le_trans this him
        have hex : ∀ (k : Nat) (hk1 : 1 ≤ k) (hkle : k ≤ m - 1),
            u.val ≤ (z ⟨k, by omega⟩).val →
            ∃ j : Fin (m - 1), j.val < k ∧ inBucket hm z j u = true := by
          intro k
          induction k with
          | zero => intro h; omega
          | succ k' ih =>
              intro _ hkle huk
              cases k' with
              | zero =>
                  refine ⟨⟨0, h1c⟩, by dsimp only; omega, ?_⟩
                  simp only [inBucket, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, Fin.le_def]
                  exact ⟨hmin, huk⟩
              | succ k'' =>
                  by_cases hprev : u.val ≤ (z ⟨k'' + 1, by omega⟩).val
                  · obtain ⟨j, hjlt, hj⟩ := ih (by omega) (by omega) hprev
                    exact ⟨j, by omega, hj⟩
                  · refine ⟨⟨k'' + 1, by omega⟩, by dsimp only; omega, ?_⟩
                    have hne0 : k'' + 1 ≠ 0 := by omega
                    have hlt : (z ⟨k'' + 1, by omega⟩).val < u.val := by omega
                    simp only [inBucket, hne0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
                      Fin.lt_def, Fin.le_def]
                    exact ⟨hlt, huk⟩
        obtain ⟨j, _, hj⟩ := hex (m - 1) (by omega) (le_refl _) hmax
        exact List.any_eq_true.mpr ⟨j, List.mem_finRange j, hj⟩
      have hpt : (M z).prob (inInterval z) ≤
          (M z).prob (fun u => (List.finRange (m - 1)).any fun j => inBucket hm z j u) := by
        dsimp only [FinDist.prob]
        refine (M z).expect_le_expect fun p _ => ?_
        by_cases h1 : inInterval z p.1 = true
        · simp [h1, hsub p.1 h1]
        · simp [h1]; split <;> norm_num
      exact le_trans hpt (finDistProb_any_le (M z) (List.finRange (m - 1)) (inBucket hm z))
    have hfold : ∀ (l : List (Fin (m - 1))) (init : Fin (m - 1)),
        let res := l.foldl (fun acc j =>
          if (M z).prob (inBucket hm z acc) ≤ (M z).prob (inBucket hm z j) then j else acc) init
        (M z).prob (inBucket hm z init) ≤ (M z).prob (inBucket hm z res) ∧
        ∀ j ∈ l, (M z).prob (inBucket hm z j) ≤ (M z).prob (inBucket hm z res) := by
      intro l
      induction l with
      | nil => intro init; exact ⟨le_refl _, fun _ hx => by cases hx⟩
      | cons a rest ih =>
          intro init
          dsimp only [List.foldl]
          split_ifs with hle
          · obtain ⟨h1, h2⟩ := ih a
            refine ⟨le_trans hle h1, fun j hj => ?_⟩
            rcases List.mem_cons.mp hj with rfl | hj'
            · exact h1
            · exact h2 j hj'
          · obtain ⟨h1, h2⟩ := ih init
            refine ⟨h1, fun j hj => ?_⟩
            rcases List.mem_cons.mp hj with rfl | hj'
            · exact le_trans (le_of_lt (lt_of_not_ge hle)) h1
            · exact h2 j hj'
    have hmax := (hfold (List.finRange (m - 1)) ⟨0, h1c⟩).2
    have hsum_le : ratSum (List.finRange (m - 1)) (fun j => (M z).prob (inBucket hm z j)) ≤
        ((m - 1 : Nat) : ℚ) * (M z).prob (inBucket hm z (col z)) := by
      calc ratSum _ _ ≤ ratSum (List.finRange (m - 1)) (fun _ => (M z).prob (inBucket hm z (col z))) :=
            ratSum_le_ratSum fun j _ => hmax j (List.mem_finRange j)
        _ = ((m - 1 : Nat) : ℚ) * (M z).prob (inBucket hm z (col z)) := by
            rw [ratSum_const, List.length_finRange]
    have hm1_pos : (0 : ℚ) < ((m - 1 : Nat) : ℚ) := by exact_mod_cast h1c
    have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hdiv : 7 / (8 * ((m - 1 : Nat) : ℚ)) ≤ (M z).prob (inBucket hm z (col z)) := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hm1_le : ((m - 1 : Nat) : ℚ) ≤ (m : ℚ) := by exact_mod_cast Nat.sub_le m 1
    have hle_div : 7 / (8 * (m : ℚ)) ≤ 7 / (8 * ((m - 1 : Nat) : ℚ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    exact le_trans hle_div hdiv
  let mkTuple : Fin T → (Fin m → Fin K) := fun t i =>
    f ⟨if i.val < jstar.val then i.val
       else if i.val = jstar.val then jstar.val + 2 * t.val
       else if i.val = jstar.val + 1 then jstar.val + 2 * t.val + 1
       else i.val - 2 + 2 * T, by
      have hj : jstar.val < m - 1 := jstar.isLt
      have ht : t.val < T := t.isLt
      have hi : i.val < m := i.isLt
      split_ifs <;> omega⟩
  let S0 : Fin m → Fin K := mkTuple ⟨0, by omega⟩
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hS0_disj : ∀ (t1 t2 : Fin T) (u : Fin K), t1 ≠ t2 →
      inBucket hm (mkTuple t1) jstar u = true → inBucket hm (mkTuple t2) jstar u = false := by
    intro t1 t2 u hne hu1
    by_contra hu2
    have hu2t : inBucket hm (mkTuple t2) jstar u = true := Bool.eq_true_of_not_eq_false hu2
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with ht | ht
    · have hb1 : u.val ≤ (mkTuple t1 ⟨jstar.val + 1, by omega⟩).val := by
        dsimp only [inBucket] at hu1
        split_ifs at hu1 with hj0
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hu1
          have hj1 : (⟨1, by omega⟩ : Fin m) = ⟨jstar.val + 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [← hj1]; exact hu1.2
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hu1
          exact hu1.2
      have hlt12 : (mkTuple t1 ⟨jstar.val + 1, by omega⟩).val <
          (mkTuple t2 ⟨jstar.val, by omega⟩).val := by
        apply hf_mono
        have hj : jstar.val < m - 1 := jstar.isLt
        simp only [Fin.ext_iff, mkTuple]
        split_ifs <;> omega
      dsimp only [inBucket] at hu2t
      split_ifs at hu2t with hj0
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hu2t
        have h1 : (mkTuple t2 ⟨0, by omega⟩).val ≤ u.val := hu2t.1
        have hj0_fin : (⟨jstar.val, by omega⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext hj0
        rw [hj0_fin] at hlt12
        omega
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hu2t
        omega
    · have hb2 : u.val ≤ (mkTuple t2 ⟨jstar.val + 1, by omega⟩).val := by
        dsimp only [inBucket] at hu2t
        split_ifs at hu2t with hj0
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hu2t
          have hj1 : (⟨1, by omega⟩ : Fin m) = ⟨jstar.val + 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [← hj1]; exact hu2t.2
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hu2t
          exact hu2t.2
      have hlt21 : (mkTuple t2 ⟨jstar.val + 1, by omega⟩).val <
          (mkTuple t1 ⟨jstar.val, by omega⟩).val := by
        apply hf_mono
        have hj : jstar.val < m - 1 := jstar.isLt
        simp only [Fin.ext_iff, mkTuple]
        split_ifs <;> omega
      dsimp only [inBucket] at hu1
      split_ifs at hu1 with hj0
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hu1
        have h1 : (mkTuple t1 ⟨0, by omega⟩).val ≤ u.val := hu1.1
        have hj0_fin : (⟨jstar.val, by omega⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext hj0
        rw [hj0_fin] at hlt21
        omega
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hu1
        omega
  have hprob_each : ∀ t : Fin T,
      3 / (4 * E ^ 2 * (m : ℚ)) ≤ (M S0).prob (inBucket hm (mkTuple t) jstar) := by
    intro t
    let g : Fin m → Fin (m + 2 * T) := fun i =>
      ⟨if i.val < jstar.val then i.val
       else if i.val = jstar.val then jstar.val + 2 * t.val
       else if i.val = jstar.val + 1 then jstar.val + 2 * t.val + 1
       else i.val - 2 + 2 * T, by
        have hj := jstar.isLt; have ht := t.isLt; have hi := i.isLt
        split_ifs <;> omega⟩
    have hg_mono : ∀ a b : Fin m, a.val < b.val → (g a).val < (g b).val := fun a b hab => by
      have hj := jstar.isLt; have ht := t.isLt; have ha := a.isLt; have hb := b.isLt
      dsimp only [g]; split_ifs <;> omega
    have hcol_eq : col (mkTuple t) = jstar := hjstar g hg_mono
    have hSt_mono : ∀ a b : Fin m, a.val < b.val → (mkTuple t a).val < (mkTuple t b).val :=
      fun a b hab => hf_mono (g a) (g b) (hg_mono a b hab)
    have hSt_ge : 7 / (8 * (m : ℚ)) ≤ (M (mkTuple t)).prob (inBucket hm (mkTuple t) jstar) := by
      rw [← hcol_eq]; exact hbest_ge (mkTuple t) (hacc (mkTuple t)) hSt_mono
    let Zmid : Fin m → Fin K := fun r => if r.val = jstar.val then S0 r else mkTuple t r
    have hadj1 : RowAdjacentAt ⟨jstar.val, by omega⟩ (mkTuple t) Zmid := fun r hr => by
      have hne : r.val ≠ jstar.val := fun he => hr (Fin.ext he)
      simp [Zmid, hne]
    have hadj2 : RowAdjacentAt ⟨jstar.val + 1, by omega⟩ Zmid S0 := fun r hr => by
      have hne : r.val ≠ jstar.val + 1 := fun he => hr (Fin.ext he)
      by_cases hj : r.val = jstar.val
      · simp [Zmid, hj]
      · dsimp only [Zmid, S0, mkTuple]; simp [hj, hne]
    have hdp1 := hdp ⟨jstar.val, by omega⟩ (mkTuple t) Zmid hadj1 (inBucket hm (mkTuple t) jstar)
    have hdp2 := hdp ⟨jstar.val + 1, by omega⟩ Zmid S0 hadj2 (inBucket hm (mkTuple t) jstar)
    have hE0 : 0 ≤ E := by linarith
    have hchain : (M (mkTuple t)).prob (inBucket hm (mkTuple t) jstar) ≤
        E ^ 2 * (M S0).prob (inBucket hm (mkTuple t) jstar) + (E + 1) * δ := by
      calc (M (mkTuple t)).prob (inBucket hm (mkTuple t) jstar) ≤
            E * (M Zmid).prob (inBucket hm (mkTuple t) jstar) + δ := hdp1
        _ ≤ E * (E * (M S0).prob (inBucket hm (mkTuple t) jstar) + δ) + δ := by gcongr
        _ = _ := by ring
    have hE1 : (E + 1) * δ ≤ 1 / (8 * (m : ℚ)) := by
      have h2E : (E + 1) * δ ≤ 2 * E * δ := mul_le_mul_of_nonneg_right (by linarith) hδ0
      have hdiv : 2 * E * δ ≤ 1 / (8 * (m : ℚ)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      exact le_trans h2E hdiv
    have hE2_pos : 0 < E ^ 2 := by positivity
    rw [div_le_iff₀ (by positivity)]
    have h34 : 3 / (4 * (m : ℚ)) ≤ E ^ 2 * (M S0).prob (inBucket hm (mkTuple t) jstar) := by
      have : 7 / (8 * (m : ℚ)) - 1 / (8 * (m : ℚ)) = 3 / (4 * (m : ℚ)) := by
        field_simp [ne_of_gt hm_pos]; ring
      linarith
    have hmul : (3 / (4 * (m : ℚ))) * (4 * (m : ℚ)) = 3 := by
      field_simp [ne_of_gt hm_pos]
    calc 3 = (3 / (4 * (m : ℚ))) * (4 * (m : ℚ)) := hmul.symm
      _ ≤ (E ^ 2 * (M S0).prob (inBucket hm (mkTuple t) jstar)) * (4 * (m : ℚ)) := by
          exact mul_le_mul_of_nonneg_right h34 (by positivity)
      _ = (M S0).prob (inBucket hm (mkTuple t) jstar) * (4 * E ^ 2 * (m : ℚ)) := by ring
  have hsum_disj : ratSum (List.finRange T) (fun t => (M S0).prob (inBucket hm (mkTuple t) jstar)) ≤ 1 := by
    have hpt : ∀ u : Fin K, ratSum (List.finRange T) (fun t =>
          if inBucket hm (mkTuple t) jstar u then (1 : ℚ) else 0) ≤ 1 := fun u =>
      ratSum_disjoint_le_one (fun t => inBucket hm (mkTuple t) jstar u)
        (fun t1 t2 hne hu1 => hS0_disj t1 t2 u hne hu1) (List.finRange T) (List.nodup_finRange T)
    calc ratSum (List.finRange T) (fun t => (M S0).prob (inBucket hm (mkTuple t) jstar))
        = (M S0).expect (fun u => ratSum (List.finRange T) (fun t =>
            if inBucket hm (mkTuple t) jstar u then (1 : ℚ) else 0)) := by
          dsimp only [FinDist.prob, FinDist.expect]
          rw [ratSum_comm (List.finRange T) (M S0).weights _]
          exact ratSum_congr fun p _ => (ratSum_mul_left (List.finRange T) p.2 _).symm
      _ ≤ (M S0).expect (fun _ => (1 : ℚ)) := (M S0).expect_le_expect fun p _ => hpt p.1
      _ = 1 := (M S0).expect_const 1
  have hT_ge : (T : ℚ) * (3 / (4 * E ^ 2 * (m : ℚ))) ≤
      ratSum (List.finRange T) (fun t => (M S0).prob (inBucket hm (mkTuple t) jstar)) := by
    calc (T : ℚ) * (3 / (4 * E ^ 2 * (m : ℚ)))
        = ratSum (List.finRange T) (fun _ => 3 / (4 * E ^ 2 * (m : ℚ))) := by
          rw [ratSum_const, List.length_finRange]
      _ ≤ ratSum (List.finRange T) (fun t => (M S0).prob (inBucket hm (mkTuple t) jstar)) :=
          ratSum_le_ratSum fun t _ => hprob_each t
  have hceil := ratCeil_spec (2 * E ^ 2 * (m : ℚ)) (by positivity)
  have hT_gt : 2 * E ^ 2 * (m : ℚ) < (T : ℚ) := by
    dsimp only [T]; push_cast; linarith [hceil.1]
  have hE2m_pos : 0 < 4 * E ^ 2 * (m : ℚ) := by positivity
  have hgt1 : 1 < (T : ℚ) * (3 / (4 * E ^ 2 * (m : ℚ))) := by
    rw [← mul_div_assoc, lt_div_iff₀ hE2m_pos]
    nlinarith
  linarith

private def insertSortedFin {K : Nat} (a : Fin K) : List (Fin K) → List (Fin K)
  | [] => [a]
  | b :: bs => if a.val ≤ b.val then a :: b :: bs else b :: insertSortedFin a bs

private theorem insertSortedFin_length {K : Nat} (a : Fin K) :
    ∀ l : List (Fin K), (insertSortedFin a l).length = l.length + 1
  | [] => rfl
  | b :: bs => by
      dsimp only [insertSortedFin]
      split_ifs <;> simp [insertSortedFin_length a bs]

private theorem insertSortedFin_perm {K : Nat} (a : Fin K) :
    ∀ l : List (Fin K), (insertSortedFin a l).Perm (a :: l)
  | [] => List.Perm.refl _
  | b :: bs => by
      dsimp only [insertSortedFin]
      split_ifs
      · exact List.Perm.refl _
      · exact (List.Perm.cons b (insertSortedFin_perm a bs)).trans (List.Perm.swap a b bs)

private theorem insertSortedFin_pairwise {K : Nat} (a : Fin K) :
    ∀ {l : List (Fin K)}, l.Pairwise (fun u v : Fin K => u.val ≤ v.val) →
      (insertSortedFin a l).Pairwise (fun u v : Fin K => u.val ≤ v.val)
  | [], _ => List.pairwise_singleton _ _
  | b :: bs, hp => by
      dsimp only [insertSortedFin]
      split_ifs with hab
      · rw [List.pairwise_cons] at hp
        exact List.pairwise_cons.mpr ⟨fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hab
          · exact le_trans hab (hp.1 x hx'), List.pairwise_cons.mpr hp⟩
      · rw [List.pairwise_cons] at hp ⊢
        refine ⟨fun x hx => ?_, insertSortedFin_pairwise a hp.2⟩
        have hmem := (insertSortedFin_perm a bs).mem_iff.mp hx
        rcases List.mem_cons.mp hmem with rfl | hx'
        · omega
        · exact hp.1 x hx'

private def sortFinList {K : Nat} : List (Fin K) → List (Fin K)
  | [] => []
  | a :: l => insertSortedFin a (sortFinList l)

private theorem sortFinList_perm {K : Nat} :
    ∀ l : List (Fin K), (sortFinList l).Perm l
  | [] => List.Perm.refl _
  | a :: l => (insertSortedFin_perm a (sortFinList l)).trans (List.Perm.cons a (sortFinList_perm l))

private theorem sortFinList_pairwise {K : Nat} :
    ∀ l : List (Fin K), (sortFinList l).Pairwise (fun u v : Fin K => u.val ≤ v.val)
  | [] => List.Pairwise.nil
  | a :: l => insertSortedFin_pairwise a (sortFinList_pairwise l)

private theorem pairwise_le_perm_eq {K : Nat} :
    ∀ {l₁ l₂ : List (Fin K)},
      l₁.Pairwise (fun u v : Fin K => u.val ≤ v.val) →
      l₂.Pairwise (fun u v : Fin K => u.val ≤ v.val) →
      l₁.Perm l₂ → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, hp => absurd hp.length_eq (by simp)
  | _ :: _, [], _, _, hp => absurd hp.length_eq (by simp)
  | a :: r1, b :: r2, hp1, hp2, hperm => by
      rw [List.pairwise_cons] at hp1 hp2
      have ha_mem : a ∈ b :: r2 := hperm.subset List.mem_cons_self
      have hb_mem : b ∈ a :: r1 := hperm.symm.subset List.mem_cons_self
      have hab : a.val ≤ b.val := by
        rcases List.mem_cons.mp hb_mem with rfl | hb'
        · exact le_refl _
        · exact hp1.1 b hb'
      have hba : b.val ≤ a.val := by
        rcases List.mem_cons.mp ha_mem with rfl | ha'
        · exact le_refl _
        · exact hp2.1 a ha'
      have heq : a = b := Fin.ext (le_antisymm hab hba)
      subst heq
      congr 1
      exact pairwise_le_perm_eq hp1.2 hp2.2 hperm.cons_inv

private def finErasePos {K : Nat} (l : List (Fin K)) (p : Nat) : List (Fin K) :=
  match p, l with
  | _, [] => []
  | 0, _ :: bs => bs
  | p + 1, b :: bs => b :: finErasePos bs p

private theorem insertSortedFin_pos {K : Nat} (a : Fin K) :
    ∀ l : List (Fin K), ∃ (p : Nat) (_ : p ≤ l.length),
      finErasePos (insertSortedFin a l) p = l ∧
      ∀ (i : Nat) (hi : i < l.length + 1),
        let ins := insertSortedFin a l
        ins[i]'(by rw [insertSortedFin_length]; exact hi) =
          if hi1 : i < p then l[i]'(by omega)
          else if hi2 : i = p then a
          else l[i - 1]'(by omega)
  | [] => ⟨0, le_refl _, rfl, fun i hi => by
      cases i with
      | zero => rfl
      | succ _ => simp at hi⟩
  | b :: bs => by
      dsimp only [insertSortedFin]
      split_ifs with hab
      · refine ⟨0, Nat.zero_le _, rfl, fun i hi => ?_⟩
        cases i with
        | zero => rfl
        | succ i' => simp
      · obtain ⟨p, hple, her, hget⟩ := insertSortedFin_pos a bs
        refine ⟨p + 1, by simp [hple], by simp [finErasePos, her], fun i hi => ?_⟩
        cases i with
        | zero => simp
        | succ i' =>
            have h1 := hget i' (by simp at hi; omega)
            by_cases hip : i' < p
            · simp only [Nat.succ_lt_succ_iff, hip, ↓reduceDIte]
              simpa [hip] using h1
            · by_cases hie : i' = p
              · subst hie
                simp only [Nat.succ_lt_succ_iff, lt_self_iff_false, ↓reduceDIte]
                simpa using h1
              · have hgt : ¬ i' + 1 < p + 1 := by omega
                have hne : i' + 1 ≠ p + 1 := by omega
                simp only [hgt, hne, ↓reduceDIte]
                cases i' with
                | zero => omega
                | succ k => simpa [hip, hie] using h1

private def moveIdx (n p₁ p₂ : Nat) (hp₁ : p₁ < n) (hp₂ : p₂ < n) (r : Fin n) : Fin n :=
  ⟨if r.val = p₁ then p₂
   else if p₁ < r.val ∧ r.val ≤ p₂ then r.val - 1
   else if p₂ ≤ r.val ∧ r.val < p₁ then r.val + 1
   else r.val, by
    have hr := r.isLt
    split_ifs <;> omega⟩

private theorem moveIdx_inv (n p₁ p₂ : Nat) (hp₁ : p₁ < n) (hp₂ : p₂ < n) :
    ∀ r : Fin n, moveIdx n p₂ p₁ hp₂ hp₁ (moveIdx n p₁ p₂ hp₁ hp₂ r) = r := fun r => by
  apply Fin.ext
  dsimp only [moveIdx]
  have hr := r.isLt
  split_ifs <;> omega

private theorem moveIdx_bijective (n p₁ p₂ : Nat) (hp₁ : p₁ < n) (hp₂ : p₂ < n) :
    Function.Bijective (moveIdx n p₁ p₂ hp₁ hp₂) :=
  ⟨fun a b h => by
    have h1 := congrArg (moveIdx n p₂ p₁ hp₂ hp₁) h
    rw [moveIdx_inv n p₁ p₂ hp₁ hp₂ a, moveIdx_inv n p₁ p₂ hp₁ hp₂ b] at h1
    exact h1,
   fun y => ⟨moveIdx n p₂ p₁ hp₂ hp₁ y, moveIdx_inv n p₂ p₁ hp₂ hp₁ y⟩⟩

/-- Uniform empirical distribution over a finite dataset `D : Fin m → X × Bool` (`1 ≤ m`). -/
def unifDatasetDist {X : Type} {m : Nat} (hm : 1 ≤ m) (D : Fin m → X × Bool) :
    FinDist (X × Bool) :=
  finDistMap D (unifFinDist m hm)

/-- Empirical error rate of `h` on a finite dataset `D : Fin m → X × Bool`. -/
def datasetErr {X : Type} {m : Nat} (hm : 1 ≤ m) (D : Fin m → X × Bool) (h : X → Bool) : ℚ :=
  (unifDatasetDist hm D).prob (fun p => decide (h p.1 ≠ p.2))

/-- Count of points `xs j` (`j : Fin (K + 1)`) labeled `true` by `h`. -/
def countTrueOn {X : Type} {K : Nat} (xs : Fin (K + 1) → X) (h : X → Bool) : Nat :=
  ((List.finRange (K + 1)).filter fun j => h (xs j)).length

private theorem countTrueOn_thresh {X : Type} {H : List (X → Bool)} {K : Nat}
    (ts : ThresholdSeq X H (K + 1)) (i : Fin (K + 2)) :
    countTrueOn ts.xs (ts.hs i) = i.val := by
  dsimp only [countTrueOn]
  have heq : (List.finRange (K + 1)).filter (fun j => ts.hs i (ts.xs j)) =
      (List.finRange (K + 1)).filter (fun j => decide (j.val < i.val)) := by
    congr 1; funext j; exact ts.spec i j
  rw [heq]
  have hnd1 : ((List.finRange (K + 1)).filter (fun j : Fin (K + 1) => decide (j.val < i.val))).Nodup :=
    (List.nodup_finRange (K + 1)).filter _
  have hinj : Function.Injective (fun j : Fin i.val => (⟨j.val, by omega⟩ : Fin (K + 1))) :=
    fun a b hab => Fin.ext (congrArg (Fin.val : Fin (K + 1) → Nat) hab)
  have hnd2 : ((List.finRange i.val).map (fun j : Fin i.val =>
      (⟨j.val, by omega⟩ : Fin (K + 1)))).Nodup :=
    (List.nodup_finRange i.val).map hinj
  have hperm : ((List.finRange (K + 1)).filter (fun j : Fin (K + 1) => decide (j.val < i.val))).Perm
      ((List.finRange i.val).map (fun j : Fin i.val => (⟨j.val, by omega⟩ : Fin (K + 1)))) := by
    refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun x => ?_
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_map]
    constructor
    · intro hx; exact ⟨⟨x.val, hx⟩, Fin.ext rfl⟩
    · rintro ⟨y, rfl⟩; exact y.isLt
  simpa [List.length_map, List.length_finRange] using hperm.length_eq

private theorem insertSortedFin_get_perm_pos {K : Nat} (a : Fin K) (l : List (Fin K)) :
    ∃ (p : Nat) (_ : p ≤ l.length),
      ∀ (i : Nat) (hi : i < l.length + 1),
        let ins := insertSortedFin a l
        ins[i]'(by rw [insertSortedFin_length]; exact hi) =
          if hi1 : i < p then l[i]'(by omega)
          else if hi2 : i = p then a
          else l[i - 1]'(by omega) := by
  obtain ⟨p, hple, _, hget⟩ := insertSortedFin_pos a l
  exact ⟨p, hple, hget⟩

private theorem datasetErr_eq_filter_div {X : Type} {m : Nat} (hm : 1 ≤ m)
    (D : Fin m → X × Bool) (h : X → Bool) :
    datasetErr hm D h =
      (((List.finRange m).filter fun r => decide (h (D r).1 ≠ (D r).2)).length : ℚ) / (m : ℚ) := by
  dsimp only [datasetErr, unifDatasetDist, FinDist.prob]
  rw [finDistExpect_map, unifFinDist_expect]
  have hsum : ∀ l : List (Fin m),
      ratSum l (fun r => if decide (h (D r).1 ≠ (D r).2) then (1 : ℚ) else 0) =
      ((l.filter fun r => decide (h (D r).1 ≠ (D r).2)).length : ℚ) := fun l => by
    induction l with
    | nil => simp
    | cons r rest ih =>
        rw [ratSum_cons, List.filter_cons]
        cases hb : decide (h (D r).1 ≠ (D r).2)
        · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
          exact ih
        · simp only [↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]
          rw [ih, add_comm]
  rw [hsum (List.finRange m)]; ring

private theorem pairwise_le_getElem {K : Nat} :
    ∀ {l : List (Fin K)}, l.Pairwise (fun u v : Fin K => u.val ≤ v.val) →
      ∀ (a b : Nat) (ha : a < l.length) (hb : b < l.length), a ≤ b →
        (l[a]'ha).val ≤ (l[b]'hb).val
  | l, hpw, a, b, ha, hb, hab => by
      rcases Nat.lt_or_eq_of_le hab with hlt | rfl
      · exact List.pairwise_iff_getElem.mp hpw a b ha hb hlt
      · exact le_refl _

private theorem one_le_ratCeil_of_one_le {x : ℚ} (hx : 1 ≤ x) : 1 ≤ ratCeil x := by
  have h := (ratCeil_spec x (by linarith)).1
  by_contra hle
  have h0 : ratCeil x = 0 := by omega
  rw [h0] at h
  norm_num at h
  linarith

private def properEncodeZ {X : Type} {H : List (X → Bool)} {K m q : Nat}
    (ts : ThresholdSeq X H (K + 1)) (z : Fin m → Fin K) : Fin m → X × Bool :=
  let sz := sortFinList ((List.finRange m).map z)
  have hsz_len : sz.length = m := by
    simpa [List.length_map, List.length_finRange] using
      (sortFinList_perm ((List.finRange m).map z)).length_eq
  fun r =>
    let v := sz[r.val]'(by have := r.isLt; omega)
    if r.val < q then (ts.xs ⟨v.val, by have hv := v.isLt; omega⟩, true)
    else (ts.xs ⟨v.val + 1, by have hv := v.isLt; omega⟩, false)

private theorem proper_encodeZ_dp {X : Type} {H : List (X → Bool)} {K n m q : Nat}
    (hn : 1 ≤ n) (hm_ge : 256 ≤ m) (hmq : m = 2 * q)
    (ts : ThresholdSeq X H (K + 1)) {E δ : ℚ} (hE : 1 ≤ E) (hδ0 : 0 ≤ δ)
    (h16E : (n : ℚ) * E / ((m - 1 : Nat) : ℚ) ≤ 1 / 16)
    (L : (Fin n → X × Bool) → FinDist (X → Bool)) (hdp : IsDatasetDP L E δ)
    (uOfHyp : (X → Bool) → Fin K) :
    let δ1 := (n : ℚ) / ((m - 1 : Nat) : ℚ) * δ + ((n * n : Nat) : ℚ) / ((m * m : Nat) : ℚ)
    IsDatasetDP (fun z : Fin m → Fin K =>
        finDistMap uOfHyp (subsampleMech (by omega : 1 ≤ m) L (properEncodeZ (q := q) ts z)))
      (5 / 4 : ℚ) (4 * δ1) := by
  intro δ1 i0 z z' hadj P
  rw [finDistProb_map, finDistProb_map]
  let rest := sortFinList (((List.finRange m).erase i0).map z)
  have hrest_eq : (((List.finRange m).erase i0).map z) = (((List.finRange m).erase i0).map z') := by
    refine List.map_congr_left fun r hr => ?_
    have hne : r ≠ i0 := fun he => by
      subst he; exact (List.nodup_finRange m).not_mem_erase hr
    exact hadj r hne
  have hz_perm : ((List.finRange m).map z).Perm (z i0 :: (((List.finRange m).erase i0).map z)) := by
    have h1 : (List.finRange m).Perm (i0 :: (List.finRange m).erase i0) :=
      List.perm_cons_erase (List.mem_finRange i0)
    simpa [List.map_cons] using h1.map z
  have hz'_perm : ((List.finRange m).map z').Perm (z' i0 :: (((List.finRange m).erase i0).map z)) := by
    have h1 : (List.finRange m).Perm (i0 :: (List.finRange m).erase i0) :=
      List.perm_cons_erase (List.mem_finRange i0)
    simpa [List.map_cons, ← hrest_eq] using h1.map z'
  have hsz_eq : sortFinList ((List.finRange m).map z) = insertSortedFin (z i0) rest := by
    refine pairwise_le_perm_eq (sortFinList_pairwise _)
      (insertSortedFin_pairwise (z i0) (sortFinList_pairwise _)) ?_
    exact (sortFinList_perm _).trans (hz_perm.trans
      ((List.Perm.cons (z i0) (sortFinList_perm _).symm).trans
        (insertSortedFin_perm (z i0) rest).symm))
  have hsz'_eq : sortFinList ((List.finRange m).map z') = insertSortedFin (z' i0) rest := by
    refine pairwise_le_perm_eq (sortFinList_pairwise _)
      (insertSortedFin_pairwise (z' i0) (sortFinList_pairwise _)) ?_
    exact (sortFinList_perm _).trans (hz'_perm.trans
      ((List.Perm.cons (z' i0) (sortFinList_perm _).symm).trans
        (insertSortedFin_perm (z' i0) rest).symm))
  have hrest_len : rest.length = m - 1 := by
    have hp := (sortFinList_perm (((List.finRange m).erase i0).map z)).length_eq
    rw [List.length_map, List.length_erase_of_mem (List.mem_finRange i0),
      List.length_finRange] at hp
    exact hp
  obtain ⟨p1, hp1_le, hget1⟩ := insertSortedFin_get_perm_pos (z i0) rest
  obtain ⟨p2, hp2_le, hget2⟩ := insertSortedFin_get_perm_pos (z' i0) rest
  have hp1_lt : p1 < m := by omega
  have hp2_lt : p2 < m := by omega
  let σ := moveIdx m p1 p2 hp1_lt hp2_lt
  have hσ_bij : Function.Bijective σ := moveIdx_bijective m p1 p2 hp1_lt hp2_lt
  let D1 : Fin m → X × Bool := properEncodeZ (q := q) ts z
  let D2 : Fin m → X × Bool := fun r => properEncodeZ (q := q) ts z' (σ r)
  have hdiff_2 : ∀ r : Fin m, r.val ≠ p1 → r.val ≠ q - 1 → r.val ≠ q → D1 r = D2 r := by
    intro r hrp hrq1 hrq
    have hlt_q_iff : (r.val < q) ↔ ((σ r).val < q) := by
      dsimp only [σ, moveIdx]; split_ifs <;> omega
    let sz1 := sortFinList ((List.finRange m).map z)
    let sz2 := sortFinList ((List.finRange m).map z')
    have hsz1_len : sz1.length = m := by
      simpa [List.length_map, List.length_finRange] using
        (sortFinList_perm ((List.finRange m).map z)).length_eq
    have hsz2_len : sz2.length = m := by
      simpa [List.length_map, List.length_finRange] using
        (sortFinList_perm ((List.finRange m).map z')).length_eq
    have hval_eq : sz1[r.val]'(by have := r.isLt; omega) =
        sz2[(σ r).val]'(by have := (σ r).isLt; omega) := by
      let ins1 := insertSortedFin (z i0) rest
      let ins2 := insertSortedFin (z' i0) rest
      have h1 := hget1 r.val (by have := r.isLt; omega)
      have h2 := hget2 (σ r).val (by have := (σ r).isLt; omega)
      have hs1 : sz1[r.val]'(by have := r.isLt; omega) = ins1[r.val]'(by
          rw [insertSortedFin_length]; have := r.isLt; omega) := by
        simp only [sz1, ins1, hsz_eq]
      have hs2 : sz2[(σ r).val]'(by have := (σ r).isLt; omega) = ins2[(σ r).val]'(by
          rw [insertSortedFin_length]; have := (σ r).isLt; omega) := by
        simp only [sz2, ins2, hsz'_eq]
      rw [hs1, hs2, h1, h2]
      dsimp only [σ, moveIdx]
      have hr_lt := r.isLt
      split_ifs <;> first | rfl | omega
    dsimp only [D1, D2, properEncodeZ]
    change (let v := sz1[r.val]'(by have := r.isLt; omega)
        if r.val < q then (ts.xs ⟨v.val, by have hv := v.isLt; omega⟩, true)
        else (ts.xs ⟨v.val + 1, by have hv := v.isLt; omega⟩, false)) =
      (let v := sz2[(σ r).val]'(by have := (σ r).isLt; omega)
        if (σ r).val < q then (ts.xs ⟨v.val, by have hv := v.isLt; omega⟩, true)
        else (ts.xs ⟨v.val + 1, by have hv := v.isLt; omega⟩, false))
    by_cases hq1 : r.val < q
    · have hq2 : (σ r).val < q := hlt_q_iff.mp hq1
      simp only [hq1, hq2, ↓reduceIte, hval_eq]
    · have hq2 : ¬ (σ r).val < q := fun h => hq1 (hlt_q_iff.mpr h)
      simp only [hq1, hq2, ↓reduceIte, hval_eq]
  let Dmid1 : Fin m → X × Bool := fun r => if r.val = p1 then D2 r else D1 r
  let Dmid2 : Fin m → X × Bool := fun r => if r.val = q - 1 then D2 r else Dmid1 r
  have hadj_1 : RowAdjacentAt ⟨p1, hp1_lt⟩ D1 Dmid1 := fun r hr => by
    have hne : r.val ≠ p1 := fun h => hr (Fin.ext h); simp [Dmid1, hne]
  have hadj_2 : RowAdjacentAt ⟨q - 1, by omega⟩ Dmid1 Dmid2 := fun r hr => by
    have hne : r.val ≠ q - 1 := fun h => hr (Fin.ext h); simp [Dmid2, hne]
  have hadj_3 : RowAdjacentAt ⟨q, by omega⟩ Dmid2 D2 := fun r hr => by
    have hne : r.val ≠ q := fun h => hr (Fin.ext h)
    by_cases h1 : r.val = p1
    · by_cases h2 : r.val = q - 1 <;> simp [Dmid2, h2, Dmid1, h1]
    · by_cases h2 : r.val = q - 1
      · simp [Dmid2, h2]
      · simp [Dmid2, h2, Dmid1, h1, hdiff_2 r h1 h2 hne]
  have hsub := privacy_amplification_by_subsampling (by omega : 2 ≤ m) L hdp (by linarith) hδ0
  have hstep1 := hsub ⟨p1, hp1_lt⟩ D1 Dmid1 hadj_1 (fun h => P (uOfHyp h))
  have hstep2 := hsub ⟨q - 1, by omega⟩ Dmid1 Dmid2 hadj_2 (fun h => P (uOfHyp h))
  have hstep3 := hsub ⟨q, by omega⟩ Dmid2 D2 hadj_3 (fun h => P (uOfHyp h))
  have hD2_eq : (subsampleMech (by omega) L D2).prob (fun h => P (uOfHyp h)) =
      (subsampleMech (by omega) L (properEncodeZ (q := q) ts z')).prob (fun h => P (uOfHyp h)) :=
    subsampleMech_perm (by omega) L (properEncodeZ (q := q) ts z') σ hσ_bij (fun h => P (uOfHyp h))
  rw [hD2_eq] at hstep3
  let E1 : ℚ := 1 + (n : ℚ) * E / ((m - 1 : Nat) : ℚ)
  have hE1_bd : E1 ≤ 17 / 16 := by dsimp only [E1]; linarith
  have hE1_0 : 0 ≤ E1 := by dsimp only [E1]; positivity
  have hδ1_0 : 0 ≤ δ1 := by dsimp only [δ1]; positivity
  have hcomp3 : (subsampleMech (by omega) L D1).prob (fun h => P (uOfHyp h)) ≤
      E1 ^ 3 * (subsampleMech (by omega) L (properEncodeZ (q := q) ts z')).prob (fun h => P (uOfHyp h)) +
      (E1 ^ 2 + E1 + 1) * δ1 := by
    calc (subsampleMech (by omega) L D1).prob _ ≤
          E1 * (subsampleMech (by omega) L Dmid1).prob _ + δ1 := hstep1
      _ ≤ E1 * (E1 * (subsampleMech (by omega) L Dmid2).prob _ + δ1) + δ1 := by gcongr
      _ ≤ E1 * (E1 * (E1 * (subsampleMech (by omega) L
            (properEncodeZ (q := q) ts z')).prob _ + δ1) + δ1) + δ1 := by gcongr
      _ = _ := by ring
  have hE3_le : E1 ^ 3 ≤ 5 / 4 := by
    have : (17 / 16 : ℚ) ^ 3 = 4913 / 4096 := by norm_num
    have h1 : E1 ^ 3 ≤ (17 / 16 : ℚ) ^ 3 := pow_le_pow_left₀ hE1_0 hE1_bd 3
    linarith
  have hE2_le : E1 ^ 2 + E1 + 1 ≤ 4 := by
    have : (17 / 16 : ℚ) ^ 2 + 17 / 16 + 1 = 817 / 256 := by norm_num
    have h1 : E1 ^ 2 ≤ (17 / 16 : ℚ) ^ 2 := pow_le_pow_left₀ hE1_0 hE1_bd 2
    linarith
  have hprob0 : 0 ≤ (subsampleMech (by omega) L
      (properEncodeZ (q := q) ts z')).prob (fun h => P (uOfHyp h)) :=
    (finDistProb_bounds _ _).1
  nlinarith [mul_le_mul_of_nonneg_right hE3_le hprob0, mul_le_mul_of_nonneg_right hE2_le hδ1_0]

private theorem proper_encodeZ_acc {X : Type} {H : List (X → Bool)} {K n m q : Nat}
    (hm_ge : 256 ≤ m) (hmq : m = 2 * q) (hK_pos : 1 ≤ K)
    (ts : ThresholdSeq X H (K + 1)) (L : (Fin n → X × Bool) → FinDist (X → Bool))
    (hproper : ∀ S p, p ∈ (L S).weights → ∃ i : Fin (K + 2), p.1 = ts.hs i)
    (hpac : ∀ (D : Fin m → X × Bool),
      (∃ u : Fin (K + 2), ∀ r, ts.hs u (D r).1 = (D r).2) →
      (subsampleMech (by omega : 1 ≤ m) L D).prob
        (fun h => decide (datasetErr (by omega : 1 ≤ m) D h ≤ 1 / 16)) ≥ 15 / 16) :
    let uOfHyp : (X → Bool) → Fin K := fun h => ⟨min (K - 1) (countTrueOn ts.xs h - 1), by omega⟩
    ∀ z : Fin m → Fin K,
      7 / 8 ≤ (finDistMap uOfHyp
        (subsampleMech (by omega : 1 ≤ m) L (properEncodeZ (q := q) ts z))).prob (inInterval z) := by
  intro uOfHyp z
  let sz := sortFinList ((List.finRange m).map z)
  have hsz_len : sz.length = m := by
    simpa [List.length_map, List.length_finRange] using
      (sortFinList_perm ((List.finRange m).map z)).length_eq
  have hsz_pw : sz.Pairwise (fun u v : Fin K => u.val ≤ v.val) := sortFinList_pairwise _
  have hreal : ∃ u : Fin (K + 2), ∀ r : Fin m,
      ts.hs u (properEncodeZ (q := q) ts z r).1 = (properEncodeZ (q := q) ts z r).2 := by
    have hq_lt : (sz[q - 1]'(by omega)).val < K := (sz[q - 1]'(by omega)).isLt
    refine ⟨⟨(sz[q - 1]'(by omega)).val + 1, by omega⟩, fun r => ?_⟩
    dsimp only [properEncodeZ]
    change ts.hs ⟨(sz[q - 1]'(by omega)).val + 1, by omega⟩
        (if r.val < q then (ts.xs ⟨(sz[r.val]'(by omega)).val, by
            have := (sz[r.val]'(by omega)).isLt; omega⟩, true)
         else (ts.xs ⟨(sz[r.val]'(by omega)).val + 1, by
            have := (sz[r.val]'(by omega)).isLt; omega⟩, false)).1 =
      (if r.val < q then (ts.xs ⟨(sz[r.val]'(by omega)).val, by
          have := (sz[r.val]'(by omega)).isLt; omega⟩, true)
       else (ts.xs ⟨(sz[r.val]'(by omega)).val + 1, by
          have := (sz[r.val]'(by omega)).isLt; omega⟩, false)).2
    by_cases hrq : r.val < q
    · simp only [hrq, ↓reduceIte]
      rw [ts.spec]
      have hle := pairwise_le_getElem hsz_pw r.val (q - 1) (by omega) (by omega) (by omega)
      simp only [Fin.val_mk]
      exact decide_eq_true (by omega)
    · simp only [hrq, ↓reduceIte]
      rw [ts.spec]
      have hle := pairwise_le_getElem hsz_pw (q - 1) r.val (by omega) (by omega) (by omega)
      simp only [Fin.val_mk]
      exact decide_eq_false (by omega)
  have hp := hpac (properEncodeZ (q := q) ts z) hreal
  have hsub_ev : (subsampleMech (by omega) L (properEncodeZ (q := q) ts z)).prob
        (fun h => decide (datasetErr (by omega) (properEncodeZ (q := q) ts z) h ≤ 1 / 16)) ≤
      (finDistMap uOfHyp (subsampleMech (by omega) L (properEncodeZ (q := q) ts z))).prob
        (inInterval z) := by
    rw [finDistProb_map]
    dsimp only [FinDist.prob, FinDist.expect]
    refine ratSum_le_ratSum fun p hp_mem => ?_
    by_cases herr : datasetErr (by omega) (properEncodeZ (q := q) ts z) p.1 ≤ 1 / 16
    · simp only [herr, decide_true, ↓reduceIte, mul_one]
      have hpr : ∃ i : Fin (K + 2), p.1 = ts.hs i := by
        dsimp only [subsampleMech, finDistBind] at hp_mem
        obtain ⟨q1, _, hq2⟩ := List.mem_flatMap.mp hp_mem
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq2
        exact hproper _ r hr
      obtain ⟨i, hi_eq⟩ := hpr
      have hge_min : (sz[0]'(by omega)).val < i.val := by
        by_contra hle
        have hbad : q ≤ ((List.finRange m).filter fun r : Fin m =>
            decide (ts.hs i (properEncodeZ (q := q) ts z r).1 ≠
              (properEncodeZ (q := q) ts z r).2)).length := by
          have hin : ∀ r : Fin q, (⟨r.val, by omega⟩ : Fin m) ∈
              (List.finRange m).filter fun r : Fin m =>
                decide (ts.hs i (properEncodeZ (q := q) ts z r).1 ≠
                  (properEncodeZ (q := q) ts z r).2) := fun r => by
            refine List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true ?_⟩
            dsimp only [properEncodeZ]
            have hrq : r.val < q := r.isLt
            simp only [hrq, ↓reduceIte]
            rw [ts.spec]
            have h0r := pairwise_le_getElem hsz_pw 0 r.val (by omega) (by omega) (by omega)
            have hf : decide ((⟨(sz[r.val]'(by omega)).val, by
                have := (sz[r.val]'(by omega)).isLt; omega⟩ : Fin (K + 1)).val < i.val) = false :=
              decide_eq_false (by dsimp only; omega)
            rw [hf]; decide
          have hnd : ((List.finRange q).map fun r : Fin q => (⟨r.val, by omega⟩ : Fin m)).Nodup :=
            (List.nodup_finRange q).map (fun a b h => Fin.ext (congrArg (Fin.val : Fin m → Nat) h))
          have hlen_sub := nodup_sublist_length_le hnd fun r hr => by
            obtain ⟨r', _, rfl⟩ := List.mem_map.mp hr; exact hin r'
          simpa [List.length_map, List.length_finRange] using hlen_sub
        rw [hi_eq, datasetErr_eq_filter_div (by omega) (properEncodeZ (q := q) ts z) (ts.hs i)] at herr
        have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
        have hbq : (q : ℚ) ≤ (((List.finRange m).filter fun r : Fin m =>
            decide (ts.hs i (properEncodeZ (q := q) ts z r).1 ≠
              (properEncodeZ (q := q) ts z r).2)).length : ℚ) := by
          exact_mod_cast hbad
        rw [div_le_iff₀ hm_pos] at herr
        have hqm : (m : ℚ) = 2 * (q : ℚ) := by exact_mod_cast hmq
        linarith
      have hle_max : i.val ≤ (sz[m - 1]'(by omega)).val + 1 := by
        by_contra hgt
        have hbad : q ≤ ((List.finRange m).filter fun r : Fin m =>
            decide (ts.hs i (properEncodeZ (q := q) ts z r).1 ≠
              (properEncodeZ (q := q) ts z r).2)).length := by
          have hin : ∀ r : Fin q, (⟨q + r.val, by omega⟩ : Fin m) ∈
              (List.finRange m).filter fun r : Fin m =>
                decide (ts.hs i (properEncodeZ (q := q) ts z r).1 ≠
                  (properEncodeZ (q := q) ts z r).2) := fun r => by
            refine List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true ?_⟩
            dsimp only [properEncodeZ]
            have hrq : ¬ q + r.val < q := by omega
            simp only [hrq, ↓reduceIte]
            rw [ts.spec]
            have hrm := pairwise_le_getElem hsz_pw (q + r.val) (m - 1) (by omega) (by omega) (by omega)
            have ht : decide ((⟨(sz[q + r.val]'(by omega)).val + 1, by
                have := (sz[q + r.val]'(by omega)).isLt; omega⟩ : Fin (K + 1)).val < i.val) = true :=
              decide_eq_true (by dsimp only; omega)
            rw [ht]; decide
          have hnd : ((List.finRange q).map fun r : Fin q => (⟨q + r.val, by omega⟩ : Fin m)).Nodup :=
            (List.nodup_finRange q).map (fun a b h => Fin.ext (by
              have hval := congrArg (Fin.val : Fin m → Nat) h
              dsimp only at hval; omega))
          have hlen_sub := nodup_sublist_length_le hnd fun r hr => by
            obtain ⟨r', _, rfl⟩ := List.mem_map.mp hr; exact hin r'
          simpa [List.length_map, List.length_finRange] using hlen_sub
        rw [hi_eq, datasetErr_eq_filter_div (by omega) (properEncodeZ (q := q) ts z) (ts.hs i)] at herr
        have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
        have hbq : (q : ℚ) ≤ (((List.finRange m).filter fun r : Fin m =>
            decide (ts.hs i (properEncodeZ (q := q) ts z r).1 ≠
              (properEncodeZ (q := q) ts z r).2)).length : ℚ) := by
          exact_mod_cast hbad
        rw [div_le_iff₀ hm_pos] at herr
        have hqm : (m : ℚ) = 2 * (q : ℚ) := by exact_mod_cast hmq
        linarith
      have hcnt := countTrueOn_thresh ts i
      have hu_eq : (uOfHyp p.1).val = i.val - 1 := by
        dsimp only [uOfHyp]; rw [hi_eq, hcnt]
        have hm1 : (sz[m - 1]'(by omega)).val < K := (sz[m - 1]'(by omega)).isLt
        exact min_eq_right (by omega)
      have hm0 : sz[0]'(by omega) ∈ (List.finRange m).map z :=
        (sortFinList_perm _).subset (List.getElem_mem _)
      have hmm : sz[m - 1]'(by omega) ∈ (List.finRange m).map z :=
        (sortFinList_perm _).subset (List.getElem_mem _)
      obtain ⟨i1, _, hi1⟩ := List.mem_map.mp hm0
      obtain ⟨i2, _, hi2⟩ := List.mem_map.mp hmm
      have hin : inInterval z (uOfHyp p.1) = true := by
        dsimp only [inInterval]
        rw [Bool.and_eq_true, List.any_eq_true, List.any_eq_true]
        refine ⟨⟨i1, List.mem_finRange i1, decide_eq_true (Fin.le_def.mpr ?_)⟩,
          ⟨i2, List.mem_finRange i2, decide_eq_true (Fin.le_def.mpr ?_)⟩⟩
        · rw [hu_eq, hi1]; omega
        · rw [hu_eq, hi2]; omega
      simp [hin]
    · simp only [herr, decide_false, Bool.false_eq_true, ↓reduceIte, mul_zero]
      have := (subsampleMech (by omega) L (properEncodeZ (q := q) ts z)).nonneg p hp_mem
      split <;> linarith
  exact le_trans (by norm_num) (le_trans hp hsub_ev)

private theorem hyperRamsey_pos : ∀ (r c m : Nat), 1 ≤ c → 1 ≤ m → 1 ≤ hyperRamsey r c m
  | 0, _, _, _, hm => hm
  | 1, _, m + 1, _, _ => by simp only [hyperRamsey, Nat.succ_ne_zero, ↓reduceIte]; omega
  | r + 2, c, m + 1, _, _ => by
      dsimp only [hyperRamsey, erPool]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      omega

/-- **`ALMM '19` Proper DP Threshold Lower Bound (`almm_threshold_to_dp_impossible_proper`):**
No `(E, δ)`-DP learner `L : (Fin n → X × Bool) → FinDist (X → Bool)` (`1 ≤ n`, `1 ≤ E`, `0 ≤ δ`,
`256 * n * δ ≤ 1`) returning threshold hypotheses from `ts : ThresholdSeq X H (K + 1)` can be
`(1 / 16, 1 / 16)`-PAC accurate on every `ts`-realizable empirical distribution once
`K ≥ hyperRamsey m (m - 1) (m + 2 * (ratCeil (2 * (5 / 4 : ℚ) ^ 2 * m) + 1))` where
`m = 256 * ratCeil E * n ^ 2`. -/
theorem almm_threshold_to_dp_impossible_proper {X : Type} {H : List (X → Bool)} {K n : Nat}
    (hn : 1 ≤ n) (ts : ThresholdSeq X H (K + 1)) {E δ : ℚ}
    (hE : 1 ≤ E) (hδ0 : 0 ≤ δ) (hδ : 256 * (n : ℚ) * δ ≤ 1)
    (hK : let m := 256 * ratCeil E * n ^ 2
      hyperRamsey m (m - 1) (m + 2 * (ratCeil (2 * (5 / 4 : ℚ) ^ 2 * (m : ℚ)) + 1)) ≤ K)
    (L : (Fin n → X × Bool) → FinDist (X → Bool))
    (hdp : IsDatasetDP L E δ)
    (hproper : ∀ S p, p ∈ (L S).weights → ∃ i : Fin (K + 2), p.1 = ts.hs i)
    (hpac : ∀ (D : Fin (256 * ratCeil E * n ^ 2) → X × Bool),
      (∃ u : Fin (K + 2), ∀ r, ts.hs u (D r).1 = (D r).2) →
      (subsampleMech (by
        have hc := one_le_ratCeil_of_one_le hE
        have hn2 : 1 ≤ n ^ 2 := by nlinarith
        nlinarith : 1 ≤ 256 * ratCeil E * n ^ 2) L D).prob
          (fun h => decide (datasetErr (by
            have hc := one_le_ratCeil_of_one_le hE
            have hn2 : 1 ≤ n ^ 2 := by nlinarith
            nlinarith : 1 ≤ 256 * ratCeil E * n ^ 2) D h ≤ 1 / 16)) ≥ 15 / 16) :
    False := by
  have hE_ceil_ge1 := one_le_ratCeil_of_one_le hE
  have hn2 : 1 ≤ n ^ 2 := by nlinarith
  let q : Nat := 128 * ratCeil E * n ^ 2
  let m : Nat := 256 * ratCeil E * n ^ 2
  have hmq : m = 2 * q := by dsimp only [m, q]; ring
  have hm_ge : 256 ≤ m := by dsimp only [m]; nlinarith
  have hK_pos : 1 ≤ K := by
    dsimp only at hK
    change hyperRamsey m (m - 1) (m + 2 * (ratCeil (2 * (5 / 4 : ℚ) ^ 2 * (m : ℚ)) + 1)) ≤ K at hK
    exact le_trans (hyperRamsey_pos m (m - 1) _ (by omega) (by omega)) hK
  have hm1_ge : ((m - 1 : Nat) : ℚ) ≥ 16 * (ratCeil E : ℚ) * (n : ℚ) ^ 2 := by
    have hm1_nat : 16 * ratCeil E * n ^ 2 + 1 ≤ m := by dsimp only [m]; nlinarith
    exact_mod_cast Nat.le_sub_of_add_le hm1_nat
  have h16E : (n : ℚ) * E / ((m - 1 : Nat) : ℚ) ≤ 1 / 16 := by
    have hm1_pos : (0 : ℚ) < ((m - 1 : Nat) : ℚ) := by exact_mod_cast (by omega : 0 < m - 1)
    have hE_le : E ≤ (ratCeil E : ℚ) := (ratCeil_spec E (by linarith)).1
    rw [div_le_iff₀ hm1_pos]
    have h1 : (n : ℚ) * E ≤ (ratCeil E : ℚ) * (n : ℚ) := by
      have : 0 ≤ (n : ℚ) := Nat.cast_nonneg n; nlinarith
    have hn_le : (n : ℚ) ≤ (n : ℚ) ^ 2 := by
      have : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
      nlinarith
    have hc0 : (0 : ℚ) ≤ (ratCeil E : ℚ) := Nat.cast_nonneg _
    nlinarith
  let uOfHyp : (X → Bool) → Fin K := fun h => ⟨min (K - 1) (countTrueOn ts.xs h - 1), by omega⟩
  have hM_dp := proper_encodeZ_dp hn hm_ge hmq ts hE hδ0 h16E L hdp uOfHyp
  have hM_acc := proper_encodeZ_acc hm_ge hmq hK_pos ts L hproper hpac
  let δ1 : ℚ := (n : ℚ) / ((m - 1 : Nat) : ℚ) * δ + ((n * n : Nat) : ℚ) / ((m * m : Nat) : ℚ)
  have h16δ : 16 * (5 / 4 : ℚ) * (m : ℚ) * (4 * δ1) ≤ 1 := by
    have hm1_eq : ((m - 1 : Nat) : ℚ) = (m : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
    have hm1_pos : (0 : ℚ) < (m : ℚ) - 1 := by
      have : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast (by omega : 2 ≤ m)
      linarith
    have hm_div : (m : ℚ) / ((m - 1 : Nat) : ℚ) ≤ 2 := by
      rw [hm1_eq, div_le_iff₀ hm1_pos]
      have : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast (by omega : 2 ≤ m)
      linarith
    have hn2_div : (m : ℚ) * (((n * n : Nat) : ℚ) / ((m * m : Nat) : ℚ)) ≤ 1 / 256 := by
      push_cast
      have hm_ge256 : 256 * (n : ℚ) ^ 2 ≤ (m : ℚ) := by
        have : 256 * n ^ 2 ≤ m := by dsimp only [m]; nlinarith
        exact_mod_cast this
      rw [show (m : ℚ) * ((n : ℚ) * (n : ℚ) / ((m : ℚ) * (m : ℚ))) =
          (n : ℚ) ^ 2 / (m : ℚ) by field_simp [ne_of_gt hm_pos]]
      rw [div_le_iff₀ hm_pos]; linarith
    have hnd_div : (m : ℚ) * ((n : ℚ) / ((m - 1 : Nat) : ℚ) * δ) ≤ 1 / 128 := by
      have h1 : (m : ℚ) * ((n : ℚ) / ((m - 1 : Nat) : ℚ) * δ) =
          ((m : ℚ) / ((m - 1 : Nat) : ℚ)) * ((n : ℚ) * δ) := by ring
      rw [h1]
      have hnd0 : 0 ≤ (n : ℚ) * δ := mul_nonneg (Nat.cast_nonneg n) hδ0
      have hnd1 : (n : ℚ) * δ ≤ 1 / 256 := by linarith
      calc ((m : ℚ) / ((m - 1 : Nat) : ℚ)) * ((n : ℚ) * δ) ≤ 2 * (1 / 256) := by gcongr
        _ = 1 / 128 := by norm_num
    have htot : (m : ℚ) * δ1 ≤ 1 / 128 + 1 / 256 := by
      dsimp only [δ1]; rw [mul_add]; exact add_le_add hnd_div hn2_div
    linarith
  have hδ1_0 : 0 ≤ 4 * δ1 := by dsimp only [δ1]; positivity
  exact interior_point_dp_impossibility (by omega : 2 ≤ m) (by norm_num) hδ1_0 h16δ hK _ hM_dp hM_acc

/-- **Universal Improper DP Packing Lower Bound (`almm_threshold_to_dp_impossible_improper`):**
Without any structural restriction (`h : X → Bool` arbitrary improper outputs), no `(E, δ)`-DP
learner `L : (Fin n → X × Bool) → FinDist (X → Bool)` (`1 ≤ E`, `0 ≤ δ`) can achieve
`(α, β)`-PAC accuracy across `R ≥ 2` thresholds `ts : ThresholdSeq X H R` when `2 * R * α < 1`
and `E ^ n + R * n * E ^ n * δ < R * (1 - β)`. -/
theorem almm_threshold_to_dp_impossible_improper {X : Type} [DecidableEq X]
    {H : List (X → Bool)} {R n : Nat}
    (hR : 2 ≤ R) (ts : ThresholdSeq X H R) {E δ α β : ℚ}
    (hE : 1 ≤ E) (hδ0 : 0 ≤ δ) (hα_tight : 2 * (R : ℚ) * α < 1)
    (hgap : E ^ n + (R : ℚ) * (n : ℚ) * E ^ n * δ < (R : ℚ) * (1 - β))
    (L : (Fin n → X × Bool) → FinDist (X → Bool)) (hdp : IsDatasetDP L E δ)
    (hpac : ∀ j : Fin R,
      let Dj : Fin R → X × Bool := fun k => (ts.xs k, ts.hs ⟨j.val, by omega⟩ (ts.xs k))
      (subsampleMech (by omega : 1 ≤ R) L Dj).prob
        (fun h => decide (datasetErr (by omega : 1 ≤ R) Dj h ≤ α)) ≥ 1 - β) :
    False := by
  let D : Fin R → (Fin R → X × Bool) := fun j k => (ts.xs k, ts.hs ⟨j.val, by omega⟩ (ts.xs k))
  let ball : Fin R → (X → Bool) → Bool := fun j h =>
    decide (datasetErr (by omega : 1 ≤ R) (D j) h ≤ α)
  have hdisj : ∀ (j₁ j₂ : Fin R) (h : X → Bool), j₁ ≠ j₂ →
      ball j₁ h = true → ball j₂ h = false := by
    intro j₁ j₂ h hne hb1
    by_contra hb2
    have hb2t : ball j₂ h = true := Bool.eq_true_of_not_eq_false hb2
    have he1 : datasetErr (by omega : 1 ≤ R) (D j₁) h ≤ α := decide_eq_true_eq.mp hb1
    have he2 : datasetErr (by omega : 1 ≤ R) (D j₂) h ≤ α := decide_eq_true_eq.mp hb2t
    have hR_pos : (0 : ℚ) < (R : ℚ) := by exact_mod_cast (by omega : 1 ≤ R)
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · have hk1 : (j₁ : Fin R) ∈ (List.finRange R).filter (fun k =>
          decide (h (D j₁ k).1 ≠ (D j₁ k).2)) ∨
          (j₁ : Fin R) ∈ (List.finRange R).filter (fun k =>
            decide (h (D j₂ k).1 ≠ (D j₂ k).2)) := by
        have hs1 := ts.spec ⟨j₁.val, by omega⟩ j₁
        have hs2 := ts.spec ⟨j₂.val, by omega⟩ j₁
        have hf1 : decide (j₁.val < j₁.val) = false := decide_eq_false (Nat.lt_irrefl _)
        have ht2 : decide (j₁.val < j₂.val) = true := decide_eq_true hlt
        rw [hf1] at hs1; rw [ht2] at hs2
        cases hval : h (ts.xs j₁)
        · right; refine List.mem_filter.mpr ⟨List.mem_finRange j₁, decide_eq_true ?_⟩
          dsimp only [D]; simp [hval, hs2]
        · left; refine List.mem_filter.mpr ⟨List.mem_finRange j₁, decide_eq_true ?_⟩
          dsimp only [D]; simp [hval, hs1]
      rw [datasetErr_eq_filter_div (by omega) (D j₁) h] at he1
      rw [datasetErr_eq_filter_div (by omega) (D j₂) h] at he2
      rcases hk1 with hm | hm
      · have hpos := List.length_pos_of_mem hm
        have h1R : 1 / (R : ℚ) ≤ α := le_trans (by
          rw [div_le_div_iff_of_pos_right hR_pos]; exact_mod_cast hpos) he1
        have h1R' : 1 ≤ (R : ℚ) * α := by
          have := (div_le_iff₀ hR_pos).mp h1R; linarith
        linarith
      · have hpos := List.length_pos_of_mem hm
        have h1R : 1 / (R : ℚ) ≤ α := le_trans (by
          rw [div_le_div_iff_of_pos_right hR_pos]; exact_mod_cast hpos) he2
        have h1R' : 1 ≤ (R : ℚ) * α := by
          have := (div_le_iff₀ hR_pos).mp h1R; linarith
        linarith
    · have hk2 : (j₂ : Fin R) ∈ (List.finRange R).filter (fun k =>
          decide (h (D j₁ k).1 ≠ (D j₁ k).2)) ∨
          (j₂ : Fin R) ∈ (List.finRange R).filter (fun k =>
            decide (h (D j₂ k).1 ≠ (D j₂ k).2)) := by
        have hs1 := ts.spec ⟨j₁.val, by omega⟩ j₂
        have hs2 := ts.spec ⟨j₂.val, by omega⟩ j₂
        have ht1 : decide (j₂.val < j₁.val) = true := decide_eq_true hgt
        have hf2 : decide (j₂.val < j₂.val) = false := decide_eq_false (Nat.lt_irrefl _)
        rw [ht1] at hs1; rw [hf2] at hs2
        cases hval : h (ts.xs j₂)
        · left; refine List.mem_filter.mpr ⟨List.mem_finRange j₂, decide_eq_true ?_⟩
          dsimp only [D]; simp [hval, hs1]
        · right; refine List.mem_filter.mpr ⟨List.mem_finRange j₂, decide_eq_true ?_⟩
          dsimp only [D]; simp [hval, hs2]
      rw [datasetErr_eq_filter_div (by omega) (D j₁) h] at he1
      rw [datasetErr_eq_filter_div (by omega) (D j₂) h] at he2
      rcases hk2 with hm | hm
      · have hpos := List.length_pos_of_mem hm
        have h1R : 1 / (R : ℚ) ≤ α := le_trans (by
          rw [div_le_div_iff_of_pos_right hR_pos]; exact_mod_cast hpos) he1
        have h1R' : 1 ≤ (R : ℚ) * α := by
          have := (div_le_iff₀ hR_pos).mp h1R; linarith
        linarith
      · have hpos := List.length_pos_of_mem hm
        have h1R : 1 / (R : ℚ) ≤ α := le_trans (by
          rw [div_le_div_iff_of_pos_right hR_pos]; exact_mod_cast hpos) he2
        have h1R' : 1 ≤ (R : ℚ) * α := by
          have := (div_le_iff₀ hR_pos).mp h1R; linarith
        linarith
  let D0 := D ⟨0, by omega⟩
  let M0 := subsampleMech (by omega : 1 ≤ R) L D0
  have hsum_le1 : ratSum (List.finRange R) (fun j => M0.prob (ball j)) ≤ 1 := by
    have hpt : ∀ h : X → Bool, ratSum (List.finRange R) (fun j => if ball j h then (1 : ℚ) else 0) ≤ 1 :=
      fun h => ratSum_disjoint_le_one (fun j => ball j h)
        (fun j₁ j₂ hne hj1 => hdisj j₁ j₂ h hne hj1) (List.finRange R) (List.nodup_finRange R)
    calc ratSum (List.finRange R) (fun j => M0.prob (ball j))
        = M0.expect (fun h => ratSum (List.finRange R) (fun j => if ball j h then (1 : ℚ) else 0)) := by
          dsimp only [FinDist.prob, FinDist.expect]
          rw [ratSum_comm (List.finRange R) M0.weights _]
          exact ratSum_congr fun p _ => (ratSum_mul_left (List.finRange R) p.2 _).symm
      _ ≤ M0.expect (fun _ => (1 : ℚ)) := M0.expect_le_expect fun p _ => hpt p.1
      _ = 1 := M0.expect_const 1
  have hstep_j : ∀ j : Fin R, 1 - β ≤ E ^ n * M0.prob (ball j) + (n : ℚ) * E ^ n * δ := by
    intro j
    have hj_pac := hpac j
    dsimp only [subsampleMech] at hj_pac ⊢
    rw [finDistProb_bind] at hj_pac
    have hdp_n : ∀ (idx : Fin n → Fin R),
        (L (fun a => D j (idx a))).prob (ball j) ≤
          E ^ n * (L (fun a => D0 (idx a))).prob (ball j) + (n : ℚ) * E ^ n * δ := fun idx => by
      have hlen : ((List.finRange n).filter fun a => decide (D j (idx a) ≠ D0 (idx a))).length ≤ n := by
        calc _ ≤ (List.finRange n).length := List.length_filter_le _ _
          _ = n := List.length_finRange
      exact isDatasetDP_hamming_le hdp hE hδ0 n _ _ hlen (ball j)
    have hexp_bd : (iidFinVecDist R (by omega) n).expect (fun idx => (L (fun a => D j (idx a))).prob (ball j)) ≤
        E ^ n * M0.prob (ball j) + (n : ℚ) * E ^ n * δ := by
      dsimp only [M0, subsampleMech]
      rw [finDistProb_bind]
      calc (iidFinVecDist R (by omega) n).expect (fun idx => (L (fun a => D j (idx a))).prob (ball j)) ≤
            (iidFinVecDist R (by omega) n).expect (fun idx =>
              E ^ n * (L (fun a => D0 (idx a))).prob (ball j) + (n : ℚ) * E ^ n * δ) :=
            (iidFinVecDist R (by omega) n).expect_le_expect fun p _ => hdp_n p.1
        _ = E ^ n * (iidFinVecDist R (by omega) n).expect (fun idx => (L (fun a => D0 (idx a))).prob (ball j)) +
            (n : ℚ) * E ^ n * δ := by
            rw [(iidFinVecDist R (by omega) n).expect_add,
              (iidFinVecDist R (by omega) n).expect_smul,
              (iidFinVecDist R (by omega) n).expect_const]
    exact le_trans hj_pac hexp_bd
  have hsum_ge : (R : ℚ) * (1 - β) ≤
      E ^ n * ratSum (List.finRange R) (fun j => M0.prob (ball j)) +
      (R : ℚ) * (n : ℚ) * E ^ n * δ := by
    calc (R : ℚ) * (1 - β)
        = ratSum (List.finRange R) (fun _ => 1 - β) := by rw [ratSum_const, List.length_finRange]
      _ ≤ ratSum (List.finRange R) (fun j => E ^ n * M0.prob (ball j) + (n : ℚ) * E ^ n * δ) :=
          ratSum_le_ratSum fun j _ => hstep_j j
      _ = E ^ n * ratSum (List.finRange R) (fun j => M0.prob (ball j)) +
          (R : ℚ) * (n : ℚ) * E ^ n * δ := by
          rw [ratSum_add, ← ratSum_mul_left, ratSum_const, List.length_finRange]; ring
  have hEn0 : 0 ≤ E ^ n := by positivity
  nlinarith

end PNP.ALMMRamseyPrivatePACLittlestoneCore



