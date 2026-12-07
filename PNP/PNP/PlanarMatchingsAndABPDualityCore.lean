/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BagTreeCompactionCore

/-!
# Bounded-Treewidth Permanent Converse (`per(tw ≤ k) ∈ VF`) and `VF = per(tw ≤ 2)`

This module completes the Flarup–Koiran–Lyaudet (*WG '07*, `doi:10.1007/978-3-540-77120-3_13`,
`arXiv:0705.3751`; *Theory Comput. Syst.* 2010, `doi:10.1007/s00224-009-9241-3`) converse
`per(tw ≤ k) ∈ VF` and the exact characterization `VF = per(tw ≤ 2)` (companion Section 4
results `DET ∈ VBP` and `VBP = SPM(planar)` live in `PNP.PlanarBipartiteMatchingsCore`):

1. **Compact Binary Tree Decomposition:**
   Compacts any `TreeDecomp` of width `≤ k` (`dedupBagTree`, `pruneBagTree`, `toBinBagTree`)
   into a binary `OBinTree` of node count `≤ 2 * N + 2` preserving vertex coverage, edge coverage,
   and running intersection (`LocalRI`).
2. **Separator-Balanced Boundary DP (`per(tw ≤ k) ∈ VF`, `VF = per(tw ≤ 2)`):**
   Compiles the boundary `(outMask, inMask)` dynamic program (`4^(k + 1)` states per bag)
   along balanced `≤ 1`-hole centroid separators of recursion depth `≤ 2 * log2 (2 * N + 2) + 4`
   into an `ArithCirc` tree formula of size `N^(O_k(1))`, proving `boundedTwPerm_subset_inVF`
   and `inVF_iff_boundedTwTwoPerm`.

We credit the public Lean 4 algebraic and graph-width formalizations in
`https://github.com/cslib-community/cslib-frontier` (`Layouts/{Carving/*,Switched/Pathwidth.lean}`,
`Horn/BoundedTreewidth.lean`, `Noncommutative/Nisan.lean`),
`https://github.com/kolinhuang0427/open-math-results` (`Balaji2014SkewCircuits.lean`, `@859c009a`),
`open-goat` (`GrenetMinor.lean`), and `PierreSenellart/descriptive-complexity`
(`Permanent/Minor.lean`) as related prior art.
-/

namespace PNP.PlanarMatchingsAndABPDualityCore

open scoped BigOperators
open PNP.AlgebraicNaturalProofsCore
open PNP.DAGResolutionWidthSize
open PNP.GraphBranchWidthAndTreeWidthCore
open PNP.CanonicalGraphWidthFamilies
open PNP.ValiantPermanentSelfReduce
open PNP.ValiantPermanentAssembly
open PNP.BerkowitzNC2Determinant
open PNP.MultilinearCircuitVsFormulaAtlas
open PNP.WeaklySkewAndABPEquivCore
open PNP.TreewidthPermanentAndPlanarMatchCore
open PNP.BagTreeCompactionCore

/-! ## Section 3: `per(tw ≤ k) ∈ VF` and `VF = per(tw ≤ 2)` -/

section BoundedTwPermToVF

/-- Edge-partitioned binary bag tree where each node owns a pairwise-disjoint list of matrix
cells `(u, w) ∈ bag × bag`. -/
private inductive OBinTree (N : Nat) where
  | leaf (bag : List (Fin N)) (owned : List (Fin N × Fin N))
  | unary (bag : List (Fin N)) (owned : List (Fin N × Fin N)) (child : OBinTree N)
  | binary (bag : List (Fin N)) (owned : List (Fin N × Fin N)) (left right : OBinTree N)
  deriving Repr

/-- One-hole context over `OBinTree N`, representing an upper fragment of a tree above a single
distinguished hole subtree. -/
private inductive OBinCtx (N : Nat) where
  | top
  | unaryRoot (bag : List (Fin N)) (owned : List (Fin N × Fin N)) (below : OBinCtx N)
  | binLeft (bag : List (Fin N)) (owned : List (Fin N × Fin N))
      (leftCtx : OBinCtx N) (right : OBinTree N)
  | binRight (bag : List (Fin N)) (owned : List (Fin N × Fin N))
      (left : OBinTree N) (rightCtx : OBinCtx N)
  deriving Repr

private def OBinTree.bag {N : Nat} : OBinTree N → List (Fin N)
  | .leaf b _ => b
  | .unary b _ _ => b
  | .binary b _ _ _ => b

private def OBinTree.owned {N : Nat} : OBinTree N → List (Fin N × Fin N)
  | .leaf _ o => o
  | .unary _ o _ => o
  | .binary _ o _ _ => o

private def OBinTree.size {N : Nat} : OBinTree N → Nat
  | .leaf _ _ => 1
  | .unary _ _ c => 1 + c.size
  | .binary _ _ l r => 1 + l.size + r.size

private theorem OBinTree.one_le_size {N : Nat} : ∀ t : OBinTree N, 1 ≤ t.size
  | .leaf _ _ => Nat.le_refl 1
  | .unary _ _ _ => by dsimp only [OBinTree.size]; omega
  | .binary _ _ _ _ => by dsimp only [OBinTree.size]; omega

private def OBinTree.hasVert {N : Nat} (v : Fin N) : OBinTree N → Bool
  | .leaf b _ => memBool v b
  | .unary b _ c => memBool v b || c.hasVert v
  | .binary b _ l r => memBool v b || l.hasVert v || r.hasVert v

private def OBinTree.allOwned {N : Nat} : OBinTree N → List (Fin N × Fin N)
  | .leaf _ o => o
  | .unary _ o c => o ++ c.allOwned
  | .binary _ o l r => o ++ l.allOwned ++ r.allOwned

private def OBinTree.LocalRI {N : Nat} (v : Fin N) : OBinTree N → Prop
  | .leaf _ _ => True
  | .unary b _ c => c.LocalRI v ∧ (v ∈ b → c.hasVert v = true → v ∈ c.bag)
  | .binary b _ l r =>
      l.LocalRI v ∧ r.LocalRI v ∧
      (v ∈ b → l.hasVert v = true → v ∈ l.bag) ∧
      (v ∈ b → r.hasVert v = true → v ∈ r.bag) ∧
      (l.hasVert v = true → r.hasVert v = true → v ∈ b)

private def OBinCtx.size {N : Nat} : OBinCtx N → Nat
  | .top => 0
  | .unaryRoot _ _ b => 1 + b.size
  | .binLeft _ _ l r => 1 + l.size + r.size
  | .binRight _ _ l r => 1 + l.size + r.size

private def OBinCtx.bag {N : Nat} (hBag : List (Fin N)) : OBinCtx N → List (Fin N)
  | .top => hBag
  | .unaryRoot b _ _ => b
  | .binLeft b _ _ _ => b
  | .binRight b _ _ _ => b

private def OBinCtx.hasVert {N : Nat} (v : Fin N) : OBinCtx N → Bool
  | .top => false
  | .unaryRoot b _ c => memBool v b || c.hasVert v
  | .binLeft b _ l r => memBool v b || l.hasVert v || r.hasVert v
  | .binRight b _ l r => memBool v b || l.hasVert v || r.hasVert v

private def OBinCtx.allOwned {N : Nat} : OBinCtx N → List (Fin N × Fin N)
  | .top => []
  | .unaryRoot _ o c => o ++ c.allOwned
  | .binLeft _ o l r => o ++ l.allOwned ++ r.allOwned
  | .binRight _ o l r => o ++ l.allOwned ++ r.allOwned

private def OBinCtx.plug {N : Nat} : OBinCtx N → OBinTree N → OBinTree N
  | .top, h => h
  | .unaryRoot b o c, h => .unary b o (c.plug h)
  | .binLeft b o l r, h => .binary b o (l.plug h) r
  | .binRight b o l r, h => .binary b o l (r.plug h)

private def OBinCtx.compose {N : Nat} : OBinCtx N → OBinCtx N → OBinCtx N
  | .top, c₂ => c₂
  | .unaryRoot b o c₁, c₂ => .unaryRoot b o (c₁.compose c₂)
  | .binLeft b o l r, c₂ => .binLeft b o (l.compose c₂) r
  | .binRight b o l r, c₂ => .binRight b o l (r.compose c₂)

private theorem OBinCtx.plug_compose {N : Nat} (c₁ c₂ : OBinCtx N) (h : OBinTree N) :
    (c₁.compose c₂).plug h = c₁.plug (c₂.plug h) := by
  induction c₁ with
  | top => rfl
  | unaryRoot b o c ih => dsimp only [OBinCtx.compose, OBinCtx.plug]; rw [ih]
  | binLeft b o l r ih => dsimp only [OBinCtx.compose, OBinCtx.plug]; rw [ih]
  | binRight b o l r ih => dsimp only [OBinCtx.compose, OBinCtx.plug]; rw [ih]

private theorem OBinCtx.size_plug {N : Nat} (c : OBinCtx N) (h : OBinTree N) :
    (c.plug h).size = c.size + h.size := by
  induction c with
  | top => simp [OBinCtx.plug, OBinCtx.size]
  | unaryRoot b o c ih => dsimp only [OBinCtx.plug, OBinCtx.size, OBinTree.size]; omega
  | binLeft b o l r ih => dsimp only [OBinCtx.plug, OBinCtx.size, OBinTree.size]; omega
  | binRight b o l r ih => dsimp only [OBinCtx.plug, OBinCtx.size, OBinTree.size]; omega

private theorem OBinCtx.size_compose {N : Nat} (c₁ c₂ : OBinCtx N) :
    (c₁.compose c₂).size = c₁.size + c₂.size := by
  induction c₁ with
  | top => simp [OBinCtx.compose, OBinCtx.size]
  | unaryRoot b o c ih => dsimp only [OBinCtx.compose, OBinCtx.size]; omega
  | binLeft b o l r ih => dsimp only [OBinCtx.compose, OBinCtx.size]; omega
  | binRight b o l r ih => dsimp only [OBinCtx.compose, OBinCtx.size]; omega

private theorem OBinCtx.bag_plug {N : Nat} (c : OBinCtx N) (h : OBinTree N) :
    (c.plug h).bag = c.bag h.bag := by
  cases c <;> rfl

private theorem OBinCtx.bag_compose {N : Nat} (c₁ c₂ : OBinCtx N) (hBag : List (Fin N)) :
    (c₁.compose c₂).bag hBag = c₁.bag (c₂.bag hBag) := by
  cases c₁ <;> rfl

private theorem OBinCtx.hasVert_plug {N : Nat} (v : Fin N) (c : OBinCtx N) (h : OBinTree N) :
    (c.plug h).hasVert v = (c.hasVert v || h.hasVert v) := by
  induction c with
  | top => simp [OBinCtx.plug, OBinCtx.hasVert]
  | unaryRoot b o c ih =>
      dsimp only [OBinCtx.plug, OBinCtx.hasVert, OBinTree.hasVert]
      rw [ih]; cases memBool v b <;> cases c.hasVert v <;> cases h.hasVert v <;> rfl
  | binLeft b o l r ih =>
      dsimp only [OBinCtx.plug, OBinCtx.hasVert, OBinTree.hasVert]
      rw [ih]; cases memBool v b <;> cases l.hasVert v <;> cases h.hasVert v <;>
        cases r.hasVert v <;> rfl
  | binRight b o l r ih =>
      dsimp only [OBinCtx.plug, OBinCtx.hasVert, OBinTree.hasVert]
      rw [ih]; cases memBool v b <;> cases l.hasVert v <;> cases r.hasVert v <;>
        cases h.hasVert v <;> rfl

private theorem OBinCtx.hasVert_compose {N : Nat} (v : Fin N) (c₁ c₂ : OBinCtx N) :
    (c₁.compose c₂).hasVert v = (c₁.hasVert v || c₂.hasVert v) := by
  induction c₁ with
  | top => simp [OBinCtx.compose, OBinCtx.hasVert]
  | unaryRoot b o c ih =>
      dsimp only [OBinCtx.compose, OBinCtx.hasVert]
      rw [ih]; cases memBool v b <;> cases c.hasVert v <;> cases c₂.hasVert v <;> rfl
  | binLeft b o l r ih =>
      dsimp only [OBinCtx.compose, OBinCtx.hasVert]
      rw [ih]; cases memBool v b <;> cases l.hasVert v <;> cases c₂.hasVert v <;>
        cases r.hasVert v <;> rfl
  | binRight b o l r ih =>
      dsimp only [OBinCtx.compose, OBinCtx.hasVert]
      rw [ih]; cases memBool v b <;> cases l.hasVert v <;> cases r.hasVert v <;>
        cases c₂.hasVert v <;> rfl

private theorem OBinCtx.allOwned_plug_perm {N : Nat} (c : OBinCtx N) (h : OBinTree N) :
    (c.plug h).allOwned.Perm (c.allOwned ++ h.allOwned) := by
  induction c with
  | top => simp [OBinCtx.plug, OBinCtx.allOwned]
  | unaryRoot b o c ih =>
      dsimp only [OBinCtx.plug, OBinCtx.allOwned, OBinTree.allOwned]
      simpa [List.append_assoc] using List.Perm.append_left o ih
  | binLeft b o l r ih =>
      dsimp only [OBinCtx.plug, OBinCtx.allOwned, OBinTree.allOwned]
      have h1 : List.Perm ((o ++ (l.plug h).allOwned) ++ r.allOwned)
          ((o ++ (l.allOwned ++ h.allOwned)) ++ r.allOwned) :=
        List.Perm.append_right r.allOwned (List.Perm.append_left o ih)
      have h2 : List.Perm ((o ++ (l.allOwned ++ h.allOwned)) ++ r.allOwned)
          (((o ++ l.allOwned) ++ r.allOwned) ++ h.allOwned) := by
        simp only [List.append_assoc]
        exact List.Perm.append_left o (List.Perm.append_left l.allOwned List.perm_append_comm)
      exact h1.trans h2
  | binRight b o l r ih =>
      dsimp only [OBinCtx.plug, OBinCtx.allOwned, OBinTree.allOwned]
      simpa [List.append_assoc] using List.Perm.append_left (o ++ l.allOwned) ih

private theorem OBinCtx.allOwned_compose_perm {N : Nat} (c₁ c₂ : OBinCtx N) :
    (c₁.compose c₂).allOwned.Perm (c₁.allOwned ++ c₂.allOwned) := by
  induction c₁ with
  | top => simp [OBinCtx.compose, OBinCtx.allOwned]
  | unaryRoot b o c ih =>
      dsimp only [OBinCtx.compose, OBinCtx.allOwned]
      simpa [List.append_assoc] using List.Perm.append_left o ih
  | binLeft b o l r ih =>
      dsimp only [OBinCtx.compose, OBinCtx.allOwned]
      have h1 : List.Perm ((o ++ (l.compose c₂).allOwned) ++ r.allOwned)
          ((o ++ (l.allOwned ++ c₂.allOwned)) ++ r.allOwned) :=
        List.Perm.append_right r.allOwned (List.Perm.append_left o ih)
      have h2 : List.Perm ((o ++ (l.allOwned ++ c₂.allOwned)) ++ r.allOwned)
          (((o ++ l.allOwned) ++ r.allOwned) ++ c₂.allOwned) := by
        simp only [List.append_assoc]
        exact List.Perm.append_left o (List.Perm.append_left l.allOwned List.perm_append_comm)
      exact h1.trans h2
  | binRight b o l r ih =>
      dsimp only [OBinCtx.compose, OBinCtx.allOwned]
      simpa [List.append_assoc] using List.Perm.append_left (o ++ l.allOwned) ih

private theorem OBinCtx.localRI_plug {N : Nat} (v : Fin N) (c : OBinCtx N) (h : OBinTree N)
    (hri : (c.plug h).LocalRI v) :
    h.LocalRI v ∧ (h.hasVert v = true → v ∉ h.bag → c.hasVert v = false) := by
  induction c with
  | top => exact ⟨hri, fun _ _ => rfl⟩
  | unaryRoot b o c ih =>
      dsimp only [OBinCtx.plug, OBinTree.LocalRI] at hri
      obtain ⟨hh_ri, hnot⟩ := ih hri.1
      refine ⟨hh_ri, fun hhv hv_nb => ?_⟩
      have hc0 : c.hasVert v = false := hnot hhv hv_nb
      have hp_hv : (c.plug h).hasVert v = true := by
        rw [OBinCtx.hasVert_plug, Bool.or_eq_true]; exact Or.inr hhv
      have hv_not_b : v ∉ b := by
        intro hvb
        have hv_pb := hri.2 hvb hp_hv
        rw [OBinCtx.bag_plug] at hv_pb
        cases c with
        | top => exact hv_nb hv_pb
        | unaryRoot cb _ _ =>
            dsimp only [OBinCtx.bag] at hv_pb
            dsimp only [OBinCtx.hasVert] at hc0
            have hcb : memBool v cb = true := memBool_iff.mpr hv_pb
            rw [hcb] at hc0; cases hc0
        | binLeft cb _ _ _ =>
            dsimp only [OBinCtx.bag] at hv_pb
            dsimp only [OBinCtx.hasVert] at hc0
            have hcb : memBool v cb = true := memBool_iff.mpr hv_pb
            rw [hcb] at hc0; cases hc0
        | binRight cb _ _ _ =>
            dsimp only [OBinCtx.bag] at hv_pb
            dsimp only [OBinCtx.hasVert] at hc0
            have hcb : memBool v cb = true := memBool_iff.mpr hv_pb
            rw [hcb] at hc0; cases hc0
      dsimp only [OBinCtx.hasVert]
      rw [Bool.or_eq_false_iff, Bool.eq_false_iff]
      exact ⟨fun hm => hv_not_b (memBool_iff.mp hm), hc0⟩
  | binLeft b o l r ih =>
      dsimp only [OBinCtx.plug, OBinTree.LocalRI] at hri
      obtain ⟨hh_ri, hnot⟩ := ih hri.1
      refine ⟨hh_ri, fun hhv hv_nb => ?_⟩
      have hl0 : l.hasVert v = false := hnot hhv hv_nb
      have hp_hv : (l.plug h).hasVert v = true := by
        rw [OBinCtx.hasVert_plug, Bool.or_eq_true]; exact Or.inr hhv
      have hv_not_b : v ∉ b := by
        intro hvb
        have hv_pb := hri.2.2.1 hvb hp_hv
        rw [OBinCtx.bag_plug] at hv_pb
        cases l with
        | top => exact hv_nb hv_pb
        | unaryRoot cb _ _ =>
            dsimp only [OBinCtx.bag] at hv_pb; dsimp only [OBinCtx.hasVert] at hl0
            have hcb : memBool v cb = true := memBool_iff.mpr hv_pb
            rw [hcb] at hl0; cases hl0
        | binLeft cb _ _ _ =>
            dsimp only [OBinCtx.bag] at hv_pb; dsimp only [OBinCtx.hasVert] at hl0
            have hcb : memBool v cb = true := memBool_iff.mpr hv_pb
            rw [hcb] at hl0; cases hl0
        | binRight cb _ _ _ =>
            dsimp only [OBinCtx.bag] at hv_pb; dsimp only [OBinCtx.hasVert] at hl0
            have hcb : memBool v cb = true := memBool_iff.mpr hv_pb
            rw [hcb] at hl0; cases hl0
      have hr0 : r.hasVert v = false := by
        cases hr : r.hasVert v with
        | false => rfl
        | true => exact absurd (hri.2.2.2.2 hp_hv hr) hv_not_b
      dsimp only [OBinCtx.hasVert]
      rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.eq_false_iff]
      exact ⟨⟨fun hm => hv_not_b (memBool_iff.mp hm), hl0⟩, hr0⟩
  | binRight b o l r ih =>
      dsimp only [OBinCtx.plug, OBinTree.LocalRI] at hri
      obtain ⟨hh_ri, hnot⟩ := ih hri.2.1
      refine ⟨hh_ri, fun hhv hv_nb => ?_⟩
      have hr0 : r.hasVert v = false := hnot hhv hv_nb
      have hp_hv : (r.plug h).hasVert v = true := by
        rw [OBinCtx.hasVert_plug, Bool.or_eq_true]; exact Or.inr hhv
      have hv_not_b : v ∉ b := by
        intro hvb
        have hv_pb := hri.2.2.2.1 hvb hp_hv
        rw [OBinCtx.bag_plug] at hv_pb
        cases r with
        | top => exact hv_nb hv_pb
        | unaryRoot cb _ _ =>
            dsimp only [OBinCtx.bag] at hv_pb; dsimp only [OBinCtx.hasVert] at hr0
            have hcb : memBool v cb = true := memBool_iff.mpr hv_pb
            rw [hcb] at hr0; cases hr0
        | binLeft cb _ _ _ =>
            dsimp only [OBinCtx.bag] at hv_pb; dsimp only [OBinCtx.hasVert] at hr0
            have hcb : memBool v cb = true := memBool_iff.mpr hv_pb
            rw [hcb] at hr0; cases hr0
        | binRight cb _ _ _ =>
            dsimp only [OBinCtx.bag] at hv_pb; dsimp only [OBinCtx.hasVert] at hr0
            have hcb : memBool v cb = true := memBool_iff.mpr hv_pb
            rw [hcb] at hr0; cases hr0
      have hl0 : l.hasVert v = false := by
        cases hl : l.hasVert v with
        | false => rfl
        | true => exact absurd (hri.2.2.2.2 hl hp_hv) hv_not_b
      dsimp only [OBinCtx.hasVert]
      rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.eq_false_iff]
      exact ⟨⟨fun hm => hv_not_b (memBool_iff.mp hm), hl0⟩, hr0⟩

/-- Partition a candidate list `rem` of matrix cells `(u, w)` across the nodes of `bt : BinBagTree N`,
guaranteeing that each pair is owned by the highest covering node in `bt`. -/
private def annotateOBinTree {N : Nat} (rem : List (Fin N × Fin N)) : BinBagTree N → OBinTree N
  | .leaf b =>
      let here := rem.filter fun p => memBool p.1 b && memBool p.2 b
      .leaf b here
  | .unary b c =>
      let here := rem.filter fun p => memBool p.1 b && memBool p.2 b
      let rest := rem.filter fun p => !(memBool p.1 b && memBool p.2 b)
      .unary b here (annotateOBinTree rest c)
  | .binary b l r =>
      let here := rem.filter fun p => memBool p.1 b && memBool p.2 b
      let rest := rem.filter fun p => !(memBool p.1 b && memBool p.2 b)
      let restL := rest.filter fun p => l.coversPair p.1 p.2
      let restR := rest.filter fun p => !(l.coversPair p.1 p.2)
      .binary b here (annotateOBinTree restL l) (annotateOBinTree restR r)

private theorem annotateOBinTree_props {N : Nat} :
    ∀ (bt : BinBagTree N) (rem : List (Fin N × Fin N)),
      rem.Nodup →
      (annotateOBinTree rem bt).size = bt.size ∧
      (annotateOBinTree rem bt).bag = bt.bag ∧
      (∀ v : Fin N, (annotateOBinTree rem bt).hasVert v = bt.hasVert v) ∧
      (∀ v : Fin N, bt.LocalRI v → (annotateOBinTree rem bt).LocalRI v) ∧
      (annotateOBinTree rem bt).allOwned.Nodup ∧
      (∀ p, p ∈ (annotateOBinTree rem bt).allOwned ↔ p ∈ rem ∧ bt.coversPair p.1 p.2 = true)
  | .leaf b, rem, hnd => by
      refine ⟨rfl, rfl, fun _ => rfl, fun _ _ => trivial, hnd.filter _, fun p => ?_⟩
      simp [annotateOBinTree, OBinTree.allOwned, BinBagTree.coversPair]
  | .unary b c, rem, hnd => by
      let f : Fin N × Fin N → Bool := fun p => memBool p.1 b && memBool p.2 b
      have ih := annotateOBinTree_props c (rem.filter fun p => !f p) (hnd.filter _)
      dsimp only [f] at ih
      refine ⟨by dsimp only [annotateOBinTree, OBinTree.size, BinBagTree.size]; rw [ih.1],
        rfl, fun v => by dsimp only [annotateOBinTree, OBinTree.hasVert, BinBagTree.hasVert]; rw [ih.2.2.1 v],
        fun v hri => ⟨ih.2.2.2.1 v hri.1, fun hvb hvc => by
          rw [ih.2.1]
          exact hri.2 hvb (ih.2.2.1 v ▸ hvc)⟩, ?_, ?_⟩
      · dsimp only [annotateOBinTree, OBinTree.allOwned]
        rw [List.nodup_append]
        refine ⟨hnd.filter _, ih.2.2.2.2.1, fun p₁ hp1 p₂ hp2 hpeq => ?_⟩
        subst hpeq
        have h1 := (List.mem_filter.mp hp1).2
        have h2 := (List.mem_filter.mp ((ih.2.2.2.2.2 p₁).mp hp2).1).2
        rw [h1] at h2; cases h2
      · intro p
        dsimp only [annotateOBinTree, OBinTree.allOwned, BinBagTree.coversPair]
        rw [List.mem_append, List.mem_filter, ih.2.2.2.2.2 p, List.mem_filter, Bool.or_eq_true]
        constructor
        · rintro (⟨hp, hf⟩ | ⟨⟨hp, _⟩, hc⟩)
          · exact ⟨hp, Or.inl hf⟩
          · exact ⟨hp, Or.inr hc⟩
        · rintro ⟨hp, hf | hc⟩
          · exact Or.inl ⟨hp, hf⟩
          · by_cases hfp : f p = true
            · exact Or.inl ⟨hp, hfp⟩
            · exact Or.inr ⟨⟨hp, by simp [f, hfp]⟩, hc⟩
  | .binary b l r, rem, hnd => by
      let f : Fin N × Fin N → Bool := fun p => memBool p.1 b && memBool p.2 b
      let rest := rem.filter fun p => !f p
      let ihl := annotateOBinTree_props l (rest.filter fun p => l.coversPair p.1 p.2) (hnd.filter _ |>.filter _)
      let ihr := annotateOBinTree_props r (rest.filter fun p => !(l.coversPair p.1 p.2)) (hnd.filter _ |>.filter _)
      dsimp only [rest, f] at ihl ihr
      refine ⟨by dsimp only [annotateOBinTree, OBinTree.size, BinBagTree.size]; rw [ihl.1, ihr.1],
        rfl, fun v => by
          dsimp only [annotateOBinTree, OBinTree.hasVert, BinBagTree.hasVert]
          rw [ihl.2.2.1 v, ihr.2.2.1 v],
        fun v hri => ⟨ihl.2.2.2.1 v hri.1, ihr.2.2.2.1 v hri.2.1,
          fun hvb hvl => by rw [ihl.2.1]; exact hri.2.2.1 hvb (ihl.2.2.1 v ▸ hvl),
          fun hvb hvr => by rw [ihr.2.1]; exact hri.2.2.2.1 hvb (ihr.2.2.1 v ▸ hvr),
          fun hvl hvr => hri.2.2.2.2 (ihl.2.2.1 v ▸ hvl) (ihr.2.2.1 v ▸ hvr)⟩, ?_, ?_⟩
      · dsimp only [annotateOBinTree, OBinTree.allOwned]
        rw [List.nodup_append, List.nodup_append]
        refine ⟨⟨hnd.filter _, ihl.2.2.2.2.1, fun p₁ hp1 p₂ hp2 hpeq => ?_⟩,
          ihr.2.2.2.2.1, fun p₁ hp12 p₂ hp3 hpeq => ?_⟩
        · subst hpeq
          have h1 := (List.mem_filter.mp hp1).2
          have h2 := (List.mem_filter.mp (List.mem_filter.mp ((ihl.2.2.2.2.2 p₁).mp hp2).1).1).2
          rw [h1] at h2; cases h2
        · subst hpeq
          rcases List.mem_append.mp hp12 with hp1 | hp2
          · have h1 := (List.mem_filter.mp hp1).2
            have h3 := (List.mem_filter.mp (List.mem_filter.mp ((ihr.2.2.2.2.2 p₁).mp hp3).1).1).2
            rw [h1] at h3; cases h3
          · have h2 := (List.mem_filter.mp ((ihl.2.2.2.2.2 p₁).mp hp2).1).2
            have h3 := (List.mem_filter.mp ((ihr.2.2.2.2.2 p₁).mp hp3).1).2
            rw [h2] at h3; cases h3
      · intro p
        dsimp only [annotateOBinTree, OBinTree.allOwned, BinBagTree.coversPair]
        rw [List.mem_append, List.mem_append, List.mem_filter,
          ihl.2.2.2.2.2 p, ihr.2.2.2.2.2 p, List.mem_filter, List.mem_filter,
          List.mem_filter, List.mem_filter, Bool.or_eq_true, Bool.or_eq_true]
        constructor
        · rintro ((⟨hp, hf⟩ | ⟨⟨⟨hp, _⟩, _⟩, hl⟩) | ⟨⟨⟨hp, _⟩, _⟩, hr⟩)
          · exact ⟨hp, Or.inl (Or.inl hf)⟩
          · exact ⟨hp, Or.inl (Or.inr hl)⟩
          · exact ⟨hp, Or.inr hr⟩
        · rintro ⟨hp, (hf | hl) | hr⟩
          · exact Or.inl (Or.inl ⟨hp, hf⟩)
          · by_cases hfp : f p = true
            · exact Or.inl (Or.inl ⟨hp, hfp⟩)
            · exact Or.inl (Or.inr ⟨⟨⟨hp, by simp [f, hfp]⟩, hl⟩, hl⟩)
          · by_cases hfp : f p = true
            · exact Or.inl (Or.inl ⟨hp, hfp⟩)
            · by_cases hlp : l.coversPair p.1 p.2 = true
              · exact Or.inl (Or.inr ⟨⟨⟨hp, by simp [f, hfp]⟩, hlp⟩, hlp⟩)
              · exact Or.inr ⟨⟨⟨hp, by simp [f, hfp]⟩, by simp [hlp]⟩, hr⟩

/-- Node validity invariant on `OBinTree`: every bag is duplicate-free of length `≤ B`,
every `owned` list is duplicate-free with endpoints inside its node's bag, and `LocalRI` holds. -/
private def OBinTree.Valid {N : Nat} (B : Nat) : OBinTree N → Prop
  | .leaf b o => b.Nodup ∧ b.length ≤ B ∧ o.Nodup ∧ ∀ p ∈ o, p.1 ∈ b ∧ p.2 ∈ b
  | .unary b o c =>
      b.Nodup ∧ b.length ≤ B ∧ o.Nodup ∧ (∀ p ∈ o, p.1 ∈ b ∧ p.2 ∈ b) ∧ c.Valid B
  | .binary b o l r =>
      b.Nodup ∧ b.length ≤ B ∧ o.Nodup ∧ (∀ p ∈ o, p.1 ∈ b ∧ p.2 ∈ b) ∧ l.Valid B ∧ r.Valid B

private theorem OBinTree.hasVert_of_mem_allOwned {N : Nat} :
    ∀ (t : OBinTree N) (B : Nat), t.Valid B →
      ∀ p ∈ t.allOwned, t.hasVert p.1 = true ∧ t.hasVert p.2 = true
  | .leaf b o, B, hval, p, hp => by
      have h12 := hval.2.2.2 p hp
      dsimp only [OBinTree.hasVert]
      exact ⟨memBool_iff.mpr h12.1, memBool_iff.mpr h12.2⟩
  | .unary b o c, B, hval, p, hp => by
      dsimp only [OBinTree.allOwned] at hp
      dsimp only [OBinTree.hasVert]
      rw [Bool.or_eq_true, Bool.or_eq_true]
      rcases List.mem_append.mp hp with ho | hc
      · have h12 := hval.2.2.2.1 p ho
        exact ⟨Or.inl (memBool_iff.mpr h12.1), Or.inl (memBool_iff.mpr h12.2)⟩
      · have ih := OBinTree.hasVert_of_mem_allOwned c B hval.2.2.2.2 p hc
        exact ⟨Or.inr ih.1, Or.inr ih.2⟩
  | .binary b o l r, B, hval, p, hp => by
      dsimp only [OBinTree.allOwned] at hp
      dsimp only [OBinTree.hasVert]
      simp only [Bool.or_eq_true]
      rcases List.mem_append.mp hp with ho_l | hr
      · rcases List.mem_append.mp ho_l with ho | hl
        · have h12 := hval.2.2.2.1 p ho
          exact ⟨Or.inl (Or.inl (memBool_iff.mpr h12.1)), Or.inl (Or.inl (memBool_iff.mpr h12.2))⟩
        · have ih := OBinTree.hasVert_of_mem_allOwned l B hval.2.2.2.2.1 p hl
          exact ⟨Or.inl (Or.inr ih.1), Or.inl (Or.inr ih.2)⟩
      · have ih := OBinTree.hasVert_of_mem_allOwned r B hval.2.2.2.2.2 p hr
        exact ⟨Or.inr ih.1, Or.inr ih.2⟩

private theorem OBinTree.valid_plug_iff {N : Nat} (B : Nat) (c : OBinCtx N) (h : OBinTree N) :
    (c.plug h).Valid B → h.Valid B := by
  induction c with
  | top => exact id
  | unaryRoot b o c ih =>
      intro hv; exact ih hv.2.2.2.2
  | binLeft b o l r ih =>
      intro hv; exact ih hv.2.2.2.2.1
  | binRight b o l r ih =>
      intro hv; exact ih hv.2.2.2.2.2

/-- Out-degree of vertex `v` in edge set `S : Finset (Fin N × Fin N)`. -/
private def outDeg {N : Nat} (S : Finset (Fin N × Fin N)) (v : Fin N) : Nat :=
  (S.filter fun e => e.1 = v).card

/-- In-degree of vertex `v` in edge set `S : Finset (Fin N × Fin N)`. -/
private def inDeg {N : Nat} (S : Finset (Fin N × Fin N)) (v : Fin N) : Nat :=
  (S.filter fun e => e.2 = v).card

private theorem outDeg_union_disj {N : Nat} {S₁ S₂ : Finset (Fin N × Fin N)}
    (hd : Disjoint S₁ S₂) (v : Fin N) :
    outDeg (S₁ ∪ S₂) v = outDeg S₁ v + outDeg S₂ v := by
  dsimp only [outDeg]
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hd

private theorem inDeg_union_disj {N : Nat} {S₁ S₂ : Finset (Fin N × Fin N)}
    (hd : Disjoint S₁ S₂) (v : Fin N) :
    inDeg (S₁ ∪ S₂) v = inDeg S₁ v + inDeg S₂ v := by
  dsimp only [inDeg]
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hd

private theorem outDeg_eq_zero_of_not_mem {N : Nat} {S : Finset (Fin N × Fin N)} {v : Fin N}
    (h : ∀ e ∈ S, e.1 ≠ v) : outDeg S v = 0 := by
  dsimp only [outDeg]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he
  exact h e he

private theorem inDeg_eq_zero_of_not_mem {N : Nat} {S : Finset (Fin N × Fin N)} {v : Fin N}
    (h : ∀ e ∈ S, e.2 ≠ v) : inDeg S v = 0 := by
  dsimp only [inDeg]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he
  exact h e he

/-- Exhaustive duplicate-free list of all `4^L` bit-pair mask vectors of length `L`. -/
private def allMaskVecs : (L : Nat) → List (Fin L → Fin 2 × Fin 2)
  | 0 => [fun i => Fin.elim0 i]
  | L + 1 =>
      let pairs : List (Fin 2 × Fin 2) := [(0, 0), (0, 1), (1, 0), (1, 1)]
      pairs.flatMap fun p =>
        (allMaskVecs L).map fun f i => Fin.cases p f i

private theorem allMaskVecs_length : ∀ L : Nat, (allMaskVecs L).length = 4 ^ L
  | 0 => rfl
  | L + 1 => by
      dsimp only [allMaskVecs]
      rw [List.length_flatMap]
      simp [allMaskVecs_length L, pow_succ]
      ring

private theorem allMaskVecs_mem :
    ∀ (L : Nat) (f : Fin L → Fin 2 × Fin 2), f ∈ allMaskVecs L
  | 0, f => by
      dsimp only [allMaskVecs]
      exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | L + 1, f => by
      dsimp only [allMaskVecs]
      rw [List.mem_flatMap]
      have hp : f 0 ∈ ([(0, 0), (0, 1), (1, 0), (1, 1)] : List (Fin 2 × Fin 2)) := by
        rcases f 0 with ⟨a, b⟩
        fin_cases a <;> fin_cases b <;> simp
      refine ⟨f 0, hp, List.mem_map.mpr ⟨fun i => f i.succ, allMaskVecs_mem L _, ?_⟩⟩
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl

private theorem allMaskVecs_nodup : ∀ L : Nat, (allMaskVecs L).Nodup
  | 0 => List.nodup_singleton _
  | L + 1 => by
      have hndp : ([(0, 0), (0, 1), (1, 0), (1, 1)] : List (Fin 2 × Fin 2)).Nodup := by decide
      dsimp only [allMaskVecs]
      refine List.nodup_flatMap.mpr ⟨fun p _ => ?_, ?_⟩
      · refine (allMaskVecs_nodup L).map fun f₁ f₂ heq => ?_
        funext j
        exact congrFun heq j.succ
      · rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        refine List.disjoint_left.mpr fun g hg1 hg2 => ?_
        obtain ⟨f₁, _, rfl⟩ := List.mem_map.mp hg1
        obtain ⟨f₂, _, hf2⟩ := List.mem_map.mp hg2
        have h0 := congrFun hf2 0
        dsimp only [Fin.cases_zero] at h0
        exact absurd h0.symm ((List.pairwise_iff_getElem.mp hndp) i j hi hj hij)

/-- Expand a bag mask `m : Fin b.length → Fin 2 × Fin 2` to a total `(out, in)` degree map
on `Fin N` by summing over matching positions in `b` (`= m i` on `b[i]` when `b.Nodup`, `(0,0)` off `b`). -/
private def evalMask {N : Nat} (b : List (Fin N)) (m : Fin b.length → Fin 2 × Fin 2)
    (v : Fin N) : Nat × Nat :=
  (∑ i : Fin b.length, if b[i.1]'i.2 = v then (m i).1.val else 0,
   ∑ i : Fin b.length, if b[i.1]'i.2 = v then (m i).2.val else 0)

private theorem evalMask_eq_zero_of_not_mem {N : Nat} (b : List (Fin N))
    (m : Fin b.length → Fin 2 × Fin 2) {v : Fin N} (hv : v ∉ b) :
    evalMask b m v = (0, 0) := by
  have h0 : ∀ i : Fin b.length, b[i.1]'i.2 ≠ v := fun i heq =>
    hv (heq ▸ List.getElem_mem i.2)
  dsimp only [evalMask]
  simp [h0]

private theorem evalMask_at {N : Nat} {b : List (Fin N)} (hnd : b.Nodup)
    (m : Fin b.length → Fin 2 × Fin 2) (j : Fin b.length) :
    evalMask b m (b[j.1]'j.2) = ((m j).1.val, (m j).2.val) := by
  dsimp only [evalMask]
  have h1 : ∀ k : Fin b.length, (b[k.1]'k.2 = b[j.1]'j.2) ↔ k = j := fun k => by
    constructor
    · intro heq; exact Fin.ext (hnd.getElem_inj_iff.mp heq)
    · intro heq; subst heq; rfl
  congr 1 <;> [simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte];
    simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]]

private theorem evalMask_le_one {N : Nat} {b : List (Fin N)} (hnd : b.Nodup)
    (m : Fin b.length → Fin 2 × Fin 2) (v : Fin N) :
    (evalMask b m v).1 ≤ 1 ∧ (evalMask b m v).2 ≤ 1 := by
  by_cases hv : v ∈ b
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    rw [evalMask_at hnd m ⟨j, hj⟩]
    exact ⟨Nat.lt_succ_iff.mp (m ⟨j, hj⟩).1.isLt, Nat.lt_succ_iff.mp (m ⟨j, hj⟩).2.isLt⟩
  · rw [evalMask_eq_zero_of_not_mem b m hv]
    exact ⟨Nat.zero_le 1, Nat.zero_le 1⟩

private theorem exists_unique_evalMask {N : Nat} {b : List (Fin N)} (hnd : b.Nodup)
    (f : Fin N → Nat × Nat) (hbd : ∀ v ∈ b, (f v).1 ≤ 1 ∧ (f v).2 ≤ 1) :
    ∃! m : Fin b.length → Fin 2 × Fin 2, ∀ v ∈ b, evalMask b m v = f v := by
  let m0 : Fin b.length → Fin 2 × Fin 2 := fun i =>
    let p := f (b[i.1]'i.2)
    have hp := hbd _ (List.getElem_mem i.2)
    (⟨p.1, Nat.lt_succ_of_le hp.1⟩, ⟨p.2, Nat.lt_succ_of_le hp.2⟩)
  refine ⟨m0, fun v hv => ?_, fun m hm => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    rw [evalMask_at hnd m0 ⟨j, hj⟩]
  · funext i
    have hi := hm (b[i.1]'i.2) (List.getElem_mem i.2)
    rw [evalMask_at hnd m i] at hi
    ext <;> [exact congrArg Prod.fst hi; exact congrArg Prod.snd hi]

/-- Target `(out, in)` degree at vertex `v` for a cluster over active vertex set `act` and
root bag `topBag` with boundary mask `sTop`. -/
private def treeTarget {N : Nat} (act : Finset (Fin N)) (topBag : List (Fin N))
    (sTop : Fin N → Nat × Nat) (v : Fin N) : Nat × Nat :=
  if v ∈ topBag then sTop v else if v ∈ act then (1, 1) else (0, 0)

/-- Unified finite-set DP weight over edge subset `edges ⊆ Fin N × Fin N` with active vertex set
`act`, top boundary `(topBag, sTop)`, and hole boundary supply `sHole`. -/
private def evalRegion {R : Type} [CommRing R] {N : Nat}
    (A : Fin N → Fin N → R) (edges : Finset (Fin N × Fin N))
    (act : Finset (Fin N)) (topBag : List (Fin N))
    (sTop sHole : Fin N → Nat × Nat) : R :=
  ∑ S ∈ edges.powerset,
    if ∀ v : Fin N,
        (outDeg S v + (sHole v).1, inDeg S v + (sHole v).2) =
          treeTarget act topBag sTop v
    then ∏ e ∈ S, A e.1 e.2
    else 0

private def OBinTree.vertSet {N : Nat} (t : OBinTree N) : Finset (Fin N) :=
  Finset.univ.filter fun v : Fin N => t.hasVert v = true

private def OBinCtx.vertSet {N : Nat} (c : OBinCtx N) : Finset (Fin N) :=
  Finset.univ.filter fun v : Fin N => c.hasVert v = true

private def addDegMask {N : Nat} (f g : Fin N → Nat × Nat) (v : Fin N) : Nat × Nat :=
  ((f v).1 + (g v).1, (f v).2 + (g v).2)

private theorem evalRegion_split_both {R : Type} [CommRing R] {N : Nat}
    (A : Fin N → Fin N → R)
    (E₁ E₂ : Finset (Fin N × Fin N)) (hdisj : Disjoint E₁ E₂)
    (act₁ act₂ : Finset (Fin N))
    (topBag midBag : List (Fin N)) (hmid_nd : midBag.Nodup)
    (hmid_sub : ∀ v ∈ midBag, v ∈ act₂)
    (htop_sub : ∀ v ∈ topBag, v ∈ act₁ ∨ v ∈ midBag)
    (hri : ∀ v : Fin N, v ∈ act₁ → v ∈ act₂ → v ∈ midBag)
    (he₁ : ∀ e ∈ E₁, e.1 ∈ act₁ ∧ e.2 ∈ act₁)
    (he₂ : ∀ e ∈ E₂, e.1 ∈ act₂ ∧ e.2 ∈ act₂)
    (sTop sHole₁ sHole₂ : Fin N → Nat × Nat)
    (htop_bd : ∀ v : Fin N, v ∈ topBag → (sTop v).1 ≤ 1 ∧ (sTop v).2 ≤ 1)
    (hhole₁_off : ∀ v : Fin N, v ∉ act₁ → sHole₁ v = (0, 0))
    (hhole₂_off : ∀ v : Fin N, v ∉ act₂ → sHole₂ v = (0, 0)) :
    evalRegion A (E₁ ∪ E₂) (act₁ ∪ act₂) topBag sTop (addDegMask sHole₁ sHole₂) =
      ∑ m ∈ (allMaskVecs midBag.length).toFinset,
        evalRegion A E₁ (act₁ ∪ midBag.toFinset) topBag sTop (addDegMask (evalMask midBag m) sHole₁) *
          evalRegion A E₂ act₂ midBag (evalMask midBag m) sHole₂ := by
  dsimp only [evalRegion]
  have hbij :
      (∑ S ∈ (E₁ ∪ E₂).powerset,
        if ∀ v : Fin N,
            (outDeg S v + (addDegMask sHole₁ sHole₂ v).1,
             inDeg S v + (addDegMask sHole₁ sHole₂ v).2) =
              treeTarget (act₁ ∪ act₂) topBag sTop v
        then ∏ e ∈ S, A e.1 e.2 else 0) =
      ∑ p ∈ E₁.powerset ×ˢ E₂.powerset,
        if ∀ v : Fin N,
            (outDeg p.1 v + outDeg p.2 v + (addDegMask sHole₁ sHole₂ v).1,
             inDeg p.1 v + inDeg p.2 v + (addDegMask sHole₁ sHole₂ v).2) =
              treeTarget (act₁ ∪ act₂) topBag sTop v
        then (∏ e ∈ p.1, A e.1 e.2) * (∏ e ∈ p.2, A e.1 e.2) else 0 := by
    refine Finset.sum_bij (fun S _ => (S ∩ E₁, S ∩ E₂)) ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
      exact ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      have hs₁ := Finset.mem_powerset.mp hS₁
      have hs₂ := Finset.mem_powerset.mp hS₂
      have h1 : S₁ = (S₁ ∩ E₁) ∪ (S₁ ∩ E₂) := by
        rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hs₁]
      have h2 : S₂ = (S₂ ∩ E₁) ∪ (S₂ ∩ E₂) := by
        rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hs₂]
      rw [h1, h2, (Prod.mk.inj heq).1, (Prod.mk.inj heq).2]
    · rintro ⟨S₁, S₂⟩ hp
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
      refine ⟨S₁ ∪ S₂, Finset.mem_powerset.mpr (Finset.union_subset_union hp.1 hp.2), ?_⟩
      have hd12 : Disjoint S₁ E₂ := Disjoint.mono_left hp.1 hdisj
      have hd21 : Disjoint S₂ E₁ := Disjoint.mono_left hp.2 hdisj.symm
      ext x
      · constructor
        · intro hx
          rcases Finset.mem_inter.mp hx with ⟨hxu, hxE1⟩
          rcases Finset.mem_union.mp hxu with hx1 | hx2
          · exact hx1
          · exact absurd hxE1 (Finset.disjoint_left.mp hd21 hx2)
        · intro hx; exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hx, hp.1 hx⟩
      · constructor
        · intro hx
          rcases Finset.mem_inter.mp hx with ⟨hxu, hxE2⟩
          rcases Finset.mem_union.mp hxu with hx1 | hx2
          · exact absurd hxE2 (Finset.disjoint_left.mp hd12 hx1)
          · exact hx2
        · intro hx; exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hx, hp.2 hx⟩
    · intro S hS
      have hs := Finset.mem_powerset.mp hS
      have hdecomp : S = (S ∩ E₁) ∪ (S ∩ E₂) := by
        rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hs]
      have hd12 : Disjoint (S ∩ E₁) (S ∩ E₂) :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj
      have hpr : ∏ e ∈ S, A e.1 e.2 = (∏ e ∈ S ∩ E₁, A e.1 e.2) * (∏ e ∈ S ∩ E₂, A e.1 e.2) := by
        conv_lhs => rw [hdecomp]
        exact Finset.prod_union hd12
      have hout : ∀ v, outDeg S v = outDeg (S ∩ E₁) v + outDeg (S ∩ E₂) v := fun v => by
        conv_lhs => rw [hdecomp]
        exact outDeg_union_disj hd12 v
      have hin : ∀ v, inDeg S v = inDeg (S ∩ E₁) v + inDeg (S ∩ E₂) v := fun v => by
        conv_lhs => rw [hdecomp]
        exact inDeg_union_disj hd12 v
      simp_rw [hout, hin, hpr]
  rw [hbij]
  have hrhs :
      (∑ m ∈ (allMaskVecs midBag.length).toFinset,
        (∑ S₁ ∈ E₁.powerset,
          if ∀ v : Fin N,
              (outDeg S₁ v + (addDegMask (evalMask midBag m) sHole₁ v).1,
               inDeg S₁ v + (addDegMask (evalMask midBag m) sHole₁ v).2) =
                treeTarget (act₁ ∪ midBag.toFinset) topBag sTop v
          then ∏ e ∈ S₁, A e.1 e.2 else 0) *
        (∑ S₂ ∈ E₂.powerset,
          if ∀ v : Fin N,
              (outDeg S₂ v + (sHole₂ v).1, inDeg S₂ v + (sHole₂ v).2) =
                treeTarget act₂ midBag (evalMask midBag m) v
          then ∏ e ∈ S₂, A e.1 e.2 else 0)) =
      ∑ p ∈ E₁.powerset ×ˢ E₂.powerset,
        ∑ m ∈ (allMaskVecs midBag.length).toFinset,
          (if (∀ v : Fin N,
              (outDeg p.1 v + (addDegMask (evalMask midBag m) sHole₁ v).1,
               inDeg p.1 v + (addDegMask (evalMask midBag m) sHole₁ v).2) =
                treeTarget (act₁ ∪ midBag.toFinset) topBag sTop v) ∧
              (∀ v : Fin N,
              (outDeg p.2 v + (sHole₂ v).1, inDeg p.2 v + (sHole₂ v).2) =
                treeTarget act₂ midBag (evalMask midBag m) v)
           then (∏ e ∈ p.1, A e.1 e.2) * (∏ e ∈ p.2, A e.1 e.2) else 0) := by
    have hmul_sum : ∀ m : Fin midBag.length → Fin 2 × Fin 2,
        (∑ S₁ ∈ E₁.powerset,
          if ∀ v : Fin N,
              (outDeg S₁ v + (addDegMask (evalMask midBag m) sHole₁ v).1,
               inDeg S₁ v + (addDegMask (evalMask midBag m) sHole₁ v).2) =
                treeTarget (act₁ ∪ midBag.toFinset) topBag sTop v
          then ∏ e ∈ S₁, A e.1 e.2 else 0) *
        (∑ S₂ ∈ E₂.powerset,
          if ∀ v : Fin N,
              (outDeg S₂ v + (sHole₂ v).1, inDeg S₂ v + (sHole₂ v).2) =
                treeTarget act₂ midBag (evalMask midBag m) v
          then ∏ e ∈ S₂, A e.1 e.2 else 0) =
        ∑ p ∈ E₁.powerset ×ˢ E₂.powerset,
          if (∀ v : Fin N,
              (outDeg p.1 v + (addDegMask (evalMask midBag m) sHole₁ v).1,
               inDeg p.1 v + (addDegMask (evalMask midBag m) sHole₁ v).2) =
                treeTarget (act₁ ∪ midBag.toFinset) topBag sTop v) ∧
             (∀ v : Fin N,
              (outDeg p.2 v + (sHole₂ v).1, inDeg p.2 v + (sHole₂ v).2) =
                treeTarget act₂ midBag (evalMask midBag m) v)
          then (∏ e ∈ p.1, A e.1 e.2) * (∏ e ∈ p.2, A e.1 e.2) else 0 := by
      intro m
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases h1 : ∀ v : Fin N,
          (outDeg p.1 v + (addDegMask (evalMask midBag m) sHole₁ v).1,
           inDeg p.1 v + (addDegMask (evalMask midBag m) sHole₁ v).2) =
            treeTarget (act₁ ∪ midBag.toFinset) topBag sTop v
      · by_cases h2 : ∀ v : Fin N,
            (outDeg p.2 v + (sHole₂ v).1, inDeg p.2 v + (sHole₂ v).2) =
              treeTarget act₂ midBag (evalMask midBag m) v
        · simp [h1, h2]
        · simp [h1, h2]
      · simp [h1]
    simp_rw [hmul_sum]
    exact Finset.sum_comm
  rw [hrhs]
  refine Finset.sum_congr rfl fun ⟨S₁, S₂⟩ hp => ?_
  rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
  have hs1_off : ∀ v : Fin N, v ∉ act₁ → outDeg S₁ v = 0 ∧ inDeg S₁ v = 0 := fun v hv =>
    ⟨outDeg_eq_zero_of_not_mem fun e he he1 => hv (he1 ▸ (he₁ e (hp.1 he)).1),
     inDeg_eq_zero_of_not_mem fun e he he2 => hv (he2 ▸ (he₁ e (hp.1 he)).2)⟩
  have hs2_off : ∀ v : Fin N, v ∉ act₂ → outDeg S₂ v = 0 ∧ inDeg S₂ v = 0 := fun v hv =>
    ⟨outDeg_eq_zero_of_not_mem fun e he he1 => hv (he1 ▸ (he₂ e (hp.2 he)).1),
     inDeg_eq_zero_of_not_mem fun e he he2 => hv (he2 ▸ (he₂ e (hp.2 he)).2)⟩
  have htarget_bd : ∀ v : Fin N,
      (treeTarget (act₁ ∪ act₂) topBag sTop v).1 ≤ 1 ∧
      (treeTarget (act₁ ∪ act₂) topBag sTop v).2 ≤ 1 := fun v => by
    dsimp only [treeTarget]
    split_ifs with hv1
    · exact htop_bd v hv1
    · exact ⟨le_refl 1, le_refl 1⟩
    · exact ⟨Nat.zero_le 1, Nat.zero_le 1⟩
  by_cases hcond : ∀ v : Fin N,
      (outDeg S₁ v + outDeg S₂ v + (addDegMask sHole₁ sHole₂ v).1,
       inDeg S₁ v + inDeg S₂ v + (addDegMask sHole₁ sHole₂ v).2) =
        treeTarget (act₁ ∪ act₂) topBag sTop v
  · simp only [hcond]
    let f2 : Fin N → Nat × Nat := fun v =>
      (outDeg S₂ v + (sHole₂ v).1, inDeg S₂ v + (sHole₂ v).2)
    have hf2_bd : ∀ v ∈ midBag, (f2 v).1 ≤ 1 ∧ (f2 v).2 ≤ 1 := fun v _ => by
      have hv := hcond v
      have htb := htarget_bd v
      have h1 : (f2 v).1 ≤ (treeTarget (act₁ ∪ act₂) topBag sTop v).1 := by
        dsimp only [f2, addDegMask] at hv ⊢; rw [← congrArg Prod.fst hv]; omega
      have h2 : (f2 v).2 ≤ (treeTarget (act₁ ∪ act₂) topBag sTop v).2 := by
        dsimp only [f2, addDegMask] at hv ⊢; rw [← congrArg Prod.snd hv]; omega
      exact ⟨h1.trans htb.1, h2.trans htb.2⟩
    obtain ⟨m₀, hm₀, hm₀_uniq⟩ := exists_unique_evalMask hmid_nd f2 hf2_bd
    have hm₀_mem : m₀ ∈ (allMaskVecs midBag.length).toFinset :=
      List.mem_toFinset.mpr (allMaskVecs_mem _ m₀)
    have hsplit_ok : ∀ m : Fin midBag.length → Fin 2 × Fin 2,
        ((∀ v : Fin N,
            (outDeg S₁ v + (addDegMask (evalMask midBag m) sHole₁ v).1,
             inDeg S₁ v + (addDegMask (evalMask midBag m) sHole₁ v).2) =
              treeTarget (act₁ ∪ midBag.toFinset) topBag sTop v) ∧
         (∀ v : Fin N,
            (outDeg S₂ v + (sHole₂ v).1, inDeg S₂ v + (sHole₂ v).2) =
              treeTarget act₂ midBag (evalMask midBag m) v)) ↔ m = m₀ := by
      intro m
      constructor
      · intro ⟨_, h2⟩
        apply hm₀_uniq m
        intro v hv
        have := h2 v
        dsimp only [treeTarget] at this
        simp only [hv, ↓reduceIte] at this
        exact this.symm
      · intro hmeq; subst hmeq
        refine ⟨fun v => ?_, fun v => ?_⟩
        · dsimp only [addDegMask]
          by_cases hvm : v ∈ midBag
          · rw [hm₀ v hvm]
            have hc := hcond v
            dsimp only [f2, addDegMask, treeTarget] at hc ⊢
            have hv1 : v ∈ act₁ ∪ act₂ := Finset.mem_union_right _ (hmid_sub v hvm)
            have hv1' : v ∈ act₁ ∪ midBag.toFinset :=
              Finset.mem_union_right _ (List.mem_toFinset.mpr hvm)
            by_cases ht : v ∈ topBag
            · simp only [ht, ↓reduceIte] at hc ⊢
              rw [← hc]; ext <;> dsimp only <;> omega
            · simp only [ht, ↓reduceIte, hv1, hv1'] at hc ⊢
              rw [← hc]; ext <;> dsimp only <;> omega
          · rw [evalMask_eq_zero_of_not_mem midBag m hvm]
            have hc := hcond v
            by_cases hva2 : v ∈ act₂
            · have hva1 : v ∉ act₁ := fun ha1 => hvm (hri v ha1 hva2)
              have hntop : v ∉ topBag := fun ht => (htop_sub v ht).elim hva1 hvm
              have hs1z := hs1_off v hva1
              have h10 := hhole₁_off v hva1
              dsimp only [treeTarget]
              simp only [hntop, ↓reduceIte, Finset.mem_union, hva1, List.mem_toFinset, hvm, or_self]
              simp [hs1z.1, hs1z.2, h10]
            · have h21 := (hs2_off v hva2).1
              have h22 := (hs2_off v hva2).2
              have h23 := hhole₂_off v hva2
              dsimp only [addDegMask, treeTarget] at hc ⊢
              simp only [h21, h22, h23] at hc
              by_cases ht : v ∈ topBag
              · simp only [ht, ↓reduceIte] at hc ⊢
                rw [← hc]; ext <;> dsimp only <;> omega
              · simp only [ht, ↓reduceIte] at hc ⊢
                by_cases hva1 : v ∈ act₁
                · simp only [Finset.mem_union, hva1, true_or, ↓reduceIte] at hc ⊢
                  rw [← hc]; ext <;> dsimp only <;> omega
                · simp only [Finset.mem_union, hva1, hva2, List.mem_toFinset, hvm,
                    or_self, ↓reduceIte] at hc ⊢
                  rw [← hc]; ext <;> dsimp only <;> omega
        · by_cases hvm : v ∈ midBag
          · dsimp only [treeTarget]
            simp only [hvm, ↓reduceIte]
            exact (hm₀ v hvm).symm
          · have hc := hcond v
            by_cases hva2 : v ∈ act₂
            · have hva1 : v ∉ act₁ := fun ha1 => hvm (hri v ha1 hva2)
              have hntop : v ∉ topBag := fun ht => (htop_sub v ht).elim hva1 hvm
              have hs1z := hs1_off v hva1
              have h10 := hhole₁_off v hva1
              dsimp only [addDegMask, treeTarget] at hc ⊢
              simp only [hntop, ↓reduceIte, Finset.mem_union, hva2, or_true, hvm] at hc ⊢
              simpa [hs1z.1, hs1z.2, h10] using hc
            · have h21 := (hs2_off v hva2).1
              have h22 := (hs2_off v hva2).2
              have h23 := hhole₂_off v hva2
              dsimp only [treeTarget]
              simp only [hvm, ↓reduceIte, hva2]
              simp [h21, h22, h23]
    symm
    trans (if (∀ v : Fin N,
        (outDeg S₁ v + (addDegMask (evalMask midBag m₀) sHole₁ v).1,
         inDeg S₁ v + (addDegMask (evalMask midBag m₀) sHole₁ v).2) =
          treeTarget (act₁ ∪ midBag.toFinset) topBag sTop v) ∧
        (∀ v : Fin N,
          (outDeg S₂ v + (sHole₂ v).1, inDeg S₂ v + (sHole₂ v).2) =
            treeTarget act₂ midBag (evalMask midBag m₀) v)
      then (∏ e ∈ S₁, A e.1 e.2) * (∏ e ∈ S₂, A e.1 e.2) else 0)
    · refine Finset.sum_eq_single_of_mem m₀ hm₀_mem ?_
      intro m _ hne
      have hf : ¬ ((∀ v : Fin N,
          (outDeg S₁ v + (addDegMask (evalMask midBag m) sHole₁ v).1,
           inDeg S₁ v + (addDegMask (evalMask midBag m) sHole₁ v).2) =
            treeTarget (act₁ ∪ midBag.toFinset) topBag sTop v) ∧
          (∀ v : Fin N,
            (outDeg S₂ v + (sHole₂ v).1, inDeg S₂ v + (sHole₂ v).2) =
              treeTarget act₂ midBag (evalMask midBag m) v)) := fun h => hne ((hsplit_ok m).mp h)
      simp [hf]
    · have hpos := (hsplit_ok m₀).mpr rfl
      simp [hpos]
  · simp only [hcond, ↓reduceIte]
    symm
    apply Finset.sum_eq_zero
    intro m _
    have hf : ¬ ((∀ v : Fin N,
        (outDeg S₁ v + (addDegMask (evalMask midBag m) sHole₁ v).1,
         inDeg S₁ v + (addDegMask (evalMask midBag m) sHole₁ v).2) =
          treeTarget (act₁ ∪ midBag.toFinset) topBag sTop v) ∧
        (∀ v : Fin N,
          (outDeg S₂ v + (sHole₂ v).1, inDeg S₂ v + (sHole₂ v).2) =
            treeTarget act₂ midBag (evalMask midBag m) v)) := by
      rintro ⟨h1, h2⟩
      apply hcond
      intro v
      have h1v := h1 v
      have h2v := h2 v
      dsimp only [addDegMask] at h1v ⊢
      by_cases hvm : v ∈ midBag
      · dsimp only [treeTarget] at h1v h2v ⊢
        simp only [hvm, ↓reduceIte] at h2v
        have hhv : v ∈ act₁ ∪ act₂ := Finset.mem_union_right _ (hmid_sub v hvm)
        have hhv' : v ∈ act₁ ∪ midBag.toFinset := Finset.mem_union_right _ (List.mem_toFinset.mpr hvm)
        by_cases ht : v ∈ topBag
        · simp only [ht, ↓reduceIte] at h1v ⊢
          have h1f := congrArg Prod.fst h1v; have h1s := congrArg Prod.snd h1v
          have h2f := congrArg Prod.fst h2v; have h2s := congrArg Prod.snd h2v
          dsimp only at h1f h1s h2f h2s
          ext <;> dsimp only <;> omega
        · simp only [ht, ↓reduceIte, hhv', hhv] at h1v ⊢
          have h1f := congrArg Prod.fst h1v; have h1s := congrArg Prod.snd h1v
          have h2f := congrArg Prod.fst h2v; have h2s := congrArg Prod.snd h2v
          dsimp only at h1f h1s h2f h2s
          ext <;> dsimp only <;> omega
      · rw [evalMask_eq_zero_of_not_mem midBag m hvm] at h1v
        dsimp only [treeTarget] at h1v h2v ⊢
        simp only [hvm, ↓reduceIte] at h2v
        by_cases hva2 : v ∈ act₂
        · have hva1 : v ∉ act₁ := fun ha1 => hvm (hri v ha1 hva2)
          have hntop : v ∉ topBag := fun ht => (htop_sub v ht).elim hva1 hvm
          have hs1z := hs1_off v hva1
          have h10 := hhole₁_off v hva1
          simp only [hva2, ↓reduceIte] at h2v
          simp only [hntop, ↓reduceIte, Finset.mem_union, hva2, or_true]
          have h2f := congrArg Prod.fst h2v; have h2s := congrArg Prod.snd h2v
          dsimp only at h2f h2s
          ext <;> dsimp only <;> simp [hs1z.1, hs1z.2, h10] <;> omega
        · have h21 := (hs2_off v hva2).1
          have h22 := (hs2_off v hva2).2
          have h23 := hhole₂_off v hva2
          simp only [h21, h22, h23, Nat.add_zero]
          by_cases ht : v ∈ topBag
          · simp only [ht, ↓reduceIte] at h1v ⊢
            have h1f := congrArg Prod.fst h1v; have h1s := congrArg Prod.snd h1v
            dsimp only at h1f h1s; ext <;> dsimp only <;> omega
          · simp only [ht, ↓reduceIte] at h1v ⊢
            by_cases hva1 : v ∈ act₁
            · simp only [Finset.mem_union, hva1, true_or, ↓reduceIte] at h1v ⊢
              have h1f := congrArg Prod.fst h1v; have h1s := congrArg Prod.snd h1v
              dsimp only at h1f h1s; ext <;> dsimp only <;> omega
            · simp only [Finset.mem_union, hva1, hva2, or_self, ↓reduceIte,
                List.mem_toFinset, hvm] at h1v ⊢
              have h1f := congrArg Prod.fst h1v; have h1s := congrArg Prod.snd h1v
              dsimp only at h1f h1s; ext <;> dsimp only <;> omega
    simp only [hf, ↓reduceIte]

private theorem evalRegion_split {R : Type} [CommRing R] {N : Nat}
    (A : Fin N → Fin N → R)
    (E₁ E₂ : Finset (Fin N × Fin N)) (hdisj : Disjoint E₁ E₂)
    (act₁ act₂ : Finset (Fin N))
    (topBag midBag : List (Fin N)) (hmid_nd : midBag.Nodup)
    (hmid_sub : ∀ v ∈ midBag, v ∈ act₂)
    (htop_sub : ∀ v ∈ topBag, v ∈ act₁ ∨ v ∈ midBag)
    (hri : ∀ v : Fin N, v ∈ act₁ → v ∈ act₂ → v ∈ midBag)
    (he₁ : ∀ e ∈ E₁, e.1 ∈ act₁ ∧ e.2 ∈ act₁)
    (he₂ : ∀ e ∈ E₂, e.1 ∈ act₂ ∧ e.2 ∈ act₂)
    (sTop sHole : Fin N → Nat × Nat)
    (htop_bd : ∀ v : Fin N, v ∈ topBag → (sTop v).1 ≤ 1 ∧ (sTop v).2 ≤ 1)
    (hhole_off : ∀ v : Fin N, v ∉ act₂ → sHole v = (0, 0)) :
    evalRegion A (E₁ ∪ E₂) (act₁ ∪ act₂) topBag sTop sHole =
      ∑ m ∈ (allMaskVecs midBag.length).toFinset,
        evalRegion A E₁ (act₁ ∪ midBag.toFinset) topBag sTop (evalMask midBag m) *
          evalRegion A E₂ act₂ midBag (evalMask midBag m) sHole := by
  have h := evalRegion_split_both A E₁ E₂ hdisj act₁ act₂ topBag midBag hmid_nd hmid_sub
    htop_sub hri he₁ he₂ sTop (fun _ => (0, 0)) sHole htop_bd (fun _ _ => rfl) hhole_off
  have haddL : addDegMask (fun _ => (0, 0)) sHole = sHole :=
    funext fun v => Prod.ext (Nat.zero_add _) (Nat.zero_add _)
  have haddR : ∀ f : Fin N → Nat × Nat, addDegMask f (fun _ => (0, 0)) = f := fun f =>
    funext fun v => Prod.ext (Nat.add_zero _) (Nat.add_zero _)
  rw [haddL] at h
  simpa only [haddR] using h

private def evalDP0 {R : Type} [CommRing R] {N : Nat}
    (A : Fin N → Fin N → R) (t : OBinTree N) (sTop : Fin N → Nat × Nat) : R :=
  evalRegion A t.allOwned.toFinset t.vertSet t.bag sTop (fun _ => (0, 0))

private def evalDP1 {R : Type} [CommRing R] {N : Nat}
    (A : Fin N → Fin N → R) (c : OBinCtx N) (hBag : List (Fin N))
    (sTop sHole : Fin N → Nat × Nat) : R :=
  evalRegion A c.allOwned.toFinset (c.vertSet ∪ hBag.toFinset) (c.bag hBag) sTop sHole

private theorem OBinTree.allOwned_disjoint_plug {N : Nat}
    (c : OBinCtx N) (h : OBinTree N) (hnd : (c.plug h).allOwned.Nodup) :
    Disjoint c.allOwned.toFinset h.allOwned.toFinset ∧
    (c.plug h).allOwned.toFinset = c.allOwned.toFinset ∪ h.allOwned.toFinset := by
  have hp := OBinCtx.allOwned_plug_perm c h
  have hnd2 := (hp.nodup_iff).mp hnd
  rw [List.nodup_append] at hnd2
  refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
  · intro x hx1 hx2
    exact hnd2.2.2 x (List.mem_toFinset.mp hx1) x (List.mem_toFinset.mp hx2) rfl
  · ext x
    rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset, List.mem_toFinset,
      hp.mem_iff, List.mem_append]

private theorem OBinCtx.allOwned_disjoint_compose {N : Nat}
    (c₁ c₂ : OBinCtx N) (hnd : (c₁.compose c₂).allOwned.Nodup) :
    Disjoint c₁.allOwned.toFinset c₂.allOwned.toFinset ∧
    (c₁.compose c₂).allOwned.toFinset = c₁.allOwned.toFinset ∪ c₂.allOwned.toFinset := by
  have hp := OBinCtx.allOwned_compose_perm c₁ c₂
  have hnd2 := (hp.nodup_iff).mp hnd
  rw [List.nodup_append] at hnd2
  refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
  · intro x hx1 hx2
    exact hnd2.2.2 x (List.mem_toFinset.mp hx1) x (List.mem_toFinset.mp hx2) rfl
  · ext x
    rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset, List.mem_toFinset,
      hp.mem_iff, List.mem_append]

private theorem OBinCtx.vertSet_plug {N : Nat} (c : OBinCtx N) (h : OBinTree N) :
    (c.plug h).vertSet = c.vertSet ∪ h.vertSet := by
  ext v
  simp only [OBinTree.vertSet, OBinCtx.vertSet, Finset.mem_union, Finset.mem_filter,
    Finset.mem_univ, true_and, OBinCtx.hasVert_plug, Bool.or_eq_true]

private theorem OBinCtx.vertSet_compose {N : Nat} (c₁ c₂ : OBinCtx N) :
    (c₁.compose c₂).vertSet = c₁.vertSet ∪ c₂.vertSet := by
  ext v
  simp only [OBinCtx.vertSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    OBinCtx.hasVert_compose, Bool.or_eq_true]

private theorem OBinTree.bag_subset_vertSet {N : Nat} (t : OBinTree N) :
    ∀ v ∈ t.bag, v ∈ t.vertSet := by
  intro v hv
  simp only [OBinTree.vertSet, Finset.mem_filter, Finset.mem_univ, true_and]
  cases t <;> simp only [OBinTree.bag] at hv <;> simp [OBinTree.hasVert, memBool_iff.mpr hv]

private theorem OBinCtx.bag_subset_vertSet {N : Nat} (c : OBinCtx N) (hBag : List (Fin N)) :
    ∀ v ∈ c.bag hBag, v ∈ c.vertSet ∪ hBag.toFinset := by
  intro v hv
  cases c with
  | top => exact Finset.mem_union_right _ (List.mem_toFinset.mpr hv)
  | unaryRoot b _ _ =>
      dsimp only [OBinCtx.bag] at hv
      exact Finset.mem_union_left _ (by simp [OBinCtx.vertSet, OBinCtx.hasVert, memBool_iff.mpr hv])
  | binLeft b _ _ _ =>
      dsimp only [OBinCtx.bag] at hv
      exact Finset.mem_union_left _ (by simp [OBinCtx.vertSet, OBinCtx.hasVert, memBool_iff.mpr hv])
  | binRight b _ _ _ =>
      dsimp only [OBinCtx.bag] at hv
      exact Finset.mem_union_left _ (by simp [OBinCtx.vertSet, OBinCtx.hasVert, memBool_iff.mpr hv])

private theorem OBinTree.valid_of_allOwned_mem {N : Nat} (B : Nat) (t : OBinTree N) (hv : t.Valid B) :
    ∀ e ∈ t.allOwned.toFinset, e.1 ∈ t.vertSet ∧ e.2 ∈ t.vertSet := fun e he => by
  have hmem := OBinTree.hasVert_of_mem_allOwned t B hv e (List.mem_toFinset.mp he)
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem.1⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem.2⟩⟩

private theorem OBinCtx.valid_of_allOwned_mem {N : Nat} (B : Nat) :
    ∀ c : OBinCtx N, ∀ h : OBinTree N, (c.plug h).Valid B →
      ∀ e ∈ c.allOwned.toFinset, e.1 ∈ c.vertSet ∧ e.2 ∈ c.vertSet
  | .top, _, _, e, he => by simp [OBinCtx.allOwned] at he
  | .unaryRoot b o c, h, hv, e, he => by
      dsimp only [OBinCtx.plug, OBinTree.Valid] at hv
      dsimp only [OBinCtx.allOwned] at he
      rw [List.mem_toFinset, List.mem_append] at he
      rcases he with ho | hc
      · have h12 := hv.2.2.2.1 e ho
        simp only [OBinCtx.vertSet, Finset.mem_filter, Finset.mem_univ, true_and, OBinCtx.hasVert,
          Bool.or_eq_true, memBool_iff]
        exact ⟨Or.inl h12.1, Or.inl h12.2⟩
      · have hsub := OBinCtx.valid_of_allOwned_mem B c h hv.2.2.2.2 e (List.mem_toFinset.mpr hc)
        simp only [OBinCtx.vertSet, Finset.mem_filter, Finset.mem_univ, true_and, OBinCtx.hasVert,
          Bool.or_eq_true] at hsub ⊢
        exact ⟨Or.inr hsub.1, Or.inr hsub.2⟩
  | .binLeft b o l r, h, hv, e, he => by
      dsimp only [OBinCtx.plug, OBinTree.Valid] at hv
      dsimp only [OBinCtx.allOwned] at he
      rw [List.mem_toFinset, List.mem_append, List.mem_append] at he
      simp only [OBinCtx.vertSet, Finset.mem_filter, Finset.mem_univ, true_and, OBinCtx.hasVert,
        Bool.or_eq_true, memBool_iff]
      rcases he with (ho | hl) | hr
      · have h12 := hv.2.2.2.1 e ho
        exact ⟨Or.inl (Or.inl h12.1), Or.inl (Or.inl h12.2)⟩
      · have hsub := OBinCtx.valid_of_allOwned_mem B l h hv.2.2.2.2.1 e (List.mem_toFinset.mpr hl)
        simp only [OBinCtx.vertSet, Finset.mem_filter, Finset.mem_univ, true_and] at hsub
        exact ⟨Or.inl (Or.inr hsub.1), Or.inl (Or.inr hsub.2)⟩
      · have hsub := OBinTree.valid_of_allOwned_mem B r hv.2.2.2.2.2 e (List.mem_toFinset.mpr hr)
        simp only [OBinTree.vertSet, Finset.mem_filter, Finset.mem_univ, true_and] at hsub
        exact ⟨Or.inr hsub.1, Or.inr hsub.2⟩
  | .binRight b o l r, h, hv, e, he => by
      dsimp only [OBinCtx.plug, OBinTree.Valid] at hv
      dsimp only [OBinCtx.allOwned] at he
      rw [List.mem_toFinset, List.mem_append, List.mem_append] at he
      simp only [OBinCtx.vertSet, Finset.mem_filter, Finset.mem_univ, true_and, OBinCtx.hasVert,
        Bool.or_eq_true, memBool_iff]
      rcases he with (ho | hl) | hr
      · have h12 := hv.2.2.2.1 e ho
        exact ⟨Or.inl (Or.inl h12.1), Or.inl (Or.inl h12.2)⟩
      · have hsub := OBinTree.valid_of_allOwned_mem B l hv.2.2.2.2.1 e (List.mem_toFinset.mpr hl)
        simp only [OBinTree.vertSet, Finset.mem_filter, Finset.mem_univ, true_and] at hsub
        exact ⟨Or.inl (Or.inr hsub.1), Or.inl (Or.inr hsub.2)⟩
      · have hsub := OBinCtx.valid_of_allOwned_mem B r h hv.2.2.2.2.2 e (List.mem_toFinset.mpr hr)
        simp only [OBinCtx.vertSet, Finset.mem_filter, Finset.mem_univ, true_and] at hsub
        exact ⟨Or.inr hsub.1, Or.inr hsub.2⟩

private theorem OBinTree.bag_nodup_of_valid {N : Nat} (B : Nat) :
    ∀ t : OBinTree N, t.Valid B → t.bag.Nodup
  | .leaf _ _, hv => hv.1
  | .unary _ _ _, hv => hv.1
  | .binary _ _ _ _, hv => hv.1

private theorem evalDP0_plug {R : Type} [CommRing R] {N : Nat} (B : Nat)
    (A : Fin N → Fin N → R) (c : OBinCtx N) (h : OBinTree N)
    (hval : (c.plug h).Valid B) (hnd : (c.plug h).allOwned.Nodup)
    (hri : ∀ v : Fin N, (c.plug h).LocalRI v)
    (sTop : Fin N → Nat × Nat) (htop_bd : ∀ v ∈ (c.plug h).bag, (sTop v).1 ≤ 1 ∧ (sTop v).2 ≤ 1) :
    evalDP0 A (c.plug h) sTop =
      ∑ m ∈ (allMaskVecs h.bag.length).toFinset,
        evalDP1 A c h.bag sTop (evalMask h.bag m) * evalDP0 A h (evalMask h.bag m) := by
  have hh_val := OBinTree.valid_plug_iff B c h hval
  have hdisj := OBinTree.allOwned_disjoint_plug c h hnd
  dsimp only [evalDP0, evalDP1]
  rw [hdisj.2, OBinCtx.vertSet_plug, OBinCtx.bag_plug]
  exact evalRegion_split A c.allOwned.toFinset h.allOwned.toFinset hdisj.1
    c.vertSet h.vertSet (c.bag h.bag) h.bag (OBinTree.bag_nodup_of_valid B h hh_val)
    (OBinTree.bag_subset_vertSet h)
    (fun v hv => by
      cases c with
      | top => exact Or.inr hv
      | unaryRoot b _ _ =>
          dsimp only [OBinCtx.bag] at hv
          exact Or.inl (by simp [OBinCtx.vertSet, OBinCtx.hasVert, memBool_iff.mpr hv])
      | binLeft b _ _ _ =>
          dsimp only [OBinCtx.bag] at hv
          exact Or.inl (by simp [OBinCtx.vertSet, OBinCtx.hasVert, memBool_iff.mpr hv])
      | binRight b _ _ _ =>
          dsimp only [OBinCtx.bag] at hv
          exact Or.inl (by simp [OBinCtx.vertSet, OBinCtx.hasVert, memBool_iff.mpr hv]))
    (fun v hc_v hh_v => by
      by_contra hnb
      simp only [OBinTree.vertSet, OBinCtx.vertSet, Finset.mem_filter, Finset.mem_univ, true_and] at hc_v hh_v
      have h0 := (OBinCtx.localRI_plug v c h (hri v)).2 hh_v hnb
      rw [h0] at hc_v; cases hc_v)
    (OBinCtx.valid_of_allOwned_mem B c h hval)
    (OBinTree.valid_of_allOwned_mem B h hh_val)
    sTop (fun _ => (0, 0))
    (by simpa [OBinCtx.bag_plug] using htop_bd)
    (fun _ _ => rfl)

private theorem evalDP1_compose {R : Type} [CommRing R] {N : Nat} (B : Nat)
    (A : Fin N → Fin N → R) (c₁ c₂ : OBinCtx N) (h : OBinTree N)
    (hval : ((c₁.compose c₂).plug h).Valid B)
    (hnd : ((c₁.compose c₂).plug h).allOwned.Nodup)
    (hri : ∀ v : Fin N, ((c₁.compose c₂).plug h).LocalRI v)
    (sTop sHole : Fin N → Nat × Nat)
    (htop_bd : ∀ v ∈ (c₁.compose c₂).bag h.bag, (sTop v).1 ≤ 1 ∧ (sTop v).2 ≤ 1)
    (hhole_off : ∀ v : Fin N, v ∉ h.bag → sHole v = (0, 0)) :
    evalDP1 A (c₁.compose c₂) h.bag sTop sHole =
      ∑ m ∈ (allMaskVecs (c₂.bag h.bag).length).toFinset,
        evalDP1 A c₁ (c₂.bag h.bag) sTop (evalMask (c₂.bag h.bag) m) *
          evalDP1 A c₂ h.bag (evalMask (c₂.bag h.bag) m) sHole := by
  have hp_eq := OBinCtx.plug_compose c₁ c₂ h
  rw [hp_eq] at hval hnd hri
  have h2_val := OBinTree.valid_plug_iff B c₁ (c₂.plug h) hval
  have hnd_p := (OBinCtx.allOwned_plug_perm (c₁.compose c₂) h |>.nodup_iff).mp
    (hp_eq ▸ hnd)
  rw [List.nodup_append] at hnd_p
  have hdisj := OBinCtx.allOwned_disjoint_compose c₁ c₂ hnd_p.1
  dsimp only [evalDP1]
  rw [hdisj.2, OBinCtx.bag_compose]
  have hunion : c₁.vertSet ∪ c₂.vertSet ∪ h.bag.toFinset =
      c₁.vertSet ∪ (c₂.vertSet ∪ h.bag.toFinset) := Finset.union_assoc _ _ _
  rw [OBinCtx.vertSet_compose, hunion]
  have hmid_nd : (c₂.bag h.bag).Nodup := by
    rw [← OBinCtx.bag_plug c₂ h]
    exact OBinTree.bag_nodup_of_valid B (c₂.plug h) h2_val
  exact evalRegion_split A c₁.allOwned.toFinset c₂.allOwned.toFinset hdisj.1
    c₁.vertSet (c₂.vertSet ∪ h.bag.toFinset) (c₁.bag (c₂.bag h.bag)) (c₂.bag h.bag) hmid_nd
    (OBinCtx.bag_subset_vertSet c₂ h.bag)
    (fun v hv => by
      cases c₁ with
      | top => exact Or.inr hv
      | unaryRoot b _ _ =>
          dsimp only [OBinCtx.bag] at hv
          exact Or.inl (by simp [OBinCtx.vertSet, OBinCtx.hasVert, memBool_iff.mpr hv])
      | binLeft b _ _ _ =>
          dsimp only [OBinCtx.bag] at hv
          exact Or.inl (by simp [OBinCtx.vertSet, OBinCtx.hasVert, memBool_iff.mpr hv])
      | binRight b _ _ _ =>
          dsimp only [OBinCtx.bag] at hv
          exact Or.inl (by simp [OBinCtx.vertSet, OBinCtx.hasVert, memBool_iff.mpr hv]))
    (fun v hc1 hc2 => by
      by_contra hnb
      rw [← OBinCtx.bag_plug c₂ h] at hnb
      have hv2 : (c₂.plug h).hasVert v = true := by
        rw [OBinCtx.hasVert_plug, Bool.or_eq_true]
        simp only [OBinCtx.vertSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, List.mem_toFinset] at hc2
        rcases hc2 with hvc2 | hvh
        · exact Or.inl hvc2
        · exact Or.inr ((Finset.mem_filter.mp (OBinTree.bag_subset_vertSet h v hvh)).2)
      have h0 := (OBinCtx.localRI_plug v c₁ (c₂.plug h) (hri v)).2 hv2 hnb
      simp only [OBinCtx.vertSet, Finset.mem_filter, Finset.mem_univ, true_and] at hc1
      rw [h0] at hc1; cases hc1)
    (OBinCtx.valid_of_allOwned_mem B c₁ (c₂.plug h) hval)
    (fun e he =>
      let p := OBinCtx.valid_of_allOwned_mem B c₂ h h2_val e he
      ⟨Finset.mem_union_left _ p.1, Finset.mem_union_left _ p.2⟩)
    sTop sHole
    (by simpa [OBinCtx.bag_compose] using htop_bd)
    (fun v hn => hhole_off v fun hb => hn (Finset.mem_union_right _ (List.mem_toFinset.mpr hb)))

private theorem evalDP0_all_ones_eq_permMat {R : Type} [CommRing R] {N : Nat}
    (A : Fin N → Fin N → R) (t : OBinTree N)
    (hall : ∀ v : Fin N, t.hasVert v = true)
    (hsupp : ∀ i j : Fin N, (i, j) ∉ t.allOwned → A i j = 0) :
    evalDP0 A t (fun _ => (1, 1)) = permMat N A := by
  rw [permMat_eq_sum_perm]
  dsimp only [evalDP0, evalRegion]
  have htarget : ∀ v : Fin N, treeTarget t.vertSet t.bag (fun _ => (1, 1)) v = (1, 1) := fun v => by
    dsimp only [treeTarget]
    have hv : v ∈ t.vertSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall v⟩
    by_cases hvb : v ∈ t.bag
    · simp only [hvb, ↓reduceIte]
    · simp only [hvb, ↓reduceIte, hv]
  simp only [htarget, Nat.add_zero]
  let E := t.allOwned.toFinset
  have hperm_sub : (∑ π : Equiv.Perm (Fin N), ∏ i : Fin N, A i (π i)) =
      ∑ π ∈ (Finset.univ.filter fun π : Equiv.Perm (Fin N) => ∀ i : Fin N, (i, π i) ∈ E),
        ∏ i : Fin N, A i (π i) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun π _ hnot => ?_
    rw [Finset.mem_filter, not_and] at hnot
    have hnot2 := hnot (Finset.mem_univ π)
    push Not at hnot2
    obtain ⟨i, hi⟩ := hnot2
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    exact hsupp i (π i) fun hm => hi (List.mem_toFinset.mpr hm)
  rw [hperm_sub]
  let graph : Equiv.Perm (Fin N) → Finset (Fin N × Fin N) :=
    fun π => Finset.univ.image fun i : Fin N => (i, π i)
  have hsum_filter :
      (∑ S ∈ E.powerset,
        if ∀ v : Fin N, (outDeg S v, inDeg S v) = (1, 1) then ∏ e ∈ S, A e.1 e.2 else 0) =
      ∑ S ∈ E.powerset.filter (fun S => ∀ v : Fin N, (outDeg S v, inDeg S v) = (1, 1)),
        ∏ e ∈ S, A e.1 e.2 := by
    rw [Finset.sum_filter]
  rw [hsum_filter]
  symm
  refine Finset.sum_bij (fun π _ => graph π) ?_ ?_ ?_ ?_
  · intro π hπ
    have hπ' := (Finset.mem_filter.mp hπ).2
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.image_subset_iff.mpr fun i _ => hπ' i, fun v => ?_⟩
    have hout : (graph π).filter (fun e => e.1 = v) = {(v, π v)} := by
      ext ⟨a, b⟩
      simp only [graph, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨i, rfl, rfl⟩, rfl⟩; exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨⟨a, rfl, rfl⟩, rfl⟩
    have hin : (graph π).filter (fun e => e.2 = v) = {(π.symm v, v)} := by
      ext ⟨a, b⟩
      simp only [graph, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨i, rfl, h2⟩, rfl⟩
        exact ⟨π.eq_symm_apply.mpr h2, rfl⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨⟨π.symm b, rfl, π.apply_symm_apply b⟩, rfl⟩
    dsimp only [outDeg, inDeg]
    rw [hout, hin, Finset.card_singleton, Finset.card_singleton]
  · intro a₁ _ a₂ _ heq
    refine Equiv.ext fun i => ?_
    have hm : (i, a₁ i) ∈ graph a₂ := heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩
    have h1 := congrArg Prod.fst hj
    have h2 := congrArg Prod.snd hj
    dsimp only at h1 h2
    exact (h1 ▸ h2).symm
  · intro S hS
    rw [Finset.mem_filter, Finset.mem_powerset] at hS
    have hdeg := hS.2
    have hmem_fn : ∀ i : Fin N, ∃ j : Fin N, (i, j) ∈ S ∧ ∀ j', (i, j') ∈ S → j' = j := fun i => by
      have hc : (S.filter fun e => e.1 = i).card = 1 := congrArg Prod.fst (hdeg i)
      obtain ⟨e, he⟩ := Finset.card_eq_one.mp hc
      have hm := (Finset.ext_iff.mp he e).mpr (Finset.mem_singleton_self e)
      rw [Finset.mem_filter] at hm
      refine ⟨e.2, by rcases e with ⟨a, b⟩; dsimp only at hm; rw [hm.2] at hm; exact hm.1, fun j' hj' => ?_⟩
      have hm2 := (Finset.ext_iff.mp he (i, j')).mp (Finset.mem_filter.mpr ⟨hj', rfl⟩)
      exact congrArg Prod.snd (Finset.mem_singleton.mp hm2)
    let f : Fin N → Fin N := fun i => Classical.choose (hmem_fn i)
    have hf_spec : ∀ i : Fin N, (i, f i) ∈ S := fun i => (Classical.choose_spec (hmem_fn i)).1
    have hf_inj : Function.Injective f := fun i₁ i₂ heq => by
      have hc : (S.filter fun e => e.2 = f i₁).card = 1 := congrArg Prod.snd (hdeg (f i₁))
      obtain ⟨e, he⟩ := Finset.card_eq_one.mp hc
      have hm1 := Finset.mem_singleton.mp ((Finset.ext_iff.mp he (i₁, f i₁)).mp
        (Finset.mem_filter.mpr ⟨hf_spec i₁, rfl⟩))
      have hm2 := Finset.mem_singleton.mp ((Finset.ext_iff.mp he (i₂, f i₁)).mp
        (Finset.mem_filter.mpr ⟨heq ▸ hf_spec i₂, rfl⟩))
      exact congrArg Prod.fst (hm1.trans hm2.symm)
    let π : Equiv.Perm (Fin N) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    refine ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => hS.1 (hf_spec i)⟩, ?_⟩
    ext ⟨a, b⟩
    simp only [graph, Finset.mem_image, Finset.mem_univ, true_and, π, Equiv.ofBijective_apply]
    constructor
    · rintro ⟨i, hi⟩
      have h1 := congrArg Prod.fst hi
      have h2 := congrArg Prod.snd hi
      dsimp only at h1 h2
      subst h1; exact h2 ▸ hf_spec i
    · intro hab
      obtain ⟨j, hj, hun⟩ := hmem_fn a
      refine ⟨a, Prod.ext rfl ?_⟩
      exact (hun (f a) (hf_spec a)).trans (hun b hab).symm
  · intro π _
    dsimp only [graph]
    rw [Finset.prod_image]
    intro i _ j _ heq
    exact congrArg Prod.fst heq

private theorem evalRegion_split_holeOnLeft {R : Type} [CommRing R] {N : Nat}
    (A : Fin N → Fin N → R)
    (E₁ E₂ : Finset (Fin N × Fin N)) (hdisj : Disjoint E₁ E₂)
    (act₁ act₂ : Finset (Fin N))
    (topBag midBag : List (Fin N)) (hmid_nd : midBag.Nodup)
    (hmid_sub : ∀ v ∈ midBag, v ∈ act₂)
    (htop_sub : ∀ v ∈ topBag, v ∈ act₁ ∨ v ∈ midBag)
    (hri : ∀ v : Fin N, v ∈ act₁ → v ∈ act₂ → v ∈ midBag)
    (he₁ : ∀ e ∈ E₁, e.1 ∈ act₁ ∧ e.2 ∈ act₁)
    (he₂ : ∀ e ∈ E₂, e.1 ∈ act₂ ∧ e.2 ∈ act₂)
    (sTop sHole : Fin N → Nat × Nat)
    (htop_bd : ∀ v : Fin N, v ∈ topBag → (sTop v).1 ≤ 1 ∧ (sTop v).2 ≤ 1)
    (hhole_off : ∀ v : Fin N, v ∉ act₁ → sHole v = (0, 0)) :
    evalRegion A (E₁ ∪ E₂) (act₁ ∪ act₂) topBag sTop sHole =
      ∑ m ∈ (allMaskVecs midBag.length).toFinset,
        evalRegion A E₁ (act₁ ∪ midBag.toFinset) topBag sTop (addDegMask (evalMask midBag m) sHole) *
          evalRegion A E₂ act₂ midBag (evalMask midBag m) (fun _ => (0, 0)) := by
  have h := evalRegion_split_both A E₁ E₂ hdisj act₁ act₂ topBag midBag hmid_nd hmid_sub
    htop_sub hri he₁ he₂ sTop sHole (fun _ => (0, 0)) htop_bd hhole_off (fun _ _ => rfl)
  have haddR : addDegMask sHole (fun _ => (0, 0)) = sHole :=
    funext fun v => Prod.ext (Nat.add_zero _) (Nat.add_zero _)
  simpa only [haddR] using h

private theorem evalDP1_top {R : Type} [CommRing R] {N : Nat}
    (A : Fin N → Fin N → R) (hBag : List (Fin N)) (sTop sHole : Fin N → Nat × Nat) :
    evalDP1 A .top hBag sTop sHole =
      if ∀ v : Fin N, sHole v = (if v ∈ hBag then sTop v else (0, 0)) then 1 else 0 := by
  have htv : (OBinCtx.top : OBinCtx N).vertSet = ∅ := by
    ext v; simp [OBinCtx.vertSet, OBinCtx.hasVert]
  dsimp only [evalDP1, evalRegion, OBinCtx.allOwned, OBinCtx.bag]
  rw [List.toFinset_nil, Finset.powerset_empty, Finset.sum_singleton, htv,
    Finset.empty_union, Finset.prod_empty]
  dsimp only [treeTarget]
  have hout0 : ∀ v : Fin N, outDeg (∅ : Finset (Fin N × Fin N)) v = 0 := fun v => by simp [outDeg]
  have hin0 : ∀ v : Fin N, inDeg (∅ : Finset (Fin N × Fin N)) v = 0 := fun v => by simp [inDeg]
  have hcond : (∀ v : Fin N, (outDeg (∅ : Finset (Fin N × Fin N)) v + (sHole v).1,
      inDeg (∅ : Finset (Fin N × Fin N)) v + (sHole v).2) =
        if v ∈ hBag then sTop v
        else if v ∈ hBag.toFinset then (1, 1) else (0, 0)) ↔
      ∀ v : Fin N, sHole v = if v ∈ hBag then sTop v else (0, 0) := by
    refine forall_congr' fun v => ?_
    rw [hout0 v, hin0 v, Nat.zero_add, Nat.zero_add]
    by_cases hvb : v ∈ hBag
    · simp only [hvb, ↓reduceIte]
    · simp only [hvb, ↓reduceIte, List.mem_toFinset]
  exact ite_congr (propext hcond) (fun _ => rfl) (fun _ => rfl)

private theorem evalDP1_binLeft_top {R : Type} [CommRing R] {N : Nat} (B : Nat)
    (A : Fin N → Fin N → R) (b : List (Fin N)) (o : List (Fin N × Fin N))
    (r h : OBinTree N) (hval : ((OBinCtx.binLeft b o .top r).plug h).Valid B)
    (hnd : ((OBinCtx.binLeft b o .top r).plug h).allOwned.Nodup)
    (hri : ∀ v : Fin N, ((OBinCtx.binLeft b o .top r).plug h).LocalRI v)
    (sTop : Fin N → Nat × Nat) (htop_bd : ∀ v ∈ b, (sTop v).1 ≤ 1 ∧ (sTop v).2 ≤ 1)
    (mHole : Fin h.bag.length → Fin 2 × Fin 2) :
    evalDP1 A (.binLeft b o .top r) h.bag sTop (evalMask h.bag mHole) =
      ∑ m ∈ (allMaskVecs r.bag.length).toFinset,
        evalRegion A o.toFinset (b.toFinset ∪ h.bag.toFinset ∪ r.bag.toFinset) b sTop
          (addDegMask (evalMask r.bag m) (evalMask h.bag mHole)) *
          evalDP0 A r (evalMask r.bag m) := by
  have hr_val := hval.2.2.2.2.2
  have hnd_a : (o ++ h.allOwned ++ r.allOwned).Nodup := by
    dsimp only [OBinCtx.plug, OBinTree.allOwned] at hnd
    exact hnd
  rw [List.nodup_append, List.nodup_append] at hnd_a
  have hdisj : Disjoint o.toFinset r.allOwned.toFinset := Finset.disjoint_left.mpr fun e he1 he2 =>
    hnd_a.2.2 e (List.mem_append_left _ (List.mem_toFinset.mp he1)) e (List.mem_toFinset.mp he2) rfl
  have hall_set : (OBinCtx.binLeft b o .top r).allOwned.toFinset =
      o.toFinset ∪ r.allOwned.toFinset := by
    ext e; simp [OBinCtx.allOwned]
  have hvert_set : (OBinCtx.binLeft b o .top r).vertSet ∪ h.bag.toFinset =
      (b.toFinset ∪ h.bag.toFinset) ∪ r.vertSet := by
    ext v
    simp only [OBinCtx.vertSet, OBinCtx.hasVert, OBinTree.vertSet, Finset.mem_union,
      Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, Bool.or_eq_true, memBool_iff]
    tauto
  dsimp only [evalDP1, evalDP0]
  rw [hall_set, hvert_set]
  dsimp only [OBinCtx.bag]
  exact evalRegion_split_holeOnLeft A o.toFinset r.allOwned.toFinset hdisj
    (b.toFinset ∪ h.bag.toFinset) r.vertSet b r.bag (OBinTree.bag_nodup_of_valid B r hr_val)
    (OBinTree.bag_subset_vertSet r)
    (fun v hv => Or.inl (Finset.mem_union_left _ (List.mem_toFinset.mpr hv)))
    (fun v hv1 hv2 => by
      have hr_hv : r.hasVert v = true := (Finset.mem_filter.mp hv2).2
      dsimp only [OBinCtx.plug, OBinTree.LocalRI] at hri
      rcases Finset.mem_union.mp hv1 with hvb | hvh
      · exact (hri v).2.2.2.1 (List.mem_toFinset.mp hvb) hr_hv
      · have hh_hv : h.hasVert v = true :=
          (Finset.mem_filter.mp (OBinTree.bag_subset_vertSet h v (List.mem_toFinset.mp hvh))).2
        exact (hri v).2.2.2.1 ((hri v).2.2.2.2 hh_hv hr_hv) hr_hv)
    (fun e he =>
      let h12 := hval.2.2.2.1 e (List.mem_toFinset.mp he)
      ⟨Finset.mem_union_left _ (List.mem_toFinset.mpr h12.1),
       Finset.mem_union_left _ (List.mem_toFinset.mpr h12.2)⟩)
    (OBinTree.valid_of_allOwned_mem B r hr_val)
    sTop (evalMask h.bag mHole) htop_bd
    (fun v hn => evalMask_eq_zero_of_not_mem h.bag mHole fun hm =>
      hn (Finset.mem_union_right _ (List.mem_toFinset.mpr hm)))

private theorem evalDP1_binRight_top {R : Type} [CommRing R] {N : Nat} (B : Nat)
    (A : Fin N → Fin N → R) (b : List (Fin N)) (o : List (Fin N × Fin N))
    (l h : OBinTree N) (hval : ((OBinCtx.binRight b o l .top).plug h).Valid B)
    (hnd : ((OBinCtx.binRight b o l .top).plug h).allOwned.Nodup)
    (hri : ∀ v : Fin N, ((OBinCtx.binRight b o l .top).plug h).LocalRI v)
    (sTop : Fin N → Nat × Nat) (htop_bd : ∀ v ∈ b, (sTop v).1 ≤ 1 ∧ (sTop v).2 ≤ 1)
    (mHole : Fin h.bag.length → Fin 2 × Fin 2) :
    evalDP1 A (.binRight b o l .top) h.bag sTop (evalMask h.bag mHole) =
      ∑ m ∈ (allMaskVecs l.bag.length).toFinset,
        evalRegion A o.toFinset (b.toFinset ∪ h.bag.toFinset ∪ l.bag.toFinset) b sTop
          (addDegMask (evalMask l.bag m) (evalMask h.bag mHole)) *
          evalDP0 A l (evalMask l.bag m) := by
  have hl_val := hval.2.2.2.2.1
  have hnd_a : (o ++ l.allOwned ++ h.allOwned).Nodup := by
    dsimp only [OBinCtx.plug, OBinTree.allOwned] at hnd
    exact hnd
  rw [List.nodup_append, List.nodup_append] at hnd_a
  have hdisj : Disjoint o.toFinset l.allOwned.toFinset := Finset.disjoint_left.mpr fun e he1 he2 =>
    hnd_a.1.2.2 e (List.mem_toFinset.mp he1) e (List.mem_toFinset.mp he2) rfl
  have hall_set : (OBinCtx.binRight b o l .top).allOwned.toFinset =
      o.toFinset ∪ l.allOwned.toFinset := by
    ext e; simp [OBinCtx.allOwned]
  have hvert_set : (OBinCtx.binRight b o l .top).vertSet ∪ h.bag.toFinset =
      (b.toFinset ∪ h.bag.toFinset) ∪ l.vertSet := by
    ext v
    simp only [OBinCtx.vertSet, OBinCtx.hasVert, OBinTree.vertSet, Finset.mem_union,
      Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, Bool.or_eq_true, memBool_iff]
    tauto
  dsimp only [evalDP1, evalDP0]
  rw [hall_set, hvert_set]
  dsimp only [OBinCtx.bag]
  exact evalRegion_split_holeOnLeft A o.toFinset l.allOwned.toFinset hdisj
    (b.toFinset ∪ h.bag.toFinset) l.vertSet b l.bag (OBinTree.bag_nodup_of_valid B l hl_val)
    (OBinTree.bag_subset_vertSet l)
    (fun v hv => Or.inl (Finset.mem_union_left _ (List.mem_toFinset.mpr hv)))
    (fun v hv1 hv2 => by
      have hl_hv : l.hasVert v = true := (Finset.mem_filter.mp hv2).2
      dsimp only [OBinCtx.plug, OBinTree.LocalRI] at hri
      rcases Finset.mem_union.mp hv1 with hvb | hvh
      · exact (hri v).2.2.1 (List.mem_toFinset.mp hvb) hl_hv
      · have hh_hv : h.hasVert v = true :=
          (Finset.mem_filter.mp (OBinTree.bag_subset_vertSet h v (List.mem_toFinset.mp hvh))).2
        exact (hri v).2.2.1 ((hri v).2.2.2.2 hl_hv hh_hv) hl_hv)
    (fun e he =>
      let h12 := hval.2.2.2.1 e (List.mem_toFinset.mp he)
      ⟨Finset.mem_union_left _ (List.mem_toFinset.mpr h12.1),
       Finset.mem_union_left _ (List.mem_toFinset.mpr h12.2)⟩)
    (OBinTree.valid_of_allOwned_mem B l hl_val)
    sTop (evalMask h.bag mHole) htop_bd
    (fun v hn => evalMask_eq_zero_of_not_mem h.bag mHole fun hm =>
      hn (Finset.mem_union_right _ (List.mem_toFinset.mpr hm)))

private def sublistsNoDup {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => sublistsNoDup xs ++ (sublistsNoDup xs).map (x :: ·)

private theorem sublistsNoDup_length {α : Type} :
    ∀ xs : List α, (sublistsNoDup xs).length = 2 ^ xs.length
  | [] => rfl
  | x :: xs => by
      simp only [sublistsNoDup, List.length_append, List.length_map,
        sublistsNoDup_length xs, List.length_cons, pow_succ]
      ring

private theorem sublistsNoDup_sub_len {α : Type} :
    ∀ (xs : List α) (s : List α), s ∈ sublistsNoDup xs → s.length ≤ xs.length ∧ ∀ a ∈ s, a ∈ xs
  | [], s, hs => by
      simp only [sublistsNoDup, List.mem_singleton] at hs
      subst hs; exact ⟨le_refl 0, fun _ h => nomatch h⟩
  | x :: xs, s, hs => by
      simp only [sublistsNoDup, List.mem_append, List.mem_map] at hs
      rcases hs with h1 | ⟨s', hs', rfl⟩
      · obtain ⟨hlen, hsub⟩ := sublistsNoDup_sub_len xs s h1
        exact ⟨Nat.le_trans hlen (Nat.le_succ _), fun a ha => List.mem_cons_of_mem _ (hsub a ha)⟩
      · obtain ⟨hlen, hsub⟩ := sublistsNoDup_sub_len xs s' hs'
        exact ⟨Nat.succ_le_succ hlen, fun a ha => by
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hsub a ha')⟩

private theorem sublistsNoDup_nodup {α : Type} :
    ∀ (xs : List α) (_hnd : xs.Nodup) (s : List α), s ∈ sublistsNoDup xs → s.Nodup
  | [], _, s, hs => by simp [sublistsNoDup] at hs; subst hs; exact List.nodup_nil
  | x :: xs, hnd, s, hs => by
      rw [List.nodup_cons] at hnd
      simp only [sublistsNoDup, List.mem_append, List.mem_map] at hs
      rcases hs with h1 | ⟨s', hs', rfl⟩
      · exact sublistsNoDup_nodup xs hnd.2 s h1
      · have hs'nd := sublistsNoDup_nodup xs hnd.2 s' hs'
        have hxns' : x ∉ s' := fun hx => hnd.1 ((sublistsNoDup_sub_len xs s' hs').2 x hx)
        exact List.nodup_cons.mpr ⟨hxns', hs'nd⟩

private theorem sum_sublistsNoDup {α R : Type} [DecidableEq α] [CommRing R]
    (f : Finset α → R) :
    ∀ xs : List α, xs.Nodup →
      (∑ S ∈ xs.toFinset.powerset, f S) = ((sublistsNoDup xs).map fun s => f s.toFinset).sum
  | [], _ => by simp [sublistsNoDup]
  | x :: xs, hnd => by
      rw [List.nodup_cons] at hnd
      have ih := sum_sublistsNoDup f xs hnd.2
      have hxn : x ∉ xs.toFinset := fun hx => hnd.1 (List.mem_toFinset.mp hx)
      rw [List.toFinset_cons, Finset.powerset_insert]
      have hdisj : Disjoint xs.toFinset.powerset (xs.toFinset.powerset.image (insert x)) := by
        rw [Finset.disjoint_left]
        intro S hS1 hS2
        rw [Finset.mem_powerset] at hS1
        rw [Finset.mem_image] at hS2
        obtain ⟨S', _, rfl⟩ := hS2
        exact hxn (hS1 (Finset.mem_insert_self x S'))
      rw [Finset.sum_union hdisj, Finset.sum_image (fun S₁ hS₁ S₂ hS₂ heq => by
        rw [Finset.mem_coe, Finset.mem_powerset] at hS₁ hS₂
        have hx1 : x ∉ S₁ := fun hx => hxn (hS₁ hx)
        have hx2 : x ∉ S₂ := fun hx => hxn (hS₂ hx)
        ext y
        have h := Finset.ext_iff.mp heq y
        simp only [Finset.mem_insert] at h
        by_cases hy : y = x
        · subst hy; exact ⟨fun h1 => absurd h1 hx1, fun h2 => absurd h2 hx2⟩
        · simpa [hy] using h)]
      have ih2 := sum_sublistsNoDup (fun S => f (insert x S)) xs hnd.2
      dsimp only [sublistsNoDup]
      rw [List.map_append, List.sum_append, ih, ih2, List.map_map]
      simp [Function.comp_def, List.toFinset_cons]

private def optLabelToCirc {R : Type} [Zero R] {n : Nat} : Option (ABPLabel R n) → ArithCirc R n
  | none => .const 0
  | some (.const c) => .const c
  | some (.var v) => .var v
  | some (.scaleVar c v) => .mul (.const c) (.var v)

private theorem optLabelToCirc_spec {R : Type} [CommRing R] {n : Nat}
    (lbl : Option (ABPLabel R n)) :
    (optLabelToCirc lbl).size ≤ 3 ∧
    ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
      (optLabelToCirc lbl).evalRing ι x = evalOptLabel ι x lbl := by
  cases lbl with
  | none =>
      refine ⟨by dsimp only [optLabelToCirc, ArithCirc.size]; omega, fun ι _ => ?_⟩
      change ι 0 = 0
      exact ι.map_zero
  | some l =>
      cases l <;> exact ⟨by dsimp only [optLabelToCirc, ArithCirc.size]; omega, fun _ _ => rfl⟩

private def prodCircList {R : Type} [One R] {n : Nat} : List (ArithCirc R n) → ArithCirc R n
  | [] => .const 1
  | [c] => c
  | c :: cs => .mul c (prodCircList cs)

private theorem prodCircList_spec {R : Type} [CommRing R] {n : Nat} :
    ∀ cs : List (ArithCirc R n),
      (prodCircList cs).size ≤ (cs.map ArithCirc.size).sum + cs.length + 1 ∧
      ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
        (prodCircList cs).evalRing ι x = (cs.map fun c => c.evalRing ι x).prod
  | [] => ⟨by simp [prodCircList, ArithCirc.size], fun ι _ => by
      change ι 1 = 1; exact ι.map_one⟩
  | [c] => ⟨by simp [prodCircList]; omega, fun _ _ => by simp [prodCircList]⟩
  | c :: c' :: cs => by
      have ih := prodCircList_spec (c' :: cs)
      refine ⟨?_, fun ι x => ?_⟩
      · change 1 + c.size + (prodCircList (c' :: cs)).size ≤ _
        rw [List.map_cons, List.sum_cons, List.length_cons]
        omega
      · change c.evalRing ι x * (prodCircList (c' :: cs)).evalRing ι x = _
        rw [List.map_cons, List.prod_cons, ih.2 ι x]

private def sumCircList {R : Type} [Zero R] {n : Nat} : List (ArithCirc R n) → ArithCirc R n
  | [] => .const 0
  | [c] => c
  | c :: cs => .add c (sumCircList cs)

private theorem sumCircList_spec {R : Type} [CommRing R] {n : Nat} :
    ∀ cs : List (ArithCirc R n),
      (sumCircList cs).size ≤ (cs.map ArithCirc.size).sum + cs.length + 1 ∧
      ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
        (sumCircList cs).evalRing ι x = (cs.map fun c => c.evalRing ι x).sum
  | [] => ⟨by simp [sumCircList, ArithCirc.size], fun ι _ => by
      change ι 0 = 0; exact ι.map_zero⟩
  | [c] => ⟨by simp [sumCircList]; omega, fun _ _ => by simp [sumCircList]⟩
  | c :: c' :: cs => by
      have ih := sumCircList_spec (c' :: cs)
      refine ⟨?_, fun ι x => ?_⟩
      · change 1 + c.size + (sumCircList (c' :: cs)).size ≤ _
        rw [List.map_cons, List.sum_cons, List.length_cons]
        omega
      · change c.evalRing ι x + (sumCircList (c' :: cs)).evalRing ι x = _
        rw [List.map_cons, List.sum_cons, ih.2 ι x]

private def listSubsetCond {N : Nat} (s : List (Fin N × Fin N))
    (act : Finset (Fin N)) (topBag : List (Fin N)) (sTop sHole : Fin N → Nat × Nat) : Bool :=
  (List.finRange N).all fun v =>
    decide (((s.filter fun e => decide (e.1 = v)).length + (sHole v).1,
      (s.filter fun e => decide (e.2 = v)).length + (sHole v).2) =
      treeTarget act topBag sTop v)

private theorem listSubsetCond_iff {N : Nat} {s : List (Fin N × Fin N)} (hs_nd : s.Nodup)
    (act : Finset (Fin N)) (topBag : List (Fin N)) (sTop sHole : Fin N → Nat × Nat) :
    listSubsetCond s act topBag sTop sHole = true ↔
      ∀ v : Fin N,
        (outDeg s.toFinset v + (sHole v).1, inDeg s.toFinset v + (sHole v).2) =
          treeTarget act topBag sTop v := by
  have hout : ∀ v : Fin N, outDeg s.toFinset v = (s.filter fun e => decide (e.1 = v)).length :=
    fun v => by
      dsimp only [outDeg]
      have hf : s.toFinset.filter (fun e => e.1 = v) = (s.filter fun e => decide (e.1 = v)).toFinset := by
        ext e; simp
      rw [hf, List.toFinset_card_of_nodup (hs_nd.filter _)]
  have hin : ∀ v : Fin N, inDeg s.toFinset v = (s.filter fun e => decide (e.2 = v)).length :=
    fun v => by
      dsimp only [inDeg]
      have hf : s.toFinset.filter (fun e => e.2 = v) = (s.filter fun e => decide (e.2 = v)).toFinset := by
        ext e; simp
      rw [hf, List.toFinset_card_of_nodup (hs_nd.filter _)]
  simp only [listSubsetCond, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq]
  exact forall_congr' fun v => by rw [hout v, hin v]

private def compileRegionCirc {R : Type} [Zero R] [One R] {n N : Nat}
    (M : Fin N → Fin N → Option (ABPLabel R n)) (o : List (Fin N × Fin N))
    (act : Finset (Fin N)) (topBag : List (Fin N)) (sTop sHole : Fin N → Nat × Nat) : ArithCirc R n :=
  sumCircList ((sublistsNoDup o).map fun s =>
    if listSubsetCond s act topBag sTop sHole then
      prodCircList (s.map fun e => optLabelToCirc (M e.1 e.2))
    else .const 0)

private theorem compileRegionCirc_spec {R : Type} [CommRing R] {n N B : Nat}
    (M : Fin N → Fin N → Option (ABPLabel R n)) (o : List (Fin N × Fin N))
    (ho_nd : o.Nodup) (ho_len : o.length ≤ B * B)
    (act : Finset (Fin N)) (topBag : List (Fin N)) (sTop sHole : Fin N → Nat × Nat) :
    (compileRegionCirc M o act topBag sTop sHole).size ≤ (4 * (B * B) + 2) * 2 ^ (B * B) + 1 ∧
    ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
      (compileRegionCirc M o act topBag sTop sHole).evalRing ι x =
        evalRegion (evalTemplateMat ι x M) o.toFinset act topBag sTop sHole := by
  dsimp only [compileRegionCirc]
  let terms := (sublistsNoDup o).map fun s =>
    if listSubsetCond s act topBag sTop sHole then
      prodCircList (s.map fun e => optLabelToCirc (M e.1 e.2))
    else .const 0
  have hsum := sumCircList_spec terms
  have hsum_bd : ∀ {α : Type} (L : List α) (f : α → Nat) (K : Nat),
      (∀ x ∈ L, f x ≤ K) → (L.map f).sum ≤ L.length * K := by
    intro α L f K h
    induction L with
    | nil => simp
    | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        have h1 := h x List.mem_cons_self
        have h2 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
        omega
  refine ⟨?_, fun ι x => ?_⟩
  · have hlen : terms.length = 2 ^ o.length := by
      dsimp only [terms]; rw [List.length_map, sublistsNoDup_length]
    have hterm_le : ∀ t ∈ terms, t.size ≤ 4 * (B * B) + 1 := by
      intro t ht
      dsimp only [terms] at ht
      rcases List.mem_map.mp ht with ⟨s, hs, rfl⟩
      by_cases hcond : listSubsetCond s act topBag sTop sHole
      · simp only [hcond, ↓reduceIte]
        have hp := (prodCircList_spec (s.map fun e => optLabelToCirc (M e.1 e.2))).1
        have hs_len := Nat.le_trans (sublistsNoDup_sub_len o s hs).1 ho_len
        have hmap_len : (s.map fun e => optLabelToCirc (M e.1 e.2)).length ≤ B * B := by
          rw [List.length_map]; exact hs_len
        have hmap_sum : ((s.map fun e => optLabelToCirc (M e.1 e.2)).map ArithCirc.size).sum ≤
            3 * (B * B) := by
          have := hsum_bd (s.map fun e => optLabelToCirc (M e.1 e.2)) ArithCirc.size 3
            fun c hc => by
              rcases List.mem_map.mp hc with ⟨e, _, rfl⟩
              exact (optLabelToCirc_spec (M e.1 e.2)).1
          rw [List.length_map] at this
          exact this.trans (by rw [Nat.mul_comm s.length 3]; exact Nat.mul_le_mul_left 3 hs_len)
        omega
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte, ArithCirc.size]; omega
    have hts := hsum_bd terms ArithCirc.size (4 * (B * B) + 1) hterm_le
    have hpow : 2 ^ o.length ≤ 2 ^ (B * B) := Nat.pow_le_pow_right Nat.zero_lt_two ho_len
    calc
      (sumCircList terms).size ≤ (terms.map ArithCirc.size).sum + terms.length + 1 := hsum.1
      _ ≤ terms.length * (4 * (B * B) + 1) + terms.length + 1 := by omega
      _ = (4 * (B * B) + 2) * terms.length + 1 := by ring
      _ ≤ (4 * (B * B) + 2) * 2 ^ (B * B) + 1 := by
          rw [hlen]; exact Nat.succ_le_succ (Nat.mul_le_mul_left _ hpow)
  · rw [hsum.2 ι x]
    dsimp only [evalRegion]
    rw [sum_sublistsNoDup _ o ho_nd, List.map_map]
    congr 1
    refine List.map_congr_left fun s hs => ?_
    dsimp only [Function.comp_def]
    have hs_nd := sublistsNoDup_nodup o ho_nd s hs
    by_cases hcond : listSubsetCond s act topBag sTop sHole = true
    · have hcond' := (listSubsetCond_iff hs_nd act topBag sTop sHole).mp hcond
      have hl : (if listSubsetCond s act topBag sTop sHole = true then
          prodCircList (s.map fun e => optLabelToCirc (M e.1 e.2)) else .const 0) =
          prodCircList (s.map fun e => optLabelToCirc (M e.1 e.2)) := by
        simp [hcond]
      have hr : (if ∀ v : Fin N,
          (outDeg s.toFinset v + (sHole v).1, inDeg s.toFinset v + (sHole v).2) =
            treeTarget act topBag sTop v
          then ∏ e ∈ s.toFinset, evalTemplateMat ι x M e.1 e.2 else 0) =
          ∏ e ∈ s.toFinset, evalTemplateMat ι x M e.1 e.2 := by
        simp [hcond']
      rw [hl, hr, (prodCircList_spec _).2 ι x, List.map_map, List.prod_toFinset _ hs_nd]
      congr 1
      refine List.map_congr_left fun e _ => ?_
      exact (optLabelToCirc_spec (M e.1 e.2)).2 ι x
    · have hf : ¬ (∀ v : Fin N,
          (outDeg s.toFinset v + (sHole v).1, inDeg s.toFinset v + (sHole v).2) =
            treeTarget act topBag sTop v) := fun h =>
        hcond ((listSubsetCond_iff hs_nd act topBag sTop sHole).mpr h)
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, hf, ArithCirc.evalRing]
      exact ι.map_zero

private def descendHeavy {N : Nat} (c : OBinCtx N) (t : OBinTree N) (bound : Nat) :
    OBinCtx N × OBinTree N :=
  match t with
  | .leaf b o => (c, .leaf b o)
  | .unary b o ch =>
      if ch.size > bound then descendHeavy (c.compose (.unaryRoot b o .top)) ch bound
      else (c, .unary b o ch)
  | .binary b o l r =>
      if l.size > bound then descendHeavy (c.compose (.binLeft b o .top r)) l bound
      else if r.size > bound then descendHeavy (c.compose (.binRight b o l .top)) r bound
      else (c, .binary b o l r)
  termination_by t.size
  decreasing_by all_goals (dsimp only [OBinTree.size]; omega)

private def OBinTree.childSizeLe {N : Nat} (bound : Nat) : OBinTree N → Prop
  | .leaf _ _ => True
  | .unary _ _ ch => ch.size ≤ bound
  | .binary _ _ l r => l.size ≤ bound ∧ r.size ≤ bound

private def OBinCtx.isStep {N : Nat} : OBinCtx N → Prop
  | .top => False
  | .unaryRoot _ _ below => below = .top
  | .binLeft _ _ l _ => l = .top
  | .binRight _ _ _ r => r = .top

private theorem evalMask_congr_bag {N : Nat} {b₁ b₂ : List (Fin N)} (hb : b₁ = b₂)
    (m₁ : Fin b₁.length → Fin 2 × Fin 2) (m₂ : Fin b₂.length → Fin 2 × Fin 2)
    (hm : ∀ i : Fin b₁.length, m₁ i = m₂ ⟨i.1, hb ▸ i.2⟩) :
    evalMask b₁ m₁ = evalMask b₂ m₂ := by
  subst hb
  have heq : m₁ = m₂ := funext hm
  subst heq; rfl

private theorem descendHeavy_spec {N : Nat} (c : OBinCtx N) (t : OBinTree N) (bound : Nat)
    (ht : t.size > bound) :
    let res := descendHeavy c t bound
    res.1.plug res.2 = c.plug t ∧
    res.2.size > bound ∧
    res.2.childSizeLe bound := by
  induction t generalizing c with
  | leaf b o =>
      rw [descendHeavy]
      exact ⟨rfl, ht, trivial⟩
  | unary b o ch ih =>
      rw [descendHeavy]
      split_ifs with hch
      · obtain ⟨hp, hs, hch_le⟩ := ih (c.compose (.unaryRoot b o .top)) hch
        rw [OBinCtx.plug_compose] at hp
        exact ⟨hp, hs, hch_le⟩
      · exact ⟨rfl, ht, Nat.le_of_not_lt hch⟩
  | binary b o l r ihl ihr =>
      rw [descendHeavy]
      split_ifs with hl hr
      · obtain ⟨hp, hs, hle⟩ := ihl (c.compose (.binLeft b o .top r)) hl
        rw [OBinCtx.plug_compose] at hp
        exact ⟨hp, hs, hle⟩
      · obtain ⟨hp, hs, hle⟩ := ihr (c.compose (.binRight b o l .top)) hr
        rw [OBinCtx.plug_compose] at hp
        exact ⟨hp, hs, hle⟩
      · exact ⟨rfl, ht, Nat.le_of_not_lt hl, Nat.le_of_not_lt hr⟩

private def findCtxSplit {N : Nat} (upper c : OBinCtx N) (bound : Nat) :
    OBinCtx N × OBinCtx N × OBinCtx N :=
  match c with
  | .top => (upper, .top, .top)
  | .unaryRoot b o below =>
      if below.size > bound then
        findCtxSplit (upper.compose (.unaryRoot b o .top)) below bound
      else (upper, .unaryRoot b o .top, below)
  | .binLeft b o lCtx r =>
      if lCtx.size > bound then
        findCtxSplit (upper.compose (.binLeft b o .top r)) lCtx bound
      else (upper, .binLeft b o .top r, lCtx)
  | .binRight b o l rCtx =>
      if rCtx.size > bound then
        findCtxSplit (upper.compose (.binRight b o l .top)) rCtx bound
      else (upper, .binRight b o l .top, rCtx)
  termination_by c.size
  decreasing_by all_goals (dsimp only [OBinCtx.size]; omega)

private theorem OBinCtx.compose_assoc {N : Nat} (c₁ c₂ c₃ : OBinCtx N) :
    (c₁.compose c₂).compose c₃ = c₁.compose (c₂.compose c₃) := by
  induction c₁ with
  | top => rfl
  | unaryRoot _ _ _ ih => dsimp only [OBinCtx.compose]; rw [ih]
  | binLeft _ _ _ _ ih => dsimp only [OBinCtx.compose]; rw [ih]
  | binRight _ _ _ _ ih => dsimp only [OBinCtx.compose]; rw [ih]

private theorem findCtxSplit_spec {N : Nat} (upper c : OBinCtx N) (bound : Nat)
    (hc : c.size > bound) :
    let res := findCtxSplit upper c bound
    res.1.compose (res.2.1.compose res.2.2) = upper.compose c ∧
    res.2.1.size + res.2.2.size > bound ∧
    res.2.2.size ≤ bound ∧
    res.2.1.isStep := by
  induction c generalizing upper with
  | top => dsimp only [OBinCtx.size] at hc; omega
  | unaryRoot b o below ih =>
      rw [findCtxSplit]
      split_ifs with hb
      · obtain ⟨hc_eq, hs, hle, hstep⟩ := ih (upper.compose (.unaryRoot b o .top)) hb
        rw [OBinCtx.compose_assoc] at hc_eq
        exact ⟨hc_eq, hs, hle, hstep⟩
      · refine ⟨rfl, ?_, Nat.le_of_not_lt hb, rfl⟩
        dsimp only [OBinCtx.size] at hc ⊢; omega
  | binLeft b o lCtx r ih =>
      rw [findCtxSplit]
      split_ifs with hl
      · obtain ⟨hc_eq, hs, hle, hstep⟩ := ih (upper.compose (.binLeft b o .top r)) hl
        rw [OBinCtx.compose_assoc] at hc_eq
        exact ⟨hc_eq, hs, hle, hstep⟩
      · refine ⟨rfl, ?_, Nat.le_of_not_lt hl, rfl⟩
        dsimp only [OBinCtx.size] at hc ⊢; omega
  | binRight b o l rCtx ih =>
      rw [findCtxSplit]
      split_ifs with hr
      · obtain ⟨hc_eq, hs, hle, hstep⟩ := ih (upper.compose (.binRight b o l .top)) hr
        rw [OBinCtx.compose_assoc] at hc_eq
        exact ⟨hc_eq, hs, hle, hstep⟩
      · refine ⟨rfl, ?_, Nat.le_of_not_lt hr, rfl⟩
        dsimp only [OBinCtx.size] at hc ⊢; omega

private def compileTopCirc {R : Type} [Zero R] [One R] {n N : Nat} (hBag : List (Fin N))
    (sTop sHole : Fin N → Nat × Nat) : ArithCirc R n :=
  if (List.finRange N).all fun v =>
      decide (sHole v = if v ∈ hBag then sTop v else (0, 0))
  then .const 1 else .const 0

private theorem compileTopCirc_spec {R : Type} [CommRing R] {n N : Nat} (hBag : List (Fin N))
    (sTop sHole : Fin N → Nat × Nat) :
    (compileTopCirc (R := R) (n := n) hBag sTop sHole).size = 1 ∧
    ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S)
      (A : Fin N → Fin N → S),
      (compileTopCirc (R := R) (n := n) hBag sTop sHole).evalRing ι x =
        evalDP1 A .top hBag sTop sHole := by
  refine ⟨by dsimp only [compileTopCirc]; split_ifs <;> rfl, fun ι x A => ?_⟩
  rw [evalDP1_top]
  dsimp only [compileTopCirc]
  have hall : ((List.finRange N).all fun v =>
      decide (sHole v = if v ∈ hBag then sTop v else (0, 0))) = true ↔
      ∀ v : Fin N, sHole v = if v ∈ hBag then sTop v else (0, 0) := by
    simp [List.all_eq_true]
  split_ifs with h1 h2 h3
  · exact ι.map_one
  · exact absurd (hall.mp h1) h2
  · exact absurd (hall.mpr h3) h1
  · exact ι.map_zero

private theorem evalDP1_unaryRoot_top {R : Type} [CommRing R] {N : Nat}
    (A : Fin N → Fin N → R) (b : List (Fin N)) (o : List (Fin N × Fin N))
    (hBag : List (Fin N)) (sTop sHole : Fin N → Nat × Nat) :
    evalDP1 A (.unaryRoot b o .top) hBag sTop sHole =
      evalRegion A o.toFinset (b.toFinset ∪ hBag.toFinset) b sTop sHole := by
  have hall : (OBinCtx.unaryRoot b o .top).allOwned.toFinset = o.toFinset := by
    simp [OBinCtx.allOwned]
  have hvert : (OBinCtx.unaryRoot b o .top).vertSet = b.toFinset := by
    ext v; simp [OBinCtx.vertSet, OBinCtx.hasVert, memBool_iff]
  dsimp only [evalDP1]
  rw [hall, hvert]
  rfl

private theorem evalDP0_unary_top {R : Type} [CommRing R] {N : Nat} (B : Nat)
    (A : Fin N → Fin N → R) (b : List (Fin N)) (o : List (Fin N × Fin N)) (ch : OBinTree N)
    (hval : (OBinTree.unary b o ch).Valid B) (hnd : (OBinTree.unary b o ch).allOwned.Nodup)
    (hri : ∀ v : Fin N, (OBinTree.unary b o ch).LocalRI v)
    (sTop : Fin N → Nat × Nat) (htop_bd : ∀ v ∈ b, (sTop v).1 ≤ 1 ∧ (sTop v).2 ≤ 1) :
    evalDP0 A (.unary b o ch) sTop =
      ∑ mc ∈ (allMaskVecs ch.bag.length).toFinset,
        evalRegion A o.toFinset (b.toFinset ∪ ch.bag.toFinset) b sTop (evalMask ch.bag mc) *
          evalDP0 A ch (evalMask ch.bag mc) := by
  have h := evalDP0_plug B A (.unaryRoot b o .top) ch hval hnd hri sTop htop_bd
  simpa only [OBinCtx.plug, evalDP1_unaryRoot_top] using h

private theorem evalDP0_binary_top {R : Type} [CommRing R] {N : Nat} (B : Nat)
    (A : Fin N → Fin N → R) (b : List (Fin N)) (o : List (Fin N × Fin N)) (l r : OBinTree N)
    (hval : (OBinTree.binary b o l r).Valid B) (hnd : (OBinTree.binary b o l r).allOwned.Nodup)
    (hri : ∀ v : Fin N, (OBinTree.binary b o l r).LocalRI v)
    (sTop : Fin N → Nat × Nat) (htop_bd : ∀ v ∈ b, (sTop v).1 ≤ 1 ∧ (sTop v).2 ≤ 1) :
    evalDP0 A (.binary b o l r) sTop =
      ∑ ml ∈ (allMaskVecs l.bag.length).toFinset,
        (∑ mr ∈ (allMaskVecs r.bag.length).toFinset,
          evalRegion A o.toFinset (b.toFinset ∪ l.bag.toFinset ∪ r.bag.toFinset) b sTop
            (addDegMask (evalMask r.bag mr) (evalMask l.bag ml)) *
          evalDP0 A r (evalMask r.bag mr)) *
        evalDP0 A l (evalMask l.bag ml) := by
  have h1 := evalDP0_plug B A (.binLeft b o .top r) l hval hnd hri sTop htop_bd
  dsimp only [OBinCtx.plug] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun ml _ => ?_
  rw [evalDP1_binLeft_top B A b o r l hval hnd hri sTop htop_bd ml]

private theorem owned_length_le_sq {N B : Nat} {b : List (Fin N)} {o : List (Fin N × Fin N)}
    (hbl : b.length ≤ B) (ho_nd : o.Nodup) (hsub : ∀ p ∈ o, p.1 ∈ b ∧ p.2 ∈ b) :
    o.length ≤ B * B := by
  have h1 : o.toFinset ⊆ b.toFinset ×ˢ b.toFinset := fun p hp => by
    have h12 := hsub p (List.mem_toFinset.mp hp)
    exact Finset.mem_product.mpr ⟨List.mem_toFinset.mpr h12.1, List.mem_toFinset.mpr h12.2⟩
  have h2 := Finset.card_le_card h1
  rw [List.toFinset_card_of_nodup ho_nd, Finset.card_product] at h2
  have h3 : b.toFinset.card ≤ b.length := List.toFinset_card_le b
  exact h2.trans (Nat.mul_le_mul (h3.trans hbl) (h3.trans hbl))

private theorem sumCircList_map_spec {α R : Type} [CommRing R] {n : Nat}
    (xs : List α) (f : α → ArithCirc R n) (K : Nat) (hK : ∀ x ∈ xs, (f x).size ≤ K) :
    (sumCircList (xs.map f)).size ≤ xs.length * (K + 1) + 1 ∧
    ∀ {S : Type} [CommRing S] (ι : R →+* S) (v : Fin n → S),
      (sumCircList (xs.map f)).evalRing ι v = (xs.map fun x => (f x).evalRing ι v).sum := by
  have hs := sumCircList_spec (xs.map f)
  have hbd : ∀ (L : List α), (∀ x ∈ L, (f x).size ≤ K) →
      ((L.map f).map ArithCirc.size).sum ≤ L.length * K := by
    intro L hL
    induction L with
    | nil => simp
    | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        have h1 := hL a List.mem_cons_self
        have h2 := ih fun y hy => hL y (List.mem_cons_of_mem _ hy)
        omega
  refine ⟨?_, fun ι v => ?_⟩
  · have hsum := hbd xs hK
    have hlen : (xs.map f).length = xs.length := List.length_map _
    calc
      (sumCircList (xs.map f)).size ≤ ((xs.map f).map ArithCirc.size).sum + (xs.map f).length + 1 := hs.1
      _ ≤ xs.length * K + xs.length + 1 := by rw [hlen]; omega
      _ = xs.length * (K + 1) + 1 := by ring
  · rw [hs.2 ι v, List.map_map]; rfl

private theorem mul_le_pow_two {a W E : Nat} (ha : 2 * a ≤ W) :
    2 ^ E * a ^ E ≤ W ^ E := by
  rw [← Nat.mul_pow]
  exact Nat.pow_le_pow_left ha E

private def compileSideCirc {R : Type} [Zero R] [One R] {n N : Nat}
    (M : Fin N → Fin N → Option (ABPLabel R n))
    (b : List (Fin N)) (o : List (Fin N × Fin N)) (otherBag : List (Fin N))
    (sTop sOther : Fin N → Nat × Nat) (side : OBinTree N)
    (compSide : (Fin N → Nat × Nat) → ArithCirc R n) : ArithCirc R n :=
  sumCircList ((allMaskVecs side.bag.length).map fun ms =>
    .mul (compileRegionCirc M o (b.toFinset ∪ otherBag.toFinset ∪ side.bag.toFinset) b
            sTop (addDegMask (evalMask side.bag ms) sOther))
         (compSide (evalMask side.bag ms)))

private theorem compileSideCirc_spec {R : Type} [CommRing R] {n N B : Nat}
    (M : Fin N → Fin N → Option (ABPLabel R n))
    (b : List (Fin N)) (o : List (Fin N × Fin N)) (ho_nd : o.Nodup) (ho_len : o.length ≤ B * B)
    (otherBag : List (Fin N)) (sTop sOther : Fin N → Nat × Nat)
    (side : OBinTree N) (hs_blen : side.bag.length ≤ B)
    (compSide : (Fin N → Nat × Nat) → ArithCirc R n) (K : Nat)
    (hspec : ∀ ms,
      (compSide (evalMask side.bag ms)).size ≤ K ∧
      ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
        (compSide (evalMask side.bag ms)).evalRing ι x =
          evalDP0 (evalTemplateMat ι x M) side (evalMask side.bag ms)) :
    (compileSideCirc M b o otherBag sTop sOther side compSide).size ≤
      (4 ^ B) * (((4 * (B * B) + 2) * 2 ^ (B * B) + 1) + K + 2) + 1 ∧
    ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
      (compileSideCirc M b o otherBag sTop sOther side compSide).evalRing ι x =
        ∑ ms ∈ (allMaskVecs side.bag.length).toFinset,
          evalRegion (evalTemplateMat ι x M) o.toFinset
            (b.toFinset ∪ otherBag.toFinset ∪ side.bag.toFinset) b sTop
            (addDegMask (evalMask side.bag ms) sOther) *
          evalDP0 (evalTemplateMat ι x M) side (evalMask side.bag ms) := by
  let fn := fun ms : Fin side.bag.length → Fin 2 × Fin 2 =>
    ArithCirc.mul
      (compileRegionCirc M o (b.toFinset ∪ otherBag.toFinset ∪ side.bag.toFinset) b
        sTop (addDegMask (evalMask side.bag ms) sOther))
      (compSide (evalMask side.bag ms))
  have hfn : ∀ ms ∈ allMaskVecs side.bag.length,
      (fn ms).size ≤ ((4 * (B * B) + 2) * 2 ^ (B * B) + 1) + K + 1 := fun ms _ => by
    have hreg := (compileRegionCirc_spec M o ho_nd ho_len
      (b.toFinset ∪ otherBag.toFinset ∪ side.bag.toFinset) b
      sTop (addDegMask (evalMask side.bag ms) sOther)).1
    have hc := (hspec ms).1
    dsimp only [fn, ArithCirc.size]; omega
  have hsum := sumCircList_map_spec (allMaskVecs side.bag.length) fn
    (((4 * (B * B) + 2) * 2 ^ (B * B) + 1) + K + 1) hfn
  have hmlen : (allMaskVecs side.bag.length).length ≤ 4 ^ B := by
    rw [allMaskVecs_length]; exact Nat.pow_le_pow_right (by decide) hs_blen
  refine ⟨hsum.1.trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ hmlen)), fun ι x => ?_⟩
  dsimp only [compileSideCirc]
  rw [hsum.2 ι x, List.sum_toFinset _ (allMaskVecs_nodup side.bag.length)]
  congr 1
  refine List.map_congr_left fun ms _ => ?_
  have hreg := (compileRegionCirc_spec M o ho_nd ho_len
    (b.toFinset ∪ otherBag.toFinset ∪ side.bag.toFinset) b
    sTop (addDegMask (evalMask side.bag ms) sOther)).2 ι x
  have hc := (hspec ms).2 ι x
  dsimp only [fn, ArithCirc.evalRing]; rw [hreg, hc]

private def compile0Bot {R : Type} [Zero R] [One R] {n N : Nat}
    (M : Fin N → Fin N → Option (ABPLabel R n))
    (h : OBinTree N)
    (comp0 : (sub : OBinTree N) → sub.size < h.size → (Fin N → Nat × Nat) → ArithCirc R n)
    (sTop : Fin N → Nat × Nat) : ArithCirc R n :=
  match h with
  | .leaf b o => compileRegionCirc M o b.toFinset b sTop (fun _ => (0, 0))
  | .unary b o ch =>
      sumCircList ((allMaskVecs ch.bag.length).map fun mc =>
        .mul (compileRegionCirc M o (b.toFinset ∪ ch.bag.toFinset) b sTop (evalMask ch.bag mc))
             (comp0 ch (by dsimp [OBinTree.size]; omega) (evalMask ch.bag mc)))
  | .binary b o l r =>
      sumCircList ((allMaskVecs l.bag.length).map fun ml =>
        .mul (compileSideCirc M b o l.bag sTop (evalMask l.bag ml) r
                (fun s => comp0 r (by dsimp [OBinTree.size]; omega) s))
             (comp0 l (by dsimp [OBinTree.size]; omega) (evalMask l.bag ml)))

private def compileStepCirc {R : Type} [Zero R] [One R] {n N : Nat}
    (M : Fin N → Fin N → Option (ABPLabel R n)) (step : OBinCtx N) (midBag2 : List (Fin N))
    (comp0 : (side : OBinTree N) → side.size < step.size → (Fin N → Nat × Nat) → ArithCirc R n)
    (sTop sHole : Fin N → Nat × Nat) : ArithCirc R n :=
  match step with
  | .top => .const 0
  | .unaryRoot b o _ => compileRegionCirc M o (b.toFinset ∪ midBag2.toFinset) b sTop sHole
  | .binLeft b o l0 r =>
      compileSideCirc M b o midBag2 sTop sHole r (fun s => comp0 r (by dsimp [OBinCtx.size]; omega) s)
  | .binRight b o l r0 =>
      compileSideCirc M b o midBag2 sTop sHole l (fun s => comp0 l (by dsimp [OBinCtx.size]; omega) s)

mutual
  private def compile0 {R : Type} [Zero R] [One R] {n N : Nat}
      (M : Fin N → Fin N → Option (ABPLabel R n)) (t : OBinTree N) (sTop : Fin N → Nat × Nat) :
      ArithCirc R n :=
    if hgt1 : 1 < t.size then
      let bound := t.size / 2
      have hgt : t.size > bound := by dsimp only [bound]; omega
      let split := descendHeavy .top t bound
      let c := split.1
      let h := split.2
      have hsp := descendHeavy_spec .top t bound hgt
      have hsz_plug : c.size + h.size = t.size := by
        have hs := OBinCtx.size_plug c h
        rw [show c = split.1 from rfl, show h = split.2 from rfl] at hs
        rw [hsp.1] at hs; exact hs.symm
      have hc_lt : c.size < t.size := by
        have h2 : h.size > bound := hsp.2.1
        dsimp only [bound] at h2; omega
      sumCircList ((allMaskVecs h.bag.length).map fun m =>
        let topPart := compile1 M c h.bag sTop (evalMask h.bag m)
        let botPart := compile0Bot M h
          (fun sub hlt s =>
            have hlt_t : sub.size < t.size := by omega
            compile0 M sub s)
          (evalMask h.bag m)
        .mul topPart botPart)
    else
      match t with
      | .leaf b o => compileRegionCirc M o b.toFinset b sTop (fun _ => (0, 0))
      | _ => .const 0
  termination_by t.size

  private def compile1 {R : Type} [Zero R] [One R] {n N : Nat}
      (M : Fin N → Fin N → Option (ABPLabel R n)) (c : OBinCtx N) (hBag : List (Fin N))
      (sTop sHole : Fin N → Nat × Nat) : ArithCirc R n :=
    if hgt1 : 1 < c.size then
      let bound := c.size / 2
      have hgt : c.size > bound := by dsimp only [bound]; omega
      let split := findCtxSplit .top c bound
      let upper := split.1
      let step := split.2.1
      let below := split.2.2
      have hsp := findCtxSplit_spec .top c bound hgt
      have hsz_sum : upper.size + step.size + below.size = c.size := by
        have h1 := OBinCtx.size_compose upper (step.compose below)
        have h2 := OBinCtx.size_compose step below
        have htop_c : (OBinCtx.top.compose c).size = c.size := by simp [OBinCtx.compose]
        have hsp1 : (upper.compose (step.compose below)).size = (OBinCtx.top.compose c).size :=
          congrArg OBinCtx.size hsp.1
        rw [h1, h2, htop_c] at hsp1
        omega
      have hup_lt : upper.size < c.size := by
        have h1 : step.size + below.size > bound := hsp.2.1
        dsimp only [bound] at h1
        have hsz : upper.size + (step.size + below.size) = c.size := by omega
        omega
      have hbel_lt : below.size < c.size := by
        have h1 : below.size ≤ bound := hsp.2.2.1
        dsimp only [bound] at h1; omega
      let midBag1 := (step.compose below).bag hBag
      let midBag2 := below.bag hBag
      sumCircList ((allMaskVecs midBag1.length).map fun mu =>
        .mul (compile1 M upper midBag1 sTop (evalMask midBag1 mu))
          (sumCircList ((allMaskVecs midBag2.length).map fun mb =>
            let stepCirc := compileStepCirc M step midBag2
              (fun side hlt s =>
                have hlt_c : side.size < c.size := by omega
                compile0 M side s)
              (evalMask midBag1 mu) (evalMask midBag2 mb)
            .mul stepCirc (compile1 M below hBag (evalMask midBag2 mb) sHole))))
    else
      match c with
      | .top => compileTopCirc hBag sTop sHole
      | .unaryRoot b o .top => compileRegionCirc M o (b.toFinset ∪ hBag.toFinset) b sTop sHole
      | _ => .const 0
  termination_by c.size
end

private theorem compile0Bot_spec {R : Type} [CommRing R] {n N B : Nat}
    (M : Fin N → Fin N → Option (ABPLabel R n))
    (h : OBinTree N)
    (comp0 : (sub : OBinTree N) → sub.size < h.size → (Fin N → Nat × Nat) → ArithCirc R n)
    (childBound K : Nat) (hval : h.Valid B) (hnd : h.allOwned.Nodup) (hri : ∀ v, h.LocalRI v)
    (hchild_bd : h.childSizeLe childBound)
    (sTop : Fin N → Nat × Nat) (htop_bd : ∀ v ∈ h.bag, (sTop v).1 ≤ 1 ∧ (sTop v).2 ≤ 1)
    (hrec : ∀ sub, (hlt : sub.size < h.size) → sub.size ≤ childBound →
      sub.Valid B → sub.allOwned.Nodup → (∀ v, sub.LocalRI v) →
      ∀ s, (∀ v ∈ sub.bag, (s v).1 ≤ 1 ∧ (s v).2 ≤ 1) →
        (comp0 sub hlt s).size ≤ K ∧
        ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
          (comp0 sub hlt s).evalRing ι x = evalDP0 (evalTemplateMat ι x M) sub s) :
    (compile0Bot M h comp0 sTop).size ≤
      2 * (4 ^ B) ^ 2 * K + 3 * (4 ^ B) ^ 2 * (((4 * (B * B) + 2) * 2 ^ (B * B) + 1) + 3) + 1 ∧
    ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
      (compile0Bot M h comp0 sTop).evalRing ι x = evalDP0 (evalTemplateMat ι x M) h sTop := by
  let P_reg := (4 * (B * B) + 2) * 2 ^ (B * B) + 1
  let M_mask := 4 ^ B
  have hm1 : 1 ≤ M_mask := Nat.one_le_pow _ _ (by decide)
  have hm_sq : M_mask ≤ M_mask ^ 2 := by
    calc M_mask = M_mask * 1 := (Nat.mul_one M_mask).symm
      _ ≤ M_mask * M_mask := Nat.mul_le_mul_left M_mask hm1
      _ = M_mask ^ 2 := (Nat.pow_two M_mask).symm
  have hm2 : 1 ≤ M_mask ^ 2 := le_trans hm1 hm_sq
  cases h with
  | leaf b o =>
      dsimp only [compile0Bot]
      have ho_len := owned_length_le_sq hval.2.1 hval.2.2.1 hval.2.2.2
      have hreg := compileRegionCirc_spec M o hval.2.2.1 ho_len b.toFinset b sTop (fun _ => (0, 0))
      have hsz : P_reg ≤ 2 * M_mask ^ 2 * K + 3 * M_mask ^ 2 * (P_reg + 3) + 1 := by
        have h1 : P_reg ≤ 3 * 1 * (P_reg + 3) := by omega
        have h2 : 3 * 1 * (P_reg + 3) ≤ 3 * M_mask ^ 2 * (P_reg + 3) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hm2)
        omega
      refine ⟨hreg.1.trans hsz, fun ι x => ?_⟩
      have hv : b.toFinset = (OBinTree.leaf b o).vertSet := by
        ext v; simp [OBinTree.vertSet, OBinTree.hasVert, memBool_iff]
      dsimp only [evalDP0, OBinTree.allOwned, OBinTree.bag]
      rw [← hv]; exact hreg.2 ι x
  | unary b o ch =>
      dsimp only [compile0Bot]
      have hch_bd : ch.size ≤ childBound := hchild_bd
      have hch_lt : ch.size < (OBinTree.unary b o ch).size := by dsimp [OBinTree.size]; omega
      have hch_val := hval.2.2.2.2
      have hch_nd := (List.nodup_append.mp hnd).2.1
      have hch_ri := fun v => (hri v).1
      have hch_bnd := OBinTree.bag_nodup_of_valid B ch hch_val
      have hch_blen : ch.bag.length ≤ B := by
        cases ch with | leaf _ _ | unary _ _ _ | binary _ _ _ _ => exact hch_val.2.1
      have hch_mlen : (allMaskVecs ch.bag.length).length ≤ M_mask := by
        rw [allMaskVecs_length]; exact Nat.pow_le_pow_right (by decide) hch_blen
      have ho_len := owned_length_le_sq hval.2.1 hval.2.2.1 hval.2.2.2.1
      let fn := fun mc : Fin ch.bag.length → Fin 2 × Fin 2 =>
        ArithCirc.mul (compileRegionCirc M o (b.toFinset ∪ ch.bag.toFinset) b sTop (evalMask ch.bag mc))
          (comp0 ch hch_lt (evalMask ch.bag mc))
      have hfn : ∀ mc ∈ allMaskVecs ch.bag.length, (fn mc).size ≤ P_reg + K + 1 := fun mc _ => by
        have hreg := (compileRegionCirc_spec M o hval.2.2.1 ho_len
          (b.toFinset ∪ ch.bag.toFinset) b sTop (evalMask ch.bag mc)).1
        have hc := (hrec ch hch_lt hch_bd hch_val hch_nd hch_ri (evalMask ch.bag mc)
          (fun v _ => evalMask_le_one hch_bnd mc v)).1
        dsimp only [fn, ArithCirc.size]; omega
      have hsum := sumCircList_map_spec (allMaskVecs ch.bag.length) fn (P_reg + K + 1) hfn
      have hle_tot : M_mask * (P_reg + K + 2) + 1 ≤
          2 * M_mask ^ 2 * K + 3 * M_mask ^ 2 * (P_reg + 3) + 1 := by
        have h1 : M_mask * K ≤ 2 * M_mask ^ 2 * K := by
          have : M_mask ≤ 2 * M_mask ^ 2 := by omega
          exact Nat.mul_le_mul_right K this
        have h2 : M_mask * (P_reg + 2) ≤ 3 * M_mask ^ 2 * (P_reg + 3) := by
          have h2a : M_mask * (P_reg + 2) ≤ M_mask ^ 2 * (P_reg + 3) :=
            Nat.mul_le_mul hm_sq (by omega)
          have h2b : M_mask ^ 2 * (P_reg + 3) ≤ 3 * M_mask ^ 2 * (P_reg + 3) :=
            Nat.mul_le_mul_right _ (by omega)
          exact h2a.trans h2b
        have hexp : M_mask * (P_reg + K + 2) = M_mask * (P_reg + 2) + M_mask * K := by ring
        omega
      refine ⟨hsum.1.trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ hch_mlen) |>.trans hle_tot),
        fun ι x => ?_⟩
      rw [hsum.2 ι x, evalDP0_unary_top B (evalTemplateMat ι x M) b o ch hval hnd hri sTop htop_bd,
        List.sum_toFinset _ (allMaskVecs_nodup ch.bag.length)]
      congr 1
      refine List.map_congr_left fun mc _ => ?_
      have hreg := (compileRegionCirc_spec M o hval.2.2.1 ho_len
        (b.toFinset ∪ ch.bag.toFinset) b sTop (evalMask ch.bag mc)).2 ι x
      have hc := (hrec ch hch_lt hch_bd hch_val hch_nd hch_ri (evalMask ch.bag mc)
        (fun v _ => evalMask_le_one hch_bnd mc v)).2 ι x
      dsimp only [fn, ArithCirc.evalRing]; rw [hreg, hc]
  | binary b o l r =>
      dsimp only [compile0Bot]
      have hl_bd : l.size ≤ childBound := hchild_bd.1
      have hr_bd : r.size ≤ childBound := hchild_bd.2
      have hl_lt : l.size < (OBinTree.binary b o l r).size := by dsimp [OBinTree.size]; omega
      have hr_lt : r.size < (OBinTree.binary b o l r).size := by dsimp [OBinTree.size]; omega
      have hnd_a := List.nodup_append.mp hnd
      have hl_nd := (List.nodup_append.mp hnd_a.1).2.1
      have hr_nd := hnd_a.2.1
      have hl_val := hval.2.2.2.2.1
      have hr_val := hval.2.2.2.2.2
      have hl_bnd := OBinTree.bag_nodup_of_valid B l hl_val
      have hr_bnd := OBinTree.bag_nodup_of_valid B r hr_val
      have hl_ri := fun v => (hri v).1
      have hr_ri := fun v => (hri v).2.1
      have hl_blen : l.bag.length ≤ B := by
        cases l with | leaf _ _ | unary _ _ _ | binary _ _ _ _ => exact hl_val.2.1
      have hr_blen : r.bag.length ≤ B := by
        cases r with | leaf _ _ | unary _ _ _ | binary _ _ _ _ => exact hr_val.2.1
      have hl_mlen : (allMaskVecs l.bag.length).length ≤ M_mask := by
        rw [allMaskVecs_length]; exact Nat.pow_le_pow_right (by decide) hl_blen
      have ho_len := owned_length_le_sq hval.2.1 hval.2.2.1 hval.2.2.2.1
      let fnL := fun ml : Fin l.bag.length → Fin 2 × Fin 2 =>
        ArithCirc.mul
          (compileSideCirc M b o l.bag sTop (evalMask l.bag ml) r (fun s => comp0 r hr_lt s))
          (comp0 l hl_lt (evalMask l.bag ml))
      have hside : ∀ ml,
          (compileSideCirc M b o l.bag sTop (evalMask l.bag ml) r (fun s => comp0 r hr_lt s)).size ≤
            M_mask * (P_reg + K + 2) + 1 ∧
          ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
            (compileSideCirc M b o l.bag sTop (evalMask l.bag ml) r (fun s => comp0 r hr_lt s)).evalRing ι x =
              ∑ mr ∈ (allMaskVecs r.bag.length).toFinset,
                evalRegion (evalTemplateMat ι x M) o.toFinset
                  (b.toFinset ∪ l.bag.toFinset ∪ r.bag.toFinset) b sTop
                  (addDegMask (evalMask r.bag mr) (evalMask l.bag ml)) *
                evalDP0 (evalTemplateMat ι x M) r (evalMask r.bag mr) := fun ml =>
        compileSideCirc_spec M b o hval.2.2.1 ho_len l.bag sTop (evalMask l.bag ml) r hr_blen
          (fun s => comp0 r hr_lt s) K fun mr => hrec r hr_lt hr_bd hr_val hr_nd hr_ri (evalMask r.bag mr)
            (fun v _ => evalMask_le_one hr_bnd mr v)
      have hfnL : ∀ ml ∈ allMaskVecs l.bag.length,
          (fnL ml).size ≤ (M_mask + 1) * K + M_mask * (P_reg + 2) + 2 := fun ml _ => by
        have h1 := (hside ml).1
        have h2 := (hrec l hl_lt hl_bd hl_val hl_nd hl_ri (evalMask l.bag ml)
          (fun v _ => evalMask_le_one hl_bnd ml v)).1
        have : M_mask * (P_reg + K + 2) + K = (M_mask + 1) * K + M_mask * (P_reg + 2) := by ring
        dsimp only [fnL, ArithCirc.size]; omega
      have hsum := sumCircList_map_spec (allMaskVecs l.bag.length) fnL
        ((M_mask + 1) * K + M_mask * (P_reg + 2) + 2) hfnL
      have hle_tot : M_mask * ((M_mask + 1) * K + M_mask * (P_reg + 2) + 3) + 1 ≤
          2 * M_mask ^ 2 * K + 3 * M_mask ^ 2 * (P_reg + 3) + 1 := by
        have h1 : M_mask * (M_mask + 1) * K ≤ 2 * M_mask ^ 2 * K := by
          have : M_mask * (M_mask + 1) ≤ 2 * M_mask ^ 2 := by
            rw [Nat.mul_add, Nat.mul_one, ← Nat.pow_two]; omega
          exact Nat.mul_le_mul_right K this
        have h2 : M_mask * (M_mask * (P_reg + 2) + 3) ≤ 3 * M_mask ^ 2 * (P_reg + 3) := by
          have h2a : M_mask * (M_mask * (P_reg + 2)) = M_mask ^ 2 * (P_reg + 2) := by ring
          have h2b : 3 * M_mask ≤ 2 * M_mask ^ 2 * (P_reg + 3) := by
            have hP_ge : 4 ≤ P_reg + 3 := by dsimp only [P_reg]; omega
            calc 3 * M_mask ≤ 4 * M_mask := by omega
              _ ≤ (P_reg + 3) * M_mask ^ 2 := Nat.mul_le_mul hP_ge hm_sq
              _ ≤ 2 * ((P_reg + 3) * M_mask ^ 2) := by omega
              _ = 2 * M_mask ^ 2 * (P_reg + 3) := by ring
          have h2c : M_mask ^ 2 * (P_reg + 2) ≤ M_mask ^ 2 * (P_reg + 3) :=
            Nat.mul_le_mul_left _ (by omega)
          have h2d : M_mask * (M_mask * (P_reg + 2) + 3) = M_mask ^ 2 * (P_reg + 2) + 3 * M_mask := by ring
          rw [h2d]; linarith
        have hexp : M_mask * ((M_mask + 1) * K + M_mask * (P_reg + 2) + 3) =
            M_mask * (M_mask + 1) * K + M_mask * (M_mask * (P_reg + 2) + 3) := by ring
        rw [hexp]; linarith
      refine ⟨hsum.1.trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ hl_mlen) |>.trans hle_tot),
        fun ι x => ?_⟩
      rw [hsum.2 ι x, evalDP0_binary_top B (evalTemplateMat ι x M) b o l r hval hnd hri sTop htop_bd,
        List.sum_toFinset _ (allMaskVecs_nodup l.bag.length)]
      congr 1
      refine List.map_congr_left fun ml _ => ?_
      have h1 := (hside ml).2 ι x
      have h2 := (hrec l hl_lt hl_bd hl_val hl_nd hl_ri (evalMask l.bag ml)
        (fun v _ => evalMask_le_one hl_bnd ml v)).2 ι x
      dsimp only [fnL, ArithCirc.evalRing]; rw [h1, h2]

private theorem compileStepCirc_spec {R : Type} [CommRing R] {n N B : Nat}
    (M : Fin N → Fin N → Option (ABPLabel R n)) (step : OBinCtx N) (h : OBinTree N)
    (comp0 : (side : OBinTree N) → side.size < step.size → (Fin N → Nat × Nat) → ArithCirc R n)
    (K : Nat)
    (hstep_non_top : step.isStep)
    (hval : (step.plug h).Valid B) (hnd : (step.plug h).allOwned.Nodup) (hri : ∀ v, (step.plug h).LocalRI v)
    (sTop : Fin N → Nat × Nat) (mHole : Fin h.bag.length → Fin 2 × Fin 2)
    (htop_bd : ∀ v ∈ step.bag h.bag, (sTop v).1 ≤ 1 ∧ (sTop v).2 ≤ 1)
    (hrec : ∀ side : OBinTree N, (hlt : side.size < step.size) → side.Valid B → side.allOwned.Nodup →
      (∀ v, side.LocalRI v) → ∀ s, (∀ v ∈ side.bag, (s v).1 ≤ 1 ∧ (s v).2 ≤ 1) →
        (comp0 side hlt s).size ≤ K ∧
        ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
          (comp0 side hlt s).evalRing ι x = evalDP0 (evalTemplateMat ι x M) side s) :
    (compileStepCirc M step h.bag comp0 sTop (evalMask h.bag mHole)).size ≤
      4 ^ B * (((4 * (B * B) + 2) * 2 ^ (B * B) + 1) + K + 2) + 1 ∧
    ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
      (compileStepCirc M step h.bag comp0 sTop (evalMask h.bag mHole)).evalRing ι x =
        evalDP1 (evalTemplateMat ι x M) step h.bag sTop (evalMask h.bag mHole) := by
  have hm1 : 1 ≤ 4 ^ B := Nat.one_le_pow _ _ (by decide)
  cases step with
  | top => exact False.elim hstep_non_top
  | unaryRoot b o sb =>
      change sb = .top at hstep_non_top
      subst hstep_non_top
      have ho_len := owned_length_le_sq hval.2.1 hval.2.2.1 hval.2.2.2.1
      have hreg := compileRegionCirc_spec M o hval.2.2.1 ho_len (b.toFinset ∪ h.bag.toFinset) b sTop
        (evalMask h.bag mHole)
      have hsz : ((4 * (B * B) + 2) * 2 ^ (B * B) + 1) ≤
          4 ^ B * (((4 * (B * B) + 2) * 2 ^ (B * B) + 1) + K + 2) + 1 := by
        have h1 : ((4 * (B * B) + 2) * 2 ^ (B * B) + 1) ≤
            1 * (((4 * (B * B) + 2) * 2 ^ (B * B) + 1) + K + 2) := by omega
        exact h1.trans (Nat.le_trans (Nat.mul_le_mul_right _ hm1) (Nat.le_succ _))
      refine ⟨hreg.1.trans hsz, fun ι x => ?_⟩
      dsimp only [compileStepCirc]
      rw [hreg.2 ι x, evalDP1_unaryRoot_top]
  | binLeft b o sl r =>
      change sl = .top at hstep_non_top
      subst hstep_non_top
      have hr_lt : r.size < (OBinCtx.binLeft b o .top r).size := by dsimp [OBinCtx.size]; omega
      have hr_val := hval.2.2.2.2.2
      have hr_bnd := OBinTree.bag_nodup_of_valid B r hr_val
      have hr_nd := (List.nodup_append.mp ((OBinCtx.allOwned_plug_perm (.binLeft b o .top r) h).nodup_iff.mp
        hnd |> List.nodup_append.mp).1).2.1
      have hr_ri : ∀ v, r.LocalRI v := fun v => (hri v).2.1
      have hr_blen : r.bag.length ≤ B := by
        cases r with | leaf _ _ | unary _ _ _ | binary _ _ _ _ => exact hr_val.2.1
      have ho_len := owned_length_le_sq hval.2.1 hval.2.2.1 hval.2.2.2.1
      have hside := compileSideCirc_spec M b o hval.2.2.1 ho_len h.bag sTop (evalMask h.bag mHole)
        r hr_blen (fun s => comp0 r hr_lt s) K
        fun mr => hrec r hr_lt hr_val hr_nd hr_ri (evalMask r.bag mr)
          (fun v _ => evalMask_le_one hr_bnd mr v)
      refine ⟨hside.1, fun ι x => ?_⟩
      dsimp only [compileStepCirc]
      rw [hside.2 ι x]
      have htop_b : ∀ v ∈ b, (sTop v).1 ≤ 1 ∧ (sTop v).2 ≤ 1 := by
        simpa [OBinCtx.bag] using htop_bd
      exact (evalDP1_binLeft_top B (evalTemplateMat ι x M) b o r h hval hnd hri sTop htop_b mHole).symm
  | binRight b o l sr =>
      change sr = .top at hstep_non_top
      subst hstep_non_top
      have hl_lt : l.size < (OBinCtx.binRight b o l .top).size := by dsimp [OBinCtx.size]; omega
      have hl_val := hval.2.2.2.2.1
      have hl_bnd := OBinTree.bag_nodup_of_valid B l hl_val
      have hl_nd := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp
        ((OBinCtx.allOwned_plug_perm (.binRight b o l .top) h).nodup_iff.mp hnd)).1).1).2.1
      have hl_ri : ∀ v, l.LocalRI v := fun v => (hri v).1
      have hl_blen : l.bag.length ≤ B := by
        cases l with | leaf _ _ | unary _ _ _ | binary _ _ _ _ => exact hl_val.2.1
      have ho_len := owned_length_le_sq hval.2.1 hval.2.2.1 hval.2.2.2.1
      have hside := compileSideCirc_spec M b o hval.2.2.1 ho_len h.bag sTop (evalMask h.bag mHole)
        l hl_blen (fun s => comp0 l hl_lt s) K
        fun ml => hrec l hl_lt hl_val hl_nd hl_ri (evalMask l.bag ml)
          (fun v _ => evalMask_le_one hl_bnd ml v)
      refine ⟨hside.1, fun ι x => ?_⟩
      dsimp only [compileStepCirc]
      rw [hside.2 ι x]
      have htop_b : ∀ v ∈ b, (sTop v).1 ≤ 1 ∧ (sTop v).2 ≤ 1 := by
        simpa [OBinCtx.bag] using htop_bd
      exact (evalDP1_binRight_top B (evalTemplateMat ι x M) b o l h hval hnd hri sTop htop_b mHole).symm

private def regSizeBound (B : Nat) : Nat := (4 * (B * B) + 2) * 2 ^ (B * B) + 1
private def maskCard (B : Nat) : Nat := 4 ^ B
private def treeCoeff0 (B : Nat) : Nat := 16 * (maskCard B) ^ 3 * (regSizeBound B + 4)
private def ctxCoeff1 (B : Nat) : Nat := 4 * (maskCard B) ^ 3 * treeCoeff0 B
private def expBound (B : Nat) : Nat := 8 * (B + 2)

private theorem compile_spec {R : Type} [CommRing R] {n N B : Nat}
    (M : Fin N → Fin N → Option (ABPLabel R n)) :
    ∀ W : Nat,
      (∀ t : OBinTree N, t.size ≤ W →
        t.Valid B → t.allOwned.Nodup → (∀ v : Fin N, t.LocalRI v) →
        ∀ sTop : Fin N → Nat × Nat, (∀ v ∈ t.bag, (sTop v).1 ≤ 1 ∧ (sTop v).2 ≤ 1) →
          (compile0 M t sTop).size ≤ treeCoeff0 B * (max 1 t.size) ^ expBound B ∧
          ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
            (compile0 M t sTop).evalRing ι x = evalDP0 (evalTemplateMat ι x M) t sTop) ∧
      (∀ (c : OBinCtx N) (h : OBinTree N), c.size ≤ W →
        (c.plug h).Valid B → (c.plug h).allOwned.Nodup → (∀ v : Fin N, (c.plug h).LocalRI v) →
        ∀ sTop sHole : Fin N → Nat × Nat,
        (∀ v ∈ c.bag h.bag, (sTop v).1 ≤ 1 ∧ (sTop v).2 ≤ 1) →
        (∀ v : Fin N, v ∉ h.bag → sHole v = (0, 0)) →
          (compile1 M c h.bag sTop sHole).size ≤ ctxCoeff1 B * (max 1 c.size) ^ expBound B ∧
          ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
            (compile1 M c h.bag sTop sHole).evalRing ι x =
              evalDP1 (evalTemplateMat ι x M) c h.bag sTop sHole) := by
  intro W
  have hm1 : 1 ≤ maskCard B := Nat.one_le_pow _ _ (by decide)
  have hm2 : maskCard B ≤ (maskCard B) ^ 2 := by
    calc maskCard B = maskCard B * 1 := (Nat.mul_one _).symm
      _ ≤ maskCard B * maskCard B := Nat.mul_le_mul_left _ hm1
      _ = (maskCard B) ^ 2 := (Nat.pow_two _).symm
  have hm3 : (maskCard B) ^ 2 ≤ (maskCard B) ^ 3 := by
    calc (maskCard B) ^ 2 = (maskCard B) ^ 2 * 1 := (Nat.mul_one _).symm
      _ ≤ (maskCard B) ^ 2 * maskCard B := Nat.mul_le_mul_left _ hm1
      _ = (maskCard B) ^ 3 := by ring
  have hm4 : (maskCard B) ^ 3 ≤ (maskCard B) ^ 4 := by
    calc (maskCard B) ^ 3 = (maskCard B) ^ 3 * 1 := (Nat.mul_one _).symm
      _ ≤ (maskCard B) ^ 3 * maskCard B := Nat.mul_le_mul_left _ hm1
      _ = (maskCard B) ^ 4 := by ring
  have hm1_2 : 1 ≤ (maskCard B) ^ 2 := le_trans hm1 hm2
  have hm1_3 : 1 ≤ (maskCard B) ^ 3 := le_trans hm1_2 hm3
  have hm_13 : maskCard B ≤ (maskCard B) ^ 3 := le_trans hm2 hm3
  have hpreg_ge : 1 ≤ regSizeBound B := by dsimp only [regSizeBound]; omega
  have hc0_ge_reg : regSizeBound B ≤ treeCoeff0 B := by
    dsimp only [treeCoeff0]
    calc regSizeBound B ≤ 16 * 1 * (regSizeBound B + 4) := by omega
      _ ≤ 16 * (maskCard B) ^ 3 * (regSizeBound B + 4) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hm1_3)
  have hc0_le_c1 : treeCoeff0 B ≤ ctxCoeff1 B := by
    dsimp only [ctxCoeff1]
    calc treeCoeff0 B ≤ 4 * 1 * treeCoeff0 B := by omega
      _ ≤ 4 * (maskCard B) ^ 3 * treeCoeff0 B :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hm1_3)
  have hc0_half : 4 * (4 * (maskCard B) ^ 3 * (regSizeBound B + 4)) = treeCoeff0 B := by
    dsimp only [treeCoeff0]; ring
  have hpow2E : 2 ^ expBound B = (maskCard B) ^ 4 * 65536 := by
    have hm : maskCard B = 2 ^ (2 * B) := by
      dsimp only [maskCard]; rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul]
    rw [hm, ← Nat.pow_mul, show 2 * B * 4 = 8 * B by ring, show (65536 : Nat) = 2 ^ 16 by decide,
      ← Nat.pow_add]
    rfl
  have hm_4_65 : ∀ k ≤ 16, k * (maskCard B) ^ 3 ≤ (maskCard B) ^ 4 * 65536 := fun k hk => by
    calc k * (maskCard B) ^ 3 ≤ 65536 * (maskCard B) ^ 3 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 65536 * (maskCard B) ^ 4 := Nat.mul_le_mul_left 65536 hm4
      _ = (maskCard B) ^ 4 * 65536 := Nat.mul_comm _ _
  induction W using Nat.strong_induction_on with
  | h W ih =>
      have htree_step : ∀ t : OBinTree N, t.size ≤ W → 1 < t.size →
          t.Valid B → t.allOwned.Nodup → (∀ v : Fin N, t.LocalRI v) →
          ∀ sTop : Fin N → Nat × Nat, (∀ v ∈ t.bag, (sTop v).1 ≤ 1 ∧ (sTop v).2 ≤ 1) →
          (compile0 M t sTop).size ≤ treeCoeff0 B * (max 1 t.size) ^ expBound B ∧
          ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
            (compile0 M t sTop).evalRing ι x = evalDP0 (evalTemplateMat ι x M) t sTop := by
        intro t htW ht2 htval htnd htri sTop htop_bd
        have hW_pos : 1 ≤ t.size := by omega
        have hW_pow_pos : 1 ≤ t.size ^ expBound B := Nat.one_le_pow _ _ hW_pos
        let bound := t.size / 2
        have hgt : t.size > bound := by dsimp only [bound]; omega
        let split := descendHeavy .top t bound
        let c := split.1; let h := split.2
        have hsp := descendHeavy_spec .top t bound hgt
        have hplug : c.plug h = t := hsp.1
        have hsz_plug : c.size + h.size = t.size := by
          have hs := OBinCtx.size_plug c h; rw [hplug] at hs; exact hs.symm
        have hc_le_b : c.size ≤ bound := by
          have hbig : h.size > bound := hsp.2.1
          dsimp only [bound] at hbig ⊢
          omega
        have hc_lt : c.size < W := by dsimp only [bound] at hc_le_b; omega
        have hplug_val : (c.plug h).Valid B := hplug ▸ htval
        have hplug_nd : (c.plug h).allOwned.Nodup := hplug ▸ htnd
        have hplug_ri : ∀ v, (c.plug h).LocalRI v := fun v => hplug ▸ htri v
        have hh_val := OBinTree.valid_plug_iff B c h hplug_val
        have hh_nd : h.allOwned.Nodup :=
          ((OBinCtx.allOwned_plug_perm c h).nodup_iff.mp hplug_nd |> List.nodup_append.mp).2.1
        have hh_ri : ∀ v, h.LocalRI v := fun v => (OBinCtx.localRI_plug v c h (hplug_ri v)).1
        have hih_c := (ih c.size hc_lt).2 c h (le_refl _) hplug_val hplug_nd hplug_ri
        have hc_top_bd : ∀ v ∈ c.bag h.bag, (sTop v).1 ≤ 1 ∧ (sTop v).2 ≤ 1 := by
          simpa [← OBinCtx.bag_plug c h, hplug] using htop_bd
        have hh_blen : h.bag.length ≤ B := by
          cases hh_eq : h with
          | leaf _ _ => exact (hh_eq ▸ hh_val).2.1
          | unary _ _ _ => exact (hh_eq ▸ hh_val).2.1
          | binary _ _ _ _ => exact (hh_eq ▸ hh_val).2.1
        have hh_bnd : h.bag.Nodup := OBinTree.bag_nodup_of_valid B h hh_val
        have hm_len : (allMaskVecs h.bag.length).length ≤ maskCard B := by
          rw [allMaskVecs_length]; exact Nat.pow_le_pow_right (by decide) hh_blen
        let fn := fun m : Fin h.bag.length → Fin 2 × Fin 2 =>
          ArithCirc.mul (compile1 M c h.bag sTop (evalMask h.bag m))
            (compile0Bot M h (fun sub _ s => compile0 M sub s) (evalMask h.bag m))
        let K_term := ctxCoeff1 B * (max 1 c.size) ^ expBound B +
          2 * (maskCard B) ^ 2 * (treeCoeff0 B * (max 1 bound) ^ expBound B) +
          3 * (maskCard B) ^ 2 * (regSizeBound B + 3) + 2
        have hbot_sp : ∀ m,
            (compile0Bot M h (fun sub _ s => compile0 M sub s) (evalMask h.bag m)).size ≤
              2 * (maskCard B) ^ 2 * (treeCoeff0 B * (max 1 bound) ^ expBound B) +
              3 * (maskCard B) ^ 2 * (regSizeBound B + 3) + 1 ∧
            ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
              (compile0Bot M h (fun sub _ s => compile0 M sub s) (evalMask h.bag m)).evalRing ι x =
                evalDP0 (evalTemplateMat ι x M) h (evalMask h.bag m) := fun m => by
          have hm_bd : ∀ v ∈ h.bag, (evalMask h.bag m v).1 ≤ 1 ∧ (evalMask h.bag m v).2 ≤ 1 :=
            fun v _ => evalMask_le_one hh_bnd m v
          have hrec_b : ∀ sub, (hlt : sub.size < h.size) → sub.size ≤ bound →
              sub.Valid B → sub.allOwned.Nodup → (∀ v, sub.LocalRI v) →
              ∀ s, (∀ v ∈ sub.bag, (s v).1 ≤ 1 ∧ (s v).2 ≤ 1) →
              (compile0 M sub s).size ≤ treeCoeff0 B * (max 1 bound) ^ expBound B ∧
              ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
                (compile0 M sub s).evalRing ι x = evalDP0 (evalTemplateMat ι x M) sub s := by
            intro sub _ hsub_bd hsub_v hsub_n hsub_r s hs
            have hltW : sub.size < W := by dsimp only [bound] at hsub_bd; omega
            have hsp0 := (ih sub.size hltW).1 sub (le_refl _) hsub_v hsub_n hsub_r s hs
            exact ⟨hsp0.1.trans (Nat.mul_le_mul_left _
              (Nat.pow_le_pow_left (Nat.max_le.mpr ⟨Nat.le_max_left 1 bound,
                hsub_bd.trans (Nat.le_max_right 1 bound)⟩) _)), hsp0.2⟩
          exact compile0Bot_spec M h (fun sub _ s => compile0 M sub s) bound
            (treeCoeff0 B * (max 1 bound) ^ expBound B) hh_val hh_nd hh_ri
            hsp.2.2 (evalMask h.bag m) hm_bd hrec_b
        have hfn : ∀ m ∈ allMaskVecs h.bag.length, (fn m).size ≤ K_term := fun m _ => by
          have htop := (hih_c sTop (evalMask h.bag m) hc_top_bd
            (fun v hv => evalMask_eq_zero_of_not_mem h.bag m hv)).1
          have hbot := (hbot_sp m).1
          dsimp only [fn, K_term, ArithCirc.size]; omega
        have hsum := sumCircList_map_spec (allMaskVecs h.bag.length) fn K_term hfn
        have hcomp_eq : compile0 M t sTop = sumCircList ((allMaskVecs h.bag.length).map fn) := by
          rw [compile0]; simp only [ht2, ↓reduceDIte]; rfl
        rw [hcomp_eq]
        refine ⟨?_, fun ι x => ?_⟩
        · rw [Nat.max_eq_right hW_pos]
          have h1 := hsum.1.trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ hm_len))
          have hmp_c := mul_le_pow_two (E := expBound B)
            (show 2 * max 1 c.size ≤ t.size by dsimp only [bound] at hc_le_b; omega)
          have hmp_b := mul_le_pow_two (E := expBound B)
            (show 2 * max 1 bound ≤ t.size by dsimp only [bound]; omega)
          rw [hpow2E] at hmp_c hmp_b
          have ha : 4 * (maskCard B * ctxCoeff1 B * (max 1 c.size) ^ expBound B) ≤
              treeCoeff0 B * t.size ^ expBound B := by
            have hc4 : 4 * (maskCard B * ctxCoeff1 B) ≤ (maskCard B) ^ 4 * 65536 * treeCoeff0 B := by
              have h16 : 4 * (maskCard B * (4 * (maskCard B) ^ 3 * treeCoeff0 B)) =
                  (16 * (maskCard B) ^ 4) * treeCoeff0 B := by ring
              have h65 : 16 * (maskCard B) ^ 4 ≤ (maskCard B) ^ 4 * 65536 := by
                rw [Nat.mul_comm ((maskCard B) ^ 4) 65536]; exact Nat.mul_le_mul_right _ (by decide)
              dsimp only [ctxCoeff1]; rw [h16]; exact Nat.mul_le_mul_right _ h65
            calc 4 * (maskCard B * ctxCoeff1 B * (max 1 c.size) ^ expBound B)
                = (4 * (maskCard B * ctxCoeff1 B)) * (max 1 c.size) ^ expBound B := by ring
              _ ≤ ((maskCard B) ^ 4 * 65536 * treeCoeff0 B) * (max 1 c.size) ^ expBound B :=
                  Nat.mul_le_mul_right _ hc4
              _ = treeCoeff0 B * ((maskCard B) ^ 4 * 65536 * (max 1 c.size) ^ expBound B) := by ring
              _ ≤ treeCoeff0 B * t.size ^ expBound B := Nat.mul_le_mul_left _ hmp_c
          have hb : 4 * (2 * (maskCard B) ^ 3 * (treeCoeff0 B * (max 1 bound) ^ expBound B)) ≤
              treeCoeff0 B * t.size ^ expBound B := by
            calc 4 * (2 * (maskCard B) ^ 3 * (treeCoeff0 B * (max 1 bound) ^ expBound B))
                = treeCoeff0 B * ((8 * (maskCard B) ^ 3) * (max 1 bound) ^ expBound B) := by ring
              _ ≤ treeCoeff0 B * ((maskCard B) ^ 4 * 65536 * (max 1 bound) ^ expBound B) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hm_4_65 8 (by decide)))
              _ ≤ treeCoeff0 B * t.size ^ expBound B := Nat.mul_le_mul_left _ hmp_b
          have hc : 4 * (3 * (maskCard B) ^ 3 * (regSizeBound B + 3) + 3 * maskCard B + 1) ≤
              treeCoeff0 B * t.size ^ expBound B := by
            have ho : 3 * (maskCard B) ^ 3 * (regSizeBound B + 3) + 3 * maskCard B + 1 ≤
                4 * (maskCard B) ^ 3 * (regSizeBound B + 4) := by
              have h3m : 3 * maskCard B + 1 ≤ 3 * (maskCard B) ^ 3 + (maskCard B) ^ 3 := by
                have := hm_13; have := hm1_3; omega
              have h3p : 3 * (maskCard B) ^ 3 * (regSizeBound B + 3) + 4 * (maskCard B) ^ 3 ≤
                  4 * (maskCard B) ^ 3 * (regSizeBound B + 4) := by
                have : (maskCard B) ^ 3 ≤ (maskCard B) ^ 3 * (regSizeBound B + 3) :=
                  Nat.le_mul_of_pos_right _ (by omega)
                ring_nf at *; omega
              omega
            calc 4 * (3 * (maskCard B) ^ 3 * (regSizeBound B + 3) + 3 * maskCard B + 1)
                ≤ 4 * (4 * (maskCard B) ^ 3 * (regSizeBound B + 4)) := Nat.mul_le_mul_left 4 ho
              _ = treeCoeff0 B := hc0_half
              _ ≤ treeCoeff0 B * t.size ^ expBound B := Nat.le_mul_of_pos_right _ hW_pow_pos
          have hexp : maskCard B * (K_term + 1) + 1 ≤
              maskCard B * ctxCoeff1 B * (max 1 c.size) ^ expBound B +
                2 * (maskCard B) ^ 3 * (treeCoeff0 B * (max 1 bound) ^ expBound B) +
                (3 * (maskCard B) ^ 3 * (regSizeBound B + 3) + 3 * maskCard B + 1) := by
            dsimp only [K_term]; ring_nf; omega
          omega
        · rw [hsum.2 ι x]
          have hdp := evalDP0_plug B (evalTemplateMat ι x M) c h hplug_val hplug_nd hplug_ri sTop
            (by simpa [hplug] using htop_bd)
          rw [hplug] at hdp
          rw [hdp, List.sum_toFinset _ (allMaskVecs_nodup h.bag.length)]
          congr 1
          refine List.map_congr_left fun m _ => ?_
          have htop := (hih_c sTop (evalMask h.bag m) hc_top_bd
            (fun v hv => evalMask_eq_zero_of_not_mem h.bag m hv)).2 ι x
          dsimp only [fn, ArithCirc.evalRing]
          rw [htop, (hbot_sp m).2 ι x]
      refine ⟨?_, ?_⟩
      · intro t htW htval htnd htri sTop htop_bd
        cases t with
        | leaf b o =>
            rw [compile0]; simp only [OBinTree.size, Nat.lt_irrefl, ↓reduceDIte]
            have ho_len := owned_length_le_sq htval.2.1 htval.2.2.1 htval.2.2.2
            have hreg := compileRegionCirc_spec M o htval.2.2.1 ho_len b.toFinset b sTop (fun _ => (0, 0))
            refine ⟨?_, fun ι x => ?_⟩
            · have hmax : (max 1 (OBinTree.leaf b o).size) ^ expBound B = 1 := by simp [OBinTree.size]
              change (compileRegionCirc M o b.toFinset b sTop fun _ => (0, 0)).size ≤
                treeCoeff0 B * (max 1 (OBinTree.leaf b o).size) ^ expBound B
              rw [hmax, Nat.mul_one]; exact hreg.1.trans hc0_ge_reg
            · have hv : b.toFinset = (OBinTree.leaf b o).vertSet := by
                ext v; simp [OBinTree.vertSet, OBinTree.hasVert, memBool_iff]
              dsimp only [evalDP0, OBinTree.allOwned, OBinTree.bag]
              rw [← hv]; exact hreg.2 ι x
        | unary b₀ o₀ ch₀ =>
            exact htree_step (.unary b₀ o₀ ch₀) htW (by have := ch₀.one_le_size; dsimp [OBinTree.size]; omega)
              htval htnd htri sTop htop_bd
        | binary b₀ o₀ l₀ r₀ =>
            exact htree_step (.binary b₀ o₀ l₀ r₀) htW
              (by have := l₀.one_le_size; have := r₀.one_le_size; dsimp [OBinTree.size]; omega)
              htval htnd htri sTop htop_bd
      · intro c h hcW hplug_val hplug_nd hplug_ri sTop sHole htop_bd hhole_off
        have hctx_step : 1 < c.size →
            (compile1 M c h.bag sTop sHole).size ≤ ctxCoeff1 B * (max 1 c.size) ^ expBound B ∧
            ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
              (compile1 M c h.bag sTop sHole).evalRing ι x =
                evalDP1 (evalTemplateMat ι x M) c h.bag sTop sHole := by
          intro hc2
          have hW_pos : 1 ≤ c.size := by omega
          have hW_pow_pos : 1 ≤ c.size ^ expBound B := Nat.one_le_pow _ _ hW_pos
          let bound := c.size / 2
          have hgt : c.size > bound := by dsimp only [bound]; omega
          let split := findCtxSplit .top c bound
          let upper := split.1; let step := split.2.1; let below := split.2.2
          have hsp := findCtxSplit_spec .top c bound hgt
          have hc_eq : upper.compose (step.compose below) = c := hsp.1
          have hsz_sum : upper.size + step.size + below.size = c.size := by
            have h1 := OBinCtx.size_compose upper (step.compose below)
            have h2 := OBinCtx.size_compose step below
            have h1' : (upper.compose (step.compose below)).size = upper.size + (step.compose below).size := h1
            rw [hc_eq, h2] at h1'; omega
          have hup_le : upper.size ≤ bound := by
            have hbig : step.size + below.size > bound := hsp.2.1
            dsimp only [bound] at hbig ⊢
            omega
          have hbel_le : below.size ≤ bound := hsp.2.2.1
          have hup_lt : upper.size < W := by dsimp only [bound] at hup_le; omega
          have hbel_lt : below.size < W := by dsimp only [bound] at hbel_le; omega
          have hplug_comp : upper.plug ((step.compose below).plug h) = c.plug h := by
            rw [← OBinCtx.plug_compose, hc_eq]
          have hsb_plug : (step.compose below).plug h = step.plug (below.plug h) :=
            OBinCtx.plug_compose step below h
          have hup_val : (upper.plug ((step.compose below).plug h)).Valid B := hplug_comp.symm ▸ hplug_val
          have hup_nd : (upper.plug ((step.compose below).plug h)).allOwned.Nodup := hplug_comp.symm ▸ hplug_nd
          have hup_ri : ∀ v, (upper.plug ((step.compose below).plug h)).LocalRI v :=
            fun v => hplug_comp.symm ▸ hplug_ri v
          have hsb_val := OBinTree.valid_plug_iff B upper _ hup_val
          have hsb_nd : ((step.compose below).plug h).allOwned.Nodup :=
            ((OBinCtx.allOwned_plug_perm upper _).nodup_iff.mp hup_nd |> List.nodup_append.mp).2.1
          have hsb_ri : ∀ v, ((step.compose below).plug h).LocalRI v :=
            fun v => (OBinCtx.localRI_plug v upper _ (hup_ri v)).1
          have hstep_v : (step.plug (below.plug h)).Valid B := hsb_plug ▸ hsb_val
          have hstep_nd : (step.plug (below.plug h)).allOwned.Nodup := hsb_plug ▸ hsb_nd
          have hstep_ri : ∀ v, (step.plug (below.plug h)).LocalRI v := fun v => hsb_plug ▸ hsb_ri v
          have hbel_v := OBinTree.valid_plug_iff B step (below.plug h) hstep_v
          have hbel_nd : (below.plug h).allOwned.Nodup :=
            ((OBinCtx.allOwned_plug_perm step (below.plug h)).nodup_iff.mp hstep_nd |> List.nodup_append.mp).2.1
          have hbel_ri : ∀ v, (below.plug h).LocalRI v :=
            fun v => (OBinCtx.localRI_plug v step (below.plug h) (hstep_ri v)).1
          let midBag1 := (step.compose below).bag h.bag
          let midBag2 := below.bag h.bag
          have hmb1_eq : midBag1 = ((step.compose below).plug h).bag := (OBinCtx.bag_plug _ h).symm
          have hmb2_eq : midBag2 = (below.plug h).bag := (OBinCtx.bag_plug below h).symm
          have hmb1_nd : midBag1.Nodup := by rw [hmb1_eq]; exact OBinTree.bag_nodup_of_valid B _ hsb_val
          have hmb2_nd : midBag2.Nodup := by rw [hmb2_eq]; exact OBinTree.bag_nodup_of_valid B _ hbel_v
          have hmb1_len : midBag1.length ≤ B := by
            rw [hmb1_eq]; cases hpt : (step.compose below).plug h with
            | leaf _ _ => exact (hpt ▸ hsb_val).2.1
            | unary _ _ _ => exact (hpt ▸ hsb_val).2.1
            | binary _ _ _ _ => exact (hpt ▸ hsb_val).2.1
          have hmb2_len : midBag2.length ≤ B := by
            rw [hmb2_eq]; cases hpt : below.plug h with
            | leaf _ _ => exact (hpt ▸ hbel_v).2.1
            | unary _ _ _ => exact (hpt ▸ hbel_v).2.1
            | binary _ _ _ _ => exact (hpt ▸ hbel_v).2.1
          have hm1_len : (allMaskVecs midBag1.length).length ≤ maskCard B := by
            rw [allMaskVecs_length]; exact Nat.pow_le_pow_right (by decide) hmb1_len
          have hm2_len : (allMaskVecs midBag2.length).length ≤ maskCard B := by
            rw [allMaskVecs_length]; exact Nat.pow_le_pow_right (by decide) hmb2_len
          have hih_up := (ih upper.size hup_lt).2 upper ((step.compose below).plug h) (le_refl _)
            hup_val hup_nd hup_ri
          have hih_bel := (ih below.size hbel_lt).2 below h (le_refl _) hbel_v hbel_nd hbel_ri
          have hup_top_bd : ∀ v ∈ upper.bag ((step.compose below).plug h).bag,
              (sTop v).1 ≤ 1 ∧ (sTop v).2 ≤ 1 := by
            simpa [← OBinCtx.bag_compose upper (step.compose below) h.bag, hc_eq, OBinCtx.bag_plug] using htop_bd
          have hstep_sp : ∀ mu mb,
              (compileStepCirc M step midBag2 (fun side _ s => compile0 M side s)
                  (evalMask midBag1 mu) (evalMask midBag2 mb)).size ≤
                maskCard B * (regSizeBound B + treeCoeff0 B * c.size ^ expBound B + 2) + 1 ∧
              ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
                (compileStepCirc M step midBag2 (fun side _ s => compile0 M side s)
                    (evalMask midBag1 mu) (evalMask midBag2 mb)).evalRing ι x =
                  evalDP1 (evalTemplateMat ι x M) step midBag2 (evalMask midBag1 mu) (evalMask midBag2 mb) :=
            fun mu mb => by
              have hmu_bd : ∀ v ∈ step.bag (below.plug h).bag,
                  (evalMask midBag1 mu v).1 ≤ 1 ∧ (evalMask midBag1 mu v).2 ≤ 1 := fun v _ =>
                evalMask_le_one hmb1_nd mu v
              have hrec_s : ∀ side : OBinTree N, side.size < step.size → side.Valid B → side.allOwned.Nodup →
                  (∀ v, side.LocalRI v) → ∀ s, (∀ v ∈ side.bag, (s v).1 ≤ 1 ∧ (s v).2 ≤ 1) →
                  (compile0 M side s).size ≤ treeCoeff0 B * c.size ^ expBound B ∧
                  ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
                    (compile0 M side s).evalRing ι x = evalDP0 (evalTemplateMat ι x M) side s := by
                intro side hlt hs_v hs_n hs_r s hs
                have hltW : side.size < W := by omega
                have hsp0 := (ih side.size hltW).1 side (le_refl _) hs_v hs_n hs_r s hs
                exact ⟨hsp0.1.trans (Nat.mul_le_mul_left _
                  (Nat.pow_le_pow_left (Nat.max_le.mpr ⟨hW_pos, by omega⟩) _)), hsp0.2⟩
              let mb' : Fin (below.plug h).bag.length → Fin 2 × Fin 2 :=
                fun i => mb ⟨i.1, hmb2_eq.symm ▸ i.2⟩
              have res := compileStepCirc_spec M step (below.plug h) (fun side _ s => compile0 M side s)
                (treeCoeff0 B * c.size ^ expBound B) hsp.2.2.2 hstep_v hstep_nd hstep_ri
                (evalMask midBag1 mu) mb' hmu_bd hrec_s
              have hmb_cast : evalMask (below.plug h).bag mb' = evalMask midBag2 mb :=
                evalMask_congr_bag hmb2_eq.symm mb' mb fun _ => rfl
              have hres1 : (compileStepCirc M step midBag2 (fun side _ s => compile0 M side s)
                  (evalMask midBag1 mu) (evalMask midBag2 mb)).size ≤
                  maskCard B * (regSizeBound B + treeCoeff0 B * c.size ^ expBound B + 2) + 1 := by
                have hr1 := res.1
                rw [hmb_cast, ← hmb2_eq] at hr1
                exact hr1
              have hres2 : ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
                  (compileStepCirc M step midBag2 (fun side _ s => compile0 M side s)
                    (evalMask midBag1 mu) (evalMask midBag2 mb)).evalRing ι x =
                    evalDP1 (evalTemplateMat ι x M) step midBag2 (evalMask midBag1 mu) (evalMask midBag2 mb) := by
                intro S _ ι x
                have hr2 := res.2 ι x
                rw [hmb_cast, ← hmb2_eq] at hr2
                exact hr2
              exact ⟨hres1, hres2⟩
          let fnU := fun mu : Fin midBag1.length → Fin 2 × Fin 2 =>
            ArithCirc.mul (compile1 M upper midBag1 sTop (evalMask midBag1 mu))
              (sumCircList ((allMaskVecs midBag2.length).map fun mb =>
                ArithCirc.mul
                  (compileStepCirc M step midBag2 (fun side _ s => compile0 M side s)
                    (evalMask midBag1 mu) (evalMask midBag2 mb))
                  (compile1 M below h.bag (evalMask midBag2 mb) sHole)))
          let K_B := ctxCoeff1 B * (max 1 below.size) ^ expBound B +
            maskCard B * (treeCoeff0 B * c.size ^ expBound B) +
            maskCard B * (regSizeBound B + 2) + 2
          let K_U := ctxCoeff1 B * (max 1 upper.size) ^ expBound B +
            maskCard B * K_B + maskCard B + 2
          have hfnU : ∀ mu ∈ allMaskVecs midBag1.length,
              (fnU mu).size ≤ K_U ∧
              ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
                (fnU mu).evalRing ι x =
                  evalDP1 (evalTemplateMat ι x M) upper midBag1 sTop (evalMask midBag1 mu) *
                    evalDP1 (evalTemplateMat ι x M) (step.compose below) h.bag (evalMask midBag1 mu) sHole :=
            fun mu _ => by
              let fnB := fun mb : Fin midBag2.length → Fin 2 × Fin 2 =>
                ArithCirc.mul
                  (compileStepCirc M step midBag2 (fun side _ s => compile0 M side s)
                    (evalMask midBag1 mu) (evalMask midBag2 mb))
                  (compile1 M below h.bag (evalMask midBag2 mb) sHole)
              have hfnB : ∀ mb ∈ allMaskVecs midBag2.length, (fnB mb).size ≤ K_B := fun mb _ => by
                have h1 := (hstep_sp mu mb).1
                have h2 := (hih_bel (evalMask midBag2 mb) sHole
                  (fun v _ => evalMask_le_one hmb2_nd mb v) hhole_off).1
                have : maskCard B * (regSizeBound B + treeCoeff0 B * c.size ^ expBound B + 2) =
                    maskCard B * (treeCoeff0 B * c.size ^ expBound B) + maskCard B * (regSizeBound B + 2) := by
                  ring
                dsimp only [fnB, K_B, ArithCirc.size]; omega
              have hsumB := sumCircList_map_spec (allMaskVecs midBag2.length) fnB K_B hfnB
              have htop := hih_up sTop (evalMask midBag1 mu)
                (by simpa [hmb1_eq] using hup_top_bd)
                (fun v hv => evalMask_eq_zero_of_not_mem midBag1 mu (by simpa [hmb1_eq] using hv))
              refine ⟨?_, fun ι x => ?_⟩
              · have hsB := hsumB.1.trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ hm2_len))
                have ht1 : (compile1 M upper midBag1 sTop (evalMask midBag1 mu)).size ≤
                    ctxCoeff1 B * (max 1 upper.size) ^ expBound B := by
                  have h0 := htop.1
                  rw [← hmb1_eq] at h0
                  exact h0
                dsimp only [fnU, ArithCirc.size, K_U]
                have hsz_sum : 1 + (compile1 M upper midBag1 sTop (evalMask midBag1 mu)).size +
                      (sumCircList (List.map fnB (allMaskVecs midBag2.length))).size ≤
                    1 + ctxCoeff1 B * (max 1 upper.size) ^ expBound B + (maskCard B * (K_B + 1) + 1) :=
                  Nat.add_le_add (Nat.add_le_add_left ht1 1) hsB
                calc 1 + (compile1 M upper midBag1 sTop (evalMask midBag1 mu)).size +
                      (sumCircList (List.map fnB (allMaskVecs midBag2.length))).size
                    ≤ 1 + ctxCoeff1 B * (max 1 upper.size) ^ expBound B + (maskCard B * (K_B + 1) + 1) := hsz_sum
                  _ = ctxCoeff1 B * (max 1 upper.size) ^ expBound B + maskCard B * K_B + maskCard B + 2 := by
                      ring
              · dsimp only [fnU, ArithCirc.evalRing]
                have ht2 : (compile1 M upper midBag1 sTop (evalMask midBag1 mu)).evalRing ι x =
                    evalDP1 (evalTemplateMat ι x M) upper midBag1 sTop (evalMask midBag1 mu) := by
                  have h0 := htop.2 ι x
                  rw [← hmb1_eq] at h0
                  exact h0
                rw [ht2, hsumB.2 ι x]
                have hdp2 := evalDP1_compose B (evalTemplateMat ι x M) step below h hsb_val
                  hsb_nd hsb_ri (evalMask midBag1 mu) sHole
                  (by
                    have hb_eq : midBag1 = step.bag (below.bag h.bag) := by
                      dsimp only [midBag1]; rw [OBinCtx.bag_compose]
                    simpa [hb_eq] using fun v _ => evalMask_le_one hmb1_nd mu v)
                  hhole_off
                rw [hdp2, List.sum_toFinset _ (allMaskVecs_nodup midBag2.length)]
                refine congrArg (_ * ·) (congrArg List.sum (List.map_congr_left fun mb _ => ?_))
                have h1 := (hstep_sp mu mb).2 ι x
                have h2 := (hih_bel (evalMask midBag2 mb) sHole
                  (fun v _ => evalMask_le_one hmb2_nd mb v) hhole_off).2 ι x
                dsimp only [fnB, ArithCirc.evalRing]; rw [h1, h2]
          have hsumU := sumCircList_map_spec (allMaskVecs midBag1.length) fnU K_U
            (fun mu hm => (hfnU mu hm).1)
          have hcomp_eq1 : compile1 M c h.bag sTop sHole = sumCircList ((allMaskVecs midBag1.length).map fnU) := by
            rw [compile1]; simp only [hc2, ↓reduceDIte]; rfl
          rw [hcomp_eq1]
          refine ⟨?_, fun ι x => ?_⟩
          · rw [Nat.max_eq_right hW_pos]
            have h1 := hsumU.1.trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ hm1_len))
            have hmp_u := mul_le_pow_two (E := expBound B)
              (show 2 * max 1 upper.size ≤ c.size by dsimp only [bound] at hup_le; omega)
            have hmp_b := mul_le_pow_two (E := expBound B)
              (show 2 * max 1 below.size ≤ c.size by dsimp only [bound] at hbel_le; omega)
            rw [hpow2E] at hmp_u hmp_b
            have ha : 4 * (maskCard B * ctxCoeff1 B * (max 1 upper.size) ^ expBound B) ≤
                ctxCoeff1 B * c.size ^ expBound B := by
              calc 4 * (maskCard B * ctxCoeff1 B * (max 1 upper.size) ^ expBound B)
                  = ctxCoeff1 B * ((4 * maskCard B) * (max 1 upper.size) ^ expBound B) := by ring
                _ ≤ ctxCoeff1 B * ((maskCard B) ^ 4 * 65536 * (max 1 upper.size) ^ expBound B) :=
                    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (le_trans (by omega) (hm_4_65 4 (by decide))))
                _ ≤ ctxCoeff1 B * c.size ^ expBound B := Nat.mul_le_mul_left _ hmp_u
            have hb : 4 * ((maskCard B) ^ 2 * ctxCoeff1 B * (max 1 below.size) ^ expBound B) ≤
                ctxCoeff1 B * c.size ^ expBound B := by
              calc 4 * ((maskCard B) ^ 2 * ctxCoeff1 B * (max 1 below.size) ^ expBound B)
                  = ctxCoeff1 B * ((4 * (maskCard B) ^ 2) * (max 1 below.size) ^ expBound B) := by ring
                _ ≤ ctxCoeff1 B * ((maskCard B) ^ 4 * 65536 * (max 1 below.size) ^ expBound B) := by
                    apply Nat.mul_le_mul_left
                    apply Nat.mul_le_mul_right
                    exact Nat.le_trans (Nat.mul_le_mul_left 4 hm3) (hm_4_65 4 (by decide))
                _ ≤ ctxCoeff1 B * c.size ^ expBound B := Nat.mul_le_mul_left _ hmp_b
            have hc' : 4 * ((maskCard B) ^ 3 * (treeCoeff0 B * c.size ^ expBound B)) ≤
                ctxCoeff1 B * c.size ^ expBound B := by
              dsimp only [ctxCoeff1]; ring_nf; exact le_refl _
            have hd : 4 * ((maskCard B) ^ 3 * (regSizeBound B + 2) +
                (maskCard B) ^ 2 * 3 + 3 * maskCard B + 1) ≤ ctxCoeff1 B * c.size ^ expBound B := by
              have h3m2 : (maskCard B) ^ 2 * 3 ≤ 3 * (maskCard B) ^ 3 := by
                calc (maskCard B) ^ 2 * 3 = 3 * (maskCard B) ^ 2 := by ring
                  _ ≤ 3 * (maskCard B) ^ 3 := Nat.mul_le_mul_left 3 hm3
              have h3m1 : 3 * maskCard B ≤ 3 * (maskCard B) ^ 3 := Nat.mul_le_mul_left 3 hm_13
              have h7_le : 7 ≤ 3 * (regSizeBound B + 4) := by omega
              have h7m : 7 * (maskCard B) ^ 3 ≤ 3 * (maskCard B) ^ 3 * (regSizeBound B + 4) := by
                calc 7 * (maskCard B) ^ 3 = (maskCard B) ^ 3 * 7 := by ring
                  _ ≤ (maskCard B) ^ 3 * (3 * (regSizeBound B + 4)) := Nat.mul_le_mul_left _ h7_le
                  _ = 3 * (maskCard B) ^ 3 * (regSizeBound B + 4) := by ring
              have ho : (maskCard B) ^ 3 * (regSizeBound B + 2) +
                  (maskCard B) ^ 2 * 3 + 3 * maskCard B + 1 ≤
                  4 * (maskCard B) ^ 3 * (regSizeBound B + 4) := by
                have hpart1 : (maskCard B) ^ 3 * (regSizeBound B + 2) ≤
                    (maskCard B) ^ 3 * (regSizeBound B + 4) := Nat.mul_le_mul_left _ (by omega)
                have hpart2 : (maskCard B) ^ 2 * 3 + 3 * maskCard B + 1 ≤ 7 * (maskCard B) ^ 3 := by
                  have := hm1_3; omega
                calc (maskCard B) ^ 3 * (regSizeBound B + 2) +
                      (maskCard B) ^ 2 * 3 + 3 * maskCard B + 1
                    ≤ (maskCard B) ^ 3 * (regSizeBound B + 4) + 7 * (maskCard B) ^ 3 := by omega
                  _ ≤ (maskCard B) ^ 3 * (regSizeBound B + 4) +
                      3 * (maskCard B) ^ 3 * (regSizeBound B + 4) := by omega
                  _ = 4 * (maskCard B) ^ 3 * (regSizeBound B + 4) := by ring
              calc 4 * ((maskCard B) ^ 3 * (regSizeBound B + 2) +
                    (maskCard B) ^ 2 * 3 + 3 * maskCard B + 1)
                  ≤ 4 * (4 * (maskCard B) ^ 3 * (regSizeBound B + 4)) := Nat.mul_le_mul_left 4 ho
                _ = treeCoeff0 B := hc0_half
                _ ≤ ctxCoeff1 B * c.size ^ expBound B :=
                    Nat.le_trans hc0_le_c1 (Nat.le_mul_of_pos_right _ hW_pow_pos)
            have hexp : maskCard B * (K_U + 1) + 1 =
                maskCard B * ctxCoeff1 B * (max 1 upper.size) ^ expBound B +
                  (maskCard B) ^ 2 * ctxCoeff1 B * (max 1 below.size) ^ expBound B +
                  (maskCard B) ^ 3 * (treeCoeff0 B * c.size ^ expBound B) +
                  ((maskCard B) ^ 3 * (regSizeBound B + 2) + (maskCard B) ^ 2 * 3 + 3 * maskCard B + 1) := by
              dsimp only [K_U, K_B]; ring
            omega
          · rw [hsumU.2 ι x]
            have hdp1 := evalDP1_compose B (evalTemplateMat ι x M) upper (step.compose below) h
              (hc_eq ▸ hplug_val) (hc_eq ▸ hplug_nd) (fun v => hc_eq ▸ hplug_ri v) sTop sHole
              (by simpa [hc_eq] using htop_bd) hhole_off
            rw [hc_eq] at hdp1
            rw [hdp1, List.sum_toFinset _ (allMaskVecs_nodup midBag1.length)]
            refine congrArg List.sum (List.map_congr_left fun mu hm => ?_)
            have hmu := (hfnU mu hm).2 ι x
            change (fnU mu).evalRing ι x =
              evalDP1 (evalTemplateMat ι x M) upper (OBinCtx.bag h.bag (step.compose below)) sTop
                  (evalMask midBag1 mu) *
                evalDP1 (evalTemplateMat ι x M) (step.compose below) h.bag (evalMask midBag1 mu) sHole
            exact hmu
        cases c with
        | top =>
            rw [compile1, dite_eq_right (fun hneg => by dsimp [OBinCtx.size] at hneg; omega)]
            have htop := compileTopCirc_spec (R := R) (n := n) h.bag sTop sHole
            refine ⟨?_, fun ι x => htop.2 ι x _⟩
            have hmax : (max 1 (OBinCtx.top : OBinCtx N).size) ^ expBound B = 1 := by simp [OBinCtx.size]
            change (compileTopCirc h.bag sTop sHole).size ≤
              ctxCoeff1 B * (max 1 (OBinCtx.top : OBinCtx N).size) ^ expBound B
            rw [hmax, Nat.mul_one, htop.1]
            exact hpreg_ge.trans (hc0_ge_reg.trans hc0_le_c1)
        | unaryRoot b o bel =>
            cases bel with
            | top =>
                rw [compile1, dite_eq_right (fun hneg => by dsimp [OBinCtx.size] at hneg; omega)]
                have ho_len := owned_length_le_sq hplug_val.2.1 hplug_val.2.2.1 hplug_val.2.2.2.1
                have hreg := compileRegionCirc_spec M o hplug_val.2.2.1 ho_len
                  (b.toFinset ∪ h.bag.toFinset) b sTop sHole
                refine ⟨?_, fun ι x => ?_⟩
                · have hmax : (max 1 (OBinCtx.unaryRoot b o .top).size) ^ expBound B = 1 := by
                    simp [OBinCtx.size]
                  change (compileRegionCirc M o (b.toFinset ∪ h.bag.toFinset) b sTop sHole).size ≤
                    ctxCoeff1 B * (max 1 (OBinCtx.unaryRoot b o .top).size) ^ expBound B
                  rw [hmax, Nat.mul_one]
                  exact hreg.1.trans (hc0_ge_reg.trans hc0_le_c1)
                · rw [hreg.2 ι x, evalDP1_unaryRoot_top]
            | unaryRoot _ _ _ => exact hctx_step (by dsimp [OBinCtx.size]; omega)
            | binLeft _ _ _ r => exact hctx_step (by have := r.one_le_size; dsimp [OBinCtx.size]; omega)
            | binRight _ _ l _ => exact hctx_step (by have := l.one_le_size; dsimp [OBinCtx.size]; omega)
        | binLeft _ _ _ r => exact hctx_step (by have := r.one_le_size; dsimp [OBinCtx.size]; omega)
        | binRight _ _ l _ => exact hctx_step (by have := l.one_le_size; dsimp [OBinCtx.size]; omega)

private theorem annotateOBinTree_valid {N B : Nat} (rem : List (Fin N × Fin N)) (hnd : rem.Nodup) :
    ∀ bt : BinBagTree N,
      (∀ p s, bt.subtreeAt p = some s → s.bag.Nodup ∧ s.bag.length ≤ B) →
      (annotateOBinTree rem bt).Valid B
  | .leaf b, h =>
      let hb := h [] (.leaf b) rfl
      ⟨hb.1, hb.2, hnd.filter _, fun _ hp =>
        ⟨memBool_iff.mp ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hp).2).1,
         memBool_iff.mp ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hp).2).2⟩⟩
  | .unary b c, h =>
      let hb := h [] (.unary b c) rfl
      ⟨hb.1, hb.2, hnd.filter _,
       (fun _ hp =>
         ⟨memBool_iff.mp ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hp).2).1,
          memBool_iff.mp ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hp).2).2⟩),
       annotateOBinTree_valid _ (hnd.filter _) c fun p s hs => h (false :: p) s hs⟩
  | .binary b l r, h =>
      let hb := h [] (.binary b l r) rfl
      ⟨hb.1, hb.2, hnd.filter _,
       (fun _ hp =>
         ⟨memBool_iff.mp ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hp).2).1,
          memBool_iff.mp ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hp).2).2⟩),
       annotateOBinTree_valid _ (hnd.filter _ |>.filter _) l (fun p s hs => h (false :: p) s hs),
       annotateOBinTree_valid _ (hnd.filter _ |>.filter _) r (fun p s hs => h (true :: p) s hs)⟩

private def nonZeroTemplatePairs {R : Type} {n N : Nat}
    (M : Fin N → Fin N → Option (ABPLabel R n)) : List (Fin N × Fin N) :=
  ((List.finRange N).flatMap fun i => (List.finRange N).map fun j => (i, j)).filter
    fun p => (M p.1 p.2).isSome

private theorem nonZeroTemplatePairs_nodup {R : Type} {n N : Nat}
    (M : Fin N → Fin N → Option (ABPLabel R n)) : (nonZeroTemplatePairs M).Nodup := by
  apply List.Nodup.filter
  refine List.nodup_flatMap.mpr ⟨fun i _ => (List.nodup_finRange N).map fun j₁ j₂ h => congrArg Prod.snd h, ?_⟩
  rw [List.pairwise_iff_getElem]
  intro a b ha hb hab
  refine List.disjoint_left.mpr fun p hp1 hp2 => ?_
  obtain ⟨j₁, _, rfl⟩ := List.mem_map.mp hp1
  obtain ⟨j₂, _, h2⟩ := List.mem_map.mp hp2
  have h1 := (List.pairwise_iff_getElem.mp (List.nodup_finRange N)) a b ha hb hab
  exact absurd (congrArg Prod.fst h2).symm h1

private theorem mem_nonZeroTemplatePairs_iff {R : Type} {n N : Nat}
    (M : Fin N → Fin N → Option (ABPLabel R n)) (p : Fin N × Fin N) :
    p ∈ nonZeroTemplatePairs M ↔ (M p.1 p.2).isSome = true := by
  dsimp only [nonZeroTemplatePairs]
  rw [List.mem_filter, List.mem_flatMap]
  constructor
  · rintro ⟨_, hp⟩; exact hp
  · intro hp
    exact ⟨⟨p.1, List.mem_finRange _, List.mem_map.mpr ⟨p.2, List.mem_finRange _, rfl⟩⟩, hp⟩

private theorem bagTree_allBags_of_covers (H : FiniteHypergraph) (e : Fin H.numE) :
    ∀ t : BagTree H.numV, t.coversHyperedge H e = true →
      ∃ b ∈ t.allBags, ∀ v ∈ H.incVerts e, v ∈ b
  | .node bag children, hcov => by
      rw [BagTree.coversHyperedge_node, Bool.or_eq_true] at hcov
      rcases hcov with hbag | hch
      · rw [List.all_eq_true] at hbag
        exact ⟨bag, by rw [BagTree.allBags_node]; exact List.mem_cons_self,
          fun v hv => memBool_iff.mp (hbag v hv)⟩
      · rw [List.any_eq_true] at hch
        obtain ⟨c, hc, hcc⟩ := hch
        obtain ⟨b, hb, hinc⟩ := bagTree_allBags_of_covers H e c hcc
        exact ⟨b, by
          rw [BagTree.allBags_node]
          exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc, hb⟩), hinc⟩

private theorem mem_incVerts_tseitin (G : TseitinGraph) (e : Fin G.numE) :
    (G.endpoints e).1 ∈ (tseitinToHypergraph G).incVerts e ∧
    (G.endpoints e).2 ∈ (tseitinToHypergraph G).incVerts e := by
  have h1 : (tseitinToHypergraph G).inc e (G.endpoints e).1 = true := by
    dsimp only [tseitinToHypergraph]
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    exact Or.inl rfl
  have h2 : (tseitinToHypergraph G).inc e (G.endpoints e).2 = true := by
    dsimp only [tseitinToHypergraph]
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    exact Or.inr rfl
  exact ⟨mem_canonSubset.mpr h1, mem_canonSubset.mpr h2⟩

private theorem templateSupport_pair_covered {R : Type} {n N : Nat}
    (M : Fin N → Fin N → Option (ABPLabel R n))
    (td : TreeDecomp (tseitinToHypergraph (templateSupportGraph M)))
    (p : Fin N × Fin N) (hp : (M p.1 p.2).isSome = true) :
    ∃ b₀ ∈ td.root.allBags,
      (p.1 : Fin (tseitinToHypergraph (templateSupportGraph M)).numV) ∈ b₀ ∧
      (p.2 : Fin (tseitinToHypergraph (templateSupportGraph M)).numV) ∈ b₀ := by
  by_cases hpeq : p.1 = p.2
  · obtain ⟨b₀, hb₀, hv⟩ := (BagTree.hasVert_iff_mem_allBags p.1 td.root).mp (td.vert_covered p.1)
    exact ⟨b₀, hb₀, hv, hpeq ▸ hv⟩
  · have hedge : ∀ (u w : Fin N), u.val < w.val →
        ((M u w).isSome = true ∨ (M w u).isSome = true) →
        ∃ b₀ ∈ td.root.allBags,
          (u : Fin (tseitinToHypergraph (templateSupportGraph M)).numV) ∈ b₀ ∧
          (w : Fin (tseitinToHypergraph (templateSupportGraph M)).numV) ∈ b₀ := by
      intro u w huw hsome
      have hmem_t : (u, w) ∈ templateSupportEdges M := by
        rw [templateSupportEdges, List.mem_filter, List.mem_flatMap]
        refine ⟨⟨u, List.mem_finRange _, List.mem_map.mpr ⟨w, List.mem_finRange _, rfl⟩⟩, ?_⟩
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        exact ⟨huw, hsome⟩
      obtain ⟨et_idx, het_lt, het_eq⟩ := List.mem_iff_getElem.mp hmem_t
      let et : Fin (templateSupportGraph M).numE := ⟨et_idx, het_lt⟩
      obtain ⟨b₀, hb₀, hok⟩ := bagTree_allBags_of_covers
        (tseitinToHypergraph (templateSupportGraph M)) et td.root (td.edge_covered et)
      have hpair := mem_incVerts_tseitin (templateSupportGraph M) et
      have hu_eq : ((templateSupportGraph M).endpoints et).1 = u := congrArg Prod.fst het_eq
      have hw_eq : ((templateSupportGraph M).endpoints et).2 = w := congrArg Prod.snd het_eq
      exact ⟨b₀, hb₀, hok _ (hu_eq ▸ hpair.1), hok _ (hw_eq ▸ hpair.2)⟩
    by_cases hlt : p.1.val < p.2.val
    · exact hedge p.1 p.2 hlt (Or.inl hp)
    · have hgt : p.2.val < p.1.val := by omega
      obtain ⟨b₀, hb₀, h2, h1⟩ := hedge p.2 p.1 hgt (Or.inr hp)
      exact ⟨b₀, hb₀, h1, h2⟩

private theorem templateSupport_hasVert (H : FiniteHypergraph) (td : TreeDecomp H) (v : Fin H.numV) :
    (toBinBagTree (pruneBagTree (dedupBagTree td.root))).hasVert v = true := by
  have hdt := dedupBagTree_props td.root
  have hpt := pruneBagTree_props (dedupBagTree td.root)
    fun u => hdt.2.2 u (td.running_intersection u)
  rw [toBinBagTree_hasVert, hpt.2.1 v, dedupBagTree_hasVert]
  exact td.vert_covered v

/-- **`per(tw ≤ k) ⊆ VF`:** every polynomial family represented as the permanent of a
polynomial-size matrix family of treewidth `≤ k` over `[CommRing R]` belongs to `InVF R P`. -/
theorem boundedTwPerm_subset_inVF {R : Type} [CommRing R] {k : Nat}
    {P : PNP.IdealProofSystem.PolyFamily R} (hperm : HasBoundedTwPermFamily R k P) :
    InVF R P := by
  obtain ⟨hv, N, M, cs, ks, hN, htw, hev⟩ := hperm
  let B := k + 1
  let C0 := treeCoeff0 B
  let E := expBound B
  have build : ∀ n : Nat,
      { F : ArithCirc R (P.numVars n) //
        F.size ≤ C0 * (2 * (N n + 1)) ^ E ∧
        ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin (P.numVars n) → S),
          F.evalRing ι x = permMat (N n) (evalTemplateMat ι x (M n)) } := fun n => by
    let td := Classical.choose (htw n)
    have htd_w : td.width ≤ k := Classical.choose_spec (htw n)
    have hdt := dedupBagTree_props td.root
    let dt := dedupBagTree td.root
    have hpt := pruneBagTree_props dt fun v => hdt.2.2 v (td.running_intersection v)
    let pt := pruneBagTree dt
    have hbt := toBinBagTree_props pt
    let bt : BinBagTree (N n) := toBinBagTree pt
    let obin := annotateOBinTree (nonZeroTemplatePairs (M n)) bt
    have hpt_max : pt.maxBagCard ≤ B := by
      have h1 := pruneBagTree_maxBagCard_le dt hpt.1
      have hdt_eq : dt.maxBagCard = td.root.maxBagCard := hdt.2.1
      have h2 : td.root.maxBagCard ≤ k + 1 := by
        dsimp only [TreeDecomp.width] at htd_w; omega
      have h3 : pt.maxBagCard ≤ dt.maxBagCard := h1
      omega
    have hbt_sub : ∀ path s, bt.subtreeAt path = some s → s.bag.Nodup ∧ s.bag.length ≤ B := by
      intro path s hs
      have hmem := hbt.1 path s hs
      have hdt_mem := hpt.1 s.bag hmem
      have hnd := hdt.1 s.bag hdt_mem
      have hcard := BagTree.bagCard_le_maxBagCard pt hmem
      change (dedupLits s.bag).length ≤ pt.maxBagCard at hcard
      rw [dedupLits_of_nodup s.bag hnd] at hcard
      exact ⟨hnd, hcard.trans hpt_max⟩
    have hobin_props := annotateOBinTree_props bt (nonZeroTemplatePairs (M n))
      (nonZeroTemplatePairs_nodup (M n))
    have hobin_val : obin.Valid B :=
      annotateOBinTree_valid (nonZeroTemplatePairs (M n)) (nonZeroTemplatePairs_nodup (M n)) bt hbt_sub
    have hobin_nd : obin.allOwned.Nodup := hobin_props.2.2.2.2.1
    have hobin_ri : ∀ v : Fin (N n), obin.LocalRI v :=
      fun v => hobin_props.2.2.2.1 v (hbt.2.1 v (hpt.2.2.1 v))
    have hobin_vert : ∀ v : Fin (N n), obin.hasVert v = true := fun v => by
      change (annotateOBinTree (nonZeroTemplatePairs (M n)) bt).hasVert v = true
      rw [hobin_props.2.2.1 v]
      exact templateSupport_hasVert (tseitinToHypergraph (templateSupportGraph (M n))) td v
    have hcov_nz : ∀ p ∈ nonZeroTemplatePairs (M n), bt.coversPair p.1 p.2 = true := by
      intro p hp
      rw [mem_nonZeroTemplatePairs_iff] at hp
      change (toBinBagTree pt).coversPair p.1 p.2 = true
      apply toBinBagTree_coversPair
      apply hpt.2.2.2.2
      obtain ⟨b₀, hb₀, h1, h2⟩ := templateSupport_pair_covered (M n) td p hp
      exact ⟨dedupLits b₀, (dedupBagTree_allBags td.root (dedupLits b₀)).mpr ⟨b₀, hb₀, rfl⟩,
        mem_dedupLits.mpr h1, mem_dedupLits.mpr h2⟩
    have hobin_supp : ∀ i j : Fin (N n), (i, j) ∉ obin.allOwned → M n i j = none := by
      intro i j hij
      cases hm : M n i j with
      | none => rfl
      | some _ =>
          exfalso; apply hij
          have hm_nz : (i, j) ∈ nonZeroTemplatePairs (M n) :=
            (mem_nonZeroTemplatePairs_iff (M n) (i, j)).mpr (by simp [hm])
          exact (hobin_props.2.2.2.2.2 (i, j)).mpr ⟨hm_nz, hcov_nz (i, j) hm_nz⟩
    have hobin_sz : max 1 obin.size ≤ 2 * (N n + 1) := by
      have hpt_sz : pt.treeSize ≤ N n + 1 := pruned_treeSize_le_succ pt hpt.2.2.1 hpt.2.2.2.1
      have h1 : obin.size = bt.size := hobin_props.1
      have h2 : bt.size ≤ 2 * pt.treeSize - 1 := hbt.2.2.2
      have h3 : 1 ≤ obin.size := obin.one_le_size
      omega
    have hsp := (compile_spec (M n) obin.size).1 obin (le_refl _) hobin_val hobin_nd hobin_ri
      (fun _ => (1, 1)) (fun _ _ => ⟨le_refl 1, le_refl 1⟩)
    refine ⟨compile0 (M n) obin (fun _ => (1, 1)), ?_, fun ι x => ?_⟩
    · exact hsp.1.trans (Nat.mul_le_mul_left C0 (Nat.pow_le_pow_left hobin_sz E))
    · rw [hsp.2 ι x]
      exact evalDP0_all_ones_eq_permMat (evalTemplateMat ι x (M n)) obin hobin_vert fun i j hij => by
        simp [evalTemplateMat, evalOptLabel, hobin_supp i j hij]
  let F : (n : Nat) → ArithCirc R (P.numVars n) := fun n => (build n).1
  refine ⟨hv, F, C0 * (2 * (cs + 2)) ^ E, ks * E, ?_, fun ι n x => ?_⟩
  · intro n
    have hb := (build n).2.1
    have hn_le : N n ≤ cs * (n + 2) ^ ks := (hN n).2
    have hpow_ge : 1 ≤ (n + 2) ^ ks := Nat.one_le_pow _ _ (by omega)
    have hstep : 2 * (N n + 1) ≤ (2 * (cs + 2)) * (n + 2) ^ ks := by nlinarith
    have hpow := Nat.pow_le_pow_left hstep E
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul] at hpow
    calc (F n).size ≤ C0 * (2 * (N n + 1)) ^ E := hb
      _ ≤ C0 * ((2 * (cs + 2)) ^ E * (n + 2) ^ (ks * E)) := by
          refine Nat.mul_le_mul_left C0 ?_
          simpa [Nat.mul_pow] using hpow
      _ = (C0 * (2 * (cs + 2)) ^ E) * (n + 2) ^ (ks * E) := by ring
  · exact ((build n).2.2 ι x).trans (hev ι n x)

/-- **`VF = per(tw ≤ 2)`:** a polynomial family is computable by polynomial-size algebraic
formulas (`InVF R P`) if and only if it is the permanent of a polynomial-size template matrix
family of treewidth at most `2`. -/
theorem inVF_iff_boundedTwTwoPerm {R : Type} [CommRing R]
    (P : PNP.IdealProofSystem.PolyFamily R) :
    InVF R P ↔ HasBoundedTwPermFamily R 2 P :=
  ⟨inVF_subset_boundedTwTwoPerm, boundedTwPerm_subset_inVF⟩

end BoundedTwPermToVF

end PNP.PlanarMatchingsAndABPDualityCore


