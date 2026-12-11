/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FLOS20NonAssocHankelRankCore
import PNP.NonAssocHankelCircuitLBAtlas
import PNP.SchwartzZippelAndPITCore
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Nonassociative Polynomial Algebras, Unital `A_d` / `C_d`, and Randomized Black-Box PIT (`MRS25`)

This module formalizes the foundational nonassociative algebraic and randomized black-box
polynomial identity testing (`PIT`) machinery of Partha Mukhopadhyay, C. Ramya, and Pratik Shastri,
*Efficient Polynomial Identity Testing over Nonassociative Algebras* (*APPROX/RANDOM 2025*,
LIPIcs Vol. 353, pp. 56:1–56:20, `doi:10.4230/LIPIcs.APPROX/RANDOM.2025.56`;
`doi:10.48550/arXiv.2509.11349`; ECCC `TR25-061`), anchored directly on
`PNP.FLOS20NonAssocHankelRankCore`, `PNP.NonAssocHankelCircuitLBAtlas`, and
`PNP.SchwartzZippelAndPITCore`.

## Main Components & Verified Repairs

1. **Canonical Parse Trees, Level Reconstruction, & Disjoint Fibers (`Section 1`):**
   - Extends `FLOS20NonAssocHankelRankCore.LabelTree` with tree depth (`treeDepth`), node levels
     (`treeLevels`), left-to-right indexing (`treeVarAt`, `treeLevelAt`), Kraft-sum prefix
     injectivity, constructive reconstruction (`reconstructLabelTree`, `Lemma 8`, correcting the
     `x_{σ_m(i)}` index slip), symmetric-node counting `treeSymmNodes`, unordered `commTreeNode`
     equivalence, and disjointness of `commTreeFiber` (`Observation 9`).
2. **Free Nonassociative Polynomial Algebras `F_{Ā,C̄}[X]` / `F_{Ā,C}[X]` & `[MRS25-E2]` (`Section 2`):**
   - Defines unital nonassociative polynomial algebras `NonAssocPoly F n` and `CommNonAssocPoly F n`
     with degree-`0` constants, the projection homomorphism `projToComm` agreeing with
     `FLOS20NonAssocHankelRankCore.commProject`, general DAG circuits `NonAssocArithCircuit F n`,
     exact embedding `ofFLOS20Circuit` of `FLOS20NonAssocHankelRankCore.NonAssocCircuit`, and the
     `[MRS25-E2]` `m₁ = m₂` diagonal guard (`commProductGateCoeff` vs. naive `2 * x₁ * x₁`).
3. **Algebras `A'_d`, `A_d`, `C'_d`, `C_d`, & `[MRS25-E1]` Char-2 `GF(8)` Witness (`Section 3`):**
   - Constructs the `d(d + 1)^2`-dimensional non-unital algebra `A'_d` and unital
     `(d(d + 1)^2 + 1)`-dimensional algebra `A_d` (nonassociative for `d ≥ 3`), together with
     anticommutator algebra `C'_d` and unit-adjoined commutative algebra `C_d`.
   - Proves `[MRS25-E1]`: literal anticommutator multiplication on `A_d` fails unitality in char `2`
     (and fails `(0, 1)` as identity in general), every `x ∈ C_d` in char `2` collapses via
     `x ∘ x = (0, α^2)`, and `(x₀ * x₀) * (x₁ * x₁) - (x₀ * x₁) * (x₀ * x₁) ≠ 0` vanishes
     identically on `(C_4)^2` over `GF(8) = GaloisField 2 3` (`|GF(8)| = 8 > d = 4`), while
     separating cleanly over `ℚ` and `ZMod 5`.
4. **Amitsur–Levitzki Analogues & Randomized Black-Box PIT (`Section 4`):**
   - Proves `Claim 11` and `Lemma 10` (every nonzero `f ∈ F_{Ā,C̄}[X]` of degree `≤ d` is non-PI
     for `A_d` over every `[Field F]`), `Claim 13` and `Lemma 1` (for `C_d` with explicit
     `(2 : F) ≠ 0` guard), and randomized black-box PIT `Theorems 12 & 2` (`error ≤ d / |S|`) via
     `PNP.SchwartzZippelPIT.schwartz_zippel_deg_bound`.
-/

set_option autoImplicit false

namespace PNP.MRS25NonAssocAlgebraCore

open scoped BigOperators
open PNP.RestrictedParseTreeNCCircuitPITCore
open PNP.FLOS20NonAssocHankelRankCore
open PNP.SchwartzZippelPIT

/-! ## Section 1: Parse-Tree Levels, Lemma 8 Reconstruction, & Observation 9 -/

/-- Root-based depth of a `LabelTree`: a leaf has depth `1` (`max` leaf level). -/
def treeDepth {X : Type} : LabelTree X → Nat
  | .leaf _ => 1
  | .node l r => 1 + max (treeDepth l) (treeDepth r)

/-- Every `LabelTree` has `treeDepth ≥ 1`. -/
theorem one_le_treeDepth {X : Type} : ∀ t : LabelTree X, 1 ≤ treeDepth t
  | .leaf _ => Nat.le_refl 1
  | .node _ _ => Nat.le_add_right 1 _

/-- Every `LabelTree` satisfies `treeDepth t ≤ t.deg`. -/
theorem treeDepth_le_deg {X : Type} : ∀ t : LabelTree X, treeDepth t ≤ t.deg
  | .leaf _ => Nat.le_refl 1
  | .node l r => by
      have hl := treeDepth_le_deg l; have hr := treeDepth_le_deg r
      have hl1 := l.one_le_deg; have hr1 := r.one_le_deg
      simp only [treeDepth, LabelTree.deg]; omega

/-- Left-to-right list of leaf levels in `t` (root at level `1`, children at `1 + parent`). -/
def treeLevels {X : Type} : LabelTree X → List Nat
  | .leaf _ => [1]
  | .node l r => (treeLevels l).map (· + 1) ++ (treeLevels r).map (· + 1)

/-- `(treeLevels t).length = t.deg`. -/
@[simp] theorem treeLevels_length {X : Type} : ∀ t : LabelTree X, (treeLevels t).length = t.deg
  | .leaf _ => rfl
  | .node l r => by
      simp only [treeLevels, List.length_append, List.length_map, LabelTree.deg,
        treeLevels_length l, treeLevels_length r]

/-- Every level in `treeLevels t` lies in `[1, treeDepth t]`. -/
theorem mem_treeLevels_bounds {X : Type} :
    ∀ {t : LabelTree X} {lv : Nat}, lv ∈ treeLevels t → 1 ≤ lv ∧ lv ≤ treeDepth t
  | .leaf _, lv, h => by
      simp only [treeLevels, List.mem_singleton] at h; subst h; exact ⟨le_rfl, le_rfl⟩
  | .node l r, lv, h => by
      simp only [treeLevels, List.mem_append, List.mem_map] at h
      rcases h with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
      · have hb := mem_treeLevels_bounds hk; simp only [treeDepth]; omega
      · have hb := mem_treeLevels_bounds hk; simp only [treeDepth]; omega

/-- Leaf variable at `0`-based left-to-right position `i : Fin t.deg`. -/
def treeVarAt {X : Type} (t : LabelTree X) (i : Fin t.deg) : X :=
  t.yield[i.val]'(t.yield_length.symm ▸ i.isLt)

/-- Leaf level (`≥ 1`) at `0`-based left-to-right position `i : Fin t.deg`. -/
def treeLevelAt {X : Type} (t : LabelTree X) (i : Fin t.deg) : Nat :=
  let lvs := treeLevels t
  lvs[i.val]'(by rw [treeLevels_length]; exact i.isLt)

/-- Bounds `1 ≤ treeLevelAt t i ≤ treeDepth t`. -/
theorem treeLevelAt_bounds {X : Type} (t : LabelTree X) (i : Fin t.deg) :
    1 ≤ treeLevelAt t i ∧ treeLevelAt t i ≤ treeDepth t :=
  mem_treeLevels_bounds
    (List.getElem_mem (l := treeLevels t) (by rw [treeLevels_length]; exact i.isLt))

/-- Left-child indexing relation for `treeVarAt`. -/
theorem treeVarAt_node_left {X : Type} (l r : LabelTree X) (i : Fin l.deg) :
    treeVarAt (.node l r) ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ =
      treeVarAt l i := by
  simp only [treeVarAt, LabelTree.yield]
  exact List.getElem_append_left (by rw [l.yield_length]; exact i.isLt)

/-- Right-child indexing relation for `treeVarAt`. -/
theorem treeVarAt_node_right {X : Type} (l r : LabelTree X) (j : Fin r.deg) :
    treeVarAt (.node l r) ⟨l.deg + j.val, Nat.add_lt_add_left j.isLt l.deg⟩ =
      treeVarAt r j := by
  simp only [treeVarAt, LabelTree.yield]
  have hle : l.yield.length ≤ l.deg + j.val := by rw [l.yield_length]; exact Nat.le_add_right _ _
  rw [List.getElem_append_right hle]; congr 1; simp only [LabelTree.yield_length]; omega

/-- Left-child indexing relation for `treeLevelAt`. -/
theorem treeLevelAt_node_left {X : Type} (l r : LabelTree X) (i : Fin l.deg) :
    treeLevelAt (.node l r) ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ =
      treeLevelAt l i + 1 := by
  dsimp only [treeLevelAt, treeLevels]
  let l1 := (treeLevels l).map (· + 1)
  let l2 := (treeLevels r).map (· + 1)
  let lcat := l1 ++ l2
  have h1 : lcat[i.val]'(by
      simp only [lcat, l1, l2, List.length_append, List.length_map, treeLevels_length]
      exact Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)) =
      l1[i.val]'(by simp only [l1, List.length_map, treeLevels_length]; exact i.isLt) :=
    List.getElem_append_left _
  exact h1.trans (List.getElem_map _)

/-- Right-child indexing relation for `treeLevelAt`. -/
theorem treeLevelAt_node_right {X : Type} (l r : LabelTree X) (j : Fin r.deg) :
    treeLevelAt (.node l r) ⟨l.deg + j.val, Nat.add_lt_add_left j.isLt l.deg⟩ =
      treeLevelAt r j + 1 := by
  dsimp only [treeLevelAt, treeLevels]
  let l1 := (treeLevels l).map (· + 1)
  let l2 := (treeLevels r).map (· + 1)
  let rl := treeLevels r
  let lcat := l1 ++ l2
  have hle : l1.length ≤ l.deg + j.val := by
    simp only [l1, List.length_map, treeLevels_length]; exact Nat.le_add_right _ _
  have h1 : lcat[l.deg + j.val]'(by
      simp only [lcat, l1, l2, List.length_append, List.length_map, treeLevels_length]
      exact Nat.add_lt_add_left j.isLt l.deg) =
      l2[l.deg + j.val - l1.length]'(by
        simp only [l2, List.length_map, treeLevels_length]
        rw [show l1.length = l.deg by simp [l1]]
        omega) :=
    List.getElem_append_right hle
  have h2 : l2[l.deg + j.val - l1.length]'(by
      simp only [l2, List.length_map, treeLevels_length]
      rw [show l1.length = l.deg by simp [l1]]
      omega) =
      rl[l.deg + j.val - l1.length]'(by
        simp only [rl, treeLevels_length]
        rw [show l1.length = l.deg by simp [l1]]
        omega) + 1 :=
    List.getElem_map _
  have hidx : l.deg + j.val - l1.length = j.val := by simp [l1]
  have h3 : rl[l.deg + j.val - l1.length]'(by
      simp only [rl, treeLevels_length]
      rw [show l1.length = l.deg by simp [l1]]
      omega) =
      rl[j.val]'(by simp only [rl, treeLevels_length]; exact j.isLt) := by
    simp only [hidx]
  exact h1.trans (h2.trans (congrArg (· + 1) h3))

/-- Rational Kraft weight `∑ (1/2)^(lv - 1)` over a list of `1`-based levels. -/
def kraftRat : List Nat → ℚ
  | [] => 0
  | lv :: lvs => (1 / 2 : ℚ) ^ (lv - 1) + kraftRat lvs

/-- Kraft weight is additive over list concatenation. -/
@[simp] theorem kraftRat_append (a b : List Nat) :
    kraftRat (a ++ b) = kraftRat a + kraftRat b := by
  induction a with
  | nil => simp [kraftRat]
  | cons x xs ih => simp only [List.cons_append, kraftRat, ih, add_assoc]

/-- Shifting every level in a `1`-based list by `+ 1` scales `kraftRat` by `1 / 2`. -/
theorem kraftRat_map_succ {lvs : List Nat} (hge : ∀ lv ∈ lvs, 1 ≤ lv) :
    kraftRat (lvs.map (· + 1)) = (1 / 2 : ℚ) * kraftRat lvs := by
  induction lvs with
  | nil => simp [kraftRat]
  | cons lv rest ih =>
      have h1 : 1 ≤ lv := hge lv List.mem_cons_self
      have hrest := ih fun x hx => hge x (List.mem_cons_of_mem _ hx)
      simp only [List.map_cons, kraftRat, Nat.add_sub_cancel, hrest, mul_add]
      congr 1
      cases lv with
      | zero => omega
      | succ k => simp [pow_succ']

/-- Every `LabelTree` has exact Kraft sum `kraftRat (treeLevels t) = 1`. -/
theorem kraftRat_treeLevels_eq_one {X : Type} : ∀ t : LabelTree X, kraftRat (treeLevels t) = 1
  | .leaf _ => by norm_num [treeLevels, kraftRat]
  | .node l r => by
      simp only [treeLevels, kraftRat_append]
      rw [kraftRat_map_succ (fun _ h => (mem_treeLevels_bounds h).1),
        kraftRat_map_succ (fun _ h => (mem_treeLevels_bounds h).1),
        kraftRat_treeLevels_eq_one l, kraftRat_treeLevels_eq_one r]
      norm_num

/-- Every nonempty level list has strictly positive Kraft weight. -/
theorem kraftRat_pos_of_ne_nil {lvs : List Nat} (hne : lvs ≠ []) : 0 < kraftRat lvs := by
  cases lvs with
  | nil => exact absurd rfl hne
  | cons lv rest =>
      have hrest : 0 ≤ kraftRat rest := by
        clear hne lv
        induction rest with
        | nil => simp [kraftRat]
        | cons x xs ih =>
            have : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ (x - 1) := by positivity
            simp only [kraftRat]; linarith
      have : (0 : ℚ) < (1 / 2 : ℚ) ^ (lv - 1) := by positivity
      simp only [kraftRat]; linarith

/-- Two prefixes of a combined list with equal `kraftRat` are equal. -/
theorem prefix_eq_of_kraftRat_eq {p₁ p₂ s₁ s₂ : List Nat}
    (happ : p₁ ++ s₁ = p₂ ++ s₂) (hk : kraftRat p₁ = kraftRat p₂) :
    p₁ = p₂ := by
  induction p₁ generalizing p₂ with
  | nil =>
      cases p₂ with
      | nil => rfl
      | cons y ys =>
          exfalso; have hpos := kraftRat_pos_of_ne_nil (List.cons_ne_nil y ys)
          have h0 : kraftRat (y :: ys) = 0 := hk.symm
          linarith
  | cons x xs ih =>
      cases p₂ with
      | nil =>
          exfalso; have hpos := kraftRat_pos_of_ne_nil (List.cons_ne_nil x xs)
          have h0 : kraftRat (x :: xs) = 0 := hk
          linarith
      | cons y ys =>
          simp only [List.cons_append, List.cons.injEq] at happ
          rcases happ with ⟨rfl, htail⟩
          simp only [kraftRat, add_right_inj] at hk
          rw [ih htail hk]

/-- **MRS25 Lemma 8 (`lemma8_labelTree_eq_of_yield_levels`):**
Distinct nonassociative, noncommutative monomials `m, m' : LabelTree X` have distinct pairs
`(yield, treeLevels)`. -/
theorem lemma8_labelTree_eq_of_yield_levels {X : Type} :
    ∀ {t₁ t₂ : LabelTree X}, t₁.yield = t₂.yield → treeLevels t₁ = treeLevels t₂ → t₁ = t₂
  | .leaf x₁, .leaf x₂, hy, _ => by
      simp only [LabelTree.yield, List.cons.injEq, and_true] at hy; rw [hy]
  | .leaf _, .node l₂ r₂, _, hl => by
      have hlen := congrArg List.length hl
      simp only [treeLevels_length, LabelTree.deg] at hlen
      have := l₂.one_le_deg; have := r₂.one_le_deg; omega
  | .node l₁ r₁, .leaf _, _, hl => by
      have hlen := congrArg List.length hl
      simp only [treeLevels_length, LabelTree.deg] at hlen
      have := l₁.one_le_deg; have := r₁.one_le_deg; omega
  | .node l₁ r₁, .node l₂ r₂, hy, hl => by
      simp only [treeLevels] at hl
      have hk : kraftRat ((treeLevels l₁).map (· + 1)) =
          kraftRat ((treeLevels l₂).map (· + 1)) := by
        rw [kraftRat_map_succ (fun _ h => (mem_treeLevels_bounds h).1),
          kraftRat_map_succ (fun _ h => (mem_treeLevels_bounds h).1),
          kraftRat_treeLevels_eq_one l₁, kraftRat_treeLevels_eq_one l₂]
      have hpref := prefix_eq_of_kraftRat_eq hl hk
      have hlen : (treeLevels l₁).length = (treeLevels l₂).length := by
        simpa only [List.length_map] using congrArg List.length hpref
      have hdeg : l₁.deg = l₂.deg := by simpa only [treeLevels_length] using hlen
      have hl_lv : treeLevels l₁ = treeLevels l₂ :=
        List.map_injective_iff.mpr Nat.succ_injective hpref
      have hr_lv : treeLevels r₁ = treeLevels r₂ := by
        rw [hpref] at hl
        exact List.map_injective_iff.mpr Nat.succ_injective (List.append_cancel_left hl)
      simp only [LabelTree.yield] at hy
      have hyl : l₁.yield.length = l₂.yield.length := by
        simp only [LabelTree.yield_length, hdeg]
      rw [lemma8_labelTree_eq_of_yield_levels (List.append_inj_left hy hyl) hl_lv,
        lemma8_labelTree_eq_of_yield_levels (List.append_inj_right hy hyl) hr_lv]

-- Split `(yield, levels)` at the unique left-child prefix with Kraft weight `1/2`.
private def splitKraftHalf {X : Type} :
    List X → List Nat → ℚ → (List X × List Nat) × (List X × List Nat)
  | [], _, _ => (([], []), ([], []))
  | x :: xs, [], _ => (([x], []), (xs, []))
  | x :: xs, lv :: lvs, acc =>
      let acc' := acc + (1 / 2 : ℚ) ^ (lv - 1)
      if acc' = (1 / 2 : ℚ) then (([x], [lv]), (xs, lvs))
      else
        let res := splitKraftHalf xs lvs acc'
        ((x :: res.1.1, lv :: res.1.2), res.2)

private theorem splitKraftHalf_spec {X : Type} :
    ∀ (xl xr : List X) (ll lr : List Nat) (acc : ℚ),
      xl.length = ll.length →
      (∀ k ∈ ll, 1 ≤ k) →
      (∀ k ∈ lr, 1 ≤ k) →
      acc < (1 / 2 : ℚ) →
      acc + kraftRat ll = (1 / 2 : ℚ) →
      splitKraftHalf (xl ++ xr) (ll ++ lr) acc = ((xl, ll), (xr, lr))
  | [], _, [], _, _, _, _, _, hacc, hsum => by
      simp only [kraftRat, add_zero] at hsum; linarith
  | [], _, _ :: _, _, _, hlen, _, _, _, _ => by simp at hlen
  | _ :: _, _, [], _, _, hlen, _, _, _, _ => by simp at hlen
  | x :: xs, xr, lv :: lvs, lr, acc, hlen, hgl, hgr, hacc, hsum => by
      simp only [List.cons_append, splitKraftHalf]
      simp only [kraftRat] at hsum
      by_cases hlvs : lvs = []
      · subst hlvs
        cases xs with
        | nil =>
            simp only [kraftRat, add_zero] at hsum
            split_ifs
            simp
        | cons _ _ => simp at hlen
      · have hpos_rest := kraftRat_pos_of_ne_nil hlvs
        have hlt : acc + (1 / 2 : ℚ) ^ (lv - 1) < (1 / 2 : ℚ) := by linarith
        split_ifs with heq
        · exfalso; linarith
        have hrec := splitKraftHalf_spec xs xr lvs lr (acc + (1 / 2 : ℚ) ^ (lv - 1))
          (by simpa using hlen) (fun k hk => hgl k (List.mem_cons_of_mem _ hk)) hgr
          hlt (by linarith)
        rw [hrec]

private def reconstructLabelTreeAux {X : Type} :
    Nat → List X → List Nat → Option (LabelTree X)
  | 0, _, _ => none
  | _ + 1, [x], [1] => some (.leaf x)
  | fuel + 1, xs, lvs =>
      let sp := splitKraftHalf xs lvs 0
      match reconstructLabelTreeAux fuel sp.1.1 (sp.1.2.map (· - 1)),
            reconstructLabelTreeAux fuel sp.2.1 (sp.2.2.map (· - 1)) with
      | some l, some r => some (.node l r)
      | _, _ => none

private theorem reconstructLabelTreeAux_self {X : Type} :
    ∀ (t : LabelTree X) (fuel : Nat), t.deg ≤ fuel →
      reconstructLabelTreeAux fuel t.yield (treeLevels t) = some t
  | .leaf x, fuel, hf => by
      cases fuel with
      | zero => simp [LabelTree.deg] at hf
      | succ k => rfl
  | .node l r, fuel, hf => by
      cases fuel with
      | zero =>
          have hl1 := l.one_le_deg; simp [LabelTree.deg] at hf; omega
      | succ k =>
          have hl1 := l.one_le_deg; have hr1 := r.one_le_deg
          have hk_l : l.deg ≤ k := by simp [LabelTree.deg] at hf; omega
          have hk_r : r.deg ≤ k := by simp [LabelTree.deg] at hf; omega
          have hunf : reconstructLabelTreeAux (k + 1)
              (LabelTree.node l r).yield (treeLevels (.node l r)) =
              let sp := splitKraftHalf (LabelTree.node l r).yield (treeLevels (.node l r)) 0
              match reconstructLabelTreeAux k sp.1.1 (sp.1.2.map (· - 1)),
                    reconstructLabelTreeAux k sp.2.1 (sp.2.2.map (· - 1)) with
              | some l', some r' => some (.node l' r')
              | _, _ => none := by
            cases hy : (LabelTree.node l r).yield with
            | nil =>
                have hlen := congrArg List.length hy
                simp only [LabelTree.yield_length, LabelTree.deg, List.length_nil] at hlen
                omega
            | cons _ xs₁ =>
                cases xs₁ with
                | nil =>
                    exfalso; have hlen := congrArg List.length hy
                    simp only [LabelTree.yield_length, List.length_singleton,
                      LabelTree.deg] at hlen
                    omega
                | cons _ _ => rfl
          rw [hunf]
          have hsp : splitKraftHalf (LabelTree.node l r).yield (treeLevels (.node l r)) 0 =
              ((l.yield, (treeLevels l).map (· + 1)),
               (r.yield, (treeLevels r).map (· + 1))) := by
            simp only [LabelTree.yield, treeLevels]
            refine splitKraftHalf_spec l.yield r.yield ((treeLevels l).map (· + 1))
              ((treeLevels r).map (· + 1)) 0 (by simp [LabelTree.yield_length, treeLevels_length])
              ?_ ?_ (by norm_num) ?_
            · intro lv hlv; rcases List.mem_map.mp hlv with ⟨m, _, rfl⟩; omega
            · intro lv hlv; rcases List.mem_map.mp hlv with ⟨m, _, rfl⟩; omega
            · rw [zero_add, kraftRat_map_succ (fun _ h => (mem_treeLevels_bounds h).1),
                kraftRat_treeLevels_eq_one l]
              norm_num
          have hsub : ∀ xs : List Nat, (xs.map (· + 1)).map (· - 1) = xs := fun xs => by
            simp [List.map_map, Function.comp_def]
          dsimp only
          rw [hsp, hsub (treeLevels l), hsub (treeLevels r),
            reconstructLabelTreeAux_self l k hk_l, reconstructLabelTreeAux_self r k hk_r]

/-- Constructive `Lemma 8` inverse reconstructing `t : LabelTree X` from `(t.yield, treeLevels t)`,
explicitly correcting the `x_{σ_m(i)}` leaf-label slip to `x_{σ_m(i + 1)}`. -/
def reconstructLabelTree {X : Type} (xs : List X) (lvs : List Nat) : Option (LabelTree X) :=
  reconstructLabelTreeAux lvs.length xs lvs

/-- `reconstructLabelTree` recovers every `t : LabelTree X` from `(t.yield, treeLevels t)`. -/
theorem reconstructLabelTree_self {X : Type} (t : LabelTree X) :
    reconstructLabelTree t.yield (treeLevels t) = some t :=
  reconstructLabelTreeAux_self t (treeLevels t).length (by simp)

/-- Number of symmetric internal nodes `.node l r` in `t` with `CommTreeRel l r`. -/
def treeSymmNodes {X : Type} [DecidableEq X] : LabelTree X → Nat
  | .leaf _ => 0
  | .node l r => (if CommTreeRel l r then 1 else 0) + treeSymmNodes l + treeSymmNodes r

/-- `CommTreeRel` preserves `treeSymmNodes`. -/
theorem commTreeRel_symmNodes_eq {X : Type} [DecidableEq X] {t₁ t₂ : LabelTree X}
    (h : CommTreeRel t₁ t₂) : treeSymmNodes t₁ = treeSymmNodes t₂ := by
  induction h with
  | leaf _ => rfl
  | node hl hr ihl ihr =>
      rename_i l₁ r₁ l₂ r₂
      have heqv : CommTreeRel l₁ r₁ ↔ CommTreeRel l₂ r₂ :=
        ⟨fun hlr => hl.symm.trans (hlr.trans hr), fun hlr => hl.trans (hlr.trans hr.symm)⟩
      simp only [treeSymmNodes, ihl, ihr, heqv]
  | swap hl hr ihl ihr =>
      rename_i l₁ r₁ l₂ r₂
      have heqv : CommTreeRel l₁ r₁ ↔ CommTreeRel l₂ r₂ :=
        ⟨fun hlr => hr.symm.trans (hlr.symm.trans hl),
         fun hrl => hl.trans (hrl.symm.trans hr.symm)⟩
      simp only [treeSymmNodes, ihl, ihr, heqv]; omega

/-- Leaf constructor on commutative trees `CommTree X`. -/
def commTreeLeaf {X : Type} (x : X) : CommTree X :=
  Quotient.mk (commTreeSetoid X) (.leaf x)

/-- Commutative binary product node on `CommTree X`. -/
def commTreeNode {X : Type} : CommTree X → CommTree X → CommTree X :=
  Quotient.lift₂ (fun t₁ t₂ => Quotient.mk (commTreeSetoid X) (.node t₁ t₂))
    fun _ _ _ _ h₁ h₂ => Quotient.sound (.node h₁ h₂)

/-- Multiplication in `CommTree X` is commutative (`commTreeNode u₁ u₂ = commTreeNode u₂ u₁`). -/
theorem commTreeNode_comm {X : Type} (u₁ u₂ : CommTree X) :
    commTreeNode u₁ u₂ = commTreeNode u₂ u₁ :=
  Quotient.inductionOn₂ u₁ u₂ fun t₁ t₂ =>
    Quotient.sound (.swap (CommTreeRel.refl t₁) (CommTreeRel.refl t₂))

/-- Degree of `commTreeNode u₁ u₂` equals `u₁.deg + u₂.deg`. -/
@[simp] theorem commTreeNode_deg {X : Type} (u₁ u₂ : CommTree X) :
    (commTreeNode u₁ u₂).deg = u₁.deg + u₂.deg :=
  Quotient.inductionOn₂ u₁ u₂ fun _ _ => rfl

/-- Degree of `commTreeLeaf x` is `1`. -/
@[simp] theorem commTreeLeaf_deg {X : Type} (x : X) :
    (commTreeLeaf x).deg = 1 :=
  rfl

/-- Every `CommTree X` has degree at least `1`. -/
theorem commTree_one_le_deg {X : Type} (u : CommTree X) : 1 ≤ u.deg :=
  Quotient.inductionOn u fun t => t.one_le_deg

/-- A product tree `commTreeNode u₁ u₂` is never equal to a leaf `commTreeLeaf x`. -/
theorem commTreeNode_ne_leaf {X : Type} (u₁ u₂ : CommTree X) (x : X) :
    commTreeNode u₁ u₂ ≠ commTreeLeaf x := by
  intro h
  have hd := congrArg CommTree.deg h
  have h1 := commTree_one_le_deg u₁; have h2 := commTree_one_le_deg u₂
  simp only [commTreeNode_deg, commTreeLeaf_deg] at hd; omega

/-- Injectivity of `commTreeLeaf`. -/
theorem commTreeLeaf_inj {X : Type} {x₁ x₂ : X}
    (h : commTreeLeaf x₁ = commTreeLeaf x₂) : x₁ = x₂ := by
  have hr : CommTreeRel (.leaf x₁) (.leaf x₂) := Quotient.exact h
  cases hr; rfl

/-- Equality characterization for `commTreeNode`: up to swapping children, the two factors are
uniquely determined. -/
theorem commTreeNode_eq_iff {X : Type} {u₁ u₂ v₁ v₂ : CommTree X} :
    commTreeNode u₁ u₂ = commTreeNode v₁ v₂ ↔
      (u₁ = v₁ ∧ u₂ = v₂) ∨ (u₁ = v₂ ∧ u₂ = v₁) := by
  refine Quotient.inductionOn₂ u₁ u₂ fun t₁ t₂ =>
    Quotient.inductionOn₂ v₁ v₂ fun s₁ s₂ => ?_
  constructor
  · intro h
    cases Quotient.exact h with
    | node h1 h2 => exact Or.inl ⟨Quotient.sound h1, Quotient.sound h2⟩
    | swap h1 h2 => exact Or.inr ⟨Quotient.sound h1, Quotient.sound h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Quotient.sound (.node (Quotient.exact h1) (Quotient.exact h2))
    · exact Quotient.sound (.swap (Quotient.exact h1) (Quotient.exact h2))

/-- Symmetric-node count lifted to `CommTree X`. -/
def commTreeSymmNodes {X : Type} [DecidableEq X] : CommTree X → Nat :=
  Quotient.lift treeSymmNodes fun _ _ h => commTreeRel_symmNodes_eq h

/-- **MRS25 Observation 9 (`observation9_commTreeFiber_disjoint`):**
Distinct commutative monomials `u₁ ≠ u₂ : CommTree X` represent disjoint equivalence classes of
nonassociative, noncommutative trees. -/
theorem observation9_commTreeFiber_disjoint {X : Type} [Fintype X]
    {u₁ u₂ : CommTree X} (hne : u₁ ≠ u₂) :
    ∀ t₁ ∈ commTreeFiber u₁, ∀ t₂ ∈ commTreeFiber u₂, t₁.1 ≠ t₂.1 := by
  intro t₁ ht₁ t₂ ht₂ heq
  simp only [commTreeFiber, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
  exact hne (ht₁.symm.trans (congrArg (Quotient.mk (commTreeSetoid X)) heq |>.trans ht₂))

/-! ## Section 2: Free Nonassociative Polynomial Algebras, Circuits, & `[MRS25-E2]` -/

/-- Free nonassociative, noncommutative polynomial algebra `F_{Ā,C̄}[x₀, …, x_{n-1}]` with
explicit constant term (`deg = 0`) and finitely supported `LabelTree` monomials (`deg ≥ 1`). -/
abbrev NonAssocPoly (F : Type) [Zero F] (n : Nat) : Type :=
  F × (LabelTree (Fin n) →₀ F)

/-- Free nonassociative, commutative polynomial algebra `F_{Ā,C}[x₀, …, x_{n-1}]` with
explicit constant term (`deg = 0`) and finitely supported `CommTree` monomials (`deg ≥ 1`). -/
abbrev CommNonAssocPoly (F : Type) [Zero F] (n : Nat) : Type :=
  F × (CommTree (Fin n) →₀ F)

/-- Non-constant tree product in `F_{Ā,C̄}[X]`. -/
noncomputable def mulNonConst {F : Type} [CommSemiring F] {X : Type} [DecidableEq X]
    (p₁ p₂ : LabelTree X →₀ F) : LabelTree X →₀ F :=
  p₁.sum fun t₁ c₁ => p₂.sum fun t₂ c₂ => Finsupp.single (.node t₁ t₂) (c₁ * c₂)

/-- Non-constant tree product in `F_{Ā,C}[X]`. -/
noncomputable def mulNonConstComm {F : Type} [CommSemiring F] {X : Type} [DecidableEq X]
    (q₁ q₂ : CommTree X →₀ F) : CommTree X →₀ F :=
  q₁.sum fun u₁ c₁ => q₂.sum fun u₂ c₂ => Finsupp.single (commTreeNode u₁ u₂) (c₁ * c₂)

/-- Commutativity of `mulNonConstComm`. -/
theorem mulNonConstComm_comm {F : Type} [CommSemiring F] {X : Type} [DecidableEq X]
    (q₁ q₂ : CommTree X →₀ F) :
    mulNonConstComm q₁ q₂ = mulNonConstComm q₂ q₁ := by
  simp only [mulNonConstComm, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u₂ _ => Finset.sum_congr rfl fun u₁ _ => ?_
  rw [commTreeNode_comm u₁ u₂, mul_comm]

-- Helper computing single-pair sum over finitely supported maps.
private theorem finsupp_single_pair_sum {α F : Type} [CommSemiring F] [DecidableEq α]
    (f₁ f₂ : α →₀ F) (v₁ v₂ : α) :
    (∑ a ∈ f₁.support, ∑ b ∈ f₂.support, if a = v₁ ∧ b = v₂ then f₁ a * f₂ b else 0) =
      f₁ v₁ * f₂ v₂ := by
  by_cases hv1 : v₁ ∈ f₁.support
  · rw [Finset.sum_eq_single v₁]
    · by_cases hv2 : v₂ ∈ f₂.support
      · rw [Finset.sum_eq_single v₂]; · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd hv2 h
      · rw [Finsupp.notMem_support_iff.mp hv2, mul_zero]
        exact Finset.sum_eq_zero fun b hb => by simp [show b ≠ v₂ from fun h => hv2 (h ▸ hb)]
    · intro a _ ha; exact Finset.sum_eq_zero fun _ _ => by simp [ha]
    · intro h; exact absurd hv1 h
  · rw [Finsupp.notMem_support_iff.mp hv1, zero_mul]
    exact Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun _ _ => by
      simp [show a ≠ v₁ from fun h => hv1 (h ▸ ha)]

/-- Exact coefficient of `.node t₁ t₂` in `mulNonConst p₁ p₂`. -/
theorem mulNonConst_apply_node {F : Type} [CommSemiring F] {X : Type} [DecidableEq X]
    (p₁ p₂ : LabelTree X →₀ F) (t₁ t₂ : LabelTree X) :
    mulNonConst p₁ p₂ (.node t₁ t₂) = p₁ t₁ * p₂ t₂ := by
  classical
  unfold mulNonConst
  simp only [Finsupp.sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
  trans ∑ a ∈ p₁.support, ∑ b ∈ p₂.support,
      (if a = t₁ ∧ b = t₂ then p₁ a * p₂ b else 0)
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases ha : a = t₁ ∧ b = t₂
    · rcases ha with ⟨rfl, rfl⟩; simp
    · have hne : LabelTree.node a b ≠ LabelTree.node t₁ t₂ := fun h =>
        ha ⟨(LabelTree.node.inj h).1, (LabelTree.node.inj h).2⟩
      split_ifs with h1
      · exact absurd h1 hne
      · rfl
  · exact finsupp_single_pair_sum p₁ p₂ t₁ t₂

/-- `mulNonConst p₁ p₂` vanishes on all leaf trees `.leaf x`. -/
theorem mulNonConst_apply_leaf {F : Type} [CommSemiring F] {X : Type} [DecidableEq X]
    (p₁ p₂ : LabelTree X →₀ F) (x : X) :
    mulNonConst p₁ p₂ (.leaf x) = 0 := by
  classical
  unfold mulNonConst
  simp only [Finsupp.sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
  exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp

/-- Exact `[MRS25-E2]` coefficient of `commTreeNode u₁ u₂` in `mulNonConstComm q₁ q₂`:
when `u₁ = u₂` it equals `q₁ u₁ * q₂ u₁` (no factor of `2`), and when `u₁ ≠ u₂` it equals
`q₁ u₁ * q₂ u₂ + q₁ u₂ * q₂ u₁`. -/
theorem mulNonConstComm_apply_node {F : Type} [CommSemiring F] {X : Type} [DecidableEq X]
    (q₁ q₂ : CommTree X →₀ F) (u₁ u₂ : CommTree X) :
    mulNonConstComm q₁ q₂ (commTreeNode u₁ u₂) =
      if u₁ = u₂ then q₁ u₁ * q₂ u₁ else q₁ u₁ * q₂ u₂ + q₁ u₂ * q₂ u₁ := by
  classical
  unfold mulNonConstComm
  simp only [Finsupp.sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
  split_ifs with heq
  · subst heq
    have hrw : ∀ a b : CommTree X,
        (if commTreeNode a b = commTreeNode u₁ u₁ then q₁ a * q₂ b else 0) =
          (if a = u₁ ∧ b = u₁ then q₁ a * q₂ b else 0) := by
      intro a b
      by_cases h11 : a = u₁ ∧ b = u₁
      · rcases h11 with ⟨rfl, rfl⟩; simp
      · have hne : commTreeNode a b ≠ commTreeNode u₁ u₁ := fun h => by
          rw [commTreeNode_eq_iff] at h; tauto
        split_ifs with h1
        · exact absurd h1 hne
        · rfl
    simp_rw [hrw]
    exact finsupp_single_pair_sum q₁ q₂ u₁ u₁
  · have hrw : ∀ a b : CommTree X,
        (if commTreeNode a b = commTreeNode u₁ u₂ then q₁ a * q₂ b else 0) =
          (if a = u₁ ∧ b = u₂ then q₁ a * q₂ b else 0) +
          (if a = u₂ ∧ b = u₁ then q₁ a * q₂ b else 0) := by
      intro a b
      by_cases h12 : a = u₁ ∧ b = u₂
      · obtain ⟨rfl, rfl⟩ := h12
        have h21 : ¬(a = b ∧ b = a) := fun h => heq h.1
        simp [h21]
      · by_cases h21 : a = u₂ ∧ b = u₁
        · obtain ⟨rfl, rfl⟩ := h21
          have hn : commTreeNode a b = commTreeNode b a := commTreeNode_comm _ _
          simp [hn, h12]
        · have hne : commTreeNode a b ≠ commTreeNode u₁ u₂ := fun h => by
            rw [commTreeNode_eq_iff] at h; tauto
          simp [hne, h12, h21]
    simp_rw [hrw, Finset.sum_add_distrib]
    rw [finsupp_single_pair_sum q₁ q₂ u₁ u₂, finsupp_single_pair_sum q₁ q₂ u₂ u₁]

/-- `mulNonConstComm q₁ q₂` vanishes on all leaves `commTreeLeaf x`. -/
theorem mulNonConstComm_apply_leaf {F : Type} [CommSemiring F] {X : Type} [DecidableEq X]
    (q₁ q₂ : CommTree X →₀ F) (x : X) :
    mulNonConstComm q₁ q₂ (commTreeLeaf x) = 0 := by
  classical
  unfold mulNonConstComm
  simp only [Finsupp.sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
  exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
    simp [commTreeNode_ne_leaf]

/-- Constant embedding `c ↦ (c, 0)` into `NonAssocPoly F n`. -/
def NonAssocPoly.const {F : Type} [Zero F] {n : Nat} (c : F) : NonAssocPoly F n :=
  (c, 0)

/-- Variable embedding `x_i ↦ (0, .leaf i)` into `NonAssocPoly F n`. -/
noncomputable def NonAssocPoly.var {F : Type} [Semiring F] {n : Nat} (i : Fin n) :
    NonAssocPoly F n :=
  (0, Finsupp.single (LabelTree.leaf i) 1)

/-- Addition on `NonAssocPoly F n`. -/
noncomputable def NonAssocPoly.add {F : Type} [AddCommMonoid F] {n : Nat}
    (p₁ p₂ : NonAssocPoly F n) : NonAssocPoly F n :=
  (p₁.1 + p₂.1, p₁.2 + p₂.2)

/-- Scalar multiplication on `NonAssocPoly F n`. -/
noncomputable def NonAssocPoly.smul {F : Type} [Semiring F] {n : Nat}
    (c : F) (p : NonAssocPoly F n) : NonAssocPoly F n :=
  (c * p.1, c • p.2)

/-- Unital nonassociative noncommutative multiplication on `NonAssocPoly F n`. -/
noncomputable def NonAssocPoly.mul {F : Type} [CommSemiring F] {n : Nat}
    (p₁ p₂ : NonAssocPoly F n) : NonAssocPoly F n :=
  (p₁.1 * p₂.1, p₁.1 • p₂.2 + p₂.1 • p₁.2 + mulNonConst p₁.2 p₂.2)

/-- Constant embedding `c ↦ (c, 0)` into `CommNonAssocPoly F n`. -/
def CommNonAssocPoly.const {F : Type} [Zero F] {n : Nat} (c : F) : CommNonAssocPoly F n :=
  (c, 0)

/-- Variable embedding `x_i ↦ (0, commTreeLeaf i)` into `CommNonAssocPoly F n`. -/
noncomputable def CommNonAssocPoly.var {F : Type} [Semiring F] {n : Nat} (i : Fin n) :
    CommNonAssocPoly F n :=
  (0, Finsupp.single (commTreeLeaf i) 1)

/-- Addition on `CommNonAssocPoly F n`. -/
noncomputable def CommNonAssocPoly.add {F : Type} [AddCommMonoid F] {n : Nat}
    (q₁ q₂ : CommNonAssocPoly F n) : CommNonAssocPoly F n :=
  (q₁.1 + q₂.1, q₁.2 + q₂.2)

/-- Scalar multiplication on `CommNonAssocPoly F n`. -/
noncomputable def CommNonAssocPoly.smul {F : Type} [Semiring F] {n : Nat}
    (c : F) (q : CommNonAssocPoly F n) : CommNonAssocPoly F n :=
  (c * q.1, c • q.2)

/-- Unital nonassociative commutative multiplication on `CommNonAssocPoly F n`. -/
noncomputable def CommNonAssocPoly.mul {F : Type} [CommSemiring F] {n : Nat}
    (q₁ q₂ : CommNonAssocPoly F n) : CommNonAssocPoly F n :=
  (q₁.1 * q₂.1, q₁.1 • q₂.2 + q₂.1 • q₁.2 + mulNonConstComm q₁.2 q₂.2)

/-- Commutativity of multiplication in `CommNonAssocPoly F n`. -/
theorem CommNonAssocPoly.mul_comm {F : Type} [CommSemiring F] {n : Nat}
    (q₁ q₂ : CommNonAssocPoly F n) :
    CommNonAssocPoly.mul q₁ q₂ = CommNonAssocPoly.mul q₂ q₁ := by
  unfold CommNonAssocPoly.mul
  ext1
  · exact _root_.mul_comm q₁.1 q₂.1
  · rw [mulNonConstComm_comm, add_comm (q₁.1 • q₂.2) (q₂.1 • q₁.2)]

/-- Degree-`≤ d` bound predicate on `NonAssocPoly F n`. -/
def NonAssocPoly.HasDegreeLe {F : Type} [Zero F] {n : Nat}
    (p : NonAssocPoly F n) (d : Nat) : Prop :=
  ∀ t ∈ p.2.support, t.deg ≤ d

/-- Degree-`≤ d` bound predicate on `CommNonAssocPoly F n`. -/
def CommNonAssocPoly.HasDegreeLe {F : Type} [Zero F] {n : Nat}
    (q : CommNonAssocPoly F n) (d : Nat) : Prop :=
  ∀ u ∈ q.2.support, u.deg ≤ d

/-- Exact `[MRS25-E2]` product-gate coefficient formula for `CommNonAssocPoly.mul`:
guards `m₁ = m₂` so `m₁ * m₁` is counted once (not twice!), matching `F_{Ā,C}[X]` in every
characteristic including `ZMod 2`. -/
def commProductGateCoeff {F : Type} [CommSemiring F] {n : Nat}
    (g₁ g₂ : CommNonAssocPoly F n) (u₁ u₂ : CommTree (Fin n)) : F :=
  let prodPart :=
    if u₁ = u₂ then g₁.2 u₁ * g₂.2 u₁
    else g₁.2 u₁ * g₂.2 u₂ + g₁.2 u₂ * g₂.2 u₁
  prodPart + g₁.2 (commTreeNode u₁ u₂) * g₂.1 + g₁.1 * g₂.2 (commTreeNode u₁ u₂)

/-- Naive unguarded product-gate formula from `MRS25` `L1107`, which double-counts when
`u₁ = u₂`. -/
def naiveSwapGateCoeff {F : Type} [CommSemiring F] {n : Nat}
    (g₁ g₂ : CommNonAssocPoly F n) (u₁ u₂ : CommTree (Fin n)) : F :=
  g₁.2 u₁ * g₂.2 u₂ + g₁.2 u₂ * g₂.2 u₁ +
    g₁.2 (commTreeNode u₁ u₂) * g₂.1 + g₁.1 * g₂.2 (commTreeNode u₁ u₂)

/-- `commProductGateCoeff` matches `(CommNonAssocPoly.mul g₁ g₂).2 (commTreeNode u₁ u₂)`
identically over every commutative semiring `F`. -/
theorem commProductGateCoeff_eq_mul_coeff {F : Type} [CommSemiring F] {n : Nat}
    (g₁ g₂ : CommNonAssocPoly F n) (u₁ u₂ : CommTree (Fin n)) :
    commProductGateCoeff g₁ g₂ u₁ u₂ =
      (CommNonAssocPoly.mul g₁ g₂).2 (commTreeNode u₁ u₂) := by
  simp only [commProductGateCoeff, CommNonAssocPoly.mul, Finsupp.coe_add, Finsupp.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulNonConstComm_apply_node]
  split_ifs <;> ring

/-- **`[MRS25-E2]` Concrete Witness (`x₀ * x₀` over `ℚ` and `ZMod 2`):**
On `g₁ = g₂ = x₀` and `u₁ = u₂ = x₀`, `commProductGateCoeff` gives `1` identically, whereas the
unguarded swap formula gives `(2 : F)` (`2 ≠ 1` in `ℚ` and `0 ≠ 1` false negative in `ZMod 2`). -/
theorem mrs25_e2_double_count_witness :
    (let x₀q : CommNonAssocPoly ℚ 1 := CommNonAssocPoly.var 0
     let t₀q : CommTree (Fin 1) := commTreeLeaf 0
     commProductGateCoeff x₀q x₀q t₀q t₀q = 1 ∧
     naiveSwapGateCoeff x₀q x₀q t₀q t₀q = 2 ∧
     naiveSwapGateCoeff x₀q x₀q t₀q t₀q ≠
       (CommNonAssocPoly.mul x₀q x₀q).2 (commTreeNode t₀q t₀q)) ∧
    (let x₀₂ : CommNonAssocPoly (ZMod 2) 1 := CommNonAssocPoly.var 0
     let t₀₂ : CommTree (Fin 1) := commTreeLeaf 0
     commProductGateCoeff x₀₂ x₀₂ t₀₂ t₀₂ = 1 ∧
     naiveSwapGateCoeff x₀₂ x₀₂ t₀₂ t₀₂ = 0 ∧
     naiveSwapGateCoeff x₀₂ x₀₂ t₀₂ t₀₂ ≠
       (CommNonAssocPoly.mul x₀₂ x₀₂).2 (commTreeNode t₀₂ t₀₂)) := by
  have check_field : ∀ (K : Type) [CommSemiring K],
      let x₀ : CommNonAssocPoly K 1 := CommNonAssocPoly.var 0
      let t₀ : CommTree (Fin 1) := commTreeLeaf 0
      commProductGateCoeff x₀ x₀ t₀ t₀ = (1 : K) ∧
      naiveSwapGateCoeff x₀ x₀ t₀ t₀ = (2 : K) ∧
      (CommNonAssocPoly.mul x₀ x₀).2 (commTreeNode t₀ t₀) = (1 : K) := by
    intro K _
    have hv : (CommNonAssocPoly.var (F := K) (n := 1) 0).2 (commTreeLeaf 0) = 1 := by
      simp [CommNonAssocPoly.var, commTreeLeaf]
    have hn : (CommNonAssocPoly.var (F := K) (n := 1) 0).2
        (commTreeNode (commTreeLeaf 0) (commTreeLeaf 0)) = 0 := by
      simp only [CommNonAssocPoly.var, Finsupp.single_apply, (commTreeNode_ne_leaf _ _ _).symm,
        ↓reduceIte]
    have h0 : (CommNonAssocPoly.var (F := K) (n := 1) 0).1 = 0 := rfl
    refine ⟨?_, ?_, ?_⟩
    · simp [commProductGateCoeff, hv, hn, h0]
    · simp [naiveSwapGateCoeff, hv, hn, h0, one_add_one_eq_two]
    · rw [← commProductGateCoeff_eq_mul_coeff]
      simp [commProductGateCoeff, hv, hn, h0]
  obtain ⟨hq1, hq2, hq3⟩ := check_field ℚ
  obtain ⟨hz1, hz2, hz3⟩ := check_field (ZMod 2)
  refine ⟨⟨hq1, hq2, by rw [hq2, hq3]; norm_num⟩, ⟨hz1, by rw [hz2]; decide, by rw [hz2, hz3]; decide⟩⟩

/-- Canonical algebra projection `F_{Ā,C̄}[X] → F_{Ā,C}[X]` quotienting leaf trees by
`commTreeSetoid (Fin n)`. -/
noncomputable def projToComm {F : Type} [CommSemiring F] {n : Nat}
    (p : NonAssocPoly F n) : CommNonAssocPoly F n :=
  (p.1, p.2.mapDomain (Quotient.mk (commTreeSetoid (Fin n))))

/-- `projToComm` preserves multiplication (`projToComm (p₁ * p₂) = projToComm p₁ * projToComm p₂`). -/
theorem projToComm_mul {F : Type} [CommSemiring F] {n : Nat}
    (p₁ p₂ : NonAssocPoly F n) :
    projToComm (NonAssocPoly.mul p₁ p₂) =
      CommNonAssocPoly.mul (projToComm p₁) (projToComm p₂) := by
  classical
  unfold projToComm NonAssocPoly.mul CommNonAssocPoly.mul
  ext1
  · rfl
  · simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_smul]
    congr 1
    unfold mulNonConst mulNonConstComm
    rw [Finsupp.mapDomain_sum]
    simp_rw [Finsupp.mapDomain_sum, Finsupp.mapDomain_single]
    symm
    rw [Finsupp.sum_mapDomain_index (fun _ => by simp [Finsupp.sum])
      (fun _ _ _ => by ext x; simp [Finsupp.sum, add_mul, Finset.sum_add_distrib])]
    refine Finset.sum_congr rfl fun t₁ _ => ?_
    dsimp only
    rw [Finsupp.sum_mapDomain_index (fun _ => by simp)
      (fun _ _ _ => by simp [mul_add, Finsupp.single_add])]
    rfl

/-- On any `LabelTree` polynomial, `projToComm` agrees pointwise with
`FLOS20NonAssocHankelRankCore.commProject`. -/
theorem projToComm_eq_commProject {F : Type} [CommSemiring F] {n : Nat}
    (p : LabelTree (Fin n) →₀ F) (u : CommTree (Fin n)) :
    (projToComm (0, p)).2 u = commProject p u := by
  classical
  unfold projToComm commProject
  dsimp only
  rw [Finsupp.mapDomain_apply, Finsupp.sum]
  simp only [Finsupp.single_apply]
  rw [← Finset.sum_filter]
  let S₁ := p.support.filter (fun t => Quotient.mk (commTreeSetoid (Fin n)) t = u)
  let S₂ := (commTreeFiber u).map ⟨Subtype.val, Subtype.val_injective⟩
  have hzero : ∀ t ∈ S₂, t ∉ S₁ → p t = 0 := by
    intro t ht hnot
    by_contra hnz
    apply hnot
    simp only [S₁, Finset.mem_filter, Finsupp.mem_support_iff]
    refine ⟨hnz, ?_⟩
    rcases Finset.mem_map.mp ht with ⟨⟨t', _⟩, hmem, rfl⟩
    simp only [commTreeFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hmem
  have hS₁₂ : S₁ ⊆ S₂ := by
    intro t ht
    rw [Finset.mem_filter] at ht
    have hdeg : t.deg = u.deg := by rw [← ht.2]; rfl
    refine Finset.mem_map.mpr ⟨⟨t, hdeg⟩, ?_, rfl⟩
    simp [commTreeFiber, ht.2]
  rw [Finset.sum_subset hS₁₂ hzero]
  dsimp only [S₂]
  rw [Finset.sum_map]
  rfl

/-- Straight-line gate in a nonassociative arithmetic DAG circuit over `F` and `n` variables.
Linear combinations `linComb c₁ a c₂ b` combine sum and scalar scaling in zero product depth. -/
inductive NonAssocGate (F : Type) (n : Nat) where
  | const (c : F)
  | var (i : Fin n)
  | linComb (c₁ : F) (a : Nat) (c₂ : F) (b : Nat)
  | mul (a b : Nat)
  deriving DecidableEq, Repr

/-- Nonassociative arithmetic DAG circuit over `F` and `n` variables. -/
structure NonAssocArithCircuit (F : Type) (n : Nat) where
  gates : List (NonAssocGate F n)
  out : Nat
  deriving DecidableEq, Repr

/-- Number of gates (size) of a `NonAssocArithCircuit`. -/
def NonAssocArithCircuit.size {F : Type} {n : Nat} (C : NonAssocArithCircuit F n) : Nat :=
  C.gates.length

/-- Local acyclicity predicate for a gate at wire index `bound`. -/
def NonAssocGate.valid {F : Type} {n : Nat} (bound : Nat) : NonAssocGate F n → Bool
  | .const _ => true
  | .var _ => true
  | .linComb _ a _ b => decide (a < bound) && decide (b < bound)
  | .mul a b => decide (a < bound) && decide (b < bound)

/-- Sequential acyclicity predicate across a gate list. -/
def nonAssocGatesValid {F : Type} {n : Nat} : Nat → List (NonAssocGate F n) → Bool
  | _, [] => true
  | idx, g :: gs => g.valid idx && nonAssocGatesValid (idx + 1) gs

/-- Well-formedness of a `NonAssocArithCircuit`: acyclic wire references and valid `out`. -/
def NonAssocArithCircuit.WellFormed {F : Type} {n : Nat} (C : NonAssocArithCircuit F n) : Bool :=
  nonAssocGatesValid 0 C.gates && decide (C.out < C.gates.length)

/-- Compute product depths of every gate in a `NonAssocGate` list. -/
def evalNonAssocProdDepths {F : Type} {n : Nat} (ds : List Nat) : List (NonAssocGate F n) → List Nat
  | [] => ds
  | g :: gs =>
      let d := match g with
        | .const _ => 0
        | .var _ => 0
        | .linComb _ a _ b => max (ds.getD a 0) (ds.getD b 0)
        | .mul a b => 1 + max (ds.getD a 0) (ds.getD b 0)
      evalNonAssocProdDepths (ds ++ [d]) gs

/-- Product depth (`Δ`) of the output gate of `C : NonAssocArithCircuit F n`. -/
def NonAssocArithCircuit.prodDepth {F : Type} {n : Nat} (C : NonAssocArithCircuit F n) : Nat :=
  (evalNonAssocProdDepths [] C.gates).getD C.out 0

/-- Maximum product depth across all gates of `C : NonAssocArithCircuit F n`. -/
def NonAssocArithCircuit.maxProdDepth {F : Type} {n : Nat} (C : NonAssocArithCircuit F n) : Nat :=
  (evalNonAssocProdDepths [] C.gates).foldl max 0

/-- Evaluate a `NonAssocGate` list in any unital algebra `(A, add, mul, smul, 1, 0)`. -/
def evalNonAssocGatesIn {F A : Type} [Zero A] [One A] [Add A] [Mul A] [SMul F A] {n : Nat}
    (varMap : Fin n → A) (vals : List A) : List (NonAssocGate F n) → List A
  | [] => vals
  | g :: gs =>
      let v : A := match g with
        | .const c => c • (1 : A)
        | .var i => varMap i
        | .linComb c₁ a c₂ b => c₁ • vals.getD a 0 + c₂ • vals.getD b 0
        | .mul a b => vals.getD a 0 * vals.getD b 0
      evalNonAssocGatesIn varMap (vals ++ [v]) gs

/-- Evaluate `C : NonAssocArithCircuit F n` in any algebra `A` at input `x : Fin n → A`. -/
def NonAssocArithCircuit.evalIn {F A : Type} [Zero A] [One A] [Add A] [Mul A] [SMul F A]
    {n : Nat} (C : NonAssocArithCircuit F n) (x : Fin n → A) : A :=
  (evalNonAssocGatesIn x [] C.gates).getD C.out 0

/-- Evaluate a `NonAssocGate` list in `NonAssocPoly F n` (`F_{Ā,C̄}[X]`). -/
noncomputable def evalNonCommGates {F : Type} [CommSemiring F] {n : Nat}
    (vals : List (NonAssocPoly F n)) : List (NonAssocGate F n) → List (NonAssocPoly F n)
  | [] => vals
  | g :: gs =>
      let v : NonAssocPoly F n := match g with
        | .const c => NonAssocPoly.const c
        | .var i => NonAssocPoly.var i
        | .linComb c₁ a c₂ b =>
            NonAssocPoly.add
              (NonAssocPoly.smul c₁ (vals.getD a (NonAssocPoly.const 0)))
              (NonAssocPoly.smul c₂ (vals.getD b (NonAssocPoly.const 0)))
        | .mul a b =>
            NonAssocPoly.mul
              (vals.getD a (NonAssocPoly.const 0))
              (vals.getD b (NonAssocPoly.const 0))
      evalNonCommGates (vals ++ [v]) gs

/-- Noncommutative nonassociative polynomial computed at the output gate of `C`. -/
noncomputable def NonAssocArithCircuit.evalNonComm {F : Type} [CommSemiring F] {n : Nat}
    (C : NonAssocArithCircuit F n) : NonAssocPoly F n :=
  (evalNonCommGates [] C.gates).getD C.out (NonAssocPoly.const 0)

/-- Evaluate a `NonAssocGate` list in `CommNonAssocPoly F n` (`F_{Ā,C}[X]`). -/
noncomputable def evalCommGates {F : Type} [CommSemiring F] {n : Nat}
    (vals : List (CommNonAssocPoly F n)) :
    List (NonAssocGate F n) → List (CommNonAssocPoly F n)
  | [] => vals
  | g :: gs =>
      let v : CommNonAssocPoly F n := match g with
        | .const c => CommNonAssocPoly.const c
        | .var i => CommNonAssocPoly.var i
        | .linComb c₁ a c₂ b =>
            CommNonAssocPoly.add
              (CommNonAssocPoly.smul c₁ (vals.getD a (CommNonAssocPoly.const 0)))
              (CommNonAssocPoly.smul c₂ (vals.getD b (CommNonAssocPoly.const 0)))
        | .mul a b =>
            CommNonAssocPoly.mul
              (vals.getD a (CommNonAssocPoly.const 0))
              (vals.getD b (CommNonAssocPoly.const 0))
      evalCommGates (vals ++ [v]) gs

/-- Commutative nonassociative polynomial computed at the output gate of `C`. -/
noncomputable def NonAssocArithCircuit.evalComm {F : Type} [CommSemiring F] {n : Nat}
    (C : NonAssocArithCircuit F n) : CommNonAssocPoly F n :=
  (evalCommGates [] C.gates).getD C.out (CommNonAssocPoly.const 0)

/-- `evalComm` equals `projToComm` applied to `evalNonComm`. -/
theorem NonAssocArithCircuit.evalComm_eq_projToComm {F : Type} [CommSemiring F] {n : Nat}
    (C : NonAssocArithCircuit F n) :
    C.evalComm = projToComm C.evalNonComm := by
  classical
  have hgen : ∀ (gs : List (NonAssocGate F n)) (vals : List (NonAssocPoly F n)),
      evalCommGates (vals.map projToComm) gs = (evalNonCommGates vals gs).map projToComm := by
    intro gs; induction gs with
    | nil => intro _; rfl
    | cons g gs ih =>
        intro vals
        simp only [evalCommGates, evalNonCommGates]
        have hget : ∀ k, (vals.map projToComm).getD k (CommNonAssocPoly.const 0) =
            projToComm (vals.getD k (NonAssocPoly.const 0)) := fun k => by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
          cases vals[k]? with
          | none => simp [projToComm, NonAssocPoly.const, CommNonAssocPoly.const]
          | some v => rfl
        have hstep :
            (match g with
            | .const c => CommNonAssocPoly.const c
            | .var i => CommNonAssocPoly.var i
            | .linComb c₁ a c₂ b =>
                CommNonAssocPoly.add
                  (CommNonAssocPoly.smul c₁ ((vals.map projToComm).getD a (CommNonAssocPoly.const 0)))
                  (CommNonAssocPoly.smul c₂ ((vals.map projToComm).getD b (CommNonAssocPoly.const 0)))
            | .mul a b =>
                CommNonAssocPoly.mul
                  ((vals.map projToComm).getD a (CommNonAssocPoly.const 0))
                  ((vals.map projToComm).getD b (CommNonAssocPoly.const 0))) =
            projToComm (match g with
            | .const c => NonAssocPoly.const c
            | .var i => NonAssocPoly.var i
            | .linComb c₁ a c₂ b =>
                NonAssocPoly.add
                  (NonAssocPoly.smul c₁ (vals.getD a (NonAssocPoly.const 0)))
                  (NonAssocPoly.smul c₂ (vals.getD b (NonAssocPoly.const 0)))
            | .mul a b =>
                NonAssocPoly.mul
                  (vals.getD a (NonAssocPoly.const 0))
                  (vals.getD b (NonAssocPoly.const 0))) := by
          cases g with
          | const c => simp [projToComm, NonAssocPoly.const, CommNonAssocPoly.const]
          | var i =>
              simp [projToComm, NonAssocPoly.var, CommNonAssocPoly.var,
                Finsupp.mapDomain_single, commTreeLeaf]
          | linComb c₁ a c₂ b =>
              dsimp only
              rw [hget a, hget b]
              simp [projToComm, NonAssocPoly.add, NonAssocPoly.smul,
                CommNonAssocPoly.add, CommNonAssocPoly.smul,
                Finsupp.mapDomain_add, Finsupp.mapDomain_smul]
          | mul a b =>
              dsimp only
              rw [hget a, hget b, ← projToComm_mul]
        rw [hstep, ← List.map_singleton, ← List.map_append]; exact ih _
  have h := hgen C.gates []
  simp only [List.map_nil] at h
  unfold NonAssocArithCircuit.evalComm NonAssocArithCircuit.evalNonComm
  rw [h]; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  let res := evalNonCommGates [] C.gates
  cases res[C.out]? with
  | none => simp [projToComm, NonAssocPoly.const, CommNonAssocPoly.const]
  | some v => rfl

-- Build linear combinations of weighted wires in a `NonAssocGate` list.
private def appendWeightedSum {F : Type} [Zero F] [One F] {n : Nat}
    (gs : List (NonAssocGate F n)) (terms : List (F × Nat)) :
    List (NonAssocGate F n) × Nat :=
  match terms with
  | [] => (gs ++ [.const 0], gs.length)
  | [(c, w)] => (gs ++ [.linComb c w 0 w], gs.length)
  | (c, w) :: rest =>
      let r := appendWeightedSum gs rest
      (r.1 ++ [.linComb c w 1 r.2], r.1.length)

private theorem appendWeightedSum_len {F : Type} [Zero F] [One F] {n : Nat}
    (gs : List (NonAssocGate F n)) (terms : List (F × Nat)) :
    gs.length < (appendWeightedSum gs terms).1.length ∧
    (appendWeightedSum gs terms).2 < (appendWeightedSum gs terms).1.length := by
  induction terms with
  | nil => simp [appendWeightedSum]
  | cons p rest ih =>
      cases rest with
      | nil => simp [appendWeightedSum]
      | cons _ _ => dsimp only [appendWeightedSum]; simp only [List.length_append, List.length_singleton]; omega

private theorem appendWeightedSum_prefix {F : Type} [Zero F] [One F] {n : Nat}
    (gs : List (NonAssocGate F n)) (terms : List (F × Nat)) :
    ∃ suf, (appendWeightedSum gs terms).1 = gs ++ suf := by
  induction terms with
  | nil => exact ⟨[.const 0], rfl⟩
  | cons p rest ih =>
      cases rest with
      | nil => exact ⟨[.linComb p.1 p.2 0 p.2], rfl⟩
      | cons _ _ =>
          obtain ⟨suf, hsuf⟩ := ih
          exact ⟨suf ++ [.linComb p.1 p.2 1 (appendWeightedSum gs _).2],
            by dsimp only [appendWeightedSum]; rw [hsuf, List.append_assoc]⟩

-- Fold `FLOS20NonAssocHankelRankCore.NonAssocCircuit` gates sequentially after shared `var` gates.
private def flos20Step {F : Type} [Semiring F] {n : Nat}
    (C : FLOS20NonAssocHankelRankCore.NonAssocCircuit F (Fin n))
    (k : Nat) (hk : k < C.size)
    (gs : List (NonAssocGate F n)) (ws : List Nat) :
    List (NonAssocGate F n) × List Nat :=
  let v : Fin C.size := ⟨k, hk⟩
  let varTerms := (List.finRange n).map fun i => (C.inWeight v i, i.val)
  let pairs := (List.finRange k).flatMap fun u =>
    (List.finRange k).map fun w => (u.val, w.val)
  let mulStart := gs.length
  let mulGates := pairs.map fun p => NonAssocGate.mul (ws.getD p.1 0) (ws.getD p.2 0)
  let gs₂ := gs ++ mulGates
  let mulTerms := (List.finRange pairs.length).map fun idx =>
    let p := pairs[idx.val]'idx.isLt
    have hp_mem : p ∈ pairs := List.getElem_mem idx.isLt
    have hu_lt : p.1 < C.size := by
      rcases List.mem_flatMap.mp hp_mem with ⟨u', _, hu'⟩
      rcases List.mem_map.mp hu' with ⟨_, _, heq⟩
      rw [← congrArg Prod.fst heq]; exact Nat.lt_trans u'.isLt hk
    have hw_lt : p.2 < C.size := by
      rcases List.mem_flatMap.mp hp_mem with ⟨_, _, hu'⟩
      rcases List.mem_map.mp hu' with ⟨w', _, heq⟩
      rw [← congrArg Prod.snd heq]; exact Nat.lt_trans w'.isLt hk
    (C.mulWeight v ⟨p.1, hu_lt⟩ ⟨p.2, hw_lt⟩, mulStart + idx.val)
  let combined := appendWeightedSum gs₂ (varTerms ++ mulTerms)
  (combined.1, ws ++ [combined.2])

/-- Embed any `FLOS20NonAssocHankelRankCore.NonAssocCircuit F (Fin n)` into a
`NonAssocArithCircuit F n`, sharing the `n` input wires `0..n-1` and translating each addition
node into linear combinations over its variable and acyclic multiplication inputs. -/
def ofFLOS20Circuit {F : Type} [Semiring F] {n : Nat}
    (C : FLOS20NonAssocHankelRankCore.NonAssocCircuit F (Fin n)) :
    NonAssocArithCircuit F n :=
  let rec loop (k : Nat) (hk : k ≤ C.size) (gs : List (NonAssocGate F n)) (ws : List Nat) :
      List (NonAssocGate F n) × List Nat :=
    match k with
    | 0 => (gs, ws)
    | m + 1 =>
        let prev := loop m (Nat.le_of_succ_le hk) gs ws
        flos20Step C m hk prev.1 prev.2
  let varInit := (List.finRange n).map fun i => NonAssocGate.var (F := F) i
  let built := loop C.size (le_refl _) varInit []
  let outTerms := (List.finRange C.size).map fun v => (C.outWeight v, built.2.getD v.val 0)
  let fin := appendWeightedSum built.1 outTerms
  { gates := fin.1, out := fin.2 }

-- Helper: `evalNonCommGates` prefix stability and `appendWeightedSum` semantic evaluation.
private theorem evalNonCommGates_length {F : Type} [CommSemiring F] {n : Nat}
    (vals : List (NonAssocPoly F n)) (gs : List (NonAssocGate F n)) :
    (evalNonCommGates vals gs).length = vals.length + gs.length := by
  induction gs generalizing vals with
  | nil => exact (Nat.add_zero _).symm
  | cons _ _ ih =>
      simp only [evalNonCommGates]
      rw [ih, List.length_append, List.length_singleton, List.length_cons]; omega

private theorem evalNonCommGates_append {F : Type} [CommSemiring F] {n : Nat}
    (vals : List (NonAssocPoly F n)) (gs₁ gs₂ : List (NonAssocGate F n)) :
    evalNonCommGates vals (gs₁ ++ gs₂) = evalNonCommGates (evalNonCommGates vals gs₁) gs₂ := by
  induction gs₁ generalizing vals with
  | nil => rfl
  | cons _ _ ih => simp only [List.cons_append, evalNonCommGates, ih]

private theorem evalNonCommGates_prefix_getD {F : Type} [CommSemiring F] {n : Nat}
    (vals : List (NonAssocPoly F n)) (gs : List (NonAssocGate F n))
    {k : Nat} (hk : k < vals.length) :
    (evalNonCommGates vals gs).getD k (NonAssocPoly.const 0) =
      vals.getD k (NonAssocPoly.const 0) := by
  induction gs generalizing vals with
  | nil => rfl
  | cons _ _ ih =>
      simp only [evalNonCommGates]
      rw [ih _ (by rw [List.length_append, List.length_singleton]; omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

private theorem appendWeightedSum_evalNonComm {F : Type} [CommSemiring F] {n : Nat}
    (gs : List (NonAssocGate F n)) (terms : List (F × Nat))
    (hbounds : ∀ p ∈ terms, p.2 < gs.length) :
    (evalNonCommGates [] (appendWeightedSum gs terms).1).getD
        (appendWeightedSum gs terms).2 (NonAssocPoly.const 0) =
      terms.foldr (fun p acc => NonAssocPoly.add (NonAssocPoly.smul p.1
        ((evalNonCommGates [] gs).getD p.2 (NonAssocPoly.const 0))) acc)
        (NonAssocPoly.const 0) := by
  induction terms with
  | nil =>
      simp only [appendWeightedSum, List.foldr_nil]; rw [evalNonCommGates_append]
      have hlen : (evalNonCommGates ([] : List (NonAssocPoly F n)) gs).length = gs.length := by
        rw [evalNonCommGates_length, List.length_nil, Nat.zero_add]
      simp only [evalNonCommGates]
      simp [List.getD_eq_getElem?_getD, hlen]
  | cons p rest ih =>
      rcases p with ⟨c, w⟩
      have hw : w < gs.length := hbounds (c, w) List.mem_cons_self
      cases rest with
      | nil =>
          simp only [appendWeightedSum, List.foldr_cons, List.foldr_nil]; rw [evalNonCommGates_append]
          have hlen : (evalNonCommGates ([] : List (NonAssocPoly F n)) gs).length = gs.length := by
            rw [evalNonCommGates_length, List.length_nil, Nat.zero_add]
          simp only [evalNonCommGates]
          let v : NonAssocPoly F n := NonAssocPoly.add
            (NonAssocPoly.smul c ((evalNonCommGates [] gs).getD w (NonAssocPoly.const 0)))
            (NonAssocPoly.smul 0 ((evalNonCommGates [] gs).getD w (NonAssocPoly.const 0)))
          have hget : ((evalNonCommGates ([] : List (NonAssocPoly F n)) gs) ++ [v]).getD
              gs.length (NonAssocPoly.const 0) = v := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_of_eq hlen),
              hlen, Nat.sub_self, List.getElem?_singleton]; rfl
          change ((evalNonCommGates [] gs) ++ [v]).getD gs.length _ = _
          rw [hget]; simp [v, NonAssocPoly.add, NonAssocPoly.smul, NonAssocPoly.const]
      | cons p₂ rest₂ =>
          have hih := ih (fun q hq => hbounds q (List.mem_cons_of_mem _ hq))
          obtain ⟨suf, hsuf⟩ := appendWeightedSum_prefix gs (p₂ :: rest₂)
          have hget_w : (evalNonCommGates ([] : List (NonAssocPoly F n))
              (appendWeightedSum gs (p₂ :: rest₂)).1).getD w (NonAssocPoly.const 0) =
              (evalNonCommGates ([] : List (NonAssocPoly F n)) gs).getD w (NonAssocPoly.const 0) := by
            rw [hsuf, evalNonCommGates_append, evalNonCommGates_prefix_getD]
            rw [evalNonCommGates_length, List.length_nil, Nat.zero_add]; exact hw
          dsimp only [appendWeightedSum] at hih ⊢; rw [evalNonCommGates_append]
          set inner := evalNonCommGates ([] : List (NonAssocPoly F n))
            (appendWeightedSum gs (p₂ :: rest₂)).1
          have hlen_in : inner.length = (appendWeightedSum gs (p₂ :: rest₂)).1.length := by
            rw [evalNonCommGates_length, List.length_nil, Nat.zero_add]
          simp only [evalNonCommGates]
          let v : NonAssocPoly F n := NonAssocPoly.add
            (NonAssocPoly.smul c (inner.getD w (NonAssocPoly.const 0)))
            (NonAssocPoly.smul 1 (inner.getD (appendWeightedSum gs (p₂ :: rest₂)).2 (NonAssocPoly.const 0)))
          have hget : (inner ++ [v]).getD (appendWeightedSum gs (p₂ :: rest₂)).1.length
              (NonAssocPoly.const 0) = v := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_of_eq hlen_in),
              hlen_in, Nat.sub_self, List.getElem?_singleton]; rfl
          change (inner ++ [v]).getD _ _ = _
          rw [hget]; dsimp only [v]
          rw [hget_w, hih]; simp [NonAssocPoly.add, NonAssocPoly.smul]

private theorem nonAssocPoly_smul_add_foldr {F : Type} [CommSemiring F] {n : Nat}
    (terms : List (F × NonAssocPoly F n)) :
    (terms.foldr (fun p acc => NonAssocPoly.add (NonAssocPoly.smul p.1 p.2) acc)
      (NonAssocPoly.const 0)).1 = (terms.map (fun p => p.1 * p.2.1)).sum ∧
    ∀ t : LabelTree (Fin n),
      (terms.foldr (fun p acc => NonAssocPoly.add (NonAssocPoly.smul p.1 p.2) acc)
        (NonAssocPoly.const 0)).2 t = (terms.map (fun p => p.1 * p.2.2 t)).sum := by
  induction terms with
  | nil => simp [NonAssocPoly.const]
  | cons p _ ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      refine ⟨?_, fun t => ?_⟩
      · rw [← ih.1]; simp [NonAssocPoly.add, NonAssocPoly.smul]
      · rw [← ih.2 t]; simp [NonAssocPoly.add, NonAssocPoly.smul]

private theorem nonAssocGatesValid_append {F : Type} {n : Nat} (idx : Nat)
    (gs₁ gs₂ : List (NonAssocGate F n)) :
    nonAssocGatesValid idx (gs₁ ++ gs₂) =
      (nonAssocGatesValid idx gs₁ && nonAssocGatesValid (idx + gs₁.length) gs₂) := by
  induction gs₁ generalizing idx with
  | nil => simp [nonAssocGatesValid]
  | cons _ gs₁ ih =>
      simp only [List.cons_append, nonAssocGatesValid, ih, Bool.and_assoc, List.length_cons]
      rw [show idx + 1 + gs₁.length = idx + (gs₁.length + 1) by omega]

private theorem nonAssocGatesValid_appendWeightedSum {F : Type} [Zero F] [One F] {n : Nat}
    (gs : List (NonAssocGate F n)) (terms : List (F × Nat))
    (hv : nonAssocGatesValid 0 gs = true) (hbd : ∀ p ∈ terms, p.2 < gs.length) :
    nonAssocGatesValid 0 (appendWeightedSum gs terms).1 = true := by
  induction terms with
  | nil =>
      simp only [appendWeightedSum, nonAssocGatesValid_append, hv, nonAssocGatesValid,
        NonAssocGate.valid, Bool.and_self]
  | cons p rest ih =>
      have hw : p.2 < gs.length := hbd p List.mem_cons_self
      cases rest with
      | nil =>
          simp only [appendWeightedSum, nonAssocGatesValid_append, hv, Bool.true_and, Nat.zero_add,
            nonAssocGatesValid, NonAssocGate.valid, Bool.and_eq_true, decide_eq_true_eq,
            Bool.and_true]
          exact ⟨hw, hw⟩
      | cons p₂ rest₂ =>
          have hih := ih (fun q hq => hbd q (List.mem_cons_of_mem _ hq))
          have hlt := appendWeightedSum_len gs (p₂ :: rest₂)
          dsimp only [appendWeightedSum]
          rw [nonAssocGatesValid_append, hih, Bool.true_and, Nat.zero_add, nonAssocGatesValid]
          simp only [NonAssocGate.valid, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨Nat.lt_trans hw hlt.1, hlt.2⟩, rfl⟩

private theorem evalNonCommGates_map_mul {F : Type} [CommSemiring F] {n : Nat}
    (vals : List (NonAssocPoly F n)) (ps : List (Nat × Nat))
    (hps : ∀ p ∈ ps, p.1 < vals.length ∧ p.2 < vals.length) (k : Fin ps.length) :
    (evalNonCommGates vals (ps.map fun p => NonAssocGate.mul p.1 p.2)).getD
      (vals.length + k.val) (NonAssocPoly.const 0) =
      NonAssocPoly.mul
        (vals.getD (ps[k.val]'k.isLt).1 (NonAssocPoly.const 0))
        (vals.getD (ps[k.val]'k.isLt).2 (NonAssocPoly.const 0)) := by
  induction ps generalizing vals with
  | nil => exact Fin.elim0 k
  | cons p ps ih =>
      have hp := hps p List.mem_cons_self
      cases k using Fin.cases with
      | zero =>
          simp only [List.map_cons, evalNonCommGates, Fin.val_zero, Nat.add_zero]
          rw [evalNonCommGates_prefix_getD _ _ (by rw [List.length_append, List.length_singleton]; omega)]
          simp [List.getD_eq_getElem?_getD]
      | succ k' =>
          simp only [List.map_cons, evalNonCommGates, Fin.val_succ]
          set v := NonAssocPoly.mul (vals.getD p.1 (NonAssocPoly.const 0))
            (vals.getD p.2 (NonAssocPoly.const 0))
          have hlen : (vals ++ [v]).length = vals.length + 1 := by simp
          have hps' : ∀ q ∈ ps, q.1 < (vals ++ [v]).length ∧ q.2 < (vals ++ [v]).length := fun q hq => by
            have := hps q (List.mem_cons_of_mem _ hq); rw [hlen]; exact ⟨by omega, by omega⟩
          have hrec := ih (vals ++ [v]) hps' k'
          rw [hlen] at hrec
          have hq := hps (ps[k'.val]'k'.isLt) (List.mem_cons_of_mem _ (List.getElem_mem k'.isLt))
          rw [show (vals ++ [v]).getD (ps[k'.val]'k'.isLt).1 (NonAssocPoly.const 0) =
              vals.getD (ps[k'.val]'k'.isLt).1 (NonAssocPoly.const 0) by
              simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hq.1],
            show (vals ++ [v]).getD (ps[k'.val]'k'.isLt).2 (NonAssocPoly.const 0) =
              vals.getD (ps[k'.val]'k'.isLt).2 (NonAssocPoly.const 0) by
              simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hq.2]] at hrec
          rw [show vals.length + 1 + k'.val = vals.length + (k'.val + 1) by omega] at hrec
          exact hrec

private theorem list_sum_finRange {M : Type} [AddCommMonoid M] (r : Nat) (f : Fin r → M) :
    ((List.finRange r).map f).sum = ∑ i : Fin r, f i := by
  induction r with
  | zero => simp
  | succ r ih =>
      simp only [List.finRange_succ, List.map_cons, List.sum_cons, Fin.sum_univ_succ, List.map_map]
      exact congrArg (f 0 + ·) (ih _)

private theorem dite_eq_left_of_pos {P : Prop} [Decidable P] {α : Type}
    {f : P → α} {g : α} (hp : P) {y : α} (h : f hp = y) :
    (if h : P then f h else g) = y := by
  by_cases hp' : P
  · simp only [hp', ↓reduceDIte]
    exact h
  · exact absurd hp hp'

/-- **FLOS '20 Anchor Theorem (`ofFLOS20Circuit_spec`):**
`ofFLOS20Circuit C` is well-formed and preserves both `C.evalOut` (noncommutative `evalNonComm`)
and `C.evalCommOut` (commutative `evalComm`), with `0` constant term over every `[CommSemiring F]`. -/
theorem ofFLOS20Circuit_spec {F : Type} [CommSemiring F] {n : Nat}
    (C : FLOS20NonAssocHankelRankCore.NonAssocCircuit F (Fin n)) :
    (ofFLOS20Circuit C).WellFormed = true ∧
    (ofFLOS20Circuit C).evalNonComm.1 = 0 ∧
    (∀ t : LabelTree (Fin n), (ofFLOS20Circuit C).evalNonComm.2 t = C.evalOut t) ∧
    (ofFLOS20Circuit C).evalComm.1 = 0 ∧
    (∀ u : CommTree (Fin n), (ofFLOS20Circuit C).evalComm.2 u = C.evalCommOut u) := by
  classical
  let varInit := (List.finRange n).map fun i => NonAssocGate.var (F := F) i
  have hvarInit_len : varInit.length = n := by simp [varInit]
  have hvarInit_val : nonAssocGatesValid 0 varInit = true := by
    have hgen : ∀ (idx : Nat) (xs : List (Fin n)),
        nonAssocGatesValid idx (xs.map (NonAssocGate.var (F := F))) = true := fun idx xs => by
      induction xs generalizing idx with
      | nil => rfl
      | cons _ _ ih => simp [nonAssocGatesValid, NonAssocGate.valid]; exact ih (idx + 1)
    exact hgen 0 _
  have hvarInit_eval : ∀ j : Fin n,
      (evalNonCommGates [] varInit).getD j.val (NonAssocPoly.const 0) = NonAssocPoly.var j := fun j => by
    have hgen : ∀ (vals : List (NonAssocPoly F n)) (xs : List (Fin n)) (k : Fin xs.length),
        (evalNonCommGates vals (xs.map NonAssocGate.var)).getD (vals.length + k.val)
          (NonAssocPoly.const 0) = NonAssocPoly.var (xs[k.val]'k.isLt) := by
      intro vals xs; induction xs generalizing vals with
      | nil => intro k; exact Fin.elim0 k
      | cons x xs ih =>
          intro k; cases k using Fin.cases with
          | zero =>
              simp only [List.map_cons, evalNonCommGates, Fin.val_zero, Nat.add_zero]
              rw [evalNonCommGates_prefix_getD _ _ (by simp)]; simp [List.getD_eq_getElem?_getD]
          | succ k' =>
              simp only [List.map_cons, evalNonCommGates, Fin.val_succ]
              have hrec := ih (vals ++ [NonAssocPoly.var x]) k'
              rw [List.length_append, List.length_singleton,
                show vals.length + 1 + k'.val = vals.length + (k'.val + 1) by omega] at hrec
              exact hrec
    simpa [varInit] using hgen [] (List.finRange n) ⟨j.val, by simp⟩
  have hloop : ∀ (k : Nat) (hk : k ≤ C.size),
      let res := ofFLOS20Circuit.loop C k hk varInit []
      res.2.length = k ∧ n ≤ res.1.length ∧ nonAssocGatesValid 0 res.1 = true ∧
      (∀ j : Fin n, (evalNonCommGates [] res.1).getD j.val (NonAssocPoly.const 0) = NonAssocPoly.var j) ∧
      (∀ i : Nat, (hi : i < k) → res.2.getD i 0 < res.1.length) ∧
      (∀ i : Nat, (hi : i < k) →
        let poly := (evalNonCommGates [] res.1).getD (res.2.getD i 0) (NonAssocPoly.const 0)
        poly.1 = 0 ∧ ∀ t : LabelTree (Fin n),
          poly.2 t = C.evalGate ⟨i, Nat.lt_of_lt_of_le hi hk⟩ t) := by
    intro k; induction k with
    | zero =>
        intro hk
        refine ⟨rfl, hvarInit_len.ge, hvarInit_val, hvarInit_eval,
          fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ m ih =>
        intro hk
        obtain ⟨ih_len, ih_n, ih_val, ih_vget, ih_bd, ih_eval⟩ := ih (Nat.le_of_succ_le hk)
        set prev := ofFLOS20Circuit.loop C m (Nat.le_of_succ_le hk) varInit []
        dsimp only [ofFLOS20Circuit.loop, flos20Step]
        set v : Fin C.size := ⟨m, hk⟩
        set varTerms := (List.finRange n).map fun i => (C.inWeight v i, i.val)
        set pairs := (List.finRange m).flatMap fun u => (List.finRange m).map fun w => (u.val, w.val)
        set mulStart := prev.1.length
        set mulGates := pairs.map fun p => NonAssocGate.mul (prev.2.getD p.1 0) (prev.2.getD p.2 0)
        set gs₂ := prev.1 ++ mulGates
        set mulTerms := (List.finRange pairs.length).map fun idx =>
          (C.mulWeight v ⟨(pairs[idx.val]'idx.isLt).1, _⟩
            ⟨(pairs[idx.val]'idx.isLt).2, _⟩, mulStart + idx.val)
        set combined := appendWeightedSum gs₂ (varTerms ++ mulTerms)
        have hp_lt : ∀ p ∈ pairs, p.1 < m ∧ p.2 < m := fun p hp => by
          rcases List.mem_flatMap.mp hp with ⟨u', _, hu'⟩
          rcases List.mem_map.mp hu' with ⟨w', _, heq⟩; rw [← heq]; exact ⟨u'.isLt, w'.isLt⟩
        have hgs2_val : nonAssocGatesValid 0 gs₂ = true := by
          dsimp only [gs₂]
          rw [nonAssocGatesValid_append, ih_val, Bool.true_and]
          have hgen : ∀ (idx : Nat) (ps : List (Nat × Nat)),
              (∀ p ∈ ps, p.1 < m ∧ p.2 < m) → prev.1.length ≤ idx →
              nonAssocGatesValid idx (ps.map fun p =>
                NonAssocGate.mul (F := F) (n := n)
                  (prev.2.getD p.1 0) (prev.2.getD p.2 0)) = true := by
            intro idx ps hps hidx; induction ps generalizing idx with
            | nil => rfl
            | cons q qs ihq =>
                have hq := hps q List.mem_cons_self
                simp only [List.map_cons, nonAssocGatesValid, NonAssocGate.valid]
                rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
                exact ⟨⟨Nat.lt_of_lt_of_le (ih_bd q.1 hq.1) hidx,
                  Nat.lt_of_lt_of_le (ih_bd q.2 hq.2) hidx⟩,
                  ihq (idx + 1) (fun r hr => hps r (List.mem_cons_of_mem _ hr)) (by omega)⟩
          exact hgen _ _ hp_lt (Nat.zero_add _).ge
        have hprev_le_gs2 : prev.1.length ≤ gs₂.length := by
          dsimp only [gs₂]; rw [List.length_append]; exact Nat.le_add_right _ _
        have hterms_bd : ∀ q ∈ varTerms ++ mulTerms, q.2 < gs₂.length := fun q hq => by
          rcases List.mem_append.mp hq with hqv | hqm
          · rcases List.mem_map.mp hqv with ⟨i, _, rfl⟩
            exact Nat.lt_of_lt_of_le i.isLt (ih_n.trans hprev_le_gs2)
          · rcases List.mem_map.mp hqm with ⟨idx, _, rfl⟩
            dsimp only [gs₂, mulGates, mulStart]; rw [List.length_append, List.length_map]
            exact Nat.add_lt_add_left idx.isLt _
        obtain ⟨suf, hsuf⟩ := appendWeightedSum_prefix gs₂ (varTerms ++ mulTerms)
        have hcomb_len := appendWeightedSum_len gs₂ (varTerms ++ mulTerms)
        have hvals_comb : ∀ k, k < gs₂.length →
            (evalNonCommGates [] combined.1).getD k (NonAssocPoly.const 0) =
              (evalNonCommGates [] gs₂).getD k (NonAssocPoly.const 0) := fun k hk_gs2 => by
          rw [hsuf, evalNonCommGates_append, evalNonCommGates_prefix_getD]
          rw [evalNonCommGates_length, List.length_nil, Nat.zero_add]; exact hk_gs2
        refine ⟨by rw [List.length_append, ih_len, List.length_singleton],
          Nat.le_trans ih_n (Nat.le_trans hprev_le_gs2 hcomb_len.1.le),
          nonAssocGatesValid_appendWeightedSum gs₂ (varTerms ++ mulTerms) hgs2_val hterms_bd,
          fun j => ?_, fun i hi => ?_, fun i hi => ?_⟩
        · have hj_lt : j.val < gs₂.length := Nat.lt_of_lt_of_le j.isLt (ih_n.trans hprev_le_gs2)
          rw [hvals_comb j.val hj_lt]
          dsimp only [gs₂]
          rw [evalNonCommGates_append, evalNonCommGates_prefix_getD]
          · exact ih_vget j
          · rw [evalNonCommGates_length, List.length_nil, Nat.zero_add]; exact Nat.lt_of_lt_of_le j.isLt ih_n
        · by_cases him : i < m
          · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [ih_len]; exact him),
              ← List.getD_eq_getElem?_getD]
            exact Nat.lt_trans (ih_bd i him) (Nat.lt_of_le_of_lt hprev_le_gs2 hcomb_len.1)
          · have : i = m := by omega
            subst this
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [ih_len]), ih_len, Nat.sub_self]
            exact hcomb_len.2
        · by_cases him : i < m
          · have hidx : (prev.2 ++ [combined.2]).getD i 0 = prev.2.getD i 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [ih_len]; exact him),
                ← List.getD_eq_getElem?_getD]
            change ((evalNonCommGates [] combined.1).getD ((prev.2 ++ [combined.2]).getD i 0)
              (NonAssocPoly.const 0)).1 = 0 ∧ _
            rw [hidx, hvals_comb _ (Nat.lt_of_lt_of_le (ih_bd i him) hprev_le_gs2)]
            dsimp only [gs₂]
            rw [evalNonCommGates_append, evalNonCommGates_prefix_getD]
            · exact ih_eval i him
            · rw [evalNonCommGates_length, List.length_nil, Nat.zero_add]; exact ih_bd i him
          · have : i = m := by omega
            subst this
            have hidx : (prev.2 ++ [combined.2]).getD i 0 = combined.2 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [ih_len]), ih_len, Nat.sub_self]
              rfl
            change ((evalNonCommGates [] combined.1).getD ((prev.2 ++ [combined.2]).getD i 0)
              (NonAssocPoly.const 0)).1 = 0 ∧ _
            rw [hidx]
            dsimp only [combined]
            rw [appendWeightedSum_evalNonComm gs₂ (varTerms ++ mulTerms) hterms_bd]
            have hvar_val : ∀ j : Fin n,
                (evalNonCommGates [] gs₂).getD j.val (NonAssocPoly.const 0) = NonAssocPoly.var j := fun j => by
              dsimp only [gs₂]
              rw [evalNonCommGates_append, evalNonCommGates_prefix_getD]
              · exact ih_vget j
              · rw [evalNonCommGates_length, List.length_nil, Nat.zero_add]; exact Nat.lt_of_lt_of_le j.isLt ih_n
            have hmul_val : ∀ idx : Fin pairs.length,
                (evalNonCommGates [] gs₂).getD (mulStart + idx.val) (NonAssocPoly.const 0) =
                  NonAssocPoly.mul
                    ((evalNonCommGates [] prev.1).getD
                      (prev.2.getD (pairs[idx.val]'idx.isLt).1 0) (NonAssocPoly.const 0))
                    ((evalNonCommGates [] prev.1).getD
                      (prev.2.getD (pairs[idx.val]'idx.isLt).2 0) (NonAssocPoly.const 0)) := by
              intro idx
              dsimp only [gs₂]
              rw [evalNonCommGates_append]
              have hlen_p : (evalNonCommGates ([] : List (NonAssocPoly F n)) prev.1).length = mulStart := by
                rw [evalNonCommGates_length, List.length_nil, Nat.zero_add]
              let wps := pairs.map fun p => (prev.2.getD p.1 0, prev.2.getD p.2 0)
              have hwps : wps.length = pairs.length := by simp [wps]
              have hmg : mulGates = wps.map fun p => NonAssocGate.mul p.1 p.2 := by
                simp [mulGates, wps, List.map_map]
              rw [hmg]
              have hfin := evalNonCommGates_map_mul (evalNonCommGates [] prev.1) wps
                (fun q hq => by
                  rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
                  have hp' := hp_lt p hp
                  rw [hlen_p]; exact ⟨ih_bd p.1 hp'.1, ih_bd p.2 hp'.2⟩)
                ⟨idx.val, by rw [hwps]; exact idx.isLt⟩
              rw [hlen_p] at hfin; simpa [wps] using hfin
            set mapped := (varTerms ++ mulTerms).map fun q =>
              (q.1, (evalNonCommGates [] gs₂).getD q.2 (NonAssocPoly.const 0))
            have hmap_eq : (varTerms ++ mulTerms).foldr (fun p acc => NonAssocPoly.add
                (NonAssocPoly.smul p.1 ((evalNonCommGates [] gs₂).getD p.2 (NonAssocPoly.const 0)))
                acc) (NonAssocPoly.const 0) = mapped.foldr (fun p acc => NonAssocPoly.add
                (NonAssocPoly.smul p.1 p.2) acc) (NonAssocPoly.const 0) := by
              dsimp only [mapped]
              induction (varTerms ++ mulTerms) with
              | nil => rfl
              | cons q qs ih => rw [List.foldr_cons, List.map_cons, List.foldr_cons, ih]
            rw [hmap_eq]
            have hfold := nonAssocPoly_smul_add_foldr mapped
            have hm_split : mapped =
                (varTerms.map fun q => (q.1, (evalNonCommGates [] gs₂).getD q.2 (NonAssocPoly.const 0))) ++
                (mulTerms.map fun q => (q.1, (evalNonCommGates [] gs₂).getD q.2 (NonAssocPoly.const 0))) := by
              simp [mapped, List.map_append]
            have hc0 : (mapped.map fun p => p.1 * p.2.1).sum = 0 := by
              rw [hm_split, List.map_append, List.sum_append]
              rw [List.sum_eq_zero (fun x hx => by
                  rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
                  rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
                  rcases List.mem_map.mp hq with ⟨j, _, rfl⟩
                  rw [hvar_val j]; simp [NonAssocPoly.var]),
                List.sum_eq_zero (fun x hx => by
                  rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
                  rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
                  rcases List.mem_map.mp hq with ⟨idx, _, rfl⟩
                  rw [hmul_val idx]
                  have hp0 := hp_lt (pairs[idx.val]'idx.isLt) (List.getElem_mem idx.isLt)
                  have h01 := (ih_eval _ hp0.1).1
                  have h02 := (ih_eval _ hp0.2).1
                  dsimp only [NonAssocPoly.mul]; rw [h01, h02]; simp), add_zero]
            refine ⟨hfold.1.trans hc0, fun t => ?_⟩
            rw [hfold.2 t, hm_split, List.map_append, List.sum_append]
            have hvar_sum : ((varTerms.map fun q =>
                (q.1, (evalNonCommGates [] gs₂).getD q.2 (NonAssocPoly.const 0))).map
                fun p => p.1 * p.2.2 t).sum =
                match t with | .leaf x => C.inWeight v x | .node _ _ => 0 := by
              rw [List.map_map]
              have hm : (varTerms.map fun q =>
                  q.1 * ((evalNonCommGates [] gs₂).getD q.2 (NonAssocPoly.const 0)).2 t).sum =
                  ((List.finRange n).map fun j =>
                    C.inWeight v j * (NonAssocPoly.var j).2 t).sum := by
                simp only [varTerms, List.map_map]; apply congrArg List.sum
                apply List.map_congr_left; intro j _
                dsimp only [Function.comp_def]; rw [hvar_val j]
              change (varTerms.map fun q =>
                q.1 * ((evalNonCommGates [] gs₂).getD q.2 (NonAssocPoly.const 0)).2 t).sum = _
              rw [hm, list_sum_finRange]
              cases t with
              | leaf x =>
                  rw [Finset.sum_eq_single x]
                  · simp [NonAssocPoly.var]
                  · intro j _ hj; simp [NonAssocPoly.var, hj.symm]
                  · intro h; exact absurd (Finset.mem_univ _) h
              | node _ _ => exact Finset.sum_eq_zero fun j _ => by simp [NonAssocPoly.var]
            have hmul_sum : ((mulTerms.map fun q =>
                (q.1, (evalNonCommGates [] gs₂).getD q.2 (NonAssocPoly.const 0))).map
                fun p => p.1 * p.2.2 t).sum = match t with
                | .leaf _ => 0
                | .node t₁ t₂ => ∑ u : Fin C.size, ∑ w : Fin C.size,
                    C.mulWeight v u w * C.evalGate u t₁ * C.evalGate w t₂ := by
              rw [List.map_map]
              have hm : (mulTerms.map fun q =>
                  q.1 * ((evalNonCommGates [] gs₂).getD q.2 (NonAssocPoly.const 0)).2 t).sum =
                  ((List.finRange pairs.length).map fun idx =>
                    let p := pairs[idx.val]'idx.isLt
                    have hp0 := hp_lt p (List.getElem_mem idx.isLt)
                    C.mulWeight v ⟨p.1, Nat.lt_trans hp0.1 hk⟩ ⟨p.2, Nat.lt_trans hp0.2 hk⟩ *
                    (NonAssocPoly.mul
                      ((evalNonCommGates [] prev.1).getD (prev.2.getD p.1 0) (NonAssocPoly.const 0))
                      ((evalNonCommGates [] prev.1).getD (prev.2.getD p.2 0) (NonAssocPoly.const 0))).2 t).sum := by
                simp only [mulTerms, List.map_map]; apply congrArg List.sum
                apply List.map_congr_left; intro idx _
                dsimp only [Function.comp_def]; rw [hmul_val idx]
              change (mulTerms.map fun q =>
                q.1 * ((evalNonCommGates [] gs₂).getD q.2 (NonAssocPoly.const 0)).2 t).sum = _
              rw [hm]
              cases t with
              | leaf x =>
                  apply List.sum_eq_zero; intro y hy
                  rcases List.mem_map.mp hy with ⟨idx, _, rfl⟩
                  have hp0 := hp_lt (pairs[idx.val]'idx.isLt) (List.getElem_mem idx.isLt)
                  dsimp only [NonAssocPoly.mul]
                  rw [(ih_eval _ hp0.1).1, (ih_eval _ hp0.2).1]
                  simp [mulNonConst_apply_leaf]
              | node t₁ t₂ =>
                  let g : Nat × Nat → F := fun p =>
                    if h : p.1 < i ∧ p.2 < i then
                      C.mulWeight v ⟨p.1, Nat.lt_trans h.1 hk⟩ ⟨p.2, Nat.lt_trans h.2 hk⟩ *
                      C.evalGate ⟨p.1, Nat.lt_trans h.1 hk⟩ t₁ * C.evalGate ⟨p.2, Nat.lt_trans h.2 hk⟩ t₂
                    else 0
                  have hcongr : ((List.finRange pairs.length).map fun idx =>
                      let p := pairs[idx.val]'idx.isLt
                      have hp0 := hp_lt p (List.getElem_mem idx.isLt)
                      C.mulWeight v ⟨p.1, Nat.lt_trans hp0.1 hk⟩ ⟨p.2, Nat.lt_trans hp0.2 hk⟩ *
                      (NonAssocPoly.mul
                        ((evalNonCommGates [] prev.1).getD (prev.2.getD p.1 0) (NonAssocPoly.const 0))
                        ((evalNonCommGates [] prev.1).getD (prev.2.getD p.2 0) (NonAssocPoly.const 0))).2
                          (.node t₁ t₂)).sum = (pairs.map g).sum := by
                    have hp_map : pairs.map g = (List.finRange pairs.length).map fun idx =>
                        g (pairs[idx.val]'idx.isLt) := by
                      apply List.ext_getElem (by simp); intro r _ _; simp
                    rw [hp_map]; congr 1; apply List.map_congr_left; intro idx _
                    have hp0 := hp_lt (pairs[idx.val]'idx.isLt) (List.getElem_mem idx.isLt)
                    dsimp only [g]; symm; refine dite_eq_left_of_pos hp0 ?_
                    dsimp only [NonAssocPoly.mul]
                    rw [(ih_eval _ hp0.1).1, (ih_eval _ hp0.2).1, zero_smul, zero_smul, zero_add,
                      zero_add, mulNonConst_apply_node, (ih_eval _ hp0.1).2 t₁, (ih_eval _ hp0.2).2 t₂]
                    ring
                  rw [hcongr]
                  have hfmap_aux : ∀ xs ys : List (Fin i),
                      ((xs.flatMap fun u => ys.map fun w => (u.val, w.val)).map g).sum =
                      (xs.map fun u => (ys.map fun w => g (u.val, w.val)).sum).sum := by
                    intro xs ys; induction xs with
                    | nil => simp
                    | cons u us ihu =>
                        rw [List.flatMap_cons, List.map_append, List.sum_append, ihu, List.map_map]; rfl
                  have hfmap : (pairs.map g).sum =
                      ((List.finRange i).map fun u =>
                        ((List.finRange i).map fun w => g (u.val, w.val)).sum).sum :=
                    hfmap_aux (List.finRange i) (List.finRange i)
                  rw [hfmap, list_sum_finRange]
                  have hsum_m : (∑ u : Fin i, ((List.finRange i).map fun w => g (u.val, w.val)).sum) =
                      ∑ u : Fin i, ∑ w : Fin i,
                        C.mulWeight v ⟨u.val, Nat.lt_trans u.isLt hk⟩ ⟨w.val, Nat.lt_trans w.isLt hk⟩ *
                        C.evalGate ⟨u.val, Nat.lt_trans u.isLt hk⟩ t₁ *
                        C.evalGate ⟨w.val, Nat.lt_trans w.isLt hk⟩ t₂ := by
                    refine Finset.sum_congr rfl fun u _ => ?_
                    rw [list_sum_finRange]; refine Finset.sum_congr rfl fun w _ => ?_
                    dsimp only [g]; exact dite_eq_left_of_pos ⟨u.isLt, w.isLt⟩ rfl
                  rw [hsum_m]; symm
                  dsimp only
                  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun u : Fin C.size => u.val < i))
                    (fun u _ hu => Finset.sum_eq_zero fun w _ => by
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hu
                      by_cases hmw : C.mulWeight v u w = 0
                      · rw [hmw, zero_mul, zero_mul]
                      · exfalso; have := (C.acyclic v u w hmw).1; change u.val < i at this; omega)]
                  symm
                  refine Finset.sum_bij (s := (Finset.univ : Finset (Fin i)))
                    (t := Finset.univ.filter fun u : Fin C.size => u.val < i)
                    (fun u _ => ⟨u.val, Nat.lt_trans u.isLt hk⟩)
                    (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isLt⟩)
                    (fun _ _ _ _ h => Fin.ext (congrArg (@Fin.val C.size) h))
                    (fun u hu => ⟨⟨u.val, (Finset.mem_filter.mp hu).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
                    (fun u _ => ?_)
                  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun w : Fin C.size => w.val < i))
                    (fun w _ hw => by
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hw
                      by_cases hmw : C.mulWeight v ⟨u.val, Nat.lt_trans u.isLt hk⟩ w = 0
                      · rw [hmw, zero_mul, zero_mul]
                      · exfalso; have := (C.acyclic v ⟨u.val, Nat.lt_trans u.isLt hk⟩ w hmw).2
                        change w.val < i at this; omega)]
                  refine Finset.sum_bij (s := (Finset.univ : Finset (Fin i)))
                    (t := Finset.univ.filter fun w : Fin C.size => w.val < i)
                    (fun w _ => ⟨w.val, Nat.lt_trans w.isLt hk⟩)
                    (fun w _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.isLt⟩)
                    (fun _ _ _ _ h => Fin.ext (congrArg (@Fin.val C.size) h))
                    (fun w hw => ⟨⟨w.val, (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
                    (fun _ _ => rfl)
            rw [hvar_sum, hmul_sum]
            cases t <;> simp [FLOS20NonAssocHankelRankCore.NonAssocCircuit.evalGate, v]
  obtain ⟨_, _, hbval, _, hbbd, hbeval⟩ := hloop C.size (le_refl _)
  set built := ofFLOS20Circuit.loop C C.size (le_refl _) varInit []
  set outTerms := (List.finRange C.size).map fun v => (C.outWeight v, built.2.getD v.val 0)
  have hout_bd : ∀ q ∈ outTerms, q.2 < built.1.length := fun q hq => by
    rcases List.mem_map.mp hq with ⟨v, _, rfl⟩; exact hbbd v.val v.isLt
  have hfin_len := appendWeightedSum_len built.1 outTerms
  have hwf : (ofFLOS20Circuit C).WellFormed = true := by
    simp only [ofFLOS20Circuit, NonAssocArithCircuit.WellFormed, Bool.and_eq_true]
    exact ⟨nonAssocGatesValid_appendWeightedSum built.1 outTerms hbval hout_bd,
      decide_eq_true hfin_len.2⟩
  have hev := appendWeightedSum_evalNonComm built.1 outTerms hout_bd
  set mappedOut := outTerms.map fun q =>
    (q.1, (evalNonCommGates [] built.1).getD q.2 (NonAssocPoly.const 0))
  have hfold := nonAssocPoly_smul_add_foldr mappedOut
  have hmap_eq : outTerms.foldr (fun p acc => NonAssocPoly.add
      (NonAssocPoly.smul p.1 ((evalNonCommGates [] built.1).getD p.2 (NonAssocPoly.const 0))) acc)
      (NonAssocPoly.const 0) = mappedOut.foldr (fun p acc => NonAssocPoly.add
      (NonAssocPoly.smul p.1 p.2) acc) (NonAssocPoly.const 0) := by
    dsimp only [mappedOut]
    induction outTerms with
    | nil => rfl
    | cons q qs ih => rw [List.foldr_cons, List.map_cons, List.foldr_cons, ih]
  have hc0 : (ofFLOS20Circuit C).evalNonComm.1 = 0 := by
    change ((evalNonCommGates [] (appendWeightedSum built.1 outTerms).1).getD
      (appendWeightedSum built.1 outTerms).2 (NonAssocPoly.const 0)).1 = 0
    rw [hev, hmap_eq, hfold.1]
    exact List.sum_eq_zero fun x hx => by
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      rcases List.mem_map.mp hq with ⟨v, _, rfl⟩
      rw [(hbeval v.val v.isLt).1, mul_zero]
  have heval_nc : ∀ t : LabelTree (Fin n),
      (ofFLOS20Circuit C).evalNonComm.2 t = C.evalOut t := fun t => by
    change ((evalNonCommGates [] (appendWeightedSum built.1 outTerms).1).getD
      (appendWeightedSum built.1 outTerms).2 (NonAssocPoly.const 0)).2 t = C.evalOut t
    rw [hev, hmap_eq, hfold.2 t]
    simp only [mappedOut, outTerms, List.map_map]
    have hcongr : ((List.finRange C.size).map ((fun p : F × NonAssocPoly F n => p.1 * p.2.2 t) ∘
        (fun q => (q.1, (evalNonCommGates [] built.1).getD q.2 (NonAssocPoly.const 0))) ∘
        fun v => (C.outWeight v, built.2.getD v.val 0))).sum =
        ((List.finRange C.size).map fun v => C.outWeight v * C.evalGate v t).sum := by
      congr 1; apply List.map_congr_left; intro v _; dsimp only [Function.comp_def]
      rw [(hbeval v.val v.isLt).2 t]
    rw [hcongr, list_sum_finRange]; rfl
  have hcomm_eq := (ofFLOS20Circuit C).evalComm_eq_projToComm
  have hc_comm : (ofFLOS20Circuit C).evalComm.1 = 0 := by rw [hcomm_eq]; exact hc0
  have heval_comm : ∀ u : CommTree (Fin n),
      (ofFLOS20Circuit C).evalComm.2 u = C.evalCommOut u := fun u => by
    rw [hcomm_eq]
    have hp := projToComm_eq_commProject (ofFLOS20Circuit C).evalNonComm.2 u
    change (projToComm (0, (ofFLOS20Circuit C).evalNonComm.2)).2 u = _ at hp
    have hproj : (projToComm (ofFLOS20Circuit C).evalNonComm).2 u =
        (projToComm (0, (ofFLOS20Circuit C).evalNonComm.2)).2 u := rfl
    rw [hproj, hp]
    unfold FLOS20NonAssocHankelRankCore.NonAssocCircuit.evalCommOut commProject
    exact Finset.sum_congr rfl fun t _ => heval_nc t.1
  exact ⟨hwf, hc0, heval_nc, hc_comm, heval_comm⟩

/-! ## Section 3: Unital Algebras `A_d` / `C_d` and `[MRS25-E1]` Char-2 `GF(8)` Counterexample -/

/-- Underlying `d(d + 1)^2`-dimensional space `A'_d` of `d` matrices of size `(d + 1) × (d + 1)`. -/
abbrev A'Elem (F : Type) (d : Nat) : Type :=
  Fin (d + 1) → Fin (d + 1) → Fin d → F

/-- Bilinear product on `A'_d`: `(x ⋆ y)[i, j, k] = ∑_l x[i, l, k + 1] * y[l, j, k + 1]` for
`k + 1 < d`, and `0` when `k + 1 = d`. -/
def aPrimeMul {F : Type} [Semiring F] {d : Nat} (x y : A'Elem F d) : A'Elem F d :=
  fun i j k =>
    if hk : k.val + 1 < d then
      ∑ l : Fin (d + 1), x i l ⟨k.val + 1, hk⟩ * y l j ⟨k.val + 1, hk⟩
    else 0

/-- Unital `d(d + 1)^2 + 1`-dimensional nonassociative noncommutative algebra `A_d = A'_d × F`. -/
abbrev AElem (F : Type) (d : Nat) : Type :=
  A'Elem F d × F

/-- Multiplicative identity `(0, 1)` of `A_d`. -/
def aOne {F : Type} [Zero F] [One F] {d : Nat} : AElem F d :=
  (0, 1)

/-- Bilinear unit-adjoined multiplication on `A_d`. -/
def aMul {F : Type} [Semiring F] {d : Nat} (x y : AElem F d) : AElem F d :=
  (fun i j k => aPrimeMul x.1 y.1 i j k + x.2 * y.1 i j k + y.2 * x.1 i j k, x.2 * y.2)

/-- Right identity law for `aMul` with `aOne`. -/
theorem aMul_one {F : Type} [Semiring F] {d : Nat} (x : AElem F d) :
    aMul x aOne = x := by
  ext i j k <;> simp [aMul, aPrimeMul, aOne]

/-- Left identity law for `aMul` with `aOne`. -/
theorem one_aMul {F : Type} [Semiring F] {d : Nat} (x : AElem F d) :
    aMul aOne x = x := by
  ext i j k <;> simp [aMul, aPrimeMul, aOne]

-- Basis element `E_{i₀, j₀, k₀}` in `A'Elem F d`.
private def aBasis {F : Type} [Zero F] [One F] {d : Nat}
    (i₀ j₀ : Fin (d + 1)) (k₀ : Fin d) : A'Elem F d :=
  fun i j k => if i = i₀ ∧ j = j₀ ∧ k = k₀ then 1 else 0

/-- Explicit nonassociativity witness for `A'_d` and `A_d` whenever `3 ≤ d` and `(1 : F) ≠ 0`:
`(E_{0,1,2} ⋆ E_{1,2,2}) ⋆ E_{2,3,1} = E_{0,3,0} ≠ 0 = E_{0,1,2} ⋆ (E_{1,2,2} ⋆ E_{2,3,1})`. -/
theorem ad_nonassociative {F : Type} [Semiring F] [Nontrivial F] {d : Nat} (hd : 3 ≤ d) :
    ∃ x y z : AElem F d, aMul (aMul x y) z ≠ aMul x (aMul y z) := by
  let e1 : A'Elem F d := aBasis ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
  let e2 : A'Elem F d := aBasis ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨2, by omega⟩
  let e3 : A'Elem F d := aBasis ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨1, by omega⟩
  refine ⟨(e1, 0), (e2, 0), (e3, 0), fun heq => ?_⟩
  have hcoord := congrFun (congrFun (congrFun (congrArg Prod.fst heq)
    ⟨0, by omega⟩) ⟨3, by omega⟩) ⟨0, by omega⟩
  have h12 : aPrimeMul e1 e2 ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨1, by omega⟩ = 1 := by
    simp only [aPrimeMul, show (1 : Nat) + 1 < d by omega, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨1, by omega⟩]
    · simp [e1, e2, aBasis]
    · intro l _ hl; simp [e1, aBasis, Fin.ext_iff, show l.val ≠ 1 from fun h => hl (Fin.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h12_other : ∀ l : Fin (d + 1), l ≠ ⟨2, by omega⟩ →
      aPrimeMul e1 e2 ⟨0, by omega⟩ l ⟨1, by omega⟩ = 0 := fun l hl => by
    simp only [aPrimeMul, show (1 : Nat) + 1 < d by omega, ↓reduceDIte]
    exact Finset.sum_eq_zero fun _ _ => by
      simp [e2, aBasis, Fin.ext_iff, show l.val ≠ 2 from fun h => hl (Fin.ext h)]
  have h23 : ∀ l : Fin (d + 1), aPrimeMul e2 e3 l ⟨3, by omega⟩ ⟨1, by omega⟩ = 0 := fun l => by
    simp only [aPrimeMul, show (1 : Nat) + 1 < d by omega, ↓reduceDIte]
    exact Finset.sum_eq_zero fun _ _ => by simp [e3, aBasis, Fin.ext_iff]
  have hlhs : aPrimeMul (aPrimeMul e1 e2) e3 ⟨0, by omega⟩ ⟨3, by omega⟩ ⟨0, by omega⟩ = 1 := by
    simp only [aPrimeMul, show (0 : Nat) + 1 < d by omega, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨2, by omega⟩]
    · have h12' : (if h : (0 : Nat) + 1 + 1 < d then
          ∑ l : Fin (d + 1), e1 ⟨0, by omega⟩ l ⟨0 + 1 + 1, h⟩ * e2 l ⟨2, by omega⟩ ⟨0 + 1 + 1, h⟩
          else 0) = 1 := by
        simpa [aPrimeMul] using h12
      rw [h12']; simp [e3, aBasis]
    · intro l _ hl
      have h12o : (if h : (0 : Nat) + 1 + 1 < d then
          ∑ m : Fin (d + 1), e1 ⟨0, by omega⟩ m ⟨0 + 1 + 1, h⟩ * e2 m l ⟨0 + 1 + 1, h⟩
          else 0) = 0 := by
        simpa [aPrimeMul] using h12_other l hl
      rw [h12o, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hrhs : aPrimeMul e1 (aPrimeMul e2 e3) ⟨0, by omega⟩ ⟨3, by omega⟩ ⟨0, by omega⟩ = 0 := by
    simp only [aPrimeMul, show (0 : Nat) + 1 < d by omega, ↓reduceDIte]
    exact Finset.sum_eq_zero fun l _ => by
      have h23' : (if h : (0 : Nat) + 1 + 1 < d then
          ∑ m : Fin (d + 1), e2 l m ⟨0 + 1 + 1, h⟩ * e3 m ⟨3, by omega⟩ ⟨0 + 1 + 1, h⟩
          else 0) = 0 := by
        simpa [aPrimeMul] using h23 l
      rw [h23', mul_zero]
  simp only [aMul, zero_mul, add_zero] at hcoord
  rw [hlhs, hrhs] at hcoord; exact one_ne_zero hcoord

/-- Commutative anticommutator multiplication on `C'_d`: `a ∘' b = (a ⋆ b) + (b ⋆ a)`. -/
def cPrimeMul {F : Type} [Semiring F] {d : Nat} (x y : A'Elem F d) : A'Elem F d :=
  fun i j k => aPrimeMul x y i j k + aPrimeMul y x i j k

/-- Unital `d(d + 1)^2 + 1`-dimensional commutative nonassociative algebra `C_d = C'_d × F`. -/
abbrev CElem (F : Type) (d : Nat) : Type :=
  A'Elem F d × F

/-- Multiplicative identity `(0, 1)` of `C_d`. -/
def cOne {F : Type} [Zero F] [One F] {d : Nat} : CElem F d :=
  (0, 1)

/-- Bilinear unit-adjoined anticommutator multiplication on `C_d`. -/
def cMul {F : Type} [Semiring F] {d : Nat} (x y : CElem F d) : CElem F d :=
  (fun i j k => cPrimeMul x.1 y.1 i j k + x.2 * y.1 i j k + y.2 * x.1 i j k, x.2 * y.2)

/-- Commutativity of `cMul` on `C_d`. -/
theorem cMul_comm {F : Type} [CommSemiring F] {d : Nat} (x y : CElem F d) :
    cMul x y = cMul y x := by
  ext i j k
  · simp only [cMul, cPrimeMul, add_assoc, add_left_comm]
    simp only [add_comm]
  · exact _root_.mul_comm x.2 y.2

/-- Right identity law for `cMul` with `cOne`. -/
theorem cMul_one {F : Type} [Semiring F] {d : Nat} (x : CElem F d) :
    cMul x cOne = x := by
  ext i j k <;> simp [cMul, cPrimeMul, aPrimeMul, cOne]

/-- Left identity law for `cMul` with `cOne`. -/
theorem one_cMul {F : Type} [Semiring F] {d : Nat} (x : CElem F d) :
    cMul cOne x = x := by
  ext i j k <;> simp [cMul, cPrimeMul, aPrimeMul, cOne]

/-- Literal anticommutator `a · b + b · a` directly on `A_d` (`MRS25` `L929`):
without unit-adjoining `C'_d`, `(0, 1) ∘ (0, 1) = (0, 2)` and in characteristic `2` NO
multiplicative identity exists at all (`[MRS25-E1a]`). -/
def literalAnticommutator {F : Type} [Semiring F] {d : Nat} (x y : AElem F d) : AElem F d :=
  let xy := aMul x y; let yx := aMul y x
  (fun i j k => xy.1 i j k + yx.1 i j k, xy.2 + yx.2)

/-- **`[MRS25-E1a]` Literal-Formula Unitality Failure:**
In `literalAnticommutator`, `(0, 1) ∘ (0, 1) = (0, 2)` over every semiring `F`, and whenever
`(2 : F) = 0` (`char(F) = 2`), `literalAnticommutator` has no multiplicative identity at all. -/
theorem literalAnticommutator_not_unital_in_char2 {F : Type} [CommSemiring F] [Nontrivial F]
    {d : Nat} :
    (literalAnticommutator (d := d) aOne aOne).2 = (2 : F) ∧
    ((2 : F) = 0 → ¬ ∃ e : AElem F d, ∀ x : AElem F d, literalAnticommutator e x = x) := by
  refine ⟨by simp [literalAnticommutator, aMul, aOne, one_add_one_eq_two], fun h2 ⟨e, he⟩ => ?_⟩
  have h1 := congrArg Prod.snd (he aOne)
  simp only [literalAnticommutator, aMul, aOne, mul_one] at h1
  have htwo : e.2 + 1 * e.2 = (2 : F) * e.2 := by ring
  rw [htwo, h2, zero_mul] at h1
  exact zero_ne_one h1

/-- **`[MRS25-E1b]` Char-2 Squaring Collapse on Unit-Adjoined `C_d`:**
Whenever `(2 : F) = 0`, `cMul x x = (0, x.2 ^ 2)` for every `x : CElem F d`, annihilating all
non-scalar tree structure. -/
theorem cd_char2_square_collapses {F : Type} [CommSemiring F] (h2 : (2 : F) = 0)
    {d : Nat} (x : CElem F d) :
    cMul x x = (0, x.2 ^ 2) := by
  ext i j k
  · simp only [cMul, cPrimeMul, Pi.zero_apply]
    have hcalc : (aPrimeMul x.1 x.1 i j k + aPrimeMul x.1 x.1 i j k) +
        x.2 * x.1 i j k + x.2 * x.1 i j k =
        (2 : F) * (aPrimeMul x.1 x.1 i j k + x.2 * x.1 i j k) := by ring
    rw [hcalc, h2, zero_mul]
  · simp [cMul, sq]

private noncomputable def evalInCdTree {F : Type} [CommSemiring F] {n d : Nat}
    (b : Fin n → CElem F d) : LabelTree (Fin n) → CElem F d
  | .leaf i => b i
  | .node l r => cMul (evalInCdTree b l) (evalInCdTree b r)

/-- Evaluate a `CommNonAssocPoly F n` inside `C_d` (`CElem F d`) using `cMul` and `cOne`. -/
noncomputable def evalInCd {F : Type} [CommSemiring F] {n d : Nat}
    (f : CommNonAssocPoly F n) (b : Fin n → CElem F d) : CElem F d :=
  let evalCommTree : CommTree (Fin n) → CElem F d :=
    Quotient.lift (evalInCdTree b) fun _ _ h => by
      induction h with
      | leaf _ => rfl
      | node _ _ ihl ihr => simp only [evalInCdTree]; exact congrArg₂ cMul ihl ihr
      | swap _ _ ihl ihr => simp only [evalInCdTree]; exact (congrArg₂ cMul ihl ihr).trans (cMul_comm _ _)
  let nonConstPart : CElem F d :=
    f.2.sum fun u coeff =>
      let val := evalCommTree u
      (fun i j k => coeff * val.1 i j k, coeff * val.2)
  (fun i j k => nonConstPart.1 i j k, f.1 + nonConstPart.2)

/-- Explicit degree-`4` commutative nonassociative test polynomial
`mrs25E1Poly = (x₀ * x₀) * (x₁ * x₁) - (x₀ * x₁) * (x₀ * x₁)`. -/
noncomputable def mrs25E1Poly (F : Type) [CommRing F] : CommNonAssocPoly F 2 :=
  let x₀ := CommNonAssocPoly.var (F := F) (n := 2) 0
  let x₁ := CommNonAssocPoly.var (F := F) (n := 2) 1
  let lhs := CommNonAssocPoly.mul (CommNonAssocPoly.mul x₀ x₀) (CommNonAssocPoly.mul x₁ x₁)
  let rhs := CommNonAssocPoly.mul (CommNonAssocPoly.mul x₀ x₁) (CommNonAssocPoly.mul x₀ x₁)
  (lhs.1 - rhs.1, lhs.2 - rhs.2)

-- Normal-form tree expansion of `mrs25E1Poly K` for any `[CommRing K]`.
private theorem mrs25E1Poly_tree_eq (K : Type) [CommRing K] :
    let u₀₀ : CommTree (Fin 2) := commTreeNode (commTreeLeaf 0) (commTreeLeaf 0)
    let u₁₁ : CommTree (Fin 2) := commTreeNode (commTreeLeaf 1) (commTreeLeaf 1)
    let u₀₁ : CommTree (Fin 2) := commTreeNode (commTreeLeaf 0) (commTreeLeaf 1)
    let t₁ : CommTree (Fin 2) := commTreeNode u₀₀ u₁₁
    let t₂ : CommTree (Fin 2) := commTreeNode u₀₁ u₀₁
    t₁ ≠ t₂ ∧ (mrs25E1Poly K).1 = 0 ∧
    (mrs25E1Poly K).2 = Finsupp.single t₁ 1 - Finsupp.single t₂ 1 := by
  let x₀ := CommNonAssocPoly.var (F := K) (n := 2) 0
  let x₁ := CommNonAssocPoly.var (F := K) (n := 2) 1
  let u₀₀ : CommTree (Fin 2) := commTreeNode (commTreeLeaf 0) (commTreeLeaf 0)
  let u₁₁ : CommTree (Fin 2) := commTreeNode (commTreeLeaf 1) (commTreeLeaf 1)
  let u₀₁ : CommTree (Fin 2) := commTreeNode (commTreeLeaf 0) (commTreeLeaf 1)
  let t₁ : CommTree (Fin 2) := commTreeNode u₀₀ u₁₁
  let t₂ : CommTree (Fin 2) := commTreeNode u₀₁ u₀₁
  have hne01 : commTreeLeaf (0 : Fin 2) ≠ commTreeLeaf 1 := fun h => by
    have := commTreeLeaf_inj h; exact absurd this (by decide)
  have hu_ne : u₀₀ ≠ u₀₁ := fun h => by
    rw [commTreeNode_eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hne01 h2
    · exact hne01 h1
  have hu1_ne : u₁₁ ≠ u₀₁ := fun h => by
    rw [commTreeNode_eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hne01 h1.symm
    · exact hne01 h2.symm
  have ht_ne : t₁ ≠ t₂ := fun h => by
    rw [commTreeNode_eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hu_ne h1
    · exact hu1_ne h2
  have h00 : (CommNonAssocPoly.mul x₀ x₀).2 = Finsupp.single u₀₀ (1 : K) := by
    ext u
    simp only [CommNonAssocPoly.mul, x₀, CommNonAssocPoly.var, zero_smul, add_zero, mulNonConstComm]
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    simp [Finsupp.single_apply, u₀₀, eq_comm]
  have h11 : (CommNonAssocPoly.mul x₁ x₁).2 = Finsupp.single u₁₁ (1 : K) := by
    ext u
    simp only [CommNonAssocPoly.mul, x₁, CommNonAssocPoly.var, zero_smul, add_zero, mulNonConstComm]
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    simp [Finsupp.single_apply, u₁₁, eq_comm]
  have h01 : (CommNonAssocPoly.mul x₀ x₁).2 = Finsupp.single u₀₁ (1 : K) := by
    ext u
    simp only [CommNonAssocPoly.mul, x₀, x₁, CommNonAssocPoly.var, zero_smul, add_zero, mulNonConstComm]
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    simp [Finsupp.single_apply, u₀₁, eq_comm]
  have hL : (CommNonAssocPoly.mul (CommNonAssocPoly.mul x₀ x₀)
      (CommNonAssocPoly.mul x₁ x₁)).2 = Finsupp.single t₁ (1 : K) := by
    have hx00 : CommNonAssocPoly.mul x₀ x₀ = (0, Finsupp.single u₀₀ (1 : K)) :=
      Prod.ext (by simp [CommNonAssocPoly.mul, x₀, CommNonAssocPoly.var]) h00
    have hx11 : CommNonAssocPoly.mul x₁ x₁ = (0, Finsupp.single u₁₁ (1 : K)) :=
      Prod.ext (by simp [CommNonAssocPoly.mul, x₁, CommNonAssocPoly.var]) h11
    rw [hx00, hx11]
    simp only [CommNonAssocPoly.mul, zero_smul, add_zero, zero_add, mulNonConstComm]
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    simp [t₁]
  have hR : (CommNonAssocPoly.mul (CommNonAssocPoly.mul x₀ x₁)
      (CommNonAssocPoly.mul x₀ x₁)).2 = Finsupp.single t₂ (1 : K) := by
    have hx01 : CommNonAssocPoly.mul x₀ x₁ = (0, Finsupp.single u₀₁ (1 : K)) :=
      Prod.ext (by simp [CommNonAssocPoly.mul, x₀, x₁, CommNonAssocPoly.var]) h01
    rw [hx01]
    simp only [CommNonAssocPoly.mul, zero_smul, add_zero, mulNonConstComm]
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    simp [t₂]
  refine ⟨ht_ne, by simp [mrs25E1Poly, CommNonAssocPoly.mul, CommNonAssocPoly.var], ?_⟩
  change ((CommNonAssocPoly.mul (CommNonAssocPoly.mul x₀ x₀) (CommNonAssocPoly.mul x₁ x₁)).2 -
      (CommNonAssocPoly.mul (CommNonAssocPoly.mul x₀ x₁) (CommNonAssocPoly.mul x₀ x₁)).2) = _
  rw [hL, hR]

/-- `mrs25E1Poly F` has total degree `≤ 4` and is nonzero over every nontrivial commutative ring
`F` (including `GF(8)`, `ZMod 2`, `ZMod 5`, and `ℚ`). -/
theorem mrs25E1Poly_nonzero_deg4 (F : Type) [CommRing F] [Nontrivial F] :
    mrs25E1Poly F ≠ (0, 0) ∧ (mrs25E1Poly F).HasDegreeLe 4 := by
  obtain ⟨ht_ne, _, hp⟩ := mrs25E1Poly_tree_eq F
  let u₀₀ : CommTree (Fin 2) := commTreeNode (commTreeLeaf 0) (commTreeLeaf 0)
  let u₁₁ : CommTree (Fin 2) := commTreeNode (commTreeLeaf 1) (commTreeLeaf 1)
  let u₀₁ : CommTree (Fin 2) := commTreeNode (commTreeLeaf 0) (commTreeLeaf 1)
  let t₁ : CommTree (Fin 2) := commTreeNode u₀₀ u₁₁
  let t₂ : CommTree (Fin 2) := commTreeNode u₀₁ u₀₁
  have hne' : t₁ ≠ t₂ := ht_ne
  have hc1 : (mrs25E1Poly F).2 t₁ = 1 := by
    rw [hp]
    change Finsupp.single t₁ (1 : F) t₁ - Finsupp.single t₂ (1 : F) t₁ = 1
    simp [hne'.symm]
  refine ⟨fun heq => one_ne_zero (by
    have h0 : (mrs25E1Poly F).2 t₁ = (0 : CommNonAssocPoly F 2).2 t₁ :=
      congrArg (fun p : CommNonAssocPoly F 2 => p.2 t₁) heq
    rw [hc1] at h0; exact h0), fun u hu => ?_⟩
  rw [hp, Finsupp.mem_support_iff, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply,
    Finsupp.single_apply] at hu
  change (if t₁ = u then (1 : F) else 0) - (if t₂ = u then 1 else 0) ≠ 0 at hu
  by_cases h1 : t₁ = u
  · subst h1; simp [t₁, u₀₀, u₁₁]
  · by_cases h2 : t₂ = u
    · subst h2; simp [t₂, u₀₁]
    · exfalso; apply hu; simp [h1, h2]

/-- **`[MRS25-E1]` Concrete `GF(8)` Counterexample Witness:**
1. Over `F = GaloisField 2 3` (`|GF(8)| = 8 > d = 4`), `mrs25E1Poly` is a nonzero degree-`4`
   polynomial in `F_{Ā,C}[x₀, x₁]` that evaluates identically to `(0, 0)` on **every** pair
   `(b₀, b₁) ∈ (C_4)^2` (refuting the unguarded `|F| > d` claim in `Lemma 1` and `Theorem 2`).
2. Over `ℚ` and `ZMod 5` (where `(2 : F) ≠ 0`), `mrs25E1Poly` evaluates to a nonzero element of
   `C_4` at an explicit basis pair. -/
theorem mrs25_e1_gf8_char2_counterexample :
    (have : Fact (Nat.Prime 2) := ⟨by decide⟩
     let GF8 := GaloisField 2 3
     Nat.card GF8 = 8 ∧ 4 < Nat.card GF8 ∧
     mrs25E1Poly GF8 ≠ (0, 0) ∧ (mrs25E1Poly GF8).HasDegreeLe 4 ∧
     ∀ b : Fin 2 → CElem GF8 4, evalInCd (mrs25E1Poly GF8) b = (0, 0)) ∧
    (∃ bq : Fin 2 → CElem ℚ 4, evalInCd (mrs25E1Poly ℚ) bq ≠ (0, 0)) ∧
    (have : Fact (Nat.Prime 5) := ⟨by decide⟩
     ∃ bp : Fin 2 → CElem (ZMod 5) 4, evalInCd (mrs25E1Poly (ZMod 5)) bp ≠ (0, 0)) := by
  have hp2 : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hcard8 : Nat.card (GaloisField 2 3) = 8 := by
    rw [GaloisField.card (p := 2) (n := 3) (by decide : 3 ≠ 0)]; norm_num
  have hchar2 : (2 : GaloisField 2 3) = 0 := by
    simpa using (CharP.cast_eq_zero_iff (GaloisField 2 3) 2 2).mpr (dvd_refl 2)
  have hgf8_ne := mrs25E1Poly_nonzero_deg4 (GaloisField 2 3)
  have hgf8_vanish : ∀ b : Fin 2 → CElem (GaloisField 2 3) 4,
      evalInCd (mrs25E1Poly (GaloisField 2 3)) b = (0, 0) := by
    intro b
    obtain ⟨ht_ne, hc_eq, hp_eq⟩ := mrs25E1Poly_tree_eq (GaloisField 2 3)
    let u₀₀ : CommTree (Fin 2) := commTreeNode (commTreeLeaf 0) (commTreeLeaf 0)
    let u₁₁ : CommTree (Fin 2) := commTreeNode (commTreeLeaf 1) (commTreeLeaf 1)
    let u₀₁ : CommTree (Fin 2) := commTreeNode (commTreeLeaf 0) (commTreeLeaf 1)
    let t₁ : CommTree (Fin 2) := commTreeNode u₀₀ u₁₁
    let t₂ : CommTree (Fin 2) := commTreeNode u₀₁ u₀₁
    have hval1 : cMul (cMul (b 0) (b 0)) (cMul (b 1) (b 1)) = (0, (b 0).2 ^ 2 * (b 1).2 ^ 2) := by
      rw [cd_char2_square_collapses hchar2 (b 0), cd_char2_square_collapses hchar2 (b 1)]
      ext i j k <;> simp [cMul, cPrimeMul, aPrimeMul]
    have hval2 : cMul (cMul (b 0) (b 1)) (cMul (b 0) (b 1)) = (0, ((b 0).2 * (b 1).2) ^ 2) := by
      rw [cd_char2_square_collapses hchar2 (cMul (b 0) (b 1))]; simp [cMul]
    have hne' : t₁ ≠ t₂ := ht_ne
    have hsupp : (mrs25E1Poly (GaloisField 2 3)).2.support = {t₁, t₂} := by
      rw [hp_eq]; ext u
      simp only [Finsupp.mem_support_iff, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply,
        Finset.mem_insert, Finset.mem_singleton]
      change ¬((if t₁ = u then (1 : GaloisField 2 3) else 0) -
        (if t₂ = u then 1 else 0) = 0) ↔ u = t₁ ∨ u = t₂
      by_cases h1 : t₁ = u
      · subst h1; simp [hne'.symm]
      · by_cases h2 : t₂ = u
        · subst h2; simp [h1]
        · exact iff_of_false (by simp [h1, h2]) (by rintro (rfl | rfl) <;> contradiction)
    dsimp only [evalInCd]
    rw [hc_eq]
    simp only [Finsupp.sum]
    rw [hsupp, Finset.sum_pair ht_ne, hp_eq]
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply, ht_ne, ht_ne.symm,
      ↓reduceIte, sub_zero, zero_sub, one_mul, neg_one_mul]
    have hev1 : evalInCdTree b (.node (.node (.leaf 0) (.leaf 0))
        (.node (.leaf 1) (.leaf 1))) = (0, (b 0).2 ^ 2 * (b 1).2 ^ 2) := hval1
    have hev2 : evalInCdTree b (.node (.node (.leaf 0) (.leaf 1))
        (.node (.leaf 0) (.leaf 1))) = (0, ((b 0).2 * (b 1).2) ^ 2) := hval2
    ext i j k
    · change (evalInCdTree b _).1 i j k + -(evalInCdTree b _).1 i j k = 0
      rw [hev1, hev2]; simp
    · change 0 + ((evalInCdTree b _).2 + -(evalInCdTree b _).2) = 0
      rw [zero_add, hev1, hev2]; ring
  have eval_witness : ∀ (K : Type) [Field K], (2 : K) ≠ 0 →
      ∃ bk : Fin 2 → CElem K 4, evalInCd (mrs25E1Poly K) bk ≠ (0, 0) := by
    intro K _ h2k
    let w0 : A'Elem K 4 := fun i j k =>
      if (i.val = 0 ∧ j.val = 1 ∧ k.val = 2) ∨ (i.val = 1 ∧ j.val = 2 ∧ k.val = 2) then 1 else 0
    let w1 : A'Elem K 4 := fun i j k =>
      if (i.val = 2 ∧ j.val = 3 ∧ k.val = 2) ∨ (i.val = 3 ∧ j.val = 4 ∧ k.val = 2) then 1 else 0
    refine ⟨fun idx => if idx = 0 then (w0, 0) else (w1, 0), fun heq => ?_⟩
    obtain ⟨ht_ne, hc_eq, hp_eq⟩ := mrs25E1Poly_tree_eq K
    let u₀₀ : CommTree (Fin 2) := commTreeNode (commTreeLeaf 0) (commTreeLeaf 0)
    let u₁₁ : CommTree (Fin 2) := commTreeNode (commTreeLeaf 1) (commTreeLeaf 1)
    let u₀₁ : CommTree (Fin 2) := commTreeNode (commTreeLeaf 0) (commTreeLeaf 1)
    let t₁ : CommTree (Fin 2) := commTreeNode u₀₀ u₁₁
    let t₂ : CommTree (Fin 2) := commTreeNode u₀₁ u₀₁
    have hite_mul : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
        (if P then (1 : K) else 0) * (if Q then (1 : K) else 0) = if P ∧ Q then 1 else 0 := by
      intro P Q _ _; by_cases hp : P
      · simp only [hp, ↓reduceIte, one_mul, true_and]
      · simp only [hp, ↓reduceIte, zero_mul, false_and]
    have hw00 : ∀ i j : Fin 5,
        cPrimeMul w0 w0 i j ⟨1, by decide⟩ = if i.val = 0 ∧ j.val = 2 then (2 : K) else 0 := by
      intro i j; simp only [cPrimeMul, aPrimeMul, show (1 : Nat) + 1 < 4 by decide, ↓reduceDIte]
      have hs : (∑ l : Fin 5, w0 i l ⟨2, by decide⟩ * w0 l j ⟨2, by decide⟩) =
          if i.val = 0 ∧ j.val = 2 then (1 : K) else 0 := by
        rw [Fin.sum_univ_five]
        have h0 : w0 i 0 ⟨2, by decide⟩ = 0 := by simp [w0]
        have h2 : w0 2 j ⟨2, by decide⟩ = 0 := by simp [w0]
        have h3 : w0 i 3 ⟨2, by decide⟩ = 0 := by simp [w0]
        have h4 : w0 i 4 ⟨2, by decide⟩ = 0 := by simp [w0]
        rw [h0, zero_mul, h2, mul_zero, h3, zero_mul, h4, zero_mul]
        rw [zero_add, add_zero, add_zero, add_zero]
        have hL : w0 i 1 ⟨2, by decide⟩ = if i.val = 0 then (1 : K) else 0 := by
          by_cases hi : i = 0 <;> simp [w0, hi]
        have hR : w0 1 j ⟨2, by decide⟩ = if j.val = 2 then (1 : K) else 0 := by
          by_cases hj : j.val = 2 <;> simp [w0, hj]
        rw [hL, hR, hite_mul]
      rw [hs]; split_ifs <;> ring
    have hw11 : ∀ i j : Fin 5,
        cPrimeMul w1 w1 i j ⟨1, by decide⟩ = if i.val = 2 ∧ j.val = 4 then (2 : K) else 0 := by
      intro i j; simp only [cPrimeMul, aPrimeMul, show (1 : Nat) + 1 < 4 by decide, ↓reduceDIte]
      have hs : (∑ l : Fin 5, w1 i l ⟨2, by decide⟩ * w1 l j ⟨2, by decide⟩) =
          if i.val = 2 ∧ j.val = 4 then (1 : K) else 0 := by
        rw [Fin.sum_univ_five]
        have h0 : w1 i 0 ⟨2, by decide⟩ = 0 := by simp [w1]
        have h1 : w1 i 1 ⟨2, by decide⟩ = 0 := by simp [w1]
        have h2 : w1 i 2 ⟨2, by decide⟩ = 0 := by simp [w1]
        have h4 : w1 4 j ⟨2, by decide⟩ = 0 := by simp [w1]
        rw [h0, zero_mul, h1, zero_mul, h2, zero_mul, h4, mul_zero]
        rw [zero_add, zero_add, zero_add, add_zero]
        have hL : w1 i 3 ⟨2, by decide⟩ = if i.val = 2 then (1 : K) else 0 := by
          by_cases hi : i.val = 2 <;> simp [w1, hi]
        have hR : w1 3 j ⟨2, by decide⟩ = if j.val = 4 then (1 : K) else 0 := by
          by_cases hj : j.val = 4 <;> simp [w1, hj]
        rw [hL, hR, hite_mul]
      rw [hs]; split_ifs <;> ring
    have hw01_12 : ∀ i j : Fin 5,
        cPrimeMul w0 w1 i j ⟨1, by decide⟩ = if i.val = 1 ∧ j.val = 3 then (1 : K) else 0 := by
      intro i j; simp only [cPrimeMul, aPrimeMul, show (1 : Nat) + 1 < 4 by decide, ↓reduceDIte]
      have hs01 : (∑ l : Fin 5, w0 i l ⟨2, by decide⟩ * w1 l j ⟨2, by decide⟩) =
          if i.val = 1 ∧ j.val = 3 then (1 : K) else 0 := by
        rw [Fin.sum_univ_five]
        have h0 : w0 i 0 ⟨2, by decide⟩ = 0 := by simp [w0]
        have h1 : w1 1 j ⟨2, by decide⟩ = 0 := by simp [w1]
        have h3 : w0 i 3 ⟨2, by decide⟩ = 0 := by simp [w0]
        have h4 : w0 i 4 ⟨2, by decide⟩ = 0 := by simp [w0]
        rw [h0, zero_mul, h1, mul_zero, h3, zero_mul, h4, zero_mul]
        rw [zero_add, zero_add, add_zero, add_zero]
        have hL : w0 i 2 ⟨2, by decide⟩ = if i.val = 1 then (1 : K) else 0 := by
          by_cases hi : i.val = 1 <;> simp [w0, hi]
        have hR : w1 2 j ⟨2, by decide⟩ = if j.val = 3 then (1 : K) else 0 := by
          by_cases hj : j.val = 3 <;> simp [w1, hj]
        rw [hL, hR, hite_mul]
      have hs10 : (∑ l : Fin 5, w1 i l ⟨2, by decide⟩ * w0 l j ⟨2, by decide⟩) = 0 := by
        rw [Fin.sum_univ_five]
        have h0 : w1 i 0 ⟨2, by decide⟩ = 0 := by simp [w1]
        have h1 : w1 i 1 ⟨2, by decide⟩ = 0 := by simp [w1]
        have h2 : w1 i 2 ⟨2, by decide⟩ = 0 := by simp [w1]
        have h3 : w0 3 j ⟨2, by decide⟩ = 0 := by simp [w0]
        have h4 : w0 4 j ⟨2, by decide⟩ = 0 := by simp [w0]
        rw [h0, zero_mul, h1, zero_mul, h2, zero_mul, h3, mul_zero, h4, mul_zero]; ring
      rw [hs01, hs10, add_zero]
    have h00 : cMul (w0, (0 : K)) (w0, 0) = (cPrimeMul w0 w0, 0) := by
      ext i j k <;> simp [cMul]
    have h11 : cMul (w1, (0 : K)) (w1, 0) = (cPrimeMul w1 w1, 0) := by
      ext i j k <;> simp [cMul]
    have h01 : cMul (w0, (0 : K)) (w1, 0) = (cPrimeMul w0 w1, 0) := by
      ext i j k <;> simp [cMul]
    let bk : Fin 2 → CElem K 4 := fun idx => if idx = 0 then (w0, 0) else (w1, 0)
    have hval1_entry : (evalInCdTree bk
        (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 1) (.leaf 1)))).1
          ⟨0, by decide⟩ ⟨4, by decide⟩ ⟨0, by decide⟩ = (4 : K) := by
      have hmid : aPrimeMul (cPrimeMul w0 w0) (cPrimeMul w1 w1) ⟨0, by decide⟩ ⟨4, by decide⟩ ⟨0, by decide⟩ = 4 := by
        simp only [aPrimeMul, show (0 : Nat) + 1 < 4 by decide, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨2, by decide⟩]
        · rw [hw00, hw11]; norm_num
        · intro l _ hl; rw [hw00, hw11]; simp [show l.val ≠ 2 from fun h => hl (Fin.ext h)]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hmid2 : aPrimeMul (cPrimeMul w1 w1) (cPrimeMul w0 w0) ⟨0, by decide⟩ ⟨4, by decide⟩ ⟨0, by decide⟩ = 0 := by
        simp only [aPrimeMul, show (0 : Nat) + 1 < 4 by decide, ↓reduceDIte]
        exact Finset.sum_eq_zero fun l _ => by rw [hw11]; simp
      change (cMul (cMul (w0, (0 : K)) (w0, 0)) (cMul (w1, (0 : K)) (w1, 0))).1
        ⟨0, by decide⟩ ⟨4, by decide⟩ ⟨0, by decide⟩ = 4
      rw [h00, h11]; dsimp only [cMul, cPrimeMul]; rw [hmid, hmid2]; ring
    have hval2_entry : (evalInCdTree bk
        (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 0) (.leaf 1)))).1
          ⟨0, by decide⟩ ⟨4, by decide⟩ ⟨0, by decide⟩ = 0 := by
      change (cMul (cMul (w0, (0 : K)) (w1, 0)) (cMul (w0, (0 : K)) (w1, 0))).1
        ⟨0, by decide⟩ ⟨4, by decide⟩ ⟨0, by decide⟩ = 0
      rw [h01]
      have hz : aPrimeMul (cPrimeMul w0 w1) (cPrimeMul w0 w1)
          ⟨0, by decide⟩ ⟨4, by decide⟩ ⟨0, by decide⟩ = 0 := by
        simp only [aPrimeMul, show (0 : Nat) + 1 < 4 by decide, ↓reduceDIte]
        exact Finset.sum_eq_zero fun l _ => by rw [hw01_12]; simp
      dsimp only [cMul]
      change aPrimeMul (cPrimeMul w0 w1) (cPrimeMul w0 w1) ⟨0, by decide⟩ ⟨4, by decide⟩ ⟨0, by decide⟩ +
        aPrimeMul (cPrimeMul w0 w1) (cPrimeMul w0 w1) ⟨0, by decide⟩ ⟨4, by decide⟩ ⟨0, by decide⟩ +
        (0 : K) * cPrimeMul w0 w1 ⟨0, by decide⟩ ⟨4, by decide⟩ ⟨0, by decide⟩ +
        (0 : K) * cPrimeMul w0 w1 ⟨0, by decide⟩ ⟨4, by decide⟩ ⟨0, by decide⟩ = 0
      rw [hz]; simp
    have hsupp : (mrs25E1Poly K).2.support = {t₁, t₂} := by
      rw [hp_eq]; ext u
      simp only [Finsupp.mem_support_iff, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply,
        Finset.mem_insert, Finset.mem_singleton]
      have hne' : t₁ ≠ t₂ := ht_ne
      change ¬((if t₁ = u then (1 : K) else 0) - (if t₂ = u then 1 else 0) = 0) ↔
        u = t₁ ∨ u = t₂
      by_cases h1 : t₁ = u
      · subst h1; simp [hne'.symm]
      · by_cases h2 : t₂ = u
        · subst h2; simp [h1]
        · exact iff_of_false (by simp [h1, h2])
            (fun h => h.elim (fun he => h1 he.symm) (fun he => h2 he.symm))
    have hq1 : ∀ h, Quotient.lift (evalInCdTree bk) h t₁ =
        evalInCdTree bk (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 1) (.leaf 1))) := fun _ => rfl
    have hq2 : ∀ h, Quotient.lift (evalInCdTree bk) h t₂ =
        evalInCdTree bk (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 0) (.leaf 1))) := fun _ => rfl
    have hcoord := congrFun (congrFun (congrFun (congrArg Prod.fst heq)
      ⟨0, by decide⟩) ⟨4, by decide⟩) ⟨0, by decide⟩
    unfold evalInCd at hcoord
    simp only [Finsupp.sum] at hcoord
    rw [hsupp, Finset.sum_pair ht_ne, hp_eq] at hcoord
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply, ht_ne, ht_ne.symm,
      ↓reduceIte, sub_zero, zero_sub, one_mul, neg_one_mul] at hcoord
    rw [hq1, hq2, Prod.fst_add] at hcoord
    simp only [Pi.add_apply, Pi.zero_apply] at hcoord
    rw [hval1_entry, hval2_entry, neg_zero, add_zero] at hcoord
    rw [show (4 : K) = (2 : K) * (2 : K) by ring] at hcoord
    exact h2k ((mul_eq_zero.mp hcoord).elim id id)
  refine ⟨⟨hcard8, by omega, hgf8_ne.1, hgf8_ne.2, hgf8_vanish⟩,
    eval_witness ℚ (by norm_num),
    eval_witness (ZMod 5) (fun h => by
      have hd5 : ((2 : Nat) : ZMod 5) = 0 := h
      rw [ZMod.natCast_eq_zero_iff] at hd5
      exact absurd hd5 (by decide))⟩

/-! ## Section 4: Claims 11 & 13, Lemmas 10 & 1, & Randomized Black-Box PIT (`Theorems 12 & 2`) -/

/-- Index flattening `(i, j, k) : Fin n × Fin d × Fin d` into `Fin (n * d * d)`. -/
def zVarIdx {n d : Nat} (i : Fin n) (j k : Fin d) : Fin (n * d * d) :=
  ⟨i.val * (d * d) + j.val * d + k.val, by
    have hi := i.isLt; have hj := j.isLt; have hk := k.isLt
    calc i.val * (d * d) + j.val * d + k.val
        < i.val * (d * d) + j.val * d + d := by omega
      _ = i.val * (d * d) + (j.val + 1) * d := by ring
      _ ≤ i.val * (d * d) + d * d :=
          Nat.add_le_add_left (Nat.mul_le_mul_right d (Nat.succ_le_of_lt hj)) _
      _ = (i.val + 1) * (d * d) := by ring
      _ ≤ n * (d * d) := Nat.mul_le_mul_right (d * d) (Nat.succ_le_of_lt hi)
      _ = n * d * d := by ring⟩

/-- `zVarIdx` is injective in `(i, j, k)`. -/
theorem zVarIdx_injective {n d : Nat} {i₁ i₂ : Fin n} {j₁ j₂ k₁ k₂ : Fin d}
    (h : zVarIdx i₁ j₁ k₁ = zVarIdx i₂ j₂ k₂) : i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂ := by
  have hv := congrArg Fin.val h; dsimp only [zVarIdx] at hv
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) k₁.isLt
  have hk : k₁ = k₂ := Fin.ext (by
    have hmod := congrArg (· % d) hv
    rw [show i₁.val * (d * d) + j₁.val * d + k₁.val = k₁.val + d * (i₁.val * d + j₁.val) by ring,
      show i₂.val * (d * d) + j₂.val * d + k₂.val = k₂.val + d * (i₂.val * d + j₂.val) by ring,
      Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt k₁.isLt, Nat.mod_eq_of_lt k₂.isLt] at hmod
    exact hmod)
  subst hk
  have hv2 : i₁.val * d + j₁.val = i₂.val * d + j₂.val := by
    have : i₁.val * (d * d) + j₁.val * d = (i₁.val * d + j₁.val) * d := by ring
    have : i₂.val * (d * d) + j₂.val * d = (i₂.val * d + j₂.val) * d := by ring
    nlinarith
  have hj : j₁ = j₂ := Fin.ext (by
    have hmod := congrArg (· % d) hv2
    rw [Nat.mul_comm i₁.val d, Nat.mul_comm i₂.val d, Nat.mul_add_mod, Nat.mul_add_mod,
      Nat.mod_eq_of_lt j₁.isLt, Nat.mod_eq_of_lt j₂.isLt] at hmod
    exact hmod)
  subst hj
  exact ⟨Fin.ext (by nlinarith), rfl, rfl⟩

/-- Formal symbolic basis matrix `Z_i ∈ A'_d(F[Z])` mapping `(j, j + 1, k)` to `z_{i, j, k}`. -/
noncomputable def zBasisMatrix (F : Type) [CommSemiring F] (n d : Nat) (i : Fin n) :
    A'Elem (MvPolynomial (Fin (n * d * d)) F) d :=
  fun r c k =>
    if h : r.val < d ∧ c.val = r.val + 1 then MvPolynomial.X (zVarIdx i ⟨r.val, h.1⟩ k) else 0

/-- Evaluation map `Φ_A : LabelTree (Fin n) → A'_d(F[Z])` sending `x_i ↦ Z_i`. -/
noncomputable def phiNonCommTree (F : Type) [CommSemiring F] (n d : Nat) :
    LabelTree (Fin n) → A'Elem (MvPolynomial (Fin (n * d * d)) F) d
  | .leaf i => zBasisMatrix F n d i
  | .node l r => aPrimeMul (phiNonCommTree F n d l) (phiNonCommTree F n d r)

/-- Canonical `Z`-monomial `∏_{t=0}^{d'-1} z_{σ_m(t), k₁ + t, k₂ + l_t^m - 1}` for `Claim 11`. -/
noncomputable def zMonomShift (F : Type) [CommSemiring F] {n d : Nat}
    (m : LabelTree (Fin n)) (k₁ k₂ : Nat)
    (hk₁ : k₁ + m.deg ≤ d) (hk₂ : k₂ + treeDepth m ≤ d) :
    MvPolynomial (Fin (n * d * d)) F :=
  ∏ t : Fin m.deg,
    MvPolynomial.X (zVarIdx (treeVarAt m t)
      ⟨k₁ + t.val, by omega⟩
      ⟨k₂ + treeLevelAt m t - 1, by have hb := treeLevelAt_bounds m t; omega⟩)

/-- **MRS25 Claim 11 (`claim11_phiNonComm_entry`):**
For any `m : LabelTree (Fin n)`, `phiNonCommTree F n d m r c k` equals `zMonomShift` when
`c = r + m.deg` and `k + treeDepth m ≤ d`, and `0` at every other coordinate. -/
theorem claim11_phiNonComm_entry (F : Type) [CommSemiring F] {n d : Nat} :
    ∀ (m : LabelTree (Fin n)) (r c : Fin (d + 1)) (k : Fin d),
      phiNonCommTree F n d m r c k =
        if h : c.val = r.val + m.deg ∧ k.val + treeDepth m ≤ d then
          zMonomShift F m r.val k.val (by omega) h.2
        else 0
  | .leaf i, r, c, k => by
      have hkd : k.val + 1 ≤ d := k.isLt
      dsimp only [phiNonCommTree, zBasisMatrix]
      split_ifs with h1 h2 h2
      · unfold zMonomShift
        have hdeg1 : (LabelTree.leaf i).deg = 1 := rfl
        have hprod1 : (∏ t : Fin (LabelTree.leaf i).deg,
            MvPolynomial.X (zVarIdx (treeVarAt (.leaf i) t) ⟨r.val + t.val, by omega⟩
              ⟨k.val + treeLevelAt (.leaf i) t - 1,
                by have := treeLevelAt_bounds (.leaf i) t; omega⟩) :
            MvPolynomial (Fin (n * d * d)) F) =
            MvPolynomial.X (zVarIdx (treeVarAt (.leaf i) ⟨0, by simp [hdeg1]⟩)
              ⟨r.val + 0, by omega⟩
              ⟨k.val + treeLevelAt (.leaf i) ⟨0, by simp [hdeg1]⟩ - 1, by
                have := treeLevelAt_bounds (.leaf i) ⟨0, by simp [hdeg1]⟩; omega⟩) := by
          exact Fin.prod_univ_one _
        rw [hprod1]
        exact congrArg MvPolynomial.X (congrArg₂ (fun i' k' => zVarIdx i' ⟨r.val, h1.1⟩ k')
          (by simp [treeVarAt, LabelTree.yield]) (Fin.ext (by simp [treeLevelAt, treeLevels])))
      · exact absurd ⟨h1.2, hkd⟩ h2
      · exfalso
        have hclt := c.isLt
        have h21 : c.val = r.val + 1 := h2.1
        have h22 : k.val + 1 ≤ d := h2.2
        exact h1 ⟨by omega, h21⟩
      · rfl
  | .node l r, i₁, i₂, k => by
      simp only [phiNonCommTree, aPrimeMul]
      by_cases hk : k.val + 1 < d
      · simp only [hk, ↓reduceDIte]
        have ihl := fun a b => claim11_phiNonComm_entry F l a b ⟨k.val + 1, hk⟩
        have ihr := fun a b => claim11_phiNonComm_entry F r a b ⟨k.val + 1, hk⟩
        by_cases hcond : i₂.val = i₁.val + (l.deg + r.deg) ∧
            k.val + (1 + max (treeDepth l) (treeDepth r)) ≤ d
        · split_ifs with hcond'
          · let mid : Fin (d + 1) := ⟨i₁.val + l.deg, by omega⟩
            rw [Finset.sum_eq_single mid]
            · rw [ihl i₁ mid, ihr mid i₂]
              have hL : mid.val = i₁.val + l.deg ∧ (k.val + 1) + treeDepth l ≤ d := by
                dsimp only [mid]; omega
              have hR : i₂.val = mid.val + r.deg ∧ (k.val + 1) + treeDepth r ≤ d := by
                dsimp only [mid]; omega
              simp only [hL, hR]; unfold zMonomShift
              let e : Fin l.deg ⊕ Fin r.deg ≃ Fin (LabelTree.node l r).deg :=
                finSumFinEquiv.trans (Fin.castOrderIso rfl).toEquiv
              rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
              congr 1
              · refine Finset.prod_congr rfl fun t _ => ?_; congr 1
                have hev : (e (Sum.inl t)).val = t.val := rfl
                have hidx : (⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right _ _)⟩ :
                    Fin (LabelTree.node l r).deg) = e (Sum.inl t) := Fin.ext hev.symm
                congr 1
                · rw [← hidx, treeVarAt_node_left]
                · exact Fin.ext (by
                    have hb := treeLevelAt_bounds l t
                    have hlv : treeLevelAt (l.node r) (e (Sum.inl t)) = treeLevelAt l t + 1 := by
                      rw [← hidx, treeLevelAt_node_left]
                    change (k.val + 1) + treeLevelAt l t - 1 =
                      k.val + treeLevelAt (l.node r) (e (Sum.inl t)) - 1
                    rw [hlv]; omega)
              · refine Finset.prod_congr rfl fun u _ => ?_; congr 1
                have hev : (e (Sum.inr u)).val = l.deg + u.val := rfl
                have hidx : (⟨l.deg + u.val, Nat.add_lt_add_left u.isLt l.deg⟩ :
                    Fin (LabelTree.node l r).deg) = e (Sum.inr u) := Fin.ext hev.symm
                congr 1
                · rw [← hidx, treeVarAt_node_right]
                · exact Fin.ext (by
                    change mid.val + u.val = i₁.val + (e (Sum.inr u)).val
                    dsimp only [mid]; rw [hev]; omega)
                · exact Fin.ext (by
                    have hb := treeLevelAt_bounds r u
                    have hlv : treeLevelAt (l.node r) (e (Sum.inr u)) = treeLevelAt r u + 1 := by
                      rw [← hidx, treeLevelAt_node_right]
                    dsimp only; rw [hlv]; omega)
            · intro j _ hj; rw [ihl i₁ j, ihr j i₂]
              simp [show j.val ≠ i₁.val + l.deg from fun h => hj (Fin.ext h)]
            · intro h; exact absurd (Finset.mem_univ _) h
          · exfalso; exact absurd hcond hcond'
        · split_ifs with hcond'
          · exfalso; exact absurd hcond' hcond
          · refine Finset.sum_eq_zero fun j _ => ?_
            rw [ihl i₁ j, ihr j i₂]
            split_ifs with hL hR
            · exfalso; apply hcond
              dsimp only at hL hR
              have hl1 := Nat.le_max_left (treeDepth l) (treeDepth r)
              have hr1 := Nat.le_max_right (treeDepth l) (treeDepth r)
              exact ⟨by omega, by omega⟩
            · simp
            · simp
            · simp
      · have hnot : ¬(i₂.val = i₁.val + (LabelTree.node l r).deg ∧
            k.val + treeDepth (.node l r) ≤ d) := by
          have := one_le_treeDepth l; have := one_le_treeDepth r; simp only [treeDepth]; omega
        simp only [hk, hnot, ↓reduceDIte]

/-- Exponent vector (`Fin (n * d * d) →₀ ℕ`) of `zMonomShift F m 0 0`. -/
noncomputable def zMonomExp {n d : Nat} (m : LabelTree (Fin n)) (hdeg : m.deg ≤ d) :
    Fin (n * d * d) →₀ ℕ :=
  ∑ t : Fin m.deg,
    Finsupp.single (zVarIdx (treeVarAt m t)
      ⟨t.val, Nat.lt_of_lt_of_le t.isLt hdeg⟩
      ⟨treeLevelAt m t - 1, by
        have hb := treeLevelAt_bounds m t; have hdp := treeDepth_le_deg m; omega⟩) 1

/-- `zMonomShift F m 0 0` equals `MvPolynomial.monomial (zMonomExp m hdeg) 1`. -/
theorem zMonomShift_zero_eq_monomial (F : Type) [CommSemiring F] {n d : Nat}
    (m : LabelTree (Fin n)) (hdeg : m.deg ≤ d) :
    zMonomShift F m 0 0 (by simpa using hdeg)
      (by simpa using le_trans (treeDepth_le_deg m) hdeg) =
      MvPolynomial.monomial (zMonomExp m hdeg) (1 : F) := by
  unfold zMonomShift zMonomExp
  simp only [Nat.zero_add, MvPolynomial.X, MvPolynomial.monomial_sum_one]

/-- Distinct trees `m₁, m₂` of degree `≤ d` produce distinct exponent vectors `zMonomExp`. -/
theorem zMonomExp_injective {n d : Nat} {m₁ m₂ : LabelTree (Fin n)}
    (hd₁ : m₁.deg ≤ d) (hd₂ : m₂.deg ≤ d)
    (heq : zMonomExp m₁ hd₁ = zMonomExp m₂ hd₂) : m₁ = m₂ := by
  have hsum : ∀ (m : LabelTree (Fin n)) (hm : m.deg ≤ d) (u : Fin m.deg),
      zMonomExp m hm (zVarIdx (treeVarAt m u) ⟨u.val, Nat.lt_of_lt_of_le u.isLt hm⟩
        ⟨treeLevelAt m u - 1, by
          have hb := treeLevelAt_bounds m u; have hdp := treeDepth_le_deg m; omega⟩) = 1 := by
    intro m hm u; unfold zMonomExp
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
    rw [Finset.sum_eq_single u]
    · simp
    · intro t _ htu; split_ifs with h
      · have hval : t.val = u.val := by simpa using congrArg Fin.val (zVarIdx_injective h).2.1
        exact absurd (Fin.ext hval) htu
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsupp : ∀ (m : LabelTree (Fin n)) (hm : m.deg ≤ d),
      (zMonomExp m hm).sum (fun _ v => v) = m.deg := fun m hm => by
    unfold zMonomExp
    have hlin : ∀ (s : Finset (Fin m.deg)) (g : Fin m.deg → Fin (n * d * d) →₀ ℕ),
        (∑ t ∈ s, g t).sum (fun _ v => v) = ∑ t ∈ s, (g t).sum (fun _ v => v) := by
      classical
      intro s g; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha,
            Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), ih]
    rw [hlin]; simp
  have hdeg_eq : m₁.deg = m₂.deg := by
    have := congrArg (fun f : Fin (n * d * d) →₀ ℕ => f.sum fun _ v => v) heq
    rwa [hsupp m₁ hd₁, hsupp m₂ hd₂] at this
  have hmem_at : ∀ u : Fin m₁.deg,
      ∃ t : Fin m₂.deg,
        zVarIdx (treeVarAt m₁ u) ⟨u.val, Nat.lt_of_lt_of_le u.isLt hd₁⟩
          ⟨treeLevelAt m₁ u - 1, by
            have hb := treeLevelAt_bounds m₁ u; have hdp := treeDepth_le_deg m₁; omega⟩ =
        zVarIdx (treeVarAt m₂ t) ⟨t.val, Nat.lt_of_lt_of_le t.isLt hd₂⟩
          ⟨treeLevelAt m₂ t - 1, by
            have hb := treeLevelAt_bounds m₂ t; have hdp := treeDepth_le_deg m₂; omega⟩ := by
    intro u
    let idx := zVarIdx (treeVarAt m₁ u) ⟨u.val, Nat.lt_of_lt_of_le u.isLt hd₁⟩
      ⟨treeLevelAt m₁ u - 1, by
        have hb := treeLevelAt_bounds m₁ u; have hdp := treeDepth_le_deg m₁; omega⟩
    have h1 := congrArg (fun f : Fin (n * d * d) →₀ ℕ => f idx) heq
    rw [hsum m₁ hd₁ u] at h1
    by_contra hnone; push Not at hnone
    have hz : zMonomExp m₂ hd₂ idx = 0 := by
      unfold zMonomExp; simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
      exact Finset.sum_eq_zero fun t _ => by
        split_ifs with h
        · exact absurd h.symm (hnone t)
        · rfl
    rw [hz] at h1; omega
  have hy : m₁.yield = m₂.yield := by
    apply List.ext_getElem (by simp [LabelTree.yield_length, hdeg_eq])
    intro i hi1 _; rw [LabelTree.yield_length] at hi1
    obtain ⟨t, ht⟩ := hmem_at ⟨i, hi1⟩
    have hinj := zVarIdx_injective ht
    have hidx : i = t.val := congrArg Fin.val hinj.2.1
    subst hidx; exact hinj.1
  have hl : treeLevels m₁ = treeLevels m₂ := by
    apply List.ext_getElem (by simp [treeLevels_length, hdeg_eq])
    intro i hi1 _; rw [treeLevels_length] at hi1
    obtain ⟨t, ht⟩ := hmem_at ⟨i, hi1⟩
    have hinj := zVarIdx_injective ht
    have hidx : i = t.val := congrArg Fin.val hinj.2.1
    subst hidx
    have hlv := congrArg Fin.val hinj.2.2
    have hb1 := treeLevelAt_bounds m₁ ⟨t.val, hi1⟩; have hb2 := treeLevelAt_bounds m₂ t
    have hlt1 : treeLevelAt m₁ ⟨t.val, hi1⟩ = treeLevelAt m₂ t := by dsimp only at hlv; omega
    exact hlt1
  exact lemma8_labelTree_eq_of_yield_levels hy hl

/-- Dimension `d * (d + 1)^2 + 1` of the algebras `A_d` and `C_d`. -/
def algDim (d : Nat) : Nat :=
  (d + 1) * (d + 1) * d + 1

/-- Flatten an `AElem F d` (or `CElem F d`) into a coordinate vector `Fin (algDim d) → F`. -/
def algElemToVec {F : Type} {d : Nat} (a : AElem F d) : Fin (algDim d) → F :=
  fun idx =>
    if h : idx.val < (d + 1) * (d + 1) * d then
      let q := idx.val / d
      let k : Fin d := ⟨idx.val % d,
        Nat.mod_lt _ (Nat.pos_of_ne_zero fun hd0 => by simp [hd0] at h)⟩
      let i : Fin (d + 1) := ⟨q / (d + 1), Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul (by
        calc idx.val < (d + 1) * (d + 1) * d := h
          _ = d * ((d + 1) * (d + 1)) := by ring))⟩
      let j : Fin (d + 1) := ⟨q % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩
      a.1 i j k
    else a.2

/-- Reconstruct an `AElem F d` from a coordinate vector `Fin (algDim d) → F`. -/
def vecToAlgElem {F : Type} {d : Nat} (v : Fin (algDim d) → F) : AElem F d :=
  (fun i j k => v ⟨(i.val * (d + 1) + j.val) * d + k.val, by
      have hi := i.isLt; have hj := j.isLt; have hk := k.isLt
      have h1 : i.val * (d + 1) + j.val < (d + 1) * (d + 1) := by nlinarith
      have h2 : (i.val * (d + 1) + j.val) * d + k.val < (d + 1) * (d + 1) * d := by nlinarith
      unfold algDim; omega⟩,
   v ⟨(d + 1) * (d + 1) * d, by unfold algDim; omega⟩)

/-- `vecToAlgElem (algElemToVec a) = a` for every `a : AElem F d`. -/
theorem vecToAlgElem_algElemToVec {F : Type} {d : Nat} (a : AElem F d) :
    vecToAlgElem (algElemToVec a) = a := by
  ext i j k
  · simp only [vecToAlgElem, algElemToVec]
    have hi := i.isLt; have hj := j.isLt; have hk := k.isLt
    have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) hk
    have h1 : i.val * (d + 1) + j.val < (d + 1) * (d + 1) := by nlinarith
    have h2 : (i.val * (d + 1) + j.val) * d + k.val < (d + 1) * (d + 1) * d := by nlinarith
    simp only [h2, ↓reduceDIte]
    have hdiv : ((i.val * (d + 1) + j.val) * d + k.val) / d = i.val * (d + 1) + j.val := by
      rw [Nat.mul_comm _ d, Nat.mul_add_div hd, Nat.div_eq_of_lt hk, Nat.add_zero]
    have hmod : ((i.val * (d + 1) + j.val) * d + k.val) % d = k.val := by
      rw [Nat.mul_comm _ d, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
    have hdiv2 : (i.val * (d + 1) + j.val) / (d + 1) = i.val := by
      rw [Nat.mul_comm i.val _, Nat.mul_add_div (Nat.succ_pos d), Nat.div_eq_of_lt hj, Nat.add_zero]
    have hmod2 : (i.val * (d + 1) + j.val) % (d + 1) = j.val := by
      rw [Nat.mul_comm i.val _, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    have ha : ∀ {i₁ i₂ j₁ j₂ : Fin (d + 1)} {k₁ k₂ : Fin d},
        i₁.val = i₂.val → j₁.val = j₂.val → k₁.val = k₂.val → a.1 i₁ j₁ k₁ = a.1 i₂ j₂ k₂ := by
      rintro ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ rfl rfl rfl; rfl
    exact ha (by simp [hdiv, hdiv2]) (by simp [hdiv, hmod2]) (by simp [hmod])
  · simp [vecToAlgElem, algElemToVec]

/-- Split a flattened `Fin (n * algDim d) → F` tuple into `Fin n → AElem F d`. -/
def vecToAlgTuple {F : Type} {n d : Nat} (v : Fin (n * algDim d) → F) : Fin n → AElem F d :=
  fun r => vecToAlgElem fun j => v ⟨r.val * algDim d + j.val, by
    have hr := r.isLt; have hj := j.isLt; nlinarith⟩

/-- Lift a ring homomorphism `φ : R →+* S` componentwise to `AElem`. -/
def mapAElem {R S : Type} (φ : R → S) {d : Nat} (a : AElem R d) : AElem S d :=
  (fun i j k => φ (a.1 i j k), φ a.2)

/-- Evaluating `NonAssocPoly F n` inside `AElem` over `A`. -/
noncomputable def evalPolyInAd {F A : Type} [CommSemiring F] [CommSemiring A]
    (ι : F →+* A) {n d : Nat} (f : NonAssocPoly F n) (b : Fin n → AElem A d) : AElem A d :=
  let rec evalTree : LabelTree (Fin n) → AElem A d
    | .leaf i => b i
    | .node l r => aMul (evalTree l) (evalTree r)
  (fun i j k => f.2.sum fun t coeff => ι coeff * (evalTree t).1 i j k,
   ι f.1 + f.2.sum fun t coeff => ι coeff * (evalTree t).2)

/-- Evaluate a tree `LabelTree (Fin n)` inside `C_d(A)` given variable matrices `b`. -/
noncomputable def evalCdTree {A : Type} [CommSemiring A] {n d : Nat}
    (b : Fin n → CElem A d) : LabelTree (Fin n) → CElem A d
  | .leaf i => b i
  | .node l r => cMul (evalCdTree b l) (evalCdTree b r)

/-- Quotient-lifted evaluation of a commutative tree `CommTree (Fin n)` inside `C_d(A)`. -/
noncomputable def evalCdComm {A : Type} [CommSemiring A] {n d : Nat}
    (b : Fin n → CElem A d) : CommTree (Fin n) → CElem A d :=
  Quotient.lift (evalCdTree b) fun _ _ h => by
    induction h with
    | leaf _ => rfl
    | node _ _ ihl ihr => simp only [evalCdTree]; exact congrArg₂ cMul ihl ihr
    | swap _ _ ihl ihr => simp only [evalCdTree]; exact (congrArg₂ cMul ihl ihr).trans (cMul_comm _ _)

/-- Evaluating `CommNonAssocPoly F n` inside `CElem` over `A`. -/
noncomputable def evalPolyInCd {F A : Type} [CommSemiring F] [CommSemiring A]
    (ι : F →+* A) {n d : Nat} (f : CommNonAssocPoly F n) (b : Fin n → CElem A d) : CElem A d :=
  (fun i j k => f.2.sum fun u coeff => ι coeff * (evalCdComm b u).1 i j k,
   ι f.1 + f.2.sum fun u coeff => ι coeff * (evalCdComm b u).2)

private theorem mapAElem_aMul {R S : Type} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) {d : Nat} (x y : AElem R d) :
    mapAElem φ (aMul x y) = aMul (mapAElem φ x) (mapAElem φ y) := by
  ext i j k
  · simp only [mapAElem, aMul, aPrimeMul, map_add, map_mul]
    split_ifs <;> simp [map_sum, map_mul, map_zero]
  · simp [mapAElem, aMul, map_mul]

private theorem mapAElem_cMul {R S : Type} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) {d : Nat} (x y : CElem R d) :
    mapAElem φ (cMul x y) = cMul (mapAElem φ x) (mapAElem φ y) := by
  ext i j k
  · simp only [mapAElem, cMul, cPrimeMul, aPrimeMul, map_add, map_mul]
    split_ifs <;> simp [map_sum, map_mul, map_zero]
  · simp [mapAElem, cMul, map_mul]

private theorem mapAElem_evalPolyInAd {F R S : Type} [CommSemiring F] [CommSemiring R]
    [CommSemiring S] (ι : F →+* R) (φ : R →+* S) {n d : Nat}
    (f : NonAssocPoly F n) (b : Fin n → AElem R d) :
    mapAElem φ (evalPolyInAd ι f b) =
      evalPolyInAd (φ.comp ι) f (fun i => mapAElem φ (b i)) := by
  have ht : ∀ t : LabelTree (Fin n),
      mapAElem φ (evalPolyInAd.evalTree b t) =
        evalPolyInAd.evalTree (fun i => mapAElem φ (b i)) t := fun t => by
    induction t with | leaf _ => rfl | node _ _ ihl ihr => simp [evalPolyInAd.evalTree, mapAElem_aMul, ihl, ihr]
  ext i j k
  · simp only [mapAElem, evalPolyInAd, Finsupp.sum, map_sum, RingHom.coe_comp, Function.comp_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    have h1 := congrFun (congrFun (congrFun (congrArg Prod.fst (ht t)) i) j) k
    dsimp only [mapAElem] at h1; rw [map_mul, h1]
  · simp only [mapAElem, evalPolyInAd, Finsupp.sum, map_add, map_sum, RingHom.coe_comp,
      Function.comp_apply]
    congr 1; refine Finset.sum_congr rfl fun t _ => ?_
    have h2 := congrArg Prod.snd (ht t)
    dsimp only [mapAElem] at h2; rw [map_mul, h2]

private theorem mapAElem_evalPolyInCd {F R S : Type} [CommSemiring F] [CommSemiring R]
    [CommSemiring S] (ι : F →+* R) (φ : R →+* S) {n d : Nat}
    (f : CommNonAssocPoly F n) (b : Fin n → CElem R d) :
    mapAElem φ (evalPolyInCd ι f b) =
      evalPolyInCd (φ.comp ι) f (fun i => mapAElem φ (b i)) := by
  have ht : ∀ t : LabelTree (Fin n),
      mapAElem φ (evalCdTree b t) = evalCdTree (fun i => mapAElem φ (b i)) t := fun t => by
    induction t with | leaf _ => rfl | node _ _ ihl ihr => simp [evalCdTree, mapAElem_cMul, ihl, ihr]
  have hfst : ∀ i j k (u : CommTree (Fin n)),
      φ ((evalCdComm b u).1 i j k) = (evalCdComm (fun r => mapAElem φ (b r)) u).1 i j k := by
    intro i j k u; refine Quotient.inductionOn u fun t => ?_
    exact congrFun (congrFun (congrFun (congrArg Prod.fst (ht t)) i) j) k
  have hsnd : ∀ u : CommTree (Fin n),
      φ ((evalCdComm b u).2) = (evalCdComm (fun r => mapAElem φ (b r)) u).2 := by
    intro u; refine Quotient.inductionOn u fun t => ?_
    exact congrArg Prod.snd (ht t)
  ext i j k
  · simp only [mapAElem, evalPolyInCd, Finsupp.sum, map_sum, RingHom.coe_comp, Function.comp_apply]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_mul, hfst i j k u]; rfl
  · simp only [mapAElem, evalPolyInCd, Finsupp.sum, map_add, map_sum, RingHom.coe_comp,
      Function.comp_apply]
    congr 1; refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_mul, hsnd u]; rfl

private theorem totalDegree_evalTree_ad_le (F : Type) [CommSemiring F] {n d : Nat} :
    ∀ (t : LabelTree (Fin n)),
      let Y : Fin n → AElem (MvPolynomial (Fin (n * algDim d)) F) d :=
        vecToAlgTuple (fun idx => MvPolynomial.X idx)
      (∀ i j k, ((evalPolyInAd.evalTree Y t).1 i j k).totalDegree ≤ t.deg) ∧
      ((evalPolyInAd.evalTree Y t).2).totalDegree ≤ t.deg
  | .leaf _ =>
      ⟨fun _ _ _ => (MvPolynomial.totalDegree_monomial_le _ _).trans_eq (by simp [LabelTree.deg]),
       (MvPolynomial.totalDegree_monomial_le _ _).trans_eq (by simp [LabelTree.deg])⟩
  | .node l r => by
      obtain ⟨hl1, hl2⟩ := totalDegree_evalTree_ad_le F l
      obtain ⟨hr1, hr2⟩ := totalDegree_evalTree_ad_le F r
      dsimp only [evalPolyInAd.evalTree, LabelTree.deg, aMul, aPrimeMul]
      refine ⟨fun i j k => le_trans (MvPolynomial.totalDegree_add _ _) (max_le
        (le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by
          split_ifs
          · exact MvPolynomial.totalDegree_finsetSum_le fun _ _ =>
              le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add (hl1 _ _ _) (hr1 _ _ _))
          · simp)
          (le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add hl2 (hr1 _ _ _)))))
        (le_trans (MvPolynomial.totalDegree_mul _ _)
          ((Nat.add_le_add hr2 (hl1 _ _ _)).trans_eq (Nat.add_comm _ _)))),
        le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add hl2 hr2)⟩

private theorem totalDegree_evalTree_cd_le (F : Type) [CommSemiring F] {n d : Nat} :
    ∀ (t : LabelTree (Fin n)),
      let Y : Fin n → CElem (MvPolynomial (Fin (n * algDim d)) F) d :=
        vecToAlgTuple (fun idx => MvPolynomial.X idx)
      (∀ i j k, ((evalCdTree Y t).1 i j k).totalDegree ≤ t.deg) ∧
      ((evalCdTree Y t).2).totalDegree ≤ t.deg
  | .leaf _ =>
      ⟨fun _ _ _ => (MvPolynomial.totalDegree_monomial_le _ _).trans_eq (by simp [LabelTree.deg]),
       (MvPolynomial.totalDegree_monomial_le _ _).trans_eq (by simp [LabelTree.deg])⟩
  | .node l r => by
      obtain ⟨hl1, hl2⟩ := totalDegree_evalTree_cd_le F l
      obtain ⟨hr1, hr2⟩ := totalDegree_evalTree_cd_le F r
      dsimp only [evalCdTree, LabelTree.deg, cMul, cPrimeMul, aPrimeMul]
      refine ⟨fun i j k => le_trans (MvPolynomial.totalDegree_add _ _) (max_le
        (le_trans (MvPolynomial.totalDegree_add _ _) (max_le
          (le_trans (MvPolynomial.totalDegree_add _ _) (max_le
            (by split_ifs
                · exact MvPolynomial.totalDegree_finsetSum_le fun _ _ =>
                    le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add (hl1 _ _ _) (hr1 _ _ _))
                · simp)
            (by split_ifs
                · exact MvPolynomial.totalDegree_finsetSum_le fun _ _ =>
                    le_trans (MvPolynomial.totalDegree_mul _ _)
                      ((Nat.add_le_add (hr1 _ _ _) (hl1 _ _ _)).trans_eq (Nat.add_comm _ _))
                · simp)))
          (le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add hl2 (hr1 _ _ _)))))
        (le_trans (MvPolynomial.totalDegree_mul _ _)
          ((Nat.add_le_add hr2 (hl1 _ _ _)).trans_eq (Nat.add_comm _ _)))),
        le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add hl2 hr2)⟩

private noncomputable def evalYToZ (F : Type) [CommSemiring F] (n d : Nat) :
    MvPolynomial (Fin (n * algDim d)) F →+* MvPolynomial (Fin (n * d * d)) F :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun idx =>
    let r : Fin n := ⟨idx.val / algDim d,
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm n (algDim d)))⟩
    let j : Fin (algDim d) := ⟨idx.val % algDim d, Nat.mod_lt _ (by unfold algDim; omega)⟩
    algElemToVec (zBasisMatrix F n d r, (0 : MvPolynomial (Fin (n * d * d)) F)) j

private theorem mapAElem_evalYToZ_Y (F : Type) [CommSemiring F] {n d : Nat} (r : Fin n) :
    mapAElem (evalYToZ F n d)
      (vecToAlgTuple (fun idx : Fin (n * algDim d) =>
        (MvPolynomial.X idx : MvPolynomial (Fin (n * algDim d)) F)) r) =
      (zBasisMatrix F n d r, 0) := by
  dsimp only [vecToAlgTuple]
  rw [← vecToAlgElem_algElemToVec (zBasisMatrix F n d r, (0 : MvPolynomial (Fin (n * d * d)) F))]
  have hmap : mapAElem (evalYToZ F n d) (vecToAlgElem fun j : Fin (algDim d) =>
      (MvPolynomial.X ⟨r.val * algDim d + j.val,
        by have hr := r.isLt; have hj := j.isLt; nlinarith⟩ : MvPolynomial (Fin (n * algDim d)) F)) =
      vecToAlgElem fun j : Fin (algDim d) => evalYToZ F n d
        (MvPolynomial.X ⟨r.val * algDim d + j.val,
          by have hr := r.isLt; have hj := j.isLt; nlinarith⟩) := by
    ext <;> rfl
  rw [hmap]
  congr 1; funext j
  simp only [evalYToZ, MvPolynomial.eval₂Hom_X']
  have had : 0 < algDim d := by unfold algDim; omega
  have hdiv : (r.val * algDim d + j.val) / algDim d = r.val := by
    rw [Nat.mul_comm r.val _, Nat.mul_add_div had, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod : (r.val * algDim d + j.val) % algDim d = j.val := by
    rw [Nat.mul_comm r.val _, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have hlt : r.val * algDim d + j.val < n * algDim d := by
    have hr := r.isLt; have hj := j.isLt; nlinarith
  have hr_eq : (⟨(r.val * algDim d + j.val) / algDim d,
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hlt (Nat.mul_comm n (algDim d)))⟩ : Fin n) = r :=
    Fin.ext hdiv
  have hj_eq : (⟨(r.val * algDim d + j.val) % algDim d, Nat.mod_lt _ had⟩ : Fin (algDim d)) = j :=
    Fin.ext hmod
  simp only [hr_eq, hj_eq]

private theorem evalTree_ad_zBasis (F : Type) [CommSemiring F] {n d : Nat} :
    ∀ (t : LabelTree (Fin n)),
      evalPolyInAd.evalTree (fun i =>
          (zBasisMatrix F n d i, (0 : MvPolynomial (Fin (n * d * d)) F))) t =
        (phiNonCommTree F n d t, 0)
  | .leaf _ => rfl
  | .node l r => by
      dsimp only [evalPolyInAd.evalTree, phiNonCommTree]
      rw [evalTree_ad_zBasis F l, evalTree_ad_zBasis F r]
      ext i j k <;> simp [aMul]

/-- **MRS25 Lemma 10 (`lemma10_nonCommPoly_not_pi_of_Ad`):**
Over **every** commutative ring/field `F` (including `ZMod 2` and `GF(8)`), every nonzero
`f : NonAssocPoly F n` of total degree `≤ d` evaluates to a nonzero coordinate in `A_d(F[Y])`. -/
theorem lemma10_nonCommPoly_not_pi_of_Ad {F : Type} [CommRing F] {n d : Nat}
    (f : NonAssocPoly F n) (hdeg : f.HasDegreeLe d) (hf : f ≠ (0, 0)) :
    let Y : Fin n → AElem (MvPolynomial (Fin (n * algDim d)) F) d :=
      vecToAlgTuple (fun idx => MvPolynomial.X idx)
    ∃ coord : Fin (algDim d),
      algElemToVec (evalPolyInAd MvPolynomial.C f Y) coord ≠ 0 ∧
      (algElemToVec (evalPolyInAd MvPolynomial.C f Y) coord).totalDegree ≤ d := by
  let Y : Fin n → AElem (MvPolynomial (Fin (n * algDim d)) F) d :=
    vecToAlgTuple (fun idx => MvPolynomial.X idx)
  have htd_all : ∀ coord : Fin (algDim d),
      (algElemToVec (evalPolyInAd MvPolynomial.C f Y) coord).totalDegree ≤ d := by
    have ht_1 : ∀ i j k, ((evalPolyInAd MvPolynomial.C f Y).1 i j k).totalDegree ≤ d := fun i j k => by
      simp only [evalPolyInAd, Finsupp.sum]
      refine MvPolynomial.totalDegree_finsetSum_le fun t ht =>
        le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (totalDegree_evalTree_ad_le F t).1 i j k |>.trans (hdeg t ht)
    have ht_2 : ((evalPolyInAd MvPolynomial.C f Y).2).totalDegree ≤ d := by
      simp only [evalPolyInAd, Finsupp.sum]
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp) ?_)
      refine MvPolynomial.totalDegree_finsetSum_le fun t ht =>
        le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (totalDegree_evalTree_ad_le F t).2 |>.trans (hdeg t ht)
    intro coord; dsimp only [algElemToVec]; split_ifs <;> [exact ht_1 _ _ _; exact ht_2]
  by_cases hc : f.1 ≠ 0
  · refine ⟨⟨(d + 1) * (d + 1) * d, by unfold algDim; omega⟩, ?_, htd_all _⟩
    have hcoeff0 : ((evalPolyInAd MvPolynomial.C f Y).2).coeff 0 = f.1 := by
      have htree0 : ∀ t : LabelTree (Fin n), ((evalPolyInAd.evalTree Y t).2).coeff 0 = 0 := fun t => by
        induction t with
        | leaf r =>
            dsimp only [evalPolyInAd.evalTree, Y, vecToAlgTuple, vecToAlgElem]
            simp [MvPolynomial.coeff_X]
        | node l r ihl _ =>
            dsimp only [evalPolyInAd.evalTree, aMul]
            rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (0, 0)]
            · rw [ihl, zero_mul]
            · intro p hp hne; rw [Finset.mem_antidiagonal] at hp; exfalso; apply hne
              ext x <;> · have hx := congrArg (fun g : Fin (n * algDim d) →₀ ℕ => g x) hp; simp at hx ⊢; omega
            · intro h; exact absurd (Finset.mem_antidiagonal.mpr (zero_add 0)) h
      have hconst : (MvPolynomial.C f.1 : MvPolynomial (Fin (n * algDim d)) F).coeff 0 = f.1 := by
        simp [MvPolynomial.coeff_C]
      have hcoeff_add : ∀ p q : MvPolynomial (Fin (n * algDim d)) F,
          (p + q).coeff 0 = p.coeff 0 + q.coeff 0 := fun p q => by
        simp [Finsupp.coe_add, Pi.add_apply]
      dsimp only [evalPolyInAd]
      rw [hcoeff_add, hconst]
      have hz : (f.2.sum fun t coeff =>
          MvPolynomial.C coeff * (evalPolyInAd.evalTree Y t).2).coeff 0 = 0 := by
        simp only [Finsupp.sum, MvPolynomial.coeff_sum]
        exact Finset.sum_eq_zero fun t _ => by rw [MvPolynomial.coeff_C_mul, htree0 t, mul_zero]
      rw [hz, add_zero]
    intro h0; apply hc; rw [← hcoeff0]
    have hlast : algElemToVec (evalPolyInAd MvPolynomial.C f Y)
        ⟨(d + 1) * (d + 1) * d, by unfold algDim; omega⟩ =
        (evalPolyInAd MvPolynomial.C f Y).2 := by simp [algElemToVec]
    rw [← hlast, h0]
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  · push Not at hc
    have hp2 : f.2 ≠ 0 := fun h0 => hf (Prod.ext hc h0)
    obtain ⟨t₀, ht₀⟩ := Finsupp.support_nonempty_iff.mpr hp2
    have ht₀_deg : t₀.deg ≤ d := hdeg t₀ ht₀
    have hd_pos : 0 < d := Nat.lt_of_lt_of_le t₀.one_le_deg ht₀_deg
    have hcoeff_z : (evalYToZ F n d ((evalPolyInAd MvPolynomial.C f Y).1
        ⟨0, Nat.zero_lt_succ d⟩ ⟨t₀.deg, Nat.lt_succ_of_le ht₀_deg⟩ ⟨0, hd_pos⟩)).coeff
          (zMonomExp t₀ ht₀_deg) = f.2 t₀ := by
      have hev : mapAElem (evalYToZ F n d) (evalPolyInAd MvPolynomial.C f Y) =
          evalPolyInAd MvPolynomial.C f (fun i => (zBasisMatrix F n d i, 0)) := by
        rw [mapAElem_evalPolyInAd]
        congr 1; · ext c; simp [evalYToZ]
        · funext i; exact mapAElem_evalYToZ_Y F i
      have h1 := congrFun (congrFun (congrFun (congrArg Prod.fst hev)
        ⟨0, Nat.zero_lt_succ d⟩) ⟨t₀.deg, Nat.lt_succ_of_le ht₀_deg⟩) ⟨0, hd_pos⟩
      dsimp only [mapAElem] at h1; rw [h1]
      dsimp only [evalPolyInAd, Finsupp.sum]
      simp_rw [evalTree_ad_zBasis, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
      rw [Finset.sum_eq_single t₀]
      · rw [claim11_phiNonComm_entry]
        have hcond0 : (⟨t₀.deg, Nat.lt_succ_of_le ht₀_deg⟩ : Fin (d + 1)).val =
            (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)).val + t₀.deg ∧
            (⟨0, hd_pos⟩ : Fin d).val + treeDepth t₀ ≤ d :=
          ⟨(Nat.zero_add _).symm, by simpa using le_trans (treeDepth_le_deg t₀) ht₀_deg⟩
        have hsub : (if h : (⟨t₀.deg, Nat.lt_succ_of_le ht₀_deg⟩ : Fin (d + 1)).val =
            (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)).val + t₀.deg ∧
            (⟨0, hd_pos⟩ : Fin d).val + treeDepth t₀ ≤ d then
            zMonomShift F t₀ (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)).val
              (⟨0, hd_pos⟩ : Fin d).val (by omega) h.2 else 0) =
            MvPolynomial.monomial (zMonomExp t₀ ht₀_deg) 1 :=
          dite_eq_left_of_pos hcond0 (by simpa using zMonomShift_zero_eq_monomial F t₀ ht₀_deg)
        rw [hsub, MvPolynomial.coeff_monomial]; simp
      · intro t _ hne; rw [claim11_phiNonComm_entry]; split_ifs with hcond
        · have ht_deg : t.deg ≤ d := by simp at hcond; omega
          have hzt := zMonomShift_zero_eq_monomial F t ht_deg
          have hmon : zMonomShift F t 0 0 (by omega) hcond.2 =
              MvPolynomial.monomial (zMonomExp t ht_deg) 1 := by simpa only [Nat.zero_add] using hzt
          rw [hmon, MvPolynomial.coeff_monomial]; split_ifs with hexp
          · exact absurd (zMonomExp_injective ht_deg ht₀_deg hexp) hne
          · simp
        · simp
      · intro h; exact absurd ht₀ h
    let coord : Fin (algDim d) :=
      ⟨(0 * (d + 1) + t₀.deg) * d + 0, by
        have h1 : 0 * (d + 1) + t₀.deg < (d + 1) * (d + 1) := by nlinarith
        unfold algDim; nlinarith⟩
    refine ⟨coord, ?_, htd_all coord⟩
    have hcoord_eq : algElemToVec (evalPolyInAd MvPolynomial.C f Y) coord =
        (evalPolyInAd MvPolynomial.C f Y).1 ⟨0, Nat.zero_lt_succ d⟩
          ⟨t₀.deg, Nat.lt_succ_of_le ht₀_deg⟩ ⟨0, hd_pos⟩ := by
      have := congrArg (fun a => a.1 ⟨0, Nat.zero_lt_succ d⟩
        ⟨t₀.deg, Nat.lt_succ_of_le ht₀_deg⟩ ⟨0, hd_pos⟩)
        (vecToAlgElem_algElemToVec (evalPolyInAd MvPolynomial.C f Y))
      dsimp only [vecToAlgElem, coord] at this
      exact this
    intro h0
    have hzero_entry : (evalPolyInAd MvPolynomial.C f Y).1 ⟨0, Nat.zero_lt_succ d⟩
        ⟨t₀.deg, Nat.lt_succ_of_le ht₀_deg⟩ ⟨0, hd_pos⟩ = 0 := by
      dsimp only [Y] at hcoord_eq ⊢; rw [← hcoord_eq, h0]
    rw [hzero_entry, map_zero] at hcoeff_z
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hcoeff_z
    exact Finsupp.mem_support_iff.mp ht₀ hcoeff_z.symm

-- Shared Schwartz-Zippel coordinate-to-algebra reduction helper for `Theorems 12 & 2`.
private theorem schwartzZippel_algElem_pit {F : Type} [Field F] [DecidableEq F] {n d : Nat}
    (evalG : (Fin n → AElem (MvPolynomial (Fin (n * algDim d)) F) d) →
      AElem (MvPolynomial (Fin (n * algDim d)) F) d)
    (evalF : (Fin n → AElem F d) → AElem F d)
    (hspec : ∀ b : Fin (n * algDim d) → F,
      mapAElem (MvPolynomial.eval b) (evalG (vecToAlgTuple (fun idx => MvPolynomial.X idx))) =
        evalF (vecToAlgTuple b))
    (coord : Fin (algDim d))
    (hPnz : algElemToVec (evalG (vecToAlgTuple (fun idx => MvPolynomial.X idx))) coord ≠ 0)
    (hPdeg : (algElemToVec (evalG (vecToAlgTuple (fun idx => MvPolynomial.X idx))) coord).totalDegree ≤ d)
    (S : Finset F) (hS : d < S.card) :
    ((gridPoints (n * algDim d) S).filter fun b => evalF (vecToAlgTuple b) = (0, 0)).card ≤
      d * S.card ^ (n * algDim d - 1) ∧
    ∃ b ∈ gridPoints (n * algDim d) S, evalF (vecToAlgTuple b) ≠ (0, 0) := by
  set P := algElemToVec (evalG (vecToAlgTuple (fun idx => MvPolynomial.X idx))) coord
  have hc_eval : ∀ b : Fin (n * algDim d) → F,
      MvPolynomial.eval b P = algElemToVec (evalF (vecToAlgTuple b)) coord := fun b => by
    dsimp only [P]; rw [← hspec b]; dsimp only [algElemToVec, mapAElem]; split_ifs <;> rfl
  have hzero_sub : ((gridPoints (n * algDim d) S).filter fun b =>
      evalF (vecToAlgTuple b) = (0, 0)) ⊆ gridZeros P S := fun b hb => by
    rw [Finset.mem_filter] at hb; rw [mem_gridZeros]
    refine ⟨mem_gridPoints.mp hb.1, ?_⟩
    rw [hc_eval b, hb.2]; dsimp only [algElemToVec]; split_ifs <;> rfl
  have hcard_le := (Finset.card_le_card hzero_sub).trans (schwartz_zippel_deg_bound hPnz hPdeg S)
  obtain ⟨b, hb_mem, hb_ne⟩ := schwartz_zippel_nonzero_point_exists hPnz hPdeg hS
  refine ⟨hcard_le, b, hb_mem, fun h0 => hb_ne ?_⟩
  rw [hc_eval b, h0]; dsimp only [algElemToVec]; split_ifs <;> rfl

/-- **MRS25 Theorem 12 (`mrs25_thm12_randomized_noncomm_blackbox_pit`):**
Over any field `[Field F]` and finite grid `S : Finset F` with `d < S.card`, any nonzero
`f : NonAssocPoly F n` of degree `≤ d` vanishes on at most `d * S.card ^ (n * algDim d - 1)`
points of `(S^{algDim d})^n` (`error ≤ d / |S|`), via `SchwartzZippelPIT.schwartz_zippel_deg_bound`. -/
theorem mrs25_thm12_randomized_noncomm_blackbox_pit {F : Type} [Field F] [DecidableEq F]
    {n d : Nat} (f : NonAssocPoly F n) (hdeg : f.HasDegreeLe d) (hf : f ≠ (0, 0))
    (S : Finset F) (hS : d < S.card) :
    ((gridPoints (n * algDim d) S).filter fun b =>
        evalPolyInAd (RingHom.id F) f (vecToAlgTuple b) = (0, 0)).card ≤
      d * S.card ^ (n * algDim d - 1) ∧
    ∃ b ∈ gridPoints (n * algDim d) S,
      evalPolyInAd (RingHom.id F) f (vecToAlgTuple b) ≠ (0, 0) := by
  obtain ⟨coord, hPnz, hPdeg⟩ := lemma10_nonCommPoly_not_pi_of_Ad f hdeg hf
  exact schwartzZippel_algElem_pit (evalPolyInAd MvPolynomial.C f)
    (evalPolyInAd (RingHom.id F) f) (fun b => by
      rw [mapAElem_evalPolyInAd]; congr 1
      · ext c; simp
      · funext r; dsimp only [vecToAlgTuple, vecToAlgElem, mapAElem]; ext i j k <;> simp)
    coord hPnz hPdeg S hS

/-- Evaluation map `Φ_C : LabelTree (Fin n) → C'_d(F[Z])` sending `x_i ↦ Z_i`. -/
noncomputable def phiCommTree (F : Type) [CommSemiring F] (n d : Nat) :
    LabelTree (Fin n) → A'Elem (MvPolynomial (Fin (n * d * d)) F) d
  | .leaf i => zBasisMatrix F n d i
  | .node l r => cPrimeMul (phiCommTree F n d l) (phiCommTree F n d r)

/-- Multiset of all `2^{deg - 1}` left/right child orientations of `t : LabelTree X`. -/
def commOrientations {X : Type} : LabelTree X → Multiset (LabelTree X)
  | .leaf x => {.leaf x}
  | .node l r =>
      (commOrientations l ×ˢ commOrientations r).map (fun p => .node p.1 p.2) +
      (commOrientations l ×ˢ commOrientations r).map (fun p => .node p.2 p.1)

/-- Every tree in `commOrientations t` is `CommTreeRel`-equivalent to `t`. -/
theorem mem_commOrientations_commTreeRel {X : Type} :
    ∀ {t t' : LabelTree X}, t' ∈ commOrientations t → CommTreeRel t' t
  | .leaf x, t', h => by
      simp only [commOrientations, Multiset.mem_singleton] at h; subst h; exact .leaf x
  | .node l r, t', h => by
      simp only [commOrientations, Multiset.mem_add, Multiset.mem_map, Multiset.mem_product] at h
      rcases h with ⟨⟨_, _⟩, ⟨ha, hb⟩, rfl⟩ | ⟨⟨_, _⟩, ⟨ha, hb⟩, rfl⟩
      · exact .node (mem_commOrientations_commTreeRel ha) (mem_commOrientations_commTreeRel hb)
      · exact .swap (mem_commOrientations_commTreeRel hb) (mem_commOrientations_commTreeRel ha)

private theorem multiset_count_product {α β : Type} [DecidableEq α] [DecidableEq β]
    (s : Multiset α) (t : Multiset β) (a : α) (b : β) :
    Multiset.count (a, b) (s ×ˢ t) = Multiset.count a s * Multiset.count b t := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x xs ih =>
      rw [Multiset.cons_product, Multiset.count_add, Multiset.count_cons, ih]
      by_cases hax : a = x
      · subst hax
        have hc : Multiset.count (a, b) (t.map (Prod.mk a)) = Multiset.count b t := by
          rw [show (a, b) = Prod.mk a b from rfl,
            Multiset.count_map_eq_count' (Prod.mk a) t (fun _ _ h => (Prod.mk.inj h).2) b]
        simp [hc, add_mul, add_comm]
      · have hc : Multiset.count (a, b) (t.map (Prod.mk x)) = 0 := by
          rw [Multiset.count_eq_zero]; intro hmem
          rcases Multiset.mem_map.mp hmem with ⟨_, _, heq⟩
          exact hax (congrArg Prod.fst heq).symm
        simp [hax, Ne.symm hax]

/-- Exact multiplicity formula in `commOrientations t`: `2^{treeSymmNodes t}` for every tree in
the commutative equivalence class of `t`, and `0` outside. -/
theorem count_commOrientations {X : Type} [DecidableEq X] :
    ∀ (t t' : LabelTree X),
      Multiset.count t' (commOrientations t) =
        if CommTreeRel t' t then 2 ^ treeSymmNodes t else 0
  | .leaf x, t' => by
      simp only [commOrientations, treeSymmNodes, pow_zero]
      cases t' with
      | leaf y =>
          by_cases h : y = x
          · subst h; simp [CommTreeRel.leaf]
          · rw [Multiset.count_singleton]
            have hnr : ¬ CommTreeRel (.leaf y) (.leaf x) := fun hr => by cases hr; exact h rfl
            simp [h, hnr]
      | node l' r' =>
          rw [Multiset.count_singleton]
          have hnr : ¬ CommTreeRel (.node l' r') (.leaf x) := fun hr => by cases hr
          simp [hnr]
  | .node l r, t' => by
      cases t' with
      | leaf x =>
          have hnr : ¬ CommTreeRel (.leaf x) (.node l r) := fun hr => by cases hr
          simp only [hnr, ↓reduceIte, commOrientations, Multiset.count_add]
          rw [Nat.add_eq_zero_iff]
          constructor <;>
            · simp only [Multiset.count_eq_zero, Multiset.mem_map, Multiset.mem_product]
              rintro ⟨⟨_, _⟩, _, h⟩; cases h
      | node a b =>
          simp only [commOrientations, Multiset.count_add]
          have hcount1 : Multiset.count (LabelTree.node a b)
              ((commOrientations l ×ˢ commOrientations r).map (fun p => .node p.1 p.2)) =
              Multiset.count a (commOrientations l) * Multiset.count b (commOrientations r) := by
            let g : LabelTree X × LabelTree X → LabelTree X := fun p => .node p.1 p.2
            have hg : Function.Injective g := by rintro ⟨_, _⟩ ⟨_, _⟩ h; cases h; rfl
            rw [show (LabelTree.node a b) = g (a, b) from rfl,
              show (fun p : LabelTree X × LabelTree X => LabelTree.node p.1 p.2) = g from rfl,
              Multiset.count_map_eq_count' g _ hg (a, b)]
            exact multiset_count_product _ _ _ _
          have hcount2 : Multiset.count (LabelTree.node a b)
              ((commOrientations l ×ˢ commOrientations r).map (fun p => .node p.2 p.1)) =
              Multiset.count b (commOrientations l) * Multiset.count a (commOrientations r) := by
            let g : LabelTree X × LabelTree X → LabelTree X := fun p => .node p.2 p.1
            have hg : Function.Injective g := by rintro ⟨_, _⟩ ⟨_, _⟩ h; cases h; rfl
            rw [show (LabelTree.node a b) = g (b, a) from rfl,
              show (fun p : LabelTree X × LabelTree X => LabelTree.node p.2 p.1) = g from rfl,
              Multiset.count_map_eq_count' g _ hg (b, a)]
            exact multiset_count_product _ _ _ _
          rw [hcount1, hcount2, count_commOrientations l a, count_commOrientations r b,
            count_commOrientations l b, count_commOrientations r a]
          simp only [treeSymmNodes]
          by_cases hrel : CommTreeRel (.node a b) (.node l r)
          · simp only [hrel, ↓reduceIte]; cases hrel with
            | node ha hb =>
                by_cases hlr : CommTreeRel l r
                · simp [ha, hb, hb.trans hlr.symm, ha.trans hlr, hlr]; ring
                · have h1 : ¬(CommTreeRel b l ∧ CommTreeRel a r) := fun ⟨_, har⟩ =>
                    hlr (ha.symm.trans har)
                  by_cases hbl : CommTreeRel b l
                  · have har : ¬ CommTreeRel a r := fun h => h1 ⟨hbl, h⟩
                    simp [ha, hb, hlr, hbl, har]; ring
                  · simp [ha, hb, hlr, hbl]; ring
            | swap ha hb =>
                by_cases hlr : CommTreeRel l r
                · simp [ha.trans hlr.symm, hb.trans hlr, ha, hb, hlr]; ring
                · have h1 : ¬(CommTreeRel a l ∧ CommTreeRel b r) := fun ⟨hal, _⟩ =>
                    hlr (hal.symm.trans ha)
                  by_cases hal : CommTreeRel a l
                  · have hbr : ¬ CommTreeRel b r := fun h => h1 ⟨hal, h⟩
                    simp [ha, hb, hlr, hal, hbr]; ring
                  · simp [ha, hb, hlr, hal]; ring
          · simp only [hrel, ↓reduceIte]
            have hz1 : (if CommTreeRel a l then 2 ^ treeSymmNodes l else 0) *
                (if CommTreeRel b r then 2 ^ treeSymmNodes r else 0) = 0 := by
              by_cases ha : CommTreeRel a l
              · have hb : ¬ CommTreeRel b r := fun hb => hrel (.node ha hb)
                simp [ha, hb]
              · simp [ha]
            have hz2 : (if CommTreeRel b l then 2 ^ treeSymmNodes l else 0) *
                (if CommTreeRel a r then 2 ^ treeSymmNodes r else 0) = 0 := by
              by_cases hb : CommTreeRel b l
              · have ha : ¬ CommTreeRel a r := fun ha => hrel (.swap ha hb)
                simp [hb, ha]
              · simp [hb]
            rw [hz1, hz2, add_zero]

private theorem multiset_expand_prod {α β R : Type} [CommSemiring R]
    (L : Multiset α) (R' : Multiset β) (f : α → R) (g : β → R) :
    (L.map f).sum * (R'.map g).sum = ((L ×ˢ R').map fun p => f p.1 * g p.2).sum := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons a L ihL =>
      have hr_mul : ∀ (c : R) (M : Multiset β),
          c * (M.map g).sum = (M.map fun b => c * g b).sum := fun c M => by
        induction M using Multiset.induction_on with
        | empty => simp
        | cons b M ihM => simp [mul_add, ihM]
      rw [Multiset.map_cons, Multiset.sum_cons, add_mul, hr_mul, ihL, Multiset.cons_product,
        Multiset.map_add, Multiset.sum_add, Multiset.map_map]; rfl

private theorem multiset_swap_finset_sum {γ ι R : Type} [CommSemiring R]
    (S : Multiset γ) (s : Finset ι) (F : ι → γ → R) :
    (∑ m ∈ s, (S.map (F m)).sum) = (S.map fun p => ∑ m ∈ s, F m p).sum := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      induction S using Multiset.induction_on with
      | empty => rfl
      | cons _ _ ih => rw [Multiset.map_cons, Multiset.sum_cons, ← ih, zero_add]
  | insert m s hm ihs =>
      rw [Finset.sum_insert hm, ihs]
      have hadd : ∀ (M : Multiset γ) (u v : γ → R),
          (M.map u).sum + (M.map v).sum = (M.map fun p => u p + v p).sum := fun M u v => by
        induction M using Multiset.induction_on with
        | empty => simp
        | cons a M ihM => simp only [Multiset.map_cons, Multiset.sum_cons]; rw [← ihM]; ring
      rw [hadd]; congr 1
      refine Multiset.map_congr rfl fun p _ => ?_
      exact (Finset.sum_insert (f := fun m => F m p) hm).symm

/-- `phiCommTree` equals the multiset sum of `phiNonCommTree` over `commOrientations t`. -/
theorem phiCommTree_eq_sum_commOrientations (F : Type) [CommSemiring F] {n d : Nat} :
    ∀ (t : LabelTree (Fin n)) (r c : Fin (d + 1)) (k : Fin d),
      phiCommTree F n d t r c k =
        (commOrientations t |>.map fun t' => phiNonCommTree F n d t' r c k).sum := by
  intro t; induction t with
  | leaf i => intro r c k; simp [phiCommTree, phiNonCommTree, commOrientations]
  | node l r ihl ihr =>
      intro i₁ i₂ k
      simp only [phiCommTree, cPrimeMul, aPrimeMul, commOrientations, Multiset.map_add, Multiset.sum_add]
      by_cases hk : k.val + 1 < d
      · simp only [hk, ↓reduceDIte]
        have hl_sum : ∀ a b, phiCommTree F n d l a b ⟨k.val + 1, hk⟩ =
            ((commOrientations l).map fun l' => phiNonCommTree F n d l' a b ⟨k.val + 1, hk⟩).sum :=
          fun a b => ihl a b ⟨k.val + 1, hk⟩
        have hr_sum : ∀ a b, phiCommTree F n d r a b ⟨k.val + 1, hk⟩ =
            ((commOrientations r).map fun r' => phiNonCommTree F n d r' a b ⟨k.val + 1, hk⟩).sum :=
          fun a b => ihr a b ⟨k.val + 1, hk⟩
        have hpart1 : (∑ m : Fin (d + 1), phiCommTree F n d l i₁ m ⟨k.val + 1, hk⟩ *
            phiCommTree F n d r m i₂ ⟨k.val + 1, hk⟩) =
            (((commOrientations l ×ˢ commOrientations r).map fun p => .node p.1 p.2).map
              fun t' => phiNonCommTree F n d t' i₁ i₂ k).sum := by
          simp_rw [hl_sum, hr_sum, multiset_expand_prod]
          rw [multiset_swap_finset_sum, Multiset.map_map]
          refine congrArg Multiset.sum (Multiset.map_congr rfl fun p _ => ?_)
          simp [phiNonCommTree, aPrimeMul, hk]
        have hprod_swap : (commOrientations r ×ˢ commOrientations l) =
            (commOrientations l ×ˢ commOrientations r).map Prod.swap := by
          ext p
          cases p with | mk a b =>
            have hs : Multiset.count (a, b) ((commOrientations l ×ˢ commOrientations r).map Prod.swap) =
                Multiset.count (b, a) (commOrientations l ×ˢ commOrientations r) := by
              rw [show (a, b) = Prod.swap (b, a) from rfl,
                Multiset.count_map_eq_count' Prod.swap _ Prod.swap_injective (b, a)]
            rw [hs, multiset_count_product, multiset_count_product, mul_comm]
        have hpart2 : (∑ m : Fin (d + 1), phiCommTree F n d r i₁ m ⟨k.val + 1, hk⟩ *
            phiCommTree F n d l m i₂ ⟨k.val + 1, hk⟩) =
            (((commOrientations l ×ˢ commOrientations r).map fun p => .node p.2 p.1).map
              fun t' => phiNonCommTree F n d t' i₁ i₂ k).sum := by
          simp_rw [hl_sum, hr_sum, multiset_expand_prod]
          rw [multiset_swap_finset_sum, hprod_swap, Multiset.map_map, Multiset.map_map]
          refine congrArg Multiset.sum (Multiset.map_congr rfl fun p _ => ?_)
          simp [phiNonCommTree, aPrimeMul, hk]
        rw [hpart1, hpart2]
      · simp only [hk, ↓reduceDIte]
        have hzero_node : ∀ s : Multiset (LabelTree (Fin n) × LabelTree (Fin n)),
            ∀ f : LabelTree (Fin n) × LabelTree (Fin n) → LabelTree (Fin n),
            (∀ p, ∃ a b, f p = .node a b) →
            ((s.map f).map fun t' => phiNonCommTree F n d t' i₁ i₂ k).sum = 0 := by
          intro s f hf
          induction s using Multiset.induction_on with
          | empty => rfl
          | cons p ps ih =>
              rcases hf p with ⟨a, b, hp⟩
              simp only [Multiset.map_cons, Multiset.sum_cons, hp, phiNonCommTree,
                aPrimeMul, hk, ↓reduceDIte, ih, zero_add]
        rw [hzero_node _ _ (fun p => ⟨p.1, p.2, rfl⟩),
          hzero_node _ _ (fun p => ⟨p.2, p.1, rfl⟩), add_zero]

/-- `phiCommTree` is invariant under `CommTreeRel`. -/
theorem phiCommTree_eq_of_commTreeRel (F : Type) [CommSemiring F] {n d : Nat}
    {t₁ t₂ : LabelTree (Fin n)} (h : CommTreeRel t₁ t₂) :
    phiCommTree F n d t₁ = phiCommTree F n d t₂ := by
  induction h with
  | leaf _ => rfl
  | node _ _ ihl ihr => simp only [phiCommTree, ihl, ihr]
  | swap _ _ ihl ihr =>
      simp only [phiCommTree, ihl, ihr]
      ext i j k; simp only [cPrimeMul, add_comm]

/-- Evaluation map `Φ_C : CommTree (Fin n) → C'_d(F[Z])` lifted from `phiCommTree`. -/
noncomputable def phiComm (F : Type) [CommSemiring F] (n d : Nat) :
    CommTree (Fin n) → A'Elem (MvPolynomial (Fin (n * d * d)) F) d :=
  Quotient.lift (phiCommTree F n d) fun _ _ h => phiCommTree_eq_of_commTreeRel F h

/-- **MRS25 Claim 13 (`claim13_phiComm_entry`):**
For any `t : LabelTree (Fin n)`, `phiCommTree F n d t r c k` equals
`(2 : F) ^ treeSymmNodes t` times the sum of `phiNonCommTree` over `commTreeFiber ⟦t⟧`. -/
theorem claim13_phiComm_entry (F : Type) [CommSemiring F] {n d : Nat}
    (t : LabelTree (Fin n)) (r c : Fin (d + 1)) (k : Fin d) :
    phiCommTree F n d t r c k =
      ((2 : F) ^ treeSymmNodes t : F) •
        ∑ t' ∈ commTreeFiber (Quotient.mk (commTreeSetoid (Fin n)) t),
          phiNonCommTree F n d t'.1 r c k := by
  classical
  rw [phiCommTree_eq_sum_commOrientations]
  have hpow_pos : 0 < 2 ^ treeSymmNodes t := Nat.pow_pos (by decide)
  have hmem_iff : ∀ t' : LabelTree (Fin n),
      t' ∈ commOrientations t ↔ CommTreeRel t' t := fun t' => by
    rw [← Multiset.count_pos, count_commOrientations]
    split_ifs with hrel
    · exact ⟨fun _ => hrel, fun _ => hpow_pos⟩
    · exact ⟨fun h => absurd h (Nat.lt_irrefl 0), fun h => absurd h hrel⟩
  have hmult : ((commOrientations t).map fun t' => phiNonCommTree F n d t' r c k).sum =
      2 ^ treeSymmNodes t • ∑ t' ∈ (commOrientations t).toFinset, phiNonCommTree F n d t' r c k := by
    rw [Finset.sum_multiset_map_count, Finset.smul_sum]
    refine Finset.sum_congr rfl fun t' ht' => ?_
    have hrel := (hmem_iff t').mp (Multiset.mem_toFinset.mp ht')
    rw [count_commOrientations]; simp [hrel]
  rw [hmult]
  have hfin_eq : ∑ t' ∈ (commOrientations t).toFinset, phiNonCommTree F n d t' r c k =
      ∑ t' ∈ commTreeFiber (Quotient.mk (commTreeSetoid (Fin n)) t),
        phiNonCommTree F n d t'.1 r c k := by
    let f := fun t' => phiNonCommTree F n d t' r c k
    rw [show (∑ t' ∈ commTreeFiber (Quotient.mk (commTreeSetoid (Fin n)) t), f t'.1) =
        ∑ t' ∈ (commTreeFiber (Quotient.mk (commTreeSetoid (Fin n)) t)).map
          ⟨Subtype.val, Subtype.val_injective⟩, f t' from
      (Finset.sum_map _ ⟨Subtype.val, Subtype.val_injective⟩ f).symm]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext t'
    simp only [Multiset.mem_toFinset, hmem_iff, Finset.mem_map, Function.Embedding.coeFn_mk,
      commTreeFiber, Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq]
    exact ⟨fun hr => ⟨⟨t', hr.deg_eq⟩, hr, rfl⟩, fun ⟨⟨_, _⟩, hr, h⟩ => h ▸ hr⟩
  rw [hfin_eq, nsmul_eq_mul, MvPolynomial.smul_eq_C_mul]
  congr 1
  induction treeSymmNodes t with
  | zero => simp
  | succ m ihm =>
      rw [pow_succ, Nat.cast_mul, ihm, pow_succ, map_mul]
      congr 1

private theorem evalTree_cd_zBasis (F : Type) [CommSemiring F] {n d : Nat} :
    ∀ (t : LabelTree (Fin n)),
      evalCdTree (fun i =>
          (zBasisMatrix F n d i, (0 : MvPolynomial (Fin (n * d * d)) F))) t =
        (phiCommTree F n d t, 0)
  | .leaf _ => rfl
  | .node l r => by
      dsimp only [evalCdTree, phiCommTree]
      rw [evalTree_cd_zBasis F l, evalTree_cd_zBasis F r]
      ext i j k <;> simp [cMul]

/-- **MRS25 Lemma 1 (`lemma1_commPoly_not_pi_of_Cd`, guarded `[MRS25-E1]`):**
Over any commutative ring/field `F` satisfying **`(2 : F) ≠ 0`**, every nonzero commutative
nonassociative polynomial `f : CommNonAssocPoly F n` of total degree `≤ d` evaluates to a nonzero
coordinate in `C_d(F[Y])`. -/
theorem lemma1_commPoly_not_pi_of_Cd {F : Type} [CommRing F] [IsDomain F]
    (h2 : (2 : F) ≠ 0) {n d : Nat}
    (f : CommNonAssocPoly F n) (hdeg : f.HasDegreeLe d) (hf : f ≠ (0, 0)) :
    let Y : Fin n → CElem (MvPolynomial (Fin (n * algDim d)) F) d :=
      vecToAlgTuple (fun idx => MvPolynomial.X idx)
    ∃ coord : Fin (algDim d),
      algElemToVec (evalPolyInCd MvPolynomial.C f Y) coord ≠ 0 ∧
      (algElemToVec (evalPolyInCd MvPolynomial.C f Y) coord).totalDegree ≤ d := by
  let Y : Fin n → CElem (MvPolynomial (Fin (n * algDim d)) F) d :=
    vecToAlgTuple (fun idx => MvPolynomial.X idx)
  have htd_all : ∀ coord : Fin (algDim d),
      (algElemToVec (evalPolyInCd MvPolynomial.C f Y) coord).totalDegree ≤ d := by
    have ht_1 : ∀ i j k, ((evalPolyInCd MvPolynomial.C f Y).1 i j k).totalDegree ≤ d := fun i j k => by
      simp only [evalPolyInCd, Finsupp.sum]
      refine MvPolynomial.totalDegree_finsetSum_le fun u hu =>
        le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine Quotient.inductionOn u (fun t ht => (totalDegree_evalTree_cd_le F t).1 i j k |>.trans (hdeg _ ht)) hu
    have ht_2 : ((evalPolyInCd MvPolynomial.C f Y).2).totalDegree ≤ d := by
      simp only [evalPolyInCd, Finsupp.sum]
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp) ?_)
      refine MvPolynomial.totalDegree_finsetSum_le fun u hu =>
        le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine Quotient.inductionOn u (fun t ht => (totalDegree_evalTree_cd_le F t).2 |>.trans (hdeg _ ht)) hu
    intro coord; dsimp only [algElemToVec]; split_ifs <;> [exact ht_1 _ _ _; exact ht_2]
  by_cases hc : f.1 ≠ 0
  · refine ⟨⟨(d + 1) * (d + 1) * d, by unfold algDim; omega⟩, ?_, htd_all _⟩
    have hcoeff0 : ((evalPolyInCd MvPolynomial.C f Y).2).coeff 0 = f.1 := by
      have htree0 : ∀ t : LabelTree (Fin n), ((evalCdTree Y t).2).coeff 0 = 0 := fun t => by
        induction t with
        | leaf r =>
            dsimp only [evalCdTree, Y, vecToAlgTuple, vecToAlgElem]
            simp [MvPolynomial.coeff_X]
        | node l r ihl _ =>
            dsimp only [evalCdTree, cMul]
            rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (0, 0)]
            · rw [ihl, zero_mul]
            · intro p hp hne; rw [Finset.mem_antidiagonal] at hp; exfalso; apply hne
              ext x <;> · have hx := congrArg (fun g : Fin (n * algDim d) →₀ ℕ => g x) hp; simp at hx ⊢; omega
            · intro h; exact absurd (Finset.mem_antidiagonal.mpr (zero_add 0)) h
      have hconst : (MvPolynomial.C f.1 : MvPolynomial (Fin (n * algDim d)) F).coeff 0 = f.1 := by
        simp [MvPolynomial.coeff_C]
      have hcoeff_add : ∀ p q : MvPolynomial (Fin (n * algDim d)) F,
          (p + q).coeff 0 = p.coeff 0 + q.coeff 0 := fun p q => by
        simp [Finsupp.coe_add, Pi.add_apply]
      dsimp only [evalPolyInCd]
      rw [hcoeff_add, hconst]
      have hz : (f.2.sum fun u coeff =>
          MvPolynomial.C coeff * (evalCdComm Y u).2).coeff 0 = 0 := by
        simp only [Finsupp.sum, MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun u _ => Quotient.inductionOn u fun t => ?_
        rw [MvPolynomial.coeff_C_mul]
        change f.2 (Quotient.mk (commTreeSetoid (Fin n)) t) * (evalCdTree Y t).2.coeff 0 = 0
        rw [htree0 t, mul_zero]
      rw [hz, add_zero]
    intro h0; apply hc; rw [← hcoeff0]
    have hlast : algElemToVec (evalPolyInCd MvPolynomial.C f Y)
        ⟨(d + 1) * (d + 1) * d, by unfold algDim; omega⟩ =
        (evalPolyInCd MvPolynomial.C f Y).2 := by simp [algElemToVec]
    rw [← hlast, h0]
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  · push Not at hc
    have hp2 : f.2 ≠ 0 := fun h0 => hf (Prod.ext hc h0)
    obtain ⟨u₀, hu₀⟩ := Finsupp.support_nonempty_iff.mpr hp2
    have hu₀_deg : u₀.deg ≤ d := hdeg u₀ hu₀
    have hd_pos : 0 < d := Nat.lt_of_lt_of_le (commTree_one_le_deg u₀) hu₀_deg
    obtain ⟨t₀, ht₀⟩ := Quotient.exists_rep u₀
    have ht₀_deg : t₀.deg ≤ d := by rw [← ht₀] at hu₀_deg; exact hu₀_deg
    have hcoeff_z : (evalYToZ F n d ((evalPolyInCd MvPolynomial.C f Y).1
        ⟨0, Nat.zero_lt_succ d⟩ ⟨u₀.deg, Nat.lt_succ_of_le hu₀_deg⟩ ⟨0, hd_pos⟩)).coeff
          (zMonomExp t₀ ht₀_deg) = f.2 u₀ * (2 : F) ^ treeSymmNodes t₀ := by
      have hev : mapAElem (evalYToZ F n d) (evalPolyInCd MvPolynomial.C f Y) =
          evalPolyInCd MvPolynomial.C f (fun i => (zBasisMatrix F n d i, 0)) := by
        rw [mapAElem_evalPolyInCd]
        congr 1; · ext c; simp [evalYToZ]
        · funext i; exact mapAElem_evalYToZ_Y F i
      have h1 := congrFun (congrFun (congrFun (congrArg Prod.fst hev)
        ⟨0, Nat.zero_lt_succ d⟩) ⟨u₀.deg, Nat.lt_succ_of_le hu₀_deg⟩) ⟨0, hd_pos⟩
      dsimp only [mapAElem] at h1; rw [h1]
      dsimp only [evalPolyInCd, Finsupp.sum]
      rw [MvPolynomial.coeff_sum]
      simp_rw [MvPolynomial.coeff_C_mul]
      have hlub : ∀ u ∈ f.2.support,
          (evalCdComm (fun i => (zBasisMatrix F n d i,
            (0 : MvPolynomial (Fin (n * d * d)) F))) u).1
              ⟨0, Nat.zero_lt_succ d⟩ ⟨u₀.deg, Nat.lt_succ_of_le hu₀_deg⟩ ⟨0, hd_pos⟩ =
          phiComm F n d u ⟨0, Nat.zero_lt_succ d⟩ ⟨u₀.deg, Nat.lt_succ_of_le hu₀_deg⟩ ⟨0, hd_pos⟩ := by
        intro u _; refine Quotient.inductionOn u fun t => ?_
        change (evalCdTree (fun i => (zBasisMatrix F n d i,
            (0 : MvPolynomial (Fin (n * d * d)) F))) t).1
              ⟨0, Nat.zero_lt_succ d⟩ ⟨u₀.deg, Nat.lt_succ_of_le hu₀_deg⟩ ⟨0, hd_pos⟩ =
          phiCommTree F n d t ⟨0, Nat.zero_lt_succ d⟩ ⟨u₀.deg, Nat.lt_succ_of_le hu₀_deg⟩ ⟨0, hd_pos⟩
        rw [evalTree_cd_zBasis]
      rw [Finset.sum_eq_single u₀]
      · have hphi_eq : phiComm F n d u₀ = phiCommTree F n d t₀ := by rw [← ht₀]; rfl
        rw [hlub u₀ hu₀, hphi_eq, claim13_phiComm_entry, MvPolynomial.smul_eq_C_mul,
          MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
        have hfib_sum : (∑ t' ∈ commTreeFiber (Quotient.mk (commTreeSetoid (Fin n)) t₀),
            (phiNonCommTree F n d t'.1 ⟨0, Nat.zero_lt_succ d⟩
              ⟨u₀.deg, Nat.lt_succ_of_le hu₀_deg⟩ ⟨0, hd_pos⟩).coeff
              (zMonomExp t₀ ht₀_deg)) = 1 := by
          have ht₀_mem : (⟨t₀, rfl⟩ : LabelTreeDeg (Fin n)
              (CommTree.deg (Quotient.mk (commTreeSetoid (Fin n)) t₀))) ∈
              commTreeFiber (Quotient.mk (commTreeSetoid (Fin n)) t₀) := by simp [commTreeFiber]
          rw [Finset.sum_eq_single ⟨t₀, rfl⟩]
          · rw [claim11_phiNonComm_entry]
            have hdeg_eq : u₀.deg = t₀.deg := by rw [← ht₀]; rfl
            have hcond0 : (⟨u₀.deg, Nat.lt_succ_of_le hu₀_deg⟩ : Fin (d + 1)).val =
                (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)).val + t₀.deg ∧
                (⟨0, hd_pos⟩ : Fin d).val + treeDepth t₀ ≤ d :=
              ⟨by simp [hdeg_eq], by simpa using le_trans (treeDepth_le_deg t₀) ht₀_deg⟩
            have hsub : (if h : (⟨u₀.deg, Nat.lt_succ_of_le hu₀_deg⟩ : Fin (d + 1)).val =
                (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)).val + t₀.deg ∧
                (⟨0, hd_pos⟩ : Fin d).val + treeDepth t₀ ≤ d then
                zMonomShift F t₀ (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)).val
                  (⟨0, hd_pos⟩ : Fin d).val (by omega) h.2 else 0) =
                MvPolynomial.monomial (zMonomExp t₀ ht₀_deg) 1 :=
              dite_eq_left_of_pos hcond0 (by simpa using zMonomShift_zero_eq_monomial F t₀ ht₀_deg)
            rw [hsub, MvPolynomial.coeff_monomial]; simp
          · intro t' _ hne; rw [claim11_phiNonComm_entry]; split_ifs with hcond
            · have ht'_deg : t'.1.deg ≤ d := by simp at hcond; omega
              have hzt := zMonomShift_zero_eq_monomial F t'.1 ht'_deg
              have hmon : zMonomShift F t'.1 0 0 (by omega) hcond.2 =
                  MvPolynomial.monomial (zMonomExp t'.1 ht'_deg) 1 := by simpa only [Nat.zero_add] using hzt
              rw [hmon, MvPolynomial.coeff_monomial]; split_ifs with hexp
              · exact absurd (Subtype.ext (zMonomExp_injective ht'_deg ht₀_deg hexp)) hne
              · rfl
            · rfl
          · intro h; exact absurd ht₀_mem h
        rw [hfib_sum, mul_one]
      · intro u hu hne; rw [hlub u hu]
        rcases Quotient.exists_rep u with ⟨t, rfl⟩
        change f.2 (Quotient.mk _ t) * (phiCommTree F n d t
          ⟨0, Nat.zero_lt_succ d⟩ ⟨u₀.deg, Nat.lt_succ_of_le hu₀_deg⟩ ⟨0, hd_pos⟩).coeff
            (zMonomExp t₀ ht₀_deg) = 0
        rw [claim13_phiComm_entry, MvPolynomial.smul_eq_C_mul, MvPolynomial.coeff_C_mul,
          MvPolynomial.coeff_sum]
        have hz : (∑ t' ∈ commTreeFiber (Quotient.mk (commTreeSetoid (Fin n)) t),
            (phiNonCommTree F n d t'.1 ⟨0, Nat.zero_lt_succ d⟩
              ⟨u₀.deg, Nat.lt_succ_of_le hu₀_deg⟩ ⟨0, hd_pos⟩).coeff
              (zMonomExp t₀ ht₀_deg)) = 0 := by
          refine Finset.sum_eq_zero fun t' ht' => ?_
          rw [claim11_phiNonComm_entry]; split_ifs with hcond
          · have ht'_deg : t'.1.deg ≤ d := by simp at hcond; omega
            have hzt := zMonomShift_zero_eq_monomial F t'.1 ht'_deg
            have hmon : zMonomShift F t'.1 0 0 (by omega) hcond.2 =
                MvPolynomial.monomial (zMonomExp t'.1 ht'_deg) 1 := by simpa only [Nat.zero_add] using hzt
            rw [hmon, MvPolynomial.coeff_monomial]; split_ifs with hexp
            · exfalso
              have heq_t := zMonomExp_injective ht'_deg ht₀_deg hexp
              have ht₀_fib : (⟨t₀, ht₀ ▸ rfl⟩ : LabelTreeDeg (Fin n) u₀.deg) ∈ commTreeFiber u₀ := by
                simp [commTreeFiber, ht₀]
              exact observation9_commTreeFiber_disjoint hne t' ht' ⟨t₀, ht₀ ▸ rfl⟩ ht₀_fib heq_t
            · rfl
          · rfl
        rw [hz, mul_zero, mul_zero]
      · intro h; exact absurd hu₀ h
    let coord : Fin (algDim d) :=
      ⟨(0 * (d + 1) + u₀.deg) * d + 0, by
        have h1 : 0 * (d + 1) + u₀.deg < (d + 1) * (d + 1) := by nlinarith
        unfold algDim; nlinarith⟩
    refine ⟨coord, ?_, htd_all coord⟩
    have hcoord_eq : algElemToVec (evalPolyInCd MvPolynomial.C f Y) coord =
        (evalPolyInCd MvPolynomial.C f Y).1 ⟨0, Nat.zero_lt_succ d⟩
          ⟨u₀.deg, Nat.lt_succ_of_le hu₀_deg⟩ ⟨0, hd_pos⟩ := by
      have := congrArg (fun a => a.1 ⟨0, Nat.zero_lt_succ d⟩
        ⟨u₀.deg, Nat.lt_succ_of_le hu₀_deg⟩ ⟨0, hd_pos⟩)
        (vecToAlgElem_algElemToVec (evalPolyInCd MvPolynomial.C f Y))
      dsimp only [vecToAlgElem, coord] at this
      exact this
    intro h0
    have hzero_entry : (evalPolyInCd MvPolynomial.C f Y).1 ⟨0, Nat.zero_lt_succ d⟩
        ⟨u₀.deg, Nat.lt_succ_of_le hu₀_deg⟩ ⟨0, hd_pos⟩ = 0 := by
      dsimp only [Y] at hcoord_eq ⊢; rw [← hcoord_eq, h0]
    rw [hzero_entry, map_zero] at hcoeff_z
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hcoeff_z
    have hmul_nz : f.2 u₀ * (2 : F) ^ treeSymmNodes t₀ ≠ 0 := by
      intro hmul0
      rcases mul_eq_zero.mp hmul0 with hfu | hpow
      · exact Finsupp.mem_support_iff.mp hu₀ hfu
      · exact pow_ne_zero (treeSymmNodes t₀) h2 hpow
    exact hmul_nz hcoeff_z.symm

/-- **MRS25 Theorem 2 (`mrs25_thm2_randomized_comm_blackbox_pit`, guarded `[MRS25-E1]`):**
Over any field `[Field F]` with **`(2 : F) ≠ 0`** (`char(F) ≠ 2`) and finite grid `S : Finset F`
with `d < S.card`, any nonzero `f : CommNonAssocPoly F n` of degree `≤ d` vanishes on at most
`d * S.card ^ (n * algDim d - 1)` points of `(S^{algDim d})^n` (`error ≤ d / |S|`), via
`SchwartzZippelPIT.schwartz_zippel_deg_bound`. -/
theorem mrs25_thm2_randomized_comm_blackbox_pit {F : Type} [Field F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) {n d : Nat} (f : CommNonAssocPoly F n) (hdeg : f.HasDegreeLe d)
    (hf : f ≠ (0, 0)) (S : Finset F) (hS : d < S.card) :
    ((gridPoints (n * algDim d) S).filter fun b =>
        evalPolyInCd (RingHom.id F) f (vecToAlgTuple b) = (0, 0)).card ≤
      d * S.card ^ (n * algDim d - 1) ∧
    ∃ b ∈ gridPoints (n * algDim d) S,
      evalPolyInCd (RingHom.id F) f (vecToAlgTuple b) ≠ (0, 0) := by
  obtain ⟨coord, hPnz, hPdeg⟩ := lemma1_commPoly_not_pi_of_Cd h2 f hdeg hf
  exact schwartzZippel_algElem_pit (evalPolyInCd MvPolynomial.C f)
    (evalPolyInCd (RingHom.id F) f) (fun b => by
      rw [mapAElem_evalPolyInCd]; congr 1
      · ext c; simp
      · funext r; dsimp only [vecToAlgTuple, vecToAlgElem, mapAElem]; ext i j k <;> simp)
    coord hPnz hPdeg S hS

end PNP.MRS25NonAssocAlgebraCore
