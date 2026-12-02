/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.FormulaCachingAndFBDDCore
import PNP.LinearAndInputResSeparations
import PNP.OrderedResVsTreeResIncomparability
import PNP.LeastNumberPrincipleSeparations

/-!
# Exponential Separations Across the Formula Caching, Component Caching, and FBDD Hierarchy

This module establishes the three core exponential separations of the Beame–Impagliazzo–Pitassi–
Segerlind (2003/2010) formula-caching proof-complexity hierarchy:

1. **Formula Caching Exponentially Beats Tree-Like Resolution / Uncached DPLL
   (`TreeRes ⊊_p FormulaCache` and `TreeRes ⊊_p FullCache`):**
   On the 2-OR pyramid pebbling contradiction augmented with source-reset clauses
   (`linSepCNF h hh`), we construct an explicit `O(h^2)` syntactic `FormulaCacheProof`
   (`linSepCNF_poly_formulaCache_refutation`, size `≤ 4 * tri h + 1`) by branching on each
   pyramid vertex bottom-up and exploiting canonical residual-CNF merging across all three
   true-vertex assignments `(0, 1)`, `(1, 0)`, and `(1, 1)`. Combined with the unconditional
   `2 ^ (h - 1)` `TreeRes` lower bound (`linSepCNF_exp_treeRes_lower_bound`), this yields
   `treeRes_strictly_below_formulaCache` (`TreeRes ⊊_p FormulaCache`),
   `dpllNoCache_strictly_below_formulaCache`, and `treeRes_strictly_below_fullCache`.
2. **Component Caching Exponentially Beats Pure Syntactic Formula Caching
   (`FormulaCache ⊊_p CompCache`):**
   We construct an explicit polynomial-size CNF family `compSepCNF h hh` coupling each variable
   of `linSepCNF h hh` to two fresh `h × h` positive permutation-grid blocks `PermPos_h`.
   - *Upper bound (`compSepCNF_poly_compCache_refutation`):* A `CompCacheProof` of size
     `≤ 9 * tri h + 5` (`O(h^2)`) branches on each `linSepCNF` variable and immediately discards
     the decoupled satisfiable `PermPos_h` component via `CCNode.compSplit`, preserving exact
     canonical cache hits across `(0, 1)`, `(1, 0)`, and `(1, 1)`.
   - *Lower bound (`compSepCNF_exp_formulaCache_lb`):* For `h = 2 * m` (`m ≥ 2`), every pure
     syntactic `FormulaCacheProof (compSepCNF (2 * m) _)` has size at least `2 ^ m`. First,
     a finite bijection-counting Row/Column Fingerprint Lemma (`permPos_exists_surviving_perm`)
     shows that any proof of size `< Nat.choose (2 * m) m` admits surviving permutation matrix
     assignments `a_Y` on all grid blocks so that every reachable node's canonical residual CNF
     uniquely determines the entire partial assignment `ρ_X` on `linSepCNF`. Second, an
     `f`-driven pebbling adversary using Cook's ray-intersection lemma (`cook_rays_force_card`)
     and `card_xFixed_le` forces `2 ^ (2 * m - 1) ≤ P.size`.
   Combined with `exp_dominates_poly`, this yields `formulaCache_strictly_below_compCache`.
3. **Flexible-Order FBDD / Formula Caching Exponentially Beats Fixed-Order `OrderedRes`
   (`OrderedRes ⊊_p FBDD`):**
   Combining `fbdd_p_simulates_orderedRes` and `formulaCache_p_simulates_treeRes` with
   `orderedRes_not_p_simulates_treeRes` (`orderedSepCNF`) establishes `orderedRes_strictly_below_fbdd`
   and `orderedRes_not_p_simulates_formulaCache`.
-/

namespace PNP.BIPSFormulaCachingSeparations

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution
open PNP.DAGResolutionWidthSize hiding negLit
open PNP.BussFregePHP (PSimulates cnfSize treeResSystem exp_dominates_poly cnfSize_le
  cnfSize_append)
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem)
open PNP.TC0Frege (PSimulates.refl PSimulates.trans)
open PNP.RegularResAndROBP hiding treeResSystem
open PNP.SubResolutionHierarchyCore (orderedResSystem)
open PNP.OrderedResVsTreeResIncomparability (orderedRes_not_p_simulates_treeRes
  treeRes_not_p_simulates_orderedRes orderedSepCNF orderedSepCNF_poly_treeRes_refutation
  orderedSepCNF_all_order_orderedRes_lb)
open PNP.LeastNumberPrincipleSeparations (lnpCNF lnpSearchROBP lnpSearchROBP_size_le
  lnpCNF_exp_treeRes_lower_bound)
open PNP.LinearAndInputResSeparations (pyrVert orPairClause xorBitLit pebOrPropClause
  pebOrVertexClauses pebOrSinkClauses pebOrCNF resetToSourceClause resetToSourceClauses
  linSepCNF cnfSize_linSepCNF_le linSepCNF_exp_treeRes_lower_bound)
open PNP.FormulaCachingAndFBDDCore

/-! ## Section 1: `TreeRes ⊊_p FormulaCache` via Bottom-Up Caching on `linSepCNF` -/

private abbrev Tri (h : Nat) : Nat := PNP.TreeCPDensityCore.tri h

private theorem tri_le_sq (h : Nat) : Tri h ≤ (h + 1) * (h + 1) := by
  induction h with
  | zero => simp [Tri, PNP.TreeCPDensityCore.tri]
  | succ k ih =>
      have hs : Tri (k + 1) = Tri k + (k + 1) := PNP.TreeCPDensityCore.tri_succ k
      rw [hs]
      have h1 : (k + 1) * (k + 1) + (k + 1) ≤ (k + 1 + 1) * (k + 1 + 1) := by nlinarith
      omega

private theorem xorVarX_ne_xorVarY {G : PNP.PebDAG} (u v : Fin G.numVerts) :
    PNP.xorVarX u ≠ PNP.xorVarY v := by
  intro heq
  have hval := congrArg Fin.val heq
  dsimp only [PNP.xorVarX, PNP.xorVarY] at hval
  omega

private def pyrVarX (h : Nat) (v : Fin (Tri h)) : Fin (2 * Tri h) :=
  ⟨2 * v.val, by omega⟩

private def pyrVarY (h : Nat) (v : Fin (Tri h)) : Fin (2 * Tri h) :=
  ⟨2 * v.val + 1, by omega⟩

private theorem pyrVarX_eq {h : Nat} {hh : 1 ≤ h} (v : Fin (Tri h)) :
    PNP.xorVarX (G := PNP.pyrPebDAG h hh) v = pyrVarX h v := rfl

private theorem pyrVarY_eq {h : Nat} {hh : 1 ≤ h} (v : Fin (Tri h)) :
    PNP.xorVarY (G := PNP.pyrPebDAG h hh) v = pyrVarY h v := rfl

private theorem pyrVarX_ne_pyrVarY {h : Nat} (u v : Fin (Tri h)) :
    pyrVarX h u ≠ pyrVarY h v := by
  intro heq; have := congrArg Fin.val heq; dsimp only [pyrVarX, pyrVarY] at this; omega

private theorem pyrVarX_inj {h : Nat} {u v : Fin (Tri h)} (he : pyrVarX h u = pyrVarX h v) :
    u = v := by
  apply Fin.ext; have := congrArg Fin.val he; dsimp only [pyrVarX] at this; omega

private theorem pyrVarY_inj {h : Nat} {u v : Fin (Tri h)} (he : pyrVarY h u = pyrVarY h v) :
    u = v := by
  apply Fin.ext; have := congrArg Fin.val he; dsimp only [pyrVarY] at this; omega

/-- Canonical partial assignment for stage `k ≤ Tri h` of the bottom-up formula-caching
refutation of `linSepCNF h hh`: sets `(x_v, y_v) = (true, false)` for every vertex `v < k`
and leaves every vertex `v ≥ k` unassigned. -/
def linStageAssign (h : Nat) (k : Nat) : PartialAssign (2 * Tri h) :=
  fun var =>
    if var.val / 2 < k then
      some (decide (var.val % 2 = 0))
    else
      none

private theorem linStageAssign_zero (h : Nat) :
    linStageAssign h 0 = emptyAssign (2 * Tri h) := by
  funext var
  dsimp only [linStageAssign, emptyAssign]
  simp

private theorem linStageAssign_pyrVarX {h : Nat} (k : Nat) (v : Fin (Tri h)) :
    linStageAssign h k (pyrVarX h v) = if v.val < k then some true else none := by
  dsimp only [linStageAssign, pyrVarX]
  have hdiv : (2 * v.val) / 2 = v.val := by omega
  have hmod : (2 * v.val) % 2 = 0 := by omega
  rw [hdiv, hmod]
  rfl

private theorem linStageAssign_pyrVarY {h : Nat} (k : Nat) (v : Fin (Tri h)) :
    linStageAssign h k (pyrVarY h v) = if v.val < k then some false else none := by
  dsimp only [linStageAssign, pyrVarY]
  have hdiv : (2 * v.val + 1) / 2 = v.val := by omega
  have hmod : (2 * v.val + 1) % 2 = 1 := by omega
  rw [hdiv, hmod]
  rfl

/-- Canonical residual CNF of `linSepCNF h hh` at stage `k ≤ Tri h`. -/
def linStageF (h : Nat) (hh : 1 ≤ h) (k : Nat) : CNF (2 * Tri h) :=
  residualUnderPartial (linSepCNF h hh) (linStageAssign h k)

/-- Extending `linStageAssign h k` on vertex `v = ⟨k, hk⟩` with `(bx, by_)`. -/
def linStageExt (h : Nat) (k : Nat) (hk : k < Tri h) (bx by_ : Bool) :
    PartialAssign (2 * Tri h) :=
  assignSet (assignSet (linStageAssign h k) (pyrVarX h ⟨k, hk⟩) bx) (pyrVarY h ⟨k, hk⟩) by_

private theorem linStageExt_true_false_eq_succ (h : Nat) (k : Nat) (hk : k < Tri h) :
    linStageExt h k hk true false = linStageAssign h (k + 1) := by
  funext var
  dsimp only [linStageExt]
  by_cases hy : var = pyrVarY h ⟨k, hk⟩
  · subst hy
    rw [assignSet_self]
    dsimp only [linStageAssign, pyrVarY]
    have h1 : (2 * k + 1) / 2 < k + 1 := by omega
    have h2 : (2 * k + 1) % 2 = 1 := by omega
    simp only [h1, h2, ↓reduceIte]; rfl
  · rw [assignSet_ne _ hy]
    by_cases hx : var = pyrVarX h ⟨k, hk⟩
    · subst hx
      rw [assignSet_self]
      dsimp only [linStageAssign, pyrVarX]
      have h1 : (2 * k) / 2 < k + 1 := by omega
      have h2 : (2 * k) % 2 = 0 := by omega
      simp only [h1, h2, ↓reduceIte]; rfl
    · rw [assignSet_ne _ hx]
      have hne : var.val / 2 ≠ k := by
        intro hdiv
        by_cases hm : var.val % 2 = 0
        · exact hx (Fin.ext (by dsimp only [pyrVarX]; omega))
        · exact hy (Fin.ext (by dsimp only [pyrVarY]; omega))
      dsimp only [linStageAssign]
      by_cases hlt : var.val / 2 < k
      · have hlt1 : var.val / 2 < k + 1 := by omega
        simp only [hlt, hlt1, ↓reduceIte]
      · have hge1 : ¬ (var.val / 2 < k + 1) := by omega
        simp only [hlt, hge1, ↓reduceIte]

private theorem linStageExt_eq_on_other {h : Nat} {k : Nat} {hk : k < Tri h}
    (bx by_ : Bool) {var : Fin (2 * Tri h)}
    (hneX : var ≠ pyrVarX h ⟨k, hk⟩) (hneY : var ≠ pyrVarY h ⟨k, hk⟩) :
    linStageExt h k hk bx by_ var = linStageAssign h k var := by
  dsimp only [linStageExt]
  rw [assignSet_ne _ hneY, assignSet_ne _ hneX]

private theorem linStageExt_on_x {h : Nat} {k : Nat} {hk : k < Tri h} (bx by_ : Bool) :
    linStageExt h k hk bx by_ (pyrVarX h ⟨k, hk⟩) = some bx := by
  dsimp only [linStageExt]
  rw [assignSet_ne _ (pyrVarX_ne_pyrVarY _ _), assignSet_self]

private theorem linStageExt_on_y {h : Nat} {k : Nat} {hk : k < Tri h} (bx by_ : Bool) :
    linStageExt h k hk bx by_ (pyrVarY h ⟨k, hk⟩) = some by_ := by
  dsimp only [linStageExt]
  rw [assignSet_self]

private theorem mem_linSepCNF_cases {h : Nat} {hh : 1 ≤ h} {c : Clause (2 * Tri h)}
    (hc : c ∈ linSepCNF h hh) :
    (∃ v : Fin (Tri h), (PNP.pyrPebDAG h hh).parents v = none ∧
      c = orPairClause (G := PNP.pyrPebDAG h hh) v) ∨
    (∃ (v u w : Fin (Tri h)) (au aw : Bool),
      (PNP.pyrPebDAG h hh).parents v = some (u, w) ∧
      c = pebOrPropClause (G := PNP.pyrPebDAG h hh) u w v au aw) ∨
    c = [⟨pyrVarX h (PNP.pyrPebDAG h hh).sink, false⟩] ∨
    c = [⟨pyrVarY h (PNP.pyrPebDAG h hh).sink, false⟩] ∨
    (∃ (v : Fin (Tri h)) (sc : Fin h) (b : Bool),
      c = resetToSourceClause h hh v sc b) := by
  rcases List.mem_append.mp hc with hpeb | hres
  · rcases List.mem_append.mp hpeb with hv | hsink
    · obtain ⟨v, _, hvc⟩ := List.mem_flatMap.mp hv
      dsimp only [pebOrVertexClauses] at hvc
      rcases hpar : (PNP.pyrPebDAG h hh).parents v with _ | ⟨u, w⟩
      · rw [hpar] at hvc
        exact Or.inl ⟨v, hpar, List.mem_singleton.mp hvc⟩
      · rw [hpar] at hvc
        rcases List.mem_cons.mp hvc with rfl | h1
        · exact Or.inr (Or.inl ⟨v, u, w, false, false, hpar, rfl⟩)
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact Or.inr (Or.inl ⟨v, u, w, false, true, hpar, rfl⟩)
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact Or.inr (Or.inl ⟨v, u, w, true, false, hpar, rfl⟩)
            · exact Or.inr (Or.inl ⟨v, u, w, true, true, hpar, List.mem_singleton.mp h3⟩)
    · dsimp only [pebOrSinkClauses] at hsink
      rcases List.mem_cons.mp hsink with rfl | h1
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (List.mem_singleton.mp h1))))
  · obtain ⟨v, _, hrv⟩ := List.mem_flatMap.mp hres
    obtain ⟨sc, _, hrsc⟩ := List.mem_flatMap.mp hrv
    rcases List.mem_cons.mp hrsc with rfl | h1
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨v, sc, false, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨v, sc, true, List.mem_singleton.mp h1⟩)))

private theorem propClause_mem_linSep_pub {h : Nat} {hh : 1 ≤ h} {u w v : Fin (Tri h)}
    (hp : (PNP.pyrPebDAG h hh).parents v = some (u, w)) (au aw : Bool) :
    pebOrPropClause (G := PNP.pyrPebDAG h hh) u w v au aw ∈ linSepCNF h hh := by
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨v, List.mem_finRange v, ?_⟩))
  dsimp only [pebOrVertexClauses]; rw [hp]
  cases au <;> cases aw <;> simp

private theorem orPairClause_mem_linSep_pub {h : Nat} {hh : 1 ≤ h} {v : Fin (Tri h)}
    (hp : (PNP.pyrPebDAG h hh).parents v = none) :
    orPairClause (G := PNP.pyrPebDAG h hh) v ∈ linSepCNF h hh := by
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨v, List.mem_finRange v, ?_⟩))
  dsimp only [pebOrVertexClauses]; rw [hp]; exact List.mem_cons_self

private theorem resetClause_mem_linSep_pub {h : Nat} {hh : 1 ≤ h}
    (v : Fin (Tri h)) (sc : Fin h) (b : Bool) :
    resetToSourceClause h hh v sc b ∈ linSepCNF h hh := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨v, List.mem_finRange v, ?_⟩)
  refine List.mem_flatMap.mpr ⟨sc, List.mem_finRange sc, ?_⟩
  cases b <;> simp

private theorem sinkX_mem_linSep_pub (h : Nat) (hh : 1 ≤ h) :
    [⟨pyrVarX h (PNP.pyrPebDAG h hh).sink, false⟩] ∈ linSepCNF h hh :=
  List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)

private theorem sinkY_mem_linSep_pub (h : Nat) (hh : 1 ≤ h) :
    [⟨pyrVarY h (PNP.pyrPebDAG h hh).sink, false⟩] ∈ linSepCNF h hh :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))

private theorem xorBitLit_eq_pyr {h : Nat} {hh : 1 ≤ h} (v : Fin (Tri h)) (b s : Bool) :
    xorBitLit (G := PNP.pyrPebDAG h hh) v b s = ⟨if b then pyrVarY h v else pyrVarX h v, s⟩ := by
  cases b <;> rfl

/-- **Canonical 3-Way Merge Lemma for `linSepCNF h hh`:**
for every non-sink vertex `k < Tri h - 1` and every `(bx, by_) ∈ {(0, 1), (1, 0), (1, 1)}`,
extending `linStageAssign h k` by `(x_k, y_k) = (bx, by_)` produces the **exact same**
canonical residual CNF `linStageF h hh (k + 1)`. -/
theorem linStageExt_residual_eq_succ (h : Nat) (hh : 1 ≤ h) (k : Nat) (hk : k + 1 < Tri h)
    (bx by_ : Bool) (hor : bx = true ∨ by_ = true) :
    residualUnderPartial (linSepCNF h hh) (linStageExt h k (by omega) bx by_) =
      linStageF h hh (k + 1) := by
  have hkLt : k < Tri h := by omega
  let G := PNP.pyrPebDAG h hh
  let vk : Fin (Tri h) := ⟨k, hkLt⟩
  dsimp only [linStageF]; rw [← linStageExt_true_false_eq_succ h k hkLt]
  have hone : ∀ (b1x b1y b2x b2y : Bool), (b1x = true ∨ b1y = true) → (b2x = true ∨ b2y = true) →
      ∀ c', c' ∈ residualUnderPartial (linSepCNF h hh) (linStageExt h k hkLt b1x b1y) →
        c' ∈ residualUnderPartial (linSepCNF h hh) (linStageExt h k hkLt b2x b2y) := by
    intro b1x b1y b2x b2y h1 h2 c' hc'
    let ρ₁ := linStageExt h k hkLt b1x b1y
    let ρ₂ := linStageExt h k hkLt b2x b2y
    obtain ⟨c, hcMem, hns, rfl⟩ := mem_residualUnderPartial_iff.mp hc'
    have hsame : ∀ (v : Fin (2 * Tri h)), v ≠ pyrVarX h vk → v ≠ pyrVarY h vk → ρ₁ v = ρ₂ v := fun v hx hy => by
      dsimp only [ρ₁, ρ₂]; rw [linStageExt_eq_on_other b1x b1y hx hy, linStageExt_eq_on_other b2x b2y hx hy]
    have hno_vk : ∀ (c0 : Clause (2 * Tri h)), (∀ l ∈ c0, l.var ≠ pyrVarX h vk ∧ l.var ≠ pyrVarY h vk) →
        c0 ∈ linSepCNF h hh → (∀ l ∈ c0, ρ₁ l.var ≠ some l.sign) →
        c0.filter (fun l => !(l.falsifiedBy ρ₁)) ∈ residualUnderPartial (linSepCNF h hh) ρ₂ :=
      fun c0 hd hm hn => mem_residualUnderPartial_iff.mpr ⟨c0, hm,
        fun l hl => (hsame l.var (hd l hl).1 (hd l hl).2) ▸ hn l hl,
        List.filter_congr fun l hl => by dsimp only [Lit.falsifiedBy]; rw [hsame l.var (hd l hl).1 (hd l hl).2]⟩
    obtain ⟨b2, hb2⟩ : ∃ b : Bool, ρ₂ (if b then pyrVarY h vk else pyrVarX h vk) = some true := by
      rcases h2 with rfl | rfl
      · exact ⟨false, linStageExt_on_x true b2y⟩
      · exact ⟨true, linStageExt_on_y b2x true⟩
    have hsat1 : ¬ (ρ₁ (pyrVarX h vk) ≠ some true ∧ ρ₁ (pyrVarY h vk) ≠ some true) := fun ⟨hnx, hny⟩ => by
      rcases h1 with rfl | rfl
      · exact hnx (linStageExt_on_x true b1y)
      · exact hny (linStageExt_on_y b1x true)
    have hneP : ∀ (z : Fin (Tri h)) (az : Bool), z ≠ vk →
        (if az then pyrVarY h z else pyrVarX h z) ≠ pyrVarX h vk ∧
        (if az then pyrVarY h z else pyrVarX h z) ≠ pyrVarY h vk := fun z az hne => by
      cases az <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact ⟨fun h0 => hne (pyrVarX_inj h0), pyrVarX_ne_pyrVarY z vk⟩
      · exact ⟨fun h0 => pyrVarX_ne_pyrVarY vk z h0.symm, fun h0 => hne (pyrVarY_inj h0)⟩
    have hdrop : ∀ (az : Bool), ρ₁ (if az then pyrVarY h vk else pyrVarX h vk) ≠ some false →
        Lit.falsifiedBy ρ₁ ⟨if az then pyrVarY h vk else pyrVarX h vk, false⟩ = true ∧
        Lit.falsifiedBy ρ₂ ⟨if b2 then pyrVarY h vk else pyrVarX h vk, false⟩ = true ∧
        ρ₂ (if b2 then pyrVarY h vk else pyrVarX h vk) ≠ some false := fun az hnz => by
      have h1T : ρ₁ (if az then pyrVarY h vk else pyrVarX h vk) = some true := by
        cases az <;> simp only [Bool.false_eq_true, ↓reduceIte, ρ₁, vk] at hnz ⊢
        · rw [linStageExt_on_x] at hnz ⊢; cases b1x; exact False.elim (hnz rfl); rfl
        · rw [linStageExt_on_y] at hnz ⊢; cases b1y; exact False.elim (hnz rfl); rfl
      exact ⟨by dsimp only [Lit.falsifiedBy]; rw [h1T]; rfl,
        by dsimp only [Lit.falsifiedBy]; rw [hb2]; rfl, by rw [hb2]; intro h0; cases h0⟩
    have hparent_ns : ∀ (z : Fin (Tri h)) (az : Bool),
        ρ₁ (if az then pyrVarY h z else pyrVarX h z) ≠ some false →
        let az' := if z = vk then b2 else az
        ρ₂ (if az' then pyrVarY h z else pyrVarX h z) ≠ some false ∧
        (if (!Lit.falsifiedBy ρ₂ ⟨if az' then pyrVarY h z else pyrVarX h z, false⟩) = true
          then [Lit.mk (if az' then pyrVarY h z else pyrVarX h z) false] else []) =
        (if (!Lit.falsifiedBy ρ₁ ⟨if az then pyrVarY h z else pyrVarX h z, false⟩) = true
          then [Lit.mk (if az then pyrVarY h z else pyrVarX h z) false] else []) := fun z az hnz => by
      by_cases hz : z = vk
      · subst hz; have hd := hdrop az hnz
        simp only [↓reduceIte]; exact ⟨hd.2.2, by rw [hd.1, hd.2.1]; rfl⟩
      · simp only [hz, ↓reduceIte]
        have hs := hsame _ (hneP z az hz).1 (hneP z az hz).2
        have hfeq : Lit.falsifiedBy ρ₂ ⟨if az then pyrVarY h z else pyrVarX h z, false⟩ =
            Lit.falsifiedBy ρ₁ ⟨if az then pyrVarY h z else pyrVarX h z, false⟩ := by
          dsimp only [Lit.falsifiedBy]; rw [hs]
        exact ⟨hs ▸ hnz, by rw [hfeq]⟩
    have hcons_app : ∀ {α : Type} (b1 b2 : Bool) (x1 x2 : α) (t1 t2 : List α),
        (if b1 = true then [x1] else []) = (if b2 = true then [x2] else []) → t1 = t2 →
        (if b1 = true then x1 :: t1 else t1) = (if b2 = true then x2 :: t2 else t2) := fun b1 b2 _ _ _ _ h12 ht => by
      subst ht; cases b1 <;> cases b2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at h12 ⊢
      · cases h12
      · cases h12
      · cases h12; rfl
    have hneSink : G.sink ≠ vk := fun hs => by
      have := congrArg Fin.val hs; dsimp only [G, PNP.pyrPebDAG, vk, Tri] at this hk; omega
    rcases mem_linSepCNF_cases hcMem with
      ⟨v, hpar, rfl⟩ | ⟨v, u, w, au, aw, hpar, rfl⟩ | rfl | rfl | ⟨v, sc, b, rfl⟩
    · by_cases hvv : v = vk
      · subst hvv
        exact False.elim (hsat1 ⟨hns _ List.mem_cons_self, hns _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
      · exact hno_vk _ (fun l hl => (List.mem_cons.mp hl).elim (fun h0 => h0 ▸ hneP v false hvv)
          (fun h1 => (List.mem_singleton.mp h1) ▸ hneP v true hvv)) hcMem hns
    · by_cases hvv : v = vk
      · subst hvv
        exact False.elim (hsat1 ⟨hns _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
          hns _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))⟩)
      · let au' := if u = vk then b2 else au; let aw' := if w = vk then b2 else aw
        have hu1 := hparent_ns u au (by have := hns _ List.mem_cons_self; rwa [xorBitLit_eq_pyr] at this)
        have hw1 := hparent_ns w aw
          (by have := hns _ (List.mem_cons_of_mem _ List.mem_cons_self); rwa [xorBitLit_eq_pyr] at this)
        have hsx := hsame (pyrVarX h v) (hneP v false hvv).1 (hneP v false hvv).2
        have hsy := hsame (pyrVarY h v) (hneP v true hvv).1 (hneP v true hvv).2
        refine mem_residualUnderPartial_iff.mpr ⟨pebOrPropClause (G := G) u w v au' aw',
          propClause_mem_linSep_pub hpar au' aw', fun l hl => ?_, ?_⟩
        · rcases List.mem_cons.mp hl with rfl | hl1
          · rw [xorBitLit_eq_pyr]; exact hu1.1
          · rcases List.mem_cons.mp hl1 with rfl | hl2
            · rw [xorBitLit_eq_pyr]; exact hw1.1
            · rcases List.mem_cons.mp hl2 with rfl | hl3
              · dsimp only [ρ₂] at hsx ⊢; rw [pyrVarX_eq, ← hsx]
                exact hns _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
              · rcases List.mem_singleton.mp hl3 with rfl
                dsimp only [ρ₂] at hsy ⊢; rw [pyrVarY_eq, ← hsy]
                exact hns _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ List.mem_cons_self)))
        · symm
          change List.filter (fun (l : Lit (2 * Tri h)) => !(l.falsifiedBy ρ₂))
              [⟨if au' then pyrVarY h u else pyrVarX h u, false⟩,
               ⟨if aw' then pyrVarY h w else pyrVarX h w, false⟩, ⟨pyrVarX h v, true⟩, ⟨pyrVarY h v, true⟩] =
            List.filter (fun (l : Lit (2 * Tri h)) => !(l.falsifiedBy ρ₁))
              [⟨if au then pyrVarY h u else pyrVarX h u, false⟩,
               ⟨if aw then pyrVarY h w else pyrVarX h w, false⟩, ⟨pyrVarX h v, true⟩, ⟨pyrVarY h v, true⟩]
          simp only [List.filter_cons, List.filter_nil]
          have h3f : Lit.falsifiedBy ρ₂ ⟨pyrVarX h v, true⟩ = Lit.falsifiedBy ρ₁ ⟨pyrVarX h v, true⟩ := by
            dsimp only [Lit.falsifiedBy]; rw [hsx]
          have h4f : Lit.falsifiedBy ρ₂ ⟨pyrVarY h v, true⟩ = Lit.falsifiedBy ρ₁ ⟨pyrVarY h v, true⟩ := by
            dsimp only [Lit.falsifiedBy]; rw [hsy]
          refine hcons_app _ _ _ _ _ _ hu1.2 (hcons_app _ _ _ _ _ _ hw1.2 ?_); rw [h3f, h4f]
    · exact hno_vk _ (fun l hl => (List.mem_singleton.mp hl) ▸ hneP G.sink false hneSink) hcMem hns
    · exact hno_vk _ (fun l hl => (List.mem_singleton.mp hl) ▸ hneP G.sink true hneSink) hcMem hns
    · let sv : Fin (Tri h) := pyrVert h hh (h - 1) sc.val (by omega) (by omega)
      by_cases hsv : sv = vk
      · exact False.elim (hsat1
          ⟨by have := hns ⟨pyrVarX h sv, true⟩ (List.mem_cons_of_mem _ List.mem_cons_self); rwa [hsv] at this,
           by have := hns ⟨pyrVarY h sv, true⟩
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)); rwa [hsv] at this⟩)
      · by_cases hvv : v = vk
        · subst hvv
          have hd := hdrop b (by have := hns _ List.mem_cons_self; rwa [xorBitLit_eq_pyr] at this)
          have hsx := hsame (pyrVarX h sv) (hneP sv false hsv).1 (hneP sv false hsv).2
          have hsy := hsame (pyrVarY h sv) (hneP sv true hsv).1 (hneP sv true hsv).2
          refine mem_residualUnderPartial_iff.mpr
            ⟨resetToSourceClause h hh vk sc b2, resetClause_mem_linSep_pub vk sc b2, fun l hl => ?_, ?_⟩
          · rcases List.mem_cons.mp hl with rfl | hl1
            · rw [xorBitLit_eq_pyr]; exact hd.2.2
            · rcases List.mem_cons.mp hl1 with rfl | hl2
              · dsimp only [ρ₂] at hsx ⊢; rw [pyrVarX_eq, ← hsx]
                exact hns _ (List.mem_cons_of_mem _ List.mem_cons_self)
              · rcases List.mem_singleton.mp hl2 with rfl
                dsimp only [ρ₂] at hsy ⊢; rw [pyrVarY_eq, ← hsy]
                exact hns _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          · symm
            change List.filter (fun (l : Lit (2 * Tri h)) => !(l.falsifiedBy ρ₂))
                [⟨if b2 then pyrVarY h vk else pyrVarX h vk, false⟩, ⟨pyrVarX h sv, true⟩, ⟨pyrVarY h sv, true⟩] =
              List.filter (fun (l : Lit (2 * Tri h)) => !(l.falsifiedBy ρ₁))
                [⟨if b then pyrVarY h vk else pyrVarX h vk, false⟩, ⟨pyrVarX h sv, true⟩, ⟨pyrVarY h sv, true⟩]
            have h3f : Lit.falsifiedBy ρ₂ ⟨pyrVarX h sv, true⟩ = Lit.falsifiedBy ρ₁ ⟨pyrVarX h sv, true⟩ := by
              dsimp only [Lit.falsifiedBy]; rw [hsx]
            have h4f : Lit.falsifiedBy ρ₂ ⟨pyrVarY h sv, true⟩ = Lit.falsifiedBy ρ₁ ⟨pyrVarY h sv, true⟩ := by
              dsimp only [Lit.falsifiedBy]; rw [hsy]
            simp only [List.filter_cons, List.filter_nil]; rw [hd.1, hd.2.1, h3f, h4f]; rfl
        · refine hno_vk _ (fun l hl => ?_) hcMem hns
          rcases List.mem_cons.mp hl with rfl | hl1
          · rw [xorBitLit_eq_pyr]; exact hneP v b hvv
          · exact (List.mem_cons.mp hl1).elim (fun h0 => h0 ▸ hneP sv false hsv)
              (fun h1 => (List.mem_singleton.mp h1) ▸ hneP sv true hsv)
  refine canonCNF_eq_iff.mpr fun c' =>
    (mem_canonCNF_iff.symm.trans ⟨hone bx by_ true false hor (Or.inl rfl) c',
      hone true false bx by_ (Or.inl rfl) hor c'⟩).trans mem_canonCNF_iff

/-- Every stage `k < Tri h` exposes the pair disjunction `[x_k, y_k]` in `linStageF h hh k`,
so setting `(x_k, y_k) = (false, false)` yields the empty clause `[]`. -/
theorem linStageExt_false_false_empty (h : Nat) (hh : 1 ≤ h) (k : Nat) (hk : k < Tri h) :
    [] ∈ residualUnderPartial (linSepCNF h hh) (linStageExt h k hk false false) := by
  let G := PNP.pyrPebDAG h hh; let vk : Fin (Tri h) := ⟨k, hk⟩; let ρ := linStageExt h k hk false false
  rcases hpar : G.parents vk with _ | ⟨u, w⟩
  · refine mem_residualUnderPartial_iff.mpr
      ⟨orPairClause (G := G) vk, orPairClause_mem_linSep_pub hpar, fun l hl => ?_, ?_⟩
    · rcases List.mem_cons.mp hl with rfl | hl1
      · rw [pyrVarX_eq, linStageExt_on_x]; intro h0; cases h0
      · rcases List.mem_singleton.mp hl1 with rfl; rw [pyrVarY_eq, linStageExt_on_y]; intro h0; cases h0
    · change ([] : Clause (2 * Tri h)) = List.filter (fun l => !(l.falsifiedBy ρ))
        [⟨pyrVarX h vk, true⟩, ⟨pyrVarY h vk, true⟩]
      simp only [List.filter_cons, List.filter_nil, Lit.falsifiedBy, ρ, vk, linStageExt_on_x, linStageExt_on_y]; rfl
  · obtain ⟨hu, hw⟩ := G.acyclic vk u w hpar
    have hρp : ∀ z : Fin (Tri h), z.val < k → ρ (pyrVarX h z) = some true := fun z hz => by
      dsimp only [ρ]
      have hneX : pyrVarX h z ≠ pyrVarX h vk := fun he => by
        have := congrArg Fin.val (pyrVarX_inj he); dsimp only [vk] at this; omega
      rw [linStageExt_eq_on_other false false hneX (pyrVarX_ne_pyrVarY z vk), linStageAssign_pyrVarX k z]
      simp only [hz, ↓reduceIte]
    have hρu := hρp u hu; have hρw := hρp w hw
    refine mem_residualUnderPartial_iff.mpr ⟨pebOrPropClause (G := G) u w vk false false,
      propClause_mem_linSep_pub hpar false false, fun l hl => ?_, ?_⟩
    · rcases List.mem_cons.mp hl with rfl | hl1
      · change ρ (pyrVarX h u) ≠ some false; rw [hρu]; intro h0; cases h0
      · rcases List.mem_cons.mp hl1 with rfl | hl2
        · change ρ (pyrVarX h w) ≠ some false; rw [hρw]; intro h0; cases h0
        · rcases List.mem_cons.mp hl2 with rfl | hl3
          · dsimp only [vk]; rw [pyrVarX_eq, linStageExt_on_x]; intro h0; cases h0
          · rcases List.mem_singleton.mp hl3 with rfl
            dsimp only [vk]; rw [pyrVarY_eq, linStageExt_on_y]; intro h0; cases h0
    · change ([] : Clause (2 * Tri h)) = List.filter (fun l => !(l.falsifiedBy ρ))
        [⟨pyrVarX h u, false⟩, ⟨pyrVarX h w, false⟩, ⟨pyrVarX h vk, true⟩, ⟨pyrVarY h vk, true⟩]
      simp only [List.filter_cons, List.filter_nil, Lit.falsifiedBy, hρu, hρw, ρ, vk,
        linStageExt_on_x, linStageExt_on_y]; rfl

/-- Bottom-up `FCNode` DAG builder for `linSepCNF h hh`, starting from the sink stage `Tri h - 1`
and descending back to stage `0`. -/
def linSepFCNodesAux (h : Nat) (hh : 1 ≤ h) : (rem : Nat) → rem < Tri h → List (FCNode (2 * Tri h))
  | 0, h0 =>
      let N := Tri h
      have hNpos : 1 ≤ N := PNP.TreeCPDensityCore.tri_pos hh
      let k := N - 1
      have hk : k < N := by omega
      let G := PNP.pyrPebDAG h hh
      let vk : Fin (Tri h) := ⟨k, hk⟩
      let xV := pyrVarX h vk
      let yV := pyrVarY h vk
      let Fk := linStageF h hh k
      let F0 := canonRestrictCNF Fk ⟨xV, false⟩
      let F1 := canonRestrictCNF Fk ⟨xV, true⟩
      let F00 := canonRestrictCNF F0 ⟨yV, false⟩
      let F01 := canonRestrictCNF F0 ⟨yV, true⟩
      [.emptyClause F00, .emptyClause F01, .branch F0 yV 0 1, .emptyClause F1, .branch Fk xV 2 3]
  | rem + 1, hrem =>
      let sub := linSepFCNodesAux h hh rem (by omega)
      let nextIdx := sub.length - 1
      let N := Tri h
      let k := N - 1 - (rem + 1)
      have hk : k < N := by omega
      let G := PNP.pyrPebDAG h hh
      let vk : Fin (Tri h) := ⟨k, hk⟩
      let xV := pyrVarX h vk
      let yV := pyrVarY h vk
      let Fk := linStageF h hh k
      let F0 := canonRestrictCNF Fk ⟨xV, false⟩
      let F1 := canonRestrictCNF Fk ⟨xV, true⟩
      let F00 := canonRestrictCNF F0 ⟨yV, false⟩
      let idx00 := sub.length
      let idx0 := sub.length + 1
      let idx1 := sub.length + 2
      sub ++ [.emptyClause F00, .branch F0 yV idx00 nextIdx,
              .branch F1 yV nextIdx nextIdx, .branch Fk xV idx0 idx1]

private theorem linStage_sink_empty (h : Nat) (hh : 1 ≤ h) :
    let k := Tri h - 1
    let vk : Fin (Tri h) := ⟨k, by have h1 : 1 ≤ Tri h := PNP.TreeCPDensityCore.tri_pos hh; omega⟩
    let xV := pyrVarX h vk
    let yV := pyrVarY h vk
    [] ∈ canonRestrictCNF (canonRestrictCNF (linStageF h hh k) ⟨xV, false⟩) ⟨yV, false⟩ ∧
    [] ∈ canonRestrictCNF (canonRestrictCNF (linStageF h hh k) ⟨xV, false⟩) ⟨yV, true⟩ ∧
    [] ∈ canonRestrictCNF (linStageF h hh k) ⟨xV, true⟩ := by
  have hNpos : 1 ≤ Tri h := PNP.TreeCPDensityCore.tri_pos hh
  let k := Tri h - 1
  have hk : k < Tri h := by omega
  let G := PNP.pyrPebDAG h hh
  let vk : Fin (Tri h) := ⟨k, hk⟩
  let xV := pyrVarX h vk
  let yV := pyrVarY h vk
  have hvkSink : vk = G.sink := Fin.ext rfl
  have hnoneX : linStageAssign h k xV = none := by rw [linStageAssign_pyrVarX k vk]; simp [vk, k]
  have hnoneY : assignSet (linStageAssign h k) xV false yV = none := by
    rw [assignSet_ne _ (pyrVarX_ne_pyrVarY vk vk).symm, linStageAssign_pyrVarY k vk]; simp [vk, k]
  have hF0 := canonRestrictCNF_residualUnderPartial (linSepCNF h hh) (linStageAssign h k) xV hnoneX false
  have hF1 := canonRestrictCNF_residualUnderPartial (linSepCNF h hh) (linStageAssign h k) xV hnoneX true
  have hunit : ∀ (ρ : PartialAssign (2 * Tri h)) (v : Fin (2 * Tri h)),
      [⟨v, false⟩] ∈ linSepCNF h hh → ρ v = some true → [] ∈ residualUnderPartial (linSepCNF h hh) ρ := by
    intro ρ v hm hv
    refine mem_residualUnderPartial_iff.mpr ⟨[⟨v, false⟩], hm, ?_, ?_⟩
    · intro l hl; rcases List.mem_singleton.mp hl with rfl; rw [hv]; intro h0; cases h0
    · simp only [List.filter_cons, List.filter_nil, Lit.falsifiedBy, hv]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [linStageF, hF0, canonRestrictCNF_residualUnderPartial _ _ yV hnoneY false]
    exact linStageExt_false_false_empty h hh k hk
  · rw [linStageF, hF0, canonRestrictCNF_residualUnderPartial _ _ yV hnoneY true]
    exact hunit _ yV (by dsimp only [yV]; rw [hvkSink]; exact sinkY_mem_linSep_pub h hh) (assignSet_self _ _ _)
  · rw [linStageF, hF1]
    exact hunit _ xV (by dsimp only [xV]; rw [hvkSink]; exact sinkX_mem_linSep_pub h hh) (assignSet_self _ _ _)

private theorem linSepFCNodesAux_spec (h : Nat) (hh : 1 ≤ h) :
    ∀ (rem : Nat) (hrem : rem < Tri h),
      let nds := linSepFCNodesAux h hh rem hrem
      nds.length = 4 * rem + 5 ∧
      fcNodesValid [] nds = true ∧
      ∃ hne : nds ≠ [], (nds.getLast hne).formula = linStageF h hh (Tri h - 1 - rem) := by
  intro rem; induction rem with
  | zero =>
      intro _
      obtain ⟨hnil00, hnil01, hnil1⟩ := linStage_sink_empty h hh
      refine ⟨rfl, ?_, List.cons_ne_nil _ _, by simp [linSepFCNodesAux, FCNode.formula]⟩
      dsimp only [linSepFCNodesAux, fcNodesValid, fcNodeValid, FCNode.formula]
      simp only [List.nil_append, List.append_assoc, List.singleton_append,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Bool.and_true, Bool.and_eq_true]
      exact ⟨decide_eq_true hnil00, decide_eq_true hnil01, by simp, decide_eq_true hnil1, by simp⟩
  | succ rem ih =>
      intro hrem
      obtain ⟨hLen, hvSub, hneSub, hlastSub⟩ := ih (by omega)
      let sub := linSepFCNodesAux h hh rem (by omega)
      let k := Tri h - 1 - (rem + 1)
      have hk1 : k + 1 < Tri h := by omega
      have hk : k < Tri h := by omega
      let vk : Fin (Tri h) := ⟨k, hk⟩
      let xV := pyrVarX h vk; let yV := pyrVarY h vk
      let Fk := linStageF h hh k; let F0 := canonRestrictCNF Fk ⟨xV, false⟩
      let F1 := canonRestrictCNF Fk ⟨xV, true⟩; let F00 := canonRestrictCNF F0 ⟨yV, false⟩
      have hnoneX : linStageAssign h k xV = none := by rw [linStageAssign_pyrVarX k vk]; simp [vk, k]
      have hnoneY : ∀ bx, assignSet (linStageAssign h k) xV bx yV = none := fun bx => by
        rw [assignSet_ne _ (pyrVarX_ne_pyrVarY vk vk).symm, linStageAssign_pyrVarY k vk]; simp [vk, k]
      have hF0 : F0 = residualUnderPartial (linSepCNF h hh) (assignSet (linStageAssign h k) xV false) :=
        canonRestrictCNF_residualUnderPartial _ _ xV hnoneX false
      have hF1 : F1 = residualUnderPartial (linSepCNF h hh) (assignSet (linStageAssign h k) xV true) :=
        canonRestrictCNF_residualUnderPartial _ _ xV hnoneX true
      have hnil00 : [] ∈ F00 := by
        dsimp only [F00]; rw [hF0, canonRestrictCNF_residualUnderPartial _ _ yV (hnoneY false) false]
        exact linStageExt_false_false_empty h hh k hk
      have hF01 : canonRestrictCNF F0 ⟨yV, true⟩ = linStageF h hh (k + 1) := by
        rw [hF0, canonRestrictCNF_residualUnderPartial _ _ yV (hnoneY false) true]
        exact linStageExt_residual_eq_succ h hh k hk1 false true (Or.inr rfl)
      have hF10 : canonRestrictCNF F1 ⟨yV, false⟩ = linStageF h hh (k + 1) := by
        rw [hF1, canonRestrictCNF_residualUnderPartial _ _ yV (hnoneY true) false]
        exact linStageExt_residual_eq_succ h hh k hk1 true false (Or.inl rfl)
      have hF11 : canonRestrictCNF F1 ⟨yV, true⟩ = linStageF h hh (k + 1) := by
        rw [hF1, canonRestrictCNF_residualUnderPartial _ _ yV (hnoneY true) true]
        exact linStageExt_residual_eq_succ h hh k hk1 true true (Or.inl rfl)
      let extra : List (FCNode (2 * Tri h)) :=
        [.emptyClause F00, .branch F0 yV sub.length (sub.length - 1),
         .branch F1 yV (sub.length - 1) (sub.length - 1), .branch Fk xV (sub.length + 1) (sub.length + 2)]
      have hposSub : 0 < sub.length := List.length_pos_of_ne_nil hneSub
      let m0 := sub.map FCNode.formula; have hm0Len : m0.length = sub.length := List.length_map _
      have hNext0 : m0[sub.length - 1]? = some (linStageF h hh (k + 1)) := by
        dsimp only [m0]; rw [List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some,
          ← List.getLast_eq_getElem hneSub, hlastSub, show Tri h - 1 - rem = k + 1 by omega]
      have hgetP : ∀ (t : List (CNF (2 * Tri h))),
          (let m := m0 ++ t; m[sub.length - 1]?) = some (linStageF h hh (k + 1)) := fun t => by
        dsimp only; rw [List.getElem?_append_left (by omega : sub.length - 1 < m0.length), hNext0]
      have hgetT : ∀ (t : List (CNF (2 * Tri h))) (j : Nat),
          (let m := m0 ++ t; m[sub.length + j]?) = t[j]? := fun t j => by
        dsimp only
        rw [List.getElem?_append_right (by omega : m0.length ≤ sub.length + j), hm0Len, Nat.add_sub_cancel_left]
      have hvAll : fcNodesValid [] (sub ++ extra) = true := by
        rw [fcNodesValid_append, hvSub, Bool.true_and, List.nil_append]
        dsimp only [extra, fcNodesValid, FCNode.formula, fcNodeValid]
        simp only [List.append_assoc, List.cons_append, List.nil_append, Bool.and_true, Bool.and_eq_true]
        dsimp only [m0] at hgetP hgetT
        refine ⟨decide_eq_true hnil00, ?_, ?_, ?_⟩
        · have h1 := hgetT [F00] 0; rw [Nat.add_zero] at h1; rw [h1, hgetP [F00], hF01]; simp [F00]
        · rw [hgetP [F00, F0], hF10, hF11]; simp
        · rw [hgetT [F00, F0, F1] 1, hgetT [F00, F0, F1] 2]; simp [F0, F1]
      refine ⟨by change (sub ++ extra).length = 4 * (rem + 1) + 5; have : sub.length = 4 * rem + 5 := hLen
                 simp only [List.length_append, extra, List.length_cons, List.length_nil]; omega,
        hvAll, List.append_ne_nil_of_right_ne_nil sub (List.cons_ne_nil _ _), ?_⟩
      change ((sub ++ extra).getLast _).formula = linStageF h hh k
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl

/-- **Polynomial-Size Syntactic Formula-Caching Refutation of `linSepCNF h hh`:**
size `4 * Tri h + 1 ≤ 4 * (h + 1) ^ 2 + 1`. -/
def linSepFormulaCacheProof (h : Nat) (hh : 1 ≤ h) : FormulaCacheProof (linSepCNF h hh) :=
  have hpos : 1 ≤ Tri h := PNP.TreeCPDensityCore.tri_pos hh
  have hsp := linSepFCNodesAux_spec h hh (Tri h - 1) (by omega)
  { nodes := linSepFCNodesAux h hh (Tri h - 1) (by omega)
    valid := hsp.2.1
    nonempty := hsp.2.2.choose
    root_formula := by
      have hsub : Tri h - 1 - (Tri h - 1) = 0 := Nat.sub_self _
      rw [hsp.2.2.choose_spec, hsub, linStageF, linStageAssign_zero, residualUnderPartial_empty] }

/-- Explicit quadratic size bound `(linSepFormulaCacheProof h hh).size ≤ 4 * (h + 1) ^ 2 + 1`. -/
theorem linSepCNF_poly_formulaCache_refutation (h : Nat) (hh : 1 ≤ h) :
    ∃ P : FormulaCacheProof (linSepCNF h hh), P.size ≤ 4 * (h + 1) ^ 2 + 1 := by
  have hpos : 1 ≤ Tri h := PNP.TreeCPDensityCore.tri_pos hh
  have hsp := linSepFCNodesAux_spec h hh (Tri h - 1) (by omega)
  refine ⟨linSepFormulaCacheProof h hh, ?_⟩
  have hlen : (linSepFormulaCacheProof h hh).size = 4 * (Tri h - 1) + 5 := hsp.1
  have hsq : Tri h ≤ (h + 1) * (h + 1) := tri_le_sq h
  rw [hlen, Nat.pow_two]; omega

/-- **`TreeRes` Cannot `p`-Simulate `FormulaCache` (`¬ PSimulates treeResSystem formulaCacheSystem`):**
witnessed by `linSepCNF h hh` (`O(h^2)` `FormulaCacheProof` vs. `2 ^ (h - 1)` `TreeRes` lower bound). -/
theorem treeRes_not_p_simulates_formulaCache :
    ¬ PSimulates treeResSystem formulaCacheSystem := by
  rintro ⟨c, k, hsim⟩
  obtain ⟨m, hm2, hdom⟩ := exp_dominates_poly (3 * k) (c * 352 ^ k + 1)
  let h := m + 1
  have hh1 : 1 ≤ h := by omega
  obtain ⟨P, hP⟩ := linSepCNF_poly_formulaCache_refutation h hh1
  obtain ⟨t, ht⟩ := hsim P
  have hlb : 2 ^ m ≤ t.tree.size := by
    have := (linSepCNF_exp_treeRes_lower_bound h hh1 t).2
    simpa only [h, Nat.add_sub_cancel] using this
  have hcnf : cnfSize (linSepCNF h hh1) ≤ 32 * (h + 2) ^ 3 := cnfSize_linSepCNF_le h hh1
  have htri : Tri h ≤ (h + 1) * (h + 1) := tri_le_sq h
  have hm3 : h + 2 ≤ 2 * (m + 2) := by omega
  have hbase : P.size + cnfSize (linSepCNF h hh1) + 2 * Tri h + 2 ≤ 352 * (m + 2) ^ 3 := by
    have h1 : (h + 1) ^ 2 ≤ (h + 2) ^ 3 := by
      have : h + 1 ≤ h + 2 := by omega
      have hpos : 1 ≤ h + 2 := by omega
      calc (h + 1) ^ 2 ≤ (h + 2) ^ 2 := Nat.pow_le_pow_left this 2
        _ ≤ (h + 2) ^ 2 * (h + 2) := Nat.le_mul_of_pos_right _ hpos
        _ = (h + 2) ^ 3 := by ring
    have h2 : (h + 2) ^ 3 ≤ 8 * (m + 2) ^ 3 := by
      calc (h + 2) ^ 3 ≤ (2 * (m + 2)) ^ 3 := Nat.pow_le_pow_left hm3 3
        _ = 8 * (m + 2) ^ 3 := by ring
    have htri2 : Tri h ≤ (h + 1) ^ 2 := by rw [Nat.pow_two]; exact htri
    have hm1 : 1 ≤ (m + 2) ^ 3 := Nat.one_le_pow 3 (m + 2) (by omega)
    omega
  have hpow : (P.size + cnfSize (linSepCNF h hh1) + 2 * Tri h + 2) ^ k ≤
      352 ^ k * (m + 2) ^ (3 * k) := by
    calc (P.size + cnfSize (linSepCNF h hh1) + 2 * Tri h + 2) ^ k
        ≤ (352 * (m + 2) ^ 3) ^ k := Nat.pow_le_pow_left hbase k
      _ = 352 ^ k * ((m + 2) ^ 3) ^ k := Nat.mul_pow 352 ((m + 2) ^ 3) k
      _ = 352 ^ k * (m + 2) ^ (3 * k) := by rw [← Nat.pow_mul]
  have hup : t.tree.size ≤ c * 352 ^ k * (m + 2) ^ (3 * k) := by
    have ht' : t.tree.size ≤ c * (P.size + cnfSize (linSepCNF h hh1) + 2 * Tri h + 2) ^ k := ht
    calc t.tree.size ≤ c * (352 ^ k * (m + 2) ^ (3 * k)) :=
          Nat.le_trans ht' (Nat.mul_le_mul_left c hpow)
      _ = c * 352 ^ k * (m + 2) ^ (3 * k) := (Nat.mul_assoc _ _ _).symm
  have hlt : c * 352 ^ k * (m + 2) ^ (3 * k) < 2 ^ m := by
    have h1 : c * 352 ^ k * (m + 2) ^ (3 * k) ≤ (c * 352 ^ k + 1) * (m + 2) ^ (3 * k) :=
      Nat.mul_le_mul_right _ (by omega)
    exact Nat.lt_of_le_of_lt h1 hdom
  omega

/-- **Strict Separation `TreeRes ⊊_p FormulaCache`:**
Syntactic Formula Caching strictly `p`-dominates Tree-Like Resolution. -/
theorem treeRes_strictly_below_formulaCache :
    PSimulates formulaCacheSystem treeResSystem ∧
    ¬ PSimulates treeResSystem formulaCacheSystem :=
  ⟨formulaCache_p_simulates_treeRes, treeRes_not_p_simulates_formulaCache⟩

/-- **Strict Separation `DPLL_no_cache ⊊_p FormulaCache`:**
Syntactic Formula Caching strictly `p`-dominates uncached DPLL. -/
theorem dpllNoCache_strictly_below_formulaCache :
    PSimulates formulaCacheSystem dpllNoCacheSystem ∧
    ¬ PSimulates dpllNoCacheSystem formulaCacheSystem :=
  ⟨formulaCache_p_simulates_dpllNoCache, fun h =>
    treeRes_not_p_simulates_formulaCache (PSimulates.trans treeRes_p_equiv_dpllNoCache.1 h)⟩

/-- **Strict Separation `TreeRes ⊊_p FullCache`:**
Subsumption-Aware Formula Caching (`FullCacheProof`) strictly `p`-dominates Tree-Like Resolution
(witnessed via `lnpCNF` and `fbddToFullCache`). -/
theorem treeRes_strictly_below_fullCache :
    PSimulates fullCacheSystem treeResSystem ∧
    ¬ PSimulates treeResSystem fullCacheSystem := by
  refine ⟨PSimulates.trans fullCache_p_simulates_activeCompCache
    (PSimulates.trans activeCompCache_p_simulates_activeCache activeCache_p_simulates_treeRes),
    fun h => ?_⟩
  have hreg : PSimulates treeResSystem orderedResSystem :=
    PSimulates.trans h (PSimulates.trans fullCache_p_simulates_fbdd fbdd_p_simulates_orderedRes)
  exact treeRes_not_p_simulates_orderedRes hreg


/-! ## Section 2: `FormulaCache ⊊_p CompCache` via Permutation-Grid Locked Pebbling (`compSepCNF`) -/

/-! ### Part 2A: Constructive Bijection Counting & Row/Column Matching Bound -/

/-- Constructive enumeration of all bijections of length `k` drawn without replacement from
`cols : List (Fin h)`. -/
def allBijectionsAux {h : Nat} : Nat → List (Fin h) → List (List (Fin h))
  | 0, _ => [[]]
  | k + 1, cols =>
      cols.flatMap fun c => (allBijectionsAux k (cols.erase c)).map (c :: ·)

private theorem not_mem_erase_of_nodup {α : Type} [DecidableEq α] {l : List α} {x : α}
    (hnd : l.Nodup) : x ∉ l.erase x := by
  induction l with
  | nil => simp
  | cons a as ih =>
      obtain ⟨ha_not, has_nd⟩ := List.nodup_cons.mp hnd
      by_cases hax : a = x
      · subst hax; rw [List.erase_cons_head]; exact ha_not
      · rw [List.erase_cons_tail (by simp [hax])]
        intro hm
        rcases List.mem_cons.mp hm with rfl | htail
        · exact hax rfl
        · exact ih has_nd htail

private theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (m : Nat)
    (hf : ∀ x ∈ l, (f x).length = m) :
    (l.flatMap f).length = l.length * m := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
        hf x List.mem_cons_self, ih (fun y hy => hf y (List.mem_cons_of_mem x hy)),
        Nat.add_mul, Nat.one_mul]
      omega

private theorem allBijectionsAux_length {h : Nat} :
    ∀ (k : Nat) (cols : List (Fin h)), cols.length = k →
      (allBijectionsAux k cols).length = Nat.factorial k
  | 0, _, _ => rfl
  | k + 1, cols, hlen => by
      dsimp only [allBijectionsAux]
      rw [length_flatMap_const cols _ (Nat.factorial k) (fun c hc => by
        rw [List.length_map, allBijectionsAux_length k (cols.erase c)
          (by rw [List.length_erase_of_mem hc, hlen]; omega)]),
        hlen, Nat.factorial_succ]

private theorem allBijectionsAux_mem_spec {h : Nat} :
    ∀ (k : Nat) (cols : List (Fin h)), cols.Nodup → cols.length = k →
      ∀ p ∈ allBijectionsAux k cols,
        p.length = k ∧ p.Nodup ∧ ∀ x : Fin h, x ∈ p ↔ x ∈ cols
  | 0, cols, _, hlen, p, hp => by
      rcases List.mem_singleton.mp hp with rfl
      have hnil : cols = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil
      exact ⟨rfl, List.nodup_nil, fun _ => Iff.rfl⟩
  | k + 1, cols, hnd, hlen, p, hp => by
      obtain ⟨c, hc, hp'⟩ := List.mem_flatMap.mp hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp'
      have hndE : (cols.erase c).Nodup := hnd.erase c
      have hlenE : (cols.erase c).length = k := by rw [List.length_erase_of_mem hc, hlen]; omega
      obtain ⟨hqLen, hqNd, hqMem⟩ := allBijectionsAux_mem_spec k (cols.erase c) hndE hlenE q hq
      have hcNotQ : c ∉ q := fun hcm =>
        not_mem_erase_of_nodup hnd ((hqMem c).mp hcm)
      refine ⟨by rw [List.length_cons, hqLen], List.nodup_cons.mpr ⟨hcNotQ, hqNd⟩, fun x => ?_⟩
      constructor
      · intro hx
        rcases List.mem_cons.mp hx with rfl | hxq
        · exact hc
        · exact List.mem_of_mem_erase ((hqMem x).mp hxq)
      · intro hx
        by_cases hxc : x = c
        · subst hxc; exact List.mem_cons_self
        · exact List.mem_cons_of_mem c ((hqMem x).mpr ((List.mem_erase_of_ne hxc).mpr hx))

/-- Check whether a permutation list `p : List (Fin h)` maps the row indicator `R : List Bool`
exactly onto the column indicator `C : Fin h → Bool`. -/
def matchesRC {h : Nat} (C : Fin h → Bool) : List Bool → List (Fin h) → Bool
  | [], [] => true
  | b :: R', c :: p' => (C c == b) && matchesRC C R' p'
  | _, _ => false

private theorem length_filter_erase_of_mem {α : Type} [DecidableEq α] (l : List α)
    (P : α → Bool) {x : α} (hnd : l.Nodup) (hx : x ∈ l) :
    ((l.erase x).filter P).length =
      if P x then (l.filter P).length - 1 else (l.filter P).length := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
      obtain ⟨ha_not, has_nd⟩ := List.nodup_cons.mp hnd
      by_cases hxa : x = a
      · subst hxa
        rw [List.erase_cons_head, List.filter_cons]
        cases hPa : P x <;> simp
      · have hxs : x ∈ as := (List.mem_cons.mp hx).resolve_left hxa
        rw [List.erase_cons_tail (by simp [Ne.symm hxa]),
          List.filter_cons, List.filter_cons]
        have hrec := ih has_nd hxs
        cases hPa : P a <;> cases hPx : P x <;>
          (try rw [hPx] at hrec) <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] at hrec ⊢
        · exact hrec
        · have hpos : 1 ≤ (as.filter P).length := by
            have : x ∈ as.filter P := List.mem_filter.mpr ⟨hxs, hPx⟩
            exact List.length_pos_of_mem this
          omega
        · omega
        · have hpos : 1 ≤ (as.filter P).length := by
            have : x ∈ as.filter P := List.mem_filter.mpr ⟨hxs, hPx⟩
            exact List.length_pos_of_mem this
          omega

private theorem length_filter_flatMap {α β : Type} (l : List α) (f : α → List β)
    (P : β → Bool) :
    ((l.flatMap f).filter P).length =
      PNP.TreeCPDensityCore.natSum l (fun x => ((f x).filter P).length) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.filter_append, List.length_append,
        PNP.TreeCPDensityCore.natSum, List.foldr_cons, ih]

private theorem natSum_ite_const {α : Type} (l : List α) (P : α → Bool) (c : Nat) :
    PNP.TreeCPDensityCore.natSum l (fun x => if P x = true then c else 0) =
      (l.filter P).length * c := by
  induction l with
  | nil => simp [PNP.TreeCPDensityCore.natSum]
  | cons x xs ih =>
      simp only [PNP.TreeCPDensityCore.natSum, List.foldr_cons, List.filter_cons] at ih ⊢
      cases hPx : P x with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, ih]
      | true =>
          simp only [↓reduceIte, List.length_cons, ih, Nat.add_mul, Nat.one_mul]
          omega

private theorem length_filter_not {α : Type} (l : List α) (P : α → Bool) :
    (l.filter (fun x => !P x)).length + (l.filter P).length = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.filter_cons, List.length_cons]
      cases hPx : P x <;> simp <;> omega

private theorem allBijectionsAux_filter_matchesRC_length {h : Nat} (C : Fin h → Bool) :
    ∀ (R : List Bool) (cols : List (Fin h)),
      cols.Nodup → cols.length = R.length →
      (cols.filter C).length = (R.filter (· == true)).length →
      ((allBijectionsAux R.length cols).filter (matchesRC C R)).length =
        Nat.factorial (R.filter (· == true)).length *
          Nat.factorial (R.length - (R.filter (· == true)).length)
  | [], cols, _, hlen, _ => by have hnil := List.eq_nil_of_length_eq_zero hlen; subst hnil; rfl
  | b :: R', cols, hnd, hlen, hcnt => by
      dsimp only [List.length_cons, allBijectionsAux]; rw [length_filter_flatMap]
      let r1 := (R'.filter (· == true)).length
      have hr1_le : r1 ≤ R'.length := List.length_filter_le _ _
      have hterm : ∀ c ∈ cols,
          (((allBijectionsAux R'.length (cols.erase c)).map (c :: ·)).filter
            (matchesRC C (b :: R'))).length =
          if C c == b then Nat.factorial r1 * Nat.factorial (R'.length - r1) else 0 := by
        intro c hc; rw [List.filter_map, List.length_map]
        cases hcb : (C c == b) with
        | false =>
            rw [List.filter_eq_nil_iff.mpr fun p _ => by
              simp only [Function.comp_apply, matchesRC, hcb, Bool.false_and,
                Bool.false_eq_true, not_false_eq_true]]; rfl
        | true =>
            have hEq : C c = b := beq_iff_eq.mp hcb
            have hfilt : (allBijectionsAux R'.length (cols.erase c)).filter
                (matchesRC C (b :: R') ∘ (c :: ·)) =
                (allBijectionsAux R'.length (cols.erase c)).filter (matchesRC C R') :=
              List.filter_congr fun p _ => by simp only [Function.comp_apply, matchesRC, hcb, Bool.true_and]
            rw [hfilt]
            have hlenE : (cols.erase c).length = R'.length := by
              rw [List.length_erase_of_mem hc, hlen]; simp only [List.length_cons]; omega
            have hcntE : ((cols.erase c).filter C).length = r1 := by
              rw [length_filter_erase_of_mem cols C hnd hc, hEq]
              cases b
              · simp only [Bool.false_eq_true, ↓reduceIte]; simp only [List.filter_cons] at hcnt; exact hcnt
              · simp only [↓reduceIte]
                simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.length_cons] at hcnt; omega
            exact allBijectionsAux_filter_matchesRC_length C R' (cols.erase c) (hnd.erase c) hlenE hcntE
      have hcongr : ∀ {α : Type} (l : List α) (f g : α → Nat), (∀ x ∈ l, f x = g x) →
          PNP.TreeCPDensityCore.natSum l f = PNP.TreeCPDensityCore.natSum l g := by
        intro α l f g hfg; induction l with
        | nil => rfl
        | cons x xs ihx =>
            simp only [PNP.TreeCPDensityCore.natSum, List.foldr_cons]
            rw [hfg x List.mem_cons_self]
            exact congrArg (g x + ·) (ihx fun y hy => hfg y (List.mem_cons_of_mem x hy))
      rw [hcongr cols _ _ hterm, natSum_ite_const]
      cases hb : b with
      | true =>
          have hcnt' : (cols.filter C).length = r1 + 1 := by
            simp only [hb, List.filter_cons, beq_self_eq_true, ↓reduceIte, List.length_cons] at hcnt; exact hcnt
          rw [List.filter_congr fun c _ => (by cases C c <;> rfl : (C c == true) = C c), hcnt',
            show ((true :: R').filter (· == true)).length = r1 + 1 by simp [r1],
            show R'.length + 1 - (r1 + 1) = R'.length - r1 by omega, Nat.factorial_succ r1]; ring
      | false =>
          have hcnt' : (cols.filter C).length = r1 := by
            rw [hb] at hcnt; simp only [List.filter_cons] at hcnt; exact hcnt
          have hcomp := length_filter_not cols C
          have hlen' : cols.length = R'.length + 1 := hlen
          rw [List.filter_congr fun c _ => (by cases C c <;> rfl : (C c == false) = !C c),
            show (cols.filter (fun c => !C c)).length = R'.length - r1 + 1 by omega,
            show ((false :: R').filter (· == true)).length = r1 by simp [r1],
            show R'.length + 1 - r1 = R'.length - r1 + 1 by omega, Nat.factorial_succ (R'.length - r1)]; ring

private theorem choose_mul_fact_mul_fact (a b : Nat) :
    Nat.choose (a + b) a * (Nat.factorial a * Nat.factorial b) = Nat.factorial (a + b) := by
  have h := Nat.choose_mul_factorial_mul_factorial (n := a + b) (k := a) (by omega)
  have hsub : a + b - a = b := by omega
  rw [hsub, Nat.mul_assoc] at h
  exact h

/-- Elementary exponential lower bound on the central binomial coefficient:
`2 ^ m ≤ Nat.choose (2 * m) m`. -/
theorem two_pow_le_choose_double (m : Nat) : 2 ^ m ≤ Nat.choose (2 * m) m := by
  induction m with
  | zero => simp
  | succ k ih =>
      have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h2k, Nat.choose_succ_succ]
      have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
        have h := Nat.choose_symm (n := 2 * k + 1) (k := k) (by omega)
        have hsub : 2 * k + 1 - k = k + 1 := by omega
        rw [hsub] at h; exact h
      have hle : Nat.choose (2 * k) k ≤ Nat.choose (2 * k + 1) k := by
        cases k with
        | zero => simp
        | succ j =>
            have h := Nat.choose_succ_succ (2 * (j + 1)) j
            change Nat.choose (2 * (j + 1)) j.succ ≤ Nat.choose (2 * (j + 1)).succ j.succ
            rw [h]; omega
      rw [hsym, Nat.pow_succ]; omega

/-- **Finite Bijection Avoidance Lemma:**
given `< Nat.choose (2 * m) m` balanced row/column pairs `(R, C)` over `Fin (2 * m)` (each having
exactly `m` true rows and `m` true columns), there exists a permutation `p ∈ allBijectionsAux`
avoiding every pair in `pairs`. -/
theorem exists_nonmatching_bijection {m : Nat}
    (pairs : List (List Bool × (Fin (2 * m) → Bool)))
    (hlt : pairs.length < Nat.choose (2 * m) m)
    (hbal : ∀ rc ∈ pairs,
      rc.1.length = 2 * m ∧ (rc.1.filter (· == true)).length = m ∧
      ((List.finRange (2 * m)).filter rc.2).length = m) :
    ∃ p ∈ allBijectionsAux (2 * m) (List.finRange (2 * m)),
      ∀ rc ∈ pairs, matchesRC rc.2 rc.1 p = false := by
  let U := allBijectionsAux (2 * m) (List.finRange (2 * m))
  have hUlen : U.length = Nat.factorial (2 * m) :=
    allBijectionsAux_length (2 * m) (List.finRange (2 * m)) List.length_finRange
  have hbad_le : ∀ (ps : List (List Bool × (Fin (2 * m) → Bool))),
      (∀ rc ∈ ps, rc.1.length = 2 * m ∧ (rc.1.filter (· == true)).length = m ∧
        ((List.finRange (2 * m)).filter rc.2).length = m) →
      (U.filter (fun p => ps.any (fun rc => matchesRC rc.2 rc.1 p))).length ≤
        ps.length * (Nat.factorial m * Nat.factorial m) := by
    intro ps hps; induction ps with
    | nil => simp
    | cons rc rest ih =>
        have hrc := hps rc List.mem_cons_self
        have hrest := ih fun x hx => hps x (List.mem_cons_of_mem rc hx)
        have hsub : ∀ (l : List (List (Fin (2 * m)))) (P Q : List (Fin (2 * m)) → Bool),
            (l.filter (fun x => P x || Q x)).length ≤ (l.filter P).length + (l.filter Q).length := by
          intro l P Q; induction l with
          | nil => simp
          | cons a as iha => simp only [List.filter_cons]; cases P a <;> cases Q a <;> simp <;> omega
        have hstep : (U.filter (fun p => (rc :: rest).any (fun r => matchesRC r.2 r.1 p))).length ≤
            (U.filter (matchesRC rc.2 rc.1)).length +
              (U.filter (fun p => rest.any (fun r => matchesRC r.2 r.1 p))).length :=
          hsub U (matchesRC rc.2 rc.1) (fun p => rest.any (fun r => matchesRC r.2 r.1 p))
        have hrcLen : (U.filter (matchesRC rc.2 rc.1)).length = Nat.factorial m * Nat.factorial m := by
          have h := allBijectionsAux_filter_matchesRC_length rc.2 rc.1 (List.finRange (2 * m))
            (List.nodup_finRange (2 * m)) (by rw [List.length_finRange, hrc.1]) (by rw [hrc.2.1, hrc.2.2])
          rw [hrc.1, hrc.2.1, show 2 * m - m = m by omega] at h; exact h
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
  have hbad := hbad_le pairs hbal
  have hstrict : (U.filter (fun p => pairs.any (fun rc => matchesRC rc.2 rc.1 p))).length < U.length := by
    have hmul := Nat.mul_lt_mul_of_pos_right hlt (Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos m))
    have hfact : Nat.choose (2 * m) m * (Nat.factorial m * Nat.factorial m) = Nat.factorial (2 * m) := by
      rw [show 2 * m = m + m by omega]; exact choose_mul_fact_mul_fact m m
    rw [hUlen, ← hfact]; exact Nat.lt_of_le_of_lt hbad hmul
  have hgood_pos : 0 < (U.filter (fun p => !(pairs.any (fun rc => matchesRC rc.2 rc.1 p)))).length := by
    have := length_filter_not U (fun p => pairs.any (fun rc => matchesRC rc.2 rc.1 p)); omega
  rcases hfilt : U.filter (fun p => !(pairs.any (fun rc => matchesRC rc.2 rc.1 p))) with _ | ⟨p, ps⟩
  · rw [hfilt] at hgood_pos; cases hgood_pos
  · obtain ⟨hpU, hpGood⟩ := List.mem_filter.mp (show p ∈ _ by rw [hfilt]; exact List.mem_cons_self)
    refine ⟨p, hpU, fun rc hrc => ?_⟩
    cases hm : matchesRC rc.2 rc.1 p with
    | false => rfl
    | true => have hany : pairs.any (fun rc => matchesRC rc.2 rc.1 p) = true := List.any_eq_true.mpr ⟨rc, hrc, hm⟩
              rw [hany] at hpGood; cases hpGood

/-! ### Part 2B: `compSepCNF h hh`, Polynomial Size Bound, & `O(h^2)` `CompCacheProof` -/

/-- Total number of variables in `compSepCNF h hh`: `2 * Tri h` core variables from `linSepCNF`
plus two `h × h` permutation-grid blocks `Y(x, false)` and `Y(x, true)` per core variable `x`. -/
def compVars (h : Nat) : Nat :=
  2 * Tri h + 4 * Tri h * (h * h)

/-- Embedding of a core `linSepCNF` variable `x : Fin (2 * Tri h)` into `Fin (compVars h)`. -/
def embX (h : Nat) (x : Fin (2 * Tri h)) : Fin (compVars h) :=
  ⟨x.val, by dsimp only [compVars]; omega⟩

/-- Embedding of a grid variable `(r, c)` inside block `Y(x, s)` into `Fin (compVars h)`. -/
def embY (h : Nat) (x : Fin (2 * Tri h)) (s : Bool) (r c : Fin h) : Fin (compVars h) :=
  ⟨2 * Tri h + (2 * x.val + (if s then 1 else 0)) * (h * h) + (r.val * h + c.val), by
    have hcell : r.val * h + c.val < h * h := by
      have hr : r.val + 1 ≤ h := r.isLt
      have h1 : (r.val + 1) * h ≤ h * h := Nat.mul_le_mul_right h hr
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    have hblk : 2 * x.val + (if s then 1 else 0) + 1 ≤ 4 * Tri h := by
      cases s <;> simp <;> omega
    have h2 : (2 * x.val + (if s then 1 else 0) + 1) * (h * h) ≤ 4 * Tri h * (h * h) :=
      Nat.mul_le_mul_right (h * h) hblk
    rw [Nat.add_mul, Nat.one_mul] at h2
    dsimp only [compVars]; omega⟩

private theorem embX_inj {h : Nat} {x₁ x₂ : Fin (2 * Tri h)} (he : embX h x₁ = embX h x₂) :
    x₁ = x₂ :=
  Fin.ext (by have hval := congrArg Fin.val he; exact hval)

private theorem embX_ne_embY {h : Nat} (x₁ x₂ : Fin (2 * Tri h)) (s : Bool) (r c : Fin h) :
    embX h x₁ ≠ embY h x₂ s r c := by
  intro he
  have hv := congrArg Fin.val he
  dsimp only [embX, embY] at hv
  omega

private theorem embY_inj {h : Nat} {x₁ x₂ : Fin (2 * Tri h)} {s₁ s₂ : Bool} {r₁ c₁ r₂ c₂ : Fin h}
    (he : embY h x₁ s₁ r₁ c₁ = embY h x₂ s₂ r₂ c₂) :
    x₁ = x₂ ∧ s₁ = s₂ ∧ r₁ = r₂ ∧ c₁ = c₂ := by
  have hv := congrArg Fin.val he
  dsimp only [embY] at hv
  have hpos : 0 < h := Nat.lt_of_le_of_lt (Nat.zero_le _) r₁.isLt
  have hsq : 0 < h * h := Nat.mul_pos hpos hpos
  have hc1 : r₁.val * h + c₁.val < h * h := by
    have h1 : (r₁.val + 1) * h ≤ h * h := Nat.mul_le_mul_right h (Nat.succ_le_of_lt r₁.isLt)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hc2 : r₂.val * h + c₂.val < h * h := by
    have h1 : (r₂.val + 1) * h ≤ h * h := Nat.mul_le_mul_right h (Nat.succ_le_of_lt r₂.isLt)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hoff : (2 * x₁.val + (if s₁ then 1 else 0)) * (h * h) + (r₁.val * h + c₁.val) =
      (2 * x₂.val + (if s₂ then 1 else 0)) * (h * h) + (r₂.val * h + c₂.val) := by omega
  have hblkEq : 2 * x₁.val + (if s₁ then 1 else 0) = 2 * x₂.val + (if s₂ then 1 else 0) := by
    have h1 := congrArg (· / (h * h)) hoff
    rw [Nat.mul_comm _ (h * h), Nat.mul_comm _ (h * h),
      Nat.mul_add_div hsq, Nat.mul_add_div hsq, Nat.div_eq_of_lt hc1, Nat.div_eq_of_lt hc2,
      Nat.add_zero, Nat.add_zero] at h1
    exact h1
  have hcellEq : r₁.val * h + c₁.val = r₂.val * h + c₂.val := by
    rw [hblkEq] at hoff; omega
  have hrEq : r₁.val = r₂.val := by
    have h1 := congrArg (· / h) hcellEq
    rw [Nat.mul_comm r₁.val h, Nat.mul_comm r₂.val h,
      Nat.mul_add_div hpos, Nat.mul_add_div hpos, Nat.div_eq_of_lt c₁.isLt,
      Nat.div_eq_of_lt c₂.isLt, Nat.add_zero, Nat.add_zero] at h1
    exact h1
  have hcEq : c₁.val = c₂.val := by rw [hrEq] at hcellEq; omega
  have hsEq : s₁ = s₂ := by cases s₁ <;> cases s₂ <;> simp at hblkEq ⊢ <;> omega
  have hxEq : x₁.val = x₂.val := by subst hsEq; omega
  exact ⟨Fin.ext hxEq, hsEq, Fin.ext hrEq, Fin.ext hcEq⟩

/-- Lift a literal from `linSepCNF` into `compSepCNF` via `embX`. -/
def liftLitX (h : Nat) (l : Lit (2 * Tri h)) : Lit (compVars h) :=
  ⟨embX h l.var, l.sign⟩

/-- Lift a clause from `linSepCNF` into `compSepCNF` via `embX`. -/
def liftClauseX (h : Nat) (c : Clause (2 * Tri h)) : Clause (compVars h) :=
  c.map (liftLitX h)

/-- Pure positive row clause on grid block `Y(x, s)` (without its gating literal). -/
def pureRowClause (h : Nat) (x : Fin (2 * Tri h)) (s : Bool) (r : Fin h) : Clause (compVars h) :=
  (List.finRange h).map fun c => ⟨embY h x s r c, true⟩

/-- Pure positive column clause on grid block `Y(x, s)` (without its gating literal). -/
def pureColClause (h : Nat) (x : Fin (2 * Tri h)) (s : Bool) (c : Fin h) : Clause (compVars h) :=
  (List.finRange h).map fun r => ⟨embY h x s r c, true⟩

/-- All `2 * h` pure positive clauses of `PermPos_h` on grid block `Y(x, s)`. -/
def purePermBlock (h : Nat) (x : Fin (2 * Tri h)) (s : Bool) : CNF (compVars h) :=
  (List.finRange h).map (pureRowClause h x s) ++ (List.finRange h).map (pureColClause h x s)

/-- Gated row clause `[⟨embX h x, !s⟩, p_{r, 0}, ..., p_{r, h-1}]` on block `Y(x, s)`. -/
def permRowClause (h : Nat) (x : Fin (2 * Tri h)) (s : Bool) (r : Fin h) : Clause (compVars h) :=
  ⟨embX h x, !s⟩ :: pureRowClause h x s r

/-- Gated column clause `[⟨embX h x, !s⟩, p_{0, c}, ..., p_{h-1, c}]` on block `Y(x, s)`. -/
def permColClause (h : Nat) (x : Fin (2 * Tri h)) (s : Bool) (c : Fin h) : Clause (compVars h) :=
  ⟨embX h x, !s⟩ :: pureColClause h x s c

/-- All `2 * h` gated clauses for grid block `Y(x, s)`. -/
def permBlockClauses (h : Nat) (x : Fin (2 * Tri h)) (s : Bool) : CNF (compVars h) :=
  (List.finRange h).map (permRowClause h x s) ++ (List.finRange h).map (permColClause h x s)

/-- Both gated grid blocks `Y(x, false)` and `Y(x, true)` for every variable `x ∈ rem`. -/
def permBlocksFor (h : Nat) (rem : List (Fin (2 * Tri h))) : CNF (compVars h) :=
  rem.flatMap fun x => permBlockClauses h x false ++ permBlockClauses h x true

/-- **Component-Caching Separator Formula (`compSepCNF h hh`):**
`linSepCNF h hh` lifted onto `embX` variables and augmented with gated `h × h` positive
permutation-grid blocks `Y(x, false)` and `Y(x, true)` for every core variable `x`. -/
def compSepCNF (h : Nat) (hh : 1 ≤ h) : CNF (compVars h) :=
  (linSepCNF h hh).map (liftClauseX h) ++ permBlocksFor h (List.finRange (2 * Tri h))

/-- Polynomial CNF size upper bound `cnfSize (compSepCNF h hh) ≤ 64 * (h + 2) ^ 5`. -/
theorem cnfSize_compSepCNF_le (h : Nat) (hh : 1 ≤ h) :
    cnfSize (compSepCNF h hh) ≤ 64 * (h + 2) ^ 5 := by
  have hcns : ∀ {N : Nat} (F : CNF N) (w : Nat), (∀ c ∈ F, c.length ≤ w) → cnfSize F ≤ F.length * (w + 1) := by
    intro N F w hw; induction F with
    | nil => simp [cnfSize]
    | cons c cs ih =>
        have hc := hw c List.mem_cons_self; have hcs := ih fun d hd => hw d (List.mem_cons_of_mem c hd)
        simp only [cnfSize, List.length_cons, Nat.add_mul, Nat.one_mul] at hcs ⊢; omega
  have hmap_sz : cnfSize ((linSepCNF h hh).map (liftClauseX h)) = cnfSize (linSepCNF h hh) := by
    induction (linSepCNF h hh) with
    | nil => rfl
    | cons c cs ih => simp only [List.map_cons, cnfSize, liftClauseX, List.length_map, ih]
  have hblk_len : (permBlocksFor h (List.finRange (2 * Tri h))).length = 8 * Tri h * h := by
    dsimp only [permBlocksFor]
    rw [length_flatMap_const (List.finRange (2 * Tri h)) _ (4 * h) (fun _ _ => by
      simp only [permBlockClauses, List.length_append, List.length_map, List.length_finRange]; omega),
      List.length_finRange]; ring
  have hblk_w : ∀ c ∈ permBlocksFor h (List.finRange (2 * Tri h)), c.length ≤ h + 1 := by
    intro c hc; obtain ⟨x, _, hxc⟩ := List.mem_flatMap.mp hc
    have hside : ∀ s, c ∈ permBlockClauses h x s → c.length ≤ h + 1 := fun s hs => by
      rcases List.mem_append.mp hs with hr | hcol
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; simp [permRowClause, pureRowClause]
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hcol; simp [permColClause, pureColClause]
    rcases List.mem_append.mp hxc with h0 | h1; exact hside false h0; exact hside true h1
  have hblk_sz : cnfSize (permBlocksFor h (List.finRange (2 * Tri h))) ≤ 8 * Tri h * h * (h + 2) := by
    have := hcns _ (h + 1) hblk_w; rwa [hblk_len] at this
  have hlin_sz := cnfSize_linSepCNF_le h hh
  have htri := tri_le_sq h
  have htri2 : Tri h ≤ (h + 2) ^ 2 := by
    have : (h + 1) * (h + 1) ≤ (h + 2) * (h + 2) := Nat.mul_le_mul (by omega) (by omega)
    rw [Nat.pow_two]; omega
  have hblk_poly : 8 * Tri h * h * (h + 2) ≤ 8 * (h + 2) ^ 4 := calc
    8 * Tri h * h * (h + 2) ≤ 8 * (h + 2) ^ 2 * (h + 2) * (h + 2) :=
      Nat.mul_le_mul_right (h + 2) (Nat.mul_le_mul (Nat.mul_le_mul_left 8 htri2) (by omega))
    _ = 8 * (h + 2) ^ 4 := by ring
  have hpow34 : (h + 2) ^ 3 ≤ (h + 2) ^ 5 := calc
    (h + 2) ^ 3 = (h + 2) ^ 3 * 1 := (Nat.mul_one _).symm
    _ ≤ (h + 2) ^ 3 * (h + 2) ^ 2 := Nat.mul_le_mul_left _ (Nat.one_le_pow 2 (h + 2) (by omega))
    _ = (h + 2) ^ 5 := by ring
  have hpow45 : (h + 2) ^ 4 ≤ (h + 2) ^ 5 := calc
    (h + 2) ^ 4 = (h + 2) ^ 4 * 1 := (Nat.mul_one _).symm
    _ ≤ (h + 2) ^ 4 * (h + 2) := Nat.mul_le_mul_left _ (by omega)
    _ = (h + 2) ^ 5 := by ring
  rw [compSepCNF, cnfSize_append, hmap_sz]; omega

/-- Canonical combined state carrying core residual formula `F_X` lifted onto `embX` together with
all gated grid blocks for `rem`. -/
def liftWithBlocks (h : Nat) (F_X : CNF (2 * Tri h)) (rem : List (Fin (2 * Tri h))) :
    CNF (compVars h) :=
  canonCNF (F_X.map (liftClauseX h) ++ permBlocksFor h rem)

private theorem liftLitX_inj {h : Nat} {l₁ l₂ : Lit (2 * Tri h)}
    (he : liftLitX h l₁ = liftLitX h l₂) : l₁ = l₂ := by
  cases l₁; cases l₂
  simp only [liftLitX, Lit.mk.injEq] at he
  exact congrArg₂ Lit.mk (embX_inj he.1) he.2

private theorem liftLitX_ne_embY {h : Nat} (l : Lit (2 * Tri h)) (x : Fin (2 * Tri h))
    (s : Bool) (r c : Fin h) (b : Bool) :
    liftLitX h l ≠ ⟨embY h x s r c, b⟩ := fun he =>
  embX_ne_embY l.var x s r c (congrArg Lit.var he)

private theorem restrict_liftClauseX {h : Nat} (c : Clause (2 * Tri h))
    (x : Fin (2 * Tri h)) (b : Bool) :
    (liftClauseX h c).filter (fun l => decide (l ≠ PNP.DAGResolutionWidthSize.negLit ⟨embX h x, b⟩)) =
      liftClauseX h (c.filter (fun l => decide (l ≠ PNP.DAGResolutionWidthSize.negLit ⟨x, b⟩))) := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      dsimp only [liftClauseX]
      rw [List.map_cons, List.filter_cons, List.filter_cons]
      have hiff : (liftLitX h l ≠ PNP.DAGResolutionWidthSize.negLit ⟨embX h x, b⟩) ↔
          (l ≠ PNP.DAGResolutionWidthSize.negLit ⟨x, b⟩) := by
        constructor
        · intro hne heq; exact hne (by rw [heq]; rfl)
        · intro hne heq; exact hne (liftLitX_inj heq)
      by_cases hl : l ≠ PNP.DAGResolutionWidthSize.negLit ⟨x, b⟩
      · have h1 : decide (liftLitX h l ≠ PNP.DAGResolutionWidthSize.negLit ⟨embX h x, b⟩) = true :=
          decide_eq_true (hiff.mpr hl)
        have h2 : decide (l ≠ PNP.DAGResolutionWidthSize.negLit ⟨x, b⟩) = true := decide_eq_true hl
        rw [h1, h2]
        simp only [↓reduceIte, List.map_cons]
        exact congrArg (liftLitX h l :: ·) ih
      · have h1 : decide (liftLitX h l ≠ PNP.DAGResolutionWidthSize.negLit ⟨embX h x, b⟩) = false :=
          decide_eq_false (fun h0 => hl (hiff.mp h0))
        have h2 : decide (l ≠ PNP.DAGResolutionWidthSize.negLit ⟨x, b⟩) = false := decide_eq_false hl
        rw [h1, h2]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih

private theorem mem_liftClauseX_iff {h : Nat} {c : Clause (2 * Tri h)} {l : Lit (2 * Tri h)} :
    liftLitX h l ∈ liftClauseX h c ↔ l ∈ c := by
  constructor
  · intro hm
    obtain ⟨l', hl', heq⟩ := List.mem_map.mp hm
    exact (liftLitX_inj heq) ▸ hl'
  · intro hm; exact List.mem_map.mpr ⟨l, hm, rfl⟩

/-- **Component-Split Lemma after Branching on `embX h x`:**
branching `liftWithBlocks h F_X rem` on `embX h x = b` splits cleanly into two variable-disjoint
connected components: `liftWithBlocks h (canonRestrictCNF F_X ⟨x, b⟩) (rem.erase x)` and
`canonCNF (purePermBlock h x b)`. -/
theorem compSplit_after_embX {h : Nat} (F_X : CNF (2 * Tri h)) (rem : List (Fin (2 * Tri h)))
    (hnd : rem.Nodup) (x : Fin (2 * Tri h)) (hx : x ∈ rem) (b : Bool) :
    isCompSplit
      (canonRestrictCNF (liftWithBlocks h F_X rem) ⟨embX h x, b⟩)
      (liftWithBlocks h (canonRestrictCNF F_X ⟨x, b⟩) (rem.erase x))
      (canonCNF (purePermBlock h x b)) = true := by
  let F := canonRestrictCNF (liftWithBlocks h F_X rem) ⟨embX h x, b⟩
  let F₁ := liftWithBlocks h (canonRestrictCNF F_X ⟨x, b⟩) (rem.erase x)
  let F₂ := canonCNF (purePermBlock h x b)
  have hmemF : ∀ c', c' ∈ F ↔ ∃ c ∈ F_X.map (liftClauseX h) ++ permBlocksFor h rem,
      ⟨embX h x, b⟩ ∉ c ∧
      c' = c.filter (fun l => decide (l ≠ PNP.DAGResolutionWidthSize.negLit ⟨embX h x, b⟩)) := fun c' => by
    rw [mem_canonRestrictCNF_iff]
    exact ⟨fun ⟨c, hc, h1, h2⟩ => ⟨c, mem_canonCNF_iff.mp hc, h1, h2⟩,
      fun ⟨c, hc, h1, h2⟩ => ⟨c, mem_canonCNF_iff.mpr hc, h1, h2⟩⟩
  have hpure_var : ∀ {y s c l}, c ∈ purePermBlock h y s → l ∈ c →
      ∃ r col, l.var = embY h y s r col := by
    intro y s c l hc hl; rcases List.mem_append.mp hc with hr | hcol
    · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hr
      obtain ⟨col, _, rfl⟩ := List.mem_map.mp hl; exact ⟨r, col, rfl⟩
    · obtain ⟨col, _, rfl⟩ := List.mem_map.mp hcol
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hl; exact ⟨r, col, rfl⟩
  have hblk_lit : ∀ {y s c}, c ∈ permBlockClauses h y s →
      ∃ d ∈ purePermBlock h y s, c = ⟨embX h y, !s⟩ :: d := by
    intro y s c hc; rcases List.mem_append.mp hc with hr | hcol
    · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hr
      exact ⟨pureRowClause h y s r,
        List.mem_append_left _ (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩), rfl⟩
    · obtain ⟨col, _, rfl⟩ := List.mem_map.mp hcol
      exact ⟨pureColClause h y s col,
        List.mem_append_right _ (List.mem_map.mpr ⟨col, List.mem_finRange col, rfl⟩), rfl⟩
  have hpure_filt : ∀ (s : Bool) (c : Clause (compVars h)), c ∈ purePermBlock h x s →
      (⟨embX h x, !s⟩ :: c).filter (fun l => decide (l ≠ PNP.DAGResolutionWidthSize.negLit ⟨embX h x, s⟩)) = c ∧
      ⟨embX h x, s⟩ ∉ (⟨embX h x, !s⟩ :: c) := by
    intro s c hc
    have hnotX : ∀ l ∈ c, l.var ≠ embX h x := fun l hl => by
      obtain ⟨r, col, hv⟩ := hpure_var hc hl; rw [hv]; exact (embX_ne_embY x x s r col).symm
    refine ⟨?_, fun hm => ?_⟩
    · rw [List.filter_cons, decide_eq_false (fun h0 => h0 rfl)]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact List.filter_eq_self.mpr fun l hl => decide_eq_true fun h0 => hnotX l hl (congrArg Lit.var h0)
    · rcases List.mem_cons.mp hm with h1 | h2
      · have hs := congrArg Lit.sign h1; cases s <;> cases hs
      · exact hnotX _ h2 rfl
  have hother_filt : ∀ (y : Fin (2 * Tri h)) (s : Bool) (c : Clause (compVars h)),
      y ≠ x → c ∈ permBlockClauses h y s →
      c.filter (fun l => decide (l ≠ PNP.DAGResolutionWidthSize.negLit ⟨embX h x, b⟩)) = c ∧
      ⟨embX h x, b⟩ ∉ c := by
    intro y s c hyx hc; obtain ⟨d, hd, rfl⟩ := hblk_lit hc
    have hnotX : ∀ l ∈ (⟨embX h y, !s⟩ :: d), l.var ≠ embX h x := fun l hl => by
      rcases List.mem_cons.mp hl with rfl | hl'
      · exact fun he => hyx (embX_inj he)
      · obtain ⟨r, col, hv⟩ := hpure_var hd hl'; rw [hv]; exact (embX_ne_embY x y s r col).symm
    exact ⟨List.filter_eq_self.mpr fun l hl => decide_eq_true fun h0 => hnotX l hl (congrArg Lit.var h0),
      fun hm => hnotX _ hm rfl⟩
  have hsub1 : ∀ c' ∈ F₁, c' ∈ F := by
    intro c' hc'; rcases List.mem_append.mp (mem_canonCNF_iff.mp hc') with hcx | hcb
    · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hcx
      obtain ⟨c, hcF, hnm, rfl⟩ := mem_canonRestrictCNF_iff.mp hc₀
      exact (hmemF _).mpr ⟨liftClauseX h c, List.mem_append_left _ (List.mem_map.mpr ⟨c, hcF, rfl⟩),
        fun hm => hnm (mem_liftClauseX_iff.mp hm), (restrict_liftClauseX c x b).symm⟩
    · obtain ⟨y, hyE, hyC⟩ := List.mem_flatMap.mp hcb
      have hyNe : y ≠ x := fun hxy => not_mem_erase_of_nodup hnd (hxy ▸ hyE)
      have hmemP : c' ∈ permBlocksFor h rem := List.mem_flatMap.mpr ⟨y, List.mem_of_mem_erase hyE, hyC⟩
      rcases List.mem_append.mp hyC with h0 | h1
      · obtain ⟨hf, hnm⟩ := hother_filt y false c' hyNe h0
        exact (hmemF _).mpr ⟨c', List.mem_append_right _ hmemP, hnm, hf.symm⟩
      · obtain ⟨hf, hnm⟩ := hother_filt y true c' hyNe h1
        exact (hmemF _).mpr ⟨c', List.mem_append_right _ hmemP, hnm, hf.symm⟩
  have hsub2 : ∀ c' ∈ F₂, c' ∈ F := fun c' hc' => by
    have hpc : c' ∈ purePermBlock h x b := mem_canonCNF_iff.mp hc'
    obtain ⟨hf, hnm⟩ := hpure_filt b c' hpc
    have hgate : ⟨embX h x, !b⟩ :: c' ∈ permBlockClauses h x b := (List.mem_append.mp hpc).elim
      (fun hr => by obtain ⟨r, _, rfl⟩ := List.mem_map.mp hr
                    exact List.mem_append_left _ (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩))
      (fun hcol => by obtain ⟨col, _, rfl⟩ := List.mem_map.mp hcol
                      exact List.mem_append_right _ (List.mem_map.mpr ⟨col, List.mem_finRange col, rfl⟩))
    have hmemP : ⟨embX h x, !b⟩ :: c' ∈ permBlocksFor h rem := List.mem_flatMap.mpr
      ⟨x, hx, by cases hb : b; exact List.mem_append_left _ (hb ▸ hgate); exact List.mem_append_right _ (hb ▸ hgate)⟩
    exact (hmemF _).mpr ⟨⟨embX h x, !b⟩ :: c', List.mem_append_right _ hmemP, hnm, hf.symm⟩
  have hcov : ∀ c' ∈ F, c' ∈ F₁ ∨ c' ∈ F₂ := fun c' hc' => by
    obtain ⟨c, hc, hnm, rfl⟩ := (hmemF c').mp hc'
    rcases List.mem_append.mp hc with hcx | hcb
    · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hcx
      refine Or.inl (mem_canonCNF_iff.mpr (List.mem_append_left _ ?_)); rw [restrict_liftClauseX]
      exact List.mem_map.mpr ⟨_, mem_canonRestrictCNF_iff.mpr
        ⟨c₀, hc₀, fun hm => hnm (mem_liftClauseX_iff.mpr hm), rfl⟩, rfl⟩
    · obtain ⟨y, hyRem, hyC⟩ := List.mem_flatMap.mp hcb
      by_cases hyx : y = x
      · subst hyx
        have hcheckSide : ∀ (s : Bool), c ∈ permBlockClauses h y s →
            c.filter (fun l => decide (l ≠ PNP.DAGResolutionWidthSize.negLit ⟨embX h y, b⟩)) ∈ F₂ := fun s hs => by
          obtain ⟨d, hd, rfl⟩ := hblk_lit hs
          by_cases hsb : s = b
          · subst hsb; rw [(hpure_filt s d hd).1]; exact mem_canonCNF_iff.mpr hd
          · have hns : (!s) = b := by cases s <;> cases b <;> simp at hsb ⊢
            exact False.elim (hnm (hns ▸ List.mem_cons_self))
        exact Or.inr ((List.mem_append.mp hyC).elim (hcheckSide false) (hcheckSide true))
      · have hyE : y ∈ rem.erase x := (List.mem_erase_of_ne hyx).mpr hyRem
        rcases List.mem_append.mp hyC with h0 | h1
        · rw [(hother_filt y false c hyx h0).1]
          exact Or.inl (mem_canonCNF_iff.mpr (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨y, hyE, List.mem_append_left _ h0⟩)))
        · rw [(hother_filt y true c hyx h1).1]
          exact Or.inl (mem_canonCNF_iff.mpr (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨y, hyE, List.mem_append_right _ h1⟩)))
  have hdisj : cnfsVarDisjoint F₁ F₂ = true := cnfsVarDisjoint_iff.mpr fun c₁ hc₁ l₁ hl₁ c₂ hc₂ l₂ hl₂ => by
    obtain ⟨r₂, c₂v, hl2Eq⟩ := hpure_var (mem_canonCNF_iff.mp hc₂) hl₂; rw [hl2Eq]
    rcases List.mem_append.mp (mem_canonCNF_iff.mp hc₁) with hcx | hcb
    · obtain ⟨c₀, _, rfl⟩ := List.mem_map.mp hcx; obtain ⟨l₀, _, rfl⟩ := List.mem_map.mp hl₁
      exact embX_ne_embY l₀.var x b r₂ c₂v
    · obtain ⟨y, hyE, hyC⟩ := List.mem_flatMap.mp hcb
      have hyNe : y ≠ x := fun hxy => not_mem_erase_of_nodup hnd (hxy ▸ hyE)
      have hside : ∀ s, c₁ ∈ permBlockClauses h y s → l₁.var ≠ embY h x b r₂ c₂v := fun s hs => by
        obtain ⟨d, hd, rfl⟩ := hblk_lit hs
        rcases List.mem_cons.mp hl₁ with rfl | hl'
        · exact embX_ne_embY y x b r₂ c₂v
        · obtain ⟨r₁, c₁v, hv⟩ := hpure_var hd hl'; rw [hv]; exact fun he => hyNe (embY_inj he).1
      exact (List.mem_append.mp hyC).elim (hside false) (hside true)
  simp only [isCompSplit, Bool.and_eq_true, cnfSubsetBool_iff, List.all_eq_true,
    Bool.or_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨hsub1, hsub2⟩, hcov⟩, hdisj⟩

/-- Remaining active `X`-variables at stage `k ≤ Tri h` (all vertices `v ≥ k`). -/
def remVarsAt (h : Nat) (k : Nat) : List (Fin (2 * Tri h)) :=
  (List.finRange (2 * Tri h)).filter fun x => decide (k ≤ x.val / 2)

private theorem remVarsAt_zero (h : Nat) : remVarsAt h 0 = List.finRange (2 * Tri h) :=
  List.filter_eq_self.mpr fun _ _ => by simp

private theorem remVarsAt_nodup (h : Nat) (k : Nat) : (remVarsAt h k).Nodup :=
  (List.nodup_finRange _).filter _

private theorem pyrVarX_mem_remVarsAt {h : Nat} {k : Nat} (hk : k < Tri h) :
    pyrVarX h ⟨k, hk⟩ ∈ remVarsAt h k := by
  refine List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true ?_⟩
  dsimp only [pyrVarX]; omega

private theorem pyrVarY_mem_remVarsAt_erase {h : Nat} {k : Nat} (hk : k < Tri h) :
    pyrVarY h ⟨k, hk⟩ ∈ (remVarsAt h k).erase (pyrVarX h ⟨k, hk⟩) := by
  refine (List.mem_erase_of_ne (pyrVarX_ne_pyrVarY ⟨k, hk⟩ ⟨k, hk⟩).symm).mpr ?_
  refine List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true ?_⟩
  dsimp only [pyrVarY]; omega

private theorem remVarsAt_erase_pair_perm {h : Nat} {k : Nat} (hk : k < Tri h) :
    ∀ x : Fin (2 * Tri h),
      x ∈ ((remVarsAt h k).erase (pyrVarX h ⟨k, hk⟩)).erase (pyrVarY h ⟨k, hk⟩) ↔
      x ∈ remVarsAt h (k + 1) := by
  intro x
  have hnd1 := remVarsAt_nodup h k
  have hnd2 := hnd1.erase (pyrVarX h ⟨k, hk⟩)
  constructor
  · intro hx
    have hneY : x ≠ pyrVarY h ⟨k, hk⟩ := fun he =>
      not_mem_erase_of_nodup hnd2 (he ▸ hx)
    have hx1 : x ∈ (remVarsAt h k).erase (pyrVarX h ⟨k, hk⟩) := List.mem_of_mem_erase hx
    have hneX : x ≠ pyrVarX h ⟨k, hk⟩ := fun he =>
      not_mem_erase_of_nodup hnd1 (he ▸ hx1)
    have hx0 := of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_erase hx1)).2
    have hneDiv : x.val / 2 ≠ k := fun hd => by
      by_cases hm : x.val % 2 = 0
      · exact hneX (Fin.ext (by dsimp only [pyrVarX]; omega))
      · exact hneY (Fin.ext (by dsimp only [pyrVarY]; omega))
    exact List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true (by omega)⟩
  · intro hx
    have hge := of_decide_eq_true (List.mem_filter.mp hx).2
    have hneX : x ≠ pyrVarX h ⟨k, hk⟩ := fun he => by
      have := congrArg Fin.val he; dsimp only [pyrVarX] at this; omega
    have hneY : x ≠ pyrVarY h ⟨k, hk⟩ := fun he => by
      have := congrArg Fin.val he; dsimp only [pyrVarY] at this; omega
    exact (List.mem_erase_of_ne hneY).mpr ((List.mem_erase_of_ne hneX).mpr
      (List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true (by omega)⟩))

private theorem liftWithBlocks_congr_rem {h : Nat} (F_X : CNF (2 * Tri h))
    {r₁ r₂ : List (Fin (2 * Tri h))} (heq : ∀ x, x ∈ r₁ ↔ x ∈ r₂) :
    liftWithBlocks h F_X r₁ = liftWithBlocks h F_X r₂ := by
  refine canonCNF_eq_iff.mpr fun c => ?_
  simp only [List.mem_append, permBlocksFor, List.mem_flatMap]
  constructor
  · rintro (hl | ⟨x, hx, hc⟩)
    · exact Or.inl hl
    · exact Or.inr ⟨x, (heq x).mp hx, hc⟩
  · rintro (hl | ⟨x, hx, hc⟩)
    · exact Or.inl hl
    · exact Or.inr ⟨x, (heq x).mpr hx, hc⟩

/-- Canonical stage-`k` formula for the `CompCacheProof` refutation of `compSepCNF h hh`. -/
def compStageF (h : Nat) (hh : 1 ≤ h) (k : Nat) : CNF (compVars h) :=
  liftWithBlocks h (linStageF h hh k) (remVarsAt h k)

/-- Bottom-up `CCNode` DAG builder for `compSepCNF h hh` using `compSplit` to discard decoupled
`PermPos_h` components immediately after every `embX` branch (`≤ 9 * Tri h + 1` nodes). -/
def compSepCCNodesAux (h : Nat) (hh : 1 ≤ h) :
    (rem : Nat) → rem < Tri h → List (CCNode (compVars h))
  | 0, h0 =>
      have hNpos : 1 ≤ Tri h := PNP.TreeCPDensityCore.tri_pos hh
      let k := Tri h - 1
      have hk : k < Tri h := by omega
      let vk : Fin (Tri h) := ⟨k, hk⟩
      let xV := pyrVarX h vk
      let yV := pyrVarY h vk
      let rem0 := remVarsAt h k
      let rem1 := rem0.erase xV
      let Fk := compStageF h hh k
      let F0r := canonRestrictCNF Fk ⟨embX h xV, false⟩
      let F1r := canonRestrictCNF Fk ⟨embX h xV, true⟩
      let F0 := liftWithBlocks h (canonRestrictCNF (linStageF h hh k) ⟨xV, false⟩) rem1
      let F00r := canonRestrictCNF F0 ⟨embX h yV, false⟩
      let F01r := canonRestrictCNF F0 ⟨embX h yV, true⟩
      [.emptyClause F00r, .emptyClause F01r,
       .branch F0 (embX h yV) 0 1,
       .compSplit F0r F0 (canonCNF (purePermBlock h xV false)) 2,
       .emptyClause F1r,
       .branch Fk (embX h xV) 3 4]
  | rem + 1, hrem =>
      let sub := compSepCCNodesAux h hh rem (by omega)
      let nextIdx := sub.length - 1
      let k := Tri h - 1 - (rem + 1)
      have hk : k < Tri h := by omega
      let vk : Fin (Tri h) := ⟨k, hk⟩
      let xV := pyrVarX h vk
      let yV := pyrVarY h vk
      let rem0 := remVarsAt h k
      let rem1 := rem0.erase xV
      let Fk := compStageF h hh k
      let F0r := canonRestrictCNF Fk ⟨embX h xV, false⟩
      let F1r := canonRestrictCNF Fk ⟨embX h xV, true⟩
      let F0 := liftWithBlocks h (canonRestrictCNF (linStageF h hh k) ⟨xV, false⟩) rem1
      let F1 := liftWithBlocks h (canonRestrictCNF (linStageF h hh k) ⟨xV, true⟩) rem1
      let F00r := canonRestrictCNF F0 ⟨embX h yV, false⟩
      let F01r := canonRestrictCNF F0 ⟨embX h yV, true⟩
      let F10r := canonRestrictCNF F1 ⟨embX h yV, false⟩
      let F11r := canonRestrictCNF F1 ⟨embX h yV, true⟩
      let Fnext := compStageF h hh (k + 1)
      let b := sub.length
      sub ++
        [.emptyClause F00r,
         .compSplit F01r Fnext (canonCNF (purePermBlock h yV true)) nextIdx,
         .branch F0 (embX h yV) b (b + 1),
         .compSplit F0r F0 (canonCNF (purePermBlock h xV false)) (b + 2),
         .compSplit F10r Fnext (canonCNF (purePermBlock h yV false)) nextIdx,
         .compSplit F11r Fnext (canonCNF (purePermBlock h yV true)) nextIdx,
         .branch F1 (embX h yV) (b + 4) (b + 5),
         .compSplit F1r F1 (canonCNF (purePermBlock h xV true)) (b + 6),
         .branch Fk (embX h xV) (b + 3) (b + 7)]

private theorem nil_mem_canonRestrict_lift {h : Nat} {F_X : CNF (2 * Tri h)}
    {rem : List (Fin (2 * Tri h))} {x : Fin (2 * Tri h)} {b : Bool}
    (hnil : [] ∈ canonRestrictCNF F_X ⟨x, b⟩) :
    [] ∈ canonRestrictCNF (liftWithBlocks h F_X rem) ⟨embX h x, b⟩ := by
  obtain ⟨c, hcF, hnm, hfilt⟩ := mem_canonRestrictCNF_iff.mp hnil
  refine mem_canonRestrictCNF_iff.mpr ⟨liftClauseX h c,
    mem_canonCNF_iff.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨c, hcF, rfl⟩)),
    fun hm => hnm (mem_liftClauseX_iff.mp hm), ?_⟩
  rw [restrict_liftClauseX, ← hfilt]; rfl

private theorem compSepCCNodesAux_spec (h : Nat) (hh : 1 ≤ h) :
    ∀ (rem : Nat) (hrem : rem < Tri h),
      let nds := compSepCCNodesAux h hh rem hrem
      nds.length = 9 * rem + 6 ∧
      ccNodesValid [] nds = true ∧
      ∃ hne : nds ≠ [], (nds.getLast hne).formula = compStageF h hh (Tri h - 1 - rem) := by
  intro rem; induction rem with
  | zero =>
      intro _
      have hNpos : 1 ≤ Tri h := PNP.TreeCPDensityCore.tri_pos hh
      let k := Tri h - 1; have hk : k < Tri h := by omega
      let vk : Fin (Tri h) := ⟨k, hk⟩; let xV := pyrVarX h vk; let yV := pyrVarY h vk
      obtain ⟨hnil00X, hnil01X, hnil1X⟩ := linStage_sink_empty h hh
      have hnil00 := nil_mem_canonRestrict_lift (h := h) (rem := (remVarsAt h k).erase xV) hnil00X
      have hnil01 := nil_mem_canonRestrict_lift (h := h) (rem := (remVarsAt h k).erase xV) hnil01X
      have hnil1 := nil_mem_canonRestrict_lift (h := h) (rem := remVarsAt h k) hnil1X
      have hsp0 := compSplit_after_embX (linStageF h hh k) (remVarsAt h k)
        (remVarsAt_nodup h k) xV (pyrVarX_mem_remVarsAt hk) false
      refine ⟨rfl, ?_, List.cons_ne_nil _ _, by simp [compSepCCNodesAux, CCNode.formula]⟩
      dsimp only [compSepCCNodesAux, ccNodesValid, ccNodeValid, CCNode.formula]
      simp only [List.nil_append, List.append_assoc, List.singleton_append,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Bool.and_true, Bool.and_eq_true]
      exact ⟨decide_eq_true hnil00, decide_eq_true hnil01, by simp,
        ⟨hsp0, decide_eq_true (canonCNF_idem _).symm⟩, decide_eq_true hnil1, by simp⟩
  | succ rem ih =>
      intro hrem
      obtain ⟨hLen, hvSub, hneSub, hlastSub⟩ := ih (by omega)
      let sub := compSepCCNodesAux h hh rem (by omega)
      let k := Tri h - 1 - (rem + 1)
      have hk1 : k + 1 < Tri h := by omega
      have hk : k < Tri h := by omega
      let vk : Fin (Tri h) := ⟨k, hk⟩; let xV := pyrVarX h vk; let yV := pyrVarY h vk
      let rem0 := remVarsAt h k; let rem1 := rem0.erase xV
      let Fk := compStageF h hh k
      let F0r := canonRestrictCNF Fk ⟨embX h xV, false⟩; let F1r := canonRestrictCNF Fk ⟨embX h xV, true⟩
      let FX0 := canonRestrictCNF (linStageF h hh k) ⟨xV, false⟩
      let FX1 := canonRestrictCNF (linStageF h hh k) ⟨xV, true⟩
      let F0 := liftWithBlocks h FX0 rem1; let F1 := liftWithBlocks h FX1 rem1
      let F00r := canonRestrictCNF F0 ⟨embX h yV, false⟩; let F01r := canonRestrictCNF F0 ⟨embX h yV, true⟩
      let F10r := canonRestrictCNF F1 ⟨embX h yV, false⟩; let F11r := canonRestrictCNF F1 ⟨embX h yV, true⟩
      let Fnext := compStageF h hh (k + 1)
      have hnoneX : linStageAssign h k xV = none := by rw [linStageAssign_pyrVarX k vk]; simp [vk, k]
      have hnoneY : ∀ bx, assignSet (linStageAssign h k) xV bx yV = none := fun bx => by
        rw [assignSet_ne _ (pyrVarX_ne_pyrVarY vk vk).symm, linStageAssign_pyrVarY k vk]; simp [vk, k]
      have hFX0 : FX0 = residualUnderPartial (linSepCNF h hh) (assignSet (linStageAssign h k) xV false) :=
        canonRestrictCNF_residualUnderPartial _ _ xV hnoneX false
      have hFX1 : FX1 = residualUnderPartial (linSepCNF h hh) (assignSet (linStageAssign h k) xV true) :=
        canonRestrictCNF_residualUnderPartial _ _ xV hnoneX true
      have hnil00 : [] ∈ F00r := nil_mem_canonRestrict_lift (by
        rw [hFX0, canonRestrictCNF_residualUnderPartial _ _ yV (hnoneY false) false]
        exact linStageExt_false_false_empty h hh k hk)
      have hmkSp : ∀ (FX : CNF (2 * Tri h)) (by_ : Bool),
          canonRestrictCNF FX ⟨yV, by_⟩ = linStageF h hh (k + 1) →
          isCompSplit (canonRestrictCNF (liftWithBlocks h FX rem1) ⟨embX h yV, by_⟩)
            Fnext (canonCNF (purePermBlock h yV by_)) = true := fun FX by_ hEq => by
        have h1 := compSplit_after_embX FX rem1 ((remVarsAt_nodup h k).erase xV)
          yV (pyrVarY_mem_remVarsAt_erase hk) by_
        rwa [hEq, liftWithBlocks_congr_rem _ (remVarsAt_erase_pair_perm hk)] at h1
      have hsp0 := compSplit_after_embX (linStageF h hh k) rem0
        (remVarsAt_nodup h k) xV (pyrVarX_mem_remVarsAt hk) false
      have hsp1 := compSplit_after_embX (linStageF h hh k) rem0
        (remVarsAt_nodup h k) xV (pyrVarX_mem_remVarsAt hk) true
      have hsp01 := hmkSp FX0 true (by
        rw [hFX0, canonRestrictCNF_residualUnderPartial _ _ yV (hnoneY false) true]
        exact linStageExt_residual_eq_succ h hh k hk1 false true (Or.inr rfl))
      have hsp10 := hmkSp FX1 false (by
        rw [hFX1, canonRestrictCNF_residualUnderPartial _ _ yV (hnoneY true) false]
        exact linStageExt_residual_eq_succ h hh k hk1 true false (Or.inl rfl))
      have hsp11 := hmkSp FX1 true (by
        rw [hFX1, canonRestrictCNF_residualUnderPartial _ _ yV (hnoneY true) true]
        exact linStageExt_residual_eq_succ h hh k hk1 true true (Or.inl rfl))
      have hposSub : 0 < sub.length := List.length_pos_of_ne_nil hneSub
      let b := sub.length; let nextIdx := b - 1
      let extra : List (CCNode (compVars h)) :=
        [.emptyClause F00r, .compSplit F01r Fnext (canonCNF (purePermBlock h yV true)) nextIdx,
         .branch F0 (embX h yV) b (b + 1), .compSplit F0r F0 (canonCNF (purePermBlock h xV false)) (b + 2),
         .compSplit F10r Fnext (canonCNF (purePermBlock h yV false)) nextIdx,
         .compSplit F11r Fnext (canonCNF (purePermBlock h yV true)) nextIdx,
         .branch F1 (embX h yV) (b + 4) (b + 5), .compSplit F1r F1 (canonCNF (purePermBlock h xV true)) (b + 6),
         .branch Fk (embX h xV) (b + 3) (b + 7)]
      let m0 := sub.map CCNode.formula; have hm0Len : m0.length = b := List.length_map _
      have hNext0 : m0[nextIdx]? = some Fnext := by
        dsimp only [m0, Fnext]; rw [List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some,
          ← List.getLast_eq_getElem hneSub, hlastSub, show Tri h - 1 - rem = k + 1 by omega]
      have hgetP : ∀ (t : List (CNF (compVars h))), (let m := m0 ++ t; m[nextIdx]?) = some Fnext := fun t => by
        dsimp only; rw [List.getElem?_append_left (by omega : nextIdx < m0.length), hNext0]
      have hgetT : ∀ (t : List (CNF (compVars h))) (j : Nat), (let m := m0 ++ t; m[b + j]?) = t[j]? := fun t j => by
        dsimp only; rw [List.getElem?_append_right (by omega : m0.length ≤ b + j), hm0Len, Nat.add_sub_cancel_left]
      have hvAll : ccNodesValid [] (sub ++ extra) = true := by
        rw [ccNodesValid_append, hvSub, Bool.true_and, List.nil_append]
        dsimp only [extra, ccNodesValid, CCNode.formula]
        simp only [List.append_assoc, List.cons_append, List.nil_append, Bool.and_true, Bool.and_eq_true]
        dsimp only [m0] at hgetP hgetT
        refine ⟨by dsimp only [ccNodeValid]; exact decide_eq_true hnil00, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [ccNodeValid]; rw [hgetP [F00r], hsp01]
          simp only [Bool.true_and, decide_eq_true_eq]; exact (canonCNF_idem _).symm
        · dsimp only [ccNodeValid]; have h1 := hgetT [F00r, F01r] 0; rw [Nat.add_zero] at h1
          rw [h1, hgetT [F00r, F01r] 1]; simp [F00r, F01r]
        · dsimp only [ccNodeValid]; rw [hgetT [F00r, F01r, F0] 2]
          change (isCompSplit F0r F0 (canonCNF (purePermBlock h xV false)) && decide (F0 = canonCNF F0)) = true
          have hsp0' : isCompSplit F0r F0 (canonCNF (purePermBlock h xV false)) = true := hsp0
          rw [hsp0']; simp only [Bool.true_and, decide_eq_true_eq]; exact (canonCNF_idem _).symm
        · dsimp only [ccNodeValid]; rw [hgetP [F00r, F01r, F0, F0r], hsp10]
          simp only [Bool.true_and, decide_eq_true_eq]; exact (canonCNF_idem _).symm
        · dsimp only [ccNodeValid]; rw [hgetP [F00r, F01r, F0, F0r, F10r], hsp11]
          simp only [Bool.true_and, decide_eq_true_eq]; exact (canonCNF_idem _).symm
        · dsimp only [ccNodeValid]
          rw [hgetT [F00r, F01r, F0, F0r, F10r, F11r] 4, hgetT [F00r, F01r, F0, F0r, F10r, F11r] 5]; simp [F10r, F11r]
        · dsimp only [ccNodeValid]; rw [hgetT [F00r, F01r, F0, F0r, F10r, F11r, F1] 6]
          change (isCompSplit F1r F1 (canonCNF (purePermBlock h xV true)) && decide (F1 = canonCNF F1)) = true
          have hsp1' : isCompSplit F1r F1 (canonCNF (purePermBlock h xV true)) = true := hsp1
          rw [hsp1']; simp only [Bool.true_and, decide_eq_true_eq]; exact (canonCNF_idem _).symm
        · dsimp only [ccNodeValid]
          let ts := [F00r, F01r, F0, F0r, F10r, F11r, F1, F1r]
          rw [hgetT ts 3, hgetT ts 7]; simp [ts, F0r, F1r]
      refine ⟨by change (sub ++ extra).length = 9 * (rem + 1) + 6; have : sub.length = 9 * rem + 6 := hLen
                 simp only [List.length_append, extra, List.length_cons, List.length_nil]; omega,
        hvAll, List.append_ne_nil_of_right_ne_nil sub (List.cons_ne_nil _ _), ?_⟩
      change ((sub ++ extra).getLast _).formula = compStageF h hh k
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl

/-- **Polynomial-Size Component-Caching Refutation of `compSepCNF h hh`:**
size `9 * Tri h - 3 ≤ 9 * (h + 1) ^ 2`. -/
def compSepCompCacheProof (h : Nat) (hh : 1 ≤ h) : CompCacheProof (compSepCNF h hh) :=
  have hpos : 1 ≤ Tri h := PNP.TreeCPDensityCore.tri_pos hh
  have hsp := compSepCCNodesAux_spec h hh (Tri h - 1) (by omega)
  { nodes := compSepCCNodesAux h hh (Tri h - 1) (by omega)
    valid := hsp.2.1
    nonempty := hsp.2.2.choose
    root_formula := by
      have hsub : Tri h - 1 - (Tri h - 1) = 0 := Nat.sub_self _
      rw [hsp.2.2.choose_spec, hsub, compStageF, liftWithBlocks, linStageF,
        linStageAssign_zero, residualUnderPartial_empty, remVarsAt_zero]
      refine canonCNF_eq_iff.mpr fun c => ?_
      simp only [compSepCNF, List.mem_append, List.mem_map]
      constructor
      · rintro (⟨c₀, hc₀, rfl⟩ | hr)
        · exact Or.inl ⟨c₀, mem_canonCNF_iff.mp hc₀, rfl⟩
        · exact Or.inr hr
      · rintro (⟨c₀, hc₀, rfl⟩ | hr)
        · exact Or.inl ⟨c₀, mem_canonCNF_iff.mpr hc₀, rfl⟩
        · exact Or.inr hr }

/-- Explicit quadratic size bound for `CompCacheProof (compSepCNF h hh)`:
`P.size ≤ 9 * (h + 1) ^ 2`. -/
theorem compSepCNF_poly_compCache_refutation (h : Nat) (hh : 1 ≤ h) :
    ∃ P : CompCacheProof (compSepCNF h hh), P.size ≤ 9 * (h + 1) ^ 2 := by
  have hpos : 1 ≤ Tri h := PNP.TreeCPDensityCore.tri_pos hh
  have hsp := compSepCCNodesAux_spec h hh (Tri h - 1) (by omega)
  refine ⟨compSepCompCacheProof h hh, ?_⟩
  have hlen : (compSepCompCacheProof h hh).size = 9 * (Tri h - 1) + 6 := hsp.1
  have hsq : Tri h ≤ (h + 1) * (h + 1) := tri_le_sq h
  rw [hlen, Nat.pow_two]; omega


/-! ### Part 2C: Permutation-Grid Survival & Partial-Assignment Recovery (`decodeRhoX`) -/

private theorem canonRestrictCNF_residualUnderPartial_of_none_or_eq {n : Nat} (F : CNF n)
    (ρ : PartialAssign n) (v : Fin n) (b : Bool)
    (h : ρ v = none ∨ ρ v = some b) :
    canonRestrictCNF (residualUnderPartial F ρ) ⟨v, b⟩ =
      residualUnderPartial F (assignSet ρ v b) := by
  rcases h with hnone | hsome
  · exact canonRestrictCNF_residualUnderPartial F ρ v hnone b
  · have hρeq : assignSet ρ v b = ρ := by
      funext u
      by_cases huv : u = v
      · subst huv; rw [assignSet_self, hsome]
      · exact assignSet_ne ρ huv b
    rw [hρeq]
    have hnoV : ∀ c ∈ residualUnderPartial F ρ, ∀ l ∈ c, l.var ≠ v := by
      intro c hc l hl hlv
      obtain ⟨c₀, _, hns, rfl⟩ := mem_residualUnderPartial_iff.mp hc
      obtain ⟨hl₀, hnf⟩ := List.mem_filter.mp hl
      cases hs : l.sign
      · cases hb : b
        · exact hns l hl₀ (by rw [hlv, hsome, hs, hb])
        · dsimp only [Lit.falsifiedBy] at hnf
          rw [hlv, hsome, hs, hb] at hnf; cases hnf
      · cases hb : b
        · dsimp only [Lit.falsifiedBy] at hnf
          rw [hlv, hsome, hs, hb] at hnf; cases hnf
        · exact hns l hl₀ (by rw [hlv, hsome, hs, hb])
    have heq : ∀ c', c' ∈ canonRestrictCNF (residualUnderPartial F ρ) ⟨v, b⟩ ↔
        c' ∈ residualUnderPartial F ρ := by
      intro c'
      rw [mem_canonRestrictCNF_iff]
      constructor
      · rintro ⟨c, hc, _, rfl⟩
        have hfilt : c.filter (fun l => decide (l ≠ PNP.DAGResolutionWidthSize.negLit ⟨v, b⟩)) = c :=
          List.filter_eq_self.mpr fun l hl =>
            decide_eq_true (fun heq => hnoV c hc l hl (congrArg Lit.var heq))
        rwa [hfilt]
      · intro hc
        refine ⟨c', hc, fun hm => hnoV c' hc _ hm rfl, ?_⟩
        exact (List.filter_eq_self.mpr fun l hl =>
          decide_eq_true (show l ≠ PNP.DAGResolutionWidthSize.negLit ⟨v, b⟩ from
            fun heq => hnoV c' hc l hl (congrArg Lit.var heq))).symm
    dsimp only [canonRestrictCNF, residualUnderPartial] at heq ⊢
    refine canonCNF_eq_iff.mpr fun c' => ?_
    exact (mem_canonCNF_iff.symm.trans (heq c')).trans mem_canonCNF_iff

/-- Check whether variable `v : Fin (compVars h)` belongs to grid block `Y(x, s)`. -/
def isYBlockVar (h : Nat) (x : Fin (2 * Tri h)) (s : Bool) (v : Fin (compVars h)) : Bool :=
  decide (2 * Tri h ≤ v.val) &&
  decide ((v.val - 2 * Tri h) / (h * h) = 2 * x.val + (if s then 1 else 0))

/-- Row index `r < h` decoded from a grid variable `v` in `compVars h`. -/
def yRowOf (h : Nat) (v : Fin (compVars h)) : Nat :=
  ((v.val - 2 * Tri h) % (h * h)) / h

/-- Column index `c < h` decoded from a grid variable `v` in `compVars h`. -/
def yColOf (h : Nat) (v : Fin (compVars h)) : Nat :=
  ((v.val - 2 * Tri h) % (h * h)) % h

private theorem isYBlockVar_embX (h : Nat) (x y : Fin (2 * Tri h)) (s : Bool) :
    isYBlockVar h x s (embX h y) = false := by
  dsimp only [isYBlockVar, embX]
  have hlt : ¬ (2 * Tri h ≤ y.val) := by omega
  simp only [hlt, decide_false, Bool.false_and]

private theorem isYBlockVar_embY {h : Nat} (x y : Fin (2 * Tri h)) (s s' : Bool) (r c : Fin h) :
    isYBlockVar h x s (embY h y s' r c) = (decide (y = x) && decide (s' = s)) := by
  have hpos : 0 < h := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
  have hsq : 0 < h * h := Nat.mul_pos hpos hpos
  have hcell : r.val * h + c.val < h * h := by
    have h1 : (r.val + 1) * h ≤ h * h := Nat.mul_le_mul_right h (Nat.succ_le_of_lt r.isLt)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  dsimp only [isYBlockVar, embY]
  have hge : 2 * Tri h ≤ 2 * Tri h + (2 * y.val + if s' = true then 1 else 0) * (h * h) +
      (r.val * h + c.val) := by omega
  have hsub : 2 * Tri h + (2 * y.val + if s' = true then 1 else 0) * (h * h) +
      (r.val * h + c.val) - 2 * Tri h =
      (2 * y.val + if s' = true then 1 else 0) * (h * h) + (r.val * h + c.val) := by omega
  have hdiv : ((2 * y.val + if s' = true then 1 else 0) * (h * h) + (r.val * h + c.val)) / (h * h) =
      2 * y.val + if s' = true then 1 else 0 := by
    rw [Nat.mul_comm _ (h * h), Nat.mul_add_div hsq, Nat.div_eq_of_lt hcell, Nat.add_zero]
  rw [decide_eq_true hge, Bool.true_and, hsub, hdiv]
  by_cases hyx : y = x
  · subst hyx
    by_cases hss : s' = s
    · subst hss; simp
    · cases s' <;> cases s <;> simp at hss ⊢
  · have hne : 2 * y.val + (if s' = true then 1 else 0) ≠
        2 * x.val + (if s = true then 1 else 0) := by
      intro heq
      apply hyx; apply Fin.ext
      cases s' <;> cases s <;> simp at heq <;> omega
    simp [hne, hyx]

private theorem yRowOf_embY {h : Nat} (x : Fin (2 * Tri h)) (s : Bool) (r c : Fin h) :
    yRowOf h (embY h x s r c) = r.val := by
  have hpos : 0 < h := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
  have hcell : r.val * h + c.val < h * h := by
    have h1 : (r.val + 1) * h ≤ h * h := Nat.mul_le_mul_right h (Nat.succ_le_of_lt r.isLt)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  dsimp only [yRowOf, embY]
  have hsub : 2 * Tri h + (2 * x.val + if s = true then 1 else 0) * (h * h) +
      (r.val * h + c.val) - 2 * Tri h =
      (h * h) * (2 * x.val + if s = true then 1 else 0) + (r.val * h + c.val) := by
    rw [Nat.mul_comm (h * h)]; omega
  rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt hcell, Nat.mul_comm r.val h,
    Nat.mul_add_div hpos, Nat.div_eq_of_lt c.isLt, Nat.add_zero]

private theorem yColOf_embY {h : Nat} (x : Fin (2 * Tri h)) (s : Bool) (r c : Fin h) :
    yColOf h (embY h x s r c) = c.val := by
  have hcell : r.val * h + c.val < h * h := by
    have h1 : (r.val + 1) * h ≤ h * h := Nat.mul_le_mul_right h (Nat.succ_le_of_lt r.isLt)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  dsimp only [yColOf, embY]
  have hsub : 2 * Tri h + (2 * x.val + if s = true then 1 else 0) * (h * h) +
      (r.val * h + c.val) - 2 * Tri h =
      (h * h) * (2 * x.val + if s = true then 1 else 0) + (r.val * h + c.val) := by
    rw [Nat.mul_comm (h * h)]; omega
  rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt hcell, Nat.mul_comm r.val h,
    Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]

/-- Project a clause onto its literals inside grid block `Y(x, s)`. -/
def projYBlock (h : Nat) (x : Fin (2 * Tri h)) (s : Bool) (c : Clause (compVars h)) :
    Clause (compVars h) :=
  c.filter fun l => isYBlockVar h x s l.var

/-- Check whether row `r` of block `Y(x, s)` still has a live row-confined clause in `F`. -/
def rowAlive (h : Nat) (F : CNF (compVars h)) (x : Fin (2 * Tri h)) (s : Bool) (r : Fin h) : Bool :=
  F.any fun c =>
    let py := projYBlock h x s c
    !(py.isEmpty) && py.all (fun l => decide (yRowOf h l.var = r.val))

/-- Check whether column `col` of block `Y(x, s)` still has a live column-confined clause in `F`. -/
def colAlive (h : Nat) (F : CNF (compVars h)) (x : Fin (2 * Tri h)) (s : Bool) (col : Fin h) : Bool :=
  F.any fun c =>
    let py := projYBlock h x s c
    !(py.isEmpty) && py.all (fun l => decide (yColOf h l.var = col.val))

/-- Indicator list of rows of `Y(x, s)` already satisfied (dead) in `F`. -/
def rowDeadList (h : Nat) (F : CNF (compVars h)) (x : Fin (2 * Tri h)) (s : Bool) : List Bool :=
  (List.finRange h).map fun r => !(rowAlive h F x s r)

/-- Indicator function of columns of `Y(x, s)` already satisfied (dead) in `F`. -/
def colDeadFn (h : Nat) (F : CNF (compVars h)) (x : Fin (2 * Tri h)) (s : Bool) : Fin h → Bool :=
  fun col => !(colAlive h F x s col)

/-- Check whether `F` contains any clause mentioning a variable of block `Y(x, s)`. -/
def hasYBlock (h : Nat) (F : CNF (compVars h)) (x : Fin (2 * Tri h)) (s : Bool) : Bool :=
  F.any fun c => c.any fun l => isYBlockVar h x s l.var

/-- Decode the partial assignment `ρ_X` directly from a residual CNF `F` via the survival status
of `Y(x, false)` and `Y(x, true)`. -/
def decodeRhoX (h : Nat) (F : CNF (compVars h)) : PartialAssign (2 * Tri h) :=
  fun x =>
    match hasYBlock h F x false, hasYBlock h F x true with
    | true, true => none
    | true, false => some false
    | false, true => some true
    | false, false => none

/-- Reachable walk in a `FormulaCacheProof cnf` tracking the accumulated partial assignment `ρ`. -/
inductive FCPartialWalk {n : Nat} {cnf : CNF n} (P : FormulaCacheProof cnf) :
    Nat → PartialAssign n → Prop where
  | root : FCPartialWalk P (P.nodes.length - 1) (emptyAssign n)
  | stepUnit {u child : Nat} {ρ : PartialAssign n} {F : CNF n} {l : Lit n}
      (hw : FCPartialWalk P u ρ)
      (hget : P.nodes[u]? = some (.unitProp F l child))
      (hagree : ρ l.var = none ∨ ρ l.var = some l.sign) :
      FCPartialWalk P child (assignSet ρ l.var l.sign)
  | stepBranch {u iF iT : Nat} {ρ : PartialAssign n} {F : CNF n} {v : Fin n} (b : Bool)
      (hw : FCPartialWalk P u ρ)
      (hget : P.nodes[u]? = some (.branch F v iF iT))
      (hagree : ρ v = none ∨ ρ v = some b) :
      FCPartialWalk P (if b then iT else iF) (assignSet ρ v b)

private theorem fcPartialWalk_spec {n : Nat} {cnf : CNF n} {P : FormulaCacheProof cnf}
    {u : Nat} {ρ : PartialAssign n} (hw : FCPartialWalk P u ρ) :
    u < P.nodes.length ∧
    ∃ nd, P.nodes[u]? = some nd ∧ nd.formula = residualUnderPartial cnf ρ := by
  have hprev : ∀ {u' k : Nat} {F' : CNF n}, u' < P.nodes.length →
      (let prev := (P.nodes.take u').map FCNode.formula; prev[k]?) = some F' →
      k < P.nodes.length ∧ ∃ nd, P.nodes[k]? = some nd ∧ nd.formula = F' := by
    intro u' k F' huLt hgetC
    dsimp only at hgetC
    have hlt : k < u' := by
      have h1 := (List.getElem?_eq_some_iff.mp hgetC).1
      rw [List.length_map, List.length_take] at h1; omega
    have hkLt : k < P.nodes.length := Nat.lt_trans hlt huLt
    have hgetN : P.nodes[k]? = some P.nodes[k] := List.getElem?_eq_getElem hkLt
    rw [List.getElem?_map, List.getElem?_take_of_lt hlt, hgetN] at hgetC
    exact ⟨hkLt, P.nodes[k], hgetN, Option.some.inj hgetC⟩
  induction hw with
  | root =>
      have hpos : 0 < P.nodes.length := P.one_le_size
      refine ⟨by omega, P.nodes.getLast P.nonempty,
        by rw [List.getElem?_eq_getElem (by omega), List.getLast_eq_getElem],
        by rw [P.root_formula, residualUnderPartial_empty]⟩
  | @stepUnit u child ρ F l hw hget hagree ih =>
      obtain ⟨huLt, _, hget', hform⟩ := ih; rw [hget] at hget'; cases hget'
      dsimp only [FCNode.formula] at hform
      have hloc := fcNodesValid_at P.valid hget
      simp only [fcNodeValid, Bool.and_eq_true, decide_eq_true_eq] at hloc
      let prevF := (P.nodes.take u).map FCNode.formula
      rcases hgetC : prevF[child]? with _ | F'
      · rw [hgetC] at hloc; cases hloc.2
      · rw [hgetC] at hloc; obtain ⟨hkLt, ndC, hgetN, hFeq⟩ := hprev huLt hgetC
        refine ⟨hkLt, ndC, hgetN, ?_⟩
        rw [hFeq, of_decide_eq_true hloc.2, hform]
        exact canonRestrictCNF_residualUnderPartial_of_none_or_eq cnf ρ l.var l.sign hagree
  | @stepBranch u iF iT ρ F v b hw hget hagree ih =>
      obtain ⟨huLt, _, hget', hform⟩ := ih; rw [hget] at hget'; cases hget'
      dsimp only [FCNode.formula] at hform
      have hloc := fcNodesValid_at P.valid hget; dsimp only [fcNodeValid] at hloc
      let prevF := (P.nodes.take u).map FCNode.formula
      rcases hgetF : prevF[iF]? with _ | FF
      · rw [hgetF] at hloc; cases hloc
      · rcases hgetT : prevF[iT]? with _ | FT
        · rw [hgetF, hgetT] at hloc; cases hloc
        · rw [hgetF, hgetT] at hloc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hloc
          cases b with
          | false =>
              obtain ⟨hkLt, ndF, hgetN, hFeq⟩ := hprev huLt hgetF
              refine ⟨hkLt, ndF, hgetN, ?_⟩
              rw [hFeq, hloc.1, hform]
              exact canonRestrictCNF_residualUnderPartial_of_none_or_eq cnf ρ v false hagree
          | true =>
              obtain ⟨hkLt, ndT, hgetN, hFeq⟩ := hprev huLt hgetT
              refine ⟨hkLt, ndT, hgetN, ?_⟩
              rw [hFeq, hloc.2, hform]
              exact canonRestrictCNF_residualUnderPartial_of_none_or_eq cnf ρ v true hagree

/-- Helper: check if partial assignment `ρ` agrees with permutation `p` on grid block `Y(x, s)`. -/
def agreesOnYBlock {h : Nat} (hh : 1 ≤ h) (x : Fin (2 * Tri h)) (s : Bool)
    (p : List (Fin h)) (ρ : PartialAssign (compVars h)) : Prop :=
  ∀ (r c : Fin h) (b : Bool),
    ρ (embY h x s r c) = some b → b = decide (c = p.getD r.val ⟨0, hh⟩)

private theorem matchesRC_of_eq_indicators {h : Nat} (hh : 1 ≤ h) (C : Fin h → Bool)
    (R : Fin h → Bool) (p : List (Fin h)) (hlen : p.length = h)
    (hmatch : ∀ r : Fin h, C (p.getD r.val ⟨0, hh⟩) = R r) :
    matchesRC C ((List.finRange h).map R) p = true := by
  suffices ∀ (k : Nat) (hk : k ≤ h),
      matchesRC C (((List.finRange h).drop k).map R) (p.drop k) = true by
    simpa using this 0 (Nat.zero_le h)
  intro k hk
  induction hmk : h - k generalizing k with
  | zero =>
      have h1 : (List.finRange h).drop k = [] := List.drop_eq_nil_of_le (by rw [List.length_finRange]; omega)
      have h2 : p.drop k = [] := List.drop_eq_nil_of_le (by omega)
      rw [h1, h2]; rfl
  | succ d ih =>
      have hlt : k < h := by omega
      have hdrop1 : (List.finRange h).drop k = ⟨k, hlt⟩ :: (List.finRange h).drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by rw [List.length_finRange]; exact hlt)]
        simp [List.getElem_finRange]
      have hdrop2 : p.drop k = p[k]'(by omega) :: p.drop (k + 1) :=
        List.drop_eq_getElem_cons (by omega)
      rw [hdrop1, List.map_cons, hdrop2, matchesRC]
      have hgetD : p.getD k ⟨0, hh⟩ = p[k]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      have hcur := hmatch ⟨k, hlt⟩
      rw [hgetD] at hcur
      rw [hcur, beq_self_eq_true, Bool.true_and]
      exact ih (k + 1) (by omega) (by omega)

/-- **Permutation Row/Column Fingerprint Survival Lemma:**
for `h = 2 * m` (`2 ≤ m`) and any `P : FormulaCacheProof (compSepCNF (2 * m) hh)` of size
`< Nat.choose (2 * m) m`, every block `(x, s)` admits a permutation `p` whose matrix assignment
never gets erased (and never reaches `m` satisfied rows) along any walk in `P` that avoids setting
`embX (2 * m) x = !s`. -/
theorem permPos_exists_surviving_perm {m : Nat} (hm : 2 ≤ m)
    (P : FormulaCacheProof (compSepCNF (2 * m) (by omega)))
    (hlt : P.size < Nat.choose (2 * m) m)
    (x : Fin (2 * Tri (2 * m))) (s : Bool) :
    ∃ p ∈ allBijectionsAux (2 * m) (List.finRange (2 * m)),
      ∀ u ρ, FCPartialWalk P u ρ →
        agreesOnYBlock (by omega : 1 ≤ 2 * m) x s p ρ →
        ρ (embX (2 * m) x) ≠ some (!s) →
        ((List.finRange (2 * m)).filter fun r =>
          ρ (embY (2 * m) x s r (p.getD r.val ⟨0, by omega⟩)) == some true).length < m ∧
        ∀ nd, P.nodes[u]? = some nd → hasYBlock (2 * m) nd.formula x s = true := by
  let h := 2 * m; have hh1 : 1 ≤ h := by omega
  let pairs : List (List Bool × (Fin h → Bool)) := P.nodes.filterMap fun nd =>
    let R := rowDeadList h nd.formula x s; let C := colDeadFn h nd.formula x s
    if (R.filter (· == true)).length = m ∧ ((List.finRange h).filter C).length = m then some (R, C) else none
  have hlenPairs : pairs.length < Nat.choose h m :=
    Nat.lt_of_le_of_lt (List.length_filterMap_le _ _) hlt
  have hbal : ∀ rc ∈ pairs, rc.1.length = h ∧ (rc.1.filter (· == true)).length = m ∧
      ((List.finRange h).filter rc.2).length = m := by
    intro rc hrc; obtain ⟨nd, _, hfm⟩ := List.mem_filterMap.mp hrc
    dsimp only at hfm; split at hfm
    · next hcond => cases hfm; exact ⟨by simp [rowDeadList], hcond.1, hcond.2⟩
    · cases hfm
  obtain ⟨p, hpMem, hpAvoid⟩ := exists_nonmatching_bijection pairs hlenPairs hbal
  obtain ⟨hpLen, hpNd, hpRange⟩ :=
    allBijectionsAux_mem_spec h (List.finRange h) (List.nodup_finRange h) List.length_finRange p hpMem
  let pFun : Fin h → Fin h := fun r => p.getD r.val ⟨0, hh1⟩
  have hpFun_eq : ∀ r : Fin h, pFun r = p[r.val]'(by omega) := fun r => by
    dsimp only [pFun]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have hpFun_inj : ∀ r₁ r₂ : Fin h, pFun r₁ = pFun r₂ → r₁ = r₂ := fun r₁ r₂ heq => by
    rw [hpFun_eq, hpFun_eq] at heq; exact Fin.ext ((List.Nodup.getElem_inj_iff hpNd).mp heq)
  have hpFun_surj : ∀ c : Fin h, ∃ r : Fin h, pFun r = c := fun c => by
    obtain ⟨idx, hidx, hval⟩ := List.mem_iff_getElem.mp ((hpRange c).mpr (List.mem_finRange c))
    exact ⟨⟨idx, by omega⟩, by rw [hpFun_eq]; exact hval⟩
  have hchar : ∀ (ρ : PartialAssign (compVars h)),
      agreesOnYBlock hh1 x s p ρ → ρ (embX h x) ≠ some (!s) →
      let F := residualUnderPartial (compSepCNF h hh1) ρ
      (∀ r : Fin h, rowAlive h F x s r = true ↔ ρ (embY h x s r (pFun r)) ≠ some true) ∧
      (∀ c : Fin h, colAlive h F x s c = true ↔
        ∀ r : Fin h, pFun r = c → ρ (embY h x s r c) ≠ some true) := by
    intro ρ hagr hnx; let F := residualUnderPartial (compSepCNF h hh1) ρ
    have hmemBlock : ∀ c, c ∈ permBlockClauses h x s → c ∈ compSepCNF h hh1 := fun c hc =>
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨x, List.mem_finRange x, by
        cases s; exact List.mem_append_left _ hc; exact List.mem_append_right _ hc⟩)
    have hmemRow : ∀ r : Fin h, permRowClause h x s r ∈ compSepCNF h hh1 := fun r =>
      hmemBlock _ (List.mem_append_left _ (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩))
    have hmemCol : ∀ c : Fin h, permColClause h x s c ∈ compSepCNF h hh1 := fun c =>
      hmemBlock _ (List.mem_append_right _ (List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩))
    have horig : ∀ c₀ ∈ compSepCNF h hh1, ∀ l₀ ∈ c₀, isYBlockVar h x s l₀.var = true →
        (∃ r₀ : Fin h, c₀ = permRowClause h x s r₀) ∨ (∃ c₀v : Fin h, c₀ = permColClause h x s c₀v) := by
      intro c₀ hc₀ l₀ hl₀ hlY
      rcases List.mem_append.mp hc₀ with hlin | hblk
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hlin; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl₀
        dsimp only [liftLitX] at hlY; rw [isYBlockVar_embX] at hlY; cases hlY
      · obtain ⟨y, _, hyC⟩ := List.mem_flatMap.mp hblk
        have hside : ∀ s', c₀ ∈ permBlockClauses h y s' →
            (∃ r₀ : Fin h, c₀ = permRowClause h x s r₀) ∨
            (∃ c₀v : Fin h, c₀ = permColClause h x s c₀v) := fun s' hs' => by
          rcases List.mem_append.mp hs' with hr | hcol
          · obtain ⟨r₀, _, rfl⟩ := List.mem_map.mp hr
            rcases List.mem_cons.mp hl₀ with rfl | hl'
            · rw [isYBlockVar_embX] at hlY; cases hlY
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl'; rw [isYBlockVar_embY] at hlY
              have hxy : y = x ∧ s' = s := by simpa only [Bool.and_eq_true, decide_eq_true_eq] using hlY
              obtain ⟨rfl, rfl⟩ := hxy; exact Or.inl ⟨r₀, rfl⟩
          · obtain ⟨c₀v, _, rfl⟩ := List.mem_map.mp hcol
            rcases List.mem_cons.mp hl₀ with rfl | hl'
            · rw [isYBlockVar_embX] at hlY; cases hlY
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl'; rw [isYBlockVar_embY] at hlY
              have hxy : y = x ∧ s' = s := by simpa only [Bool.and_eq_true, decide_eq_true_eq] using hlY
              obtain ⟨rfl, rfl⟩ := hxy; exact Or.inr ⟨c₀v, rfl⟩
        rcases List.mem_append.mp hyC with h0 | h1
        · exact hside false h0
        · exact hside true h1
    have hcellAlive : ∀ (c₀ : Clause (compVars h)) (r : Fin h),
        ⟨embY h x s r (pFun r), true⟩ ∈ c₀ →
        ⟨embY h x s r (pFun r), true⟩ ∈ projYBlock h x s (c₀.filter (fun l => !(l.falsifiedBy ρ))) := fun c₀ r hm =>
      List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hm, by
        dsimp only [Lit.falsifiedBy]; cases hval : ρ (embY h x s r (pFun r)) with
        | none => rfl
        | some b => have hb := hagr r (pFun r) b hval; dsimp only [pFun] at hb; simp at hb; subst hb; rfl⟩,
        by rw [isYBlockVar_embY]; simp⟩
    have hrow : ∀ r : Fin h, rowAlive h F x s r = true ↔ ρ (embY h x s r (pFun r)) ≠ some true := by
      intro r; constructor
      · intro hal hT
        obtain ⟨c, hcF, hcProp⟩ := List.any_eq_true.mp hal
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
          List.all_eq_true, decide_eq_true_eq] at hcProp
        obtain ⟨hne, hallR⟩ := hcProp; obtain ⟨c₀, hc₀M, hns, rfl⟩ := mem_residualUnderPartial_iff.mp hcF
        rcases hpy : projYBlock h x s (c₀.filter (fun l => !(l.falsifiedBy ρ))) with _ | ⟨l₀, _⟩
        · exact hne hpy
        · have hl₀M : l₀ ∈ projYBlock h x s (c₀.filter (fun l => !(l.falsifiedBy ρ))) := by
            rw [hpy]; exact List.mem_cons_self
          have hl₀Y := (List.mem_filter.mp hl₀M).2; have hl₀C₀ := (List.mem_filter.mp (List.mem_filter.mp hl₀M).1).1
          rcases horig c₀ hc₀M l₀ hl₀C₀ hl₀Y with ⟨r₀, rfl⟩ | ⟨c₀v, rfl⟩
          · have hrEq : r₀ = r := by
              rcases List.mem_cons.mp hl₀C₀ with rfl | hl'
              · rw [isYBlockVar_embX] at hl₀Y; cases hl₀Y
              · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl'
                exact Fin.ext (by have := hallR _ hl₀M; rwa [yRowOf_embY] at this)
            subst hrEq
            exact hns _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨pFun r₀, List.mem_finRange _, rfl⟩)) hT
          · obtain ⟨r', hr'⟩ := hpFun_surj c₀v
            have hr'Ne : r' ≠ r := fun hrr => by
              subst hrr
              exact hns _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r', List.mem_finRange _, rfl⟩)) (hr' ▸ hT)
            have hlA := hcellAlive (permColClause h x s c₀v) r'
              (by rw [hr']; exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r', List.mem_finRange _, rfl⟩))
            exact hr'Ne (Fin.ext (by have := hallR _ hlA; rwa [yRowOf_embY] at this))
      · intro hnt
        have hns : ∀ l ∈ permRowClause h x s r, ρ l.var ≠ some l.sign := fun l hl hs => by
          rcases List.mem_cons.mp hl with rfl | hl'
          · exact hnx hs
          · obtain ⟨cv, _, rfl⟩ := List.mem_map.mp hl'
            have hceq : cv = pFun r := of_decide_eq_true (hagr r cv true hs).symm
            exact hnt (hceq ▸ hs)
        let cRes := (permRowClause h x s r).filter (fun l => !(l.falsifiedBy ρ))
        have hlIn := hcellAlive (permRowClause h x s r) r
          (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨pFun r, List.mem_finRange _, rfl⟩))
        refine List.any_eq_true.mpr ⟨cRes, mem_residualUnderPartial_iff.mpr ⟨_, hmemRow r, hns, rfl⟩, ?_⟩
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true, decide_eq_true_eq]
        refine ⟨fun he => (by rw [he] at hlIn; cases hlIn), fun l hl => ?_⟩
        have hlY := (List.mem_filter.mp hl).2
        rcases List.mem_cons.mp (List.mem_filter.mp (List.mem_filter.mp hl).1).1 with rfl | hl'
        · rw [isYBlockVar_embX] at hlY; cases hlY
        · obtain ⟨cv, _, rfl⟩ := List.mem_map.mp hl'; exact yRowOf_embY x s r cv
    have hcol : ∀ c : Fin h, colAlive h F x s c = true ↔
        ∀ r : Fin h, pFun r = c → ρ (embY h x s r c) ≠ some true := by
      intro c; constructor
      · intro hal r hrc hT
        obtain ⟨cl, hclF, hclProp⟩ := List.any_eq_true.mp hal
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
          List.all_eq_true, decide_eq_true_eq] at hclProp
        obtain ⟨hne, hallC⟩ := hclProp; obtain ⟨c₀, hc₀M, hns, rfl⟩ := mem_residualUnderPartial_iff.mp hclF
        rcases hpy : projYBlock h x s (c₀.filter (fun l => !(l.falsifiedBy ρ))) with _ | ⟨l₀, _⟩
        · exact hne hpy
        · have hl₀M : l₀ ∈ projYBlock h x s (c₀.filter (fun l => !(l.falsifiedBy ρ))) := by
            rw [hpy]; exact List.mem_cons_self
          have hl₀Y := (List.mem_filter.mp hl₀M).2; have hl₀C₀ := (List.mem_filter.mp (List.mem_filter.mp hl₀M).1).1
          rcases horig c₀ hc₀M l₀ hl₀C₀ hl₀Y with ⟨r₀, rfl⟩ | ⟨c₀v, rfl⟩
          · have hr₀Ne : r₀ ≠ r := fun hrr => by
              subst hrr; exact hns _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c, List.mem_finRange _, rfl⟩)) hT
            have hlA := hcellAlive (permRowClause h x s r₀) r₀
              (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨pFun r₀, List.mem_finRange _, rfl⟩))
            exact hr₀Ne (hpFun_inj r₀ r ((Fin.ext (by have := hallC _ hlA; rwa [yColOf_embY] at this)).trans hrc.symm))
          · have hcEq : c₀v = c := by
              rcases List.mem_cons.mp hl₀C₀ with rfl | hl'
              · rw [isYBlockVar_embX] at hl₀Y; cases hl₀Y
              · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl'
                exact Fin.ext (by have := hallC _ hl₀M; rwa [yColOf_embY] at this)
            subst hcEq
            exact hns _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r, List.mem_finRange _, rfl⟩)) hT
      · intro hnt; obtain ⟨rStar, hrStar⟩ := hpFun_surj c
        have hns : ∀ l ∈ permColClause h x s c, ρ l.var ≠ some l.sign := fun l hl hs => by
          rcases List.mem_cons.mp hl with rfl | hl'
          · exact hnx hs
          · obtain ⟨rv, _, rfl⟩ := List.mem_map.mp hl'
            exact hnt rv (of_decide_eq_true (hagr rv c true hs).symm).symm hs
        let cRes := (permColClause h x s c).filter (fun l => !(l.falsifiedBy ρ))
        have hlIn := hcellAlive (permColClause h x s c) rStar
          (by rw [hrStar]; exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨rStar, List.mem_finRange _, rfl⟩))
        refine List.any_eq_true.mpr ⟨cRes, mem_residualUnderPartial_iff.mpr ⟨_, hmemCol c, hns, rfl⟩, ?_⟩
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true, decide_eq_true_eq]
        refine ⟨fun he => (by rw [he] at hlIn; cases hlIn), fun l hl => ?_⟩
        have hlY := (List.mem_filter.mp hl).2
        rcases List.mem_cons.mp (List.mem_filter.mp (List.mem_filter.mp hl).1).1 with rfl | hl'
        · rw [isYBlockVar_embX] at hlY; cases hlY
        · obtain ⟨rv, _, rfl⟩ := List.mem_map.mp hl'; exact yColOf_embY x s rv c
    exact ⟨hrow, hcol⟩
  have hstep_cnt : ∀ (ρ : PartialAssign (compVars h)) (v : Fin (compVars h)) (b : Bool),
      ((List.finRange h).filter fun r => assignSet ρ v b (embY h x s r (pFun r)) == some true).length ≤
      ((List.finRange h).filter fun r => ρ (embY h x s r (pFun r)) == some true).length + 1 := by
    intro ρ v b
    have haux : ∀ (l : List (Fin h)), l.Nodup →
        (l.filter fun r => assignSet ρ v b (embY h x s r (pFun r)) == some true).length ≤
        (l.filter fun r => ρ (embY h x s r (pFun r)) == some true).length +
          if ∃ r ∈ l, embY h x s r (pFun r) = v then 1 else 0 := by
      intro l hnd; induction l with
      | nil => simp
      | cons r rs ih =>
          obtain ⟨hr_not, hrs_nd⟩ := List.nodup_cons.mp hnd; have hrec := ih hrs_nd
          simp only [List.filter_cons]
          by_cases hrv : embY h x s r (pFun r) = v
          · have hnotT : ¬ (∃ r' ∈ rs, embY h x s r' (pFun r') = v) := fun ⟨r', hr', heq⟩ =>
              hr_not ((embY_inj (heq.trans hrv.symm)).2.2.1 ▸ hr')
            have hInA : ∃ r' ∈ r :: rs, embY h x s r' (pFun r') = v := ⟨r, List.mem_cons_self, hrv⟩
            simp only [hnotT, hInA, ↓reduceIte, Nat.add_zero] at hrec ⊢
            cases assignSet ρ v b (embY h x s r (pFun r)) == some true <;>
            cases ρ (embY h x s r (pFun r)) == some true <;> simp <;> omega
          · rw [assignSet_ne ρ hrv]
            have hiff : (∃ r' ∈ r :: rs, embY h x s r' (pFun r') = v) ↔ (∃ r' ∈ rs, embY h x s r' (pFun r') = v) :=
              ⟨fun ⟨r', hr', hq⟩ =>
                (List.mem_cons.mp hr').elim (fun he => False.elim (hrv (he ▸ hq))) (fun ht => ⟨r', ht, hq⟩),
               fun ⟨r', hr', hq⟩ => ⟨r', List.mem_cons_of_mem r hr', hq⟩⟩
            by_cases hex : ∃ r' ∈ rs, embY h x s r' (pFun r') = v
            · simp only [hex, hiff.mpr hex, ↓reduceIte] at hrec ⊢
              cases ρ (embY h x s r (pFun r)) == some true <;> simp <;> omega
            · have hex' : ¬ (∃ r' ∈ r :: rs, embY h x s r' (pFun r') = v) := fun h0 => hex (hiff.mp h0)
              simp only [hex, hex', ↓reduceIte] at hrec ⊢
              cases ρ (embY h x s r (pFun r)) == some true <;> simp <;> omega
    have h1 := haux (List.finRange h) (List.nodup_finRange h); split at h1 <;> omega
  have hhas_of_lt : ∀ (u : Nat) (ρ : PartialAssign (compVars h)),
      FCPartialWalk P u ρ → agreesOnYBlock hh1 x s p ρ → ρ (embX h x) ≠ some (!s) →
      ((List.finRange h).filter fun r => ρ (embY h x s r (pFun r)) == some true).length < m →
      ∀ nd, P.nodes[u]? = some nd → hasYBlock h nd.formula x s = true := by
    intro u ρ hw hagr hnx hltM nd hget
    obtain ⟨_, nd', hget', hform⟩ := fcPartialWalk_spec hw; rw [hget] at hget'; cases hget'
    have hcomp := length_filter_not (List.finRange h) (fun r => ρ (embY h x s r (pFun r)) == some true)
    rw [List.length_finRange] at hcomp
    have hpos : 0 < ((List.finRange h).filter fun r => !(ρ (embY h x s r (pFun r)) == some true)).length := by omega
    rcases hf : (List.finRange h).filter (fun r => !(ρ (embY h x s r (pFun r)) == some true)) with _ | ⟨r0, _⟩
    · rw [hf] at hpos; cases hpos
    · have hr0M : r0 ∈ (List.finRange h).filter (fun r => !(ρ (embY h x s r (pFun r)) == some true)) := by
        rw [hf]; exact List.mem_cons_self
      have hr0NT : ρ (embY h x s r0 (pFun r0)) ≠ some true := fun hEq => by
        have hbf := (List.mem_filter.mp hr0M).2; rw [hEq] at hbf; cases hbf
      have hal : rowAlive h nd.formula x s r0 = true := by
        rw [hform]; exact ((hchar ρ hagr hnx).1 r0).mpr hr0NT
      obtain ⟨c, hcM, hcP⟩ := List.any_eq_true.mp hal
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hcP
      rcases hpy : projYBlock h x s c with _ | ⟨l0, _⟩
      · exact False.elim (hcP.1 hpy)
      · obtain ⟨hl0C, hl0Y⟩ := List.mem_filter.mp (show l0 ∈ projYBlock h x s c by rw [hpy]; exact List.mem_cons_self)
        exact List.any_eq_true.mpr ⟨c, hcM, List.any_eq_true.mpr ⟨l0, hl0C, hl0Y⟩⟩
  have hne_m : ∀ (u : Nat) (ρ : PartialAssign (compVars h)),
      FCPartialWalk P u ρ → agreesOnYBlock hh1 x s p ρ → ρ (embX h x) ≠ some (!s) →
      ((List.finRange h).filter fun r => ρ (embY h x s r (pFun r)) == some true).length ≠ m := by
    intro u ρ hw hagr hnx heqM
    obtain ⟨_, nd, hget, hform⟩ := fcPartialWalk_spec hw; obtain ⟨hrowC, hcolC⟩ := hchar ρ hagr hnx
    have hR_eq : ∀ r : Fin h, (!rowAlive h nd.formula x s r) = (ρ (embY h x s r (pFun r)) == some true) := fun r => by
      rw [hform]; cases hal : rowAlive h _ x s r with
      | true => exact (beq_false_of_ne ((hrowC r).mp hal)).symm
      | false =>
          have ht : ρ (embY h x s r (pFun r)) = some true := Classical.byContradiction fun hnt => by
            have := (hrowC r).mpr hnt; rw [this] at hal; cases hal
          rw [ht]; rfl
    have hC_eq : ∀ r : Fin h,
        colDeadFn h nd.formula x s (pFun r) = (ρ (embY h x s r (pFun r)) == some true) := fun r => by
      dsimp only [colDeadFn]; rw [hform]; cases hal : colAlive h _ x s (pFun r) with
      | true => exact (beq_false_of_ne ((hcolC (pFun r)).mp hal r rfl)).symm
      | false =>
          have ht : ρ (embY h x s r (pFun r)) = some true := Classical.byContradiction fun hnt => by
            have := (hcolC (pFun r)).mpr fun r' hr' => by rw [hpFun_inj r' r hr']; exact hnt
            rw [this] at hal; cases hal
          rw [ht]; rfl
    have hRcnt : ((rowDeadList h nd.formula x s).filter (· == true)).length = m := by
      dsimp only [rowDeadList]; rw [List.filter_map, List.length_map]
      have hfilt : (List.finRange h).filter ((· == true) ∘ fun r => !(rowAlive h nd.formula x s r)) =
          (List.finRange h).filter (fun r => ρ (embY h x s r (pFun r)) == some true) :=
        List.filter_congr fun r _ => by
          simp only [Function.comp_apply, hR_eq r]; cases ρ (embY h x s r (pFun r)) == some true <;> rfl
      rw [hfilt]; exact heqM
    have hCcnt : ((List.finRange h).filter (colDeadFn h nd.formula x s)).length = m := by
      have hperm : p.Perm (List.finRange h) := (List.perm_ext_iff_of_nodup hpNd (List.nodup_finRange h)).mpr hpRange
      have hpMap : p = (List.finRange h).map pFun :=
        List.ext_getElem (by rw [hpLen, List.length_map, List.length_finRange])
          fun i hi1 hi2 => by simp [List.getElem_map, List.getElem_finRange, hpFun_eq]
      rw [(hperm.symm.filter _).length_eq, hpMap, List.filter_map, List.length_map]
      have hfilt : (List.finRange h).filter (colDeadFn h nd.formula x s ∘ pFun) =
          (List.finRange h).filter (fun r => ρ (embY h x s r (pFun r)) == some true) :=
        List.filter_congr fun r _ => by simp only [Function.comp_apply, hC_eq r]
      rw [hfilt]; exact heqM
    have hpairIn : (rowDeadList h nd.formula x s, colDeadFn h nd.formula x s) ∈ pairs :=
      List.mem_filterMap.mpr ⟨nd, List.mem_of_getElem? hget, by simp only [hRcnt, hCcnt, and_self, ↓reduceIte]⟩
    have hmatch : matchesRC (colDeadFn h nd.formula x s) (rowDeadList h nd.formula x s) p = true :=
      matchesRC_of_eq_indicators hh1 (colDeadFn h nd.formula x s) (fun r => !(rowAlive h nd.formula x s r)) p hpLen
        fun r => by change colDeadFn h nd.formula x s (pFun r) = _; rw [hC_eq r, hR_eq r]
    have hav := hpAvoid _ hpairIn; rw [hmatch] at hav; cases hav
  have hpre : ∀ (ρ' : PartialAssign (compVars h)) (v : Fin (compVars h)) (b : Bool),
      (ρ' v = none ∨ ρ' v = some b) →
      agreesOnYBlock hh1 x s p (assignSet ρ' v b) → assignSet ρ' v b (embX h x) ≠ some (!s) →
      agreesOnYBlock hh1 x s p ρ' ∧ ρ' (embX h x) ≠ some (!s) := by
    intro ρ' v b hagree hagr hnx
    have hpres : ∀ w b', ρ' w = some b' → assignSet ρ' v b w = some b' := fun w b' hw => by
      by_cases he : w = v
      · subst he; rcases hagree with hn | hs
        · rw [hn] at hw; cases hw
        · rw [assignSet_self, ← hs, hw]
      · rw [assignSet_ne ρ' he]; exact hw
    exact ⟨fun r c b' hv => hagr r c b' (hpres _ _ hv), fun hbad => hnx (hpres _ _ hbad)⟩
  refine ⟨p, hpMem, fun u ρ hw hagr hnx => ?_⟩
  have hltM : ((List.finRange h).filter fun r => ρ (embY h x s r (pFun r)) == some true).length < m := by
    induction hw with
    | root =>
        have hnil : (List.finRange h).filter
            (fun r => emptyAssign (compVars h) (embY h x s r (pFun r)) == some true) = [] :=
          List.filter_eq_nil_iff.mpr fun _ _ => by simp [emptyAssign]
        rw [hnil]; simp; omega
    | @stepUnit u' child ρ' F l hw' hget' hagree' ih =>
        obtain ⟨hagr', hnx'⟩ := hpre ρ' l.var l.sign hagree' hagr hnx
        have hlt' := ih hagr' hnx'; have hle := hstep_cnt ρ' l.var l.sign
        have hne := hne_m child _ (.stepUnit hw' hget' hagree') hagr hnx; omega
    | @stepBranch u' iF iT ρ' F v b hw' hget' hagree' ih =>
        obtain ⟨hagr', hnx'⟩ := hpre ρ' v b hagree' hagr hnx
        have hlt' := ih hagr' hnx'; have hle := hstep_cnt ρ' v b
        have hne := hne_m _ _ (.stepBranch b hw' hget' hagree') hagr hnx; omega
  exact ⟨hltM, hhas_of_lt u ρ hw hagr hnx hltM⟩

/-- **Global `ρ_X`-Uniqueness Theorem (`compSep_exists_y_oracle`):**
for `h = 2 * m` (`2 ≤ m`) and any `P : FormulaCacheProof (compSepCNF (2 * m) hh)` of size
`< Nat.choose (2 * m) m`, there exists a fixed total assignment `aY` on all grid blocks `Y(x, s)`
such that:
1. `aY` satisfies every `PermPos` block clause on its `Y`-literals alone;
2. along every walk `FCPartialWalk P u ρ` agreeing with `aY` on all `Y`-variables, `decodeRhoX`
   recovers the exact partial assignment `ρ (embX _ x)` for every `x : Fin (2 * Tri (2 * m))`. -/
theorem compSep_exists_y_oracle {m : Nat} (hm : 2 ≤ m)
    (P : FormulaCacheProof (compSepCNF (2 * m) (by omega)))
    (hlt : P.size < Nat.choose (2 * m) m) :
    ∃ (aY : Fin (compVars (2 * m)) → Bool),
      (∀ (x : Fin (2 * Tri (2 * m))) (s : Bool) (c : Clause (compVars (2 * m))),
        c ∈ permBlockClauses (2 * m) x s →
        ∃ (r col : Fin (2 * m)),
          ⟨embY (2 * m) x s r col, true⟩ ∈ c ∧ aY (embY (2 * m) x s r col) = true) ∧
      (∀ u ρ, FCPartialWalk P u ρ →
        (∀ (x : Fin (2 * Tri (2 * m))) (s : Bool) (r c : Fin (2 * m)) (b : Bool),
          ρ (embY (2 * m) x s r c) = some b → b = aY (embY (2 * m) x s r c)) →
        ∀ nd, P.nodes[u]? = some nd →
          ∀ x : Fin (2 * Tri (2 * m)), decodeRhoX (2 * m) nd.formula x = ρ (embX (2 * m) x)) := by
  let h := 2 * m; have hh1 : 1 ≤ h := by omega
  let pOf : Fin (2 * Tri h) → Bool → List (Fin h) := fun x s =>
    (permPos_exists_surviving_perm hm P hlt x s).choose
  have hpSpec := fun x s => (permPos_exists_surviving_perm hm P hlt x s).choose_spec
  let aY : Fin (compVars h) → Bool := fun v =>
    if hv : 2 * Tri h ≤ v.val then
      let off := v.val - 2 * Tri h; let blk := off / (h * h); let cell := off % (h * h)
      if hx : blk / 2 < 2 * Tri h then
        decide (cell % h = ((pOf ⟨blk / 2, hx⟩ (decide (blk % 2 = 1))).getD (cell / h) ⟨0, hh1⟩).val)
      else false
    else false
  have haY_embY : ∀ (x : Fin (2 * Tri h)) (s : Bool) (r c : Fin h),
      aY (embY h x s r c) = decide (c = (pOf x s).getD r.val ⟨0, hh1⟩) := by
    intro x s r c
    have hpos : 0 < h := by omega
    have hsq : 0 < h * h := Nat.mul_pos hpos hpos
    have hcell : r.val * h + c.val < h * h := by
      have h1 : (r.val + 1) * h ≤ h * h := Nat.mul_le_mul_right h (Nat.succ_le_of_lt r.isLt)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    dsimp only [aY, embY]
    have hge : 2 * Tri h ≤
        2 * Tri h + (2 * x.val + if s = true then 1 else 0) * (h * h) + (r.val * h + c.val) := by omega
    simp only [hge, ↓reduceDIte]
    have hsub : 2 * Tri h + (2 * x.val + if s = true then 1 else 0) * (h * h) + (r.val * h + c.val) - 2 * Tri h =
        (2 * x.val + if s = true then 1 else 0) * (h * h) + (r.val * h + c.val) := by omega
    have hblk : ((2 * x.val + if s = true then 1 else 0) * (h * h) + (r.val * h + c.val)) / (h * h) =
        2 * x.val + if s = true then 1 else 0 := by
      rw [Nat.mul_comm _ (h * h), Nat.mul_add_div hsq, Nat.div_eq_of_lt hcell, Nat.add_zero]
    have hmodCell : ((2 * x.val + if s = true then 1 else 0) * (h * h) + (r.val * h + c.val)) % (h * h) =
        r.val * h + c.val := by rw [Nat.mul_comm _ (h * h), Nat.mul_add_mod, Nat.mod_eq_of_lt hcell]
    have hxDiv : (2 * x.val + if s = true then 1 else 0) / 2 = x.val := by cases s; simp; simp; omega
    have hsMod : decide ((2 * x.val + if s = true then 1 else 0) % 2 = 1) = s := by cases s <;> simp
    have hrDiv : (r.val * h + c.val) / h = r.val := by
      rw [Nat.mul_comm r.val h, Nat.mul_add_div hpos, Nat.div_eq_of_lt c.isLt, Nat.add_zero]
    have hcMod : (r.val * h + c.val) % h = c.val := by
      rw [Nat.mul_comm r.val h, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
    rw [hsub, hblk, hmodCell, hxDiv, hsMod, hrDiv, hcMod]; simp only [x.isLt, ↓reduceDIte, Fin.eta]
    by_cases he : c = (pOf x s).getD r.val ⟨0, hh1⟩
    · subst he; simp
    · rw [decide_eq_false (fun hv => he (Fin.ext hv)), decide_eq_false he]
  refine ⟨aY, ?_, ?_⟩
  · intro x s c hc
    obtain ⟨hpLen, _, hpRange⟩ := allBijectionsAux_mem_spec h (List.finRange h)
      (List.nodup_finRange h) List.length_finRange (pOf x s) (hpSpec x s).1
    rcases List.mem_append.mp hc with hr | hcol
    · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hr; let col := (pOf x s).getD r.val ⟨0, hh1⟩
      exact ⟨r, col, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨col, List.mem_finRange col, rfl⟩),
        by rw [haY_embY]; simp [col]⟩
    · obtain ⟨col, _, rfl⟩ := List.mem_map.mp hcol
      obtain ⟨idx, hidx, hval⟩ := List.mem_iff_getElem.mp ((hpRange col).mpr (List.mem_finRange col))
      have hget : (pOf x s).getD idx ⟨0, hh1⟩ = col := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact hval
      exact ⟨⟨idx, by omega⟩, col,
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨idx, by omega⟩, List.mem_finRange _, rfl⟩),
        by rw [haY_embY, hget]; simp⟩
  · intro u ρ hw hagrAll nd hget x
    have hagrBlock : ∀ s, agreesOnYBlock hh1 x s (pOf x s) ρ := fun s r c b hv => by rw [hagrAll x s r c b hv, haY_embY]
    have hzero_of_set : ∀ s, ρ (embX h x) = some (!s) → hasYBlock h nd.formula x s = false := fun s hset => by
      obtain ⟨_, nd', hget', hform⟩ := fcPartialWalk_spec hw; rw [hget] at hget'; cases hget'
      cases hb : hasYBlock h nd.formula x s with
      | false => rfl
      | true =>
          exfalso; obtain ⟨c, hcM, hcy⟩ := List.any_eq_true.mp hb; obtain ⟨l, hlC, hlY⟩ := List.any_eq_true.mp hcy
          rw [hform] at hcM; obtain ⟨c₀, hc₀M, hns, rfl⟩ := mem_residualUnderPartial_iff.mp hcM
          have hl₀C := (List.mem_filter.mp hlC).1
          rcases List.mem_append.mp hc₀M with hlin | hblk
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hlin; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl₀C
            dsimp only [liftLitX] at hlY; rw [isYBlockVar_embX] at hlY; cases hlY
          · obtain ⟨y, _, hyC⟩ := List.mem_flatMap.mp hblk
            have hside : ∀ s', c₀ ∈ permBlockClauses h y s' → False := fun s' hs' => by
              have hxy : (y = x ∧ s' = s) ∧ ⟨embX h y, !s'⟩ ∈ c₀ := by
                rcases List.mem_append.mp hs' with hr | hcol
                · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
                  refine ⟨?_, List.mem_cons_self⟩
                  rcases List.mem_cons.mp hl₀C with rfl | hl'
                  · rw [isYBlockVar_embX] at hlY; cases hlY
                  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl'; rw [isYBlockVar_embY] at hlY
                    simpa only [Bool.and_eq_true, decide_eq_true_eq] using hlY
                · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hcol
                  refine ⟨?_, List.mem_cons_self⟩
                  rcases List.mem_cons.mp hl₀C with rfl | hl'
                  · rw [isYBlockVar_embX] at hlY; cases hlY
                  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl'; rw [isYBlockVar_embY] at hlY
                    simpa only [Bool.and_eq_true, decide_eq_true_eq] using hlY
              obtain ⟨⟨rfl, rfl⟩, hhead⟩ := hxy; exact hns _ hhead hset
            rcases List.mem_append.mp hyC with h0 | h1; exact hside false h0; exact hside true h1
    dsimp only [decodeRhoX]
    cases hrx : ρ (embX h x) with
    | none =>
        rw [((hpSpec x false).2 u ρ hw (hagrBlock false) (by rw [hrx]; intro h0; cases h0)).2 nd hget,
            ((hpSpec x true).2 u ρ hw (hagrBlock true) (by rw [hrx]; intro h0; cases h0)).2 nd hget]
    | some b =>
        cases b
        · rw [((hpSpec x false).2 u ρ hw (hagrBlock false) (by rw [hrx]; intro h0; cases h0)).2 nd hget,
            hzero_of_set true hrx]
        · rw [hzero_of_set false hrx,
            ((hpSpec x true).2 u ρ hw (hagrBlock true) (by rw [hrx]; intro h0; cases h0)).2 nd hget]


/-! ### Part 2D: Lower-Frontier Pebbling Walk, `FormulaCache` Lower Bound, & `FormulaCache ⊊_p CompCache` -/

private def flipV (h : Nat) (p : Fin (Tri h)) : Fin (Tri h) :=
  ⟨Tri h - 1 - p.val, by omega⟩

private def pRow (h : Nat) (p : Fin (Tri h)) : Nat :=
  (PNP.pyrCoords h p.val p.isLt).val.1

private def pCol (h : Nat) (p : Fin (Tri h)) : Nat :=
  (PNP.pyrCoords h p.val p.isLt).val.2

private def pVar (h : Nat) (p : Fin (Tri h)) (isY : Bool) : Fin (2 * Tri h) :=
  if isY then pyrVarY h (flipV h p) else pyrVarX h (flipV h p)

private theorem pVar_inj {h : Nat} {u v : Fin (Tri h)} {bu bv : Bool}
    (he : pVar h u bu = pVar h v bv) : u = v ∧ bu = bv := by
  cases bu <;> cases bv <;> dsimp only [pVar] at he
  · have h1 := congrArg Fin.val (pyrVarX_inj he); dsimp only [flipV] at h1
    exact ⟨Fin.ext (by omega), rfl⟩
  · exact False.elim (pyrVarX_ne_pyrVarY _ _ he)
  · exact False.elim (pyrVarX_ne_pyrVarY _ _ he.symm)
  · have h1 := congrArg Fin.val (pyrVarY_inj he); dsimp only [flipV] at h1
    exact ⟨Fin.ext (by omega), rfl⟩

private theorem pVar_surj (h : Nat) (var : Fin (2 * Tri h)) :
    ∃ (p : Fin (Tri h)) (isY : Bool), var = pVar h p isY := by
  let q : Fin (Tri h) := ⟨var.val / 2, by omega⟩
  let p := flipV h q
  have hfp : flipV h p = q := Fin.ext (by dsimp only [p, flipV]; omega)
  by_cases hm : var.val % 2 = 0
  · exact ⟨p, false, Fin.ext (by
      simp only [pVar, pyrVarX, Bool.false_eq_true, ↓reduceIte, hfp, q]; omega)⟩
  · exact ⟨p, true, Fin.ext (by
      simp only [pVar, pyrVarY, ↓reduceIte, hfp, q]; omega)⟩

private theorem pyrIdx_pRowCol {h : Nat} (p : Fin (Tri h)) :
    PNP.TreeCPDensityCore.pyrIdx h (pRow h p) (pCol h p)
      (PNP.pyrCoords h p.val p.isLt).2.1 (PNP.pyrCoords h p.val p.isLt).2.2.1 = p :=
  Fin.ext (PNP.pyrCoords h p.val p.isLt).2.2.2

private theorem pRowCol_zero {h : Nat} (p : Fin (Tri h)) (hz : p.val = 0) :
    pRow h p = 0 ∧ pCol h p = 0 := by
  have h1 := (PNP.pyrCoords h p.val p.isLt).2.2.2
  have hr0 : pRow h p = 0 := by
    by_contra hne
    have hpos : 1 ≤ PNP.TreeCPDensityCore.tri (pRow h p) :=
      PNP.TreeCPDensityCore.tri_pos (by omega)
    dsimp only [pRow] at hpos; omega
  dsimp only [pRow, pCol] at hr0 h1 ⊢
  rw [hr0, PNP.TreeCPDensityCore.tri] at h1; omega

private theorem pyrParents_flipV {h : Nat} {hh : 1 ≤ h} {v u w : Fin (Tri h)}
    (hp : (PNP.pyrPebDAG h hh).parents (flipV h v) = some (u, w)) :
    ∃ (hr1 : pRow h v + 1 < h) (hc : pCol h v ≤ pRow h v),
      flipV h u = PNP.TreeCPDensityCore.pyrIdx h (pRow h v + 1) (pCol h v) hr1 (Nat.le_succ_of_le hc) ∧
      flipV h w = PNP.TreeCPDensityCore.pyrIdx h (pRow h v + 1) (pCol h v + 1) hr1
        (Nat.add_le_add_right hc 1) := by
  have hfv : Tri h - 1 - (flipV h v).val = v.val := by dsimp only [flipV]; omega
  dsimp only [PNP.pyrPebDAG, PNP.pyrParents] at hp
  split at hp
  · next hr =>
      injection hp with hpair
      have hlt : PNP.TreeCPDensityCore.tri h - 1 - (flipV h v).val < PNP.TreeCPDensityCore.tri h := by
        change Tri h - 1 - (flipV h v).val < Tri h; rw [hfv]; exact v.isLt
      have hcoord : (PNP.pyrCoords h (PNP.TreeCPDensityCore.tri h - 1 - (flipV h v).val) hlt).val =
          (PNP.pyrCoords h v.val v.isLt).val := by
        have hfin : PNP.TreeCPDensityCore.pyrIdx h
            (PNP.pyrCoords h (PNP.TreeCPDensityCore.tri h - 1 - (flipV h v).val) hlt).val.1
            (PNP.pyrCoords h (PNP.TreeCPDensityCore.tri h - 1 - (flipV h v).val) hlt).val.2
            (PNP.pyrCoords h (PNP.TreeCPDensityCore.tri h - 1 - (flipV h v).val) hlt).2.1
            (PNP.pyrCoords h (PNP.TreeCPDensityCore.tri h - 1 - (flipV h v).val) hlt).2.2.1 =
            PNP.TreeCPDensityCore.pyrIdx h (PNP.pyrCoords h v.val v.isLt).val.1
              (PNP.pyrCoords h v.val v.isLt).val.2
              (PNP.pyrCoords h v.val v.isLt).2.1 (PNP.pyrCoords h v.val v.isLt).2.2.1 :=
          Fin.ext (by
            dsimp only [PNP.TreeCPDensityCore.pyrIdx]
            rw [(PNP.pyrCoords h _ hlt).2.2.2, (PNP.pyrCoords h v.val v.isLt).2.2.2]
            exact hfv)
        have hinj := PNP.TreeCPDensityCore.pyrIdx_inj hfin
        exact Prod.ext hinj.1 hinj.2
      have hc1 := congrArg Prod.fst hcoord
      have hc2 := congrArg Prod.snd hcoord
      have hr1 : pRow h v + 1 < h := by dsimp only [pRow]; rw [← hc1]; exact hr
      refine ⟨hr1, (PNP.pyrCoords h v.val v.isLt).2.2.1, ?_, ?_⟩
      · apply Fin.ext
        have hu := congrArg (fun x => x.1.val) hpair
        have hltU : PNP.TreeCPDensityCore.tri (pRow h v + 1) + pCol h v < PNP.TreeCPDensityCore.tri h :=
          (PNP.TreeCPDensityCore.pyrIdx h (pRow h v + 1) (pCol h v) hr1
            (Nat.le_succ_of_le (PNP.pyrCoords h v.val v.isLt).2.2.1)).isLt
        change Tri h - 1 - u.val = PNP.TreeCPDensityCore.tri (pRow h v + 1) + pCol h v
        rw [← hu]; dsimp only [pRow, pCol, Tri] at hltU ⊢; rw [hc1, hc2]; omega
      · apply Fin.ext
        have hw := congrArg (fun x => x.2.val) hpair
        have hltW : PNP.TreeCPDensityCore.tri (pRow h v + 1) + (pCol h v + 1) < PNP.TreeCPDensityCore.tri h :=
          (PNP.TreeCPDensityCore.pyrIdx h (pRow h v + 1) (pCol h v + 1) hr1
            (Nat.add_le_add_right (PNP.pyrCoords h v.val v.isLt).2.2.1 1)).isLt
        change Tri h - 1 - w.val = PNP.TreeCPDensityCore.tri (pRow h v + 1) + (pCol h v + 1)
        rw [← hw]; dsimp only [pRow, pCol, Tri] at hltW ⊢; rw [hc1, hc2]; omega
  · cases hp

private theorem openPath_shift {h r₁ : Nat} {P : Fin (Tri h) → Bool} {r₀ c₀ : Nat} {col : Nat → Nat}
    (hopen : PNP.TreeCPDensityCore.IsOpenPathFrom h P r₀ c₀ col) (hge : r₀ ≤ r₁) :
    PNP.TreeCPDensityCore.IsOpenPathFrom h P r₁ (col r₁) col :=
  ⟨rfl, fun r hr hlt => hopen.2.1 r (Nat.le_trans hge hr) hlt,
   fun r hr hr' => hopen.2.2 r hr (Nat.le_trans hge hr')⟩

private theorem openPath_avoid_insert {h : Nat} {P : Fin (Tri h) → Bool} {anc w v : Fin (Tri h)}
    (ha : ∀ col, PNP.TreeCPDensityCore.IsOpenPathFrom h
      (PNP.TreeCPDensityCore.insertBset P w) (pRow h anc) (pCol h anc) col → False)
    (hw : ∀ col, PNP.TreeCPDensityCore.IsOpenPathFrom h
      (PNP.TreeCPDensityCore.insertBset P v) (pRow h w) (pCol h w) col → False) :
    ∀ col, PNP.TreeCPDensityCore.IsOpenPathFrom h
      (PNP.TreeCPDensityCore.insertBset P v) (pRow h anc) (pCol h anc) col → False := by
  intro col hc
  have hopenP : PNP.TreeCPDensityCore.IsOpenPathFrom h P (pRow h anc) (pCol h anc) col :=
    ⟨hc.1, hc.2.1, fun r hr hge => ⟨(hc.2.2 r hr hge).1, by
      have h0 := (hc.2.2 r hr hge).2
      dsimp only [PNP.TreeCPDensityCore.insertBset] at h0
      split at h0
      · cases h0
      · exact h0⟩⟩
  have hhitW : ∃ (r : Nat) (hge : pRow h anc ≤ r) (hr : r < h),
      PNP.TreeCPDensityCore.pyrIdx h r (col r) hr (hc.2.2 r hr hge).1 = w := by
    by_contra hnone
    refine ha col ⟨hc.1, hc.2.1, fun r hr hge => ⟨(hc.2.2 r hr hge).1, ?_⟩⟩
    dsimp only [PNP.TreeCPDensityCore.insertBset]
    split
    · next heq => exact False.elim (hnone ⟨r, hge, hr, heq⟩)
    · exact (hopenP.2.2 r hr hge).2
  obtain ⟨r, hge, _, heq⟩ := hhitW
  have hrc := PNP.TreeCPDensityCore.pyrIdx_inj (heq.trans (pyrIdx_pRowCol w).symm)
  exact hw col (by rw [← hrc.1, ← hrc.2]; exact openPath_shift hc hge)

private theorem openPath_mono_insert {h : Nat} {P Q : Fin (Tri h) → Bool}
    (himp : ∀ x, P x = true → Q x = true) {r₀ c₀ : Nat} {col : Nat → Nat}
    (hopen : PNP.TreeCPDensityCore.IsOpenPathFrom h Q r₀ c₀ col) :
    PNP.TreeCPDensityCore.IsOpenPathFrom h P r₀ c₀ col :=
  ⟨hopen.1, hopen.2.1, fun r hr hge => ⟨(hopen.2.2 r hr hge).1, by
    cases hp : P _ with
    | false => rfl
    | true =>
        have hq := himp _ hp
        have h2 := (hopen.2.2 r hr hge).2
        rw [hq] at h2; cases h2⟩⟩

/-- Lower frontier of a pebble set `T : Fin (Tri h) → Bool`: vertices `v ∈ T` that still admit
an open path to the sources avoiding `T \ {v}` (computed solely from `T`!). -/
noncomputable def lowerFrontier (h : Nat) (T : Fin (Tri h) → Bool) : Fin (Tri h) → Bool :=
  fun v =>
    letI := Classical.propDecidable
    T v && decide (∃ col, PNP.TreeCPDensityCore.IsOpenPathFrom h
      (PNP.TreeCPDensityCore.eraseBset T v) (pRow h v) (pCol h v) col)

/-- **Cook Ray-Intersection Lower-Frontier Lemma:**
if `col` is an open path from `(0, 0)` avoiding `T` and no bottom column `c ≠ col (h - 1)` has an
open path avoiding `T`, then the **lowest** `T`-vertex on each of the `h - 1` Cook rays lies in
`lowerFrontier h T`, forcing `h - 1 ≤ bsetCard (lowerFrontier h T)`. -/
private theorem cook_rays_force_lowerFrontier {h : Nat} (hh : 1 ≤ h) (T : Fin (Tri h) → Bool)
    (col : Nat → Nat) (hopen : PNP.TreeCPDensityCore.IsOpenPathFrom h T 0 0 col)
    (hblock : ∀ c : Fin h, c.val ≠ col (h - 1) → ¬ PNP.TreeCPDensityCore.HasOpenPathTo h T c) :
    h - 1 ≤ PNP.TreeCPDensityCore.bsetCard (lowerFrontier h T) := by
  have hmax : ∀ r : Fin (h - 1),
      ∃ (j : Nat) (hj1 : r.val + 1 ≤ j) (hj2 : j < h),
        T (PNP.TreeCPDensityCore.pyrIdx h j (PNP.TreeCPDensityCore.cookRayCol col r.val j) hj2
          (PNP.TreeCPDensityCore.cookRayCol_le (hopen.2.2 r.val (by omega) (Nat.zero_le _)).1 hj1)) = true ∧
        ∀ (j' : Nat) (hjj : j < j') (hj' : j' < h),
          T (PNP.TreeCPDensityCore.pyrIdx h j' (PNP.TreeCPDensityCore.cookRayCol col r.val j') hj'
            (PNP.TreeCPDensityCore.cookRayCol_le
              (hopen.2.2 r.val (by omega) (Nat.zero_le _)).1 (by omega))) = false := by
    intro r; have hrCol := (hopen.2.2 r.val (by omega) (Nat.zero_le _)).1
    have hex : ∃ (j : Nat) (hj1 : r.val + 1 ≤ j) (hj2 : j < h),
        T (PNP.TreeCPDensityCore.pyrIdx h j (PNP.TreeCPDensityCore.cookRayCol col r.val j) hj2
          (PNP.TreeCPDensityCore.cookRayCol_le hrCol hj1)) = true := by
      by_contra hnone
      let col' : Nat → Nat := fun j => if j ≤ r.val then col j else PNP.TreeCPDensityCore.cookRayCol col r.val j
      have hnot : ¬ (h - 1 ≤ r.val) := by omega
      have hc'ne : col' (h - 1) ≠ col (h - 1) := by
        dsimp only [col']; simp only [hnot, ↓reduceIte]
        exact PNP.TreeCPDensityCore.cookRay_bottom_ne hopen.2.1 (by omega)
      have hc'lt : col' (h - 1) < h := by
        dsimp only [col']; simp only [hnot, ↓reduceIte]
        have := PNP.TreeCPDensityCore.cookRayCol_le hrCol (by omega : r.val + 1 ≤ h - 1); omega
      refine hblock ⟨col' (h - 1), hc'lt⟩ hc'ne
        ⟨col', ⟨by dsimp only [col']; simp [hopen.1], fun k _ hk => ?_, fun k hk _ => ?_⟩, rfl⟩
      · dsimp only [col']; by_cases hkr : k < r.val
        · simp only [show k ≤ r.val by omega, show k + 1 ≤ r.val by omega, ↓reduceIte]
          exact hopen.2.1 k (Nat.zero_le k) hk
        · by_cases hke : k = r.val
          · rw [hke]
            simp only [Nat.le_refl, show ¬ (r.val + 1 ≤ r.val) by omega, ↓reduceIte,
              PNP.TreeCPDensityCore.cookRayCol]
            split <;> [exact Or.inr (by omega); exact Or.inl (by omega)]
          · simp only [show ¬ (k ≤ r.val) by omega, show ¬ (k + 1 ≤ r.val) by omega, ↓reduceIte,
              PNP.TreeCPDensityCore.cookRayCol]
            split <;> [exact Or.inr (by omega); exact Or.inl rfl]
      · dsimp only [col']; by_cases hkr : k ≤ r.val
        · simp only [hkr, ↓reduceIte]; exact hopen.2.2 k hk (Nat.zero_le k)
        · simp only [hkr, ↓reduceIte]; have hge : r.val + 1 ≤ k := by omega
          refine ⟨PNP.TreeCPDensityCore.cookRayCol_le hrCol hge, ?_⟩
          cases ht : T _; rfl; exact False.elim (hnone ⟨k, hge, hk, ht⟩)
    have hmaxAux : ∀ (B : Nat), B ≤ h →
        (∃ (j : Nat) (hj1 : r.val + 1 ≤ j) (hj2 : j < h), j < B ∧
          T (PNP.TreeCPDensityCore.pyrIdx h j (PNP.TreeCPDensityCore.cookRayCol col r.val j) hj2
            (PNP.TreeCPDensityCore.cookRayCol_le hrCol hj1)) = true) →
        ∃ (j : Nat) (hj1 : r.val + 1 ≤ j) (hj2 : j < h), j < B ∧
          T (PNP.TreeCPDensityCore.pyrIdx h j (PNP.TreeCPDensityCore.cookRayCol col r.val j) hj2
            (PNP.TreeCPDensityCore.cookRayCol_le hrCol hj1)) = true ∧
          ∀ (j' : Nat) (hjj : j < j') (hjB : j' < B) (hj' : j' < h),
            T (PNP.TreeCPDensityCore.pyrIdx h j' (PNP.TreeCPDensityCore.cookRayCol col r.val j') hj'
              (PNP.TreeCPDensityCore.cookRayCol_le hrCol (by omega))) = false := by
      intro B; induction B with
      | zero => intro _ ⟨_, _, _, hlt, _⟩; omega
      | succ b ih =>
          intro hb hexB
          by_cases htop : ∃ hrb : r.val + 1 ≤ b,
              T (PNP.TreeCPDensityCore.pyrIdx h b (PNP.TreeCPDensityCore.cookRayCol col r.val b) (by omega)
                (PNP.TreeCPDensityCore.cookRayCol_le hrCol hrb)) = true
          · obtain ⟨hrb, hTb⟩ := htop; exact ⟨b, hrb, by omega, Nat.lt_succ_self b, hTb, fun _ h1 h2 => by omega⟩
          · obtain ⟨j, hj1, hj2, hjB, hTj⟩ := hexB
            have hjb : j < b := by
              by_contra hge; have heq : j = b := by omega
              subst heq; exact htop ⟨hj1, hTj⟩
            obtain ⟨j₀, hj01, hj02, _, hTj0, hmax0⟩ := ih (by omega) ⟨j, hj1, hj2, hjb, hTj⟩
            refine ⟨j₀, hj01, hj02, by omega, hTj0, fun j' hj'1 hj'2 hj' => ?_⟩
            by_cases hje : j' = b
            · subst hje; cases ht : T _; rfl; exact False.elim (htop ⟨by omega, ht⟩)
            · exact hmax0 j' hj'1 (by omega) hj'
    obtain ⟨j, hj1, hj2, hTj⟩ := hex
    obtain ⟨j₀, hj01, hj02, _, hTj0, hmax0⟩ := hmaxAux h (Nat.le_refl h) ⟨j, hj1, hj2, hj2, hTj⟩
    exact ⟨j₀, hj01, hj02, hTj0, fun j' h1 hj' => hmax0 j' h1 hj' hj'⟩
  let pick : Fin (h - 1) → Fin (Tri h) := fun r =>
    PNP.TreeCPDensityCore.pyrIdx h (hmax r).choose (PNP.TreeCPDensityCore.cookRayCol col r.val (hmax r).choose)
      (hmax r).choose_spec.choose_spec.choose
      (PNP.TreeCPDensityCore.cookRayCol_le (hopen.2.2 r.val (by omega) (Nat.zero_le _)).1 (hmax r).choose_spec.choose)
  have hpick_mem : ∀ r : Fin (h - 1), lowerFrontier h T (pick r) = true := fun r => by
    let j := (hmax r).choose
    have hj1 := (hmax r).choose_spec.choose
    let hspec := (hmax r).choose_spec.choose_spec.choose_spec
    have hrc := PNP.TreeCPDensityCore.pyrIdx_inj (pyrIdx_pRowCol (pick r))
    have hT : T (pick r) = true := hspec.1
    simp only [lowerFrontier, hT, Bool.true_and, decide_eq_true_eq]
    refine ⟨PNP.TreeCPDensityCore.cookRayCol col r.val, by rw [hrc.1, hrc.2],
      fun _ _ _ => by
        dsimp only [PNP.TreeCPDensityCore.cookRayCol]; split <;> [exact Or.inr (by omega); exact Or.inl rfl],
      fun k hk hge => ?_⟩
    rw [hrc.1] at hge
    refine ⟨PNP.TreeCPDensityCore.cookRayCol_le (hopen.2.2 r.val (by omega) (Nat.zero_le _)).1 (by omega), ?_⟩
    dsimp only [PNP.TreeCPDensityCore.eraseBset]
    by_cases hkj : k = j
    · have heq : PNP.TreeCPDensityCore.pyrIdx h k (PNP.TreeCPDensityCore.cookRayCol col r.val k) hk
          (PNP.TreeCPDensityCore.cookRayCol_le (hopen.2.2 r.val (by omega) (Nat.zero_le _)).1 (by omega)) =
          pick r := Fin.ext (by simp [pick, j, hkj])
      simp [heq]
    · split
      · rfl
      · exact hspec.2 k (by omega) hk
  have hpick_inj : Function.Injective pick := fun r₁ r₂ heq => by
    have hrc := PNP.TreeCPDensityCore.pyrIdx_inj heq; by_contra hne
    have hneVal : r₁.val ≠ r₂.val := fun hv => hne (Fin.ext hv)
    let j₁ := (hmax r₁).choose; have hj1 := (hmax r₁).choose_spec.choose
    have hj1Lt : j₁ < h := (hmax r₁).choose_spec.choose_spec.choose; have hj2 := (hmax r₂).choose_spec.choose
    have hcEq := hrc.2.trans (congrArg (PNP.TreeCPDensityCore.cookRayCol col r₂.val) hrc.1.symm)
    by_cases hlt : r₁.val < r₂.val
    · exact PNP.TreeCPDensityCore.cookRay_disjoint hopen.2.1 hlt (by omega : r₂.val + 1 ≤ j₁) hj1Lt hcEq
    · exact PNP.TreeCPDensityCore.cookRay_disjoint hopen.2.1 (by omega) (by omega : r₁.val + 1 ≤ j₁) hj1Lt hcEq.symm
  rw [← show ((List.finRange (h - 1)).map pick).length = h - 1 by simp]
  exact PNP.TreeCPDensityCore.bsetCard_ge_of_nodup_sub (lowerFrontier h T) _
    ((List.nodup_finRange _).map hpick_inj) (fun _ hv => by obtain ⟨r, _, rfl⟩ := List.mem_map.mp hv; exact hpick_mem r)

private structure DagPebState (h : Nat) where
  assign : PartialAssign (2 * Tri h)
  blk : Fin (Tri h) → Bool
  paid : Fin (Tri h) → Bool
  wVerts : List (Fin (Tri h))

private def dagPebInv (h : Nat) (hh : 2 ≤ h) (f : PNP.TreeCPDensityCore.XDom (Tri h) 2)
    (s : DagPebState h) : Prop :=
  (∀ v, s.paid v = true → s.blk v = true) ∧
  (∀ v, s.blk v = true → s.paid v = false →
    ∀ col, ¬ PNP.TreeCPDensityCore.IsOpenPathFrom h s.paid (pRow h v) (pCol h v) col) ∧
  (⟨0, PNP.TreeCPDensityCore.tri_pos (by omega)⟩ : Fin (Tri h)) ∈ s.wVerts ∧
  (∀ v : Fin (Tri h), v.val = 0 →
    s.blk v = false ∧ s.assign (pVar h v false) ≠ some true ∧ s.assign (pVar h v true) ≠ some true) ∧
  (∀ v b, s.assign (pVar h v b) = some true → s.blk v = true) ∧
  (∀ v, s.blk v = true → ∃ b, s.assign (pVar h v b) = some true) ∧
  (∀ v b, s.paid v = true → s.assign (pVar h v b) = some true →
    f v = if b then ⟨0, by decide⟩ else ⟨1, by decide⟩) ∧
  (∀ v, v.val ≠ 0 → s.assign (pVar h v false) = some false →
    s.assign (pVar h v true) = some false → v ∈ s.wVerts) ∧
  (∀ v b, v.val ≠ 0 → s.blk v = false → s.assign (pVar h v b) = some false →
    s.assign (pVar h v (!b)) = none →
    (∃ col, PNP.TreeCPDensityCore.IsOpenPathFrom h s.paid (pRow h v) (pCol h v) col) →
    (∀ w ∈ s.wVerts, ∃ col, PNP.TreeCPDensityCore.IsOpenPathFrom h
      (PNP.TreeCPDensityCore.insertBset s.paid v) (pRow h w) (pCol h w) col) →
    f v = if b then ⟨1, by decide⟩ else ⟨0, by decide⟩) ∧
  (∀ w ∈ s.wVerts, pRow h w < h - 1 ∧
    (∃ col, PNP.TreeCPDensityCore.IsOpenPathFrom h s.paid (pRow h w) (pCol h w) col) ∧
    (∀ col, ¬ PNP.TreeCPDensityCore.IsOpenPathFrom h
      (PNP.TreeCPDensityCore.insertBset s.paid w) 0 0 col))

private theorem lowerFrontier_sub_paid {h : Nat} {hh : 2 ≤ h}
    {f : PNP.TreeCPDensityCore.XDom (Tri h) 2} {s : DagPebState h}
    (hinv : dagPebInv h hh f s) {v : Fin (Tri h)} (hlf : lowerFrontier h s.blk v = true) :
    s.paid v = true := by
  dsimp only [lowerFrontier] at hlf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hlf
  obtain ⟨hblkV, col, hopen⟩ := hlf
  cases hp : s.paid v with
  | true => rfl
  | false =>
      exfalso
      refine hinv.2.1 v hblkV hp col (openPath_mono_insert (fun x hx => ?_) hopen)
      dsimp only [PNP.TreeCPDensityCore.eraseBset]
      by_cases hxv : x = v
      · subst hxv; rw [hp] at hx; cases hx
      · simp [hxv, hinv.1 x hx]

private theorem dagPeb_no_falsified {h : Nat} {hh : 2 ≤ h}
    {f : PNP.TreeCPDensityCore.XDom (Tri h) 2} {s : DagPebState h}
    (hinv : dagPebInv h hh f s) :
    ∀ c ∈ linSepCNF h (by omega), Clause.falsifiedBy s.assign c = false := by
  have hh1 : 1 ≤ h := by omega
  intro c hc; cases hfal : Clause.falsifiedBy s.assign c with
  | false => rfl
  | true =>
      exfalso; have hfal' := (Clause.falsifiedBy_iff s.assign c).mp hfal
      have hsrc : ∀ (v' : Fin (Tri h)), pRow h v' = h - 1 →
          s.assign (pVar h v' false) = some false → s.assign (pVar h v' true) = some false → False :=
        fun v' hrow hfx hfy => by
          have hne0 : v'.val ≠ 0 := fun hz => by have := (pRowCol_zero v' hz).1; omega
          have hlt := (hinv.2.2.2.2.2.2.2.2.2 v' (hinv.2.2.2.2.2.2.2.1 v' hne0 hfx hfy)).1; omega
      rcases mem_linSepCNF_cases hc with
        ⟨v, hpar, rfl⟩ | ⟨v, u, w, au, aw, hpar, rfl⟩ | rfl | rfl | ⟨v, sc, b, rfl⟩
      · let v' := flipV h v; have hfv : flipV h v' = v := Fin.ext (by dsimp only [v', flipV]; omega)
        refine hsrc v' (by
            dsimp only [PNP.pyrPebDAG, PNP.pyrParents] at hpar; split at hpar; cases hpar
            next hnot =>
              have hr := (PNP.pyrCoords h v'.val v'.isLt).2.1; dsimp only [pRow, v', flipV, Tri] at hr ⊢; omega)
          (by have := hfal' _ List.mem_cons_self; dsimp only [pVar]; rw [hfv]; exact this)
          (by have := hfal' _ (List.mem_cons_of_mem _ List.mem_cons_self); dsimp only [pVar]; rw [hfv]; exact this)
      · let v' := flipV h v; have hfv : flipV h v' = v := Fin.ext (by dsimp only [v', flipV]; omega)
        have hfx : s.assign (pVar h v' false) = some false := by
          have := hfal' _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          dsimp only [pVar]; rw [hfv]; exact this
        have hfy : s.assign (pVar h v' true) = some false := by
          have := hfal' _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self)))
          dsimp only [pVar]; rw [hfv]; exact this
        have hvMem : v' ∈ s.wVerts := by
          by_cases hz : v'.val = 0
          · rw [show v' = ⟨0, PNP.TreeCPDensityCore.tri_pos hh1⟩ from Fin.ext hz]; exact hinv.2.2.1
          · exact hinv.2.2.2.2.2.2.2.1 v' hz hfx hfy
        obtain ⟨_, ⟨col, hopen⟩, _⟩ := hinv.2.2.2.2.2.2.2.2.2 v' hvMem
        obtain ⟨hlt, hc_le, huEq, hwEq⟩ := pyrParents_flipV (hfv.symm ▸ hpar)
        have hfu : flipV h (flipV h u) = u := Fin.ext (by dsimp only [flipV]; omega)
        have hfw : flipV h (flipV h w) = w := Fin.ext (by dsimp only [flipV]; omega)
        have huT : s.assign (pVar h (flipV h u) au) = some true := by
          have := hfal' _ List.mem_cons_self; rw [xorBitLit_eq_pyr] at this
          cases au <;> (dsimp only [pVar]; rw [hfu]; exact this)
        have hwT : s.assign (pVar h (flipV h w) aw) = some true := by
          have := hfal' _ (List.mem_cons_of_mem _ List.mem_cons_self); rw [xorBitLit_eq_pyr] at this
          cases aw <;> (dsimp only [pVar]; rw [hfw]; exact this)
        have hstep := hopen.2.1 (pRow h v') (Nat.le_refl _) hlt; rw [hopen.1] at hstep
        have hcontra : ∀ (p : Fin (Tri h)) (b : Bool) (k : Nat) (hk : k ≤ pRow h v' + 1),
            s.assign (pVar h p b) = some true → col (pRow h v' + 1) = k →
            p = PNP.TreeCPDensityCore.pyrIdx h (pRow h v' + 1) k hlt hk → False := fun p b k hk hpT hck hpEq => by
          have hpaidP : s.paid p = false := by
            have h0 := (hopen.2.2 (pRow h v' + 1) hlt (by omega)).2
            have hid : PNP.TreeCPDensityCore.pyrIdx h (pRow h v' + 1) (col (pRow h v' + 1)) hlt
                (hopen.2.2 (pRow h v' + 1) hlt (by omega)).1 = p :=
              (Fin.ext (by dsimp only [PNP.TreeCPDensityCore.pyrIdx]; rw [hck])).trans hpEq.symm
            rwa [hid] at h0
          have hrc := PNP.TreeCPDensityCore.pyrIdx_inj (hpEq.symm.trans (pyrIdx_pRowCol p).symm)
          exact hinv.2.1 p (hinv.2.2.2.2.1 p b hpT) hpaidP col
            (by rw [← hrc.1, ← hrc.2, ← hck]; exact openPath_shift hopen (Nat.le_succ _))
        rcases hstep with hc1 | hc2
        · exact hcontra (flipV h u) au (pCol h v') (Nat.le_succ_of_le hc_le) huT hc1 huEq
        · exact hcontra (flipV h w) aw (pCol h v' + 1) (Nat.add_le_add_right hc_le 1) hwT hc2 hwEq
      · let sink : Fin (Tri h) := ⟨0, PNP.TreeCPDensityCore.tri_pos hh1⟩
        have hfs : flipV h sink = (PNP.pyrPebDAG h hh1).sink :=
          Fin.ext (by dsimp only [flipV, sink, PNP.pyrPebDAG, Tri]; omega)
        exact (hinv.2.2.2.1 sink rfl).2.1 (by dsimp only [pVar]; rw [hfs]; exact hfal' _ List.mem_cons_self)
      · let sink : Fin (Tri h) := ⟨0, PNP.TreeCPDensityCore.tri_pos hh1⟩
        have hfs : flipV h sink = (PNP.pyrPebDAG h hh1).sink :=
          Fin.ext (by dsimp only [flipV, sink, PNP.pyrPebDAG, Tri]; omega)
        exact (hinv.2.2.2.1 sink rfl).2.2 (by dsimp only [pVar]; rw [hfs]; exact hfal' _ List.mem_cons_self)
      · let sv := pyrVert h hh1 (h - 1) sc.val (by omega) (by omega); let s' := flipV h sv
        have hfs : flipV h s' = sv := Fin.ext (by dsimp only [s', flipV]; omega)
        have hrow : pRow h s' = h - 1 := by
          have hidx : PNP.TreeCPDensityCore.pyrIdx h (h - 1) sc.val (by omega) (by omega) =
              PNP.TreeCPDensityCore.pyrIdx h (pRow h s') (pCol h s')
                (PNP.pyrCoords h s'.val s'.isLt).2.1 (PNP.pyrCoords h s'.val s'.isLt).2.2.1 := by
            rw [pyrIdx_pRowCol s']; apply Fin.ext
            have hsv_val : sv.val = Tri h - 1 - (PNP.TreeCPDensityCore.tri (h - 1) + sc.val) := rfl
            have hs'_val : s'.val = Tri h - 1 - sv.val := rfl
            have h1 : PNP.TreeCPDensityCore.tri (h - 1) + sc.val < Tri h :=
              (PNP.TreeCPDensityCore.pyrIdx h (h - 1) sc.val (by omega) (by omega)).isLt
            change PNP.TreeCPDensityCore.tri (h - 1) + sc.val = s'.val; omega
          exact (PNP.TreeCPDensityCore.pyrIdx_inj hidx).1.symm
        refine hsrc s' hrow
          (by have := hfal' _ (List.mem_cons_of_mem _ List.mem_cons_self); dsimp only [pVar]; rw [hfs]; exact this)
          (by have := hfal' _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
              dsimp only [pVar]; rw [hfs]; exact this)

/-- Factorized `false`-answer update helper for `dagPebInv`. -/
private theorem dagPeb_step_false {h : Nat} {hh : 2 ≤ h}
    {f : PNP.TreeCPDensityCore.XDom (Tri h) 2} {s : DagPebState h}
    (hinv : dagPebInv h hh f s) (v : Fin (Tri h)) (isY : Bool) (hnone : s.assign (pVar h v isY) = none)
    (wV' : List (Fin (Tri h))) (hsubW : ∀ x ∈ s.wVerts, x ∈ wV')
    (hbothV : v.val ≠ 0 → s.assign (pVar h v (!isY)) = some false → v ∈ wV')
    (hpendV : ∀ bu, v.val ≠ 0 → s.blk v = false →
      assignSet s.assign (pVar h v isY) false (pVar h v bu) = some false →
      assignSet s.assign (pVar h v isY) false (pVar h v (!bu)) = none →
      (∃ col, PNP.TreeCPDensityCore.IsOpenPathFrom h s.paid (pRow h v) (pCol h v) col) →
      (∀ w ∈ wV', ∃ col, PNP.TreeCPDensityCore.IsOpenPathFrom h
        (PNP.TreeCPDensityCore.insertBset s.paid v) (pRow h w) (pCol h w) col) →
      f v = if bu then ⟨1, by decide⟩ else ⟨0, by decide⟩)
    (hwV' : ∀ w ∈ wV', pRow h w < h - 1 ∧
      (∃ col, PNP.TreeCPDensityCore.IsOpenPathFrom h s.paid (pRow h w) (pCol h w) col) ∧
      (∀ col, ¬ PNP.TreeCPDensityCore.IsOpenPathFrom h
        (PNP.TreeCPDensityCore.insertBset s.paid w) 0 0 col)) :
    dagPebInv h hh f { s with assign := assignSet s.assign (pVar h v isY) false, wVerts := wV' } := by
  refine ⟨hinv.1, hinv.2.1, hsubW _ hinv.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, hwV'⟩
  · intro u hu; have hu0 := hinv.2.2.2.1 u hu; dsimp only
    refine ⟨hu0.1, ?_, ?_⟩
    · by_cases he : pVar h u false = pVar h v isY
      · rw [he, assignSet_self]; intro h0; cases h0
      · rw [assignSet_ne _ he]; exact hu0.2.1
    · by_cases he : pVar h u true = pVar h v isY
      · rw [he, assignSet_self]; intro h0; cases h0
      · rw [assignSet_ne _ he]; exact hu0.2.2
  · intro u bu hu; dsimp only at hu
    have hne : pVar h u bu ≠ pVar h v isY := fun he => by rw [he, assignSet_self] at hu; cases hu
    rw [assignSet_ne _ hne] at hu; exact hinv.2.2.2.2.1 u bu hu
  · intro u hbu; obtain ⟨bu, hsu⟩ := hinv.2.2.2.2.2.1 u hbu; dsimp only
    have hne : pVar h u bu ≠ pVar h v isY := fun he => by rw [he, hnone] at hsu; cases hsu
    exact ⟨bu, by rw [assignSet_ne _ hne]; exact hsu⟩
  · intro u bu hpu hu; dsimp only at hu
    have hne : pVar h u bu ≠ pVar h v isY := fun he => by rw [he, assignSet_self] at hu; cases hu
    rw [assignSet_ne _ hne] at hu; exact hinv.2.2.2.2.2.2.1 u bu hpu hu
  · intro u hu hfx hfy; dsimp only at hfx hfy
    by_cases huv : u = v
    · subst huv
      have hoth : s.assign (pVar h u (!isY)) = some false := by
        cases isY
        · rw [assignSet_ne _ (fun he => by cases (pVar_inj he).2)] at hfy; exact hfy
        · rw [assignSet_ne _ (fun he => by cases (pVar_inj he).2)] at hfx; exact hfx
      exact hbothV hu hoth
    · rw [assignSet_ne _ (fun he => huv (pVar_inj he).1)] at hfx hfy
      exact hsubW u (hinv.2.2.2.2.2.2.2.1 u hu hfx hfy)
  · intro u bu hu hbu hsf hsn hopen hnb; dsimp only at hsf hsn
    by_cases huv : u = v
    · subst huv; exact hpendV bu hu hbu hsf hsn hopen hnb
    · rw [assignSet_ne _ (fun he => huv (pVar_inj he).1)] at hsf hsn
      exact hinv.2.2.2.2.2.2.2.2.1 u bu hu hbu hsf hsn hopen (fun w hw => hnb w (hsubW w hw))

private theorem dagPeb_step_true {h : Nat} {hh : 2 ≤ h}
    {f : PNP.TreeCPDensityCore.XDom (Tri h) 2} {s : DagPebState h}
    (hinv : dagPebInv h hh f s) (v : Fin (Tri h)) (isY : Bool)
    (hv0 : v.val ≠ 0) (hblkF : s.blk v = false) (hnone : s.assign (pVar h v isY) = none)
    (paid' : Fin (Tri h) → Bool)
    (hpImp : ∀ x, s.paid x = true → paid' x = true)
    (hpSub : ∀ u, paid' u = true → PNP.TreeCPDensityCore.insertBset s.blk v u = true)
    (hpNe : ∀ u, u ≠ v → paid' u = true → s.paid u = true)
    (hblkUnpaid : ∀ u, PNP.TreeCPDensityCore.insertBset s.blk v u = true → paid' u = false →
      ∀ col, ¬ PNP.TreeCPDensityCore.IsOpenPathFrom h paid' (pRow h u) (pCol h u) col)
    (hfV : paid' v = true → f v = if isY then ⟨0, by decide⟩ else ⟨1, by decide⟩)
    (hwV' : ∀ w ∈ s.wVerts, pRow h w < h - 1 ∧
      (∃ col, PNP.TreeCPDensityCore.IsOpenPathFrom h paid' (pRow h w) (pCol h w) col) ∧
      (∀ col, ¬ PNP.TreeCPDensityCore.IsOpenPathFrom h
        (PNP.TreeCPDensityCore.insertBset paid' w) 0 0 col)) :
    dagPebInv h hh f
      { s with assign := assignSet s.assign (pVar h v isY) true
               blk := PNP.TreeCPDensityCore.insertBset s.blk v
               paid := paid' } := by
  let blk' := PNP.TreeCPDensityCore.insertBset s.blk v
  refine ⟨hpSub, hblkUnpaid, hinv.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, hwV'⟩
  · intro u hu; have hu0 := hinv.2.2.2.1 u hu; have hne : u ≠ v := fun huv => hv0 (huv ▸ hu); dsimp only
    exact ⟨by dsimp only [PNP.TreeCPDensityCore.insertBset]; simp [hne, hu0.1],
      by rw [assignSet_ne _ (fun he => hne (pVar_inj he).1)]; exact hu0.2.1,
      by rw [assignSet_ne _ (fun he => hne (pVar_inj he).1)]; exact hu0.2.2⟩
  · intro u bu hu; dsimp only at hu ⊢
    by_cases he : pVar h u bu = pVar h v isY
    · obtain ⟨rfl, rfl⟩ := pVar_inj he; dsimp only [PNP.TreeCPDensityCore.insertBset]; simp
    · rw [assignSet_ne _ he] at hu
      dsimp only [PNP.TreeCPDensityCore.insertBset]; split <;> [rfl; exact hinv.2.2.2.2.1 u bu hu]
  · intro u hbu; dsimp only [PNP.TreeCPDensityCore.insertBset] at hbu ⊢
    split at hbu
    · next huv => subst huv; exact ⟨isY, assignSet_self _ _ _⟩
    · obtain ⟨bu, hsu⟩ := hinv.2.2.2.2.2.1 u hbu
      have hne : pVar h u bu ≠ pVar h v isY := fun he => by rw [he, hnone] at hsu; cases hsu
      exact ⟨bu, by rw [assignSet_ne _ hne]; exact hsu⟩
  · intro u bu hpu hu; dsimp only at hpu hu
    by_cases he : pVar h u bu = pVar h v isY
    · obtain ⟨rfl, rfl⟩ := pVar_inj he; exact hfV hpu
    · rw [assignSet_ne _ he] at hu
      have hne : u ≠ v := fun huv => by subst huv; have hbu := hinv.2.2.2.2.1 u bu hu; rw [hblkF] at hbu; cases hbu
      exact hinv.2.2.2.2.2.2.1 u bu (hpNe u hne hpu) hu
  · intro u hu hfx hfy; dsimp only at hfx hfy
    have hne : u ≠ v := fun huv => by
      subst huv; cases isY
      · rw [assignSet_self] at hfx; cases hfx
      · rw [assignSet_self] at hfy; cases hfy
    rw [assignSet_ne _ (fun he => hne (pVar_inj he).1)] at hfx hfy
    exact hinv.2.2.2.2.2.2.2.1 u hu hfx hfy
  · intro u bu hu hbu hsf hsn hopen hnb; dsimp only at hbu hsf hsn hopen hnb
    have hne : u ≠ v := fun huv => by subst huv; dsimp only [PNP.TreeCPDensityCore.insertBset] at hbu; simp at hbu
    rw [assignSet_ne _ (fun he => hne (pVar_inj he).1)] at hsf hsn
    have hbu0 : s.blk u = false := by dsimp only [PNP.TreeCPDensityCore.insertBset] at hbu; simp [hne] at hbu; exact hbu
    have hnb0 : ∀ w ∈ s.wVerts, ∃ col, PNP.TreeCPDensityCore.IsOpenPathFrom h
        (PNP.TreeCPDensityCore.insertBset s.paid u) (pRow h w) (pCol h w) col := fun w hw => by
      obtain ⟨col, hc⟩ := hnb w hw
      refine ⟨col, openPath_mono_insert (fun x hx => ?_) hc⟩
      dsimp only [PNP.TreeCPDensityCore.insertBset] at hx ⊢
      split at hx
      · next hxu => simp [hxu]
      · split <;> [rfl; exact hpImp x hx]
    exact hinv.2.2.2.2.2.2.2.2.1 u bu hu hbu0 hsf hsn
      ⟨hopen.choose, openPath_mono_insert hpImp hopen.choose_spec⟩ hnb0

private theorem dagPeb_step {h : Nat} {hh : 2 ≤ h}
    {f : PNP.TreeCPDensityCore.XDom (Tri h) 2} {s : DagPebState h}
    (hinv : dagPebInv h hh f s)
    (hltLF : PNP.TreeCPDensityCore.bsetCard (lowerFrontier h s.blk) < h - 1)
    (var : Fin (2 * Tri h)) (hnone : s.assign var = none) :
    ∃ (b : Bool) (s' : DagPebState h),
      s'.assign = assignSet s.assign var b ∧ dagPebInv h hh f s' := by
  have hh1 : 1 ≤ h := by omega
  obtain ⟨v, isY, rfl⟩ := pVar_surj h var
  let sink : Fin (Tri h) := ⟨0, PNP.TreeCPDensityCore.tri_pos hh1⟩
  by_cases htriv : v.val = 0 ∨ s.blk v = true
  · refine ⟨false, _, rfl, dagPeb_step_false hinv v isY hnone s.wVerts (fun _ hx => hx)
      (fun hv0 hof => ?_) (fun bu hv0 hbv => ?_) hinv.2.2.2.2.2.2.2.2.2⟩
    · rcases htriv with h0 | hbv
      · exact False.elim (hv0 h0)
      · obtain ⟨bu, hbu⟩ := hinv.2.2.2.2.2.1 v hbv
        have hneB : bu ≠ isY := fun he => by rw [he, hnone] at hbu; cases hbu
        have hbeq : bu = !isY := by revert hneB; cases bu <;> cases isY <;> decide
        rw [hbeq, hof] at hbu; cases hbu
    · rcases htriv with h0 | hbv'
      · exact False.elim (hv0 h0)
      · rw [hbv'] at hbv; cases hbv
  · have hv0 : v.val ≠ 0 := fun h0 => htriv (Or.inl h0)
    have hblkF : s.blk v = false := Bool.eq_false_iff.mpr (fun h0 => htriv (Or.inr h0))
    have hpaidF : s.paid v = false := by cases hp : s.paid v; rfl; exact False.elim (htriv (Or.inr (hinv.1 v hp)))
    by_cases hopenV : ∃ col, PNP.TreeCPDensityCore.IsOpenPathFrom h s.paid (pRow h v) (pCol h v) col
    · by_cases hblkW : ∃ w ∈ s.wVerts, ∀ col,
          ¬ PNP.TreeCPDensityCore.IsOpenPathFrom h
            (PNP.TreeCPDensityCore.insertBset s.paid v) (pRow h w) (pCol h w) col
      · obtain ⟨w, hwMem, hwBlk⟩ := hblkW
        have hwAnc : ∀ col, ¬ PNP.TreeCPDensityCore.IsOpenPathFrom h
            (PNP.TreeCPDensityCore.insertBset s.paid v) 0 0 col := by
          have hs0 := pRowCol_zero sink rfl
          have h1 := openPath_avoid_insert (anc := sink) (w := w) (v := v)
            (by rw [hs0.1, hs0.2]; exact (hinv.2.2.2.2.2.2.2.2.2 w hwMem).2.2) hwBlk
          rwa [hs0.1, hs0.2] at h1
        have hvRowLt : pRow h v < h - 1 := by
          have hrLt := (PNP.pyrCoords h v.val v.isLt).2.1
          by_contra hge
          have hvSrc : pRow h v = h - 1 := by dsimp only [pRow] at hge ⊢; omega
          obtain ⟨col, hcol0⟩ := (hinv.2.2.2.2.2.2.2.2.2 sink hinv.2.2.1).2.1
          have hs0 := pRowCol_zero sink rfl; rw [hs0.1, hs0.2] at hcol0
          have hcolBlk : PNP.TreeCPDensityCore.IsOpenPathFrom h s.blk 0 0 col :=
            ⟨hcol0.1, hcol0.2.1, fun r hr hge' => ⟨(hcol0.2.2 r hr hge').1, by
              cases hb : s.blk _ with
              | false => rfl
              | true =>
                  let z := PNP.TreeCPDensityCore.pyrIdx h r (col r) hr (hcol0.2.2 r hr hge').1
                  have hrc := PNP.TreeCPDensityCore.pyrIdx_inj (pyrIdx_pRowCol z)
                  exact False.elim (hinv.2.1 z hb (hcol0.2.2 r hr hge').2 col
                    (by rw [hrc.1, hrc.2]; exact openPath_shift hcol0 (Nat.zero_le _)))⟩⟩
          have hcolEnd : ∀ col', PNP.TreeCPDensityCore.IsOpenPathFrom h s.paid 0 0 col' →
              col' (h - 1) = pCol h v := fun col' hc' => by
            by_contra hneC
            refine hwAnc col' ⟨hc'.1, hc'.2.1, fun r hr hge' => ⟨(hc'.2.2 r hr hge').1, ?_⟩⟩
            dsimp only [PNP.TreeCPDensityCore.insertBset]; split
            · next heq =>
                have hrc := PNP.TreeCPDensityCore.pyrIdx_inj (heq.trans (pyrIdx_pRowCol v).symm)
                exact False.elim (hneC ((hrc.1.trans hvSrc) ▸ hrc.2))
            · exact (hc'.2.2 r hr hge').2
          have hcard := cook_rays_force_lowerFrontier hh1 s.blk col hcolBlk fun c hnc ⟨col', hc', hce⟩ => by
            have h1 := hcolEnd col hcol0; have h2 := hcolEnd col' (openPath_mono_insert hinv.1 hc'); omega
          omega
        let wV' := if s.assign (pVar h v (!isY)) = some false then v :: s.wVerts else s.wVerts
        have hsubW : ∀ x ∈ s.wVerts, x ∈ wV' := fun x hx => by
          dsimp only [wV']; split <;> [exact List.mem_cons_of_mem v hx; exact hx]
        refine ⟨false, _, rfl, dagPeb_step_false hinv v isY hnone wV' hsubW
          (fun _ hof => by dsimp only [wV']; simp only [hof, ↓reduceIte]; exact List.mem_cons_self)
          (fun _ _ _ _ _ _ hnb => by obtain ⟨col, hc⟩ := hnb w (hsubW w hwMem); exact False.elim (hwBlk col hc))
          (fun x hx => by
            dsimp only [wV'] at hx; split at hx
            · rcases List.mem_cons.mp hx with rfl | hx'
              · exact ⟨hvRowLt, hopenV, hwAnc⟩
              · exact hinv.2.2.2.2.2.2.2.2.2 x hx'
            · exact hinv.2.2.2.2.2.2.2.2.2 x hx)⟩
      · have hnbW : ∀ w ∈ s.wVerts, ∃ col, PNP.TreeCPDensityCore.IsOpenPathFrom h
            (PNP.TreeCPDensityCore.insertBset s.paid v) (pRow h w) (pCol h w) col := fun w hw => by
          by_contra hno; exact hblkW ⟨w, hw, fun col hc => hno ⟨col, hc⟩⟩
        let wantTrue : Bool := if isY then decide (f v = ⟨0, by decide⟩) else decide (f v = ⟨1, by decide⟩)
        have hwant : s.assign (pVar h v (!isY)) = some false → wantTrue = true := fun hof => by
          have hfEq := hinv.2.2.2.2.2.2.2.2.1 v (!isY) hv0 hblkF hof
            (by rw [Bool.not_not]; exact hnone) hopenV hnbW
          cases isY <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at hfEq ⊢ <;>
            simp [wantTrue, hfEq]
        by_cases hgoTrue : wantTrue = true
        · have hfMatch : f v = if isY then ⟨0, by decide⟩ else ⟨1, by decide⟩ := by
            cases isY <;> simp only [wantTrue, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hgoTrue ⊢ <;>
              exact hgoTrue
          let paid' := PNP.TreeCPDensityCore.insertBset s.paid v
          have hpImp : ∀ x, s.paid x = true → paid' x = true := fun x hx => by
            dsimp only [paid', PNP.TreeCPDensityCore.insertBset]; split <;> [rfl; exact hx]
          refine ⟨true, _, rfl, dagPeb_step_true hinv v isY hv0 hblkF hnone paid' hpImp
            (fun u hu => by
              dsimp only [paid', PNP.TreeCPDensityCore.insertBset] at hu ⊢
              split at hu
              · next h1 => simp [h1]
              · next h1 => simp [h1, hinv.1 u hu])
            (fun u hne hu => by dsimp only [paid', PNP.TreeCPDensityCore.insertBset] at hu; simp [hne] at hu; exact hu)
            (fun u hbu hpu col hopen => by
              dsimp only [paid', PNP.TreeCPDensityCore.insertBset] at hbu hpu
              split at hbu
              · next h1 => simp [h1] at hpu
              · next h1 => simp [h1] at hpu; exact hinv.2.1 u hbu hpu col (openPath_mono_insert hpImp hopen))
            (fun _ => hfMatch)
            (fun w hw => ⟨(hinv.2.2.2.2.2.2.2.2.2 w hw).1, hnbW w hw, fun col hc =>
              (hinv.2.2.2.2.2.2.2.2.2 w hw).2.2 col (openPath_mono_insert (fun x hx => by
                dsimp only [PNP.TreeCPDensityCore.insertBset, paid'] at hx ⊢
                split at hx
                · next hxw => simp [hxw]
                · split <;> [rfl; exact hpImp x hx]) hc)⟩)⟩
        · have hnotOtherF : s.assign (pVar h v (!isY)) ≠ some false := fun hof => hgoTrue (hwant hof)
          have hotherNone : s.assign (pVar h v (!isY)) = none := by
            cases ho : s.assign (pVar h v (!isY)) with
            | none => rfl
            | some b =>
                cases b
                · exact False.elim (hnotOtherF ho)
                · exact False.elim (htriv (Or.inr (hinv.2.2.2.2.1 v (!isY) ho)))
          have hfOpp : f v = if isY then ⟨1, by decide⟩ else ⟨0, by decide⟩ := by
            have h01 : f v = ⟨0, by decide⟩ ∨ f v = ⟨1, by decide⟩ := by
              have hlt2 := (f v).isLt; cases hv2 : (f v).val with
              | zero => exact Or.inl (Fin.ext hv2)
              | succ k => exact Or.inr (Fin.ext (show (f v).val = 1 by omega))
            cases isY <;> simp only [wantTrue, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hgoTrue ⊢
            · exact h01.resolve_right hgoTrue
            · exact h01.resolve_left hgoTrue
          refine ⟨false, _, rfl, dagPeb_step_false hinv v isY hnone s.wVerts (fun _ hx => hx)
            (fun _ hof => False.elim (hnotOtherF hof))
            (fun bu _ _ hsf _ _ _ => by
              by_cases hbi : bu = isY
              · subst hbi; exact hfOpp
              · rw [assignSet_ne _ (fun he => hbi (pVar_inj he).2)] at hsf
                have hbeq : bu = !isY := by revert hbi; cases bu <;> cases isY <;> decide
                rw [hbeq, hotherNone] at hsf; cases hsf)
            hinv.2.2.2.2.2.2.2.2.2⟩
    · refine ⟨true, _, rfl, dagPeb_step_true hinv v isY hv0 hblkF hnone s.paid (fun _ hx => hx)
        (fun u hu => by dsimp only [PNP.TreeCPDensityCore.insertBset]; split <;> [rfl; exact hinv.1 u hu])
        (fun _ _ hu => hu)
        (fun u hbu hpu col hopen => by
          dsimp only [PNP.TreeCPDensityCore.insertBset] at hbu
          split at hbu; next huv => subst huv; exact hopenV ⟨col, hopen⟩
          exact hinv.2.1 u hbu hpu col hopen)
        (fun hpu => by rw [hpaidF] at hpu; cases hpu) hinv.2.2.2.2.2.2.2.2.2⟩

/-- Indicator of vertices `p : Fin (Tri h)` having at least one variable set `true` in `ρ_X`. -/
def trueVerts (h : Nat) (ρX : PartialAssign (2 * Tri h)) : Fin (Tri h) → Bool :=
  fun p => (ρX (pVar h p false) == some true) || (ρX (pVar h p true) == some true)

/-- Value in `Fin 2` recorded by `ρ_X` at vertex `p` (`1` if `x_p = true`, else `0`). -/
def vertBitOf (h : Nat) (ρX : PartialAssign (2 * Tri h)) : PNP.TreeCPDensityCore.XDom (Tri h) 2 :=
  fun p => if ρX (pVar h p false) == some true then ⟨1, by decide⟩ else ⟨0, by decide⟩

/-- **Unconditional Exponential Lower Bound for Pure Formula Caching on `compSepCNF (2 * m)`:**
for every `m ≥ 2`, every syntactic `FormulaCacheProof (compSepCNF (2 * m) _)` has size at least
`2 ^ m`. -/
theorem compSepCNF_exp_formulaCache_lb {m : Nat} (hm : 2 ≤ m)
    (P : FormulaCacheProof (compSepCNF (2 * m) (by omega))) :
    2 ^ m ≤ P.size := by
  let h := 2 * m
  have hh2 : 2 ≤ h := by omega
  have hh1 : 1 ≤ h := by omega
  by_cases hch : Nat.choose h m ≤ P.size
  · exact Nat.le_trans (two_pow_le_choose_double m) hch
  · have hltCh : P.size < Nat.choose h m := Nat.lt_of_not_ge hch
    obtain ⟨aY, haYSat, hdecEq⟩ := compSep_exists_y_oracle hm P hltCh
    have hvarSplit : ∀ v : Fin (compVars h), (∃ x : Fin (2 * Tri h), v = embX h x) ∨
        (∃ (x : Fin (2 * Tri h)) (s : Bool) (r c : Fin h), v = embY h x s r c) := by
      intro v; by_cases hlt : v.val < 2 * Tri h
      · exact Or.inl ⟨⟨v.val, hlt⟩, Fin.ext rfl⟩
      · have hpos : 0 < h := by omega
        have hsq : 0 < h * h := Nat.mul_pos hpos hpos
        let off := v.val - 2 * Tri h; let blk := off / (h * h); let cell := off % (h * h)
        have hoffLt : off < 4 * Tri h * (h * h) := by have hv := v.isLt; dsimp only [compVars] at hv; omega
        have hblkLt : blk < 4 * Tri h := by dsimp only [blk]; rw [Nat.div_lt_iff_lt_mul hsq]; exact hoffLt
        refine Or.inr ⟨⟨blk / 2, by omega⟩, decide (blk % 2 = 1),
          ⟨cell / h, by dsimp only [cell]; rw [Nat.div_lt_iff_lt_mul hpos]; exact Nat.mod_lt off hsq⟩,
          ⟨cell % h, Nat.mod_lt cell hpos⟩, Fin.ext ?_⟩
        dsimp only [embY]
        have hblkEq : 2 * (blk / 2) + (if decide (blk % 2 = 1) = true then 1 else 0) = blk := by
          by_cases hm2 : blk % 2 = 1 <;> simp [hm2] <;> omega
        have hcellEq : (cell / h) * h + cell % h = cell := by rw [Nat.mul_comm]; exact Nat.div_add_mod cell h
        have hoffEq : blk * (h * h) + cell = off := by
          dsimp only [blk, cell]; rw [Nat.mul_comm]; exact Nat.div_add_mod off (h * h)
        rw [hblkEq, hcellEq, Nat.add_assoc, hoffEq]; dsimp only [off]; omega
    have hwalk_hits : ∀ f : PNP.TreeCPDensityCore.XDom (Tri h) 2,
        ∃ u < P.nodes.length, ∃ nd, P.nodes[u]? = some nd ∧
          h - 1 ≤ PNP.TreeCPDensityCore.bsetCard (lowerFrontier h (trueVerts h (decodeRhoX h nd.formula))) ∧
          ∀ v : Fin (Tri h), lowerFrontier h (trueVerts h (decodeRhoX h nd.formula)) v = true →
            f v = vertBitOf h (decodeRhoX h nd.formula) v := by
      intro f
      let sink : Fin (Tri h) := ⟨0, PNP.TreeCPDensityCore.tri_pos hh1⟩
      let s0 : DagPebState h := ⟨emptyAssign (2 * Tri h), fun _ => false, fun _ => false, [sink]⟩
      have hinv0 : dagPebInv h hh2 f s0 := by
        refine ⟨(fun _ h0 => by cases h0), (fun _ h0 => by cases h0), List.mem_cons_self,
          (fun _ _ => ⟨rfl, (fun h0 => by cases h0), (fun h0 => by cases h0)⟩),
          (fun _ _ h0 => by cases h0), (fun _ h0 => by cases h0),
          (fun _ _ h0 => by cases h0), (fun _ _ h0 => by cases h0), (fun _ _ _ _ h0 => by cases h0), ?_⟩
        intro w hw; have hwe := List.mem_singleton.mp hw; subst hwe; have hs0 := pRowCol_zero sink rfl
        refine ⟨by omega, ⟨fun _ => 0, by rw [hs0.1, hs0.2]; exact ⟨rfl, fun _ _ _ => Or.inl rfl,
          fun r _ _ => ⟨Nat.zero_le r, rfl⟩⟩⟩, fun col hopen => ?_⟩
        have h0 := (hopen.2.2 0 (by omega) (Nat.zero_le 0)).2
        have hceq : PNP.TreeCPDensityCore.pyrIdx h 0 (col 0) (by omega)
            (hopen.2.2 0 (by omega) (Nat.zero_le 0)).1 = sink :=
          Fin.ext (by simp [PNP.TreeCPDensityCore.pyrIdx, hopen.1, sink])
        rw [hceq] at h0; simp [PNP.TreeCPDensityCore.insertBset] at h0
      have hgo : ∀ (u : Nat), u < P.nodes.length → ∀ (ρ : PartialAssign (compVars h)) (s : DagPebState h),
            FCPartialWalk P u ρ →
            (∀ x s' r c b, ρ (embY h x s' r c) = some b → b = aY (embY h x s' r c)) →
            (∀ x, ρ (embX h x) = s.assign x) → dagPebInv h hh2 f s →
            ∃ u' < P.nodes.length, ∃ nd', P.nodes[u']? = some nd' ∧
              h - 1 ≤ PNP.TreeCPDensityCore.bsetCard (lowerFrontier h (trueVerts h (decodeRhoX h nd'.formula))) ∧
              ∀ v : Fin (Tri h), lowerFrontier h (trueVerts h (decodeRhoX h nd'.formula)) v = true →
                f v = vertBitOf h (decodeRhoX h nd'.formula) v := by
        intro u; induction u using Nat.strongRecOn with
        | ind u ih =>
            intro huLt ρ s hw hagrY hagrX hinv
            obtain ⟨_, nd, hget, hform⟩ := fcPartialWalk_spec hw
            have hdec : decodeRhoX h nd.formula = s.assign := funext fun x => by
              rw [hdecEq u ρ hw hagrY nd hget x, hagrX x]
            have htv : trueVerts h (decodeRhoX h nd.formula) = s.blk := funext fun p => by
              rw [hdec]; dsimp only [trueVerts]; cases hb : s.blk p with
              | false =>
                  cases h1 : s.assign (pVar h p false) == some true
                  · cases h2 : s.assign (pVar h p true) == some true
                    · rfl
                    · have := hinv.2.2.2.2.1 p true (beq_iff_eq.mp h2); rw [hb] at this; cases this
                  · have := hinv.2.2.2.2.1 p false (beq_iff_eq.mp h1); rw [hb] at this; cases this
              | true => obtain ⟨b, hbT⟩ := hinv.2.2.2.2.2.1 p hb; cases b <;> simp [hbT]
            by_cases hge : h - 1 ≤ PNP.TreeCPDensityCore.bsetCard (lowerFrontier h s.blk)
            · refine ⟨u, huLt, nd, hget, by rw [htv]; exact hge, fun v hlf => ?_⟩
              rw [htv] at hlf; have hpaidV := lowerFrontier_sub_paid hinv hlf
              obtain ⟨b, hbT⟩ := hinv.2.2.2.2.2.1 v (hinv.1 v hpaidV)
              have hfv := hinv.2.2.2.2.2.2.1 v b hpaidV hbT; rw [hdec]; dsimp only [vertBitOf]
              cases b with
              | false => simp [hbT, hfv]
              | true =>
                  cases hx : s.assign (pVar h v false) == some true
                  · simp [hfv]
                  · have hfv2 := hinv.2.2.2.2.2.2.1 v false hpaidV (beq_iff_eq.mp hx); rw [hfv] at hfv2; cases hfv2
            · have hltLF : PNP.TreeCPDensityCore.bsetCard (lowerFrontier h s.blk) < h - 1 := Nat.lt_of_not_ge hge
              have hnoFal : ∀ c ∈ compSepCNF h hh1, Clause.falsifiedBy ρ c = false := by
                intro c hc; cases hfc : Clause.falsifiedBy ρ c with
                | false => rfl
                | true =>
                    exfalso; have hfc' := (Clause.falsifiedBy_iff ρ c).mp hfc
                    rcases List.mem_append.mp hc with hlin | hblk
                    · obtain ⟨cx, hcx, rfl⟩ := List.mem_map.mp hlin
                      have hfalX : Clause.falsifiedBy s.assign cx = true :=
                        (Clause.falsifiedBy_iff s.assign cx).mpr fun l hl => by
                          have := hfc' (liftLitX h l) (List.mem_map.mpr ⟨l, hl, rfl⟩)
                          dsimp only [liftLitX] at this; rwa [hagrX] at this
                      have hnf := dagPeb_no_falsified hinv cx hcx; rw [hfalX] at hnf; cases hnf
                    · obtain ⟨x, _, hxC⟩ := List.mem_flatMap.mp hblk
                      have hside : ∀ s', c ∈ permBlockClauses h x s' → False := fun s' hs' => by
                        obtain ⟨r, col, hmemL, haYT⟩ := haYSat x s' c hs'
                        have hb := hagrY x s' r col false (hfc' _ hmemL); rw [haYT] at hb; cases hb
                      rcases List.mem_append.mp hxC with h0 | h1; exact hside false h0; exact hside true h1
              have hloc := fcNodesValid_at P.valid hget; let prevF := (P.nodes.take u).map FCNode.formula
              have hstep_x : ∀ (x : Fin (2 * Tri h)) (b : Bool) (s' : DagPebState h),
                  s'.assign = assignSet s.assign x b →
                  (∀ x₀ s₀ r₀ c₀ b₀,
                    assignSet ρ (embX h x) b (embY h x₀ s₀ r₀ c₀) = some b₀ → b₀ = aY (embY h x₀ s₀ r₀ c₀)) ∧
                  (∀ x₀, assignSet ρ (embX h x) b (embX h x₀) = s'.assign x₀) := fun x b s' hs' =>
                ⟨fun x₀ s₀ r₀ c₀ b₀ hv => by
                  rw [assignSet_ne ρ (embX_ne_embY x x₀ s₀ r₀ c₀).symm] at hv; exact hagrY x₀ s₀ r₀ c₀ b₀ hv,
                 fun x₀ => by rw [hs']; by_cases hxx : x₀ = x
                              · subst hxx; rw [assignSet_self, assignSet_self]
                              · rw [assignSet_ne ρ (fun he => hxx (embX_inj he)), assignSet_ne s.assign hxx, hagrX x₀]⟩
              have hstep_y : ∀ (x : Fin (2 * Tri h)) (s' : Bool) (r c : Fin h),
                  let v := embY h x s' r c; let b := aY v
                  (ρ v = none ∨ ρ v = some b) ∧
                  (∀ x₀ s₀ r₀ c₀ b₀, assignSet ρ v b (embY h x₀ s₀ r₀ c₀) = some b₀ → b₀ = aY (embY h x₀ s₀ r₀ c₀)) ∧
                  (∀ x₀, assignSet ρ v b (embX h x₀) = s.assign x₀) := fun x s' r c =>
                ⟨by cases hv : ρ (embY h x s' r c) with
                    | none => exact Or.inl rfl
                    | some b₀ => exact Or.inr (by rw [hagrY x s' r c b₀ hv]),
                 fun x₀ s₀ r₀ c₀ b₀ hv => by
                   by_cases he : embY h x₀ s₀ r₀ c₀ = embY h x s' r c
                   · rw [he, assignSet_self] at hv; rw [he]; exact (Option.some.inj hv).symm
                   · rw [assignSet_ne ρ he] at hv; exact hagrY x₀ s₀ r₀ c₀ b₀ hv,
                 fun x₀ => by rw [assignSet_ne ρ (embX_ne_embY x₀ x s' r c)]; exact hagrX x₀⟩
              cases nd with
              | emptyClause F =>
                  exfalso; dsimp only [FCNode.formula] at hform
                  have hnil : [] ∈ F := of_decide_eq_true hloc; rw [hform] at hnil
                  obtain ⟨c₀, hc₀M, _, hfilt⟩ := mem_residualUnderPartial_iff.mp hnil
                  have hfal : Clause.falsifiedBy ρ c₀ = true := (Clause.falsifiedBy_iff ρ c₀).mpr fun l hl => by
                    have hfn := List.filter_eq_nil_iff.mp hfilt.symm l hl; dsimp only [Lit.falsifiedBy] at hfn
                    cases hv : ρ l.var == some (!l.sign)
                    · rw [hv] at hfn; exact False.elim (hfn rfl)
                    · exact beq_iff_eq.mp hv
                  have hnf := hnoFal c₀ hc₀M; rw [hfal] at hnf; cases hnf
              | unitProp F l child =>
                  dsimp only [FCNode.formula] at hform
                  simp only [fcNodeValid, Bool.and_eq_true, decide_eq_true_eq] at hloc
                  obtain ⟨hunit, hch⟩ := hloc
                  rcases hgetC : prevF[child]? with _ | F'
                  · rw [hgetC] at hch; cases hch
                  · have hltC : child < u := by
                      have h1 := (List.getElem?_eq_some_iff.mp hgetC).1
                      dsimp only [prevF] at h1; rw [List.length_map, List.length_take] at h1; omega
                    rw [hform] at hunit; obtain ⟨c₀, hc₀M, hns0, hfilt⟩ := mem_residualUnderPartial_iff.mp hunit
                    have hlInC0 : l ∈ c₀ := (List.mem_filter.mp (by rw [← hfilt]; exact List.mem_cons_self)).1
                    have hotherFal : ∀ l' ∈ c₀, l' ≠ l → ρ l'.var = some (!l'.sign) := fun l' hl' hne => by
                      cases hf : l'.falsifiedBy ρ
                      · exact False.elim (hne (List.mem_singleton.mp
                          (by rw [hfilt]; exact List.mem_filter.mpr ⟨hl', by rw [hf]; rfl⟩)))
                      · exact beq_iff_eq.mp hf
                    have hrhoL : ρ l.var = none := by
                      have hnf := (List.mem_filter.mp (show l ∈ c₀.filter (fun x => !(x.falsifiedBy ρ)) by
                        rw [← hfilt]; exact List.mem_cons_self)).2
                      dsimp only [Lit.falsifiedBy] at hnf
                      cases hv : ρ l.var with
                      | none => rfl
                      | some b =>
                          cases hb : b == l.sign
                          · have hne : b = !l.sign := by revert hb; cases b <;> cases l.sign <;> decide
                            rw [hv, hne] at hnf; simp at hnf
                          · exact False.elim (hns0 l hlInC0 (by rw [hv, beq_iff_eq.mp hb]))
                    have hbadY : ∀ (x' : Fin (2 * Tri h)) (s₀ : Bool), c₀ ∈ permBlockClauses h x' s₀ →
                        (∀ r₀ c₀v, (⟨embY h x' s₀ r₀ c₀v, true⟩ : Lit (compVars h)) = l →
                          aY (embY h x' s₀ r₀ c₀v) = true → False) → False :=
                      fun x' s₀ hs₀ hEqBad => by
                        obtain ⟨r₀, c₀v, hmemL, haYT⟩ := haYSat x' s₀ c₀ hs₀
                        by_cases heqL : (⟨embY h x' s₀ r₀ c₀v, true⟩ : Lit (compVars h)) = l
                        · exact hEqBad r₀ c₀v heqL haYT
                        · have hbY := hagrY x' s₀ r₀ c₀v false (hotherFal _ hmemL heqL); rw [haYT] at hbY; cases hbY
                    rcases hvarSplit l.var with ⟨x, hxEq⟩ | ⟨x, s', r, c, hyEq⟩
                    · have hnoneX : s.assign x = none := by rw [← hagrX x, ← hxEq, hrhoL]
                      obtain ⟨b, s', hs'A, hinv'⟩ := dagPeb_step hinv hltLF x hnoneX
                      have hbs : b = l.sign := by
                        by_contra hneB
                        have hbOpp : b = !l.sign := by revert hneB; cases b <;> cases l.sign <;> decide
                        rcases List.mem_append.mp hc₀M with hlin | hblk
                        · obtain ⟨cx, hcx, rfl⟩ := List.mem_map.mp hlin
                          have hfalX : Clause.falsifiedBy s'.assign cx = true :=
                            (Clause.falsifiedBy_iff s'.assign cx).mpr fun lx hlx => by
                              rw [hs'A]; by_cases hll : liftLitX h lx = l
                              · have hx1 : lx.var = x := embX_inj (by rw [← hxEq, ← hll]; rfl)
                                have hs1 : lx.sign = l.sign := congrArg Lit.sign hll
                                rw [hx1, assignSet_self, hbOpp, hs1]
                              · have h1 := hotherFal (liftLitX h lx) (List.mem_map.mpr ⟨lx, hlx, rfl⟩) hll
                                dsimp only [liftLitX] at h1
                                have hnv : lx.var ≠ x := fun hv => by rw [hv, ← hxEq, hrhoL] at h1; cases h1
                                rw [assignSet_ne _ hnv, ← hagrX lx.var]; exact h1
                          have hnf := dagPeb_no_falsified hinv' cx hcx; rw [hfalX] at hnf; cases hnf
                        · obtain ⟨x', _, hxC⟩ := List.mem_flatMap.mp hblk
                          have hnoEq : ∀ s₀ r₀ c₀v, (⟨embY h x' s₀ r₀ c₀v, true⟩ : Lit (compVars h)) = l →
                              aY (embY h x' s₀ r₀ c₀v) = true → False := fun s₀ r₀ c₀v he _ =>
                            embX_ne_embY x x' s₀ r₀ c₀v (hxEq.symm.trans (congrArg Lit.var he).symm)
                          rcases List.mem_append.mp hxC with h0 | h1
                          · exact hbadY x' false h0 (hnoEq false)
                          · exact hbadY x' true h1 (hnoEq true)
                      subst hbs; obtain ⟨hagrY', hagrX'⟩ := hstep_x x l.sign s' hs'A
                      refine ih child hltC (Nat.lt_trans hltC huLt) (assignSet ρ l.var l.sign) s'
                        (.stepUnit hw hget (Or.inl hrhoL))
                        (by rw [hxEq]; exact hagrY') (by rw [hxEq]; exact hagrX') hinv'
                    · have hlSign : l.sign = aY l.var := by
                        by_contra hneS
                        have hopp : aY (embY h x s' r c) = !l.sign := by
                          rw [← hyEq]; revert hneS; cases l.sign <;> cases aY l.var <;> decide
                        rcases List.mem_append.mp hc₀M with hlin | hblk
                        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hlin; obtain ⟨lx, _, heq⟩ := List.mem_map.mp hlInC0
                          exact embX_ne_embY lx.var x s' r c (by rw [← hyEq, ← heq]; rfl)
                        · obtain ⟨x', _, hxC⟩ := List.mem_flatMap.mp hblk
                          have hnoEq : ∀ s₀ r₀ c₀v, (⟨embY h x' s₀ r₀ c₀v, true⟩ : Lit (compVars h)) = l →
                              aY (embY h x' s₀ r₀ c₀v) = true → False := fun s₀ r₀ c₀v he haYT => by
                            have hvE : embY h x' s₀ r₀ c₀v = embY h x s' r c := (congrArg Lit.var he).trans hyEq
                            have hsE : l.sign = true := (congrArg Lit.sign he).symm
                            rw [← hvE, haYT, hsE] at hopp; cases hopp
                          rcases List.mem_append.mp hxC with h0 | h1
                          · exact hbadY x' false h0 (hnoEq false)
                          · exact hbadY x' true h1 (hnoEq true)
                      obtain ⟨_, hagrY', hagrX'⟩ := hstep_y x s' r c
                      refine ih child hltC (Nat.lt_trans hltC huLt) (assignSet ρ l.var l.sign) s
                        (.stepUnit hw hget (Or.inl hrhoL))
                        (by rw [hlSign, hyEq]; exact hagrY') (by rw [hlSign, hyEq]; exact hagrX') hinv
              | branch F v iF iT =>
                  dsimp only [fcNodeValid] at hloc
                  rcases hgetF : prevF[iF]? with _ | FF
                  · rw [hgetF] at hloc; cases hloc
                  · rcases hgetT : prevF[iT]? with _ | FT
                    · rw [hgetF, hgetT] at hloc; cases hloc
                    · have hltF : iF < u := by
                        have h1 := (List.getElem?_eq_some_iff.mp hgetF).1
                        dsimp only [prevF] at h1; rw [List.length_map, List.length_take] at h1; omega
                      have hltT : iT < u := by
                        have h1 := (List.getElem?_eq_some_iff.mp hgetT).1
                        dsimp only [prevF] at h1; rw [List.length_map, List.length_take] at h1; omega
                      rcases hvarSplit v with ⟨x, rfl⟩ | ⟨x, s', r, c, rfl⟩
                      · cases hrx : s.assign x with
                        | some b =>
                            have hltN : (if b then iT else iF) < u := by cases b <;> simp [hltF, hltT]
                            obtain ⟨hagrY', hagrX'⟩ := hstep_x x b s (funext fun x₀ => by
                              by_cases hxx : x₀ = x
                              · subst hxx; rw [assignSet_self, hrx]
                              · rw [assignSet_ne _ hxx])
                            exact ih _ hltN (Nat.lt_trans hltN huLt) _ s
                              (.stepBranch b hw hget (Or.inr (by rw [hagrX x, hrx]))) hagrY' hagrX' hinv
                        | none =>
                            obtain ⟨b, s', hs'A, hinv'⟩ := dagPeb_step hinv hltLF x hrx
                            have hltN : (if b then iT else iF) < u := by cases b <;> simp [hltF, hltT]
                            obtain ⟨hagrY', hagrX'⟩ := hstep_x x b s' hs'A
                            exact ih _ hltN (Nat.lt_trans hltN huLt) _ s'
                              (.stepBranch b hw hget (Or.inl (by rw [hagrX x, hrx]))) hagrY' hagrX' hinv'
                      · obtain ⟨hagrB, hagrY', hagrX'⟩ := hstep_y x s' r c; let b := aY (embY h x s' r c)
                        have hltN : (if b then iT else iF) < u := by cases b <;> simp [hltF, hltT]
                        exact ih _ hltN (Nat.lt_trans hltN huLt) _ s (.stepBranch b hw hget hagrB) hagrY' hagrX' hinv
      exact hgo (P.nodes.length - 1) (by have h1 : 1 ≤ P.nodes.length := P.one_le_size; omega)
        (emptyAssign _) s0 .root (fun _ _ _ _ _ h0 => by cases h0) (fun _ => rfl) hinv0
    let U := PNP.TreeCPDensityCore.allXDom (Tri h) 2
    have hUlen : U.length = 2 ^ Tri h := PNP.TreeCPDensityCore.allXDom_length (Tri h) 2
    have hUnd : U.Nodup := PNP.TreeCPDensityCore.allXDom_nodup (Tri h) 2
    let hitsNode : Nat → PNP.TreeCPDensityCore.XDom (Tri h) 2 → Bool := fun u f =>
      match P.nodes[u]? with
      | none => false
      | some nd =>
          let lf := lowerFrontier h (trueVerts h (decodeRhoX h nd.formula))
          decide (h - 1 ≤ PNP.TreeCPDensityCore.bsetCard lf) &&
          (List.finRange (Tri h)).all fun v => !(lf v) || decide (f v = vertBitOf h (decodeRhoX h nd.formula) v)
    have hcov : ∀ f ∈ U, ∃ u ∈ List.range P.nodes.length, hitsNode u f = true := fun f _ => by
      obtain ⟨u, huLt, nd, hget, hcard, hmatch⟩ := hwalk_hits f
      refine ⟨u, List.mem_range.mpr huLt, ?_⟩
      dsimp only [hitsNode]; rw [hget]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
      exact ⟨hcard, fun v _ => by
        cases hlf : lowerFrontier h (trueVerts h (decodeRhoX h nd.formula)) v
        · exact Or.inl rfl
        · exact Or.inr (hmatch v hlf)⟩
    have hperNode : ∀ u ∈ List.range P.nodes.length, (U.filter (hitsNode u)).length ≤ 2 ^ (Tri h - (h - 1)) := by
      intro u _; rcases hget : P.nodes[u]? with _ | nd
      · rw [List.filter_eq_nil_iff.mpr fun f _ => by simp [hitsNode, hget]]; simp
      · let lf := lowerFrontier h (trueVerts h (decodeRhoX h nd.formula))
        let I := (List.finRange (Tri h)).filter lf
        by_cases hcard : h - 1 ≤ I.length
        · have hfix : ∀ f ∈ U.filter (hitsNode u), ∀ v ∈ I, f v = vertBitOf h (decodeRhoX h nd.formula) v := by
            intro f hf v hv; have hhit := (List.mem_filter.mp hf).2
            dsimp only [hitsNode] at hhit; rw [hget] at hhit
            simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
              Bool.not_eq_true', decide_eq_true_eq] at hhit
            have hlv : lowerFrontier h (trueVerts h (decodeRhoX h nd.formula)) v = true := (List.mem_filter.mp hv).2
            rcases hhit.2 v (List.mem_finRange v) with hfl | heq
            · rw [hlv] at hfl; cases hfl
            · exact heq
          exact Nat.le_trans (PNP.TreeCPDensityCore.card_xFixed_le (U.filter (hitsNode u)) I
            (vertBitOf h (decodeRhoX h nd.formula)) (hUnd.filter _) ((List.nodup_finRange _).filter _) hfix)
            (Nat.pow_le_pow_right (by decide) (by omega))
        · rw [List.filter_eq_nil_iff.mpr fun f _ hh => by
            dsimp only [hitsNode] at hh; rw [hget] at hh
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hh; exact hcard hh.1]; simp
    have hsum_cov : ∀ (ls : List Nat) (A : List (PNP.TreeCPDensityCore.XDom (Tri h) 2)),
        (∀ f ∈ A, ∃ u ∈ ls, hitsNode u f = true) →
        A.length ≤ PNP.TreeCPDensityCore.natSum ls (fun u => (A.filter (hitsNode u)).length) := by
      intro ls; induction ls with
      | nil =>
          intro A hcov0; cases A with
          | nil => simp [PNP.TreeCPDensityCore.natSum]
          | cons f _ => obtain ⟨_, hm, _⟩ := hcov0 f List.mem_cons_self; cases hm
      | cons u us ih =>
          intro A hcov0; let Arest := A.filter (fun f => !(hitsNode u f))
          have hrec := ih Arest fun f hf => by
            obtain ⟨hfA, hnf⟩ := List.mem_filter.mp hf; obtain ⟨u', hu', hhit⟩ := hcov0 f hfA
            rcases List.mem_cons.mp hu' with rfl | hu''
            · rw [hhit] at hnf; cases hnf
            · exact ⟨u', hu'', hhit⟩
          have hmono : PNP.TreeCPDensityCore.natSum us (fun x => (Arest.filter (hitsNode x)).length) ≤
              PNP.TreeCPDensityCore.natSum us (fun x => (A.filter (hitsNode x)).length) :=
            PNP.TreeCPDensityCore.natSum_le_natSum fun x _ => by
              have hfilt_le : ∀ {α : Type} (l : List α) (P Q : α → Bool),
                  ((l.filter P).filter Q).length ≤ (l.filter Q).length := by
                intro α l P Q; rw [List.filter_filter]; induction l with
                | nil => simp
                | cons a as iha =>
                    simp only [List.filter_cons]
                    cases hQ : Q a <;> cases hP : P a <;>
                      simp only [Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                        List.length_cons] <;> omega
              exact hfilt_le A _ _
          have hsplit := length_filter_not A (hitsNode u)
          dsimp only [PNP.TreeCPDensityCore.natSum, Arest] at hrec hmono ⊢; simp only [List.foldr_cons]; omega
    have htot : 2 ^ Tri h ≤ P.nodes.length * 2 ^ (Tri h - (h - 1)) := by
      rw [← hUlen]
      calc U.length
          ≤ PNP.TreeCPDensityCore.natSum (List.range P.nodes.length) (fun u => (U.filter (hitsNode u)).length) :=
            hsum_cov _ U hcov
        _ ≤ PNP.TreeCPDensityCore.natSum (List.range P.nodes.length) (fun _ => 2 ^ (Tri h - (h - 1))) :=
            PNP.TreeCPDensityCore.natSum_le_natSum hperNode
        _ = (List.range P.nodes.length).length * 2 ^ (Tri h - (h - 1)) := PNP.TreeCPDensityCore.natSum_const _ _
        _ = P.nodes.length * 2 ^ (Tri h - (h - 1)) := by rw [List.length_range]
    have htriGe : h - 1 ≤ Tri h := by
      have : h ≤ Tri h := by
        induction h with | zero => omega | succ k ihk => rw [Tri, PNP.TreeCPDensityCore.tri_succ]; omega
      omega
    rw [show 2 ^ Tri h = 2 ^ (h - 1) * 2 ^ (Tri h - (h - 1)) by rw [← Nat.pow_add, Nat.add_sub_cancel' htriGe]] at htot
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.le_of_mul_le_mul_right htot (Nat.pow_pos (by decide)))

/-- **`FormulaCache` Cannot `p`-Simulate `CompCache` (`¬ PSimulates formulaCacheSystem compCacheSystem`):**
witnessed by `compSepCNF (2 * m)` (`O(m^2)` `CompCacheProof` vs. `2 ^ m` `FormulaCacheProof`
lower bound and `O(m^5)` CNF size). -/
theorem formulaCache_not_p_simulates_compCache :
    ¬ PSimulates formulaCacheSystem compCacheSystem := by
  rintro ⟨c, k, hsim⟩
  obtain ⟨m, hm2, hdom⟩ := exp_dominates_poly (5 * k) (c * 4096 ^ k + 1)
  let h := 2 * m; have hh1 : 1 ≤ h := by omega
  obtain ⟨Pcc, hPcc⟩ := compSepCNF_poly_compCache_refutation h hh1
  obtain ⟨Pfc, hPfc⟩ := hsim Pcc
  have hlb : 2 ^ m ≤ Pfc.size := compSepCNF_exp_formulaCache_lb hm2 Pfc
  have hcnf : cnfSize (compSepCNF h hh1) ≤ 64 * (h + 2) ^ 5 := cnfSize_compSepCNF_le h hh1
  have htri : Tri h ≤ (h + 1) * (h + 1) := tri_le_sq h
  have hvars : compVars h ≤ 8 * (h + 2) ^ 4 := by
    dsimp only [compVars]
    have h1 : Tri h ≤ (h + 2) ^ 2 := by nlinarith
    have h2 : Tri h * (h * h) ≤ (h + 2) ^ 4 := by nlinarith
    have h3 : (h + 2) ^ 2 ≤ (h + 2) ^ 4 := by nlinarith
    nlinarith
  have hbase : Pcc.size + cnfSize (compSepCNF h hh1) + compVars h + 2 ≤ 4096 * (m + 2) ^ 5 := by
    have h2 : (h + 2) ^ 5 ≤ 32 * (m + 2) ^ 5 := by
      calc (h + 2) ^ 5 ≤ (2 * (m + 2)) ^ 5 := Nat.pow_le_pow_left (by omega) 5
        _ = 32 * (m + 2) ^ 5 := by ring
    have hsq5 : (h + 1) ^ 2 ≤ (h + 2) ^ 5 := by nlinarith [Nat.one_le_pow 3 (h + 2) (by omega)]
    have h45 : (h + 2) ^ 4 ≤ (h + 2) ^ 5 := by nlinarith [Nat.one_le_pow 4 (h + 2) (by omega)]
    have hm1 : 1 ≤ (m + 2) ^ 5 := Nat.one_le_pow 5 (m + 2) (by omega)
    omega
  have hpow : (Pcc.size + cnfSize (compSepCNF h hh1) + compVars h + 2) ^ k ≤
      4096 ^ k * (m + 2) ^ (5 * k) :=
    calc _ ≤ (4096 * (m + 2) ^ 5) ^ k := Nat.pow_le_pow_left hbase k
      _ = 4096 ^ k * (m + 2) ^ (5 * k) := by rw [Nat.mul_pow, ← Nat.pow_mul]
  have hup : Pfc.size ≤ c * 4096 ^ k * (m + 2) ^ (5 * k) := by
    have h1 := Nat.le_trans hPfc (Nat.mul_le_mul_left c hpow); rwa [← Nat.mul_assoc] at h1
  have hlt : c * 4096 ^ k * (m + 2) ^ (5 * k) < 2 ^ m :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hdom
  omega

/-- **Strict Separation `FormulaCache ⊊_p CompCache`:**
Component Caching strictly `p`-dominates Pure Syntactic Formula Caching. -/
theorem formulaCache_strictly_below_compCache :
    PSimulates compCacheSystem formulaCacheSystem ∧
    ¬ PSimulates formulaCacheSystem compCacheSystem :=
  ⟨compCache_p_simulates_formulaCache, formulaCache_not_p_simulates_compCache⟩

/-! ## Section 3: Flexible-Order `FBDD` / `FormulaCache` vs. Fixed-Order `OrderedRes` -/

/-- **Strict Separation `OrderedRes ⊊_p FBDD`:**
Read-Once Branching Program Refutations (`FBDDRefutation`) strictly `p`-dominate Ordered
Resolution (`orderedResSystem`), witnessed by `orderedSepCNF D` (polynomial `TreeRes` / `FBDD`
refutations vs. `2 ^ (sepM D / 2)` all-order `OrderedRes` lower bound). -/
theorem orderedRes_strictly_below_fbdd :
    PSimulates fbddSystem orderedResSystem ∧
    ¬ PSimulates orderedResSystem fbddSystem := by
  refine ⟨fbdd_p_simulates_orderedRes, fun h => ?_⟩
  exact orderedRes_not_p_simulates_treeRes
    (PSimulates.trans h (PSimulates.trans fbdd_p_simulates_activeCache activeCache_p_simulates_treeRes))

/-- **`OrderedRes` Cannot `p`-Simulate `FormulaCache` (`¬ PSimulates orderedResSystem formulaCacheSystem`):**
witnessed by `orderedSepCNF D` via `TreeRes ≤_p FormulaCache`. -/
theorem orderedRes_not_p_simulates_formulaCache :
    ¬ PSimulates orderedResSystem formulaCacheSystem := fun h =>
  orderedRes_not_p_simulates_treeRes (PSimulates.trans h formulaCache_p_simulates_treeRes)

/-- **`OrderedRes` Cannot `p`-Simulate `CompCache` (`¬ PSimulates orderedResSystem compCacheSystem`):**
witnessed by `orderedSepCNF D` via `TreeRes ≤_p FormulaCache ≤_p CompCache`. -/
theorem orderedRes_not_p_simulates_compCache :
    ¬ PSimulates orderedResSystem compCacheSystem := fun h =>
  orderedRes_not_p_simulates_formulaCache (PSimulates.trans h compCache_p_simulates_formulaCache)

/-- **Strict Separation `OrderedRes ⊊_p FullCache`:**
Subsumption-Aware Formula Caching (`FullCacheProof`) strictly `p`-dominates Ordered Resolution. -/
theorem orderedRes_strictly_below_fullCache :
    PSimulates fullCacheSystem orderedResSystem ∧
    ¬ PSimulates orderedResSystem fullCacheSystem := by
  refine ⟨PSimulates.trans fullCache_p_simulates_fbdd fbdd_p_simulates_orderedRes, fun h => ?_⟩
  exact orderedRes_strictly_below_fbdd.2 (PSimulates.trans h fullCache_p_simulates_fbdd)

/-- **Unified Caching Hierarchy Separations Capstone:**
collects all strict `p`-simulation separations proved in this module:
`TreeRes ≡_p DPLL_no_cache ⊊_p FormulaCache ⊊_p CompCache`, `OrderedRes ⊊_p FBDD ≡_p FullCache`,
and `TreeRes ⊊_p FullCache`. -/
theorem bips_caching_hierarchy_separations_summary :
    (PSimulates formulaCacheSystem treeResSystem ∧ ¬ PSimulates treeResSystem formulaCacheSystem) ∧
    (PSimulates formulaCacheSystem dpllNoCacheSystem ∧ ¬ PSimulates dpllNoCacheSystem formulaCacheSystem) ∧
    (PSimulates compCacheSystem formulaCacheSystem ∧ ¬ PSimulates formulaCacheSystem compCacheSystem) ∧
    (PSimulates fbddSystem orderedResSystem ∧ ¬ PSimulates orderedResSystem fbddSystem) ∧
    (PSimulates fullCacheSystem orderedResSystem ∧ ¬ PSimulates orderedResSystem fullCacheSystem) ∧
    (PSimulates fullCacheSystem treeResSystem ∧ ¬ PSimulates treeResSystem fullCacheSystem) ∧
    ¬ PSimulates orderedResSystem formulaCacheSystem ∧
    ¬ PSimulates orderedResSystem compCacheSystem :=
  ⟨treeRes_strictly_below_formulaCache,
   dpllNoCache_strictly_below_formulaCache,
   formulaCache_strictly_below_compCache,
   orderedRes_strictly_below_fbdd,
   orderedRes_strictly_below_fullCache,
   treeRes_strictly_below_fullCache,
   orderedRes_not_p_simulates_formulaCache,
   orderedRes_not_p_simulates_compCache⟩

end PNP.BIPSFormulaCachingSeparations
