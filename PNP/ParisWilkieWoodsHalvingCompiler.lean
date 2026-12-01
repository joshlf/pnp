/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 or MIT license; see LICENSE for details.
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import PNP.ParisWilkieWoodsHalvingCore

/-!
# Paris–Wilkie–Woods / Maciel–Pitassi–Woods Halving Compiler & Quasi-Polynomial `WPHP`

This module completes the Maciel–Pitassi–Woods (`JCSS` 2002) / Paris–Wilkie–Woods compilation of
weak pigeonhole principles into polylogarithmic-width `Res(⌈log₂ n⌉ + 2)` and constant-depth
`AC⁰`-Frege:

## External Prior-Art Attribution

- External open-source formalizations such as `cslib-community/cslib-frontier`
  (`CslibFrontier/Logics/Propositional/Pigeonhole/Variants.lean`,
  `CslibFrontier/Logics/Propositional/Algebraic/FunctionalPigeonhole.lean`) and
  `open-goat/pequalnp-proofs` (`ProofComplexity/Helpers/WeakPhpBase.lean`,
  `ProofComplexity/Helpers/SmallPhpLin.lean`) formalize PHP variants, basic weak-PHP base clauses,
  and small linear/semantic PHP bounds in Lean 4 / Mathlib.
- All proof-complexity compilers in this module—specifically the recursive `Res(⌈log₂ n⌉ + 2)`
  halving theorem `pww_wphpSq_resLog` on `wphpSurplusCNF (n * n) n` and its depth-`1` compilation
  `pww_wphpSq_depth1`, the general index-aligned `AC0FregeDerivation` substitution compiler
  `substAC0Derivation`, and the resulting depth-`4` quasi-polynomial `2^{O((log n)²)}`
  refutation `pww_wphp2n_quasipoly_ac0Frege` of `wphpSurplusCNF (2 * n) n`—are new formalizations
  built on `PNP.ParisWilkieWoodsHalvingCore`, `PNP.WeakPigeonholeCompositionCore`, and
  `PNP.ResKCoreAndHierarchy`.

## Main Components

1. **Section 1 (Paris–Wilkie–Woods Recursive Halving Compiler — Stage B):**
   - `solveHalving` recursively halves the hole range `[m]` while lifting `h` along `pairSq`
     and eliminating the `m = 1` base via `resK_cut_m1_loop`.
   - `pww_wphpSq_resLog` and `pww_wphpSq_depth1` produce quasi-polynomial `2^{O((log n)²)}`
     refutations of `wphpSurplusCNF (n * n) n` in `Res(⌈log₂ n⌉ + 2)` and depth-`1` `AC⁰`-Frege.

2. **Section 2 (`AC⁰`-Frege Substitution Compiler & Quasi-Polynomial `WPHP_{2n,n}` — Stage C):**
   - `substAC0Step` and `substAC0Derivation` substitute variables by bounded-depth formulas
     using any pre-derivation of the substituted axioms.
   - `pww_wphp2n_quasipoly_ac0Frege` combines `pww_wphpSq_depth1` with `ac0_iterDouble_subst_hyps`
     to produce depth-`4`, quasi-polynomial `2^{O((log n)²)}` `AC⁰`-Frege refutations of
     `wphpSurplusCNF (2 * n) n`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ParisWilkieWoodsHalvingCompiler

open PNP.PigeonholeTreeResolution
open PNP.FiniteSearch
open PNP.AC02FregeWRPBarrier
open PNP.ParisWilkieAC0FregeIndependence
open PNP.SipserDepthTautologies
open PNP.ResKCoreAndHierarchy
open PNP.AC0FregeDepthHierarchyAtlas
open PNP.BussFregePHP (cnfSize)
open PNP.WeakPigeonholeComposition
open PNP.ParisWilkieWoodsHalvingCore
open PNP.BussPudlakLiarGame (ceilLog2 le_two_pow_ceilLog2 two_pow_ceilLog2_le ceilLog2_mono)

/-! ## Section 1: Paris–Wilkie–Woods Recursive Halving in `Res(⌈log₂ n⌉ + 2)` (Stage B) -/

/-- Restrict a relation `h : Fin n → Fin m → PosDNF N` to the left prefix `Fin mid` (`mid ≤ m`). -/
def halvingSplitLeft {N n m : Nat} (h : Fin n → Fin m → PosDNF N) (mid : Nat)
    (hmid : mid ≤ m) : Fin n → Fin mid → PosDNF N :=
  fun y j => h y ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmid⟩

/-- Compose `basePosDNFRel (n * n) n` at paired pigeons `pairSq n x y` with `h`. -/
def halvingLiftH {n m : Nat} (x : Fin n)
    (h : Fin n → Fin m → PosDNF (n * n * n)) : Fin n → Fin m → PosDNF (n * n * n) :=
  fun y j => (List.finRange n).flatMap fun v => (h v j).map (wphpVar (n * n) n (pairSq n x y) v :: ·)

/-- Collapse the right-half hole range `[mid .. m)` across `y : Fin n` for each fixed `x : Fin n`. -/
def halvingRightCollapse {n m : Nat} (h : Fin n → Fin m → PosDNF (n * n * n))
    (mid m₂ : Nat) (hm : ∀ j : Fin m₂, mid + j.val < m) : Fin n → Fin m₂ → PosDNF (n * n * n) :=
  fun x j => (List.finRange n).flatMap fun y => halvingLiftH x h y ⟨mid + j.val, hm j⟩

/-- `halvingLiftH` preserves width `W + 1`. -/
theorem halvingLiftH_width_le {n m W : Nat} (x : Fin n)
    {h : Fin n → Fin m → PosDNF (n * n * n)} (hw : ∀ v j, ∀ s ∈ h v j, s.length ≤ W)
    (y : Fin n) (j : Fin m) : ∀ s ∈ halvingLiftH x h y j, s.length ≤ W + 1 := by
  intro s hs
  obtain ⟨v, _, hsm⟩ := List.mem_flatMap.mp hs
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hsm
  have := hw v j t ht
  dsimp only [List.length_cons]
  omega

/-- `halvingLiftH` has list length at most `n * L`. -/
theorem halvingLiftH_length_le {n m L : Nat} (x : Fin n)
    {h : Fin n → Fin m → PosDNF (n * n * n)} (hL : ∀ v j, (h v j).length ≤ L)
    (y : Fin n) (j : Fin m) : (halvingLiftH x h y j).length ≤ n * L := by
  dsimp only [halvingLiftH]
  refine Nat.le_trans (wphp_flatMap_length_le_of (List.finRange n) _ L fun v _ => ?_) ?_
  · rw [List.length_map]; exact hL v j
  · rw [List.length_finRange]

/-- `halvingLiftH` preserves `HasConflictWitness`. -/
theorem halvingLiftH_hcw {n m : Nat} (x : Fin n)
    {h : Fin n → Fin m → PosDNF (n * n * n)} (hcw : HasConflictWitness h) :
    HasConflictWitness (halvingLiftH x h) := by
  intro y₁ y₂ hy j s₁ hs₁ s₂ hs₂
  obtain ⟨v₁, _, hm1⟩ := List.mem_flatMap.mp hs₁
  obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.mp hm1
  obtain ⟨v₂, _, hm2⟩ := List.mem_flatMap.mp hs₂
  obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.mp hm2
  by_cases hv : v₁ = v₂
  · subst hv
    have hpne : pairSq n x y₁ ≠ pairSq n x y₂ := fun heq => hy (pairSq_inj heq).2
    exact ⟨pairSq n x y₁, pairSq n x y₂, v₁, hpne, List.mem_cons_self, List.mem_cons_self⟩
  · obtain ⟨p₁, p₂, q, hpne, hp1, hp2⟩ := hcw hv j t₁ ht₁ t₂ ht₂
    exact ⟨p₁, p₂, q, hpne, List.mem_cons_of_mem _ hp1, List.mem_cons_of_mem _ hp2⟩

/-- `halvingSplitLeft` preserves width, length, and `HasConflictWitness`. -/
theorem halvingSplitLeft_hcw {n m : Nat} {h : Fin n → Fin m → PosDNF (n * n * n)}
    (hcw : HasConflictWitness h) (mid : Nat) (hmid : mid ≤ m) :
    HasConflictWitness (halvingSplitLeft h mid hmid) := by
  intro y₁ y₂ hy j s₁ hs₁ s₂ hs₂
  exact hcw hy ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmid⟩ s₁ hs₁ s₂ hs₂

/-- `halvingRightCollapse` has width at most `W + 1`, length at most `n * n * L`, and `HasConflictWitness`. -/
theorem halvingRightCollapse_width_le {n m W : Nat}
    {h : Fin n → Fin m → PosDNF (n * n * n)} (hw : ∀ v j, ∀ s ∈ h v j, s.length ≤ W)
    (mid m₂ : Nat) (hm : ∀ j : Fin m₂, mid + j.val < m) (x : Fin n) (j : Fin m₂) :
    ∀ s ∈ halvingRightCollapse h mid m₂ hm x j, s.length ≤ W + 1 := by
  intro s hs
  obtain ⟨y, _, hsy⟩ := List.mem_flatMap.mp hs
  exact halvingLiftH_width_le x hw y ⟨mid + j.val, hm j⟩ s hsy

/-- Length bound `≤ n * n * L` for `halvingRightCollapse`. -/
theorem halvingRightCollapse_length_le {n m L : Nat}
    {h : Fin n → Fin m → PosDNF (n * n * n)} (hL : ∀ v j, (h v j).length ≤ L)
    (mid m₂ : Nat) (hm : ∀ j : Fin m₂, mid + j.val < m) (x : Fin n) (j : Fin m₂) :
    (halvingRightCollapse h mid m₂ hm x j).length ≤ n * n * L := by
  dsimp only [halvingRightCollapse]
  refine Nat.le_trans (wphp_flatMap_length_le_of (List.finRange n) _ (n * L) fun y _ =>
    halvingLiftH_length_le x hL y _) ?_
  rw [List.length_finRange, Nat.mul_assoc]

/-- Conflict-witness preservation for `halvingRightCollapse`. -/
theorem halvingRightCollapse_hcw {n m : Nat}
    {h : Fin n → Fin m → PosDNF (n * n * n)} (hcw : HasConflictWitness h)
    (mid m₂ : Nat) (hm : ∀ j : Fin m₂, mid + j.val < m) :
    HasConflictWitness (halvingRightCollapse h mid m₂ hm) := by
  intro x₁ x₂ hx j s₁ hs₁ s₂ hs₂
  obtain ⟨y₁, _, hsy1⟩ := List.mem_flatMap.mp hs₁
  obtain ⟨y₂, _, hsy2⟩ := List.mem_flatMap.mp hs₂
  obtain ⟨v₁, _, hm1⟩ := List.mem_flatMap.mp hsy1
  obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.mp hm1
  obtain ⟨v₂, _, hm2⟩ := List.mem_flatMap.mp hsy2
  obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.mp hm2
  by_cases hv : v₁ = v₂
  · subst hv
    have hpne : pairSq n x₁ y₁ ≠ pairSq n x₂ y₂ := fun heq => hx (pairSq_inj heq).1
    exact ⟨pairSq n x₁ y₁, pairSq n x₂ y₂, v₁, hpne, List.mem_cons_self, List.mem_cons_self⟩
  · obtain ⟨p₁, p₂, q, hpne, hp1, hp2⟩ := hcw hv ⟨mid + j.val, hm j⟩ t₁ ht₁ t₂ ht₂
    exact ⟨p₁, p₂, q, hpne, List.mem_cons_of_mem _ hp1, List.mem_cons_of_mem _ hp2⟩

/-- Side-line symbol cap introduced at one halving split level. -/
def halvingSideCap (n m W L S : Nat) : Nat :=
  m * (n * n * L) * (W + 2) + 2 + S

/-- Per-pigeon composition + weakening symbol cost inside `halvingBuildXHyps`. -/
def halvingBuildYCost (n m W L S : Nat) : Nat :=
  (n + 1) * composeSideSym n m W L S + 2 * n + 1 + (2 * n + S + 4) +
    (halvingSideCap n m W L S + m * (n * n * L) * (W + 2) + 4)

/-- Base `m = 1` resolution elimination symbol envelope. -/
def halvingBaseM1Sym (W L S : Nat) : Nat :=
  L * ((L + 2) * ((L + L) * (W + 1) + 2 * W + S + 20)) + S + 4

/-- Structural step bound for `solveHalving` at tree depth `t`. -/
def halvingStepBound (n : Nat) : Nat → Nat → Nat → Nat
  | 0, _, L => L * (3 * L + 2) + 1
  | t + 1, m, L =>
      L * (3 * L + 2) +
      n * (n * (n * (m * L + 2) + 4) + halvingStepBound n t m (n * n * L)) +
      halvingStepBound n t m (n * n * L) + 1

/-- Structural symbol-size bound for `solveHalving` at tree depth `t`. -/
def halvingSymBound (n : Nat) : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, m, W, L, S => halvingBaseM1Sym W L S + m * (n * n * L) * (W + 2) + 4
  | t + 1, m, W, L, S =>
      let L' := n * n * L
      let W' := W + 1
      let S' := halvingSideCap n m W L S
      halvingBaseM1Sym W L S +
      n * (n * halvingBuildYCost n m W L S + halvingSymBound n t m W' L' S') +
      halvingSymBound n t m W' L' S + 16

private theorem halvingStepBound_mono {n t m₁ m₂ L₁ L₂ : Nat}
    (hm : m₁ ≤ m₂) (hL : L₁ ≤ L₂) :
    halvingStepBound n t m₁ L₁ ≤ halvingStepBound n t m₂ L₂ := by
  induction t generalizing m₁ m₂ L₁ L₂ with
  | zero =>
      dsimp only [halvingStepBound]
      have h3 := Nat.mul_le_mul_left 3 hL
      have h1 := Nat.mul_le_mul hL (by omega : 3 * L₁ + 2 ≤ 3 * L₂ + 2)
      omega
  | succ t ih =>
      dsimp only [halvingStepBound]
      have hbase : L₁ * (3 * L₁ + 2) ≤ L₂ * (3 * L₂ + 2) := Nat.mul_le_mul hL (by
        have := Nat.mul_le_mul_left 3 hL; omega)
      have hmL : m₁ * L₁ ≤ m₂ * L₂ := Nat.mul_le_mul hm hL
      have hsub : halvingStepBound n t m₁ (n * n * L₁) ≤ halvingStepBound n t m₂ (n * n * L₂) :=
        ih hm (Nat.mul_le_mul_left (n * n) hL)
      have hn1 : n * (m₁ * L₁ + 2) + 4 ≤ n * (m₂ * L₂ + 2) + 4 := by
        have := Nat.mul_le_mul_left n (by omega : m₁ * L₁ + 2 ≤ m₂ * L₂ + 2)
        omega
      have hn1' := Nat.mul_le_mul_left n hn1
      have hn2 : n * (n * (n * (m₁ * L₁ + 2) + 4) + halvingStepBound n t m₁ (n * n * L₁)) ≤
          n * (n * (n * (m₂ * L₂ + 2) + 4) + halvingStepBound n t m₂ (n * n * L₂)) :=
        Nat.mul_le_mul_left n (Nat.add_le_add hn1' hsub)
      exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hbase hn2) hsub) 1

private theorem halvingSymBound_mono {n t m₁ m₂ W L S₁ S₂ : Nat}
    (hm : m₁ ≤ m₂) (hS : S₁ ≤ S₂) :
    halvingSymBound n t m₁ W L S₁ ≤ halvingSymBound n t m₂ W L S₂ := by
  induction t generalizing m₁ m₂ W L S₁ S₂ with
  | zero =>
      dsimp only [halvingSymBound, halvingBaseM1Sym]
      have hm1 : m₁ * (n * n * L) * (W + 2) ≤ m₂ * (n * n * L) * (W + 2) :=
        Nat.mul_le_mul_right (W + 2) (Nat.mul_le_mul_right (n * n * L) hm)
      have hs1 : L * ((L + 2) * ((L + L) * (W + 1) + 2 * W + S₁ + 20)) + S₁ + 4 ≤
          L * ((L + 2) * ((L + L) * (W + 1) + 2 * W + S₂ + 20)) + S₂ + 4 := by
        have := Nat.mul_le_mul_left L (Nat.mul_le_mul_left (L + 2) (by omega :
          (L + L) * (W + 1) + 2 * W + S₁ + 20 ≤ (L + L) * (W + 1) + 2 * W + S₂ + 20))
        omega
      omega
  | succ t ih =>
      dsimp only [halvingSymBound]
      have hsc : halvingSideCap n m₁ W L S₁ ≤ halvingSideCap n m₂ W L S₂ := by
        dsimp only [halvingSideCap]
        have := Nat.mul_le_mul_right (W + 2) (Nat.mul_le_mul_right (n * n * L) hm)
        omega
      have hyc : halvingBuildYCost n m₁ W L S₁ ≤ halvingBuildYCost n m₂ W L S₂ := by
        dsimp only [halvingBuildYCost]
        have h1 : (m₁ * L + n * m₁ * L + n) * (W + 2) + 2 * S₁ + 16 ≤
            (m₂ * L + n * m₂ * L + n) * (W + 2) + 2 * S₂ + 16 := by
          have ha : m₁ * L ≤ m₂ * L := Nat.mul_le_mul_right L hm
          have hb : n * m₁ * L ≤ n * m₂ * L := Nat.mul_le_mul_right L (Nat.mul_le_mul_left n hm)
          have hc := Nat.mul_le_mul_right (W + 2) (by omega : m₁ * L + n * m₁ * L + n ≤ m₂ * L + n * m₂ * L + n)
          omega
        have hcs : composeSideSym n m₁ W L S₁ ≤ composeSideSym n m₂ W L S₂ := by
          dsimp only [composeSideSym]
          exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul (by
            have := Nat.mul_le_mul_right L hm; omega) h1)
        have hm2 : m₁ * (n * n * L) * (W + 2) ≤ m₂ * (n * n * L) * (W + 2) :=
          Nat.mul_le_mul_right (W + 2) (Nat.mul_le_mul_right (n * n * L) hm)
        have hnc := Nat.mul_le_mul_left (n + 1) hcs
        omega
      have hs0 : halvingBaseM1Sym W L S₁ ≤ halvingBaseM1Sym W L S₂ := by
        dsimp only [halvingBaseM1Sym]
        have := Nat.mul_le_mul_left L (Nat.mul_le_mul_left (L + 2) (by omega :
          (L + L) * (W + 1) + 2 * W + S₁ + 20 ≤ (L + L) * (W + 1) + 2 * W + S₂ + 20))
        omega
      have ih1 := ih hm hsc (W := W + 1) (L := n * n * L)
      have ih2 := ih hm hS (W := W + 1) (L := n * n * L)
      have hn := Nat.mul_le_mul_left n (Nat.add_le_add (Nat.mul_le_mul_left n hyc) ih1)
      omega

private theorem pww_isKDNF_append {N k : Nat} {F G : ResKDNF N}
    (hF : isKDNF k F = true) (hG : isKDNF k G = true) :
    isKDNF k (F ++ G) = true := by
  refine isKDNF_eq_true_iff.mpr fun t ht => ?_
  rcases List.mem_append.mp ht with h | h
  · exact isKDNF_eq_true_iff.mp hF t h
  · exact isKDNF_eq_true_iff.mp hG t h

private theorem pww_termSubBool_self {N : Nat} (t : ResKTerm N) :
    termSubBool t t = true :=
  (termSubBool_eq_true_iff (s := t) (t := t)).mpr fun _ h => h

/-- Composable `Res(k)` derivation extending `b` with an indexed family of derived lines `idxOut`. -/
structure ResKHypsExt {k n : Nat} {I : Type}
    (b : ResKBuilder k (wphpSurplusCNF (n * n) n))
    (P : ResKBuilder k (wphpSurplusCNF (n * n) n) → (I → Nat) → Prop)
    (maxLen maxSym : Nat) where
  -- Extended builder after pushing `ext`.
  builder : ResKBuilder k (wphpSurplusCNF (n * n) n)
  -- Newly appended `Res(k)` inference steps.
  ext : List (ResKStep (n * n * n))
  -- Index map naming each derived hypothesis line in `builder`.
  idxOut : I → Nat
  -- Trace extension invariant `builder.steps = b.steps ++ ext`.
  steps_eq : builder.steps = b.steps ++ ext
  -- Step count upper bound on `ext`.
  ext_len : ext.length ≤ maxLen
  -- Symbol size upper bound on `ext`.
  ext_sym : resKStepsSymbolSize ext ≤ maxSym
  -- Target property satisfied by `builder` and `idxOut`.
  prop : P builder idxOut

/-- Lift any previously derived line `b.derived[i]? = some G` across a `ResKHypsExt`. -/
theorem ResKHypsExt.liftIdx {k n : Nat} {I : Type}
    {b : ResKBuilder k (wphpSurplusCNF (n * n) n)}
    {P : ResKBuilder k (wphpSurplusCNF (n * n) n) → (I → Nat) → Prop}
    {maxLen maxSym i : Nat} {G : ResKDNF (n * n * n)}
    (r : ResKHypsExt b P maxLen maxSym) (h : b.derived[i]? = some G) :
    r.builder.derived[i]? = some G := by
  have hi : i < b.derived.length := by
    by_contra hge
    have := List.getElem?_eq_none (Nat.le_of_not_lt hge)
    rw [this] at h; cases h
  dsimp only [ResKBuilder.derived] at h ⊢
  rw [r.steps_eq, List.map_append, List.getElem?_append_left (by simpa [ResKBuilder.derived] using hi)]
  exact h

/-- Accumulator loop deriving left-split composed lines for each `y ∈ ys` at fixed `x : Fin n`. -/
def halvingBuildXHypsLoop {n m mid m₂ k W L S : Nat}
    (hk : 1 ≤ k) (hWk : W + 1 ≤ k) (hmid : mid ≤ m)
    (hm2 : ∀ j : Fin m₂, mid + j.val < m)
    (hsplit : ∀ j : Fin m, j.val < mid ∨ ∃ j₂ : Fin m₂, mid + j₂.val = j.val)
    (h : Fin n → Fin m → PosDNF (n * n * n))
    (hw : ∀ v j, ∀ s ∈ h v j, s.length ≤ W)
    (hL : ∀ v j, (h v j).length ≤ L)
    (side : ResKDNF (n * n * n)) (hside : isKDNF k side = true) (hS : dnfSize side ≤ S)
    (x : Fin n)
    (side' : ResKDNF (n * n * n))
    (hside'_def : side' = posDNFToResK ((List.finRange m₂).flatMap
      (halvingRightCollapse h mid m₂ hm2 x)) ++ side)
    (hside'_k : isKDNF k side' = true)
    (hS' : dnfSize side' ≤ halvingSideCap n m W L S) :
    ∀ (ys : List (Fin n)) (b : ResKBuilder k (wphpSurplusCNF (n * n) n))
      (idx_h : Fin n → Nat),
      (∀ v, b.derived[idx_h v]? = some (posDNFToResK ((List.finRange m).flatMap (h v)) ++ side)) →
      ∀ (idxMap : Fin n → Nat),
      (∀ y, y ∉ ys → b.derived[idxMap y]? = some (posDNFToResK ((List.finRange mid).flatMap
        (halvingSplitLeft (halvingLiftH x h) mid hmid y)) ++ side')) →
      ResKHypsExt b
        (fun b' idxOut =>
          (∀ v, b'.derived[idx_h v]? = some (posDNFToResK ((List.finRange m).flatMap (h v)) ++ side)) ∧
          (∀ y, b'.derived[idxOut y]? = some (posDNFToResK ((List.finRange mid).flatMap
            (halvingSplitLeft (halvingLiftH x h) mid hmid y)) ++ side')))
        (ys.length * (n * (m * L + 2) + 4)) (ys.length * halvingBuildYCost n m W L S)
  | [], b, _, hih, idxMap, hmap =>
      { builder := b
        ext := []
        idxOut := idxMap
        steps_eq := (List.append_nil _).symm
        ext_len := by simp
        ext_sym := Nat.zero_le _
        prop := ⟨hih, fun y => hmap y (fun hm => nomatch hm)⟩ }
  | y :: rest, b, idx_h, hih, idxMap, hmap =>
      let rC := composeBaseWithSide hk hWk (pairSq n x y) h hw hL side hside hS b idx_h hih
      let leftTarget := posDNFToResK ((List.finRange mid).flatMap
        (halvingSplitLeft (halvingLiftH x h) mid hmid y)) ++ side'
      have hleft_k : isKDNF k leftTarget = true := by
        refine pww_isKDNF_append (isKDNF_posDNFToResK _ fun s hs => ?_) hside'_k
        obtain ⟨j, _, hsj⟩ := List.mem_flatMap.mp hs
        have := halvingLiftH_width_le x hw y ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmid⟩ s hsj
        omega
      let stW : ResKStep (n * n * n) := .weaken rC.idx leftTarget
      have hsvW : stW.isValid k (wphpSurplusCNF (n * n) n) rC.builder.derived = true := by
        dsimp only [stW, ResKStep.isValid]
        rw [rC.derived_eq]
        rw [Bool.and_eq_true, List.all_eq_true]
        refine ⟨hleft_k, fun term hterm => ?_⟩
        rw [List.any_eq_true]
        refine ⟨term, ?_, pww_termSubBool_self term⟩
        rcases List.mem_append.mp hterm with hft | hsd
        · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hft
          obtain ⟨j, _, htj⟩ := List.mem_flatMap.mp ht
          rcases hsplit j with hlt | ⟨j₂, hj2⟩
          · refine List.mem_append_left side' (List.mem_map_of_mem ?_)
            refine List.mem_flatMap.mpr ⟨⟨j.val, hlt⟩, List.mem_finRange _, htj⟩
          · refine List.mem_append_right _ ?_
            rw [hside'_def]
            refine List.mem_append_left side (List.mem_map_of_mem ?_)
            refine List.mem_flatMap.mpr ⟨j₂, List.mem_finRange j₂,
              List.mem_flatMap.mpr ⟨y, List.mem_finRange y, ?_⟩⟩
            have heqj : (⟨mid + j₂.val, hm2 j₂⟩ : Fin m) = j := Fin.ext hj2
            rwa [heqj]
        · dsimp only [leftTarget]
          rw [hside'_def]
          exact List.mem_append_right _ (List.mem_append_right _ hsd)
      have hsymW : dnfSize stW.dnf ≤ halvingSideCap n m W L S + m * (n * n * L) * (W + 2) + 4 := by
        dsimp only [stW, ResKStep.dnf, leftTarget]
        have ha := pww_dnfSize_append_le
          (posDNFToResK ((List.finRange mid).flatMap
            (halvingSplitLeft (halvingLiftH x h) mid hmid y))) side'
        have hb := dnfSize_posDNFToResK_le (W := W + 1)
          ((List.finRange mid).flatMap (halvingSplitLeft (halvingLiftH x h) mid hmid y))
          fun s hs => by
            obtain ⟨j, _, hsj⟩ := List.mem_flatMap.mp hs
            exact halvingLiftH_width_le x hw y ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmid⟩ s hsj
        have hlen : ((List.finRange mid).flatMap
            (halvingSplitLeft (halvingLiftH x h) mid hmid y)).length ≤ mid * (n * L) := by
          refine Nat.le_trans (wphp_flatMap_length_le_of (List.finRange mid) _ (n * L) fun j _ =>
            halvingLiftH_length_le x hL y _) ?_
          rw [List.length_finRange]
        have hm_le : mid * (n * L) ≤ m * (n * n * L) := by
          by_cases hn0 : n = 0
          · subst hn0; simp
          · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
            have hnl : n * L ≤ n * n * L :=
              Nat.mul_le_mul_right L (Nat.le_mul_self n)
            exact Nat.mul_le_mul hmid hnl
        have hmul1 : ((List.finRange mid).flatMap
            (halvingSplitLeft (halvingLiftH x h) mid hmid y)).length * (W + 2) ≤
            mid * (n * L) * (W + 2) := Nat.mul_le_mul_right (W + 2) hlen
        have hmul2 := Nat.mul_le_mul_right (W + 2) hm_le
        have hWeq : W + 1 + 1 = W + 2 := by omega
        rw [hWeq] at hb
        omega
      let rW := rC.chain ((ResKExt.ofPush rC.builder stW hsvW).relax (Nat.le_refl 1) hsymW)
      let idxMap' : Fin n → Nat := fun z => if z = y then rW.idx else idxMap z
      have hmap' : ∀ z, z ∉ rest → rW.builder.derived[idxMap' z]? =
          some (posDNFToResK ((List.finRange mid).flatMap
            (halvingSplitLeft (halvingLiftH x h) mid hmid z)) ++ side') := by
        intro z hz
        dsimp only [idxMap']
        by_cases hzy : z = y
        · subst hzy; simp only [ite_true]; exact rW.derived_eq
        · simp only [hzy, ite_false]
          refine rW.liftIdx (hmap z fun hmem => ?_)
          rcases List.mem_cons.mp hmem with rfl | hrest
          · exact hzy rfl
          · exact hz hrest
      let recRes := halvingBuildXHypsLoop hk hWk hmid hm2 hsplit h hw hL side hside hS x side'
        hside'_def hside'_k hS' rest rW.builder idx_h (fun v => rW.liftIdx (hih v)) idxMap' hmap'
      { builder := recRes.builder
        ext := rW.ext ++ recRes.ext
        idxOut := recRes.idxOut
        steps_eq := by rw [recRes.steps_eq, rW.steps_eq, List.append_assoc]
        ext_len := by
          change (rW.ext ++ recRes.ext).length ≤ (rest.length + 1) * (n * (m * L + 2) + 4)
          calc (rW.ext ++ recRes.ext).length
              = rW.ext.length + recRes.ext.length := List.length_append
            _ ≤ (n * (m * L + 2) + 3 + 1) + rest.length * (n * (m * L + 2) + 4) :=
                Nat.add_le_add rW.ext_len recRes.ext_len
            _ = (rest.length + 1) * (n * (m * L + 2) + 4) := by ring
        ext_sym := by
          have h1 : resKStepsSymbolSize rW.ext ≤ halvingBuildYCost n m W L S := by
            have := rW.ext_sym
            dsimp only [halvingBuildYCost]
            omega
          change resKStepsSymbolSize (rW.ext ++ recRes.ext) ≤
              (rest.length + 1) * halvingBuildYCost n m W L S
          calc resKStepsSymbolSize (rW.ext ++ recRes.ext)
              = resKStepsSymbolSize rW.ext + resKStepsSymbolSize recRes.ext :=
                WeakPigeonholeComposition.resKStepsSymbolSize_append rW.ext recRes.ext
            _ ≤ halvingBuildYCost n m W L S + rest.length * halvingBuildYCost n m W L S :=
                Nat.add_le_add h1 recRes.ext_sym
            _ = (rest.length + 1) * halvingBuildYCost n m W L S := by ring
        prop := recRes.prop }

/-- Iterate through all `x ∈ xs`, deriving `side'_x` for each `x` via the left recursive solver. -/
def halvingXLoop {n m mid m₂ k W L S : Nat}
    (hk : 1 ≤ k) (hWk : W + 1 ≤ k) (hmid : mid ≤ m)
    (hm2 : ∀ j : Fin m₂, mid + j.val < m)
    (hsplit : ∀ j : Fin m, j.val < mid ∨ ∃ j₂ : Fin m₂, mid + j₂.val = j.val)
    (stepCap symCap : Nat)
    (solveLeft : ∀ (hL_fn : Fin n → Fin mid → PosDNF (n * n * n)),
      (∀ v j, ∀ s ∈ hL_fn v j, s.length ≤ W + 1) →
      (∀ v j, (hL_fn v j).length ≤ n * n * L) →
      HasConflictWitness hL_fn →
      ∀ (sideL : ResKDNF (n * n * n)), isKDNF k sideL = true →
        dnfSize sideL ≤ halvingSideCap n m W L S →
        ∀ (b : ResKBuilder k (wphpSurplusCNF (n * n) n)) (idxL : Fin n → Nat),
          (∀ v, b.derived[idxL v]? = some (posDNFToResK ((List.finRange mid).flatMap (hL_fn v)) ++ sideL)) →
          ResKExt b sideL stepCap symCap)
    (h : Fin n → Fin m → PosDNF (n * n * n))
    (hw : ∀ v j, ∀ s ∈ h v j, s.length ≤ W)
    (hL : ∀ v j, (h v j).length ≤ L)
    (hcw : HasConflictWitness h)
    (side : ResKDNF (n * n * n)) (hside : isKDNF k side = true) (hS : dnfSize side ≤ S) :
    ∀ (xs : List (Fin n)) (b : ResKBuilder k (wphpSurplusCNF (n * n) n))
      (idx_h : Fin n → Nat),
      (∀ v, b.derived[idx_h v]? = some (posDNFToResK ((List.finRange m).flatMap (h v)) ++ side)) →
      ∀ (idxMap : Fin n → Nat),
      (∀ x, x ∉ xs → b.derived[idxMap x]? = some (posDNFToResK ((List.finRange m₂).flatMap
        (halvingRightCollapse h mid m₂ hm2 x)) ++ side)) →
      ResKHypsExt b
        (fun b' idxOut => ∀ x, b'.derived[idxOut x]? = some (posDNFToResK ((List.finRange m₂).flatMap
          (halvingRightCollapse h mid m₂ hm2 x)) ++ side))
        (xs.length * (n * (n * (m * L + 2) + 4) + stepCap))
        (xs.length * (n * halvingBuildYCost n m W L S + symCap))
  | [], b, _, _, idxMap, hmap =>
      { builder := b
        ext := []
        idxOut := idxMap
        steps_eq := (List.append_nil _).symm
        ext_len := by simp
        ext_sym := Nat.zero_le _
        prop := fun x => hmap x (fun hm => nomatch hm) }
  | x :: rest, b, idx_h, hih, idxMap, hmap =>
      let side' := posDNFToResK ((List.finRange m₂).flatMap (halvingRightCollapse h mid m₂ hm2 x)) ++ side
      have hside'_k : isKDNF k side' = true :=
        pww_isKDNF_append (isKDNF_posDNFToResK _ fun s hs => by
          obtain ⟨j, _, hsj⟩ := List.mem_flatMap.mp hs
          exact Nat.le_trans (halvingRightCollapse_width_le hw mid m₂ hm2 x j s hsj) hWk) hside
      have hS' : dnfSize side' ≤ halvingSideCap n m W L S := by
        dsimp only [side', halvingSideCap]
        have ha := pww_dnfSize_append_le
          (posDNFToResK ((List.finRange m₂).flatMap (halvingRightCollapse h mid m₂ hm2 x))) side
        have hb := dnfSize_posDNFToResK_le (W := W + 1)
          ((List.finRange m₂).flatMap (halvingRightCollapse h mid m₂ hm2 x))
          fun s hs => by
            obtain ⟨j, _, hsj⟩ := List.mem_flatMap.mp hs
            exact halvingRightCollapse_width_le hw mid m₂ hm2 x j s hsj
        have hlen : ((List.finRange m₂).flatMap (halvingRightCollapse h mid m₂ hm2 x)).length ≤
            m * (n * n * L) := by
          have hm2_le : m₂ ≤ m := by
            by_cases hm2z : m₂ = 0
            · rw [hm2z]; exact Nat.zero_le m
            · have hpos : 0 < m₂ := Nat.pos_of_ne_zero hm2z
              have hlt := hm2 ⟨m₂ - 1, Nat.sub_lt hpos Nat.one_pos⟩
              change mid + (m₂ - 1) < m at hlt
              omega
          refine Nat.le_trans (wphp_flatMap_length_le_of (List.finRange m₂) _ (n * n * L) fun j _ =>
            halvingRightCollapse_length_le hL mid m₂ hm2 x j) ?_
          rw [List.length_finRange]
          exact Nat.mul_le_mul_right _ hm2_le
        have hWeq : W + 1 + 1 = W + 2 := by omega
        rw [hWeq] at hb
        have hmul := Nat.mul_le_mul_right (W + 2) hlen
        omega
      let built := halvingBuildXHypsLoop hk hWk hmid hm2 hsplit h hw hL side hside hS x side'
        rfl hside'_k hS' (List.finRange n) b idx_h hih idxMap (fun y hy => absurd (List.mem_finRange y) hy)
      let rLeft := solveLeft (halvingSplitLeft (halvingLiftH x h) mid hmid)
        (fun y j s hs => halvingLiftH_width_le x hw y ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmid⟩ s hs)
        (fun y j => by
          dsimp only [halvingSplitLeft]
          have := halvingLiftH_length_le x hL y ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmid⟩
          by_cases hn0 : n = 0
          · subst hn0; simpa using this
          · have hle : n * L ≤ n * n * L :=
              Nat.mul_le_mul_right L (Nat.le_mul_self n)
            exact Nat.le_trans this hle)
        (halvingSplitLeft_hcw (halvingLiftH_hcw x hcw) mid hmid)
        side' hside'_k hS' built.builder built.idxOut built.prop.2
      let idxMap' : Fin n → Nat := fun z => if z = x then rLeft.idx else idxMap z
      have hmap' : ∀ z, z ∉ rest → rLeft.builder.derived[idxMap' z]? =
          some (posDNFToResK ((List.finRange m₂).flatMap (halvingRightCollapse h mid m₂ hm2 z)) ++ side) := by
        intro z hz
        dsimp only [idxMap']
        by_cases hzx : z = x
        · subst hzx; simp only [ite_true]; exact rLeft.derived_eq
        · simp only [hzx, ite_false]
          exact rLeft.liftIdx (built.liftIdx (hmap z fun hm => by
            rcases List.mem_cons.mp hm with rfl | hr
            · exact hzx rfl
            · exact hz hr))
      let recRes := halvingXLoop hk hWk hmid hm2 hsplit stepCap symCap solveLeft h hw hL hcw
        side hside hS rest rLeft.builder idx_h (fun v => rLeft.liftIdx (built.prop.1 v)) idxMap' hmap'
      { builder := recRes.builder
        ext := (built.ext ++ rLeft.ext) ++ recRes.ext
        idxOut := recRes.idxOut
        steps_eq := by
          rw [recRes.steps_eq, rLeft.steps_eq, built.steps_eq]
          simp only [List.append_assoc]
        ext_len := by
          have h1 : built.ext.length ≤ n * (n * (m * L + 2) + 4) := by
            simpa [List.length_finRange] using built.ext_len
          change ((built.ext ++ rLeft.ext) ++ recRes.ext).length ≤
              (rest.length + 1) * (n * (n * (m * L + 2) + 4) + stepCap)
          calc ((built.ext ++ rLeft.ext) ++ recRes.ext).length
              = (built.ext.length + rLeft.ext.length) + recRes.ext.length := by
                rw [List.length_append, List.length_append]
            _ ≤ (n * (n * (m * L + 2) + 4) + stepCap) +
                  rest.length * (n * (n * (m * L + 2) + 4) + stepCap) :=
                Nat.add_le_add (Nat.add_le_add h1 rLeft.ext_len) recRes.ext_len
            _ = (rest.length + 1) * (n * (n * (m * L + 2) + 4) + stepCap) := by ring
        ext_sym := by
          have h1 : resKStepsSymbolSize built.ext ≤ n * halvingBuildYCost n m W L S := by
            simpa [List.length_finRange] using built.ext_sym
          change resKStepsSymbolSize ((built.ext ++ rLeft.ext) ++ recRes.ext) ≤
              (rest.length + 1) * (n * halvingBuildYCost n m W L S + symCap)
          calc resKStepsSymbolSize ((built.ext ++ rLeft.ext) ++ recRes.ext)
              = (resKStepsSymbolSize built.ext + resKStepsSymbolSize rLeft.ext) +
                  resKStepsSymbolSize recRes.ext := by
                rw [WeakPigeonholeComposition.resKStepsSymbolSize_append,
                  WeakPigeonholeComposition.resKStepsSymbolSize_append]
            _ ≤ (n * halvingBuildYCost n m W L S + symCap) +
                  rest.length * (n * halvingBuildYCost n m W L S + symCap) :=
                Nat.add_le_add (Nat.add_le_add h1 rLeft.ext_sym) recRes.ext_sym
            _ = (rest.length + 1) * (n * halvingBuildYCost n m W L S + symCap) := by ring
        prop := recRes.prop }

private theorem solveHalving_m1_sym {n t m W L S : Nat} (len0 : Nat)
    (hL0 : len0 ≤ L) :
    len0 * ((L + 2) * ((len0 + L) * (W + 1) + 2 * W + S + 20)) ≤
      halvingSymBound n t m W L S := by
  have hm1 : (len0 + L) * (W + 1) ≤ (L + L) * (W + 1) :=
    Nat.mul_le_mul_right (W + 1) (by omega)
  have hm2 : len0 * ((L + 2) * ((len0 + L) * (W + 1) + 2 * W + S + 20)) ≤
      L * ((L + 2) * ((L + L) * (W + 1) + 2 * W + S + 20)) :=
    Nat.mul_le_mul hL0 (Nat.mul_le_mul_left (L + 2) (by omega))
  cases t with
  | zero =>
      dsimp only [halvingSymBound, halvingBaseM1Sym]
      omega
  | succ t' =>
      dsimp only [halvingSymBound, halvingBaseM1Sym]
      omega

private theorem solveHalving_m1_len {n t m L : Nat} (len0 : Nat) (hL0 : len0 ≤ L) :
    len0 * (3 * L + 2) ≤ halvingStepBound n t m L := by
  have hm := Nat.mul_le_mul_right (3 * L + 2) hL0
  cases t with
  | zero => dsimp only [halvingStepBound]; omega
  | succ t' => dsimp only [halvingStepBound]; omega

private def solveHalvingM0 {n k : Nat} (hn : 2 ≤ n) (t m W L S : Nat)
    (h : Fin n → Fin m → PosDNF (n * n * n)) (hm0 : m = 0)
    (side : ResKDNF (n * n * n)) (b : ResKBuilder k (wphpSurplusCNF (n * n) n))
    (idx_h : Fin n → Nat)
    (hih : ∀ v, b.derived[idx_h v]? = some (posDNFToResK ((List.finRange m).flatMap (h v)) ++ side)) :
    ResKExt b side (halvingStepBound n t m L) (halvingSymBound n t m W L S) :=
  { builder := b
    idx := idx_h ⟨0, by omega⟩
    ext := []
    steps_eq := (List.append_nil _).symm
    derived_eq := by
      have := hih ⟨0, by omega⟩
      subst hm0
      simpa [posDNFToResK] using this
    ext_len := Nat.zero_le _
    ext_sym := Nat.zero_le _ }

private def solveHalvingM1 {n k : Nat} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (t m W L S : Nat) (h : Fin n → Fin m → PosDNF (n * n * n)) (hm1 : m = 1)
    (hWk' : W ≤ k)
    (hw : ∀ v j, ∀ s ∈ h v j, s.length ≤ W)
    (hL : ∀ v j, (h v j).length ≤ L)
    (hcw : HasConflictWitness h)
    (side : ResKDNF (n * n * n)) (hside : isKDNF k side = true) (hS : dnfSize side ≤ S)
    (b : ResKBuilder k (wphpSurplusCNF (n * n) n)) (idx_h : Fin n → Nat)
    (hih : ∀ v, b.derived[idx_h v]? = some (posDNFToResK ((List.finRange m).flatMap (h v)) ++ side)) :
    ResKExt b side (halvingStepBound n t m L) (halvingSymBound n t m W L S) :=
  have hnpos : 0 < n := by omega
  let ts₀ : PosDNF (n * n * n) := h ⟨0, by omega⟩ ⟨0, by omega⟩
  let ts₁ : PosDNF (n * n * n) := h ⟨1, by omega⟩ ⟨0, by omega⟩
  have hfm0 : (List.finRange m).flatMap (h ⟨0, by omega⟩) = ts₀ := by
    subst hm1; simp [ts₀, List.finRange]
  have hfm1 : (List.finRange m).flatMap (h ⟨1, by omega⟩) = ts₁ := by
    subst hm1; simp [ts₁, List.finRange]
  have hcw01 : ∀ t₁ ∈ ts₀, ∀ t₂ ∈ ts₁,
      ∃ p₁ p₂ q, p₁ ≠ p₂ ∧ wphpVar (n * n) n p₁ q ∈ t₁ ∧ wphpVar (n * n) n p₂ q ∈ t₂ :=
    fun t₁ ht₁ t₂ ht₂ => hcw (Fin.ne_of_val_ne (by decide : (0 : Nat) ≠ 1))
      ⟨0, by omega⟩ t₁ ht₁ t₂ ht₂
  have hi0 : b.derived[idx_h ⟨0, by omega⟩]? = some (posDNFToResK ts₀ ++ side) := by
    rw [← hfm0]; exact hih ⟨0, by omega⟩
  have hi1 : b.derived[idx_h ⟨1, by omega⟩]? = some (posDNFToResK ts₁ ++ side) := by
    rw [← hfm1]; exact hih ⟨1, by omega⟩
  let r := resK_cut_m1_loop hk hnpos hWk' ts₁ (fun t₂ ht => hw _ _ t₂ ht) (hL _ _) side hside hS
    ts₀ (fun t₁ ht => hw _ _ t₁ ht) hcw01 b (idx_h ⟨0, by omega⟩) (idx_h ⟨1, by omega⟩) hi0 hi1
  r.relax (solveHalving_m1_len ts₀.length (hL _ _))
    (solveHalving_m1_sym ts₀.length (hL _ _))

private theorem solveHalvingSucc_ext_len {n t m L l₁ l₂ m₂ : Nat}
    (hm2_le : m₂ ≤ m)
    (h1 : l₁ ≤ (List.finRange n).length * (n * (n * (m * L + 2) + 4) +
      halvingStepBound n t m (n * n * L)))
    (h2 : l₂ ≤ halvingStepBound n t m₂ (n * n * L)) :
    l₁ + l₂ ≤ halvingStepBound n (t + 1) m L := by
  rw [List.length_finRange] at h1
  have h2' := Nat.le_trans h2 (halvingStepBound_mono hm2_le (Nat.le_refl _))
  dsimp only [halvingStepBound]
  omega

private theorem solveHalvingSucc_ext_sym {n t m W L S s₁ s₂ m₂ : Nat}
    (hm2_le : m₂ ≤ m)
    (h1 : s₁ ≤ (List.finRange n).length * (n * halvingBuildYCost n m W L S +
      halvingSymBound n t m (W + 1) (n * n * L) (halvingSideCap n m W L S)))
    (h2 : s₂ ≤ halvingSymBound n t m₂ (W + 1) (n * n * L) S) :
    s₁ + s₂ ≤ halvingSymBound n (t + 1) m W L S := by
  rw [List.length_finRange] at h1
  have h2' := Nat.le_trans h2 (halvingSymBound_mono hm2_le (Nat.le_refl S))
  dsimp only [halvingSymBound]
  omega

private def solveHalvingSucc {n k : Nat} (hk : 1 ≤ k)
    (t m W L S : Nat) (h : Fin n → Fin m → PosDNF (n * n * n))
    (hm : m ≤ 2 ^ (t + 1)) (hWk : W + (t + 1) + 1 ≤ k)
    (hw : ∀ v j, ∀ s ∈ h v j, s.length ≤ W)
    (hL : ∀ v j, (h v j).length ≤ L)
    (hcw : HasConflictWitness h)
    (side : ResKDNF (n * n * n)) (hside : isKDNF k side = true) (hS : dnfSize side ≤ S)
    (b : ResKBuilder k (wphpSurplusCNF (n * n) n)) (idx_h : Fin n → Nat)
    (hih : ∀ v, b.derived[idx_h v]? = some (posDNFToResK ((List.finRange m).flatMap (h v)) ++ side))
    (solveSub : ∀ (mSub WSub LSub SSub : Nat) (hSub : Fin n → Fin mSub → PosDNF (n * n * n)),
      mSub ≤ 2 ^ t → WSub + t + 1 ≤ k →
      (∀ v j, ∀ s ∈ hSub v j, s.length ≤ WSub) →
      (∀ v j, (hSub v j).length ≤ LSub) →
      HasConflictWitness hSub →
      ∀ (sideSub : ResKDNF (n * n * n)), isKDNF k sideSub = true → dnfSize sideSub ≤ SSub →
      ∀ (bSub : ResKBuilder k (wphpSurplusCNF (n * n) n)) (idxSub : Fin n → Nat),
        (∀ v, bSub.derived[idxSub v]? =
          some (posDNFToResK ((List.finRange mSub).flatMap (hSub v)) ++ sideSub)) →
        ResKExt bSub sideSub (halvingStepBound n t mSub LSub) (halvingSymBound n t mSub WSub LSub SSub)) :
    ResKExt b side (halvingStepBound n (t + 1) m L) (halvingSymBound n (t + 1) m W L S) :=
  let mid := m / 2
  let m₂ := m - mid
  have hpow : m ≤ 2 ^ t + 2 ^ t := by rw [Nat.pow_succ] at hm; omega
  have hmid_le : mid ≤ m := Nat.div_le_self m 2
  have hmid_pow : mid ≤ 2 ^ t := by omega
  have hm2_pow : m₂ ≤ 2 ^ t := by omega
  have hm2_lt : ∀ j : Fin m₂, mid + j.val < m := fun j => by have := j.isLt; omega
  have hsplit : ∀ j : Fin m, j.val < mid ∨ ∃ j₂ : Fin m₂, mid + j₂.val = j.val := fun j => by
    by_cases hlt : j.val < mid
    · exact Or.inl hlt
    · exact Or.inr ⟨⟨j.val - mid, by have := j.isLt; omega⟩, by dsimp only; omega⟩
  have hWk_next : W + 1 ≤ k := by omega
  have hWkt : W + 1 + t + 1 ≤ k := by omega
  let solveLeft : ∀ (hL_fn : Fin n → Fin mid → PosDNF (n * n * n)),
      (∀ v j, ∀ s ∈ hL_fn v j, s.length ≤ W + 1) →
      (∀ v j, (hL_fn v j).length ≤ n * n * L) →
      HasConflictWitness hL_fn →
      ∀ (sideL : ResKDNF (n * n * n)), isKDNF k sideL = true →
        dnfSize sideL ≤ halvingSideCap n m W L S →
        ∀ (b' : ResKBuilder k (wphpSurplusCNF (n * n) n)) (idxL : Fin n → Nat),
          (∀ v, b'.derived[idxL v]? =
            some (posDNFToResK ((List.finRange mid).flatMap (hL_fn v)) ++ sideL)) →
          ResKExt b' sideL (halvingStepBound n t m (n * n * L))
            (halvingSymBound n t m (W + 1) (n * n * L) (halvingSideCap n m W L S)) :=
    fun hL_fn hwL hLL hcwL sideL hsL hSL b' idxL hiL =>
      (solveSub mid (W + 1) (n * n * L) (halvingSideCap n m W L S)
        hL_fn hmid_pow hWkt hwL hLL hcwL sideL hsL hSL b' idxL hiL).relax
        (halvingStepBound_mono hmid_le (Nat.le_refl _))
        (halvingSymBound_mono hmid_le (Nat.le_refl _))
  let xRes := halvingXLoop hk hWk_next hmid_le hm2_lt hsplit
    (halvingStepBound n t m (n * n * L))
    (halvingSymBound n t m (W + 1) (n * n * L) (halvingSideCap n m W L S))
    solveLeft h hw hL hcw side hside hS (List.finRange n) b idx_h hih
    (fun _ => 0) (fun x hx => absurd (List.mem_finRange x) hx)
  let rRight := solveSub m₂ (W + 1) (n * n * L) S
    (halvingRightCollapse h mid m₂ hm2_lt) hm2_pow hWkt
    (halvingRightCollapse_width_le hw mid m₂ hm2_lt)
    (halvingRightCollapse_length_le hL mid m₂ hm2_lt)
    (halvingRightCollapse_hcw hcw mid m₂ hm2_lt)
    side hside hS xRes.builder xRes.idxOut xRes.prop
  have hm2_le : m₂ ≤ m := by omega
  { builder := rRight.builder
    idx := rRight.idx
    ext := xRes.ext ++ rRight.ext
    steps_eq := by rw [rRight.steps_eq, xRes.steps_eq, List.append_assoc]
    derived_eq := rRight.derived_eq
    ext_len := by
      rw [List.length_append]
      exact solveHalvingSucc_ext_len hm2_le xRes.ext_len rRight.ext_len
    ext_sym := by
      rw [WeakPigeonholeComposition.resKStepsSymbolSize_append]
      exact solveHalvingSucc_ext_sym hm2_le xRes.ext_sym rRight.ext_sym }

/-- Core Paris–Wilkie–Woods recursive domain-preserving halving compiler in `Res(k)`:
given `h : Fin n → Fin m → PosDNF (n * n * n)` (`m ≤ 2 ^ t`, `W + t + 1 ≤ k`, `2 ≤ n`)
satisfying `HasConflictWitness h`, derives `side` in `halvingStepBound n t m L` steps. -/
def solveHalving {n k : Nat} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    ∀ (t m W L S : Nat) (h : Fin n → Fin m → PosDNF (n * n * n)),
      m ≤ 2 ^ t → W + t + 1 ≤ k →
      (∀ v j, ∀ s ∈ h v j, s.length ≤ W) →
      (∀ v j, (h v j).length ≤ L) →
      HasConflictWitness h →
      ∀ (side : ResKDNF (n * n * n)), isKDNF k side = true → dnfSize side ≤ S →
      ∀ (b : ResKBuilder k (wphpSurplusCNF (n * n) n)) (idx_h : Fin n → Nat),
        (∀ v, b.derived[idx_h v]? = some (posDNFToResK ((List.finRange m).flatMap (h v)) ++ side)) →
        ResKExt b side (halvingStepBound n t m L) (halvingSymBound n t m W L S)
  | 0, m, W, L, S, h, hm, hWk, hw, hL, hcw, side, hside, hS, b, idx_h, hih =>
      if hm0 : m = 0 then
        solveHalvingM0 hn 0 m W L S h hm0 side b idx_h hih
      else
        have hm1 : m = 1 := by
          have : m ≤ 1 := Nat.le_trans hm (by decide)
          omega
        solveHalvingM1 hn hk 0 m W L S h hm1 (by omega) hw hL hcw side hside hS b idx_h hih
  | t + 1, m, W, L, S, h, hm, hWk, hw, hL, hcw, side, hside, hS, b, idx_h, hih =>
      if hm0 : m = 0 then
        solveHalvingM0 hn (t + 1) m W L S h hm0 side b idx_h hih
      else if hm1 : m = 1 then
        solveHalvingM1 hn hk (t + 1) m W L S h hm1 (by omega) hw hL hcw side hside hS b idx_h hih
      else
        solveHalvingSucc hk t m W L S h hm hWk hw hL hcw side hside hS b idx_h hih
          (solveHalving hn hk t)

/-- Build all `n * n` base totality lines `(x, y) ↦ posDNFToResK ((finRange n).flatMap (basePosDNFRel ...)) ++ []`. -/
def halvingBuildBaseAll {n k : Nat} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    ∀ (xs : List (Fin (n * n))) (b : ResKBuilder k (wphpSurplusCNF (n * n) n))
      (idxMap : Fin (n * n) → Nat),
      (∀ u, u ∉ xs → b.derived[idxMap u]? =
        some (posDNFToResK ((List.finRange n).flatMap (basePosDNFRel (n * n) n u)) ++ [])) →
      ResKHypsExt b
        (fun b' idxOut => ∀ u, b'.derived[idxOut u]? =
          some (posDNFToResK ((List.finRange n).flatMap (basePosDNFRel (n * n) n u)) ++ []))
        xs.length (xs.length * (2 * n + 1))
  | [], b, idxMap, hmap =>
      { builder := b
        ext := []
        idxOut := idxMap
        steps_eq := (List.append_nil _).symm
        ext_len := by simp
        ext_sym := Nat.zero_le _
        prop := fun u => hmap u (fun hm => nomatch hm) }
  | u :: rest, b, idxMap, hmap =>
      let r0 := resK_basePosDNFRel_totality (m := n * n) (n := n) hk b u
      have hflat : ((List.finRange n).flatMap fun j => posDNFToResK (basePosDNFRel (n * n) n u j)) =
          posDNFToResK ((List.finRange n).flatMap (basePosDNFRel (n * n) n u)) ++ [] := by
        rw [List.append_nil]
        dsimp only [posDNFToResK]
        induction (List.finRange n) with
        | nil => rfl
        | cons j js ih => rw [List.flatMap_cons, List.flatMap_cons, List.map_append, ih]
      let idxMap' : Fin (n * n) → Nat := fun z => if z = u then r0.idx else idxMap z
      have hmap' : ∀ z, z ∉ rest → r0.builder.derived[idxMap' z]? =
          some (posDNFToResK ((List.finRange n).flatMap (basePosDNFRel (n * n) n z)) ++ []) := by
        intro z hz
        dsimp only [idxMap']
        by_cases hzu : z = u
        · subst hzu; simp only [ite_true]; rw [← hflat]; exact r0.derived_eq
        · simp only [hzu, ite_false]
          exact r0.liftIdx (hmap z fun hm => by
            rcases List.mem_cons.mp hm with rfl | hr
            · exact hzu rfl
            · exact hz hr)
      let recRes := halvingBuildBaseAll hn hk rest r0.builder idxMap' hmap'
      { builder := recRes.builder
        ext := r0.ext ++ recRes.ext
        idxOut := recRes.idxOut
        steps_eq := by rw [recRes.steps_eq, r0.steps_eq, List.append_assoc]
        ext_len := by
          change (r0.ext ++ recRes.ext).length ≤ rest.length + 1
          calc (r0.ext ++ recRes.ext).length
              = r0.ext.length + recRes.ext.length := List.length_append
            _ ≤ 1 + rest.length := Nat.add_le_add r0.ext_len recRes.ext_len
            _ = rest.length + 1 := by omega
        ext_sym := by
          change resKStepsSymbolSize (r0.ext ++ recRes.ext) ≤ (rest.length + 1) * (2 * n + 1)
          calc resKStepsSymbolSize (r0.ext ++ recRes.ext)
              = resKStepsSymbolSize r0.ext + resKStepsSymbolSize recRes.ext :=
                WeakPigeonholeComposition.resKStepsSymbolSize_append r0.ext recRes.ext
            _ ≤ (2 * n + 1) + rest.length * (2 * n + 1) := Nat.add_le_add r0.ext_sym recRes.ext_sym
            _ = (rest.length + 1) * (2 * n + 1) := by ring
        prop := recRes.prop }

/-- Closed-form quasi-polynomial bound for `halvingStepBound`. -/
theorem halvingStepBound_le {n R t m L : Nat} (hn : 2 ≤ n) (hR : 1 ≤ R)
    (hnR : n ≤ 2 ^ R) (hm : m ≤ 2 ^ R) (hL : 1 ≤ L) :
    halvingStepBound n t m L ≤ (2 ^ (7 * R + 9)) ^ (t + 1) * (L + 1) ^ 2 := by
  induction t generalizing L with
  | zero =>
      dsimp only [halvingStepBound]
      have h1 : 1 ≤ 2 ^ (7 * R + 9) := Nat.one_le_two_pow
      have hpow : 4 ≤ (2 ^ (7 * R + 9)) ^ 1 := by
        rw [Nat.pow_one]
        have : 2 ^ 4 ≤ 2 ^ (7 * R + 9) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hsq : L * (3 * L + 2) + 1 ≤ 4 * (L + 1) ^ 2 := by
        rw [Nat.pow_two]; nlinarith
      exact Nat.le_trans hsq (Nat.mul_le_mul_right _ hpow)
  | succ t ih =>
      dsimp only [halvingStepBound]
      have hLn : 1 ≤ n * n * L := by
        have : 1 ≤ n * n := by nlinarith
        exact Nat.mul_pos this hL
      have hIH := ih hLn
      have hL' : n * n * L + 1 ≤ 2 ^ (2 * R) * (L + 1) := by
        have hnn : n * n ≤ 2 ^ (2 * R) := by
          calc n * n ≤ 2 ^ R * 2 ^ R := Nat.mul_le_mul hnR hnR
            _ = 2 ^ (2 * R) := by rw [← Nat.pow_add, Nat.two_mul]
        calc n * n * L + 1 ≤ n * n * L + n * n := by
              have h1nn : 1 ≤ n * n := by nlinarith
              omega
          _ = n * n * (L + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ ≤ 2 ^ (2 * R) * (L + 1) := Nat.mul_le_mul_right _ hnn
      have hLsq : (n * n * L + 1) ^ 2 ≤ 2 ^ (4 * R) * (L + 1) ^ 2 := by
        calc (n * n * L + 1) ^ 2 ≤ (2 ^ (2 * R) * (L + 1)) ^ 2 := Nat.pow_le_pow_left hL' 2
          _ = (2 ^ (2 * R)) ^ 2 * (L + 1) ^ 2 := by rw [Nat.mul_pow]
          _ = 2 ^ (4 * R) * (L + 1) ^ 2 := by rw [← Nat.pow_mul, show 2 * R * 2 = 4 * R by omega]
      let K := 2 ^ (7 * R + 9)
      have hK_ge : 2 ^ (6 * R + 7) ≤ K := Nat.pow_le_pow_right (by decide) (by omega)
      have hbase_le : L * (3 * L + 2) + 1 ≤ 2 ^ (6 * R + 5) * (L + 1) ^ 2 := by
        have h1 : L * (3 * L + 2) + 1 ≤ 4 * (L + 1) ^ 2 := by rw [Nat.pow_two]; nlinarith
        have h2 : 4 ≤ 2 ^ (6 * R + 5) :=
          Nat.le_trans (by decide : 4 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
        exact Nat.le_trans h1 (Nat.mul_le_mul_right _ h2)
      have hmid_le : n * (n * (n * (m * L + 2) + 4)) ≤ 2 ^ (5 * R + 4) * (L + 1) ^ 2 := by
        have hm2 : m * L + 2 ≤ 2 ^ R * (L + 1) + 2 :=
          Nat.add_le_add_right
            (Nat.le_trans (Nat.mul_le_mul_right L hm) (Nat.mul_le_mul_left (2 ^ R) (Nat.le_succ L))) 2
        have hm3 : m * L + 2 ≤ 2 ^ (R + 1) * (L + 1) := by
          have h2p : 2 ≤ 2 ^ R := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hR)
          have h1 : 2 ≤ 2 ^ R * (L + 1) :=
            Nat.le_trans h2p (Nat.le_mul_of_pos_right (2 ^ R) (Nat.succ_pos L))
          have hsum : 2 ^ R * (L + 1) + 2 ^ R * (L + 1) = 2 ^ (R + 1) * (L + 1) := by
            rw [Nat.pow_succ, Nat.mul_comm (2 ^ R) 2, Nat.two_mul, Nat.add_mul]
          omega
        have hn3 : n * (m * L + 2) + 4 ≤ 2 ^ (2 * R + 2) * (L + 1) := by
          have h1 := Nat.mul_le_mul hnR hm3
          rw [← Nat.mul_assoc, ← Nat.pow_add] at h1
          have h4 : 4 ≤ 2 ^ (2 * R + 1) * (L + 1) := by
            have : 4 ≤ 2 ^ (2 * R + 1) :=
              Nat.le_trans (by decide : 4 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
            exact Nat.le_trans this (Nat.le_mul_of_pos_right _ (Nat.succ_pos L))
          have hadd : R + (R + 1) = 2 * R + 1 := by omega
          have h2p : 2 ^ (2 * R + 1) * (L + 1) + 2 ^ (2 * R + 1) * (L + 1) =
              2 ^ (2 * R + 2) * (L + 1) := by
            calc 2 ^ (2 * R + 1) * (L + 1) + 2 ^ (2 * R + 1) * (L + 1)
                = (2 ^ (2 * R + 1) * 2) * (L + 1) := by ring
              _ = 2 ^ (2 * R + 2) * (L + 1) := by rw [← Nat.pow_succ]
          rw [hadd] at h1
          omega
        have h4 := Nat.mul_le_mul (Nat.mul_le_mul hnR hnR) hn3
        rw [Nat.mul_assoc n n _, ← Nat.mul_assoc (2 ^ R * 2 ^ R), ← Nat.pow_add, ← Nat.pow_add,
          Nat.add_assoc R R (2 * R + 2)] at h4
        have h5 : (L + 1) ≤ (L + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos L)
        have hpow_le : 2 ^ (R + (R + (2 * R + 2))) ≤ 2 ^ (5 * R + 4) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        exact Nat.le_trans h4 (Nat.mul_le_mul hpow_le h5)
      have hih2 : (n + 1) * halvingStepBound n t m (n * n * L) ≤
          2 ^ (5 * R + 2) * (K ^ (t + 1) * (L + 1) ^ 2) := by
        have hn1 : n + 1 ≤ 2 ^ (R + 2) := by
          have : 1 ≤ 2 ^ R := Nat.one_le_two_pow
          rw [Nat.pow_succ, Nat.pow_succ]; omega
        calc (n + 1) * halvingStepBound n t m (n * n * L)
            ≤ 2 ^ (R + 2) * (K ^ (t + 1) * (n * n * L + 1) ^ 2) := Nat.mul_le_mul hn1 hIH
          _ ≤ 2 ^ (R + 2) * (K ^ (t + 1) * (2 ^ (4 * R) * (L + 1) ^ 2)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hLsq)
          _ = 2 ^ (5 * R + 2) * (K ^ (t + 1) * (L + 1) ^ 2) := by
              rw [show 5 * R + 2 = (R + 2) + 4 * R by omega, Nat.pow_add]
              ring
      have hK_ge1 : 1 ≤ K ^ (t + 1) := Nat.one_le_pow _ _ (Nat.one_le_two_pow)
      have htail : L * (3 * L + 2) + n * (n * (n * (m * L + 2) + 4)) + 1 ≤
          2 ^ (6 * R + 6) * (K ^ (t + 1) * (L + 1) ^ 2) := by
        have h1 : L * (3 * L + 2) + 1 + n * (n * (n * (m * L + 2) + 4)) ≤
            2 ^ (6 * R + 6) * (L + 1) ^ 2 := by
          have ha : 2 ^ (6 * R + 5) * (L + 1) ^ 2 + 2 ^ (5 * R + 4) * (L + 1) ^ 2 ≤
              (2 ^ (6 * R + 5) + 2 ^ (6 * R + 5)) * (L + 1) ^ 2 := by
            have hle_p : 2 ^ (5 * R + 4) ≤ 2 ^ (6 * R + 5) :=
              Nat.pow_le_pow_right (by decide) (by omega)
            rw [Nat.add_mul]
            exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hle_p) _
          have h2p : (2 ^ (6 * R + 5) + 2 ^ (6 * R + 5)) * (L + 1) ^ 2 =
              2 ^ (6 * R + 6) * (L + 1) ^ 2 := by
            calc (2 ^ (6 * R + 5) + 2 ^ (6 * R + 5)) * (L + 1) ^ 2
                = (2 ^ (6 * R + 5) * 2) * (L + 1) ^ 2 := by ring
              _ = 2 ^ (6 * R + 6) * (L + 1) ^ 2 := by rw [← Nat.pow_succ]
          rw [h2p] at ha
          omega
        have h1' : L * (3 * L + 2) + n * (n * (n * (m * L + 2) + 4)) + 1 ≤
            2 ^ (6 * R + 6) * (L + 1) ^ 2 := by omega
        have hmul_k : 2 ^ (6 * R + 6) * (L + 1) ^ 2 ≤
            2 ^ (6 * R + 6) * (K ^ (t + 1) * (L + 1) ^ 2) := by
          have hle_k : (L + 1) ^ 2 ≤ K ^ (t + 1) * (L + 1) ^ 2 :=
            Nat.le_mul_of_pos_left _ hK_ge1
          exact Nat.mul_le_mul_left _ hle_k
        exact Nat.le_trans h1' hmul_k
      have htot : L * (3 * L + 2) +
          n * (n * (n * (m * L + 2) + 4) + halvingStepBound n t m (n * n * L)) +
          halvingStepBound n t m (n * n * L) + 1 ≤
          (2 ^ (5 * R + 2) + 2 ^ (6 * R + 6)) * (K ^ (t + 1) * (L + 1) ^ 2) := by
        have hm_expand : L * (3 * L + 2) +
            n * (n * (n * (m * L + 2) + 4) + halvingStepBound n t m (n * n * L)) +
            halvingStepBound n t m (n * n * L) + 1 =
            (n + 1) * halvingStepBound n t m (n * n * L) +
              (L * (3 * L + 2) + n * (n * (n * (m * L + 2) + 4)) + 1) := by ring
        have hadd_le := Nat.add_le_add hih2 htail
        have hrhs : 2 ^ (5 * R + 2) * (K ^ (t + 1) * (L + 1) ^ 2) +
            2 ^ (6 * R + 6) * (K ^ (t + 1) * (L + 1) ^ 2) =
            (2 ^ (5 * R + 2) + 2 ^ (6 * R + 6)) * (K ^ (t + 1) * (L + 1) ^ 2) := by ring
        omega
      have hsumK : 2 ^ (5 * R + 2) + 2 ^ (6 * R + 6) ≤ K := by
        dsimp only [K]
        have h1 : 2 ^ (5 * R + 2) ≤ 2 ^ (6 * R + 6) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have h2 : 2 ^ (6 * R + 6) * 2 = 2 ^ (6 * R + 7) := (Nat.pow_succ 2 (6 * R + 6)).symm
        have h3 : 2 ^ (6 * R + 7) ≤ 2 ^ (7 * R + 9) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        omega
      calc halvingStepBound n (t + 1) m L
          ≤ (2 ^ (5 * R + 2) + 2 ^ (6 * R + 6)) * (K ^ (t + 1) * (L + 1) ^ 2) := htot
        _ ≤ K * (K ^ (t + 1) * (L + 1) ^ 2) := Nat.mul_le_mul_right _ hsumK
        _ = K ^ (t + 2) * (L + 1) ^ 2 := by
            calc K * (K ^ (t + 1) * (L + 1) ^ 2) = (K ^ (t + 1) * K) * (L + 1) ^ 2 := by ring
              _ = K ^ (t + 2) * (L + 1) ^ 2 := by rw [← Nat.pow_succ]

private theorem two_pow_mul_eq {a b : Nat} (h : a + 1 = b) : 2 ^ b = 2 * 2 ^ a := by
  subst h
  rw [Nat.pow_succ, Nat.mul_comm]

private theorem two_pow_add_self_eq {a b : Nat} (h : a + 1 = b) : 2 ^ a + 2 ^ a = 2 ^ b := by
  rw [two_pow_mul_eq h, Nat.two_mul]

private theorem two_pow_add_self_mul {a b U : Nat} (h : a + 1 = b) :
    2 ^ a * U + 2 ^ a * U = 2 ^ b * U := by
  rw [← Nat.add_mul, two_pow_add_self_eq h]

/-- Closed-form quasi-polynomial bound for `halvingSymBound` assuming `W + t ≤ R + 2`. -/
theorem halvingSymBound_le {n R t m W L S : Nat} (hn : 2 ≤ n) (hR : 1 ≤ R)
    (hnR : n ≤ 2 ^ R) (hm : m ≤ 2 ^ R) (hL : 1 ≤ L) (hS : 1 ≤ S) (hWt : W + t ≤ R + 2) :
    halvingSymBound n t m W L S ≤ (2 ^ (24 * R + 36)) ^ (t + 1) * (L + S + 32) ^ 4 := by
  have hpow4 : ∀ k : Nat, k + 4 ≤ 2 ^ (k + 2) := fun k => by
    induction k with
    | zero => decide
    | succ k ih => rw [Nat.add_right_comm, Nat.pow_succ]; omega
  induction t generalizing W L S with
  | zero =>
      dsimp only [halvingSymBound, halvingBaseM1Sym]
      let U := L + S + 32
      have hW4 : W + 2 ≤ 2 ^ (R + 2) := Nat.le_trans (by omega) (hpow4 R)
      have hU : L ≤ U ∧ S ≤ U ∧ 32 ≤ U := ⟨by omega, by omega, by omega⟩
      have hU_ge1 : 1 ≤ U := by omega
      have hp4 : U ^ 4 = U * U * U * U := by ring
      have hU_le4 : U ≤ U ^ 4 := by
        rw [hp4]
        have h2 : 1 ≤ U * U * U := Nat.mul_pos (Nat.mul_pos hU_ge1 hU_ge1) hU_ge1
        exact Nat.le_mul_of_pos_left U h2
      have hU3_le4 : U * U * U ≤ U ^ 4 := by
        rw [hp4]
        exact Nat.le_mul_of_pos_right (U * U * U) hU_ge1
      have h_m1 : L * ((L + 2) * ((L + L) * (W + 1) + 2 * W + S + 20)) ≤ 4 * 2 ^ (R + 2) * U ^ 4 := by
        have h1 : (L + L) * (W + 1) ≤ 2 * U * 2 ^ (R + 2) := by
          have : L + L ≤ 2 * U := by omega
          exact Nat.mul_le_mul this (by omega)
        have h2 : 2 * W + S + 20 ≤ 2 * 2 ^ (R + 2) * U := by
          have h2W : 2 * W ≤ 2 * 2 ^ (R + 2) := by omega
          have hS20 : S + 20 ≤ U := by omega
          have h12 : 1 ≤ 2 ^ (R + 2) := Nat.one_le_two_pow
          calc 2 * W + S + 20 = 2 * W + (S + 20) := Nat.add_assoc _ _ _
            _ ≤ 2 ^ (R + 2) * 2 + U := Nat.add_le_add (by omega) hS20
            _ ≤ 2 ^ (R + 2) * U + 2 ^ (R + 2) * U :=
                Nat.add_le_add (Nat.mul_le_mul_left _ (by omega : 2 ≤ U))
                  (Nat.le_mul_of_pos_left U h12)
            _ = 2 * 2 ^ (R + 2) * U := by ring
        have h3 : (L + L) * (W + 1) + 2 * W + S + 20 ≤ 4 * 2 ^ (R + 2) * U := by
          calc (L + L) * (W + 1) + 2 * W + S + 20
              = (L + L) * (W + 1) + (2 * W + S + 20) := by omega
            _ ≤ 2 * U * 2 ^ (R + 2) + 2 * 2 ^ (R + 2) * U := Nat.add_le_add h1 h2
            _ = 4 * 2 ^ (R + 2) * U := by ring
        have hL2 : L + 2 ≤ U := by omega
        calc L * ((L + 2) * ((L + L) * (W + 1) + 2 * W + S + 20))
            ≤ U * (U * (4 * 2 ^ (R + 2) * U)) := Nat.mul_le_mul hU.1 (Nat.mul_le_mul hL2 h3)
          _ = 4 * 2 ^ (R + 2) * (U * U * U) := by ring
          _ ≤ 4 * 2 ^ (R + 2) * U ^ 4 := Nat.mul_le_mul_left _ hU3_le4
      have h_mn : m * (n * n * L) * (W + 2) ≤ 2 ^ (4 * R + 2) * U ^ 4 := by
        have hmn : m * (n * n * L) ≤ 2 ^ (3 * R) * U := by
          have hmul : m * (n * n * L) ≤ 2 ^ R * (2 ^ R * 2 ^ R * L) :=
            Nat.mul_le_mul hm (Nat.mul_le_mul (Nat.mul_le_mul hnR hnR) (Nat.le_refl _))
          have hpow : 2 ^ R * (2 ^ R * 2 ^ R * L) = 2 ^ (3 * R) * L := by
            rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add,
              show R + R + R = 3 * R by omega]
          have hLU : 2 ^ (3 * R) * L ≤ 2 ^ (3 * R) * U := Nat.mul_le_mul_left _ hU.1
          exact Nat.le_trans hmul (Nat.le_trans (Nat.le_of_eq hpow) hLU)
        have hp_eq : 2 ^ (3 * R) * 2 ^ (R + 2) = 2 ^ (4 * R + 2) := by
          rw [← Nat.pow_add, show 3 * R + (R + 2) = 4 * R + 2 by omega]
        calc m * (n * n * L) * (W + 2)
            ≤ (2 ^ (3 * R) * U) * 2 ^ (R + 2) := Nat.mul_le_mul hmn hW4
          _ = 2 ^ (4 * R + 2) * U := by rw [← hp_eq]; ring
          _ ≤ 2 ^ (4 * R + 2) * U ^ 4 := Nat.mul_le_mul_left _ hU_le4
      have h_s8 : S + 8 ≤ U ^ 4 := Nat.le_trans (by omega : S + 8 ≤ U) hU_le4
      have h1 : halvingBaseM1Sym W L S + m * (n * n * L) * (W + 2) + 4 ≤
          (4 * 2 ^ (R + 2) + 2 ^ (4 * R + 2) + 1) * U ^ 4 := by
        dsimp only [halvingBaseM1Sym]
        calc L * ((L + 2) * ((L + L) * (W + 1) + 2 * W + S + 20)) + S + 4 +
              m * (n * n * L) * (W + 2) + 4
            = L * ((L + 2) * ((L + L) * (W + 1) + 2 * W + S + 20)) +
              m * (n * n * L) * (W + 2) + (S + 8) := by ring
          _ ≤ 4 * 2 ^ (R + 2) * U ^ 4 + 2 ^ (4 * R + 2) * U ^ 4 + U ^ 4 :=
              Nat.add_le_add (Nat.add_le_add h_m1 h_mn) h_s8
          _ = (4 * 2 ^ (R + 2) + 2 ^ (4 * R + 2) + 1) * U ^ 4 := by ring
      have hK : 4 * 2 ^ (R + 2) + 2 ^ (4 * R + 2) + 1 ≤ (2 ^ (24 * R + 36)) ^ 1 := by
        rw [Nat.pow_one]
        have ha : 4 * 2 ^ (R + 2) = 2 ^ (R + 4) := by
          calc 4 * 2 ^ (R + 2) = 2 ^ 2 * 2 ^ (R + 2) := rfl
            _ = 2 ^ (R + 4) := by rw [← Nat.pow_add, show 2 + (R + 2) = R + 4 by omega]
        have hb : 2 ^ (R + 4) ≤ 2 ^ (24 * R + 34) := Nat.pow_le_pow_right (by decide) (by omega)
        have hc : 2 ^ (4 * R + 2) ≤ 2 ^ (24 * R + 34) := Nat.pow_le_pow_right (by decide) (by omega)
        have h1p : 1 ≤ 2 ^ (24 * R + 34) := Nat.one_le_two_pow
        have h4 : 2 ^ (24 * R + 36) = 4 * 2 ^ (24 * R + 34) := by
          calc 2 ^ (24 * R + 36) = 2 ^ (2 + (24 * R + 34)) := by congr 1; omega
            _ = 2 ^ 2 * 2 ^ (24 * R + 34) := Nat.pow_add _ _ _
            _ = 4 * 2 ^ (24 * R + 34) := rfl
        omega
      exact Nat.le_trans h1 (Nat.mul_le_mul_right _ hK)
  | succ t ih =>
      dsimp only [halvingSymBound]
      let U := L + S + 32
      let L' := n * n * L
      let W' := W + 1
      let S' := halvingSideCap n m W L S
      let U' := L' + S' + 32
      let U'' := L' + S + 32
      have hLn : 1 ≤ L' := Nat.mul_pos (by nlinarith) hL
      have hSn : 1 ≤ S' := by dsimp only [S', halvingSideCap]; omega
      have hW't : W' + t ≤ R + 2 := by dsimp only [W']; omega
      have hIH1 := ih hLn hSn hW't
      have hIH2 := ih hLn hS hW't
      have hW4 : W + 2 ≤ 2 ^ (R + 2) := Nat.le_trans (by omega) (hpow4 R)
      have hnn : n * n ≤ 2 ^ (2 * R) := by
        calc n * n ≤ 2 ^ R * 2 ^ R := Nat.mul_le_mul hnR hnR
          _ = 2 ^ (2 * R) := by rw [← Nat.pow_add, Nat.two_mul]
      have hmnL : m * (n * n * L) ≤ 2 ^ (3 * R) * L := by
        calc m * (n * n * L) ≤ 2 ^ R * (2 ^ (2 * R) * L) :=
              Nat.mul_le_mul hm (Nat.mul_le_mul_right L hnn)
          _ = 2 ^ (3 * R) * L := by
              rw [← Nat.mul_assoc, ← Nat.pow_add, show R + 2 * R = 3 * R by omega]
      have hS'_le : S' ≤ 2 ^ (4 * R + 3) * U := by
        dsimp only [S', halvingSideCap]
        have h1 : m * (n * n * L) * (W + 2) ≤ 2 ^ (4 * R + 2) * L := by
          calc m * (n * n * L) * (W + 2) ≤ (2 ^ (3 * R) * L) * 2 ^ (R + 2) :=
                Nat.mul_le_mul hmnL hW4
            _ = (2 ^ (3 * R) * 2 ^ (R + 2)) * L := by ring
            _ = 2 ^ (4 * R + 2) * L := by rw [← Nat.pow_add, show 3 * R + (R + 2) = 4 * R + 2 by omega]
        have h1p : 1 ≤ 2 ^ (4 * R + 2) := Nat.one_le_two_pow
        have hmulL : 2 ^ (4 * R + 2) * L ≤ 2 ^ (4 * R + 2) * U := Nat.mul_le_mul_left _ (by omega)
        have hmulS : 2 + S ≤ 2 ^ (4 * R + 2) * U :=
          Nat.le_trans (by omega : 2 + S ≤ U) (Nat.le_mul_of_pos_left U h1p)
        calc m * (n * n * L) * (W + 2) + 2 + S
            = m * (n * n * L) * (W + 2) + (2 + S) := Nat.add_assoc _ _ _
          _ ≤ 2 ^ (4 * R + 2) * U + 2 ^ (4 * R + 2) * U :=
              Nat.add_le_add (Nat.le_trans h1 hmulL) hmulS
          _ = 2 ^ (4 * R + 3) * U := two_pow_add_self_mul (by omega)
      have hU'_le : U' ≤ 2 ^ (4 * R + 4) * U := by
        dsimp only [U', L']
        have h2p : 2 ^ (2 * R) ≤ 2 ^ (4 * R + 2) := Nat.pow_le_pow_right (by decide) (by omega)
        have hL' : n * n * L ≤ 2 ^ (4 * R + 2) * U :=
          Nat.le_trans (Nat.mul_le_mul_left _ (by omega : L ≤ U))
            (Nat.le_trans (Nat.mul_le_mul_right U hnn) (Nat.mul_le_mul_right U h2p))
        have h1p : 1 ≤ 2 ^ (4 * R + 2) := Nat.one_le_two_pow
        have h32 : 32 ≤ 2 ^ (4 * R + 2) * U :=
          Nat.le_trans (by omega : 32 ≤ U) (Nat.le_mul_of_pos_left U h1p)
        have hL'32 : n * n * L + 32 ≤ 2 ^ (4 * R + 3) * U := by
          calc n * n * L + 32 ≤ 2 ^ (4 * R + 2) * U + 2 ^ (4 * R + 2) * U :=
                Nat.add_le_add hL' h32
            _ = 2 ^ (4 * R + 3) * U := two_pow_add_self_mul (by omega)
        calc n * n * L + S' + 32 = (n * n * L + 32) + S' := by ring
          _ ≤ 2 ^ (4 * R + 3) * U + 2 ^ (4 * R + 3) * U := Nat.add_le_add hL'32 hS'_le
          _ = 2 ^ (4 * R + 4) * U := two_pow_add_self_mul (by omega)
      have hU''_le : U'' ≤ U' := by
        dsimp only [U'', U', S', halvingSideCap]; omega
      have hU'4 : U' ^ 4 ≤ 2 ^ (16 * R + 16) * U ^ 4 := by
        calc U' ^ 4 ≤ (2 ^ (4 * R + 4) * U) ^ 4 := Nat.pow_le_pow_left hU'_le 4
          _ = (2 ^ (4 * R + 4)) ^ 4 * U ^ 4 := by rw [Nat.mul_pow]
          _ = 2 ^ (16 * R + 16) * U ^ 4 := by
              rw [← Nat.pow_mul, show (4 * R + 4) * 4 = 16 * R + 16 by omega]
      have hU''4 : U'' ^ 4 ≤ 2 ^ (16 * R + 16) * U ^ 4 :=
        Nat.le_trans (Nat.pow_le_pow_left hU''_le 4) hU'4
      have hp4 : U ^ 4 = U * U * U * U := by ring
      have hU32 : 32 ≤ U := by omega
      have hU_ge1 : 1 ≤ U := by omega
      have hU2_pos : 1 ≤ U * U := Nat.mul_pos hU_ge1 hU_ge1
      have hU3_pos : 1 ≤ U * U * U := Nat.mul_pos hU2_pos hU_ge1
      have hU_le4 : U ≤ U ^ 4 := by rw [hp4]; exact Nat.le_mul_of_pos_left U hU3_pos
      have hU2_le4 : U ^ 2 ≤ U ^ 4 := by
        rw [hp4, Nat.pow_two]
        calc U * U = (U * U) * 1 := (Nat.mul_one _).symm
          _ ≤ (U * U) * (U * U) := Nat.mul_le_mul_left _ hU2_pos
          _ = U * U * U * U := by ring
      have hU3_le4 : U * U * U ≤ U ^ 4 := by
        rw [hp4]; exact Nat.le_mul_of_pos_right (U * U * U) hU_ge1
      have h16_le4 : 16 ≤ U ^ 4 := Nat.le_trans (by omega) hU_le4
      have hbase_le : halvingBaseM1Sym W L S ≤ 2 ^ (R + 5) * U ^ 4 := by
        dsimp only [halvingBaseM1Sym]
        have h1p : 1 ≤ 2 ^ (R + 2) := Nat.one_le_two_pow
        have ha1 : (L + L) * (W + 1) ≤ 2 * U * 2 ^ (R + 2) :=
          Nat.mul_le_mul (by omega) (by omega)
        have hb1 : 2 * W + S + 20 ≤ 2 * 2 ^ (R + 2) * U := by
          calc 2 * W + S + 20 = 2 * W + (S + 20) := Nat.add_assoc _ _ _
            _ ≤ 2 ^ (R + 2) * 2 + U := Nat.add_le_add (by omega) (by omega)
            _ ≤ 2 ^ (R + 2) * U + 2 ^ (R + 2) * U :=
                Nat.add_le_add (Nat.mul_le_mul_left _ (by omega : 2 ≤ U))
                  (Nat.le_mul_of_pos_left U h1p)
            _ = 2 * 2 ^ (R + 2) * U := by ring
        have h1 : (L + L) * (W + 1) + 2 * W + S + 20 ≤ 4 * 2 ^ (R + 2) * U := by
          calc (L + L) * (W + 1) + 2 * W + S + 20
              = (L + L) * (W + 1) + (2 * W + S + 20) := by omega
            _ ≤ 2 * U * 2 ^ (R + 2) + 2 * 2 ^ (R + 2) * U := Nat.add_le_add ha1 hb1
            _ = 4 * 2 ^ (R + 2) * U := by ring
        have h2 : L * ((L + 2) * ((L + L) * (W + 1) + 2 * W + S + 20)) ≤ 4 * 2 ^ (R + 2) * U ^ 4 := by
          calc L * ((L + 2) * ((L + L) * (W + 1) + 2 * W + S + 20))
              ≤ U * (U * (4 * 2 ^ (R + 2) * U)) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) h1)
            _ = 4 * 2 ^ (R + 2) * (U * U * U) := by ring
            _ ≤ 4 * 2 ^ (R + 2) * U ^ 4 := Nat.mul_le_mul_left _ hU3_le4
        have h3 : S + 4 ≤ U ^ 4 := Nat.le_trans (by omega : S + 4 ≤ U) hU_le4
        have h4 : 4 * 2 ^ (R + 2) = 2 ^ (R + 4) := by
          calc 4 * 2 ^ (R + 2) = 2 ^ 2 * 2 ^ (R + 2) := rfl
            _ = 2 ^ (R + 4) := by rw [← Nat.pow_add, show 2 + (R + 2) = R + 4 by omega]
        have h14 : 1 ≤ 2 ^ (R + 4) := Nat.one_le_two_pow
        calc L * ((L + 2) * ((L + L) * (W + 1) + 2 * W + S + 20)) + S + 4
            = L * ((L + 2) * ((L + L) * (W + 1) + 2 * W + S + 20)) + (S + 4) := Nat.add_assoc _ _ _
          _ ≤ 2 ^ (R + 4) * U ^ 4 + 2 ^ (R + 4) * U ^ 4 :=
              Nat.add_le_add (by rw [← h4]; exact h2) (Nat.le_trans h3 (Nat.le_mul_of_pos_left _ h14))
          _ = 2 ^ (R + 5) * U ^ 4 := two_pow_add_self_mul (by omega)
      have hbuild_le : halvingBuildYCost n m W L S ≤ 2 ^ (6 * R + 12) * U ^ 4 := by
        dsimp only [halvingBuildYCost, composeSideSym]
        have hmL1 : m * L + 1 ≤ 2 ^ (R + 1) * U := by
          have ha : m * L ≤ 2 ^ R * U := Nat.mul_le_mul hm (by omega)
          have hb : 1 ≤ 2 ^ R * U := Nat.le_trans hU_ge1 (Nat.le_mul_of_pos_left U Nat.one_le_two_pow)
          calc m * L + 1 ≤ 2 ^ R * U + 2 ^ R * U := Nat.add_le_add ha hb
            _ = 2 ^ (R + 1) * U := two_pow_add_self_mul rfl
        have hmln : m * L + n * m * L + n ≤ 2 ^ (2 * R + 2) * U := by
          have ha : m * L ≤ 2 ^ (2 * R) * U := Nat.le_trans (Nat.mul_le_mul hm (by omega))
            (Nat.mul_le_mul_right U (Nat.pow_le_pow_right (by decide) (by omega)))
          have hb : n * m * L ≤ 2 ^ (2 * R) * U := by
            calc n * m * L ≤ 2 ^ R * 2 ^ R * U := Nat.mul_le_mul (Nat.mul_le_mul hnR hm) (by omega)
              _ = 2 ^ (2 * R) * U := by rw [← Nat.pow_add, Nat.two_mul]
          have hc : n ≤ 2 ^ (2 * R) * U := Nat.le_trans hnR
            (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.le_mul_of_pos_right _ hU_ge1))
          have h4p : 2 ^ (2 * R + 2) * U = 4 * (2 ^ (2 * R) * U) := by
            rw [show 2 ^ (2 * R + 2) = 4 * 2 ^ (2 * R) by
              calc 2 ^ (2 * R + 2) = 2 ^ (2 + 2 * R) := by congr 1; omega
                _ = 2 ^ 2 * 2 ^ (2 * R) := Nat.pow_add _ _ _
                _ = 4 * 2 ^ (2 * R) := rfl]
            ring
          omega
        have hcomp_in : (m * L + n * m * L + n) * (W + 2) + 2 * S + 16 ≤ 2 ^ (3 * R + 5) * U := by
          have h1 : (m * L + n * m * L + n) * (W + 2) ≤ 2 ^ (3 * R + 4) * U := by
            calc (m * L + n * m * L + n) * (W + 2)
                ≤ (2 ^ (2 * R + 2) * U) * 2 ^ (R + 2) := Nat.mul_le_mul hmln hW4
              _ = (2 ^ (2 * R + 2) * 2 ^ (R + 2)) * U := by ring
              _ = 2 ^ (3 * R + 4) * U := by
                  rw [← Nat.pow_add, show 2 * R + 2 + (R + 2) = 3 * R + 4 by omega]
          have h2p : 2 ≤ 2 ^ (3 * R + 4) := Nat.le_trans (by decide : 2 ≤ 2 ^ 4)
            (Nat.pow_le_pow_right (by decide) (by omega))
          have h2 : 2 * S + 16 ≤ 2 ^ (3 * R + 4) * U :=
            Nat.le_trans (by omega : 2 * S + 16 ≤ 2 * U) (Nat.mul_le_mul_right U h2p)
          calc (m * L + n * m * L + n) * (W + 2) + 2 * S + 16
              = (m * L + n * m * L + n) * (W + 2) + (2 * S + 16) := Nat.add_assoc _ _ _
            _ ≤ 2 ^ (3 * R + 4) * U + 2 ^ (3 * R + 4) * U := Nat.add_le_add h1 h2
            _ = 2 ^ (3 * R + 5) * U := two_pow_add_self_mul (by omega)
        have hcs : 2 * ((m * L + 1) * ((m * L + n * m * L + n) * (W + 2) + 2 * S + 16)) ≤
            2 ^ (4 * R + 7) * U ^ 2 := by
          have hm1 := Nat.mul_le_mul hmL1 hcomp_in
          have hp : 2 ^ (R + 1) * 2 ^ (3 * R + 5) = 2 ^ (4 * R + 6) := by
            rw [← Nat.pow_add, show R + 1 + (3 * R + 5) = 4 * R + 6 by omega]
          have hpow7 : 2 * 2 ^ (4 * R + 6) = 2 ^ (4 * R + 7) := (two_pow_mul_eq (by omega)).symm
          calc 2 * ((m * L + 1) * ((m * L + n * m * L + n) * (W + 2) + 2 * S + 16))
              ≤ 2 * ((2 ^ (R + 1) * U) * (2 ^ (3 * R + 5) * U)) := Nat.mul_le_mul_left 2 hm1
            _ = 2 * ((2 ^ (R + 1) * 2 ^ (3 * R + 5)) * (U * U)) := by ring
            _ = (2 * 2 ^ (4 * R + 6)) * U ^ 2 := by rw [hp, Nat.pow_two]; ring
            _ = 2 ^ (4 * R + 7) * U ^ 2 := by rw [hpow7]
        have hnc : (n + 1) * (2 * ((m * L + 1) * ((m * L + n * m * L + n) * (W + 2) + 2 * S + 16))) ≤
            2 ^ (5 * R + 9) * U ^ 4 := by
          have hn2 : n + 1 ≤ 2 ^ (R + 2) := by
            have : 1 ≤ 2 ^ R := Nat.one_le_two_pow; rw [Nat.pow_succ, Nat.pow_succ]; omega
          have hm1 := Nat.mul_le_mul hn2 hcs
          have hp : 2 ^ (R + 2) * 2 ^ (4 * R + 7) = 2 ^ (5 * R + 9) := by
            rw [← Nat.pow_add, show R + 2 + (4 * R + 7) = 5 * R + 9 by omega]
          calc _ ≤ 2 ^ (R + 2) * (2 ^ (4 * R + 7) * U ^ 2) := hm1
            _ = 2 ^ (5 * R + 9) * U ^ 2 := by rw [← Nat.mul_assoc, hp]
            _ ≤ 2 ^ (5 * R + 9) * U ^ 4 := Nat.mul_le_mul_left _ hU2_le4
        have hm_mnL : m * (n * n * L) * (W + 2) ≤ 2 ^ (4 * R + 2) * U ^ 4 := by
          calc m * (n * n * L) * (W + 2) ≤ (2 ^ (3 * R) * L) * 2 ^ (R + 2) := Nat.mul_le_mul hmnL hW4
            _ ≤ (2 ^ (3 * R) * U) * 2 ^ (R + 2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
            _ = (2 ^ (3 * R) * 2 ^ (R + 2)) * U := by ring
            _ ≤ 2 ^ (4 * R + 2) * U ^ 4 := by
                rw [← Nat.pow_add, show 3 * R + (R + 2) = 4 * R + 2 by omega]
                exact Nat.mul_le_mul_left _ hU_le4
        have htail_y : 2 * n + 1 + (2 * n + S + 4) + (S' + m * (n * n * L) * (W + 2) + 4) ≤
            2 ^ (4 * R + 6) * U ^ 4 := by
          have hS'4 : S' ≤ 2 ^ (4 * R + 3) * U ^ 4 :=
            Nat.le_trans hS'_le (Nat.mul_le_mul_left _ hU_le4)
          have h4eq : 4 * n ≤ 2 ^ (R + 3) := by
            have h1 : 4 * n ≤ 4 * 2 ^ R := by omega
            have h2 : 4 * 2 ^ R ≤ 2 ^ (R + 3) := by
              calc 4 * 2 ^ R = 2 ^ 2 * 2 ^ R := rfl
                _ = 2 ^ (2 + R) := (Nat.pow_add _ _ _).symm
                _ ≤ 2 ^ (R + 3) := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          have h1p : 1 ≤ 2 ^ (4 * R + 3) := Nat.one_le_two_pow
          have h2p : 2 ^ (R + 3) ≤ 2 ^ (4 * R + 3) := Nat.pow_le_pow_right (by decide) (by omega)
          have hU_mul1 : 2 ^ (R + 3) ≤ 2 ^ (4 * R + 3) * U ^ 4 :=
            Nat.le_trans h2p (Nat.le_mul_of_pos_right _ (by omega))
          have hU_mul2 : U ≤ 2 ^ (4 * R + 3) * U ^ 4 :=
            Nat.le_trans hU_le4 (Nat.le_mul_of_pos_left _ h1p)
          have h4n : 4 * n + (S + 9) ≤ 2 ^ (4 * R + 4) * U ^ 4 := by
            calc 4 * n + (S + 9) ≤ 2 ^ (R + 3) + U := Nat.add_le_add h4eq (by omega)
              _ ≤ 2 ^ (4 * R + 3) * U ^ 4 + 2 ^ (4 * R + 3) * U ^ 4 := Nat.add_le_add hU_mul1 hU_mul2
              _ = 2 ^ (4 * R + 4) * U ^ 4 := two_pow_add_self_mul (by omega)
          have hm_mnL4 : m * (n * n * L) * (W + 2) ≤ 2 ^ (4 * R + 3) * U ^ 4 :=
            Nat.le_trans hm_mnL (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
          have htail2 : S' + m * (n * n * L) * (W + 2) ≤ 2 ^ (4 * R + 4) * U ^ 4 := by
            calc S' + m * (n * n * L) * (W + 2)
                ≤ 2 ^ (4 * R + 3) * U ^ 4 + 2 ^ (4 * R + 3) * U ^ 4 := Nat.add_le_add hS'4 hm_mnL4
              _ = 2 ^ (4 * R + 4) * U ^ 4 := two_pow_add_self_mul (by omega)
          calc 2 * n + 1 + (2 * n + S + 4) + (S' + m * (n * n * L) * (W + 2) + 4)
              = (4 * n + (S + 9)) + (S' + m * (n * n * L) * (W + 2)) := by ring
            _ ≤ 2 ^ (4 * R + 4) * U ^ 4 + 2 ^ (4 * R + 4) * U ^ 4 := Nat.add_le_add h4n htail2
            _ = 2 ^ (4 * R + 5) * U ^ 4 := two_pow_add_self_mul (by omega)
            _ ≤ 2 ^ (4 * R + 6) * U ^ 4 :=
                Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
        have pA : 2 ^ (5 * R + 9) ≤ 2 ^ (6 * R + 11) := Nat.pow_le_pow_right (by decide) (by omega)
        have pB : 2 ^ (4 * R + 6) ≤ 2 ^ (6 * R + 11) := Nat.pow_le_pow_right (by decide) (by omega)
        have hA : (n + 1) * (2 * ((m * L + 1) * ((m * L + n * m * L + n) * (W + 2) + 2 * S + 16))) ≤
            2 ^ (6 * R + 11) * U ^ 4 := Nat.le_trans hnc (Nat.mul_le_mul_right _ pA)
        have hB : 2 * n + 1 + (2 * n + S + 4) + (S' + m * (n * n * L) * (W + 2) + 4) ≤
            2 ^ (6 * R + 11) * U ^ 4 := Nat.le_trans htail_y (Nat.mul_le_mul_right _ pB)
        calc (n + 1) * (2 * ((m * L + 1) * ((m * L + n * m * L + n) * (W + 2) + 2 * S + 16))) +
              2 * n + 1 + (2 * n + S + 4) + (halvingSideCap n m W L S + m * (n * n * L) * (W + 2) + 4)
            = (n + 1) * (2 * ((m * L + 1) * ((m * L + n * m * L + n) * (W + 2) + 2 * S + 16))) +
              (2 * n + 1 + (2 * n + S + 4) + (S' + m * (n * n * L) * (W + 2) + 4)) := by
                dsimp only [S']; ring
          _ ≤ 2 ^ (6 * R + 11) * U ^ 4 + 2 ^ (6 * R + 11) * U ^ 4 := Nat.add_le_add hA hB
          _ = 2 ^ (6 * R + 12) * U ^ 4 := two_pow_add_self_mul (by omega)
      let K := 2 ^ (24 * R + 36)
      have hK_ge1 : 1 ≤ K ^ (t + 1) := Nat.one_le_pow _ _ Nat.one_le_two_pow
      have hny : n * (n * halvingBuildYCost n m W L S) ≤ 2 ^ (8 * R + 12) * U ^ 4 := by
        have hmul := Nat.mul_le_mul hnn hbuild_le
        have hp : 2 ^ (2 * R) * 2 ^ (6 * R + 12) = 2 ^ (8 * R + 12) := by
          rw [← Nat.pow_add, show 2 * R + (6 * R + 12) = 8 * R + 12 by omega]
        calc n * (n * halvingBuildYCost n m W L S) = (n * n) * halvingBuildYCost n m W L S := by ring
          _ ≤ 2 ^ (2 * R) * (2 ^ (6 * R + 12) * U ^ 4) := hmul
          _ = 2 ^ (8 * R + 12) * U ^ 4 := by rw [← Nat.mul_assoc, hp]
      have hih_tot : n * halvingSymBound n t m W' L' S' + halvingSymBound n t m W' L' S ≤
          2 ^ (17 * R + 19) * (K ^ (t + 1) * U ^ 4) := by
        have hn1 : n + 1 ≤ 2 ^ (R + 2) := by
          have : 1 ≤ 2 ^ R := Nat.one_le_two_pow; rw [Nat.pow_succ, Nat.pow_succ]; omega
        have hsum : n * (K ^ (t + 1) * U' ^ 4) + K ^ (t + 1) * U'' ^ 4 ≤
            (n + 1) * (K ^ (t + 1) * (2 ^ (16 * R + 16) * U ^ 4)) := by
          have h1 := Nat.mul_le_mul_left n (Nat.mul_le_mul_left (K ^ (t + 1)) hU'4)
          have h2 := Nat.mul_le_mul_left (K ^ (t + 1)) hU''4
          rw [Nat.add_mul, Nat.one_mul]
          exact Nat.add_le_add h1 h2
        have hstep1 : n * halvingSymBound n t m W' L' S' + halvingSymBound n t m W' L' S ≤
            (n + 1) * (K ^ (t + 1) * (2 ^ (16 * R + 16) * U ^ 4)) :=
          Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left n hIH1) hIH2) hsum
        have hp : 2 ^ (R + 2) * 2 ^ (16 * R + 16) = 2 ^ (17 * R + 18) := by
          rw [← Nat.pow_add, show R + 2 + (16 * R + 16) = 17 * R + 18 by omega]
        have hp2 : 2 ^ (17 * R + 18) ≤ 2 ^ (17 * R + 19) := Nat.pow_le_pow_right (by decide) (by omega)
        calc _ ≤ 2 ^ (R + 2) * (K ^ (t + 1) * (2 ^ (16 * R + 16) * U ^ 4)) :=
              Nat.le_trans hstep1 (Nat.mul_le_mul_right _ hn1)
          _ = 2 ^ (17 * R + 18) * (K ^ (t + 1) * U ^ 4) := by
              calc 2 ^ (R + 2) * (K ^ (t + 1) * (2 ^ (16 * R + 16) * U ^ 4))
                  = (2 ^ (R + 2) * 2 ^ (16 * R + 16)) * (K ^ (t + 1) * U ^ 4) := by ring
                _ = 2 ^ (17 * R + 18) * (K ^ (t + 1) * U ^ 4) := by rw [hp]
          _ ≤ 2 ^ (17 * R + 19) * (K ^ (t + 1) * U ^ 4) := Nat.mul_le_mul_right _ hp2
      have hnon : halvingBaseM1Sym W L S + n * (n * halvingBuildYCost n m W L S) + 16 ≤
          2 ^ (8 * R + 14) * (K ^ (t + 1) * U ^ 4) := by
        have p1 : 2 ^ (R + 5) ≤ 2 ^ (8 * R + 12) := Nat.pow_le_pow_right (by decide) (by omega)
        have hbase_big : halvingBaseM1Sym W L S ≤ 2 ^ (8 * R + 12) * U ^ 4 :=
          Nat.le_trans hbase_le (Nat.mul_le_mul_right _ p1)
        have h16_big : 16 ≤ 2 ^ (8 * R + 12) * U ^ 4 :=
          Nat.le_trans h16_le4 (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow)
        have h1 : halvingBaseM1Sym W L S + n * (n * halvingBuildYCost n m W L S) + 16 ≤
            2 ^ (8 * R + 14) * U ^ 4 := by
          calc halvingBaseM1Sym W L S + n * (n * halvingBuildYCost n m W L S) + 16
              ≤ (2 ^ (8 * R + 12) * U ^ 4 + 2 ^ (8 * R + 12) * U ^ 4) + 2 ^ (8 * R + 12) * U ^ 4 :=
                Nat.add_le_add (Nat.add_le_add hbase_big hny) h16_big
            _ = 2 ^ (8 * R + 13) * U ^ 4 + 2 ^ (8 * R + 12) * U ^ 4 := by
                rw [two_pow_add_self_mul (a := 8 * R + 12) (b := 8 * R + 13) (by omega)]
            _ ≤ 2 ^ (8 * R + 13) * U ^ 4 + 2 ^ (8 * R + 13) * U ^ 4 :=
                Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))) _
            _ = 2 ^ (8 * R + 14) * U ^ 4 :=
                two_pow_add_self_mul (a := 8 * R + 13) (b := 8 * R + 14) (by omega)
        calc halvingBaseM1Sym W L S + n * (n * halvingBuildYCost n m W L S) + 16
            ≤ 2 ^ (8 * R + 14) * U ^ 4 := h1
          _ ≤ 2 ^ (8 * R + 14) * (K ^ (t + 1) * U ^ 4) :=
              Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hK_ge1)
      have htot : halvingBaseM1Sym W L S +
          n * (n * halvingBuildYCost n m W L S + halvingSymBound n t m W' L' S') +
          halvingSymBound n t m W' L' S + 16 ≤
          (2 ^ (8 * R + 14) + 2 ^ (17 * R + 19)) * (K ^ (t + 1) * U ^ 4) := by
        calc halvingBaseM1Sym W L S +
              n * (n * halvingBuildYCost n m W L S + halvingSymBound n t m W' L' S') +
              halvingSymBound n t m W' L' S + 16
            = (halvingBaseM1Sym W L S + n * (n * halvingBuildYCost n m W L S) + 16) +
              (n * halvingSymBound n t m W' L' S' + halvingSymBound n t m W' L' S) := by ring
          _ ≤ 2 ^ (8 * R + 14) * (K ^ (t + 1) * U ^ 4) + 2 ^ (17 * R + 19) * (K ^ (t + 1) * U ^ 4) :=
              Nat.add_le_add hnon hih_tot
          _ = (2 ^ (8 * R + 14) + 2 ^ (17 * R + 19)) * (K ^ (t + 1) * U ^ 4) := by rw [← Nat.add_mul]
      have hsumK : 2 ^ (8 * R + 14) + 2 ^ (17 * R + 19) ≤ K := by
        dsimp only [K]
        have ha : 2 ^ (8 * R + 14) ≤ 2 ^ (17 * R + 19) := Nat.pow_le_pow_right (by decide) (by omega)
        calc 2 ^ (8 * R + 14) + 2 ^ (17 * R + 19)
            ≤ 2 ^ (17 * R + 19) + 2 ^ (17 * R + 19) := Nat.add_le_add_right ha _
          _ = 2 ^ (17 * R + 20) := two_pow_add_self_eq (by omega)
          _ ≤ 2 ^ (24 * R + 36) := Nat.pow_le_pow_right (by decide) (by omega)
      calc _ ≤ (2 ^ (8 * R + 14) + 2 ^ (17 * R + 19)) * (K ^ (t + 1) * U ^ 4) := htot
        _ ≤ K * (K ^ (t + 1) * U ^ 4) := Nat.mul_le_mul_right _ hsumK
        _ = (K ^ (t + 1) * K) * U ^ 4 := by ring
        _ = K ^ (t + 2) * U ^ 4 := by rw [← Nat.pow_succ]

/-- Accumulator loop deriving root left-split lines from pre-built `basePosDNFRel` lines. -/
def halvingBuildRootY {n mid m₂ k : Nat} (hn : 2 ≤ n) (hk : 1 ≤ k) (hmid : mid ≤ n)
    (hm2 : ∀ j : Fin m₂, mid + j.val < n)
    (hsplit : ∀ j : Fin n, j.val < mid ∨ ∃ j₂ : Fin m₂, mid + j₂.val = j.val)
    (baseH : Fin n → Fin n → Fin n → PosDNF (n * n * n))
    (hbase_def : ∀ x y j, baseH x y j = basePosDNFRel (n * n) n (pairSq n x y) j)
    (rootRight : Fin n → Fin m₂ → PosDNF (n * n * n))
    (hright_def : ∀ x j, rootRight x j = (List.finRange n).flatMap fun y =>
      baseH x y ⟨mid + j.val, hm2 j⟩)
    (x : Fin n) (side' : ResKDNF (n * n * n))
    (hside'_def : side' = posDNFToResK ((List.finRange m₂).flatMap (rootRight x)) ++ [])
    (hside'_k : isKDNF k side' = true) (hS' : dnfSize side' ≤ n * n * 3 + 4)
    (idxBase : Fin (n * n) → Nat) :
    ∀ (ys : List (Fin n)) (b0 : ResKBuilder k (wphpSurplusCNF (n * n) n)),
      (∀ u, b0.derived[idxBase u]? =
        some (posDNFToResK ((List.finRange n).flatMap (basePosDNFRel (n * n) n u)) ++ [])) →
      ∀ (iMap : Fin n → Nat),
      (∀ y, y ∉ ys → b0.derived[iMap y]? =
        some (posDNFToResK ((List.finRange mid).flatMap
          (halvingSplitLeft (baseH x) mid hmid y)) ++ side')) →
      ResKHypsExt b0
        (fun b1 iOut =>
          (∀ u, b1.derived[idxBase u]? =
            some (posDNFToResK ((List.finRange n).flatMap (basePosDNFRel (n * n) n u)) ++ [])) ∧
          (∀ y, b1.derived[iOut y]? =
            some (posDNFToResK ((List.finRange mid).flatMap
              (halvingSplitLeft (baseH x) mid hmid y)) ++ side')))
        ys.length (ys.length * (n * n * 3 + n * 2 + 6))
  | [], b0, hbase0, iMap, him =>
      { builder := b0
        ext := []
        idxOut := iMap
        steps_eq := (List.append_nil _).symm
        ext_len := by simp
        ext_sym := Nat.zero_le _
        prop := ⟨hbase0, fun y => him y (fun hm => nomatch hm)⟩ }
  | y :: yr, b0, hbase0, iMap, him =>
      let target := posDNFToResK ((List.finRange mid).flatMap
        (halvingSplitLeft (baseH x) mid hmid y)) ++ side'
      have htgt_k : isKDNF k target = true := by
        refine pww_isKDNF_append (isKDNF_posDNFToResK _ fun s hs => ?_) hside'_k
        obtain ⟨j, _, hsj⟩ := List.mem_flatMap.mp hs
        dsimp only [halvingSplitLeft] at hsj
        rw [hbase_def] at hsj
        obtain rfl := List.mem_singleton.mp hsj
        exact hk
      let st : ResKStep (n * n * n) := .weaken (idxBase (pairSq n x y)) target
      have hsv : st.isValid k (wphpSurplusCNF (n * n) n) b0.derived = true := by
        dsimp only [st, ResKStep.isValid]
        rw [hbase0 (pairSq n x y), Bool.and_eq_true, List.all_eq_true]
        refine ⟨htgt_k, fun term hterm => ?_⟩
        rw [List.any_eq_true]
        refine ⟨term, ?_, pww_termSubBool_self term⟩
        rw [List.append_nil] at hterm
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hterm
        obtain ⟨j, _, htj⟩ := List.mem_flatMap.mp ht
        rcases hsplit j with hlt | ⟨j₂, hj2⟩
        · refine List.mem_append_left side' (List.mem_map_of_mem ?_)
          refine List.mem_flatMap.mpr ⟨⟨j.val, hlt⟩, List.mem_finRange _, ?_⟩
          dsimp only [halvingSplitLeft]
          rw [hbase_def]
          exact htj
        · refine List.mem_append_right _ ?_
          rw [hside'_def]
          refine List.mem_append_left [] (List.mem_map_of_mem ?_)
          refine List.mem_flatMap.mpr ⟨j₂, List.mem_finRange j₂, ?_⟩
          rw [hright_def]
          refine List.mem_flatMap.mpr ⟨y, List.mem_finRange y, ?_⟩
          rw [hbase_def]
          have heqj : (⟨mid + j₂.val, hm2 j₂⟩ : Fin n) = j := Fin.ext hj2
          rwa [heqj]
      have hsym : dnfSize st.dnf ≤ n * n * 3 + n * 2 + 6 := by
        dsimp only [st, ResKStep.dnf, target]
        have ha := pww_dnfSize_append_le
          (posDNFToResK ((List.finRange mid).flatMap (halvingSplitLeft (baseH x) mid hmid y))) side'
        have hb := dnfSize_posDNFToResK_le (W := 1)
          ((List.finRange mid).flatMap (halvingSplitLeft (baseH x) mid hmid y))
          fun s hs => by
            obtain ⟨j, _, hsj⟩ := List.mem_flatMap.mp hs
            dsimp only [halvingSplitLeft] at hsj
            rw [hbase_def] at hsj
            obtain rfl := List.mem_singleton.mp hsj
            exact Nat.le_refl 1
        have hlen : ((List.finRange mid).flatMap (halvingSplitLeft (baseH x) mid hmid y)).length ≤ mid := by
          refine Nat.le_trans (wphp_flatMap_length_le_of (List.finRange mid) _ 1 fun j _ => ?_) ?_
          · dsimp only [halvingSplitLeft]; rw [hbase_def]; exact Nat.le_refl 1
          · rw [List.length_finRange, Nat.mul_one]
        have hm2_le : ((List.finRange mid).flatMap (halvingSplitLeft (baseH x) mid hmid y)).length * 2 ≤
            n * 2 := Nat.mul_le_mul_right 2 (Nat.le_trans hlen hmid)
        omega
      let rW := (ResKExt.ofPush b0 st hsv).relax (Nat.le_refl 1) hsym
      let iMap' : Fin n → Nat := fun z => if z = y then rW.idx else iMap z
      have him' : ∀ z, z ∉ yr → rW.builder.derived[iMap' z]? =
          some (posDNFToResK ((List.finRange mid).flatMap
            (halvingSplitLeft (baseH x) mid hmid z)) ++ side') := by
        intro z hz
        dsimp only [iMap']
        by_cases hzy : z = y
        · subst hzy; simp only [ite_true]; exact rW.derived_eq
        · simp only [hzy, ite_false]
          refine rW.liftIdx (him z fun hmem => ?_)
          rcases List.mem_cons.mp hmem with rfl | hr
          · exact hzy rfl
          · exact hz hr
      let recRes := halvingBuildRootY hn hk hmid hm2 hsplit baseH hbase_def rootRight hright_def
        x side' hside'_def hside'_k hS' idxBase yr rW.builder
        (fun u => rW.liftIdx (hbase0 u)) iMap' him'
      { builder := recRes.builder
        ext := rW.ext ++ recRes.ext
        idxOut := recRes.idxOut
        steps_eq := by rw [recRes.steps_eq, rW.steps_eq, List.append_assoc]
        ext_len := by
          calc (rW.ext ++ recRes.ext).length
              = rW.ext.length + recRes.ext.length := List.length_append
            _ ≤ 1 + yr.length := Nat.add_le_add rW.ext_len recRes.ext_len
            _ = (y :: yr).length := by rw [List.length_cons, Nat.add_comm]
        ext_sym := by
          change resKStepsSymbolSize (rW.ext ++ recRes.ext) ≤
              (yr.length + 1) * (n * n * 3 + n * 2 + 6)
          calc resKStepsSymbolSize (rW.ext ++ recRes.ext)
              = resKStepsSymbolSize rW.ext + resKStepsSymbolSize recRes.ext :=
                WeakPigeonholeComposition.resKStepsSymbolSize_append rW.ext recRes.ext
            _ ≤ (n * n * 3 + n * 2 + 6) + yr.length * (n * n * 3 + n * 2 + 6) :=
                Nat.add_le_add rW.ext_sym recRes.ext_sym
            _ = (yr.length + 1) * (n * n * 3 + n * 2 + 6) := by ring
        prop := recRes.prop }

/-- Root halving `x`-loop over `pairSq n x y` using pre-built `basePosDNFRel` lines. -/
def halvingRootXLoop {n R mid m₂ k : Nat} (hn : 2 ≤ n) (hk : 1 ≤ k) (hmid : mid ≤ n)
    (hm2 : ∀ j : Fin m₂, mid + j.val < n)
    (hsplit : ∀ j : Fin n, j.val < mid ∨ ∃ j₂ : Fin m₂, mid + j₂.val = j.val)
    (hmid_pow : mid ≤ 2 ^ (R - 1)) (hWk : 1 + (R - 1) + 1 ≤ k)
    (baseH : Fin n → Fin n → Fin n → PosDNF (n * n * n))
    (hbase_def : ∀ x y j, baseH x y j = basePosDNFRel (n * n) n (pairSq n x y) j)
    (rootRight : Fin n → Fin m₂ → PosDNF (n * n * n))
    (hright_def : ∀ x j, rootRight x j = (List.finRange n).flatMap fun y =>
      baseH x y ⟨mid + j.val, hm2 j⟩)
    (idxBase : Fin (n * n) → Nat) :
    ∀ (xs : List (Fin n)) (b : ResKBuilder k (wphpSurplusCNF (n * n) n)),
      (∀ u, b.derived[idxBase u]? =
        some (posDNFToResK ((List.finRange n).flatMap (basePosDNFRel (n * n) n u)) ++ [])) →
      ∀ (idxMap : Fin n → Nat),
      (∀ x, x ∉ xs → b.derived[idxMap x]? =
        some (posDNFToResK ((List.finRange m₂).flatMap (rootRight x)) ++ [])) →
      ResKHypsExt b
        (fun b' idxOut => ∀ x, b'.derived[idxOut x]? =
          some (posDNFToResK ((List.finRange m₂).flatMap (rootRight x)) ++ []))
        (xs.length * (n + halvingStepBound n (R - 1) n 1))
        (xs.length * (n * (n * n * 3 + n * 2 + 6) +
          halvingSymBound n (R - 1) n 1 1 (n * n * 3 + 4)))
  | [], b, _, idxMap, hmap =>
      { builder := b
        ext := []
        idxOut := idxMap
        steps_eq := (List.append_nil _).symm
        ext_len := by simp
        ext_sym := Nat.zero_le _
        prop := fun x => hmap x (fun hm => nomatch hm) }
  | x :: rest, b, hbase, idxMap, hmap =>
      let side' : ResKDNF (n * n * n) :=
        posDNFToResK ((List.finRange m₂).flatMap (rootRight x)) ++ []
      have hside'_k : isKDNF k side' = true := by
        refine pww_isKDNF_append (isKDNF_posDNFToResK _ fun s hs => ?_) (by rfl)
        obtain ⟨j, _, hsj⟩ := List.mem_flatMap.mp hs
        rw [hright_def] at hsj
        obtain ⟨y, _, hsy⟩ := List.mem_flatMap.mp hsj
        rw [hbase_def] at hsy
        obtain rfl := List.mem_singleton.mp hsy
        exact hk
      have hS' : dnfSize side' ≤ n * n * 3 + 4 := by
        dsimp only [side']
        rw [List.append_nil]
        have hb := dnfSize_posDNFToResK_le (W := 1)
          ((List.finRange m₂).flatMap (rootRight x)) fun s hs => by
            obtain ⟨j, _, hsj⟩ := List.mem_flatMap.mp hs
            rw [hright_def] at hsj
            obtain ⟨y, _, hsy⟩ := List.mem_flatMap.mp hsj
            rw [hbase_def] at hsy
            obtain rfl := List.mem_singleton.mp hsy
            exact Nat.le_refl 1
        have hlen : ((List.finRange m₂).flatMap (rootRight x)).length ≤ m₂ * n := by
          refine Nat.le_trans (wphp_flatMap_length_le_of (List.finRange m₂) _ n fun j _ => ?_) ?_
          · rw [hright_def]
            refine Nat.le_trans (wphp_flatMap_length_le_of (List.finRange n) _ 1 fun y _ => ?_) ?_
            · rw [hbase_def]; exact Nat.le_refl 1
            · rw [List.length_finRange, Nat.mul_one]
          · rw [List.length_finRange]
        have hm2n : m₂ ≤ n := by
          by_cases hm2z : m₂ = 0
          · rw [hm2z]; exact Nat.zero_le n
          · have hp : 0 < m₂ := Nat.pos_of_ne_zero hm2z
            have hlt := hm2 ⟨m₂ - 1, Nat.sub_lt hp Nat.one_pos⟩
            change mid + (m₂ - 1) < n at hlt
            omega
        have : m₂ * n ≤ n * n := Nat.mul_le_mul_right n hm2n
        omega
      let built := halvingBuildRootY hn hk hmid hm2 hsplit baseH hbase_def rootRight hright_def
        x side' rfl hside'_k hS' idxBase (List.finRange n) b hbase idxMap
        (fun y hy => absurd (List.mem_finRange y) hy)
      have hcwLeft : HasConflictWitness (halvingSplitLeft (baseH x) mid hmid) := by
        intro y₁ y₂ hy j t₁ ht₁ t₂ ht₂
        dsimp only [halvingSplitLeft] at ht₁ ht₂
        rw [hbase_def] at ht₁ ht₂
        obtain rfl := List.mem_singleton.mp ht₁
        obtain rfl := List.mem_singleton.mp ht₂
        have hpne : pairSq n x y₁ ≠ pairSq n x y₂ := fun heq => hy (pairSq_inj heq).2
        exact ⟨pairSq n x y₁, pairSq n x y₂, ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmid⟩,
          hpne, List.mem_cons_self, List.mem_cons_self⟩
      let rLeft := (solveHalving hn hk (R - 1) mid 1 1 (n * n * 3 + 4)
        (halvingSplitLeft (baseH x) mid hmid) hmid_pow hWk
        (fun y j s hs => by
          dsimp only [halvingSplitLeft] at hs; rw [hbase_def] at hs
          obtain rfl := List.mem_singleton.mp hs; exact Nat.le_refl 1)
        (fun y j => by dsimp only [halvingSplitLeft]; rw [hbase_def]; exact Nat.le_refl 1)
        hcwLeft side' hside'_k hS' built.builder built.idxOut built.prop.2).relax
        (halvingStepBound_mono hmid (Nat.le_refl 1))
        (halvingSymBound_mono hmid (Nat.le_refl _))
      let idxMap' : Fin n → Nat := fun z => if z = x then rLeft.idx else idxMap z
      have hmap' : ∀ z, z ∉ rest → rLeft.builder.derived[idxMap' z]? =
          some (posDNFToResK ((List.finRange m₂).flatMap (rootRight z)) ++ []) := by
        intro z hz
        dsimp only [idxMap']
        by_cases hzx : z = x
        · subst hzx; simp only [ite_true]; exact rLeft.derived_eq
        · simp only [hzx, ite_false]
          exact rLeft.liftIdx (built.liftIdx (hmap z fun hm => by
            rcases List.mem_cons.mp hm with rfl | hr
            · exact hzx rfl
            · exact hz hr))
      let recRes := halvingRootXLoop hn hk hmid hm2 hsplit hmid_pow hWk baseH hbase_def
        rootRight hright_def idxBase rest rLeft.builder
        (fun u => rLeft.liftIdx (built.prop.1 u)) idxMap' hmap'
      { builder := recRes.builder
        ext := (built.ext ++ rLeft.ext) ++ recRes.ext
        idxOut := recRes.idxOut
        steps_eq := by
          rw [recRes.steps_eq, rLeft.steps_eq, built.steps_eq]
          simp only [List.append_assoc]
        ext_len := by
          have h1 : built.ext.length ≤ n := by
            simpa [List.length_finRange] using built.ext_len
          change ((built.ext ++ rLeft.ext) ++ recRes.ext).length ≤
              (rest.length + 1) * (n + halvingStepBound n (R - 1) n 1)
          calc ((built.ext ++ rLeft.ext) ++ recRes.ext).length
              = (built.ext.length + rLeft.ext.length) + recRes.ext.length := by
                rw [List.length_append, List.length_append]
            _ ≤ (n + halvingStepBound n (R - 1) n 1) +
                  rest.length * (n + halvingStepBound n (R - 1) n 1) :=
                Nat.add_le_add (Nat.add_le_add h1 rLeft.ext_len) recRes.ext_len
            _ = (rest.length + 1) * (n + halvingStepBound n (R - 1) n 1) := by ring
        ext_sym := by
          have h1 : resKStepsSymbolSize built.ext ≤ n * (n * n * 3 + n * 2 + 6) := by
            simpa [List.length_finRange] using built.ext_sym
          change resKStepsSymbolSize ((built.ext ++ rLeft.ext) ++ recRes.ext) ≤
              (rest.length + 1) *
                (n * (n * n * 3 + n * 2 + 6) + halvingSymBound n (R - 1) n 1 1 (n * n * 3 + 4))
          calc resKStepsSymbolSize ((built.ext ++ rLeft.ext) ++ recRes.ext)
              = (resKStepsSymbolSize built.ext + resKStepsSymbolSize rLeft.ext) +
                  resKStepsSymbolSize recRes.ext := by
                rw [WeakPigeonholeComposition.resKStepsSymbolSize_append,
                  WeakPigeonholeComposition.resKStepsSymbolSize_append]
            _ ≤ (n * (n * n * 3 + n * 2 + 6) + halvingSymBound n (R - 1) n 1 1 (n * n * 3 + 4)) +
                  rest.length *
                    (n * (n * n * 3 + n * 2 + 6) +
                      halvingSymBound n (R - 1) n 1 1 (n * n * 3 + 4)) :=
                Nat.add_le_add (Nat.add_le_add h1 rLeft.ext_sym) recRes.ext_sym
            _ = (rest.length + 1) *
                  (n * (n * n * 3 + n * 2 + 6) +
                    halvingSymBound n (R - 1) n 1 1 (n * n * 3 + 4)) := by ring
        prop := recRes.prop }

/-- **Paris–Wilkie–Woods Recursive Halving (`Res(⌈log₂ n⌉ + 2)` on `WPHP_{n², n}`):**
Every weak pigeonhole principle `wphpSurplusCNF (n * n) n` (`n ≥ 2`) admits a
`ResKProof (ceilLog2 n + 2) (wphpSurplusCNF (n * n) n)` of quasi-polynomial symbol size
`≤ 2 ^ (26 * (ceilLog2 n + 2) ^ 2)`. -/
theorem pww_wphpSq_resLog (n : Nat) (hn : 2 ≤ n) :
    ∃ π : ResKProof (ceilLog2 n + 2) (wphpSurplusCNF (n * n) n),
      π.symbolSize ≤ 2 ^ (26 * (ceilLog2 n + 2) ^ 2) := by
  let R := ceilLog2 n
  let k := R + 2
  have hR : 1 ≤ R := by
    by_contra h0
    have hR0 : R = 0 := by omega
    have hle := le_two_pow_ceilLog2 n (by omega)
    dsimp only [R] at hR0
    rw [hR0, Nat.pow_zero] at hle
    omega
  have hnR : n ≤ 2 ^ R := le_two_pow_ceilLog2 n (by omega)
  have hk : 1 ≤ k := by omega
  let b0 := ResKBuilder.empty k (wphpSurplusCNF (n * n) n)
  let baseBuild := halvingBuildBaseAll hn hk (List.finRange (n * n)) b0
    (fun _ => 0) (fun u hu => absurd (List.mem_finRange u) hu)
  let mid := n / 2
  let m₂ := n - mid
  have hpow2 : n ≤ 2 ^ (R - 1) + 2 ^ (R - 1) := by
    have : R = (R - 1) + 1 := by omega
    rw [this, Nat.pow_succ] at hnR
    omega
  have hmid : mid ≤ n := Nat.div_le_self n 2
  have hmid_pow : mid ≤ 2 ^ (R - 1) := by omega
  have hm2_pow : m₂ ≤ 2 ^ (R - 1) := by omega
  have hm2_lt : ∀ j : Fin m₂, mid + j.val < n := fun j => by have := j.isLt; omega
  have hm2_le : m₂ ≤ n := by omega
  have hsplit : ∀ j : Fin n, j.val < mid ∨ ∃ j₂ : Fin m₂, mid + j₂.val = j.val := fun j => by
    by_cases hlt : j.val < mid
    · exact Or.inl hlt
    · exact Or.inr ⟨⟨j.val - mid, by have := j.isLt; omega⟩, by dsimp only; omega⟩
  have hWk : 1 + (R - 1) + 1 ≤ k := by dsimp only [k]; omega
  let baseH : Fin n → Fin n → Fin n → PosDNF (n * n * n) :=
    fun x y j => basePosDNFRel (n * n) n (pairSq n x y) j
  let rootRight : Fin n → Fin m₂ → PosDNF (n * n * n) :=
    fun x j => (List.finRange n).flatMap fun y => baseH x y ⟨mid + j.val, hm2_lt j⟩
  let xRes := halvingRootXLoop hn hk hmid hm2_lt hsplit hmid_pow hWk baseH
    (fun _ _ _ => rfl) rootRight (fun _ _ => rfl) baseBuild.idxOut (List.finRange n)
    baseBuild.builder baseBuild.prop (fun _ => 0) (fun x hx => absurd (List.mem_finRange x) hx)
  have hcwRight : HasConflictWitness rootRight := by
    intro x₁ x₂ hx j t₁ ht₁ t₂ ht₂
    dsimp only [rootRight, baseH] at ht₁ ht₂
    obtain ⟨y₁, _, hsy1⟩ := List.mem_flatMap.mp ht₁
    obtain ⟨y₂, _, hsy2⟩ := List.mem_flatMap.mp ht₂
    obtain rfl := List.mem_singleton.mp hsy1
    obtain rfl := List.mem_singleton.mp hsy2
    have hpne : pairSq n x₁ y₁ ≠ pairSq n x₂ y₂ := fun heq => hx (pairSq_inj heq).1
    exact ⟨pairSq n x₁ y₁, pairSq n x₂ y₂, ⟨mid + j.val, hm2_lt j⟩,
      hpne, List.mem_cons_self, List.mem_cons_self⟩
  let rRight := (solveHalving hn hk (R - 1) m₂ 1 n 1 rootRight hm2_pow hWk
    (fun x j s hs => by
      dsimp only [rootRight, baseH] at hs
      obtain ⟨y, _, hsy⟩ := List.mem_flatMap.mp hs
      obtain rfl := List.mem_singleton.mp hsy
      exact Nat.le_refl 1)
    (fun x j => by
      dsimp only [rootRight, baseH]
      refine Nat.le_trans (wphp_flatMap_length_le_of (List.finRange n) _ 1 fun y _ => Nat.le_refl 1) ?_
      rw [List.length_finRange, Nat.mul_one])
    hcwRight [] (by rfl) (by simp [dnfSize]) xRes.builder xRes.idxOut xRes.prop).relax
    (halvingStepBound_mono hm2_le (Nat.le_refl n))
    (halvingSymBound_mono hm2_le (Nat.le_refl 1))
  let stEnd : ResKStep (n * n * n) := .weaken rRight.idx []
  have hsvEnd : stEnd.isValid k (wphpSurplusCNF (n * n) n) rRight.builder.derived = true := by
    dsimp only [stEnd, ResKStep.isValid]
    rw [rRight.derived_eq]
    rfl
  let finP := rRight.builder.push stEnd hsvEnd
  have hne : finP.1.1.steps ≠ [] := by
    rw [finP.2.1]
    exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  have hlast : (finP.1.1.steps.getLast hne).dnf = [] := by
    have hlen : finP.1.1.steps = rRight.builder.steps ++ [stEnd] := finP.2.1
    rw [List.getLast_eq_getElem]
    simp only [hlen, List.length_append, List.length_singleton, Nat.add_sub_cancel]
    rw [List.getElem_append_right (by omega)]
    simp [stEnd, ResKStep.dnf]
  refine ⟨finP.1.1.toProof hne hlast, ?_⟩
  dsimp only [ResKProof.symbolSize, ResKBuilder.toProof]
  rw [finP.2.1, WeakPigeonholeComposition.resKStepsSymbolSize_append,
    rRight.steps_eq, xRes.steps_eq, baseBuild.steps_eq]
  have hb0_nil : b0.steps = [] := rfl
  rw [hb0_nil, List.nil_append, WeakPigeonholeComposition.resKStepsSymbolSize_append,
    WeakPigeonholeComposition.resKStepsSymbolSize_append,
    WeakPigeonholeComposition.resKStepsSymbolSize_singleton]
  have hdnf_nil : dnfSize stEnd.dnf = 1 := rfl
  have h1 : resKStepsSymbolSize baseBuild.ext ≤ (n * n) * (2 * n + 1) := by
    simpa [List.length_finRange] using baseBuild.ext_sym
  have h2 : resKStepsSymbolSize xRes.ext ≤
      n * (n * (n * n * 3 + n * 2 + 6) + halvingSymBound n (R - 1) n 1 1 (n * n * 3 + 4)) := by
    simpa [List.length_finRange] using xRes.ext_sym
  have h3 := rRight.ext_sym
  have hS_cap : n * n * 3 + 4 ≤ 2 ^ (2 * R + 3) := by
    have hnn : n * n ≤ 2 ^ (2 * R) := by
      calc n * n ≤ 2 ^ R * 2 ^ R := Nat.mul_le_mul hnR hnR
        _ = 2 ^ (2 * R) := by rw [← Nat.pow_add, Nat.two_mul]
    have h4 : 4 ≤ 2 ^ (2 * R) := Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
    have : 2 ^ (2 * R + 3) = 8 * 2 ^ (2 * R) := by
      rw [show (8 : Nat) = 2 ^ 3 by decide, ← Nat.pow_add]; congr 1; omega
    omega
  have hnn2R : n * n ≤ 2 ^ (2 * R) := by
    calc n * n ≤ 2 ^ R * 2 ^ R := Nat.mul_le_mul hnR hnR
      _ = 2 ^ (2 * R) := by rw [← Nat.pow_add, Nat.two_mul]
  have h16_2R : 16 * 2 ^ (2 * R) = 2 ^ (2 * R + 4) := by
    calc 16 * 2 ^ (2 * R) = 2 ^ 4 * 2 ^ (2 * R) := rfl
      _ = 2 ^ (2 * R + 4) := by rw [← Nat.pow_add, show 4 + 2 * R = 2 * R + 4 by omega]
  have h4_2R : 4 ≤ 2 ^ (2 * R) := Nat.le_trans (by decide : 4 ≤ 2 ^ 2)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hS1_bound : halvingSymBound n (R - 1) n 1 1 (n * n * 3 + 4) ≤
      (2 ^ (24 * R + 36)) ^ R * (2 ^ (2 * R + 4)) ^ 4 := by
    have hb := halvingSymBound_le (t := R - 1) (W := 1) (L := 1) (S := n * n * 3 + 4)
      hn hR hnR hnR (Nat.le_refl 1) (by omega) (by omega)
    have hpowR : (2 ^ (24 * R + 36)) ^ (R - 1 + 1) = (2 ^ (24 * R + 36)) ^ R := by
      congr 1; omega
    have hU : 1 + (n * n * 3 + 4) + 32 ≤ 2 ^ (2 * R + 4) := by omega
    rw [hpowR] at hb
    exact Nat.le_trans hb (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hU 4))
  have hS2_bound : halvingSymBound n (R - 1) n 1 n 1 ≤
      (2 ^ (24 * R + 36)) ^ R * (2 ^ (2 * R + 4)) ^ 4 := by
    have hb := halvingSymBound_le (t := R - 1) (W := 1) (L := n) (S := 1)
      hn hR hnR hnR (by omega) (Nat.le_refl 1) (by omega)
    have hpowR : (2 ^ (24 * R + 36)) ^ (R - 1 + 1) = (2 ^ (24 * R + 36)) ^ R := by
      congr 1; omega
    have hn2R : n ≤ 2 ^ (2 * R) := Nat.le_trans hnR (Nat.pow_le_pow_right (by decide) (by omega))
    have hU : n + 1 + 32 ≤ 2 ^ (2 * R + 4) := by omega
    rw [hpowR] at hb
    exact Nat.le_trans hb (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hU 4))
  have hpow_main : (2 ^ (24 * R + 36)) ^ R * (2 ^ (2 * R + 4)) ^ 4 =
      2 ^ (24 * R * R + 44 * R + 16) := by
    rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
    congr 1
    ring
  have hbase_le : (n * n) * (2 * n + 1) ≤ 2 ^ (3 * R + 2) := by
    have : 2 * n + 1 ≤ 2 ^ (R + 2) := by
      have : 1 ≤ 2 ^ R := Nat.one_le_two_pow
      rw [Nat.pow_succ, Nat.pow_succ]; omega
    calc n * n * (2 * n + 1) ≤ (2 ^ R * 2 ^ R) * 2 ^ (R + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul hnR hnR) this
      _ = 2 ^ (3 * R + 2) := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  have htiny : (n * n) * (2 * n + 1) + n * (n * (n * n * 3 + n * 2 + 6)) + 2 ≤
      2 ^ (24 * R * R + 44 * R + 16) := by
    have hnn3 : n * (n * (n * n * 3 + n * 2 + 6)) ≤ 2 ^ (4 * R + 4) := by
      have h1 : n * n * 3 + n * 2 + 6 ≤ 2 ^ (2 * R + 4) := by
        have hn2 : n * 2 ≤ 2 ^ (2 * R) := by
          have hn1 : n * 2 ≤ 2 ^ (R + 1) := by rw [Nat.pow_succ]; omega
          exact Nat.le_trans hn1 (Nat.pow_le_pow_right (by decide) (by omega))
        calc n * n * 3 + n * 2 + 6
            ≤ 2 ^ (2 * R) * 3 + 2 ^ (2 * R) + 6 :=
              Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right 3 hnn2R) hn2) (Nat.le_refl 6)
          _ ≤ 2 ^ (2 * R) * 3 + 2 ^ (2 * R) + 2 * 2 ^ (2 * R) := by omega
          _ = 6 * 2 ^ (2 * R) := by ring
          _ ≤ 16 * 2 ^ (2 * R) := Nat.mul_le_mul_right _ (by decide)
          _ = 2 ^ (2 * R + 4) := h16_2R
      calc n * (n * (n * n * 3 + n * 2 + 6))
          = (n * n) * (n * n * 3 + n * 2 + 6) := by ring
        _ ≤ 2 ^ (2 * R) * 2 ^ (2 * R + 4) := Nat.mul_le_mul hnn2R h1
        _ = 2 ^ (4 * R + 4) := by rw [← Nat.pow_add, show 2 * R + (2 * R + 4) = 4 * R + 4 by omega]
    have p1 : 2 ^ (3 * R + 2) ≤ 2 ^ (4 * R + 4) := Nat.pow_le_pow_right (by decide) (by omega)
    have p2 : 2 ^ (4 * R + 5) = 2 * 2 ^ (4 * R + 4) := two_pow_mul_eq (by omega)
    have hexp46 : 4 * R + 6 ≤ 24 * R * R + 44 * R + 16 := by nlinarith
    have p3 : 2 ^ (4 * R + 6) ≤ 2 ^ (24 * R * R + 44 * R + 16) :=
      Nat.pow_le_pow_right (by decide) hexp46
    have : 2 ≤ 2 ^ (4 * R + 5) := Nat.le_trans (by decide : 2 ≤ 2 ^ 1)
      (Nat.pow_le_pow_right (by decide) (by omega))
    have hpow46 : 2 ^ (4 * R + 6) = 2 * 2 ^ (4 * R + 5) := two_pow_mul_eq (by omega)
    omega
  rw [hpow_main] at hS1_bound hS2_bound
  have hsum_final :
      (n * n) * (2 * n + 1) + n * (n * (n * n * 3 + n * 2 + 6) + halvingSymBound n (R - 1) n 1 1 (n * n * 3 + 4)) +
        halvingSymBound n (R - 1) n 1 n 1 + 2 ≤
      2 ^ (26 * (ceilLog2 n + 2) ^ 2) := by
    have hmul : n * halvingSymBound n (R - 1) n 1 1 (n * n * 3 + 4) +
        halvingSymBound n (R - 1) n 1 n 1 ≤
        (n + 1) * 2 ^ (24 * R * R + 44 * R + 16) := by
      have ha := Nat.mul_le_mul_left n hS1_bound
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add ha hS2_bound
    have hn1 : n + 1 ≤ 2 ^ (R + 1) := by
      have : 1 ≤ 2 ^ R := Nat.one_le_two_pow; rw [Nat.pow_succ]; omega
    have hprod : (n + 1) * 2 ^ (24 * R * R + 44 * R + 16) ≤ 2 ^ (24 * R * R + 45 * R + 17) := by
      calc (n + 1) * _ ≤ 2 ^ (R + 1) * 2 ^ (24 * R * R + 44 * R + 16) := Nat.mul_le_mul_right _ hn1
        _ = 2 ^ (24 * R * R + 45 * R + 17) := by rw [← Nat.pow_add]; congr 1; omega
    have hpt : 2 ^ (24 * R * R + 44 * R + 16) ≤ 2 ^ (24 * R * R + 45 * R + 17) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hstep : 2 ^ (24 * R * R + 45 * R + 17) + 2 ^ (24 * R * R + 45 * R + 17) =
        2 ^ (24 * R * R + 45 * R + 18) := two_pow_add_self_eq (by omega)
    have hexp26 : 24 * R * R + 45 * R + 18 ≤ 26 * (R + 2) ^ 2 := by nlinarith
    have hfinal : 2 ^ (24 * R * R + 45 * R + 18) ≤ 2 ^ (26 * (R + 2) ^ 2) :=
      Nat.pow_le_pow_right (by decide) hexp26
    dsimp only [R] at hfinal ⊢
    calc (n * n) * (2 * n + 1) +
          n * (n * (n * n * 3 + n * 2 + 6) + halvingSymBound n (R - 1) n 1 1 (n * n * 3 + 4)) +
          halvingSymBound n (R - 1) n 1 n 1 + 2
        = ((n * n) * (2 * n + 1) + n * (n * (n * n * 3 + n * 2 + 6)) + 2) +
          (n * halvingSymBound n (R - 1) n 1 1 (n * n * 3 + 4) +
            halvingSymBound n (R - 1) n 1 n 1) := by ring
      _ ≤ 2 ^ (24 * R * R + 44 * R + 16) + (n + 1) * 2 ^ (24 * R * R + 44 * R + 16) :=
          Nat.add_le_add htiny hmul
      _ ≤ 2 ^ (24 * R * R + 45 * R + 17) + 2 ^ (24 * R * R + 45 * R + 17) :=
          Nat.add_le_add hpt hprod
      _ = 2 ^ (24 * R * R + 45 * R + 18) := hstep
      _ ≤ 2 ^ (26 * (ceilLog2 n + 2) ^ 2) := hfinal
  calc resKStepsSymbolSize baseBuild.ext + resKStepsSymbolSize xRes.ext +
        resKStepsSymbolSize rRight.ext + dnfSize stEnd.dnf + 1
      ≤ (n * n) * (2 * n + 1) +
          n * (n * (n * n * 3 + n * 2 + 6) + halvingSymBound n (R - 1) n 1 1 (n * n * 3 + 4)) +
          halvingSymBound n (R - 1) n 1 n 1 + 2 := by
        rw [hdnf_nil]
        have hsum123 : resKStepsSymbolSize baseBuild.ext + resKStepsSymbolSize xRes.ext +
              resKStepsSymbolSize rRight.ext ≤
            (n * n) * (2 * n + 1) +
              n * (n * (n * n * 3 + n * 2 + 6) + halvingSymBound n (R - 1) n 1 1 (n * n * 3 + 4)) +
              halvingSymBound n (R - 1) n 1 n 1 :=
          Nat.add_le_add (Nat.add_le_add h1 h2) h3
        omega
    _ ≤ 2 ^ (26 * (ceilLog2 n + 2) ^ 2) := hsum_final

/-- Depth-`1` quasi-polynomial `AC⁰`-Frege refutation of `wphpSurplusCNF (n * n) n` compiled from
`pww_wphpSq_resLog` via `resK_to_ac0Frege`. -/
theorem pww_wphpSq_depth1 (n : Nat) (hn : 2 ≤ n) :
    ∃ π : AC0FregeRefutation (wphpSurplusCNF (n * n) n) 1,
      π.symbolSize ≤ 2 ^ (108 * (ceilLog2 n + 2) ^ 2) := by
  obtain ⟨πK, hπK⟩ := pww_wphpSq_resLog n hn
  obtain ⟨πA, hπA⟩ := resK_to_ac0Frege (hd := le_refl 1) πK
  refine ⟨πA, ?_⟩
  let R := ceilLog2 n
  have hR : 1 ≤ R := by
    by_contra h0
    have hR0 : R = 0 := by omega
    have hle := le_two_pow_ceilLog2 n (by omega)
    dsimp only [R] at hR0; rw [hR0, Nat.pow_zero] at hle; omega
  have hnR : n ≤ 2 ^ R := le_two_pow_ceilLog2 n (by omega)
  have hcnf : cnfSize (wphpSurplusCNF (n * n) n) + 2 ≤ 2 ^ (26 * (R + 2) ^ 2) := by
    have h1 := cnfSize_wphpSurplusCNF_le (n * n) n
    have h2 : n * n + n * n * (n * n) * n ≤ 2 ^ (5 * R + 1) := by
      have hn5 : n * n * (n * n) * n ≤ 2 ^ (5 * R) := by
        have hmul5 : n * n * (n * n) * n ≤ 2 ^ R * 2 ^ R * (2 ^ R * 2 ^ R) * 2 ^ R :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hnR hnR) (Nat.mul_le_mul hnR hnR)) hnR
        have hpow5 : 2 ^ R * 2 ^ R * (2 ^ R * 2 ^ R) * 2 ^ R = 2 ^ (5 * R) := by
          calc 2 ^ R * 2 ^ R * (2 ^ R * 2 ^ R) * 2 ^ R
              = 2 ^ (R + R) * 2 ^ (R + R) * 2 ^ R := by rw [← Nat.pow_add, ← Nat.pow_add]
            _ = 2 ^ (R + R + (R + R)) * 2 ^ R := by rw [← Nat.pow_add]
            _ = 2 ^ (R + R + (R + R) + R) := by rw [← Nat.pow_add]
            _ = 2 ^ (5 * R) := by congr 1; omega
        omega
      have hn2 : n * n ≤ 2 ^ (5 * R) := by
        have := Nat.mul_le_mul hnR hnR
        rw [← Nat.pow_add] at this
        exact Nat.le_trans this (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.pow_succ]; omega
    have hn3 : n + 3 ≤ 2 ^ (R + 2) := by
      have : 1 ≤ 2 ^ R := Nat.one_le_two_pow
      rw [Nat.pow_succ, Nat.pow_succ]; omega
    have hp : (n * n + n * n * (n * n) * n) * (n + 3) + 2 ≤ 2 ^ (6 * R + 4) := by
      have h2l : 2 ≤ 2 ^ (6 * R + 3) := Nat.le_trans (by decide : 2 ≤ 2 ^ 3)
        (Nat.pow_le_pow_right (by decide) (by omega))
      have hpow_s : 2 ^ (6 * R + 4) = 2 * 2 ^ (6 * R + 3) := two_pow_mul_eq (by omega)
      have hmul_c : (n * n + n * n * (n * n) * n) * (n + 3) ≤ 2 ^ (6 * R + 3) := by
        calc (n * n + n * n * (n * n) * n) * (n + 3) ≤ 2 ^ (5 * R + 1) * 2 ^ (R + 2) :=
              Nat.mul_le_mul h2 hn3
          _ = 2 ^ (6 * R + 3) := by rw [← Nat.pow_add, show 5 * R + 1 + (R + 2) = 6 * R + 3 by omega]
      omega
    have hexp6 : 6 * R + 4 ≤ 26 * (R + 2) ^ 2 := by nlinarith
    exact Nat.le_trans (by omega) (Nat.le_trans hp (Nat.pow_le_pow_right (by decide) hexp6))
  have hsum : πK.symbolSize + cnfSize (wphpSurplusCNF (n * n) n) + 2 ≤ 2 * 2 ^ (26 * (R + 2) ^ 2) := by
    dsimp only [R] at hcnf ⊢; omega
  have hp4 : (πK.symbolSize + cnfSize (wphpSurplusCNF (n * n) n) + 2) ^ 4 ≤
      2 ^ (104 * (R + 2) ^ 2 + 4) := by
    calc _ ≤ (2 * 2 ^ (26 * (R + 2) ^ 2)) ^ 4 := Nat.pow_le_pow_left hsum 4
      _ = 2 ^ 4 * (2 ^ (26 * (R + 2) ^ 2)) ^ 4 := by rw [Nat.mul_pow]
      _ = 2 ^ (104 * (R + 2) ^ 2 + 4) := by rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; ring
  have h200 : 200 ≤ 2 ^ 8 := by decide
  have hfinal : 200 * (πK.symbolSize + cnfSize (wphpSurplusCNF (n * n) n) + 2) ^ 4 ≤
      2 ^ (108 * (R + 2) ^ 2) := by
    have hmul : 200 * (πK.symbolSize + cnfSize (wphpSurplusCNF (n * n) n) + 2) ^ 4 ≤
        2 ^ 8 * 2 ^ (104 * (R + 2) ^ 2 + 4) := Nat.mul_le_mul h200 hp4
    have hadd : 2 ^ 8 * 2 ^ (104 * (R + 2) ^ 2 + 4) = 2 ^ (104 * (R + 2) ^ 2 + 12) := by
      rw [← Nat.pow_add, show 8 + (104 * (R + 2) ^ 2 + 4) = 104 * (R + 2) ^ 2 + 12 by omega]
    have hexp : 104 * (R + 2) ^ 2 + 12 ≤ 108 * (R + 2) ^ 2 := by nlinarith
    have hpow : 2 ^ (104 * (R + 2) ^ 2 + 12) ≤ 2 ^ (108 * (R + 2) ^ 2) :=
      Nat.pow_le_pow_right (by decide) hexp
    exact Nat.le_trans hmul (Nat.le_trans (Nat.le_of_eq hadd) hpow)
  exact Nat.le_trans hπA hfinal

/-! ## Section 2: `AC⁰`-Frege Formula-Substitution Compiler & Quasi-Polynomial `WPHP_{2n,n}` (Stage C) -/

/-- Decidable lookup for the first index of `S` in a list of sequents `xs`. -/
def findSeqIdx {N : Nat} [DecidableEq (AC0Sequent N)] (xs : List (AC0Sequent N))
    (S : AC0Sequent N) : Nat :=
  match xs with
  | [] => 0
  | x :: xs' => if x = S then 0 else findSeqIdx xs' S + 1

/-- Any element `S ∈ xs` occurs at `findSeqIdx xs S`. -/
theorem findSeqIdx_getElem? {N : Nat} [DecidableEq (AC0Sequent N)] (S : AC0Sequent N) :
    ∀ xs : List (AC0Sequent N), S ∈ xs → xs[findSeqIdx xs S]? = some S
  | [], h => nomatch h
  | x :: xs', h => by
      dsimp only [findSeqIdx]
      by_cases hx : x = S
      · simp only [hx, ite_true]; rfl
      · simp only [hx, ite_false]
        rcases List.mem_cons.mp h with rfl | hrest
        · exact absurd rfl hx
        · exact findSeqIdx_getElem? S xs' hrest

private theorem pww_ac0FregeRun_eq {N : Nat} :
    ∀ (ss : List (AC0FregeStep N)) (prev : List (AC0Sequent N)),
      ac0FregeRun prev ss = prev ++ ss.map AC0FregeStep.sequent
  | [], prev => (List.append_nil prev).symm
  | s :: ss, prev => by
      rw [ac0FregeRun, pww_ac0FregeRun_eq ss (prev ++ [s.sequent]), List.map_cons,
        List.append_assoc, List.singleton_append]

private theorem pww_ac0StepsValid_hasNoXor {N : Nat} (cnf : CNF N) :
    ∀ (ss : List (AC0FregeStep N)) (prev : List (AC0Sequent N)),
      ac0FregeStepsValid cnf prev ss = true →
      (∀ S ∈ prev, S.hasNoXor = true) →
      ∀ S ∈ ac0FregeRun prev ss, S.hasNoXor = true
  | [], _, _, hp, S, hS => hp S hS
  | s :: ss, prev, hv, hp, S, hS => by
      simp only [ac0FregeStepsValid, Bool.and_eq_true] at hv
      rw [ac0FregeRun] at hS
      refine pww_ac0StepsValid_hasNoXor cnf ss (prev ++ [s.sequent]) hv.2 (fun S' hS' => ?_) S hS
      rcases List.mem_append.mp hS' with h1 | h2
      · exact hp S' h1
      · obtain rfl := List.mem_singleton.mp h2
        exact AC0FregeStep.hasNoXor_of_valid hv.1 hp

/-- Apply a formula substitution `σ : Fin A → AC02Formula B` to an `AC0Sequent A`. -/
def substAC0Sequent {A B : Nat} (σ : Fin A → AC02Formula B) (S : AC0Sequent A) : AC0Sequent B :=
  ⟨S.lhs.map (substAC02Formula σ), S.rhs.map (substAC02Formula σ)⟩

private theorem substAC0Sequent_depth_le {A B d₂ : Nat} (σ : Fin A → AC02Formula B)
    (hd : ∀ v, (σ v).depth ≤ d₂) (S : AC0Sequent A) :
    (substAC0Sequent σ S).depth ≤ S.depth + d₂ := by
  rw [pww_ac0Seq_depth_le_iff]
  have hS := (pww_ac0Seq_depth_le_iff S S.depth).mp (Nat.le_refl S.depth)
  refine ⟨fun ψ hψ => ?_, fun ψ hψ => ?_⟩
  · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hψ
    exact Nat.le_trans (substAC02Formula_depth_le σ d₂ hd φ) (Nat.add_le_add_right (hS.1 φ hφ) d₂)
  · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hψ
    exact Nat.le_trans (substAC02Formula_depth_le σ d₂ hd φ) (Nat.add_le_add_right (hS.2 φ hφ) d₂)

private theorem substAC0Sequent_size_le {A B Sσ : Nat} (σ : Fin A → AC02Formula B)
    (hSσ : 1 ≤ Sσ) (hsz : ∀ v, (σ v).size ≤ Sσ) (S : AC0Sequent A) :
    (substAC0Sequent σ S).size ≤ S.size * Sσ := by
  dsimp only [AC0Sequent.size, substAC0Sequent]
  have hsum : ∀ fs : List (AC02Formula A),
      AC02Formula.size.sumSize (fs.map (substAC02Formula σ)) ≤ AC02Formula.size.sumSize fs * Sσ := by
    intro fs
    induction fs with
    | nil => simp [AC02Formula.size.sumSize]
    | cons φ fs ih =>
        have h1 := substAC02Formula_size_le σ Sσ hSσ hsz φ
        have hsum_lhs : AC02Formula.size.sumSize ((φ :: fs).map (substAC02Formula σ)) =
            (substAC02Formula σ φ).size + AC02Formula.size.sumSize (fs.map (substAC02Formula σ)) := rfl
        have hsum_rhs : AC02Formula.size.sumSize (φ :: fs) = φ.size + AC02Formula.size.sumSize fs := rfl
        rw [hsum_lhs, hsum_rhs, Nat.add_mul]
        omega
  have h1 := hsum S.lhs
  have h2 := hsum S.rhs
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
  omega

/-- Index-shifted substitution compiler for a single `AC0FregeStep A`, translating `.hyp c` into
`.struct (idxOf c) [] [substAC02Formula σ (clauseToAC02 c)]`. -/
def substAC0Step {A B : Nat} (offset : Nat) (idxOf : Clause A → Nat)
    (σ : Fin A → AC02Formula B) : AC0FregeStep A → AC0FregeStep B
  | .ax φ => .ax (substAC02Formula σ φ)
  | .hyp c => .struct (idxOf c) [] [substAC02Formula σ (clauseToAC02 c)]
  | .constFalseL => .constFalseL
  | .constTrueR => .constTrueR
  | .struct i Γ' Δ' =>
      .struct (i + offset) (Γ'.map (substAC02Formula σ)) (Δ'.map (substAC02Formula σ))
  | .cut i j φ Γ Δ =>
      .cut (i + offset) (j + offset) (substAC02Formula σ φ)
        (Γ.map (substAC02Formula σ)) (Δ.map (substAC02Formula σ))
  | .negL i φ Γ Δ =>
      .negL (i + offset) (substAC02Formula σ φ)
        (Γ.map (substAC02Formula σ)) (Δ.map (substAC02Formula σ))
  | .negR i φ Γ Δ =>
      .negR (i + offset) (substAC02Formula σ φ)
        (Γ.map (substAC02Formula σ)) (Δ.map (substAC02Formula σ))
  | .andL i k fs Γ Δ =>
      .andL (i + offset) k (fs.map (substAC02Formula σ))
        (Γ.map (substAC02Formula σ)) (Δ.map (substAC02Formula σ))
  | .andR idxs fs Γ Δ =>
      .andR (idxs.map (· + offset)) (fs.map (substAC02Formula σ))
        (Γ.map (substAC02Formula σ)) (Δ.map (substAC02Formula σ))
  | .orL idxs fs Γ Δ =>
      .orL (idxs.map (· + offset)) (fs.map (substAC02Formula σ))
        (Γ.map (substAC02Formula σ)) (Δ.map (substAC02Formula σ))
  | .orR i k fs Γ Δ =>
      .orR (i + offset) k (fs.map (substAC02Formula σ))
        (Γ.map (substAC02Formula σ)) (Δ.map (substAC02Formula σ))

private theorem local_substAC02List_eq_map {A B : Nat} (σ : Fin A → AC02Formula B) :
    ∀ fs : List (AC02Formula A), substAC02List σ fs = fs.map (substAC02Formula σ)
  | [] => rfl
  | f :: fs => by
      dsimp only [substAC02List]
      rw [local_substAC02List_eq_map σ fs]
      rfl

private theorem substAC0Step_sequent {A B : Nat} (offset : Nat) (idxOf : Clause A → Nat)
    (σ : Fin A → AC02Formula B) (s : AC0FregeStep A) :
    (substAC0Step offset idxOf σ s).sequent = substAC0Sequent σ s.sequent := by
  cases s with
  | ax φ => rfl
  | hyp c => rfl
  | constFalseL | constTrueR => rfl
  | struct _ _ _ => rfl
  | cut _ _ _ _ _ => rfl
  | negL _ _ _ _ | negR _ _ _ _ => rfl
  | andL _ _ fs _ _ =>
      simp only [substAC0Step, AC0FregeStep.sequent, substAC0Sequent, List.map_cons,
        substAC02Formula, local_substAC02List_eq_map]
  | andR _ fs _ _ =>
      simp only [substAC0Step, AC0FregeStep.sequent, substAC0Sequent, List.map_cons,
        substAC02Formula, local_substAC02List_eq_map]
  | orL _ fs _ _ =>
      simp only [substAC0Step, AC0FregeStep.sequent, substAC0Sequent, List.map_cons,
        substAC02Formula, local_substAC02List_eq_map]
  | orR _ _ fs _ _ =>
      simp only [substAC0Step, AC0FregeStep.sequent, substAC0Sequent, List.map_cons,
        substAC02Formula, local_substAC02List_eq_map]

private theorem substAC0_zip_ok {A B : Nat} (preSeqs : List (AC0Sequent B))
    (prev : List (AC0Sequent A)) (σ : Fin A → AC02Formula B)
    (mk : AC02Formula A → AC0Sequent A) (mk' : AC02Formula B → AC0Sequent B)
    (hcomm : ∀ φ, mk' (substAC02Formula σ φ) = substAC0Sequent σ (mk φ)) :
    ∀ (idxs : List Nat) (fs : List (AC02Formula A)),
      ((idxs.zip fs).all fun p => decide (prev[p.1]? = some (mk p.2))) = true →
      (((idxs.map (· + preSeqs.length)).zip (fs.map (substAC02Formula σ))).all fun p =>
        decide (GetElem?.getElem? (preSeqs ++ prev.map (substAC0Sequent σ)) p.1 = some (mk' p.2))) = true
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | i :: idxs, φ :: fs, h => by
      simp only [List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
        decide_eq_true_eq] at h ⊢
      refine ⟨?_, substAC0_zip_ok preSeqs prev σ mk mk' hcomm idxs fs h.2⟩
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel, List.getElem?_map,
        h.1, Option.map_some, hcomm φ]

private theorem pww_clauseToAC02_hasNoXor {N : Nat} (c : Clause N) :
    (clauseToAC02 c).hasNoXor = true := by
  dsimp only [clauseToAC02, AC02Formula.hasNoXor]
  induction c with
  | nil => rfl
  | cons l ls ih =>
      rw [List.map_cons]
      dsimp only [AC02Formula.hasNoXor.allNoXor]
      have hl : (litToAC02 l).hasNoXor = true := by
        cases hsign : l.sign <;> simp [litToAC02, hsign, AC02Formula.hasNoXor]
      rw [hl]
      exact ih

private theorem substAC0Step_valid {A B : Nat} {cnf₁ : CNF A} {cnf₂ : CNF B}
    (preSeqs : List (AC0Sequent B)) (idxOf : Clause A → Nat) (σ : Fin A → AC02Formula B)
    (hpre : ∀ c ∈ cnf₁, preSeqs[idxOf c]? = some ⟨[], [substAC02Formula σ (clauseToAC02 c)]⟩)
    (hnx : ∀ v, (σ v).hasNoXor = true) :
    ∀ {prev : List (AC0Sequent A)} {s : AC0FregeStep A},
      s.isValid cnf₁ prev = true →
      (substAC0Step preSeqs.length idxOf σ s).isValid cnf₂
        (preSeqs ++ prev.map (substAC0Sequent σ)) = true
  | prev, s, hv => by
      cases s with
      | ax φ => exact substAC02Formula_hasNoXor σ hnx φ hv
      | hyp c =>
          have hmem : c ∈ cnf₁ := of_decide_eq_true hv
          have hp := hpre c hmem
          have hlt : idxOf c < preSeqs.length := by
            by_contra hge
            have := List.getElem?_eq_none (Nat.le_of_not_lt hge)
            rw [this] at hp; cases hp
          dsimp only [substAC0Step, AC0FregeStep.isValid]
          rw [List.getElem?_append_left hlt, hp]
          simp only [Bool.and_eq_true, listSubsetBool_ac0_eq_true_iff, List.all_eq_true,
            List.mem_nil_iff, false_implies, implies_true, true_and, and_true]
          exact ⟨fun _ h => h, fun ψ hψ => by
            obtain rfl := List.mem_singleton.mp hψ
            exact substAC02Formula_hasNoXor σ hnx _ (pww_clauseToAC02_hasNoXor c)⟩
      | constFalseL | constTrueR => rfl
      | struct i Γ' Δ' =>
          dsimp only [AC0FregeStep.isValid] at hv
          cases hget : prev[i]? with
          | none => rw [hget] at hv; cases hv
          | some S =>
              rw [hget] at hv
              simp only [Bool.and_eq_true] at hv
              dsimp only [substAC0Step, AC0FregeStep.isValid]
              rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel, List.getElem?_map, hget]
              simp only [Option.map_some, Bool.and_eq_true, listSubsetBool_ac0_eq_true_iff,
                List.all_eq_true]
              refine ⟨⟨⟨fun ψ hψ => ?_, fun ψ hψ => ?_⟩, fun ψ hψ => ?_⟩, fun ψ hψ => ?_⟩
              · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hψ
                exact List.mem_map_of_mem ((listSubsetBool_ac0_eq_true_iff S.lhs Γ').mp hv.1.1.1 φ hφ)
              · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hψ
                exact List.mem_map_of_mem ((listSubsetBool_ac0_eq_true_iff S.rhs Δ').mp hv.1.1.2 φ hφ)
              · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hψ
                exact substAC02Formula_hasNoXor σ hnx φ (List.all_eq_true.mp hv.1.2 φ hφ)
              · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hψ
                exact substAC02Formula_hasNoXor σ hnx φ (List.all_eq_true.mp hv.2 φ hφ)
      | cut i j φ Γ Δ =>
          dsimp only [AC0FregeStep.isValid] at hv
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
          dsimp only [substAC0Step, AC0FregeStep.isValid]
          rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel, List.getElem?_map, hv.1,
            List.getElem?_append_right (by omega), Nat.add_sub_cancel, List.getElem?_map, hv.2]
          simp [substAC0Sequent]
      | negL i φ Γ Δ | negR i φ Γ Δ =>
          dsimp only [AC0FregeStep.isValid] at hv
          simp only [decide_eq_true_eq] at hv
          dsimp only [substAC0Step, AC0FregeStep.isValid]
          rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel, List.getElem?_map, hv]
          simp [substAC0Sequent, substAC02Formula]
      | andL i k fs Γ Δ =>
          dsimp only [AC0FregeStep.isValid] at hv
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
          dsimp only [substAC0Step, AC0FregeStep.isValid]
          rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel, List.getElem?_map, hv.2]
          have hk : k < (fs.map (substAC02Formula σ)).length := by rw [List.length_map]; exact hv.1.1
          have hgetd : (fs.map (substAC02Formula σ)).getD k (.const false) =
              substAC02Formula σ (fs.getD k (.const false)) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hv.1.1]
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv.1.1]
          simp only [Option.map_some, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
            hgetd, substAC0Sequent, List.map_cons, and_true]
          refine ⟨hk, fun ψ hψ => ?_⟩
          obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hψ
          exact substAC02Formula_hasNoXor σ hnx φ (hv.1.2 φ hφ)
      | orR i k fs Γ Δ =>
          dsimp only [AC0FregeStep.isValid] at hv
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
          dsimp only [substAC0Step, AC0FregeStep.isValid]
          rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel, List.getElem?_map, hv.2]
          have hk : k < (fs.map (substAC02Formula σ)).length := by rw [List.length_map]; exact hv.1.1
          have hgetd : (fs.map (substAC02Formula σ)).getD k (.const false) =
              substAC02Formula σ (fs.getD k (.const false)) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hv.1.1]
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv.1.1]
          simp only [Option.map_some, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
            hgetd, substAC0Sequent, List.map_cons, and_true]
          refine ⟨hk, fun ψ hψ => ?_⟩
          obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hψ
          exact substAC02Formula_hasNoXor σ hnx φ (hv.1.2 φ hφ)
      | andR idxs fs Γ Δ =>
          dsimp only [AC0FregeStep.isValid] at hv
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
          dsimp only [substAC0Step, AC0FregeStep.isValid]
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_map, List.all_eq_true]
          refine ⟨⟨⟨hv.1.1.1, fun ψ hψ => ?_⟩, fun ψ hψ => ?_⟩, ?_⟩
          · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hψ
            exact substAC02Formula_hasNoXor σ hnx φ (hv.1.1.2 φ hφ)
          · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hψ
            exact substAC02Formula_hasNoXor σ hnx φ (hv.1.2 φ hφ)
          · have hz := substAC0_zip_ok preSeqs prev σ
              (fun x => ⟨Γ, x :: Δ⟩)
              (fun x => ⟨Γ.map (substAC02Formula σ), x :: Δ.map (substAC02Formula σ)⟩)
              (fun _ => rfl) idxs fs (List.all_eq_true.mpr fun p hp => decide_eq_true (hv.2 p hp))
            intro p hp
            exact of_decide_eq_true (List.all_eq_true.mp hz p hp)
      | orL idxs fs Γ Δ =>
          dsimp only [AC0FregeStep.isValid] at hv
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
          dsimp only [substAC0Step, AC0FregeStep.isValid]
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_map, List.all_eq_true]
          refine ⟨⟨⟨hv.1.1.1, fun ψ hψ => ?_⟩, fun ψ hψ => ?_⟩, ?_⟩
          · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hψ
            exact substAC02Formula_hasNoXor σ hnx φ (hv.1.1.2 φ hφ)
          · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hψ
            exact substAC02Formula_hasNoXor σ hnx φ (hv.1.2 φ hφ)
          · have hz := substAC0_zip_ok preSeqs prev σ
              (fun x => ⟨x :: Γ, Δ⟩)
              (fun x => ⟨x :: Γ.map (substAC02Formula σ), Δ.map (substAC02Formula σ)⟩)
              (fun _ => rfl) idxs fs (List.all_eq_true.mpr fun p hp => decide_eq_true (hv.2 p hp))
            intro p hp
            exact of_decide_eq_true (List.all_eq_true.mp hz p hp)

private theorem substAC0StepsValid {A B : Nat} {cnf₁ : CNF A} {cnf₂ : CNF B}
    (preSeqs : List (AC0Sequent B)) (idxOf : Clause A → Nat) (σ : Fin A → AC02Formula B)
    (hpre : ∀ c ∈ cnf₁, preSeqs[idxOf c]? = some ⟨[], [substAC02Formula σ (clauseToAC02 c)]⟩)
    (hnx : ∀ v, (σ v).hasNoXor = true) :
    ∀ (ss : List (AC0FregeStep A)) (prev : List (AC0Sequent A)),
      ac0FregeStepsValid cnf₁ prev ss = true →
      ac0FregeStepsValid cnf₂ (preSeqs ++ prev.map (substAC0Sequent σ))
        (ss.map (substAC0Step preSeqs.length idxOf σ)) = true
  | [], _, _ => rfl
  | s :: ss, prev, hv => by
      simp only [ac0FregeStepsValid, Bool.and_eq_true] at hv
      simp only [List.map_cons, ac0FregeStepsValid, Bool.and_eq_true]
      refine ⟨substAC0Step_valid preSeqs idxOf σ hpre hnx hv.1, ?_⟩
      have h := @substAC0StepsValid _ _ cnf₁ cnf₂ preSeqs idxOf σ hpre hnx ss (prev ++ [s.sequent]) hv.2
      simpa only [substAC0Step_sequent, List.map_append, List.map_singleton, List.append_assoc] using h

private theorem pww_foldl_max_le {N : Nat} (d : Nat) :
    ∀ (xs : List (AC0Sequent N)) (acc : Nat),
      acc ≤ d → (∀ S ∈ xs, S.depth ≤ d) →
      xs.foldl (fun a S => max a S.depth) acc ≤ d
  | [], _, ha, _ => ha
  | x :: xs, acc, ha, hx => by
      dsimp only [List.foldl_cons]
      refine pww_foldl_max_le d xs _ ?_ (fun S hS => hx S (List.mem_cons_of_mem x hS))
      have := hx x List.mem_cons_self
      omega

private theorem pww_foldl_max_mono {N : Nat} :
    ∀ (xs : List (AC0Sequent N)) (a₁ a₂ : Nat),
      a₁ ≤ a₂ → xs.foldl (fun a S => max a S.depth) a₁ ≤ xs.foldl (fun a S => max a S.depth) a₂
  | [], _, _, h => h
  | x :: xs, a₁, a₂, h => by
      dsimp only [List.foldl_cons]
      exact pww_foldl_max_mono xs _ _ (by omega)

private theorem pww_foldl_max_subst_le {A B d₂ : Nat} (σ : Fin A → AC02Formula B)
    (hd : ∀ v, (σ v).depth ≤ d₂) :
    ∀ (xs : List (AC0Sequent A)) (acc : Nat),
      (xs.map (substAC0Sequent σ)).foldl (fun a S => max a S.depth) acc ≤
        max acc (xs.foldl (fun a S => max a S.depth) 0 + d₂)
  | [], acc => by simp
  | x :: xs, acc => by
      have he1 : ((x :: xs).map (substAC0Sequent σ)).foldl (fun a S => max a S.depth) acc =
          (xs.map (substAC0Sequent σ)).foldl (fun a S => max a S.depth)
            (max acc (substAC0Sequent σ x).depth) := rfl
      have he2 : (x :: xs).foldl (fun a S => max a S.depth) 0 =
          xs.foldl (fun a S => max a S.depth) (max 0 x.depth) := rfl
      rw [he1, he2]
      have hx := substAC0Sequent_depth_le σ hd x
      have h1 := pww_foldl_max_subst_le σ hd xs (max acc (substAC0Sequent σ x).depth)
      have h2 := pww_foldl_max_mono xs 0 (max 0 x.depth) (by omega)
      have h3 : max 0 x.depth + d₂ ≤ xs.foldl (fun a S => max a S.depth) (max 0 x.depth) + d₂ := by
        have hle : ∀ (ys : List (AC0Sequent A)) (a : Nat), a ≤ ys.foldl (fun b S => max b S.depth) a := by
          intro ys
          induction ys with
          | nil => intro a; exact Nat.le_refl a
          | cons y ys' ihy =>
              intro a; dsimp only [List.foldl_cons]
              exact Nat.le_trans (Nat.le_max_left a y.depth) (ihy _)
        have := hle xs (max 0 x.depth)
        omega
      omega

private theorem pww_foldl_add_shift {N : Nat} :
    ∀ (xs : List (AC0Sequent N)) (a : Nat),
      xs.foldl (fun acc S => acc + S.size) a = a + xs.foldl (fun acc S => acc + S.size) 0
  | [], a => by simp
  | x :: xs, a => by
      dsimp only [List.foldl_cons]
      rw [pww_foldl_add_shift xs (a + x.size), pww_foldl_add_shift xs (0 + x.size)]
      omega

private theorem pww_foldl_add_le_of {N : Nat} (w : Nat) :
    ∀ (xs : List (AC0Sequent N)) (a : Nat),
      (∀ S ∈ xs, S.size ≤ w) →
      xs.foldl (fun acc S => acc + S.size) a ≤ a + xs.length * w
  | [], _, _ => by simp
  | x :: xs, a, hx => by
      dsimp only [List.foldl_cons, List.length_cons]
      have hx0 := hx x List.mem_cons_self
      have hxs := pww_foldl_add_le_of w xs (a + x.size) (fun S hS => hx S (List.mem_cons_of_mem x hS))
      rw [Nat.add_mul, Nat.one_mul]
      omega

private theorem pww_foldl_add_subst_le {A B Sσ : Nat} (σ : Fin A → AC02Formula B)
    (hSσ : 1 ≤ Sσ) (hsz : ∀ v, (σ v).size ≤ Sσ) :
    ∀ (xs : List (AC0Sequent A)) (a : Nat),
      (xs.map (substAC0Sequent σ)).foldl (fun acc S => acc + S.size) a ≤
        a + xs.foldl (fun acc S => acc + S.size) 0 * Sσ
  | [], a => by simp
  | x :: xs, a => by
      have he1 : ((x :: xs).map (substAC0Sequent σ)).foldl (fun acc S => acc + S.size) a =
          (xs.map (substAC0Sequent σ)).foldl (fun acc S => acc + S.size)
            (a + (substAC0Sequent σ x).size) := rfl
      have he2 : (x :: xs).foldl (fun acc S => acc + S.size) 0 =
          xs.foldl (fun acc S => acc + S.size) (0 + x.size) := rfl
      rw [he1, he2]
      have hx := substAC0Sequent_size_le σ hSσ hsz x
      have hih := pww_foldl_add_subst_le σ hSσ hsz xs (a + (substAC0Sequent σ x).size)
      rw [Nat.zero_add, pww_foldl_add_shift xs x.size, Nat.add_mul]
      omega

/-- **General `AC⁰`-Frege Formula-Substitution Compiler:**
Given any pre-derivation `preSteps` in `cnf₂` of depth `≤ d_pre` containing every substituted axiom
`⇒ σ(clauseToAC02 c)` for `c ∈ cnf₁`, translates any `π : AC0FregeDerivation cnf₁ d₁ target` into
`AC0FregeDerivation cnf₂ (max (d₁ + d₂) d_pre) (substAC0Sequent σ target)` with symbol size at most
`preSym + π.symbolSize * Sσ`. -/
def substAC0Derivation {A B d₁ d₂ d_pre Sσ : Nat} {cnf₁ : CNF A} {cnf₂ : CNF B}
    {target : AC0Sequent A} (σ : Fin A → AC02Formula B)
    (hd : ∀ v, (σ v).depth ≤ d₂) (hnx : ∀ v, (σ v).hasNoXor = true)
    (_hSσ : 1 ≤ Sσ) (_hsz : ∀ v, (σ v).size ≤ Sσ)
    (preSteps : List (AC0FregeStep B))
    (hv_pre : ac0FregeStepsValid cnf₂ [] preSteps = true)
    (hd_pre : ∀ s ∈ preSteps, s.sequent.depth ≤ d_pre)
    (idxOf : Clause A → Nat)
    (hpre : ∀ c ∈ cnf₁,
      preSteps[idxOf c]?.map AC0FregeStep.sequent = some ⟨[], [substAC02Formula σ (clauseToAC02 c)]⟩)
    (π : AC0FregeDerivation cnf₁ d₁ target) :
    AC0FregeDerivation cnf₂ (max (d₁ + d₂) d_pre) (substAC0Sequent σ target) where
  steps := preSteps ++ π.steps.map (substAC0Step preSteps.length idxOf σ)
  valid := by
    rw [ac0FregeStepsValid_append, pww_ac0FregeRun_eq preSteps [], List.nil_append, Bool.and_eq_true]
    have hpre' : ∀ c ∈ cnf₁,
        GetElem?.getElem? (preSteps.map AC0FregeStep.sequent) (idxOf c) =
          some ⟨[], [substAC02Formula σ (clauseToAC02 c)]⟩ := fun c hc => by
      rw [List.getElem?_map]; exact hpre c hc
    refine ⟨hv_pre, ?_⟩
    have hres := substAC0StepsValid (cnf₂ := cnf₂) (preSteps.map AC0FregeStep.sequent) idxOf σ
      hpre' hnx π.steps [] π.valid
    rw [List.length_map, List.map_nil, List.append_nil] at hres
    exact hres
  nonempty := fun hnil => by
    have := congrArg List.length hnil
    rw [List.length_append, List.length_map, List.length_nil] at this
    have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
    omega
  last_eq := by
    rw [pww_ac0FregeRun_eq _ [], List.nil_append, List.map_append, List.map_map,
      List.length_append, List.length_map]
    have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
    have hidx : preSteps.length + π.steps.length - 1 = preSteps.length + (π.steps.length - 1) := by omega
    rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [List.length_map]; omega),
      List.length_map, Nat.add_sub_cancel_left]
    have hlt : π.steps.length - 1 < π.steps.length := Nat.sub_lt hpos Nat.one_pos
    have hlast := π.last_eq
    rw [pww_ac0FregeRun_eq π.steps [], List.nil_append, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some] at hlast
    rw [List.getElem?_map, List.getElem?_eq_getElem hlt]
    simp only [Function.comp_apply, substAC0Step_sequent, hlast, Option.map_some, Option.getD_some]
  depth_le := by
    rw [pww_ac0FregeRun_eq _ [], List.nil_append, List.map_append, List.map_map, List.foldl_append]
    have h1 : (preSteps.map AC0FregeStep.sequent).foldl (fun a S => max a S.depth) 0 ≤ d_pre :=
      pww_foldl_max_le d_pre _ 0 (Nat.zero_le _) fun S hS => by
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hS
        exact hd_pre s hs
    have hcomp : π.steps.map (AC0FregeStep.sequent ∘ substAC0Step preSteps.length idxOf σ) =
        (π.steps.map AC0FregeStep.sequent).map (substAC0Sequent σ) := by
      rw [List.map_map]
      congr 1; funext s; exact substAC0Step_sequent _ _ _ s
    rw [hcomp]
    have h2 := pww_foldl_max_subst_le σ hd (π.steps.map AC0FregeStep.sequent)
      ((preSteps.map AC0FregeStep.sequent).foldl (fun a S => max a S.depth) 0)
    have hπd : (π.steps.map AC0FregeStep.sequent).foldl (fun a S => max a S.depth) 0 ≤ d₁ := by
      simpa [pww_ac0FregeRun_eq π.steps []] using π.depth_le
    omega
  no_xor := by
    rw [pww_ac0FregeRun_eq _ [], List.nil_append, List.map_append, List.all_append,
      Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
    refine ⟨?_, ?_⟩
    · intro S hS
      have hnx_pre := pww_ac0StepsValid_hasNoXor cnf₂ preSteps [] hv_pre (fun _ h => nomatch h) S
      rw [pww_ac0FregeRun_eq preSteps [], List.nil_append] at hnx_pre
      exact hnx_pre hS
    · intro S' hS'
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hS'
      obtain ⟨s0, hs0, rfl⟩ := List.mem_map.mp hs
      rw [substAC0Step_sequent]
      have hmem : s0.sequent ∈ ac0FregeRun [] π.steps := by
        rw [pww_ac0FregeRun_eq π.steps [], List.nil_append]
        exact List.mem_map_of_mem hs0
      have hnx_s := List.all_eq_true.mp π.no_xor s0.sequent hmem
      dsimp only [AC0Sequent.hasNoXor] at hnx_s ⊢
      rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hnx_s ⊢
      refine ⟨fun ψ hψ => ?_, fun ψ hψ => ?_⟩
      · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hψ
        exact substAC02Formula_hasNoXor σ hnx φ (hnx_s.1 φ hφ)
      · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hψ
        exact substAC02Formula_hasNoXor σ hnx φ (hnx_s.2 φ hφ)

/-- **Paris–Wilkie–Woods / Maciel–Pitassi–Woods Depth-`4` Quasi-Polynomial `WPHP_{2n,n}` Theorem:**
For every `n ≥ 2`, `wphpSurplusCNF (2 * n) n` admits a pure `AC⁰`-Frege refutation of constant
depth `4` and quasi-polynomial symbol size `≤ 2 ^ (124 * (ceilLog2 n + 2) ^ 2)`. -/
theorem pww_wphp2n_quasipoly_ac0Frege (n : Nat) (hn : 2 ≤ n) :
    ∃ π : AC0FregeRefutation (wphpSurplusCNF (2 * n) n) 4,
      π.symbolSize ≤ 2 ^ (124 * (ceilLog2 n + 2) ^ 2) := by
  let R := ceilLog2 n
  have hR : 1 ≤ R := by
    by_contra h0
    have hR0 : R = 0 := by omega
    have hle := le_two_pow_ceilLog2 n (by omega)
    dsimp only [R] at hR0; rw [hR0, Nat.pow_zero] at hle; omega
  have hnR : n ≤ 2 ^ R := le_two_pow_ceilLog2 n (by omega)
  rcases pww_wphpSq_depth1 n hn with ⟨pi1, hpi1⟩
  have hhyps := ac0_iterDouble_subst_hyps n (by omega) [] rfl (fun _ h => nomatch h)
  rcases hhyps with ⟨preSteps, hv_pre, hlen_pre, hd_pre, hsz_pre, hmem_pre⟩
  rw [List.nil_append] at hv_pre hmem_pre
  let σ := pwwSubst n (by omega)
  let preSeqs := preSteps.map AC0FregeStep.sequent
  let idxOf : Clause (n * n * n) → Nat := fun c =>
    findSeqIdx preSeqs ⟨[], [substAC02Formula σ (clauseToAC02 c)]⟩
  have hpre : ∀ c ∈ wphpSurplusCNF (n * n) n,
      preSteps[idxOf c]?.map AC0FregeStep.sequent =
        some ⟨[], [substAC02Formula σ (clauseToAC02 c)]⟩ := by
    intro c hc
    have hmem : (⟨[], [substAC02Formula σ (clauseToAC02 c)]⟩ : AC0Sequent (2 * n * n)) ∈ preSeqs :=
      hmem_pre _ (List.mem_map_of_mem hc)
    simpa only [preSeqs, List.getElem?_map] using
      findSeqIdx_getElem? ⟨[], [substAC02Formula σ (clauseToAC02 c)]⟩ preSeqs hmem
  let Sσ := n ^ R * (R + 2) + 1
  have hSσ1 : 1 ≤ Sσ := by dsimp only [Sσ]; omega
  let π := substAC0Derivation (d_pre := 4) (d₂ := 2) σ
    (pwwSubst_depth_le n (by omega)) (pwwSubst_hasNoXor n (by omega))
    hSσ1 (pwwSubst_size_le n (by omega)) preSteps hv_pre
    (fun s hs => hd_pre s hs) idxOf hpre pi1
  have hd_eq : max (1 + 2) 4 = 4 := rfl
  let pi4 : AC0FregeRefutation (wphpSurplusCNF (2 * n) n) 4 := by
    rw [← hd_eq]
    exact {
      steps := π.steps
      valid := π.valid
      nonempty := π.nonempty
      last_eq := π.last_eq
      depth_le := π.depth_le
      no_xor := π.no_xor
    }
  refine ⟨pi4, ?_⟩
  have hsym_eq : pi4.symbolSize = π.symbolSize := by
    dsimp only [AC0FregeDerivation.symbolSize, pi4]; rfl
  rw [hsym_eq]
  dsimp only [AC0FregeDerivation.symbolSize, π, substAC0Derivation]
  rw [pww_ac0FregeRun_eq _ [], List.nil_append, List.map_append, List.foldl_append]
  have hcomp : (pi1.steps.map (substAC0Step preSteps.length idxOf σ)).map AC0FregeStep.sequent =
      (pi1.steps.map AC0FregeStep.sequent).map (substAC0Sequent σ) := by
    simp only [List.map_map]
    congr 1; funext s; exact substAC0Step_sequent _ _ _ s
  rw [hcomp, pww_foldl_add_shift]
  have hpre_sz : preSeqs.foldl (fun acc S => acc + S.size) 0 ≤
      preSteps.length * pwwSubstAC0Width n := by
    have := pww_foldl_add_le_of (pwwSubstAC0Width n) preSeqs 0 fun S hS => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hS
      exact hsz_pre s hs
    rw [List.length_map] at this
    omega
  have hmap_sz := pww_foldl_add_subst_le σ hSσ1 (pwwSubst_size_le n (by omega))
    (pi1.steps.map AC0FregeStep.sequent) 0
  have hpi1_sz : (pi1.steps.map AC0FregeStep.sequent).foldl (fun acc S => acc + S.size) 0 + 1 =
      pi1.symbolSize := by
    dsimp only [AC0FregeDerivation.symbolSize]
    rw [pww_ac0FregeRun_eq pi1.steps [], List.nil_append]
  have hSσ_le : Sσ ≤ 2 ^ (4 * (R + 2) ^ 2) := by
    dsimp only [Sσ]
    have hnr : n ^ R ≤ 2 ^ (R * R) := by
      calc n ^ R ≤ (2 ^ R) ^ R := Nat.pow_le_pow_left hnR R
        _ = 2 ^ (R * R) := by rw [← Nat.pow_mul]
    have hr2 : R + 2 ≤ 2 ^ (R + 1) := by
      induction R with
      | zero => decide
      | succ r ih => rw [Nat.add_right_comm, Nat.pow_succ]; omega
    have h1 := Nat.mul_le_mul hnr hr2
    rw [← Nat.pow_add, ← Nat.add_assoc] at h1
    have h2 : 1 ≤ 2 ^ (R * R + R + 1) := Nat.one_le_two_pow
    have h3 : 2 ^ (R * R + R + 2) = 2 * 2 ^ (R * R + R + 1) := two_pow_mul_eq (by omega)
    have hexp : R * R + R + 2 ≤ 4 * (R + 2) ^ 2 := by nlinarith
    have h4 : 2 ^ (R * R + R + 2) ≤ 2 ^ (4 * (R + 2) ^ 2) :=
      Nat.pow_le_pow_right (by decide) hexp
    omega
  have hW_le : pwwSubstAC0Width n ≤ 2 ^ (4 * (R + 2) ^ 2) := by
    dsimp only [pwwSubstAC0Width, composeAC0SizeCap]
    have hnr : n ^ R + 1 ≤ 2 ^ (R * R + 1) := by
      have h1 : n ^ R ≤ 2 ^ (R * R) := by
        calc n ^ R ≤ (2 ^ R) ^ R := Nat.pow_le_pow_left hnR R
          _ = 2 ^ (R * R) := by rw [← Nat.pow_mul]
      have h2 : 1 ≤ 2 ^ (R * R) := Nat.one_le_two_pow
      rw [Nat.pow_succ]; omega
    have hn1 : n + 1 ≤ 2 ^ (R + 1) := by
      have : 1 ≤ 2 ^ R := Nat.one_le_two_pow; rw [Nat.pow_succ]; omega
    have hr4 : R + 1 + 1 + 2 ≤ 2 ^ (R + 2) := by
      have : ∀ k : Nat, k + 4 ≤ 2 ^ (k + 2) := fun k => by
        induction k with
        | zero => decide
        | succ k ih => rw [Nat.add_right_comm, Nat.pow_succ]; omega
      exact this R
    have hpart1 : n * (n ^ R + 1) * (1 + 1) + 1 ≤ 2 ^ (R * R + R + 3) := by
      have h1 : n * (n ^ R + 1) ≤ 2 ^ (R * R + R + 1) := by
        calc n * (n ^ R + 1) ≤ 2 ^ R * 2 ^ (R * R + 1) := Nat.mul_le_mul hnR hnr
          _ = 2 ^ (R * R + R + 1) := by rw [← Nat.pow_add]; congr 1; omega
      have h2 : n * (n ^ R + 1) * 2 ≤ 2 ^ (R * R + R + 2) := by
        rw [two_pow_mul_eq (by omega : R * R + R + 1 + 1 = R * R + R + 2), Nat.mul_comm 2 _]
        exact Nat.mul_le_mul_right 2 h1
      have h3 : 1 ≤ 2 ^ (R * R + R + 2) := Nat.one_le_two_pow
      have hpow : 2 ^ (R * R + R + 3) = 2 * 2 ^ (R * R + R + 2) := two_pow_mul_eq (by omega)
      omega
    have hpart2 : (n + 1) * (n * (n ^ R + 1) * (1 + 1) + 1) + n * (n ^ R + 1) + n * (1 + 1) + 4 ≤
        2 ^ (R * R + 2 * R + 5) := by
      have ha : (n + 1) * (n * (n ^ R + 1) * (1 + 1) + 1) ≤ 2 ^ (R * R + 2 * R + 4) := by
        calc _ ≤ 2 ^ (R + 1) * 2 ^ (R * R + R + 3) := Nat.mul_le_mul hn1 hpart1
          _ = 2 ^ (R * R + 2 * R + 4) := by rw [← Nat.pow_add]; congr 1; omega
      have hb : n * (n ^ R + 1) + n * (1 + 1) + 4 ≤ 2 ^ (R * R + 2 * R + 4) := by
        have h1 : n * (n ^ R + 1) ≤ 2 ^ (R * R + R + 1) := by
          calc _ ≤ 2 ^ R * 2 ^ (R * R + 1) := Nat.mul_le_mul hnR hnr
            _ = 2 ^ (R * R + R + 1) := by rw [← Nat.pow_add]; congr 1; omega
        have hp1 : 2 ^ (R * R + R + 1) ≤ 2 ^ (R * R + 2 * R + 2) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have hp2 : n * 2 + 4 ≤ 2 ^ (R * R + 2 * R + 2) := by
          have : n * 2 ≤ 2 ^ (R + 1) := by rw [Nat.pow_succ]; omega
          have : 4 ≤ 2 ^ (R + 1) := Nat.le_trans (by decide : 4 ≤ 2 ^ 2)
            (Nat.pow_le_pow_right (by decide) (by omega))
          have hexp : R + 2 ≤ R * R + 2 * R + 2 := by nlinarith
          have hpow1 : 2 ^ (R + 2) ≤ 2 ^ (R * R + 2 * R + 2) := Nat.pow_le_pow_right (by decide) hexp
          have hpow2 : 2 ^ (R + 2) = 2 * 2 ^ (R + 1) := two_pow_mul_eq (by omega)
          omega
        have : 2 ^ (R * R + 2 * R + 4) = 4 * 2 ^ (R * R + 2 * R + 2) := by
          calc 2 ^ (R * R + 2 * R + 4)
              = 2 ^ (2 + (R * R + 2 * R + 2)) := by congr 1; omega
            _ = 2 ^ 2 * 2 ^ (R * R + 2 * R + 2) := Nat.pow_add _ _ _
            _ = 4 * 2 ^ (R * R + 2 * R + 2) := rfl
        omega
      have hpow : 2 ^ (R * R + 2 * R + 5) = 2 * 2 ^ (R * R + 2 * R + 4) :=
        two_pow_mul_eq (by omega)
      omega
    have hprod : 10 * (((n + 1) * (n * (n ^ R + 1) * (1 + 1) + 1) + n * (n ^ R + 1) +
        n * (1 + 1) + 4) * (R + 1 + 1 + 2) + 8) ≤ 2 ^ (R * R + 3 * R + 12) := by
      have h1 := Nat.mul_le_mul hpart2 hr4
      rw [← Nat.pow_add] at h1
      have h8 : 8 ≤ 2 ^ (R * R + 3 * R + 7) := Nat.le_trans (by decide : 8 ≤ 2 ^ 3)
        (Nat.pow_le_pow_right (by decide) (by omega))
      have hpow8 : 2 ^ (R * R + 3 * R + 8) = 2 * 2 ^ (R * R + 3 * R + 7) :=
        two_pow_mul_eq (by omega)
      have hexp : R * R + 2 * R + 5 + (R + 2) = R * R + 3 * R + 7 := by omega
      rw [hexp] at h1
      have h2 := Nat.add_le_add h1 h8
      have h2' : ((n + 1) * (n * (n ^ R + 1) * (1 + 1) + 1) + n * (n ^ R + 1) +
          n * (1 + 1) + 4) * (R + 1 + 1 + 2) + 8 ≤ 2 ^ (R * R + 3 * R + 8) := by omega
      have h10 : 10 ≤ 2 ^ 4 := by decide
      have h3 := Nat.mul_le_mul h10 h2'
      rw [← Nat.pow_add] at h3
      exact Nat.le_trans h3 (Nat.pow_le_pow_right (by decide) (by omega))
    have hexpW : R * R + 3 * R + 12 ≤ 4 * (R + 2) ^ 2 := by nlinarith
    exact Nat.le_trans hprod (Nat.pow_le_pow_right (by decide) hexpW)
  have hiter_le : iterChainAC0Steps n R ≤ 2 ^ (6 * (R + 2) ^ 2) := by
    have hstep_each : ∀ r ≤ R, iterLevelAC0Steps n r ≤ 2 ^ (2 * R * R + 8 * R + 18) := by
      intro r hr
      dsimp only [iterLevelAC0Steps]
      have hdom : iterDoubleDomain n (r + 1) ≤ 2 ^ (2 * R + 2) := by
        rw [iterDoubleDomain_eq]
        have h1 : 2 ^ (r + 1) ≤ 2 ^ (R + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have h2 : 2 * n ≤ 2 ^ (R + 1) := by rw [Nat.pow_succ, Nat.mul_comm 2 _]; omega
        calc 2 ^ (r + 1) * (2 * n) ≤ 2 ^ (R + 1) * 2 ^ (R + 1) := Nat.mul_le_mul h1 h2
          _ = 2 ^ (2 * R + 2) := by rw [← Nat.pow_add]; congr 1; omega
      have hnr : n ^ r ≤ 2 ^ (R * R) := by
        have h1 : n ^ r ≤ n ^ R := Nat.pow_le_pow_right (by omega) hr
        have h2 : n ^ R ≤ (2 ^ R) ^ R := Nat.pow_le_pow_left hnR R
        rw [← Nat.pow_mul] at h2
        exact Nat.le_trans h1 h2
      have h4r : 4 * (r + 1 + 1) + 10 ≤ 2 ^ (R + 5) := by
        have : ∀ k : Nat, k + 4 ≤ 2 ^ (k + 2) := fun k => by
          induction k with
          | zero => decide
          | succ k ih => rw [Nat.add_right_comm, Nat.pow_succ]; omega
        have h1 := this R
        have h2 : 2 ^ (R + 5) = 8 * 2 ^ (R + 2) := by
          rw [show (8 : Nat) = 2 ^ 3 by decide, ← Nat.pow_add]; congr 1; omega
        omega
      have hA : iterDoubleDomain n (r + 1) * (n * (n ^ r * (n * (1 * (4 * (r + 1 + 1) + 4) + 1) + 3) + 1) + 3) ≤
          2 ^ (R * R + 5 * R + 10) := by
        have h1 : 1 * (4 * (r + 1 + 1) + 4) + 1 ≤ 2 ^ (R + 5) := by omega
        have h2 : n * (1 * (4 * (r + 1 + 1) + 4) + 1) + 3 ≤ 2 ^ (2 * R + 6) := by
          have := Nat.mul_le_mul hnR h1
          rw [← Nat.pow_add] at this
          have h3 : 3 ≤ 2 ^ (2 * R + 5) := Nat.le_trans (by decide : 3 ≤ 2 ^ 2)
            (Nat.pow_le_pow_right (by decide) (by omega))
          have hpow : 2 ^ (2 * R + 6) = 2 * 2 ^ (2 * R + 5) := two_pow_mul_eq (by omega)
          have hexp : R + (R + 5) = 2 * R + 5 := by omega
          rw [hexp] at this
          omega
        have h3 : n ^ r * (n * (1 * (4 * (r + 1 + 1) + 4) + 1) + 3) + 1 ≤ 2 ^ (R * R + 2 * R + 7) := by
          have := Nat.mul_le_mul hnr h2
          rw [← Nat.pow_add, show R * R + (2 * R + 6) = R * R + 2 * R + 6 by omega] at this
          have : 1 ≤ 2 ^ (R * R + 2 * R + 6) := Nat.one_le_two_pow
          have hpow : 2 ^ (R * R + 2 * R + 7) = 2 * 2 ^ (R * R + 2 * R + 6) :=
            two_pow_mul_eq (by omega)
          omega
        have h4 : n * (n ^ r * (n * (1 * (4 * (r + 1 + 1) + 4) + 1) + 3) + 1) + 3 ≤
            2 ^ (R * R + 3 * R + 8) := by
          have hmul4 := Nat.mul_le_mul hnR h3
          rw [← Nat.pow_add, show R + (R * R + 2 * R + 7) = R * R + 3 * R + 7 by omega] at hmul4
          have h3l : 3 ≤ 2 ^ (R * R + 3 * R + 7) := Nat.le_trans (by decide : 3 ≤ 2 ^ 2)
            (Nat.pow_le_pow_right (by decide) (by omega))
          have hpow : 2 ^ (R * R + 3 * R + 8) = 2 * 2 ^ (R * R + 3 * R + 7) :=
            two_pow_mul_eq (by omega)
          omega
        have h5 := Nat.mul_le_mul hdom h4
        rw [← Nat.pow_add] at h5
        exact Nat.le_trans h5 (Nat.pow_le_pow_right (by decide) (by omega))
      have hB : iterDoubleDomain n (r + 1) * iterDoubleDomain n (r + 1) * n *
          (n * n ^ r * 1 * (n * n ^ r * 1 * (4 * (r + 1 + 1) + 10) + 2) + 1) ≤
          2 ^ (2 * R * R + 8 * R + 17) := by
        have hnR_le : n * n ^ r * 1 ≤ 2 ^ (R * R + R) := by
          rw [Nat.mul_one]
          calc n * n ^ r ≤ 2 ^ R * 2 ^ (R * R) := Nat.mul_le_mul hnR hnr
            _ = 2 ^ (R * R + R) := by rw [← Nat.pow_add]; congr 1; omega
        have h1 : n * n ^ r * 1 * (4 * (r + 1 + 1) + 10) + 2 ≤ 2 ^ (R * R + 2 * R + 6) := by
          have hmul1 := Nat.mul_le_mul hnR_le h4r
          rw [← Nat.pow_add, show R * R + R + (R + 5) = R * R + 2 * R + 5 by ring] at hmul1
          have h2l : 2 ≤ 2 ^ (R * R + 2 * R + 5) := Nat.le_trans (by decide : 2 ≤ 2 ^ 1)
            (Nat.pow_le_pow_right (by decide) (by omega))
          have hpow : 2 ^ (R * R + 2 * R + 6) = 2 * 2 ^ (R * R + 2 * R + 5) :=
            two_pow_mul_eq (by omega)
          omega
        have h2 : n * n ^ r * 1 * (n * n ^ r * 1 * (4 * (r + 1 + 1) + 10) + 2) + 1 ≤
            2 ^ (2 * R * R + 3 * R + 7) := by
          have hmul2 := Nat.mul_le_mul hnR_le h1
          rw [← Nat.pow_add, show R * R + R + (R * R + 2 * R + 6) = 2 * R * R + 3 * R + 6 by ring] at hmul2
          have h1l : 1 ≤ 2 ^ (2 * R * R + 3 * R + 6) := Nat.one_le_two_pow
          have hpow : 2 ^ (2 * R * R + 3 * R + 7) = 2 * 2 ^ (2 * R * R + 3 * R + 6) :=
            two_pow_mul_eq (by omega)
          omega
        have hdom3 : iterDoubleDomain n (r + 1) * iterDoubleDomain n (r + 1) * n ≤
            2 ^ (5 * R + 4) := by
          calc _ ≤ 2 ^ (2 * R + 2) * 2 ^ (2 * R + 2) * 2 ^ R :=
                Nat.mul_le_mul (Nat.mul_le_mul hdom hdom) hnR
            _ = 2 ^ (5 * R + 4) := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
        have h3 := Nat.mul_le_mul hdom3 h2
        rw [← Nat.pow_add] at h3
        exact Nat.le_trans h3 (Nat.pow_le_pow_right (by decide) (by omega))
      have hexpAB : R * R + 5 * R + 10 ≤ 2 * R * R + 8 * R + 17 := by nlinarith
      have pA : 2 ^ (R * R + 5 * R + 10) ≤ 2 ^ (2 * R * R + 8 * R + 17) :=
        Nat.pow_le_pow_right (by decide) hexpAB
      have hpow : 2 ^ (2 * R * R + 8 * R + 18) = 2 * 2 ^ (2 * R * R + 8 * R + 17) :=
        two_pow_mul_eq (by omega)
      omega
    have hchain : ∀ k ≤ R, iterChainAC0Steps n k ≤ (k + 1) * 2 ^ (2 * R * R + 8 * R + 18) := by
      intro k hk
      induction k with
      | zero =>
          dsimp only [iterChainAC0Steps]
          have h1 : (2 * n) * (4 * n + 4) + ((2 * n) * (2 * n) * n) * 17 ≤ 2 ^ (3 * R + 8) := by
            have hn2 : 2 * n ≤ 2 ^ (R + 1) := by rw [Nat.pow_succ, Nat.mul_comm 2 _]; omega
            have h44 : 4 * n + 4 ≤ 2 ^ (R + 3) := by
              have : 1 ≤ 2 ^ R := Nat.one_le_two_pow
              have : 2 ^ (R + 3) = 8 * 2 ^ R := by
                rw [show (8 : Nat) = 2 ^ 3 by decide, ← Nat.pow_add]; congr 1; omega
              omega
            have ha := Nat.mul_le_mul hn2 h44
            rw [← Nat.pow_add] at ha
            have hb : (2 * n) * (2 * n) * n * 17 ≤ 2 ^ (3 * R + 7) := by
              calc _ ≤ 2 ^ (R + 1) * 2 ^ (R + 1) * 2 ^ R * 2 ^ 5 :=
                    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hn2 hn2) hnR) (by decide)
                _ = 2 ^ (3 * R + 7) := by
                    rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
            have p1 : 2 ^ (R + 1 + (R + 3)) ≤ 2 ^ (3 * R + 7) :=
              Nat.pow_le_pow_right (by decide) (by omega)
            have hpow : 2 ^ (3 * R + 8) = 2 * 2 ^ (3 * R + 7) := two_pow_mul_eq (by omega)
            omega
          rw [Nat.one_mul]
          exact Nat.le_trans h1 (Nat.pow_le_pow_right (by decide) (by omega))
      | succ k ih =>
          dsimp only [iterChainAC0Steps]
          have h1 := ih (by omega)
          have h2 := hstep_each k (by omega)
          rw [Nat.add_mul (k + 1) 1, Nat.one_mul]
          omega
    have hR1 : R + 1 ≤ 2 ^ R := by
      induction R with
      | zero => decide
      | succ r ih => rw [Nat.pow_succ]; omega
    have hmain := Nat.le_trans (hchain R (Nat.le_refl R)) (Nat.mul_le_mul_right _ hR1)
    rw [← Nat.pow_add] at hmain
    have hexp : R + (2 * R * R + 8 * R + 18) ≤ 6 * (R + 2) ^ 2 := by nlinarith
    exact Nat.le_trans hmain (Nat.pow_le_pow_right (by decide) hexp)
  have hlen_wphp : (wphpSurplusCNF (n * n) n).length * 5 ≤ 2 ^ (6 * (R + 2) ^ 2) := by
    have h1 := wphpSurplusCNF_length_le (n * n) n
    have h2 : n * n + n * n * (n * n) * n ≤ 2 ^ (5 * R + 1) := by
      have hn5 : n * n * (n * n) * n ≤ 2 ^ (5 * R) := by
        calc _ ≤ (2 ^ R * 2 ^ R) * (2 ^ R * 2 ^ R) * 2 ^ R :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hnR hnR) (Nat.mul_le_mul hnR hnR)) hnR
          _ = 2 ^ (2 * R) * 2 ^ (2 * R) * 2 ^ R := by rw [← Nat.pow_add, Nat.two_mul]
          _ = 2 ^ (5 * R) := by
              rw [← Nat.pow_add, ← Nat.pow_add, show 2 * R + 2 * R + R = 5 * R by omega]
      have hn2 : n * n ≤ 2 ^ (5 * R) := by
        have := Nat.mul_le_mul hnR hnR; rw [← Nat.pow_add] at this
        exact Nat.le_trans this (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.pow_succ]; omega
    have h3 : (n * n + n * n * (n * n) * n) * 5 ≤ 2 ^ (5 * R + 4) := by
      have := Nat.mul_le_mul h2 (by decide : 5 ≤ 2 ^ 3)
      rw [← Nat.pow_add] at this; exact this
    have hexp : 5 * R + 4 ≤ 6 * (R + 2) ^ 2 := by nlinarith
    exact Nat.le_trans (Nat.mul_le_mul_right 5 h1)
      (Nat.le_trans h3 (Nat.pow_le_pow_right (by decide) hexp))
  have hpre_steps_le : preSteps.length ≤ 2 ^ (7 * (R + 2) ^ 2) := by
    have h1 : 2 ^ (6 * (R + 2) ^ 2) + 2 ^ (6 * (R + 2) ^ 2) = 2 ^ (6 * (R + 2) ^ 2 + 1) :=
      two_pow_add_self_eq rfl
    have hexp : 6 * (R + 2) ^ 2 + 1 ≤ 7 * (R + 2) ^ 2 := by nlinarith
    have h2 : 2 ^ (6 * (R + 2) ^ 2 + 1) ≤ 2 ^ (7 * (R + 2) ^ 2) :=
      Nat.pow_le_pow_right (by decide) hexp
    calc preSteps.length ≤ iterChainAC0Steps n R + (wphpSurplusCNF (n * n) n).length * 5 := hlen_pre
      _ ≤ 2 ^ (6 * (R + 2) ^ 2) + 2 ^ (6 * (R + 2) ^ 2) := Nat.add_le_add hiter_le hlen_wphp
      _ = 2 ^ (6 * (R + 2) ^ 2 + 1) := h1
      _ ≤ 2 ^ (7 * (R + 2) ^ 2) := h2
  have hpre_tot : preSeqs.foldl (fun acc S => acc + S.size) 0 ≤ 2 ^ (11 * (R + 2) ^ 2) := by
    have := Nat.mul_le_mul hpre_steps_le hW_le
    rw [← Nat.pow_add] at this
    have hexp : 7 * (R + 2) ^ 2 + 4 * (R + 2) ^ 2 ≤ 11 * (R + 2) ^ 2 := by nlinarith
    exact Nat.le_trans hpre_sz (Nat.le_trans this (Nat.pow_le_pow_right (by decide) hexp))
  have htail_tot : (pi1.steps.map AC0FregeStep.sequent).foldl (fun acc S => acc + S.size) 0 * Sσ + 1 ≤
      2 ^ (112 * (R + 2) ^ 2) := by
    have ha : (pi1.steps.map AC0FregeStep.sequent).foldl (fun acc S => acc + S.size) 0 * Sσ + 1 ≤
        pi1.symbolSize * Sσ := by
      rw [← hpi1_sz, Nat.add_mul, Nat.one_mul]
      omega
    have hb : pi1.symbolSize * Sσ ≤ 2 ^ (112 * (R + 2) ^ 2) := by
      have := Nat.mul_le_mul hpi1 hSσ_le
      rw [← Nat.pow_add] at this
      have hexp : 108 * (R + 2) ^ 2 + 4 * (R + 2) ^ 2 ≤ 112 * (R + 2) ^ 2 := by nlinarith
      exact Nat.le_trans this (Nat.pow_le_pow_right (by decide) hexp)
    exact Nat.le_trans ha hb
  have hexp11 : 11 * (R + 2) ^ 2 ≤ 112 * (R + 2) ^ 2 := by nlinarith
  have h11 : 2 ^ (11 * (R + 2) ^ 2) ≤ 2 ^ (112 * (R + 2) ^ 2) :=
    Nat.pow_le_pow_right (by decide) hexp11
  have hsum_all : 2 ^ (112 * (R + 2) ^ 2) + 2 ^ (112 * (R + 2) ^ 2) ≤ 2 ^ (124 * (R + 2) ^ 2) := by
    have hpow : 2 ^ (112 * (R + 2) ^ 2) + 2 ^ (112 * (R + 2) ^ 2) = 2 ^ (112 * (R + 2) ^ 2 + 1) :=
      two_pow_add_self_eq rfl
    rw [hpow]
    have hexp : 112 * (R + 2) ^ 2 + 1 ≤ 124 * (R + 2) ^ 2 := by nlinarith
    exact Nat.pow_le_pow_right (by decide) hexp
  dsimp only [R] at h11 hsum_all
  calc (preSteps.map AC0FregeStep.sequent).foldl (fun acc S => acc + S.size) 0 +
        ((pi1.steps.map AC0FregeStep.sequent).map (substAC0Sequent σ)).foldl (fun acc S => acc + S.size) 0 + 1
      ≤ 2 ^ (11 * (ceilLog2 n + 2) ^ 2) +
        ((pi1.steps.map AC0FregeStep.sequent).foldl (fun acc S => acc + S.size) 0 * Sσ + 1) := by
        have hpt : (preSteps.map AC0FregeStep.sequent).foldl (fun acc S => acc + S.size) 0 ≤
            2 ^ (11 * (ceilLog2 n + 2) ^ 2) := by
          dsimp only [R, preSeqs] at hpre_tot; exact hpre_tot
        omega
    _ ≤ 2 ^ (112 * (ceilLog2 n + 2) ^ 2) + 2 ^ (112 * (ceilLog2 n + 2) ^ 2) :=
        Nat.add_le_add h11 htail_tot
    _ ≤ 2 ^ (124 * (ceilLog2 n + 2) ^ 2) := hsum_all

end PNP.ParisWilkieWoodsHalvingCompiler


