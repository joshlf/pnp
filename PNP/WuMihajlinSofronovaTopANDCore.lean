/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Hastad98FormulaShrinkCore
import PNP.Hastad98RestrictionShrink2Core
import PNP.Hastad98AndreevCubicFormulaLBTheorem
import PNP.MultiplexorAndKRWToPNotInNC1
import PNP.KRWMonotoneVsNonMonotoneBarrier

/-!
# Top-`AND` Formula Depth (`(4 - o(1)) log n`), Well-Mixed Sets, & `α = 2` CNF Collapse

This module formalizes the top-`AND` formula-depth lower bound program of Mihajlin and
Sofronova (*CCC / MFCS 2022*, `ECCC:TR22-033`) and Hao Wu (2024, `arXiv:2404.15613`),
tightening `(3 + α / 2 - o(1)) log n` to `(4 - o(1)) log n` for strictly sub-quadratic
top-`AND` depth `0 < α < 2 - o(1)` while proving the sharp `α = 2` collapse to a
`2 ^ (2 * n)`-clause CNF.

## Main Results

1. **Top-`AND` Formula Model & Sharp `α = 2` `2 ^ (2 * n)`-Clause CNF Collapse (`Section 1`):**
   - Defines `TopANDFormula n dTop dSub` (a balanced top `AND` tree of depth `dTop` over
     `2 ^ dTop` De Morgan subformulas each of depth at most `dSub`) and compiles it to a
     `DMFormula n` of depth at most `dTop + dSub`.
   - Proves constructively (`topAND_cnf_collapse`) that at `α = 2` (`dTop = 2 * n`), EVERY
     Boolean function `F : Assignment (2 * n) → Bool` has a `2 ^ (2 * n)`-clause CNF of total
     depth at most `2 * n + Nat.clog 2 (2 * n) + 1`, showing sharply why `α < 2 - o(1)` is
     necessary to surpass `(3 - o(1)) log n` and reach `(4 - o(1)) log n`.
2. **Hao Wu Deterministic Well-Mixed Sets & Bent Inner-Product Theorem (`Section 2`):**
   - Defines the Mihajlin–Sofronova / Wu composition matrix `compOrMatrix f Z x y` and
     per-row zero sets `zeroRows f Z x` over the full function family
     `𝒢 = (Assignment n → Assignment n)`.
   - Proves `wu_allFns_balanced_wellMixed` for any balanced function `f` (e.g. `parityFn n`):
     every `Z ⊆ 𝒢` with `2 ^ s * Z.card ≥ Fintype.card 𝒢` has at most `s` nonempty zero rows.
   - Defines the explicit bent inner-product function `innerProdFn r : Assignment (2 * r) → Bool`,
     proves exact Walsh–Hadamard shift orthogonality (`innerProd_shift_orthogonality`) and
     Lindsey's zero-rectangle bound (`innerProd_zero_rect_card_le : R.card * Y.card ≤ 2 ^ (2 * r)`),
     and derives Hao Wu's sharp product well-mixed theorem (`wu_allFns_bent_wellMixed`) and
     heavy-row bound (`wu_bent_heavy_rows_le`).
3. **Unconditional `(4 - o(1)) log₂ n` Top-`AND` Depth Lower Bound (`Section 3`):**
   - Constructs a hard `2 * k`-bit function with no single-literal conjunct
     (`exists_hard_no_single_lit_conjunct`) via `exists_hard_truthTable`.
   - Proves that no conjunct of a top-`AND` formula for a parity-lifted such function can
     simplify to a single literal on any block-surviving restriction (`conjunct_minLeafSize_ne_one`),
     eliminating the `q · √L` literal term in `Hastad98RestrictionShrink2Core.hastad_small_formula_E2_bound`.
   - Derives the unconditional `E₂` shrinkage dichotomy (`topAND_e2_shrinkage_dichotomy`) and
     flagship `(4 - o(1)) log₂ n` theorem (`topAND_near_four_log_depth_lb`,
     `topAND_beats_any_sub4_exponent`) for strictly sub-`2` top-`AND` depth `dTop < 2 * k`.
4. **Choice-Free Sharpness Witnesses (`Section 4`):**
   - Verifies the `α = 2` CNF collapse at `n = 1, 2`, bent inner-product orthogonality at `r = 1`,
     and `parityFn 2` balancedness strictly by `decide` without classical choice.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.WuMihajlinSofronovaTopANDCore

open PNP.FiniteSearch (Assignment)
open PNP.Hastad98FormulaShrinkCore
open PNP.Hastad98RestrictionShrink2Core
open PNP.Hastad98AndreevCubicFormulaLBTheorem
open PNP.MultiplexorAndKRWToPNotInNC1 (assignMsbNat assignMsbNat_lt natToMsbAssign
  assignMsbNat_natToMsbAssign natToMsbAssign_assignMsbNat)
open PNP.KRWMonotoneVsNonMonotoneBarrier (or2Fn xor2Fn)

/-! ## Section 1: Top-`AND` Formulas & Sharp `α = 2` `2 ^ (2 * n)`-Clause CNF Collapse -/

/-- A De Morgan formula on `n` variables whose top `dTop` binary layers are exclusively `AND` gates,
combining `2 ^ dTop` subformulas each of depth at most `dSub`. -/
structure TopANDFormula (n dTop dSub : Nat) : Type where
  -- The `2 ^ dTop` conjunct subformulas below the top `AND` tree.
  sub : Fin (2 ^ dTop) → DMFormula n
  -- Every subformula has binary-gate depth at most `dSub`.
  sub_depth_le : ∀ t : Fin (2 ^ dTop), (sub t).depth ≤ dSub

/-- Compile a `2 ^ d`-indexed family of formulas into a balanced binary `AND` tree of depth `d`. -/
def balancedAndTree {n : Nat} : (d : Nat) → (Fin (2 ^ d) → DMFormula n) → DMFormula n
  | 0, fs => fs ⟨0, by decide⟩
  | d + 1, fs =>
      .and
        (balancedAndTree d (fun i => fs ⟨i.1, by rw [Nat.pow_succ]; omega⟩))
        (balancedAndTree d (fun i => fs ⟨2 ^ d + i.1, by rw [Nat.pow_succ]; omega⟩))

/-- Semantic evaluation of `balancedAndTree`: returns `true` iff every leaf subformula returns `true`. -/
theorem balancedAndTree_eval_eq_true {n : Nat} :
    ∀ (d : Nat) (fs : Fin (2 ^ d) → DMFormula n) (x : Assignment n),
      (balancedAndTree d fs).eval x = true ↔ ∀ t : Fin (2 ^ d), (fs t).eval x = true
  | 0, fs, x => by
      constructor
      · intro h t
        have ht : t = ⟨0, by decide⟩ := Fin.ext (by omega)
        subst ht; exact h
      · intro h; exact h ⟨0, by decide⟩
  | d + 1, fs, x => by
      dsimp only [balancedAndTree, DMFormula.eval]
      rw [Bool.and_eq_true, balancedAndTree_eval_eq_true d, balancedAndTree_eval_eq_true d]
      constructor
      · rintro ⟨hL, hR⟩ t
        by_cases ht : t.1 < 2 ^ d
        · exact hL ⟨t.1, ht⟩
        · have hge : 2 ^ d ≤ t.1 := Nat.le_of_not_lt ht
          have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
          have htlt : t.1 < 2 ^ d + 2 ^ d := hpow ▸ t.isLt
          have hsub : t.1 - 2 ^ d < 2 ^ d := by omega
          have heq : (⟨2 ^ d + (t.1 - 2 ^ d), by have := t.isLt; omega⟩ : Fin (2 ^ (d + 1))) = t :=
            Fin.ext (by dsimp; omega)
          simpa [heq] using hR ⟨t.1 - 2 ^ d, hsub⟩
      · intro h
        exact ⟨fun i => h _, fun i => h _⟩

/-- Depth bound for `balancedAndTree`: if every child has depth `≤ dSub`, total depth is `≤ d + dSub`. -/
theorem balancedAndTree_depth_le {n : Nat} :
    ∀ (d dSub : Nat) (fs : Fin (2 ^ d) → DMFormula n),
      (∀ t : Fin (2 ^ d), (fs t).depth ≤ dSub) →
      (balancedAndTree d fs).depth ≤ d + dSub
  | 0, dSub, fs, h => by
      simpa [balancedAndTree] using h ⟨0, by decide⟩
  | d + 1, dSub, fs, h => by
      dsimp only [balancedAndTree, DMFormula.depth]
      have hL := balancedAndTree_depth_le d dSub
        (fun i => fs ⟨i.1, by rw [Nat.pow_succ]; omega⟩) (fun i => h _)
      have hR := balancedAndTree_depth_le d dSub
        (fun i => fs ⟨2 ^ d + i.1, by rw [Nat.pow_succ]; omega⟩) (fun i => h _)
      omega

/-- Every `DMFormula n` satisfies `φ.leafSize ≤ 2 ^ φ.depth`. -/
theorem dmFormula_leafSize_le_two_pow_depth {n : Nat} :
    ∀ φ : DMFormula n, φ.leafSize ≤ 2 ^ φ.depth
  | .const _ => Nat.zero_le _
  | .lit _ _ => Nat.le_refl 1
  | .and a b => by
      have ha := dmFormula_leafSize_le_two_pow_depth a
      have hb := dmFormula_leafSize_le_two_pow_depth b
      have h1 : 2 ^ a.depth ≤ 2 ^ max a.depth b.depth :=
        Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
      have h2 : 2 ^ b.depth ≤ 2 ^ max a.depth b.depth :=
        Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
      dsimp only [DMFormula.leafSize, DMFormula.depth]
      rw [Nat.pow_succ, Nat.mul_two]
      omega
  | .or a b => by
      have ha := dmFormula_leafSize_le_two_pow_depth a
      have hb := dmFormula_leafSize_le_two_pow_depth b
      have h1 : 2 ^ a.depth ≤ 2 ^ max a.depth b.depth :=
        Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
      have h2 : 2 ^ b.depth ≤ 2 ^ max a.depth b.depth :=
        Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
      dsimp only [DMFormula.leafSize, DMFormula.depth]
      rw [Nat.pow_succ, Nat.mul_two]
      omega

/-- Compile a `TopANDFormula n dTop dSub` to its canonical `DMFormula n`. -/
def TopANDFormula.toDMFormula {n dTop dSub : Nat} (Φ : TopANDFormula n dTop dSub) : DMFormula n :=
  balancedAndTree dTop Φ.sub

/-- Semantic evaluation of `TopANDFormula.toDMFormula`. -/
theorem TopANDFormula.eval_eq_true {n dTop dSub : Nat} (Φ : TopANDFormula n dTop dSub)
    (x : Assignment n) :
    Φ.toDMFormula.eval x = true ↔ ∀ t : Fin (2 ^ dTop), (Φ.sub t).eval x = true :=
  balancedAndTree_eval_eq_true dTop Φ.sub x

/-- Total depth bound for `TopANDFormula.toDMFormula`: at most `dTop + dSub`. -/
theorem TopANDFormula.depth_le {n dTop dSub : Nat} (Φ : TopANDFormula n dTop dSub) :
    Φ.toDMFormula.depth ≤ dTop + dSub :=
  balancedAndTree_depth_le dTop dSub Φ.sub Φ.sub_depth_le

/-- Every conjunct subformula `Φ.sub t` has leaf size at most `2 ^ dSub`. -/
theorem TopANDFormula.sub_leafSize_le {n dTop dSub : Nat} (Φ : TopANDFormula n dTop dSub)
    (t : Fin (2 ^ dTop)) :
    (Φ.sub t).leafSize ≤ 2 ^ dSub :=
  Nat.le_trans (dmFormula_leafSize_le_two_pow_depth (Φ.sub t))
    (Nat.pow_le_pow_right (by decide) (Φ.sub_depth_le t))

/-- Balanced `OR` tree over a list of `DMFormula n` (using fuel `d` with `l.length ≤ 2 ^ d`). -/
def balancedOrTree {n : Nat} : (d : Nat) → (Fin (2 ^ d) → DMFormula n) → DMFormula n
  | 0, fs => fs ⟨0, by decide⟩
  | d + 1, fs =>
      .or
        (balancedOrTree d (fun i => fs ⟨i.1, by rw [Nat.pow_succ]; omega⟩))
        (balancedOrTree d (fun i => fs ⟨2 ^ d + i.1, by rw [Nat.pow_succ]; omega⟩))

/-- Semantic evaluation of `balancedOrTree`: returns `true` iff some leaf subformula returns `true`. -/
theorem balancedOrTree_eval_eq_true {n : Nat} :
    ∀ (d : Nat) (fs : Fin (2 ^ d) → DMFormula n) (x : Assignment n),
      (balancedOrTree d fs).eval x = true ↔ ∃ t : Fin (2 ^ d), (fs t).eval x = true
  | 0, fs, x => by
      constructor
      · intro h; exact ⟨⟨0, by decide⟩, h⟩
      · rintro ⟨t, ht⟩
        have heq : t = ⟨0, by decide⟩ := Fin.ext (by omega)
        subst heq; exact ht
  | d + 1, fs, x => by
      dsimp only [balancedOrTree, DMFormula.eval]
      rw [Bool.or_eq_true, balancedOrTree_eval_eq_true d, balancedOrTree_eval_eq_true d]
      constructor
      · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
        · exact ⟨⟨i.1, by rw [Nat.pow_succ]; omega⟩, hi⟩
        · exact ⟨⟨2 ^ d + i.1, by rw [Nat.pow_succ]; omega⟩, hi⟩
      · rintro ⟨t, ht⟩
        by_cases hlt : t.1 < 2 ^ d
        · exact Or.inl ⟨⟨t.1, hlt⟩, ht⟩
        · have hge : 2 ^ d ≤ t.1 := Nat.le_of_not_lt hlt
          have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
          have htlt : t.1 < 2 ^ d + 2 ^ d := hpow ▸ t.isLt
          have hsub : t.1 - 2 ^ d < 2 ^ d := by omega
          have heq : (⟨2 ^ d + (t.1 - 2 ^ d), by have := t.isLt; omega⟩ : Fin (2 ^ (d + 1))) = t :=
            Fin.ext (by dsimp; omega)
          exact Or.inr ⟨⟨t.1 - 2 ^ d, hsub⟩, by simpa [heq] using ht⟩

/-- Depth bound for `balancedOrTree`: if every child has depth `≤ dSub`, total depth is `≤ d + dSub`. -/
theorem balancedOrTree_depth_le {n : Nat} :
    ∀ (d dSub : Nat) (fs : Fin (2 ^ d) → DMFormula n),
      (∀ t : Fin (2 ^ d), (fs t).depth ≤ dSub) →
      (balancedOrTree d fs).depth ≤ d + dSub
  | 0, dSub, fs, h => by simpa [balancedOrTree] using h ⟨0, by decide⟩
  | d + 1, dSub, fs, h => by
      dsimp only [balancedOrTree, DMFormula.depth]
      have hL := balancedOrTree_depth_le d dSub
        (fun i => fs ⟨i.1, by rw [Nat.pow_succ]; omega⟩) (fun i => h _)
      have hR := balancedOrTree_depth_le d dSub
        (fun i => fs ⟨2 ^ d + i.1, by rw [Nat.pow_succ]; omega⟩) (fun i => h _)
      omega

private theorem lt_two_pow_log2_succ : ∀ m : Nat, m < 2 ^ (Nat.log2 m + 1) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    if h2 : 2 ≤ m then
      rw [Nat.log2_def]
      simp only [h2, ↓reduceIte, Nat.pow_succ]
      have hih := ih (m / 2) (by omega)
      have hpow : 2 ^ ((m / 2).log2 + 1) = 2 ^ (m / 2).log2 * 2 := Nat.pow_succ 2 _
      omega
    else
      have hpos : 2 ≤ 2 ^ (Nat.log2 m + 1) := by
        rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := Nat.log2 m); omega
      omega

/-- Single `2 * n`-literal CNF clause banning assignment `a : Assignment (2 * n)` when `F a = false`,
or returning `const true` when `F a = true`, with depth `≤ Nat.log2 (2 * n) + 1`. -/
def cnfClauseFor {n : Nat} (F : Assignment (2 * n) → Bool) (a : Assignment (2 * n)) :
    DMFormula (2 * n) :=
  if F a then .const true
  else
    let d := Nat.log2 (2 * n) + 1
    balancedOrTree d fun idx =>
      if h : idx.1 < 2 * n then .lit ⟨idx.1, h⟩ (!a ⟨idx.1, h⟩) else .const false

/-- Depth of `cnfClauseFor F a` is at most `Nat.log2 (2 * n) + 1`. -/
theorem cnfClauseFor_depth_le {n : Nat} (F : Assignment (2 * n) → Bool)
    (a : Assignment (2 * n)) :
    (cnfClauseFor F a).depth ≤ Nat.log2 (2 * n) + 1 := by
  dsimp only [cnfClauseFor]
  split_ifs
  · exact Nat.zero_le _
  · have h0 := balancedOrTree_depth_le (Nat.log2 (2 * n) + 1) 0
      (fun idx => if h : idx.1 < 2 * n then .lit ⟨idx.1, h⟩ (!a ⟨idx.1, h⟩) else .const false)
      (fun idx => by split_ifs <;> rfl)
    omega

/-- Semantic evaluation of `cnfClauseFor F a`: returns `false` iff `F a = false ∧ x = a`. -/
theorem cnfClauseFor_eval {n : Nat} (F : Assignment (2 * n) → Bool)
    (a x : Assignment (2 * n)) :
    (cnfClauseFor F a).eval x = true ↔ (F a = true ∨ x ≠ a) := by
  dsimp only [cnfClauseFor]
  cases hFa : F a with
  | true =>
      simp [DMFormula.eval]
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, false_or]
      rw [balancedOrTree_eval_eq_true]
      have hpow : 2 * n ≤ 2 ^ (Nat.log2 (2 * n) + 1) :=
        Nat.le_of_lt (lt_two_pow_log2_succ (2 * n))
      constructor
      · rintro ⟨idx, hidx⟩ heq
        subst heq
        if hlt : idx.1 < 2 * n then
          simp only [hlt, ↓reduceDIte, DMFormula.eval] at hidx
          cases hbit : x ⟨idx.1, hlt⟩ <;> simp [hbit] at hidx
        else
          simp [hlt, DMFormula.eval] at hidx
      · intro hne
        have hex : ∃ i : Fin (2 * n), x i ≠ a i := by
          cases hany : (List.finRange (2 * n)).any (fun i => x i != a i) with
          | true =>
              rcases List.any_eq_true.mp hany with ⟨i, _, hi⟩
              exact ⟨i, by simpa using hi⟩
          | false =>
              exfalso
              apply hne
              funext i
              have hmem : i ∈ List.finRange (2 * n) := List.mem_finRange i
              have hf : (x i != a i) = false := by
                cases hne_b : (x i != a i) with
                | false => rfl
                | true =>
                    have htr : (List.finRange (2 * n)).any (fun j => x j != a j) = true :=
                      List.any_eq_true.mpr ⟨i, hmem, hne_b⟩
                    rw [hany] at htr
                    cases htr
              simpa using hf
        rcases hex with ⟨i, hi⟩
        refine ⟨⟨i.1, Nat.lt_of_lt_of_le i.isLt hpow⟩, ?_⟩
        simp only [i.isLt, ↓reduceDIte, DMFormula.eval]
        cases hxi : x i <;> cases hai : a i <;> simp_all

/-- **Sharp `α = 2` `2 ^ (2 * n)`-Clause CNF Collapse (`topAND_cnf_collapse`):**
Constructively (choice-free) compiles ANY Boolean function `F : Assignment (2 * n) → Bool`
into a `TopANDFormula (2 * n) (2 * n) (Nat.log2 (2 * n) + 1)` of total depth at most
`2 * n + Nat.log2 (2 * n) + 1` (`= (2 + o(1)) log₂ N` where `N = 2 ^ n`), proving sharply why
top-`AND` lower bounds above `3 log n` require `α < 2 - o(1)` strictly. -/
def topANDCnfCollapse {n : Nat} (F : Assignment (2 * n) → Bool) :
    TopANDFormula (2 * n) (2 * n) (Nat.log2 (2 * n) + 1) where
  sub := fun t => cnfClauseFor F (natToMsbAssign (2 * n) t.1)
  sub_depth_le := fun t => cnfClauseFor_depth_le F (natToMsbAssign (2 * n) t.1)

/-- Correctness and exact depth bound of `topANDCnfCollapse`. -/
theorem topAND_cnf_collapse {n : Nat} (F : Assignment (2 * n) → Bool) :
    (topANDCnfCollapse F).toDMFormula.depth ≤ 2 * n + (Nat.log2 (2 * n) + 1) ∧
    ∀ x : Assignment (2 * n), (topANDCnfCollapse F).toDMFormula.eval x = F x := by
  refine ⟨(topANDCnfCollapse F).depth_le, fun x => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [TopANDFormula.eval_eq_true]
  constructor
  · intro hall
    have hx := hall ⟨assignMsbNat x, assignMsbNat_lt x⟩
    dsimp only [topANDCnfCollapse] at hx
    rw [natToMsbAssign_assignMsbNat x, cnfClauseFor_eval] at hx
    rcases hx with hT | hne
    · exact hT
    · exact False.elim (hne rfl)
  · intro hFx t
    dsimp only [topANDCnfCollapse]
    rw [cnfClauseFor_eval]
    cases hany : (List.finRange (2 * n)).any (fun i => x i != natToMsbAssign (2 * n) t.1 i) with
    | true =>
        right
        intro heq
        rcases List.any_eq_true.mp hany with ⟨i, _, hi⟩
        rw [heq] at hi
        simp at hi
    | false =>
        left
        have heq : x = natToMsbAssign (2 * n) t.1 := by
          funext i
          cases hne_b : (x i != natToMsbAssign (2 * n) t.1 i) with
          | false => simpa using hne_b
          | true =>
              have htr :
                  (List.finRange (2 * n)).any (fun j => x j != natToMsbAssign (2 * n) t.1 j) = true :=
                List.any_eq_true.mpr ⟨i, List.mem_finRange i, hne_b⟩
              rw [hany] at htr
              cases htr
        rw [← heq]
        exact hFx

/-! ## Section 2: Hao Wu ('24) Deterministic Well-Mixed Sets & Bent Inner-Product Theorem -/

/-- Bitwise XOR of two `n`-bit Boolean assignments. -/
def xorVec {n : Nat} (u v : Assignment n) : Assignment n :=
  fun i => xor (u i) (v i)

/-- Bitwise XOR is involutive (`xorVec (xorVec u v) v = u`). -/
@[simp] theorem xorVec_cancel_right {n : Nat} (u v : Assignment n) :
    xorVec (xorVec u v) v = u := by
  funext i; dsimp only [xorVec]; cases u i <;> cases v i <;> rfl

/-- Bitwise XOR is commutative. -/
theorem xorVec_comm {n : Nat} (u v : Assignment n) : xorVec u v = xorVec v u := by
  funext i; dsimp only [xorVec]; cases u i <;> cases v i <;> rfl

/-- Bitwise XOR is associative. -/
theorem xorVec_assoc {n : Nat} (u v w : Assignment n) :
    xorVec (xorVec u v) w = xorVec u (xorVec v w) := by
  funext i; dsimp only [xorVec]; cases u i <;> cases v i <;> cases w i <;> rfl

/-- Mihajlin–Sofronova / Wu composition OR-matrix `M_{f, Z}(x, y) := ⋁_{g ∈ Z} f(g(x) ⊕ y)`. -/
def compOrMatrix {n : Nat} (f : Assignment n → Bool)
    (Z : Finset (Assignment n → Assignment n)) (x y : Assignment n) : Prop :=
  ∃ g ∈ Z, f (xorVec (g x) y) = true

/-- Row-`x` zero set of `M_{f, Z}`: all `y` such that `f(g(x) ⊕ y) = false` for every `g ∈ Z`. -/
def zeroRows {n : Nat} (f : Assignment n → Bool)
    (Z : Finset (Assignment n → Assignment n)) (x : Assignment n) : Finset (Assignment n) :=
  Finset.univ.filter fun y => ∀ g ∈ Z, f (xorVec (g x) y) = false

/-- Output range of `Z` at coordinate `x`: `{ g x | g ∈ Z }`. -/
def rowImage {n : Nat} (Z : Finset (Assignment n → Assignment n))
    (x : Assignment n) : Finset (Assignment n) :=
  Z.image fun g => g x

/-- Product-box upper bound on any subset `Z` of `Assignment n → Assignment n`:
`Z.card ≤ ∏ x, (rowImage Z x).card`. -/
theorem card_le_prod_rowImage {n : Nat} (Z : Finset (Assignment n → Assignment n)) :
    Z.card ≤ ∏ x : Assignment n, (rowImage Z x).card := by
  let box : Finset (Assignment n → Assignment n) :=
    Fintype.piFinset (fun x : Assignment n => rowImage Z x)
  have hsub : Z ⊆ box := by
    intro g hg
    rw [Fintype.mem_piFinset]
    intro x
    exact Finset.mem_image.mpr ⟨g, hg, rfl⟩
  have hcard : box.card = ∏ x : Assignment n, (rowImage Z x).card :=
    Fintype.card_piFinset (fun x => rowImage Z x)
  exact hcard ▸ Finset.card_le_card hsub

/-- Cardinality of the full function family `Assignment n → Assignment n` is `(2 ^ n) ^ (2 ^ n)`. -/
theorem card_allFns (n : Nat) :
    Fintype.card (Assignment n → Assignment n) = (2 ^ n) ^ (2 ^ n) := by
  have hA : Fintype.card (Assignment n) = 2 ^ n := by
    simp [Assignment]
  rw [Fintype.card_fun, hA]

/-- **Hao Wu ('24) Balanced Well-Mixed Theorem (`wu_allFns_balanced_wellMixed`):**
For ANY Boolean function `f : Assignment n → Bool` with `2 * |f⁻¹(false)| ≤ 2 ^ n`
(such as `parityFn n` for `n ≥ 1`), EVERY subset `Z ⊆ (Assignment n → Assignment n)` satisfying
`2 ^ s * Z.card ≥ (2 ^ n) ^ (2 ^ n)` has at most `s` rows `x` where `zeroRows f Z x` is nonempty. -/
theorem wu_allFns_balanced_wellMixed {n s : Nat} (f : Assignment n → Bool)
    (hbal : 2 * (Finset.univ.filter fun z : Assignment n => f z = false).card ≤ 2 ^ n)
    (Z : Finset (Assignment n → Assignment n))
    (hZ : (2 ^ n) ^ (2 ^ n) ≤ 2 ^ s * Z.card) :
    (Finset.univ.filter fun x : Assignment n => (zeroRows f Z x).Nonempty).card ≤ s := by
  let K : Finset (Assignment n) :=
    Finset.univ.filter fun x : Assignment n => (zeroRows f Z x).Nonempty
  have hrow_le : ∀ x : Assignment n,
      (if x ∈ K then 2 else 1) * (rowImage Z x).card ≤ 2 ^ n := by
    intro x
    by_cases hx : x ∈ K
    · simp only [hx, ↓reduceIte]
      have hne : (zeroRows f Z x).Nonempty := (Finset.mem_filter.mp hx).2
      rcases hne with ⟨y₀, hy₀⟩
      have hy₀' : ∀ g ∈ Z, f (xorVec (g x) y₀) = false := (Finset.mem_filter.mp hy₀).2
      -- Inject `rowImage Z x` into `f⁻¹(false)` via `v ↦ xorVec v y₀`.
      have hsub : (rowImage Z x).image (fun v => xorVec v y₀) ⊆
          Finset.univ.filter (fun z : Assignment n => f z = false) := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨v, hv, rfl⟩
        rcases Finset.mem_image.mp hv with ⟨g, hg, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy₀' g hg⟩
      have hinj : Function.Injective (fun v : Assignment n => xorVec v y₀) := fun u₁ u₂ heq => by
        have := congrArg (fun w => xorVec w y₀) heq
        simpa using this
      have hcard_le : (rowImage Z x).card ≤
          (Finset.univ.filter fun z : Assignment n => f z = false).card := by
        rw [← Finset.card_image_of_injective (rowImage Z x) hinj]
        exact Finset.card_le_card hsub
      exact Nat.le_trans (Nat.mul_le_mul_left 2 hcard_le) hbal
    · simp only [hx, ↓reduceIte, Nat.one_mul]
      have hA : (Finset.univ : Finset (Assignment n)).card = 2 ^ n := by simp [Assignment]
      exact hA ▸ Finset.card_le_univ (rowImage Z x)
  have hprod :
      (∏ x : Assignment n, (if x ∈ K then 2 else 1)) *
        (∏ x : Assignment n, (rowImage Z x).card) ≤
      ∏ _x : Assignment n, (2 ^ n) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod fun x _ => hrow_le x
  have hpowK : (∏ x : Assignment n, (if x ∈ K then 2 else 1)) = 2 ^ K.card := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, Nat.mul_one]
    have hfilt : (Finset.univ.filter fun x : Assignment n => x ∈ K) = K := by
      ext x; simp
    rw [hfilt]
  have hpowN : (∏ _x : Assignment n, (2 ^ n)) = (2 ^ n) ^ (2 ^ n) := by
    rw [Finset.prod_const]
    have hA : (Finset.univ : Finset (Assignment n)).card = 2 ^ n := by simp [Assignment]
    rw [hA]
  rw [hpowK, hpowN] at hprod
  have hZmul : 2 ^ K.card * Z.card ≤ (2 ^ n) ^ (2 ^ n) :=
    Nat.le_trans (Nat.mul_le_mul_left _ (card_le_prod_rowImage Z)) hprod
  have hZpos : 0 < Z.card := by
    by_contra h0
    have hZ0 : Z.card = 0 := by omega
    rw [hZ0, Nat.mul_zero] at hZ
    have hpos : 0 < (2 ^ n) ^ (2 ^ n) := Nat.pow_pos (Nat.pow_pos (by decide))
    omega
  have hpow_le : 2 ^ K.card ≤ 2 ^ s :=
    Nat.le_of_mul_le_mul_right (Nat.le_trans hZmul hZ) hZpos
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow_le

/-- Explicit bent inner-product function on `2 * r` bits:
`innerProdFn r z := ⨁_{i < r} (z i ∧ z (r + i))`. -/
def innerProdFn (r : Nat) (z : Assignment (2 * r)) : Bool :=
  (List.finRange r).foldl (fun acc i => xor acc (z ⟨i.1, by omega⟩ && z ⟨r + i.1, by omega⟩)) false

/-- Integer sign `(-1) ^ b` (`1` if `b = false`, `-1` if `b = true`). -/
def boolSign (b : Bool) : Int := if b then -1 else 1

/-- Sign homomorphism: `boolSign (xor a b) = boolSign a * boolSign b`. -/
@[simp] theorem boolSign_xor (a b : Bool) : boolSign (xor a b) = boolSign a * boolSign b := by
  cases a <;> cases b <;> rfl

/-- Fold-XOR sign factorization for `List.foldl (fun acc i => xor acc (h i))`. -/
private theorem boolSign_foldl_xor {α : Type} (h : α → Bool) :
    ∀ (l : List α) (init : Bool),
      boolSign (l.foldl (fun acc a => xor acc (h a)) init) =
        boolSign init * (l.map fun a => boolSign (h a)).prod
  | [], init => by simp
  | a :: as, init => by
      simp only [List.foldl_cons, List.map_cons, List.prod_cons,
        boolSign_foldl_xor h as, boolSign_xor]
      ring

/-- Pair-product formula for `boolSign (innerProdFn r z)`. -/
theorem boolSign_innerProdFn (r : Nat) (z : Assignment (2 * r)) :
    boolSign (innerProdFn r z) =
      ∏ i : Fin r, boolSign (z ⟨i.1, by omega⟩ && z ⟨r + i.1, by omega⟩) := by
  dsimp only [innerProdFn]
  rw [boolSign_foldl_xor]
  have hinit : boolSign false = 1 := rfl
  rw [hinit, one_mul]
  rw [← Fin.prod_univ_def]

/-- Pair-flip sign identity over `Bool`: flipping the shared partner bit negates the product
of two `innerProd` term signs whenever the other coordinate differs (`a₁ ≠ a₂`). -/
private theorem boolSign_and_xor_flip_second :
    ∀ a₁ a₂ b₁ b₂ y₁ y₂ : Bool, a₁ ≠ a₂ →
      boolSign (xor a₁ y₁ && xor b₁ (!y₂)) * boolSign (xor a₂ y₁ && xor b₂ (!y₂)) =
        -(boolSign (xor a₁ y₁ && xor b₁ y₂) * boolSign (xor a₂ y₁ && xor b₂ y₂)) := by
  decide

/-- Symmetric pair-flip sign identity when flipping the first coordinate's partner bit. -/
private theorem boolSign_and_xor_flip_first :
    ∀ a₁ a₂ b₁ b₂ y₁ y₂ : Bool, b₁ ≠ b₂ →
      boolSign (xor a₁ (!y₁) && xor b₁ y₂) * boolSign (xor a₂ (!y₁) && xor b₂ y₂) =
        -(boolSign (xor a₁ y₁ && xor b₁ y₂) * boolSign (xor a₂ y₁ && xor b₂ y₂)) := by
  decide

/-- **Exact Walsh–Hadamard Shift Orthogonality of `innerProdFn r`:**
For any two distinct vectors `v₁ ≠ v₂ : Assignment (2 * r)`,
`∑ y : Assignment (2 * r), boolSign (xor (innerProdFn r (xorVec v₁ y)) (innerProdFn r (xorVec v₂ y))) = 0`. -/
theorem innerProd_shift_orthogonality {r : Nat} {v₁ v₂ : Assignment (2 * r)} (hne : v₁ ≠ v₂) :
    (∑ y : Assignment (2 * r),
      boolSign (xor (innerProdFn r (xorVec v₁ y)) (innerProdFn r (xorVec v₂ y)))) = 0 := by
  have hex : ∃ e : Fin (2 * r), v₁ e ≠ v₂ e := by
    by_contra hall; apply hne; funext e; by_contra hdiff; exact hall ⟨e, hdiff⟩
  rcases hex with ⟨e, he⟩
  -- Pick the paired partner coordinate `p : Fin (2 * r)`.
  let p : Fin (2 * r) :=
    if h : e.1 < r then ⟨r + e.1, by omega⟩ else ⟨e.1 - r, by omega⟩
  let flipP : Assignment (2 * r) → Assignment (2 * r) :=
    fun y => Function.update y p (!y p)
  have hinv : Function.Involutive flipP := fun y => by
    funext c
    by_cases hc : c = p
    · subst hc; simp [flipP]
    · simp [flipP, hc]
  let i0 : Fin r := if h : e.1 < r then ⟨e.1, h⟩ else ⟨e.1 - r, by omega⟩
  let e1 : Fin (2 * r) := ⟨i0.1, by omega⟩
  let e2 : Fin (2 * r) := ⟨r + i0.1, by omega⟩
  have he_or : (e1 = e ∧ p = e2 ∧ e1 ≠ e2) ∨ (e2 = e ∧ p = e1 ∧ e2 ≠ e1) := by
    by_cases heLt : e.1 < r
    · refine Or.inl ⟨Fin.ext (by simp [e1, i0, heLt]), Fin.ext (by simp [p, e2, i0, heLt]), ?_⟩
      intro hEq; have hv := congrArg Fin.val hEq; dsimp only [e1, e2] at hv; omega
    · have hrpos : 0 < r := by have := e.isLt; omega
      refine Or.inr ⟨Fin.ext (by simp [e2, i0, heLt]; omega),
        Fin.ext (by simp [p, e1, i0, heLt]), ?_⟩
      intro hEq; have hv := congrArg Fin.val hEq; dsimp only [e2, e1] at hv; omega
  have hneg : ∀ y : Assignment (2 * r),
      boolSign (xor (innerProdFn r (xorVec v₁ (flipP y))) (innerProdFn r (xorVec v₂ (flipP y)))) =
      -(boolSign (xor (innerProdFn r (xorVec v₁ y)) (innerProdFn r (xorVec v₂ y)))) := by
    intro y
    rw [boolSign_xor, boolSign_xor, boolSign_innerProdFn, boolSign_innerProdFn,
      boolSign_innerProdFn, boolSign_innerProdFn, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
    have hrest :
        (∏ i ∈ Finset.univ.erase i0,
          boolSign (xorVec v₁ (flipP y) ⟨i.1, by omega⟩ && xorVec v₁ (flipP y) ⟨r + i.1, by omega⟩) *
          boolSign (xorVec v₂ (flipP y) ⟨i.1, by omega⟩ && xorVec v₂ (flipP y) ⟨r + i.1, by omega⟩)) =
        (∏ i ∈ Finset.univ.erase i0,
          boolSign (xorVec v₁ y ⟨i.1, by omega⟩ && xorVec v₁ y ⟨r + i.1, by omega⟩) *
          boolSign (xorVec v₂ y ⟨i.1, by omega⟩ && xorVec v₂ y ⟨r + i.1, by omega⟩)) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne_i : i ≠ i0 := (Finset.mem_erase.mp hi).1
      have hp1 : (⟨i.1, by omega⟩ : Fin (2 * r)) ≠ p := by
        intro hEq
        have hv : i.1 = p.1 := congrArg Fin.val hEq
        by_cases heLt : e.1 < r
        · have hpv : p.1 = r + e.1 := by simp [p, heLt]
          omega
        · have hpv : p.1 = e.1 - r := by simp [p, heLt]
          have hi0v : i0.1 = e.1 - r := by simp [i0, heLt]
          exact hne_i (Fin.ext (by omega))
      have hp2 : (⟨r + i.1, by omega⟩ : Fin (2 * r)) ≠ p := by
        intro hEq
        have hv : r + i.1 = p.1 := congrArg Fin.val hEq
        by_cases heLt : e.1 < r
        · have hpv : p.1 = r + e.1 := by simp [p, heLt]
          have hi0v : i0.1 = e.1 := by simp [i0, heLt]
          exact hne_i (Fin.ext (by omega))
        · have hpv : p.1 = e.1 - r := by simp [p, heLt]
          have he2r : e.1 < 2 * r := e.isLt
          omega
      simp [xorVec, flipP, hp1, hp2]
    rw [hrest]
    have hflip_i0 :
        boolSign (xorVec v₁ (flipP y) e1 && xorVec v₁ (flipP y) e2) *
        boolSign (xorVec v₂ (flipP y) e1 && xorVec v₂ (flipP y) e2) =
        -(boolSign (xorVec v₁ y e1 && xorVec v₁ y e2) *
          boolSign (xorVec v₂ y e1 && xorVec v₂ y e2)) := by
      rcases he_or with ⟨he1, hp2, hne12⟩ | ⟨he2, hp1, hne21⟩
      · have hne_val : v₁ e1 ≠ v₂ e1 := by rwa [he1]
        simp only [xorVec, flipP, hp2, Function.update_self, Function.update_of_ne hne12]
        exact boolSign_and_xor_flip_second (v₁ e1) (v₂ e1) (v₁ e2) (v₂ e2) (y e1) (y e2) hne_val
      · have hne_val : v₁ e2 ≠ v₂ e2 := by rwa [he2]
        simp only [xorVec, flipP, hp1, Function.update_self, Function.update_of_ne hne21]
        exact boolSign_and_xor_flip_first (v₁ e1) (v₂ e1) (v₁ e2) (v₂ e2) (y e1) (y e2) hne_val
    change boolSign (xorVec v₁ (flipP y) e1 && xorVec v₁ (flipP y) e2) *
        boolSign (xorVec v₂ (flipP y) e1 && xorVec v₂ (flipP y) e2) * _ =
      -(boolSign (xorVec v₁ y e1 && xorVec v₁ y e2) *
        boolSign (xorVec v₂ y e1 && xorVec v₂ y e2) * _)
    rw [hflip_i0]; ring
  set S : Int := ∑ y : Assignment (2 * r),
    boolSign (xor (innerProdFn r (xorVec v₁ y)) (innerProdFn r (xorVec v₂ y)))
  have hS : S = -S := by
    calc S = ∑ y : Assignment (2 * r),
          boolSign (xor (innerProdFn r (xorVec v₁ (flipP y))) (innerProdFn r (xorVec v₂ (flipP y)))) := by
            symm
            exact Fintype.sum_bijective flipP hinv.bijective _ _ (fun _ => rfl)
      _ = ∑ y : Assignment (2 * r),
          -(boolSign (xor (innerProdFn r (xorVec v₁ y)) (innerProdFn r (xorVec v₂ y)))) :=
            Finset.sum_congr rfl fun y _ => hneg y
      _ = -S := by rw [Finset.sum_neg_distrib]
  omega

/-- **Lindsey's / Bent Zero-Rectangle Bound (`innerProd_zero_rect_card_le`):**
For every `r : Nat` and subsets `R, Y ⊆ Assignment (2 * r)` on which `innerProdFn r (v ⊕ y) = false`
everywhere, `R.card * Y.card ≤ 2 ^ (2 * r)`. -/
theorem innerProd_zero_rect_card_le {r : Nat} (R Y : Finset (Assignment (2 * r)))
    (hzero : ∀ v ∈ R, ∀ y ∈ Y, innerProdFn r (xorVec v y) = false) :
    R.card * Y.card ≤ 2 ^ (2 * r) := by
  by_cases hRY : R.card = 0 ∨ Y.card = 0
  · rcases hRY with h | h <;> simp [h]
  · have hRpos : 0 < R.card := Nat.pos_of_ne_zero (fun h => hRY (Or.inl h))
    have hYpos : 0 < Y.card := Nat.pos_of_ne_zero (fun h => hRY (Or.inr h))
    let rowSum : Assignment (2 * r) → Int :=
      fun y => ∑ v ∈ R, boolSign (innerProdFn r (xorVec v y))
    have hsum_eq : (∑ y ∈ Y, rowSum y) = (R.card : Int) * (Y.card : Int) := by
      have hpt : ∀ y ∈ Y, rowSum y = (R.card : Int) := fun y hy => by
        dsimp only [rowSum]
        calc ∑ v ∈ R, boolSign (innerProdFn r (xorVec v y))
            = ∑ _v ∈ R, (1 : Int) := Finset.sum_congr rfl fun v hv => by
                rw [hzero v hv y hy]; rfl
          _ = (R.card : Int) := by simp
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, mul_comm]
    -- Cauchy–Schwarz on `Y`: `(∑_{y ∈ Y} rowSum y)² ≤ Y.card * ∑_{y ∈ Y} (rowSum y)²`.
    have hcs : (∑ y ∈ Y, rowSum y) ^ 2 ≤ (Y.card : Int) * ∑ y ∈ Y, (rowSum y) ^ 2 := by
      have hnn : (0 : Int) ≤ ∑ a ∈ Y, ∑ b ∈ Y, (rowSum a - rowSum b) ^ 2 :=
        Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
      have hexp : (∑ a ∈ Y, ∑ b ∈ Y, (rowSum a - rowSum b) ^ 2) =
          2 * ((Y.card : Int) * (∑ y ∈ Y, (rowSum y) ^ 2) - (∑ y ∈ Y, rowSum y) ^ 2) := by
        have hterm : ∀ a b : Assignment (2 * r),
            (rowSum a - rowSum b) ^ 2 = (rowSum a) ^ 2 + (rowSum b) ^ 2 - 2 * (rowSum a * rowSum b) :=
          fun a b => by ring
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, sq]
        ring
      linarith
    have hsub_sq : (∑ y ∈ Y, (rowSum y) ^ 2) ≤ ∑ y : Assignment (2 * r), (rowSum y) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun y => sq_nonneg (rowSum y)
    -- Expand `∑_{y ∈ univ} (rowSum y)² = R.card * 2 ^ (2 * r)` via orthogonality!
    have hexpand : (∑ y : Assignment (2 * r), (rowSum y) ^ 2) =
        (R.card : Int) * (2 ^ (2 * r) : Int) := by
      calc (∑ y : Assignment (2 * r), (rowSum y) ^ 2)
          = ∑ y : Assignment (2 * r), ∑ v₁ ∈ R, ∑ v₂ ∈ R,
              boolSign (xor (innerProdFn r (xorVec v₁ y)) (innerProdFn r (xorVec v₂ y))) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            dsimp only [rowSum]
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun v₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v₂ _ => ?_
            rw [boolSign_xor]
        _ = ∑ v₁ ∈ R, ∑ v₂ ∈ R, ∑ y : Assignment (2 * r),
              boolSign (xor (innerProdFn r (xorVec v₁ y)) (innerProdFn r (xorVec v₂ y))) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v₁ _ => Finset.sum_comm
        _ = ∑ v₁ ∈ R, ∑ v₂ ∈ R, (if v₁ = v₂ then (2 ^ (2 * r) : Int) else 0) := by
            refine Finset.sum_congr rfl fun v₁ _ => Finset.sum_congr rfl fun v₂ _ => ?_
            by_cases heq : v₁ = v₂
            · subst heq
              simp only [↓reduceIte]
              have h1 : ∀ y : Assignment (2 * r),
                  boolSign (xor (innerProdFn r (xorVec v₁ y)) (innerProdFn r (xorVec v₁ y))) = 1 :=
                fun y => by cases innerProdFn r (xorVec v₁ y) <;> rfl
              rw [Finset.sum_congr rfl fun y _ => h1 y]
              simp [Assignment]
            · simp only [heq, ↓reduceIte]
              exact innerProd_shift_orthogonality heq
        _ = ∑ v₁ ∈ R, (2 ^ (2 * r) : Int) := by
            refine Finset.sum_congr rfl fun v₁ hv₁ => ?_
            simp [hv₁]
        _ = (R.card : Int) * (2 ^ (2 * r) : Int) := by simp
    have hineq : ((R.card : Int) * (Y.card : Int)) ^ 2 ≤
        (Y.card : Int) * ((R.card : Int) * (2 ^ (2 * r) : Int)) := by
      rw [← hsum_eq]
      exact le_trans hcs (mul_le_mul_of_nonneg_left (le_trans hsub_sq (le_of_eq hexpand))
        (Int.natCast_nonneg _))
    have hRY_pos : (0 : Int) < (R.card : Int) * (Y.card : Int) := by positivity
    have hZ : (R.card : Int) * (Y.card : Int) ≤ (2 ^ (2 * r) : Int) := by
      nlinarith
    exact_mod_cast hZ

/-- **Hao Wu ('24) Sharp Product Well-Mixed Theorem for Bent `innerProdFn r` (`wu_allFns_bent_wellMixed`):**
For EVERY subset `Z ⊆ (Assignment (2 * r) → Assignment (2 * r))` satisfying
`(2 ^ (2 * r)) ^ (2 ^ (2 * r)) ≤ 2 ^ s * Z.card`, the product of all nonempty row-zero counts
is bounded by `2 ^ s`:
`∏ x ∈ (univ.filter fun x => (zeroRows (innerProdFn r) Z x).Nonempty), (zeroRows (innerProdFn r) Z x).card ≤ 2 ^ s`. -/
theorem wu_allFns_bent_wellMixed {r s : Nat}
    (Z : Finset (Assignment (2 * r) → Assignment (2 * r)))
    (hZ : (2 ^ (2 * r)) ^ (2 ^ (2 * r)) ≤ 2 ^ s * Z.card) :
    (∏ x ∈ Finset.univ.filter (fun x : Assignment (2 * r) =>
        (zeroRows (innerProdFn r) Z x).Nonempty),
      (zeroRows (innerProdFn r) Z x).card) ≤ 2 ^ s := by
  let K : Finset (Assignment (2 * r)) :=
    Finset.univ.filter fun x => (zeroRows (innerProdFn r) Z x).Nonempty
  have hrow_le : ∀ x : Assignment (2 * r),
      (if x ∈ K then (zeroRows (innerProdFn r) Z x).card else 1) * (rowImage Z x).card ≤
        2 ^ (2 * r) := by
    intro x
    by_cases hx : x ∈ K
    · simp only [hx, ↓reduceIte]
      rw [Nat.mul_comm]
      apply innerProd_zero_rect_card_le (rowImage Z x) (zeroRows (innerProdFn r) Z x)
      intro v hv y hy
      rcases Finset.mem_image.mp hv with ⟨g, hg, rfl⟩
      exact (Finset.mem_filter.mp hy).2 g hg
    · simp only [hx, ↓reduceIte, Nat.one_mul]
      have hA : (Finset.univ : Finset (Assignment (2 * r))).card = 2 ^ (2 * r) := by
        simp [Assignment]
      exact hA ▸ Finset.card_le_univ (rowImage Z x)
  have hprod :
      (∏ x : Assignment (2 * r), (if x ∈ K then (zeroRows (innerProdFn r) Z x).card else 1)) *
        (∏ x : Assignment (2 * r), (rowImage Z x).card) ≤
      ∏ _x : Assignment (2 * r), (2 ^ (2 * r)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod fun x _ => hrow_le x
  have hKprod :
      (∏ x : Assignment (2 * r), (if x ∈ K then (zeroRows (innerProdFn r) Z x).card else 1)) =
        ∏ x ∈ K, (zeroRows (innerProdFn r) Z x).card := by
    rw [Finset.prod_ite, Finset.prod_const_one, Nat.mul_one]
    have hfilt : (Finset.univ.filter fun x : Assignment (2 * r) => x ∈ K) = K := by
      ext x; simp
    rw [hfilt]
  have hpowN : (∏ _x : Assignment (2 * r), (2 ^ (2 * r))) = (2 ^ (2 * r)) ^ (2 ^ (2 * r)) := by
    rw [Finset.prod_const]
    have hA : (Finset.univ : Finset (Assignment (2 * r))).card = 2 ^ (2 * r) := by
      simp [Assignment]
    rw [hA]
  rw [hKprod, hpowN] at hprod
  have hZmul : (∏ x ∈ K, (zeroRows (innerProdFn r) Z x).card) * Z.card ≤
      (2 ^ (2 * r)) ^ (2 ^ (2 * r)) :=
    Nat.le_trans (Nat.mul_le_mul_left _ (card_le_prod_rowImage Z)) hprod
  have hZpos : 0 < Z.card := by
    by_contra h0
    have hZ0 : Z.card = 0 := by omega
    rw [hZ0, Nat.mul_zero] at hZ
    have hpos : 0 < (2 ^ (2 * r)) ^ (2 ^ (2 * r)) := Nat.pow_pos (Nat.pow_pos (by decide))
    omega
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans hZmul hZ) hZpos

/-- **Heavy-Row Threshold Corollary (`wu_bent_heavy_rows_le`):**
For any row-zero threshold `P ≥ 2`, at most `s / Nat.log 2 P` rows `x` can have at least `P`
zeros in `M_{innerProdFn r, Z}` whenever `2 ^ s * Z.card ≥ |𝒢|`. -/
theorem wu_bent_heavy_rows_le {r s P : Nat} (hP : 2 ≤ P)
    (Z : Finset (Assignment (2 * r) → Assignment (2 * r)))
    (hZ : (2 ^ (2 * r)) ^ (2 ^ (2 * r)) ≤ 2 ^ s * Z.card) :
    (Finset.univ.filter fun x : Assignment (2 * r) =>
      P ≤ (zeroRows (innerProdFn r) Z x).card).card * Nat.log 2 P ≤ s := by
  let K : Finset (Assignment (2 * r)) :=
    Finset.univ.filter fun x => (zeroRows (innerProdFn r) Z x).Nonempty
  let H : Finset (Assignment (2 * r)) :=
    Finset.univ.filter fun x => P ≤ (zeroRows (innerProdFn r) Z x).card
  have hsub : H ⊆ K := fun x hx => by
    have hge : P ≤ (zeroRows (innerProdFn r) Z x).card := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mp (by omega)⟩
  have hge1 : ∀ x ∈ K, 1 ≤ (zeroRows (innerProdFn r) Z x).card := fun x hx =>
    Finset.card_pos.mpr (Finset.mem_filter.mp hx).2
  have hprodH_le_K :
      (∏ x ∈ H, (zeroRows (innerProdFn r) Z x).card) ≤
        ∏ x ∈ K, (zeroRows (innerProdFn r) Z x).card := by
    have hne : ∀ x ∈ K, x ∉ H → 1 ≤ (zeroRows (innerProdFn r) Z x).card := fun x hx _ => hge1 x hx
    exact Finset.prod_le_prod_of_subset_of_one_le hsub hne
  have hpowP : P ^ H.card ≤ ∏ x ∈ H, (zeroRows (innerProdFn r) Z x).card := by
    calc P ^ H.card = ∏ _x ∈ H, P := (Finset.prod_const P).symm
      _ ≤ ∏ x ∈ H, (zeroRows (innerProdFn r) Z x).card :=
          Finset.prod_le_prod fun x hx => (Finset.mem_filter.mp hx).2
  have hpow2 : 2 ^ (H.card * Nat.log 2 P) ≤ 2 ^ s := by
    calc 2 ^ (H.card * Nat.log 2 P)
        = (2 ^ Nat.log 2 P) ^ H.card := by rw [Nat.mul_comm, Nat.pow_mul]
      _ ≤ P ^ H.card := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) _
      _ ≤ ∏ x ∈ H, (zeroRows (innerProdFn r) Z x).card := hpowP
      _ ≤ ∏ x ∈ K, (zeroRows (innerProdFn r) Z x).card := hprodH_le_K
      _ ≤ 2 ^ s := wu_allFns_bent_wellMixed Z hZ
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow2

/-! ## Section 3: Unconditional `(4 - o(1)) log₂ n` Top-`AND` Formula Depth Lower Bound -/

/-- A Boolean function `f : (Fin n → Bool) → Bool` has no single-literal conjunct iff every
coordinate hyperplane `{ x | x i = b }` contains at least one `true` point of `f`. -/
def NoSingleLitConjunct {n : Nat} (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ (i : Fin n) (b : Bool), ∃ x : Fin n → Bool, x i = b ∧ f x = true

private def dropCoordZero {k : Nat} : DMFormula (2 * k) → DMFormula (2 * k - 1)
  | .const b => .const b
  | .lit i pos =>
      if h0 : i.1 = 0 then .const (!pos)
      else .lit ⟨i.1 - 1, by omega⟩ pos
  | .and a b => .and (dropCoordZero a) (dropCoordZero b)
  | .or a b => .or (dropCoordZero a) (dropCoordZero b)

private theorem dropCoordZero_leafSize_le {k : Nat} :
    ∀ ψ : DMFormula (2 * k), (dropCoordZero ψ).leafSize ≤ ψ.leafSize
  | .const _ => Nat.le_refl 0
  | .lit i pos => by
      dsimp only [dropCoordZero, DMFormula.leafSize]
      split_ifs <;> simp [DMFormula.leafSize]
  | .and a b => by
      have ha := dropCoordZero_leafSize_le a
      have hb := dropCoordZero_leafSize_le b
      dsimp only [dropCoordZero, DMFormula.leafSize]; omega
  | .or a b => by
      have ha := dropCoordZero_leafSize_le a
      have hb := dropCoordZero_leafSize_le b
      dsimp only [dropCoordZero, DMFormula.leafSize]; omega

private theorem dropCoordZero_eval {k : Nat} :
    ∀ (ψ : DMFormula (2 * k)) (r : Fin (2 * k - 1) → Bool),
      (dropCoordZero ψ).eval r =
        ψ.eval (fun i => if _h0 : i.1 = 0 then false else r ⟨i.1 - 1, by omega⟩)
  | .const _, _ => rfl
  | .lit i pos, r => by
      dsimp only [dropCoordZero]
      by_cases h0 : i.1 = 0
      · simp only [h0, ↓reduceDIte, DMFormula.eval]
        cases pos <;> rfl
      · simp only [h0, ↓reduceDIte, DMFormula.eval]
  | .and a b, r => by
      dsimp only [dropCoordZero, DMFormula.eval]
      rw [dropCoordZero_eval a r, dropCoordZero_eval b r]
  | .or a b, r => by
      dsimp only [dropCoordZero, DMFormula.eval]
      rw [dropCoordZero_eval a r, dropCoordZero_eval b r]

/-- **Hard Function Without Single-Literal Conjuncts (`exists_hard_no_single_lit_conjunct`):**
For every `k ≥ 3`, XOR-masking a Shannon-hard `(2 * k - 1)`-bit function from
`exists_hard_truthTable` with a fresh coordinate `x_0` produces a `2 * k`-bit Boolean function `f`
satisfying BOTH `2 ^ (2 * k - 1) / (2 * Nat.log 2 (2 * k - 1) + 8) ≤ minLeafSize f` and
`NoSingleLitConjunct f`. -/
theorem exists_hard_no_single_lit_conjunct {k : Nat} (hk : 3 ≤ k) :
    ∃ f : (Fin (2 * k) → Bool) → Bool,
      2 ^ (2 * k - 1) / (2 * Nat.log 2 (2 * k - 1) + 8) ≤ minLeafSize f ∧
      NoSingleLitConjunct f := by
  have hk1 : 4 ≤ 2 * k - 1 := by omega
  obtain ⟨h, hh⟩ := exists_hard_truthTable (k := 2 * k - 1) hk1
  let f : (Fin (2 * k) → Bool) → Bool := fun x =>
    xor (x ⟨0, by omega⟩) (h fun j => x ⟨j.1 + 1, by omega⟩)
  refine ⟨f, ?_, ?_⟩
  · -- Restricting `x 0 := false` recovers `h`, so `minLeafSize h ≤ minLeafSize f`.
    obtain ⟨φ, hφeval, hφsz, _⟩ := exists_minimal_dmFormula f
    have hcomp : ∀ r : Fin (2 * k - 1) → Bool, (dropCoordZero φ).eval r = h r := by
      intro r
      rw [dropCoordZero_eval, hφeval]
      dsimp only [f]
      simp only [↓reduceDIte, Bool.false_xor, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel, Fin.eta]
    have hle : minLeafSize h ≤ minLeafSize f := by
      calc minLeafSize h ≤ (dropCoordZero φ).leafSize := minLeafSize_le_leafSize hcomp
        _ ≤ φ.leafSize := dropCoordZero_leafSize_le φ
        _ = minLeafSize f := hφsz
    exact Nat.le_trans hh hle
  · -- Prove `NoSingleLitConjunct f`: `h` is non-constant (since `2 ^ 5 / 12 = 2 ≤ minLeafSize h`).
    have hmin_ge1 : 1 ≤ minLeafSize h := by
      have hdiv : 1 ≤ 2 ^ (2 * k - 1) / (2 * Nat.log 2 (2 * k - 1) + 8) := by
        apply (Nat.le_div_iff_mul_le (by omega)).mpr
        have hlog : Nat.log 2 (2 * k - 1) ≤ 2 * k - 1 := Nat.log_le_self 2 _
        have hpow : ∀ m : Nat, 5 ≤ m → 2 * m + 8 ≤ 2 ^ m := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => decide
          | succ j hj ih => rw [Nat.pow_succ]; omega
        have h5 : 5 ≤ 2 * k - 1 := by omega
        have := hpow (2 * k - 1) h5
        omega
      omega
    have hnonconst : ∃ r₀ r₁ : Fin (2 * k - 1) → Bool, h r₀ = false ∧ h r₁ = true := by
      by_contra hall
      push Not at hall
      have hconst : (∀ r, h r = false) ∨ (∀ r, h r = true) := by
        by_cases hT : ∃ r₁, h r₁ = true
        · right
          rcases hT with ⟨r₁, hr₁⟩
          intro r
          cases hr : h r
          · exact False.elim ((hall r r₁ hr) hr₁)
          · rfl
        · left
          intro r
          cases hr : h r
          · rfl
          · exact False.elim (hT ⟨r, hr⟩)
      rcases hconst with hF | hT
      · have h0 : minLeafSize h ≤ 0 := minLeafSize_le_leafSize (φ := .const false) (fun r => (hF r).symm)
        omega
      · have h0 : minLeafSize h ≤ 0 := minLeafSize_le_leafSize (φ := .const true) (fun r => (hT r).symm)
        omega
    rcases hnonconst with ⟨r₀, r₁, hr₀, hr₁⟩
    intro i b
    by_cases hi0 : i.1 = 0
    · let rPick : Fin (2 * k - 1) → Bool := if b then r₀ else r₁
      let x : Fin (2 * k) → Bool := fun c =>
        if h0 : c.1 = 0 then b else rPick ⟨c.1 - 1, by omega⟩
      refine ⟨x, ?_, ?_⟩
      · simp [x, hi0]
      · dsimp only [f, x]
        simp only [↓reduceDIte]
        have htail : (fun j : Fin (2 * k - 1) =>
            if h0 : j.1 + 1 = 0 then b else rPick ⟨j.1 + 1 - 1, by omega⟩) = rPick := by
          funext j
          have hne : j.1 + 1 ≠ 0 := by omega
          simp [hne]
        rw [htail]
        cases b <;> simp [rPick, hr₀, hr₁]
    · let rFix : Fin (2 * k - 1) → Bool := fun _ => b
      let x : Fin (2 * k) → Bool := fun c =>
        if h0 : c.1 = 0 then !(h rFix) else rFix ⟨c.1 - 1, by omega⟩
      refine ⟨x, ?_, ?_⟩
      · simp [x, hi0, rFix]
      · dsimp only [f, x]
        simp only [↓reduceDIte]
        have htail : (fun j : Fin (2 * k - 1) =>
            if h0 : j.1 + 1 = 0 then !(h rFix) else rFix ⟨j.1 + 1 - 1, by omega⟩) = rFix := by
          funext j
          have hne : j.1 + 1 ≠ 0 := by omega
          simp [hne]
        rw [htail]
        cases h rFix <;> rfl

/-- **No Single-Literal Conjunct Survives Under `BlocksSurvive` (`conjunct_minLeafSize_ne_one`):**
If `f : (Fin K → Bool) → Bool` satisfies `NoSingleLitConjunct f`, `BlocksSurvive K m ρ` holds,
and `φ : DMFormula (K * m)` is a valid conjunct of `andreevFixed K m f`
(`∀ z, andreevFixed K m f z = true → φ.eval z = true`), then
`minLeafSize (restrictEval φ.eval ρ) ≠ 1`. -/
theorem conjunct_minLeafSize_ne_one {K m : Nat}
    {f : (Fin K → Bool) → Bool} (hno : NoSingleLitConjunct f)
    {φ : DMFormula (K * m)}
    (hconj : ∀ z : Fin (K * m) → Bool, andreevFixed K m f z = true → φ.eval z = true)
    {ρ : Restriction (K * m)} (hsurv : BlocksSurvive K m ρ) :
    minLeafSize (restrictEval φ.eval ρ) ≠ 1 := by
  intro h1
  obtain ⟨ψ, hψeval, hψsz, _⟩ := exists_minimal_dmFormula (restrictEval φ.eval ρ)
  rw [h1] at hψsz
  obtain ⟨e, pos, he_lit⟩ : ∃ (e : Fin (K * m)) (pos : Bool),
      ∀ z : Fin (K * m) → Bool, ψ.eval z = (if pos then z e else !z e) := by
    -- Any `DMFormula` of `leafSize = 1` simplifies to a single literal
    -- (a constant is impossible when `leafSize = 1` is minimal).
    have hdep := dmFormula_depends_one_of_leafSize_one ψ hψsz
    rcases hdep with ⟨e, he⟩
    have hvalF := he (fun _ => false)
    have hvalT := he (fun _ => true)
    -- Evaluate `ψ` at `z e = false` vs `z e = true`: they must differ, else `minLeafSize = 0`.
    by_cases hsame : ψ.eval (fun _ => false) = ψ.eval (fun _ => true)
    · have hconst : ∀ z, ψ.eval z = ψ.eval (fun _ => false) := fun z => by
        cases hze : z e with
        | false => exact he z (fun _ => false) (by simp [hze])
        | true => rw [hsame]; exact he z (fun _ => true) (by simp [hze])
      have h0 : minLeafSize (restrictEval φ.eval ρ) ≤ 0 :=
        minLeafSize_le_leafSize (φ := .const (ψ.eval (fun _ => false)))
          (fun z => by rw [← hψeval z, hconst z]; rfl)
      omega
    · refine ⟨e, ψ.eval (fun _ => true), fun z => ?_⟩
      cases hze : z e with
      | false =>
          have h1' := he z (fun _ => false) (by simp [hze])
          cases hF : ψ.eval (fun _ => false) <;> cases hT : ψ.eval (fun _ => true) <;>
            simp_all
      | true =>
          have h1' := he z (fun _ => true) (by simp [hze])
          cases hF : ψ.eval (fun _ => false) <;> cases hT : ψ.eval (fun _ => true) <;>
            simp_all
  -- Note `ρ e` MUST be `none`, else `restrictEval φ.eval ρ` wouldn't depend on `z e` (`minLeafSize = 0`).
  have hρe : ρ e = none := by
    cases hre : ρ e with
    | none => rfl
    | some b =>
        have hconst : ∀ z, restrictEval φ.eval ρ z = restrictEval φ.eval ρ (Function.update z e (!z e)) := by
          intro z
          dsimp only [restrictEval]
          congr 1; funext c
          by_cases hc : c = e
          · subst hc; simp [fillRestr, hre]
          · simp [fillRestr, hc]
        have h0 := hconst (fun _ => false)
        rw [← hψeval, ← hψeval, he_lit, he_lit] at h0
        cases pos <;> simp at h0
  -- Locate block `j₀` and offset `i₀` of `e` (`0 < m` since `e : Fin (K * m)`).
  have hm : 0 < m := by
    by_contra hm0
    have h0 : m = 0 := by omega
    subst h0
    have := e.isLt; simp at this
  let j₀ : Fin K := ⟨e.1 / m, Nat.div_lt_of_lt_mul (by linarith [e.isLt, mul_comm K m])⟩
  let i₀ : Fin m := ⟨e.1 % m, Nat.mod_lt _ hm⟩
  have he_idx : j₀.1 * m + i₀.1 = e.1 := by
    dsimp only [j₀, i₀]; rw [Nat.mul_comm, Nat.div_add_mod]
  choose aliveIdx halive using hsurv
  -- Pick the alive witness per block: use `i₀` in block `j₀`, and `aliveIdx j` in every other block!
  let pickIdx : Fin K → Fin m := fun j => if j = j₀ then i₀ else aliveIdx j
  have hpick_none : ∀ j : Fin K,
      ρ ⟨j.1 * m + (pickIdx j).1, by
        have hj := j.isLt; have hi := (pickIdx j).isLt
        have hmul : (j.1 + 1) * m ≤ K * m := Nat.mul_le_mul_right m hj
        nlinarith⟩ = none := by
    intro j
    by_cases hj : j = j₀
    · subst hj
      simp only [pickIdx, ↓reduceIte]
      have hfin : (⟨j₀.1 * m + i₀.1, by
        have hj' := j₀.isLt; have hi' := i₀.isLt
        have hmul : (j₀.1 + 1) * m ≤ K * m := Nat.mul_le_mul_right m hj'
        nlinarith⟩ : Fin (K * m)) = e := Fin.ext he_idx
      rw [hfin]; exact hρe
    · simp only [pickIdx, hj, ↓reduceIte]
      exact halive j
  let base : Fin (K * m) → Bool := fun idx => (ρ idx).getD false
  let flip : Fin K → Bool := fun j =>
    parityFn m (fun i : Fin m =>
      base ⟨j.1 * m + i.1, by
        have hj := j.isLt; have hi := i.isLt
        have hmul : (j.1 + 1) * m ≤ K * m := Nat.mul_le_mul_right m hj
        nlinarith⟩)
  -- Choose `a : Fin K → Bool` with `f a = true` and `xor (a j₀) (flip j₀) = !pos`!
  obtain ⟨a, ha_j₀, hfa⟩ := hno j₀ (xor (!pos) (flip j₀))
  let z : Fin (K * m) → Bool := fun idx =>
    let j : Fin K := ⟨idx.1 / m, Nat.div_lt_of_lt_mul (by linarith [idx.isLt, mul_comm K m])⟩
    let i : Fin m := ⟨idx.1 % m, Nat.mod_lt _ hm⟩
    if i = pickIdx j then xor (a j) (flip j) else false
  -- Verify `z e = !pos` so `restrictEval φ.eval ρ z = false`.
  have hze : z e = !pos := by
    dsimp only [z]
    have hj_eq : (⟨e.1 / m, Nat.div_lt_of_lt_mul (by linarith [e.isLt, mul_comm K m])⟩ : Fin K) = j₀ := rfl
    have hi_eq : (⟨e.1 % m, Nat.mod_lt _ hm⟩ : Fin m) = i₀ := rfl
    simp only [hj_eq, hi_eq, pickIdx, ↓reduceIte, ha_j₀]
    cases pos <;> cases flip j₀ <;> rfl
  have hφ_false : restrictEval φ.eval ρ z = false := by
    rw [← hψeval z, he_lit z, hze]
    cases pos <;> rfl
  -- Verify `andreevFixed K m f (fillRestr ρ z) = f a = true`, contradicting `hconj`!
  have handr_true : andreevFixed K m f (fillRestr ρ z) = true := by
    dsimp only [andreevFixed]
    have hpar : (fun j : Fin K =>
        parityFn m (fun i : Fin m =>
          fillRestr ρ z ⟨j.1 * m + i.1, by
            have hj := j.isLt; have hi := i.isLt
            have hmul : (j.1 + 1) * m ≤ K * m := Nat.mul_le_mul_right m hj
            nlinarith⟩)) = a := by
      funext j
      let rowBase : Fin m → Bool := fun i =>
        base ⟨j.1 * m + i.1, by
          have hj := j.isLt; have hi := i.isLt
          have hmul : (j.1 + 1) * m ≤ K * m := Nat.mul_le_mul_right m hj
          nlinarith⟩
      have hrow_eq : (fun i : Fin m =>
          fillRestr ρ z ⟨j.1 * m + i.1, by
            have hj := j.isLt; have hi := i.isLt
            have hmul : (j.1 + 1) * m ≤ K * m := Nat.mul_le_mul_right m hj
            nlinarith⟩) =
          Function.update rowBase (pickIdx j) (xor (a j) (flip j)) := by
        funext i
        have hdiv : (j.1 * m + i.1) / m = j.1 := by
          rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt i.isLt, Nat.add_zero]
        have hmod : (j.1 * m + i.1) % m = i.1 := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
        by_cases hi : i = pickIdx j
        · subst hi
          simp only [fillRestr, hpick_none j, Function.update_self]
          dsimp only [z]
          have hjf : (⟨(j.1 * m + (pickIdx j).1) / m,
            Nat.div_lt_of_lt_mul (by
              have hj' := j.isLt; have hi' := (pickIdx j).isLt
              have hmul : (j.1 + 1) * m ≤ K * m := Nat.mul_le_mul_right m hj'
              nlinarith [mul_comm K m])⟩ : Fin K) = j := Fin.ext hdiv
          have hif : (⟨(j.1 * m + (pickIdx j).1) % m, Nat.mod_lt _ hm⟩ : Fin m) = pickIdx j :=
            Fin.ext hmod
          rw [hjf, hif]
          simp only [↓reduceIte]
          rfl
        · simp only [Function.update_of_ne hi, rowBase, base, fillRestr]
          cases hri : ρ ⟨j.1 * m + i.1, by
            have hj := j.isLt; have hi' := i.isLt
            have hmul : (j.1 + 1) * m ≤ K * m := Nat.mul_le_mul_right m hj
            nlinarith⟩ with
          | some b => rfl
          | none =>
              dsimp only [z]
              have hjf : (⟨(j.1 * m + i.1) / m,
                Nat.div_lt_of_lt_mul (by
                  have hj' := j.isLt; have hi' := i.isLt
                  have hmul : (j.1 + 1) * m ≤ K * m := Nat.mul_le_mul_right m hj'
                  nlinarith [mul_comm K m])⟩ : Fin K) = j := Fin.ext hdiv
              have hif : (⟨(j.1 * m + i.1) % m, Nat.mod_lt _ hm⟩ : Fin m) = i := Fin.ext hmod
              rw [hjf, hif]
              simp only [hi, ↓reduceIte]
      rw [hrow_eq]
      -- `rowBase (pickIdx j) = false` because `ρ` is `none` at `(j, pickIdx j)`.
      have hrb : rowBase (pickIdx j) = false := by
        dsimp only [rowBase, base]
        rw [hpick_none j]; rfl
      have hfl_eq : parityFn m rowBase = flip j := rfl
      cases hval : xor (a j) (flip j) with
      | false =>
          have hupd : Function.update rowBase (pickIdx j) false = rowBase := by
            funext i; by_cases hi : i = pickIdx j <;> simp [hi, hrb]
          rw [hupd, hfl_eq]
          cases ha' : a j <;> cases hfl : flip j <;> simp_all
      | true =>
          have hupd : Function.update rowBase (pickIdx j) true =
              Function.update rowBase (pickIdx j) (!rowBase (pickIdx j)) := by
            rw [hrb]; rfl
          rw [hupd, parityFn_update_not, hfl_eq]
          cases ha' : a j <;> cases hfl : flip j <;> simp_all
    rw [hpar]; exact hfa
  have hφ_true : restrictEval φ.eval ρ z = true := hconj (fillRestr ρ z) handr_true
  rw [hφ_false] at hφ_true
  exact Bool.false_ne_true hφ_true

/-- Subadditivity of `minLeafSize` across a finite `2 ^ dTop`-way conjunction. -/
private theorem minLeafSize_balancedAndTree_le {n : Nat} :
    ∀ (d : Nat) (fs : Fin (2 ^ d) → (Fin n → Bool) → Bool),
      minLeafSize (fun x => (List.finRange (2 ^ d)).all (fun t => fs t x)) ≤
        ∑ t : Fin (2 ^ d), minLeafSize (fs t)
  | 0, fs => by
      have hfn : (fun x => (List.finRange (2 ^ 0)).all (fun t => fs t x)) =
          fs ⟨0, by decide⟩ := by
        funext x
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true, List.mem_finRange, forall_true_left]
        exact ⟨fun h => h ⟨0, by decide⟩, fun h t => by
          have : t = ⟨0, by decide⟩ := Fin.ext (by omega); subst this; exact h⟩
      rw [hfn]
      simp [Fin.sum_univ_one]
  | d + 1, fs => by
      let fsL : Fin (2 ^ d) → (Fin n → Bool) → Bool :=
        fun i => fs ⟨i.1, by rw [Nat.pow_succ]; omega⟩
      let fsR : Fin (2 ^ d) → (Fin n → Bool) → Bool :=
        fun i => fs ⟨2 ^ d + i.1, by rw [Nat.pow_succ]; omega⟩
      have hfn :
          (fun x => (List.finRange (2 ^ (d + 1))).all (fun t => fs t x)) =
          (fun x =>
            (List.finRange (2 ^ d)).all (fun i => fsL i x) &&
            (List.finRange (2 ^ d)).all (fun i => fsR i x)) := by
        funext x
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_true_left]
        constructor
        · intro h; exact ⟨fun i => h _, fun i => h _⟩
        · rintro ⟨hL, hR⟩ t
          by_cases ht : t.1 < 2 ^ d
          · exact hL ⟨t.1, ht⟩
          · have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
            have htlt : t.1 < 2 ^ d + 2 ^ d := hpow ▸ t.isLt
            have hsub : t.1 - 2 ^ d < 2 ^ d := by omega
            have heq : (⟨2 ^ d + (t.1 - 2 ^ d), by have := t.isLt; omega⟩ : Fin (2 ^ (d + 1))) = t :=
              Fin.ext (by dsimp; omega)
            simpa [fsR, heq] using hR ⟨t.1 - 2 ^ d, hsub⟩
      rw [hfn]
      have hsplit : (∑ t : Fin (2 ^ (d + 1)), minLeafSize (fs t)) =
          (∑ i : Fin (2 ^ d), minLeafSize (fsL i)) + (∑ i : Fin (2 ^ d), minLeafSize (fsR i)) := by
        let e : Fin (2 ^ d) ⊕ Fin (2 ^ d) ≃ Fin (2 ^ (d + 1)) :=
          { toFun := fun s => match s with
              | .inl i => ⟨i.1, by rw [Nat.pow_succ]; omega⟩
              | .inr i => ⟨2 ^ d + i.1, by rw [Nat.pow_succ]; omega⟩
            invFun := fun t => if h : t.1 < 2 ^ d then .inl ⟨t.1, h⟩
              else .inr ⟨t.1 - 2 ^ d, by
                have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
                have htlt : t.1 < 2 ^ d + 2 ^ d := hpow ▸ t.isLt
                omega⟩
            left_inv := fun s => by
              cases s with
              | inl i => simp [i.isLt]
              | inr i =>
                  have hnot : ¬ (2 ^ d + i.1 < 2 ^ d) := by omega
                  simp [hnot]
            right_inv := fun t => by
              by_cases h : t.1 < 2 ^ d
              · simp [h]
              · simp [h]; apply Fin.ext; dsimp only; omega }
        rw [← Fintype.sum_equiv e (fun s => minLeafSize (fs (e s))) (fun t => minLeafSize (fs t)) (fun _ => rfl)]
        rw [Fintype.sum_sum_type]
        rfl
      rw [hsplit]
      exact Nat.le_trans (minLeafSize_and_le _ _)
        (Nat.add_le_add (minLeafSize_balancedAndTree_le d fsL) (minLeafSize_balancedAndTree_le d fsR))

/-- Linearity of `restrExpect` over finite sums. -/
private theorem restrExpect_sum {n : Nat} {ι : Type*} (s : Finset ι) (p : ℝ)
    (F : ι → Restriction n → ℝ) :
    restrExpect p (fun ρ => ∑ i ∈ s, F i ρ) = ∑ i ∈ s, restrExpect p (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [restrExpect]
  | insert a s ha ih =>
      have hfn : (fun ρ => ∑ i ∈ insert a s, F i ρ) =
          fun ρ => F a ρ + ∑ i ∈ s, F i ρ := by
        funext ρ; exact Finset.sum_insert ha
      rw [hfn, restrExpect_add, ih, Finset.sum_insert ha]

/-- **Unconditional `E₂` Top-`AND` Shrinkage Dichotomy (`topAND_e2_shrinkage_dichotomy`):**
For any `K ≥ 4`, `m ≥ 4 * K`, `f : (Fin K → Bool) → Bool` satisfying `NoSingleLitConjunct f`,
and any `Φ : TopANDFormula (K * m) dTop dSub` computing `andreevFixed K m f`, at
`p = (Real.log (2 * K) + 1) / m` (`q = p / (1 - p)`):
- Either **Branch 1** holds: `1 < 120 * (centDepth (2 ^ dSub) + 1) * q * Real.sqrt (2 ^ dSub)`
  (forcing `2 ^ dSub = Ω(m² / polylog m)`, so `dTop + dSub ≥ dTop + (2 - o(1)) log₂ n`),
- Or **Branch 2** holds: `(minLeafSize f : ℝ) / 2 ≤ 60 * (centDepth (2 ^ dSub) + 1) * q ^ 2 * 2 ^ (dTop + dSub)`
  (forcing `dTop + dSub ≥ (4 - o(1)) log₂ n` when `minLeafSize f = Ω(2 ^ K / log K)` with `K = 2 * k`). -/
theorem topAND_e2_shrinkage_dichotomy {K m dTop dSub : Nat} (hK : 4 ≤ K) (hm : 4 * K ≤ m)
    {f : (Fin K → Bool) → Bool} (hno : NoSingleLitConjunct f)
    (Φ : TopANDFormula (K * m) dTop dSub)
    (hcomp : ∀ z : Fin (K * m) → Bool, Φ.toDMFormula.eval z = andreevFixed K m f z) :
    let p : ℝ := (Real.log (2 * (K : ℝ)) + 1) / (m : ℝ)
    let q : ℝ := p / (1 - p)
    (1 < 120 * ((centDepth (2 ^ dSub) : ℝ) + 1) * q * Real.sqrt ((2 ^ dSub : Nat) : ℝ)) ∨
    ((minLeafSize f : ℝ) / 2 ≤
      60 * ((centDepth (2 ^ dSub) : ℝ) + 1) * q ^ 2 * ((2 ^ (dTop + dSub) : Nat) : ℝ)) := by
  classical
  intro p q
  by_cases hB1 : 1 < 120 * ((centDepth (2 ^ dSub) : ℝ) + 1) * q * Real.sqrt ((2 ^ dSub : Nat) : ℝ)
  · exact Or.inl hB1
  · right
    have hMcond : 120 * ((centDepth (2 ^ dSub) : ℝ) + 1) * q * Real.sqrt ((2 ^ dSub : Nat) : ℝ) ≤ 1 :=
      le_of_not_gt hB1
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have h2K_pos : (0 : ℝ) < 2 * (K : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (2 * (K : ℝ)) := by
      apply Real.log_pos; exact_mod_cast (by omega : 1 < 2 * K)
    have hlog_le : Real.log (2 * (K : ℝ)) + 1 ≤ 2 * (K : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos h2K_pos]
    have hp0 : 0 < p := by dsimp only [p]; positivity
    have hp_le_half : p ≤ 1 / 2 := by
      dsimp only [p]
      rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 2)]
      have hm_ge : 4 * (K : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hp1 : p < 1 := by linarith
    -- Survival probability: `1 / 2 ≤ restrProb p (BlocksSurvive K m)`.
    have hpow_le : (1 - p) ^ m ≤ Real.exp (-(p * (m : ℝ))) := by
      have h1 : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
      calc (1 - p) ^ m ≤ (Real.exp (-p)) ^ m := pow_le_pow_left₀ (by linarith) h1 m
        _ = Real.exp ((m : ℝ) * (-p)) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (-(p * (m : ℝ))) := by ring_nf
    have hpm : p * (m : ℝ) = Real.log (2 * (K : ℝ)) + 1 := by dsimp only [p]; field_simp
    have hsurv_prob : (1 : ℝ) / 2 ≤ restrProb p (BlocksSurvive K m) := by
      have h1 := andreev_block_survival_prob (k := K) (m := m) (le_of_lt hp0) (le_of_lt hp1)
      have he1 : Real.exp (-(Real.log (2 * (K : ℝ)) + 1)) ≤ 1 / (2 * (K : ℝ)) := by
        rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log h2K_pos]
        have he : Real.exp (-1) ≤ 1 := by rw [Real.exp_le_one_iff]; norm_num
        calc (2 * (K : ℝ))⁻¹ * Real.exp (-1) ≤ (2 * (K : ℝ))⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left he (by positivity)
          _ = 1 / (2 * (K : ℝ)) := by ring
      have hdead : (K : ℝ) * (1 - p) ^ m ≤ 1 / 2 := by
        calc (K : ℝ) * (1 - p) ^ m
            ≤ (K : ℝ) * Real.exp (-(p * (m : ℝ))) := mul_le_mul_of_nonneg_left hpow_le (le_of_lt hK_pos)
          _ = (K : ℝ) * Real.exp (-(Real.log (2 * (K : ℝ)) + 1)) := by rw [hpm]
          _ ≤ (K : ℝ) * (1 / (2 * (K : ℝ))) := mul_le_mul_of_nonneg_left he1 (le_of_lt hK_pos)
          _ = 1 / 2 := by field_simp
      linarith
    -- On every surviving `ρ`, `minLeafSize f ≤ ∑ t, e2Term (minLeafSize (restrictEval (Φ.sub t).eval ρ))`.
    have hpointwise : ∀ ρ : Restriction (K * m), BlocksSurvive K m ρ →
        (minLeafSize f : ℝ) ≤
          ∑ t : Fin (2 ^ dTop), e2Term (minLeafSize (restrictEval (Φ.sub t).eval ρ)) := by
      intro ρ hsurv
      have hge := andreev_minLeafSize_ge_of_blocksSurvive f hsurv
      have hconj_eq : restrictEval (andreevFixed K m f) ρ =
          (fun z => (List.finRange (2 ^ dTop)).all
            (fun t => restrictEval (Φ.sub t).eval ρ z)) := by
        funext z
        apply Bool.eq_iff_iff.mpr
        dsimp only [restrictEval]
        rw [← hcomp (fillRestr ρ z), TopANDFormula.eval_eq_true]
        simp [List.all_eq_true]
      have hsub_sum : minLeafSize (restrictEval (andreevFixed K m f) ρ) ≤
          ∑ t : Fin (2 ^ dTop), minLeafSize (restrictEval (Φ.sub t).eval ρ) := by
        rw [hconj_eq]
        exact minLeafSize_balancedAndTree_le dTop (fun t => restrictEval (Φ.sub t).eval ρ)
      have hsum_cast : (minLeafSize f : ℝ) ≤
          ∑ t : Fin (2 ^ dTop), (minLeafSize (restrictEval (Φ.sub t).eval ρ) : ℝ) := by
        exact_mod_cast Nat.le_trans hge hsub_sum
      refine le_trans hsum_cast (Finset.sum_le_sum fun t _ => ?_)
      have hconj_t : ∀ z : Fin (K * m) → Bool,
          andreevFixed K m f z = true → (Φ.sub t).eval z = true := fun z hz => by
        have hT : Φ.toDMFormula.eval z = true := by rw [hcomp z]; exact hz
        exact (TopANDFormula.eval_eq_true Φ z).mp hT t
      have hne1 : minLeafSize (restrictEval (Φ.sub t).eval ρ) ≠ 1 :=
        conjunct_minLeafSize_ne_one hno hconj_t hsurv
      dsimp only [e2Term]
      set lv := minLeafSize (restrictEval (Φ.sub t).eval ρ)
      by_cases h0 : lv = 0
      · simp [h0]
      · have hge2 : 2 ≤ lv := by omega
        simp [hge2]
    -- Apply `mul_restrProb_le_restrExpect` and sum `hastad_small_formula_E2_bound` over `t`.
    have hmarkov : (minLeafSize f : ℝ) * restrProb p (BlocksSurvive K m) ≤
        restrExpect p (fun ρ =>
          ∑ t : Fin (2 ^ dTop), e2Term (minLeafSize (restrictEval (Φ.sub t).eval ρ))) :=
      mul_restrProb_le_restrExpect (le_of_lt hp0) (le_of_lt hp1)
        (fun ρ => Finset.sum_nonneg fun t _ => e2Term_nonneg _) hpointwise
    have hterm : ∀ t : Fin (2 ^ dTop),
        restrExpect p (fun ρ => e2Term (minLeafSize (restrictEval (Φ.sub t).eval ρ))) ≤
          60 * ((centDepth (2 ^ dSub) : ℝ) + 1) * q ^ 2 * ((2 ^ dSub : Nat) : ℝ) := by
      intro t
      have hE := hastad_small_formula_E2_bound hp0 hp1 hMcond (Φ.sub t).leafSize
        (Φ.sub_leafSize_le t) (.inl (Φ.sub t)) rfl (fun _ => True) isFilter_univ
        (by rw [filterWeight_univ]; norm_num)
      have hE_eq : E2Hole p (fun _ => True) (HoleForm.inl (Φ.sub t)).eval =
          restrExpect p (fun ρ => e2Term (minLeafSize (restrictEval (Φ.sub t).eval ρ))) := by
        unfold E2Hole
        rw [filterExpect_univ]
        congr 1; funext ρ
        have hconst : restrictHole (HoleForm.inl (Φ.sub t)).eval ρ =
            fun x _ => restrictEval (Φ.sub t).eval ρ x := rfl
        rw [hconst, minHoleLeafSize_constZ]
      rw [← hE_eq]
      have hL_le : ((Φ.sub t).leafSize : ℝ) ≤ ((2 ^ dSub : Nat) : ℝ) := by
        exact_mod_cast Φ.sub_leafSize_le t
      have hD_le : (centDepth (Φ.sub t).leafSize : ℝ) ≤ (centDepth (2 ^ dSub) : ℝ) := by
        exact_mod_cast centDepth_mono (Φ.sub_leafSize_le t)
      have hq_nn : 0 ≤ q := div_nonneg (le_of_lt hp0) (by linarith)
      have h1 : 60 * ((centDepth (Φ.sub t).leafSize : ℝ) + 1) * q ^ 2 * ((Φ.sub t).leafSize : ℝ) ≤
          60 * ((centDepth (2 ^ dSub) : ℝ) + 1) * q ^ 2 * ((2 ^ dSub : Nat) : ℝ) := by
        have ha : 60 * ((centDepth (Φ.sub t).leafSize : ℝ) + 1) * q ^ 2 ≤
            60 * ((centDepth (2 ^ dSub) : ℝ) + 1) * q ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg q)
        exact mul_le_mul ha hL_le (Nat.cast_nonneg _) (by positivity)
      exact le_trans hE h1
    have hexp_le :
        restrExpect p (fun ρ =>
          ∑ t : Fin (2 ^ dTop), e2Term (minLeafSize (restrictEval (Φ.sub t).eval ρ))) ≤
        60 * ((centDepth (2 ^ dSub) : ℝ) + 1) * q ^ 2 * ((2 ^ (dTop + dSub) : Nat) : ℝ) := by
      rw [restrExpect_sum]
      calc ∑ t : Fin (2 ^ dTop),
              restrExpect p (fun ρ => e2Term (minLeafSize (restrictEval (Φ.sub t).eval ρ)))
          ≤ ∑ _t : Fin (2 ^ dTop),
              60 * ((centDepth (2 ^ dSub) : ℝ) + 1) * q ^ 2 * ((2 ^ dSub : Nat) : ℝ) :=
            Finset.sum_le_sum fun t _ => hterm t
        _ = ((2 ^ dTop : Nat) : ℝ) *
              (60 * ((centDepth (2 ^ dSub) : ℝ) + 1) * q ^ 2 * ((2 ^ dSub : Nat) : ℝ)) := by
            simp
        _ = 60 * ((centDepth (2 ^ dSub) : ℝ) + 1) * q ^ 2 * ((2 ^ (dTop + dSub) : Nat) : ℝ) := by
            rw [Nat.pow_add, Nat.cast_mul]; ring
    have hL_nn : (0 : ℝ) ≤ (minLeafSize f : ℝ) := Nat.cast_nonneg _
    have hhalf : (minLeafSize f : ℝ) / 2 ≤ (minLeafSize f : ℝ) * restrProb p (BlocksSurvive K m) := by
      nlinarith
    exact le_trans (le_trans hhalf hmarkov) hexp_le

private theorem sixteen_k_sq_le_pow2 : ∀ {k : Nat}, 11 ≤ k → 16 * k ^ 2 ≤ 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
      have hsq : 16 * (j + 1) ^ 2 ≤ 2 * (16 * j ^ 2) := by nlinarith
      calc 16 * (j + 1) ^ 2 ≤ 2 * (16 * j ^ 2) := hsq
        _ ≤ 2 * 2 ^ j := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (j + 1) := by rw [Nat.pow_succ]; ring

/-- **Flagship Unconditional Top-`AND` Formula Depth Lower Bound (`topAND_near_four_log_depth_lb`):**
For every `k ≥ 11`, setting `m := 2 ^ k / (2 * k)` and `n := (2 * k) * m` (with
`2 ^ k / 2 ≤ n ≤ 2 ^ k`), there exists a `2 * k`-bit function `f` (`NoSingleLitConjunct f`)
such that for EVERY `dTop` and `dSub` and EVERY `Φ : TopANDFormula n dTop dSub` computing
`andreevFixed (2 * k) m f`:
- Either `2 ^ (2 * k) / (10^9 * k^4 * (dSub + 2)^2) < 2 ^ dSub` (forcing
  `dTop + dSub ≥ dTop + 2 * k - O(log k)`),
- Or `2 ^ (4 * k) / (10^9 * k^5 * (dSub + 2)) ≤ 2 ^ (dTop + dSub)` (forcing
  `dTop + dSub ≥ 4 * k - O(log k)`). -/
theorem topAND_near_four_log_depth_lb {k : Nat} (hk : 11 ≤ k) :
    let m : Nat := 2 ^ k / (2 * k)
    let n : Nat := (2 * k) * m
    2 ^ k / 2 ≤ n ∧ n ≤ 2 ^ k ∧
    ∃ f : (Fin (2 * k) → Bool) → Bool,
      NoSingleLitConjunct f ∧
      ∀ {dTop dSub : Nat} (Φ : TopANDFormula n dTop dSub),
        (∀ z : Fin n → Bool, Φ.toDMFormula.eval z = andreevFixed (2 * k) m f z) →
        ((2 ^ (2 * k) : ℝ) / ((10 ^ 9 : ℝ) * (k : ℝ) ^ 4 * ((dSub : ℝ) + 2) ^ 2) <
            ((2 ^ dSub : Nat) : ℝ)) ∨
        ((2 ^ (4 * k) : ℝ) / ((10 ^ 9 : ℝ) * (k : ℝ) ^ 5 * ((dSub : ℝ) + 2)) ≤
            ((2 ^ (dTop + dSub) : Nat) : ℝ)) := by
  intro m n
  have h16 : 16 * k ^ 2 ≤ 2 ^ k := sixteen_k_sq_le_pow2 hk
  have hm_ge : 4 * (2 * k) ≤ m := by
    dsimp only [m]
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 2 * k)).mpr (by nlinarith)
  have hn_le : n ≤ 2 ^ k := Nat.mul_div_le (2 ^ k) (2 * k)
  have hn_ge : 2 ^ k / 2 ≤ n := by
    have hdiv := Nat.div_add_mod (2 ^ k) (2 * k)
    have hmod : 2 ^ k % (2 * k) < 2 * k := Nat.mod_lt _ (by omega)
    have h4k : 4 * k ≤ 2 ^ k := by nlinarith
    dsimp only [n, m]; omega
  obtain ⟨f, hf_hard, hf_no⟩ := exists_hard_no_single_lit_conjunct (k := k) (by omega)
  refine ⟨hn_ge, hn_le, f, hf_no, fun {dTop dSub} Φ hcomp => ?_⟩
  have hdich := topAND_e2_shrinkage_dichotomy (K := 2 * k) (m := m) (by omega) hm_ge hf_no Φ hcomp
  set p : ℝ := (Real.log (2 * ((2 * k : Nat) : ℝ)) + 1) / (m : ℝ)
  set q : ℝ := p / (1 - p)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h4k_pos : (0 : ℝ) < 2 * ((2 * k : Nat) : ℝ) := by positivity
  have hlog_le : Real.log (2 * ((2 * k : Nat) : ℝ)) + 1 ≤ 2 * ((2 * k : Nat) : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos h4k_pos]
  have hp_le_half : p ≤ 1 / 2 := by
    dsimp only [p]
    rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 2)]
    have hm_geR : 4 * ((2 * k : Nat) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
    linarith
  have hp_pos : 0 < p := by
    dsimp only [p]
    have hlg : 0 < Real.log (2 * ((2 * k : Nat) : ℝ)) := by
      apply Real.log_pos; exact_mod_cast (by omega : 1 < 2 * (2 * k))
    positivity
  have hq_le_2p : q ≤ 2 * p := by
    dsimp only [q]
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - p)]
    nlinarith
  have hq_nn : 0 ≤ q := div_nonneg (le_of_lt hp_pos) (by linarith)
  have hm_ge_pow : (2 ^ k : ℝ) / (4 * (k : ℝ)) ≤ (m : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have h2 : 2 ^ k ≤ m * (4 * k) := by
      have hdiv := Nat.div_add_mod (2 ^ k) (2 * k)
      have hmod : 2 ^ k % (2 * k) < 2 * k := Nat.mod_lt _ (by omega)
      dsimp only [m]; nlinarith
    exact_mod_cast h2
  have hq_upper : q ≤ 32 * (k : ℝ) ^ 2 / (2 ^ k : ℝ) := by
    have hp_ub : p ≤ 4 * (k : ℝ) / (m : ℝ) := by
      dsimp only [p]
      apply div_le_div_of_nonneg_right _ (le_of_lt hm_pos)
      have hcast4 : 2 * ((2 * k : Nat) : ℝ) = 4 * (k : ℝ) := by push_cast; ring
      linarith
    have h2p_ub : 2 * p ≤ 8 * (k : ℝ) / (m : ℝ) := by
      calc 2 * p ≤ 2 * (4 * (k : ℝ) / (m : ℝ)) := by linarith
        _ = 8 * (k : ℝ) / (m : ℝ) := by ring
    have hdiv_ub : 8 * (k : ℝ) / (m : ℝ) ≤ 32 * (k : ℝ) ^ 2 / (2 ^ k : ℝ) := by
      rw [div_le_div_iff₀ hm_pos (by positivity : (0 : ℝ) < (2 ^ k : ℝ))]
      have h4k : (2 ^ k : ℝ) ≤ 4 * (k : ℝ) * (m : ℝ) := by
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (k : ℝ))).mp hm_ge_pow
        linarith
      nlinarith
    linarith
  have hcent : ((centDepth (2 ^ dSub) : ℝ) + 1) ≤ 3 * ((dSub : ℝ) + 2) := by
    have hc := centDepth_le_log (2 ^ dSub)
    have hlog2 : Nat.log 2 (2 ^ dSub) = dSub := Nat.log_pow (by decide : 1 < 2) dSub
    rw [hlog2] at hc
    have hcR : (centDepth (2 ^ dSub) : ℝ) ≤ 2 * (dSub : ℝ) + 2 := by exact_mod_cast hc
    linarith
  have hcent_nn : (0 : ℝ) ≤ (centDepth (2 ^ dSub) : ℝ) + 1 := by positivity
  have h2k_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  have hd_pos : (0 : ℝ) < (dSub : ℝ) + 2 := by positivity
  rcases hdich with hB1 | hB2
  · left
    have h1 : 120 * ((centDepth (2 ^ dSub) : ℝ) + 1) * q ≤
        11520 * (k : ℝ) ^ 2 * ((dSub : ℝ) + 2) / (2 ^ k : ℝ) := by
      have ha : 120 * ((centDepth (2 ^ dSub) : ℝ) + 1) ≤ 360 * ((dSub : ℝ) + 2) := by linarith
      have hb : 120 * ((centDepth (2 ^ dSub) : ℝ) + 1) * q ≤
          (360 * ((dSub : ℝ) + 2)) * (32 * (k : ℝ) ^ 2 / (2 ^ k : ℝ)) :=
        mul_le_mul ha hq_upper hq_nn (by positivity)
      calc 120 * ((centDepth (2 ^ dSub) : ℝ) + 1) * q
          ≤ (360 * ((dSub : ℝ) + 2)) * (32 * (k : ℝ) ^ 2 / (2 ^ k : ℝ)) := hb
        _ = 11520 * (k : ℝ) ^ 2 * ((dSub : ℝ) + 2) / (2 ^ k : ℝ) := by ring
    have h2 : (1 : ℝ) <
        (11520 * (k : ℝ) ^ 2 * ((dSub : ℝ) + 2) / (2 ^ k : ℝ)) *
          Real.sqrt ((2 ^ dSub : Nat) : ℝ) := by
      have hsqrt_nn : 0 ≤ Real.sqrt ((2 ^ dSub : Nat) : ℝ) := Real.sqrt_nonneg _
      have hmul := mul_le_mul_of_nonneg_right h1 hsqrt_nn
      linarith
    have h3 : (2 ^ k : ℝ) <
        11520 * (k : ℝ) ^ 2 * ((dSub : ℝ) + 2) * Real.sqrt ((2 ^ dSub : Nat) : ℝ) := by
      have hmul := mul_lt_mul_of_pos_right h2 h2k_pos
      have hsimp : (11520 * (k : ℝ) ^ 2 * ((dSub : ℝ) + 2) / (2 ^ k : ℝ)) *
          Real.sqrt ((2 ^ dSub : Nat) : ℝ) * (2 ^ k : ℝ) =
          11520 * (k : ℝ) ^ 2 * ((dSub : ℝ) + 2) * Real.sqrt ((2 ^ dSub : Nat) : ℝ) := by
        field_simp
      linarith
    have hsq : (2 ^ k : ℝ) ^ 2 <
        (11520 * (k : ℝ) ^ 2 * ((dSub : ℝ) + 2) * Real.sqrt ((2 ^ dSub : Nat) : ℝ)) ^ 2 := by
      nlinarith
    have hsq_rhs :
        (11520 * (k : ℝ) ^ 2 * ((dSub : ℝ) + 2) * Real.sqrt ((2 ^ dSub : Nat) : ℝ)) ^ 2 =
        132710400 * (k : ℝ) ^ 4 * ((dSub : ℝ) + 2) ^ 2 * ((2 ^ dSub : Nat) : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      ring
    have hsq_lhs : (2 ^ k : ℝ) ^ 2 = (2 ^ (2 * k) : ℝ) := by
      rw [← pow_mul, mul_comm]
    rw [hsq_lhs, hsq_rhs] at hsq
    rw [div_lt_iff₀ (by positivity)]
    have hconst : (132710400 : ℝ) ≤ (10 ^ 9 : ℝ) := by norm_num
    have hpos_fac : 0 ≤ (k : ℝ) ^ 4 * ((dSub : ℝ) + 2) ^ 2 * ((2 ^ dSub : Nat) : ℝ) := by
      positivity
    nlinarith
  · right
    -- Lower bound `minLeafSize f / 2 ≥ 2 ^ (2 * k) / (40 * k)`.
    have hden_le : 2 * Nat.log 2 (2 * k - 1) + 8 ≤ 5 * k := by
      have hl : Nat.log 2 (2 * k - 1) ≤ 2 * k - 1 := Nat.log_le_self 2 _
      omega
    have hdiv_ge : 2 ^ (2 * k - 1) / (5 * k) ≤ minLeafSize f :=
      Nat.le_trans (Nat.div_le_div_left hden_le (by omega)) hf_hard
    have h2k_sq : 2 ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by
      have heq : 2 * k = (2 * k - 1) + 1 := by omega
      conv_lhs => rw [heq, Nat.pow_succ, Nat.mul_comm]
    have hbig : 10 * k ≤ 2 ^ (2 * k - 1) := by
      have hpow1 : 2 ^ k ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      nlinarith
    have hlf_lb : (2 ^ (2 * k) : ℝ) / (40 * (k : ℝ)) ≤ (minLeafSize f : ℝ) / 2 := by
      have hnat_div : 2 ^ (2 * k - 1) ≤ (2 ^ (2 * k - 1) / (5 * k) + 1) * (5 * k) := by
        have := Nat.div_add_mod (2 ^ (2 * k - 1)) (5 * k)
        have hm' : 2 ^ (2 * k - 1) % (5 * k) < 5 * k := Nat.mod_lt _ (by omega)
        nlinarith
      have hreal_div : (2 ^ (2 * k - 1) : ℝ) ≤
          (((2 ^ (2 * k - 1) / (5 * k) : Nat) : ℝ) + 1) * (5 * (k : ℝ)) := by
        exact_mod_cast hnat_div
      have hmf : ((2 ^ (2 * k - 1) / (5 * k) : Nat) : ℝ) ≤ (minLeafSize f : ℝ) := by
        exact_mod_cast hdiv_ge
      have h2k_eqR : (2 ^ (2 * k) : ℝ) = 2 * (2 ^ (2 * k - 1) : ℝ) := by
        exact_mod_cast h2k_sq
      have hbigR : 10 * (k : ℝ) ≤ (2 ^ (2 * k - 1) : ℝ) := by exact_mod_cast hbig
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 40 * (k : ℝ))]
      nlinarith
    have hq_sq : q ^ 2 ≤ (32 * (k : ℝ) ^ 2 / (2 ^ k : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hq_nn hq_upper 2
    have hRHS_ub :
        60 * ((centDepth (2 ^ dSub) : ℝ) + 1) * q ^ 2 * ((2 ^ (dTop + dSub) : Nat) : ℝ) ≤
        184320 * (k : ℝ) ^ 4 * ((dSub : ℝ) + 2) / (2 ^ (2 * k) : ℝ) *
          ((2 ^ (dTop + dSub) : Nat) : ℝ) := by
      have ha : 60 * ((centDepth (2 ^ dSub) : ℝ) + 1) ≤ 180 * ((dSub : ℝ) + 2) := by linarith
      have hb : 60 * ((centDepth (2 ^ dSub) : ℝ) + 1) * q ^ 2 ≤
          (180 * ((dSub : ℝ) + 2)) * (32 * (k : ℝ) ^ 2 / (2 ^ k : ℝ)) ^ 2 :=
        mul_le_mul ha hq_sq (sq_nonneg q) (by positivity)
      have hsq2 : (2 ^ k : ℝ) ^ 2 = (2 ^ (2 * k) : ℝ) := by rw [← pow_mul, mul_comm]
      have hsimp : (180 * ((dSub : ℝ) + 2)) * (32 * (k : ℝ) ^ 2 / (2 ^ k : ℝ)) ^ 2 =
          184320 * (k : ℝ) ^ 4 * ((dSub : ℝ) + 2) / (2 ^ (2 * k) : ℝ) := by
        rw [div_pow, hsq2]; ring
      rw [hsimp] at hb
      exact mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)
    have hcomb := le_trans (le_trans hlf_lb hB2) hRHS_ub
    have h4k_eq : (2 ^ (4 * k) : ℝ) = (2 ^ (2 * k) : ℝ) * (2 ^ (2 * k) : ℝ) := by
      rw [← pow_add]; congr 1; omega
    rw [div_le_iff₀ (by positivity)]
    have hpos_22k : (0 : ℝ) < (2 ^ (2 * k) : ℝ) := by positivity
    have hmul1 : (2 ^ (4 * k) : ℝ) / (40 * (k : ℝ)) ≤
        184320 * (k : ℝ) ^ 4 * ((dSub : ℝ) + 2) * ((2 ^ (dTop + dSub) : Nat) : ℝ) := by
      have h := mul_le_mul_of_nonneg_right hcomb hpos_22k.le
      have hl : (2 ^ (2 * k) : ℝ) / (40 * (k : ℝ)) * (2 ^ (2 * k) : ℝ) =
          (2 ^ (4 * k) : ℝ) / (40 * (k : ℝ)) := by rw [h4k_eq]; ring
      have hr : 184320 * (k : ℝ) ^ 4 * ((dSub : ℝ) + 2) / (2 ^ (2 * k) : ℝ) *
          ((2 ^ (dTop + dSub) : Nat) : ℝ) * (2 ^ (2 * k) : ℝ) =
          184320 * (k : ℝ) ^ 4 * ((dSub : ℝ) + 2) * ((2 ^ (dTop + dSub) : Nat) : ℝ) := by
        field_simp
      linarith
    have hmul2 : (2 ^ (4 * k) : ℝ) ≤
        7372800 * (k : ℝ) ^ 5 * ((dSub : ℝ) + 2) * ((2 ^ (dTop + dSub) : Nat) : ℝ) := by
      have h := mul_le_mul_of_nonneg_right hmul1 (by positivity : (0 : ℝ) ≤ 40 * (k : ℝ))
      have hl : (2 ^ (4 * k) : ℝ) / (40 * (k : ℝ)) * (40 * (k : ℝ)) = (2 ^ (4 * k) : ℝ) := by
        field_simp
      have hr : 184320 * (k : ℝ) ^ 4 * ((dSub : ℝ) + 2) * ((2 ^ (dTop + dSub) : Nat) : ℝ) *
          (40 * (k : ℝ)) =
          7372800 * (k : ℝ) ^ 5 * ((dSub : ℝ) + 2) * ((2 ^ (dTop + dSub) : Nat) : ℝ) := by
        ring
      linarith
    have hconst : (7372800 : ℝ) ≤ (10 ^ 9 : ℝ) := by norm_num
    have hpos_fac : 0 ≤ (k : ℝ) ^ 5 * ((dSub : ℝ) + 2) * ((2 ^ (dTop + dSub) : Nat) : ℝ) := by
      positivity
    nlinarith

/-- **Explicit Integer `(4 - o(1)) log₂ n` Top-`AND` Depth Bound (`topAND_depth_four_minus_o1`):**
For every `k ≥ 11` and strictly sub-`2` top-`AND` depth `dTop = 2 * k - 1` (`dTop < 2 * k`,
avoiding the `α = 2` CNF collapse!), setting `m := 2 ^ k / (2 * k)` and `n := (2 * k) * m`,
every `Φ : TopANDFormula n (2 * k - 1) dSub` computing `andreevFixed (2 * k) m f` satisfies
`4 * k ≤ (2 * k - 1) + dSub + 6 * Nat.log 2 k + 42` (while `n ≤ 2 ^ k`, so `Nat.log 2 n ≤ k`). -/
theorem topAND_depth_four_minus_o1 {k : Nat} (hk : 11 ≤ k) :
    let m : Nat := 2 ^ k / (2 * k)
    let n : Nat := (2 * k) * m
    2 ^ k / 2 ≤ n ∧ n ≤ 2 ^ k ∧
    ∃ f : (Fin (2 * k) → Bool) → Bool,
      NoSingleLitConjunct f ∧
      ∀ {dSub : Nat} (Φ : TopANDFormula n (2 * k - 1) dSub),
        (∀ z : Fin n → Bool, Φ.toDMFormula.eval z = andreevFixed (2 * k) m f z) →
        4 * k ≤ (2 * k - 1) + dSub + 6 * Nat.log 2 k + 42 := by
  intro m n
  obtain ⟨hn_ge, hn_le, f, hf_no, hlb⟩ := topAND_near_four_log_depth_lb hk
  refine ⟨hn_ge, hn_le, f, hf_no, fun {dSub} Φ hcomp => ?_⟩
  by_cases hbig : 4 * k ≤ (2 * k - 1) + dSub
  · omega
  · have hdSub_le : dSub + 2 ≤ 5 * k := by omega
    have hdSub_leR : ((dSub : ℝ) + 2) ≤ 5 * (k : ℝ) := by exact_mod_cast hdSub_le
    have hpow_nat : 2 ^ (4 * k) ≤ 50 * 10 ^ 9 * k ^ 6 * 2 ^ ((2 * k - 1) + dSub) := by
      have hcast : ((2 ^ (4 * k) : Nat) : ℝ) ≤
          ((50 * 10 ^ 9 * k ^ 6 * 2 ^ ((2 * k - 1) + dSub) : Nat) : ℝ) := by
        rcases hlb Φ hcomp with hB1 | hB2
        · have hB1_raw := (div_lt_iff₀ (by positivity)).mp hB1
          have hB1' : (2 ^ (2 * k) : ℝ) <
              (10 ^ 9 : ℝ) * (k : ℝ) ^ 4 * ((dSub : ℝ) + 2) ^ 2 * ((2 ^ dSub : Nat) : ℝ) := by
            linarith [mul_comm ((2 ^ dSub : Nat) : ℝ)
              ((10 ^ 9 : ℝ) * (k : ℝ) ^ 4 * ((dSub : ℝ) + 2) ^ 2)]
          have hsq_d : ((dSub : ℝ) + 2) ^ 2 ≤ 25 * (k : ℝ) ^ 2 := by nlinarith
          have hstep : (2 ^ (2 * k) : ℝ) ≤
              25 * (10 ^ 9 : ℝ) * (k : ℝ) ^ 6 * ((2 ^ dSub : Nat) : ℝ) := by
            have hk4_nn : (0 : ℝ) ≤ (10 ^ 9 : ℝ) * (k : ℝ) ^ 4 := by positivity
            have h1 : (10 ^ 9 : ℝ) * (k : ℝ) ^ 4 * ((dSub : ℝ) + 2) ^ 2 ≤
                25 * (10 ^ 9 : ℝ) * (k : ℝ) ^ 6 := by
              calc (10 ^ 9 : ℝ) * (k : ℝ) ^ 4 * ((dSub : ℝ) + 2) ^ 2
                  ≤ (10 ^ 9 : ℝ) * (k : ℝ) ^ 4 * (25 * (k : ℝ) ^ 2) :=
                    mul_le_mul_of_nonneg_left hsq_d hk4_nn
                _ = 25 * (10 ^ 9 : ℝ) * (k : ℝ) ^ 6 := by ring
            have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (2 ^ dSub))
            linarith
          have hmul := mul_le_mul_of_nonneg_left hstep
            (by positivity : (0 : ℝ) ≤ ((2 ^ (2 * k) : Nat) : ℝ))
          have h4k_split : ((2 ^ (4 * k) : Nat) : ℝ) =
              ((2 ^ (2 * k) : Nat) : ℝ) * (2 ^ (2 * k) : ℝ) := by
            push_cast; rw [← pow_add]; congr 1; omega
          have htop_split : ((2 ^ (2 * k) : Nat) : ℝ) =
              2 * ((2 ^ (2 * k - 1) : Nat) : ℝ) := by
            have heq : 2 * k = (2 * k - 1) + 1 := by omega
            have hn : 2 ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by
              conv_lhs => rw [heq, Nat.pow_succ, Nat.mul_comm]
            exact_mod_cast hn
          have hpow_add : ((2 ^ ((2 * k - 1) + dSub) : Nat) : ℝ) =
              ((2 ^ (2 * k - 1) : Nat) : ℝ) * ((2 ^ dSub : Nat) : ℝ) := by
            rw [Nat.pow_add, Nat.cast_mul]
          rw [h4k_split]
          calc ((2 ^ (2 * k) : Nat) : ℝ) * (2 ^ (2 * k) : ℝ)
              ≤ ((2 ^ (2 * k) : Nat) : ℝ) *
                  (25 * (10 ^ 9 : ℝ) * (k : ℝ) ^ 6 * ((2 ^ dSub : Nat) : ℝ)) := hmul
            _ = 50 * (10 ^ 9 : ℝ) * (k : ℝ) ^ 6 *
                  (((2 ^ (2 * k - 1) : Nat) : ℝ) * ((2 ^ dSub : Nat) : ℝ)) := by
                rw [htop_split]; ring
            _ = 50 * (10 ^ 9 : ℝ) * (k : ℝ) ^ 6 * ((2 ^ ((2 * k - 1) + dSub) : Nat) : ℝ) := by
                rw [hpow_add]
            _ = ((50 * 10 ^ 9 * k ^ 6 * 2 ^ ((2 * k - 1) + dSub) : Nat) : ℝ) := by
                push_cast; ring
        · have hB2_raw := (div_le_iff₀ (by positivity)).mp hB2
          have hB2' : (2 ^ (4 * k) : ℝ) ≤
              (10 ^ 9 : ℝ) * (k : ℝ) ^ 5 * ((dSub : ℝ) + 2) *
                ((2 ^ ((2 * k - 1) + dSub) : Nat) : ℝ) := by
            linarith [mul_comm ((2 ^ ((2 * k - 1) + dSub) : Nat) : ℝ)
              ((10 ^ 9 : ℝ) * (k : ℝ) ^ 5 * ((dSub : ℝ) + 2))]
          have hk5_nn : (0 : ℝ) ≤ (10 ^ 9 : ℝ) * (k : ℝ) ^ 5 := by positivity
          have h1 : (10 ^ 9 : ℝ) * (k : ℝ) ^ 5 * ((dSub : ℝ) + 2) ≤
              50 * (10 ^ 9 : ℝ) * (k : ℝ) ^ 6 := by
            have h5 : ((dSub : ℝ) + 2) ≤ 50 * (k : ℝ) := by
              have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith
            calc (10 ^ 9 : ℝ) * (k : ℝ) ^ 5 * ((dSub : ℝ) + 2)
                ≤ (10 ^ 9 : ℝ) * (k : ℝ) ^ 5 * (50 * (k : ℝ)) :=
                  mul_le_mul_of_nonneg_left h5 hk5_nn
              _ = 50 * (10 ^ 9 : ℝ) * (k : ℝ) ^ 6 := by ring
          have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (2 ^ ((2 * k - 1) + dSub)))
          push_cast at hB2' h2 ⊢
          linarith
      exact_mod_cast hcast
    have h50 : 50 * 10 ^ 9 ≤ 2 ^ 36 := by decide
    have hk_le : k ≤ 2 ^ (Nat.log 2 k + 1) :=
      Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k)
    have hk6_le : k ^ 6 ≤ 2 ^ (6 * Nat.log 2 k + 6) := by
      calc k ^ 6 ≤ (2 ^ (Nat.log 2 k + 1)) ^ 6 := Nat.pow_le_pow_left hk_le 6
        _ = 2 ^ ((Nat.log 2 k + 1) * 6) := (Nat.pow_mul 2 _ 6).symm
        _ = 2 ^ (6 * Nat.log 2 k + 6) := by congr 1; ring
    have hpow_tot : 2 ^ (4 * k) ≤ 2 ^ ((2 * k - 1) + dSub + 6 * Nat.log 2 k + 42) := by
      calc 2 ^ (4 * k)
          ≤ 50 * 10 ^ 9 * k ^ 6 * 2 ^ ((2 * k - 1) + dSub) := hpow_nat
        _ ≤ 2 ^ 36 * 2 ^ (6 * Nat.log 2 k + 6) * 2 ^ ((2 * k - 1) + dSub) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul h50 hk6_le)
        _ = 2 ^ (36 + (6 * Nat.log 2 k + 6) + ((2 * k - 1) + dSub)) := by
            rw [← Nat.pow_add, ← Nat.pow_add]
        _ = 2 ^ ((2 * k - 1) + dSub + 6 * Nat.log 2 k + 42) := by congr 1; omega
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow_tot

private theorem linear_le_pow2_from7 : ∀ t : Nat, 7 ≤ t → 6 * t + 42 ≤ 2 ^ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
      have hpow : 6 ≤ 2 ^ j := by
        have h7 : 2 ^ 7 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj
        omega
      rw [Nat.pow_succ]; omega

/-- **Beats Any Sub-`4` Constant Factor (`topAND_beats_any_sub4_exponent`):**
For EVERY `ε > 0`, there exist `k ≥ 11`, `m = 2 ^ k / (2 * k)`, `n = (2 * k) * m`, a strictly
sub-`2` top-`AND` depth `dTop = 2 * k - 1 < 2 * k`, and `f : (Fin (2 * k) → Bool) → Bool`
such that EVERY `Φ : TopANDFormula n dTop dSub` computing `andreevFixed (2 * k) m f` has total
depth strictly exceeding `(4 - ε) * Real.logb 2 (n : ℝ)`. -/
theorem topAND_beats_any_sub4_exponent {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : Nat), 11 ≤ k ∧
      let m : Nat := 2 ^ k / (2 * k)
      let n : Nat := (2 * k) * m
      ∃ f : (Fin (2 * k) → Bool) → Bool,
        NoSingleLitConjunct f ∧
        ∀ {dSub : Nat} (Φ : TopANDFormula n (2 * k - 1) dSub),
          (∀ z : Fin n → Bool, Φ.toDMFormula.eval z = andreevFixed (2 * k) m f z) →
          (4 - ε) * Real.logb 2 (n : ℝ) < (((2 * k - 1) + dSub : Nat) : ℝ) := by
  -- Pick `t ≥ 7` with `2 / ε < 2 ^ t`, and set `k := 2 ^ (2 * t)` so `6 * (2 * t) + 42 < ε * k`!
  obtain ⟨r, hr⟩ := exists_nat_gt (2 / ε)
  let t : Nat := max 7 (r + 1)
  let k : Nat := 2 ^ (2 * t)
  have ht7 : 7 ≤ t := le_max_left _ _
  have htr : r + 1 ≤ t := le_max_right _ _
  have hk11 : 11 ≤ k := by
    have : 2 ^ 14 ≤ 2 ^ (2 * t) := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp only [k]; omega
  obtain ⟨hn_ge, hn_le, f, hf_no, hlb⟩ := topAND_depth_four_minus_o1 hk11
  refine ⟨k, hk11, f, hf_no, fun {dSub} Φ hcomp => ?_⟩
  have hdepth := hlb Φ hcomp
  have hlogk : Nat.log 2 k = 2 * t := Nat.log_pow (by decide : 1 < 2) (2 * t)
  rw [hlogk] at hdepth
  -- Show `6 * (2 * t) + 42 < ε * k`.
  have hlin : 6 * (2 * t) + 42 ≤ 2 * (6 * t + 42) := by omega
  have hpow_t : 6 * t + 42 ≤ 2 ^ t := linear_le_pow2_from7 t ht7
  have hgt_t : (2 / ε) < (2 ^ t : ℝ) := by
    have ht_lt : (t : ℝ) < (2 ^ t : ℝ) := by exact_mod_cast Nat.lt_two_pow_self (n := t)
    have hr_le : (r : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : r ≤ t)
    linarith
  have hk_eq : (k : ℝ) = (2 ^ t : ℝ) * (2 ^ t : ℝ) := by
    dsimp only [k]
    have heq : 2 ^ (2 * t) = 2 ^ t * 2 ^ t := by rw [← Nat.pow_add]; congr 1; omega
    exact_mod_cast heq
  have herr_lt : ((6 * (2 * t) + 42 : Nat) : ℝ) < ε * (k : ℝ) := by
    have h1 : ((6 * (2 * t) + 42 : Nat) : ℝ) ≤ 2 * (2 ^ t : ℝ) := by
      have hn : 6 * (2 * t) + 42 ≤ 2 * 2 ^ t := by omega
      exact_mod_cast hn
    have h2 : (2 : ℝ) < ε * (2 ^ t : ℝ) := by
      have := (div_lt_iff₀ hε).mp hgt_t
      linarith [mul_comm (2 ^ t : ℝ) ε]
    have h3 : 2 * (2 ^ t : ℝ) < ε * ((2 ^ t : ℝ) * (2 ^ t : ℝ)) := by
      have hpos : (0 : ℝ) < (2 ^ t : ℝ) := by positivity
      nlinarith
    rw [hk_eq]; linarith
  -- Bound `Real.logb 2 n ≤ k` since `n ≤ 2 ^ k`.
  have hn_pos : (0 : ℝ) < (((2 * k) * (2 ^ k / (2 * k)) : Nat) : ℝ) := by
    have h2k_pos : 2 ≤ 2 ^ k := by
      have : 2 ^ 11 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk11; omega
    have hpos : 0 < (2 * k) * (2 ^ k / (2 * k)) := by omega
    exact_mod_cast hpos
  have hlogn_le : Real.logb 2 (((2 * k) * (2 ^ k / (2 * k)) : Nat) : ℝ) ≤ (k : ℝ) := by
    have hn_leR : (((2 * k) * (2 ^ k / (2 * k)) : Nat) : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hn_le
    calc Real.logb 2 (((2 * k) * (2 ^ k / (2 * k)) : Nat) : ℝ)
        ≤ Real.logb 2 ((2 : ℝ) ^ k) := Real.logb_le_logb_of_le (by norm_num) hn_pos hn_leR
      _ = (k : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hlogn_nn : 0 ≤ Real.logb 2 (((2 * k) * (2 ^ k / (2 * k)) : Nat) : ℝ) := by
    apply Real.logb_nonneg (by norm_num)
    have h2k_pos : 2 ≤ 2 ^ k := by
      have : 2 ^ 11 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk11; omega
    have hge1 : 1 ≤ (2 * k) * (2 ^ k / (2 * k)) := by omega
    exact_mod_cast hge1
  have hdepthR : 4 * (k : ℝ) ≤ (((2 * k - 1) + dSub : Nat) : ℝ) + ((6 * (2 * t) + 42 : Nat) : ℝ) := by
    exact_mod_cast hdepth
  by_cases h4eps : 0 ≤ 4 - ε
  · have hmul : (4 - ε) * Real.logb 2 (((2 * k) * (2 ^ k / (2 * k)) : Nat) : ℝ) ≤ (4 - ε) * (k : ℝ) :=
      mul_le_mul_of_nonneg_left hlogn_le h4eps
    linarith
  · have hneg : (4 - ε) * Real.logb 2 (((2 * k) * (2 ^ k / (2 * k)) : Nat) : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h4eps) hlogn_nn
    have hpos : (0 : ℝ) < (((2 * k - 1) + dSub : Nat) : ℝ) := by
      have : 0 < (2 * k - 1) + dSub := by omega
      exact_mod_cast this
    linarith

/-- **Mihajlin–Sofronova / Wu Exponent Comparison & Sharp `α = 2` Separation:**
Summarizes the quantitative hierarchy across all three regimes:
1. Håstad–Andreev (`α = 0`, unrestricted formulas): `Ω(n ^ (3 - o(1)))` leaf size (`(3 - o(1)) log n` depth);
2. Mihajlin–Sofronova (`0 < α < 2`): `(3 + α / 2 - o(1)) log n` strictly dominates `3 log n`
   (e.g. `3.2 log n` at `α = 0.4`) and approaches `4 log n` as `α → 2`;
3. Wu / Top-`AND` `(4 - o(1)) log n`: strictly surpasses `(4 - ε) log₂ n` for every `ε > 0` at
   `dTop = 2 * k - 1 < 2 * k`;
4. Sharp `α = 2` CNF collapse: at `dTop = 2 * n`, EVERY `2 * n`-bit function has depth
   `≤ 2 * n + Nat.clog 2 (2 * n)` (`= (2 + o(1)) log₂ N`). -/
theorem msw_topAND_exponent_comparison :
    (∀ (k : Nat), 8 ≤ k →
      let m : Nat := 2 ^ k / k
      let n : Nat := 2 ^ k + k * m
      (n : ℝ) ^ 3 / ((4096 * 10 ^ 9 : ℝ) * (Real.log (n : ℝ) + 2) ^ 7) ≤
        (minLeafSize (andreevFn k m) : ℝ)) ∧
    (∀ α : ℝ, 0 < α → α < 2 → 3 < 3 + α / 2 ∧ 3 + α / 2 < 4) ∧
    (∀ {ε : ℝ}, 0 < ε →
      ∃ (k : Nat), 11 ≤ k ∧
        let m : Nat := 2 ^ k / (2 * k)
        let n : Nat := (2 * k) * m
        ∃ f : (Fin (2 * k) → Bool) → Bool,
          NoSingleLitConjunct f ∧
          ∀ {dSub : Nat} (Φ : TopANDFormula n (2 * k - 1) dSub),
            (∀ z : Fin n → Bool, Φ.toDMFormula.eval z = andreevFixed (2 * k) m f z) →
            (4 - ε) * Real.logb 2 (n : ℝ) < (((2 * k - 1) + dSub : Nat) : ℝ)) ∧
    (∀ {n : Nat} (F : Assignment (2 * n) → Bool),
      (topANDCnfCollapse F).toDMFormula.depth ≤ 2 * n + (Nat.log2 (2 * n) + 1) ∧
      ∀ x : Assignment (2 * n), (topANDCnfCollapse F).toDMFormula.eval x = F x) :=
  ⟨fun _ hk => hastad98_andreev_near_cubic_formula_lb hk,
   fun _ h0 h2 => ⟨by linarith, by linarith⟩,
   fun hε => topAND_beats_any_sub4_exponent hε,
   fun F => topAND_cnf_collapse F⟩

/-! ## Section 4: Choice-Free Sharpness Witnesses (`decide`) -/

/-- Choice-free finite sharpness witness checking:
1. `α = 2` CNF collapse at `n = 1` (`4`-clause CNF for `xor2Fn`, depth `≤ 4`) and
   `n = 2` (`16`-clause CNF for `blockComp or2Fn xor2Fn`, depth `≤ 7`);
2. Bent inner-product `innerProdFn 1` exact zero-count (`3` zeros out of `4`) and
   shift-orthogonality witness on `(00, 10)`;
3. Exact balancedness of `parityFn 2` (`2` zeros out of `4`). -/
theorem wms_sharpness_decide :
    (topANDCnfCollapse (n := 1) xor2Fn).toDMFormula.depth ≤ 4 ∧
    (∀ x : Assignment 2, (topANDCnfCollapse (n := 1) xor2Fn).toDMFormula.eval x = xor2Fn x) ∧
    (topANDCnfCollapse (n := 2) (PNP.KRWBlockCompositionCore.blockComp or2Fn xor2Fn)).toDMFormula.depth ≤ 7 ∧
    (∀ x : Assignment 4,
      (topANDCnfCollapse (n := 2) (PNP.KRWBlockCompositionCore.blockComp or2Fn xor2Fn)).toDMFormula.eval x =
        PNP.KRWBlockCompositionCore.blockComp or2Fn xor2Fn x) ∧
    ((List.finRange 4).filter fun k =>
      innerProdFn 1 (natToMsbAssign 2 k.1) == false).length = 3 ∧
    ((List.finRange 4).filter fun k =>
      PNP.MonotoneKWAndRazborovBarrier.parityFn 2 (natToMsbAssign 2 k.1) == false).length = 2 := by
  have h1 : (topANDCnfCollapse (n := 1) xor2Fn).toDMFormula.depth ≤ 4 ∧
      (topANDCnfCollapse (n := 2)
        (PNP.KRWBlockCompositionCore.blockComp or2Fn xor2Fn)).toDMFormula.depth ≤ 7 ∧
      ((List.finRange 4).filter fun k =>
        innerProdFn 1 (natToMsbAssign 2 k.1) == false).length = 3 ∧
      ((List.finRange 4).filter fun k =>
        PNP.MonotoneKWAndRazborovBarrier.parityFn 2 (natToMsbAssign 2 k.1) == false).length = 2 := by
    decide
  have h2 : ∀ b0 b1 : Bool,
      let x : Assignment 2 := fun i => match i.1 with | 0 => b0 | _ => b1
      (topANDCnfCollapse (n := 1) xor2Fn).toDMFormula.eval x = xor2Fn x := by decide
  have h4 : ∀ b0 b1 b2 b3 : Bool,
      let x : Assignment 4 := fun i =>
        match i.1 with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3
      (topANDCnfCollapse (n := 2)
        (PNP.KRWBlockCompositionCore.blockComp or2Fn xor2Fn)).toDMFormula.eval x =
        PNP.KRWBlockCompositionCore.blockComp or2Fn xor2Fn x := by decide
  have eq2 : ∀ x : Assignment 2, x = (fun i => match i.1 with | 0 => x 0 | _ => x 1) := by
    intro x; funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  have eq4 : ∀ x : Assignment 4,
      x = (fun i => match i.1 with
        | 0 => x 0 | 1 => x 1 | 2 => x 2 | _ => x 3) := by
    intro x; funext i
    match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
  refine ⟨h1.1, ?_, h1.2.1, ?_, h1.2.2.1, h1.2.2.2⟩
  · intro x; rw [eq2 x]; exact h2 (x 0) (x 1)
  · intro x; rw [eq4 x]; exact h4 (x 0) (x 1) (x 2) (x 3)

end PNP.WuMihajlinSofronovaTopANDCore

