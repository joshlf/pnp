/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import PNP.WeaklyLinearResolutionCore
import PNP.WeaklyLinearExpWidthCore
import PNP.PigeonholeTreeResolution
import PNP.SATCertificate

/-!
# Exponential Tree-Resolution & DPLL Lower Bounds for Weakly Linear CNFs (SCH10 §3)

Formalizes Section 3 (`Theorem 1.4` and the random-walk Markov potential argument of
`Lemma 3.1`) of Dominik Scheder, *Unsatisfiable Linear CNF Formulas Are Large and Complex*
(`https://arxiv.org/abs/0905.1587`, STACS 2010,
`https://doi.org/10.4230/LIPIcs.STACS.2010.2490`), with zero regularity black boxes:

1. **Direct Regularity via Live `DPLLTree.isValid` (`0` Urquhart Lemma 5.1 BB):**
   - `PigeonholeTreeResolution.DPLLTree.isValid` explicitly checks `(ρ v).isNone = true` at
     every decision branch, so the random walk tracks `restrictClauseSetByAssign` directly
     against `restrictClauseSetVar` without invoking any external regularity theorem.
2. **Integer-Scaled Random Walk & Markov Lower Bound (`dpll_weaklyLinear_exp_lb`):**
   - Defines exact integer-scaled leaf/internal/potential totals `stoppedLeaves`,
     `survivingInternal`, and `walkWeightSum`, proves `stoppedLeaves + survivingInternal = 2^ℓ`
     and `2 * survivingInternal ≤ t.leaves`, derives the lower bound
     `stoppedLeaves ℓ t * 2^k ≤ walkWeightSum k ℓ t G`, and proves a unified parametric upper
     bound covering both weakly linear (`+2` degree step) and linear (`+1` degree step) CNFs.
   - Concludes `t.leaves ≥ 2 ^ ℓ` for every `ℓ ≥ 1` with `2 * ℓ * (ℓ - 1) ≤ 2^(k - 1)` (in
     particular `lTight k` and `lFloor k` from `[SCH10-E1]`), plus the sharpened
     `ℓ * (ℓ - 1) ≤ 2^(k - 1)` bound for fully linear CNFs.
3. **Tree-Resolution & RPN Proof-Word Transport (`treeRes_weaklyLinear_exp_lb`,
   `checkTreeResProof_weaklyLinear_exp_lb`):**
   - Transports via `treeRes_dpll_equivalence` to `TreeResProof.leaves` and `TreeResProof.size`
     for all `k ≥ 2`, proves strict non-triviality `2^k < 2^(lTight k)` for all `k ≥ 9`, and
     bridges `checkTreeResProof (encodeFormula F.toFormula) pf = true` to `2^(lTight k) ≤ pf.length`.
-/

set_option autoImplicit false

namespace PNP.WeaklyLinearResolutionTreeLB

open scoped BigOperators
open PNP.FiniteSearch (Assignment Formula)
open PNP.PigeonholeTreeResolution
open PNP.SATCertificate hiding Word
open PNP.WeaklyLinearResolutionCore
open PNP.WeaklyLinearExpWidthCore

/-! ## Section 1: Walk Partition, Leaf Count, & Integer-Scaled Potential -/

/-- Exact integer-scaled count of paths of length `m` (weight `2^m` total) that reach a
falsified-clause leaf before or at step `m`. -/
def stoppedLeaves {n : Nat} : Nat → DPLLTree n → Nat
  | 0, .falsified _ => 1
  | 0, .branch _ _ _ => 0
  | m + 1, .falsified _ => 2 ^ (m + 1)
  | m + 1, .branch _ l r => stoppedLeaves m l + stoppedLeaves m r

/-- Exact integer-scaled count of paths of length `m` that remain at internal `.branch`
nodes after `m` steps. -/
def survivingInternal {n : Nat} : Nat → DPLLTree n → Nat
  | 0, .falsified _ => 0
  | 0, .branch _ _ _ => 1
  | _ + 1, .falsified _ => 0
  | m + 1, .branch _ l r => survivingInternal m l + survivingInternal m r

/-- Integer-scaled expectation sum `2^m * E[w(F_m)]` across length-`m` walks in a DPLL tree,
freezing stopped leaf weights by doubling on subsequent dummy steps. -/
def walkWeightSum {n : Nat} (k : Nat) : Nat → DPLLTree n → Finset (Finset (Lit n)) → Nat
  | 0, _, G => formulaWeight k G
  | m + 1, .falsified c, G => 2 * walkWeightSum k m (.falsified c) G
  | m + 1, .branch v l r, G =>
      walkWeightSum k m l (restrictClauseSetVar G v false) +
        walkWeightSum k m r (restrictClauseSetVar G v true)

/-- Stopped paths and surviving internal paths partition all `2^m` length-`m` walk trajectories. -/
theorem stoppedLeaves_add_survivingInternal (n : Nat) :
    ∀ (m : Nat) (t : DPLLTree n), stoppedLeaves m t + survivingInternal m t = 2 ^ m
  | 0, .falsified _ => by simp [stoppedLeaves, survivingInternal]
  | 0, .branch _ _ _ => by simp [stoppedLeaves, survivingInternal]
  | m + 1, .falsified _ => by simp [stoppedLeaves, survivingInternal]
  | m + 1, .branch _ l r => by
      have ihL := stoppedLeaves_add_survivingInternal n m l
      have ihR := stoppedLeaves_add_survivingInternal n m r
      dsimp only [stoppedLeaves, survivingInternal]
      rw [Nat.pow_succ, Nat.mul_two]
      omega

/-- Every surviving internal node at depth `m` generates at least two distinct leaves. -/
theorem two_mul_survivingInternal_le_leaves (n : Nat) :
    ∀ (m : Nat) (t : DPLLTree n), 2 * survivingInternal m t ≤ t.leaves
  | 0, .falsified _ => by simp [survivingInternal]
  | 0, .branch _ l r => by
      have hL := DPLLTree.one_le_leaves l
      have hR := DPLLTree.one_le_leaves r
      simp [survivingInternal, DPLLTree.leaves]
      omega
  | m + 1, .falsified _ => by simp [survivingInternal]
  | m + 1, .branch _ l r => by
      have ihL := two_mul_survivingInternal_le_leaves n m l
      have ihR := two_mul_survivingInternal_le_leaves n m r
      simp only [survivingInternal, DPLLTree.leaves]
      omega

private theorem stoppedLeaves_falsified {n : Nat} (c : Clause n) :
    ∀ m : Nat, stoppedLeaves m (.falsified c) = 2 ^ m
  | 0 => rfl
  | _ + 1 => rfl

/-- **Walk Potential Lower Bound:**
Under `t.isValid F ρ = true` and `∀ c ∈ F, c.toFinset ∈ S₀`, every stopped walk path hits
`∅ ∈ restrictClauseSetByAssign S₀ ρ'`, contributing at least `2^k` to `walkWeightSum`. -/
theorem stoppedLeaves_mul_pow_le_walkWeightSum {n : Nat} (k : Nat) {F : CNF n}
    {S₀ : Finset (Finset (Lit n))} (hF_sub : ∀ c ∈ F, c.toFinset ∈ S₀) :
    ∀ (m : Nat) (t : DPLLTree n) (ρ : PartialAssign n),
      t.isValid F ρ = true →
      stoppedLeaves m t * 2 ^ k ≤ walkWeightSum k m t (restrictClauseSetByAssign S₀ ρ)
  | 0, .branch _ _ _, _, _ => by simp [stoppedLeaves]
  | 0, .falsified c, ρ, hv => by
      simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have hmem : c.toFinset ∈ S₀ := hF_sub c hv.1
      have hf : ∀ l ∈ c.toFinset, ρ l.var = some (!l.sign) :=
        (clause_falsifiedBy_toFinset_iff ρ c).mp hv.2
      have hem : ∅ ∈ restrictClauseSetByAssign S₀ ρ :=
        empty_mem_restrictClauseSetByAssign_of_falsified hmem hf
      simpa [stoppedLeaves, walkWeightSum] using two_pow_le_formulaWeight_of_empty_mem (k := k) hem
  | m + 1, .falsified c, ρ, hv => by
      have ih := stoppedLeaves_mul_pow_le_walkWeightSum k hF_sub m (.falsified c) ρ hv
      rw [stoppedLeaves_falsified c m] at ih
      rw [stoppedLeaves_falsified c (m + 1)]
      dsimp only [walkWeightSum]
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, Nat.mul_assoc]
      exact Nat.mul_le_mul_left 2 ih
  | m + 1, .branch v l r, ρ, hv => by
      simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none] at hv
      obtain ⟨⟨hnone, hlv⟩, hrv⟩ := hv
      have ihL := stoppedLeaves_mul_pow_le_walkWeightSum k hF_sub m l (assignSet ρ v false) hlv
      have ihR := stoppedLeaves_mul_pow_le_walkWeightSum k hF_sub m r (assignSet ρ v true) hrv
      rw [restrictClauseSetByAssign_assignSet S₀ hnone] at ihL ihR
      dsimp only [stoppedLeaves, walkWeightSum]
      rw [Nat.add_mul]
      exact Nat.add_le_add ihL ihR

/-! ## Section 2: Parametric Potential Upper Bound (`Lemma 3.1`) -/

private def walkStepSum (i m : Nat) : Nat :=
  ∑ j ∈ Finset.range m, (i + j)

private theorem walkStepSum_zero (i : Nat) : walkStepSum i 0 = 0 := by
  simp [walkStepSum]

private theorem walkStepSum_succ (i m : Nat) :
    walkStepSum i (m + 1) = i + walkStepSum (i + 1) m := by
  dsimp only [walkStepSum]
  rw [Finset.sum_range_succ']
  simp only [Nat.add_zero]
  rw [Nat.add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  omega

private theorem walkStepSum_le_succ (i m : Nat) :
    walkStepSum i m ≤ walkStepSum i (m + 1) := by
  dsimp only [walkStepSum]
  rw [Finset.sum_range_succ]
  exact Nat.le_add_right _ _

private theorem two_mul_walkStepSum_zero : ∀ ℓ : Nat, 2 * walkStepSum 0 ℓ = ℓ * (ℓ - 1)
  | 0 => by simp [walkStepSum]
  | ℓ + 1 => by
      have ih := two_mul_walkStepSum_zero ℓ
      dsimp only [walkStepSum] at ih ⊢
      rw [Finset.sum_range_succ, Nat.zero_add, Nat.mul_add, ih]
      simp only [Nat.add_sub_cancel]
      cases ℓ with
      | zero => decide
      | succ m =>
          have h1 : (m + 1) * (m + 1 - 1) = (m + 1) * m := by simp
          rw [h1]
          ring

/-- Parametric inductive potential upper bound covering both weakly linear (`c_step = 2`) and
linear (`c_step = 1`) restriction steps uniformly. -/
theorem walkWeightSum_upper_bound {n k c_step : Nat} (hk : 2 ≤ k)
    (Inv : Finset (Finset (Lit n)) → Prop)
    (hInv_clean : ∀ G, Inv G → IsCleanClauseSet G)
    (hInv_card : ∀ G, Inv G → ∀ C ∈ G, C.card ≤ k)
    (hInv_step : ∀ G (v : Fin n) (b : Bool), Inv G →
      Inv (restrictClauseSetVar G v b) ∧
      ∀ x : Fin n, degKMinusOne k x (restrictClauseSetVar G v b) ≤ degKMinusOne k x G + c_step) :
    ∀ (m i : Nat) (t : DPLLTree n) (G : Finset (Finset (Lit n))),
      Inv G → (∀ x : Fin n, degKMinusOne k x G ≤ c_step * i) →
      walkWeightSum k m t G ≤ 2 ^ m * (formulaWeight k G + 2 * c_step * walkStepSum i m)
  | 0, _, _, G, _, _ => by
      simp [walkWeightSum, walkStepSum_zero]
  | m + 1, i, .falsified c, G, hG, hdeg => by
      have ih := walkWeightSum_upper_bound hk Inv hInv_clean hInv_card hInv_step m i (.falsified c)
        G hG hdeg
      have hmono := walkStepSum_le_succ i m
      dsimp only [walkWeightSum]
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, Nat.mul_assoc]
      calc 2 * walkWeightSum k m (.falsified c) G
          ≤ 2 * (2 ^ m * (formulaWeight k G + 2 * c_step * walkStepSum i m)) :=
            Nat.mul_le_mul_left 2 ih
        _ ≤ 2 * (2 ^ m * (formulaWeight k G + 2 * c_step * walkStepSum i (m + 1))) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (Nat.add_le_add_left
              (Nat.mul_le_mul_left _ hmono) _))
  | m + 1, i, .branch v l r, G, hG, hdeg => by
      obtain ⟨hInvF, hdegF_step⟩ := hInv_step G v false hG
      obtain ⟨hInvT, hdegT_step⟩ := hInv_step G v true hG
      have hdegF : ∀ x : Fin n, degKMinusOne k x (restrictClauseSetVar G v false) ≤
          c_step * (i + 1) := fun x => by
        have h1 := hdegF_step x
        have h2 := hdeg x
        rw [Nat.mul_add, Nat.mul_one]
        omega
      have hdegT : ∀ x : Fin n, degKMinusOne k x (restrictClauseSetVar G v true) ≤
          c_step * (i + 1) := fun x => by
        have h1 := hdegT_step x
        have h2 := hdeg x
        rw [Nat.mul_add, Nat.mul_one]
        omega
      have ihL := walkWeightSum_upper_bound hk Inv hInv_clean hInv_card hInv_step m (i + 1) l
        (restrictClauseSetVar G v false) hInvF hdegF
      have ihR := walkWeightSum_upper_bound hk Inv hInv_clean hInv_card hInv_step m (i + 1) r
        (restrictClauseSetVar G v true) hInvT hdegT
      have hpair := formulaWeight_restrict_pair_le hk (hInv_clean G hG) (hInv_card G hG) v
      have hdeg_v : degKMinusOne k v G ≤ c_step * i := hdeg v
      dsimp only [walkWeightSum]
      calc walkWeightSum k m l (restrictClauseSetVar G v false) +
              walkWeightSum k m r (restrictClauseSetVar G v true)
          ≤ 2 ^ m * (formulaWeight k (restrictClauseSetVar G v false) +
              2 * c_step * walkStepSum (i + 1) m) +
            2 ^ m * (formulaWeight k (restrictClauseSetVar G v true) +
              2 * c_step * walkStepSum (i + 1) m) := Nat.add_le_add ihL ihR
        _ = 2 ^ m * ((formulaWeight k (restrictClauseSetVar G v false) +
              formulaWeight k (restrictClauseSetVar G v true)) +
              4 * c_step * walkStepSum (i + 1) m) := by ring
        _ ≤ 2 ^ m * ((2 * formulaWeight k G + 4 * degKMinusOne k v G) +
              4 * c_step * walkStepSum (i + 1) m) :=
            Nat.mul_le_mul_left _ (Nat.add_le_add_right hpair _)
        _ ≤ 2 ^ m * ((2 * formulaWeight k G + 4 * (c_step * i)) +
              4 * c_step * walkStepSum (i + 1) m) :=
            Nat.mul_le_mul_left _ (Nat.add_le_add_right
              (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hdeg_v) _) _)
        _ = 2 ^ m * (2 * (formulaWeight k G + 2 * c_step * (i + walkStepSum (i + 1) m))) := by
            ring
        _ = 2 ^ (m + 1) * (formulaWeight k G + 2 * c_step * walkStepSum i (m + 1)) := by
            rw [← walkStepSum_succ i m, ← Nat.mul_assoc, Nat.pow_succ]

private theorem dpll_exp_lb_parametric {n k c_step ℓ : Nat} (hk : 2 ≤ k) (hℓ : 1 ≤ ℓ)
    {F : CNF n} {S₀ : Finset (Finset (Lit n))} (hF_sub : ∀ c ∈ F, c.toFinset ∈ S₀)
    (hS₀_k : ∀ C ∈ S₀, C.card = k) (hS₀_w : formulaWeight k S₀ = 0)
    (Inv : Finset (Finset (Lit n)) → Prop) (hInv0 : Inv S₀)
    (hInv_clean : ∀ G, Inv G → IsCleanClauseSet G)
    (hInv_card : ∀ G, Inv G → ∀ C ∈ G, C.card ≤ k)
    (hInv_step : ∀ G (v : Fin n) (b : Bool), Inv G →
      Inv (restrictClauseSetVar G v b) ∧
      ∀ x : Fin n, degKMinusOne k x (restrictClauseSetVar G v b) ≤ degKMinusOne k x G + c_step)
    (hbudget : c_step * ℓ * (ℓ - 1) ≤ 2 ^ (k - 1))
    (d : DPLLRefutation F) : 2 ^ ℓ ≤ d.tree.leaves := by
  have hlb := stoppedLeaves_mul_pow_le_walkWeightSum k hF_sub ℓ d.tree (emptyAssign n) d.valid
  rw [restrictClauseSetByAssign_emptyAssign] at hlb
  have hdeg0 : ∀ x : Fin n, degKMinusOne k x S₀ ≤ c_step * 0 := fun x => by
    rw [degKMinusOne_of_uniform (by omega) hS₀_k x]
    exact Nat.zero_le _
  have hub := walkWeightSum_upper_bound hk Inv hInv_clean hInv_card hInv_step ℓ 0 d.tree S₀
    hInv0 hdeg0
  rw [hS₀_w, Nat.zero_add, show 2 * c_step * walkStepSum 0 ℓ =
    c_step * (2 * walkStepSum 0 ℓ) by ring, two_mul_walkStepSum_zero] at hub
  have hchain : stoppedLeaves ℓ d.tree * 2 ^ k ≤ 2 ^ (ℓ - 1) * 2 ^ k := by
    calc stoppedLeaves ℓ d.tree * 2 ^ k
        ≤ walkWeightSum k ℓ d.tree S₀ := hlb
      _ ≤ 2 ^ ℓ * (c_step * (ℓ * (ℓ - 1))) := hub
      _ = 2 ^ ℓ * (c_step * ℓ * (ℓ - 1)) := by rw [Nat.mul_assoc c_step]
      _ ≤ 2 ^ ℓ * 2 ^ (k - 1) := Nat.mul_le_mul_left _ hbudget
      _ = (2 * 2 ^ (ℓ - 1)) * 2 ^ (k - 1) := by
          have h2l : 2 ^ ℓ = 2 * 2 ^ (ℓ - 1) := by
            conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
          rw [h2l]
      _ = 2 ^ (ℓ - 1) * (2 * 2 ^ (k - 1)) := by ring
      _ = 2 ^ (ℓ - 1) * 2 ^ k := by
          congr 1
          conv_rhs => rw [show k = (k - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have h2k_pos : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hstop : stoppedLeaves ℓ d.tree ≤ 2 ^ (ℓ - 1) := Nat.le_of_mul_le_mul_right hchain h2k_pos
  have hpart := stoppedLeaves_add_survivingInternal n ℓ d.tree
  have h2ℓ : 2 ^ ℓ = 2 * 2 ^ (ℓ - 1) := by
    conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hsurv : 2 ^ (ℓ - 1) ≤ survivingInternal ℓ d.tree := by omega
  have hleaves := two_mul_survivingInternal_le_leaves n ℓ d.tree
  omega

/-! ## Section 3: Main Exponential DPLL & Tree-Resolution Lower Bounds (`Theorem 1.4`) -/

/-- **General DPLL Leaf Lower Bound for Weakly Linear `k`-CNFs (`0` Regularity Black Box):**
For `k ≥ 2`, every `ℓ ≥ 1` satisfying `2 * ℓ * (ℓ - 1) ≤ 2 ^ (k - 1)` forces `d.tree.leaves ≥ 2^ℓ`
for every `DPLLRefutation F` of a weakly linear `k`-CNF `F`. -/
theorem dpll_weaklyLinear_exp_lb_of {n k ℓ : Nat} (hk : 2 ≤ k) (hℓ : 1 ≤ ℓ)
    {F : CNF n} (hkF : IsKCNF k F) (hwl : IsWeaklyLinearCNF F)
    (hbudget : 2 * ℓ * (ℓ - 1) ≤ 2 ^ (k - 1))
    (d : DPLLRefutation F) : 2 ^ ℓ ≤ d.tree.leaves := by
  let S₀ := cnfToClauseFinsets F
  let Inv : Finset (Finset (Lit n)) → Prop := fun G =>
    IsWeaklyLinearClauseSet G ∧ ∀ C ∈ G, C.card ≤ k
  have hS₀_kc := IsKCNF.toClauseFinsets hkF
  have hS₀_wl := IsWeaklyBLinearCNF.toClauseFinsets hwl
  refine dpll_exp_lb_parametric (n := n) (k := k) (c_step := 2) (ℓ := ℓ) hk hℓ
    (fun c hc => mem_cnfToClauseFinsets_iff.mpr ⟨c, hc, rfl⟩)
    (fun C hC => (hS₀_kc C hC).2)
    (formulaWeight_zero_of_uniform hk (fun C hC => (hS₀_kc C hC).2))
    Inv ⟨hS₀_wl, fun C hC => le_of_eq (hS₀_kc C hC).2⟩
    (fun G hG => hG.1.1) (fun G hG => hG.2)
    (fun G v b hG => ⟨⟨restrictClauseSetVar_weaklyBLinear hG.1 v b,
        restrictClauseSetVar_card_le hG.2 v b⟩,
      fun x => degKMinusOne_restrictVar_weaklyLinear hG.1 x v b⟩)
    hbudget d

/-- **Exact `[SCH10-E1]` Tight DPLL Leaf Lower Bound (`2 ^ lTight k`):**
For every `k ≥ 2` and every weakly linear `k`-CNF `F`, every `DPLLRefutation F` has at least
`2 ^ (lTight k)` leaves (and hence at least `2 ^ (lFloor k)` leaves). -/
theorem dpll_weaklyLinear_exp_lb {n k : Nat} (hk : 2 ≤ k)
    {F : CNF n} (hkF : IsKCNF k F) (hwl : IsWeaklyLinearCNF F)
    (d : DPLLRefutation F) :
    2 ^ (lTight k) ≤ d.tree.leaves ∧ 2 ^ (lFloor k) ≤ d.tree.leaves := by
  have hl_pos : 1 ≤ lTight k := by
    calc 1 ≤ lFloor k := by
          dsimp only [lFloor]
          rw [ite_eq_right_iff.mpr (fun h => by omega)]
          exact Nat.le_sqrt.mpr (Nat.pow_pos (by decide))
      _ ≤ lTight k := lFloor_le_lTight k
  have ht := dpll_weaklyLinear_exp_lb_of hk hl_pos hkF hwl (two_mul_lTight_mul_le hk) d
  have hf : 2 ^ (lFloor k) ≤ 2 ^ (lTight k) :=
    Nat.pow_le_pow_right (by decide) (lFloor_le_lTight k)
  exact ⟨ht, le_trans hf ht⟩

/-- **Sharpened DPLL Leaf Lower Bound for Fully Linear `k`-CNFs:**
Under full linearity (`+1` step on `degKMinusOne`), any `ℓ ≥ 1` with `ℓ * (ℓ - 1) ≤ 2 ^ (k - 1)`
forces `2 ^ ℓ ≤ d.tree.leaves` (`√2` exponent gain over weakly linear CNFs). -/
theorem dpll_linear_exp_lb_of {n k ℓ : Nat} (hk : 2 ≤ k) (hℓ : 1 ≤ ℓ)
    {F : CNF n} (hkF : IsKCNF k F) (hlin : IsLinearCNF F)
    (hbudget : ℓ * (ℓ - 1) ≤ 2 ^ (k - 1))
    (d : DPLLRefutation F) : 2 ^ ℓ ≤ d.tree.leaves := by
  let S₀ := cnfToClauseFinsets F
  let Inv : Finset (Finset (Lit n)) → Prop := fun G =>
    IsLinearClauseSet G ∧ ∀ C ∈ G, C.card ≤ k
  have hS₀_kc := IsKCNF.toClauseFinsets hkF
  have hS₀_lin := IsBLinearCNF.toClauseFinsets hlin
  refine dpll_exp_lb_parametric (n := n) (k := k) (c_step := 1) (ℓ := ℓ) hk hℓ
    (fun c hc => mem_cnfToClauseFinsets_iff.mpr ⟨c, hc, rfl⟩)
    (fun C hC => (hS₀_kc C hC).2)
    (formulaWeight_zero_of_uniform hk (fun C hC => (hS₀_kc C hC).2))
    Inv ⟨hS₀_lin, fun C hC => le_of_eq (hS₀_kc C hC).2⟩
    (fun G hG => hG.1.1) (fun G hG => hG.2)
    (fun G v b hG => ⟨⟨restrictClauseSetVar_bLinear hG.1 v b,
        restrictClauseSetVar_card_le hG.2 v b⟩,
      fun x => degKMinusOne_restrictVar_linear hG.1 x v b⟩)
    (by simpa [Nat.one_mul] using hbudget) d

/-- **Scheder `Theorem 1.4` (Tree-Like Resolution Size & Leaf Lower Bound, `0` Black Boxes):**
Transports `dpll_weaklyLinear_exp_lb` via `treeRes_dpll_equivalence`: for every `k ≥ 2` and
every `TreeResProof F` of a weakly linear `k`-CNF `F`, BOTH `p.tree.leaves ≥ 2^(lTight k)` and
`p.tree.size ≥ 2^(lTight k)` (and `≥ 2^(lFloor k)`), plus any `ℓ ≥ 1` with
`2 * ℓ * (ℓ - 1) ≤ 2 ^ (k - 1)`. -/
theorem treeRes_weaklyLinear_exp_lb {n k : Nat} (hk : 2 ≤ k)
    {F : CNF n} (hkF : IsKCNF k F) (hwl : IsWeaklyLinearCNF F)
    (p : TreeResProof F) :
    2 ^ (lTight k) ≤ p.tree.leaves ∧
    2 ^ (lTight k) ≤ p.tree.size ∧
    2 ^ (lFloor k) ≤ p.tree.size ∧
    ∀ ℓ : Nat, 1 ≤ ℓ → 2 * ℓ * (ℓ - 1) ≤ 2 ^ (k - 1) → 2 ^ ℓ ≤ p.tree.size := by
  obtain ⟨d, hd_leaves, hd_size⟩ := (treeRes_dpll_equivalence F).1 p
  obtain ⟨ht_dpll, hf_dpll⟩ := dpll_weaklyLinear_exp_lb hk hkF hwl d
  refine ⟨le_trans ht_dpll hd_leaves, le_trans ht_dpll hd_size, le_trans hf_dpll hd_size,
    fun ℓ hℓ hbud => ?_⟩
  exact le_trans (dpll_weaklyLinear_exp_lb_of hk hℓ hkF hwl hbud d) hd_size

/-- Raw `TreeResTree` form of `Theorem 1.4` (`isValid = true` and `rootClause = []`). -/
theorem rawTreeRes_weaklyLinear_exp_lb {n k : Nat} (hk : 2 ≤ k)
    {F : CNF n} (hkF : IsKCNF k F) (hwl : IsWeaklyLinearCNF F)
    {t : TreeResTree n} (hv : t.isValid F = true) (hnil : t.rootClause = []) :
    2 ^ (lTight k) ≤ t.size :=
  (treeRes_weaklyLinear_exp_lb hk hkF hwl ⟨t, hv, hnil⟩).2.1

/-- Non-triviality above `k ≥ 9`: `2^k < 2^(lTight k) ≤ p.tree.size` for every `k ≥ 9`
(`[SCH10-E1]`, sharpening below-trivial vacuity at `k ≤ 7` and tie at `k = 8`). -/
theorem treeRes_weaklyLinear_nontrivial_ge9 {n k : Nat} (hk : 9 ≤ k)
    {F : CNF n} (hkF : IsKCNF k F) (hwl : IsWeaklyLinearCNF F)
    (p : TreeResProof F) :
    2 ^ k < 2 ^ (lTight k) ∧ 2 ^ (lTight k) ≤ p.tree.size :=
  ⟨Nat.pow_lt_pow_right (by decide) (forall_ge9_lt_lTight k hk),
    (treeRes_weaklyLinear_exp_lb (by omega) hkF hwl p).2.1⟩

/-- **Existence of Refutation Implies Lower Bound (`k ≥ 2`):**
Every weakly linear `k`-CNF `F` admitting a valid `TreeResProof` automatically satisfies the
trivial `2^(lTight k)` proof-size threshold, and every binary refutation word accepted by
`checkTreeResProof` must exceed this bound. -/
theorem treeRes_weaklyLinear_size_and_floor {n k : Nat} (hk : 2 ≤ k)
    {F : CNF n} (hkF : IsKCNF k F) (hwl : IsWeaklyLinearCNF F)
    (p : TreeResProof F) :
    2 ^ (lFloor k) ≤ 2 ^ (lTight k) ∧ 2 ^ (lTight k) ≤ p.tree.size :=
  ⟨Nat.pow_le_pow_right (by decide) (lFloor_le_lTight k),
    (treeRes_weaklyLinear_exp_lb hk hkF hwl p).2.1⟩

/-! ## Section 4: RPN Proof-Word Lower Bound Bridge (`checkTreeResProof`) -/

private theorem lit_toFormula_inj {n : Nat} {l₁ l₂ : Lit n}
    (h : l₁.toFormula = l₂.toFormula) : l₁ = l₂ := by
  rcases l₁ with ⟨v₁, s₁⟩
  rcases l₂ with ⟨v₂, s₂⟩
  cases s₁ <;> cases s₂
  · simp only [Lit.toFormula, Formula.neg.injEq, Formula.var.injEq] at h
    subst h; rfl
  · simp only [Lit.toFormula] at h; cases h
  · simp only [Lit.toFormula] at h; cases h
  · simp only [Lit.toFormula, Formula.var.injEq] at h
    subst h; rfl

private theorem clause_toFormula_inj {n : Nat} :
    ∀ {c₁ c₂ : Clause n}, c₁.toFormula = c₂.toFormula → c₁ = c₂
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [Clause.toFormula, orFormula] at h
  | _ :: _, [], h => by simp [Clause.toFormula, orFormula] at h
  | l₁ :: ls₁, l₂ :: ls₂, h => by
      simp only [Clause.toFormula, orFormula, Formula.neg.injEq, Formula.conj.injEq] at h
      rw [lit_toFormula_inj h.1, clause_toFormula_inj h.2]

private theorem cnf_toFormula_inj {n : Nat} :
    ∀ {F₁ F₂ : CNF n}, F₁.toFormula = F₂.toFormula → F₁ = F₂
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | c₁ :: cs₁, c₂ :: cs₂, h => by
      simp only [CNF.toFormula, Formula.conj.injEq] at h
      rw [clause_toFormula_inj h.1, cnf_toFormula_inj h.2]

private theorem decode_encodeRawCNF_eq {n n' : Nat} {F : CNF n} {cnf' : RawCNF}
    (hwf : cnf'.all (fun c => c.all (fun l => decide (l.1 < n'))) = true)
    (hxeq : encodeRawCNF n' cnf' = encodeFormula F.toFormula) :
    ∃ _ : n' = n, rawCNFToCNF n cnf' = F := by
  rw [encodeRawCNF_eq cnf' hwf] at hxeq
  have hdec : (⟨n', (rawCNFToCNF n' cnf').toFormula⟩ : Σ m, Formula m) =
      ⟨n, F.toFormula⟩ := by
    have h1 := SATCertificate.decodeFormula_encodeFormula (rawCNFToCNF n' cnf').toFormula
    have h2 := SATCertificate.decodeFormula_encodeFormula F.toFormula
    rw [hxeq, h2] at h1
    exact Option.some.inj h1.symm
  have hn : n' = n := congrArg Sigma.fst hdec
  subst hn
  have hfeq : (rawCNFToCNF n' cnf').toFormula = F.toFormula := eq_of_heq (Sigma.ext_iff.mp hdec).2
  exact ⟨rfl, cnf_toFormula_inj hfeq⟩

private theorem unaryTokStep_len_le :
    ∀ (xs : Word) (k : Nat) (acc : List Nat),
      (xs.foldl unaryTokStep (k, acc)).2.length ≤ acc.length + xs.length
  | [], _, acc => by simp
  | true :: xs, k, acc => by
      simp only [List.foldl_cons, unaryTokStep, ↓reduceIte, List.length_cons]
      exact le_trans (unaryTokStep_len_le xs (k + 1) acc) (by omega)
  | false :: xs, k, acc => by
      simp only [List.foldl_cons, unaryTokStep, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have ih := unaryTokStep_len_le xs 0 (k :: acc)
      simp only [List.length_cons] at ih
      omega

private theorem decodeUnaryTokens_length_le (xs : Word) :
    (decodeUnaryTokens xs).length ≤ xs.length := by
  dsimp only [decodeUnaryTokens]
  rw [List.length_reverse]
  simpa using unaryTokStep_len_le xs 0 []

private theorem proofDecStep_steps_len_le :
    ∀ (toks : List Nat) (st : ProofDecSt),
      (toks.foldl proofDecStep st).2.2.2.2.length ≤ st.2.2.2.2.length + toks.length
  | [], _ => by simp
  | t :: toks, (ph, n, cur, cnfR, stR) => by
      have h1 : (proofDecStep (ph, n, cur, cnfR, stR) t).2.2.2.2.length ≤ stR.length + 1 := by
        dsimp only [proofDecStep]
        rcases ph with _ | _ | _ | _
        · simp
        · rcases t with _ | _ | k <;> simp
        · rcases t with _ | _ | k <;> simp
        · simp
      have ih := proofDecStep_steps_len_le toks (proofDecStep (ph, n, cur, cnfR, stR) t)
      simp only [List.foldl_cons, List.length_cons]
      omega

private theorem decodeProofWord_steps_length_le (xs : Word) :
    (decodeProofWord xs).2.length ≤ xs.length := by
  dsimp only [decodeProofWord]
  rw [List.length_reverse]
  have h1 := proofDecStep_steps_len_le (decodeUnaryTokens xs) (0, 0, [], [], [])
  simp only [List.length_nil, Nat.zero_add] at h1
  exact le_trans h1 (decodeUnaryTokens_length_le xs)

private theorem rawLitToLit_mem_rawClause {n : Nat} {rc : RawClause} {v : Nat} {b : Bool}
    (hv : v < n) (hm : (v, b) ∈ rc) :
    (⟨⟨v, hv⟩, b⟩ : Lit n) ∈ rawClauseToClause n rc := by
  dsimp only [rawClauseToClause]
  refine List.mem_filterMap.mpr ⟨(v, b), hm, ?_⟩
  simp [rawLitToLit, hv]

private theorem rawClauseSubExcept_toClause {n : Nat} {rc₁ rc₂ : RawClause} {v : Nat} {hv : v < n}
    {b : Bool} (hsub : rawClauseSubExcept rc₁ rc₂ (v, b) = true) :
    (rawClauseToClause n rc₁).all (fun lt =>
      decide (lt = (⟨⟨v, hv⟩, b⟩ : Lit n)) || decide (lt ∈ rawClauseToClause n rc₂)) = true := by
  refine List.all_eq_true.mpr fun lt hlt => ?_
  obtain ⟨rl, hrl_mem, hrl_some⟩ := List.mem_filterMap.mp hlt
  have hrl_lt : rl.1 < n := by
    by_cases h : rl.1 < n
    · exact h
    · simp [rawLitToLit, h] at hrl_some
  have hlt_eq : (⟨⟨rl.1, hrl_lt⟩, rl.2⟩ : Lit n) = lt := by
    simp only [rawLitToLit, hrl_lt, ↓reduceDIte, Option.some.injEq] at hrl_some
    exact hrl_some
  have hor := Bool.or_eq_true_iff.mp ((List.all_eq_true.mp hsub) rl hrl_mem)
  refine Bool.or_eq_true_iff.mpr ?_
  rcases hor with heq | hmem2
  · have hrl_eq := of_decide_eq_true heq
    left
    refine decide_eq_true ?_
    rw [← hlt_eq]
    rcases rl with ⟨rv, rb⟩
    have hrv : rv = v := (Prod.mk.inj hrl_eq).1
    have hrb : rb = b := (Prod.mk.inj hrl_eq).2
    subst hrv; subst hrb; rfl
  · right
    refine decide_eq_true ?_
    exact List.mem_filterMap.mpr ⟨rl, of_decide_eq_true hmem2, by simp [rawLitToLit, hrl_lt, hlt_eq]⟩

private theorem checkResRPN_to_treeResProof {n : Nat} {cnf : RawCNF} {steps : List RawResStep}
    (hok : checkResRPN n cnf steps = true) :
    ∃ p : TreeResProof (rawCNFToCNF n cnf), p.tree.size ≤ steps.length := by
  dsimp only [checkResRPN] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  have hstep : ∀ (ss : List RawResStep) (st : List RawClause × Bool)
      (tstack : List (TreeResTree n)),
      st.2 = true →
      tstack.map TreeResTree.rootClause = st.1.map (rawClauseToClause n) →
      (∀ t ∈ tstack, t.isValid (rawCNFToCNF n cnf) = true) →
      (ss.foldl (evalResRPNStep n cnf) st).2 = true →
      ∃ tstack' : List (TreeResTree n),
        tstack'.map TreeResTree.rootClause =
          (ss.foldl (evalResRPNStep n cnf) st).1.map (rawClauseToClause n) ∧
        (∀ t ∈ tstack', t.isValid (rawCNFToCNF n cnf) = true) ∧
        (tstack'.map TreeResTree.size).sum ≤ (tstack.map TreeResTree.size).sum + ss.length := by
    intro ss
    induction ss with
    | nil =>
        intro st tstack _ hmap hval _
        exact ⟨tstack, hmap, hval, by simp⟩
    | cons s ss ih =>
        intro st tstack hst2 hmap hval hfold
        dsimp only [List.foldl_cons] at hfold ⊢
        have hstep_ok : (evalResRPNStep n cnf st s).2 = true := by
          by_contra hnot
          have hbf : (evalResRPNStep n cnf st s).2 = false := by
            cases h : (evalResRPNStep n cnf st s).2 <;> simp_all
          have hdead : ∀ (ss' : List RawResStep) (stk : List RawClause),
              (ss'.foldl (evalResRPNStep n cnf) (stk, false)).2 = false := fun ss' => by
            induction ss' with
            | nil => intro _; rfl
            | cons _ ss'' ih'' => intro stk; exact ih'' []
          cases hev : evalResRPNStep n cnf st s with
          | mk stk b =>
              rw [hev] at hbf; dsimp only at hbf; subst hbf
              rw [hev, hdead ss stk] at hfold
              cases hfold
        rcases s with ⟨kind, v, c⟩
        cases kind with
        | false =>
            dsimp only [evalResRPNStep] at hstep_ok
            simp only [hst2, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              Bool.not_false] at hstep_ok
            split_ifs at hstep_ok with hcond
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            have hleaf_mem : rawClauseToClause n c ∈ rawCNFToCNF n cnf :=
              List.mem_map.mpr ⟨c, hcond.1, rfl⟩
            let t₀ : TreeResTree n := .leaf (rawClauseToClause n c)
            have ht₀_val : t₀.isValid (rawCNFToCNF n cnf) = true := decide_eq_true hleaf_mem
            have hev_eq : evalResRPNStep n cnf st (false, v, c) = (c :: st.1, true) := by
              dsimp only [evalResRPNStep]
              simp only [hst2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
                decide_eq_true hcond.1, hcond.2, Bool.and_self]
            rw [hev_eq] at hfold ⊢
            obtain ⟨tstack', hm', hv', hs'⟩ := ih (c :: st.1, true) (t₀ :: tstack) rfl
              (by simp [t₀, TreeResTree.rootClause, hmap])
              (fun t ht => by
                rcases List.mem_cons.mp ht with rfl | ht'
                · exact ht₀_val
                · exact hval t ht')
              hfold
            refine ⟨tstack', hm', hv', ?_⟩
            simp only [List.map_cons, List.sum_cons, t₀, TreeResTree.size, List.length_cons] at hs' ⊢
            omega
        | true =>
            dsimp only [evalResRPNStep] at hstep_ok
            simp only [hst2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep_ok
            split_ifs at hstep_ok with hwf
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
            cases hst1 : st.1 with
            | nil => simp [hst1] at hstep_ok
            | cons c₂ rest₂ =>
                cases rest₂ with
                | nil => simp [hst1] at hstep_ok
                | cons c₁ rest =>
                    simp only [hst1] at hstep_ok hmap
                    split_ifs at hstep_ok with hres
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hres
                    cases tstack with
                    | nil => simp at hmap
                    | cons t₂ ts =>
                        cases ts with
                        | nil => simp at hmap
                        | cons t₁ trest =>
                            simp only [List.map_cons, List.cons.injEq] at hmap
                            obtain ⟨ht₂_rc, ht₁_rc, hrest_rc⟩ := hmap
                            have ht₁_val : t₁.isValid (rawCNFToCNF n cnf) = true :=
                              hval t₁ (List.mem_cons_of_mem _ List.mem_cons_self)
                            have ht₂_val : t₂.isValid (rawCNFToCNF n cnf) = true :=
                              hval t₂ List.mem_cons_self
                            have hvt : ⟨⟨v, hwf.1⟩, true⟩ ∈ t₁.rootClause := by
                              rw [ht₁_rc]
                              exact rawLitToLit_mem_rawClause hwf.1 hres.1.1.1
                            have hvf : ⟨⟨v, hwf.1⟩, false⟩ ∈ t₂.rootClause := by
                              rw [ht₂_rc]
                              exact rawLitToLit_mem_rawClause hwf.1 hres.1.1.2
                            have hsub₁ : t₁.rootClause.all (fun lt =>
                                decide (lt = ⟨⟨v, hwf.1⟩, true⟩) ||
                                decide (lt ∈ rawClauseToClause n c)) = true := by
                              rw [ht₁_rc]
                              exact rawClauseSubExcept_toClause hres.1.2
                            have hsub₂ : t₂.rootClause.all (fun lt =>
                                decide (lt = ⟨⟨v, hwf.1⟩, false⟩) ||
                                decide (lt ∈ rawClauseToClause n c)) = true := by
                              rw [ht₂_rc]
                              exact rawClauseSubExcept_toClause hres.2
                            let t_new : TreeResTree n :=
                              .resolve ⟨v, hwf.1⟩ (rawClauseToClause n c) t₁ t₂
                            have htnew_val : t_new.isValid (rawCNFToCNF n cnf) = true := by
                              simp only [t_new, TreeResTree.isValid, Bool.and_eq_true,
                                decide_eq_true_eq]
                              exact ⟨⟨⟨⟨⟨ht₁_val, ht₂_val⟩, hvt⟩, hvf⟩, hsub₁⟩, hsub₂⟩
                            have hev_eq : evalResRPNStep n cnf st (true, v, c) =
                                (c :: rest, true) := by
                              dsimp only [evalResRPNStep]
                              simp only [hst2, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                                decide_eq_true hwf.1, hwf.2, Bool.and_self, hst1,
                                decide_eq_true hres.1.1.1, decide_eq_true hres.1.1.2,
                                hres.1.2, hres.2]
                            rw [hev_eq] at hfold ⊢
                            obtain ⟨tstack', hm', hv', hs'⟩ :=
                              ih (c :: rest, true) (t_new :: trest) rfl
                                (by simp [t_new, TreeResTree.rootClause, hrest_rc])
                                (fun t ht => by
                                  rcases List.mem_cons.mp ht with rfl | ht'
                                  · exact htnew_val
                                  · exact hval t (List.mem_cons_of_mem _
                                      (List.mem_cons_of_mem _ ht')))
                                hfold
                            refine ⟨tstack', hm', hv', ?_⟩
                            simp only [List.map_cons, List.sum_cons, t_new,
                              TreeResTree.size, List.length_cons] at hs' ⊢
                            omega
  obtain ⟨tstack', hmap', hval', hsize'⟩ := hstep steps ([], true) [] rfl rfl
    (fun _ h => by cases h) hok.1
  rw [hok.2] at hmap'
  simp only [List.map_cons, List.map_nil, rawClauseToClause, List.filterMap_nil] at hmap'
  cases tstack' with
  | nil => cases hmap'
  | cons t rest =>
      cases rest with
      | cons _ _ => simp at hmap'
      | nil =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap'
          have htv := hval' t List.mem_cons_self
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            Nat.add_zero, Nat.zero_add] at hsize'
          exact ⟨⟨t, htv, hmap'⟩, hsize'⟩

/-- **RPN Proof-Word Lower Bound Bridge (`checkTreeResProof`):**
For `k ≥ 2` and any weakly linear `k`-CNF `F`, every binary proof word `pf` accepted by
`checkTreeResProof (encodeFormula F.toFormula) pf = true` recovers a valid `TreeResProof F`
and satisfies `2 ^ (lTight k) ≤ pf.length` (and `2 ^ (lFloor k) ≤ pf.length`). -/
theorem checkTreeResProof_weaklyLinear_exp_lb {n k : Nat} (hk : 2 ≤ k)
    {F : CNF n} (hkF : IsKCNF k F) (hwl : IsWeaklyLinearCNF F)
    {pf : Word} (hacc : checkTreeResProof (encodeFormula F.toFormula) pf = true) :
    2 ^ (lTight k) ≤ pf.length ∧
    2 ^ (lFloor k) ≤ pf.length ∧
    ∃ p : TreeResProof F, p.tree.size ≤ pf.length := by
  dsimp only [checkTreeResProof] at hacc
  rcases hdec : decodeProofWord pf with ⟨⟨n', cnf'⟩, steps⟩
  rw [hdec] at hacc
  dsimp only [checkTreeResRaw] at hacc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hacc
  obtain ⟨⟨hwf, hxeq⟩, hrpn⟩ := hacc
  obtain ⟨hn_eq, hcnf_eq⟩ := decode_encodeRawCNF_eq hwf hxeq
  subst hn_eq
  obtain ⟨p', hp'_sz⟩ := checkResRPN_to_treeResProof hrpn
  have hp_val : p'.tree.isValid F = true := by
    rw [← hcnf_eq]; exact p'.valid
  let p : TreeResProof F := ⟨p'.tree, hp_val, p'.root_nil⟩
  have hsteps_le : steps.length ≤ pf.length := by
    have h1 := decodeProofWord_steps_length_le pf
    rw [hdec] at h1
    exact h1
  have hsz_le : p.tree.size ≤ pf.length := le_trans hp'_sz hsteps_le
  have hl := treeRes_weaklyLinear_exp_lb hk hkF hwl p
  exact ⟨le_trans hl.2.1 hsz_le, le_trans hl.2.2.1 hsz_le, p, hsz_le⟩

end PNP.WeaklyLinearResolutionTreeLB
