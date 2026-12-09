/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BDK20Depth1LKSimTheorem

/-!
# Buss–Das–Knop (2020): `LNDT_NF`, `Tree-LNDT ≡_p LDT`, & `LNDT ≡_p 2-LK`

This module formalizes Section 4 of Sam Buss, Anupam Das, and Alexander Knop (*CSL 2020*, LIPIcs
Vol. 152, pp. 12:1–12:17, `doi:10.4230/LIPIcs.CSL.2020.12`), establishing the proof-complexity
equivalences for nondeterministic decision-tree sequent calculi:

1. **Section 1 — `LNDT` and `Tree-LNDT` Sequent Calculi:**
   Defines DAG-like `LNDT` (`LNDTStep`, `LNDTProof`) and tree-like `Tree-LNDT` (`TreeLNDT`), proves
   unconditional soundness, post-order linearization (`TreeLNDT.toSteps`, `TreeLNDT.toDAG`), the
   append-only proof buffer `LNDTBuf`, and the direct embedding of `LDT` / `Tree-LDT` into
   normal-form `LNDT` / `Tree-LNDT`.
2. **Section 2 — Normal Form `LNDT_NF` (Proposition 4.5 & Theorem 4.6):**
   Proves the cut-free normal-form `Tree-LNDT_NF` gadgets of Proposition 4.5 and proves Theorem 4.6
   (`LNDT ≤_p LNDT_NF` and `Tree-LNDT ≤_p Tree-LNDT_NF`) over all normal-form end-sequents.
3. **Section 3 — `Tree-LNDT ≡_p LDT` (Theorem 4.7 & Claim 4.8):**
   Proves both directions of Theorem 4.7 over decision-tree sequents and CNF refutations:
   `LDT ≤_p Tree-LNDT` (via disjunctive sequent encoding and Claim 4.8 backward cut elimination)
   and `Tree-LNDT ≤_p LDT` (via normal-form hypothesis-indexed DAG derivations).
4. **Section 4 — `LNDT ≡_p 2-LK` & `Tree-LNDT ≡_p Tree-2-LK` (Theorem 4.9):**
   Proves both directions of Theorem 4.9 for DAG-like and tree-like systems, packages `LNDT`,
   `Tree-LNDT`, `2-LK`, and `Tree-2-LK` as sound `CNFProofSystem` instances, and derives all
   corresponding `PSimulates` theorems over CNF refutations.

## Literature Reference

- S. Buss, A. Das, & A. Knop, *Proof Complexity of Systems of (Non-Deterministic) Decision Trees
  and Branching Programs*, *28th EACSL Annual Conference on Computer Science Logic (CSL 2020)*,
  LIPIcs Vol. 152, pp. 12:1–12:17, `doi:10.4230/LIPIcs.CSL.2020.12`.
-/

set_option autoImplicit false

namespace PNP.BDK20LNDTNormalFormTheorem

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP (cnfSize PSimulates length_lt_cnfSize)
open PNP.BDK20DecisionTreeSequentCore
open PNP.BDK20Depth1LKSimTheorem

local macro "lk_sub" : tactic =>
  `(tactic| (intro _ h
             dsimp only [TreeBDKLK.sequent] at h ⊢
             first | (simp only [List.mem_cons] at h ⊢; tauto) | tauto))

/-! ### Shared Generic List & Polynomial Bound Helpers -/

private theorem mem_sz_le_sum {F : Type} (sz : F → Nat) :
    ∀ {x : F} {xs : List F}, x ∈ xs → sz x ≤ (xs.map sz).sum
  | _, [], h => nomatch h
  | x, y :: ys, h => by
      rcases List.mem_cons.mp h with rfl | h'
      · simp
      · have := mem_sz_le_sum sz h'; simp; omega

private theorem len_le_sum_sz {F : Type} (sz : F → Nat) (hpos : ∀ x, 1 ≤ sz x) :
    ∀ xs : List F, xs.length ≤ (xs.map sz).sum
  | [] => by simp
  | x :: xs => by
      have := hpos x; have := len_le_sum_sz sz hpos xs
      simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

private theorem sum_le_len_mul {α : Type} (f : α → Nat) (B : Nat) :
    ∀ xs : List α, (∀ x ∈ xs, f x ≤ B) → (xs.map f).sum ≤ xs.length * B
  | [], _ => by simp
  | x :: xs, h => by
      have hx := h x List.mem_cons_self
      have ih := sum_le_len_mul f B xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have : (xs.length + 1) * B = xs.length * B + B := by ring
      omega

private theorem listSubBool_map {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β)
    {xs ys : List α} (h : listSubBool xs ys = true) :
    listSubBool (xs.map f) (ys.map f) = true := by
  rw [listSubBool_eq_true_iff] at h ⊢
  intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact List.mem_map_of_mem (h x hx)

private theorem pow_le_pow_one_right {x k : Nat} (hx : 1 ≤ x) (hk : 1 ≤ k) : x ≤ x ^ k := by
  calc x = x ^ 1 := (Nat.pow_one x).symm
    _ ≤ x ^ k := Nat.pow_le_pow_right hx hk

private theorem pow5_step_le {x a : Nat} (ha : 1 ≤ a) : (x + 1) ^ 5 + 2 * a ≤ (x + a + 1) ^ 5 := by
  have hexp : (x + a + 1) ^ 5 = (x + 1) ^ 5 + 5 * (x + 1) ^ 4 * a + 10 * (x + 1) ^ 3 * a ^ 2 +
      10 * (x + 1) ^ 2 * a ^ 3 + 5 * (x + 1) * a ^ 4 + a ^ 5 := by ring
  have h1 : 1 ≤ (x + 1) ^ 4 := Nat.one_le_pow 4 (x + 1) (by omega)
  have h2 : 2 * a ≤ 5 * (x + 1) ^ 4 * a := by
    calc 2 * a ≤ 5 * 1 * a := by omega
      _ ≤ 5 * (x + 1) ^ 4 * a := Nat.mul_le_mul_right a (Nat.mul_le_mul_left 5 h1)
  omega

private theorem pow4_bin_step_le {x y c : Nat} (hx : 1 ≤ x) (hy : 1 ≤ y) (hc : 1 ≤ c) :
    500 * (x + 1) ^ 4 + 500 * (y + 1) ^ 4 + 400 * (c + 1) ^ 4 + 15 * c ^ 2 + 2 ≤
      500 * (x + y + c + 1) ^ 4 := by
  set z := c + 1
  have hz : 2 ≤ z := by omega
  have hcz2 : c ^ 2 ≤ z ^ 2 := Nat.pow_le_pow_left (by omega) 2
  set T1 := x ^ 3 * y; set T2 := y ^ 3 * x; set T3 := x ^ 2 * y ^ 2
  set T4 := y ^ 2 * z ^ 2; set T5 := x * y * z ^ 2; set T6 := z ^ 3 * x
  have hexp : 500 * (x + y + z) ^ 4 =
      500 * x ^ 4 + 500 * y ^ 4 + 500 * z ^ 4 +
      2000 * T1 + 2000 * x ^ 3 * z + 2000 * T2 + 2000 * y ^ 3 * z +
      2000 * T6 + 2000 * z ^ 3 * y +
      3000 * T3 + 3000 * x ^ 2 * z ^ 2 + 3000 * T4 +
      6000 * x ^ 2 * y * z + 6000 * x * y ^ 2 * z + 6000 * T5 := by
    simp only [T1, T2, T3, T4, T5, T6]; ring
  have hx4 : 500 * (x + 1) ^ 4 = 500 * x ^ 4 + 2000 * x ^ 3 + 3000 * x ^ 2 + 2000 * x + 500 := by ring
  have hy4 : 500 * (y + 1) ^ 4 = 500 * y ^ 4 + 2000 * y ^ 3 + 3000 * y ^ 2 + 2000 * y + 500 := by ring
  have h1 : x ^ 3 ≤ T1 := Nat.le_mul_of_pos_right _ hy
  have h2 : y ^ 3 ≤ T2 := Nat.le_mul_of_pos_right _ hx
  have h3 : x ^ 2 ≤ T3 := Nat.le_mul_of_pos_right _ (Nat.pow_pos hy)
  have h4 : y ^ 2 ≤ T4 := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  have h5 : x ≤ T5 := by
    have : 1 ≤ y * z ^ 2 := Nat.mul_pos hy (Nat.pow_pos (by omega))
    have := Nat.le_mul_of_pos_right x this
    have hr : x * (y * z ^ 2) = T5 := by simp only [T5]; ring
    omega
  have h6 : y ≤ T5 := by
    have : 1 ≤ x * z ^ 2 := Nat.mul_pos hx (Nat.pow_pos (by omega))
    have := Nat.le_mul_of_pos_right y this
    have hr : y * (x * z ^ 2) = T5 := by simp only [T5]; ring
    omega
  have h7 : 1 ≤ T6 := Nat.mul_pos (Nat.pow_pos (by omega)) hx
  have h8 : 15 * z ^ 2 ≤ 100 * z ^ 4 := by
    have : z ^ 2 ≤ z ^ 4 := Nat.pow_le_pow_right (by omega) (by omega); omega
  have hsum : x + y + c + 1 = x + y + z := by omega
  rw [hsum, hexp, hx4, hy4]; omega

/-! ## Section 1: `LNDT` & `Tree-LNDT` Sequent Calculi -/

/-- Single inference step in DAG-like `LNDT` (Buss–Das–Knop Definition 4.2). -/
inductive LNDTStep (n : Nat) where
  | axId (p : Lit n) (S : BDKSeq (NDTForm n))
  | axEM (p : Lit n) (S : BDKSeq (NDTForm n))
  | axContra (p : Lit n) (S : BDKSeq (NDTForm n))
  | axFalse (S : BDKSeq (NDTForm n))
  | axTrue (S : BDKSeq (NDTForm n))
  | struct (i : Nat) (S : BDKSeq (NDTForm n))
  | cut (i₁ i₂ : Nat) (A : NDTForm n) (S : BDKSeq (NDTForm n))
  | decL (i₁ i₂ : Nat) (A B : NDTForm n) (p : Lit n) (S : BDKSeq (NDTForm n))
  | decR (i₁ i₂ : Nat) (A B : NDTForm n) (p : Lit n) (S : BDKSeq (NDTForm n))
  | orL (i₁ i₂ : Nat) (A B : NDTForm n) (S : BDKSeq (NDTForm n))
  | orR (i : Nat) (A B : NDTForm n) (S : BDKSeq (NDTForm n))
  deriving DecidableEq, Repr

/-- Conclusion sequent of an `LNDTStep`. -/
def LNDTStep.sequent {n : Nat} : LNDTStep n → BDKSeq (NDTForm n)
  | .axId _ S | .axEM _ S | .axContra _ S | .axFalse S | .axTrue S | .struct _ S
  | .cut _ _ _ S | .decL _ _ _ _ _ S | .decR _ _ _ _ _ S | .orL _ _ _ _ S | .orR _ _ _ S => S

/-- Decidable local validity check for an `LNDTStep` relative to prior sequents `prev`. -/
def LNDTStep.isValid {n : Nat} (prev : List (BDKSeq (NDTForm n))) : LNDTStep n → Bool
  | .axId p S => decide (.atom p ∈ S.ant) && decide (.atom p ∈ S.suc)
  | .axEM p S => decide (.atom p ∈ S.suc) && decide (.atom (negLit p) ∈ S.suc)
  | .axContra p S => decide (.atom p ∈ S.ant) && decide (.atom (negLit p) ∈ S.ant)
  | .axFalse S => decide (.const false ∈ S.ant)
  | .axTrue S => decide (.const true ∈ S.suc)
  | .struct i S =>
      match prev[i]? with
      | some S₁ => listSubBool S₁.ant S.ant && listSubBool S₁.suc S.suc
      | none => false
  | .cut i₁ i₂ A S =>
      match prev[i₁]?, prev[i₂]? with
      | some S₁, some S₂ =>
          listSubBool S₁.ant S.ant && listSubBool S₁.suc (A :: S.suc) &&
          listSubBool S₂.ant (A :: S.ant) && listSubBool S₂.suc S.suc
      | _, _ => false
  | .decL i₁ i₂ A B p S =>
      match prev[i₁]?, prev[i₂]? with
      | some S₁, some S₂ =>
          decide (.ite A p B ∈ S.ant) &&
          listSubBool S₁.ant (A :: S.ant) && listSubBool S₁.suc (.atom p :: S.suc) &&
          listSubBool S₂.ant (.atom p :: B :: S.ant) && listSubBool S₂.suc S.suc
      | _, _ => false
  | .decR i₁ i₂ A B p S =>
      match prev[i₁]?, prev[i₂]? with
      | some S₁, some S₂ =>
          decide (.ite A p B ∈ S.suc) &&
          listSubBool S₁.ant S.ant && listSubBool S₁.suc (A :: .atom p :: S.suc) &&
          listSubBool S₂.ant (.atom p :: S.ant) && listSubBool S₂.suc (B :: S.suc)
      | _, _ => false
  | .orL i₁ i₂ A B S =>
      match prev[i₁]?, prev[i₂]? with
      | some S₁, some S₂ =>
          decide (.or A B ∈ S.ant) &&
          listSubBool S₁.ant (A :: S.ant) && listSubBool S₁.suc S.suc &&
          listSubBool S₂.ant (B :: S.ant) && listSubBool S₂.suc S.suc
      | _, _ => false
  | .orR i A B S =>
      match prev[i]? with
      | some S₁ =>
          decide (.or A B ∈ S.suc) &&
          listSubBool S₁.ant S.ant && listSubBool S₁.suc (A :: B :: S.suc)
      | none => false

/-- Sequential validity checker for a list of `LNDTStep`s. -/
def lndtStepsValid {n : Nat} : List (BDKSeq (NDTForm n)) → List (LNDTStep n) → Bool
  | _, [] => true
  | prev, s :: ss => s.isValid prev && lndtStepsValid (prev ++ [s.sequent]) ss

/-- Step-list validity distributes across list concatenation for `LNDT`. -/
theorem lndtStepsValid_append {n : Nat} :
    ∀ (prev : List (BDKSeq (NDTForm n))) (s₁ s₂ : List (LNDTStep n)),
      lndtStepsValid prev (s₁ ++ s₂) =
        (lndtStepsValid prev s₁ && lndtStepsValid (prev ++ s₁.map LNDTStep.sequent) s₂)
  | _, [], _ => by simp [lndtStepsValid]
  | prev, s :: s₁, s₂ => by
      simp only [List.cons_append, lndtStepsValid, List.map_cons,
        lndtStepsValid_append (prev ++ [s.sequent]) s₁ s₂, List.append_assoc,
        List.nil_append, Bool.and_assoc]

/-- Soundness of a single `LNDTStep`. -/
theorem LNDTStep.sound {n : Nat} {prev : List (BDKSeq (NDTForm n))} {s : LNDTStep n}
    (hv : s.isValid prev = true) (hprev : ∀ S ∈ prev, S.Valid NDTForm.eval) :
    s.sequent.Valid NDTForm.eval := by
  intro α
  cases s with
  | axId p S =>
      simp only [LNDTStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      simp only [LNDTStep.sequent, BDKSeq.eval, Bool.or_eq_true, List.any_eq_true]
      cases hp : p.eval α
      · exact Or.inl ⟨.atom p, hv.1, by simp [NDTForm.eval, hp]⟩
      · exact Or.inr ⟨.atom p, hv.2, by simp [NDTForm.eval, hp]⟩
  | axEM p S =>
      simp only [LNDTStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      simp only [LNDTStep.sequent, BDKSeq.eval, Bool.or_eq_true, List.any_eq_true]
      cases hp : p.eval α
      · exact Or.inr ⟨.atom (negLit p), hv.2, by simp [NDTForm.eval, hp]⟩
      · exact Or.inr ⟨.atom p, hv.1, by simp [NDTForm.eval, hp]⟩
  | axContra p S =>
      simp only [LNDTStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      simp only [LNDTStep.sequent, BDKSeq.eval, Bool.or_eq_true, List.any_eq_true]
      cases hp : p.eval α
      · exact Or.inl ⟨.atom p, hv.1, by simp [NDTForm.eval, hp]⟩
      · exact Or.inl ⟨.atom (negLit p), hv.2, by simp [NDTForm.eval, hp]⟩
  | axFalse S =>
      simp only [LNDTStep.isValid, decide_eq_true_eq] at hv
      exact Bool.or_eq_true_iff.mpr (Or.inl (List.any_eq_true.mpr ⟨.const false, hv, rfl⟩))
  | axTrue S =>
      simp only [LNDTStep.isValid, decide_eq_true_eq] at hv
      exact Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨.const true, hv, rfl⟩))
  | struct i S =>
      dsimp only [LNDTStep.isValid] at hv
      cases h1 : prev[i]? with
      | none => rw [h1] at hv; cases hv
      | some S₁ =>
          rw [h1] at hv; simp only [Bool.and_eq_true, listSubBool_eq_true_iff] at hv
          exact BDKSeq.eval_mono hv.1 hv.2 (hprev S₁ (List.mem_of_getElem? h1) α)
  | cut i₁ i₂ A S =>
      dsimp only [LNDTStep.isValid] at hv
      cases h1 : prev[i₁]? with | none => rw [h1] at hv; cases hv | some S₁ =>
      cases h2 : prev[i₂]? with | none => rw [h1, h2] at hv; cases hv | some S₂ =>
      rw [h1, h2] at hv; simp only [Bool.and_eq_true, listSubBool_eq_true_iff] at hv
      exact BDKSeq.eval_cut hv.1.1.1 (fun Y hY => List.mem_cons.mp (hv.1.1.2 Y hY))
        (fun X hX => List.mem_cons.mp (hv.1.2 X hX)) hv.2
        (hprev S₁ (List.mem_of_getElem? h1) α) (hprev S₂ (List.mem_of_getElem? h2) α)
  | decL i₁ i₂ A B p S =>
      dsimp only [LNDTStep.isValid] at hv
      cases h1 : prev[i₁]? with | none => rw [h1] at hv; cases hv | some S₁ =>
      cases h2 : prev[i₂]? with | none => rw [h1, h2] at hv; cases hv | some S₂ =>
      rw [h1, h2] at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
      have hS1 := hprev S₁ (List.mem_of_getElem? h1) α
      have hS2 := hprev S₂ (List.mem_of_getElem? h2) α
      simp only [LNDTStep.sequent, BDKSeq.eval, Bool.or_eq_true, List.any_eq_true] at hS1 hS2 ⊢
      cases hp : p.eval α
      · rcases hS1 with ⟨X, hX, hXf⟩ | ⟨Y, hY, hYt⟩
        · rcases List.mem_cons.mp (hv.1.1.1.2 X hX) with hEq | hXa
          · rw [hEq] at hXf; exact Or.inl ⟨.ite A p B, hv.1.1.1.1, by simp [NDTForm.eval, hp, hXf]⟩
          · exact Or.inl ⟨X, hXa, hXf⟩
        · rcases List.mem_cons.mp (hv.1.1.2 Y hY) with hEq | hYs
          · rw [hEq] at hYt; simp [NDTForm.eval, hp] at hYt
          · exact Or.inr ⟨Y, hYs, hYt⟩
      · rcases hS2 with ⟨X, hX, hXf⟩ | ⟨Y, hY, hYt⟩
        · rcases List.mem_cons.mp (hv.1.2 X hX) with hEq | hX'
          · rw [hEq] at hXf; simp [NDTForm.eval, hp] at hXf
          · rcases List.mem_cons.mp hX' with hEq | hXa
            · rw [hEq] at hXf; exact Or.inl ⟨.ite A p B, hv.1.1.1.1, by simp [NDTForm.eval, hp, hXf]⟩
            · exact Or.inl ⟨X, hXa, hXf⟩
        · exact Or.inr ⟨Y, hv.2 Y hY, hYt⟩
  | decR i₁ i₂ A B p S =>
      dsimp only [LNDTStep.isValid] at hv
      cases h1 : prev[i₁]? with | none => rw [h1] at hv; cases hv | some S₁ =>
      cases h2 : prev[i₂]? with | none => rw [h1, h2] at hv; cases hv | some S₂ =>
      rw [h1, h2] at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
      have hS1 := hprev S₁ (List.mem_of_getElem? h1) α
      have hS2 := hprev S₂ (List.mem_of_getElem? h2) α
      simp only [LNDTStep.sequent, BDKSeq.eval, Bool.or_eq_true, List.any_eq_true] at hS1 hS2 ⊢
      cases hp : p.eval α
      · rcases hS1 with ⟨X, hX, hXf⟩ | ⟨Y, hY, hYt⟩
        · exact Or.inl ⟨X, hv.1.1.1.2 X hX, hXf⟩
        · rcases List.mem_cons.mp (hv.1.1.2 Y hY) with hEq | hY'
          · rw [hEq] at hYt; exact Or.inr ⟨.ite A p B, hv.1.1.1.1, by simp [NDTForm.eval, hp, hYt]⟩
          · rcases List.mem_cons.mp hY' with hEq | hYs
            · rw [hEq] at hYt; simp [NDTForm.eval, hp] at hYt
            · exact Or.inr ⟨Y, hYs, hYt⟩
      · rcases hS2 with ⟨X, hX, hXf⟩ | ⟨Y, hY, hYt⟩
        · rcases List.mem_cons.mp (hv.1.2 X hX) with hEq | hXa
          · rw [hEq] at hXf; simp [NDTForm.eval, hp] at hXf
          · exact Or.inl ⟨X, hXa, hXf⟩
        · rcases List.mem_cons.mp (hv.2 Y hY) with hEq | hYs
          · rw [hEq] at hYt; exact Or.inr ⟨.ite A p B, hv.1.1.1.1, by simp [NDTForm.eval, hp, hYt]⟩
          · exact Or.inr ⟨Y, hYs, hYt⟩
  | orL i₁ i₂ A B S =>
      dsimp only [LNDTStep.isValid] at hv
      cases h1 : prev[i₁]? with | none => rw [h1] at hv; cases hv | some S₁ =>
      cases h2 : prev[i₂]? with | none => rw [h1, h2] at hv; cases hv | some S₂ =>
      rw [h1, h2] at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
      have hS1 := hprev S₁ (List.mem_of_getElem? h1) α
      have hS2 := hprev S₂ (List.mem_of_getElem? h2) α
      simp only [LNDTStep.sequent, BDKSeq.eval, Bool.or_eq_true, List.any_eq_true] at hS1 hS2 ⊢
      cases hA : A.eval α
      · cases hB : B.eval α
        · exact Or.inl ⟨.or A B, hv.1.1.1.1, by simp [NDTForm.eval, hA, hB]⟩
        · rcases hS2 with ⟨X, hX, hXf⟩ | ⟨Y, hY, hYt⟩
          · rcases List.mem_cons.mp (hv.1.2 X hX) with hEq | hXa
            · rw [hEq, hB] at hXf; cases hXf
            · exact Or.inl ⟨X, hXa, hXf⟩
          · exact Or.inr ⟨Y, hv.2 Y hY, hYt⟩
      · rcases hS1 with ⟨X, hX, hXf⟩ | ⟨Y, hY, hYt⟩
        · rcases List.mem_cons.mp (hv.1.1.1.2 X hX) with hEq | hXa
          · rw [hEq, hA] at hXf; cases hXf
          · exact Or.inl ⟨X, hXa, hXf⟩
        · exact Or.inr ⟨Y, hv.1.1.2 Y hY, hYt⟩
  | orR i A B S =>
      dsimp only [LNDTStep.isValid] at hv
      cases h1 : prev[i]? with | none => rw [h1] at hv; cases hv | some S₁ =>
      rw [h1] at hv; simp only [Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
      have hS1 := hprev S₁ (List.mem_of_getElem? h1) α
      simp only [LNDTStep.sequent, BDKSeq.eval, Bool.or_eq_true, List.any_eq_true] at hS1 ⊢
      rcases hS1 with ⟨X, hX, hXf⟩ | ⟨Y, hY, hYt⟩
      · exact Or.inl ⟨X, hv.1.2 X hX, hXf⟩
      · rcases List.mem_cons.mp (hv.2 Y hY) with hEq | hY'
        · rw [hEq] at hYt; exact Or.inr ⟨.or A B, hv.1.1, by simp [NDTForm.eval, hYt]⟩
        · rcases List.mem_cons.mp hY' with hEq | hYs
          · rw [hEq] at hYt; exact Or.inr ⟨.or A B, hv.1.1, by simp [NDTForm.eval, hYt]⟩
          · exact Or.inr ⟨Y, hYs, hYt⟩

/-- Valid DAG-like `LNDT` proof of a target sequent `goal`. -/
structure LNDTProof {n : Nat} (goal : BDKSeq (NDTForm n)) where
  steps : List (LNDTStep n)
  valid : lndtStepsValid [] steps = true
  nonempty : steps ≠ []
  last_eq : (steps.getLast nonempty).sequent = goal

/-- Total symbol size of an `LNDTProof`. -/
def LNDTProof.size {n : Nat} {goal : BDKSeq (NDTForm n)} (π : LNDTProof goal) : Nat :=
  (π.steps.map (fun s => s.sequent.size NDTForm.size)).sum

/-- Unconditional soundness of DAG-like `LNDT`. -/
theorem lndt_sound {n : Nat} {goal : BDKSeq (NDTForm n)} (π : LNDTProof goal) :
    goal.Valid NDTForm.eval := by
  have hinv : ∀ (prev : List (BDKSeq (NDTForm n))) (ss : List (LNDTStep n)),
      lndtStepsValid prev ss = true → (∀ S ∈ prev, S.Valid NDTForm.eval) →
      ∀ s ∈ ss, s.sequent.Valid NDTForm.eval := by
    intro prev ss; induction ss generalizing prev with
    | nil => intro _ _ _ h; cases h
    | cons hd tl ih =>
        intro hv hp s hs; simp only [lndtStepsValid, Bool.and_eq_true] at hv
        have hhd := LNDTStep.sound hv.1 hp
        rcases List.mem_cons.mp hs with rfl | htl
        · exact hhd
        · exact ih (prev ++ [hd.sequent]) hv.2 (fun S hS => by
            rcases List.mem_append.mp hS with h1 | h2
            · exact hp S h1
            · obtain rfl := List.mem_singleton.mp h2; exact hhd) s htl
  rw [← π.last_eq]
  exact hinv [] π.steps π.valid (fun _ h => nomatch h) _ (List.getLast_mem π.nonempty)

/-- Tree-like `LNDT` proof tree (`Tree-LNDT`, Buss–Das–Knop Definition 4.2). -/
inductive TreeLNDT (n : Nat) where
  | axId (p : Lit n) (S : BDKSeq (NDTForm n))
  | axEM (p : Lit n) (S : BDKSeq (NDTForm n))
  | axContra (p : Lit n) (S : BDKSeq (NDTForm n))
  | axFalse (S : BDKSeq (NDTForm n))
  | axTrue (S : BDKSeq (NDTForm n))
  | struct (t : TreeLNDT n) (S : BDKSeq (NDTForm n))
  | cut (t₁ t₂ : TreeLNDT n) (A : NDTForm n) (S : BDKSeq (NDTForm n))
  | decL (t₁ t₂ : TreeLNDT n) (A B : NDTForm n) (p : Lit n) (S : BDKSeq (NDTForm n))
  | decR (t₁ t₂ : TreeLNDT n) (A B : NDTForm n) (p : Lit n) (S : BDKSeq (NDTForm n))
  | orL (t₁ t₂ : TreeLNDT n) (A B : NDTForm n) (S : BDKSeq (NDTForm n))
  | orR (t : TreeLNDT n) (A B : NDTForm n) (S : BDKSeq (NDTForm n))
  deriving DecidableEq, Repr

/-- Root conclusion sequent of a `TreeLNDT` derivation. -/
def TreeLNDT.sequent {n : Nat} : TreeLNDT n → BDKSeq (NDTForm n)
  | .axId _ S | .axEM _ S | .axContra _ S | .axFalse S | .axTrue S | .struct _ S
  | .cut _ _ _ S | .decL _ _ _ _ _ S | .decR _ _ _ _ _ S | .orL _ _ _ _ S | .orR _ _ _ S => S

local macro "lndt_sub" : tactic =>
  `(tactic| (intro _ h
             dsimp only [TreeLNDT.sequent] at h ⊢
             try simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
             try (have h_or : _ ∨ _ := h; clear h; rcases h_or with rfl | h)
             all_goals try (have h_or : _ ∨ _ := h; clear h; rcases h_or with rfl | h)
             all_goals try (have h_or : _ ∨ _ := h; clear h; rcases h_or with rfl | h)
             all_goals try (have h_eq : _ = _ := h; clear h; subst h_eq)
             all_goals first
               | exact False.elim ‹_›
               | exact rfl
               | assumption
               | exact Or.inl rfl
               | exact Or.inr rfl
               | exact Or.inr (Or.inl rfl)
               | exact Or.inr (Or.inr rfl)
               | exact Or.inr (Or.inr (Or.inl rfl))
               | exact Or.inr (Or.inr (Or.inr rfl))
               | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
               | exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
               | (apply Or.inr; assumption)
               | (apply Or.inr; apply Or.inr; assumption)
               | (apply Or.inr; apply Or.inr; apply Or.inr; assumption)))

/-- Total symbol size of a `TreeLNDT` derivation. -/
def TreeLNDT.size {n : Nat} : TreeLNDT n → Nat
  | .axId _ S | .axEM _ S | .axContra _ S | .axFalse S | .axTrue S => S.size NDTForm.size
  | .struct t S | .orR t _ _ S => t.size + S.size NDTForm.size
  | .cut t₁ t₂ _ S | .decL t₁ t₂ _ _ _ S | .decR t₁ t₂ _ _ _ S | .orL t₁ t₂ _ _ S =>
      t₁.size + t₂.size + S.size NDTForm.size

/-- Every `TreeLNDT` derivation has size at least `1`. -/
theorem TreeLNDT.size_pos {n : Nat} (t : TreeLNDT n) : 1 ≤ t.size := by
  cases t <;> simp [TreeLNDT.size, BDKSeq.size] <;> omega

/-- Root sequent size is bounded by `t.size`. -/
theorem TreeLNDT.sequent_size_le {n : Nat} (t : TreeLNDT n) :
    t.sequent.size NDTForm.size ≤ t.size := by
  cases t <;> simp only [TreeLNDT.size, TreeLNDT.sequent] <;> omega

/-- Cut-freeness predicate on `TreeLNDT`. -/
def TreeLNDT.cutFree {n : Nat} : TreeLNDT n → Bool
  | .axId _ _ | .axEM _ _ | .axContra _ _ | .axFalse _ | .axTrue _ => true
  | .struct t _ | .orR t _ _ _ => t.cutFree
  | .cut _ _ _ _ => false
  | .decL t₁ t₂ _ _ _ _ | .decR t₁ t₂ _ _ _ _ | .orL t₁ t₂ _ _ _ => t₁.cutFree && t₂.cutFree

/-- Predicate checking that every formula in a `TreeLNDT` satisfies `P`. -/
def TreeLNDT.allForm {n : Nat} (P : NDTForm n → Bool) : TreeLNDT n → Bool
  | .axId _ S | .axEM _ S | .axContra _ S | .axFalse S | .axTrue S => S.allForm P
  | .struct t S | .orR t _ _ S => t.allForm P && S.allForm P
  | .cut t₁ t₂ _ S | .decL t₁ t₂ _ _ _ S | .decR t₁ t₂ _ _ _ S | .orL t₁ t₂ _ _ S =>
      t₁.allForm P && t₂.allForm P && S.allForm P

/-- Decidable local validity checker for `TreeLNDT`. -/
def TreeLNDT.isValid {n : Nat} : TreeLNDT n → Bool
  | .axId p S => decide (.atom p ∈ S.ant) && decide (.atom p ∈ S.suc)
  | .axEM p S => decide (.atom p ∈ S.suc) && decide (.atom (negLit p) ∈ S.suc)
  | .axContra p S => decide (.atom p ∈ S.ant) && decide (.atom (negLit p) ∈ S.ant)
  | .axFalse S => decide (.const false ∈ S.ant)
  | .axTrue S => decide (.const true ∈ S.suc)
  | .struct t S =>
      t.isValid && listSubBool t.sequent.ant S.ant && listSubBool t.sequent.suc S.suc
  | .cut t₁ t₂ A S =>
      t₁.isValid && t₂.isValid &&
      listSubBool t₁.sequent.ant S.ant && listSubBool t₁.sequent.suc (A :: S.suc) &&
      listSubBool t₂.sequent.ant (A :: S.ant) && listSubBool t₂.sequent.suc S.suc
  | .decL t₁ t₂ A B p S =>
      t₁.isValid && t₂.isValid && decide (.ite A p B ∈ S.ant) &&
      listSubBool t₁.sequent.ant (A :: S.ant) && listSubBool t₁.sequent.suc (.atom p :: S.suc) &&
      listSubBool t₂.sequent.ant (.atom p :: B :: S.ant) && listSubBool t₂.sequent.suc S.suc
  | .decR t₁ t₂ A B p S =>
      t₁.isValid && t₂.isValid && decide (.ite A p B ∈ S.suc) &&
      listSubBool t₁.sequent.ant S.ant && listSubBool t₁.sequent.suc (A :: .atom p :: S.suc) &&
      listSubBool t₂.sequent.ant (.atom p :: S.ant) && listSubBool t₂.sequent.suc (B :: S.suc)
  | .orL t₁ t₂ A B S =>
      t₁.isValid && t₂.isValid && decide (.or A B ∈ S.ant) &&
      listSubBool t₁.sequent.ant (A :: S.ant) && listSubBool t₁.sequent.suc S.suc &&
      listSubBool t₂.sequent.ant (B :: S.ant) && listSubBool t₂.sequent.suc S.suc
  | .orR t A B S =>
      t.isValid && decide (.or A B ∈ S.suc) &&
      listSubBool t.sequent.ant S.ant && listSubBool t.sequent.suc (A :: B :: S.suc)

/-- Validity helper for `TreeLNDT.struct`. -/
theorem TreeLNDT.isValid_struct {n : Nat} {t : TreeLNDT n} {S : BDKSeq (NDTForm n)}
    (ht : t.isValid = true) (ha : ∀ X ∈ t.sequent.ant, X ∈ S.ant)
    (hs : ∀ Y ∈ t.sequent.suc, Y ∈ S.suc) : (TreeLNDT.struct t S).isValid = true := by
  simp only [TreeLNDT.isValid, ht, Bool.and_eq_true, listSubBool_eq_true_iff]; exact ⟨⟨trivial, ha⟩, hs⟩

/-- Validity helper for `TreeLNDT.cut`. -/
theorem TreeLNDT.isValid_cut {n : Nat} {t₁ t₂ : TreeLNDT n} {A : NDTForm n}
    {S : BDKSeq (NDTForm n)} (h1 : t₁.isValid = true) (h2 : t₂.isValid = true)
    (h1a : ∀ X ∈ t₁.sequent.ant, X ∈ S.ant) (h1s : ∀ Y ∈ t₁.sequent.suc, Y ∈ A :: S.suc)
    (h2a : ∀ X ∈ t₂.sequent.ant, X ∈ A :: S.ant) (h2s : ∀ Y ∈ t₂.sequent.suc, Y ∈ S.suc) :
    (TreeLNDT.cut t₁ t₂ A S).isValid = true := by
  simp only [TreeLNDT.isValid, h1, h2, Bool.and_eq_true, listSubBool_eq_true_iff]
  exact ⟨⟨⟨⟨⟨trivial, trivial⟩, h1a⟩, h1s⟩, h2a⟩, h2s⟩

/-- Validity helper for `TreeLNDT.decL`. -/
theorem TreeLNDT.isValid_decL {n : Nat} {t₁ t₂ : TreeLNDT n} {A B : NDTForm n} {p : Lit n}
    {S : BDKSeq (NDTForm n)} (h1 : t₁.isValid = true) (h2 : t₂.isValid = true)
    (hm : .ite A p B ∈ S.ant)
    (h1a : ∀ X ∈ t₁.sequent.ant, X ∈ A :: S.ant) (h1s : ∀ Y ∈ t₁.sequent.suc, Y ∈ .atom p :: S.suc)
    (h2a : ∀ X ∈ t₂.sequent.ant, X ∈ .atom p :: B :: S.ant)
    (h2s : ∀ Y ∈ t₂.sequent.suc, Y ∈ S.suc) : (TreeLNDT.decL t₁ t₂ A B p S).isValid = true := by
  simp only [TreeLNDT.isValid, h1, h2, Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff]
  exact ⟨⟨⟨⟨⟨⟨trivial, trivial⟩, hm⟩, h1a⟩, h1s⟩, h2a⟩, h2s⟩

/-- Validity helper for `TreeLNDT.decR`. -/
theorem TreeLNDT.isValid_decR {n : Nat} {t₁ t₂ : TreeLNDT n} {A B : NDTForm n} {p : Lit n}
    {S : BDKSeq (NDTForm n)} (h1 : t₁.isValid = true) (h2 : t₂.isValid = true)
    (hm : .ite A p B ∈ S.suc)
    (h1a : ∀ X ∈ t₁.sequent.ant, X ∈ S.ant) (h1s : ∀ Y ∈ t₁.sequent.suc, Y ∈ A :: .atom p :: S.suc)
    (h2a : ∀ X ∈ t₂.sequent.ant, X ∈ .atom p :: S.ant)
    (h2s : ∀ Y ∈ t₂.sequent.suc, Y ∈ B :: S.suc) : (TreeLNDT.decR t₁ t₂ A B p S).isValid = true := by
  simp only [TreeLNDT.isValid, h1, h2, Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff]
  exact ⟨⟨⟨⟨⟨⟨trivial, trivial⟩, hm⟩, h1a⟩, h1s⟩, h2a⟩, h2s⟩

/-- Validity helper for `TreeLNDT.orL`. -/
theorem TreeLNDT.isValid_orL {n : Nat} {t₁ t₂ : TreeLNDT n} {A B : NDTForm n}
    {S : BDKSeq (NDTForm n)} (h1 : t₁.isValid = true) (h2 : t₂.isValid = true)
    (hm : .or A B ∈ S.ant)
    (h1a : ∀ X ∈ t₁.sequent.ant, X ∈ A :: S.ant) (h1s : ∀ Y ∈ t₁.sequent.suc, Y ∈ S.suc)
    (h2a : ∀ X ∈ t₂.sequent.ant, X ∈ B :: S.ant) (h2s : ∀ Y ∈ t₂.sequent.suc, Y ∈ S.suc) :
    (TreeLNDT.orL t₁ t₂ A B S).isValid = true := by
  simp only [TreeLNDT.isValid, h1, h2, Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff]
  exact ⟨⟨⟨⟨⟨⟨trivial, trivial⟩, hm⟩, h1a⟩, h1s⟩, h2a⟩, h2s⟩

/-- Validity helper for `TreeLNDT.orR`. -/
theorem TreeLNDT.isValid_orR {n : Nat} {t : TreeLNDT n} {A B : NDTForm n}
    {S : BDKSeq (NDTForm n)} (ht : t.isValid = true) (hm : .or A B ∈ S.suc)
    (ha : ∀ X ∈ t.sequent.ant, X ∈ S.ant) (hs : ∀ Y ∈ t.sequent.suc, Y ∈ A :: B :: S.suc) :
    (TreeLNDT.orR t A B S).isValid = true := by
  simp only [TreeLNDT.isValid, ht, Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff]
  exact ⟨⟨⟨trivial, hm⟩, ha⟩, hs⟩

/-- Post-order linearization of a `TreeLNDT` into DAG `LNDTStep`s starting at offset `off`. -/
def TreeLNDT.toSteps {n : Nat} (off : Nat) : TreeLNDT n → List (LNDTStep n)
  | .axId p S => [.axId p S] | .axEM p S => [.axEM p S] | .axContra p S => [.axContra p S]
  | .axFalse S => [.axFalse S] | .axTrue S => [.axTrue S]
  | .struct t S => let l := t.toSteps off; l ++ [.struct (off + l.length - 1) S]
  | .orR t A B S => let l := t.toSteps off; l ++ [.orR (off + l.length - 1) A B S]
  | .cut t₁ t₂ A S =>
      let l₁ := t₁.toSteps off; let l₂ := t₂.toSteps (off + l₁.length)
      l₁ ++ l₂ ++ [.cut (off + l₁.length - 1) (off + l₁.length + l₂.length - 1) A S]
  | .decL t₁ t₂ A B p S =>
      let l₁ := t₁.toSteps off; let l₂ := t₂.toSteps (off + l₁.length)
      l₁ ++ l₂ ++ [.decL (off + l₁.length - 1) (off + l₁.length + l₂.length - 1) A B p S]
  | .decR t₁ t₂ A B p S =>
      let l₁ := t₁.toSteps off; let l₂ := t₂.toSteps (off + l₁.length)
      l₁ ++ l₂ ++ [.decR (off + l₁.length - 1) (off + l₁.length + l₂.length - 1) A B p S]
  | .orL t₁ t₂ A B S =>
      let l₁ := t₁.toSteps off; let l₂ := t₂.toSteps (off + l₁.length)
      l₁ ++ l₂ ++ [.orL (off + l₁.length - 1) (off + l₁.length + l₂.length - 1) A B S]

private theorem toSteps_bin_aux {n : Nat} (P : NDTForm n → Bool) (prev : List (BDKSeq (NDTForm n)))
    (l₁ l₂ : List (LNDTStep n)) (s : LNDTStep n) (sz₁ sz₂ : Nat)
    (hv₁ : lndtStepsValid prev l₁ = true)
    (hv₂ : lndtStepsValid (prev ++ l₁.map LNDTStep.sequent) l₂ = true)
    (hvs : s.isValid (prev ++ (l₁ ++ l₂).map LNDTStep.sequent) = true)
    (ha₁ : l₁.all (fun x => x.sequent.allForm P) = true)
    (ha₂ : l₂.all (fun x => x.sequent.allForm P) = true)
    (has : s.sequent.allForm P = true)
    (hs₁ : (l₁.map (fun x => x.sequent.size NDTForm.size)).sum = sz₁)
    (hs₂ : (l₂.map (fun x => x.sequent.size NDTForm.size)).sum = sz₂) :
    lndtStepsValid prev (l₁ ++ l₂ ++ [s]) = true ∧
    (l₁ ++ l₂ ++ [s]).all (fun x => x.sequent.allForm P) = true ∧
    ((l₁ ++ l₂ ++ [s]).map (fun x => x.sequent.size NDTForm.size)).sum =
      sz₁ + sz₂ + s.sequent.size NDTForm.size := by
  refine ⟨?_, ?_, ?_⟩
  · rw [lndtStepsValid_append, lndtStepsValid_append, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨hv₁, hv₂⟩, by simp only [lndtStepsValid, hvs, Bool.and_true]⟩
  · simp [ha₁, ha₂, has]
  · simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, hs₁, hs₂, Nat.add_zero]

/-- Full specification of `TreeLNDT.toSteps`. -/
theorem TreeLNDT.toSteps_spec {n : Nat} (P : NDTForm n → Bool) :
    ∀ (t : TreeLNDT n) (prev : List (BDKSeq (NDTForm n))),
      (∃ hne : t.toSteps prev.length ≠ [],
        ((t.toSteps prev.length).getLast hne).sequent = t.sequent) ∧
      (t.isValid = true → lndtStepsValid prev (t.toSteps prev.length) = true) ∧
      (t.allForm P = true → (t.toSteps prev.length).all (fun s => s.sequent.allForm P) = true) ∧
      ((t.toSteps prev.length).map (fun s => s.sequent.size NDTForm.size)).sum = t.size
  | .axId _ _, _ | .axEM _ _, _ | .axContra _ _, _ | .axFalse _, _ | .axTrue _, _ =>
      ⟨⟨List.cons_ne_nil _ _, rfl⟩,
        fun hv => by simpa [TreeLNDT.toSteps, lndtStepsValid, LNDTStep.isValid, TreeLNDT.isValid] using hv,
        fun ha => by simpa [TreeLNDT.toSteps, TreeLNDT.allForm, LNDTStep.sequent] using ha,
        by simp [TreeLNDT.toSteps, TreeLNDT.size, LNDTStep.sequent]⟩
  | .struct t S, prev => by
      obtain ⟨⟨hne, hlast⟩, hv, ha, hsz⟩ := t.toSteps_spec P prev
      refine ⟨⟨by simp [TreeLNDT.toSteps], by simp [TreeLNDT.toSteps, LNDTStep.sequent, TreeLNDT.sequent]⟩,
        fun hval => by
          simp only [TreeLNDT.isValid, Bool.and_eq_true] at hval
          rw [TreeLNDT.toSteps, lndtStepsValid_append, Bool.and_eq_true]
          have hg := unary_step_get LNDTStep.sequent prev (t.toSteps prev.length) hne hlast
          exact ⟨hv hval.1.1, by simp only [lndtStepsValid, LNDTStep.isValid, hg, hval.1.2, hval.2, Bool.and_true]⟩,
        fun h => by
          simp only [TreeLNDT.allForm, Bool.and_eq_true] at h
          dsimp only [TreeLNDT.toSteps]
          simp only [List.all_append, List.all_cons, List.all_nil, ha h.1, Bool.and_true, Bool.true_and]
          exact h.2,
        by dsimp only [TreeLNDT.toSteps, TreeLNDT.size]
           simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
             List.sum_cons, List.sum_nil, hsz, Nat.add_zero]; rfl⟩
  | .orR t A B S, prev => by
      obtain ⟨⟨hne, hlast⟩, hv, ha, hsz⟩ := t.toSteps_spec P prev
      refine ⟨⟨by simp [TreeLNDT.toSteps], by simp [TreeLNDT.toSteps, LNDTStep.sequent, TreeLNDT.sequent]⟩,
        fun hval => by
          simp only [TreeLNDT.isValid, Bool.and_eq_true] at hval
          rw [TreeLNDT.toSteps, lndtStepsValid_append, Bool.and_eq_true]
          have hg := unary_step_get LNDTStep.sequent prev (t.toSteps prev.length) hne hlast
          exact ⟨hv hval.1.1.1, by simp only [lndtStepsValid, LNDTStep.isValid, hg, hval.1.1.2, hval.1.2, hval.2,
            Bool.and_true]⟩,
        fun h => by
          simp only [TreeLNDT.allForm, Bool.and_eq_true] at h
          dsimp only [TreeLNDT.toSteps]
          simp only [List.all_append, List.all_cons, List.all_nil, ha h.1, Bool.and_true, Bool.true_and]
          exact h.2,
        by dsimp only [TreeLNDT.toSteps, TreeLNDT.size]
           simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
             List.sum_cons, List.sum_nil, hsz, Nat.add_zero]; rfl⟩
  | .cut t₁ t₂ A S, prev => by
      obtain ⟨⟨hne₁, hlast₁⟩, hv₁, ha₁, hsz₁⟩ := t₁.toSteps_spec P prev
      let prev₁ := prev ++ (t₁.toSteps prev.length).map LNDTStep.sequent
      have hlen₁ : prev₁.length = prev.length + (t₁.toSteps prev.length).length := by simp [prev₁]
      obtain ⟨⟨hne₂, hlast₂⟩, hv₂, ha₂, hsz₂⟩ := by
        have h := t₂.toSteps_spec P prev₁; rwa [hlen₁] at h
      obtain ⟨hg₁, hg₂⟩ := binary_step_gets LNDTStep.sequent prev _ _ hne₁ hne₂ hlast₁ hlast₂
      refine ⟨⟨by simp [TreeLNDT.toSteps], by simp [TreeLNDT.toSteps, LNDTStep.sequent, TreeLNDT.sequent]⟩,
        fun hval => by
          simp only [TreeLNDT.isValid, Bool.and_eq_true] at hval
          exact (toSteps_bin_aux (fun _ => true) prev _ _ _ t₁.size t₂.size
            (hv₁ hval.1.1.1.1.1) (hv₂ hval.1.1.1.1.2)
            (by simp only [LNDTStep.isValid, hg₁, hg₂, hval.1.1.1.2, hval.1.1.2, hval.1.2, hval.2, Bool.and_true])
            (by simp [BDKSeq.allForm]) (by simp [BDKSeq.allForm]) (by simp [BDKSeq.allForm]) hsz₁ hsz₂).1,
        fun h => by
          simp only [TreeLNDT.allForm, Bool.and_eq_true] at h
          dsimp only [TreeLNDT.toSteps]
          simp only [List.all_append, List.all_cons, List.all_nil, ha₁ h.1.1, ha₂ h.1.2,
            Bool.and_true, Bool.true_and]
          exact h.2,
        by dsimp only [TreeLNDT.toSteps, TreeLNDT.size]
           simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
             List.sum_cons, List.sum_nil, hsz₁, hsz₂, Nat.add_zero]; rfl⟩
  | .decL t₁ t₂ A B p S, prev => by
      obtain ⟨⟨hne₁, hlast₁⟩, hv₁, ha₁, hsz₁⟩ := t₁.toSteps_spec P prev
      let prev₁ := prev ++ (t₁.toSteps prev.length).map LNDTStep.sequent
      have hlen₁ : prev₁.length = prev.length + (t₁.toSteps prev.length).length := by simp [prev₁]
      obtain ⟨⟨hne₂, hlast₂⟩, hv₂, ha₂, hsz₂⟩ := by
        have h := t₂.toSteps_spec P prev₁; rwa [hlen₁] at h
      obtain ⟨hg₁, hg₂⟩ := binary_step_gets LNDTStep.sequent prev _ _ hne₁ hne₂ hlast₁ hlast₂
      refine ⟨⟨by simp [TreeLNDT.toSteps], by simp [TreeLNDT.toSteps, LNDTStep.sequent, TreeLNDT.sequent]⟩,
        fun hval => by
          simp only [TreeLNDT.isValid, Bool.and_eq_true] at hval
          exact (toSteps_bin_aux (fun _ => true) prev _ _ _ t₁.size t₂.size
            (hv₁ hval.1.1.1.1.1.1) (hv₂ hval.1.1.1.1.1.2)
            (by simp only [LNDTStep.isValid, hg₁, hg₂, hval.1.1.1.1.2, hval.1.1.1.2, hval.1.1.2, hval.1.2, hval.2,
              Bool.and_true])
            (by simp [BDKSeq.allForm]) (by simp [BDKSeq.allForm]) (by simp [BDKSeq.allForm]) hsz₁ hsz₂).1,
        fun h => by
          simp only [TreeLNDT.allForm, Bool.and_eq_true] at h
          dsimp only [TreeLNDT.toSteps]
          simp only [List.all_append, List.all_cons, List.all_nil, ha₁ h.1.1, ha₂ h.1.2,
            Bool.and_true, Bool.true_and]
          exact h.2,
        by dsimp only [TreeLNDT.toSteps, TreeLNDT.size]
           simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
             List.sum_cons, List.sum_nil, hsz₁, hsz₂, Nat.add_zero]; rfl⟩
  | .decR t₁ t₂ A B p S, prev => by
      obtain ⟨⟨hne₁, hlast₁⟩, hv₁, ha₁, hsz₁⟩ := t₁.toSteps_spec P prev
      let prev₁ := prev ++ (t₁.toSteps prev.length).map LNDTStep.sequent
      have hlen₁ : prev₁.length = prev.length + (t₁.toSteps prev.length).length := by simp [prev₁]
      obtain ⟨⟨hne₂, hlast₂⟩, hv₂, ha₂, hsz₂⟩ := by
        have h := t₂.toSteps_spec P prev₁; rwa [hlen₁] at h
      obtain ⟨hg₁, hg₂⟩ := binary_step_gets LNDTStep.sequent prev _ _ hne₁ hne₂ hlast₁ hlast₂
      refine ⟨⟨by simp [TreeLNDT.toSteps], by simp [TreeLNDT.toSteps, LNDTStep.sequent, TreeLNDT.sequent]⟩,
        fun hval => by
          simp only [TreeLNDT.isValid, Bool.and_eq_true] at hval
          exact (toSteps_bin_aux (fun _ => true) prev _ _ _ t₁.size t₂.size
            (hv₁ hval.1.1.1.1.1.1) (hv₂ hval.1.1.1.1.1.2)
            (by simp only [LNDTStep.isValid, hg₁, hg₂, hval.1.1.1.1.2, hval.1.1.1.2, hval.1.1.2, hval.1.2, hval.2,
              Bool.and_true])
            (by simp [BDKSeq.allForm]) (by simp [BDKSeq.allForm]) (by simp [BDKSeq.allForm]) hsz₁ hsz₂).1,
        fun h => by
          simp only [TreeLNDT.allForm, Bool.and_eq_true] at h
          dsimp only [TreeLNDT.toSteps]
          simp only [List.all_append, List.all_cons, List.all_nil, ha₁ h.1.1, ha₂ h.1.2,
            Bool.and_true, Bool.true_and]
          exact h.2,
        by dsimp only [TreeLNDT.toSteps, TreeLNDT.size]
           simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
             List.sum_cons, List.sum_nil, hsz₁, hsz₂, Nat.add_zero]; rfl⟩
  | .orL t₁ t₂ A B S, prev => by
      obtain ⟨⟨hne₁, hlast₁⟩, hv₁, ha₁, hsz₁⟩ := t₁.toSteps_spec P prev
      let prev₁ := prev ++ (t₁.toSteps prev.length).map LNDTStep.sequent
      have hlen₁ : prev₁.length = prev.length + (t₁.toSteps prev.length).length := by simp [prev₁]
      obtain ⟨⟨hne₂, hlast₂⟩, hv₂, ha₂, hsz₂⟩ := by
        have h := t₂.toSteps_spec P prev₁; rwa [hlen₁] at h
      obtain ⟨hg₁, hg₂⟩ := binary_step_gets LNDTStep.sequent prev _ _ hne₁ hne₂ hlast₁ hlast₂
      refine ⟨⟨by simp [TreeLNDT.toSteps], by simp [TreeLNDT.toSteps, LNDTStep.sequent, TreeLNDT.sequent]⟩,
        fun hval => by
          simp only [TreeLNDT.isValid, Bool.and_eq_true] at hval
          exact (toSteps_bin_aux (fun _ => true) prev _ _ _ t₁.size t₂.size
            (hv₁ hval.1.1.1.1.1.1) (hv₂ hval.1.1.1.1.1.2)
            (by simp only [LNDTStep.isValid, hg₁, hg₂, hval.1.1.1.1.2, hval.1.1.1.2, hval.1.1.2, hval.1.2, hval.2,
              Bool.and_true])
            (by simp [BDKSeq.allForm]) (by simp [BDKSeq.allForm]) (by simp [BDKSeq.allForm]) hsz₁ hsz₂).1,
        fun h => by
          simp only [TreeLNDT.allForm, Bool.and_eq_true] at h
          dsimp only [TreeLNDT.toSteps]
          simp only [List.all_append, List.all_cons, List.all_nil, ha₁ h.1.1, ha₂ h.1.2,
            Bool.and_true, Bool.true_and]
          exact h.2,
        by dsimp only [TreeLNDT.toSteps, TreeLNDT.size]
           simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
             List.sum_cons, List.sum_nil, hsz₁, hsz₂, Nat.add_zero]; rfl⟩

/-- Convert any valid `TreeLNDT` into a DAG `LNDTProof` of identical size. -/
def TreeLNDT.toDAG {n : Nat} (t : TreeLNDT n) (hv : t.isValid = true) : LNDTProof t.sequent :=
  let h := t.toSteps_spec (fun _ => true) []
  { steps := t.toSteps 0, valid := h.2.1 hv, nonempty := h.1.1, last_eq := h.1.2 }

/-- Unconditional soundness of `TreeLNDT`. -/
theorem TreeLNDT.sound {n : Nat} {t : TreeLNDT n} (hv : t.isValid = true) :
    t.sequent.Valid NDTForm.eval :=
  lndt_sound (t.toDAG hv)

/-- Append-only valid DAG `LNDT` proof buffer preserving formula class `P`. -/
structure LNDTBuf (n : Nat) (P : NDTForm n → Bool) where
  steps : List (LNDTStep n)
  valid : lndtStepsValid [] steps = true
  allP : steps.all (fun s => s.sequent.allForm P) = true

/-- Derived sequent at line `i` in an `LNDTBuf`. -/
def LNDTBuf.seqAt {n : Nat} {P : NDTForm n → Bool} (b : LNDTBuf n P) (i : Nat) :
    Option (BDKSeq (NDTForm n)) := getElem? (b.steps.map LNDTStep.sequent) i

/-- Total symbol size of an `LNDTBuf`. -/
def LNDTBuf.size {n : Nat} {P : NDTForm n → Bool} (b : LNDTBuf n P) : Nat :=
  (b.steps.map (fun s => s.sequent.size NDTForm.size)).sum

/-- Append one valid `LNDTStep` preserving `P` to an `LNDTBuf`. -/
def LNDTBuf.push {n : Nat} {P : NDTForm n → Bool} (b : LNDTBuf n P) (s : LNDTStep n)
    (hs : s.isValid (b.steps.map LNDTStep.sequent) = true) (hp : s.sequent.allForm P = true) :
    LNDTBuf n P :=
  { steps := b.steps ++ [s]
    valid := by rw [lndtStepsValid_append]; simp [b.valid, lndtStepsValid, hs]
    allP := by simp [b.allP, hp] }

/-- Previously derived lines persist across `LNDTBuf.push`. -/
theorem LNDTBuf.push_old {n : Nat} {P : NDTForm n → Bool} (b : LNDTBuf n P) (s) (hs) (hp)
    {i : Nat} {S} (hi : b.seqAt i = some S) : (b.push s hs hp).seqAt i = some S := by
  dsimp only [LNDTBuf.seqAt, LNDTBuf.push]; rw [List.map_append]; exact getElem?_append_left_some hi

/-- The newly pushed line sits at index `b.steps.length`. -/
theorem LNDTBuf.push_new {n : Nat} {P : NDTForm n → Bool} (b : LNDTBuf n P) (s) (hs) (hp) :
    (b.push s hs hp).seqAt b.steps.length = some s.sequent := by
  dsimp only [LNDTBuf.seqAt, LNDTBuf.push]; rw [List.map_append]
  have hlen : (b.steps.map LNDTStep.sequent).length = b.steps.length := List.length_map _
  rw [← hlen, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl

/-- Symbol size update for `LNDTBuf.push`. -/
theorem LNDTBuf.push_size {n : Nat} {P : NDTForm n → Bool} (b : LNDTBuf n P) (s) (hs) (hp) :
    (b.push s hs hp).size = b.size + s.sequent.size NDTForm.size := by simp [LNDTBuf.size, LNDTBuf.push]

/-- Append a valid `TreeLNDT` derivation preserving `P` to an `LNDTBuf`. -/
def LNDTBuf.pushTree {n : Nat} {P : NDTForm n → Bool} (b : LNDTBuf n P) (t : TreeLNDT n)
    (ht : t.isValid = true) (hp : t.allForm P = true) : LNDTBuf n P :=
  let h := t.toSteps_spec P (b.steps.map LNDTStep.sequent)
  { steps := b.steps ++ t.toSteps b.steps.length
    valid := by rw [lndtStepsValid_append, Bool.and_eq_true]; exact ⟨b.valid, by simpa [List.length_map] using h.2.1 ht⟩
    allP := by
      simp only [List.all_append, Bool.and_eq_true]; exact ⟨b.allP, by simpa [List.length_map] using h.2.2.1 hp⟩ }

/-- Previously derived lines persist across `LNDTBuf.pushTree`. -/
theorem LNDTBuf.pushTree_old {n : Nat} {P : NDTForm n → Bool} (b : LNDTBuf n P) (t) (ht) (hp)
    {i : Nat} {S} (hi : b.seqAt i = some S) : (b.pushTree t ht hp).seqAt i = some S := by
  dsimp only [LNDTBuf.seqAt, LNDTBuf.pushTree]; rw [List.map_append]; exact getElem?_append_left_some hi

/-- The root of `t` sits at index `(b.pushTree t ht hp).steps.length - 1`. -/
theorem LNDTBuf.pushTree_new {n : Nat} {P : NDTForm n → Bool} (b : LNDTBuf n P) (t) (ht) (hp) :
    (b.pushTree t ht hp).seqAt ((b.pushTree t ht hp).steps.length - 1) = some t.sequent := by
  obtain ⟨⟨hne, hlast⟩, _, _, _⟩ := t.toSteps_spec P (b.steps.map LNDTStep.sequent)
  have hget := unary_step_get LNDTStep.sequent (b.steps.map LNDTStep.sequent)
    (t.toSteps (b.steps.map LNDTStep.sequent).length) hne hlast
  simpa [LNDTBuf.seqAt, LNDTBuf.pushTree, List.length_append, List.map_append] using hget

/-- Symbol size update for `LNDTBuf.pushTree`. -/
theorem LNDTBuf.pushTree_size {n : Nat} {P : NDTForm n → Bool} (b : LNDTBuf n P) (t) (ht) (hp) :
    (b.pushTree t ht hp).size = b.size + t.size := by
  obtain ⟨_, _, _, hsz⟩ := t.toSteps_spec P (b.steps.map LNDTStep.sequent)
  simp only [LNDTBuf.size, LNDTBuf.pushTree, List.map_append, List.sum_append]
  rw [List.length_map] at hsz; rw [hsz]

/-- Lift a `DTForm` sequent into an `NDTForm` sequent via `DTForm.toNDT`. -/
def dtSeqToNDT {n : Nat} (S : BDKSeq (DTForm n)) : BDKSeq (NDTForm n) :=
  ⟨S.ant.map DTForm.toNDT, S.suc.map DTForm.toNDT⟩

/-- `dtSeqToNDT` preserves sequent symbol size identically. -/
theorem dtSeqToNDT_size {n : Nat} (S : BDKSeq (DTForm n)) :
    (dtSeqToNDT S).size NDTForm.size = S.size DTForm.size := by
  have hmap : ∀ xs : List (DTForm n), (xs.map DTForm.toNDT).map NDTForm.size = xs.map DTForm.size :=
    fun xs => by induction xs with | nil => rfl | cons x xs ih => simp [DTForm.size_toNDT, ih]
  simp only [dtSeqToNDT, BDKSeq.size, hmap]

/-- Every formula in `dtSeqToNDT S` is in normal form (`isNormalForm = true`). -/
theorem dtSeqToNDT_isNormalForm {n : Nat} (S : BDKSeq (DTForm n)) :
    (dtSeqToNDT S).allForm NDTForm.isNormalForm = true := by
  have hall : ∀ xs : List (DTForm n), (xs.map DTForm.toNDT).all NDTForm.isNormalForm = true := by
    intro xs; simp only [List.all_map, List.all_eq_true, Function.comp_def]
    intro D _; exact NDTForm.isNormalForm_of_isDT _ (DTForm.toNDT_isDT D)
  simp [dtSeqToNDT, BDKSeq.allForm, hall]

/-- Canonical embedding of a `TreeLDT` derivation into `TreeLNDT`. -/
def _root_.PNP.BDK20DecisionTreeSequentCore.TreeLDT.toTreeLNDT {n : Nat} : TreeLDT n → TreeLNDT n
  | .axId p S => .axId p (dtSeqToNDT S) | .axEM p S => .axEM p (dtSeqToNDT S)
  | .axContra p S => .axContra p (dtSeqToNDT S) | .axFalse S => .axFalse (dtSeqToNDT S)
  | .axTrue S => .axTrue (dtSeqToNDT S) | .struct t S => .struct t.toTreeLNDT (dtSeqToNDT S)
  | .cut t₁ t₂ A S => .cut t₁.toTreeLNDT t₂.toTreeLNDT A.toNDT (dtSeqToNDT S)
  | .decL t₁ t₂ A B p S => .decL t₁.toTreeLNDT t₂.toTreeLNDT A.toNDT B.toNDT p (dtSeqToNDT S)
  | .decR t₁ t₂ A B p S => .decR t₁.toTreeLNDT t₂.toTreeLNDT A.toNDT B.toNDT p (dtSeqToNDT S)

/-- Specification of `TreeLDT.toTreeLNDT`: sequent, validity, cut-freeness, normal form, size. -/
theorem _root_.PNP.BDK20DecisionTreeSequentCore.TreeLDT.toTreeLNDT_spec {n : Nat} :
    ∀ t : TreeLDT n,
      t.toTreeLNDT.sequent = dtSeqToNDT t.sequent ∧
      (t.isValid = true → t.toTreeLNDT.isValid = true) ∧
      t.toTreeLNDT.cutFree = t.cutFree ∧
      t.toTreeLNDT.allForm NDTForm.isNormalForm = true ∧
      t.toTreeLNDT.size = t.size
  | .axId p S => ⟨rfl, fun h => by
      simp only [TreeLDT.isValid, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [TreeLDT.toTreeLNDT, TreeLNDT.isValid, dtSeqToNDT, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨List.mem_map_of_mem (f := DTForm.toNDT) h.1, List.mem_map_of_mem (f := DTForm.toNDT) h.2⟩,
      rfl, dtSeqToNDT_isNormalForm S, dtSeqToNDT_size S⟩
  | .axEM p S => ⟨rfl, fun h => by
      simp only [TreeLDT.isValid, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [TreeLDT.toTreeLNDT, TreeLNDT.isValid, dtSeqToNDT, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨List.mem_map_of_mem (f := DTForm.toNDT) h.1, List.mem_map_of_mem (f := DTForm.toNDT) h.2⟩,
      rfl, dtSeqToNDT_isNormalForm S, dtSeqToNDT_size S⟩
  | .axContra p S => ⟨rfl, fun h => by
      simp only [TreeLDT.isValid, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [TreeLDT.toTreeLNDT, TreeLNDT.isValid, dtSeqToNDT, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨List.mem_map_of_mem (f := DTForm.toNDT) h.1, List.mem_map_of_mem (f := DTForm.toNDT) h.2⟩,
      rfl, dtSeqToNDT_isNormalForm S, dtSeqToNDT_size S⟩
  | .axFalse S => ⟨rfl, fun h => by
      simp only [TreeLDT.isValid, decide_eq_true_eq] at h
      simp only [TreeLDT.toTreeLNDT, TreeLNDT.isValid, dtSeqToNDT, decide_eq_true_eq]
      exact List.mem_map_of_mem (f := DTForm.toNDT) h, rfl, dtSeqToNDT_isNormalForm S, dtSeqToNDT_size S⟩
  | .axTrue S => ⟨rfl, fun h => by
      simp only [TreeLDT.isValid, decide_eq_true_eq] at h
      simp only [TreeLDT.toTreeLNDT, TreeLNDT.isValid, dtSeqToNDT, decide_eq_true_eq]
      exact List.mem_map_of_mem (f := DTForm.toNDT) h, rfl, dtSeqToNDT_isNormalForm S, dtSeqToNDT_size S⟩
  | .struct t S => by
      obtain ⟨hseq, hv, hcf, hnf, hsz⟩ := t.toTreeLNDT_spec
      refine ⟨rfl, fun h => ?_, hcf, by simp [TreeLDT.toTreeLNDT, TreeLNDT.allForm, hnf, dtSeqToNDT_isNormalForm],
        by simp [TreeLDT.toTreeLNDT, TreeLNDT.size, TreeLDT.size, hsz, dtSeqToNDT_size]⟩
      simp only [TreeLDT.isValid, Bool.and_eq_true] at h
      simp only [TreeLDT.toTreeLNDT, TreeLNDT.isValid, hseq, dtSeqToNDT, Bool.and_eq_true]
      exact ⟨⟨hv h.1.1, listSubBool_map DTForm.toNDT h.1.2⟩, listSubBool_map DTForm.toNDT h.2⟩
  | .cut t₁ t₂ A S => by
      obtain ⟨hseq₁, hv₁, _, hnf₁, hsz₁⟩ := t₁.toTreeLNDT_spec
      obtain ⟨hseq₂, hv₂, _, hnf₂, hsz₂⟩ := t₂.toTreeLNDT_spec
      refine ⟨rfl, fun h => ?_, rfl, by simp [TreeLDT.toTreeLNDT, TreeLNDT.allForm, hnf₁, hnf₂,
        dtSeqToNDT_isNormalForm],
        by simp [TreeLDT.toTreeLNDT, TreeLNDT.size, TreeLDT.size, hsz₁, hsz₂, dtSeqToNDT_size]⟩
      simp only [TreeLDT.isValid, Bool.and_eq_true] at h
      simp only [TreeLDT.toTreeLNDT, TreeLNDT.isValid, hseq₁, hseq₂, dtSeqToNDT, Bool.and_eq_true]
      exact ⟨⟨⟨⟨⟨hv₁ h.1.1.1.1.1, hv₂ h.1.1.1.1.2⟩, listSubBool_map DTForm.toNDT h.1.1.1.2⟩,
        by simpa only [List.map_cons] using listSubBool_map DTForm.toNDT h.1.1.2⟩,
        by simpa only [List.map_cons] using listSubBool_map DTForm.toNDT h.1.2⟩, listSubBool_map DTForm.toNDT h.2⟩
  | .decL t₁ t₂ A B p S => by
      obtain ⟨hseq₁, hv₁, hcf₁, hnf₁, hsz₁⟩ := t₁.toTreeLNDT_spec
      obtain ⟨hseq₂, hv₂, hcf₂, hnf₂, hsz₂⟩ := t₂.toTreeLNDT_spec
      refine ⟨rfl, fun h => ?_, by simp [TreeLDT.toTreeLNDT, TreeLNDT.cutFree, TreeLDT.cutFree, hcf₁, hcf₂],
        by simp [TreeLDT.toTreeLNDT, TreeLNDT.allForm, hnf₁, hnf₂, dtSeqToNDT_isNormalForm],
        by simp [TreeLDT.toTreeLNDT, TreeLNDT.size, TreeLDT.size, hsz₁, hsz₂, dtSeqToNDT_size]⟩
      simp only [TreeLDT.isValid, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [TreeLDT.toTreeLNDT, TreeLNDT.isValid, hseq₁, hseq₂, dtSeqToNDT, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨⟨⟨hv₁ h.1.1.1.1.1.1, hv₂ h.1.1.1.1.1.2⟩,
        by simpa only [DTForm.toNDT] using List.mem_map_of_mem (f := DTForm.toNDT) h.1.1.1.1.2⟩,
        by simpa only [List.map_cons] using listSubBool_map DTForm.toNDT h.1.1.1.2⟩,
        by simpa only [List.map_cons, DTForm.toNDT] using listSubBool_map DTForm.toNDT h.1.1.2⟩,
        by simpa only [List.map_cons, DTForm.toNDT] using listSubBool_map DTForm.toNDT h.1.2⟩,
        listSubBool_map DTForm.toNDT h.2⟩
  | .decR t₁ t₂ A B p S => by
      obtain ⟨hseq₁, hv₁, hcf₁, hnf₁, hsz₁⟩ := t₁.toTreeLNDT_spec
      obtain ⟨hseq₂, hv₂, hcf₂, hnf₂, hsz₂⟩ := t₂.toTreeLNDT_spec
      refine ⟨rfl, fun h => ?_, by simp [TreeLDT.toTreeLNDT, TreeLNDT.cutFree, TreeLDT.cutFree, hcf₁, hcf₂],
        by simp [TreeLDT.toTreeLNDT, TreeLNDT.allForm, hnf₁, hnf₂, dtSeqToNDT_isNormalForm],
        by simp [TreeLDT.toTreeLNDT, TreeLNDT.size, TreeLDT.size, hsz₁, hsz₂, dtSeqToNDT_size]⟩
      simp only [TreeLDT.isValid, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [TreeLDT.toTreeLNDT, TreeLNDT.isValid, hseq₁, hseq₂, dtSeqToNDT, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨⟨⟨hv₁ h.1.1.1.1.1.1, hv₂ h.1.1.1.1.1.2⟩,
        by simpa only [DTForm.toNDT] using List.mem_map_of_mem (f := DTForm.toNDT) h.1.1.1.1.2⟩,
        listSubBool_map DTForm.toNDT h.1.1.1.2⟩,
        by simpa only [List.map_cons, DTForm.toNDT] using listSubBool_map DTForm.toNDT h.1.1.2⟩,
        by simpa only [List.map_cons, DTForm.toNDT] using listSubBool_map DTForm.toNDT h.1.2⟩,
        by simpa only [List.map_cons] using listSubBool_map DTForm.toNDT h.2⟩

/-! ## Section 2: Normal Form `LNDT_NF` — Proposition 4.5 & Theorem 4.6 -/

/-- Bounds on `ndtDTms`: `(ndtDTms A).length ≤ A.size` and every disjunct has size `≤ 3 * A.size`. -/
theorem ndtDTms_bounds {n : Nat} :
    ∀ A : NDTForm n, (ndtDTms A).length ≤ A.size ∧ ∀ D ∈ ndtDTms A, D.size ≤ 3 * A.size
  | .const false => ⟨by simp [ndtDTms, NDTForm.size], fun _ h => nomatch h⟩
  | .const true => ⟨by simp [ndtDTms, NDTForm.size],
      fun D h => by obtain rfl := List.mem_singleton.mp h; simp [DTForm.size, NDTForm.size]⟩
  | .atom _ => ⟨by simp [ndtDTms, NDTForm.size],
      fun D h => by obtain rfl := List.mem_singleton.mp h; simp [DTForm.size, NDTForm.size]⟩
  | .ite A _ B => by
      obtain ⟨hlA, hsA⟩ := ndtDTms_bounds A; obtain ⟨hlB, hsB⟩ := ndtDTms_bounds B
      refine ⟨by simp only [ndtDTms, List.length_append, List.length_map, NDTForm.size]; omega, fun D hD => ?_⟩
      rcases List.mem_append.mp hD with h1 | h2
      · obtain ⟨E, hE, rfl⟩ := List.mem_map.mp h1; have := hsA E hE; simp only [DTForm.size, NDTForm.size]; omega
      · obtain ⟨E, hE, rfl⟩ := List.mem_map.mp h2; have := hsB E hE; simp only [DTForm.size, NDTForm.size]; omega
  | .or A B => by
      obtain ⟨hlA, hsA⟩ := ndtDTms_bounds A; obtain ⟨hlB, hsB⟩ := ndtDTms_bounds B
      refine ⟨by simp only [ndtDTms, List.length_append, NDTForm.size]; omega, fun D hD => ?_⟩
      rcases List.mem_append.mp hD with h1 | h2
      · have := hsA D h1; simp only [NDTForm.size]; omega
      · have := hsB D h2; simp only [NDTForm.size]; omega

private theorem ndtDTms_toNDT_sum_le {n : Nat} (A : NDTForm n) :
    (((ndtDTms A).map DTForm.toNDT).map NDTForm.size).sum ≤ 3 * A.size ^ 2 := by
  obtain ⟨hl, hs⟩ := ndtDTms_bounds A
  have hmap : ((ndtDTms A).map DTForm.toNDT).map NDTForm.size = (ndtDTms A).map DTForm.size := by
    induction ndtDTms A with | nil => rfl | cons x xs ih => simp [DTForm.size_toNDT, ih]
  rw [hmap]
  calc ((ndtDTms A).map DTForm.size).sum ≤ (ndtDTms A).length * (3 * A.size) := sum_le_len_mul _ _ _ hs
    _ ≤ A.size * (3 * A.size) := Nat.mul_le_mul_right _ hl
    _ = 3 * A.size ^ 2 := by ring

/-- Size bound on `ndtOrList`. -/
theorem ndtOrList_size_le {n : Nat} :
    ∀ xs : List (NDTForm n), (ndtOrList xs).size ≤ (xs.map NDTForm.size).sum + xs.length + 1
  | [] => by simp [ndtOrList, NDTForm.size]
  | [_] => by simp [ndtOrList]; omega
  | _ :: y :: xs => by
      have ih := ndtOrList_size_le (y :: xs)
      simp only [ndtOrList, NDTForm.size, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega

/-- Quadratic size bound on `ndtNF`: `(ndtNF A).size ≤ 5 * A.size ^ 2`. -/
theorem ndtNF_size_le {n : Nat} : ∀ A : NDTForm n, (ndtNF A).size ≤ 5 * A.size ^ 2 := by
  have hbase : ∀ A : NDTForm n, (ndtOrList ((ndtDTms A).map DTForm.toNDT)).size ≤ 5 * A.size ^ 2 := by
    intro A; have h1 := ndtOrList_size_le ((ndtDTms A).map DTForm.toNDT)
    have h2 := ndtDTms_toNDT_sum_le A; have hl := (ndtDTms_bounds A).1; have hp := A.size_pos
    simp only [List.length_map] at h1; nlinarith
  intro A; induction A with
  | const _ | atom _ | ite _ _ _ => exact hbase _
  | or A B ihA ihB =>
      simp only [ndtNF, NDTForm.size]; have := A.size_pos; have := B.size_pos; nlinarith

/-- Normal-form predicate on `ndtOrList` of normal-form formulas. -/
theorem ndtOrList_isNormalForm {n : Nat} :
    ∀ xs : List (NDTForm n), (∀ X ∈ xs, X.isNormalForm = true) → (ndtOrList xs).isNormalForm = true
  | [], _ => rfl
  | [x], h => h x List.mem_cons_self
  | x :: y :: xs, h => by
      simp only [ndtOrList, NDTForm.isNormalForm, Bool.and_eq_true]
      exact ⟨h x List.mem_cons_self, ndtOrList_isNormalForm (y :: xs) (fun z hz => h z (List.mem_cons_of_mem _ hz))⟩

/-- Lift a `TreeLNDT` derivation of `Γ ⟹ X :: Δ` to `Γ ⟹ ndtOrList xs :: Δ` for `X ∈ xs`. -/
theorem treeLNDT_orList_right_lift {n : Nat} :
    ∀ (xs : List (NDTForm n)) (X : NDTForm n) (Γ Δ : List (NDTForm n)) (t : TreeLNDT n),
      X ∈ xs → t.isValid = true → t.allForm NDTForm.isNormalForm = true →
      (∀ Y ∈ xs, Y.isNormalForm = true) → Γ.all NDTForm.isNormalForm = true →
      Δ.all NDTForm.isNormalForm = true → t.sequent = ⟨Γ, X :: Δ⟩ →
      ∃ u : TreeLNDT n, u.isValid = true ∧ u.cutFree = t.cutFree ∧
        u.allForm NDTForm.isNormalForm = true ∧ u.sequent = ⟨Γ, ndtOrList xs :: Δ⟩ ∧
        u.size ≤ t.size + xs.length * ((xs.map NDTForm.size).sum + xs.length +
          (Γ.map NDTForm.size).sum + (Δ.map NDTForm.size).sum + 2) := by
  intro xs; induction xs with
  | nil => intro _ _ _ _ h; cases h
  | cons a rest ih =>
      intro X Γ Δ t hmem hvt hat hxs hΓ hΔ hseq
      cases rest with
      | nil =>
          obtain rfl := List.mem_singleton.mp hmem
          exact ⟨t, hvt, rfl, hat, by simpa [ndtOrList] using hseq, Nat.le_add_right _ _⟩
      | cons b rest' =>
          have ha_nf := hxs a List.mem_cons_self
          have hrest_nf : ∀ Y ∈ b :: rest', Y.isNormalForm = true := fun Y hY => hxs Y (List.mem_cons_of_mem _ hY)
          have hrest_or := ndtOrList_isNormalForm (b :: rest') hrest_nf
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · refine ⟨.orR t X (ndtOrList (b :: rest')) ⟨Γ, .or X (ndtOrList (b :: rest')) :: Δ⟩,
              TreeLNDT.isValid_orR hvt List.mem_cons_self (by rw [hseq]; lndt_sub) (by rw [hseq]; lndt_sub),
              rfl, by simp [TreeLNDT.allForm, hat, BDKSeq.allForm, hΓ, hΔ, NDTForm.isNormalForm, ha_nf, hrest_or],
              rfl, ?_⟩
            have hsz := ndtOrList_size_le (b :: rest')
            simp only [TreeLNDT.size, BDKSeq.size, NDTForm.size, List.map_cons, List.sum_cons,
              List.length_cons] at hsz ⊢
            have hmul := Nat.le_mul_of_pos_left
              (X.size + (b.size + (rest'.map NDTForm.size).sum) + (rest'.length + 1 + 1) +
                (Γ.map NDTForm.size).sum + (Δ.map NDTForm.size).sum + 2)
              (by omega : 0 < rest'.length + 1 + 1)
            omega
          · obtain ⟨u₀, hvu₀, hcfu₀, hau₀, hsequ₀, hszu₀⟩ := ih X Γ Δ t hmem' hvt hat hrest_nf hΓ hΔ hseq
            refine ⟨.orR u₀ a (ndtOrList (b :: rest')) ⟨Γ, .or a (ndtOrList (b :: rest')) :: Δ⟩,
              TreeLNDT.isValid_orR hvu₀ List.mem_cons_self (by rw [hsequ₀]; lndt_sub) (by rw [hsequ₀]; lndt_sub),
              hcfu₀, by simp [TreeLNDT.allForm, hau₀, BDKSeq.allForm, hΓ, hΔ, NDTForm.isNormalForm, ha_nf, hrest_or],
              rfl, ?_⟩
            have hsz := ndtOrList_size_le (b :: rest')
            set S₁ :=
              ((b :: rest').map NDTForm.size).sum + (b :: rest').length + (Γ.map NDTForm.size).sum
              + (Δ.map NDTForm.size).sum + 2
            set S₂ :=
              ((a :: b :: rest').map NDTForm.size).sum + (a :: b :: rest').length + (Γ.map NDTForm.size).sum
              + (Δ.map NDTForm.size).sum + 2
            have hmul : (b :: rest').length * S₁ ≤ (b :: rest').length * S₂ :=
              Nat.mul_le_mul_left _ (by simp only [S₁, S₂, List.map_cons, List.sum_cons, List.length_cons]; omega)
            have hcur : (BDKSeq.mk Γ (.or a (ndtOrList (b :: rest')) :: Δ)).size NDTForm.size ≤ S₂ := by
              simp only [BDKSeq.size, List.map_cons, List.sum_cons, NDTForm.size, S₂, List.length_cons] at hsz ⊢; omega
            have hadd : (a :: b :: rest').length * S₂ = (b :: rest').length * S₂ + S₂ := by
              simp only [List.length_cons]; ring
            change u₀.size + (BDKSeq.mk Γ (.or a (ndtOrList (b :: rest')) :: Δ)).size NDTForm.size ≤
              t.size + (a :: b :: rest').length * S₂; omega

/-- Cut-free `Tree-LNDT_NF` elimination of `ndtOrList xs` on the left (Buss–Das–Knop Claim 4.8). -/
theorem treeLNDT_orList_elim {n : Nat} (B : Nat) :
    ∀ (xs Γ Δ : List (NDTForm n)),
      (∀ X ∈ xs, X.isNormalForm = true) → Γ.all NDTForm.isNormalForm = true →
      Δ.all NDTForm.isNormalForm = true →
      (∀ X ∈ xs, ∃ t : TreeLNDT n, t.isValid = true ∧ t.cutFree = true ∧
        t.allForm NDTForm.isNormalForm = true ∧ t.sequent = ⟨X :: Γ, Δ⟩ ∧ t.size ≤ B) →
      ∃ u : TreeLNDT n, u.isValid = true ∧ u.cutFree = true ∧
        u.allForm NDTForm.isNormalForm = true ∧ u.sequent = ⟨ndtOrList xs :: Γ, Δ⟩ ∧
        u.size ≤ xs.length * (B + (xs.map NDTForm.size).sum + xs.length +
          (Γ.map NDTForm.size).sum + (Δ.map NDTForm.size).sum + 2) +
          (Γ.map NDTForm.size).sum + (Δ.map NDTForm.size).sum + 2 := by
  intro xs; induction xs with
  | nil =>
      intro Γ Δ _ hΓ hΔ _
      exact ⟨.axFalse ⟨.const false :: Γ, Δ⟩, by simp [TreeLNDT.isValid], rfl,
        by simp [TreeLNDT.allForm, BDKSeq.allForm, NDTForm.isNormalForm, NDTForm.isDT, hΓ, hΔ],
        rfl, by simp [TreeLNDT.size, BDKSeq.size, NDTForm.size]; omega⟩
  | cons a rest ih =>
      intro Γ Δ hxs hΓ hΔ hbr
      cases rest with
      | nil =>
          obtain ⟨t, hvt, hcft, hat, hseqt, hszt⟩ := hbr a List.mem_cons_self
          exact ⟨t, hvt, hcft, hat, by simpa [ndtOrList] using hseqt,
            by simp only [List.length_singleton, Nat.one_mul]; omega⟩
      | cons b rest' =>
          have ha_nf := hxs a List.mem_cons_self
          have hrest_nf : ∀ Y ∈ b :: rest', Y.isNormalForm = true := fun Y hY => hxs Y (List.mem_cons_of_mem _ hY)
          have hrest_or := ndtOrList_isNormalForm (b :: rest') hrest_nf
          obtain ⟨t₁, hvt₁, hcft₁, hat₁, hseqt₁, hszt₁⟩ := hbr a List.mem_cons_self
          obtain ⟨t₂, hvt₂, hcft₂, hat₂, hseqt₂, hszt₂⟩ :=
            ih Γ Δ hrest_nf hΓ hΔ (fun Y hY => hbr Y (List.mem_cons_of_mem _ hY))
          refine ⟨.orL t₁ t₂ a (ndtOrList (b :: rest')) ⟨.or a (ndtOrList (b :: rest')) :: Γ, Δ⟩,
            TreeLNDT.isValid_orL hvt₁ hvt₂ List.mem_cons_self (by rw [hseqt₁]; lndt_sub)
              (by rw [hseqt₁]; lndt_sub) (by rw [hseqt₂]; lndt_sub) (by rw [hseqt₂]; lndt_sub),
            by simp [TreeLNDT.cutFree, hcft₁, hcft₂],
            by simp [TreeLNDT.allForm, hat₁, hat₂, BDKSeq.allForm, hΓ, hΔ, NDTForm.isNormalForm, ha_nf, hrest_or],
            rfl, ?_⟩
          have hsz := ndtOrList_size_le (b :: rest')
          set G := (Γ.map NDTForm.size).sum + (Δ.map NDTForm.size).sum
          set S₁ := B + ((b :: rest').map NDTForm.size).sum + (b :: rest').length + G + 2
          set S₂ := B + ((a :: b :: rest').map NDTForm.size).sum + (a :: b :: rest').length + G + 2
          have hmul : (b :: rest').length * S₁ ≤ (b :: rest').length * S₂ :=
            Nat.mul_le_mul_left _ (by simp only [S₁, S₂, List.map_cons, List.sum_cons, List.length_cons]; omega)
          have hcur : t₁.size + (BDKSeq.mk (.or a (ndtOrList (b :: rest')) :: Γ) Δ).size NDTForm.size ≤ S₂ := by
            simp only [BDKSeq.size, List.map_cons, List.sum_cons, NDTForm.size, S₂, G, List.length_cons] at hsz ⊢; omega
          have hadd : (a :: b :: rest').length * S₂ = (b :: rest').length * S₂ + S₂ := by
            simp only [List.length_cons]; ring
          have h2' : t₂.size ≤ (b :: rest').length * S₁ + G + 2 := by
            simpa only [S₁, G, Nat.add_assoc] using hszt₂
          dsimp only [TreeLNDT.size]
          have hgoal : (a :: b :: rest').length * (B + ((a :: b :: rest').map NDTForm.size).sum +
              (a :: b :: rest').length + (Γ.map NDTForm.size).sum + (Δ.map NDTForm.size).sum + 2) +
              (Γ.map NDTForm.size).sum + (Δ.map NDTForm.size).sum + 2 =
              (a :: b :: rest').length * S₂ + G + 2 := by
            simp only [S₂, G]; ring
          rw [hgoal]; omega

/-- Cut-free `Tree-LNDT_NF` derivation of `D.toNDT ⟹ ndtNF A` for every `D ∈ ndtDTms A`. -/
theorem treeLNDT_dt_to_ndtNF {n : Nat} :
    ∀ (A : NDTForm n) (D : DTForm n) (Γ Δ : List (NDTForm n)),
      D ∈ ndtDTms A → Γ.all NDTForm.isNormalForm = true → Δ.all NDTForm.isNormalForm = true →
      ∃ t : TreeLNDT n, t.isValid = true ∧ t.cutFree = true ∧
        t.allForm NDTForm.isNormalForm = true ∧ t.sequent = ⟨D.toNDT :: Γ, ndtNF A :: Δ⟩ ∧
        t.size ≤ 60 * (A.size + 1) ^ 3 +
          (A.size + 1) * ((Γ.map NDTForm.size).sum + (Δ.map NDTForm.size).sum) * 16 := by
  have hbase : ∀ (A : NDTForm n) (D : DTForm n) (Γ Δ : List (NDTForm n)),
      D ∈ ndtDTms A → Γ.all NDTForm.isNormalForm = true → Δ.all NDTForm.isNormalForm = true →
      ∃ t : TreeLNDT n, t.isValid = true ∧ t.cutFree = true ∧
        t.allForm NDTForm.isNormalForm = true ∧
        t.sequent = ⟨D.toNDT :: Γ, ndtOrList ((ndtDTms A).map DTForm.toNDT) :: Δ⟩ ∧
        t.size ≤ 60 * (A.size + 1) ^ 3 +
          (A.size + 1) * ((Γ.map NDTForm.size).sum + (Δ.map NDTForm.size).sum) * 16 := by
    intro A D Γ Δ hD hΓ hΔ
    obtain ⟨hlA, hsA⟩ := ndtDTms_bounds A; have hDsz := hsA D hD
    obtain ⟨hv0, hcf0, hseq0, _, hsz0⟩ := treeLDT_id_spec D [] []
    let t0 := TreeLNDT.struct (treeLDT_id D [] []).toTreeLNDT ⟨D.toNDT :: Γ, D.toNDT :: Δ⟩
    have hsp := (treeLDT_id D [] []).toTreeLNDT_spec
    have hDnf := NDTForm.isNormalForm_of_isDT _ (DTForm.toNDT_isDT D)
    obtain ⟨u, hvu, hcfu, hau, hsequ, hszu⟩ :=
      treeLNDT_orList_right_lift ((ndtDTms A).map DTForm.toNDT) D.toNDT (D.toNDT :: Γ) Δ t0
        (List.mem_map_of_mem hD)
        (TreeLNDT.isValid_struct (hsp.2.1 hv0)
          (by rw [hsp.1, hseq0]; intro X hX; simp [dtSeqToNDT] at hX; subst hX; exact List.mem_cons_self)
          (by rw [hsp.1, hseq0]; intro Y hY; simp [dtSeqToNDT] at hY; subst hY; exact List.mem_cons_self))
        (by simp [t0, TreeLNDT.allForm, hsp.2.2.2.1, BDKSeq.allForm, hDnf, hΓ, hΔ])
        (fun Y hY => by obtain ⟨E, _, rfl⟩ :=
          List.mem_map.mp hY; exact NDTForm.isNormalForm_of_isDT _ (DTForm.toNDT_isDT E))
        (by simp [hDnf, hΓ]) hΔ rfl
    refine ⟨u, hvu, by rw [hcfu]; simp [t0, TreeLNDT.cutFree, hsp.2.2.1, hcf0], hau, hsequ, ?_⟩
    have hsum := ndtDTms_toNDT_sum_le A; set G := (Γ.map NDTForm.size).sum + (Δ.map NDTForm.size).sum
    have hD1 : 5 * D.size * (2 * D.size + 3) ≤ 90 * A.size ^ 2 + 45 * A.size := by
      have := Nat.mul_le_mul (Nat.mul_le_mul_left 5 hDsz) (show 2 * D.size + 3 ≤ 6 * A.size + 3 by omega)
      have : 5 * (3 * A.size) * (6 * A.size + 3) = 90 * A.size ^ 2 + 45 * A.size := by ring
      omega
    have hmul : (ndtDTms A).length * ((((ndtDTms A).map DTForm.toNDT).map NDTForm.size).sum +
        (ndtDTms A).length + (D.size + (Γ.map NDTForm.size).sum) + (Δ.map NDTForm.size).sum + 2) ≤
        3 * A.size ^ 3 + 4 * A.size ^ 2 + 2 * A.size + A.size * G := by
      have hle := Nat.mul_le_mul hlA (show (((ndtDTms A).map DTForm.toNDT).map NDTForm.size).sum +
        (ndtDTms A).length + (D.size + (Γ.map NDTForm.size).sum) + (Δ.map NDTForm.size).sum + 2 ≤
        3 * A.size ^ 2 + 4 * A.size + G + 2 by dsimp only [G]; omega)
      have hr : A.size * (3 * A.size ^ 2 + 4 * A.size + G + 2) =
          3 * A.size ^ 3 + 4 * A.size ^ 2 + 2 * A.size + A.size * G := by ring
      omega
    have h60 : 60 * (A.size + 1) ^ 3 = 60 * A.size ^ 3 + 180 * A.size ^ 2 + 180 * A.size + 60 := by ring
    have hG : A.size * G + G ≤ (A.size + 1) * G * 16 := by
      have : A.size * G + G = (A.size + 1) * G := by ring
      omega
    simp only [t0, TreeLNDT.size, hsp.2.2.2.2, BDKSeq.size, List.map_cons, List.sum_cons,
      DTForm.size_toNDT, List.map_nil, List.sum_nil, List.length_map, Nat.add_zero] at hsz0 hszu
    dsimp only [G] at *; omega
  have hor_step : ∀ (a b G : Nat), 1 ≤ a → 1 ≤ b →
      60 * (a + 1) ^ 3 + (a + 1) * G * 16 + (3 * a + 5 * a ^ 2 + 5 * b ^ 2 + G + 2) ≤
      60 * (a + b + 2) ^ 3 + (a + b + 2) * G * 16 := by
    intro a b G ha hb
    have hG : (a + 1) * G * 16 + G ≤ (a + b + 2) * G * 16 := by
      have : (a + b + 2) * G * 16 = (a + 1) * G * 16 + (b + 1) * G * 16 := by ring
      have : G ≤ (b + 1) * G * 16 := by nlinarith
      omega
    set P1 := (a + 1) ^ 2 * (b + 1); set P2 := (b + 1) ^ 3
    have hexp : 60 * (a + b + 2) ^ 3 = 60 * (a + 1) ^ 3 + 180 * P1 +
        180 * (a + 1) * (b + 1) ^ 2 + 60 * P2 := by simp only [P1, P2]; ring
    have h1 : a ^ 2 ≤ P1 := by
      have : a ^ 2 ≤ (a + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      exact Nat.le_trans this (Nat.le_mul_of_pos_right _ (by omega))
    have h2 : b ^ 2 ≤ P2 := by
      have : b ^ 2 ≤ (b + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have : (b + 1) ^ 2 ≤ (b + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
      omega
    have h3 : a ≤ P1 := by
      have : a ≤ (a + 1) ^ 2 := by nlinarith
      exact Nat.le_trans this (Nat.le_mul_of_pos_right _ (by omega))
    have h4 : 2 ≤ P2 := by
      have : 2 ≤ (b + 1) ^ 3 := by
        calc 2 ≤ 2 ^ 3 := by decide
          _ ≤ (b + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      exact this
    omega
  intro A; induction A with
  | const _ | atom _ | ite _ _ _ => exact hbase _
  | or A₁ A₂ ih₁ ih₂ =>
      intro D Γ Δ hD hΓ hΔ
      have hDnf := NDTForm.isNormalForm_of_isDT _ (DTForm.toNDT_isDT D)
      have hsz1 := ndtNF_size_le A₁; have hsz2 := ndtNF_size_le A₂
      rcases List.mem_append.mp hD with h1 | h2
      · obtain ⟨t, hvt, hcft, hat, hseqt, hszt⟩ := ih₁ D Γ Δ h1 hΓ hΔ
        refine ⟨.orR t (ndtNF A₁) (ndtNF A₂) ⟨D.toNDT :: Γ, .or (ndtNF A₁) (ndtNF A₂) :: Δ⟩,
          TreeLNDT.isValid_orR hvt List.mem_cons_self (by rw [hseqt]; lndt_sub) (by rw [hseqt]; lndt_sub),
          hcft, by simp [TreeLNDT.allForm, hat, BDKSeq.allForm, hDnf, hΓ, hΔ, NDTForm.isNormalForm, ndtNF_isNormalForm],
          rfl, ?_⟩
        have hDsz := (ndtDTms_bounds A₁).2 D h1
        have hstep :=
          hor_step A₁.size A₂.size ((Γ.map NDTForm.size).sum + (Δ.map NDTForm.size).sum) A₁.size_pos A₂.size_pos
        simp only [TreeLNDT.size, BDKSeq.size, List.map_cons, List.sum_cons, NDTForm.size, DTForm.size_toNDT] at hszt ⊢
        have heq : A₁.size + A₂.size + 1 + 1 = A₁.size + A₂.size + 2 := by omega
        rw [heq]; omega
      · obtain ⟨t, hvt, hcft, hat, hseqt, hszt⟩ := ih₂ D Γ Δ h2 hΓ hΔ
        refine ⟨.orR t (ndtNF A₁) (ndtNF A₂) ⟨D.toNDT :: Γ, .or (ndtNF A₁) (ndtNF A₂) :: Δ⟩,
          TreeLNDT.isValid_orR hvt List.mem_cons_self (by rw [hseqt]; lndt_sub) (by rw [hseqt]; lndt_sub),
          hcft, by simp [TreeLNDT.allForm, hat, BDKSeq.allForm, hDnf, hΓ, hΔ, NDTForm.isNormalForm, ndtNF_isNormalForm],
          rfl, ?_⟩
        have hDsz := (ndtDTms_bounds A₂).2 D h2
        have hstep :=
          hor_step A₂.size A₁.size ((Γ.map NDTForm.size).sum + (Δ.map NDTForm.size).sum) A₂.size_pos A₁.size_pos
        have hcomm : A₁.size + A₂.size + 1 + 1 = A₂.size + A₁.size + 2 := by omega
        simp only [TreeLNDT.size, BDKSeq.size, List.map_cons, List.sum_cons, NDTForm.size, DTForm.size_toNDT] at hszt ⊢
        rw [hcomm]; omega

/-- Cut-free `Tree-LNDT_NF` elimination of `ndtNF A` on the left from branches for `D ∈ ndtDTms A`. -/
theorem treeLNDT_ndtNF_elim {n : Nat} (B : Nat) :
    ∀ (A : NDTForm n) (Γ Δ : List (NDTForm n)),
      Γ.all NDTForm.isNormalForm = true → Δ.all NDTForm.isNormalForm = true →
      (∀ D ∈ ndtDTms A, ∃ t : TreeLNDT n, t.isValid = true ∧ t.cutFree = true ∧
        t.allForm NDTForm.isNormalForm = true ∧ t.sequent = ⟨D.toNDT :: Γ, Δ⟩ ∧ t.size ≤ B) →
      ∃ u : TreeLNDT n, u.isValid = true ∧ u.cutFree = true ∧
        u.allForm NDTForm.isNormalForm = true ∧ u.sequent = ⟨ndtNF A :: Γ, Δ⟩ ∧
        u.size ≤ A.size * (B + 6 * A.size ^ 2 +
          2 * ((Γ.map NDTForm.size).sum + (Δ.map NDTForm.size).sum) + 4) +
          ((Γ.map NDTForm.size).sum + (Δ.map NDTForm.size).sum) + 2 := by
  have hbase : ∀ (A : NDTForm n) (Γ Δ : List (NDTForm n)),
      Γ.all NDTForm.isNormalForm = true → Δ.all NDTForm.isNormalForm = true →
      (∀ D ∈ ndtDTms A, ∃ t : TreeLNDT n, t.isValid = true ∧ t.cutFree = true ∧
        t.allForm NDTForm.isNormalForm = true ∧ t.sequent = ⟨D.toNDT :: Γ, Δ⟩ ∧ t.size ≤ B) →
      ∃ u : TreeLNDT n, u.isValid = true ∧ u.cutFree = true ∧
        u.allForm NDTForm.isNormalForm = true ∧
        u.sequent = ⟨ndtOrList ((ndtDTms A).map DTForm.toNDT) :: Γ, Δ⟩ ∧
        u.size ≤ A.size * (B + 6 * A.size ^ 2 +
          2 * ((Γ.map NDTForm.size).sum + (Δ.map NDTForm.size).sum) + 4) +
          ((Γ.map NDTForm.size).sum + (Δ.map NDTForm.size).sum) + 2 := by
    intro A Γ Δ hΓ hΔ hbr
    obtain ⟨u, hvu, hcfu, hau, hsequ, hszu⟩ :=
      treeLNDT_orList_elim B ((ndtDTms A).map DTForm.toNDT) Γ Δ
        (fun X hX => by
          obtain ⟨D, _, rfl⟩ := List.mem_map.mp hX
          exact NDTForm.isNormalForm_of_isDT _ (DTForm.toNDT_isDT D))
        hΓ hΔ (fun X hX => by obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hX; exact hbr D hD)
    refine ⟨u, hvu, hcfu, hau, hsequ, ?_⟩
    have hsum := ndtDTms_toNDT_sum_le A; have hl := (ndtDTms_bounds A).1; have hp := A.size_pos
    simp only [List.length_map] at hszu
    have hmul : (ndtDTms A).length * (B + (((ndtDTms A).map DTForm.toNDT).map NDTForm.size).sum +
        (ndtDTms A).length + (Γ.map NDTForm.size).sum + (Δ.map NDTForm.size).sum + 2) ≤
        A.size * (B + 6 * A.size ^ 2 +
          2 * ((Γ.map NDTForm.size).sum + (Δ.map NDTForm.size).sum) + 4) := by
      have hsq : 3 * A.size ^ 2 + A.size ≤ 6 * A.size ^ 2 := by nlinarith
      exact Nat.mul_le_mul hl (by omega)
    omega
  intro A; induction A with
  | const _ | atom _ | ite _ _ _ => exact hbase _
  | or A₁ A₂ ih₁ ih₂ =>
      intro Γ Δ hΓ hΔ hbr
      obtain ⟨t₁, hvt₁, hcft₁, hat₁, hseqt₁, hszt₁⟩ :=
        ih₁ Γ Δ hΓ hΔ (fun D hD => hbr D (List.mem_append_left _ hD))
      obtain ⟨t₂, hvt₂, hcft₂, hat₂, hseqt₂, hszt₂⟩ :=
        ih₂ Γ Δ hΓ hΔ (fun D hD => hbr D (List.mem_append_right _ hD))
      refine ⟨.orL t₁ t₂ (ndtNF A₁) (ndtNF A₂) ⟨.or (ndtNF A₁) (ndtNF A₂) :: Γ, Δ⟩,
        TreeLNDT.isValid_orL hvt₁ hvt₂ List.mem_cons_self (by rw [hseqt₁]; lndt_sub)
          (by rw [hseqt₁]; lndt_sub) (by rw [hseqt₂]; lndt_sub) (by rw [hseqt₂]; lndt_sub),
        by simp [TreeLNDT.cutFree, hcft₁, hcft₂],
        by simp [TreeLNDT.allForm, hat₁, hat₂, BDKSeq.allForm, hΓ, hΔ, NDTForm.isNormalForm,
          ndtNF_isNormalForm],
        rfl, ?_⟩
      set G := (Γ.map NDTForm.size).sum + (Δ.map NDTForm.size).sum
      set M := B + 6 * (A₁.size + A₂.size + 1) ^ 2 + 2 * G + 4
      have h1 : t₁.size ≤ A₁.size * M + G + 2 := by
        have hM1 : B + 6 * A₁.size ^ 2 + 2 * G + 4 ≤ M := by
          have := Nat.pow_le_pow_left (show A₁.size ≤ A₁.size + A₂.size + 1 by omega) 2
          dsimp only [M]; omega
        have := Nat.mul_le_mul_left A₁.size hM1
        omega
      have h2 : t₂.size ≤ A₂.size * M + G + 2 := by
        have hM2 : B + 6 * A₂.size ^ 2 + 2 * G + 4 ≤ M := by
          have := Nat.pow_le_pow_left (show A₂.size ≤ A₁.size + A₂.size + 1 by omega) 2
          dsimp only [M]; omega
        have := Nat.mul_le_mul_left A₂.size hM2
        omega
      have hsz1 := ndtNF_size_le A₁; have hsz2 := ndtNF_size_le A₂
      have hcur : (BDKSeq.mk (.or (ndtNF A₁) (ndtNF A₂) :: Γ) Δ).size NDTForm.size + G + 2 ≤ M := by
        simp only [BDKSeq.size, List.map_cons, List.sum_cons, NDTForm.size, G, M]
        have := A₁.size_pos; have := A₂.size_pos
        have hsq : 5 * A₁.size ^ 2 + 5 * A₂.size ^ 2 + 4 ≤ 6 * (A₁.size + A₂.size + 1) ^ 2 := by
          nlinarith
        omega
      have hexp : (A₁.size + A₂.size + 1) * M = A₁.size * M + A₂.size * M + M := by ring
      simp only [TreeLNDT.size, NDTForm.size]
      change t₁.size + t₂.size +
          (BDKSeq.mk (.or (ndtNF A₁) (ndtNF A₂) :: Γ) Δ).size NDTForm.size ≤
          (A₁.size + A₂.size + 1) * M + G + 2
      omega

private theorem dt_toNDT_isNormalForm {n : Nat} (D : DTForm n) :
    D.toNDT.isNormalForm = true :=
  NDTForm.isNormalForm_of_isDT _ (DTForm.toNDT_isDT D)

private theorem ndtNF_const {n : Nat} (b : Bool) :
    ndtNF (.const b : NDTForm n) = .const b := by
  cases b <;> rfl

private theorem ndtNF_atom {n : Nat} (p : Lit n) :
    ndtNF (.atom p : NDTForm n) = .atom p := rfl

private theorem ndtNF_ite {n : Nat} (A B : NDTForm n) (p : Lit n) :
    ndtNF (.ite A p B) = ndtOrList ((ndtDTms (.ite A p B)).map DTForm.toNDT) := rfl

private theorem ndtNF_or {n : Nat} (A B : NDTForm n) :
    ndtNF (.or A B) = .or (ndtNF A) (ndtNF B) := rfl

section NdtNFIrred

attribute [local irreducible] ndtNF

private theorem prop4_5_elim_bound {n : Nat} {X : NDTForm n} {M G Sextra : Nat}
    (hX : X.size ≤ M) (hM : 4 ≤ M) (hG : G ≤ 5 * M ^ 2 + 1) (hE : Sextra ≤ 10 * M ^ 2 + 3) :
    X.size * (120 * M ^ 3 + 6 * X.size ^ 2 + 2 * G + 4) + G + 2 + Sextra ≤ 200 * M ^ 4 := by
  have hX2 : X.size ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hX 2
  have hmul : X.size * (120 * M ^ 3 + 6 * X.size ^ 2 + 2 * G + 4) ≤
      M * (120 * M ^ 3 + 16 * M ^ 2 + 6) :=
    Nat.mul_le_mul hX (by omega)
  have hring : M * (120 * M ^ 3 + 16 * M ^ 2 + 6) = 120 * M ^ 4 + 16 * M ^ 3 + 6 * M := by ring
  have hM34 : M ^ 3 ≤ M ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have hM24 : M ^ 2 ≤ M ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have hM14 : M ≤ M ^ 4 := pow_le_pow_one_right (by omega) (by omega)
  omega

private theorem prop4_5_br_lift {n : Nat} (A B : NDTForm n) (p : Lit n) {D : DTForm n}
    (hD : D.size ≤ 3 * (A.size + B.size + 2)) :
    5 * D.size * (2 * D.size + 4) + 5 * D.size + 11 +
    (ndtDTms (.ite A p B)).length * ((((ndtDTms (.ite A p B)).map DTForm.toNDT).map NDTForm.size).sum +
      (ndtDTms (.ite A p B)).length + D.size + 3) + (D.size + (ndtNF (.ite A p B)).size + 2) ≤
      120 * (A.size + B.size + 2) ^ 3 := by
  set M := A.size + B.size + 2
  have hApos := A.size_pos; have hBpos := B.size_pos; have hM4 : 4 ≤ M := by omega
  have hIte_sz : (NDTForm.ite A p B).size ≤ M := by simp [NDTForm.size, M]
  have hszI : (ndtNF (.ite A p B)).size ≤ 5 * M ^ 2 :=
    Nat.le_trans (ndtNF_size_le _) (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left hIte_sz 2))
  have hlI : (ndtDTms (.ite A p B)).length ≤ M := Nat.le_trans (ndtDTms_bounds _).1 hIte_sz
  have hsumI : (((ndtDTms (.ite A p B)).map DTForm.toNDT).map NDTForm.size).sum ≤ 3 * M ^ 2 :=
    Nat.le_trans (ndtDTms_toNDT_sum_le _) (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hIte_sz 2))
  have hD1 : 5 * D.size * (2 * D.size + 4) ≤ 90 * M ^ 2 + 60 * M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 5 hD) (show 2 * D.size + 4 ≤ 6 * M + 4 by omega)
    have : 5 * (3 * M) * (6 * M + 4) = 90 * M ^ 2 + 60 * M := by ring
    omega
  have hmul : (ndtDTms (.ite A p B)).length *
      ((((ndtDTms (.ite A p B)).map DTForm.toNDT).map NDTForm.size).sum +
        (ndtDTms (.ite A p B)).length + D.size + 3) ≤ 3 * M ^ 3 + 4 * M ^ 2 + 3 * M := by
    have := Nat.mul_le_mul hlI (show (((ndtDTms (.ite A p B)).map DTForm.toNDT).map NDTForm.size).sum +
        (ndtDTms (.ite A p B)).length + D.size + 3 ≤ 3 * M ^ 2 + 4 * M + 3 by omega)
    have : M * (3 * M ^ 2 + 4 * M + 3) = 3 * M ^ 3 + 4 * M ^ 2 + 3 * M := by ring
    omega
  have hM2_le : 99 * M ^ 2 + 81 * M + 13 ≤ 117 * M ^ 3 := by
    have : 4 * M ^ 2 ≤ M ^ 3 := by nlinarith
    nlinarith
  omega

private theorem prop4_5_ite_a {n : Nat} (A B : NDTForm n) (p : Lit n) :
    ∃ t : TreeLNDT n, t.isValid = true ∧ t.cutFree = true ∧
      t.allForm NDTForm.isNormalForm = true ∧
      t.sequent = ⟨[ndtNF (.ite A p B)], [ndtNF A, .atom p]⟩ ∧
      t.size ≤ 200 * (A.size + B.size + 2) ^ 4 := by
  set M := A.size + B.size + 2
  have hApos := A.size_pos; have hBpos := B.size_pos; have hM4 : 4 ≤ M := by omega
  have hnfA := ndtNF_isNormalForm A
  have hIte_sz : (NDTForm.ite A p B).size ≤ M := by simp [NDTForm.size, M]
  have hszA : (ndtNF A).size ≤ 5 * M ^ 2 :=
    Nat.le_trans (ndtNF_size_le A) (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left (by omega) 2))
  have hM23 : M ^ 2 ≤ M ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hM13 : M ≤ M ^ 3 := pow_le_pow_one_right (by omega) (by omega)
  obtain ⟨u, hvu, hcfu, hau, hsequ, hszu⟩ :=
    treeLNDT_ndtNF_elim (120 * M ^ 3) (.ite A p B) [] [ndtNF A, .atom p] rfl
      (by simp [hnfA, NDTForm.isNormalForm, NDTForm.isDT]) (fun E hE => by
        rcases List.mem_append.mp hE with h1 | h2
        · obtain ⟨D, hD, rfl⟩ := List.mem_map.mp h1; have hDsz := (ndtDTms_bounds A).2 D hD
          obtain ⟨t1, hvt1, hcft1, hat1, hseqt1, hszt1⟩ :=
            treeLNDT_dt_to_ndtNF A D [] [.atom p] hD rfl (by simp [NDTForm.isNormalForm, NDTForm.isDT])
          refine ⟨.decL t1 (.axId p ⟨[.atom p, .atom (negLit p)], [ndtNF A, .atom p]⟩)
              D.toNDT (.atom (negLit p)) p ⟨[(DTForm.ite D p (.atom (negLit p))).toNDT], [ndtNF A, .atom p]⟩,
            TreeLNDT.isValid_decL hvt1 (by simp [TreeLNDT.isValid]) List.mem_cons_self
              (by rw [hseqt1]; lndt_sub) (by rw [hseqt1]; lndt_sub) (by lndt_sub) (by lndt_sub),
            by simp [TreeLNDT.cutFree, hcft1],
            by simp only [TreeLNDT.allForm, hat1, BDKSeq.allForm, List.all_cons, List.all_nil,
              dt_toNDT_isNormalForm, NDTForm.isNormalForm, NDTForm.isDT, hnfA, Bool.and_self],
            rfl, ?_⟩
          have hA3 : (A.size + 1) ^ 3 ≤ M ^ 3 := Nat.pow_le_pow_left (by omega) 3
          simp only [TreeLNDT.size, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            NDTForm.size, DTForm.size_toNDT, DTForm.size] at hszt1 ⊢; omega
        · obtain ⟨D, hD, rfl⟩ := List.mem_map.mp h2; have hDsz := (ndtDTms_bounds B).2 D hD
          refine ⟨.decL (.axId p ⟨[.atom p], [.atom p, ndtNF A]⟩) (.axId p ⟨[.atom p, D.toNDT], [ndtNF A, .atom p]⟩)
              (.atom p) D.toNDT p ⟨[(DTForm.ite (.atom p) p D).toNDT], [ndtNF A, .atom p]⟩,
            TreeLNDT.isValid_decL (by simp [TreeLNDT.isValid]) (by simp [TreeLNDT.isValid])
              List.mem_cons_self (by lndt_sub) (by lndt_sub) (by lndt_sub) (by lndt_sub), rfl,
            by simp only [TreeLNDT.allForm, BDKSeq.allForm, List.all_cons, List.all_nil,
              dt_toNDT_isNormalForm, NDTForm.isNormalForm, NDTForm.isDT, hnfA, Bool.and_self],
            rfl, ?_⟩
          simp only [TreeLNDT.size, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            NDTForm.size, DTForm.size_toNDT, DTForm.size]; omega)
  refine ⟨u, hvu, hcfu, hau, hsequ, Nat.le_trans hszu ?_⟩
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, NDTForm.size,
    Nat.zero_add, Nat.add_zero]
  have hb := prop4_5_elim_bound (X := .ite A p B) hIte_sz hM4 (G := (ndtNF A).size + 1) (by omega)
    (Sextra := 0) (by omega)
  simp only [NDTForm.size] at hb
  omega

private theorem prop4_5_ite_b {n : Nat} (A B : NDTForm n) (p : Lit n) :
    ∃ t : TreeLNDT n, t.isValid = true ∧ t.cutFree = true ∧
      t.allForm NDTForm.isNormalForm = true ∧
      t.sequent = ⟨[.atom p, ndtNF (.ite A p B)], [ndtNF B]⟩ ∧
      t.size ≤ 200 * (A.size + B.size + 2) ^ 4 := by
  set M := A.size + B.size + 2
  have hApos := A.size_pos; have hBpos := B.size_pos; have hM4 : 4 ≤ M := by omega
  have hnfB := ndtNF_isNormalForm B; have hnfI := ndtNF_isNormalForm (.ite A p B)
  have hIte_sz : (NDTForm.ite A p B).size ≤ M := by simp [NDTForm.size, M]
  have hszB : (ndtNF B).size ≤ 5 * M ^ 2 :=
    Nat.le_trans (ndtNF_size_le B) (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left (by omega) 2))
  have hszI : (ndtNF (.ite A p B)).size ≤ 5 * M ^ 2 :=
    Nat.le_trans (ndtNF_size_le _) (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left hIte_sz 2))
  have hM23 : M ^ 2 ≤ M ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hM13 : M ≤ M ^ 3 := pow_le_pow_one_right (by omega) (by omega)
  obtain ⟨u₀, hvu₀, hcfu₀, hau₀, hsequ₀, hszu₀⟩ :=
    treeLNDT_ndtNF_elim (120 * M ^ 3) (.ite A p B) [.atom p] [ndtNF B]
      (by simp [NDTForm.isNormalForm, NDTForm.isDT]) (by simp [hnfB]) (fun E hE => by
        rcases List.mem_append.mp hE with h1 | h2
        · obtain ⟨D, hD, rfl⟩ := List.mem_map.mp h1; have hDsz := (ndtDTms_bounds A).2 D hD
          refine ⟨.decL (.axId p ⟨[D.toNDT, .atom p], [.atom p, ndtNF B]⟩)
              (.axContra p ⟨[.atom p, .atom (negLit p)], [ndtNF B]⟩) D.toNDT (.atom (negLit p)) p
              ⟨[(DTForm.ite D p (.atom (negLit p))).toNDT, .atom p], [ndtNF B]⟩,
            TreeLNDT.isValid_decL (by simp [TreeLNDT.isValid]) (by simp [TreeLNDT.isValid])
              List.mem_cons_self (by lndt_sub) (by lndt_sub) (by lndt_sub) (by lndt_sub), rfl,
            by simp only [TreeLNDT.allForm, BDKSeq.allForm, List.all_cons, List.all_nil,
              dt_toNDT_isNormalForm, NDTForm.isNormalForm, NDTForm.isDT, hnfB, Bool.and_self],
            rfl, ?_⟩
          simp only [TreeLNDT.size, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            NDTForm.size, DTForm.size_toNDT, DTForm.size]; omega
        · obtain ⟨D, hD, rfl⟩ := List.mem_map.mp h2; have hDsz := (ndtDTms_bounds B).2 D hD
          obtain ⟨t2, hvt2, hcft2, hat2, hseqt2, hszt2⟩ :=
            treeLNDT_dt_to_ndtNF B D [.atom p] [] hD (by simp [NDTForm.isNormalForm, NDTForm.isDT]) rfl
          refine ⟨.decL (.axId p ⟨[.atom p], [.atom p, ndtNF B]⟩) t2 (.atom p) D.toNDT p
              ⟨[(DTForm.ite (.atom p) p D).toNDT, .atom p], [ndtNF B]⟩,
            TreeLNDT.isValid_decL (by simp [TreeLNDT.isValid]) hvt2 List.mem_cons_self
              (by lndt_sub) (by lndt_sub) (by rw [hseqt2]; lndt_sub) (by rw [hseqt2]; lndt_sub),
            by simp [TreeLNDT.cutFree, hcft2],
            by simp only [TreeLNDT.allForm, hat2, BDKSeq.allForm, List.all_cons, List.all_nil,
              dt_toNDT_isNormalForm, NDTForm.isNormalForm, NDTForm.isDT, hnfB, Bool.and_self],
            rfl, ?_⟩
          have hB3 : (B.size + 1) ^ 3 ≤ M ^ 3 := Nat.pow_le_pow_left (by omega) 3
          simp only [TreeLNDT.size, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            NDTForm.size, DTForm.size_toNDT, DTForm.size] at hszt2 ⊢; omega)
  refine ⟨.struct u₀ ⟨[.atom p, ndtNF (.ite A p B)], [ndtNF B]⟩,
    TreeLNDT.isValid_struct hvu₀ (by rw [hsequ₀]; lndt_sub) (by rw [hsequ₀]; lndt_sub), hcfu₀,
    by simp only [TreeLNDT.allForm, hau₀, BDKSeq.allForm, List.all_cons, List.all_nil,
      NDTForm.isNormalForm, NDTForm.isDT, hnfI, hnfB, Bool.and_self], rfl, ?_⟩
  simp only [TreeLNDT.size, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    NDTForm.size, Nat.add_zero] at hszu₀ ⊢
  have hb := prop4_5_elim_bound (X := .ite A p B) hIte_sz hM4 (G := 1 + (ndtNF B).size) (by omega)
    (Sextra := 1 + (ndtNF (.ite A p B)).size + (ndtNF B).size + 1) (by omega)
  simp only [NDTForm.size] at hb
  omega

private theorem prop4_5_ite_c {n : Nat} (A B : NDTForm n) (p : Lit n) :
    ∃ t : TreeLNDT n, t.isValid = true ∧ t.cutFree = true ∧
      t.allForm NDTForm.isNormalForm = true ∧
      t.sequent = ⟨[ndtNF A], [.atom p, ndtNF (.ite A p B)]⟩ ∧
      t.size ≤ 200 * (A.size + B.size + 2) ^ 4 := by
  set M := A.size + B.size + 2
  have hApos := A.size_pos; have hBpos := B.size_pos; have hM4 : 4 ≤ M := by omega
  have hnfI := ndtNF_isNormalForm (.ite A p B)
  have hIte_sz : (NDTForm.ite A p B).size ≤ M := by simp [NDTForm.size, M]
  have hszI : (ndtNF (.ite A p B)).size ≤ 5 * M ^ 2 :=
    Nat.le_trans (ndtNF_size_le _) (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left hIte_sz 2))
  obtain ⟨u, hvu, hcfu, hau, hsequ, hszu⟩ :=
    treeLNDT_ndtNF_elim (120 * M ^ 3) A [] [.atom p, ndtNF (.ite A p B)] rfl
      (by simp [NDTForm.isNormalForm, NDTForm.isDT, hnfI]) (fun D hD => by
        have hDsz := (ndtDTms_bounds A).2 D hD; let E : DTForm n := .ite D p (.atom (negLit p))
        obtain ⟨hv0, hcf0, hseq0, _, hsz0⟩ := treeLDT_id_spec D [] [.atom p]
        have hsp := (treeLDT_id D [] [.atom p]).toTreeLNDT_spec
        have hDnf := dt_toNDT_isNormalForm D
        have hEnf := dt_toNDT_isNormalForm E
        let t1 := TreeLNDT.decR (treeLDT_id D [] [.atom p]).toTreeLNDT
          (.axEM p ⟨[.atom p, D.toNDT], [.atom p, .atom (negLit p)]⟩) D.toNDT (.atom (negLit p)) p ⟨[D.toNDT],
            [E.toNDT, .atom p]⟩
        obtain ⟨u₀, hvu₀, hcfu₀, hau₀, hsequ₀, hszu₀⟩ :=
          treeLNDT_orList_right_lift ((ndtDTms (.ite A p B)).map DTForm.toNDT) E.toNDT [D.toNDT] [.atom p] t1
            (List.mem_map_of_mem (List.mem_append_left _ (List.mem_map_of_mem hD)))
            (TreeLNDT.isValid_decR (hsp.2.1 hv0) (by simp [TreeLNDT.isValid]) List.mem_cons_self
              (by rw [hsp.1, hseq0]; intro X hX; simp [dtSeqToNDT] at hX; subst hX; exact List.mem_cons_self)
              (by rw [hsp.1, hseq0]; intro Y hY; simp [dtSeqToNDT,
                DTForm.toNDT] at hY; rcases hY with rfl | rfl <;> simp)
              (by lndt_sub) (by lndt_sub))
            (by simp only [t1, TreeLNDT.allForm, hsp.2.2.2.1, BDKSeq.allForm, List.all_cons,
              List.all_nil, NDTForm.isNormalForm, NDTForm.isDT, hDnf, hEnf, Bool.and_self])
            (fun Y hY => by obtain ⟨F, _, rfl⟩ := List.mem_map.mp hY; exact dt_toNDT_isNormalForm F)
            (by simp [hDnf]) (by simp [NDTForm.isNormalForm, NDTForm.isDT]) rfl
        rw [← ndtNF_ite] at hsequ₀
        refine ⟨.struct u₀ ⟨[D.toNDT], [.atom p, ndtNF (.ite A p B)]⟩,
          TreeLNDT.isValid_struct hvu₀ (by rw [hsequ₀]; lndt_sub) (by rw [hsequ₀]; lndt_sub),
          by simp [TreeLNDT.cutFree, hcfu₀, t1, hsp.2.2.1, hcf0],
          by simp only [TreeLNDT.allForm, hau₀, BDKSeq.allForm, List.all_cons, List.all_nil,
            hDnf, NDTForm.isNormalForm, NDTForm.isDT, hnfI, Bool.and_self], rfl, ?_⟩
        have hbl := prop4_5_br_lift A B p (D := D) (by omega)
        change _ ≤ 120 * M ^ 3 at hbl
        simp only [t1, E, TreeLNDT.size, hsp.2.2.2.2, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, NDTForm.size, DTForm.size_toNDT, DTForm.size, List.length_map, Nat.add_zero] at hsz0 hszu₀ ⊢
        have h4 : 2 * D.size + 1 + 3 = 2 * D.size + 4 := by omega
        rw [h4] at hsz0
        have h3 : (((ndtDTms (.ite A p B)).map DTForm.toNDT).map NDTForm.size).sum +
            (ndtDTms (.ite A p B)).length + D.size + 1 + 2 =
            (((ndtDTms (.ite A p B)).map DTForm.toNDT).map NDTForm.size).sum +
            (ndtDTms (.ite A p B)).length + D.size + 3 := by omega
        rw [h3] at hszu₀; omega)
  refine ⟨u, hvu, hcfu, hau, hsequ, Nat.le_trans hszu ?_⟩
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, NDTForm.size,
    Nat.zero_add, Nat.add_zero]
  have hb := prop4_5_elim_bound (X := A) (by omega) hM4 (G := 1 + (ndtNF (.ite A p B)).size)
    (by omega) (Sextra := 0) (by omega)
  omega

private theorem prop4_5_ite_d {n : Nat} (A B : NDTForm n) (p : Lit n) :
    ∃ t : TreeLNDT n, t.isValid = true ∧ t.cutFree = true ∧
      t.allForm NDTForm.isNormalForm = true ∧
      t.sequent = ⟨[.atom p, ndtNF B], [ndtNF (.ite A p B)]⟩ ∧
      t.size ≤ 200 * (A.size + B.size + 2) ^ 4 := by
  set M := A.size + B.size + 2
  have hApos := A.size_pos; have hBpos := B.size_pos; have hM4 : 4 ≤ M := by omega
  have hnfB := ndtNF_isNormalForm B; have hnfI := ndtNF_isNormalForm (.ite A p B)
  have hIte_sz : (NDTForm.ite A p B).size ≤ M := by simp [NDTForm.size, M]
  have hszB : (ndtNF B).size ≤ 5 * M ^ 2 :=
    Nat.le_trans (ndtNF_size_le B) (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left (by omega) 2))
  have hszI : (ndtNF (.ite A p B)).size ≤ 5 * M ^ 2 :=
    Nat.le_trans (ndtNF_size_le _) (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left hIte_sz 2))
  obtain ⟨u₀, hvu₀, hcfu₀, hau₀, hsequ₀, hszu₀⟩ :=
    treeLNDT_ndtNF_elim (120 * M ^ 3) B [.atom p] [ndtNF (.ite A p B)]
      (by simp [NDTForm.isNormalForm, NDTForm.isDT]) (by simp [hnfI]) (fun D hD => by
        have hDsz := (ndtDTms_bounds B).2 D hD; let E : DTForm n := .ite (.atom p) p D
        obtain ⟨hv0, hcf0, hseq0, _, hsz0⟩ := treeLDT_id_spec D [.atom p] []
        have hsp := (treeLDT_id D [.atom p] []).toTreeLNDT_spec
        have hDnf := dt_toNDT_isNormalForm D
        have hEnf := dt_toNDT_isNormalForm E
        let t1 := TreeLNDT.decR (.axId p ⟨[D.toNDT, .atom p], [.atom p]⟩)
          (treeLDT_id D [.atom p] []).toTreeLNDT (.atom p) D.toNDT p ⟨[D.toNDT, .atom p], [E.toNDT]⟩
        obtain ⟨u, hvu, hcfu, hau, hsequ, hszu⟩ :=
          treeLNDT_orList_right_lift ((ndtDTms (.ite A p B)).map DTForm.toNDT) E.toNDT [D.toNDT, .atom p] [] t1
            (List.mem_map_of_mem (List.mem_append_right _ (List.mem_map_of_mem hD)))
            (TreeLNDT.isValid_decR (by simp [TreeLNDT.isValid]) (hsp.2.1 hv0) List.mem_cons_self
              (by lndt_sub) (by lndt_sub)
              (by rw [hsp.1, hseq0]; intro X hX; simp [dtSeqToNDT,
                DTForm.toNDT] at hX; rcases hX with rfl | rfl <;> simp)
              (by rw [hsp.1, hseq0]; intro Y hY; simp [dtSeqToNDT] at hY; subst hY; exact List.mem_cons_self))
            (by simp only [t1, TreeLNDT.allForm, hsp.2.2.2.1, BDKSeq.allForm, List.all_cons,
              List.all_nil, NDTForm.isNormalForm, NDTForm.isDT, hDnf, hEnf, Bool.and_self])
            (fun Y hY => by obtain ⟨F, _, rfl⟩ := List.mem_map.mp hY; exact dt_toNDT_isNormalForm F)
            (by simp [hDnf, NDTForm.isNormalForm, NDTForm.isDT]) rfl rfl
        rw [← ndtNF_ite] at hsequ
        refine ⟨u, hvu, by rw [hcfu]; simp [t1, TreeLNDT.cutFree, hsp.2.2.1, hcf0], hau, hsequ, ?_⟩
        have hbl := prop4_5_br_lift A B p (D := D) (by omega)
        change _ ≤ 120 * M ^ 3 at hbl
        simp only [t1, E, TreeLNDT.size, hsp.2.2.2.2, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, NDTForm.size, DTForm.size_toNDT, DTForm.size, List.length_map, Nat.add_zero] at hsz0 hszu
        have h4 : 2 * D.size + 1 + 3 = 2 * D.size + 4 := by omega
        rw [h4] at hsz0
        have h3 : (((ndtDTms (.ite A p B)).map DTForm.toNDT).map NDTForm.size).sum +
            (ndtDTms (.ite A p B)).length + (D.size + 1) + 2 =
            (((ndtDTms (.ite A p B)).map DTForm.toNDT).map NDTForm.size).sum +
            (ndtDTms (.ite A p B)).length + D.size + 3 := by omega
        rw [h3] at hszu; omega)
  refine ⟨.struct u₀ ⟨[.atom p, ndtNF B], [ndtNF (.ite A p B)]⟩,
    TreeLNDT.isValid_struct hvu₀ (by rw [hsequ₀]; lndt_sub) (by rw [hsequ₀]; lndt_sub), hcfu₀,
    by simp only [TreeLNDT.allForm, hau₀, BDKSeq.allForm, List.all_cons, List.all_nil,
      NDTForm.isNormalForm, NDTForm.isDT, hnfB, hnfI, Bool.and_self], rfl, ?_⟩
  simp only [TreeLNDT.size, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    NDTForm.size, Nat.add_zero] at hszu₀ ⊢
  have hb := prop4_5_elim_bound (X := B) (by omega) hM4 (G := 1 + (ndtNF (.ite A p B)).size) (by omega)
    (Sextra := 1 + (ndtNF B).size + (ndtNF (.ite A p B)).size + 1) (by omega)
  omega

/-- **Proposition 4.5(a)–(d) (Buss–Das–Knop 2020):** Cut-free polynomial-size `Tree-LNDT_NF`
derivations of the four normal-form decision-tree introduction/elimination sequents for `A p B`. -/
theorem prop4_5_ite_rules {n : Nat} (A B : NDTForm n) (p : Lit n) :
    (∃ t : TreeLNDT n, t.isValid = true ∧ t.cutFree = true ∧
      t.allForm NDTForm.isNormalForm = true ∧
      t.sequent = ⟨[ndtNF (.ite A p B)], [ndtNF A, .atom p]⟩ ∧
      t.size ≤ 200 * (A.size + B.size + 2) ^ 4) ∧
    (∃ t : TreeLNDT n, t.isValid = true ∧ t.cutFree = true ∧
      t.allForm NDTForm.isNormalForm = true ∧
      t.sequent = ⟨[.atom p, ndtNF (.ite A p B)], [ndtNF B]⟩ ∧
      t.size ≤ 200 * (A.size + B.size + 2) ^ 4) ∧
    (∃ t : TreeLNDT n, t.isValid = true ∧ t.cutFree = true ∧
      t.allForm NDTForm.isNormalForm = true ∧
      t.sequent = ⟨[ndtNF A], [.atom p, ndtNF (.ite A p B)]⟩ ∧
      t.size ≤ 200 * (A.size + B.size + 2) ^ 4) ∧
    (∃ t : TreeLNDT n, t.isValid = true ∧ t.cutFree = true ∧
      t.allForm NDTForm.isNormalForm = true ∧
      t.sequent = ⟨[.atom p, ndtNF B], [ndtNF (.ite A p B)]⟩ ∧
      t.size ≤ 200 * (A.size + B.size + 2) ^ 4) :=
  ⟨prop4_5_ite_a A B p, prop4_5_ite_b A B p, prop4_5_ite_c A B p, prop4_5_ite_d A B p⟩

/-- **Proposition 4.5(e)–(g) (Buss–Das–Knop 2020):** Cut-free `Tree-LNDT_NF` disjunction rules on
normal forms `ndtNF (A ∨ B) = ndtNF A ∨ ndtNF B`. -/
theorem prop4_5_or_rules {n : Nat} (A B : NDTForm n) :
    (∃ t : TreeLNDT n, t.isValid = true ∧ t.cutFree = true ∧ t.allForm NDTForm.isNormalForm = true ∧
      t.sequent = ⟨[ndtNF A], [ndtNF (.or A B)]⟩ ∧ t.size ≤ 200 * (A.size + B.size + 2) ^ 4) ∧
    (∃ t : TreeLNDT n, t.isValid = true ∧ t.cutFree = true ∧ t.allForm NDTForm.isNormalForm = true ∧
      t.sequent = ⟨[ndtNF B], [ndtNF (.or A B)]⟩ ∧ t.size ≤ 200 * (A.size + B.size + 2) ^ 4) ∧
    (∃ t : TreeLNDT n, t.isValid = true ∧ t.cutFree = true ∧ t.allForm NDTForm.isNormalForm = true ∧
      t.sequent = ⟨[ndtNF (.or A B)], [ndtNF A, ndtNF B]⟩ ∧
      t.size ≤ 200 * (A.size + B.size + 2) ^ 4) := by
  have hid : ∀ X : NDTForm n, ∃ t : TreeLNDT n, t.isValid = true ∧ t.cutFree = true ∧
      t.allForm NDTForm.isNormalForm = true ∧ t.sequent = ⟨[ndtNF X], [ndtNF X]⟩ ∧
      t.size ≤ 80 * (X.size + 1) ^ 4 := fun X => by
    obtain ⟨u, hvu, hcfu, hau, hsequ, hszu⟩ :=
      treeLNDT_ndtNF_elim (60 * (X.size + 1) ^ 3) X [] [ndtNF X] rfl (by simp [ndtNF_isNormalForm])
        (fun D hD => by
          obtain ⟨t, hvt, hcft, hat, hseqt, hszt⟩ := treeLNDT_dt_to_ndtNF X D [] [] hD rfl rfl
          simp only [List.map_nil, List.sum_nil, Nat.add_zero, Nat.mul_zero, Nat.zero_mul] at hszt
          exact ⟨t, hvt, hcft, hat, hseqt, hszt⟩)
    refine ⟨u, hvu, hcfu, hau, hsequ, ?_⟩
    have hX := X.size_pos; have hszX := ndtNF_size_le X
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.zero_add, Nat.add_zero] at hszu
    have h1 : 60 * (X.size + 1) ^ 3 + 6 * X.size ^ 2 + 2 * (ndtNF X).size + 4 ≤
        75 * (X.size + 1) ^ 3 := by
      have : 16 * X.size ^ 2 + 4 ≤ 15 * (X.size + 1) ^ 3 := by nlinarith
      omega
    have h2 : X.size * (60 * (X.size + 1) ^ 3 + 6 * X.size ^ 2 + 2 * (ndtNF X).size + 4) ≤
        75 * (X.size + 1) ^ 4 := by
      have := Nat.mul_le_mul (show X.size ≤ X.size + 1 by omega) h1
      have : (X.size + 1) * (75 * (X.size + 1) ^ 3) = 75 * (X.size + 1) ^ 4 := by ring
      omega
    have : 5 * X.size ^ 2 + 2 ≤ 5 * (X.size + 1) ^ 4 := by nlinarith
    omega
  obtain ⟨tA, hvtA, hcftA, hatA, hseqA, hszA⟩ := hid A
  obtain ⟨tB, hvtB, hcftB, hatB, hseqB, hszB⟩ := hid B
  set M := A.size + B.size + 2
  have hA := A.size_pos; have hB := B.size_pos
  have hMA : (A.size + 1) ^ 4 ≤ M ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have hMB : (B.size + 1) ^ 4 ≤ M ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have hM24 : M ^ 2 ≤ M ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have hM4pos : 1 ≤ M ^ 4 := Nat.one_le_pow 4 M (by omega)
  have hnsA : (ndtNF A).size ≤ 5 * M ^ 2 :=
    Nat.le_trans (ndtNF_size_le A) (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left (by omega) 2))
  have hnsB : (ndtNF B).size ≤ 5 * M ^ 2 :=
    Nat.le_trans (ndtNF_size_le B) (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left (by omega) 2))
  have hnfA := ndtNF_isNormalForm A; have hnfB := ndtNF_isNormalForm B
  refine ⟨⟨.orR tA (ndtNF A) (ndtNF B) ⟨[ndtNF A], [ndtNF (.or A B)]⟩,
      TreeLNDT.isValid_orR hvtA (by rw [ndtNF_or]; exact List.mem_cons_self)
        (by rw [hseqA]; lndt_sub) (by rw [hseqA]; lndt_sub), hcftA,
      by simp only [TreeLNDT.allForm, hatA, BDKSeq.allForm, List.all_cons, List.all_nil, ndtNF_or,
        NDTForm.isNormalForm, hnfA, hnfB, Bool.and_self], rfl,
      by simp only [TreeLNDT.size, BDKSeq.size, ndtNF_or, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, NDTForm.size, Nat.add_zero]
         omega⟩,
    ⟨.orR tB (ndtNF A) (ndtNF B) ⟨[ndtNF B], [ndtNF (.or A B)]⟩,
      TreeLNDT.isValid_orR hvtB (by rw [ndtNF_or]; exact List.mem_cons_self)
        (by rw [hseqB]; lndt_sub) (by rw [hseqB]; lndt_sub), hcftB,
      by simp only [TreeLNDT.allForm, hatB, BDKSeq.allForm, List.all_cons, List.all_nil, ndtNF_or,
        NDTForm.isNormalForm, hnfA, hnfB, Bool.and_self], rfl,
      by simp only [TreeLNDT.size, BDKSeq.size, ndtNF_or, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, NDTForm.size, Nat.add_zero]
         omega⟩,
    ⟨.orL tA tB (ndtNF A) (ndtNF B) ⟨[ndtNF (.or A B)], [ndtNF A, ndtNF B]⟩,
      TreeLNDT.isValid_orL hvtA hvtB (by rw [ndtNF_or]; exact List.mem_cons_self)
        (by rw [hseqA]; lndt_sub) (by rw [hseqA]; lndt_sub)
        (by rw [hseqB]; lndt_sub) (by rw [hseqB]; lndt_sub),
      by simp [TreeLNDT.cutFree, hcftA, hcftB],
      by simp only [TreeLNDT.allForm, hatA, hatB, BDKSeq.allForm, List.all_cons, List.all_nil,
        ndtNF_or, NDTForm.isNormalForm, hnfA, hnfB, Bool.and_self], rfl,
      by simp only [TreeLNDT.size, BDKSeq.size, ndtNF_or, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, NDTForm.size, Nat.add_zero]
         omega⟩⟩

private theorem pow5_bin_sum {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (a + 1) ^ 5 + (b + 1) ^ 5 + (a + b + 2) ^ 4 ≤ (a + b + 2) ^ 5 := by
  set x := a + 1; set y := b + 1
  have hxy : a + b + 2 = x + y := by omega
  rw [hxy]
  set T1 := x ^ 4 * y; set T2 := x ^ 3 * y ^ 2; set T3 := x ^ 2 * y ^ 3; set T4 := x * y ^ 4
  have h5 : (x + y) ^ 5 = x ^ 5 + y ^ 5 + 5 * T1 + 10 * T2 + 10 * T3 + 5 * T4 := by
    simp only [T1, T2, T3, T4]; ring
  have h4 : (x + y) ^ 4 = x ^ 4 + 4 * (x ^ 3 * y) + 6 * (x ^ 2 * y ^ 2) + 4 * (x * y ^ 3) + y ^ 4 := by ring
  have hx4 : x ^ 4 ≤ T1 := Nat.le_mul_of_pos_right _ (by omega)
  have hy4 : y ^ 4 ≤ T4 := Nat.le_mul_of_pos_left _ (by omega)
  have hx3 : x ^ 3 * y ≤ T2 := Nat.mul_le_mul_left _ (pow_le_pow_one_right (by omega) (by decide : 1 ≤ 2))
  have hx2 : x ^ 2 * y ^ 2 ≤ T3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3))
  have hx1 : x * y ^ 3 ≤ T4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 4))
  omega

/-- Normal-form `Tree-LNDT_NF` equivalence between any normal-form formula `A` and `ndtNF A`. -/
theorem treeLNDT_nf_equiv_self {n : Nat} :
    ∀ A : NDTForm n, A.isNormalForm = true →
      (∃ t : TreeLNDT n, t.isValid = true ∧ t.allForm NDTForm.isNormalForm = true ∧
        t.sequent = ⟨[A], [ndtNF A]⟩ ∧ t.size ≤ 500 * (A.size + 1) ^ 5) ∧
      (∃ t : TreeLNDT n, t.isValid = true ∧ t.allForm NDTForm.isNormalForm = true ∧
        t.sequent = ⟨[ndtNF A], [A]⟩ ∧ t.size ≤ 500 * (A.size + 1) ^ 5) := by
  intro A; induction A with
  | const b =>
      intro _; cases b
      · exact ⟨⟨.axFalse ⟨[.const false], [.const false]⟩, by simp [TreeLNDT.isValid],
          by simp [TreeLNDT.allForm, BDKSeq.allForm, NDTForm.isNormalForm, NDTForm.isDT],
          by simp only [TreeLNDT.sequent, ndtNF_const], by simp [TreeLNDT.size, BDKSeq.size, NDTForm.size]⟩,
          ⟨.axFalse ⟨[.const false], [.const false]⟩, by simp [TreeLNDT.isValid],
          by simp [TreeLNDT.allForm, BDKSeq.allForm, NDTForm.isNormalForm, NDTForm.isDT],
          by simp only [TreeLNDT.sequent, ndtNF_const], by simp [TreeLNDT.size, BDKSeq.size, NDTForm.size]⟩⟩
      · exact ⟨⟨.axTrue ⟨[.const true], [.const true]⟩, by simp [TreeLNDT.isValid],
          by simp [TreeLNDT.allForm, BDKSeq.allForm, NDTForm.isNormalForm, NDTForm.isDT],
          by simp only [TreeLNDT.sequent, ndtNF_const], by simp [TreeLNDT.size, BDKSeq.size, NDTForm.size]⟩,
          ⟨.axTrue ⟨[.const true], [.const true]⟩, by simp [TreeLNDT.isValid],
          by simp [TreeLNDT.allForm, BDKSeq.allForm, NDTForm.isNormalForm, NDTForm.isDT],
          by simp only [TreeLNDT.sequent, ndtNF_const], by simp [TreeLNDT.size, BDKSeq.size, NDTForm.size]⟩⟩
  | atom p =>
      intro _
      exact ⟨⟨.axId p ⟨[.atom p], [.atom p]⟩, by simp [TreeLNDT.isValid],
        by simp [TreeLNDT.allForm, BDKSeq.allForm, NDTForm.isNormalForm, NDTForm.isDT],
        by simp only [TreeLNDT.sequent, ndtNF_atom], by simp [TreeLNDT.size, BDKSeq.size, NDTForm.size]⟩,
        ⟨.axId p ⟨[.atom p], [.atom p]⟩, by simp [TreeLNDT.isValid],
        by simp [TreeLNDT.allForm, BDKSeq.allForm, NDTForm.isNormalForm, NDTForm.isDT],
        by simp only [TreeLNDT.sequent, ndtNF_atom], by simp [TreeLNDT.size, BDKSeq.size, NDTForm.size]⟩⟩
  | ite A p B ihA ihB =>
      intro hnf; simp only [NDTForm.isNormalForm, NDTForm.isDT, Bool.and_eq_true] at hnf
      have hnfA := NDTForm.isNormalForm_of_isDT A hnf.1; have hnfB := NDTForm.isNormalForm_of_isDT B hnf.2
      obtain ⟨⟨fA, hvfA, hafA, hseqfA, hszfA⟩, ⟨bA, hvbA, habA, hseqbA, hszbA⟩⟩ := ihA hnfA
      obtain ⟨⟨fB, hvfB, hafB, hseqfB, hszfB⟩, ⟨bB, hvbB, habB, hseqbB, hszbB⟩⟩ := ihB hnfB
      obtain ⟨⟨g1, hvg1, _, hag1, hseqg1, hszg1⟩, ⟨g2, hvg2, _, hag2, hseqg2, hszg2⟩,
        ⟨g3, hvg3, _, hag3, hseqg3, hszg3⟩, ⟨g4, hvg4, _, hag4, hseqg4, hszg4⟩⟩ := prop4_5_ite_rules A B p
      have hnfI : (NDTForm.ite A p B).isNormalForm = true := by simp [NDTForm.isNormalForm, NDTForm.isDT, hnf.1, hnf.2]
      have h5 := pow5_bin_sum A.size_pos B.size_pos
      set N := A.size + B.size + 2
      have hNFI : (ndtNF (.ite A p B)).size ≤ 5 * N ^ 2 :=
        Nat.le_trans (ndtNF_size_le _) (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left (by simp [NDTForm.size, N]) 2))
      have hN24 : N ^ 2 ≤ N ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      have hN14 : N ≤ N ^ 4 := pow_le_pow_one_right (by omega) (by omega)
      refine ⟨?_, ?_⟩
      · let tL := TreeLNDT.cut fA g3 (ndtNF A) ⟨[A], [.atom p, ndtNF (.ite A p B)]⟩
        let tR := TreeLNDT.cut fB g4 (ndtNF B) ⟨[.atom p, B], [ndtNF (.ite A p B)]⟩
        refine ⟨.decL tL tR A B p ⟨[.ite A p B], [ndtNF (.ite A p B)]⟩,
          TreeLNDT.isValid_decL
            (TreeLNDT.isValid_cut hvfA hvg3 (by rw [hseqfA]; lndt_sub) (by rw [hseqfA]; lndt_sub)
              (by rw [hseqg3]; lndt_sub) (by rw [hseqg3]; lndt_sub))
            (TreeLNDT.isValid_cut hvfB hvg4 (by rw [hseqfB]; lndt_sub) (by rw [hseqfB]; lndt_sub)
              (by rw [hseqg4]; lndt_sub) (by rw [hseqg4]; lndt_sub))
            List.mem_cons_self
            (by dsimp only [tL]; lndt_sub) (by dsimp only [tL]; lndt_sub)
            (by dsimp only [tR]; lndt_sub) (by dsimp only [tR]; lndt_sub),
          by simp [tL, tR, TreeLNDT.allForm, hafA, hafB, hag3, hag4, BDKSeq.allForm,
            NDTForm.isNormalForm, NDTForm.isDT, hnf.1, hnf.2, hnfA, hnfB, ndtNF_isNormalForm],
          rfl, ?_⟩
        simp only [tL, tR, TreeLNDT.size, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          NDTForm.size]
        change fA.size + g3.size + _ + (fB.size + g4.size + _) + _ ≤ 500 * N ^ 5; omega
      · let tL := TreeLNDT.cut g1 bA (ndtNF A) ⟨[ndtNF (.ite A p B)], [A, .atom p]⟩
        let tR := TreeLNDT.cut g2 bB (ndtNF B) ⟨[.atom p, ndtNF (.ite A p B)], [B]⟩
        refine ⟨.decR tL tR A B p ⟨[ndtNF (.ite A p B)], [.ite A p B]⟩,
          TreeLNDT.isValid_decR
            (TreeLNDT.isValid_cut hvg1 hvbA (by rw [hseqg1]; lndt_sub) (by rw [hseqg1]; lndt_sub)
              (by rw [hseqbA]; lndt_sub) (by rw [hseqbA]; lndt_sub))
            (TreeLNDT.isValid_cut hvg2 hvbB (by rw [hseqg2]; lndt_sub) (by rw [hseqg2]; lndt_sub)
              (by rw [hseqbB]; lndt_sub) (by rw [hseqbB]; lndt_sub))
            List.mem_cons_self
            (by dsimp only [tL]; lndt_sub) (by dsimp only [tL]; lndt_sub)
            (by dsimp only [tR]; lndt_sub) (by dsimp only [tR]; lndt_sub),
          by simp [tL, tR, TreeLNDT.allForm, habA, habB, hag1, hag2, BDKSeq.allForm,
            NDTForm.isNormalForm, NDTForm.isDT, hnf.1, hnf.2, hnfA, hnfB, ndtNF_isNormalForm],
          rfl, ?_⟩
        simp only [tL, tR, TreeLNDT.size, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          NDTForm.size]
        change g1.size + bA.size + _ + (g2.size + bB.size + _) + _ ≤ 500 * N ^ 5; omega
  | or A B ihA ihB =>
      intro hnf; simp only [NDTForm.isNormalForm, Bool.and_eq_true] at hnf
      obtain ⟨⟨fA, hvfA, hafA, hseqfA, hszfA⟩, ⟨bA, hvbA, habA, hseqbA, hszbA⟩⟩ := ihA hnf.1
      obtain ⟨⟨fB, hvfB, hafB, hseqfB, hszfB⟩, ⟨bB, hvbB, habB, hseqbB, hszbB⟩⟩ := ihB hnf.2
      have h5 := pow5_bin_sum A.size_pos B.size_pos; set N := A.size + B.size + 2
      have hN24 : N ^ 2 ≤ N ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      have hN14 : N ≤ N ^ 4 := pow_le_pow_one_right (by omega) (by omega)
      have hnsA : (ndtNF A).size ≤ 5 * N ^ 2 :=
        Nat.le_trans (ndtNF_size_le A) (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left (by omega) 2))
      have hnsB : (ndtNF B).size ≤ 5 * N ^ 2 :=
        Nat.le_trans (ndtNF_size_le B) (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left (by omega) 2))
      refine ⟨?_, ?_⟩
      · refine ⟨.orL (.orR fA (ndtNF A) (ndtNF B) ⟨[A], [ndtNF (.or A B)]⟩)
            (.orR fB (ndtNF A) (ndtNF B) ⟨[B], [ndtNF (.or A B)]⟩) A B ⟨[.or A B], [ndtNF (.or A B)]⟩,
          TreeLNDT.isValid_orL
            (TreeLNDT.isValid_orR hvfA (by rw [ndtNF_or]; exact List.mem_cons_self)
              (by rw [hseqfA]; lndt_sub) (by rw [hseqfA]; lndt_sub))
            (TreeLNDT.isValid_orR hvfB (by rw [ndtNF_or]; exact List.mem_cons_self)
              (by rw [hseqfB]; lndt_sub) (by rw [hseqfB]; lndt_sub))
            List.mem_cons_self (by lndt_sub) (by lndt_sub) (by lndt_sub) (by lndt_sub),
          by simp only [TreeLNDT.allForm, hafA, hafB, BDKSeq.allForm, List.all_cons, List.all_nil,
            ndtNF_or, NDTForm.isNormalForm, hnf.1, hnf.2, ndtNF_isNormalForm, Bool.and_self],
          rfl, ?_⟩
        simp only [TreeLNDT.size, BDKSeq.size, ndtNF_or, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, NDTForm.size, Nat.add_zero]
        change fA.size + _ + (fB.size + _) + _ ≤ 500 * N ^ 5; omega
      · refine ⟨.orL (.orR bA A B ⟨[ndtNF A], [.or A B]⟩) (.orR bB A B ⟨[ndtNF B], [.or A B]⟩)
            (ndtNF A) (ndtNF B) ⟨[ndtNF (.or A B)], [.or A B]⟩,
          TreeLNDT.isValid_orL
            (TreeLNDT.isValid_orR hvbA List.mem_cons_self
              (by rw [hseqbA]; lndt_sub) (by rw [hseqbA]; lndt_sub))
            (TreeLNDT.isValid_orR hvbB List.mem_cons_self
              (by rw [hseqbB]; lndt_sub) (by rw [hseqbB]; lndt_sub))
            (by rw [ndtNF_or]; exact List.mem_cons_self)
            (by lndt_sub) (by lndt_sub) (by lndt_sub) (by lndt_sub),
          by simp only [TreeLNDT.allForm, habA, habB, BDKSeq.allForm, List.all_cons, List.all_nil,
            ndtNF_or, NDTForm.isNormalForm, hnf.1, hnf.2, ndtNF_isNormalForm, Bool.and_self],
          rfl, ?_⟩
        simp only [TreeLNDT.size, BDKSeq.size, ndtNF_or, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, NDTForm.size, Nat.add_zero]
        change bA.size + _ + (bB.size + _) + _ ≤ 500 * N ^ 5; omega

end NdtNFIrred

/-- Map every formula in an `NDTForm` sequent through `ndtNF`. -/
def seqNDTNF {n : Nat} (S : BDKSeq (NDTForm n)) : BDKSeq (NDTForm n) :=
  ⟨S.ant.map ndtNF, S.suc.map ndtNF⟩

/-- Every formula in `seqNDTNF S` is in normal form. -/
theorem seqNDTNF_isNormalForm {n : Nat} (S : BDKSeq (NDTForm n)) :
    (seqNDTNF S).allForm NDTForm.isNormalForm = true := by
  simp [seqNDTNF, BDKSeq.allForm, ndtNF_isNormalForm]

/-- Quadratic size bound on `seqNDTNF S`. -/
theorem seqNDTNF_size_le {n : Nat} (S : BDKSeq (NDTForm n)) :
    (seqNDTNF S).size NDTForm.size ≤ 5 * (S.size NDTForm.size) ^ 2 := by
  have hsum : ∀ xs : List (NDTForm n),
      ((xs.map ndtNF).map NDTForm.size).sum ≤ 5 * ((xs.map NDTForm.size).sum) ^ 2 := by
    intro xs; induction xs with
    | nil => simp
    | cons x xs ih =>
        have hx := ndtNF_size_le x
        simp only [List.map_cons, List.sum_cons]
        have hexp : (x.size + (xs.map NDTForm.size).sum) ^ 2 =
            x.size ^ 2 + 2 * x.size * (xs.map NDTForm.size).sum + (xs.map NDTForm.size).sum ^ 2 := by
          ring
        omega
  have ha := hsum S.ant; have hs := hsum S.suc
  simp only [seqNDTNF, BDKSeq.size]
  have hexp : ((S.ant.map NDTForm.size).sum + (S.suc.map NDTForm.size).sum + 1) ^ 2 =
      (S.ant.map NDTForm.size).sum ^ 2 + (S.suc.map NDTForm.size).sum ^ 2 +
      2 * (S.ant.map NDTForm.size).sum * (S.suc.map NDTForm.size).sum +
      2 * (S.ant.map NDTForm.size).sum + 2 * (S.suc.map NDTForm.size).sum + 1 := by ring
  omega

/-- Translate any valid `TreeLNDT` into a normal-form `TreeLNDT` of `seqNDTNF t.sequent`. -/
theorem treeLNDT_to_NF_core {n : Nat} :
    ∀ t : TreeLNDT n, t.isValid = true →
      ∃ u : TreeLNDT n, u.isValid = true ∧ u.allForm NDTForm.isNormalForm = true ∧
        u.sequent = seqNDTNF t.sequent ∧ u.size ≤ 500 * (t.size + 1) ^ 4 := by
  have hun : ∀ (a c : Nat), 1 ≤ c → 500 * (a + 1) ^ 4 + 5 * c ^ 2 ≤ 500 * (a + c + 1) ^ 4 := by
    intro a c hc
    have hexp : (a + c + 1) ^ 4 = (a + 1) ^ 4 + 4 * (a + 1) ^ 3 * c + 6 * (a + 1) ^ 2 * c ^ 2 +
        4 * (a + 1) * c ^ 3 + c ^ 4 := by ring
    have : c ^ 2 ≤ c ^ 4 := Nat.pow_le_pow_right hc (by omega); omega
  intro t; induction t with
  | axId p S =>
      intro hv; simp only [TreeLNDT.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      refine ⟨.axId p (seqNDTNF S), ?_, seqNDTNF_isNormalForm S, rfl,
        by have := seqNDTNF_size_le S; have := S.size_pos NDTForm.size; simp only [TreeLNDT.size]; nlinarith⟩
      simp only [TreeLNDT.isValid, seqNDTNF, Bool.and_eq_true]
      exact ⟨decide_eq_true (by simpa only [ndtNF_atom] using List.mem_map_of_mem (f := ndtNF) hv.1),
        decide_eq_true (by simpa only [ndtNF_atom] using List.mem_map_of_mem (f := ndtNF) hv.2)⟩
  | axEM p S =>
      intro hv; simp only [TreeLNDT.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      refine ⟨.axEM p (seqNDTNF S), ?_, seqNDTNF_isNormalForm S, rfl,
        by have := seqNDTNF_size_le S; have := S.size_pos NDTForm.size; simp only [TreeLNDT.size]; nlinarith⟩
      simp only [TreeLNDT.isValid, seqNDTNF, Bool.and_eq_true]
      exact ⟨decide_eq_true (by simpa only [ndtNF_atom] using List.mem_map_of_mem (f := ndtNF) hv.1),
        decide_eq_true (by simpa only [ndtNF_atom] using List.mem_map_of_mem (f := ndtNF) hv.2)⟩
  | axContra p S =>
      intro hv; simp only [TreeLNDT.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      refine ⟨.axContra p (seqNDTNF S), ?_, seqNDTNF_isNormalForm S, rfl,
        by have := seqNDTNF_size_le S; have := S.size_pos NDTForm.size; simp only [TreeLNDT.size]; nlinarith⟩
      simp only [TreeLNDT.isValid, seqNDTNF, Bool.and_eq_true]
      exact ⟨decide_eq_true (by simpa only [ndtNF_atom] using List.mem_map_of_mem (f := ndtNF) hv.1),
        decide_eq_true (by simpa only [ndtNF_atom] using List.mem_map_of_mem (f := ndtNF) hv.2)⟩
  | axFalse S =>
      intro hv; simp only [TreeLNDT.isValid, decide_eq_true_eq] at hv
      refine ⟨.axFalse (seqNDTNF S),
        by simp only [TreeLNDT.isValid, seqNDTNF]
           exact decide_eq_true (by simpa only [ndtNF_const] using List.mem_map_of_mem (f := ndtNF) hv),
        seqNDTNF_isNormalForm S, rfl,
        by have := seqNDTNF_size_le S; have := S.size_pos NDTForm.size; simp only [TreeLNDT.size]; nlinarith⟩
  | axTrue S =>
      intro hv; simp only [TreeLNDT.isValid, decide_eq_true_eq] at hv
      refine ⟨.axTrue (seqNDTNF S),
        by simp only [TreeLNDT.isValid, seqNDTNF]
           exact decide_eq_true (by simpa only [ndtNF_const] using List.mem_map_of_mem (f := ndtNF) hv),
        seqNDTNF_isNormalForm S, rfl,
        by have := seqNDTNF_size_le S; have := S.size_pos NDTForm.size; simp only [TreeLNDT.size]; nlinarith⟩
  | struct t S ih =>
      intro hv; simp only [TreeLNDT.isValid, Bool.and_eq_true] at hv
      obtain ⟨u, hvu, hau, hsequ, hszu⟩ := ih hv.1.1
      refine ⟨.struct u (seqNDTNF S),
        by simp only [TreeLNDT.isValid, hvu, hsequ, seqNDTNF, Bool.and_eq_true]
           exact ⟨⟨trivial, listSubBool_map ndtNF hv.1.2⟩, listSubBool_map ndtNF hv.2⟩,
        by simp [TreeLNDT.allForm, hau, seqNDTNF_isNormalForm], rfl,
        by have := seqNDTNF_size_le S; have :=
          hun t.size (S.size NDTForm.size) (S.size_pos _); simp only [TreeLNDT.size]; omega⟩
  | orR t A B S ih =>
      intro hv; simp only [TreeLNDT.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨u, hvu, hau, hsequ, hszu⟩ := ih hv.1.1.1
      refine ⟨.orR u (ndtNF A) (ndtNF B) (seqNDTNF S),
        by simp only [TreeLNDT.isValid, hvu, hsequ, seqNDTNF, Bool.and_eq_true]
           exact ⟨⟨⟨trivial,
             decide_eq_true (by simpa only [ndtNF_or] using List.mem_map_of_mem (f := ndtNF) hv.1.1.2)⟩,
             listSubBool_map ndtNF hv.1.2⟩,
             by simpa only [List.map_cons] using listSubBool_map ndtNF hv.2⟩,
        by simp [TreeLNDT.allForm, hau, seqNDTNF_isNormalForm], rfl,
        by have := seqNDTNF_size_le S; have :=
          hun t.size (S.size NDTForm.size) (S.size_pos _); simp only [TreeLNDT.size]; omega⟩
  | cut t₁ t₂ A S ih₁ ih₂ =>
      intro hv; simp only [TreeLNDT.isValid, Bool.and_eq_true] at hv
      obtain ⟨u₁, hvu₁, hau₁, hsequ₁, hszu₁⟩ := ih₁ hv.1.1.1.1.1
      obtain ⟨u₂, hvu₂, hau₂, hsequ₂, hszu₂⟩ := ih₂ hv.1.1.1.1.2
      refine ⟨.cut u₁ u₂ (ndtNF A) (seqNDTNF S),
        by simp only [TreeLNDT.isValid, hvu₁, hvu₂, hsequ₁, hsequ₂, seqNDTNF, Bool.and_eq_true]
           exact ⟨⟨⟨⟨⟨trivial, trivial⟩, listSubBool_map ndtNF hv.1.1.1.2⟩,
             by simpa only [List.map_cons] using listSubBool_map ndtNF hv.1.1.2⟩,
             by simpa only [List.map_cons] using listSubBool_map ndtNF hv.1.2⟩, listSubBool_map ndtNF hv.2⟩,
        by simp [TreeLNDT.allForm, hau₁, hau₂, seqNDTNF_isNormalForm], rfl,
        by have := seqNDTNF_size_le S; have := pow4_bin_step_le t₁.size_pos t₂.size_pos (S.size_pos NDTForm.size)
           simp only [TreeLNDT.size]; omega⟩
  | orL t₁ t₂ A B S ih₁ ih₂ =>
      intro hv; simp only [TreeLNDT.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨u₁, hvu₁, hau₁, hsequ₁, hszu₁⟩ := ih₁ hv.1.1.1.1.1.1
      obtain ⟨u₂, hvu₂, hau₂, hsequ₂, hszu₂⟩ := ih₂ hv.1.1.1.1.1.2
      refine ⟨.orL u₁ u₂ (ndtNF A) (ndtNF B) (seqNDTNF S),
        by simp only [TreeLNDT.isValid, hvu₁, hvu₂, hsequ₁, hsequ₂, seqNDTNF, Bool.and_eq_true]
           exact ⟨⟨⟨⟨⟨⟨trivial, trivial⟩,
             decide_eq_true (by simpa only [ndtNF_or] using List.mem_map_of_mem (f := ndtNF) hv.1.1.1.1.2)⟩,
             by simpa only [List.map_cons] using listSubBool_map ndtNF hv.1.1.1.2⟩,
             listSubBool_map ndtNF hv.1.1.2⟩, by simpa only [List.map_cons] using listSubBool_map ndtNF hv.1.2⟩,
             listSubBool_map ndtNF hv.2⟩,
        by simp [TreeLNDT.allForm, hau₁, hau₂, seqNDTNF_isNormalForm], rfl,
        by have := seqNDTNF_size_le S; have := pow4_bin_step_le t₁.size_pos t₂.size_pos (S.size_pos NDTForm.size)
           simp only [TreeLNDT.size]; omega⟩
  | decL t₁ t₂ A B p S ih₁ ih₂ =>
      intro hv; simp only [TreeLNDT.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨u₁, hvu₁, hau₁, hsequ₁, hszu₁⟩ := ih₁ hv.1.1.1.1.1.1
      obtain ⟨u₂, hvu₂, hau₂, hsequ₂, hszu₂⟩ := ih₂ hv.1.1.1.1.1.2
      obtain ⟨⟨g1, hvg1, _, hag1, hseqg1, hszg1⟩, ⟨g2, hvg2, _, hag2, hseqg2, hszg2⟩, _, _⟩ := prop4_5_ite_rules A B p
      have hImem : ndtNF (.ite A p B) ∈ (seqNDTNF S).ant := List.mem_map_of_mem hv.1.1.1.1.2
      let m₁ : BDKSeq (NDTForm n) := ⟨(seqNDTNF S).ant, .atom p :: (seqNDTNF S).suc⟩
      let m₂ : BDKSeq (NDTForm n) := ⟨.atom p :: (seqNDTNF S).ant, (seqNDTNF S).suc⟩
      let c₁ := TreeLNDT.cut g1 u₁ (ndtNF A) m₁; let c₂ := TreeLNDT.cut g2 u₂ (ndtNF B) m₂
      refine ⟨.cut c₁ c₂ (.atom p) (seqNDTNF S), ?_, ?_, rfl, ?_⟩
      · exact TreeLNDT.isValid_cut
          (TreeLNDT.isValid_cut hvg1 hvu₁
            (by rw [hseqg1]; intro X hX; obtain rfl := List.mem_singleton.mp hX; exact hImem)
            (by rw [hseqg1]; intro Y hY; simp only [List.mem_cons, List.not_mem_nil, or_false] at hY
                rcases hY with rfl | rfl
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ List.mem_cons_self)
            (by rw [hsequ₁]; intro X hX; obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
                rcases List.mem_cons.mp (listSubBool_eq_true_iff.mp hv.1.1.1.2 Y hY) with rfl | hYa
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hYa))
            (by rw [hsequ₁]; intro Y hY; obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hY
                rcases List.mem_cons.mp (listSubBool_eq_true_iff.mp hv.1.1.2 Z hZ) with rfl | hZs
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hZs)))
          (TreeLNDT.isValid_cut hvg2 hvu₂
            (by rw [hseqg2]; intro X hX; simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
                rcases hX with rfl | rfl
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ hImem)
            (by rw [hseqg2]; intro Y hY; obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
            (by rw [hsequ₂]; intro X hX; obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
                rcases List.mem_cons.mp (listSubBool_eq_true_iff.mp hv.1.2 Y hY) with rfl | hY'
                · exact List.mem_cons_of_mem _ List.mem_cons_self
                · rcases List.mem_cons.mp hY' with rfl | hYa
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hYa)))
            (by rw [hsequ₂]; intro Y hY; obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hY
                exact List.mem_map_of_mem (listSubBool_eq_true_iff.mp hv.2 Z hZ)))
          (by dsimp only [c₁, m₁]; lndt_sub) (by dsimp only [c₁, m₁]; lndt_sub)
          (by dsimp only [c₂, m₂]; lndt_sub) (by dsimp only [c₂, m₂]; lndt_sub)
      · have hS := seqNDTNF_isNormalForm S
        simp only [BDKSeq.allForm, Bool.and_eq_true] at hS
        simp only [c₁, c₂, m₁, m₂, TreeLNDT.allForm, hag1, hag2, hau₁, hau₂, BDKSeq.allForm,
          List.all_cons, NDTForm.isNormalForm, NDTForm.isDT, hS.1, hS.2, Bool.and_self]
      · have hS := seqNDTNF_size_le S
        have hIsz : A.size + B.size + 2 ≤ S.size NDTForm.size + 1 := by
          have := mem_sz_le_sum NDTForm.size hv.1.1.1.1.2; simp only [NDTForm.size, BDKSeq.size] at this ⊢; omega
        have hM4 : (A.size + B.size + 2) ^ 4 ≤ (S.size NDTForm.size + 1) ^ 4 := Nat.pow_le_pow_left hIsz 4
        have h4 := pow4_bin_step_le t₁.size_pos t₂.size_pos (S.size_pos NDTForm.size)
        have hm1sz : m₁.size NDTForm.size = (seqNDTNF S).size NDTForm.size + 1 := by
          simp only [m₁, BDKSeq.size, List.map_cons, List.sum_cons, NDTForm.size]; omega
        have hm2sz : m₂.size NDTForm.size = (seqNDTNF S).size NDTForm.size + 1 := by
          simp only [m₂, BDKSeq.size, List.map_cons, List.sum_cons, NDTForm.size]; omega
        simp only [c₁, c₂, TreeLNDT.size, hm1sz, hm2sz]; omega
  | decR t₁ t₂ A B p S ih₁ ih₂ =>
      intro hv; simp only [TreeLNDT.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨u₁, hvu₁, hau₁, hsequ₁, hszu₁⟩ := ih₁ hv.1.1.1.1.1.1
      obtain ⟨u₂, hvu₂, hau₂, hsequ₂, hszu₂⟩ := ih₂ hv.1.1.1.1.1.2
      obtain ⟨_, _, ⟨g3, hvg3, _, hag3, hseqg3, hszg3⟩, ⟨g4, hvg4, _, hag4, hseqg4, hszg4⟩⟩ := prop4_5_ite_rules A B p
      have hImem : ndtNF (.ite A p B) ∈ (seqNDTNF S).suc := List.mem_map_of_mem hv.1.1.1.1.2
      let m₁ : BDKSeq (NDTForm n) := ⟨(seqNDTNF S).ant, .atom p :: (seqNDTNF S).suc⟩
      let m₂ : BDKSeq (NDTForm n) := ⟨.atom p :: (seqNDTNF S).ant, (seqNDTNF S).suc⟩
      let c₁ := TreeLNDT.cut u₁ g3 (ndtNF A) m₁; let c₂ := TreeLNDT.cut u₂ g4 (ndtNF B) m₂
      refine ⟨.cut c₁ c₂ (.atom p) (seqNDTNF S), ?_, ?_, rfl, ?_⟩
      · exact TreeLNDT.isValid_cut
          (TreeLNDT.isValid_cut hvu₁ hvg3
            (by rw [hsequ₁]; intro X hX; obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
                exact List.mem_map_of_mem (listSubBool_eq_true_iff.mp hv.1.1.1.2 Y hY))
            (by rw [hsequ₁]; intro Y hY; obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hY
                rcases List.mem_cons.mp (listSubBool_eq_true_iff.mp hv.1.1.2 Z hZ) with rfl | hZ'
                · exact List.mem_cons_self
                · rcases List.mem_cons.mp hZ' with rfl | hZs
                  · exact List.mem_cons_of_mem _ List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hZs)))
            (by rw [hseqg3]; intro X hX; obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
            (by rw [hseqg3]; intro Y hY; simp only [List.mem_cons, List.not_mem_nil, or_false] at hY
                rcases hY with rfl | rfl
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ hImem))
          (TreeLNDT.isValid_cut hvu₂ hvg4
            (by rw [hsequ₂]; intro X hX; obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
                rcases List.mem_cons.mp (listSubBool_eq_true_iff.mp hv.1.2 Y hY) with rfl | hYa
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hYa))
            (by rw [hsequ₂]; intro Y hY; obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hY
                rcases List.mem_cons.mp (listSubBool_eq_true_iff.mp hv.2 Z hZ) with rfl | hZs
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hZs))
            (by rw [hseqg4]; intro X hX; simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
                rcases hX with rfl | rfl
                · exact List.mem_cons_of_mem _ List.mem_cons_self
                · exact List.mem_cons_self)
            (by rw [hseqg4]; intro Y hY; obtain rfl := List.mem_singleton.mp hY; exact hImem))
          (by dsimp only [c₁, m₁]; lndt_sub) (by dsimp only [c₁, m₁]; lndt_sub)
          (by dsimp only [c₂, m₂]; lndt_sub) (by dsimp only [c₂, m₂]; lndt_sub)
      · have hS := seqNDTNF_isNormalForm S
        simp only [BDKSeq.allForm, Bool.and_eq_true] at hS
        simp only [c₁, c₂, m₁, m₂, TreeLNDT.allForm, hag3, hag4, hau₁, hau₂, BDKSeq.allForm,
          List.all_cons, NDTForm.isNormalForm, NDTForm.isDT, hS.1, hS.2, Bool.and_self]
      · have hS := seqNDTNF_size_le S
        have hIsz : A.size + B.size + 2 ≤ S.size NDTForm.size + 1 := by
          have := mem_sz_le_sum NDTForm.size hv.1.1.1.1.2; simp only [NDTForm.size, BDKSeq.size] at this ⊢; omega
        have hM4 : (A.size + B.size + 2) ^ 4 ≤ (S.size NDTForm.size + 1) ^ 4 := Nat.pow_le_pow_left hIsz 4
        have h4 := pow4_bin_step_le t₁.size_pos t₂.size_pos (S.size_pos NDTForm.size)
        have hm1sz : m₁.size NDTForm.size = (seqNDTNF S).size NDTForm.size + 1 := by
          simp only [m₁, BDKSeq.size, List.map_cons, List.sum_cons, NDTForm.size]; omega
        have hm2sz : m₂.size NDTForm.size = (seqNDTNF S).size NDTForm.size + 1 := by
          simp only [m₂, BDKSeq.size, List.map_cons, List.sum_cons, NDTForm.size]; omega
        simp only [c₁, c₂, TreeLNDT.size, hm1sz, hm2sz]; omega

/-- Generic size step for discharging `xs.map ndtNF` back to `xs` on the antecedent side. -/
private theorem discharge_nf_step {x0 a g d fsz sumNF : Nat} (ha : 1 ≤ a) (hfsz : fsz ≤ 500 * (a + 1) ^ 5)
    (hsum : sumNF ≤ 5 * (x0 + 1) ^ 2) (k : Nat) :
    fsz + (sumNF + a + g + d + 1) + (x0 + a + g + d + 1) +
    k * (500 * (x0 + 1) ^ 5 + 10 * (x0 + 1) ^ 2 + 2 * (a + g) + 2 * d + 4) ≤
    (k + 1) * (500 * (a + x0 + 1) ^ 5 + 10 * (a + x0 + 1) ^ 2 + 2 * g + 2 * d + 4) := by
  have h5 := pow5_step_le (x := x0) ha
  have hcomm : x0 + a + 1 = a + x0 + 1 := by omega
  rw [hcomm] at h5
  have h2 : (x0 + 1) ^ 2 ≤ (a + x0 + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h5a : (a + 1) ^ 5 ≤ (a + x0 + 1) ^ 5 := Nat.pow_le_pow_left (by omega) 5
  have hmul : k * (500 * (x0 + 1) ^ 5 + 10 * (x0 + 1) ^ 2 + 2 * (a + g) + 2 * d + 4) ≤
      k * (500 * (a + x0 + 1) ^ 5 + 10 * (a + x0 + 1) ^ 2 + 2 * g + 2 * d + 4) :=
    Nat.mul_le_mul_left k (by omega)
  have hlin : x0 + 2 * a ≤ 5 * (a + x0 + 1) ^ 2 := by nlinarith
  have hadd : (k + 1) * (500 * (a + x0 + 1) ^ 5 + 10 * (a + x0 + 1) ^ 2 + 2 * g + 2 * d + 4) =
      k * (500 * (a + x0 + 1) ^ 5 + 10 * (a + x0 + 1) ^ 2 + 2 * g + 2 * d + 4) +
      (500 * (a + x0 + 1) ^ 5 + 10 * (a + x0 + 1) ^ 2 + 2 * g + 2 * d + 4) := by ring
  omega

/-- Generic size step for discharging `ys.map ndtNF` back to `ys` on the succedent side. -/
private theorem discharge_nf_step_suc {x0 a g d fsz sumNF : Nat} (ha : 1 ≤ a) (hfsz : fsz ≤ 500 * (a + 1) ^ 5)
    (hsum : sumNF ≤ 5 * (x0 + 1) ^ 2) (k : Nat) :
    fsz + (sumNF + a + g + d + 1) + (x0 + a + g + d + 1) +
    k * (500 * (x0 + 1) ^ 5 + 10 * (x0 + 1) ^ 2 + 2 * g + 2 * (a + d) + 4) ≤
    (k + 1) * (500 * (a + x0 + 1) ^ 5 + 10 * (a + x0 + 1) ^ 2 + 2 * g + 2 * d + 4) := by
  have h := discharge_nf_step (x0 := x0) (a := a) (g := g) (d := d) ha hfsz hsum k
  have heq : 500 * (x0 + 1) ^ 5 + 10 * (x0 + 1) ^ 2 + 2 * (a + g) + 2 * d + 4 =
      500 * (x0 + 1) ^ 5 + 10 * (x0 + 1) ^ 2 + 2 * g + 2 * (a + d) + 4 := by omega
  rwa [heq] at h

/-- Generic final arithmetic bound for Theorem 4.6 (both Tree and DAG). -/
private theorem thm4_6_final_bound {n : Nat} {goal : BDKSeq (NDTForm n)} {P0 S1 : Nat}
    (hgoal : goal.size NDTForm.size ≤ P0) (hP0 : 1 ≤ P0) :
    let S := P0 + 1
    goal.ant.length * (500 * ((goal.ant.map NDTForm.size).sum + 1) ^ 5 +
      10 * ((goal.ant.map NDTForm.size).sum + 1) ^ 2 + 2 * ((goal.suc.map ndtNF).map NDTForm.size).sum + 4) +
    goal.suc.length * (500 * ((goal.suc.map NDTForm.size).sum + 1) ^ 5 +
      10 * ((goal.suc.map NDTForm.size).sum + 1) ^ 2 + 2 * (goal.ant.map NDTForm.size).sum + 4) + S1 ≤
    1100 * S ^ 6 + S1 := by
  intro S
  have hSp : 2 ≤ S := by omega
  have hant : (goal.ant.map NDTForm.size).sum ≤ P0 := by simp only [BDKSeq.size] at hgoal; omega
  have hsuc : (goal.suc.map NDTForm.size).sum ≤ P0 := by simp only [BDKSeq.size] at hgoal; omega
  have hsnf : ((goal.suc.map ndtNF).map NDTForm.size).sum ≤ 5 * S ^ 2 := by
    have h1 := seqNDTNF_size_le ⟨goal.suc, []⟩
    simp only [seqNDTNF, BDKSeq.size, List.map_nil, List.sum_nil, Nat.add_zero] at h1
    have := Nat.pow_le_pow_left (show (goal.suc.map NDTForm.size).sum + 1 ≤ S by omega) 2; omega
  have hS25 : S ^ 2 ≤ S ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have hS15 : S ≤ S ^ 5 := pow_le_pow_one_right (by omega) (by omega)
  have h1 : goal.ant.length * (500 * ((goal.ant.map NDTForm.size).sum + 1) ^ 5 +
      10 * ((goal.ant.map NDTForm.size).sum + 1) ^ 2 + 2 * ((goal.suc.map ndtNF).map NDTForm.size).sum + 4) ≤
      550 * S ^ 6 := by
    have hL : goal.ant.length ≤ S := by have := len_le_sum_sz NDTForm.size NDTForm.size_pos goal.ant; omega
    have h5 := Nat.pow_le_pow_left (show (goal.ant.map NDTForm.size).sum + 1 ≤ S by omega) 5
    have h2 := Nat.pow_le_pow_left (show (goal.ant.map NDTForm.size).sum + 1 ≤ S by omega) 2
    calc goal.ant.length * _ ≤ S * (550 * S ^ 5) := Nat.mul_le_mul hL (by omega)
      _ = 550 * S ^ 6 := by ring
  have h2 : goal.suc.length * (500 * ((goal.suc.map NDTForm.size).sum + 1) ^ 5 +
      10 * ((goal.suc.map NDTForm.size).sum + 1) ^ 2 + 2 * (goal.ant.map NDTForm.size).sum + 4) ≤
      550 * S ^ 6 := by
    have hL : goal.suc.length ≤ S := by have := len_le_sum_sz NDTForm.size NDTForm.size_pos goal.suc; omega
    have h5 := Nat.pow_le_pow_left (show (goal.suc.map NDTForm.size).sum + 1 ≤ S by omega) 5
    have h2' := Nat.pow_le_pow_left (show (goal.suc.map NDTForm.size).sum + 1 ≤ S by omega) 2
    calc goal.suc.length * _ ≤ S * (550 * S ^ 5) := Nat.mul_le_mul hL (by omega)
      _ = 550 * S ^ 6 := by ring
  omega

/-- **Theorem 4.6(a) (Buss–Das–Knop 2020): `Tree-LNDT ≤_p Tree-LNDT_NF`.** -/
theorem treeLNDT_to_NF {n : Nat} (t : TreeLNDT n) (hv : t.isValid = true)
    (hnf : t.sequent.allForm NDTForm.isNormalForm = true) :
    ∃ u : TreeLNDT n, u.isValid = true ∧ u.allForm NDTForm.isNormalForm = true ∧
      u.sequent = t.sequent ∧ u.size ≤ 1600 * (t.size + 1) ^ 6 := by
  have hda : ∀ (xs Γ Δ : List (NDTForm n)) (w : TreeLNDT n),
      w.isValid = true → w.allForm NDTForm.isNormalForm = true →
      xs.all NDTForm.isNormalForm = true → Γ.all NDTForm.isNormalForm = true →
      Δ.all NDTForm.isNormalForm = true → w.sequent = ⟨xs.map ndtNF ++ Γ, Δ⟩ →
      ∃ u : TreeLNDT n, u.isValid = true ∧ u.allForm NDTForm.isNormalForm = true ∧
        u.sequent = ⟨xs ++ Γ, Δ⟩ ∧
        u.size ≤ w.size + xs.length * (500 * ((xs.map NDTForm.size).sum + 1) ^ 5 +
          10 * ((xs.map NDTForm.size).sum + 1) ^ 2 + 2 * (Γ.map NDTForm.size).sum +
          2 * (Δ.map NDTForm.size).sum + 4) := by
    intro xs; induction xs with
    | nil => intro _ _ w hvw haw _ _ _ hseq; exact ⟨w, hvw, haw, hseq, Nat.le_add_right _ _⟩
    | cons A xs ih =>
        intro Γ Δ w hvw haw hAxs hΓ hΔ hseq; simp only [List.all_cons, Bool.and_eq_true] at hAxs
        obtain ⟨⟨fA, hvfA, hafA, hseqfA, hszfA⟩, _⟩ := treeLNDT_nf_equiv_self A hAxs.1
        let w₁ := TreeLNDT.cut fA w (ndtNF A) ⟨xs.map ndtNF ++ (A :: Γ), Δ⟩
        obtain ⟨u₀, hvu₀, hau₀, hsequ₀, hszu₀⟩ := ih (A :: Γ) Δ w₁
          (TreeLNDT.isValid_cut hvfA hvw
            (by rw [hseqfA]; intro X hX; obtain rfl :=
              List.mem_singleton.mp hX; exact List.mem_append_right _ List.mem_cons_self)
            (by rw [hseqfA]; intro Y hY; obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
            (by rw [hseq]; intro X hX; rcases List.mem_append.mp hX with h1 | h2
                · rcases List.mem_cons.mp h1 with rfl | h1'
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (List.mem_append_left _ h1')
                · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ h2)))
            (by rw [hseq]; intro _ h; exact h))
          (by simp [w₁, TreeLNDT.allForm, hafA, haw, BDKSeq.allForm, hAxs.1, hΓ, hΔ, ndtNF_isNormalForm])
          hAxs.2 (by simp [hAxs.1, hΓ]) hΔ rfl
        refine ⟨.struct u₀ ⟨(A :: xs) ++ Γ, Δ⟩,
          TreeLNDT.isValid_struct hvu₀ (by rw [hsequ₀]; intro X hX; simp at hX ⊢; tauto)
            (by rw [hsequ₀]; intro _ h; exact h),
          by simp [TreeLNDT.allForm, hau₀, BDKSeq.allForm, hAxs.1, hAxs.2, hΓ, hΔ], rfl, ?_⟩
        have hns := seqNDTNF_size_le ⟨xs, []⟩
        simp only [seqNDTNF, BDKSeq.size, List.map_nil, List.sum_nil, Nat.add_zero] at hns
        have hst :=
          discharge_nf_step A.size_pos hszfA (by omega : ((xs.map ndtNF).map NDTForm.size).sum
          ≤ 5 * ((xs.map NDTForm.size).sum + 1) ^ 2)
          (g := (Γ.map NDTForm.size).sum) (d := (Δ.map NDTForm.size).sum) xs.length
        simp only [w₁, TreeLNDT.size, BDKSeq.size, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons, List.length_cons] at hszu₀ ⊢
        omega
  have hds : ∀ (ys Γ Δ : List (NDTForm n)) (w : TreeLNDT n),
      w.isValid = true → w.allForm NDTForm.isNormalForm = true →
      ys.all NDTForm.isNormalForm = true → Γ.all NDTForm.isNormalForm = true →
      Δ.all NDTForm.isNormalForm = true → w.sequent = ⟨Γ, ys.map ndtNF ++ Δ⟩ →
      ∃ u : TreeLNDT n, u.isValid = true ∧ u.allForm NDTForm.isNormalForm = true ∧
        u.sequent = ⟨Γ, ys ++ Δ⟩ ∧
        u.size ≤ w.size + ys.length * (500 * ((ys.map NDTForm.size).sum + 1) ^ 5 +
          10 * ((ys.map NDTForm.size).sum + 1) ^ 2 + 2 * (Γ.map NDTForm.size).sum +
          2 * (Δ.map NDTForm.size).sum + 4) := by
    intro ys; induction ys with
    | nil => intro _ _ w hvw haw _ _ _ hseq; exact ⟨w, hvw, haw, hseq, Nat.le_add_right _ _⟩
    | cons B ys ih =>
        intro Γ Δ w hvw haw hBys hΓ hΔ hseq; simp only [List.all_cons, Bool.and_eq_true] at hBys
        obtain ⟨_, ⟨bB, hvbB, habB, hseqbB, hszbB⟩⟩ := treeLNDT_nf_equiv_self B hBys.1
        let w₁ := TreeLNDT.cut w bB (ndtNF B) ⟨Γ, ys.map ndtNF ++ (B :: Δ)⟩
        obtain ⟨u₀, hvu₀, hau₀, hsequ₀, hszu₀⟩ := ih Γ (B :: Δ) w₁
          (TreeLNDT.isValid_cut hvw hvbB (by rw [hseq]; intro _ h; exact h)
            (by rw [hseq]; intro Y hY; rcases List.mem_append.mp hY with h1 | h2
                · rcases List.mem_cons.mp h1 with rfl | h1'
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (List.mem_append_left _ h1')
                · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ h2)))
            (by rw [hseqbB]; intro X hX; obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
            (by rw [hseqbB]; intro Y hY; obtain rfl :=
              List.mem_singleton.mp hY; exact List.mem_append_right _ List.mem_cons_self))
          (by simp [w₁, TreeLNDT.allForm, habB, haw, BDKSeq.allForm, hBys.1, hΓ, hΔ, ndtNF_isNormalForm])
          hBys.2 hΓ (by simp [hBys.1, hΔ]) rfl
        refine ⟨.struct u₀ ⟨Γ, (B :: ys) ++ Δ⟩,
          TreeLNDT.isValid_struct hvu₀ (by rw [hsequ₀]; intro _ h; exact h)
            (by rw [hsequ₀]; intro Y hY; simp at hY ⊢; tauto),
          by simp [TreeLNDT.allForm, hau₀, BDKSeq.allForm, hBys.1, hBys.2, hΓ, hΔ], rfl, ?_⟩
        have hns := seqNDTNF_size_le ⟨ys, []⟩
        simp only [seqNDTNF, BDKSeq.size, List.map_nil, List.sum_nil, Nat.add_zero] at hns
        have hst :=
          discharge_nf_step_suc B.size_pos hszbB (by omega : ((ys.map ndtNF).map NDTForm.size).sum
          ≤ 5 * ((ys.map NDTForm.size).sum + 1) ^ 2)
          (g := (Γ.map NDTForm.size).sum) (d := (Δ.map NDTForm.size).sum) ys.length
        simp only [w₁, TreeLNDT.size, BDKSeq.size, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons, List.length_cons] at hszu₀ ⊢
        omega
  obtain ⟨u₀, hvu₀, hau₀, hsequ₀, hszu₀⟩ := treeLNDT_to_NF_core t hv
  simp only [BDKSeq.allForm, Bool.and_eq_true] at hnf
  obtain ⟨u₁, hvu₁, hau₁, hsequ₁, hszu₁⟩ :=
    hda t.sequent.ant [] (t.sequent.suc.map ndtNF) u₀ hvu₀ hau₀ hnf.1 rfl (by simp [ndtNF_isNormalForm])
      (by simpa [seqNDTNF] using hsequ₀)
  obtain ⟨u₂, hvu₂, hau₂, hsequ₂, hszu₂⟩ :=
    hds t.sequent.suc t.sequent.ant [] u₁ hvu₁ hau₁ hnf.2 hnf.1 rfl (by simpa using hsequ₁)
  refine ⟨u₂, hvu₂, hau₂, by simpa using hsequ₂, ?_⟩
  have hfin := thm4_6_final_bound (goal := t.sequent) (S1 := u₀.size) t.sequent_size_le t.size_pos
  have hS46 : (t.size + 1) ^ 4 ≤ (t.size + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
  simp only [List.map_nil, List.sum_nil, Nat.mul_zero, Nat.add_zero] at hszu₁ hszu₂ hfin
  omega

/-- Append a 3-cut `decL`/`decR` gadget simulation into `LNDTBuf`. -/
private theorem lndtBuf_push_dec_cuts {n : Nat} {P : NDTForm n → Bool} (b : LNDTBuf n P)
    (g1 g2 : TreeLNDT n) (hvg1 : g1.isValid = true) (hag1 : g1.allForm P = true)
    (hvg2 : g2.isValid = true) (hag2 : g2.allForm P = true)
    (j1 j2 : Nat) (A B : NDTForm n) (p : Lit n) (S₁ S₂ S₀ : BDKSeq (NDTForm n))
    (hm1 : b.seqAt j1 = some S₁) (hm2 : b.seqAt j2 = some S₂)
    (hS0p : S₀.allForm P = true) (hpp : P (.atom p) = true)
    (leftFirst : Bool)
    (h1 : if leftFirst then
        listSubBool g1.sequent.ant S₀.ant = true ∧ listSubBool g1.sequent.suc (A :: .atom p :: S₀.suc) = true ∧
        listSubBool S₁.ant (A :: S₀.ant) = true ∧ listSubBool S₁.suc (.atom p :: S₀.suc) = true
      else
        listSubBool S₁.ant S₀.ant = true ∧ listSubBool S₁.suc (A :: .atom p :: S₀.suc) = true ∧
        listSubBool g1.sequent.ant (A :: S₀.ant) = true ∧ listSubBool g1.sequent.suc (.atom p :: S₀.suc) = true)
    (h2 : if leftFirst then
        listSubBool g2.sequent.ant (.atom p :: S₀.ant) = true ∧ listSubBool g2.sequent.suc (B :: S₀.suc) = true ∧
        listSubBool S₂.ant (B :: .atom p :: S₀.ant) = true ∧ listSubBool S₂.suc S₀.suc = true
      else
        listSubBool S₂.ant (.atom p :: S₀.ant) = true ∧ listSubBool S₂.suc (B :: S₀.suc) = true ∧
        listSubBool g2.sequent.ant (B :: .atom p :: S₀.ant) = true ∧ listSubBool g2.sequent.suc S₀.suc = true) :
    ∃ (b' : LNDTBuf n P) (idx : Nat),
      (∀ i T, b.seqAt i = some T → b'.seqAt i = some T) ∧ b'.seqAt idx = some S₀ ∧
      b'.size = b.size + g1.size + g2.size + 3 * S₀.size NDTForm.size + 2 := by
  let b1 := b.pushTree g1 hvg1 hag1; let jg1 := b1.steps.length - 1
  let b2 := b1.pushTree g2 hvg2 hag2; let jg2 := b2.steps.length - 1
  have hjg1 : b2.seqAt jg1 = some g1.sequent := b1.pushTree_old _ _ _ (b.pushTree_new _ _ _)
  have hjg2 : b2.seqAt jg2 = some g2.sequent := b1.pushTree_new _ _ _
  have hm1' : b2.seqAt j1 = some S₁ := b1.pushTree_old _ _ _ (b.pushTree_old _ _ _ hm1)
  have hm2' : b2.seqAt j2 = some S₂ := b1.pushTree_old _ _ _ (b.pushTree_old _ _ _ hm2)
  let m₁ : BDKSeq (NDTForm n) := ⟨S₀.ant, .atom p :: S₀.suc⟩
  let m₂ : BDKSeq (NDTForm n) := ⟨.atom p :: S₀.ant, S₀.suc⟩
  have hm1p : m₁.allForm P = true := by
    simp only [BDKSeq.allForm, Bool.and_eq_true] at hS0p; simp [m₁, BDKSeq.allForm, hS0p.1, hS0p.2, hpp]
  have hm2p : m₂.allForm P = true := by
    simp only [BDKSeq.allForm, Bool.and_eq_true] at hS0p; simp [m₂, BDKSeq.allForm, hS0p.1, hS0p.2, hpp]
  let s1 : LNDTStep n := if leftFirst then .cut jg1 j1 A m₁ else .cut j1 jg1 A m₁
  let s2 : LNDTStep n := if leftFirst then .cut jg2 j2 B m₂ else .cut j2 jg2 B m₂
  have hvs1 : s1.isValid (b2.steps.map LNDTStep.sequent) = true := by
    dsimp only [LNDTBuf.seqAt] at hjg1 hm1'
    cases leftFirst <;>
      simp only [s1, Bool.false_eq_true, ↓reduceIte, LNDTStep.isValid, hjg1, hm1', m₁, Bool.and_eq_true] at h1 ⊢ <;>
      exact ⟨⟨⟨h1.1, h1.2.1⟩, h1.2.2.1⟩, h1.2.2.2⟩
  have hs1eq : s1.sequent = m₁ := by cases leftFirst <;> rfl
  let b3 := b2.push s1 hvs1 (by rw [hs1eq]; exact hm1p)
  have hjg2' : b3.seqAt jg2 = some g2.sequent := b2.push_old _ _ _ hjg2
  have hm2'' : b3.seqAt j2 = some S₂ := b2.push_old _ _ _ hm2'
  have hvs2 : s2.isValid (b3.steps.map LNDTStep.sequent) = true := by
    dsimp only [LNDTBuf.seqAt] at hjg2' hm2''
    cases leftFirst <;>
      simp only [s2, Bool.false_eq_true, ↓reduceIte, LNDTStep.isValid, hjg2', hm2'', m₂, Bool.and_eq_true] at h2 ⊢ <;>
      exact ⟨⟨⟨h2.1, h2.2.1⟩, h2.2.2.1⟩, h2.2.2.2⟩
  have hs2eq : s2.sequent = m₂ := by cases leftFirst <;> rfl
  let b4 := b3.push s2 hvs2 (by rw [hs2eq]; exact hm2p)
  have hjc1 : b4.seqAt b2.steps.length = some m₁ := by
    simpa [hs1eq] using b3.push_old _ _ _ (b2.push_new s1 hvs1 (by rw [hs1eq]; exact hm1p))
  have hjc2 : b4.seqAt b3.steps.length = some m₂ := by
    simpa [hs2eq] using b3.push_new s2 hvs2 (by rw [hs2eq]; exact hm2p)
  have hvs3 : (LNDTStep.cut b2.steps.length b3.steps.length (.atom p) S₀).isValid (b4.steps.map LNDTStep.sequent)
    = true := by
    dsimp only [LNDTBuf.seqAt] at hjc1 hjc2
    simp only [LNDTStep.isValid, hjc1, hjc2]
    simp only [m₁, m₂, Bool.and_eq_true, listSubBool_eq_true_iff]
    exact ⟨⟨⟨fun _ h => h, fun _ h => h⟩, fun _ h => h⟩, fun _ h => h⟩
  let b5 := b4.push (.cut b2.steps.length b3.steps.length (.atom p) S₀) hvs3 hS0p
  refine ⟨b5, b4.steps.length, fun _ _ h =>
    b4.push_old _ _ _ (b3.push_old _ _ _ (b2.push_old _ _ _ (b1.pushTree_old _ _ _ (b.pushTree_old _ _ _ h)))),
    b4.push_new _ _ _, ?_⟩
  have hs1sz : s1.sequent.size NDTForm.size = m₁.size NDTForm.size := by rw [hs1eq]
  have hs2sz : s2.sequent.size NDTForm.size = m₂.size NDTForm.size := by rw [hs2eq]
  dsimp only [b5]; rw [b4.push_size _ hvs3 hS0p]
  dsimp only [b4]; rw [b3.push_size _ hvs2 _]
  dsimp only [b3]; rw [b2.push_size _ hvs1 _]
  dsimp only [b2]; rw [b1.pushTree_size g2 hvg2 hag2]
  dsimp only [b1]; rw [b.pushTree_size g1 hvg1 hag1]
  rw [hs1sz, hs2sz]
  simp only [LNDTStep.sequent, m₁, m₂, BDKSeq.size, List.map_cons, List.sum_cons, NDTForm.size]; omega

/-- **Theorem 4.6(b) (Buss–Das–Knop 2020): `LNDT ≤_p LNDT_NF`.** -/
theorem dagLNDT_to_NF {n : Nat} {goal : BDKSeq (NDTForm n)} (π : LNDTProof goal)
    (hnf : goal.allForm NDTForm.isNormalForm = true) :
    ∃ p' : LNDTProof goal, p'.steps.all (fun s => s.sequent.allForm NDTForm.isNormalForm) = true ∧
      p'.size ≤ 2000 * (π.size + 1) ^ 6 := by
  have hcompile : ∀ (prev : List (BDKSeq (NDTForm n))) (ss : List (LNDTStep n))
      (b : LNDTBuf n NDTForm.isNormalForm) (idxMap : Nat → Nat),
      lndtStepsValid prev ss = true →
      (∀ i S, prev[i]? = some S → b.seqAt (idxMap i) = some (seqNDTNF S)) →
      ∃ (b' : LNDTBuf n NDTForm.isNormalForm) (idxMap' : Nat → Nat),
        (∀ i S, getElem? (prev ++ ss.map LNDTStep.sequent) i = some S → b'.seqAt (idxMap' i) = some (seqNDTNF S)) ∧
        b'.size ≤ b.size + 500 * ((ss.map (fun s => s.sequent.size NDTForm.size)).sum) *
          ((ss.map (fun s => s.sequent.size NDTForm.size)).sum + 1) ^ 4 := by
    intro prev ss; induction ss generalizing prev with
    | nil => intro b idxMap _ hmap; exact ⟨b, idxMap, by simpa using hmap, by simp⟩
    | cons s rest ih =>
        intro b idxMap hval hmap; simp only [lndtStepsValid, Bool.and_eq_true] at hval
        set S := s.sequent; set c := S.size NDTForm.size
        have hSsz := seqNDTNF_size_le S; have hSnf := seqNDTNF_isNormalForm S; have hcp := S.size_pos NDTForm.size
        have hc_big : 400 * (c + 1) ^ 4 + 15 * c ^ 2 + 2 ≤ 500 * c * (c + 1) ^ 4 := by
          set P := c * (c + 1) ^ 4
          have hP : 500 * c * (c + 1) ^ 4 = 500 * P := by simp only [P]; ring
          have h1 : (c + 1) ^ 4 ≤ P := Nat.le_mul_of_pos_left _ hcp
          have h2 : c ^ 2 ≤ P := by
            have := Nat.mul_le_mul_left c (Nat.le_trans (by omega : c ≤ c
              + 1) (pow_le_pow_one_right (by omega) (by decide : 1 ≤ 4)))
            have : c * c = c ^ 2 := by ring
            dsimp only [P]; omega
          have h3 : 1 ≤ P := Nat.mul_pos hcp (Nat.pow_pos (by omega))
          rw [hP]; omega
        have hstep : ∃ (b₁ : LNDTBuf n NDTForm.isNormalForm) (idxNew : Nat),
            (∀ i T, b.seqAt i = some T → b₁.seqAt i = some T) ∧ b₁.seqAt idxNew = some (seqNDTNF S) ∧
            b₁.size ≤ b.size + 500 * c * (c + 1) ^ 4 := by
          have hSsz' : (seqNDTNF S).size NDTForm.size ≤ 5 * c ^ 2 := hSsz
          cases s with
          | axId p S₀ =>
              have hv := hval.1; simp only [LNDTStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
              have hvs : (LNDTStep.axId p (seqNDTNF S₀)).isValid (b.steps.map LNDTStep.sequent) = true := by
                simp only [LNDTStep.isValid, seqNDTNF, Bool.and_eq_true]
                exact ⟨decide_eq_true (by
                    simpa [ndtNF, ndtDTms, ndtOrList, DTForm.toNDT] using
                      List.mem_map_of_mem (f := ndtNF) hv.1),
                  decide_eq_true (by
                    simpa [ndtNF, ndtDTms, ndtOrList, DTForm.toNDT] using
                      List.mem_map_of_mem (f := ndtNF) hv.2)⟩
              exact ⟨b.push _ hvs hSnf, b.steps.length, fun _ _ h => b.push_old _ hvs hSnf h, b.push_new _ hvs hSnf,
                by rw [b.push_size _ hvs hSnf]; dsimp only [S, LNDTStep.sequent] at hSsz' ⊢; omega⟩
          | axEM p S₀ =>
              have hv := hval.1; simp only [LNDTStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
              have hvs : (LNDTStep.axEM p (seqNDTNF S₀)).isValid (b.steps.map LNDTStep.sequent) = true := by
                simp only [LNDTStep.isValid, seqNDTNF, Bool.and_eq_true]
                exact ⟨decide_eq_true (by
                    simpa [ndtNF, ndtDTms, ndtOrList, DTForm.toNDT] using
                      List.mem_map_of_mem (f := ndtNF) hv.1),
                  decide_eq_true (by
                    simpa [ndtNF, ndtDTms, ndtOrList, DTForm.toNDT] using
                      List.mem_map_of_mem (f := ndtNF) hv.2)⟩
              exact ⟨b.push _ hvs hSnf, b.steps.length, fun _ _ h => b.push_old _ hvs hSnf h, b.push_new _ hvs hSnf,
                by rw [b.push_size _ hvs hSnf]; dsimp only [S, LNDTStep.sequent] at hSsz' ⊢; omega⟩
          | axContra p S₀ =>
              have hv := hval.1; simp only [LNDTStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
              have hvs : (LNDTStep.axContra p (seqNDTNF S₀)).isValid (b.steps.map LNDTStep.sequent) = true := by
                simp only [LNDTStep.isValid, seqNDTNF, Bool.and_eq_true]
                exact ⟨decide_eq_true (by
                    simpa [ndtNF, ndtDTms, ndtOrList, DTForm.toNDT] using
                      List.mem_map_of_mem (f := ndtNF) hv.1),
                  decide_eq_true (by
                    simpa [ndtNF, ndtDTms, ndtOrList, DTForm.toNDT] using
                      List.mem_map_of_mem (f := ndtNF) hv.2)⟩
              exact ⟨b.push _ hvs hSnf, b.steps.length, fun _ _ h => b.push_old _ hvs hSnf h, b.push_new _ hvs hSnf,
                by rw [b.push_size _ hvs hSnf]; dsimp only [S, LNDTStep.sequent] at hSsz' ⊢; omega⟩
          | axFalse S₀ =>
              have hvs : (LNDTStep.axFalse (seqNDTNF S₀)).isValid (b.steps.map LNDTStep.sequent) = true := by
                have hv := hval.1; simp only [LNDTStep.isValid, decide_eq_true_eq] at hv
                simp only [LNDTStep.isValid, seqNDTNF]
                exact decide_eq_true (by simpa [ndtNF, ndtDTms, ndtOrList] using List.mem_map_of_mem (f := ndtNF) hv)
              exact ⟨b.push _ hvs hSnf, b.steps.length, fun _ _ h => b.push_old _ hvs hSnf h, b.push_new _ hvs hSnf,
                by rw [b.push_size _ hvs hSnf]; dsimp only [S, LNDTStep.sequent] at hSsz' ⊢; omega⟩
          | axTrue S₀ =>
              have hvs : (LNDTStep.axTrue (seqNDTNF S₀)).isValid (b.steps.map LNDTStep.sequent) = true := by
                have hv := hval.1; simp only [LNDTStep.isValid, decide_eq_true_eq] at hv
                simp only [LNDTStep.isValid, seqNDTNF]
                exact decide_eq_true (by simpa [ndtNF, ndtDTms, ndtOrList,
                  DTForm.toNDT] using List.mem_map_of_mem (f := ndtNF) hv)
              exact ⟨b.push _ hvs hSnf, b.steps.length, fun _ _ h => b.push_old _ hvs hSnf h, b.push_new _ hvs hSnf,
                by rw [b.push_size _ hvs hSnf]; dsimp only [S, LNDTStep.sequent] at hSsz' ⊢; omega⟩
          | struct i S₀ =>
              have hv := hval.1; dsimp only [LNDTStep.isValid] at hv
              cases h1 : prev[i]? with | none => rw [h1] at hv; cases hv | some S₁ =>
              rw [h1] at hv; simp only [Bool.and_eq_true] at hv
              have hm1 := hmap i S₁ h1; dsimp only [LNDTBuf.seqAt] at hm1
              have hvs : (LNDTStep.struct (idxMap i) (seqNDTNF S₀)).isValid (b.steps.map LNDTStep.sequent) = true := by
                simp only [LNDTStep.isValid, hm1, seqNDTNF, Bool.and_eq_true]
                exact ⟨listSubBool_map ndtNF hv.1, listSubBool_map ndtNF hv.2⟩
              exact ⟨b.push _ hvs hSnf, b.steps.length, fun _ _ h => b.push_old _ hvs hSnf h, b.push_new _ hvs hSnf,
                by rw [b.push_size _ hvs hSnf]; dsimp only [S, LNDTStep.sequent] at hSsz' ⊢; omega⟩
          | cut i₁ i₂ A S₀ =>
              have hv := hval.1; dsimp only [LNDTStep.isValid] at hv
              cases h1 : prev[i₁]? with | none => rw [h1] at hv; cases hv | some S₁ =>
              cases h2 : prev[i₂]? with | none => rw [h1, h2] at hv; cases hv | some S₂ =>
              rw [h1, h2] at hv; simp only [Bool.and_eq_true] at hv
              have hm1 := hmap i₁ S₁ h1; have hm2 := hmap i₂ S₂ h2; dsimp only [LNDTBuf.seqAt] at hm1 hm2
              have hvs : (LNDTStep.cut (idxMap i₁) (idxMap i₂) (ndtNF A) (seqNDTNF S₀)).isValid
                (b.steps.map LNDTStep.sequent) = true := by
                simp only [LNDTStep.isValid, hm1, hm2, seqNDTNF, Bool.and_eq_true]
                exact ⟨⟨⟨listSubBool_map ndtNF hv.1.1.1,
                  by simpa only [List.map_cons] using listSubBool_map ndtNF hv.1.1.2⟩,
                  by simpa only [List.map_cons] using listSubBool_map ndtNF hv.1.2⟩, listSubBool_map ndtNF hv.2⟩
              exact ⟨b.push _ hvs hSnf, b.steps.length, fun _ _ h => b.push_old _ hvs hSnf h, b.push_new _ hvs hSnf,
                by rw [b.push_size _ hvs hSnf]; dsimp only [S, LNDTStep.sequent] at hSsz' ⊢; omega⟩
          | orL i₁ i₂ A B S₀ =>
              have hv := hval.1; dsimp only [LNDTStep.isValid] at hv
              cases h1 : prev[i₁]? with | none => rw [h1] at hv; cases hv | some S₁ =>
              cases h2 : prev[i₂]? with | none => rw [h1, h2] at hv; cases hv | some S₂ =>
              rw [h1, h2] at hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
              have hm1 := hmap i₁ S₁ h1; have hm2 := hmap i₂ S₂ h2; dsimp only [LNDTBuf.seqAt] at hm1 hm2
              have hvs : (LNDTStep.orL (idxMap i₁) (idxMap i₂) (ndtNF A) (ndtNF B) (seqNDTNF S₀)).isValid
                (b.steps.map LNDTStep.sequent) = true := by
                simp only [LNDTStep.isValid, hm1, hm2, seqNDTNF, Bool.and_eq_true]
                exact ⟨⟨⟨⟨decide_eq_true (by simpa only [ndtNF] using List.mem_map_of_mem (f := ndtNF) hv.1.1.1.1),
                  by simpa only [List.map_cons] using listSubBool_map ndtNF hv.1.1.1.2⟩,
                    listSubBool_map ndtNF hv.1.1.2⟩,
                  by simpa only [List.map_cons] using listSubBool_map ndtNF hv.1.2⟩, listSubBool_map ndtNF hv.2⟩
              exact ⟨b.push _ hvs hSnf, b.steps.length, fun _ _ h => b.push_old _ hvs hSnf h, b.push_new _ hvs hSnf,
                by rw [b.push_size _ hvs hSnf]; dsimp only [S, LNDTStep.sequent] at hSsz' ⊢; omega⟩
          | orR i A B S₀ =>
              have hv := hval.1; dsimp only [LNDTStep.isValid] at hv
              cases h1 : prev[i]? with | none => rw [h1] at hv; cases hv | some S₁ =>
              rw [h1] at hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
              have hm1 := hmap i S₁ h1; dsimp only [LNDTBuf.seqAt] at hm1
              have hvs : (LNDTStep.orR (idxMap i) (ndtNF A) (ndtNF B) (seqNDTNF S₀)).isValid
                (b.steps.map LNDTStep.sequent) = true := by
                simp only [LNDTStep.isValid, hm1, seqNDTNF, Bool.and_eq_true]
                exact ⟨⟨decide_eq_true (by
                    simpa only [ndtNF] using List.mem_map_of_mem (f := ndtNF) hv.1.1),
                  listSubBool_map ndtNF hv.1.2⟩,
                  by simpa only [List.map_cons] using listSubBool_map ndtNF hv.2⟩
              exact ⟨b.push _ hvs hSnf, b.steps.length, fun _ _ h => b.push_old _ hvs hSnf h, b.push_new _ hvs hSnf,
                by rw [b.push_size _ hvs hSnf]; dsimp only [S, LNDTStep.sequent] at hSsz' ⊢; omega⟩
          | decL i₁ i₂ A B p S₀ =>
              have hv := hval.1; dsimp only [LNDTStep.isValid] at hv
              cases h1 : prev[i₁]? with | none => rw [h1] at hv; cases hv | some S₁ =>
              cases h2 : prev[i₂]? with | none => rw [h1, h2] at hv; cases hv | some S₂ =>
              rw [h1, h2] at hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
              obtain ⟨⟨g1, hvg1, _, hag1, hseqg1, hszg1⟩, ⟨g2, hvg2, _, hag2, hseqg2, hszg2⟩, _, _⟩ :=
                prop4_5_ite_rules A B p
              have hImem : ndtNF (.ite A p B) ∈ (seqNDTNF S₀).ant := List.mem_map_of_mem hv.1.1.1.1
              obtain ⟨b', idx, hold, hnew, hsz'⟩ := lndtBuf_push_dec_cuts b g1 g2 hvg1 hag1 hvg2 hag2
                (idxMap i₁) (idxMap i₂) (ndtNF A) (ndtNF B) p (seqNDTNF S₁) (seqNDTNF S₂) (seqNDTNF S₀)
                (hmap i₁ S₁ h1) (hmap i₂ S₂ h2) hSnf (by simp [NDTForm.isNormalForm, NDTForm.isDT]) true
                (by simp only [ite_true, hseqg1, listSubBool_eq_true_iff, seqNDTNF]
                    refine ⟨fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact hImem,
                      fun Y hY => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hY
                                     rcases hY with rfl | rfl
                                     · exact List.mem_cons_self
                                     · exact List.mem_cons_of_mem _ List.mem_cons_self,
                      fun X hX => by obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
                                     rcases List.mem_cons.mp (listSubBool_eq_true_iff.mp hv.1.1.1.2 Y hY) with rfl | hYa
                                     · exact List.mem_cons_self
                                     · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hYa),
                      fun Y hY => by obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hY
                                     rcases List.mem_cons.mp (listSubBool_eq_true_iff.mp hv.1.1.2 Z hZ) with rfl | hZs
                                     · exact List.mem_cons_self
                                     · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hZs)⟩)
                (by simp only [ite_true, hseqg2, listSubBool_eq_true_iff, seqNDTNF]
                    refine ⟨fun X hX => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
                                           rcases hX with rfl | rfl
                                           · exact List.mem_cons_self
                                           · exact List.mem_cons_of_mem _ hImem,
                      fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self,
                      fun X hX => by obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
                                     rcases List.mem_cons.mp (listSubBool_eq_true_iff.mp hv.1.2 Y hY) with rfl | hY'
                                     · exact List.mem_cons_of_mem _ List.mem_cons_self
                                     · rcases List.mem_cons.mp hY' with rfl | hYa
                                       · exact List.mem_cons_self
                                       · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                                         (List.mem_map_of_mem hYa)),
                      fun Y hY => by obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hY
                                     exact List.mem_map_of_mem (listSubBool_eq_true_iff.mp hv.2 Z hZ)⟩)
              have hM4 : (A.size + B.size + 2) ^ 4 ≤ (c + 1) ^ 4 := Nat.pow_le_pow_left (by
                have := mem_sz_le_sum NDTForm.size hv.1.1.1.1;
                  simp only [NDTForm.size, c, S, LNDTStep.sequent, BDKSeq.size] at this ⊢; omega) 4
              have hS0sz : (seqNDTNF S₀).size NDTForm.size ≤ 5 * c ^ 2 := by simpa [S, c, LNDTStep.sequent] using hSsz
              exact ⟨b', idx, hold, hnew, by omega⟩
          | decR i₁ i₂ A B p S₀ =>
              have hv := hval.1; dsimp only [LNDTStep.isValid] at hv
              cases h1 : prev[i₁]? with | none => rw [h1] at hv; cases hv | some S₁ =>
              cases h2 : prev[i₂]? with | none => rw [h1, h2] at hv; cases hv | some S₂ =>
              rw [h1, h2] at hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
              obtain ⟨_, _, ⟨g3, hvg3, _, hag3, hseqg3, hszg3⟩, ⟨g4, hvg4, _, hag4, hseqg4, hszg4⟩⟩ :=
                prop4_5_ite_rules A B p
              have hImem : ndtNF (.ite A p B) ∈ (seqNDTNF S₀).suc := List.mem_map_of_mem hv.1.1.1.1
              obtain ⟨b', idx, hold, hnew, hsz'⟩ := lndtBuf_push_dec_cuts b g3 g4 hvg3 hag3 hvg4 hag4
                (idxMap i₁) (idxMap i₂) (ndtNF A) (ndtNF B) p (seqNDTNF S₁) (seqNDTNF S₂) (seqNDTNF S₀)
                (hmap i₁ S₁ h1) (hmap i₂ S₂ h2) hSnf (by simp [NDTForm.isNormalForm, NDTForm.isDT]) false
                (by simp only [Bool.false_eq_true, ↓reduceIte, hseqg3, listSubBool_eq_true_iff, seqNDTNF]
                    refine ⟨fun X hX => by
                        obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
                        exact List.mem_map_of_mem (listSubBool_eq_true_iff.mp hv.1.1.1.2 Y hY),
                      fun Y hY => by obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hY
                                     rcases List.mem_cons.mp (listSubBool_eq_true_iff.mp hv.1.1.2 Z hZ) with rfl | hZ'
                                     · exact List.mem_cons_self
                                     · rcases List.mem_cons.mp hZ' with rfl | hZs
                                       · exact List.mem_cons_of_mem _ List.mem_cons_self
                                       · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                                         (List.mem_map_of_mem hZs)),
                      fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self,
                      fun Y hY => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hY
                                     rcases hY with rfl | rfl
                                     · exact List.mem_cons_self
                                     · exact List.mem_cons_of_mem _ hImem⟩)
                (by simp only [Bool.false_eq_true, ↓reduceIte, hseqg4, listSubBool_eq_true_iff, seqNDTNF]
                    refine ⟨fun X hX => by obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
                                           rcases List.mem_cons.mp
                                             (listSubBool_eq_true_iff.mp hv.1.2 Y hY) with rfl | hYa
                                           · exact List.mem_cons_self
                                           · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hYa),
                      fun Y hY => by obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hY
                                     rcases List.mem_cons.mp (listSubBool_eq_true_iff.mp hv.2 Z hZ) with rfl | hZs
                                     · exact List.mem_cons_self
                                     · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hZs),
                      fun X hX => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
                                     rcases hX with rfl | rfl
                                     · exact List.mem_cons_of_mem _ List.mem_cons_self
                                     · exact List.mem_cons_self,
                      fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact hImem⟩)
              have hM4 : (A.size + B.size + 2) ^ 4 ≤ (c + 1) ^ 4 := Nat.pow_le_pow_left (by
                have := mem_sz_le_sum NDTForm.size hv.1.1.1.1;
                  simp only [NDTForm.size, c, S, LNDTStep.sequent, BDKSeq.size] at this ⊢; omega) 4
              have hS0sz : (seqNDTNF S₀).size NDTForm.size ≤ 5 * c ^ 2 := by simpa [S, c, LNDTStep.sequent] using hSsz
              exact ⟨b', idx, hold, hnew, by omega⟩
        obtain ⟨b₁, idxNew, hold, hnew, hsz₁⟩ := hstep
        let idxMap₁ : Nat → Nat := fun k => if k = prev.length then idxNew else idxMap k
        have hmap₁ : ∀ i T, getElem? (prev ++ [S]) i = some T → b₁.seqAt (idxMap₁ i) = some (seqNDTNF T) := by
          intro i T hi; by_cases hlt : i < prev.length
          · rw [List.getElem?_append_left hlt] at hi; have hne : i ≠ prev.length := by omega
            simpa [idxMap₁, hne] using hold _ _ (hmap i T hi)
          · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hi
            cases hsub : i - prev.length with
            | zero =>
                rw [hsub] at hi; cases hi
                have heq : i = prev.length := by omega
                simpa [idxMap₁, heq] using hnew
            | succ k => rw [hsub] at hi; simp at hi
        obtain ⟨b', idxMap', hmap', hsz'⟩ := ih (prev ++ [S]) b₁ idxMap₁ hval.2 hmap₁
        refine ⟨b', idxMap', by simpa [List.append_assoc, S] using hmap', ?_⟩
        set R := (rest.map (fun s => s.sequent.size NDTForm.size)).sum
        have hmul1 : 500 * c * (c + 1) ^ 4 ≤ 500 * c * (c + R + 1) ^ 4 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4)
        have hmul2 : 500 * R * (R + 1) ^ 4 ≤ 500 * R * (c + R + 1) ^ 4 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4)
        have hring : 500 * (c + R) * (c + R + 1) ^ 4 = 500 * c * (c + R + 1) ^ 4 + 500 * R * (c + R + 1) ^ 4 := by ring
        simp only [List.map_cons, List.sum_cons]
        change b'.size ≤ b.size + 500 * (c + R) * (c + R + 1) ^ 4; omega
  have hdisch_ant : ∀ (xs Γ Δ : List (NDTForm n)) (b : LNDTBuf n NDTForm.isNormalForm) (idx : Nat),
      xs.all NDTForm.isNormalForm = true → Γ.all NDTForm.isNormalForm = true →
      Δ.all NDTForm.isNormalForm = true → b.seqAt idx = some ⟨xs.map ndtNF ++ Γ, Δ⟩ →
      ∃ (b' : LNDTBuf n NDTForm.isNormalForm) (idx' : Nat), b'.seqAt idx' = some ⟨xs ++ Γ, Δ⟩ ∧
        b'.size ≤ b.size + xs.length * (500 * ((xs.map NDTForm.size).sum + 1) ^ 5 +
          10 * ((xs.map NDTForm.size).sum + 1) ^ 2 + 2 * (Γ.map NDTForm.size).sum + 2 * (Δ.map NDTForm.size).sum
            + 4) := by
    intro xs; induction xs with
    | nil => intro _ _ b idx _ _ _ h; exact ⟨b, idx, h, Nat.le_add_right _ _⟩
    | cons A xs ih =>
        intro Γ Δ b idx hAxs hΓ hΔ hseq; simp only [List.all_cons, Bool.and_eq_true] at hAxs
        obtain ⟨⟨fA, hvfA, hafA, hseqfA, hszfA⟩, _⟩ := treeLNDT_nf_equiv_self A hAxs.1
        let b1 := b.pushTree fA hvfA hafA; let jf := b1.steps.length - 1
        have hjf : b1.seqAt jf = some fA.sequent := b.pushTree_new _ _ _
        have hi1 : b1.seqAt idx = some ⟨(A :: xs).map ndtNF ++ Γ, Δ⟩ := b.pushTree_old _ _ _ hseq
        let m : BDKSeq (NDTForm n) := ⟨xs.map ndtNF ++ (A :: Γ), Δ⟩
        have hmnf : m.allForm NDTForm.isNormalForm = true := by
          simp [m, BDKSeq.allForm, hAxs.1, hΓ, hΔ, ndtNF_isNormalForm]
        have hvc : (LNDTStep.cut jf idx (ndtNF A) m).isValid (b1.steps.map LNDTStep.sequent) = true := by
          dsimp only [LNDTBuf.seqAt] at hjf hi1; simp only [LNDTStep.isValid, hjf, hi1, hseqfA]
          simp only [m, Bool.and_eq_true, listSubBool_eq_true_iff]
          refine ⟨⟨⟨fun X hX => by
              obtain rfl := List.mem_singleton.mp hX
              exact List.mem_append_right _ List.mem_cons_self,
            fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self⟩,
            fun X hX => by
              rcases List.mem_append.mp hX with h1 | h2
              · rcases List.mem_cons.mp h1 with rfl | h1'
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_append_left _ h1')
              · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ h2))⟩, fun _ h => h⟩
        let b2 := b1.push (.cut jf idx (ndtNF A) m) hvc hmnf
        obtain ⟨b3, idx3, hseq3, hsz3⟩ :=
          ih (A :: Γ) Δ b2 b1.steps.length hAxs.2 (by simp [hAxs.1, hΓ]) hΔ (b1.push_new _ hvc hmnf)
        let Sfin : BDKSeq (NDTForm n) := ⟨(A :: xs) ++ Γ, Δ⟩
        have hvs : (LNDTStep.struct idx3 Sfin).isValid (b3.steps.map LNDTStep.sequent) = true := by
          dsimp only [LNDTBuf.seqAt] at hseq3; simp only [LNDTStep.isValid, hseq3]
          simp only [Sfin, Bool.and_eq_true, listSubBool_eq_true_iff];
            exact ⟨fun X hX => by simp at hX ⊢; tauto, fun _ h => h⟩
        have hSfnf : Sfin.allForm NDTForm.isNormalForm = true := by simp [Sfin, BDKSeq.allForm, hAxs.1, hAxs.2, hΓ, hΔ]
        let b4 := b3.push (.struct idx3 Sfin) hvs hSfnf
        refine ⟨b4, b3.steps.length, b3.push_new _ hvs hSfnf, ?_⟩
        have hb4 : b4.size = b3.size + Sfin.size NDTForm.size := b3.push_size _ hvs hSfnf
        have hb2 : b2.size = b.size + fA.size + m.size NDTForm.size := by
          dsimp only [b2]; rw [b1.push_size _ hvc hmnf]; dsimp only [b1]; rw [b.pushTree_size fA hvfA hafA]; rfl
        have hns := seqNDTNF_size_le ⟨xs, []⟩
        simp only [seqNDTNF, BDKSeq.size, List.map_nil, List.sum_nil, Nat.add_zero] at hns
        have hst :=
          discharge_nf_step A.size_pos hszfA (by omega : ((xs.map ndtNF).map NDTForm.size).sum
          ≤ 5 * ((xs.map NDTForm.size).sum + 1) ^ 2)
          (g := (Γ.map NDTForm.size).sum) (d := (Δ.map NDTForm.size).sum) xs.length
        simp only [Sfin, m, BDKSeq.size, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
          List.length_cons] at hb4 hb2 hsz3 ⊢
        omega
  have hdisch_suc : ∀ (ys Γ Δ : List (NDTForm n)) (b : LNDTBuf n NDTForm.isNormalForm) (idx : Nat),
      ys.all NDTForm.isNormalForm = true → Γ.all NDTForm.isNormalForm = true →
      Δ.all NDTForm.isNormalForm = true → b.seqAt idx = some ⟨Γ, ys.map ndtNF ++ Δ⟩ →
      ∃ (b' : LNDTBuf n NDTForm.isNormalForm) (idx' : Nat), b'.seqAt idx' = some ⟨Γ, ys ++ Δ⟩ ∧
        b'.size ≤ b.size + ys.length * (500 * ((ys.map NDTForm.size).sum + 1) ^ 5 +
          10 * ((ys.map NDTForm.size).sum + 1) ^ 2 + 2 * (Γ.map NDTForm.size).sum + 2 * (Δ.map NDTForm.size).sum
            + 4) := by
    intro ys; induction ys with
    | nil => intro _ _ b idx _ _ _ h; exact ⟨b, idx, h, Nat.le_add_right _ _⟩
    | cons B ys ih =>
        intro Γ Δ b idx hBys hΓ hΔ hseq; simp only [List.all_cons, Bool.and_eq_true] at hBys
        obtain ⟨_, ⟨bB, hvbB, habB, hseqbB, hszbB⟩⟩ := treeLNDT_nf_equiv_self B hBys.1
        let b1 := b.pushTree bB hvbB habB; let jb := b1.steps.length - 1
        have hjb : b1.seqAt jb = some bB.sequent := b.pushTree_new _ _ _
        have hi1 : b1.seqAt idx = some ⟨Γ, (B :: ys).map ndtNF ++ Δ⟩ := b.pushTree_old _ _ _ hseq
        let m : BDKSeq (NDTForm n) := ⟨Γ, ys.map ndtNF ++ (B :: Δ)⟩
        have hmnf : m.allForm NDTForm.isNormalForm = true := by
          simp [m, BDKSeq.allForm, hBys.1, hΓ, hΔ, ndtNF_isNormalForm]
        have hvc : (LNDTStep.cut idx jb (ndtNF B) m).isValid (b1.steps.map LNDTStep.sequent) = true := by
          dsimp only [LNDTBuf.seqAt] at hjb hi1; simp only [LNDTStep.isValid, hjb, hi1, hseqbB]
          simp only [m, Bool.and_eq_true, listSubBool_eq_true_iff]
          refine ⟨⟨⟨fun _ h => h, fun Y hY => by
              rcases List.mem_append.mp hY with h1 | h2
              · rcases List.mem_cons.mp h1 with rfl | h1'
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_append_left _ h1')
              · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ h2))⟩,
            fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self⟩,
            fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_append_right _ List.mem_cons_self⟩
        let b2 := b1.push (.cut idx jb (ndtNF B) m) hvc hmnf
        obtain ⟨b3, idx3, hseq3, hsz3⟩ :=
          ih Γ (B :: Δ) b2 b1.steps.length hBys.2 hΓ (by simp [hBys.1, hΔ]) (b1.push_new _ hvc hmnf)
        let Sfin : BDKSeq (NDTForm n) := ⟨Γ, (B :: ys) ++ Δ⟩
        have hvs : (LNDTStep.struct idx3 Sfin).isValid (b3.steps.map LNDTStep.sequent) = true := by
          dsimp only [LNDTBuf.seqAt] at hseq3; simp only [LNDTStep.isValid, hseq3]
          simp only [Sfin, Bool.and_eq_true, listSubBool_eq_true_iff];
            exact ⟨fun _ h => h, fun Y hY => by simp at hY ⊢; tauto⟩
        have hSfnf : Sfin.allForm NDTForm.isNormalForm = true := by simp [Sfin, BDKSeq.allForm, hBys.1, hBys.2, hΓ, hΔ]
        let b4 := b3.push (.struct idx3 Sfin) hvs hSfnf
        refine ⟨b4, b3.steps.length, b3.push_new _ hvs hSfnf, ?_⟩
        have hb4 : b4.size = b3.size + Sfin.size NDTForm.size := b3.push_size _ hvs hSfnf
        have hb2 : b2.size = b.size + bB.size + m.size NDTForm.size := by
          dsimp only [b2]; rw [b1.push_size _ hvc hmnf]; dsimp only [b1]; rw [b.pushTree_size bB hvbB habB]; rfl
        have hns := seqNDTNF_size_le ⟨ys, []⟩
        simp only [seqNDTNF, BDKSeq.size, List.map_nil, List.sum_nil, Nat.add_zero] at hns
        have hst :=
          discharge_nf_step_suc B.size_pos hszbB (by omega : ((ys.map ndtNF).map NDTForm.size).sum
          ≤ 5 * ((ys.map NDTForm.size).sum + 1) ^ 2)
          (g := (Γ.map NDTForm.size).sum) (d := (Δ.map NDTForm.size).sum) ys.length
        simp only [Sfin, m, BDKSeq.size, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
          List.length_cons] at hb4 hb2 hsz3 ⊢
        omega
  obtain ⟨b₀, idxMap, hmap, hsz₀⟩ := hcompile [] π.steps ⟨[], rfl, rfl⟩ id π.valid (fun _ _ h => by simp at h)
  have hgoal₀ : b₀.seqAt (idxMap (π.steps.length - 1)) = some (seqNDTNF goal) :=
    hmap _ _ (by
      rw [List.nil_append]
      let seqs := π.steps.map LNDTStep.sequent
      change seqs[π.steps.length - 1]? = some goal
      dsimp only [seqs]
      rw [List.getElem?_map,
        List.getElem?_eq_getElem (by have := List.length_pos_of_ne_nil π.nonempty; omega),
        Option.map_some, ← List.getLast_eq_getElem π.nonempty, π.last_eq])
  simp only [BDKSeq.allForm, Bool.and_eq_true] at hnf
  obtain ⟨b₁, idx₁, hseq₁, hsz₁⟩ := hdisch_ant goal.ant [] (goal.suc.map ndtNF) b₀ (idxMap (π.steps.length - 1))
    hnf.1 rfl (by simp [ndtNF_isNormalForm]) (by simpa [seqNDTNF] using hgoal₀)
  obtain ⟨b₂, idx₂, hseq₂, hsz₂⟩ := hdisch_suc goal.suc goal.ant [] b₁ idx₁ hnf.2 hnf.1 rfl (by simpa using hseq₁)
  have hvsf : (LNDTStep.struct idx₂ goal).isValid (b₂.steps.map LNDTStep.sequent) = true := by
    dsimp only [LNDTBuf.seqAt] at hseq₂; simp only [LNDTStep.isValid, hseq₂]
    simp only [Bool.and_eq_true, listSubBool_eq_true_iff];
      exact ⟨fun _ h => by simpa using h, fun _ h => by simpa using h⟩
  have hgnf : goal.allForm NDTForm.isNormalForm = true := by simp [BDKSeq.allForm, hnf.1, hnf.2]
  let b₃ := b₂.push (.struct idx₂ goal) hvsf hgnf
  refine ⟨{ steps := b₃.steps, valid := b₃.valid, nonempty := by simp [b₃, LNDTBuf.push],
            last_eq := by simp [b₃, LNDTBuf.push, LNDTStep.sequent] }, b₃.allP, ?_⟩
  have hb3 : b₃.size = b₂.size + goal.size NDTForm.size := b₂.push_size _ hvsf hgnf
  have hgoal_le : goal.size NDTForm.size ≤ π.size := by
    simpa [LNDTProof.size,
      π.last_eq] using mem_sz_le_sum (fun s : LNDTStep n => s.sequent.size NDTForm.size) (List.getLast_mem π.nonempty)
  have hP0 : 1 ≤ π.size := Nat.le_trans (goal.size_pos NDTForm.size) hgoal_le
  have hfin := thm4_6_final_bound (goal := goal) (S1 := b₀.size + goal.size NDTForm.size) hgoal_le hP0
  have hb0 : b₀.size ≤ 500 * (π.size + 1) ^ 6 := by
    have h1 : 500 * π.size * (π.size + 1) ^ 4 ≤ 500 * (π.size + 1) ^ 5 := by
      have := Nat.mul_le_mul_right ((π.size + 1) ^ 4) (show 500 * π.size ≤ 500 * (π.size + 1) by omega)
      have : 500 * (π.size + 1) * (π.size + 1) ^ 4 = 500 * (π.size + 1) ^ 5 := by ring
      omega
    have h2 : (π.size + 1) ^ 5 ≤ (π.size + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
    have hsz0' : b₀.size ≤ 500 * π.size * (π.size + 1) ^ 4 := by
      simpa [LNDTBuf.size, LNDTProof.size] using hsz₀
    omega
  have hgS : goal.size NDTForm.size ≤ (π.size + 1) ^ 6 :=
    Nat.le_trans (by omega : goal.size NDTForm.size ≤ π.size + 1) (pow_le_pow_one_right (by omega) (by decide : 1 ≤ 6))
  change b₃.size ≤ 2000 * (π.size + 1) ^ 6
  simp only [List.map_nil, List.sum_nil, Nat.mul_zero, Nat.add_zero] at hsz₁ hsz₂ hfin
  omega

end PNP.BDK20LNDTNormalFormTheorem
