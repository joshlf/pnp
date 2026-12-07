/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BoundedArithHierarchyCore
import PNP.BoundedArithmeticCollapseCore
import PNP.BoundedArithmeticCollapseWitnessing
import PNP.BussS12WitnessingCore
import PNP.BussS12Witnessing

/-!
# Arbitrary-Level `Sⁱ₂ ↔ FP^{Σᵖ_{i-1}}` Witnessing (Theorem 2)

This module proves **Theorem 2** (Buss 1986, Ch. 4–5 arbitrary-level `Sⁱ₂ ↔ FP^{Σᵖ_{i-1}}`
witnessing) uniformly across every level `i ≥ 1` of the bounded-arithmetic hierarchy `Sⁱ₂`,
building on `PNP.BoundedArithHierarchyCore` (with Theorem 3 `Tⁱ₂ ↔ PLS^{Σᵖ_{i-1}}` continuing in
`PNP.BoundedArithHierarchyPLSWitnessing` and Theorem 4 Buss 1990 `∀Σᵢ₊₁ᵇ`-conservativity,
arbitrary-level KPT collapses, and unified synthesis in `PNP.BoundedArithHierarchyConservativity`):

1. **Section 1 — Arbitrary-Level `Σᵢᵇ` Witnessing Semantics & Level-`i` Oracle Checkers:**
   - Level-uniform `witnessBoolK` matching `BussS12WitnessingCore.witnessBool` on `Σ₁ᵇ`,
   - Polynomial witness trimming (`trimWitnessFunc2_spec_K`) and existential witness bounding
     (`sat_implies_bounded_witnessBoolK`) for arbitrary `BussForm ctx`,
   - Exact maximization and `O(log |t|)`-query bounds for `binSearchMax_i` and `binSearchLog_i`,
   - Level-inductive `FP^{Σᵖ_{lvl}}` checkers (`witnessCheckOPV1_i`, `sigmaKbDecider`,
     `piKbDecider`, `lowerKbDecider`) and witness finders (`lowerKbWitnessFinder`) for all `lvl`.
2. **Section 2 — Theorem 2 (Buss 1986 Arbitrary-Level `Sⁱ₂ ↔ FP^{Σᵖ_{i-1}}` Witnessing):**
   - Uniform induction on `Si2Proof (lvl + 1)` (`si2_sequent_witnessing_opv1`) yielding
     `si2_sigma_i_b_witnessing_fp_sigmaP` for EVERY `i ≥ 1` simultaneously,
   - `i = 1` specialization (`si2_one_witnessing_bm_fp`) compiling to physical clocked
     `BinaryMachine` `BMPolyTimeFn` (`FP`), and `i = 2` specialization (`si2_two_witnessing_fp_np`)
     recovering `FP^{NP}`.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BoundedArithHierarchyWitnessing

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.BoundedArithmeticCollapseCore
open PNP.BoundedArithmeticCollapseWitnessing
open PNP.BoundedArithHierarchyCore
open PNP.HeytingFPBinaryBridge
open PNP.HeytingRefutationLattice

private theorem fin_sum_one (f : Fin 1 → Nat) : Finset.univ.sum f = f 0 := by
  have h : (Finset.univ : Finset (Fin 1)) = {0} := by decide
  rw [h, Finset.sum_singleton]

private theorem fin_sum_two (f : Fin 2 → Nat) : Finset.univ.sum f = f 0 + f 1 := by
  have h : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [h, Finset.sum_pair (by decide)]

private theorem fin_sum_three (f : Fin 3 → Nat) : Finset.univ.sum f = f 0 + f 1 + f 2 := by
  have h : (Finset.univ : Finset (Fin 3)) = insert 0 {1, 2} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_pair (by decide), Nat.add_assoc]

private theorem ite_bool_not (b : Bool) :
    (if (if b = true then (1 : Nat) else 0) = 0 then (1 : Nat) else 0) =
      if (!b) = true then 1 else 0 := by cases b <;> rfl

private theorem ite_bool_and (a b : Bool) :
    (if (if a = true then (1 : Nat) else 0) ≠ 0 ∧
        (if b = true then (1 : Nat) else 0) ≠ 0 then (1 : Nat) else 0) =
      if (a && b) = true then 1 else 0 := by cases a <;> cases b <;> rfl

private theorem ite_bool_or (a b : Bool) :
    (if (if a = true then (1 : Nat) else 0) ≠ 0 ∨
        (if b = true then (1 : Nat) else 0) ≠ 0 then (1 : Nat) else 0) =
      if (a || b) = true then 1 else 0 := by cases a <;> cases b <;> rfl

private theorem ite_prop_bool_and (P : Prop) [Decidable P] (b : Bool) :
    (if (if P then (1 : Nat) else 0) ≠ 0 ∧
        (if b = true then (1 : Nat) else 0) ≠ 0 then (1 : Nat) else 0) =
      if (decide P && b) = true then 1 else 0 := by
  by_cases h : P <;> cases b <;> simp [h]

@[simp] private theorem consEnv_one {k : Nat} (a b : Nat) (ρ : Fin k → Nat) :
    consEnv a (consEnv b ρ) 1 = b := rfl

@[simp] private theorem consEnv_two {k : Nat} (a b c : Nat) (ρ : Fin k → Nat) :
    consEnv a (consEnv b (consEnv c ρ)) 2 = c := rfl

@[simp] private theorem consEnv_three {k : Nat} (a b c d : Nat) (ρ : Fin k → Nat) :
    consEnv a (consEnv b (consEnv c (consEnv d ρ))) 3 = d := rfl

private theorem evalOPV1_i_comp_fst_shift {lvl ctx : Nat} (f : OraclePV1Func_i lvl (ctx + 1))
    (w : Nat) (ρ : Fin ctx → Nat) :
    evalOPV1_i (.comp f (Fin.cases (fstOPV1_i (.proj 0)) (fun i => .proj i.succ))) (consEnv w ρ) =
      evalOPV1_i f (consEnv (fstNat w) ρ) := by
  rw [evalOPV1_i]; congr 1; funext j; cases j using Fin.cases <;>
    simp [evalOPV1_i_fst, evalOPV1_i]

private theorem evalOPV1_i_comp_snd_shift {lvl ctx : Nat} (f : OraclePV1Func_i lvl (ctx + 1))
    (w : Nat) (ρ : Fin ctx → Nat) :
    evalOPV1_i (.comp f (Fin.cases (sndOPV1_i (.proj 0)) (fun i => .proj i.succ))) (consEnv w ρ) =
      evalOPV1_i f (consEnv (sndNat w) ρ) := by
  rw [evalOPV1_i]; congr 1; funext j; cases j using Fin.cases <;>
    simp [evalOPV1_i_snd, evalOPV1_i]

private theorem evalOPV1_i_comp_zero_shift {lvl ctx : Nat} (f : OraclePV1Func_i lvl (ctx + 1))
    (ρ : Fin ctx → Nat) :
    evalOPV1_i (.comp f (Fin.cases (.zero ctx) (fun i => .proj i))) ρ =
      evalOPV1_i f (consEnv 0 ρ) := by
  rw [evalOPV1_i]; congr 1; funext j; cases j using Fin.cases <;> rfl

private theorem evalOPV1_i_lrn_succ {lvl k : Nat} (base : OraclePV1Func_i lvl k)
    (h0 h1 : OraclePV1Func_i lvl (k + 2)) (bd : OraclePV1Func_i lvl (k + 1))
    (m : Nat) (xs : Fin k → Nat) :
    evalOPV1_i (.lrn base h0 h1 bd) (consEnv (m + 1) xs) =
      min (if (m + 1) % 2 = 0 then
          evalOPV1_i h0 (consEnv (m + 1) (consEnv (evalOPV1_i (.lrn base h0 h1 bd) (consEnv ((m + 1) / 2) xs)) xs))
        else
          evalOPV1_i h1 (consEnv (m + 1) (consEnv (evalOPV1_i (.lrn base h0 h1 bd) (consEnv ((m + 1) / 2) xs)) xs)))
        (evalOPV1_i bd (consEnv (m + 1) xs)) := by
  simp only [evalOPV1_i, tailEnv_consEnv, consEnv_zero, evalLRN]

private theorem evalOPV1_i_lrn_same_succ {lvl k : Nat} (base : OraclePV1Func_i lvl k)
    (step : OraclePV1Func_i lvl (k + 2)) (bd : OraclePV1Func_i lvl (k + 1))
    (m : Nat) (xs : Fin k → Nat) :
    evalOPV1_i (.lrn base step step bd) (consEnv (m + 1) xs) =
      min (evalOPV1_i step (consEnv (m + 1)
        (consEnv (evalOPV1_i (.lrn base step step bd) (consEnv ((m + 1) / 2) xs)) xs)))
        (evalOPV1_i bd (consEnv (m + 1) xs)) := by
  rw [evalOPV1_i_lrn_succ, ite_self]

private theorem seqGetNat_padAppend_len (wm arr val h1 h2 y : Nat)
    (hbl : bitLen h2 = bitLen h1 + 1) (hfit : bitLen val ≤ bitLen wm) (hy : y ≤ bitLen h2) :
    seqGetNat (pairNat (pairNat wm h2) (padAppendNat wm arr val)) y =
      if y = bitLen h2 then val else seqGetNat (pairNat (pairNat wm h1) arr) y := by
  simp only [seqGetNat, fstNat_pairNat, sndNat_pairNat]
  by_cases hlast : y = bitLen h2
  · subst hlast
    simp only [↓reduceIte, Nat.sub_self, Nat.zero_mul, Nat.pow_zero, Nat.div_one]
    exact (seqGetNat_padAppend_step wm arr val hfit).1
  · simp only [hlast, ↓reduceIte]
    have hsub : bitLen h2 - y = (bitLen h1 - y) + 1 := by omega
    rw [hsub, Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm _ (2 ^ bitLen wm),
      ← Nat.div_div_eq_div_mul, (seqGetNat_padAppend_step wm arr val hfit).2]

private theorem bitLen_pow2_sub_one : ∀ m : Nat, bitLen (2 ^ m - 1) = m
  | 0 => by simp [bitLen_zero]
  | m + 1 => by
      have hpos : 2 ^ (m + 1) - 1 ≠ 0 := by
        have h := Nat.two_pow_pos m; rw [Nat.pow_succ]; omega
      rw [bitLen_pos hpos]
      have hdiv : (2 ^ (m + 1) - 1) / 2 = 2 ^ m - 1 := by
        have h := Nat.two_pow_pos m; rw [Nat.pow_succ]; omega
      rw [hdiv, bitLen_pow2_sub_one m]

private def maxWitNat (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => if p (n + 1) then n + 1 else maxWitNat p n

private theorem maxWitNat_le (p : Nat → Bool) : ∀ n, maxWitNat p n ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => by
      dsimp only [maxWitNat]; split
      · exact Nat.le_refl _
      · exact Nat.le_trans (maxWitNat_le p n) (Nat.le_succ n)

private theorem maxWitNat_spec (p : Nat → Bool) : ∀ {n w0 : Nat}, w0 ≤ n → p w0 = true →
    p (maxWitNat p n) = true ∧ ∀ w, w ≤ n → p w = true → w ≤ maxWitNat p n
  | 0, w0, hw0, hp0 => by
      have h0 : w0 = 0 := by omega
      subst h0; exact ⟨hp0, fun w hw _ => by omega⟩
  | n + 1, w0, hw0, hp0 => by
      dsimp only [maxWitNat]
      cases hc : p (n + 1) with
      | true => exact ⟨hc, fun w hw _ => hw⟩
      | false =>
          have hlt : w0 ≤ n := by
            by_contra hge; have heq : w0 = n + 1 := by omega
            rw [heq] at hp0; rw [hc] at hp0; cases hp0
          obtain ⟨hok, hmax⟩ := maxWitNat_spec p hlt hp0
          refine ⟨hok, fun w hw hpw => ?_⟩
          have hwlt : w ≤ n := by
            by_contra hge; have heq : w = n + 1 := by omega
            rw [heq] at hpw; rw [hc] at hpw; cases hpw
          exact hmax w hwlt hpw

/-! ## Section 1: Uniform `Σᵢᵇ` Witnessing Semantics, Binary Search, & Level-`i` Oracle Checkers -/

/-- Level-uniform witness verification predicate `witnessBoolK ρ w φ` for any `BussForm ctx`:
checks witnesses for `conj`, `disj`, `exB`, `exSharp`, `allSharp` and evaluates lower-level
negations, implication antecedents, and bounded universal subformulas via `evalBussFormBool`. -/
def witnessBoolK : ∀ {ctx : Nat}, (Fin ctx → Nat) → Nat → BussForm ctx → Bool
  | _, _, _, .bot => false
  | _, _, _, .top => true
  | _, ρ, _, .eq t₁ t₂ => decide (evalTermPure ρ t₁ = evalTermPure ρ t₂)
  | _, ρ, _, .le t₁ t₂ => decide (evalTermPure ρ t₁ ≤ evalTermPure ρ t₂)
  | _, ρ, _, .neg φ => !(evalBussFormBool ρ φ)
  | _, ρ, w, .conj φ ψ => witnessBoolK ρ (fstNat w) φ && witnessBoolK ρ (sndNat w) ψ
  | _, ρ, w, .disj φ ψ => witnessBoolK ρ (fstNat w) φ || witnessBoolK ρ (sndNat w) ψ
  | _, ρ, w, .impl φ ψ => !(evalBussFormBool ρ φ) || witnessBoolK ρ w ψ
  | _, ρ, w, .exB t φ =>
      decide (fstNat w ≤ evalTermPure ρ t) && witnessBoolK (consEnv (fstNat w) ρ) (sndNat w) φ
  | _, ρ, _, .allB t φ => evalBussFormBool ρ (.allB t φ)
  | _, ρ, w, .exSharp t φ =>
      decide (fstNat w ≤ bitLen (evalTermPure ρ t)) &&
        witnessBoolK (consEnv (fstNat w) ρ) (sndNat w) φ
  | _, ρ, w, .allSharp t φ =>
      (List.range (bitLen (evalTermPure ρ t) + 1)).all (fun y =>
        witnessBoolK (consEnv y ρ) (seqGetNat w y) φ)

/-- Conjunction witnessing over a sequent antecedent list `Γ`. -/
def witnessAllK {ctx : Nat} (ρ : Fin ctx → Nat) : Nat → List (BussForm ctx) → Bool
  | _, [] => true
  | w, φ :: Γ => witnessBoolK ρ (fstNat w) φ && witnessAllK ρ (sndNat w) Γ

/-- Disjunction witnessing over a sequent succedent list `Δ`. -/
def witnessAnyK {ctx : Nat} (ρ : Fin ctx → Nat) : Nat → List (BussForm ctx) → Bool
  | _, [] => false
  | w, φ :: Δ => witnessBoolK ρ (fstNat w) φ || witnessAnyK ρ (sndNat w) Δ

/-- `witnessBoolK` coincides identically with `BussS12WitnessingCore.witnessBool` on every `Σ₁ᵇ`
formula. -/
theorem witnessBoolK_eq_witnessBool : ∀ {ctx : Nat} (ρ : Fin ctx → Nat) (w : Nat)
    {φ : BussForm ctx}, IsSigma1b φ = true → witnessBoolK ρ w φ = witnessBool ρ w φ
  | _, _, _, .bot, _ | _, _, _, .top, _ | _, _, _, .eq _ _, _ | _, _, _, .le _ _, _ => rfl
  | _, ρ, _, .neg φ, h0 => by
      simp only [witnessBoolK, witnessBool, evalBussFormBool_eq_evalSigma0b ρ h0]
  | _, ρ, w, .conj φ ψ, h => by
      simp only [IsSigma1b, Bool.and_eq_true] at h
      simp only [witnessBoolK, witnessBool, witnessBoolK_eq_witnessBool ρ _ h.1,
        witnessBoolK_eq_witnessBool ρ _ h.2]
  | _, ρ, w, .disj φ ψ, h => by
      simp only [IsSigma1b, Bool.and_eq_true] at h
      simp only [witnessBoolK, witnessBool, witnessBoolK_eq_witnessBool ρ _ h.1,
        witnessBoolK_eq_witnessBool ρ _ h.2]
  | _, ρ, w, .impl φ ψ, h => by
      simp only [IsSigma1b, Bool.and_eq_true] at h
      simp only [witnessBoolK, witnessBool, evalBussFormBool_eq_evalSigma0b ρ h.1,
        witnessBoolK_eq_witnessBool ρ w h.2]
  | _, ρ, w, .exB t φ, h => by
      simp only [witnessBoolK, witnessBool, witnessBoolK_eq_witnessBool (consEnv (fstNat w) ρ) _ h]
  | _, _, _, .allB _ _, h => by cases h
  | _, ρ, w, .exSharp t φ, h => by
      simp only [witnessBoolK, witnessBool, witnessBoolK_eq_witnessBool (consEnv (fstNat w) ρ) _ h]
  | _, ρ, w, .allSharp t φ, h => by
      simp only [witnessBoolK, witnessBool]
      congr 1; funext y; exact witnessBoolK_eq_witnessBool (consEnv y ρ) _ h

/-- Every valid witness for `witnessBoolK` implies standard-model satisfaction `Sat ρ φ`. -/
theorem witnessBoolK_implies_sat : ∀ {ctx : Nat} (ρ : Fin ctx → Nat) (w : Nat) (φ : BussForm ctx),
    witnessBoolK ρ w φ = true → Sat ρ φ
  | _, _, _, .bot, h => by cases h
  | _, _, _, .top, _ => trivial
  | _, ρ, _, .eq t₁ t₂, h => by
      simp only [witnessBoolK, decide_eq_true_eq] at h; exact h
  | _, ρ, _, .le t₁ t₂, h => by
      simp only [witnessBoolK, decide_eq_true_eq] at h; exact h
  | _, ρ, _, .neg φ, h => by
      simp only [witnessBoolK, Bool.not_eq_true'] at h
      exact (evalBussFormBool_eq_false_iff_not_sat ρ φ).mp h
  | _, ρ, w, .conj φ ψ, h => by
      simp only [witnessBoolK, Bool.and_eq_true] at h
      exact ⟨witnessBoolK_implies_sat ρ (fstNat w) φ h.1,
        witnessBoolK_implies_sat ρ (sndNat w) ψ h.2⟩
  | _, ρ, w, .disj φ ψ, h => by
      simp only [witnessBoolK, Bool.or_eq_true] at h
      exact h.elim (fun h1 => Or.inl (witnessBoolK_implies_sat ρ (fstNat w) φ h1))
        (fun h2 => Or.inr (witnessBoolK_implies_sat ρ (sndNat w) ψ h2))
  | _, ρ, w, .impl φ ψ, h => by
      simp only [witnessBoolK, Bool.or_eq_true, Bool.not_eq_true'] at h
      intro hφ
      rcases h with hf | hψ
      · exact False.elim ((evalBussFormBool_eq_false_iff_not_sat ρ φ).mp hf hφ)
      · exact witnessBoolK_implies_sat ρ w ψ hψ
  | _, ρ, w, .exB t φ, h => by
      simp only [witnessBoolK, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨fstNat w, h.1, witnessBoolK_implies_sat (consEnv (fstNat w) ρ) (sndNat w) φ h.2⟩
  | _, ρ, _, .allB t φ, h => (evalBussFormBool_iff_sat ρ (.allB t φ)).mp h
  | _, ρ, w, .exSharp t φ, h => by
      simp only [witnessBoolK, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨fstNat w, h.1, witnessBoolK_implies_sat (consEnv (fstNat w) ρ) (sndNat w) φ h.2⟩
  | _, ρ, w, .allSharp t φ, h => by
      simp only [witnessBoolK, List.all_eq_true, List.mem_range] at h
      intro y hy
      exact witnessBoolK_implies_sat (consEnv y ρ) (seqGetNat w y) φ (h y (by omega))

/-- `witnessBoolK` commutes with variable renaming. -/
theorem witnessBoolK_rename : ∀ {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) (ρ : Fin c₂ → Nat)
    (w : Nat) (φ : BussForm c₁),
    witnessBoolK ρ w (φ.rename r) = witnessBoolK (fun i => ρ (r i)) w φ
  | _, _, _, _, _, .bot | _, _, _, _, _, .top => rfl
  | _, _, r, ρ, _, .eq t₁ t₂ => by
      simp only [BussForm.rename, witnessBoolK, evalTermPure, evalTerm_rename]
      rfl
  | _, _, r, ρ, _, .le t₁ t₂ => by
      simp only [BussForm.rename, witnessBoolK, evalTermPure, evalTerm_rename]
      rfl
  | _, _, r, ρ, _, .neg φ => by simp only [BussForm.rename, witnessBoolK, evalBussFormBool_rename]
  | _, _, r, ρ, w, .conj φ ψ => by
      simp only [BussForm.rename, witnessBoolK, witnessBoolK_rename r ρ _ φ,
        witnessBoolK_rename r ρ _ ψ]
  | _, _, r, ρ, w, .disj φ ψ => by
      simp only [BussForm.rename, witnessBoolK, witnessBoolK_rename r ρ _ φ,
        witnessBoolK_rename r ρ _ ψ]
  | _, _, r, ρ, w, .impl φ ψ => by
      simp only [BussForm.rename, witnessBoolK, evalBussFormBool_rename,
        witnessBoolK_rename r ρ w ψ]
  | _, _, r, ρ, w, .exB t φ => by
      simp only [BussForm.rename, witnessBoolK, evalTermPure, evalTerm_rename,
        witnessBoolK_rename (liftRen r) (consEnv (fstNat w) ρ) (sndNat w) φ]
      congr 2; funext i; cases i using Fin.cases <;> rfl
  | _, _, r, ρ, _, .allB t φ => by
      simp only [BussForm.rename, witnessBoolK]; exact evalBussFormBool_rename r ρ (.allB t φ)
  | _, _, r, ρ, w, .exSharp t φ => by
      simp only [BussForm.rename, witnessBoolK, evalTermPure, evalTerm_rename,
        witnessBoolK_rename (liftRen r) (consEnv (fstNat w) ρ) (sndNat w) φ]
      congr 2; funext i; cases i using Fin.cases <;> rfl
  | _, _, r, ρ, w, .allSharp t φ => by
      simp only [BussForm.rename, witnessBoolK, evalTermPure, evalTerm_rename]
      congr 1; funext y
      rw [witnessBoolK_rename (liftRen r) (consEnv y ρ) (seqGetNat w y) φ]
      congr 1; funext i; cases i using Fin.cases <;> rfl

/-- `witnessBoolK` commutes with term substitution. -/
theorem witnessBoolK_subst : ∀ {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂) (ρ : Fin c₂ → Nat)
    (w : Nat) (φ : BussForm c₁),
    witnessBoolK ρ w (φ.subst σ) = witnessBoolK (fun i => evalTermPure ρ (σ i)) w φ
  | _, _, _, _, _, .bot | _, _, _, _, _, .top => rfl
  | _, _, σ, ρ, _, .eq t₁ t₂ => by
      simp only [BussForm.subst, witnessBoolK, evalTermPure, evalTerm_subst]
      rfl
  | _, _, σ, ρ, _, .le t₁ t₂ => by
      simp only [BussForm.subst, witnessBoolK, evalTermPure, evalTerm_subst]
      rfl
  | _, _, σ, ρ, _, .neg φ => by simp only [BussForm.subst, witnessBoolK, evalBussFormBool_subst]
  | _, _, σ, ρ, w, .conj φ ψ => by
      simp only [BussForm.subst, witnessBoolK, witnessBoolK_subst σ ρ _ φ,
        witnessBoolK_subst σ ρ _ ψ]
  | _, _, σ, ρ, w, .disj φ ψ => by
      simp only [BussForm.subst, witnessBoolK, witnessBoolK_subst σ ρ _ φ,
        witnessBoolK_subst σ ρ _ ψ]
  | _, _, σ, ρ, w, .impl φ ψ => by
      simp only [BussForm.subst, witnessBoolK, evalBussFormBool_subst, witnessBoolK_subst σ ρ w ψ]
  | _, _, σ, ρ, w, .exB t φ => by
      simp only [BussForm.subst, witnessBoolK, evalTermPure, evalTerm_subst,
        witnessBoolK_subst (liftSubst σ) (consEnv (fstNat w) ρ) (sndNat w) φ]
      congr 2; funext i; cases i using Fin.cases with
      | zero => rfl
      | succ j => simp only [liftSubst, Fin.cases_succ, evalTerm_rename, consEnv_succ]
  | _, _, σ, ρ, _, .allB t φ => by
      simp only [BussForm.subst, witnessBoolK]; exact evalBussFormBool_subst σ ρ (.allB t φ)
  | _, _, σ, ρ, w, .exSharp t φ => by
      simp only [BussForm.subst, witnessBoolK, evalTermPure, evalTerm_subst,
        witnessBoolK_subst (liftSubst σ) (consEnv (fstNat w) ρ) (sndNat w) φ]
      congr 2; funext i; cases i using Fin.cases with
      | zero => rfl
      | succ j => simp only [liftSubst, Fin.cases_succ, evalTerm_rename, consEnv_succ]
  | _, _, σ, ρ, w, .allSharp t φ => by
      simp only [BussForm.subst, witnessBoolK, evalTermPure, evalTerm_subst]
      congr 1; funext y
      rw [witnessBoolK_subst (liftSubst σ) (consEnv y ρ) (seqGetNat w y) φ]
      congr 1; funext i; cases i using Fin.cases with
      | zero => rfl
      | succ j => simp only [liftSubst, Fin.cases_succ, evalTermPure, evalTerm_rename, consEnv_succ]

/-- `witnessAllK` is preserved under renaming with `Fin.succ`. -/
theorem witnessAllK_map_rename_succ {ctx : Nat} (y : Nat) (ρ : Fin ctx → Nat) (w : Nat) :
    ∀ Γ : List (BussForm ctx),
      witnessAllK (consEnv y ρ) w (Γ.map (·.rename Fin.succ)) = witnessAllK ρ w Γ
  | [] => rfl
  | φ :: Γ => by
      simp only [List.map_cons, witnessAllK, witnessBoolK_rename, consEnv_succ,
        witnessAllK_map_rename_succ y ρ (sndNat w) Γ]

/-- `witnessAnyK` is preserved under renaming with `Fin.succ`. -/
theorem witnessAnyK_map_rename_succ {ctx : Nat} (y : Nat) (ρ : Fin ctx → Nat) (w : Nat) :
    ∀ Δ : List (BussForm ctx),
      witnessAnyK (consEnv y ρ) w (Δ.map (·.rename Fin.succ)) = witnessAnyK ρ w Δ
  | [] => rfl
  | φ :: Δ => by
      simp only [List.map_cons, witnessAnyK, witnessBoolK_rename, consEnv_succ,
        witnessAnyK_map_rename_succ y ρ (sndNat w) Δ]

/-- Pure `PV₁` witness trimmer `trimWitnessFunc2` enforces bit-length bound
`(witBoundPoly2 φ).eval (maxBitLen ρ)` and preserves `witnessBoolK` for EVERY `BussForm ctx`
at arbitrary hierarchy level. -/
theorem trimWitnessFunc2_spec_K : ∀ {ctx : Nat} (φ : BussForm ctx) (ρ : Fin ctx → Nat) (w : Nat),
    bitLen (evalPV1Pure (trimWitnessFunc2 φ) (consEnv w ρ)) ≤ (witBoundPoly2 φ).eval (maxBitLen ρ) ∧
    (witnessBoolK ρ w φ = true →
      witnessBoolK ρ (evalPV1Pure (trimWitnessFunc2 φ) (consEnv w ρ)) φ = true)
  | _, .bot, _, _ | _, .top, _, _ | _, .eq _ _, _, _ | _, .le _ _, _, _
  | _, .neg _, _, _ | _, .allB _ _, _, _ =>
      ⟨by simp only [trimWitnessFunc2, evalPV1Pure_zero, bitLen_zero]; exact Nat.zero_le _, id⟩
  | _, .conj φ ψ, ρ, w => by
      have h1 := trimWitnessFunc2_spec_K φ ρ (fstNat w)
      have h2 := trimWitnessFunc2_spec_K ψ ρ (sndNat w)
      simp only [trimWitnessFunc2, witBoundPoly2, evalPV1Pure_pairFn]
      have hc1 : evalPV1Pure (.comp (trimWitnessFunc2 φ)
          (Fin.cases (fstFn (.proj 0)) (fun i => .proj i.succ))) (consEnv w ρ) =
          evalPV1Pure (trimWitnessFunc2 φ) (consEnv (fstNat w) ρ) := by
        simp only [evalPV1Pure_comp]; congr 1; funext i; cases i using Fin.cases <;>
          simp [evalPV1Pure_fstFn, evalPV1Pure_proj]
      have hc2 : evalPV1Pure (.comp (trimWitnessFunc2 ψ)
          (Fin.cases (sndFn (.proj 0)) (fun i => .proj i.succ))) (consEnv w ρ) =
          evalPV1Pure (trimWitnessFunc2 ψ) (consEnv (sndNat w) ρ) := by
        simp only [evalPV1Pure_comp]; congr 1; funext i; cases i using Fin.cases <;>
          simp [evalPV1Pure_sndFn, evalPV1Pure_proj]
      rw [hc1, hc2]
      refine ⟨pair_bitLen_poly_bound h1.1 h2.1, fun hw => ?_⟩
      simp only [witnessBoolK, fstNat_pairNat, sndNat_pairNat, Bool.and_eq_true] at hw ⊢
      exact ⟨h1.2 hw.1, h2.2 hw.2⟩
  | _, .disj φ ψ, ρ, w => by
      have h1 := trimWitnessFunc2_spec_K φ ρ (fstNat w)
      have h2 := trimWitnessFunc2_spec_K ψ ρ (sndNat w)
      simp only [trimWitnessFunc2, witBoundPoly2, evalPV1Pure_pairFn]
      have hc1 : evalPV1Pure (.comp (trimWitnessFunc2 φ)
          (Fin.cases (fstFn (.proj 0)) (fun i => .proj i.succ))) (consEnv w ρ) =
          evalPV1Pure (trimWitnessFunc2 φ) (consEnv (fstNat w) ρ) := by
        simp only [evalPV1Pure_comp]; congr 1; funext i; cases i using Fin.cases <;>
          simp [evalPV1Pure_fstFn, evalPV1Pure_proj]
      have hc2 : evalPV1Pure (.comp (trimWitnessFunc2 ψ)
          (Fin.cases (sndFn (.proj 0)) (fun i => .proj i.succ))) (consEnv w ρ) =
          evalPV1Pure (trimWitnessFunc2 ψ) (consEnv (sndNat w) ρ) := by
        simp only [evalPV1Pure_comp]; congr 1; funext i; cases i using Fin.cases <;>
          simp [evalPV1Pure_sndFn, evalPV1Pure_proj]
      rw [hc1, hc2]
      refine ⟨pair_bitLen_poly_bound h1.1 h2.1, fun hw => ?_⟩
      simp only [witnessBoolK, fstNat_pairNat, sndNat_pairNat, Bool.or_eq_true] at hw ⊢
      exact hw.elim (fun h => Or.inl (h1.2 h)) (fun h => Or.inr (h2.2 h))
  | _, .impl φ ψ, ρ, w => by
      have h2 := trimWitnessFunc2_spec_K ψ ρ w
      refine ⟨h2.1, fun hw => ?_⟩
      simp only [witnessBoolK, Bool.or_eq_true] at hw ⊢
      exact hw.elim Or.inl (fun h => Or.inr (h2.2 h))
  | _, .exB t φ, ρ, w => by
      let bnd := evalTermPure ρ t
      let y := min (fstNat w) bnd
      have hy_bl : bitLen y ≤ (lenPoly t.toFunc).eval (maxBitLen ρ) :=
        Nat.le_trans (bitLen_mono (Nat.min_le_right _ _))
          (by dsimp only [bnd]; rw [← evalPV1Pure_termToFunc]; exact pv1_poly_bitLen t.toFunc ρ)
      have hmb : maxBitLen (consEnv y ρ) ≤ ((lenPoly t.toFunc).max PolyBound.id).eval (maxBitLen ρ) := by
        rw [maxBitLen_consEnv]
        exact Nat.max_le.mpr ⟨Nat.le_trans hy_bl (PolyBound.le_eval_max_left _ _ _),
          Nat.le_trans (by rw [PolyBound.eval_id]; exact Nat.le_succ _)
            (PolyBound.le_eval_max_right _ _ _)⟩
      have hvSpec := trimWitnessFunc2_spec_K φ (consEnv y ρ) (sndNat w)
      have hv_bl : bitLen (evalPV1Pure (trimWitnessFunc2 φ) (consEnv (sndNat w) (consEnv y ρ))) ≤
          ((witBoundPoly2 φ).comp ((lenPoly t.toFunc).max PolyBound.id)).eval (maxBitLen ρ) :=
        Nat.le_trans hvSpec.1 (Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_comp _ _ _))
      have hout : evalPV1Pure (trimWitnessFunc2 (.exB t φ)) (consEnv w ρ) =
          pairNat y (evalPV1Pure (trimWitnessFunc2 φ) (consEnv (sndNat w) (consEnv y ρ))) := by
        simp only [trimWitnessFunc2, evalPV1Pure_pairFn]
        have hy_ev : evalPV1Pure (minFn (fstFn (.proj 0)) (.comp t.toFunc (fun i => .proj i.succ)))
            (consEnv w ρ) = y := by
          simp only [evalPV1Pure_minFn, evalPV1Pure_fstFn, evalPV1Pure_comp, evalPV1Pure_proj,
            consEnv_zero, consEnv_succ, evalPV1Pure_termToFunc, bnd, y]
        rw [hy_ev]; congr 1
        simp only [evalPV1Pure_comp]; congr 1; funext i; cases i using Fin.cases with
        | zero => simp [evalPV1Pure_sndFn, evalPV1Pure_proj]
        | succ j => cases j using Fin.cases with
          | zero => exact hy_ev
          | succ _ => rfl
      rw [hout]; refine ⟨pair_bitLen_poly_bound hy_bl hv_bl, fun hw => ?_⟩
      simp only [witnessBoolK, fstNat_pairNat, sndNat_pairNat, Bool.and_eq_true,
        decide_eq_true_eq] at hw ⊢
      have hyeq : y = fstNat w := Nat.min_eq_left hw.1
      rw [hyeq]; exact ⟨hw.1, by rw [← hyeq]; exact hvSpec.2 (by rw [hyeq]; exact hw.2)⟩
  | _, .exSharp t φ, ρ, w => by
      let bnd := bitLen (evalTermPure ρ t)
      let y := min (fstNat w) bnd
      have hy_bl : bitLen y ≤ (lenPoly t.toFunc).eval (maxBitLen ρ) :=
        Nat.le_trans (bitLen_mono (Nat.min_le_right _ _))
          (Nat.le_trans (bitLen_le_self _)
            (by dsimp only [bnd]; rw [← evalPV1Pure_termToFunc]; exact pv1_poly_bitLen t.toFunc ρ))
      have hmb : maxBitLen (consEnv y ρ) ≤ ((lenPoly t.toFunc).max PolyBound.id).eval (maxBitLen ρ) := by
        rw [maxBitLen_consEnv]
        exact Nat.max_le.mpr ⟨Nat.le_trans hy_bl (PolyBound.le_eval_max_left _ _ _),
          Nat.le_trans (by rw [PolyBound.eval_id]; exact Nat.le_succ _)
            (PolyBound.le_eval_max_right _ _ _)⟩
      have hvSpec := trimWitnessFunc2_spec_K φ (consEnv y ρ) (sndNat w)
      have hv_bl : bitLen (evalPV1Pure (trimWitnessFunc2 φ) (consEnv (sndNat w) (consEnv y ρ))) ≤
          ((witBoundPoly2 φ).comp ((lenPoly t.toFunc).max PolyBound.id)).eval (maxBitLen ρ) :=
        Nat.le_trans hvSpec.1 (Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_comp _ _ _))
      have hout : evalPV1Pure (trimWitnessFunc2 (.exSharp t φ)) (consEnv w ρ) =
          pairNat y (evalPV1Pure (trimWitnessFunc2 φ) (consEnv (sndNat w) (consEnv y ρ))) := by
        simp only [trimWitnessFunc2, evalPV1Pure_pairFn]
        have hy_ev : evalPV1Pure (minFn (fstFn (.proj 0))
            (.comp bitLenFunc (fun _ => .comp t.toFunc (fun i => .proj i.succ))))
            (consEnv w ρ) = y := by
          simp only [evalPV1Pure_minFn, evalPV1Pure_fstFn, evalPV1Pure_comp, evalPV1Pure_bitLenFunc,
            evalPV1Pure_proj, consEnv_zero, consEnv_succ, evalPV1Pure_termToFunc, bnd, y]
        rw [hy_ev]; congr 1
        simp only [evalPV1Pure_comp]; congr 1; funext i; cases i using Fin.cases with
        | zero => simp [evalPV1Pure_sndFn, evalPV1Pure_proj]
        | succ j => cases j using Fin.cases with
          | zero => exact hy_ev
          | succ _ => rfl
      rw [hout]; refine ⟨pair_bitLen_poly_bound hy_bl hv_bl, fun hw => ?_⟩
      simp only [witnessBoolK, fstNat_pairNat, sndNat_pairNat, Bool.and_eq_true,
        decide_eq_true_eq] at hw ⊢
      have hyeq : y = fstNat w := Nat.min_eq_left hw.1
      rw [hyeq]; exact ⟨hw.1, by rw [← hyeq]; exact hvSpec.2 (by rw [hyeq]; exact hw.2)⟩
  | ctx, .allSharp t φ, ρ, w => by
      let envP := (lenPoly t.toFunc).max PolyBound.id
      let inner := (witBoundPoly2 φ).comp envP
      let widthMask : PV1Func false (ctx + 1) := .comp (polyBoundFunc ctx inner) (fun i => .proj i.succ)
      let lenTerm : PV1Func false (ctx + 1) := .comp t.toFunc (fun i => .proj i.succ)
      let entryFn : PV1Func false (ctx + 2) :=
        .comp (trimWitnessFunc2 φ)
          (Fin.cases (.comp seqGetPV1Func (vec2 (.proj 1) (.proj 0)))
            (Fin.cases (.proj 0) (fun i => .proj i.succ.succ)))
      have hent_eq : ∀ y : Nat, evalPV1Pure entryFn (consEnv y (consEnv w ρ)) =
          evalPV1Pure (trimWitnessFunc2 φ) (consEnv (seqGetNat w y) (consEnv y ρ)) := by
        intro y
        simp only [entryFn, evalPV1Pure_comp]; congr 1; funext i; cases i using Fin.cases with
        | zero =>
            simp only [Fin.cases_zero, evalPV1Pure_comp, evalPV1Pure_seqGetPV1Func, vec2_zero,
              vec2_one, evalPV1Pure_proj, consEnv_zero, consEnv_one, consEnv_succ]
        | succ j => cases j using Fin.cases <;> rfl
      have hentry_bl : ∀ y ≤ bitLen (evalPV1Pure lenTerm (consEnv w ρ)),
          bitLen (evalPV1Pure entryFn (consEnv y (consEnv w ρ))) ≤
            bitLen (evalPV1Pure widthMask (consEnv w ρ)) := by
        intro y hy
        have hy' : y ≤ bitLen (evalTermPure ρ t) := by
          simpa only [lenTerm, evalPV1Pure_comp, evalPV1Pure_proj, consEnv_succ,
            evalPV1Pure_termToFunc] using hy
        rw [hent_eq y]
        have hmb : maxBitLen (consEnv y ρ) ≤ envP.eval (maxBitLen ρ) := by
          rw [maxBitLen_consEnv]
          exact Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_trans (bitLen_le_self y) hy')
              (Nat.le_trans (by rw [← evalPV1Pure_termToFunc]; exact pv1_poly_bitLen _ ρ)
                (PolyBound.le_eval_max_left _ _ _)),
            Nat.le_trans (by rw [PolyBound.eval_id]; exact Nat.le_succ _)
              (PolyBound.le_eval_max_right _ _ _)⟩
        have hspec := (trimWitnessFunc2_spec_K φ (consEnv y ρ) (seqGetNat w y)).1
        have hwv : evalPV1Pure widthMask (consEnv w ρ) =
            evalPV1Pure (polyBoundFunc ctx inner) ρ := by
          simp only [widthMask, evalPV1Pure_comp, evalPV1Pure_proj, consEnv_succ]
        rw [hwv]
        exact bitLen_mono (le_evalPV1_polyBoundFunc_of_bitLen defaultOracleFamily inner
          (Nat.le_trans hspec (Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_comp _ _ _))))
      have hbl_lt : bitLen (evalPV1Pure lenTerm (consEnv w ρ)) ≤ (lenPoly t.toFunc).eval (maxBitLen ρ) := by
        simpa only [lenTerm, evalPV1Pure_comp, evalPV1Pure_proj, consEnv_succ] using
          pv1_poly_bitLen t.toFunc ρ
      have hbl_wm : bitLen (evalPV1Pure widthMask (consEnv w ρ)) ≤
          (lenPoly (polyBoundFunc (b := false) ctx inner)).eval (maxBitLen ρ) := by
        simpa only [widthMask, evalPV1Pure_comp, evalPV1Pure_proj, consEnv_succ] using
          pv1_poly_bitLen (polyBoundFunc (b := false) ctx inner) ρ
      constructor
      · have hseq := bitLen_buildSeqPV1Func_le lenTerm widthMask entryFn (consEnv w ρ)
        dsimp only at hseq
        set B := bitLen (evalPV1Pure widthMask (consEnv w ρ))
        set L := bitLen (evalPV1Pure lenTerm (consEnv w ρ))
        set wP := lenPoly (polyBoundFunc (b := false) ctx inner)
        set tP := lenPoly t.toFunc
        set M := maxBitLen ρ
        have hhdr : 2 * max B L + 1 ≤ (((wP.max tP).add (wP.max tP)).add (PolyBound.const 1)).eval M := by
          have hm : max B L ≤ (wP.max tP).eval M :=
            Nat.max_le.mpr ⟨Nat.le_trans hbl_wm (PolyBound.le_eval_max_left _ _ _),
              Nat.le_trans hbl_lt (PolyBound.le_eval_max_right _ _ _)⟩
          have h1 := PolyBound.le_eval_add ((wP.max tP).add (wP.max tP)) (PolyBound.const 1) M
          have h2 := PolyBound.le_eval_add (wP.max tP) (wP.max tP) M
          simp only [PolyBound.eval_const] at h1; omega
        have harr : (L + 1) * B ≤ ((tP.add (PolyBound.const 1)).mul wP).eval M := by
          rw [PolyBound.eval_mul]
          have hadd := PolyBound.le_eval_add tP (PolyBound.const 1) M
          simp only [PolyBound.eval_const] at hadd
          exact Nat.mul_le_mul (by omega) hbl_wm
        set hP := ((wP.max tP).add (wP.max tP)).add (PolyBound.const 1)
        set aP := (tP.add (PolyBound.const 1)).mul wP
        have hmx : max (2 * max B L + 1) ((L + 1) * B) ≤ (hP.max aP).eval M :=
          Nat.max_le.mpr ⟨Nat.le_trans hhdr (PolyBound.le_eval_max_left _ _ _),
            Nat.le_trans harr (PolyBound.le_eval_max_right _ _ _)⟩
        have ha1 := PolyBound.le_eval_add ((hP.max aP).add (hP.max aP)) (PolyBound.const 1) M
        have ha2 := PolyBound.le_eval_add (hP.max aP) (hP.max aP) M
        simp only [PolyBound.eval_const] at ha1
        change bitLen (evalPV1Pure (buildSeqPV1Func lenTerm widthMask entryFn) (consEnv w ρ)) ≤
          (((hP.max aP).add (hP.max aP)).add (PolyBound.const 1)).eval M
        omega
      · intro hw
        simp only [witnessBoolK, List.all_eq_true, List.mem_range] at hw ⊢
        intro y hy
        have hy' : y ≤ bitLen (evalPV1Pure lenTerm (consEnv w ρ)) := by
          have hlt : evalPV1Pure lenTerm (consEnv w ρ) = evalTermPure ρ t := by
            simp only [lenTerm, evalPV1Pure_comp, evalPV1Pure_proj, consEnv_succ,
              evalPV1Pure_termToFunc]
          rw [hlt]; omega
        change witnessBoolK (consEnv y ρ)
          (seqGetNat (evalPV1Pure (buildSeqPV1Func lenTerm widthMask entryFn) (consEnv w ρ)) y) φ = true
        rw [seqGetNat_buildSeqPV1Func lenTerm widthMask entryFn (consEnv w ρ) y hy' (hentry_bl y hy'),
          hent_eq y]
        exact (trimWitnessFunc2_spec_K φ (consEnv y ρ) (seqGetNat w y)).2 (hw y hy)

/-- Every satisfied `BussForm ctx` admits a polynomially bounded `witnessBoolK` witness
`w < 2 ^ (witBoundPoly2 φ).eval (maxBitLen ρ)`. -/
theorem sat_implies_bounded_witnessBoolK {ctx : Nat} (φ : BussForm ctx) (ρ : Fin ctx → Nat)
    (hsat : Sat ρ φ) :
    ∃ w : Nat, w < 2 ^ (witBoundPoly2 φ).eval (maxBitLen ρ) ∧ witnessBoolK ρ w φ = true := by
  have hraw : ∀ {c : Nat} (ψ : BussForm c) (ρ' : Fin c → Nat),
      Sat ρ' ψ → ∃ w : Nat, witnessBoolK ρ' w ψ = true := by
    intro c ψ
    induction ψ with
    | bot => intro _ h; exact False.elim h
    | top => intro _ _; exact ⟨0, rfl⟩
    | eq t₁ t₂ => intro ρ' h; exact ⟨0, by simp only [witnessBoolK, decide_eq_true_eq]; exact h⟩
    | le t₁ t₂ => intro ρ' h; exact ⟨0, by simp only [witnessBoolK, decide_eq_true_eq]; exact h⟩
    | neg ψ _ =>
        intro ρ' h
        exact ⟨0, by simp [witnessBoolK, (evalBussFormBool_eq_false_iff_not_sat ρ' ψ).mpr h]⟩
    | conj ψ₁ ψ₂ ih1 ih2 =>
        intro ρ' ⟨h1, h2⟩
        rcases ih1 ρ' h1 with ⟨w1, hw1⟩; rcases ih2 ρ' h2 with ⟨w2, hw2⟩
        exact ⟨pairNat w1 w2, by simp [witnessBoolK, hw1, hw2]⟩
    | disj ψ₁ ψ₂ ih1 ih2 =>
        intro ρ' h
        rcases h with h1 | h2
        · rcases ih1 ρ' h1 with ⟨w1, hw1⟩
          exact ⟨pairNat w1 0, by simp [witnessBoolK, hw1]⟩
        · rcases ih2 ρ' h2 with ⟨w2, hw2⟩
          exact ⟨pairNat 0 w2, by simp [witnessBoolK, hw2]⟩
    | impl ψ₁ ψ₂ _ ih2 =>
        intro ρ' himp
        rcases sat_em ρ' ψ₁ with h1 | h1
        · rcases ih2 ρ' (himp h1) with ⟨w2, hw2⟩
          exact ⟨w2, by simp [witnessBoolK, hw2]⟩
        · exact ⟨0, by simp [witnessBoolK, (evalBussFormBool_eq_false_iff_not_sat ρ' ψ₁).mpr h1]⟩
    | exB t ψ ih =>
        intro ρ' ⟨y, hy, hψ⟩
        rcases ih (consEnv y ρ') hψ with ⟨v, hv⟩
        exact ⟨pairNat y v, by simp [witnessBoolK, hy, hv]⟩
    | allB t ψ _ =>
        intro ρ' h
        exact ⟨0, (evalBussFormBool_iff_sat ρ' (.allB t ψ)).mpr h⟩
    | exSharp t ψ ih =>
        intro ρ' ⟨y, hy, hψ⟩
        rcases ih (consEnv y ρ') hψ with ⟨v, hv⟩
        exact ⟨pairNat y v, by simp [witnessBoolK, hy, hv]⟩
    | @allSharp c' t ψ ih =>
        intro ρ' hall
        let L := bitLen (evalTermPure ρ' t)
        let envP := (lenPoly t.toFunc).max PolyBound.id
        let inner := (witBoundPoly2 ψ).comp envP
        let wm := evalPV1Pure (polyBoundFunc c' inner) ρ'
        have hbuild : ∀ m : Nat, m ≤ L →
            ∃ arr : Nat, ∀ y ≤ m,
              witnessBoolK (consEnv y ρ') (seqGetNat (pairNat (pairNat wm (2 ^ m - 1)) arr) y) ψ = true := by
          intro m
          induction m with
          | zero =>
              intro _
              rcases ih (consEnv 0 ρ') (hall 0 (Nat.zero_le _)) with ⟨v0, hv0⟩
              let v0' := evalPV1Pure (trimWitnessFunc2 ψ) (consEnv v0 (consEnv 0 ρ'))
              have hv0'_ok := (trimWitnessFunc2_spec_K ψ (consEnv 0 ρ') v0).2 hv0
              have hv0'_bl : bitLen v0' ≤ bitLen wm := by
                apply bitLen_mono; apply le_evalPV1_polyBoundFunc_of_bitLen defaultOracleFamily
                have hmb : maxBitLen (consEnv 0 ρ') ≤ envP.eval (maxBitLen ρ') := by
                  rw [maxBitLen_consEnv, bitLen_zero]
                  exact Nat.max_le.mpr ⟨Nat.zero_le _,
                    Nat.le_trans (by rw [PolyBound.eval_id]; exact Nat.le_succ _)
                      (PolyBound.le_eval_max_right _ _ _)⟩
                exact Nat.le_trans (trimWitnessFunc2_spec_K ψ (consEnv 0 ρ') v0).1
                  (Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_comp _ _ _))
              refine ⟨v0', fun y hy => ?_⟩
              have hy0 : y = 0 := by omega
              subst hy0
              have hget : seqGetNat (pairNat (pairNat wm (2 ^ 0 - 1)) v0') 0 = v0' := by
                simp only [seqGetNat, fstNat_pairNat, sndNat_pairNat, bitLen_pow2_sub_one,
                  bitLen_zero, Nat.sub_self, Nat.zero_mul, Nat.pow_zero, Nat.div_one]
                exact Nat.mod_eq_of_lt (bitLen_le_iff_lt_two_pow.mp hv0'_bl)
              rw [hget]; exact hv0'_ok
          | succ m ihm =>
              intro hm
              rcases ihm (by omega) with ⟨arr, harr⟩
              rcases ih (consEnv (m + 1) ρ') (hall (m + 1) hm) with ⟨vm, hvm⟩
              let vm' := evalPV1Pure (trimWitnessFunc2 ψ) (consEnv vm (consEnv (m + 1) ρ'))
              have hvm'_ok := (trimWitnessFunc2_spec_K ψ (consEnv (m + 1) ρ') vm).2 hvm
              have hvm'_bl : bitLen vm' ≤ bitLen wm := by
                apply bitLen_mono; apply le_evalPV1_polyBoundFunc_of_bitLen defaultOracleFamily
                have hmb : maxBitLen (consEnv (m + 1) ρ') ≤ envP.eval (maxBitLen ρ') := by
                  rw [maxBitLen_consEnv]
                  exact Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_trans (bitLen_le_self _) hm)
                      (Nat.le_trans (by dsimp only [L]; rw [← evalPV1Pure_termToFunc]; exact pv1_poly_bitLen _ ρ')
                        (PolyBound.le_eval_max_left _ _ _)),
                    Nat.le_trans (by rw [PolyBound.eval_id]; exact Nat.le_succ _)
                      (PolyBound.le_eval_max_right _ _ _)⟩
                exact Nat.le_trans (trimWitnessFunc2_spec_K ψ (consEnv (m + 1) ρ') vm).1
                  (Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_comp _ _ _))
              refine ⟨padAppendNat wm arr vm', fun y hy => ?_⟩
              have hbl : bitLen (2 ^ (m + 1) - 1) = bitLen (2 ^ m - 1) + 1 := by
                simp only [bitLen_pow2_sub_one]
              rw [seqGetNat_padAppend_len wm arr vm' (2 ^ m - 1) (2 ^ (m + 1) - 1) y hbl hvm'_bl
                (by rw [bitLen_pow2_sub_one]; exact hy), bitLen_pow2_sub_one]
              by_cases hlast : y = m + 1
              · subst hlast; simp only [↓reduceIte]; exact hvm'_ok
              · simp only [hlast, ↓reduceIte]; exact harr y (by omega)
        rcases hbuild L (Nat.le_refl L) with ⟨arr, harr⟩
        refine ⟨pairNat (pairNat wm (2 ^ L - 1)) arr, ?_⟩
        simp only [witnessBoolK, List.all_eq_true, List.mem_range]
        intro y hy; exact harr y (by omega)
  rcases hraw φ ρ hsat with ⟨w, hw⟩
  have hspec := trimWitnessFunc2_spec_K φ ρ w
  exact ⟨evalPV1Pure (trimWitnessFunc2 φ) (consEnv w ρ),
    bitLen_le_iff_lt_two_pow.mp hspec.1, hspec.2 hw⟩

/-! ### Exact Maximization & `O(log |t|)`-Query Spec of `binSearchMax_i` / `binSearchLog_i` -/

private theorem bitLen_two_pow_h : ∀ m : Nat, bitLen (2 ^ m) = m + 1
  | 0 => by simp [bitLen_one]
  | m + 1 => by
      rw [bitLen_pos (Nat.ne_of_gt (Nat.two_pow_pos (m + 1))), Nat.pow_succ,
        Nat.mul_div_left _ (by omega : 0 < 2), bitLen_two_pow_h m]

/-- Exact maximization specification of `binSearchMaxVar_i pred` at every level `lvl + 1`. -/
theorem evalOPV1_i_binSearchMaxVar_i {lvl k : Nat} (pred : OraclePV1Func_i lvl (k + 1))
    (B : Nat) (xs : Fin k → Nat)
    (hex : ∃ w : Nat, w ≤ B ∧ evalOPV1_i pred (consEnv w xs) ≠ 0) :
    let wMax := evalOPV1_i (binSearchMaxVar_i pred) (consEnv B xs)
    wMax ≤ B ∧ evalOPV1_i pred (consEnv wMax xs) ≠ 0 ∧
      (∀ w : Nat, w ≤ B → evalOPV1_i pred (consEnv w xs) ≠ 0 → w ≤ wMax) := by
  let p : Nat → Bool := fun w => decide (evalOPV1_i pred (consEnv w xs) ≠ 0)
  let wStar := maxWitNat p B
  have hwStar_le : wStar ≤ B := maxWitNat_le p B
  obtain ⟨w0, hw0_le, hw0_ok⟩ := hex
  obtain ⟨hwStar_ok, hwStar_max⟩ := maxWitNat_spec p hw0_le (decide_eq_true hw0_ok)
  have hwStar_ne : evalOPV1_i pred (consEnv wStar xs) ≠ 0 := of_decide_eq_true hwStar_ok
  cases B with
  | zero =>
      have hw0 : wStar = 0 := by omega
      have hz0 : evalOPV1_i (binSearchMaxVar_i pred) (consEnv 0 xs) = 0 := by
        simp only [binSearchMaxVar_i, evalOPV1_i_ite, evalOPV1_i, consEnv_zero, ↓reduceIte]
      rw [hz0]
      exact ⟨Nat.zero_le 0, by rw [← hw0]; exact hwStar_ne, fun w hw _ => by omega⟩
  | succ b =>
      let Bv := b + 1
      let m := bitLen Bv
      have hm_pos : 1 ≤ m := by dsimp only [m]; rw [bitLen_pos (Nat.succ_ne_zero b)]; omega
      have hBv_lt : Bv < 2 ^ m := bitLen_le_iff_lt_two_pow.mp (Nat.le_refl m)
      let s4 : OraclePV1Func_i lvl (k + 4) :=
        .comp (.ofPV1 lvl halvePowFunc) (vec2 (.proj 3) (.proj 1))
      let cand4 : OraclePV1Func_i lvl (k + 4) := .comp (.ofPV1 lvl addFunc) (vec2 (.proj 2) s4)
      let inRange : OraclePV1Func_i lvl (k + 4) := .comp .leB (vec2 cand4 (.proj 0))
      let pred4 : OraclePV1Func_i lvl (k + 4) :=
        .comp pred (Fin.cases (.proj 0) (fun j => .proj j.succ.succ.succ.succ))
      let qOracle : OraclePV1Func_i (lvl + 1) (k + 3) :=
        .sigmaOracle (.proj 2) (andBoolOPV1_i inRange pred4)
      let s3 : OraclePV1Func_i (lvl + 1) (k + 3) :=
        .comp (.ofPV1 (lvl + 1) halvePowFunc) (vec2 (.proj 2) (.proj 0))
      let cand3 : OraclePV1Func_i (lvl + 1) (k + 3) := .comp (.ofPV1 (lvl + 1) addFunc) (vec2 (.proj 1) s3)
      let step : OraclePV1Func_i (lvl + 1) (k + 3) := iteOPV1_i qOracle cand3 (.proj 1)
      let loop : OraclePV1Func_i (lvl + 1) (k + 2) := .lrn (.zero (k + 1)) step step (.proj 1)
      have hloop : ∀ (j : Nat), j ≤ m →
          let c := if j = 0 then 0 else 2 ^ (j - 1)
          let lo := evalOPV1_i loop (consEnv c (consEnv Bv xs))
          lo ≤ wStar ∧ wStar < lo + 2 ^ (m - j) := by
        intro j
        induction j with
        | zero =>
            intro _
            dsimp only; simp only [↓reduceIte, loop, evalOPV1_i, tailEnv_consEnv, consEnv_zero,
              evalLRN, Nat.sub_zero]
            exact ⟨Nat.zero_le _, by omega⟩
        | succ r ih =>
            intro hr
            have ih' := ih (by omega)
            have hc_div : 2 ^ r / 2 = if r = 0 then 0 else 2 ^ (r - 1) := by
              cases r with
              | zero => rfl
              | succ r' =>
                  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, Nat.pow_succ,
                    Nat.mul_div_left _ (by omega : 0 < 2)]
            dsimp only; simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
            have hsucc : ∃ q : Nat, 2 ^ r = q + 1 := ⟨2 ^ r - 1, by have := Nat.two_pow_pos r; omega⟩
            rcases hsucc with ⟨q, hq⟩
            have hprev_eq : evalOPV1_i loop (consEnv (2 ^ r) (consEnv Bv xs)) =
                min (evalOPV1_i step (consEnv (2 ^ r)
                  (consEnv (evalOPV1_i loop (consEnv (if r = 0 then 0 else 2 ^ (r - 1)) (consEnv Bv xs)))
                    (consEnv Bv xs)))) Bv := by
              simp only [loop, evalOPV1_i, tailEnv_consEnv, consEnv_zero, consEnv_one]
              rw [hq, evalLRN, ← hq, hc_div]; simp only [ite_self]
            rw [hprev_eq]
            set prev := evalOPV1_i loop (consEnv (if r = 0 then 0 else 2 ^ (r - 1)) (consEnv Bv xs))
            have hbl_c : bitLen (2 ^ r) = r + 1 := bitLen_two_pow_h r
            have hstepVal : evalPV1Pure halvePowFunc (vec2 Bv (2 ^ r)) = 2 ^ (m - (r + 1)) := by
              rw [evalPV1Pure_halvePowFunc]; simp only [vec2_zero, vec2_one, hbl_c]; rfl
            have hstep_ev : evalOPV1_i s3 (consEnv (2 ^ r) (consEnv prev (consEnv Bv xs))) =
                2 ^ (m - (r + 1)) := by
              simp only [s3, evalOPV1_i, evalOPV1_i_ofPV1]
              convert hstepVal using 2; funext q'; cases q' using Fin.cases with
              | zero => rfl
              | succ t' => rw [Subsingleton.elim t' 0]; rfl
            have hcand_ev : evalOPV1_i cand3 (consEnv (2 ^ r) (consEnv prev (consEnv Bv xs))) =
                prev + 2 ^ (m - (r + 1)) := by
              simp only [cand3, evalOPV1_i, evalOPV1_i_ofPV1, evalPV1Pure_addFunc, vec2_zero,
                vec2_one, consEnv_zero, consEnv_one, consEnv_succ, hstep_ev]
            have hq_iff : evalOPV1_i qOracle (consEnv (2 ^ r) (consEnv prev (consEnv Bv xs))) ≠ 0 ↔
                ∃ w : Nat, w ≤ Bv ∧ prev + 2 ^ (m - (r + 1)) ≤ w ∧ evalOPV1_i pred (consEnv w xs) ≠ 0 := by
              dsimp only [qOracle]
              rw [evalOPV1_i_sigmaOracle_iff]
              simp only [evalOPV1_i, consEnv_zero, consEnv_one, consEnv_two, consEnv_succ,
                evalOPV1_i_andBool]
              constructor
              · rintro ⟨w, hw, hboth⟩
                have hb1 : evalOPV1_i inRange (consEnv w (consEnv (2 ^ r) (consEnv prev (consEnv Bv xs)))) ≠ 0 ∧
                    evalOPV1_i pred4 (consEnv w (consEnv (2 ^ r) (consEnv prev (consEnv Bv xs)))) ≠ 0 := by
                  by_contra hn; simp [hn] at hboth
                have hle : prev + 2 ^ (m - (r + 1)) ≤ w := by
                  have h1 := hb1.1
                  simp only [inRange, cand4, s4, evalOPV1_i, evalOPV1_i_ofPV1, evalPV1Pure_addFunc,
                    vec2_zero, vec2_one, consEnv_zero, consEnv_one, consEnv_two, consEnv_three,
                    consEnv_succ] at h1
                  have hs4_eq : evalPV1Pure halvePowFunc
                      (fun j => evalOPV1_i (lvl := lvl) (vec2 (.proj 3) (.proj 1) j)
                        (consEnv w (consEnv (2 ^ r) (consEnv prev (consEnv Bv xs))))) =
                      2 ^ (m - (r + 1)) := by
                    convert hstepVal using 2; funext q'; cases q' using Fin.cases with
                    | zero => rfl
                    | succ t' => rw [Subsingleton.elim t' 0]; rfl
                  rw [hs4_eq] at h1
                  by_contra hlt; simp [hlt] at h1
                have hpred4_arg : (fun j => evalOPV1_i (lvl := lvl) (Fin.cases (.proj 0)
                    (fun j => .proj j.succ.succ.succ.succ) j)
                    (consEnv w (consEnv (2 ^ r) (consEnv prev (consEnv Bv xs))))) =
                    consEnv w xs := by
                  funext j; cases j using Fin.cases with
                  | zero => rfl
                  | succ q => simp only [Fin.cases_succ, evalOPV1_i, consEnv_succ]
                have hpv : evalOPV1_i pred (consEnv w xs) ≠ 0 := by
                  simpa only [pred4, evalOPV1_i, hpred4_arg] using hb1.2
                exact ⟨w, hw, hle, hpv⟩
              · rintro ⟨w, hw, hle, hpv⟩
                refine ⟨w, hw, ?_⟩
                have hin : evalOPV1_i inRange (consEnv w (consEnv (2 ^ r) (consEnv prev (consEnv Bv xs)))) ≠ 0 := by
                  simp only [inRange, cand4, s4, evalOPV1_i, evalOPV1_i_ofPV1, evalPV1Pure_addFunc,
                    vec2_zero, vec2_one, consEnv_zero, consEnv_one, consEnv_two, consEnv_three,
                    consEnv_succ]
                  have hs4_eq : evalPV1Pure halvePowFunc
                      (fun j => evalOPV1_i (lvl := lvl) (vec2 (.proj 3) (.proj 1) j)
                        (consEnv w (consEnv (2 ^ r) (consEnv prev (consEnv Bv xs))))) =
                      2 ^ (m - (r + 1)) := by
                    convert hstepVal using 2; funext q'; cases q' using Fin.cases with
                    | zero => rfl
                    | succ t' => rw [Subsingleton.elim t' 0]; rfl
                  rw [hs4_eq]; simp [hle]
                have hpred4_arg : (fun j => evalOPV1_i (lvl := lvl) (Fin.cases (.proj 0)
                    (fun j => .proj j.succ.succ.succ.succ) j)
                    (consEnv w (consEnv (2 ^ r) (consEnv prev (consEnv Bv xs))))) =
                    consEnv w xs := by
                  funext j; cases j using Fin.cases with
                  | zero => rfl
                  | succ q => simp only [Fin.cases_succ, evalOPV1_i, consEnv_succ]
                have hp4 : evalOPV1_i pred4 (consEnv w (consEnv (2 ^ r) (consEnv prev (consEnv Bv xs)))) ≠ 0 := by
                  simpa only [pred4, evalOPV1_i, hpred4_arg] using hpv
                simp [hin, hp4]
            have hpow_split : 2 ^ (m - r) = 2 ^ (m - (r + 1)) + 2 ^ (m - (r + 1)) := by
              have heq : m - r = (m - (r + 1)) + 1 := by omega
              rw [heq, Nat.pow_succ]; omega
            simp only [step, evalOPV1_i_ite, hcand_ev, evalOPV1_i, consEnv_zero, consEnv_one,
              consEnv_succ]
            by_cases hq0 : evalOPV1_i qOracle (consEnv (2 ^ r) (consEnv prev (consEnv Bv xs))) = 0
            · simp only [hq0, ↓reduceIte]
              have hmin : min prev Bv = prev := Nat.min_eq_left (Nat.le_trans ih'.1 hwStar_le)
              rw [hmin]
              refine ⟨ih'.1, ?_⟩
              by_contra hge
              have hqne := hq_iff.mpr ⟨wStar, hwStar_le, by omega, hwStar_ne⟩
              exact hqne hq0
            · simp only [hq0, ↓reduceIte]
              obtain ⟨w1, hw1_le, hw1_ge, hw1_ok⟩ := hq_iff.mp hq0
              have hw1_le_star : w1 ≤ wStar := hwStar_max w1 hw1_le (decide_eq_true hw1_ok)
              have hcand_le_star : prev + 2 ^ (m - (r + 1)) ≤ wStar := Nat.le_trans hw1_ge hw1_le_star
              have hmin : min (prev + 2 ^ (m - (r + 1))) Bv = prev + 2 ^ (m - (r + 1)) :=
                Nat.min_eq_left (Nat.le_trans hcand_le_star hwStar_le)
              rw [hmin]; omega
      have hfinal := hloop m (Nat.le_refl m)
      have htop : evalOPV1_i (.comp (.ofPV1 (lvl + 1) halvePowFunc)
          (vec2 (.proj 0) (oneOPV1_i (k + 1)))) (consEnv Bv xs) = 2 ^ (m - 1) := by
        simp only [evalOPV1_i, evalOPV1_i_ofPV1, evalPV1Pure_halvePowFunc, evalOPV1_i_one,
          vec2_zero, vec2_one, consEnv_zero, bitLen_one]; rfl
      have hres_eq : evalOPV1_i (binSearchMaxVar_i pred) (consEnv Bv xs) =
          evalOPV1_i loop (consEnv (2 ^ (m - 1)) (consEnv Bv xs)) := by
        dsimp only [binSearchMaxVar_i]
        rw [evalOPV1_i_ite]
        have hnz : evalOPV1_i (.proj (lvl := lvl + 1) 0) (consEnv Bv xs) ≠ 0 := Nat.succ_ne_zero b
        simp only [hnz, ↓reduceIte]
        rw [evalOPV1_i]
        congr 1; funext i; cases i using Fin.cases with
        | zero => exact htop
        | succ _ => rfl
      have hm_ne : m ≠ 0 := by omega
      simp only [hm_ne, ↓reduceIte, Nat.sub_self, Nat.pow_zero] at hfinal
      rw [hres_eq]
      have hEq : evalOPV1_i loop (consEnv (2 ^ (m - 1)) (consEnv Bv xs)) = wStar := by omega
      rw [hEq]
      exact ⟨hwStar_le, hwStar_ne, fun w hw hne => hwStar_max w hw (decide_eq_true hne)⟩

/-- Exact maximization specification of `binSearchMax_i bd pred` for every level `lvl + 1`. -/
theorem evalOPV1_i_binSearchMax_i {lvl k : Nat} (bd : OraclePV1Func_i (lvl + 1) k)
    (pred : OraclePV1Func_i lvl (k + 1)) (xs : Fin k → Nat)
    (hex : ∃ w : Nat, w ≤ evalOPV1_i bd xs ∧ evalOPV1_i pred (consEnv w xs) ≠ 0) :
    let wMax := evalOPV1_i (binSearchMax_i bd pred) xs
    wMax ≤ evalOPV1_i bd xs ∧ evalOPV1_i pred (consEnv wMax xs) ≠ 0 ∧
      (∀ w : Nat, w ≤ evalOPV1_i bd xs → evalOPV1_i pred (consEnv w xs) ≠ 0 → w ≤ wMax) := by
  have heq : evalOPV1_i (binSearchMax_i bd pred) xs =
      evalOPV1_i (binSearchMaxVar_i pred) (consEnv (evalOPV1_i bd xs) xs) := by
    simp only [binSearchMax_i, evalOPV1_i]; congr 1; funext i; cases i using Fin.cases <;> rfl
  dsimp only; rw [heq]
  exact evalOPV1_i_binSearchMaxVar_i pred (evalOPV1_i bd xs) xs hex

/-- Exact `O(|B|)` oracle-query upper bound for `binSearchMaxVar_i`: at most `bitLen B + 1` queries
to `sigmaOracle` (hence `binSearchLog_i t pred` makes `O(log |t|)` queries). -/
theorem oracleQueriesOPV1_i_binSearchMaxVar_i {lvl k : Nat} (pred : OraclePV1Func_i lvl (k + 1))
    (B : Nat) (xs : Fin k → Nat) :
    oracleQueriesOPV1_i (binSearchMaxVar_i pred) (consEnv B xs) ≤ bitLen B + 1 := by
  let s4 : OraclePV1Func_i lvl (k + 4) :=
    .comp (.ofPV1 lvl halvePowFunc) (vec2 (.proj 3) (.proj 1))
  let cand4 : OraclePV1Func_i lvl (k + 4) := .comp (.ofPV1 lvl addFunc) (vec2 (.proj 2) s4)
  let inRange : OraclePV1Func_i lvl (k + 4) := .comp .leB (vec2 cand4 (.proj 0))
  let pred4 : OraclePV1Func_i lvl (k + 4) :=
    .comp pred (Fin.cases (.proj 0) (fun j => .proj j.succ.succ.succ.succ))
  let qOracle : OraclePV1Func_i (lvl + 1) (k + 3) :=
    .sigmaOracle (.proj 2) (andBoolOPV1_i inRange pred4)
  let s3 : OraclePV1Func_i (lvl + 1) (k + 3) :=
    .comp (.ofPV1 (lvl + 1) halvePowFunc) (vec2 (.proj 2) (.proj 0))
  let cand3 : OraclePV1Func_i (lvl + 1) (k + 3) := .comp (.ofPV1 (lvl + 1) addFunc) (vec2 (.proj 1) s3)
  let step : OraclePV1Func_i (lvl + 1) (k + 3) := iteOPV1_i qOracle cand3 (.proj 1)
  let loop : OraclePV1Func_i (lvl + 1) (k + 2) := .lrn (.zero (k + 1)) step step (.proj 1)
  have hstep_q : ∀ y : Fin (k + 3) → Nat, oracleQueriesOPV1_i step y = 1 := by
    intro y
    simp only [step, iteOPV1_i, qOracle, cand3, s3, oracleQueriesOPV1_i, fin_sum_three,
      fin_sum_two, vec3_zero, vec3_one, vec3_two, vec2_zero, vec2_one,
      oracleQueriesOPV1_i_ofPV1, Nat.add_zero, Nat.zero_add]
  have hloop_q : ∀ c : Nat, oracleQueriesOPV1_i loop (consEnv c (consEnv B xs)) ≤ bitLen c := by
    intro c
    simp only [loop, oracleQueriesOPV1_i, tailEnv_consEnv, consEnv_zero]
    have hqfn : (fun c p => oracleQueriesOPV1_i step (consEnv c (consEnv p (consEnv B xs)))) =
        fun _ _ => 1 := by funext c' p'; exact hstep_q _
    rw [hqfn]
    have hgen : ∀ n : Nat,
        evalLRNQueries 0 0
          (fun c p => evalOPV1_i step (consEnv c (consEnv p (consEnv B xs))))
          (fun c p => evalOPV1_i step (consEnv c (consEnv p (consEnv B xs))))
          (fun _ _ => 1) (fun _ _ => 1)
          (fun c => evalOPV1_i (.proj (lvl := lvl + 1) 1) (consEnv c (consEnv B xs)))
          (fun _ => 0) n ≤ bitLen n := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
          cases n with
          | zero => rw [evalLRNQueries, bitLen_zero]
          | succ m =>
              rw [evalLRNQueries, bitLen_pos (Nat.succ_ne_zero m)]
              simp only [ite_self, Nat.add_zero, Nat.succ_eq_add_one]
              have hih := ih ((m + 1) / 2) (by omega)
              omega
    exact hgen c
  have htop_q : oracleQueriesOPV1_i (.comp (.ofPV1 (lvl + 1) halvePowFunc)
      (vec2 (.proj 0) (oneOPV1_i (k + 1)))) (consEnv B xs) = 0 := by
    simp only [oracleQueriesOPV1_i, oracleQueriesOPV1_i_ofPV1, oneOPV1_i, fin_sum_two,
      fin_sum_one, vec2_zero, vec2_one, Nat.add_zero]
  have htop_bl : bitLen (evalOPV1_i (.comp (.ofPV1 (lvl + 1) halvePowFunc)
      (vec2 (.proj 0) (oneOPV1_i (k + 1)))) (consEnv B xs)) ≤ bitLen B + 1 := by
    simp only [evalOPV1_i, evalOPV1_i_ofPV1, evalPV1Pure_halvePowFunc, evalOPV1_i_one,
      vec2_zero, vec2_one, consEnv_zero, bitLen_one]
    rw [bitLen_two_pow_h]; omega
  have hsum_zero : ∀ {m : Nat} (f : Fin m → Nat), (∀ i, f i = 0) → Finset.univ.sum f = 0 :=
    fun f hf => Finset.sum_eq_zero fun i _ => hf i
  have hcomp_q : oracleQueriesOPV1_i (.comp loop (Fin.cases
      (.comp (.ofPV1 (lvl + 1) halvePowFunc) (vec2 (.proj 0) (oneOPV1_i (k + 1))))
      (fun i => .proj i))) (consEnv B xs) ≤ bitLen B + 1 := by
    simp only [oracleQueriesOPV1_i]
    have hs : (Finset.univ.sum fun j => oracleQueriesOPV1_i
        (Fin.cases (.comp (.ofPV1 (lvl + 1) halvePowFunc) (vec2 (.proj 0) (oneOPV1_i (k + 1))))
          (fun i => .proj i) j) (consEnv B xs)) = 0 :=
      hsum_zero _ fun j => by cases j using Fin.cases with
        | zero => exact htop_q
        | succ _ => rfl
    rw [hs, Nat.zero_add]
    have harg : (fun j => evalOPV1_i
        (Fin.cases (.comp (.ofPV1 (lvl + 1) halvePowFunc) (vec2 (.proj 0) (oneOPV1_i (k + 1))))
          (fun i => .proj i) j) (consEnv B xs)) =
        consEnv (evalOPV1_i (.comp (.ofPV1 (lvl + 1) halvePowFunc)
          (vec2 (.proj 0) (oneOPV1_i (k + 1)))) (consEnv B xs)) (consEnv B xs) := by
      funext j; cases j using Fin.cases <;> rfl
    rw [harg]
    exact Nat.le_trans (hloop_q _) htop_bl
  simp only [binSearchMaxVar_i, iteOPV1_i, oracleQueriesOPV1_i, fin_sum_three,
    vec3_zero, vec3_one, vec3_two, Nat.zero_add, Nat.add_zero]
  exact hcomp_q

/-- Exact `O(log |t|)` oracle-query upper bound for `binSearchLog_i t pred`
(`oracleQueriesOPV1_i t xs + bitLen (bitLen (evalOPV1_i t xs)) + 1`). -/
theorem oracleQueriesOPV1_i_binSearchLog_i {lvl k : Nat} (t : OraclePV1Func_i (lvl + 1) k)
    (pred : OraclePV1Func_i lvl (k + 1)) (xs : Fin k → Nat) :
    oracleQueriesOPV1_i (binSearchLog_i t pred) xs ≤
      oracleQueriesOPV1_i t xs + bitLen (bitLen (evalOPV1_i t xs)) + 1 := by
  simp only [binSearchLog_i, binSearchMax_i, oracleQueriesOPV1_i]
  have hs : (Finset.univ.sum fun j => oracleQueriesOPV1_i
      (Fin.cases (.comp (.ofPV1 (lvl + 1) bitLenFunc) (fun _ => t))
        (fun i => .proj i) j) xs) = oracleQueriesOPV1_i t xs := by
    rw [Finset.sum_eq_single (0 : Fin (k + 1))]
    · simp only [Fin.cases_zero, oracleQueriesOPV1_i, fin_sum_one, oracleQueriesOPV1_i_ofPV1,
        Nat.add_zero]
    · intro j _ hj
      cases j using Fin.cases with
      | zero => exact False.elim (hj rfl)
      | succ _ => rfl
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have harg : (fun j => evalOPV1_i
      (Fin.cases (.comp (.ofPV1 (lvl + 1) bitLenFunc) (fun _ => t))
        (fun i => .proj i) j) xs) = consEnv (bitLen (evalOPV1_i t xs)) xs := by
    funext j; cases j using Fin.cases with
    | zero => simp only [Fin.cases_zero, consEnv_zero, evalOPV1_i, evalOPV1_i_ofPV1, evalPV1Pure_bitLenFunc]
    | succ _ => rfl
  rw [hs, harg]
  have hq := oracleQueriesOPV1_i_binSearchMaxVar_i pred (bitLen (evalOPV1_i t xs)) xs
  omega

/-! ### Level-Parametric Sequence Builders and Inductive Oracle Checkers (`lvl : Nat`) -/

/-- Level-`lvl` sequence builder `buildSeqOPV1_i lenTerm widthMask entryFn` packing
`entryFn(0, xs), ..., entryFn(|lenTerm(xs)|, xs)` into a single `seqGetNat`-indexed code. -/
def buildSeqOPV1_i {lvl k : Nat} (lenTerm widthMask : OraclePV1Func_i lvl k)
    (entryFn : OraclePV1Func_i lvl (k + 1)) : OraclePV1Func_i lvl k :=
  let base : OraclePV1Func_i lvl k :=
    .comp entryFn (Fin.cases (.zero k) (fun i => .proj i))
  let yCur : OraclePV1Func_i lvl (k + 2) :=
    .comp (.ofPV1 lvl bitLenFunc) (fun _ => .proj 0)
  let wm2 : OraclePV1Func_i lvl (k + 2) :=
    .comp widthMask (fun i => .proj i.succ.succ)
  let valCur : OraclePV1Func_i lvl (k + 2) :=
    .comp entryFn (Fin.cases yCur (fun i => .proj i.succ.succ))
  let step : OraclePV1Func_i lvl (k + 2) :=
    .comp (.ofPV1 lvl padAppendPV1Func) (vec3 wm2 (.proj 1) valCur)
  let bd : OraclePV1Func_i lvl (k + 1) :=
    .comp (.ofPV1 lvl (polyBoundFunc 2 ⟨1, 2, by omega⟩))
      (vec2 (.proj 0) (.comp widthMask (fun i => .proj i.succ)))
  let arrLoop : OraclePV1Func_i lvl (k + 1) := .lrn base step step bd
  let arr : OraclePV1Func_i lvl k :=
    .comp arrLoop (Fin.cases lenTerm (fun i => .proj i))
  let hdr : OraclePV1Func_i lvl k := pairOPV1_i widthMask lenTerm
  pairOPV1_i hdr arr

private theorem bitLen_le_maxBitLen_vec2 (a b : Nat) :
    bitLen a ≤ maxBitLen (vec2 a b) ∧ bitLen b ≤ maxBitLen (vec2 a b) :=
  ⟨bitLen_le_maxBitLen (vec2 a b) 0, bitLen_le_maxBitLen (vec2 a b) 1⟩

/-- Exact entry-retrieval specification of `buildSeqOPV1_i` whenever every entry satisfies
`bitLen (entryFn y xs) ≤ bitLen (widthMask xs)`. -/
theorem evalOPV1_i_buildSeqOPV1_i {lvl k : Nat} (lenTerm widthMask : OraclePV1Func_i lvl k)
    (entryFn : OraclePV1Func_i lvl (k + 1)) (xs : Fin k → Nat)
    (hfit : ∀ y ≤ bitLen (evalOPV1_i lenTerm xs),
      bitLen (evalOPV1_i entryFn (consEnv y xs)) ≤ bitLen (evalOPV1_i widthMask xs)) :
    ∀ y ≤ bitLen (evalOPV1_i lenTerm xs),
      seqGetNat (evalOPV1_i (buildSeqOPV1_i lenTerm widthMask entryFn) xs) y =
        evalOPV1_i entryFn (consEnv y xs) := by
  let wm := evalOPV1_i widthMask xs
  let L := evalOPV1_i lenTerm xs
  let base : OraclePV1Func_i lvl k := .comp entryFn (Fin.cases (.zero k) (fun i => .proj i))
  let yCur : OraclePV1Func_i lvl (k + 2) := .comp (.ofPV1 lvl bitLenFunc) (fun _ => .proj 0)
  let wm2 : OraclePV1Func_i lvl (k + 2) := .comp widthMask (fun i => .proj i.succ.succ)
  let valCur : OraclePV1Func_i lvl (k + 2) :=
    .comp entryFn (Fin.cases yCur (fun i => .proj i.succ.succ))
  let step : OraclePV1Func_i lvl (k + 2) :=
    .comp (.ofPV1 lvl padAppendPV1Func) (vec3 wm2 (.proj 1) valCur)
  let bd : OraclePV1Func_i lvl (k + 1) :=
    .comp (.ofPV1 lvl (polyBoundFunc 2 ⟨1, 2, by omega⟩))
      (vec2 (.proj 0) (.comp widthMask (fun i => .proj i.succ)))
  let arrLoop : OraclePV1Func_i lvl (k + 1) := .lrn base step step bd
  have hloop : ∀ c : Nat, bitLen c ≤ bitLen L →
      let arr := evalOPV1_i arrLoop (consEnv c xs)
      bitLen arr ≤ (bitLen c + 1) * bitLen wm ∧
      ∀ y ≤ bitLen c, seqGetNat (pairNat (pairNat wm c) arr) y =
        evalOPV1_i entryFn (consEnv y xs) := by
    intro c
    induction c using Nat.strongRecOn with
    | ind c ih =>
        intro hc
        cases c with
        | zero =>
            have h0 : evalOPV1_i arrLoop (consEnv 0 xs) = evalOPV1_i entryFn (consEnv 0 xs) := by
              simp only [arrLoop, evalOPV1_i, tailEnv_consEnv, consEnv_zero, evalLRN, base]
              congr 1; funext i; cases i using Fin.cases <;> rfl
            rw [h0, bitLen_zero]
            have hf0 := hfit 0 (Nat.zero_le _)
            refine ⟨by simpa only [Nat.zero_add, Nat.one_mul] using hf0, fun y hy => ?_⟩
            have hy0 : y = 0 := by omega
            subst hy0
            simp only [seqGetNat, fstNat_pairNat, sndNat_pairNat, bitLen_zero, Nat.sub_self,
              Nat.zero_mul, Nat.pow_zero, Nat.div_one]
            exact Nat.mod_eq_of_lt (bitLen_le_iff_lt_two_pow.mp hf0)
        | succ m =>
            have hbit : bitLen (m + 1) = bitLen ((m + 1) / 2) + 1 := bitLen_pos (Nat.succ_ne_zero m)
            have ih' := ih ((m + 1) / 2) (by omega) (by omega)
            set prev := evalOPV1_i arrLoop (consEnv ((m + 1) / 2) xs)
            set curVal := evalOPV1_i entryFn (consEnv (bitLen (m + 1)) xs)
            have hval_fit : bitLen curVal ≤ bitLen wm := hfit (bitLen (m + 1)) hc
            have hpa_bl : bitLen (padAppendNat wm prev curVal) ≤ (bitLen (m + 1) + 1) * bitLen wm := by
              have h1 := bitLen_padAppendNat_le wm prev curVal
              have h2 := ih'.1
              have hmul : (bitLen (m + 1) + 1) * bitLen wm =
                  (bitLen ((m + 1) / 2) + 1) * bitLen wm + bitLen wm := by
                rw [hbit, Nat.add_mul, Nat.one_mul]
              omega
            have hbd_ge : padAppendNat wm prev curVal ≤ evalOPV1_i bd (consEnv (m + 1) xs) := by
              have hbd_ev : evalOPV1_i bd (consEnv (m + 1) xs) =
                  evalPV1Pure (polyBoundFunc 2 ⟨1, 2, by omega⟩) (vec2 (m + 1) wm) := by
                simp only [bd, evalOPV1_i, evalOPV1_i_ofPV1]
                congr 1; funext j; cases j using Fin.cases with
                | zero => rfl
                | succ q => rw [Subsingleton.elim q 0]; rfl
              rw [hbd_ev]
              apply le_evalPV1_polyBoundFunc_of_bitLen defaultOracleFamily
              have hmb := bitLen_le_maxBitLen_vec2 (m + 1) wm
              set M := maxBitLen (vec2 (m + 1) wm)
              have h1 : (bitLen (m + 1) + 1) * bitLen wm ≤ (M + 1) * (M + 1) :=
                Nat.mul_le_mul (by omega) (by omega)
              have hev : (⟨1, 2, by omega⟩ : PolyBound).eval M = (M + 1) * (M + 1) := by
                simp [PolyBound.eval, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
              rw [hev]; omega
            have hstep_ev : evalOPV1_i step (consEnv (m + 1) (consEnv prev xs)) =
                padAppendNat wm prev curVal := by
              simp only [step, evalOPV1_i, evalOPV1_i_ofPV1, evalPV1Pure_padAppendPV1Func,
                vec3_zero, vec3_one, vec3_two, wm2, valCur, yCur, consEnv_zero, consEnv_one,
                consEnv_succ]
              have hvc : evalOPV1_i entryFn (fun j => evalOPV1_i
                  (Fin.cases (.comp (.ofPV1 lvl bitLenFunc) (fun _ => .proj 0))
                    (fun i => .proj i.succ.succ) j)
                  (consEnv (m + 1) (consEnv prev xs))) = curVal := by
                dsimp only [curVal]; congr 1; funext j; cases j using Fin.cases with
                | zero => simp [evalOPV1_i, evalOPV1_i_ofPV1, evalPV1Pure_bitLenFunc]
                | succ _ => rfl
              rw [hvc]
            have harr_eq : evalOPV1_i arrLoop (consEnv (m + 1) xs) = padAppendNat wm prev curVal := by
              dsimp only [arrLoop]
              rw [evalOPV1_i, tailEnv_consEnv, consEnv_zero, evalLRN]
              simp only [ite_self]
              change min (evalOPV1_i step (consEnv (m + 1) (consEnv prev xs)))
                (evalOPV1_i bd (consEnv (m + 1) xs)) = _
              rw [hstep_ev]; exact Nat.min_eq_left hbd_ge
            rw [harr_eq]
            refine ⟨hpa_bl, fun y hy => ?_⟩
            rw [seqGetNat_padAppend_len wm prev curVal ((m + 1) / 2) (m + 1) y hbit hval_fit hy]
            by_cases hlast : y = bitLen (m + 1)
            · simp only [hlast, ↓reduceIte, curVal]
            · simp only [hlast, ↓reduceIte]; exact ih'.2 y (by omega)
  have hfin := hloop L (Nat.le_refl _)
  have hbuild_eq : evalOPV1_i (buildSeqOPV1_i lenTerm widthMask entryFn) xs =
      pairNat (pairNat wm L) (evalOPV1_i arrLoop (consEnv L xs)) := by
    dsimp only [buildSeqOPV1_i]
    rw [evalOPV1_i_pair, evalOPV1_i_pair]
    refine congrArg (pairNat (pairNat wm L)) ?_
    rw [evalOPV1_i]; congr 1; funext i; cases i using Fin.cases <;> rfl
  rw [hbuild_eq]
  exact hfin.2

/-- Level-`lvl` bounded universal sharp check `allSharpCheckOPV1_i t checkBody` testing
`∀ y ≤ |t|, checkBody(seqGet(w, y), y, ρ) ≠ 0`. -/
def allSharpCheckOPV1_i {lvl ctx : Nat} (t : PV1Term false ctx)
    (checkBody : OraclePV1Func_i lvl (ctx + 2)) : OraclePV1Func_i lvl (ctx + 1) :=
  let base : OraclePV1Func_i lvl (ctx + 1) :=
    .comp checkBody
      (Fin.cases (.comp (.ofPV1 lvl seqGetPV1Func) (vec2 (.proj 0) (.zero (ctx + 1))))
        (Fin.cases (.zero (ctx + 1)) (fun i => .proj i.succ)))
  let yCur : OraclePV1Func_i lvl (ctx + 3) :=
    .comp (.ofPV1 lvl bitLenFunc) (fun _ => .proj 0)
  let entCur : OraclePV1Func_i lvl (ctx + 3) :=
    .comp (.ofPV1 lvl seqGetPV1Func) (vec2 (.proj 2) yCur)
  let callBody : OraclePV1Func_i lvl (ctx + 3) :=
    .comp checkBody (Fin.cases entCur (Fin.cases yCur (fun i => .proj i.succ.succ.succ)))
  let step : OraclePV1Func_i lvl (ctx + 3) := andBoolOPV1_i (.proj 1) callBody
  .comp (.lrn base step step (oneOPV1_i (ctx + 2)))
    (Fin.cases (.comp (.ofPV1 lvl t.toFunc) (fun i => .proj i.succ)) (fun i => .proj i))

/-- Exact specification of `allSharpCheckOPV1_i`. -/
theorem evalOPV1_i_allSharpCheckOPV1_i {lvl ctx : Nat} (t : PV1Term false ctx)
    (checkBody : OraclePV1Func_i lvl (ctx + 2))
    (P : (Fin ctx → Nat) → Nat → Nat → Bool)
    (hchk : ∀ (y v : Nat) (ρ : Fin ctx → Nat),
      evalOPV1_i checkBody (consEnv v (consEnv y ρ)) = if P ρ y v then 1 else 0)
    (w : Nat) (ρ : Fin ctx → Nat) :
    evalOPV1_i (allSharpCheckOPV1_i t checkBody) (consEnv w ρ) =
      if (List.range (bitLen (evalTermPure ρ t) + 1)).all (fun y => P ρ y (seqGetNat w y))
      then 1 else 0 := by
  let base : OraclePV1Func_i lvl (ctx + 1) :=
    .comp checkBody
      (Fin.cases (.comp (.ofPV1 lvl seqGetPV1Func) (vec2 (.proj 0) (.zero (ctx + 1))))
        (Fin.cases (.zero (ctx + 1)) (fun i => .proj i.succ)))
  let yCur : OraclePV1Func_i lvl (ctx + 3) := .comp (.ofPV1 lvl bitLenFunc) (fun _ => .proj 0)
  let entCur : OraclePV1Func_i lvl (ctx + 3) := .comp (.ofPV1 lvl seqGetPV1Func) (vec2 (.proj 2) yCur)
  let callBody : OraclePV1Func_i lvl (ctx + 3) :=
    .comp checkBody (Fin.cases entCur (Fin.cases yCur (fun i => .proj i.succ.succ.succ)))
  let step : OraclePV1Func_i lvl (ctx + 3) := andBoolOPV1_i (.proj 1) callBody
  let loop : OraclePV1Func_i lvl (ctx + 2) := .lrn base step step (oneOPV1_i (ctx + 2))
  have hloop : ∀ c : Nat,
      evalOPV1_i loop (consEnv c (consEnv w ρ)) =
        if (List.range (bitLen c + 1)).all (fun y => P ρ y (seqGetNat w y)) then 1 else 0 := by
    intro c
    induction c using Nat.strongRecOn with
    | ind c ih =>
        cases c with
        | zero =>
            rw [bitLen_zero]
            have h0 : evalOPV1_i loop (consEnv 0 (consEnv w ρ)) =
                evalOPV1_i checkBody (consEnv (seqGetNat w 0) (consEnv 0 ρ)) := by
              simp only [loop, evalOPV1_i, tailEnv_consEnv, consEnv_zero, evalLRN, base]
              congr 1; funext i; cases i using Fin.cases with
              | zero => simp [evalOPV1_i, evalOPV1_i_ofPV1, evalPV1Pure_seqGetPV1Func]
              | succ j => cases j using Fin.cases <;> rfl
            rw [h0, hchk]; simp [List.range_succ]
        | succ m =>
            have hbit : bitLen (m + 1) = bitLen ((m + 1) / 2) + 1 := bitLen_pos (Nat.succ_ne_zero m)
            have ih' := ih ((m + 1) / 2) (by omega)
            have hcb : ∀ prev : Nat,
                evalOPV1_i callBody (consEnv (m + 1) (consEnv prev (consEnv w ρ))) =
                  if P ρ (bitLen (m + 1)) (seqGetNat w (bitLen (m + 1))) then 1 else 0 := by
              intro prev
              have heq : evalOPV1_i callBody (consEnv (m + 1) (consEnv prev (consEnv w ρ))) =
                  evalOPV1_i checkBody (consEnv (seqGetNat w (bitLen (m + 1)))
                    (consEnv (bitLen (m + 1)) ρ)) := by
                simp only [callBody, evalOPV1_i]; congr 1; funext i; cases i using Fin.cases with
                | zero =>
                    simp only [Fin.cases_zero, entCur, yCur, evalOPV1_i, evalOPV1_i_ofPV1,
                      evalPV1Pure_seqGetPV1Func, evalPV1Pure_bitLenFunc, vec2_zero, vec2_one,
                      consEnv_zero, consEnv_succ]; rfl
                | succ j => cases j using Fin.cases with
                  | zero =>
                      simp only [Fin.cases_succ, Fin.cases_zero, yCur, evalOPV1_i, evalOPV1_i_ofPV1,
                        evalPV1Pure_bitLenFunc, consEnv_zero, consEnv_one, consEnv_succ]
                  | succ _ => rfl
              rw [heq, hchk]
            have hstep : evalOPV1_i loop (consEnv (m + 1) (consEnv w ρ)) =
                min (if evalOPV1_i loop (consEnv ((m + 1) / 2) (consEnv w ρ)) ≠ 0 ∧
                  evalOPV1_i callBody (consEnv (m + 1)
                    (consEnv (evalOPV1_i loop (consEnv ((m + 1) / 2) (consEnv w ρ))) (consEnv w ρ))) ≠ 0
                  then 1 else 0) 1 := by
              rw [evalOPV1_i_lrn_same_succ]
              simp only [step, evalOPV1_i_andBool, evalOPV1_i_one]
              rfl
            rw [hstep, hcb, ih', hbit, ite_bool_and]
            rw [@List.range_succ (bitLen ((m + 1) / 2) + 1), List.all_append, List.all_cons,
              List.all_nil, Bool.and_true]
            cases ((List.range (bitLen ((m + 1) / 2) + 1)).all (fun y => P ρ y (seqGetNat w y)) &&
              P ρ (bitLen ((m + 1) / 2) + 1) (seqGetNat w (bitLen ((m + 1) / 2) + 1))) <;> rfl
  have htop : evalOPV1_i (allSharpCheckOPV1_i t checkBody) (consEnv w ρ) =
      evalOPV1_i loop (consEnv (evalTermPure ρ t) (consEnv w ρ)) := by
    dsimp only [allSharpCheckOPV1_i]
    rw [evalOPV1_i]; congr 1; funext i; cases i using Fin.cases with
    | zero =>
        simp only [Fin.cases_zero, consEnv_zero, evalOPV1_i, evalOPV1_i_ofPV1, consEnv_succ,
          evalPV1Pure_termToFunc]
    | succ _ => rfl
  rw [htop, hloop]

/-- Level-`lvl` linear `O(|t|)` sharp existential finder `exSharpFindOPV1_i t checkBody`:
finds some `y ≤ |t|` with `checkBody(y, ρ) ≠ 0` whenever one exists. -/
def exSharpFindOPV1_i {lvl ctx : Nat} (t : PV1Term false ctx)
    (checkBody : OraclePV1Func_i lvl (ctx + 1)) : OraclePV1Func_i lvl ctx :=
  let yCur : OraclePV1Func_i lvl (ctx + 2) := .comp (.ofPV1 lvl bitLenFunc) (fun _ => .proj 0)
  let testCur : OraclePV1Func_i lvl (ctx + 2) :=
    .comp checkBody (Fin.cases yCur (fun i => .proj i.succ.succ))
  let step : OraclePV1Func_i lvl (ctx + 2) := iteOPV1_i testCur yCur (.proj 1)
  let bd : OraclePV1Func_i lvl (ctx + 1) := .comp (.ofPV1 lvl bitLenFunc) (fun _ => .proj 0)
  .comp (.lrn (.zero ctx) step step bd) (Fin.cases (.ofPV1 lvl t.toFunc) (fun i => .proj i))

/-- Exact specification of `exSharpFindOPV1_i`: whenever `∃ y ≤ |t|, checkBody(y, ρ) ≠ 0`, returns
a witness `y₀ ≤ |t|` with `checkBody(y₀, ρ) ≠ 0`. -/
theorem evalOPV1_i_exSharpFindOPV1_i {lvl ctx : Nat} (t : PV1Term false ctx)
    (checkBody : OraclePV1Func_i lvl (ctx + 1)) (ρ : Fin ctx → Nat)
    (hex : ∃ y ≤ bitLen (evalTermPure ρ t), evalOPV1_i checkBody (consEnv y ρ) ≠ 0) :
    let y0 := evalOPV1_i (exSharpFindOPV1_i t checkBody) ρ
    y0 ≤ bitLen (evalTermPure ρ t) ∧ evalOPV1_i checkBody (consEnv y0 ρ) ≠ 0 := by
  let yCur : OraclePV1Func_i lvl (ctx + 2) := .comp (.ofPV1 lvl bitLenFunc) (fun _ => .proj 0)
  let testCur : OraclePV1Func_i lvl (ctx + 2) :=
    .comp checkBody (Fin.cases yCur (fun i => .proj i.succ.succ))
  let step : OraclePV1Func_i lvl (ctx + 2) := iteOPV1_i testCur yCur (.proj 1)
  let bd : OraclePV1Func_i lvl (ctx + 1) := .comp (.ofPV1 lvl bitLenFunc) (fun _ => .proj 0)
  let loop : OraclePV1Func_i lvl (ctx + 1) := .lrn (.zero ctx) step step bd
  have hloop : ∀ c : Nat,
      evalOPV1_i loop (consEnv c ρ) ≤ bitLen c ∧
      ((∃ y ≤ bitLen c, evalOPV1_i checkBody (consEnv y ρ) ≠ 0) →
        evalOPV1_i checkBody (consEnv (evalOPV1_i loop (consEnv c ρ)) ρ) ≠ 0) := by
    intro c
    induction c using Nat.strongRecOn with
    | ind c ih =>
        cases c with
        | zero =>
            have h0 : evalOPV1_i loop (consEnv 0 ρ) = 0 := by
              simp [loop, evalOPV1_i, evalLRN]
            rw [h0, bitLen_zero]
            exact ⟨Nat.le_refl 0, fun ⟨y, hy, hok⟩ => by
              have hy0 : y = 0 := by omega
              subst hy0; exact hok⟩
        | succ m =>
            have hbit : bitLen (m + 1) = bitLen ((m + 1) / 2) + 1 := bitLen_pos (Nat.succ_ne_zero m)
            have ih' := ih ((m + 1) / 2) (by omega)
            have htc : ∀ p, evalOPV1_i testCur (consEnv (m + 1) (consEnv p ρ)) =
                evalOPV1_i checkBody (consEnv (bitLen (m + 1)) ρ) := by
              intro p; simp only [testCur, evalOPV1_i]; congr 1; funext i; cases i using Fin.cases with
              | zero => simp [yCur, evalOPV1_i, evalOPV1_i_ofPV1, evalPV1Pure_bitLenFunc]
              | succ _ => rfl
            have hstep : evalOPV1_i loop (consEnv (m + 1) ρ) =
                min (if evalOPV1_i checkBody (consEnv (bitLen (m + 1)) ρ) = 0
                  then evalOPV1_i loop (consEnv ((m + 1) / 2) ρ) else bitLen (m + 1)) (bitLen (m + 1)) := by
              dsimp only [loop]
              rw [evalOPV1_i, tailEnv_consEnv, consEnv_zero, evalLRN]
              simp only [ite_self, step, evalOPV1_i_ite, htc, yCur, bd, evalOPV1_i,
                evalOPV1_i_ofPV1, evalPV1Pure_bitLenFunc, consEnv_zero]
              rfl
            rw [hstep]
            refine ⟨Nat.min_le_right _ _, ?_⟩
            rintro ⟨y, hy, hok⟩
            by_cases hc : evalOPV1_i checkBody (consEnv (bitLen (m + 1)) ρ) = 0
            · simp only [hc, ↓reduceIte]
              rw [Nat.min_eq_left (by omega : evalOPV1_i loop (consEnv ((m + 1) / 2) ρ) ≤ bitLen (m + 1))]
              have hylt : y ≤ bitLen ((m + 1) / 2) := by
                by_contra hge
                have hyeq : y = bitLen (m + 1) := by omega
                rw [hyeq] at hok; exact hok hc
              exact ih'.2 ⟨y, hylt, hok⟩
            · simp only [hc, ↓reduceIte, Nat.min_self]; exact hc
  have htop : evalOPV1_i (exSharpFindOPV1_i t checkBody) ρ =
      evalOPV1_i loop (consEnv (evalTermPure ρ t) ρ) := by
    dsimp only [exSharpFindOPV1_i]
    rw [evalOPV1_i]; congr 1; funext i; cases i using Fin.cases with
    | zero =>
        simp only [Fin.cases_zero, consEnv_zero, evalOPV1_i, evalOPV1_i_ofPV1,
          evalPV1Pure_termToFunc]
    | succ _ => rfl
  dsimp only; rw [htop]
  exact ⟨(hloop _).1, (hloop _).2 hex⟩

mutual
  /-- Level-`lvl` `FP^{Σᵖ_{lvl}}` witness verifier `witnessCheckOPV1_i lvl φ` computing
  `if witnessBoolK ρ w φ then 1 else 0` for EVERY `φ ∈ Σ_{lvl+1}ᵇ`. -/
  def witnessCheckOPV1_i : (lvl : Nat) → {ctx : Nat} → BussForm ctx → OraclePV1Func_i lvl (ctx + 1)
    | 0, _, φ => .ofPV1 0 (witnessCheckFunc φ)
    | lvl + 1, ctx, .bot => .zero (ctx + 1)
    | lvl + 1, ctx, .top => oneOPV1_i (ctx + 1)
    | lvl + 1, _, .eq t₁ t₂ =>
        .comp .eqB (vec2 (.comp (.ofPV1 (lvl + 1) t₁.toFunc) (fun i => .proj i.succ))
          (.comp (.ofPV1 (lvl + 1) t₂.toFunc) (fun i => .proj i.succ)))
    | lvl + 1, _, .le t₁ t₂ =>
        .comp .leB (vec2 (.comp (.ofPV1 (lvl + 1) t₁.toFunc) (fun i => .proj i.succ))
          (.comp (.ofPV1 (lvl + 1) t₂.toFunc) (fun i => .proj i.succ)))
    | lvl + 1, _, .neg φ =>
        notBoolOPV1_i (.comp (lowerKbDecider (lvl + 1) φ) (fun i => .proj i.succ))
    | lvl + 1, _, .conj φ ψ =>
        andBoolOPV1_i
          (.comp (witnessCheckOPV1_i (lvl + 1) φ) (Fin.cases (fstOPV1_i (.proj 0)) (fun i => .proj i.succ)))
          (.comp (witnessCheckOPV1_i (lvl + 1) ψ) (Fin.cases (sndOPV1_i (.proj 0)) (fun i => .proj i.succ)))
    | lvl + 1, _, .disj φ ψ =>
        orBoolOPV1_i
          (.comp (witnessCheckOPV1_i (lvl + 1) φ) (Fin.cases (fstOPV1_i (.proj 0)) (fun i => .proj i.succ)))
          (.comp (witnessCheckOPV1_i (lvl + 1) ψ) (Fin.cases (sndOPV1_i (.proj 0)) (fun i => .proj i.succ)))
    | lvl + 1, _, .impl φ ψ =>
        orBoolOPV1_i
          (notBoolOPV1_i (.comp (lowerKbDecider (lvl + 1) φ) (fun i => .proj i.succ)))
          (witnessCheckOPV1_i (lvl + 1) ψ)
    | lvl + 1, _, .exB t φ =>
        let yFn := fstOPV1_i (.proj 0)
        let vFn := sndOPV1_i (.proj 0)
        let tFn := .comp (.ofPV1 (lvl + 1) t.toFunc) (fun i => .proj i.succ)
        andBoolOPV1_i (.comp .leB (vec2 yFn tFn))
          (.comp (witnessCheckOPV1_i (lvl + 1) φ) (Fin.cases vFn (Fin.cases yFn (fun i => .proj i.succ))))
    | lvl + 1, _, .allB t φ =>
        .comp (piKbDecider (lvl + 1) (.allB t φ)) (fun i => .proj i.succ)
    | lvl + 1, _, .exSharp t φ =>
        let yFn := fstOPV1_i (.proj 0)
        let vFn := sndOPV1_i (.proj 0)
        let tLen := .comp (.ofPV1 (lvl + 1) bitLenFunc)
          (fun _ => .comp (.ofPV1 (lvl + 1) t.toFunc) (fun i => .proj i.succ))
        andBoolOPV1_i (.comp .leB (vec2 yFn tLen))
          (.comp (witnessCheckOPV1_i (lvl + 1) φ) (Fin.cases vFn (Fin.cases yFn (fun i => .proj i.succ))))
    | lvl + 1, _, .allSharp t φ =>
        allSharpCheckOPV1_i t (witnessCheckOPV1_i (lvl + 1) φ)

  /-- Level-`lvl` `FP^{Σᵖ_{lvl}}` decider for any `Σ_{lvl}ᵇ` formula. -/
  def sigmaKbDecider : (lvl : Nat) → {ctx : Nat} → BussForm ctx → OraclePV1Func_i lvl ctx
    | 0, _, φ => .ofPV1 0 (sigma0bFunc φ)
    | lvl + 1, ctx, φ =>
        .sigmaOracle (.ofPV1 (lvl + 1) (polyBoundFunc ctx (witBoundPoly2 φ)))
          (witnessCheckOPV1_i lvl φ)

  /-- Level-`lvl` `FP^{Σᵖ_{lvl}}` decider for any `Π_{lvl}ᵇ` formula via `dualNegK`. -/
  def piKbDecider : (lvl : Nat) → {ctx : Nat} → BussForm ctx → OraclePV1Func_i lvl ctx
    | 0, _, φ => .ofPV1 0 (sigma0bFunc φ)
    | lvl + 1, _, φ => notBoolOPV1_i (sigmaKbDecider (lvl + 1) (dualNegK φ))

  /-- Level-`lvl` `FP^{Σᵖ_{lvl}}` decider for any `IsLowerKb (lvl + 1)` (`Σ_{lvl}ᵇ ∪ Π_{lvl}ᵇ`)
  formula. -/
  def lowerKbDecider : (lvl : Nat) → {ctx : Nat} → BussForm ctx → OraclePV1Func_i lvl ctx
    | 0, _, φ => .ofPV1 0 (sigma0bFunc φ)
    | lvl + 1, _, φ =>
        if IsSigmaKb (lvl + 1) φ then sigmaKbDecider (lvl + 1) φ else piKbDecider (lvl + 1) φ
end

/-- Simultaneous correctness of `witnessCheckOPV1_i`, `sigmaKbDecider`, `piKbDecider`, and
`lowerKbDecider` across EVERY hierarchy level `lvl : Nat`. -/
theorem oracleCheckers_correct : ∀ (lvl : Nat),
    (∀ {ctx : Nat} (φ : BussForm ctx) (ρ : Fin ctx → Nat),
      IsSigmaKb lvl φ = true →
      evalOPV1_i (sigmaKbDecider lvl φ) ρ = if evalBussFormBool ρ φ then 1 else 0) ∧
    (∀ {ctx : Nat} (φ : BussForm ctx) (ρ : Fin ctx → Nat),
      IsPiKb lvl φ = true →
      evalOPV1_i (piKbDecider lvl φ) ρ = if evalBussFormBool ρ φ then 1 else 0) ∧
    (∀ {ctx : Nat} (φ : BussForm ctx) (ρ : Fin ctx → Nat),
      IsLowerKb (lvl + 1) φ = true →
      evalOPV1_i (lowerKbDecider lvl φ) ρ = if evalBussFormBool ρ φ then 1 else 0) ∧
    (∀ {ctx : Nat} (φ : BussForm ctx) (ρ : Fin ctx → Nat) (w : Nat),
      IsSigmaKb (lvl + 1) φ = true →
      evalOPV1_i (witnessCheckOPV1_i lvl φ) (consEnv w ρ) = if witnessBoolK ρ w φ then 1 else 0)
  | 0 => by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro ctx φ ρ h0
        rw [isSigmaKb_zero] at h0
        simp only [sigmaKbDecider, evalOPV1_i_ofPV1, evalPV1Pure_sigma0bFunc φ h0 ρ,
          evalBussFormBool_eq_evalSigma0b ρ h0]
      · intro ctx φ ρ h0
        rw [isPiKb_zero] at h0
        simp only [piKbDecider, evalOPV1_i_ofPV1, evalPV1Pure_sigma0bFunc φ h0 ρ,
          evalBussFormBool_eq_evalSigma0b ρ h0]
      · intro ctx φ ρ h0
        rw [isLowerKb_one] at h0
        simp only [lowerKbDecider, evalOPV1_i_ofPV1, evalPV1Pure_sigma0bFunc φ h0 ρ,
          evalBussFormBool_eq_evalSigma0b ρ h0]
      · intro ctx φ ρ w h1
        rw [isSigmaKb_one] at h1
        simp only [witnessCheckOPV1_i, evalOPV1_i_ofPV1, evalPV1Pure_witnessCheckFunc φ h1 ρ w,
          witnessBoolK_eq_witnessBool ρ w h1]
  | lvl + 1 => by
      have ih := oracleCheckers_correct lvl
      have hSig : ∀ {ctx : Nat} (φ : BussForm ctx) (ρ : Fin ctx → Nat),
          IsSigmaKb (lvl + 1) φ = true →
          evalOPV1_i (sigmaKbDecider (lvl + 1) φ) ρ = if evalBussFormBool ρ φ then 1 else 0 := by
        intro ctx φ ρ hφ
        simp only [sigmaKbDecider]
        have hiff : evalOPV1_i (.sigmaOracle (.ofPV1 (lvl + 1) (polyBoundFunc ctx (witBoundPoly2 φ)))
            (witnessCheckOPV1_i lvl φ)) ρ ≠ 0 ↔ evalBussFormBool ρ φ = true := by
          rw [evalOPV1_i_sigmaOracle_iff, evalBussFormBool_iff_sat]
          constructor
          · rintro ⟨w, _, hne⟩
            rw [ih.2.2.2 φ ρ w hφ] at hne
            cases hb : witnessBoolK ρ w φ with
            | false => rw [hb] at hne; exact False.elim (hne rfl)
            | true => exact witnessBoolK_implies_sat ρ w φ hb
          · intro hsat
            obtain ⟨w, hwlt, hw⟩ := sat_implies_bounded_witnessBoolK φ ρ hsat
            refine ⟨w, Nat.le_trans (Nat.le_of_lt hwlt) ?_, ?_⟩
            · simp only [evalOPV1_i_ofPV1]
              exact two_pow_le_evalPV1_polyBoundFunc defaultOracleFamily ctx (witBoundPoly2 φ) ρ
            · rw [ih.2.2.2 φ ρ w hφ, hw]; exact Nat.one_ne_zero
        have hle := evalOPV1_i_sigmaOracle_le_one
          (.ofPV1 (lvl + 1) (polyBoundFunc ctx (witBoundPoly2 φ))) (witnessCheckOPV1_i lvl φ) ρ
        cases hb : evalBussFormBool ρ φ with
        | true =>
            have hne := hiff.mpr hb
            simp only [↓reduceIte]; omega
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            by_contra hne
            have ht := hiff.mp hne; rw [hb] at ht; cases ht
      have hPi : ∀ {ctx : Nat} (φ : BussForm ctx) (ρ : Fin ctx → Nat),
          IsPiKb (lvl + 1) φ = true →
          evalOPV1_i (piKbDecider (lvl + 1) φ) ρ = if evalBussFormBool ρ φ then 1 else 0 := by
        intro ctx φ ρ hp
        simp only [piKbDecider, evalOPV1_i_notBool, hSig (dualNegK φ) ρ (isSigmaKb_dualNegK lvl φ hp)]
        cases hb : evalBussFormBool ρ φ with
        | true =>
            have hf : evalBussFormBool ρ (dualNegK φ) = false :=
              (evalBussFormBool_eq_false_iff_not_sat ρ (dualNegK φ)).mpr fun hd =>
                (sat_dualNegK_iff ρ φ).mp hd ((evalBussFormBool_iff_sat ρ φ).mp hb)
            simp [hf]
        | false =>
            have ht : evalBussFormBool ρ (dualNegK φ) = true :=
              (evalBussFormBool_iff_sat ρ (dualNegK φ)).mpr ((sat_dualNegK_iff ρ φ).mpr
                ((evalBussFormBool_eq_false_iff_not_sat ρ φ).mp hb))
            simp [ht]
      have hLo : ∀ {ctx : Nat} (φ : BussForm ctx) (ρ : Fin ctx → Nat),
          IsLowerKb (lvl + 2) φ = true →
          evalOPV1_i (lowerKbDecider (lvl + 1) φ) ρ = if evalBussFormBool ρ φ then 1 else 0 := by
        intro ctx φ ρ hlo
        unfold lowerKbDecider
        by_cases hs : IsSigmaKb (lvl + 1) φ = true
        · simp only [hs, ↓reduceIte]; exact hSig φ ρ hs
        · simp only [hs, ↓reduceIte]
          have hp : IsPiKb (lvl + 1) φ = true := by
            simp only [IsLowerKb, Bool.or_eq_true] at hlo
            exact hlo.elim (fun h => False.elim (hs h)) id
          exact hPi φ ρ hp
      refine ⟨hSig, hPi, hLo, ?_⟩
      intro ctx φ
      induction φ with
      | bot => intro _ _ _; simp [witnessCheckOPV1_i, evalOPV1_i, witnessBoolK]
      | top => intro _ _ _; simp [witnessCheckOPV1_i, evalOPV1_i_one, witnessBoolK]
      | eq t₁ t₂ =>
          intro ρ w _
          simp only [witnessCheckOPV1_i, evalOPV1_i, evalOPV1_i_ofPV1, vec2_zero, vec2_one,
            consEnv_succ, evalPV1Pure_termToFunc, witnessBoolK]
          by_cases h : evalTermPure ρ t₁ = evalTermPure ρ t₂ <;> simp [h]
      | le t₁ t₂ =>
          intro ρ w _
          simp only [witnessCheckOPV1_i, evalOPV1_i, evalOPV1_i_ofPV1, vec2_zero, vec2_one,
            consEnv_succ, evalPV1Pure_termToFunc, witnessBoolK]
          by_cases h : evalTermPure ρ t₁ ≤ evalTermPure ρ t₂ <;> simp [h]
      | neg φ _ =>
          intro ρ w h
          rw [isSigmaKb_neg_eq] at h
          simp only [witnessCheckOPV1_i, evalOPV1_i_notBool, evalOPV1_i, consEnv_succ,
            hLo φ ρ h, witnessBoolK]
          exact ite_bool_not (evalBussFormBool ρ φ)
      | conj φ ψ ih1 ih2 =>
          intro ρ w h
          rw [isSigmaKb_conj_eq, Bool.and_eq_true] at h
          simp only [witnessCheckOPV1_i, evalOPV1_i_andBool, evalOPV1_i_comp_fst_shift,
            evalOPV1_i_comp_snd_shift, ih1 ρ (fstNat w) h.1, ih2 ρ (sndNat w) h.2, witnessBoolK]
          exact ite_bool_and _ _
      | disj φ ψ ih1 ih2 =>
          intro ρ w h
          rw [isSigmaKb_disj_eq, Bool.and_eq_true] at h
          simp only [witnessCheckOPV1_i, evalOPV1_i_orBool, evalOPV1_i_comp_fst_shift,
            evalOPV1_i_comp_snd_shift, ih1 ρ (fstNat w) h.1, ih2 ρ (sndNat w) h.2, witnessBoolK]
          exact ite_bool_or _ _
      | impl φ ψ _ ih2 =>
          intro ρ w h
          rw [isSigmaKb_impl_eq, Bool.and_eq_true] at h
          simp only [witnessCheckOPV1_i, evalOPV1_i_orBool, evalOPV1_i_notBool, evalOPV1_i,
            consEnv_succ, hLo φ ρ h.1, ih2 ρ w h.2, witnessBoolK]
          rw [ite_bool_not]; exact ite_bool_or _ _
      | exB t φ ih =>
          intro ρ w h
          rw [isSigmaKb_exB_succ_eq] at h
          simp only [witnessCheckOPV1_i, evalOPV1_i_andBool, witnessBoolK]
          have h1 : evalOPV1_i (.comp .leB (vec2 (fstOPV1_i (.proj 0))
              (.comp (.ofPV1 (lvl + 1) t.toFunc) (fun i => .proj i.succ)))) (consEnv w ρ) =
              if fstNat w ≤ evalTermPure ρ t then 1 else 0 := by
            simp only [evalOPV1_i, evalOPV1_i_fst, evalOPV1_i_ofPV1, vec2_zero, vec2_one,
              consEnv_zero, consEnv_succ, evalPV1Pure_termToFunc]
          have h2 : evalOPV1_i (.comp (witnessCheckOPV1_i (lvl + 1) φ)
              (Fin.cases (sndOPV1_i (.proj 0))
                (Fin.cases (fstOPV1_i (.proj 0)) (fun i => .proj i.succ)))) (consEnv w ρ) =
              if witnessBoolK (consEnv (fstNat w) ρ) (sndNat w) φ then 1 else 0 := by
            have ha : (fun j => evalOPV1_i (lvl := lvl + 1) (Fin.cases (sndOPV1_i (.proj 0))
                (Fin.cases (fstOPV1_i (.proj 0)) (fun i => .proj i.succ)) j) (consEnv w ρ)) =
                consEnv (sndNat w) (consEnv (fstNat w) ρ) := by
              funext j; cases j using Fin.cases with
              | zero => simp [evalOPV1_i_snd, evalOPV1_i]
              | succ q => cases q using Fin.cases with
                | zero => simp only [Fin.cases_succ, Fin.cases_zero, evalOPV1_i_fst, evalOPV1_i, consEnv_zero]; rfl
                | succ _ => rfl
            simp only [evalOPV1_i, ha]; exact ih (consEnv (fstNat w) ρ) (sndNat w) h
          rw [h1, h2]; exact ite_prop_bool_and _ _
      | allB t φ _ =>
          intro ρ w h
          rw [isSigmaKb_allB_succ2_eq] at h
          have hp : IsPiKb (lvl + 1) (.allB t φ) = true := by rw [isPiKb_allB_succ_eq]; exact h
          simp only [witnessCheckOPV1_i, evalOPV1_i, consEnv_succ, hPi (.allB t φ) ρ hp,
            witnessBoolK]
          rfl
      | exSharp t φ ih =>
          intro ρ w h
          rw [isSigmaKb_exSharp_eq] at h
          simp only [witnessCheckOPV1_i, evalOPV1_i_andBool, witnessBoolK]
          have h1 : evalOPV1_i (.comp .leB (vec2 (fstOPV1_i (.proj 0))
              (.comp (.ofPV1 (lvl + 1) bitLenFunc)
                (fun _ => .comp (.ofPV1 (lvl + 1) t.toFunc) (fun i => .proj i.succ))))) (consEnv w ρ) =
              if fstNat w ≤ bitLen (evalTermPure ρ t) then 1 else 0 := by
            simp only [evalOPV1_i, evalOPV1_i_fst, evalOPV1_i_ofPV1, evalPV1Pure_bitLenFunc,
              vec2_zero, vec2_one, consEnv_zero, consEnv_succ, evalPV1Pure_termToFunc]
          have h2 : evalOPV1_i (.comp (witnessCheckOPV1_i (lvl + 1) φ)
              (Fin.cases (sndOPV1_i (.proj 0))
                (Fin.cases (fstOPV1_i (.proj 0)) (fun i => .proj i.succ)))) (consEnv w ρ) =
              if witnessBoolK (consEnv (fstNat w) ρ) (sndNat w) φ then 1 else 0 := by
            have ha : (fun j => evalOPV1_i (lvl := lvl + 1) (Fin.cases (sndOPV1_i (.proj 0))
                (Fin.cases (fstOPV1_i (.proj 0)) (fun i => .proj i.succ)) j) (consEnv w ρ)) =
                consEnv (sndNat w) (consEnv (fstNat w) ρ) := by
              funext j; cases j using Fin.cases with
              | zero => simp [evalOPV1_i_snd, evalOPV1_i]
              | succ q => cases q using Fin.cases with
                | zero => simp only [Fin.cases_succ, Fin.cases_zero, evalOPV1_i_fst, evalOPV1_i, consEnv_zero]; rfl
                | succ _ => rfl
            simp only [evalOPV1_i, ha]; exact ih (consEnv (fstNat w) ρ) (sndNat w) h
          rw [h1, h2]; exact ite_prop_bool_and _ _
      | allSharp t φ ih =>
          intro ρ w h
          rw [isSigmaKb_allSharp_eq] at h
          simp only [witnessCheckOPV1_i, witnessBoolK]
          exact evalOPV1_i_allSharpCheckOPV1_i t (witnessCheckOPV1_i (lvl + 1) φ)
            (fun ρ' y v => witnessBoolK (consEnv y ρ') v φ)
            (fun y v ρ' => ih (consEnv y ρ') v h) w ρ

/-- Level-`lvl` `FP^{Σᵖ_{lvl}}` witness finder for any `Π_{lvl}ᵇ` formula `φ`. -/
def piKbWitnessFinder : (lvl : Nat) → {ctx : Nat} → BussForm ctx → OraclePV1Func_i lvl ctx
  | 0, _, φ => .ofPV1 0 (sigma0bWitnessFunc φ)
  | _ + 1, ctx, .bot => .zero ctx
  | _ + 1, ctx, .top => .zero ctx
  | _ + 1, ctx, .eq _ _ => .zero ctx
  | _ + 1, ctx, .le _ _ => .zero ctx
  | _ + 1, ctx, .neg _ => .zero ctx
  | lvl + 1, _, .conj φ ψ =>
      pairOPV1_i (piKbWitnessFinder (lvl + 1) φ) (piKbWitnessFinder (lvl + 1) ψ)
  | lvl + 1, ctx, .disj φ ψ =>
      iteOPV1_i (piKbDecider (lvl + 1) φ)
        (pairOPV1_i (piKbWitnessFinder (lvl + 1) φ) (.zero ctx))
        (pairOPV1_i (.zero ctx) (piKbWitnessFinder (lvl + 1) ψ))
  | lvl + 1, _, .impl _ ψ => piKbWitnessFinder (lvl + 1) ψ
  | lvl + 1, ctx, .exB t φ =>
      match lvl with
      | 0 => .zero ctx
      | j + 1 =>
          (binSearchMax_i (.ofPV1 (j + 1) (polyBoundFunc ctx (witBoundPoly2 (.exB t φ))))
            (witnessCheckOPV1_i j (.exB t φ))).lift
  | _ + 1, ctx, .allB _ _ => .zero ctx
  | lvl + 1, _, .exSharp t φ =>
      let yFn := exSharpFindOPV1_i t (piKbDecider (lvl + 1) φ)
      pairOPV1_i yFn (.comp (piKbWitnessFinder (lvl + 1) φ) (Fin.cases yFn (fun i => .proj i)))
  | lvl + 1, ctx, .allSharp t φ =>
      let envP := (lenPoly t.toFunc).max PolyBound.id
      let inner := (witBoundPoly2 φ).comp envP
      let wm : OraclePV1Func_i (lvl + 1) ctx := .ofPV1 (lvl + 1) (polyBoundFunc ctx inner)
      let entryRaw := piKbWitnessFinder (lvl + 1) φ
      let entryTrim : OraclePV1Func_i (lvl + 1) (ctx + 1) :=
        .comp (.ofPV1 (lvl + 1) (trimWitnessFunc2 φ))
          (Fin.cases entryRaw (fun i => .proj i))
      buildSeqOPV1_i (.ofPV1 (lvl + 1) t.toFunc) wm entryTrim

/-- Correctness of `piKbWitnessFinder` for every `Π_{lvl}ᵇ` formula across all levels `lvl`. -/
theorem witnessBoolK_piKbWitnessFinder : ∀ (lvl : Nat) {ctx : Nat} (φ : BussForm ctx)
    (ρ : Fin ctx → Nat), IsPiKb lvl φ = true → Sat ρ φ →
    witnessBoolK ρ (evalOPV1_i (piKbWitnessFinder lvl φ) ρ) φ = true
  | 0, _, φ, ρ, h0, hsat => by
      rw [isPiKb_zero] at h0
      simp only [piKbWitnessFinder, evalOPV1_i_ofPV1]
      rw [witnessBoolK_eq_witnessBool ρ _ (isSigma1b_of_isSigma0b h0)]
      exact witnessBool_sigma0bWitnessFunc φ h0 ρ ((evalSigma0b_iff_sat ρ h0).mpr hsat)
  | lvl + 1, ctx, φ, ρ, hp, hsat => by
      induction φ with
      | bot => exact False.elim hsat
      | top => rfl
      | eq _ _ => simp only [witnessBoolK, decide_eq_true_eq]; exact hsat
      | le _ _ => simp only [witnessBoolK, decide_eq_true_eq]; exact hsat
      | neg ψ _ =>
          simp only [witnessBoolK, (evalBussFormBool_eq_false_iff_not_sat ρ ψ).mpr hsat,
            Bool.not_false]
      | conj ψ χ ih1 ih2 =>
          rw [isPiKb_conj_eq, Bool.and_eq_true] at hp
          simp only [piKbWitnessFinder, evalOPV1_i_pair, witnessBoolK, fstNat_pairNat,
            sndNat_pairNat, Bool.and_eq_true]
          exact ⟨ih1 ρ hp.1 hsat.1, ih2 ρ hp.2 hsat.2⟩
      | disj ψ χ ih1 ih2 =>
          rw [isPiKb_disj_eq, Bool.and_eq_true] at hp
          simp only [piKbWitnessFinder, evalOPV1_i_ite,
            (oracleCheckers_correct (lvl + 1)).2.1 ψ ρ hp.1]
          cases hb : evalBussFormBool ρ ψ with
          | true =>
              simp only [↓reduceIte, Nat.one_ne_zero, evalOPV1_i_pair, witnessBoolK,
                fstNat_pairNat, Bool.or_eq_true]
              exact Or.inl (ih1 ρ hp.1 ((evalBussFormBool_iff_sat ρ ψ).mp hb))
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, evalOPV1_i_pair, witnessBoolK,
                sndNat_pairNat, Bool.or_eq_true]
              rcases hsat with h1 | h2
              · exact False.elim ((evalBussFormBool_eq_false_iff_not_sat ρ ψ).mp hb h1)
              · exact Or.inr (ih2 ρ hp.2 h2)
      | impl ψ χ _ ih2 =>
          have hχ : IsPiKb (lvl + 1) χ = true := by
            match lvl with
            | 0 => rw [isPiKb_one] at hp ⊢; simp only [IsPi1b, Bool.and_eq_true] at hp; exact hp.2
            | 1 => rw [isPiKb_two] at hp ⊢; simp only [IsPi2b, Bool.and_eq_true] at hp; exact hp.2
            | j + 2 => simp only [IsPiKb, Bool.and_eq_true] at hp; exact hp.2
          simp only [piKbWitnessFinder, witnessBoolK, Bool.or_eq_true]
          rcases sat_em ρ ψ with h1 | h1
          · exact Or.inr (ih2 ρ hχ (hsat h1))
          · exact Or.inl (by simp [(evalBussFormBool_eq_false_iff_not_sat ρ ψ).mpr h1])
      | @exB c' t ψ _ =>
          match lvl with
          | 0 => rw [isPiKb_one] at hp; cases hp
          | j + 1 =>
              have hsig : IsSigmaKb (j + 1) (.exB t ψ) = true := by
                match j with
                | 0 =>
                    change IsPiKb 2 (.exB t ψ) = true at hp
                    change IsSigmaKb 1 (.exB t ψ) = true
                    rw [isPiKb_two] at hp; rw [isSigmaKb_one]; exact hp
                | r + 1 =>
                    have hinner : IsSigmaKb (r + 2) ψ = true := hp
                    rw [isSigmaKb_exB_succ_eq]; exact hinner
              simp only [piKbWitnessFinder, evalOPV1_i_lift]
              obtain ⟨w0, hw0_lt, hw0_ok⟩ := sat_implies_bounded_witnessBoolK (.exB t ψ) ρ hsat
              have hex : ∃ w ≤ evalOPV1_i (.ofPV1 (j + 1) (polyBoundFunc c' (witBoundPoly2 (.exB t ψ)))) ρ,
                  evalOPV1_i (witnessCheckOPV1_i j (.exB t ψ)) (consEnv w ρ) ≠ 0 := by
                refine ⟨w0, Nat.le_trans (Nat.le_of_lt hw0_lt) ?_, ?_⟩
                · simp only [evalOPV1_i_ofPV1]
                  exact two_pow_le_evalPV1_polyBoundFunc defaultOracleFamily c' _ ρ
                · rw [(oracleCheckers_correct j).2.2.2 (.exB t ψ) ρ w0 hsig, hw0_ok]
                  exact Nat.one_ne_zero
              have hmax := (evalOPV1_i_binSearchMax_i _ _ ρ hex).2.1
              rw [(oracleCheckers_correct j).2.2.2 (.exB t ψ) ρ _ hsig] at hmax
              cases hb : witnessBoolK ρ _ (.exB t ψ) with
              | true => rfl
              | false => rw [hb] at hmax; exact False.elim (hmax rfl)
      | allB t ψ _ =>
          simp only [witnessBoolK]
          exact (evalBussFormBool_iff_sat ρ (.allB t ψ)).mpr hsat
      | exSharp t ψ ih =>
          rw [isPiKb_exSharp_eq] at hp
          rcases hsat with ⟨y, hy, hψ⟩
          have hex : ∃ y' ≤ bitLen (evalTermPure ρ t),
              evalOPV1_i (piKbDecider (lvl + 1) ψ) (consEnv y' ρ) ≠ 0 := by
            refine ⟨y, hy, ?_⟩
            rw [(oracleCheckers_correct (lvl + 1)).2.1 ψ (consEnv y ρ) hp,
              (evalBussFormBool_iff_sat (consEnv y ρ) ψ).mpr hψ]
            exact Nat.one_ne_zero
          have hf := evalOPV1_i_exSharpFindOPV1_i t (piKbDecider (lvl + 1) ψ) ρ hex
          set y0 := evalOPV1_i (exSharpFindOPV1_i t (piKbDecider (lvl + 1) ψ)) ρ
          have hy0_sat : Sat (consEnv y0 ρ) ψ := by
            have hne := hf.2
            rw [(oracleCheckers_correct (lvl + 1)).2.1 ψ (consEnv y0 ρ) hp] at hne
            cases hb : evalBussFormBool (consEnv y0 ρ) ψ with
            | true => exact (evalBussFormBool_iff_sat (consEnv y0 ρ) ψ).mp hb
            | false => rw [hb] at hne; exact False.elim (hne rfl)
          simp only [piKbWitnessFinder, evalOPV1_i_pair, witnessBoolK, fstNat_pairNat,
            sndNat_pairNat, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨hf.1, ?_⟩
          have harg : (fun i => evalOPV1_i (Fin.cases (exSharpFindOPV1_i t (piKbDecider (lvl + 1) ψ))
              (fun j => .proj j) i) ρ) = consEnv y0 ρ := by
            funext i; cases i using Fin.cases <;> rfl
          simp only [evalOPV1_i, harg]
          exact ih (consEnv y0 ρ) hp hy0_sat
      | @allSharp c' t ψ ih =>
          rw [isPiKb_allSharp_eq] at hp
          let envP := (lenPoly t.toFunc).max PolyBound.id
          let inner := (witBoundPoly2 ψ).comp envP
          let wm : OraclePV1Func_i (lvl + 1) c' := .ofPV1 (lvl + 1) (polyBoundFunc c' inner)
          let entryRaw := piKbWitnessFinder (lvl + 1) ψ
          let entryTrim : OraclePV1Func_i (lvl + 1) (c' + 1) :=
            .comp (.ofPV1 (lvl + 1) (trimWitnessFunc2 ψ)) (Fin.cases entryRaw (fun i => .proj i))
          have hent_eq : ∀ y : Nat, evalOPV1_i entryTrim (consEnv y ρ) =
              evalPV1Pure (trimWitnessFunc2 ψ) (consEnv (evalOPV1_i entryRaw (consEnv y ρ)) (consEnv y ρ)) := by
            intro y
            simp only [entryTrim, evalOPV1_i, evalOPV1_i_ofPV1]
            congr 1; funext i; cases i using Fin.cases <;> rfl
          have hfit : ∀ y ≤ bitLen (evalOPV1_i (.ofPV1 (lvl + 1) t.toFunc) ρ),
              bitLen (evalOPV1_i entryTrim (consEnv y ρ)) ≤ bitLen (evalOPV1_i wm ρ) := by
            intro y hy
            rw [hent_eq y]
            have hy' : y ≤ bitLen (evalTermPure ρ t) := by
              simpa only [evalOPV1_i_ofPV1, evalPV1Pure_termToFunc] using hy
            have hmb : maxBitLen (consEnv y ρ) ≤ envP.eval (maxBitLen ρ) := by
              rw [maxBitLen_consEnv]
              exact Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_trans (bitLen_le_self y) hy')
                  (Nat.le_trans (by rw [← evalPV1Pure_termToFunc]; exact pv1_poly_bitLen _ ρ)
                    (PolyBound.le_eval_max_left _ _ _)),
                Nat.le_trans (by rw [PolyBound.eval_id]; exact Nat.le_succ _)
                  (PolyBound.le_eval_max_right _ _ _)⟩
            simp only [wm, evalOPV1_i_ofPV1]
            exact bitLen_mono (le_evalPV1_polyBoundFunc_of_bitLen defaultOracleFamily inner
              (Nat.le_trans (trimWitnessFunc2_spec_K ψ (consEnv y ρ) _).1
                (Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_comp _ _ _))))
          have hbs := evalOPV1_i_buildSeqOPV1_i (.ofPV1 (lvl + 1) t.toFunc) wm entryTrim ρ hfit
          simp only [piKbWitnessFinder, witnessBoolK, List.all_eq_true, List.mem_range]
          intro y hy
          have hy' : y ≤ bitLen (evalOPV1_i (.ofPV1 (lvl + 1) t.toFunc) ρ) := by
            simp only [evalOPV1_i_ofPV1, evalPV1Pure_termToFunc]; omega
          rw [hbs y hy', hent_eq y]
          exact (trimWitnessFunc2_spec_K ψ (consEnv y ρ) _).2 (ih (consEnv y ρ) hp (hsat y (by omega)))

/-- Level-`lvl` `FP^{Σᵖ_{lvl}}` witness finder for any `IsLowerKb (lvl + 1)` formula `φ`. -/
def lowerKbWitnessFinder : (lvl : Nat) → {ctx : Nat} → BussForm ctx → OraclePV1Func_i lvl ctx
  | 0, _, φ => .ofPV1 0 (sigma0bWitnessFunc φ)
  | lvl + 1, ctx, φ =>
      if IsSigmaKb (lvl + 1) φ then
        binSearchMax_i (.ofPV1 (lvl + 1) (polyBoundFunc ctx (witBoundPoly2 φ)))
          (witnessCheckOPV1_i lvl φ)
      else piKbWitnessFinder (lvl + 1) φ

/-- Correctness of `lowerKbWitnessFinder` for every `IsLowerKb (lvl + 1)` formula across all
levels `lvl : Nat`. -/
theorem witnessBoolK_lowerKbWitnessFinder (lvl : Nat) {ctx : Nat} (φ : BussForm ctx)
    (ρ : Fin ctx → Nat) (hlo : IsLowerKb (lvl + 1) φ = true) (hsat : Sat ρ φ) :
    witnessBoolK ρ (evalOPV1_i (lowerKbWitnessFinder lvl φ) ρ) φ = true := by
  cases lvl with
  | zero =>
      rw [isLowerKb_one] at hlo
      simp only [lowerKbWitnessFinder, evalOPV1_i_ofPV1]
      rw [witnessBoolK_eq_witnessBool ρ _ (isSigma1b_of_isSigma0b hlo)]
      exact witnessBool_sigma0bWitnessFunc φ hlo ρ ((evalSigma0b_iff_sat ρ hlo).mpr hsat)
  | succ j =>
      dsimp only [lowerKbWitnessFinder]
      by_cases hs : IsSigmaKb (j + 1) φ = true
      · simp only [hs, ↓reduceIte]
        obtain ⟨w0, hw0_lt, hw0_ok⟩ := sat_implies_bounded_witnessBoolK φ ρ hsat
        have hex : ∃ w ≤ evalOPV1_i (.ofPV1 (j + 1) (polyBoundFunc ctx (witBoundPoly2 φ))) ρ,
            evalOPV1_i (witnessCheckOPV1_i j φ) (consEnv w ρ) ≠ 0 := by
          refine ⟨w0, Nat.le_trans (Nat.le_of_lt hw0_lt) ?_, ?_⟩
          · simp only [evalOPV1_i_ofPV1]
            exact two_pow_le_evalPV1_polyBoundFunc defaultOracleFamily ctx (witBoundPoly2 φ) ρ
          · rw [(oracleCheckers_correct j).2.2.2 φ ρ w0 hs, hw0_ok]; exact Nat.one_ne_zero
        have hmax := (evalOPV1_i_binSearchMax_i _ _ ρ hex).2.1
        rw [(oracleCheckers_correct j).2.2.2 φ ρ _ hs] at hmax
        cases hb : witnessBoolK ρ _ φ with
        | true => rfl
        | false => rw [hb] at hmax; exact False.elim (hmax rfl)
      · simp only [hs, ↓reduceIte]
        have hp : IsPiKb (j + 1) φ = true := by
          simp only [IsLowerKb, Bool.or_eq_true] at hlo
          exact hlo.elim (fun h => False.elim (hs h)) id
        exact witnessBoolK_piKbWitnessFinder (j + 1) φ ρ hp hsat

/-! ## Section 2: Theorem 2 (Buss 1986 Arbitrary-Level `Sⁱ₂ ↔ FP^{Σᵖ_{i-1}}` Witnessing) -/

/-- Bit-length polynomial bound for a disjunction witness of a sequent succedent list `Δ`. -/
def anyWitBoundPolyK : ∀ {ctx : Nat}, List (BussForm ctx) → PolyBound
  | _, [] => PolyBound.const 0
  | _, φ :: Δ =>
      let m := (witBoundPoly2 φ).max (anyWitBoundPolyK Δ)
      (m.add m).add (PolyBound.const 1)

/-- Pure `PV₁` disjunction-witness trimmer keeping bit-length bounded by `anyWitBoundPolyK Δ`
while preserving `witnessAnyK ρ · Δ`. -/
def trimAnyFuncK : ∀ {ctx : Nat}, List (BussForm ctx) → PV1Func false (ctx + 1)
  | ctx, [] => .zero (ctx + 1)
  | _, φ :: Δ =>
      pairFn
        (.comp (trimWitnessFunc2 φ) (Fin.cases (fstFn (.proj 0)) (fun i => .proj i.succ)))
        (.comp (trimAnyFuncK Δ) (Fin.cases (sndFn (.proj 0)) (fun i => .proj i.succ)))

/-- Specification of `trimAnyFuncK`: enforces bit-length bound `anyWitBoundPolyK Δ` and preserves
`witnessAnyK`. -/
theorem trimAnyFuncK_spec : ∀ {ctx : Nat} (Δ : List (BussForm ctx)) (ρ : Fin ctx → Nat) (w : Nat),
    bitLen (evalPV1Pure (trimAnyFuncK Δ) (consEnv w ρ)) ≤ (anyWitBoundPolyK Δ).eval (maxBitLen ρ) ∧
    (witnessAnyK ρ w Δ = true →
      witnessAnyK ρ (evalPV1Pure (trimAnyFuncK Δ) (consEnv w ρ)) Δ = true)
  | _, [], _, _ => ⟨by simp [trimAnyFuncK, evalPV1Pure_zero, bitLen_zero], fun h => by cases h⟩
  | _, φ :: Δ, ρ, w => by
      have h1 := trimWitnessFunc2_spec_K φ ρ (fstNat w)
      have h2 := trimAnyFuncK_spec Δ ρ (sndNat w)
      have hc1 : evalPV1Pure (.comp (trimWitnessFunc2 φ)
          (Fin.cases (fstFn (.proj 0)) (fun i => .proj i.succ))) (consEnv w ρ) =
          evalPV1Pure (trimWitnessFunc2 φ) (consEnv (fstNat w) ρ) := by
        simp only [evalPV1Pure_comp]; congr 1; funext i; cases i using Fin.cases <;>
          simp [evalPV1Pure_fstFn, evalPV1Pure_proj]
      have hc2 : evalPV1Pure (.comp (trimAnyFuncK Δ)
          (Fin.cases (sndFn (.proj 0)) (fun i => .proj i.succ))) (consEnv w ρ) =
          evalPV1Pure (trimAnyFuncK Δ) (consEnv (sndNat w) ρ) := by
        simp only [evalPV1Pure_comp]; congr 1; funext i; cases i using Fin.cases <;>
          simp [evalPV1Pure_sndFn, evalPV1Pure_proj]
      simp only [trimAnyFuncK, anyWitBoundPolyK, evalPV1Pure_pairFn, hc1, hc2]
      refine ⟨pair_bitLen_poly_bound h1.1 h2.1, fun hw => ?_⟩
      simp only [witnessAnyK, fstNat_pairNat, sndNat_pairNat, Bool.or_eq_true] at hw ⊢
      exact hw.elim (fun h => Or.inl (h1.2 h)) (fun h => Or.inr (h2.2 h))

/-- Level-`lvl` `FP^{Σᵖ_{lvl}}` checker for `witnessAnyK ρ w Δ`. -/
def witnessAnyCheckOPV1_i (lvl : Nat) :
    ∀ {ctx : Nat}, List (BussForm ctx) → OraclePV1Func_i lvl (ctx + 1)
  | ctx, [] => .zero (ctx + 1)
  | _, φ :: Δ =>
      orBoolOPV1_i
        (.comp (witnessCheckOPV1_i lvl φ) (Fin.cases (fstOPV1_i (.proj 0)) (fun i => .proj i.succ)))
        (.comp (witnessAnyCheckOPV1_i lvl Δ) (Fin.cases (sndOPV1_i (.proj 0)) (fun i => .proj i.succ)))

/-- Correctness of `witnessAnyCheckOPV1_i` whenever `AllSigmaKb (lvl + 1) Δ`. -/
theorem evalOPV1_i_witnessAnyCheckOPV1_i (lvl : Nat) :
    ∀ {ctx : Nat} {Δ : List (BussForm ctx)}, AllSigmaKb (lvl + 1) Δ →
      ∀ (ρ : Fin ctx → Nat) (w : Nat),
        evalOPV1_i (witnessAnyCheckOPV1_i lvl Δ) (consEnv w ρ) =
          if witnessAnyK ρ w Δ then 1 else 0
  | _, [], _, _, _ => by simp [witnessAnyCheckOPV1_i, evalOPV1_i, witnessAnyK]
  | _, φ :: Δ, hΔ, ρ, w => by
      have hφ : IsSigmaKb (lvl + 1) φ = true := hΔ φ List.mem_cons_self
      have hΔ' : AllSigmaKb (lvl + 1) Δ := fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)
      simp only [witnessAnyCheckOPV1_i, evalOPV1_i_orBool, evalOPV1_i_comp_fst_shift,
        evalOPV1_i_comp_snd_shift, (oracleCheckers_correct lvl).2.2.2 φ ρ (fstNat w) hφ,
        evalOPV1_i_witnessAnyCheckOPV1_i lvl hΔ' ρ (sndNat w), witnessAnyK]
      exact ite_bool_or _ _

/-- Constructive choice-free existence of an `OraclePV1Func_i lvl` witness extractor for `γ ∈ Γ`. -/
theorem exists_projAllOPV1_i {lvl ctx : Nat} :
    ∀ {Γ : List (BussForm ctx)} {γ : BussForm ctx}, γ ∈ Γ →
      ∃ f : OraclePV1Func_i lvl (ctx + 1),
        ∀ (ρ : Fin ctx → Nat) (w : Nat),
          witnessAllK ρ w Γ = true → witnessBoolK ρ (evalOPV1_i f (consEnv w ρ)) γ = true
  | [], _, h => absurd h List.not_mem_nil
  | φ :: Γ, γ, h => by
      rcases List.mem_cons.mp h with rfl | hmem
      · refine ⟨fstOPV1_i (.proj 0), fun ρ w hall => ?_⟩
        simp only [witnessAllK, Bool.and_eq_true] at hall
        simpa only [evalOPV1_i_fst, evalOPV1_i, consEnv_zero] using hall.1
      · rcases exists_projAllOPV1_i (lvl := lvl) hmem with ⟨f, hf⟩
        refine ⟨.comp f (Fin.cases (sndOPV1_i (.proj 0)) (fun i => .proj i.succ)), fun ρ w hall => ?_⟩
        simp only [witnessAllK, Bool.and_eq_true] at hall
        rw [evalOPV1_i_comp_snd_shift]
        exact hf ρ (sndNat w) hall.2

/-- Constructive choice-free existence of an `OraclePV1Func_i lvl` witness injector for `δ ∈ Δ`. -/
theorem exists_injAnyOPV1_i {lvl k ctx : Nat} :
    ∀ {Δ : List (BussForm ctx)} {δ : BussForm ctx}, δ ∈ Δ →
      ∀ (f : OraclePV1Func_i lvl k),
        ∃ g : OraclePV1Func_i lvl k,
          ∀ (ρ : Fin ctx → Nat) (xs : Fin k → Nat),
            witnessBoolK ρ (evalOPV1_i f xs) δ = true →
            witnessAnyK ρ (evalOPV1_i g xs) Δ = true
  | [], _, h, _ => absurd h List.not_mem_nil
  | φ :: Δ, δ, h, f => by
      rcases List.mem_cons.mp h with rfl | hmem
      · refine ⟨pairOPV1_i f (.zero k), fun ρ xs hf => ?_⟩
        simp only [evalOPV1_i_pair, witnessAnyK, fstNat_pairNat, Bool.or_eq_true]
        exact Or.inl hf
      · rcases exists_injAnyOPV1_i hmem f with ⟨g, hg⟩
        refine ⟨pairOPV1_i (.zero k) g, fun ρ xs hf => ?_⟩
        simp only [evalOPV1_i_pair, witnessAnyK, sndNat_pairNat, Bool.or_eq_true]
        exact Or.inr (hg ρ xs hf)

/-- Constructive choice-free antecedent witness repacking along `Γ₁ ⊆ Γ₂`. -/
theorem exists_repackAllOPV1_i {lvl ctx : Nat} :
    ∀ (Γ₁ : List (BussForm ctx)) {Γ₂ : List (BussForm ctx)},
      (∀ γ ∈ Γ₁, γ ∈ Γ₂) →
      ∃ f : OraclePV1Func_i lvl (ctx + 1),
        ∀ (ρ : Fin ctx → Nat) (w : Nat),
          witnessAllK ρ w Γ₂ = true →
          witnessAllK ρ (evalOPV1_i f (consEnv w ρ)) Γ₁ = true
  | [], _, _ => ⟨.zero (ctx + 1), fun _ _ _ => rfl⟩
  | γ :: Γ₁, _, h => by
      rcases exists_projAllOPV1_i (lvl := lvl) (h γ List.mem_cons_self) with ⟨f1, hf1⟩
      rcases exists_repackAllOPV1_i (lvl := lvl) Γ₁
        (fun g hg => h g (List.mem_cons_of_mem _ hg)) with ⟨f2, hf2⟩
      refine ⟨pairOPV1_i f1 f2, fun ρ w hall => ?_⟩
      simp only [evalOPV1_i_pair, witnessAllK, fstNat_pairNat, sndNat_pairNat, Bool.and_eq_true]
      exact ⟨hf1 ρ w hall, hf2 ρ w hall⟩

/-- Constructive choice-free succedent witness repacking along `Δ₁ ⊆ Δ₂` (`AllSigmaKb (lvl + 1) Δ₁`). -/
theorem exists_repackAnyOPV1_i (lvl : Nat) :
    ∀ {ctx : Nat} (Δ₁ : List (BussForm ctx)) {Δ₂ : List (BussForm ctx)},
      (∀ δ ∈ Δ₁, δ ∈ Δ₂) → AllSigmaKb (lvl + 1) Δ₁ →
      ∃ f : OraclePV1Func_i lvl (ctx + 1),
        ∀ (ρ : Fin ctx → Nat) (w : Nat),
          witnessAnyK ρ w Δ₁ = true →
          witnessAnyK ρ (evalOPV1_i f (consEnv w ρ)) Δ₂ = true
  | _, [], _, _, _ => ⟨.zero _, fun _ _ hw => by cases hw⟩
  | ctx, δ :: Δ₁, _, h, hΔ₁ => by
      have hδ : IsSigmaKb (lvl + 1) δ = true := hΔ₁ δ List.mem_cons_self
      have hΔ₁' : AllSigmaKb (lvl + 1) Δ₁ := fun d hd => hΔ₁ d (List.mem_cons_of_mem _ hd)
      rcases exists_injAnyOPV1_i (lvl := lvl) (h δ List.mem_cons_self)
        (fstOPV1_i (.proj (k := ctx + 1) 0)) with ⟨g1, hg1⟩
      rcases exists_repackAnyOPV1_i lvl Δ₁ (fun d hd => h d (List.mem_cons_of_mem _ hd)) hΔ₁' with ⟨g2, hg2⟩
      refine ⟨iteOPV1_i
        (.comp (witnessCheckOPV1_i lvl δ) (Fin.cases (fstOPV1_i (.proj 0)) (fun i => .proj i.succ)))
        g1
        (.comp g2 (Fin.cases (sndOPV1_i (.proj 0)) (fun i => .proj i.succ))), fun ρ w hw => ?_⟩
      simp only [evalOPV1_i_ite, evalOPV1_i_comp_fst_shift, evalOPV1_i_comp_snd_shift,
        (oracleCheckers_correct lvl).2.2.2 δ ρ (fstNat w) hδ]
      cases hb : witnessBoolK ρ (fstNat w) δ with
      | true =>
          simp only [↓reduceIte, Nat.one_ne_zero]
          exact hg1 ρ (consEnv w ρ) (by simpa only [evalOPV1_i_fst, evalOPV1_i, consEnv_zero] using hb)
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          simp only [witnessAnyK, hb, Bool.false_or] at hw
          exact hg2 ρ (sndNat w) hw

/-- Helper: given a `Σ_{lvl+1}ᵇ` sequent `Δ` and two candidate `Δ`-witness functions, select the
first when valid and otherwise the second. -/
def selectAnyOPV1_i {lvl k ctx : Nat} (Δ : List (BussForm ctx))
    (envMap : Fin ctx → OraclePV1Func_i lvl k) (w₁ w₂ : OraclePV1Func_i lvl k) :
    OraclePV1Func_i lvl k :=
  iteOPV1_i (.comp (witnessAnyCheckOPV1_i lvl Δ) (Fin.cases w₁ envMap)) w₁ w₂

private theorem witnessAnyK_selectAnyOPV1_i {lvl k ctx : Nat} {Δ : List (BussForm ctx)}
    (hΔ : AllSigmaKb (lvl + 1) Δ) (envMap : Fin ctx → OraclePV1Func_i lvl k)
    (w₁ w₂ : OraclePV1Func_i lvl k) (xs : Fin k → Nat) :
    let ρ := fun i => evalOPV1_i (envMap i) xs
    (witnessAnyK ρ (evalOPV1_i w₁ xs) Δ = true ∨ witnessAnyK ρ (evalOPV1_i w₂ xs) Δ = true) →
    witnessAnyK ρ (evalOPV1_i (selectAnyOPV1_i Δ envMap w₁ w₂) xs) Δ = true := by
  intro ρ hor
  have ha : (fun j => evalOPV1_i (Fin.cases w₁ envMap j) xs) = consEnv (evalOPV1_i w₁ xs) ρ := by
    funext j; cases j using Fin.cases <;> rfl
  simp only [selectAnyOPV1_i, evalOPV1_i_ite, evalOPV1_i, ha,
    evalOPV1_i_witnessAnyCheckOPV1_i lvl hΔ ρ (evalOPV1_i w₁ xs)]
  cases hb : witnessAnyK ρ (evalOPV1_i w₁ xs) Δ with
  | true => simp [hb]
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hor.elim (fun h => by rw [hb] at h; cases h) id

private theorem witnessAnyK_selectAnyOPV1_i_shift {lvl ctx : Nat} {Δ : List (BussForm ctx)}
    (hΔ : AllSigmaKb (lvl + 1) Δ) (w₁ w₂ : OraclePV1Func_i lvl (ctx + 1))
    (ρ : Fin ctx → Nat) (w : Nat)
    (hor : witnessAnyK ρ (evalOPV1_i w₁ (consEnv w ρ)) Δ = true ∨
      witnessAnyK ρ (evalOPV1_i w₂ (consEnv w ρ)) Δ = true) :
    witnessAnyK ρ (evalOPV1_i (selectAnyOPV1_i Δ (fun i => .proj i.succ) w₁ w₂) (consEnv w ρ)) Δ =
      true :=
  witnessAnyK_selectAnyOPV1_i hΔ (fun i => .proj i.succ) w₁ w₂ (consEnv w ρ) hor

private def pindTrimPair {lvl ctx : Nat} (φ : BussForm (ctx + 1)) (Δ : List (BussForm ctx)) :
    OraclePV1Func_i lvl (ctx + 3) :=
  pairOPV1_i
    (.comp (.ofPV1 lvl (trimWitnessFunc2 φ))
      (Fin.cases (fstOPV1_i (.proj 0)) (Fin.cases (.proj 1) (fun i => .proj i.succ.succ.succ))))
    (.comp (.ofPV1 lvl (trimAnyFuncK Δ))
      (Fin.cases (sndOPV1_i (.proj 0)) (fun i => .proj i.succ.succ.succ)))

private def pindBdPoly {ctx : Nat} (φ : BussForm (ctx + 1)) (Δ : List (BussForm ctx)) : PolyBound :=
  let mPoly := (witBoundPoly2 φ).max ((anyWitBoundPolyK Δ).comp PolyBound.id)
  (mPoly.add mPoly).add (PolyBound.const 1)

/-- Level-`lvl` `PIND` witnessing loop `pindLoopOPV1_i` executing `fBase` at `c = 0` and `fStep`
along the `|t|` halving chain `0 → ⋯ → t` with polynomial witness trimming at every step. -/
def pindLoopOPV1_i {lvl ctx : Nat} (φ : BussForm (ctx + 1)) (Δ : List (BussForm ctx))
    (fBase : OraclePV1Func_i lvl (ctx + 1)) (fStep : OraclePV1Func_i lvl (ctx + 2)) :
    OraclePV1Func_i lvl (ctx + 2) :=
  let tp := pindTrimPair (lvl := lvl) φ Δ
  let base : OraclePV1Func_i lvl (ctx + 1) :=
    .comp tp (Fin.cases fBase (Fin.cases (.zero (ctx + 1)) (fun i => .proj i)))
  let stepCall : OraclePV1Func_i lvl (ctx + 3) :=
    .comp fStep (Fin.cases (pairOPV1_i (fstOPV1_i (.proj 1)) (.proj 2))
      (Fin.cases (.proj 0) (fun i => .proj i.succ.succ.succ)))
  let hasΔ : OraclePV1Func_i lvl (ctx + 3) :=
    .comp (witnessAnyCheckOPV1_i lvl Δ)
      (Fin.cases (sndOPV1_i (.proj 1)) (fun i => .proj i.succ.succ.succ))
  let stepRaw : OraclePV1Func_i lvl (ctx + 3) := iteOPV1_i hasΔ (.proj 1) stepCall
  let step : OraclePV1Func_i lvl (ctx + 3) :=
    .comp tp (Fin.cases stepRaw (Fin.cases (.proj 0) (fun i => .proj i.succ.succ)))
  let bd : OraclePV1Func_i lvl (ctx + 2) :=
    .comp (.ofPV1 lvl (polyBoundFunc (ctx + 1) (pindBdPoly φ Δ)))
      (Fin.cases (.proj 0) (fun i => .proj i.succ.succ))
  .lrn base step step bd

/-- Exact correctness of `pindLoopOPV1_i` across all `c : Nat` and all levels `lvl : Nat`. -/
theorem witnessAnyK_pindLoopOPV1_i {lvl ctx : Nat} (φ : BussForm (ctx + 1))
    (Δ : List (BussForm ctx)) (hΔ : AllSigmaKb (lvl + 1) Δ)
    (fBase : OraclePV1Func_i lvl (ctx + 1)) (fStep : OraclePV1Func_i lvl (ctx + 2))
    (ρ : Fin ctx → Nat) (wΓ : Nat)
    (hB : witnessAnyK ρ (evalOPV1_i fBase (consEnv wΓ ρ)) (φ.subst (substOne zeroTerm) :: Δ) = true)
    (hS : ∀ (c wH : Nat),
      witnessBoolK (consEnv (c / 2) ρ) wH φ = true →
      witnessAnyK (consEnv c ρ) (evalOPV1_i fStep (consEnv (pairNat wH wΓ) (consEnv c ρ)))
        (φ :: Δ.map (·.rename Fin.succ)) = true) :
    ∀ c : Nat,
      let out := evalOPV1_i (pindLoopOPV1_i φ Δ fBase fStep) (consEnv c (consEnv wΓ ρ))
      witnessBoolK (consEnv c ρ) (fstNat out) φ = true ∨ witnessAnyK ρ (sndNat out) Δ = true := by
  have htrim_spec : ∀ (out c : Nat),
      let tp := evalOPV1_i (pindTrimPair (lvl := lvl) φ Δ) (consEnv out (consEnv c (consEnv wΓ ρ)))
      bitLen tp ≤ (pindBdPoly φ Δ).eval (maxBitLen (consEnv c ρ)) ∧
      (witnessBoolK (consEnv c ρ) (fstNat out) φ = true → witnessBoolK (consEnv c ρ) (fstNat tp) φ = true) ∧
      (witnessAnyK ρ (sndNat out) Δ = true → witnessAnyK ρ (sndNat tp) Δ = true) := by
    intro out c
    have htp : evalOPV1_i (pindTrimPair (lvl := lvl) φ Δ) (consEnv out (consEnv c (consEnv wΓ ρ))) =
        pairNat (evalPV1Pure (trimWitnessFunc2 φ) (consEnv (fstNat out) (consEnv c ρ)))
          (evalPV1Pure (trimAnyFuncK Δ) (consEnv (sndNat out) ρ)) := by
      simp only [pindTrimPair, evalOPV1_i_pair, evalOPV1_i, evalOPV1_i_ofPV1]
      congr 1
      · congr 1; funext i; cases i using Fin.cases with
        | zero => simp [evalOPV1_i_fst, evalOPV1_i]
        | succ q => cases q using Fin.cases <;> rfl
      · congr 1; funext i; cases i using Fin.cases with
        | zero => simp [evalOPV1_i_snd, evalOPV1_i]
        | succ _ => rfl
    have h1 := trimWitnessFunc2_spec_K φ (consEnv c ρ) (fstNat out)
    have h2 := trimAnyFuncK_spec Δ ρ (sndNat out)
    have h2_bl : bitLen (evalPV1Pure (trimAnyFuncK Δ) (consEnv (sndNat out) ρ)) ≤
        ((anyWitBoundPolyK Δ).comp PolyBound.id).eval (maxBitLen (consEnv c ρ)) := by
      have hm : maxBitLen ρ ≤ PolyBound.id.eval (maxBitLen (consEnv c ρ)) := by
        rw [PolyBound.eval_id, maxBitLen_consEnv]; exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_succ _)
      exact Nat.le_trans h2.1 (Nat.le_trans (PolyBound.eval_mono _ hm) (PolyBound.le_eval_comp _ _ _))
    dsimp only; rw [htp, fstNat_pairNat, sndNat_pairNat]
    exact ⟨pair_bitLen_poly_bound h1.1 h2_bl, h1.2, h2.2⟩
  let tp := pindTrimPair (lvl := lvl) φ Δ
  let base : OraclePV1Func_i lvl (ctx + 1) :=
    .comp tp (Fin.cases fBase (Fin.cases (.zero (ctx + 1)) (fun i => .proj i)))
  let stepCall : OraclePV1Func_i lvl (ctx + 3) :=
    .comp fStep (Fin.cases (pairOPV1_i (fstOPV1_i (.proj 1)) (.proj 2))
      (Fin.cases (.proj 0) (fun i => .proj i.succ.succ.succ)))
  let hasΔ : OraclePV1Func_i lvl (ctx + 3) :=
    .comp (witnessAnyCheckOPV1_i lvl Δ)
      (Fin.cases (sndOPV1_i (.proj 1)) (fun i => .proj i.succ.succ.succ))
  let stepRaw : OraclePV1Func_i lvl (ctx + 3) := iteOPV1_i hasΔ (.proj 1) stepCall
  let step : OraclePV1Func_i lvl (ctx + 3) :=
    .comp tp (Fin.cases stepRaw (Fin.cases (.proj 0) (fun i => .proj i.succ.succ)))
  let bd : OraclePV1Func_i lvl (ctx + 2) :=
    .comp (.ofPV1 lvl (polyBoundFunc (ctx + 1) (pindBdPoly φ Δ)))
      (Fin.cases (.proj 0) (fun i => .proj i.succ.succ))
  let loop : OraclePV1Func_i lvl (ctx + 2) := .lrn base step step bd
  change ∀ c : Nat,
    let out := evalOPV1_i loop (consEnv c (consEnv wΓ ρ))
    witnessBoolK (consEnv c ρ) (fstNat out) φ = true ∨ witnessAnyK ρ (sndNat out) Δ = true
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
      cases c with
      | zero =>
          have h0 : evalOPV1_i loop (consEnv 0 (consEnv wΓ ρ)) =
              evalOPV1_i tp (consEnv (evalOPV1_i fBase (consEnv wΓ ρ)) (consEnv 0 (consEnv wΓ ρ))) := by
            dsimp only [loop]
            rw [evalOPV1_i, tailEnv_consEnv, consEnv_zero, evalLRN]
            dsimp only [base]; rw [evalOPV1_i]
            congr 1; funext i; cases i using Fin.cases with
            | zero => rfl
            | succ q => cases q using Fin.cases <;> rfl
          dsimp only; rw [h0]
          have ht := htrim_spec (evalOPV1_i fBase (consEnv wΓ ρ)) 0
          simp only [witnessAnyK, Bool.or_eq_true] at hB
          rcases hB with hφ0 | hΔ0
          · rw [witnessBoolK_subst] at hφ0
            have hce : (fun i => evalTermPure ρ (substOne zeroTerm i)) = consEnv 0 ρ := by
              funext i; cases i using Fin.cases <;> rfl
            rw [hce] at hφ0
            exact Or.inl (ht.2.1 hφ0)
          · exact Or.inr (ht.2.2 hΔ0)
      | succ m =>
          have ih' := ih ((m + 1) / 2) (by omega)
          set prev := evalOPV1_i loop (consEnv ((m + 1) / 2) (consEnv wΓ ρ))
          have hbd_ev : evalOPV1_i bd (consEnv (m + 1) (consEnv wΓ ρ)) =
              evalPV1Pure (polyBoundFunc (ctx + 1) (pindBdPoly φ Δ)) (consEnv (m + 1) ρ) := by
            dsimp only [bd]; rw [evalOPV1_i, evalOPV1_i_ofPV1]
            congr 1; funext i; cases i using Fin.cases <;> rfl
          have hhas : evalOPV1_i hasΔ (consEnv (m + 1) (consEnv prev (consEnv wΓ ρ))) =
              if witnessAnyK ρ (sndNat prev) Δ then 1 else 0 := by
            have ha : (fun j => evalOPV1_i (lvl := lvl) (Fin.cases (sndOPV1_i (.proj 1))
                (fun i => .proj i.succ.succ.succ) j) (consEnv (m + 1) (consEnv prev (consEnv wΓ ρ)))) =
                consEnv (sndNat prev) ρ := by
              funext j; cases j using Fin.cases with
              | zero => simp [evalOPV1_i_snd, evalOPV1_i]
              | succ _ => rfl
            dsimp only [hasΔ]; rw [evalOPV1_i, ha]
            exact evalOPV1_i_witnessAnyCheckOPV1_i lvl hΔ ρ (sndNat prev)
          set rawOut := if (if witnessAnyK ρ (sndNat prev) Δ then 1 else 0) = 0 then
            evalOPV1_i fStep (consEnv (pairNat (fstNat prev) wΓ) (consEnv (m + 1) ρ)) else prev
          have hsc : evalOPV1_i stepCall (consEnv (m + 1) (consEnv prev (consEnv wΓ ρ))) =
              evalOPV1_i fStep (consEnv (pairNat (fstNat prev) wΓ) (consEnv (m + 1) ρ)) := by
            dsimp only [stepCall]
            rw [evalOPV1_i]; congr 1; funext j; cases j using Fin.cases with
            | zero => simp [evalOPV1_i_pair, evalOPV1_i_fst, evalOPV1_i]
            | succ q => cases q using Fin.cases <;> rfl
          have hstep_val : evalOPV1_i step (consEnv (m + 1) (consEnv prev (consEnv wΓ ρ))) =
              evalOPV1_i tp (consEnv rawOut (consEnv (m + 1) (consEnv wΓ ρ))) := by
            dsimp only [step]
            rw [evalOPV1_i]; congr 1; funext i; cases i using Fin.cases with
            | zero =>
                rw [Fin.cases_zero, consEnv_zero]
                dsimp only [stepRaw]; rw [evalOPV1_i_ite, hhas, hsc]; rfl
            | succ q => cases q using Fin.cases <;> rfl
          have hstep_eq : evalOPV1_i loop (consEnv (m + 1) (consEnv wΓ ρ)) =
              min (evalOPV1_i tp (consEnv rawOut (consEnv (m + 1) (consEnv wΓ ρ))))
                (evalPV1Pure (polyBoundFunc (ctx + 1) (pindBdPoly φ Δ)) (consEnv (m + 1) ρ)) := by
            dsimp only [loop]
            rw [evalOPV1_i_lrn_same_succ]
            exact congrArg₂ min hstep_val hbd_ev
          have ht := htrim_spec rawOut (m + 1)
          have hle : evalOPV1_i tp (consEnv rawOut (consEnv (m + 1) (consEnv wΓ ρ))) ≤
              evalPV1Pure (polyBoundFunc (ctx + 1) (pindBdPoly φ Δ)) (consEnv (m + 1) ρ) :=
            le_evalPV1_polyBoundFunc_of_bitLen defaultOracleFamily (pindBdPoly φ Δ) ht.1
          dsimp only; rw [hstep_eq, Nat.min_eq_left hle]
          cases hΔp : witnessAnyK ρ (sndNat prev) Δ with
          | true =>
              have hraw : rawOut = prev := by simp [rawOut, hΔp]
              rw [hraw] at ht ⊢
              exact Or.inr (ht.2.2 hΔp)
          | false =>
              have hraw : rawOut = evalOPV1_i fStep
                  (consEnv (pairNat (fstNat prev) wΓ) (consEnv (m + 1) ρ)) := by
                simp [rawOut, hΔp]
              rw [hraw] at ht ⊢
              have hφp : witnessBoolK (consEnv ((m + 1) / 2) ρ) (fstNat prev) φ = true :=
                ih'.elim id (fun h => by rw [hΔp] at h; cases h)
              have hs := hS (m + 1) (fstNat prev) hφp
              simp only [witnessAnyK, witnessAnyK_map_rename_succ, Bool.or_eq_true] at hs
              exact hs.elim (fun h1 => Or.inl (ht.2.1 h1)) (fun h2 => Or.inr (ht.2.2 h2))

/-- **Buss (1986) Arbitrary-Level Sequent Witnessing (`si2_sequent_witnessing_opv1`):**
For EVERY level `lvl : Nat` simultaneously, every `Si2Proof (lvl + 1) Γ Δ` derivation produces a
constructive `OraclePV1Func_i lvl (ctx + 1)` (`FP^{Σᵖ_{lvl}}`) witness transducer mapping any
antecedent witness `w` (`witnessAllK ρ w Γ = true`) to a succedent witness (`witnessAnyK ρ · Δ = true`). -/
theorem si2_sequent_witnessing_opv1 (lvl : Nat) {ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (π : Si2Proof (lvl + 1) Γ Δ) :
    ∃ f : OraclePV1Func_i lvl (ctx + 1),
      ∀ (ρ : Fin ctx → Nat) (w : Nat),
        witnessAllK ρ w Γ = true →
        witnessAnyK ρ (evalOPV1_i f (consEnv w ρ)) Δ = true := by
  induction π with
  | ax h1 h2 _ =>
      rcases exists_projAllOPV1_i (lvl := lvl) h1 with ⟨p, hp⟩
      rcases exists_injAnyOPV1_i h2 p with ⟨g, hg⟩
      exact ⟨g, fun ρ w hall => hg ρ (consEnv w ρ) (hp ρ w hall)⟩
  | @basicAx c _ _ φ hax hm =>
      have h0 : IsSigma0b φ = true := bussBasicAx_isSigma0b hax
      rcases exists_injAnyOPV1_i hm
        (.comp (.ofPV1 lvl (sigma0bWitnessFunc φ)) (fun i => .proj i.succ)) with ⟨g, hg⟩
      refine ⟨g, fun ρ w _ => hg ρ (consEnv w ρ) ?_⟩
      simp only [evalOPV1_i, evalOPV1_i_ofPV1, consEnv_succ]
      rw [witnessBoolK_eq_witnessBool ρ _ (isSigma1b_of_isSigma0b h0)]
      exact witnessBool_sigma0bWitnessFunc φ h0 ρ (bussBasicAx_sound ρ hax)
  | @arithAx c _ _ φ hax hm =>
      have h0 : IsSigma0b φ = true := arithBasicAx_isSigma0b hax
      rcases exists_injAnyOPV1_i hm
        (.comp (.ofPV1 lvl (sigma0bWitnessFunc φ)) (fun i => .proj i.succ)) with ⟨g, hg⟩
      refine ⟨g, fun ρ w _ => hg ρ (consEnv w ρ) ?_⟩
      simp only [evalOPV1_i, evalOPV1_i_ofPV1, consEnv_succ]
      rw [witnessBoolK_eq_witnessBool ρ _ (isSigma1b_of_isSigma0b h0)]
      exact witnessBool_sigma0bWitnessFunc φ h0 ρ (arithBasicAx_sound ρ hax)
  | @hierAx c _ _ φ hax hm =>
      have h0 : IsSigma0b φ = true := hierBasicAx_isSigma0b hax
      rcases exists_injAnyOPV1_i hm
        (.comp (.ofPV1 lvl (sigma0bWitnessFunc φ)) (fun i => .proj i.succ)) with ⟨g, hg⟩
      refine ⟨g, fun ρ w _ => hg ρ (consEnv w ρ) ?_⟩
      simp only [evalOPV1_i, evalOPV1_i_ofPV1, consEnv_succ]
      rw [witnessBoolK_eq_witnessBool ρ _ (isSigma1b_of_isSigma0b h0)]
      exact witnessBool_sigma0bWitnessFunc φ h0 ρ
        ((evalSigma0b_iff_sat ρ h0).mpr (hierBasicAx_sound ρ hax))
  | botL h =>
      rcases exists_projAllOPV1_i (lvl := lvl) h with ⟨p, hp⟩
      refine ⟨.zero _, fun ρ w hall => ?_⟩
      have hb := hp ρ w hall
      cases hb
  | topR h =>
      rcases exists_injAnyOPV1_i (lvl := lvl) h (.zero _) with ⟨g, hg⟩
      exact ⟨g, fun ρ w _ => hg ρ (consEnv w ρ) rfl⟩
  | @weaken _ Γ₁ Γ₂ Δ₁ Δ₂ h1 h2 hΔ₁ _ ih =>
      rcases ih with ⟨f, hf⟩
      rcases exists_repackAllOPV1_i (lvl := lvl) Γ₁ h1 with ⟨rA, hrA⟩
      rcases exists_repackAnyOPV1_i lvl Δ₁ h2 hΔ₁ with ⟨rB, hrB⟩
      refine ⟨.comp rB (Fin.cases (.comp f (Fin.cases rA (fun i => .proj i.succ)))
        (fun i => .proj i.succ)), fun ρ w hall => ?_⟩
      have ha1 : (fun j => evalOPV1_i (Fin.cases rA (fun i => .proj i.succ) j) (consEnv w ρ)) =
          consEnv (evalOPV1_i rA (consEnv w ρ)) ρ := by
        funext j; cases j using Fin.cases <;> rfl
      have ha2 : (fun j => evalOPV1_i (Fin.cases (.comp f (Fin.cases rA (fun i => .proj i.succ)))
          (fun i => .proj i.succ) j) (consEnv w ρ)) =
          consEnv (evalOPV1_i f (consEnv (evalOPV1_i rA (consEnv w ρ)) ρ)) ρ := by
        funext j; cases j using Fin.cases with
        | zero => simp only [Fin.cases_zero, evalOPV1_i, ha1]; rfl
        | succ _ => rfl
      simp only [evalOPV1_i, ha2]
      exact hrB ρ _ (hf ρ _ (hrA ρ w hall))
  | eqRefl t hm =>
      rcases exists_injAnyOPV1_i (lvl := lvl) hm (.zero _) with ⟨g, hg⟩
      exact ⟨g, fun ρ w _ => hg ρ (consEnv w ρ) (by simp [witnessBoolK])⟩
  | eqSubst t₁ t₂ φ _ =>
      refine ⟨pairOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0))) (.zero _), fun ρ w hall => ?_⟩
      simp only [witnessAllK, Bool.and_eq_true] at hall
      have heq : evalTermPure ρ t₁ = evalTermPure ρ t₂ := by
        have h := hall.1; simp only [witnessBoolK, decide_eq_true_eq] at h; exact h
      have hφ1 := hall.2.1
      simp only [evalOPV1_i_pair, evalOPV1_i_fst, evalOPV1_i_snd, evalOPV1_i, consEnv_zero,
        witnessAnyK, fstNat_pairNat, Bool.or_eq_true]
      left
      rw [witnessBoolK_subst] at hφ1 ⊢
      have hfn : (fun i => evalTermPure ρ (substOne t₁ i)) = (fun i => evalTermPure ρ (substOne t₂ i)) := by
        funext i; cases i using Fin.cases with
        | zero => exact heq
        | succ _ => rfl
      rwa [← hfn]
  | @negL _ _ _ φ _ _ ih =>
      rcases ih with ⟨f, hf⟩
      refine ⟨sndOPV1_i (.comp f (Fin.cases (sndOPV1_i (.proj 0)) (fun i => .proj i.succ))),
        fun ρ w hall => ?_⟩
      simp only [witnessAllK, witnessBoolK, Bool.and_eq_true, Bool.not_eq_true'] at hall
      have hout := hf ρ (sndNat w) hall.2
      simp only [witnessAnyK, Bool.or_eq_true] at hout
      simp only [evalOPV1_i_snd, evalOPV1_i_comp_snd_shift]
      rcases hout with hφ | hΔ
      · exact False.elim ((evalBussFormBool_eq_false_iff_not_sat ρ φ).mp hall.1
          (witnessBoolK_implies_sat ρ _ φ hφ))
      · exact hΔ
  | @negR _ _ _ φ hlo _ ih =>
      rcases ih with ⟨f, hf⟩
      let dec := OraclePV1Func_i.comp (lowerKbDecider lvl φ) (fun i => .proj i.succ)
      let wφ := OraclePV1Func_i.comp (lowerKbWitnessFinder lvl φ) (fun i => .proj i.succ)
      let call := OraclePV1Func_i.comp f (Fin.cases (pairOPV1_i wφ (.proj 0)) (fun i => .proj i.succ))
      refine ⟨iteOPV1_i dec (pairOPV1_i (.zero _) call) (pairOPV1_i (.zero _) (.zero _)),
        fun ρ w hall => ?_⟩
      have hdec : evalOPV1_i dec (consEnv w ρ) = if evalBussFormBool ρ φ then 1 else 0 := by
        simp only [dec, evalOPV1_i, consEnv_succ]
        exact (oracleCheckers_correct lvl).2.2.1 φ ρ hlo
      simp only [evalOPV1_i_ite, hdec]
      cases hb : evalBussFormBool ρ φ with
      | false =>
          simp only [↓reduceIte, evalOPV1_i_pair, witnessAnyK, witnessBoolK, hb, Bool.not_false,
            Bool.true_or]
      | true =>
          simp only [↓reduceIte, Nat.one_ne_zero, evalOPV1_i_pair, witnessAnyK, sndNat_pairNat,
            Bool.or_eq_true]
          right
          have hwφ : witnessBoolK ρ (evalOPV1_i wφ (consEnv w ρ)) φ = true := by
            simp only [wφ, evalOPV1_i, consEnv_succ]
            exact witnessBoolK_lowerKbWitnessFinder lvl φ ρ hlo ((evalBussFormBool_iff_sat ρ φ).mp hb)
          have ha : (fun j => evalOPV1_i (Fin.cases (pairOPV1_i wφ (.proj 0))
              (fun i => .proj i.succ) j) (consEnv w ρ)) =
              consEnv (pairNat (evalOPV1_i wφ (consEnv w ρ)) w) ρ := by
            funext j; cases j using Fin.cases with
            | zero => simp [evalOPV1_i_pair, evalOPV1_i]
            | succ _ => rfl
          simp only [call, evalOPV1_i, ha]
          exact hf ρ _ (by simp [witnessAllK, hwφ, hall])
  | @conjL c _ _ _ _ _ ih =>
      rcases ih with ⟨f, hf⟩
      let w' : OraclePV1Func_i lvl (c + 1) :=
        pairOPV1_i (fstOPV1_i (fstOPV1_i (.proj 0)))
          (pairOPV1_i (sndOPV1_i (fstOPV1_i (.proj 0))) (sndOPV1_i (.proj 0)))
      refine ⟨.comp f (Fin.cases w' (fun i => .proj i.succ)), fun ρ w hall => ?_⟩
      simp only [witnessAllK, witnessBoolK, Bool.and_eq_true] at hall
      have ha : (fun j => evalOPV1_i (Fin.cases w' (fun i => .proj i.succ) j) (consEnv w ρ)) =
          consEnv (pairNat (fstNat (fstNat w)) (pairNat (sndNat (fstNat w)) (sndNat w))) ρ := by
        funext j; cases j using Fin.cases with
        | zero => simp [w', evalOPV1_i_pair, evalOPV1_i_fst, evalOPV1_i_snd, evalOPV1_i]
        | succ _ => rfl
      simp only [evalOPV1_i, ha]
      exact hf ρ _ (by simp [witnessAllK, hall.1.1, hall.1.2, hall.2])
  | @conjR _ _ Δ _ _ hΔ _ _ ih1 ih2 =>
      rcases ih1 with ⟨f1, hf1⟩; rcases ih2 with ⟨f2, hf2⟩
      let dSel := selectAnyOPV1_i Δ (fun i => .proj i.succ) (sndOPV1_i f1) (sndOPV1_i f2)
      refine ⟨pairOPV1_i (pairOPV1_i (fstOPV1_i f1) (fstOPV1_i f2)) dSel, fun ρ w hall => ?_⟩
      have h1 := hf1 ρ w hall; have h2 := hf2 ρ w hall
      simp only [witnessAnyK, Bool.or_eq_true] at h1 h2
      simp only [evalOPV1_i_pair, witnessAnyK, witnessBoolK, fstNat_pairNat, sndNat_pairNat,
        Bool.or_eq_true, Bool.and_eq_true]
      rcases h1 with hφ | hΔ1
      · rcases h2 with hψ | hΔ2
        · exact Or.inl ⟨by simpa only [evalOPV1_i_fst] using hφ,
            by simpa only [evalOPV1_i_fst] using hψ⟩
        · exact Or.inr (witnessAnyK_selectAnyOPV1_i_shift hΔ (sndOPV1_i f1) (sndOPV1_i f2)
            ρ w (Or.inr (by simpa only [evalOPV1_i_snd] using hΔ2)))
      · exact Or.inr (witnessAnyK_selectAnyOPV1_i_shift hΔ (sndOPV1_i f1) (sndOPV1_i f2)
          ρ w (Or.inl (by simpa only [evalOPV1_i_snd] using hΔ1)))
  | @disjL c _ _ φ _ hφ _ _ _ ih1 ih2 =>
      rcases ih1 with ⟨f1, hf1⟩; rcases ih2 with ⟨f2, hf2⟩
      let chk : OraclePV1Func_i lvl (c + 1) := OraclePV1Func_i.comp (witnessCheckOPV1_i lvl φ)
        (Fin.cases (fstOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ))
      let w1 : OraclePV1Func_i lvl (c + 1) :=
        pairOPV1_i (fstOPV1_i (fstOPV1_i (.proj 0))) (sndOPV1_i (.proj 0))
      let w2 : OraclePV1Func_i lvl (c + 1) :=
        pairOPV1_i (sndOPV1_i (fstOPV1_i (.proj 0))) (sndOPV1_i (.proj 0))
      refine ⟨iteOPV1_i chk (.comp f1 (Fin.cases w1 (fun i => .proj i.succ)))
        (.comp f2 (Fin.cases w2 (fun i => .proj i.succ))), fun ρ w hall => ?_⟩
      simp only [witnessAllK, witnessBoolK, Bool.and_eq_true, Bool.or_eq_true] at hall
      have hchk : evalOPV1_i chk (consEnv w ρ) = if witnessBoolK ρ (fstNat (fstNat w)) φ then 1 else 0 := by
        have ha : (fun j => evalOPV1_i (lvl := lvl) (Fin.cases (fstOPV1_i (fstOPV1_i (.proj 0)))
            (fun i => .proj i.succ) j) (consEnv w ρ)) = consEnv (fstNat (fstNat w)) ρ := by
          funext j; cases j using Fin.cases <;> simp [evalOPV1_i_fst, evalOPV1_i]
        simp only [chk, evalOPV1_i, ha]; exact (oracleCheckers_correct lvl).2.2.2 φ ρ _ hφ
      simp only [evalOPV1_i_ite, hchk]
      cases hb : witnessBoolK ρ (fstNat (fstNat w)) φ with
      | true =>
          simp only [↓reduceIte, Nat.one_ne_zero]
          have ha : (fun j => evalOPV1_i (Fin.cases w1 (fun i => .proj i.succ) j) (consEnv w ρ)) =
              consEnv (pairNat (fstNat (fstNat w)) (sndNat w)) ρ := by
            funext j; cases j using Fin.cases with
            | zero => simp [w1, evalOPV1_i_pair, evalOPV1_i_fst, evalOPV1_i_snd, evalOPV1_i]
            | succ _ => rfl
          simp only [evalOPV1_i, ha]; exact hf1 ρ _ (by simp [witnessAllK, hb, hall.2])
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hψ : witnessBoolK ρ (sndNat (fstNat w)) _ = true :=
            hall.1.elim (fun h => by rw [hb] at h; cases h) id
          have ha : (fun j => evalOPV1_i (Fin.cases w2 (fun i => .proj i.succ) j) (consEnv w ρ)) =
              consEnv (pairNat (sndNat (fstNat w)) (sndNat w)) ρ := by
            funext j; cases j using Fin.cases with
            | zero => simp [w2, evalOPV1_i_pair, evalOPV1_i_fst, evalOPV1_i_snd, evalOPV1_i]
            | succ _ => rfl
          simp only [evalOPV1_i, ha]; exact hf2 ρ _ (by simp [witnessAllK, hψ, hall.2])
  | disjR _ ih =>
      rcases ih with ⟨f, hf⟩
      refine ⟨pairOPV1_i (pairOPV1_i (fstOPV1_i f) (fstOPV1_i (sndOPV1_i f)))
        (sndOPV1_i (sndOPV1_i f)), fun ρ w hall => ?_⟩
      have hout := hf ρ w hall
      simp only [witnessAnyK, Bool.or_eq_true] at hout
      simp only [evalOPV1_i_pair, evalOPV1_i_fst, evalOPV1_i_snd, witnessAnyK, witnessBoolK,
        fstNat_pairNat, sndNat_pairNat, Bool.or_eq_true]
      rcases hout with h1 | (h2 | h3)
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr h3
  | @implL _ _ _ φ _ hlo _ _ ih1 ih2 =>
      rcases ih1 with ⟨f1, hf1⟩; rcases ih2 with ⟨f2, hf2⟩
      let dec := OraclePV1Func_i.comp (lowerKbDecider lvl φ) (fun i => .proj i.succ)
      let c1 := sndOPV1_i (.comp f1 (Fin.cases (sndOPV1_i (.proj 0)) (fun i => .proj i.succ)))
      let c2 := OraclePV1Func_i.comp f2 (Fin.cases (pairOPV1_i (fstOPV1_i (.proj 0))
        (sndOPV1_i (.proj 0))) (fun i => .proj i.succ))
      refine ⟨iteOPV1_i dec c2 c1, fun ρ w hall => ?_⟩
      simp only [witnessAllK, witnessBoolK, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true'] at hall
      have hdec : evalOPV1_i dec (consEnv w ρ) = if evalBussFormBool ρ φ then 1 else 0 := by
        simp only [dec, evalOPV1_i, consEnv_succ]; exact (oracleCheckers_correct lvl).2.2.1 φ ρ hlo
      simp only [evalOPV1_i_ite, hdec]
      cases hb : evalBussFormBool ρ φ with
      | true =>
          simp only [↓reduceIte, Nat.one_ne_zero]
          have hψ : witnessBoolK ρ (fstNat w) _ = true :=
            hall.1.elim (fun hf => by rw [hb] at hf; cases hf) id
          have ha : (fun j => evalOPV1_i (lvl := lvl) (Fin.cases (pairOPV1_i (fstOPV1_i (.proj 0))
              (sndOPV1_i (.proj 0))) (fun i => .proj i.succ) j) (consEnv w ρ)) =
              consEnv (pairNat (fstNat w) (sndNat w)) ρ := by
            funext j; cases j using Fin.cases with
            | zero => simp [evalOPV1_i_pair, evalOPV1_i_fst, evalOPV1_i_snd, evalOPV1_i]
            | succ _ => rfl
          simp only [c2, evalOPV1_i, ha]; exact hf2 ρ _ (by simp [witnessAllK, hψ, hall.2])
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have h1 := hf1 ρ (sndNat w) hall.2
          simp only [witnessAnyK, Bool.or_eq_true] at h1
          simp only [c1, evalOPV1_i_snd, evalOPV1_i_comp_snd_shift]
          rcases h1 with hφ | hΔ
          · exact False.elim ((evalBussFormBool_eq_false_iff_not_sat ρ φ).mp hb
              (witnessBoolK_implies_sat ρ _ φ hφ))
          · exact hΔ
  | @implR _ _ _ φ _ hlo _ ih =>
      rcases ih with ⟨f, hf⟩
      let dec := OraclePV1Func_i.comp (lowerKbDecider lvl φ) (fun i => .proj i.succ)
      let wφ := OraclePV1Func_i.comp (lowerKbWitnessFinder lvl φ) (fun i => .proj i.succ)
      let call := OraclePV1Func_i.comp f (Fin.cases (pairOPV1_i wφ (.proj 0)) (fun i => .proj i.succ))
      refine ⟨iteOPV1_i dec call (pairOPV1_i (.zero _) (.zero _)), fun ρ w hall => ?_⟩
      have hdec : evalOPV1_i dec (consEnv w ρ) = if evalBussFormBool ρ φ then 1 else 0 := by
        simp only [dec, evalOPV1_i, consEnv_succ]; exact (oracleCheckers_correct lvl).2.2.1 φ ρ hlo
      simp only [evalOPV1_i_ite, hdec]
      cases hb : evalBussFormBool ρ φ with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, evalOPV1_i_pair, witnessAnyK, witnessBoolK,
            hb, Bool.not_false, Bool.true_or]
      | true =>
          simp only [↓reduceIte, Nat.one_ne_zero]
          have hwφ : witnessBoolK ρ (evalOPV1_i wφ (consEnv w ρ)) φ = true := by
            simp only [wφ, evalOPV1_i, consEnv_succ]
            exact witnessBoolK_lowerKbWitnessFinder lvl φ ρ hlo ((evalBussFormBool_iff_sat ρ φ).mp hb)
          have ha : (fun j => evalOPV1_i (Fin.cases (pairOPV1_i wφ (.proj 0))
              (fun i => .proj i.succ) j) (consEnv w ρ)) =
              consEnv (pairNat (evalOPV1_i wφ (consEnv w ρ)) w) ρ := by
            funext j; cases j using Fin.cases with
            | zero => simp [evalOPV1_i_pair, evalOPV1_i]
            | succ _ => rfl
          have hout := hf ρ (pairNat (evalOPV1_i wφ (consEnv w ρ)) w)
            (by simp only [witnessAllK, fstNat_pairNat, sndNat_pairNat, hwφ, hall, Bool.and_self])
          simp only [call, evalOPV1_i, ha]
          simp only [witnessAnyK, witnessBoolK, Bool.or_eq_true] at hout ⊢
          exact hout.elim (fun hψ => Or.inl (Or.inr hψ)) Or.inr
  | @cut _ _ _ A hA _ _ ih1 ih2 =>
      rcases ih1 with ⟨f1, hf1⟩; rcases ih2 with ⟨f2, hf2⟩
      let chkA := OraclePV1Func_i.comp (witnessCheckOPV1_i lvl A)
        (Fin.cases (fstOPV1_i f1) (fun i => .proj i.succ))
      let call2 := OraclePV1Func_i.comp f2 (Fin.cases (pairOPV1_i (fstOPV1_i f1) (.proj 0))
        (fun i => .proj i.succ))
      refine ⟨iteOPV1_i chkA call2 (sndOPV1_i f1), fun ρ w hall => ?_⟩
      have h1 := hf1 ρ w hall
      simp only [witnessAnyK, Bool.or_eq_true] at h1
      have hchk : evalOPV1_i chkA (consEnv w ρ) =
          if witnessBoolK ρ (fstNat (evalOPV1_i f1 (consEnv w ρ))) A then 1 else 0 := by
        have ha : (fun j => evalOPV1_i (Fin.cases (fstOPV1_i f1) (fun i => .proj i.succ) j)
            (consEnv w ρ)) = consEnv (fstNat (evalOPV1_i f1 (consEnv w ρ))) ρ := by
          funext j; cases j using Fin.cases <;> simp [evalOPV1_i_fst, evalOPV1_i]
        simp only [chkA, evalOPV1_i, ha]; exact (oracleCheckers_correct lvl).2.2.2 A ρ _ hA
      simp only [evalOPV1_i_ite, hchk]
      cases hb : witnessBoolK ρ (fstNat (evalOPV1_i f1 (consEnv w ρ))) A with
      | true =>
          simp only [↓reduceIte, Nat.one_ne_zero]
          have ha : (fun j => evalOPV1_i (Fin.cases (pairOPV1_i (fstOPV1_i f1) (.proj 0))
              (fun i => .proj i.succ) j) (consEnv w ρ)) =
              consEnv (pairNat (fstNat (evalOPV1_i f1 (consEnv w ρ))) w) ρ := by
            funext j; cases j using Fin.cases with
            | zero => simp [evalOPV1_i_pair, evalOPV1_i_fst, evalOPV1_i]
            | succ _ => rfl
          simp only [call2, evalOPV1_i, ha]; exact hf2 ρ _ (by simp [witnessAllK, hb, hall])
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, evalOPV1_i_snd]
          exact h1.elim (fun h => by rw [hb] at h; cases h) id
  | @exBL c _ _ t φ _ _ ih =>
      rcases ih with ⟨f, hf⟩
      let yFn : OraclePV1Func_i lvl (c + 1) := fstOPV1_i (fstOPV1_i (.proj 0))
      let w' : OraclePV1Func_i lvl (c + 1) :=
        pairOPV1_i (.zero _) (pairOPV1_i (sndOPV1_i (fstOPV1_i (.proj 0))) (sndOPV1_i (.proj 0)))
      refine ⟨.comp f (Fin.cases w' (Fin.cases yFn (fun i => .proj i.succ))), fun ρ w hall => ?_⟩
      simp only [witnessAllK, witnessBoolK, Bool.and_eq_true, decide_eq_true_eq] at hall
      have ha : (fun j => evalOPV1_i (Fin.cases w' (Fin.cases yFn (fun i => .proj i.succ)) j)
          (consEnv w ρ)) = consEnv (pairNat 0 (pairNat (sndNat (fstNat w)) (sndNat w)))
            (consEnv (fstNat (fstNat w)) ρ) := by
        funext j; cases j using Fin.cases with
        | zero => simp [w', evalOPV1_i_pair, evalOPV1_i_fst, evalOPV1_i_snd, evalOPV1_i]
        | succ q => cases q using Fin.cases with
          | zero => simp only [Fin.cases_succ, Fin.cases_zero, yFn, evalOPV1_i_fst, evalOPV1_i, consEnv_zero]; rfl
          | succ _ => rfl
      have hout := hf (consEnv (fstNat (fstNat w)) ρ)
        (pairNat 0 (pairNat (sndNat (fstNat w)) (sndNat w))) (by
        simp only [witnessAllK, witnessBoolK, fstNat_pairNat, sndNat_pairNat,
          witnessAllK_map_rename_succ, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨?_, hall.1.2, hall.2⟩
        simpa only [evalTermPure, evalTerm, evalTerm_rename, consEnv_zero, consEnv_succ] using hall.1.1)
      rw [witnessAnyK_map_rename_succ] at hout
      simpa only [evalOPV1_i, ha] using hout
  | @exBR _ _ Δ t φ u _ hΔ _ _ ih1 ih2 =>
      rcases ih1 with ⟨f1, hf1⟩; rcases ih2 with ⟨f2, hf2⟩
      let uFn := OraclePV1Func_i.comp (.ofPV1 lvl u.toFunc) (fun i => .proj i.succ)
      let dSel := selectAnyOPV1_i Δ (fun i => .proj i.succ) (sndOPV1_i f1) (sndOPV1_i f2)
      refine ⟨pairOPV1_i (pairOPV1_i uFn (fstOPV1_i f2)) dSel, fun ρ w hall => ?_⟩
      have h1 := hf1 ρ w hall; have h2 := hf2 ρ w hall
      simp only [witnessAnyK, witnessBoolK, Bool.or_eq_true, decide_eq_true_eq] at h1 h2
      simp only [evalOPV1_i_pair, witnessAnyK, witnessBoolK, fstNat_pairNat, sndNat_pairNat,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, uFn, evalOPV1_i, evalOPV1_i_ofPV1,
        consEnv_succ, evalPV1Pure_termToFunc]
      rcases h1 with hle | hΔ1
      · rcases h2 with hφ | hΔ2
        · left; refine ⟨hle, ?_⟩
          rw [witnessBoolK_subst] at hφ
          have hce : (fun i => evalTermPure ρ (substOne u i)) = consEnv (evalTermPure ρ u) ρ := by
            funext i; cases i using Fin.cases <;> rfl
          rw [hce] at hφ
          simpa only [evalOPV1_i_fst] using hφ
        · exact Or.inr (witnessAnyK_selectAnyOPV1_i_shift hΔ (sndOPV1_i f1) (sndOPV1_i f2)
            ρ w (Or.inr (by simpa only [evalOPV1_i_snd] using hΔ2)))
      · exact Or.inr (witnessAnyK_selectAnyOPV1_i_shift hΔ (sndOPV1_i f1) (sndOPV1_i f2)
          ρ w (Or.inl (by simpa only [evalOPV1_i_snd] using hΔ1)))
  | @allBL _ _ Δ t φ u h2 hp hΔ _ _ ih1 ih2 =>
      rcases ih1 with ⟨f1, hf1⟩; rcases ih2 with ⟨f2, hf2⟩
      have hp' : IsPiKb lvl φ = true := by simpa only [Nat.add_sub_cancel] using hp
      let uFn := OraclePV1Func_i.comp (.ofPV1 lvl u.toFunc) (fun i => .proj i.succ)
      let wφ := OraclePV1Func_i.comp (piKbWitnessFinder lvl φ) (Fin.cases uFn (fun i => .proj i.succ))
      let c1 := sndOPV1_i (.comp f1 (Fin.cases (sndOPV1_i (.proj 0)) (fun i => .proj i.succ)))
      let c2 := OraclePV1Func_i.comp f2 (Fin.cases (pairOPV1_i wφ (sndOPV1_i (.proj 0)))
        (fun i => .proj i.succ))
      let chkLe := OraclePV1Func_i.comp .leB (vec2 uFn
        (.comp (.ofPV1 lvl t.toFunc) (fun i => .proj i.succ)))
      refine ⟨iteOPV1_i chkLe c2 c1, fun ρ w hall => ?_⟩
      simp only [witnessAllK, witnessBoolK, Bool.and_eq_true] at hall
      have hle_ev : evalOPV1_i chkLe (consEnv w ρ) =
          if evalTermPure ρ u ≤ evalTermPure ρ t then 1 else 0 := by
        simp only [chkLe, uFn, evalOPV1_i, evalOPV1_i_ofPV1, vec2_zero, vec2_one, consEnv_succ,
          evalPV1Pure_termToFunc]
      simp only [evalOPV1_i_ite, hle_ev]
      by_cases hle : evalTermPure ρ u ≤ evalTermPure ρ t
      · simp only [hle, ↓reduceIte, Nat.one_ne_zero]
        have hsat_u : Sat (consEnv (evalTermPure ρ u) ρ) φ :=
          ((evalBussFormBool_iff_sat ρ (.allB t φ)).mp hall.1) (evalTermPure ρ u) hle
        have hwφ_ev : evalOPV1_i wφ (consEnv w ρ) =
            evalOPV1_i (piKbWitnessFinder lvl φ) (consEnv (evalTermPure ρ u) ρ) := by
          simp only [wφ, evalOPV1_i]; congr 1; funext j; cases j using Fin.cases with
          | zero => simp [uFn, evalOPV1_i, evalOPV1_i_ofPV1, evalPV1Pure_termToFunc]
          | succ _ => rfl
        have hwφ_ok : witnessBoolK ρ (evalOPV1_i wφ (consEnv w ρ)) (φ.subst (substOne u)) = true := by
          rw [hwφ_ev, witnessBoolK_subst]
          have hce : (fun i => evalTermPure ρ (substOne u i)) = consEnv (evalTermPure ρ u) ρ := by
            funext i; cases i using Fin.cases <;> rfl
          rw [hce]; exact witnessBoolK_piKbWitnessFinder lvl φ _ hp' hsat_u
        have ha : (fun j => evalOPV1_i (Fin.cases (pairOPV1_i wφ (sndOPV1_i (.proj 0)))
            (fun i => .proj i.succ) j) (consEnv w ρ)) =
            consEnv (pairNat (evalOPV1_i wφ (consEnv w ρ)) (sndNat w)) ρ := by
          funext j; cases j using Fin.cases with
          | zero => simp [evalOPV1_i_pair, evalOPV1_i_snd, evalOPV1_i]
          | succ _ => rfl
        simp only [c2, evalOPV1_i, ha]; exact hf2 ρ _ (by simp [witnessAllK, hwφ_ok, hall.2])
      · simp only [hle, ↓reduceIte]
        have h1 := hf1 ρ (sndNat w) hall.2
        simp only [witnessAnyK, witnessBoolK, Bool.or_eq_true, decide_eq_true_eq] at h1
        simp only [c1, evalOPV1_i_snd, evalOPV1_i_comp_snd_shift]
        exact h1.elim (fun h => False.elim (hle h)) id
  | @allBR _ _ Δ t φ h2 hp hΔ _ ih =>
      rcases ih with ⟨f, hf⟩
      cases lvl with
      | zero => omega
      | succ j =>
          have hp' : IsPiKb (j + 1) φ = true := by simpa only [Nat.add_sub_cancel] using hp
          have hallP : IsPiKb (j + 1) (.allB t φ) = true := by rw [isPiKb_allB_succ_eq]; exact hp'
          let dec := OraclePV1Func_i.comp (piKbDecider (j + 1) (.allB t φ)) (fun i => .proj i.succ)
          let counterexPred : OraclePV1Func_i j (_ + 2) :=
            notBoolOPV1_i (.comp (sigmaKbDecider j (dualNegK φ))
              (Fin.cases (.proj 0) (fun i => .proj i.succ.succ)))
          -- Wait: `dualNegK φ ∈ Σ_{j+1}ᵇ` is checked by `witnessCheckOPV1_i j (dualNegK φ)`,
          -- so `sigmaKbDecider (j + 1) (dualNegK φ)` is level `j + 1`! To search for a counterexample
          -- `y ≤ t` in `OraclePV1Func_i (j + 1)`, search for `pairNat y v ≤ polyBound` such that
          -- `y ≤ t ∧ witnessCheckOPV1_i j (dualNegK φ) (v, y, ρ)`!!
          let exCounter : BussForm _ := .exB t (dualNegK φ)
          have hex_s : IsSigmaKb (j + 1) exCounter = true := by
            rw [isSigmaKb_exB_succ_eq]; exact isSigmaKb_dualNegK j φ hp'
          let yvFn := OraclePV1Func_i.comp
            (binSearchMax_i (.ofPV1 (j + 1) (polyBoundFunc _ (witBoundPoly2 exCounter)))
              (witnessCheckOPV1_i j exCounter))
            (fun i => .proj i.succ)
          let yFn := fstOPV1_i yvFn
          let call := sndOPV1_i (.comp f (Fin.cases (pairOPV1_i (.zero _) (.proj 0))
            (Fin.cases yFn (fun i => .proj i.succ))))
          refine ⟨iteOPV1_i dec (pairOPV1_i (.zero _) (.zero _)) (pairOPV1_i (.zero _) call),
            fun ρ w hall => ?_⟩
          have hdec : evalOPV1_i dec (consEnv w ρ) = if evalBussFormBool ρ (.allB t φ) then 1 else 0 := by
            simp only [dec, evalOPV1_i, consEnv_succ]
            exact (oracleCheckers_correct (j + 1)).2.1 (.allB t φ) ρ hallP
          simp only [evalOPV1_i_ite, hdec]
          cases hb : evalBussFormBool ρ (.allB t φ) with
          | true =>
              simp only [↓reduceIte, Nat.one_ne_zero, evalOPV1_i_pair, witnessAnyK, witnessBoolK,
                hb, Bool.true_or]
          | false =>
              simp only [↓reduceIte, evalOPV1_i_pair, witnessAnyK, sndNat_pairNat, Bool.or_eq_true]
              right
              have hnot : ¬ Sat ρ (.allB t φ) := (evalBussFormBool_eq_false_iff_not_sat ρ _).mp hb
              have hsat_ex : Sat ρ exCounter := (sat_dualNegK_iff ρ (.allB t φ)).mpr hnot
              obtain ⟨w0, hw0_lt, hw0_ok⟩ := sat_implies_bounded_witnessBoolK exCounter ρ hsat_ex
              have hex_bs : ∃ p ≤ evalOPV1_i (.ofPV1 (j + 1) (polyBoundFunc _ (witBoundPoly2 exCounter))) ρ,
                  evalOPV1_i (witnessCheckOPV1_i j exCounter) (consEnv p ρ) ≠ 0 := by
                refine ⟨w0, Nat.le_trans (Nat.le_of_lt hw0_lt) ?_, ?_⟩
                · simp only [evalOPV1_i_ofPV1]
                  exact two_pow_le_evalPV1_polyBoundFunc defaultOracleFamily _ _ ρ
                · rw [(oracleCheckers_correct j).2.2.2 exCounter ρ w0 hex_s, hw0_ok]
                  exact Nat.one_ne_zero
              have hmax := (evalOPV1_i_binSearchMax_i _ _ ρ hex_bs).2.1
              rw [(oracleCheckers_correct j).2.2.2 exCounter ρ _ hex_s] at hmax
              have hyv_ok : witnessBoolK ρ (evalOPV1_i yvFn (consEnv w ρ)) exCounter = true := by
                have hyveq : evalOPV1_i yvFn (consEnv w ρ) =
                    evalOPV1_i (binSearchMax_i (.ofPV1 (j + 1) (polyBoundFunc _ (witBoundPoly2 exCounter)))
                      (witnessCheckOPV1_i j exCounter)) ρ := by
                  simp only [yvFn, evalOPV1_i, consEnv_succ]
                rw [hyveq]
                cases hbv : witnessBoolK ρ _ exCounter with
                | true => rfl
                | false => rw [hbv] at hmax; exact False.elim (hmax rfl)
              simp only [exCounter, witnessBoolK, Bool.and_eq_true, decide_eq_true_eq] at hyv_ok
              set y0 := fstNat (evalOPV1_i yvFn (consEnv w ρ))
              have hny0 : ¬ Sat (consEnv y0 ρ) φ :=
                (sat_dualNegK_iff (consEnv y0 ρ) φ).mp (witnessBoolK_implies_sat _ _ _ hyv_ok.2)
              have ha : (fun q => evalOPV1_i (Fin.cases (pairOPV1_i (.zero _) (.proj 0))
                  (Fin.cases yFn (fun i => .proj i.succ)) q) (consEnv w ρ)) =
                  consEnv (pairNat 0 w) (consEnv y0 ρ) := by
                funext q; cases q using Fin.cases with
                | zero => simp [evalOPV1_i_pair, evalOPV1_i]
                | succ r => cases r using Fin.cases with
                  | zero => simp only [Fin.cases_succ, Fin.cases_zero, yFn, evalOPV1_i_fst, y0]; rfl
                  | succ _ => rfl
              have hout := hf (consEnv y0 ρ) (pairNat 0 w) (by
                simp only [witnessAllK, witnessBoolK, fstNat_pairNat, sndNat_pairNat,
                  witnessAllK_map_rename_succ, Bool.and_eq_true, decide_eq_true_eq]
                refine ⟨?_, hall⟩
                simpa only [evalTermPure, evalTerm, evalTerm_rename, consEnv_zero,
                  consEnv_succ] using hyv_ok.1)
              simp only [witnessAnyK, witnessAnyK_map_rename_succ, Bool.or_eq_true] at hout
              simp only [Bool.false_eq_true, ↓reduceIte, evalOPV1_i_pair, sndNat_pairNat,
                call, evalOPV1_i_snd, evalOPV1_i, ha]
              exact hout.elim (fun hφ => False.elim (hny0 (witnessBoolK_implies_sat _ _ φ hφ))) id
  | @exSharpL c _ _ t φ _ ih =>
      rcases ih with ⟨f, hf⟩
      let yFn : OraclePV1Func_i lvl (c + 1) := fstOPV1_i (fstOPV1_i (.proj 0))
      let w' : OraclePV1Func_i lvl (c + 1) :=
        pairOPV1_i (.zero _) (pairOPV1_i (sndOPV1_i (fstOPV1_i (.proj 0))) (sndOPV1_i (.proj 0)))
      refine ⟨.comp f (Fin.cases w' (Fin.cases yFn (fun i => .proj i.succ))), fun ρ w hall => ?_⟩
      simp only [witnessAllK, witnessBoolK, Bool.and_eq_true, decide_eq_true_eq] at hall
      have ha : (fun j => evalOPV1_i (Fin.cases w' (Fin.cases yFn (fun i => .proj i.succ)) j)
          (consEnv w ρ)) = consEnv (pairNat 0 (pairNat (sndNat (fstNat w)) (sndNat w)))
            (consEnv (fstNat (fstNat w)) ρ) := by
        funext j; cases j using Fin.cases with
        | zero => simp [w', evalOPV1_i_pair, evalOPV1_i_fst, evalOPV1_i_snd, evalOPV1_i]
        | succ q => cases q using Fin.cases with
          | zero => simp only [Fin.cases_succ, Fin.cases_zero, yFn, evalOPV1_i_fst, evalOPV1_i, consEnv_zero]; rfl
          | succ _ => rfl
      have hout := hf (consEnv (fstNat (fstNat w)) ρ)
        (pairNat 0 (pairNat (sndNat (fstNat w)) (sndNat w))) (by
        simp only [witnessAllK, witnessBoolK, fstNat_pairNat, sndNat_pairNat,
          witnessAllK_map_rename_succ, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨?_, hall.1.2, hall.2⟩
        change fstNat (fstNat w) ≤ evalTermPure (consEnv (fstNat (fstNat w)) ρ) (bitLenTerm (t.rename Fin.succ))
        rw [evalTermPure_bitLenTerm]
        simpa only [evalTermPure, evalTerm_rename, consEnv_succ] using hall.1.1)
      rw [witnessAnyK_map_rename_succ] at hout
      simpa only [evalOPV1_i, ha] using hout
  | @exSharpR _ _ Δ t φ u hΔ _ _ ih1 ih2 =>
      rcases ih1 with ⟨f1, hf1⟩; rcases ih2 with ⟨f2, hf2⟩
      let uFn := OraclePV1Func_i.comp (.ofPV1 lvl u.toFunc) (fun i => .proj i.succ)
      let dSel := selectAnyOPV1_i Δ (fun i => .proj i.succ) (sndOPV1_i f1) (sndOPV1_i f2)
      refine ⟨pairOPV1_i (pairOPV1_i uFn (fstOPV1_i f2)) dSel, fun ρ w hall => ?_⟩
      have h1 := hf1 ρ w hall; have h2 := hf2 ρ w hall
      simp only [witnessAnyK, witnessBoolK, Bool.or_eq_true, decide_eq_true_eq,
        evalTermPure_bitLenTerm] at h1 h2
      simp only [evalOPV1_i_pair, witnessAnyK, witnessBoolK, fstNat_pairNat, sndNat_pairNat,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, uFn, evalOPV1_i, evalOPV1_i_ofPV1,
        consEnv_succ, evalPV1Pure_termToFunc]
      rcases h1 with hle | hΔ1
      · rcases h2 with hφ | hΔ2
        · left; refine ⟨hle, ?_⟩
          rw [witnessBoolK_subst] at hφ
          have hce : (fun i => evalTermPure ρ (substOne u i)) = consEnv (evalTermPure ρ u) ρ := by
            funext i; cases i using Fin.cases <;> rfl
          rw [hce] at hφ
          simpa only [evalOPV1_i_fst] using hφ
        · exact Or.inr (witnessAnyK_selectAnyOPV1_i_shift hΔ (sndOPV1_i f1) (sndOPV1_i f2)
            ρ w (Or.inr (by simpa only [evalOPV1_i_snd] using hΔ2)))
      · exact Or.inr (witnessAnyK_selectAnyOPV1_i_shift hΔ (sndOPV1_i f1) (sndOPV1_i f2)
          ρ w (Or.inl (by simpa only [evalOPV1_i_snd] using hΔ1)))
  | @allSharpL _ _ Δ t φ u hΔ _ _ ih1 ih2 =>
      rcases ih1 with ⟨f1, hf1⟩; rcases ih2 with ⟨f2, hf2⟩
      let uFn := OraclePV1Func_i.comp (.ofPV1 lvl u.toFunc) (fun i => .proj i.succ)
      let tLen := OraclePV1Func_i.comp (.ofPV1 lvl bitLenFunc)
        (fun _ => .comp (.ofPV1 lvl t.toFunc) (fun i => .proj i.succ))
      let chkLe := OraclePV1Func_i.comp .leB (vec2 uFn tLen)
      let wEntry := OraclePV1Func_i.comp (.ofPV1 lvl seqGetPV1Func) (vec2 (fstOPV1_i (.proj 0)) uFn)
      let c1 := sndOPV1_i (.comp f1 (Fin.cases (sndOPV1_i (.proj 0)) (fun i => .proj i.succ)))
      let c2 := OraclePV1Func_i.comp f2 (Fin.cases (pairOPV1_i wEntry (sndOPV1_i (.proj 0)))
        (fun i => .proj i.succ))
      refine ⟨iteOPV1_i chkLe c2 c1, fun ρ w hall => ?_⟩
      simp only [witnessAllK, witnessBoolK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hall
      have hle_ev : evalOPV1_i chkLe (consEnv w ρ) =
          if evalTermPure ρ u ≤ bitLen (evalTermPure ρ t) then 1 else 0 := by
        simp only [chkLe, uFn, tLen, evalOPV1_i, evalOPV1_i_ofPV1, evalPV1Pure_bitLenFunc,
          vec2_zero, vec2_one, consEnv_succ, evalPV1Pure_termToFunc]
      simp only [evalOPV1_i_ite, hle_ev]
      by_cases hle : evalTermPure ρ u ≤ bitLen (evalTermPure ρ t)
      · simp only [hle, ↓reduceIte, Nat.one_ne_zero]
        have hw_ok : witnessBoolK ρ (seqGetNat (fstNat w) (evalTermPure ρ u)) (φ.subst (substOne u)) = true := by
          rw [witnessBoolK_subst]
          have hce : (fun i => evalTermPure ρ (substOne u i)) = consEnv (evalTermPure ρ u) ρ := by
            funext i; cases i using Fin.cases <;> rfl
          rw [hce]; exact hall.1 (evalTermPure ρ u) (by omega)
        have ha : (fun j => evalOPV1_i (Fin.cases (pairOPV1_i wEntry (sndOPV1_i (.proj 0)))
            (fun i => .proj i.succ) j) (consEnv w ρ)) =
            consEnv (pairNat (seqGetNat (fstNat w) (evalTermPure ρ u)) (sndNat w)) ρ := by
          funext j; cases j using Fin.cases with
          | zero =>
              simp only [Fin.cases_zero, evalOPV1_i_pair, evalOPV1_i_snd, wEntry, uFn, evalOPV1_i,
                evalOPV1_i_ofPV1, evalPV1Pure_seqGetPV1Func, evalOPV1_i_fst, vec2_zero, vec2_one,
                consEnv_zero, consEnv_succ, evalPV1Pure_termToFunc]
          | succ _ => rfl
        simp only [c2, evalOPV1_i, ha]; exact hf2 ρ _ (by simp [witnessAllK, hw_ok, hall.2])
      · simp only [hle, ↓reduceIte]
        have h1 := hf1 ρ (sndNat w) hall.2
        simp only [witnessAnyK, witnessBoolK, Bool.or_eq_true, decide_eq_true_eq,
          evalTermPure_bitLenTerm] at h1
        simp only [c1, evalOPV1_i_snd, evalOPV1_i_comp_snd_shift]
        exact h1.elim (fun h => False.elim (hle h)) id
  | @allSharpR c _ Δ t φ hφ hΔ _ ih =>
      rcases ih with ⟨f, hf⟩
      let callY : OraclePV1Func_i lvl (c + 2) :=
        .comp f (Fin.cases (pairOPV1_i (.zero (c + 2)) (.proj 1))
          (Fin.cases (.proj 0) (fun i => .proj i.succ.succ)))
      let chkΔY : OraclePV1Func_i lvl (c + 2) :=
        .comp (witnessAnyCheckOPV1_i lvl Δ) (Fin.cases (sndOPV1_i callY) (fun i => .proj i.succ.succ))
      let badY : OraclePV1Func_i lvl (c + 1) :=
        exSharpFindOPV1_i (t.rename Fin.succ) chkΔY
      let callBadΔ : OraclePV1Func_i lvl (c + 1) :=
        sndOPV1_i (.comp callY (Fin.cases badY (fun i => .proj i)))
      let envP := (lenPoly t.toFunc).max PolyBound.id
      let inner := (witBoundPoly2 φ).comp envP
      let wm : OraclePV1Func_i lvl (c + 1) :=
        .comp (.ofPV1 lvl (polyBoundFunc c inner)) (fun i => .proj i.succ)
      let lenFn : OraclePV1Func_i lvl (c + 1) :=
        .comp (.ofPV1 lvl t.toFunc) (fun i => .proj i.succ)
      let entryTrim : OraclePV1Func_i lvl (c + 2) :=
        .comp (.ofPV1 lvl (trimWitnessFunc2 φ))
          (Fin.cases (fstOPV1_i callY) (Fin.cases (.proj 0) (fun i => .proj i.succ.succ)))
      let seqWit : OraclePV1Func_i lvl (c + 1) := buildSeqOPV1_i lenFn wm entryTrim
      refine ⟨pairOPV1_i seqWit callBadΔ, fun ρ w hall => ?_⟩
      have hcallY : ∀ y : Nat, evalOPV1_i callY (consEnv y (consEnv w ρ)) =
          evalOPV1_i f (consEnv (pairNat 0 w) (consEnv y ρ)) := by
        intro y; simp only [callY, evalOPV1_i]; congr 1; funext j; cases j using Fin.cases with
        | zero => simp [evalOPV1_i_pair, evalOPV1_i]
        | succ q => cases q using Fin.cases <;> rfl
      have hchkΔ : ∀ y : Nat, evalOPV1_i chkΔY (consEnv y (consEnv w ρ)) =
          if witnessAnyK ρ (sndNat (evalOPV1_i f (consEnv (pairNat 0 w) (consEnv y ρ)))) Δ
          then 1 else 0 := by
        intro y
        have ha : (fun j => evalOPV1_i (Fin.cases (sndOPV1_i callY) (fun i => .proj i.succ.succ) j)
            (consEnv y (consEnv w ρ))) =
            consEnv (sndNat (evalOPV1_i f (consEnv (pairNat 0 w) (consEnv y ρ)))) ρ := by
          funext j; cases j using Fin.cases with
          | zero => simp [evalOPV1_i_snd, hcallY]
          | succ _ => rfl
        simp only [chkΔY, evalOPV1_i, ha]
        exact evalOPV1_i_witnessAnyCheckOPV1_i lvl hΔ ρ _
      have hallY : ∀ y ≤ bitLen (evalTermPure ρ t),
          witnessBoolK (consEnv y ρ) (fstNat (evalOPV1_i f (consEnv (pairNat 0 w) (consEnv y ρ)))) φ = true ∨
          witnessAnyK ρ (sndNat (evalOPV1_i f (consEnv (pairNat 0 w) (consEnv y ρ)))) Δ = true := by
        intro y hy
        have hout := hf (consEnv y ρ) (pairNat 0 w) (by
          simp only [witnessAllK, witnessBoolK, fstNat_pairNat, sndNat_pairNat,
            witnessAllK_map_rename_succ, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨?_, hall⟩
          change y ≤ evalTermPure (consEnv y ρ) (bitLenTerm (t.rename Fin.succ))
          rw [evalTermPure_bitLenTerm]
          simpa only [evalTermPure, evalTerm_rename, consEnv_succ] using hy)
        simpa only [witnessAnyK, witnessAnyK_map_rename_succ, Bool.or_eq_true] using hout
      simp only [evalOPV1_i_pair, witnessAnyK, fstNat_pairNat, sndNat_pairNat, Bool.or_eq_true]
      by_cases hexΔ : ∃ y ≤ bitLen (evalTermPure ρ t),
          witnessAnyK ρ (sndNat (evalOPV1_i f (consEnv (pairNat 0 w) (consEnv y ρ)))) Δ = true
      · right
        have hex' : ∃ y ≤ bitLen (evalTermPure (consEnv w ρ) (t.rename Fin.succ)),
            evalOPV1_i chkΔY (consEnv y (consEnv w ρ)) ≠ 0 := by
          rcases hexΔ with ⟨y, hy, hok⟩
          refine ⟨y, ?_, by rw [hchkΔ y, hok]; exact Nat.one_ne_zero⟩
          simpa only [evalTermPure, evalTerm_rename, consEnv_succ] using hy
        have hfind := (evalOPV1_i_exSharpFindOPV1_i (t.rename Fin.succ) chkΔY (consEnv w ρ) hex').2
        set y0 := evalOPV1_i badY (consEnv w ρ)
        rw [hchkΔ y0] at hfind
        have hbad : evalOPV1_i callBadΔ (consEnv w ρ) =
            sndNat (evalOPV1_i f (consEnv (pairNat 0 w) (consEnv y0 ρ))) := by
          simp only [callBadΔ, evalOPV1_i_snd, evalOPV1_i]
          have ha : (fun i => evalOPV1_i (Fin.cases badY (fun j => .proj j) i) (consEnv w ρ)) =
              consEnv y0 (consEnv w ρ) := by funext i; cases i using Fin.cases <;> rfl
          rw [ha, hcallY]
        rw [hbad]
        cases hb : witnessAnyK ρ (sndNat (evalOPV1_i f (consEnv (pairNat 0 w) (consEnv y0 ρ)))) Δ with
        | true => rfl
        | false => rw [hb] at hfind; exact False.elim (hfind rfl)
      · left
        have hfit : ∀ y ≤ bitLen (evalOPV1_i lenFn (consEnv w ρ)),
            bitLen (evalOPV1_i entryTrim (consEnv y (consEnv w ρ))) ≤
              bitLen (evalOPV1_i wm (consEnv w ρ)) := by
          intro y hy
          have hy' : y ≤ bitLen (evalTermPure ρ t) := by
            simpa only [lenFn, evalOPV1_i, evalOPV1_i_ofPV1, consEnv_succ,
              evalPV1Pure_termToFunc] using hy
          have hent : evalOPV1_i entryTrim (consEnv y (consEnv w ρ)) =
              evalPV1Pure (trimWitnessFunc2 φ)
                (consEnv (fstNat (evalOPV1_i f (consEnv (pairNat 0 w) (consEnv y ρ)))) (consEnv y ρ)) := by
            simp only [entryTrim, evalOPV1_i, evalOPV1_i_ofPV1]; congr 1; funext i
            cases i using Fin.cases with
            | zero => simp [evalOPV1_i_fst, hcallY]
            | succ q => cases q using Fin.cases <;> rfl
          rw [hent]
          have hmb : maxBitLen (consEnv y ρ) ≤ envP.eval (maxBitLen ρ) := by
            rw [maxBitLen_consEnv]
            exact Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_trans (bitLen_le_self y) hy')
                (Nat.le_trans (by rw [← evalPV1Pure_termToFunc]; exact pv1_poly_bitLen _ ρ)
                  (PolyBound.le_eval_max_left _ _ _)),
              Nat.le_trans (by rw [PolyBound.eval_id]; exact Nat.le_succ _)
                (PolyBound.le_eval_max_right _ _ _)⟩
          simp only [wm, evalOPV1_i, evalOPV1_i_ofPV1, consEnv_succ]
          exact bitLen_mono (le_evalPV1_polyBoundFunc_of_bitLen defaultOracleFamily inner
            (Nat.le_trans (trimWitnessFunc2_spec_K φ (consEnv y ρ) _).1
              (Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_comp _ _ _))))
        have hbs := evalOPV1_i_buildSeqOPV1_i lenFn wm entryTrim (consEnv w ρ) hfit
        simp only [witnessBoolK, List.all_eq_true, List.mem_range]
        intro y hy
        have hy' : y ≤ bitLen (evalOPV1_i lenFn (consEnv w ρ)) := by
          have hlt : evalOPV1_i lenFn (consEnv w ρ) = evalTermPure ρ t := by
            simp only [lenFn, evalOPV1_i, evalOPV1_i_ofPV1, consEnv_succ, evalPV1Pure_termToFunc]
          rw [hlt]; omega
        rw [hbs y hy']
        have hent : evalOPV1_i entryTrim (consEnv y (consEnv w ρ)) =
            evalPV1Pure (trimWitnessFunc2 φ)
              (consEnv (fstNat (evalOPV1_i f (consEnv (pairNat 0 w) (consEnv y ρ)))) (consEnv y ρ)) := by
          simp only [entryTrim, evalOPV1_i, evalOPV1_i_ofPV1]; congr 1; funext i
          cases i using Fin.cases with
          | zero => simp [evalOPV1_i_fst, hcallY]
          | succ q => cases q using Fin.cases <;> rfl
        rw [hent]
        have hφy : witnessBoolK (consEnv y ρ)
            (fstNat (evalOPV1_i f (consEnv (pairNat 0 w) (consEnv y ρ)))) φ = true :=
          (hallY y (by omega)).elim id (fun hΔy => False.elim (hexΔ ⟨y, by omega, hΔy⟩))
        exact (trimWitnessFunc2_spec_K φ (consEnv y ρ) _).2 hφy
  | @pind _ _ Δ φ t _ _ hΔ _ _ ih1 ih2 =>
      rcases ih1 with ⟨fB, hfB⟩; rcases ih2 with ⟨fS, hfS⟩
      let loop := pindLoopOPV1_i φ Δ fB fS
      refine ⟨.comp loop (Fin.cases (.comp (.ofPV1 lvl t.toFunc) (fun i => .proj i.succ))
        (fun i => .proj i)), fun ρ w hall => ?_⟩
      have harg : (fun j => evalOPV1_i (Fin.cases (.comp (.ofPV1 lvl t.toFunc) (fun i => .proj i.succ))
          (fun i => .proj i) j) (consEnv w ρ)) = consEnv (evalTermPure ρ t) (consEnv w ρ) := by
        funext j; cases j using Fin.cases with
        | zero => simp [evalOPV1_i, evalOPV1_i_ofPV1, evalPV1Pure_termToFunc]
        | succ _ => rfl
      have hstep_ok : ∀ (c wH : Nat), witnessBoolK (consEnv (c / 2) ρ) wH φ = true →
          witnessAnyK (consEnv c ρ) (evalOPV1_i fS (consEnv (pairNat wH w) (consEnv c ρ)))
            (φ :: Δ.map (·.rename Fin.succ)) = true := by
        intro c wH hwH
        apply hfS (consEnv c ρ) (pairNat wH w)
        simp only [witnessAllK, fstNat_pairNat, sndNat_pairNat, witnessAllK_map_rename_succ,
          Bool.and_eq_true]
        refine ⟨?_, hall⟩
        rw [witnessBoolK_subst]
        have hce : (fun i => evalTermPure (consEnv c ρ) (substZeroInPlace (halfTerm (.var 0)) i)) =
            consEnv (c / 2) ρ := by
          funext i; cases i using Fin.cases with
          | zero => simp [substZeroInPlace, evalTermPure_halfTerm_pub, evalTermPure, evalTerm]
          | succ _ => rfl
        rwa [hce]
      have hres := witnessAnyK_pindLoopOPV1_i φ Δ hΔ fB fS ρ w (hfB ρ w hall) hstep_ok (evalTermPure ρ t)
      simp only [evalOPV1_i, harg, witnessAnyK, Bool.or_eq_true]
      rcases hres with hφt | hΔt
      · left; rw [witnessBoolK_subst]
        have hce : (fun i => evalTermPure ρ (substOne t i)) = consEnv (evalTermPure ρ t) ρ := by
          funext i; cases i using Fin.cases <;> rfl
        rwa [hce]
      · exact Or.inr hΔt
  | ind _ _ hm => cases hm

/-- **Theorem 2 (`si2_sigma_i_b_witnessing_fp_sigmaP` — Buss 1986 Main Witnessing Theorem for ALL
`i ≥ 1`):** Every `Sⁱ₂`-provable `Σᵢᵇ` formula `∃ y ≤ t(x), φ(x, y)` is constructively witnessed
by an `FP^{Σᵖ_{i-1}}` function `f : OraclePV1Func_i (i - 1) ctx`. -/
theorem si2_sigma_i_b_witnessing_fp_sigmaP {i ctx : Nat} (hi : 1 ≤ i)
    {t : PV1Term false ctx} {φ : BussForm (ctx + 1)}
    (π : Si2Proof i [] [.exB t φ]) :
    ∃ f : OraclePV1Func_i (i - 1) ctx,
      ∀ ρ : Fin ctx → Nat,
        evalOPV1_i f ρ ≤ evalTermPure ρ t ∧ Sat (consEnv (evalOPV1_i f ρ) ρ) φ := by
  cases i with
  | zero => omega
  | succ lvl =>
      rcases si2_sequent_witnessing_opv1 lvl π with ⟨g, hg⟩
      refine ⟨fstOPV1_i (fstOPV1_i (.comp g (Fin.cases (.zero ctx) (fun i => .proj i)))), fun ρ => ?_⟩
      have hout := hg ρ 0 rfl
      simp only [witnessAnyK, Bool.or_false, witnessBoolK, Bool.and_eq_true, decide_eq_true_eq] at hout
      simp only [evalOPV1_i_fst, evalOPV1_i_comp_zero_shift]
      exact ⟨hout.1, witnessBoolK_implies_sat _ _ φ hout.2⟩

/-- Level-`1` specialization of Theorem 2: every unary `S¹₂`-provable `Σ₁ᵇ` formula `∃ y ≤ t(x), φ(x, y)`
is witnessed by a physical clocked `BinaryMachine` polynomial-time function (`BMPolyTimeFn`, `FP`). -/
theorem si2_one_witnessing_bm_fp {t : PV1Term false 1} {φ : BussForm 2}
    (π : Si2Proof 1 [] [.exB t φ]) :
    ∃ f : FPSigmaPFunc 0,
      BMPolyTimeFn (fun w =>
        WindowCollapseAndMetaComplexity.natToBits (evalOPV1_i f (fun _ => bitsToNat w))) ∧
      ∀ x : Nat,
        evalOPV1_i f (fun _ => x) ≤ evalTermPure (fun _ => x) t ∧
        Sat (consEnv (evalOPV1_i f (fun _ => x)) (fun _ => x)) φ := by
  rcases si2_sigma_i_b_witnessing_fp_sigmaP (Nat.le_refl 1) π with ⟨f, hf⟩
  exact ⟨f, oracleZero_to_bmPolyTimeFn f, fun x => hf (fun _ => x)⟩

/-- Level-`2` specialization of Theorem 2: every `S²₂`-provable `Σ₂ᵇ` formula `∃ y ≤ t(x), φ(x, y)`
is witnessed by an `FP^{NP}` function `OraclePV1Func_i 1 ctx`. -/
theorem si2_two_witnessing_fp_np {ctx : Nat} {t : PV1Term false ctx} {φ : BussForm (ctx + 1)}
    (π : Si2Proof 2 [] [.exB t φ]) :
    ∃ f : OraclePV1Func_i 1 ctx,
      ∀ ρ : Fin ctx → Nat,
        evalOPV1_i f ρ ≤ evalTermPure ρ t ∧ Sat (consEnv (evalOPV1_i f ρ) ρ) φ :=
  si2_sigma_i_b_witnessing_fp_sigmaP (by omega) π

end PNP.BoundedArithHierarchyWitnessing

