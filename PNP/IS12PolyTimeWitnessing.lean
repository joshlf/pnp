/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.IntuitionisticS12Core

/-!
# Polynomial-Time Realizability and Witnessing for Intuitionistic `IS¹₂`

This module mechanizes the constructive core of Samuel R. Buss's analysis of intuitionistic
bounded arithmetic (Buss, *Ann. Pure Appl. Logic* 30(1):73–101, 1986,
`doi:10.1016/0168-0072(86)90049-1`; compare the feasible functional interpretations of Cook and
Urquhart, *Ann. Pure Appl. Logic* 63(2):103–200, 1993, `doi:10.1016/0168-0072(93)90044-E`):
derivations in intuitionistic `IS¹₂` are **realized by explicit Cobham `PV₁` functions**, so
that their existential and disjunctive content is polynomial-time computable.

## Contents

1. **Section 1 — The realizability relation `Rz ρ w φ`.** Realizers are natural numbers.
   Existentials and conjunctions are realized by pairs, sharply bounded universals by
   fixed-width sequences (`seqGetNat`), and disjunctions by Buss's untagged witnesses when both
   disjuncts are `Σ₁ᵇ` (and by tagged pairs otherwise). Negations and bounded universals carry no
   content (they are realized exactly when true), and `φ → ψ` is realized by a realizer of `ψ`
   valid whenever `φ` is true. The section proves invariance under renaming and substitution,
   soundness (`rz_implies_sat`), classical completeness (`sat_implies_exists_rz`), agreement
   with Buss's witnessing predicate on `Σ₁ᵇ` formulas (`rz_iff_wb`), and truth-equivalence on
   content-free formulas (`rz_cf_iff`).
2. **Section 2 — Feasible realizability of `IS12Feas`.** The main theorem
   `is12_feasible_realizability` extracts, from every derivation in the feasible fragment
   `IS12Gen true cutSig pm` (with **unrestricted cuts**, `Σ₁ᵇ`-`PIND`, and `PIND` for
   Gödel–Gentzen images), a single `PV₁` function mapping realizers of the antecedent to a
   realizer of the succedent. Cuts are realized by composition; `Σ₁ᵇ`-`PIND` by Cobham's limited
   recursion on notation with Buss's polynomial witness trimming (`trimWitnessFunc`); sharply
   bounded universal introduction by fixed-width sequence construction (`buildSeqPV1Func`).
3. **Section 3 — Witnessing corollaries.**
   - `is12_feas_witnessing_pv1` / `is12_sigma1b_witnessing_in_fp`: every theorem
     `∀x ∃y ≤ t(x), φ(x, y)` of the feasible fragment has a `PV₁` witness function, compiled to
     a clocked `BinaryMachine` transducer (`BMPolyTimeFn`).
   - `is12_feasible_existence_property` and `is12_feasible_disjunction_property`.
   - `is12_lem_on_np_implies_in_p`: if the feasible fragment proves `∀x (φ(x) ∨ ¬φ(x))` for a
     `Σ₁ᵇ` (`NP`) formula `φ`, then `φ` is decided by a `PV₁` function and hence by a
     polynomial-time `BinaryMachine`. Classical `S12Full` proves `φ ∨ ¬φ` for every formula
     (`PNP.IntuitionisticS12Core.s12_full_proves_lem`).

## Scope Notes

- The feasible fragment restricts `→`-introduction to sharply bounded antecedents and
  `∀y ≤ t`-elimination to content-free or sharply bounded bodies; all other rules of full
  `IS¹₂`, including cut on arbitrary formulas, are unrestricted. Realizing implications with
  computational antecedents requires higher-type realizers (as in Cook–Urquhart's `IPV^ω`) and is
  not attempted here.
-/

namespace PNP.IS12PolyTimeWitnessing

open PNP.PV1BoundedArithmetic PNP.BussS12Witnessing PNP.IntuitionisticS12Core
open PNP.HeytingFPBinaryBridge (BMPolyTimeFn)
open PNP.HeytingRefutationLattice (bitsToNat bitsToNat_natToBits)
open PNP.WindowCollapseAndMetaComplexity (natToBits)

/-! ## Section 1: The Realizability Relation -/

/-- Buss-style polynomial-time realizability `Rz ρ w φ`: the natural number `w` realizes the
bounded formula `φ` under the assignment `ρ`. -/
def Rz : ∀ {ctx : Nat}, (Fin ctx → Nat) → Nat → BussForm ctx → Prop
  | _, _, _, .bot => False
  | _, _, _, .top => True
  | _, ρ, _, .eq t₁ t₂ => evalTermPure ρ t₁ = evalTermPure ρ t₂
  | _, ρ, _, .le t₁ t₂ => evalTermPure ρ t₁ ≤ evalTermPure ρ t₂
  | _, ρ, _, .neg φ => ¬ Sat ρ φ
  | _, ρ, w, .conj φ ψ => Rz ρ (fstNat w) φ ∧ Rz ρ (sndNat w) ψ
  | _, ρ, w, .disj φ ψ =>
      if (IsSigma1b φ && IsSigma1b ψ) = true then Rz ρ (fstNat w) φ ∨ Rz ρ (sndNat w) ψ
      else (fstNat w = 0 ∧ Rz ρ (sndNat w) φ) ∨ (fstNat w ≠ 0 ∧ Rz ρ (sndNat w) ψ)
  | _, ρ, w, .impl φ ψ => Sat ρ φ → Rz ρ w ψ
  | _, ρ, w, .exB t φ =>
      fstNat w ≤ evalTermPure ρ t ∧ Rz (consEnv (fstNat w) ρ) (sndNat w) φ
  | _, ρ, _, .allB t φ => Sat ρ (.allB t φ)
  | _, ρ, w, .exSharp t φ =>
      fstNat w ≤ bitLen (evalTermPure ρ t) ∧ Rz (consEnv (fstNat w) ρ) (sndNat w) φ
  | _, ρ, w, .allSharp t φ =>
      ∀ y, y ≤ bitLen (evalTermPure ρ t) → Rz (consEnv y ρ) (seqGetNat w y) φ

/-- Lifting a renaming under a binder corresponds to extending the environment. -/
private theorem consEnv_liftRen' {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂)
    (ρ : Fin ctx₂ → Nat) (y : Nat) :
    (fun i => consEnv y ρ (liftRen r i)) = consEnv y (fun i => ρ (r i)) := by
  funext i; cases i using Fin.cases <;> rfl

/-- Lifting a substitution under a binder corresponds to extending the environment. -/
private theorem consEnv_liftSubst' {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂)
    (ρ : Fin ctx₂ → Nat) (y : Nat) :
    (fun i => evalTermPure (consEnv y ρ) (liftSubst σ i)) =
      consEnv y (fun i => evalTermPure ρ (σ i)) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => exact evalTerm_weaken defaultOracleFamily y ρ (σ j)

/-- Realizability is invariant under variable renaming. -/
theorem rz_rename : ∀ {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) (ρ : Fin ctx₂ → Nat) (w : Nat)
    (φ : BussForm ctx₁), Rz ρ w (φ.rename r) ↔ Rz (fun i => ρ (r i)) w φ
  | _, _, _, _, _, .bot | _, _, _, _, _, .top => Iff.rfl
  | _, _, r, ρ, _, .eq t₁ t₂ => by simp only [BussForm.rename, Rz, evalTermPure, evalTerm_rename]
  | _, _, r, ρ, _, .le t₁ t₂ => by simp only [BussForm.rename, Rz, evalTermPure, evalTerm_rename]
  | _, _, r, ρ, _, .neg φ => not_congr (sat_rename r ρ φ)
  | _, _, r, ρ, w, .conj φ ψ => and_congr (rz_rename r ρ _ φ) (rz_rename r ρ _ ψ)
  | _, _, r, ρ, w, .disj φ ψ => by
      simp only [BussForm.rename, Rz, isSigma1b_rename, rz_rename r ρ (fstNat w) φ,
        rz_rename r ρ (sndNat w) ψ, rz_rename r ρ (sndNat w) φ]
  | _, _, r, ρ, w, .impl φ ψ => imp_congr (sat_rename r ρ φ) (rz_rename r ρ w ψ)
  | _, _, r, ρ, w, .exB t φ => by
      simp only [BussForm.rename, Rz, evalTermPure, evalTerm_rename]
      exact and_congr Iff.rfl (by rw [rz_rename (liftRen r) _ _ φ, consEnv_liftRen'])
  | _, _, r, ρ, _, .allB t φ => sat_rename r ρ (.allB t φ)
  | _, _, r, ρ, w, .exSharp t φ => by
      simp only [BussForm.rename, Rz, evalTermPure, evalTerm_rename]
      exact and_congr Iff.rfl (by rw [rz_rename (liftRen r) _ _ φ, consEnv_liftRen'])
  | _, _, r, ρ, w, .allSharp t φ => by
      simp only [BussForm.rename, Rz, evalTermPure, evalTerm_rename]
      refine forall_congr' fun y => imp_congr Iff.rfl ?_
      rw [rz_rename (liftRen r) _ _ φ, consEnv_liftRen']

/-- Realizability is invariant under term substitution. -/
theorem rz_subst : ∀ {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂) (ρ : Fin ctx₂ → Nat)
    (w : Nat) (φ : BussForm ctx₁), Rz ρ w (φ.subst σ) ↔ Rz (fun i => evalTermPure ρ (σ i)) w φ
  | _, _, _, _, _, .bot | _, _, _, _, _, .top => Iff.rfl
  | _, _, σ, ρ, _, .eq t₁ t₂ => by simp only [BussForm.subst, Rz, evalTermPure, evalTerm_subst]
  | _, _, σ, ρ, _, .le t₁ t₂ => by simp only [BussForm.subst, Rz, evalTermPure, evalTerm_subst]
  | _, _, σ, ρ, _, .neg φ => not_congr (sat_subst σ ρ φ)
  | _, _, σ, ρ, w, .conj φ ψ => and_congr (rz_subst σ ρ _ φ) (rz_subst σ ρ _ ψ)
  | _, _, σ, ρ, w, .disj φ ψ => by
      simp only [BussForm.subst, Rz, isSigma1b_subst, rz_subst σ ρ (fstNat w) φ,
        rz_subst σ ρ (sndNat w) ψ, rz_subst σ ρ (sndNat w) φ]
  | _, _, σ, ρ, w, .impl φ ψ => imp_congr (sat_subst σ ρ φ) (rz_subst σ ρ w ψ)
  | _, _, σ, ρ, w, .exB t φ => by
      simp only [BussForm.subst, Rz, evalTermPure, evalTerm_subst]
      exact and_congr Iff.rfl (by rw [rz_subst (liftSubst σ) _ _ φ, consEnv_liftSubst']; rfl)
  | _, _, σ, ρ, _, .allB t φ => sat_subst σ ρ (.allB t φ)
  | _, _, σ, ρ, w, .exSharp t φ => by
      simp only [BussForm.subst, Rz, evalTermPure, evalTerm_subst]
      exact and_congr Iff.rfl (by rw [rz_subst (liftSubst σ) _ _ φ, consEnv_liftSubst']; rfl)
  | _, _, σ, ρ, w, .allSharp t φ => by
      simp only [BussForm.subst, Rz, evalTermPure, evalTerm_subst]
      refine forall_congr' fun y => imp_congr Iff.rfl ?_
      rw [rz_subst (liftSubst σ) _ _ φ, consEnv_liftSubst']
      rfl

/-- Realizability of a single-variable substitution instance `φ(t)`. -/
theorem rz_substOne_iff {ctx : Nat} (ρ : Fin ctx → Nat) (t : PV1Term false ctx) (w : Nat)
    (φ : BussForm (ctx + 1)) :
    Rz ρ w (φ.subst (substOne t)) ↔ Rz (consEnv (evalTermPure ρ t) ρ) w φ := by
  rw [rz_subst, consEnv_substOne_eq]

/-- Realizability of the halving instance `φ(⌊a/2⌋)` used by `PIND`. -/
theorem rz_substHalf_iff {ctx : Nat} (ρ : Fin ctx → Nat) (a w : Nat) (φ : BussForm (ctx + 1)) :
    Rz (consEnv a ρ) w (φ.subst (substZeroInPlace (halfTerm (.var 0)))) ↔
      Rz (consEnv (a / 2) ρ) w φ := by
  rw [rz_subst, consEnv_substZeroInPlace_eq]
  rfl

/-- Realizability is invariant under weakening by one fresh variable. -/
theorem rz_rename_succ {ctx : Nat} (y : Nat) (ρ : Fin ctx → Nat) (w : Nat) (φ : BussForm ctx) :
    Rz (consEnv y ρ) w (φ.rename Fin.succ) ↔ Rz ρ w φ := by
  rw [rz_rename]
  rfl

/-- Unfolding realizability of a disjunction of two `Σ₁ᵇ` formulas (Buss's untagged form). -/
theorem rz_disj_pure {ctx : Nat} {ρ : Fin ctx → Nat} {w : Nat} {φ ψ : BussForm ctx}
    (hp : (IsSigma1b φ && IsSigma1b ψ) = true) :
    Rz ρ w (.disj φ ψ) ↔ Rz ρ (fstNat w) φ ∨ Rz ρ (sndNat w) ψ := by
  simp only [Rz, hp, ↓reduceIte]

/-- Unfolding realizability of any other disjunction (tagged form). -/
theorem rz_disj_tagged {ctx : Nat} {ρ : Fin ctx → Nat} {w : Nat} {φ ψ : BussForm ctx}
    (hp : ¬ (IsSigma1b φ && IsSigma1b ψ) = true) :
    Rz ρ w (.disj φ ψ) ↔
      (fstNat w = 0 ∧ Rz ρ (sndNat w) φ) ∨ (fstNat w ≠ 0 ∧ Rz ρ (sndNat w) ψ) := by
  simp only [Rz, hp, Bool.false_eq_true, ↓reduceIte]

/-- **Soundness of realizability:** a realized formula is true in the standard model. -/
theorem rz_implies_sat : ∀ {ctx : Nat} (ρ : Fin ctx → Nat) (w : Nat) (φ : BussForm ctx),
    Rz ρ w φ → Sat ρ φ
  | _, _, _, .bot, h => h
  | _, _, _, .top, _ => trivial
  | _, _, _, .eq _ _, h => h
  | _, _, _, .le _ _, h => h
  | _, _, _, .neg _, h => h
  | _, ρ, w, .conj φ ψ, h => ⟨rz_implies_sat ρ _ φ h.1, rz_implies_sat ρ _ ψ h.2⟩
  | _, ρ, w, .disj φ ψ, h => by
      simp only [Rz] at h
      split at h
      · rcases h with h | h
        · exact Or.inl (rz_implies_sat ρ _ φ h)
        · exact Or.inr (rz_implies_sat ρ _ ψ h)
      · rcases h with ⟨_, h⟩ | ⟨_, h⟩
        · exact Or.inl (rz_implies_sat ρ _ φ h)
        · exact Or.inr (rz_implies_sat ρ _ ψ h)
  | _, ρ, w, .impl φ ψ, h => fun hφ => rz_implies_sat ρ w ψ (h hφ)
  | _, ρ, w, .exB t φ, h => ⟨_, h.1, rz_implies_sat _ _ φ h.2⟩
  | _, _, _, .allB _ _, h => h
  | _, ρ, w, .exSharp t φ, h => ⟨_, h.1, rz_implies_sat _ _ φ h.2⟩
  | _, ρ, w, .allSharp t φ, h => fun y hy => rz_implies_sat _ _ φ (h y hy)

/-- Iterated pad-append array holding `g 0, …, g k` in fixed-width slots of `bitLen wm` bits. -/
def seqArr (wm : Nat) (g : Nat → Nat) : Nat → Nat
  | 0 => g 0 % 2 ^ bitLen wm
  | k + 1 => padAppendNat wm (seqArr wm g k) (g (k + 1))

/-- Slot extraction from `seqArr`: entry `y ≤ k` sits at slot `k - y`. -/
theorem seqArr_get (wm : Nat) (g : Nat → Nat) (hg : ∀ y, bitLen (g y) ≤ bitLen wm) :
    ∀ k y, y ≤ k → (seqArr wm g k / 2 ^ ((k - y) * bitLen wm)) % 2 ^ bitLen wm = g y
  | 0, y, hy => by
      obtain rfl : y = 0 := Nat.le_zero.mp hy
      rw [Nat.sub_self, Nat.zero_mul, Nat.pow_zero, Nat.div_one, seqArr, Nat.mod_mod,
        Nat.mod_eq_of_lt (bitLen_le_iff_lt_two_pow.mp (hg 0))]
  | k + 1, y, hy => by
      rcases Nat.lt_or_ge y (k + 1) with hlt | hge
      · have hyk : y ≤ k := Nat.le_of_lt_succ hlt
        have hstep := seqGetNat_padAppend_step wm (seqArr wm g k) (g (k + 1)) (hg _)
        have hexp : (k + 1 - y) * bitLen wm = bitLen wm + (k - y) * bitLen wm := by
          rw [show k + 1 - y = (k - y) + 1 by omega, Nat.add_mul, Nat.one_mul, Nat.add_comm]
        rw [show seqArr wm g (k + 1) = padAppendNat wm (seqArr wm g k) (g (k + 1)) from rfl, hexp,
          Nat.pow_add, ← Nat.div_div_eq_div_mul, hstep.2]
        exact seqArr_get wm g hg k y hyk
      · obtain rfl : y = k + 1 := Nat.le_antisymm hy hge
        rw [Nat.sub_self, Nat.zero_mul, Nat.pow_zero, Nat.div_one]
        exact (seqGetNat_padAppend_step wm (seqArr wm g k) (g (k + 1)) (hg _)).1

/-- Running sum `g 0 + ⋯ + g k`, an upper bound for each of the summands. -/
def seqSum (g : Nat → Nat) : Nat → Nat
  | 0 => g 0
  | k + 1 => seqSum g k + g (k + 1)

/-- Each summand is bounded by the running sum. -/
theorem le_seqSum (g : Nat → Nat) : ∀ k y, y ≤ k → g y ≤ seqSum g k
  | 0, y, hy => by obtain rfl : y = 0 := Nat.le_zero.mp hy; exact Nat.le_refl _
  | k + 1, y, hy => by
      rcases Nat.lt_or_ge y (k + 1) with hlt | hge
      · exact Nat.le_trans (le_seqSum g k y (Nat.le_of_lt_succ hlt)) (Nat.le_add_right _ _)
      · obtain rfl : y = k + 1 := Nat.le_antisymm hy hge
        exact Nat.le_add_left _ _

/-- A length mask whose bit-length is exactly `n`. -/
def lenMaskOf (n : Nat) : Nat := if n = 0 then 0 else 2 ^ (n - 1)

/-- `bitLen (lenMaskOf n) = n`. -/
theorem bitLen_lenMaskOf (n : Nat) : bitLen (lenMaskOf n) = n := by
  unfold lenMaskOf
  split
  · subst_vars; exact bitLen_zero
  · rw [bitLen_two_pow]; omega

/-- **Every finite list of values is encoded by some fixed-width sequence:** for every `n` and
`g`, some `s` satisfies `seqGetNat s y = g y` for all `y ≤ n`. -/
theorem exists_seq (n : Nat) (g : Nat → Nat) : ∃ s, ∀ y, y ≤ n → seqGetNat s y = g y := by
  let g' : Nat → Nat := fun y => if y ≤ n then g y else 0
  let wm := seqSum g' n
  have hg' : ∀ y, bitLen (g' y) ≤ bitLen wm := fun y => by
    by_cases hy : y ≤ n
    · exact bitLen_mono (le_seqSum g' n y hy)
    · simp only [g', hy, ↓reduceIte, bitLen_zero, Nat.zero_le]
  refine ⟨pairNat (pairNat wm (lenMaskOf n)) (seqArr wm g' n), fun y hy => ?_⟩
  simp only [seqGetNat, fstNat_pairNat, sndNat_pairNat, bitLen_lenMaskOf]
  rw [seqArr_get wm g' hg' n y hy]
  simp only [g', hy, ↓reduceIte]

/-- **Classical completeness of realizability:** every true formula has a realizer. -/
theorem sat_implies_exists_rz : ∀ {ctx : Nat} (ρ : Fin ctx → Nat) (φ : BussForm ctx),
    Sat ρ φ → ∃ w, Rz ρ w φ
  | _, _, .bot, h => h.elim
  | _, _, .top, _ => ⟨0, trivial⟩
  | _, _, .eq _ _, h => ⟨0, h⟩
  | _, _, .le _ _, h => ⟨0, h⟩
  | _, _, .neg _, h => ⟨0, h⟩
  | _, ρ, .conj φ ψ, h => by
      obtain ⟨a, ha⟩ := sat_implies_exists_rz ρ φ h.1
      obtain ⟨b, hb⟩ := sat_implies_exists_rz ρ ψ h.2
      exact ⟨pairNat a b, by simp only [Rz, fstNat_pairNat, sndNat_pairNat]; exact ⟨ha, hb⟩⟩
  | _, ρ, .disj φ ψ, h => by
      by_cases hp : (IsSigma1b φ && IsSigma1b ψ) = true
      · rcases h with h | h
        · obtain ⟨a, ha⟩ := sat_implies_exists_rz ρ φ h
          refine ⟨pairNat a 0, (rz_disj_pure hp).mpr (Or.inl ?_)⟩
          rw [fstNat_pairNat]; exact ha
        · obtain ⟨b, hb⟩ := sat_implies_exists_rz ρ ψ h
          refine ⟨pairNat 0 b, (rz_disj_pure hp).mpr (Or.inr ?_)⟩
          rw [sndNat_pairNat]; exact hb
      · rcases h with h | h
        · obtain ⟨a, ha⟩ := sat_implies_exists_rz ρ φ h
          refine ⟨pairNat 0 a, (rz_disj_tagged hp).mpr (Or.inl ⟨fstNat_pairNat 0 a, ?_⟩)⟩
          rw [sndNat_pairNat]; exact ha
        · obtain ⟨b, hb⟩ := sat_implies_exists_rz ρ ψ h
          refine ⟨pairNat 1 b, (rz_disj_tagged hp).mpr (Or.inr ⟨?_, ?_⟩)⟩
          · rw [fstNat_pairNat]; exact Nat.one_ne_zero
          · rw [sndNat_pairNat]; exact hb
  | _, ρ, .impl φ ψ, h => by
      by_cases hφ : Sat ρ φ
      · obtain ⟨w, hw⟩ := sat_implies_exists_rz ρ ψ (h hφ)
        exact ⟨w, fun _ => hw⟩
      · exact ⟨0, fun h' => (hφ h').elim⟩
  | _, ρ, .exB t φ, h => by
      obtain ⟨y, hy, hs⟩ := h
      obtain ⟨v, hv⟩ := sat_implies_exists_rz (consEnv y ρ) φ hs
      exact ⟨pairNat y v, by simp only [Rz, fstNat_pairNat, sndNat_pairNat]; exact ⟨hy, hv⟩⟩
  | _, _, .allB _ _, h => ⟨0, h⟩
  | _, ρ, .exSharp t φ, h => by
      obtain ⟨y, hy, hs⟩ := h
      obtain ⟨v, hv⟩ := sat_implies_exists_rz (consEnv y ρ) φ hs
      exact ⟨pairNat y v, by simp only [Rz, fstNat_pairNat, sndNat_pairNat]; exact ⟨hy, hv⟩⟩
  | _, ρ, .allSharp t φ, h => by
      have hex : ∀ y, ∃ v, y ≤ bitLen (evalTermPure ρ t) → Rz (consEnv y ρ) v φ := fun y => by
        by_cases hy : y ≤ bitLen (evalTermPure ρ t)
        · obtain ⟨v, hv⟩ := sat_implies_exists_rz (consEnv y ρ) φ (h y hy)
          exact ⟨v, fun _ => hv⟩
        · exact ⟨0, fun h' => (hy h').elim⟩
      obtain ⟨s, hs⟩ := exists_seq (bitLen (evalTermPure ρ t)) (fun y => Classical.choose (hex y))
      refine ⟨s, fun y hy => ?_⟩
      rw [hs y hy]
      exact Classical.choose_spec (hex y) hy

/-- **Agreement with Buss's witnessing predicate:** on `Σ₁ᵇ` formulas, realizability coincides
with `witnessBool` from `PNP.BussS12WitnessingCore`. -/
theorem rz_iff_wb : ∀ {ctx : Nat} (ρ : Fin ctx → Nat) (w : Nat) (φ : BussForm ctx),
    IsSigma1b φ = true → (Rz ρ w φ ↔ witnessBool ρ w φ = true)
  | _, _, _, .bot, _ => by simp only [Rz, witnessBool, Bool.false_eq_true]
  | _, _, _, .top, _ => by simp only [Rz, witnessBool]
  | _, _, _, .eq t₁ t₂, _ => by simp only [Rz, witnessBool, decide_eq_true_iff]
  | _, _, _, .le t₁ t₂, _ => by simp only [Rz, witnessBool, decide_eq_true_iff]
  | _, ρ, _, .neg φ, h => by
      have h0 : IsSigma0b φ = true := h
      have hiff := evalSigma0b_iff_sat ρ h0
      simp only [Rz, witnessBool, Bool.not_eq_true']
      constructor
      · intro hn
        cases hv : evalSigma0b ρ φ with
        | false => rfl
        | true => exact (hn (hiff.mp hv)).elim
      · intro hf hs
        rw [hiff.mpr hs] at hf
        exact Bool.noConfusion hf
  | _, ρ, w, .conj φ ψ, h => by
      have h' := Bool.and_eq_true_iff.mp h
      simp only [Rz, witnessBool, Bool.and_eq_true]
      exact and_congr (rz_iff_wb ρ _ φ h'.1) (rz_iff_wb ρ _ ψ h'.2)
  | _, ρ, w, .disj φ ψ, h => by
      have hp : (IsSigma1b φ && IsSigma1b ψ) = true := h
      have h' := Bool.and_eq_true_iff.mp h
      rw [rz_disj_pure hp]
      simp only [witnessBool, Bool.or_eq_true]
      exact or_congr (rz_iff_wb ρ _ φ h'.1) (rz_iff_wb ρ _ ψ h'.2)
  | _, ρ, w, .impl φ ψ, h => by
      have h' := Bool.and_eq_true_iff.mp h
      have hiff := evalSigma0b_iff_sat ρ h'.1
      have ih := rz_iff_wb ρ w ψ h'.2
      simp only [Rz, witnessBool, Bool.or_eq_true, Bool.not_eq_true']
      constructor
      · intro himp
        cases hv : evalSigma0b ρ φ with
        | false => exact Or.inl rfl
        | true => exact Or.inr (ih.mp (himp (hiff.mp hv)))
      · intro hor hs
        rcases hor with hf | hw
        · rw [hiff.mpr hs] at hf; exact Bool.noConfusion hf
        · exact ih.mpr hw
  | _, ρ, w, .exB t φ, h => by
      simp only [Rz, witnessBool, Bool.and_eq_true, decide_eq_true_iff]
      exact and_congr Iff.rfl (rz_iff_wb _ _ φ h)
  | _, _, _, .allB _ _, h => Bool.noConfusion h
  | _, ρ, w, .exSharp t φ, h => by
      simp only [Rz, witnessBool, Bool.and_eq_true, decide_eq_true_iff]
      exact and_congr Iff.rfl (rz_iff_wb _ _ φ h)
  | _, ρ, w, .allSharp t φ, h => by
      simp only [Rz, witnessBool, List.all_eq_true, List.mem_range]
      exact ⟨fun hall y hy => (rz_iff_wb _ _ φ h).mp (hall y (Nat.lt_succ_iff.mp hy)),
        fun hall y hy => (rz_iff_wb _ _ φ h).mpr (hall y (Nat.lt_succ_iff.mpr hy))⟩

/-- On content-free formulas, realizability by any number is equivalent to truth. -/
theorem rz_cf_iff : ∀ {ctx : Nat} (ρ : Fin ctx → Nat) (w : Nat) (φ : BussForm ctx),
    IsCF φ = true → (Rz ρ w φ ↔ Sat ρ φ)
  | _, _, _, .bot, _ | _, _, _, .top, _ | _, _, _, .eq _ _, _ | _, _, _, .le _ _, _
  | _, _, _, .neg _, _ | _, _, _, .allB _ _, _ => Iff.rfl
  | _, ρ, _, .conj φ ψ, h =>
      have h' := Bool.and_eq_true_iff.mp h
      and_congr (rz_cf_iff ρ _ φ h'.1) (rz_cf_iff ρ _ ψ h'.2)
  | _, ρ, w, .impl _ ψ, h => imp_congr Iff.rfl (rz_cf_iff ρ w ψ h)
  | _, _, _, .allSharp _ φ, h =>
      forall_congr' fun _ => imp_congr Iff.rfl (rz_cf_iff _ _ φ h)
  | _, _, _, .disj _ _, h | _, _, _, .exB _ _, h | _, _, _, .exSharp _ _, h => Bool.noConfusion h

/-- On sharply bounded formulas, Buss's `PV₁` witness synthesizer `sigma0bWitnessFunc` produces
a realizer from truth. -/
theorem rz_sigma0bWitnessFunc {ctx : Nat} (ρ : Fin ctx → Nat) {φ : BussForm ctx}
    (h0 : IsSigma0b φ = true) (hs : Sat ρ φ) :
    Rz ρ (evalPV1Pure (sigma0bWitnessFunc φ) ρ) φ :=
  (rz_iff_wb ρ _ φ (isSigma1b_of_isSigma0b h0)).mpr
    (witnessBool_sigma0bWitnessFunc φ h0 ρ ((evalSigma0b_iff_sat ρ h0).mpr hs))

/-! ### Context Realizability and `PV₁` Plumbing -/

/-- Realizability of a context: `w` encodes a right-nested tuple of realizers for `Γ`. -/
def RzAll {ctx : Nat} (ρ : Fin ctx → Nat) : Nat → List (BussForm ctx) → Prop
  | _, [] => True
  | w, φ :: Γ => Rz ρ (fstNat w) φ ∧ RzAll ρ (sndNat w) Γ

/-- Context realizability is invariant under weakening by one fresh variable. -/
theorem rzAll_map_rename_succ {ctx : Nat} (y : Nat) (ρ : Fin ctx → Nat) :
    ∀ (w : Nat) (Γ : List (BussForm ctx)),
      RzAll (consEnv y ρ) w (Γ.map (·.rename Fin.succ)) ↔ RzAll ρ w Γ
  | _, [] => Iff.rfl
  | w, φ :: Γ => by
      simp only [List.map_cons, RzAll, rz_rename_succ, rzAll_map_rename_succ y ρ _ Γ]

/-- A sequent `Γ ⇒ C` is feasibly realizable when a single `PV₁` function maps every context
realizer `w` (under every assignment `ρ`) to a realizer of `C`. -/
def FeasRealizable {ctx : Nat} (Γ : List (BussForm ctx)) (C : BussForm ctx) : Prop :=
  ∃ f : PV1Func false (ctx + 1), ∀ (ρ : Fin ctx → Nat) (w : Nat),
    RzAll ρ w Γ → Rz ρ (evalPV1Pure f (consEnv w ρ)) C

/-- Replace the realizer argument `w` of `f` by `g(w, ρ)`. -/
def withHead {k : Nat} (f g : PV1Func false (k + 1)) : PV1Func false (k + 1) :=
  .comp f (Fin.cases g (fun i => .proj i.succ))

/-- Evaluation of `withHead f g`. -/
theorem evalPV1Pure_withHead {k : Nat} (f g : PV1Func false (k + 1)) (w : Nat)
    (ρ : Fin k → Nat) :
    evalPV1Pure (withHead f g) (consEnv w ρ) =
      evalPV1Pure f (consEnv (evalPV1Pure g (consEnv w ρ)) ρ) := by
  unfold withHead
  rw [evalPV1Pure_comp_cons]
  rfl

/-- Apply a unary function to the realizer argument only. -/
def onW {k : Nat} (f : PV1Func false 1) : PV1Func false (k + 1) :=
  .comp f (fun _ => .proj 0)

/-- Evaluation of `onW f`. -/
theorem evalPV1Pure_onW {k : Nat} (f : PV1Func false 1) (w : Nat) (ρ : Fin k → Nat) :
    evalPV1Pure (onW f) (consEnv w ρ) = evalPV1Pure f (fun _ => w) := rfl

/-- Ignore the realizer argument and evaluate on the assignment only. -/
def tailFn {k : Nat} (f : PV1Func false k) : PV1Func false (k + 1) :=
  .comp f (fun i => .proj i.succ)

/-- Evaluation of `tailFn f`. -/
theorem evalPV1Pure_tailFn {k : Nat} (f : PV1Func false k) (w : Nat) (ρ : Fin k → Nat) :
    evalPV1Pure (tailFn f) (consEnv w ρ) = evalPV1Pure f ρ := rfl

/-- `PV₁` extraction of the realizer of a context member. -/
private theorem exists_extract {ctx : Nat} {Γ : List (BussForm ctx)} {φ : BussForm ctx}
    (h : φ ∈ Γ) :
    ∃ f : PV1Func false 1, ∀ (ρ : Fin ctx → Nat) (w : Nat),
      RzAll ρ w Γ → Rz ρ (evalPV1Pure f (fun _ => w)) φ := by
  induction Γ with
  | nil => cases h
  | cons ψ Γ ih =>
      rcases List.mem_cons.mp h with rfl | hmem
      · exact ⟨fstFn (.proj 0), fun ρ w hw => by
          simpa only [evalPV1Pure_fstFn, evalPV1Pure_proj] using hw.1⟩
      · obtain ⟨f, hf⟩ := ih hmem
        exact ⟨.comp f (fun _ => sndFn (.proj 0)), fun ρ w hw => by
          simpa only [evalPV1Pure_comp, evalPV1Pure_sndFn, evalPV1Pure_proj] using
            hf ρ (sndNat w) hw.2⟩

/-- `PV₁` projection of a context realizer onto a sub-context. -/
private theorem exists_project {ctx : Nat} {Γ₁ Γ₂ : List (BussForm ctx)}
    (h : ∀ γ ∈ Γ₁, γ ∈ Γ₂) :
    ∃ f : PV1Func false 1, ∀ (ρ : Fin ctx → Nat) (w : Nat),
      RzAll ρ w Γ₂ → RzAll ρ (evalPV1Pure f (fun _ => w)) Γ₁ := by
  induction Γ₁ with
  | nil => exact ⟨.zero 1, fun _ _ _ => trivial⟩
  | cons γ Γ₁ ih =>
      obtain ⟨fh, hfh⟩ := exists_extract (h γ List.mem_cons_self)
      obtain ⟨ft, hft⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      refine ⟨pairFn fh ft, fun ρ w hw => ?_⟩
      simp only [evalPV1Pure_pairFn, RzAll, fstNat_pairNat, sndNat_pairNat]
      exact ⟨hfh ρ w hw, hft ρ w hw⟩

/-! ## Section 2: Feasible Realizability of Every `IS12Feas` Derivation -/

private theorem fr_ax {ctx : Nat} {Γ : List (BussForm ctx)} {φ : BussForm ctx} (h : φ ∈ Γ) :
    FeasRealizable Γ φ := by
  obtain ⟨f, hf⟩ := exists_extract h
  exact ⟨onW f, fun ρ w hw => hf ρ w hw⟩

private theorem fr_basicAx {ctx : Nat} {Γ : List (BussForm ctx)} {φ : BussForm ctx}
    (h : BussBasicAx ctx φ) : FeasRealizable Γ φ :=
  ⟨tailFn (sigma0bWitnessFunc φ), fun ρ _ _ =>
    rz_sigma0bWitnessFunc ρ (bussBasicAx_isSigma0b h) (sat_bussBasicAx ρ h)⟩

private theorem fr_botL {ctx : Nat} {Γ : List (BussForm ctx)} {C : BussForm ctx}
    (h : .bot ∈ Γ) : FeasRealizable Γ C := by
  obtain ⟨f, hf⟩ := exists_extract h
  exact ⟨.zero _, fun ρ w hw => (hf ρ w hw).elim⟩

private theorem fr_weaken {ctx : Nat} {Γ₁ Γ₂ : List (BussForm ctx)} {C : BussForm ctx}
    (hs : ∀ γ ∈ Γ₁, γ ∈ Γ₂) (ih : FeasRealizable Γ₁ C) : FeasRealizable Γ₂ C := by
  obtain ⟨f, hf⟩ := ih
  obtain ⟨fp, hfp⟩ := exists_project hs
  refine ⟨withHead f (onW fp), fun ρ w hw => ?_⟩
  rw [evalPV1Pure_withHead, evalPV1Pure_onW]
  exact hf ρ _ (hfp ρ w hw)

private theorem fr_eqSubst {ctx : Nat} {Γ : List (BussForm ctx)}
    (t₁ t₂ : PV1Term false ctx) (φ : BussForm (ctx + 1)) :
    FeasRealizable (.eq t₁ t₂ :: φ.subst (substOne t₁) :: Γ) (φ.subst (substOne t₂)) := by
  refine ⟨fstFn (sndFn (.proj 0)), fun ρ w hw => ?_⟩
  have heq : evalTermPure ρ t₁ = evalTermPure ρ t₂ := hw.1
  have h1 := hw.2.1
  simp only [evalPV1Pure_fstFn, evalPV1Pure_sndFn, evalPV1Pure_proj, consEnv_zero]
  rw [rz_substOne_iff] at h1 ⊢
  rw [← heq]
  exact h1

private theorem fr_negL {ctx : Nat} {Γ : List (BussForm ctx)} {φ C : BussForm ctx}
    (ih : FeasRealizable Γ φ) : FeasRealizable (.neg φ :: Γ) C := by
  obtain ⟨f, hf⟩ := ih
  exact ⟨.zero _, fun ρ w hw => (hw.1 (rz_implies_sat _ _ φ (hf ρ (sndNat w) hw.2))).elim⟩

private theorem fr_negR {ctx : Nat} {Γ : List (BussForm ctx)} {φ : BussForm ctx}
    (ih : FeasRealizable (φ :: Γ) .bot) : FeasRealizable Γ (.neg φ) := by
  obtain ⟨f, hf⟩ := ih
  refine ⟨.zero _, fun ρ w hw hs => ?_⟩
  obtain ⟨v, hv⟩ := sat_implies_exists_rz ρ φ hs
  exact hf ρ (pairNat v w) (by simp only [RzAll, fstNat_pairNat, sndNat_pairNat]; exact ⟨hv, hw⟩)

private theorem fr_conjL {ctx : Nat} {Γ : List (BussForm ctx)} {φ ψ C : BussForm ctx}
    (ih : FeasRealizable (φ :: ψ :: Γ) C) : FeasRealizable (.conj φ ψ :: Γ) C := by
  obtain ⟨f, hf⟩ := ih
  refine ⟨withHead f (pairFn (fstFn (fstFn (.proj 0)))
    (pairFn (sndFn (fstFn (.proj 0))) (sndFn (.proj 0)))), fun ρ w hw => ?_⟩
  rw [evalPV1Pure_withHead]
  apply hf
  simp only [evalPV1Pure_pairFn, evalPV1Pure_fstFn, evalPV1Pure_sndFn, evalPV1Pure_proj,
    consEnv_zero, RzAll, fstNat_pairNat, sndNat_pairNat]
  exact ⟨hw.1.1, hw.1.2, hw.2⟩

private theorem fr_conjR {ctx : Nat} {Γ : List (BussForm ctx)} {φ ψ : BussForm ctx}
    (ih1 : FeasRealizable Γ φ) (ih2 : FeasRealizable Γ ψ) : FeasRealizable Γ (.conj φ ψ) := by
  obtain ⟨f1, hf1⟩ := ih1
  obtain ⟨f2, hf2⟩ := ih2
  refine ⟨pairFn f1 f2, fun ρ w hw => ?_⟩
  simp only [evalPV1Pure_pairFn, Rz, fstNat_pairNat, sndNat_pairNat]
  exact ⟨hf1 ρ w hw, hf2 ρ w hw⟩

private theorem fr_disjL {ctx : Nat} {Γ : List (BussForm ctx)} {φ ψ C : BussForm ctx}
    (ih1 : FeasRealizable (φ :: Γ) C) (ih2 : FeasRealizable (ψ :: Γ) C) :
    FeasRealizable (.disj φ ψ :: Γ) C := by
  obtain ⟨f1, hf1⟩ := ih1
  obtain ⟨f2, hf2⟩ := ih2
  -- `branch f sel` continues with `f` on the context realizer `⟨sel(w), w.2⟩`.
  have hbranch : ∀ {χ : BussForm ctx} (f : PV1Func false (ctx + 1)) (sel : PV1Func false (ctx + 1)),
      (∀ ρ w, RzAll ρ w (χ :: Γ) → Rz ρ (evalPV1Pure f (consEnv w ρ)) C) →
      ∀ ρ w, RzAll ρ w (.disj φ ψ :: Γ) → Rz ρ (evalPV1Pure sel (consEnv w ρ)) χ →
        Rz ρ (evalPV1Pure (withHead f (pairFn sel (sndFn (.proj 0)))) (consEnv w ρ)) C := by
    intro χ f sel hf ρ w hw hχ
    rw [evalPV1Pure_withHead]
    apply hf
    simp only [evalPV1Pure_pairFn, evalPV1Pure_sndFn, evalPV1Pure_proj, consEnv_zero, RzAll,
      fstNat_pairNat, sndNat_pairNat]
    exact ⟨hχ, hw.2⟩
  have hfst : ∀ (ρ : Fin ctx → Nat) w,
      evalPV1Pure (fstFn (fstFn (.proj 0)) : PV1Func false (ctx + 1)) (consEnv w ρ) =
        fstNat (fstNat w) := fun ρ w => by
    rw [evalPV1Pure_fstFn, evalPV1Pure_fstFn, evalPV1Pure_proj, consEnv_zero]
  have hsnd : ∀ (ρ : Fin ctx → Nat) w,
      evalPV1Pure (sndFn (fstFn (.proj 0)) : PV1Func false (ctx + 1)) (consEnv w ρ) =
        sndNat (fstNat w) := fun ρ w => by
    rw [evalPV1Pure_sndFn, evalPV1Pure_fstFn, evalPV1Pure_proj, consEnv_zero]
  let b2 : PV1Func false (ctx + 1) := withHead f2 (pairFn (sndFn (fstFn (.proj 0))) (sndFn (.proj 0)))
  by_cases hp : (IsSigma1b φ && IsSigma1b ψ) = true
  · have hφ : IsSigma1b φ = true := (Bool.and_eq_true_iff.mp hp).1
    let b1 : PV1Func false (ctx + 1) :=
      withHead f1 (pairFn (fstFn (fstFn (.proj 0))) (sndFn (.proj 0)))
    let chk : PV1Func false (ctx + 1) := withHead (witnessCheckFunc φ) (fstFn (fstFn (.proj 0)))
    refine ⟨iteFn chk b1 b2, fun ρ w hw => ?_⟩
    have hd := (rz_disj_pure hp).mp hw.1
    have hchk : evalPV1Pure chk (consEnv w ρ) =
        if witnessBool ρ (fstNat (fstNat w)) φ then 1 else 0 := by
      dsimp only [chk]
      rw [evalPV1Pure_withHead, hfst]
      exact evalPV1Pure_witnessCheckFunc φ hφ ρ _
    rw [evalPV1Pure_iteFn, hchk]
    cases hwb : witnessBool ρ (fstNat (fstNat w)) φ with
    | true =>
        simp only [↓reduceIte, Nat.one_ne_zero]
        exact hbranch f1 _ hf1 ρ w hw (by rw [hfst]; exact (rz_iff_wb _ _ φ hφ).mpr hwb)
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rcases hd with h | h
        · rw [(rz_iff_wb _ _ φ hφ).mp h] at hwb; exact Bool.noConfusion hwb
        · exact hbranch f2 _ hf2 ρ w hw (by rw [hsnd]; exact h)
  · let b1 : PV1Func false (ctx + 1) :=
      withHead f1 (pairFn (sndFn (fstFn (.proj 0))) (sndFn (.proj 0)))
    refine ⟨iteFn (fstFn (fstFn (.proj 0))) b2 b1, fun ρ w hw => ?_⟩
    have hd := (rz_disj_tagged hp).mp hw.1
    rw [evalPV1Pure_iteFn, hfst]
    rcases hd with ⟨h0, h⟩ | ⟨h0, h⟩
    · simp only [h0, ↓reduceIte]
      exact hbranch f1 _ hf1 ρ w hw (by rw [hsnd]; exact h)
    · simp only [h0, ↓reduceIte]
      exact hbranch f2 _ hf2 ρ w hw (by rw [hsnd]; exact h)

private theorem fr_disjR1 {ctx : Nat} {Γ : List (BussForm ctx)} {φ ψ : BussForm ctx}
    (ih : FeasRealizable Γ φ) : FeasRealizable Γ (.disj φ ψ) := by
  obtain ⟨f, hf⟩ := ih
  by_cases hp : (IsSigma1b φ && IsSigma1b ψ) = true
  · refine ⟨pairFn f (.zero _), fun ρ w hw => (rz_disj_pure hp).mpr (Or.inl ?_)⟩
    rw [evalPV1Pure_pairFn, fstNat_pairNat]
    exact hf ρ w hw
  · refine ⟨pairFn (.zero _) f, fun ρ w hw => (rz_disj_tagged hp).mpr (Or.inl ⟨?_, ?_⟩)⟩
    · rw [evalPV1Pure_pairFn, fstNat_pairNat]; rfl
    · rw [evalPV1Pure_pairFn, sndNat_pairNat]; exact hf ρ w hw

private theorem fr_disjR2 {ctx : Nat} {Γ : List (BussForm ctx)} {φ ψ : BussForm ctx}
    (ih : FeasRealizable Γ ψ) : FeasRealizable Γ (.disj φ ψ) := by
  obtain ⟨f, hf⟩ := ih
  by_cases hp : (IsSigma1b φ && IsSigma1b ψ) = true
  · refine ⟨pairFn (.zero _) f, fun ρ w hw => (rz_disj_pure hp).mpr (Or.inr ?_)⟩
    rw [evalPV1Pure_pairFn, sndNat_pairNat]
    exact hf ρ w hw
  · refine ⟨pairFn (onePV1 _) f, fun ρ w hw => (rz_disj_tagged hp).mpr (Or.inr ⟨?_, ?_⟩)⟩
    · rw [evalPV1Pure_pairFn, fstNat_pairNat, evalPV1Pure_onePV1]; exact Nat.one_ne_zero
    · rw [evalPV1Pure_pairFn, sndNat_pairNat]; exact hf ρ w hw

private theorem fr_implL {ctx : Nat} {Γ : List (BussForm ctx)} {φ ψ C : BussForm ctx}
    (ih1 : FeasRealizable Γ φ) (ih2 : FeasRealizable (ψ :: Γ) C) :
    FeasRealizable (.impl φ ψ :: Γ) C := by
  obtain ⟨f1, hf1⟩ := ih1
  obtain ⟨f2, hf2⟩ := ih2
  refine ⟨withHead f2 (pairFn (fstFn (.proj 0)) (sndFn (.proj 0))), fun ρ w hw => ?_⟩
  rw [evalPV1Pure_withHead]
  apply hf2
  simp only [evalPV1Pure_pairFn, evalPV1Pure_fstFn, evalPV1Pure_sndFn, evalPV1Pure_proj,
    consEnv_zero, RzAll, fstNat_pairNat, sndNat_pairNat]
  exact ⟨hw.1 (rz_implies_sat _ _ φ (hf1 ρ (sndNat w) hw.2)), hw.2⟩

private theorem fr_implR {ctx : Nat} {Γ : List (BussForm ctx)} {φ ψ : BussForm ctx}
    (h0 : IsSigma0b φ = true) (ih : FeasRealizable (φ :: Γ) ψ) :
    FeasRealizable Γ (.impl φ ψ) := by
  obtain ⟨f, hf⟩ := ih
  refine ⟨withHead f (pairFn (tailFn (sigma0bWitnessFunc φ)) (.proj 0)), fun ρ w hw hs => ?_⟩
  rw [evalPV1Pure_withHead]
  apply hf
  simp only [evalPV1Pure_pairFn, evalPV1Pure_tailFn, evalPV1Pure_proj, consEnv_zero, RzAll,
    fstNat_pairNat, sndNat_pairNat]
  exact ⟨rz_sigma0bWitnessFunc ρ h0 hs, hw⟩

private theorem fr_cut {ctx : Nat} {Γ : List (BussForm ctx)} {A C : BussForm ctx}
    (ih1 : FeasRealizable Γ A) (ih2 : FeasRealizable (A :: Γ) C) : FeasRealizable Γ C := by
  obtain ⟨f1, hf1⟩ := ih1
  obtain ⟨f2, hf2⟩ := ih2
  refine ⟨withHead f2 (pairFn f1 (.proj 0)), fun ρ w hw => ?_⟩
  rw [evalPV1Pure_withHead]
  apply hf2
  simp only [evalPV1Pure_pairFn, evalPV1Pure_proj, consEnv_zero, RzAll, fstNat_pairNat,
    sndNat_pairNat]
  exact ⟨hf1 ρ w hw, hw⟩

/-- Existential elimination plumbing: unpack `w = ⟨⟨y, r⟩, w'⟩` into the extended assignment
`consEnv y ρ` and the context realizer `⟨0, ⟨r, w'⟩⟩`. -/
def exLFn {ctx : Nat} (f : PV1Func false (ctx + 2)) : PV1Func false (ctx + 1) :=
  .comp f (Fin.cases (pairFn (.zero _) (pairFn (sndFn (fstFn (.proj 0))) (sndFn (.proj 0))))
    (Fin.cases (fstFn (fstFn (.proj 0))) (fun i => .proj i.succ)))

/-- Evaluation of `exLFn f`. -/
theorem evalPV1Pure_exLFn {ctx : Nat} (f : PV1Func false (ctx + 2)) (ρ : Fin ctx → Nat) (w : Nat) :
    evalPV1Pure (exLFn f) (consEnv w ρ) =
      evalPV1Pure f (consEnv (pairNat 0 (pairNat (sndNat (fstNat w)) (sndNat w)))
        (consEnv (fstNat (fstNat w)) ρ)) := by
  dsimp only [exLFn]
  rw [evalPV1Pure_comp_cons']
  congr 1; congr 1
  · simp only [evalPV1Pure_pairFn, evalPV1Pure_zero, evalPV1Pure_sndFn, evalPV1Pure_fstFn,
      evalPV1Pure_proj, consEnv_zero]
  · funext i; cases i using Fin.cases with
    | zero => simp only [Fin.cases_zero, evalPV1Pure_fstFn, evalPV1Pure_proj, consEnv_zero]
    | succ j => rfl

private theorem fr_exBL {ctx : Nat} {Γ : List (BussForm ctx)} {t : PV1Term false ctx}
    {φ : BussForm (ctx + 1)} {C : BussForm ctx}
    (ih : FeasRealizable (.le (.var 0) (t.rename Fin.succ) :: φ :: Γ.map (·.rename Fin.succ))
      (C.rename Fin.succ)) : FeasRealizable (.exB t φ :: Γ) C := by
  obtain ⟨f, hf⟩ := ih
  refine ⟨exLFn f, fun ρ w hw => ?_⟩
  rw [evalPV1Pure_exLFn]
  have hex := hw.1
  have h := hf (consEnv (fstNat (fstNat w)) ρ) (pairNat 0 (pairNat (sndNat (fstNat w)) (sndNat w)))
    (by
      simp only [RzAll, fstNat_pairNat, sndNat_pairNat]
      exact ⟨(sat_le_var_rename _ ρ t).mpr hex.1, hex.2,
        (rzAll_map_rename_succ _ ρ _ Γ).mpr hw.2⟩)
  exact (rz_rename_succ _ ρ _ C).mp h

private theorem fr_exSharpL {ctx : Nat} {Γ : List (BussForm ctx)} {t : PV1Term false ctx}
    {φ : BussForm (ctx + 1)} {C : BussForm ctx}
    (ih : FeasRealizable
      (.le (.var 0) (bitLenTerm (t.rename Fin.succ)) :: φ :: Γ.map (·.rename Fin.succ))
      (C.rename Fin.succ)) : FeasRealizable (.exSharp t φ :: Γ) C := by
  obtain ⟨f, hf⟩ := ih
  refine ⟨exLFn f, fun ρ w hw => ?_⟩
  rw [evalPV1Pure_exLFn]
  have hex := hw.1
  have h := hf (consEnv (fstNat (fstNat w)) ρ) (pairNat 0 (pairNat (sndNat (fstNat w)) (sndNat w)))
    (by
      simp only [RzAll, fstNat_pairNat, sndNat_pairNat]
      exact ⟨(sat_le_bitLen_var_rename _ ρ t).mpr hex.1, hex.2,
        (rzAll_map_rename_succ _ ρ _ Γ).mpr hw.2⟩)
  exact (rz_rename_succ _ ρ _ C).mp h

private theorem fr_exBR {ctx : Nat} {Γ : List (BussForm ctx)} {t : PV1Term false ctx}
    {φ : BussForm (ctx + 1)} (u : PV1Term false ctx)
    (ih1 : FeasRealizable Γ (.le u t)) (ih2 : FeasRealizable Γ (φ.subst (substOne u))) :
    FeasRealizable Γ (.exB t φ) := by
  obtain ⟨f1, hf1⟩ := ih1
  obtain ⟨f2, hf2⟩ := ih2
  refine ⟨pairFn (tailFn u.toFunc) f2, fun ρ w hw => ?_⟩
  simp only [Rz, evalPV1Pure_pairFn, fstNat_pairNat, sndNat_pairNat, evalPV1Pure_tailFn,
    evalPV1Pure_termToFunc]
  exact ⟨hf1 ρ w hw, (rz_substOne_iff ρ u _ φ).mp (hf2 ρ w hw)⟩

private theorem fr_exSharpR {ctx : Nat} {Γ : List (BussForm ctx)} {t : PV1Term false ctx}
    {φ : BussForm (ctx + 1)} (u : PV1Term false ctx)
    (ih1 : FeasRealizable Γ (.le u (bitLenTerm t)))
    (ih2 : FeasRealizable Γ (φ.subst (substOne u))) :
    FeasRealizable Γ (.exSharp t φ) := by
  obtain ⟨f1, hf1⟩ := ih1
  obtain ⟨f2, hf2⟩ := ih2
  refine ⟨pairFn (tailFn u.toFunc) f2, fun ρ w hw => ?_⟩
  simp only [Rz, evalPV1Pure_pairFn, fstNat_pairNat, sndNat_pairNat, evalPV1Pure_tailFn,
    evalPV1Pure_termToFunc]
  have hle : evalTermPure ρ u ≤ evalTermPure ρ (bitLenTerm t) := hf1 ρ w hw
  rw [evalTermPure_bitLenTerm] at hle
  exact ⟨hle, (rz_substOne_iff ρ u _ φ).mp (hf2 ρ w hw)⟩

private theorem fr_allBL {ctx : Nat} {Γ : List (BussForm ctx)} {t : PV1Term false ctx}
    {φ : BussForm (ctx + 1)} {C : BussForm ctx} (u : PV1Term false ctx)
    (hg : (IsCF φ || IsSigma0b φ) = true)
    (ih1 : FeasRealizable Γ (.le u t)) (ih2 : FeasRealizable (φ.subst (substOne u) :: Γ) C) :
    FeasRealizable (.allB t φ :: Γ) C := by
  obtain ⟨f1, hf1⟩ := ih1
  obtain ⟨f2, hf2⟩ := ih2
  have hsat : ∀ ρ w, RzAll ρ w (.allB t φ :: Γ) → Sat ρ (φ.subst (substOne u)) := fun ρ w hw =>
    (sat_substOne_iff ρ u φ).mpr (hw.1 _ (hf1 ρ (sndNat w) hw.2))
  by_cases hcf : IsCF φ = true
  · refine ⟨withHead f2 (pairFn (.zero _) (sndFn (.proj 0))), fun ρ w hw => ?_⟩
    rw [evalPV1Pure_withHead]
    apply hf2
    simp only [evalPV1Pure_pairFn, evalPV1Pure_zero, evalPV1Pure_sndFn, evalPV1Pure_proj,
      consEnv_zero, RzAll, fstNat_pairNat, sndNat_pairNat]
    exact ⟨(rz_cf_iff _ _ _ (by rw [isCF_subst]; exact hcf)).mpr (hsat ρ w hw), hw.2⟩
  · have h0 : IsSigma0b φ = true := by
      rcases Bool.or_eq_true_iff.mp hg with h | h
      · exact (hcf h).elim
      · exact h
    have h0' : IsSigma0b (φ.subst (substOne u)) = true := by rw [isSigma0b_subst]; exact h0
    refine ⟨withHead f2 (pairFn (tailFn (sigma0bWitnessFunc (φ.subst (substOne u))))
      (sndFn (.proj 0))), fun ρ w hw => ?_⟩
    rw [evalPV1Pure_withHead]
    apply hf2
    simp only [evalPV1Pure_pairFn, evalPV1Pure_tailFn, evalPV1Pure_sndFn, evalPV1Pure_proj,
      consEnv_zero, RzAll, fstNat_pairNat, sndNat_pairNat]
    exact ⟨rz_sigma0bWitnessFunc ρ h0' (hsat ρ w hw), hw.2⟩

private theorem fr_allBR {ctx : Nat} {Γ : List (BussForm ctx)} {t : PV1Term false ctx}
    {φ : BussForm (ctx + 1)}
    (ih : FeasRealizable (.le (.var 0) (t.rename Fin.succ) :: Γ.map (·.rename Fin.succ)) φ) :
    FeasRealizable Γ (.allB t φ) := by
  obtain ⟨f, hf⟩ := ih
  refine ⟨.zero _, fun ρ w hw => ?_⟩
  show ∀ y, y ≤ evalTermPure ρ t → Sat (consEnv y ρ) φ
  intro y hy
  refine rz_implies_sat _ _ φ (hf (consEnv y ρ) (pairNat 0 w) ?_)
  simp only [RzAll, fstNat_pairNat, sndNat_pairNat]
  exact ⟨(sat_le_var_rename y ρ t).mpr hy, (rzAll_map_rename_succ y ρ w Γ).mpr hw⟩

private theorem fr_allSharpL {ctx : Nat} {Γ : List (BussForm ctx)} {t : PV1Term false ctx}
    {φ : BussForm (ctx + 1)} {C : BussForm ctx} (u : PV1Term false ctx)
    (ih1 : FeasRealizable Γ (.le u (bitLenTerm t)))
    (ih2 : FeasRealizable (φ.subst (substOne u) :: Γ) C) :
    FeasRealizable (.allSharp t φ :: Γ) C := by
  obtain ⟨f1, hf1⟩ := ih1
  obtain ⟨f2, hf2⟩ := ih2
  let r : PV1Func false (ctx + 1) := .comp seqGetPV1Func (vec2 (fstFn (.proj 0)) (tailFn u.toFunc))
  have hr : ∀ ρ w, evalPV1Pure r (consEnv w ρ) = seqGetNat (fstNat w) (evalTermPure ρ u) := by
    intro ρ w
    dsimp only [r]
    rw [evalPV1Pure_comp, evalPV1Pure_seqGetPV1Func]
    simp only [vec2_zero, vec2_one, evalPV1Pure_fstFn, evalPV1Pure_proj, consEnv_zero,
      evalPV1Pure_tailFn, evalPV1Pure_termToFunc]
  refine ⟨withHead f2 (pairFn r (sndFn (.proj 0))), fun ρ w hw => ?_⟩
  rw [evalPV1Pure_withHead]
  apply hf2
  simp only [evalPV1Pure_pairFn, hr, evalPV1Pure_sndFn, evalPV1Pure_proj, consEnv_zero, RzAll,
    fstNat_pairNat, sndNat_pairNat]
  have hle : evalTermPure ρ u ≤ evalTermPure ρ (bitLenTerm t) := hf1 ρ (sndNat w) hw.2
  rw [evalTermPure_bitLenTerm] at hle
  exact ⟨(rz_substOne_iff ρ u _ φ).mpr (hw.1 _ hle), hw.2⟩

private theorem fr_allSharpR {ctx : Nat} {Γ : List (BussForm ctx)} {t : PV1Term false ctx}
    {φ : BussForm (ctx + 1)}
    (ih : FeasRealizable
      (.le (.var 0) (bitLenTerm (t.rename Fin.succ)) :: Γ.map (·.rename Fin.succ)) φ) :
    FeasRealizable Γ (.allSharp t φ) := by
  obtain ⟨f, hf⟩ := ih
  let entryFn : PV1Func false (ctx + 2) :=
    .comp f (Fin.cases (pairFn (.zero _) (.proj 1)) (Fin.cases (.proj 0) (fun i => .proj i.succ.succ)))
  let lenTerm : PV1Func false (ctx + 1) := .comp t.toFunc (fun i => .proj i.succ)
  let wPoly := (lenPoly entryFn).comp ((lenPoly lenTerm).max PolyBound.id)
  let seqFn : PV1Func false (ctx + 1) :=
    buildSeqPV1Func lenTerm (polyBoundFunc (b := false) (ctx + 1) wPoly) entryFn
  refine ⟨seqFn, fun ρ w hw => ?_⟩
  have hentry : ∀ y, evalPV1Pure entryFn (consEnv y (consEnv w ρ)) =
      evalPV1Pure f (consEnv (pairNat 0 w) (consEnv y ρ)) := fun y => by
    dsimp only [entryFn]
    rw [evalPV1Pure_comp_cons']
    congr 1; congr 1
    · simp only [evalPV1Pure_pairFn, evalPV1Pure_zero, evalPV1Pure_proj]; rfl
    · funext i; cases i using Fin.cases <;> rfl
  have hlenEq : evalPV1Pure lenTerm (consEnv w ρ) = evalTermPure ρ t := evalPV1Pure_termToFunc ρ t
  show ∀ y, y ≤ bitLen (evalTermPure ρ t) →
    Rz (consEnv y ρ) (seqGetNat (evalPV1Pure seqFn (consEnv w ρ)) y) φ
  intro y hyLe
  have hfit : bitLen (evalPV1Pure entryFn (consEnv y (consEnv w ρ))) ≤
      bitLen (evalPV1Pure (polyBoundFunc (b := false) (ctx + 1) wPoly) (consEnv w ρ)) := by
    apply bitLen_mono
    apply le_evalPV1_polyBoundFunc_of_bitLen
    refine Nat.le_trans (pv1_poly_bitLen entryFn (consEnv y (consEnv w ρ))) ?_
    have hmb : maxBitLen (consEnv y (consEnv w ρ)) ≤
        ((lenPoly lenTerm).max PolyBound.id).eval (maxBitLen (consEnv w ρ)) := by
      rw [maxBitLen_consEnv]
      apply Nat.max_le.mpr
      constructor
      · have h1 : bitLen y ≤ bitLen (evalPV1Pure lenTerm (consEnv w ρ)) := by
          rw [hlenEq]; exact Nat.le_trans (bitLen_le_self y) hyLe
        exact Nat.le_trans (Nat.le_trans h1 (pv1_poly_bitLen lenTerm (consEnv w ρ)))
          (PolyBound.le_eval_max_left _ _ _)
      · exact Nat.le_trans (by rw [PolyBound.eval_id]; exact Nat.le_succ _)
          (PolyBound.le_eval_max_right _ _ _)
    exact Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_comp _ _ _)
  dsimp only [seqFn]
  rw [seqGetNat_buildSeqPV1Func _ _ _ (consEnv w ρ) y (by rw [hlenEq]; exact hyLe) hfit, hentry]
  apply hf (consEnv y ρ) (pairNat 0 w)
  simp only [RzAll, fstNat_pairNat, sndNat_pairNat]
  exact ⟨(sat_le_bitLen_var_rename y ρ t).mpr hyLe, (rzAll_map_rename_succ y ρ w Γ).mpr hw⟩

private theorem fr_pind {ctx : Nat} {Γ : List (BussForm ctx)} {φ : BussForm (ctx + 1)}
    {t : PV1Term false ctx} (hφ : IsSigma1b φ = true)
    (ihBase : FeasRealizable Γ (φ.subst (substOne zeroTerm)))
    (ihStep : FeasRealizable
      (φ.subst (substZeroInPlace (halfTerm (.var 0))) :: Γ.map (·.rename Fin.succ)) φ) :
    FeasRealizable Γ (φ.subst (substOne t)) := by
  obtain ⟨fBase, hfBase⟩ := ihBase
  obtain ⟨fStep, hfStep⟩ := ihStep
  let pState : PolyBound := witBoundPoly φ
  let baseTrim : PV1Func false (ctx + 1) :=
    .comp (trimWitnessFunc φ) (Fin.cases fBase (Fin.cases (.zero (ctx + 1)) (fun i => .proj i.succ)))
  let rStep : PV1Func false (ctx + 3) :=
    .comp fStep (Fin.cases (pairFn (.proj 1) (.proj 2))
      (Fin.cases (.proj 0) (fun i => .proj i.succ.succ.succ)))
  let stepFn : PV1Func false (ctx + 3) :=
    .comp (trimWitnessFunc φ) (Fin.cases rStep (Fin.cases (.proj 0) (fun i => .proj i.succ.succ.succ)))
  let loopFn : PV1Func false (ctx + 2) :=
    .lrn baseTrim stepFn stepFn (polyBoundFunc (b := false) (ctx + 2) pState)
  let lenTerm : PV1Func false (ctx + 1) := .comp t.toFunc (fun i => .proj i.succ)
  refine ⟨.comp loopFn (Fin.cases lenTerm (fun i => .proj i)), fun ρ w hw => ?_⟩
  have hinv : ∀ cur : Nat,
      bitLen (evalPV1Pure loopFn (consEnv cur (consEnv w ρ))) ≤
        pState.eval (maxBitLen (consEnv cur ρ)) ∧
      witnessBool (consEnv cur ρ) (evalPV1Pure loopFn (consEnv cur (consEnv w ρ))) φ = true := by
    intro cur
    induction cur using Nat.strongRecOn with
    | ind c ihc =>
        cases c with
        | zero =>
            rw [evalPV1Pure_lrn, consEnv_zero, tailEnv_consEnv, evalLRN]
            have hbaseEq : evalPV1Pure baseTrim (consEnv w ρ) =
                evalPV1Pure (trimWitnessFunc φ)
                  (consEnv (evalPV1Pure fBase (consEnv w ρ)) (consEnv 0 ρ)) := by
              dsimp only [baseTrim]
              rw [evalPV1Pure_comp_cons']
              congr 1; congr 1
              funext i; cases i using Fin.cases <;> rfl
            rw [hbaseEq]
            have h1 := trimWitnessFunc_spec φ (consEnv 0 ρ) (evalPV1Pure fBase (consEnv w ρ))
            refine ⟨h1.1, h1.2 ?_⟩
            have hr0 := hfBase ρ w hw
            rw [rz_substOne_iff] at hr0
            exact (rz_iff_wb _ _ φ hφ).mp hr0
        | succ m =>
            have hprev := ihc ((m + 1) / 2) (Nat.div_lt_self (Nat.succ_pos m) (by decide))
            rw [evalPV1Pure_lrn, consEnv_zero, tailEnv_consEnv, evalLRN]
            simp only [ite_self]
            set prev := evalLRN (evalPV1Pure baseTrim (consEnv w ρ))
              (fun cur prev => evalPV1Pure stepFn (consEnv cur (consEnv prev (consEnv w ρ))))
              (fun cur prev => evalPV1Pure stepFn (consEnv cur (consEnv prev (consEnv w ρ))))
              (fun cur => evalPV1Pure (polyBoundFunc (b := false) (ctx + 2) pState)
                (consEnv cur (consEnv w ρ))) ((m + 1) / 2)
            have hprevEq : evalPV1Pure loopFn (consEnv ((m + 1) / 2) (consEnv w ρ)) = prev := rfl
            rw [hprevEq] at hprev
            have hmb_full : maxBitLen (consEnv (m + 1) ρ) ≤
                maxBitLen (consEnv (m + 1) (consEnv w ρ)) := by
              rw [maxBitLen_consEnv, maxBitLen_consEnv, maxBitLen_consEnv]
              exact Nat.max_le.mpr ⟨Nat.le_max_left _ _,
                Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)⟩
            have hrStepEq : evalPV1Pure rStep (consEnv (m + 1) (consEnv prev (consEnv w ρ))) =
                evalPV1Pure fStep (consEnv (pairNat prev w) (consEnv (m + 1) ρ)) := by
              dsimp only [rStep]
              rw [evalPV1Pure_comp_cons']
              congr 1; congr 1
              · simp only [evalPV1Pure_pairFn, evalPV1Pure_proj]; rfl
              · funext i; cases i using Fin.cases <;> rfl
            have hstepEq : evalPV1Pure stepFn (consEnv (m + 1) (consEnv prev (consEnv w ρ))) =
                evalPV1Pure (trimWitnessFunc φ)
                  (consEnv (evalPV1Pure fStep (consEnv (pairNat prev w) (consEnv (m + 1) ρ)))
                    (consEnv (m + 1) ρ)) := by
              dsimp only [stepFn]
              rw [evalPV1Pure_comp_cons', hrStepEq]
              congr 1; congr 1
              funext i; cases i using Fin.cases <;> rfl
            have hstepProp :
                bitLen (evalPV1Pure stepFn (consEnv (m + 1) (consEnv prev (consEnv w ρ)))) ≤
                  pState.eval (maxBitLen (consEnv (m + 1) ρ)) ∧
                witnessBool (consEnv (m + 1) ρ)
                  (evalPV1Pure stepFn (consEnv (m + 1) (consEnv prev (consEnv w ρ)))) φ = true := by
              rw [hstepEq]
              have h1 := trimWitnessFunc_spec φ (consEnv (m + 1) ρ)
                (evalPV1Pure fStep (consEnv (pairNat prev w) (consEnv (m + 1) ρ)))
              refine ⟨h1.1, h1.2 ?_⟩
              have hres := hfStep (consEnv (m + 1) ρ) (pairNat prev w) (by
                simp only [RzAll, fstNat_pairNat, sndNat_pairNat]
                refine ⟨?_, (rzAll_map_rename_succ _ ρ w Γ).mpr hw⟩
                rw [rz_substHalf_iff]
                exact (rz_iff_wb _ _ φ hφ).mpr hprev.2)
              exact (rz_iff_wb _ _ φ hφ).mp hres
            have hbd_le : evalPV1Pure stepFn (consEnv (m + 1) (consEnv prev (consEnv w ρ))) ≤
                evalPV1Pure (polyBoundFunc (b := false) (ctx + 2) pState)
                  (consEnv (m + 1) (consEnv w ρ)) := by
              apply le_evalPV1_polyBoundFunc_of_bitLen
              exact Nat.le_trans hstepProp.1 (PolyBound.eval_mono _ hmb_full)
            change bitLen (min (evalPV1Pure stepFn (consEnv (m + 1) (consEnv prev (consEnv w ρ))))
                (evalPV1Pure (polyBoundFunc (b := false) (ctx + 2) pState)
                  (consEnv (m + 1) (consEnv w ρ)))) ≤ _ ∧
              witnessBool (consEnv (m + 1) ρ)
                (min (evalPV1Pure stepFn (consEnv (m + 1) (consEnv prev (consEnv w ρ))))
                  (evalPV1Pure (polyBoundFunc (b := false) (ctx + 2) pState)
                    (consEnv (m + 1) (consEnv w ρ)))) φ = true
            rw [Nat.min_eq_left hbd_le]
            exact hstepProp
  have hlenEq : evalPV1Pure lenTerm (consEnv w ρ) = evalTermPure ρ t := evalPV1Pure_termToFunc ρ t
  rw [evalPV1Pure_comp_cons_proj, hlenEq, rz_substOne_iff]
  exact (rz_iff_wb _ _ φ hφ).mpr (hinv (evalTermPure ρ t)).2

private theorem fr_pindGG {ctx : Nat} {Γ : List (BussForm ctx)} {φ : BussForm (ctx + 1)}
    {t : PV1Term false ctx}
    (ihBase : FeasRealizable Γ ((gg φ).subst (substOne zeroTerm)))
    (ihStep : FeasRealizable
      ((gg φ).subst (substZeroInPlace (halfTerm (.var 0))) :: Γ.map (·.rename Fin.succ)) (gg φ)) :
    FeasRealizable Γ ((gg φ).subst (substOne t)) := by
  obtain ⟨f0, hf0⟩ := ihBase
  obtain ⟨f1, hf1⟩ := ihStep
  have hcf : ∀ σ : Fin (ctx + 1) → PV1Term false ctx, IsCF ((gg φ).subst σ) = true := fun σ => by
    rw [isCF_subst]; exact isCF_gg φ
  refine ⟨.zero _, fun ρ w hw => ?_⟩
  rw [rz_cf_iff _ _ _ (hcf _), sat_substOne_iff]
  refine nat_pind (P := fun x => Sat (consEnv x ρ) (gg φ)) ?_ (fun m hm => ?_) _
  · exact (sat_substZero_iff ρ (gg φ)).mp (rz_implies_sat _ _ _ (hf0 ρ w hw))
  · refine rz_implies_sat _ _ _ (hf1 (consEnv (m + 1) ρ) (pairNat 0 w) ?_)
    simp only [RzAll, fstNat_pairNat, sndNat_pairNat]
    refine ⟨?_, (rzAll_map_rename_succ _ ρ w Γ).mpr hw⟩
    rw [rz_substHalf_iff, rz_cf_iff _ _ _ (isCF_gg φ)]
    exact hm

/-- **Feasible realizability of the feasible fragment of `IS¹₂` (`is12_feasible_realizability`).**
Every derivation of `Γ ⇒ C` in `IS12Gen true cutSig pm` — with unrestricted cuts,
`Σ₁ᵇ`-`PIND`, and (optionally) `PIND` for Gödel–Gentzen images — yields a single Cobham `PV₁`
function mapping every realizer of `Γ` to a realizer of `C`. -/
theorem is12_feasible_realizability {cutSig : Bool} {pm : PindMode} {ctx : Nat}
    {Γ : List (BussForm ctx)} {C : BussForm ctx} (π : IS12Gen true cutSig pm Γ C) :
    FeasRealizable Γ C := by
  induction π with
  | ax h => exact fr_ax h
  | basicAx h => exact fr_basicAx h
  | botL h => exact fr_botL h
  | topR => exact ⟨.zero _, fun _ _ _ => trivial⟩
  | weaken hs _ ih => exact fr_weaken hs ih
  | eqRefl t => exact ⟨.zero _, fun _ _ _ => rfl⟩
  | eqSubst t₁ t₂ φ => exact fr_eqSubst t₁ t₂ φ
  | negL _ ih => exact fr_negL ih
  | negR _ ih => exact fr_negR ih
  | conjL _ ih => exact fr_conjL ih
  | conjR _ _ ih1 ih2 => exact fr_conjR ih1 ih2
  | disjL _ _ ih1 ih2 => exact fr_disjL ih1 ih2
  | disjR1 _ ih => exact fr_disjR1 ih
  | disjR2 _ ih => exact fr_disjR2 ih
  | implL _ _ ih1 ih2 => exact fr_implL ih1 ih2
  | implR h _ ih => exact fr_implR (h rfl) ih
  | cut A _ _ _ ih1 ih2 => exact fr_cut ih1 ih2
  | exBL _ ih => exact fr_exBL ih
  | exBR u _ _ ih1 ih2 => exact fr_exBR u ih1 ih2
  | allBL u h _ _ ih1 ih2 => exact fr_allBL u (h rfl) ih1 ih2
  | allBR _ ih => exact fr_allBR ih
  | exSharpL _ ih => exact fr_exSharpL ih
  | exSharpR u _ _ ih1 ih2 => exact fr_exSharpR u ih1 ih2
  | allSharpL u _ _ ih1 ih2 => exact fr_allSharpL u ih1 ih2
  | allSharpR _ ih => exact fr_allSharpR ih
  | pind φ t _ hφ _ _ ih0 ih1 => exact fr_pind hφ ih0 ih1
  | pindGG φ t _ _ _ _ ih0 ih1 => exact fr_pindGG ih0 ih1

/-! ## Section 3: Witnessing Corollaries -/

/-- Evaluate a realizer function on the empty context realizer `0`. -/
private theorem eval_closed {ctx : Nat} (f : PV1Func false (ctx + 1)) (ρ : Fin ctx → Nat) :
    evalPV1Pure (.comp f (Fin.cases (.zero ctx) (fun i => .proj i))) ρ =
      evalPV1Pure f (consEnv 0 ρ) := by
  rw [evalPV1Pure_comp_cons_proj]
  rfl

/-- **Feasible existence property (`is12_feasible_existence_property`).** If the feasible
fragment proves `∃y ≤ t(x⃗), φ(x⃗, y)` — for an *arbitrary* bounded formula `φ` and with free
variables `x⃗` — then an explicit Cobham `PV₁` function `g` computes a witness:
`g(x⃗) ≤ t(x⃗) ∧ φ(x⃗, g(x⃗))` for all `x⃗`. -/
theorem is12_feasible_existence_property {cutSig : Bool} {pm : PindMode} {ctx : Nat}
    {t : PV1Term false ctx} {φ : BussForm (ctx + 1)}
    (π : IS12Gen true cutSig pm [] (.exB t φ)) :
    ∃ g : PV1Func false ctx, ∀ ρ : Fin ctx → Nat,
      evalPV1Pure g ρ ≤ evalTermPure ρ t ∧ Sat (consEnv (evalPV1Pure g ρ) ρ) φ := by
  obtain ⟨f, hf⟩ := is12_feasible_realizability π
  refine ⟨fstFn (.comp f (Fin.cases (.zero ctx) (fun i => .proj i))), fun ρ => ?_⟩
  have h := hf ρ 0 trivial
  rw [evalPV1Pure_fstFn, eval_closed]
  exact ⟨h.1, rz_implies_sat _ _ φ h.2⟩

/-- **Buss's `Σ₁ᵇ` witnessing theorem for `IS¹₂` in `FP` (`is12_sigma1b_witnessing_in_fp`).**
If the feasible fragment of `IS¹₂` (unrestricted cuts, `Σ₁ᵇ`-`PIND`) proves
`∀x ∃y ≤ t(x), φ(x, y)` with `φ ∈ Σ₁ᵇ`, then a polynomial-time clocked `BinaryMachine`
transducer computes a witness from the binary encoding of `x`. The `Σ₁ᵇ` hypothesis is the classical
form of the statement; the extraction itself works for every bounded `φ`
(`is12_feasible_existence_property`). -/
theorem is12_sigma1b_witnessing_in_fp {cutSig : Bool} {pm : PindMode} {t : PV1Term false 1}
    {φ : BussForm 2} (_hφ : IsSigma1b φ = true) (π : IS12Gen true cutSig pm [] (.exB t φ)) :
    ∃ g : Word → Word, BMPolyTimeFn g ∧
      ∀ x : Nat,
        let y := bitsToNat (g (natToBits x))
        y ≤ evalTermPure (fun _ => x) t ∧ Sat (consEnv y (fun _ => x)) φ := by
  obtain ⟨g, hg⟩ := is12_feasible_existence_property π
  refine ⟨fun w => natToBits (evalPV1Pure g (fun _ => bitsToNat w)),
    pv1_unary_to_bmPolyTimeFn g, fun x => ?_⟩
  simp only [bitsToNat_natToBits]
  exact hg (fun _ => x)

/-- **Feasible disjunction property (`is12_feasible_disjunction_property`).** If the feasible
fragment proves `φ(x⃗) ∨ ψ(x⃗)` (arbitrary bounded `φ`, `ψ`, free variables `x⃗`), then a `PV₁`
function `d` decides which disjunct holds: `d(x⃗) = 0` forces `φ(x⃗)` and `d(x⃗) ≠ 0` forces
`ψ(x⃗)`. -/
theorem is12_feasible_disjunction_property {cutSig : Bool} {pm : PindMode} {ctx : Nat}
    {φ ψ : BussForm ctx} (π : IS12Gen true cutSig pm [] (.disj φ ψ)) :
    ∃ d : PV1Func false ctx, ∀ ρ : Fin ctx → Nat,
      (evalPV1Pure d ρ = 0 → Sat ρ φ) ∧ (evalPV1Pure d ρ ≠ 0 → Sat ρ ψ) := by
  obtain ⟨f, hf⟩ := is12_feasible_realizability π
  let r : PV1Func false ctx := .comp f (Fin.cases (.zero ctx) (fun i => .proj i))
  have hr : ∀ ρ, Rz ρ (evalPV1Pure r ρ) (.disj φ ψ) := fun ρ => by
    dsimp only [r]
    rw [eval_closed]
    exact hf ρ 0 trivial
  by_cases hp : (IsSigma1b φ && IsSigma1b ψ) = true
  · have hφ : IsSigma1b φ = true := (Bool.and_eq_true_iff.mp hp).1
    let chk : PV1Func false ctx := .comp (witnessCheckFunc φ) (Fin.cases (fstFn r) (fun i => .proj i))
    refine ⟨iteFn chk (.zero ctx) (onePV1 ctx), fun ρ => ?_⟩
    have hchk : evalPV1Pure chk ρ = if witnessBool ρ (fstNat (evalPV1Pure r ρ)) φ then 1 else 0 := by
      dsimp only [chk]
      rw [evalPV1Pure_comp_cons_proj, evalPV1Pure_fstFn]
      exact evalPV1Pure_witnessCheckFunc φ hφ ρ _
    have hd := (rz_disj_pure hp).mp (hr ρ)
    rw [evalPV1Pure_iteFn, hchk]
    cases hwb : witnessBool ρ (fstNat (evalPV1Pure r ρ)) φ with
    | true =>
        simp only [↓reduceIte, Nat.one_ne_zero, evalPV1Pure_zero]
        exact ⟨fun _ => rz_implies_sat _ _ φ ((rz_iff_wb _ _ φ hφ).mpr hwb), fun h => (h rfl).elim⟩
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, evalPV1Pure_onePV1]
        refine ⟨fun h => (Nat.one_ne_zero h).elim, fun _ => ?_⟩
        rcases hd with h | h
        · rw [(rz_iff_wb _ _ φ hφ).mp h] at hwb; exact Bool.noConfusion hwb
        · exact rz_implies_sat _ _ ψ h
  · refine ⟨fstFn r, fun ρ => ?_⟩
    have hd := (rz_disj_tagged hp).mp (hr ρ)
    rw [evalPV1Pure_fstFn]
    rcases hd with ⟨h0, h⟩ | ⟨h0, h⟩
    · exact ⟨fun _ => rz_implies_sat _ _ φ h, fun h' => (h' h0).elim⟩
    · exact ⟨fun h' => (h0 h').elim, fun _ => rz_implies_sat _ _ ψ h⟩

/-- **Intuitionistic `NP`-decidability witnessing (`is12_lem_on_np_implies_in_p`).** If the
feasible fragment of `IS¹₂` proves the excluded middle `∀x (φ(x) ∨ ¬φ(x))`, then `φ` is decided by
an explicit `PV₁` function and hence by a polynomial-time clocked `BinaryMachine`. For a `Σ₁ᵇ`
formula `φ` (an `NP` predicate) this places `φ` in `P`; in contrast, classical `S12Full` proves
`φ ∨ ¬φ` for every bounded formula (`PNP.IntuitionisticS12Core.s12_full_proves_lem`). -/
theorem is12_lem_on_np_implies_in_p {cutSig : Bool} {pm : PindMode} {φ : BussForm 1}
    (π : IS12Gen true cutSig pm [] (.disj φ (.neg φ))) :
    ∃ d : PV1Func false 1,
      (∀ x : Nat, evalPV1Pure d (fun _ => x) = 0 ↔ Sat (fun _ => x) φ) ∧
      BMPolyTimeFn (fun w : Word => natToBits (evalPV1Pure d (fun _ => bitsToNat w))) := by
  obtain ⟨d, hd⟩ := is12_feasible_disjunction_property π
  refine ⟨d, fun x => ⟨fun h => (hd _).1 h, fun hs => ?_⟩, pv1_unary_to_bmPolyTimeFn d⟩
  by_cases hz : evalPV1Pure d (fun _ => x) = 0
  · exact hz
  · exact ((hd _).2 hz hs).elim

/-- The Buss normal-form witnessing theorem is recovered: every `IS12Proof` of a bounded
existential is feasibly realizable, hence `PV₁`-witnessed. -/
theorem is12_normal_form_existence_property {ctx : Nat} {t : PV1Term false ctx}
    {φ : BussForm (ctx + 1)} (π : IS12Proof [] (.exB t φ)) :
    ∃ g : PV1Func false ctx, ∀ ρ : Fin ctx → Nat,
      evalPV1Pure g ρ ≤ evalTermPure ρ t ∧ Sat (consEnv (evalPV1Pure g ρ) ρ) φ :=
  is12_feasible_existence_property (is12_normal_form_embeds π)

/-- Non-vacuous instance exercising the `PIND` realizer: from the concrete `IS¹₂` derivation of
`∃y ≤ x, y = x` (proved by `Σ₁ᵇ`-`PIND` in `PNP.BussS12Witnessing`), realizability extracts a
`PV₁` function computing the witness `y = x`. -/
theorem concrete_pind_realizer_computes_identity :
    ∃ g : PV1Func false 1, ∀ x : Nat, evalPV1Pure g (fun _ => x) = x := by
  obtain ⟨g, hg⟩ := is12_normal_form_existence_property concrete_is12_pind_self_witness
  refine ⟨g, fun x => ?_⟩
  exact (hg (fun _ => x)).2

end PNP.IS12PolyTimeWitnessing
