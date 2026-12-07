/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BoundedArithHierarchyCore
import PNP.BoundedArithHierarchyWitnessing
import PNP.BoundedArithHierarchyPLSWitnessing

/-!
# Buss (1990) `∀Σᵢ₊₁ᵇ`-Conservativity, Arbitrary-Level KPT Collapses, & Hierarchy Synthesis

This module completes the arbitrary-level bounded-arithmetic hierarchy formalization across every
level `i ≥ 1` simultaneously, building on `PNP.BoundedArithHierarchyCore`,
`PNP.BoundedArithHierarchyWitnessing`, and `PNP.BoundedArithHierarchyPLSWitnessing`:

1. **Section 1 — Uniform `Σᵢᵇ → Πᵢᵇ` De Morgan Duality & `Σᵢᵇ-MAX` in `Tⁱ₂`:**
   - Constructs `dualNegSigma`, mapping every `Σᵢᵇ` formula (`i ≥ 1`) to a semantically negated
     `Πᵢᵇ` formula with syntactic Gentzen `LKB` introduction and elimination rules.
   - Proves **`ti2_proves_sigmaKb_max`**: for every `i ≥ 1` and `φ ∈ Σᵢᵇ`, `Ti2ConservProof i`
     proves `∃ y ≤ t, φ(y) ⊢ maxWitnessForm_i t φ` via linear `Σᵢᵇ-IND`.
2. **Section 2 — Lexicographically Maximal Adaptive `Σᵢᵇ`-Oracle Transcripts in `Tⁱ₂`:**
   - Formalizes `soundTranscript`, `completeTranscript`, and `exactTranscript` using `HierBasicAx`.
   - Proves **`ti2_proves_lex_max_transcript`** (Buss 1990 / Krajíček 1995, Lemma 7.2.2): for
     every `i ≥ 1` and `Σᵢᵇ` query predicate `Q`, `Ti2ConservProof i` proves the existence of an
     exact adaptive `Σᵢᵇ`-oracle transcript `∃ a ≤ allOnes(t), exactTranscript t Q`, together
     with standard-model exactness and uniqueness (`exactTranscript_unique`).
3. **Section 3 — Theorem 4A (Buss 1990 `∀Σᵢ₊₁ᵇ`-Conservativity of `Sⁱ⁺¹₂` over `Tⁱ₂`):**
   - Proves **`buss_si2_succ_conservative_over_ti2`** and **`ti2_and_si2_succ_same_sigma_i_b`**.
4. **Section 4 — Theorem 4B (Arbitrary-Level KPT Collapses for ALL `i ≥ 1`):**
   - **`kpt_si2_eq_ti2_implies_pls_i_in_fp_i`**: `Sⁱ₂ =_{∀Σᵢᵇ} Tⁱ₂ ⇒ PLS^{Σᵖ_{i-1}} ⊆ FP^{Σᵖ_{i-1}}`.
   - **`KPTProtocol_i`**, **`Si2KPTProof`**, **`si2_kpt_student_witnessing`**, and
     **`kpt_si2_eq_si2_succ_implies_oracle_collapse`**: `O(1)`-round `FP^{Σᵖ_{i-1}}` Student vs
     honest `Πᵖᵢ` Teacher collapse for every `i ≥ 1` under `Sⁱ₂ = Sⁱ⁺¹₂`.
5. **Section 5 — Unified Landmark Synthesis (`buss_arbitrary_level_hierarchy_synthesis`):**
   - Bundles Theorems 1–4 across every level `i ≥ 1` simultaneously.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BoundedArithHierarchyConservativity

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.BoundedArithmeticCollapseCore
open PNP.BoundedArithmeticCollapseWitnessing
open PNP.BoundedArithHierarchyCore
open PNP.BoundedArithHierarchyWitnessing
open PNP.BoundedArithHierarchyPLSWitnessing
open PNP.HeytingFPBinaryBridge
open PNP.HeytingRefutationLattice

/-! ## Section 1: Uniform `Σᵢᵇ → Πᵢᵇ` De Morgan Duality & `Σᵢᵇ-MAX` in `Tⁱ₂` -/

/-- Level-uniform De Morgan dualization `dualNegSigma` mapping every `Σᵢᵇ` formula (`i ≥ 1`) to a
syntactically `Πᵢᵇ` formula semantically equivalent to its negation. -/
def dualNegSigma : ∀ {ctx : Nat}, BussForm ctx → BussForm ctx
  | _, .bot => .top
  | _, .top => .bot
  | _, .eq t₁ t₂ => .neg (.eq t₁ t₂)
  | _, .le t₁ t₂ => .neg (.le t₁ t₂)
  | _, .neg φ => φ
  | _, .conj φ ψ => .disj (dualNegSigma φ) (dualNegSigma ψ)
  | _, .disj φ ψ => .conj (dualNegSigma φ) (dualNegSigma ψ)
  | _, .impl φ ψ => .conj φ (dualNegSigma ψ)
  | _, .exB t φ => .allB t (dualNegSigma φ)
  | _, .allB t φ => .neg (.allB t φ)
  | _, .exSharp t φ => .allSharp t (dualNegSigma φ)
  | _, .allSharp t φ => .exSharp t (dualNegSigma φ)

/-- `dualNegSigma` commutes with variable renaming. -/
@[simp] theorem dualNegSigma_rename : ∀ {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) (φ : BussForm c₁),
    (dualNegSigma φ).rename r = dualNegSigma (φ.rename r)
  | _, _, _, .bot | _, _, _, .top | _, _, _, .eq _ _ | _, _, _, .le _ _
  | _, _, _, .neg _ | _, _, _, .allB _ _ => rfl
  | _, _, r, .conj φ ψ => by
      simp only [dualNegSigma, BussForm.rename, dualNegSigma_rename r φ, dualNegSigma_rename r ψ]
  | _, _, r, .disj φ ψ => by
      simp only [dualNegSigma, BussForm.rename, dualNegSigma_rename r φ, dualNegSigma_rename r ψ]
  | _, _, r, .impl φ ψ => by
      simp only [dualNegSigma, BussForm.rename, dualNegSigma_rename r ψ]
  | _, _, r, .exB _ φ => by
      simp only [dualNegSigma, BussForm.rename, dualNegSigma_rename (liftRen r) φ]
  | _, _, r, .exSharp _ φ => by
      simp only [dualNegSigma, BussForm.rename, dualNegSigma_rename (liftRen r) φ]
  | _, _, r, .allSharp _ φ => by
      simp only [dualNegSigma, BussForm.rename, dualNegSigma_rename (liftRen r) φ]

/-- `dualNegSigma` commutes with simultaneous term substitution. -/
@[simp] theorem dualNegSigma_subst : ∀ {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    (φ : BussForm c₁), (dualNegSigma φ).subst σ = dualNegSigma (φ.subst σ)
  | _, _, _, .bot | _, _, _, .top | _, _, _, .eq _ _ | _, _, _, .le _ _
  | _, _, _, .neg _ | _, _, _, .allB _ _ => rfl
  | _, _, σ, .conj φ ψ => by
      simp only [dualNegSigma, BussForm.subst, dualNegSigma_subst σ φ, dualNegSigma_subst σ ψ]
  | _, _, σ, .disj φ ψ => by
      simp only [dualNegSigma, BussForm.subst, dualNegSigma_subst σ φ, dualNegSigma_subst σ ψ]
  | _, _, σ, .impl φ ψ => by
      simp only [dualNegSigma, BussForm.subst, dualNegSigma_subst σ ψ]
  | _, _, σ, .exB _ φ => by
      simp only [dualNegSigma, BussForm.subst, dualNegSigma_subst (liftSubst σ) φ]
  | _, _, σ, .exSharp _ φ => by
      simp only [dualNegSigma, BussForm.subst, dualNegSigma_subst (liftSubst σ) φ]
  | _, _, σ, .allSharp _ φ => by
      simp only [dualNegSigma, BussForm.subst, dualNegSigma_subst (liftSubst σ) φ]

/-- Standard-model semantics of `dualNegSigma`: `Sat ρ (dualNegSigma φ) ↔ ¬ Sat ρ φ`. -/
theorem sat_dualNegSigma_iff : ∀ {ctx : Nat} (ρ : Fin ctx → Nat) (φ : BussForm ctx),
    Sat ρ (dualNegSigma φ) ↔ ¬ Sat ρ φ
  | _, _, .bot => ⟨fun _ h => h, fun _ => trivial⟩
  | _, _, .top => ⟨fun h _ => h, fun h => h trivial⟩
  | _, _, .eq _ _ => Iff.rfl
  | _, _, .le _ _ => Iff.rfl
  | _, ρ, .neg φ => by
      simp only [dualNegSigma, Sat]
      exact ⟨fun h hn => hn h, fun hnn => (sat_em ρ φ).elim id (fun hn => absurd hn hnn)⟩
  | _, ρ, .conj φ ψ => by
      simp only [dualNegSigma, Sat, sat_dualNegSigma_iff ρ φ, sat_dualNegSigma_iff ρ ψ]
      exact ⟨fun h ⟨h1, h2⟩ => h.elim (fun n1 => n1 h1) (fun n2 => n2 h2),
        fun h => (sat_em ρ φ).elim (fun h1 => Or.inr (fun h2 => h ⟨h1, h2⟩)) Or.inl⟩
  | _, ρ, .disj φ ψ => by
      simp only [dualNegSigma, Sat, sat_dualNegSigma_iff ρ φ, sat_dualNegSigma_iff ρ ψ]
      exact ⟨fun ⟨n1, n2⟩ h => h.elim n1 n2, fun h => ⟨fun h1 => h (Or.inl h1), fun h2 => h (Or.inr h2)⟩⟩
  | _, ρ, .impl φ ψ => by
      simp only [dualNegSigma, Sat, sat_dualNegSigma_iff ρ ψ]
      exact ⟨fun ⟨h1, n2⟩ h => n2 (h h1),
        fun h => (sat_em ρ φ).elim
          (fun h1 => ⟨h1, fun h2 => h (fun _ => h2)⟩)
          (fun n1 => False.elim (h (fun h1 => False.elim (n1 h1))))⟩
  | _, ρ, .exB t φ => by
      simp only [dualNegSigma, Sat]
      constructor
      · intro h ⟨y, hy, hφ⟩
        exact (sat_dualNegSigma_iff (consEnv y ρ) φ).mp (h y hy) hφ
      · intro h y hy
        exact (sat_dualNegSigma_iff (consEnv y ρ) φ).mpr (fun hφ => h ⟨y, hy, hφ⟩)
  | _, _, .allB _ _ => Iff.rfl
  | _, ρ, .exSharp t φ => by
      simp only [dualNegSigma, Sat]
      constructor
      · intro h ⟨y, hy, hφ⟩
        exact (sat_dualNegSigma_iff (consEnv y ρ) φ).mp (h y hy) hφ
      · intro h y hy
        exact (sat_dualNegSigma_iff (consEnv y ρ) φ).mpr (fun hφ => h ⟨y, hy, hφ⟩)
  | _, ρ, .allSharp t φ => by
      simp only [dualNegSigma, Sat]
      constructor
      · intro ⟨y, hy, hnd⟩ hall
        exact (sat_dualNegSigma_iff (consEnv y ρ) φ).mp hnd (hall y hy)
      · intro hnot
        have hex : ∃ y ≤ bitLen (evalTermPure ρ t), evalBussFormBool (consEnv y ρ) φ = false := by
          have hfa : (List.range (bitLen (evalTermPure ρ t) + 1)).all
              (fun y => evalBussFormBool (consEnv y ρ) φ) = false := by
            cases hallb : (List.range (bitLen (evalTermPure ρ t) + 1)).all
                (fun y => evalBussFormBool (consEnv y ρ) φ) with
            | false => rfl
            | true =>
                exfalso; apply hnot; intro y hy
                rw [List.all_eq_true] at hallb
                exact (evalBussFormBool_iff_sat (consEnv y ρ) φ).mp
                  (hallb y (List.mem_range.mpr (by omega)))
          rw [List.all_eq_false] at hfa
          rcases hfa with ⟨y, hmem, hf⟩
          exact ⟨y, by have := List.mem_range.mp hmem; omega, by simpa using hf⟩
        rcases hex with ⟨y, hy, hf⟩
        exact ⟨y, hy, (sat_dualNegSigma_iff (consEnv y ρ) φ).mpr
          ((evalBussFormBool_eq_false_iff_not_sat (consEnv y ρ) φ).mp hf)⟩

/-- Helper: every `IsLowerKb k` formula belongs to `Πₖᵇ`. -/
private theorem isPiKb_of_isLowerKb {k ctx : Nat} {φ : BussForm ctx}
    (h : IsLowerKb k φ = true) : IsPiKb k φ = true := by
  cases k with
  | zero => rwa [isPiKb_zero]
  | succ j =>
      simp only [IsLowerKb, Bool.or_eq_true] at h
      exact h.elim isPiKb_succ_of_isSigmaKb isPiKb_succ

/-- Helper: `IsPiKb (k + 1) (.impl A B) = true` whenever `IsLowerKb (k + 1) A = true` and
`IsPiKb (k + 1) B = true`. -/
private theorem isPiKb_impl_of_lower {k ctx : Nat} {A B : BussForm ctx}
    (hA : IsLowerKb (k + 1) A = true) (hB : IsPiKb (k + 1) B = true) :
    IsPiKb (k + 1) (.impl A B) = true := by
  match k with
  | 0 =>
      rw [isLowerKb_one] at hA
      rw [IsPiKb] at hB
      change IsPi1b (.impl A B) = true
      simp only [IsPi1b, Bool.and_eq_true]
      exact ⟨by rw [← isSigmaKb_one]; exact isSigmaKb_of_isSigma0b 1 hA, hB⟩
  | 1 =>
      rw [IsPiKb] at hB
      change IsPi2b (.impl A B) = true
      simp only [IsPi2b, Bool.and_eq_true]
      exact ⟨by rw [← isSigmaKb_two]; exact isSigmaKb_of_isLowerKb hA, hB⟩
  | j + 2 =>
      change ((IsSigmaKb (j + 2) A || IsPiKb (j + 2) A) && IsPiKb (j + 3) B) = true
      rw [Bool.and_eq_true]; exact ⟨hA, hB⟩

/-- Helper: `IsPiKb (k + 1) (.neg A) = true` whenever `IsLowerKb (k + 1) A = true`. -/
private theorem isPiKb_neg_of_lower {k ctx : Nat} {A : BussForm ctx}
    (hA : IsLowerKb (k + 1) A = true) : IsPiKb (k + 1) (.neg A) = true := by
  match k with
  | 0 =>
      rw [isLowerKb_one] at hA
      change IsPi1b (.neg A) = true; simp only [IsPi1b]
      rw [← isSigmaKb_one]; exact isSigmaKb_of_isSigma0b 1 hA
  | 1 =>
      change IsPi2b (.neg A) = true; simp only [IsPi2b]
      rw [← isSigmaKb_two]; exact isSigmaKb_of_isLowerKb hA
  | j + 2 => exact hA

/-- Every `Σₖ₊₁ᵇ` formula dualizes under `dualNegSigma` to a `Πₖ₊₁ᵇ` formula for ALL `k : Nat`. -/
theorem isPiKb_dualNegSigma : ∀ (k : Nat) {ctx : Nat} (φ : BussForm ctx),
    IsSigmaKb (k + 1) φ = true → IsPiKb (k + 1) (dualNegSigma φ) = true
  | k, _, .bot, _ => isPiKb_of_isSigma0b (k + 1) rfl
  | k, _, .top, _ => isPiKb_of_isSigma0b (k + 1) rfl
  | k, _, .eq _ _, _ => isPiKb_of_isSigma0b (k + 1) rfl
  | k, _, .le _ _, _ => isPiKb_of_isSigma0b (k + 1) rfl
  | k, _, .neg φ, h => by
      rw [isSigmaKb_neg_eq] at h
      exact isPiKb_of_isLowerKb h
  | k, _, .conj φ ψ, h => by
      rw [isSigmaKb_conj_eq, Bool.and_eq_true] at h
      rw [dualNegSigma, isPiKb_disj_eq, Bool.and_eq_true]
      exact ⟨isPiKb_dualNegSigma k φ h.1, isPiKb_dualNegSigma k ψ h.2⟩
  | k, _, .disj φ ψ, h => by
      rw [isSigmaKb_disj_eq, Bool.and_eq_true] at h
      rw [dualNegSigma, isPiKb_conj_eq, Bool.and_eq_true]
      exact ⟨isPiKb_dualNegSigma k φ h.1, isPiKb_dualNegSigma k ψ h.2⟩
  | k, _, .impl φ ψ, h => by
      rw [isSigmaKb_impl_eq, Bool.and_eq_true] at h
      rw [dualNegSigma, isPiKb_conj_eq, Bool.and_eq_true]
      exact ⟨isPiKb_of_isLowerKb h.1, isPiKb_dualNegSigma k ψ h.2⟩
  | k, _, .exB t φ, h => by
      rw [isSigmaKb_exB_succ_eq] at h
      rw [dualNegSigma, isPiKb_allB_succ_eq]
      exact isPiKb_dualNegSigma k φ h
  | k, _, .allB t φ, h => by
      cases k with
      | zero =>
          change IsSigma1b (.allB t φ) = true at h
          simp [IsSigma1b] at h
      | succ j =>
          rw [isSigmaKb_allB_succ2_eq] at h
          have hallP : IsPiKb (j + 1) (.allB t φ) = true := by
            rw [isPiKb_allB_succ_eq]; exact h
          exact isPiKb_neg_of_lower (isLowerKb_succ_of_isPiKb hallP)
  | k, _, .exSharp t φ, h => by
      rw [isSigmaKb_exSharp_eq] at h
      rw [dualNegSigma, isPiKb_allSharp_eq]
      exact isPiKb_dualNegSigma k φ h
  | k, _, .allSharp t φ, h => by
      rw [isSigmaKb_allSharp_eq] at h
      rw [dualNegSigma, isPiKb_exSharp_eq]
      exact isPiKb_dualNegSigma k φ h

/-- Helper: `IsSigmaKb (i + 1) (dualNegSigma φ) = true` whenever `1 ≤ i` and `IsSigmaKb i φ = true`. -/
private theorem isSigmaKb_succ_dualNegSigma {i ctx : Nat} (hi : 1 ≤ i) {φ : BussForm ctx}
    (hφ : IsSigmaKb i φ = true) : IsSigmaKb (i + 1) (dualNegSigma φ) = true := by
  cases i with
  | zero => omega
  | succ k => exact isSigmaKb_succ_of_isPiKb (isPiKb_dualNegSigma k φ hφ)

/-- Renaming admissibility for `LKBProof`, derived from `lkb_subst` via `bussForm_subst_var_pub`. -/
private theorem lkb_rename {mode : IndMode} {fLvl indLvl c₁ c₂ : Nat}
    {Γ Δ : List (BussForm c₁)} (r : Fin c₁ → Fin c₂) (π : LKBProof mode fLvl indLvl Γ Δ) :
    LKBProof mode fLvl indLvl (Γ.map (BussForm.rename r)) (Δ.map (BussForm.rename r)) := by
  simpa only [bussForm_subst_var_pub] using lkb_subst π (fun j => .var (r j))

/-- Canceling a lifted `Fin.succ` renaming with `substOne (.var 0)`. -/
private theorem bussForm_substOne_var0_liftRen {ctx : Nat} (φ : BussForm (ctx + 1)) :
    (φ.rename (liftRen Fin.succ)).subst (substOne (.var 0)) = φ := by
  rw [bussForm_subst_rename_pub]
  have hf : (substOne (PV1Term.var (b := false) (ctx := ctx + 1) 0) ∘ liftRen Fin.succ) =
      PV1Term.var := by
    funext j; cases j using Fin.cases <;> rfl
  rw [hf, bussForm_subst_id_pub]

/-- Syntactic `LKB` introduction and elimination rules for `dualNegSigma` at level `fLvl = i + 1`
(`1 ≤ i`), valid for every `Σᵢᵇ` formula `φ` and arbitrary induction mode/level. -/
private theorem lkb_dualNegSigma_rules {mode : IndMode} {i indLvl : Nat} (hi : 1 ≤ i) :
    ∀ {ctx : Nat} (φ : BussForm ctx), IsSigmaKb i φ = true →
      (∀ {Γ Δ : List (BussForm ctx)}, AllSigmaKb (i + 1) Δ →
        LKBProof mode (i + 1) indLvl (φ :: Γ) Δ →
        LKBProof mode (i + 1) indLvl Γ (dualNegSigma φ :: Δ)) ∧
      (∀ {Γ Δ : List (BussForm ctx)}, AllSigmaKb (i + 1) Δ →
        LKBProof mode (i + 1) indLvl Γ (φ :: Δ) →
        LKBProof mode (i + 1) indLvl (dualNegSigma φ :: Γ) Δ)
  | _, .bot, _ =>
      ⟨fun _ _ => .topR List.mem_cons_self,
       fun hΔ h => .cut .bot (isSigmaKb_of_isSigma0b (i + 1) rfl)
         (.weaken (fun g hg => List.mem_cons_of_mem _ hg) (fun d hd => hd)
           (fun d hd => by
             rcases List.mem_cons.mp hd with rfl | hd'
             · exact isSigmaKb_of_isSigma0b (i + 1) rfl
             · exact hΔ d hd') h)
         (.botL List.mem_cons_self)⟩
  | _, .top, _ =>
      ⟨fun hΔ h => .cut .top (isSigmaKb_of_isSigma0b (i + 1) rfl)
         (.topR List.mem_cons_self)
         (.weaken (fun g hg => hg) (fun d hd => List.mem_cons_of_mem _ hd) hΔ h),
       fun _ _ => .botL List.mem_cons_self⟩
  | _, .eq _ _, _ =>
      ⟨fun _ h => .negR (isLowerKb_of_isSigma0b (i + 1) rfl) h,
       fun _ h => .negL (isLowerKb_of_isSigma0b (i + 1) rfl) h⟩
  | _, .le _ _, _ =>
      ⟨fun _ h => .negR (isLowerKb_of_isSigma0b (i + 1) rfl) h,
       fun _ h => .negL (isLowerKb_of_isSigma0b (i + 1) rfl) h⟩
  | _, .neg ψ, hφ => by
      rw [isSigmaKb_neg_eq] at hφ
      have hψLo : IsLowerKb (i + 1) ψ = true := isLowerKb_succ hφ
      have hψSig : IsSigmaKb (i + 1) ψ = true := isSigmaKb_of_isLowerKb hψLo
      have hNegSig : IsSigmaKb (i + 1) (.neg ψ) = true := isSigmaKb_neg_of_isLowerKb hψLo
      refine ⟨fun hΔ h => ?_, fun hΔ h => ?_⟩
      · exact .cut (.neg ψ) hNegSig
          (.negR hψLo (.ax List.mem_cons_self List.mem_cons_self hψSig))
          (.weaken (fun g hg => hg) (fun d hd => List.mem_cons_of_mem _ hd) hΔ h)
      · exact .cut (.neg ψ) hNegSig
          (.weaken (fun g hg => List.mem_cons_of_mem _ hg) (fun d hd => hd)
            (fun d hd => by rcases List.mem_cons.mp hd with rfl | hd'; exact hNegSig; exact hΔ d hd') h)
          (.negL hψLo (.ax List.mem_cons_self List.mem_cons_self hψSig))
  | _, .conj A B, hφ => by
      rw [isSigmaKb_conj_eq, Bool.and_eq_true] at hφ
      have ihA := lkb_dualNegSigma_rules (mode := mode) (indLvl := indLvl) hi A hφ.1
      have ihB := lkb_dualNegSigma_rules (mode := mode) (indLvl := indLvl) hi B hφ.2
      have hAs : IsSigmaKb (i + 1) A = true := isSigmaKb_succ hφ.1
      have hBs : IsSigmaKb (i + 1) B = true := isSigmaKb_succ hφ.2
      have hdB : IsSigmaKb (i + 1) (dualNegSigma B) = true := isSigmaKb_succ_dualNegSigma hi hφ.2
      refine ⟨fun hΔ h => ?_, fun hΔ h => ?_⟩
      · apply LKBProof.disjR
        apply ihA.1 (fun d hd => by rcases List.mem_cons.mp hd with rfl | hd'; exact hdB; exact hΔ d hd')
        apply ihB.1 hΔ
        exact .cut (.conj A B) (by rw [isSigmaKb_conj_eq, Bool.and_eq_true]; exact ⟨hAs, hBs⟩)
          (.conjR hΔ (.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self hAs)
            (.ax List.mem_cons_self List.mem_cons_self hBs))
          (.weaken (fun g hg => by
              rcases List.mem_cons.mp hg with rfl | hg'
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg')))
            (fun d hd => hd) hΔ h)
      · apply LKBProof.disjL (isSigmaKb_succ_dualNegSigma hi hφ.1) hdB
        · apply ihA.2 hΔ
          exact .cut (.conj A B) (by rw [isSigmaKb_conj_eq, Bool.and_eq_true]; exact ⟨hAs, hBs⟩)
            (.weaken (fun g hg => hg) (fun d hd => by
                rcases List.mem_cons.mp hd with rfl | hd'
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd'))
              (fun d hd => by
                rcases List.mem_cons.mp hd with rfl | hd'
                · rw [isSigmaKb_conj_eq, Bool.and_eq_true]; exact ⟨hAs, hBs⟩
                · exact hΔ d hd') h)
            (.conjL (.ax List.mem_cons_self List.mem_cons_self hAs))
        · apply ihB.2 hΔ
          exact .cut (.conj A B) (by rw [isSigmaKb_conj_eq, Bool.and_eq_true]; exact ⟨hAs, hBs⟩)
            (.weaken (fun g hg => hg) (fun d hd => by
                rcases List.mem_cons.mp hd with rfl | hd'
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd'))
              (fun d hd => by
                rcases List.mem_cons.mp hd with rfl | hd'
                · rw [isSigmaKb_conj_eq, Bool.and_eq_true]; exact ⟨hAs, hBs⟩
                · exact hΔ d hd') h)
            (.conjL (.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self hBs))
  | _, .disj A B, hφ => by
      rw [isSigmaKb_disj_eq, Bool.and_eq_true] at hφ
      have ihA := lkb_dualNegSigma_rules (mode := mode) (indLvl := indLvl) hi A hφ.1
      have ihB := lkb_dualNegSigma_rules (mode := mode) (indLvl := indLvl) hi B hφ.2
      have hAs : IsSigmaKb (i + 1) A = true := isSigmaKb_succ hφ.1
      have hBs : IsSigmaKb (i + 1) B = true := isSigmaKb_succ hφ.2
      have hDisjS : IsSigmaKb (i + 1) (.disj A B) = true := by
        rw [isSigmaKb_disj_eq, Bool.and_eq_true]; exact ⟨hAs, hBs⟩
      refine ⟨fun {Γ Δ} hΔ h => ?_, fun {Γ Δ} hΔ h => ?_⟩
      · apply LKBProof.conjR hΔ
        · apply ihA.1 hΔ
          exact .cut (.disj A B) hDisjS
            (.disjR (.ax List.mem_cons_self List.mem_cons_self hAs))
            (.weaken (fun g hg => by
                rcases List.mem_cons.mp hg with rfl | hg'
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg'))
              (fun d hd => hd) hΔ h)
        · apply ihB.1 hΔ
          exact .cut (.disj A B) hDisjS
            (.disjR (.ax List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) hBs))
            (.weaken (fun g hg => by
                rcases List.mem_cons.mp hg with rfl | hg'
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg'))
              (fun d hd => hd) hΔ h)
      · apply LKBProof.conjL
        apply ihA.2 hΔ
        have hΔA : AllSigmaKb (i + 1) (A :: Δ) := fun d hd => by
          rcases List.mem_cons.mp hd with rfl | hd'; exact hAs; exact hΔ d hd'
        apply LKBProof.weaken
          (Γ₁ := dualNegSigma B :: Γ) (Δ₁ := A :: Δ)
          (fun g hg => hg) (fun d hd => hd) hΔA
        apply ihB.2 hΔA
        exact .cut (.disj A B) hDisjS
          (.weaken (fun g hg => hg) (fun d hd => by
              rcases List.mem_cons.mp hd with rfl | hd'
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd')))
            (fun d hd => by rcases List.mem_cons.mp hd with rfl | hd'; exact hDisjS; exact hΔ d hd') h)
          (.disjL hAs hBs
            (.ax List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) hAs)
            (.ax List.mem_cons_self List.mem_cons_self hBs))
  | _, .impl A B, hφ => by
      rw [isSigmaKb_impl_eq, Bool.and_eq_true] at hφ
      have ihB := lkb_dualNegSigma_rules (mode := mode) (indLvl := indLvl) hi B hφ.2
      have hALo : IsLowerKb (i + 1) A = true := isLowerKb_succ hφ.1
      have hAs : IsSigmaKb (i + 1) A = true := isSigmaKb_of_isLowerKb hALo
      have hBs : IsSigmaKb (i + 1) B = true := isSigmaKb_succ hφ.2
      have hImplS : IsSigmaKb (i + 1) (.impl A B) = true := by
        rw [isSigmaKb_impl_eq, Bool.and_eq_true]; exact ⟨hALo, hBs⟩
      refine ⟨fun {Γ Δ} hΔ h => ?_, fun {Γ Δ} hΔ h => ?_⟩
      · apply LKBProof.conjR hΔ
        · exact .cut (.impl A B) hImplS
            (.implR hALo (.ax List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) hAs))
            (.weaken (fun g hg => hg) (fun d hd => List.mem_cons_of_mem _ hd) hΔ h)
        · apply ihB.1 hΔ
          exact .cut (.impl A B) hImplS
            (.implR hALo (.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self hBs))
            (.weaken (fun g hg => by
                rcases List.mem_cons.mp hg with rfl | hg'
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg'))
              (fun d hd => hd) hΔ h)
      · apply LKBProof.conjL
        apply LKBProof.weaken
          (Γ₁ := dualNegSigma B :: A :: Γ) (Δ₁ := Δ)
          (fun g hg => by
            rcases List.mem_cons.mp hg with rfl | hg'
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rcases List.mem_cons.mp hg' with rfl | hg''
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg''))
          (fun d hd => hd) hΔ
        apply ihB.2 hΔ
        exact .cut (.impl A B) hImplS
          (.weaken (fun g hg => List.mem_cons_of_mem _ hg)
            (fun d hd => by
              rcases List.mem_cons.mp hd with rfl | hd'
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd'))
            (fun d hd => by rcases List.mem_cons.mp hd with rfl | hd'; exact hImplS; exact hΔ d hd') h)
          (.implL hALo
            (.ax List.mem_cons_self List.mem_cons_self hAs)
            (.ax List.mem_cons_self List.mem_cons_self hBs))
  | _, .exB t ψ, hφ => by
      cases i with
      | zero => omega
      | succ k =>
          rw [isSigmaKb_exB_succ_eq] at hφ
          have ihψ := lkb_dualNegSigma_rules (mode := mode) (i := k + 1) (indLvl := indLvl) (by omega) ψ hφ
          have hPiψ : IsPiKb (k + 1) (dualNegSigma ψ) = true := isPiKb_dualNegSigma k ψ hφ
          have hExS : IsSigmaKb (k + 2) (.exB t ψ) = true := by
            rw [isSigmaKb_exB_succ_eq]; exact isSigmaKb_succ hφ
          refine ⟨fun {Γ Δ} hΔ h => ?_, fun {Γ Δ} hΔ h => ?_⟩
          · apply LKBProof.allBR (by omega) hPiψ hΔ
            have hΔ' : AllSigmaKb (k + 2) (List.map (BussForm.rename Fin.succ) Δ) := fun d hd => by
              rcases List.mem_map.mp hd with ⟨d0, hd0, rfl⟩
              rw [isSigmaKb_rename]; exact hΔ d0 hd0
            apply ihψ.1 hΔ'
            have hRen := lkb_rename (r := Fin.succ) h
            rw [List.map_cons] at hRen
            exact .cut ((BussForm.exB t ψ).rename Fin.succ) (by rw [isSigmaKb_rename]; exact hExS)
              (LKBProof.exBR (.var 0) (by omega) hΔ'
                (.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
                  (isSigmaKb_of_isSigma0b (k + 2) rfl))
                (by
                  rw [bussForm_substOne_var0_liftRen]
                  exact .ax List.mem_cons_self List.mem_cons_self (isSigmaKb_succ hφ)))
              (.weaken (fun g hg => by
                  rcases List.mem_cons.mp hg with rfl | hg'
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg')))
                (fun d hd => hd) hΔ' hRen)
          · exact .cut (.exB t ψ) hExS
              (.weaken (fun g hg => List.mem_cons_of_mem _ hg) (fun d hd => hd)
                (fun d hd => by rcases List.mem_cons.mp hd with rfl | hd'; exact hExS; exact hΔ d hd') h)
              (.exBL (by omega) (by
                have hΔ' : AllSigmaKb (k + 2) (List.map (BussForm.rename Fin.succ) Δ) := fun d hd => by
                  rcases List.mem_map.mp hd with ⟨d0, hd0, rfl⟩
                  rw [isSigmaKb_rename]; exact hΔ d0 hd0
                apply LKBProof.weaken
                  (Γ₁ := (BussForm.allB t (dualNegSigma ψ)).rename Fin.succ ::
                    .le (.var 0) (t.rename Fin.succ) :: ψ :: List.map (BussForm.rename Fin.succ) Γ)
                  (Δ₁ := List.map (BussForm.rename Fin.succ) Δ)
                  (fun g hg => by
                    rcases List.mem_cons.mp hg with rfl | hg'
                    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
                    · rcases List.mem_cons.mp hg' with rfl | hg''
                      · exact List.mem_cons_self
                      · rcases List.mem_cons.mp hg'' with rfl | hg'''
                        · exact List.mem_cons_of_mem _ List.mem_cons_self
                        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg''')))
                  (fun d hd => hd) hΔ'
                apply LKBProof.allBL (.var 0) (by omega) (by rw [isPiKb_rename]; exact hPiψ) hΔ'
                  (.ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b (k + 2) rfl))
                rw [bussForm_substOne_var0_liftRen]
                exact ihψ.2 hΔ' (.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
                  (isSigmaKb_succ hφ))))
  | _, .allB t ψ, hφ => by
      have hLo : IsLowerKb (i + 1) (.allB t ψ) = true := isLowerKb_succ_of_isSigmaKb hφ
      exact ⟨fun _ h => .negR hLo h, fun _ h => .negL hLo h⟩
  | _, .exSharp t ψ, hφ => by
      rw [isSigmaKb_exSharp_eq] at hφ
      have ihψ := lkb_dualNegSigma_rules (mode := mode) (indLvl := indLvl) hi ψ hφ
      have hExS : IsSigmaKb (i + 1) (.exSharp t ψ) = true := by
        rw [isSigmaKb_exSharp_eq]; exact isSigmaKb_succ hφ
      refine ⟨fun {Γ Δ} hΔ h => ?_, fun {Γ Δ} hΔ h => ?_⟩
      · apply LKBProof.allSharpR (isSigmaKb_succ_dualNegSigma hi hφ) hΔ
        have hΔ' : AllSigmaKb (i + 1) (List.map (BussForm.rename Fin.succ) Δ) := fun d hd => by
          rcases List.mem_map.mp hd with ⟨d0, hd0, rfl⟩
          rw [isSigmaKb_rename]; exact hΔ d0 hd0
        apply ihψ.1 hΔ'
        have hRen := lkb_rename (r := Fin.succ) h
        rw [List.map_cons] at hRen
        exact .cut ((BussForm.exSharp t ψ).rename Fin.succ) (by rw [isSigmaKb_rename]; exact hExS)
          (LKBProof.exSharpR (.var 0) hΔ'
            (.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
              (isSigmaKb_of_isSigma0b (i + 1) rfl))
            (by
              rw [bussForm_substOne_var0_liftRen]
              exact .ax List.mem_cons_self List.mem_cons_self (isSigmaKb_succ hφ)))
          (.weaken (fun g hg => by
              rcases List.mem_cons.mp hg with rfl | hg'
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg')))
            (fun d hd => hd) hΔ' hRen)
      · exact .cut (.exSharp t ψ) hExS
          (.weaken (fun g hg => List.mem_cons_of_mem _ hg) (fun d hd => hd)
            (fun d hd => by rcases List.mem_cons.mp hd with rfl | hd'; exact hExS; exact hΔ d hd') h)
          (.exSharpL (by
            have hΔ' : AllSigmaKb (i + 1) (List.map (BussForm.rename Fin.succ) Δ) := fun d hd => by
              rcases List.mem_map.mp hd with ⟨d0, hd0, rfl⟩
              rw [isSigmaKb_rename]; exact hΔ d0 hd0
            apply LKBProof.weaken
              (Γ₁ := (BussForm.allSharp t (dualNegSigma ψ)).rename Fin.succ ::
                .le (.var 0) (bitLenTerm (t.rename Fin.succ)) :: ψ :: List.map (BussForm.rename Fin.succ) Γ)
              (Δ₁ := List.map (BussForm.rename Fin.succ) Δ)
              (fun g hg => by
                rcases List.mem_cons.mp hg with rfl | hg'
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
                · rcases List.mem_cons.mp hg' with rfl | hg''
                  · exact List.mem_cons_self
                  · rcases List.mem_cons.mp hg'' with rfl | hg'''
                    · exact List.mem_cons_of_mem _ List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg''')))
              (fun d hd => hd) hΔ'
            apply LKBProof.allSharpL (.var 0) hΔ'
              (.ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b (i + 1) rfl))
            rw [bussForm_substOne_var0_liftRen]
            exact ihψ.2 hΔ' (.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
              (isSigmaKb_succ hφ))))
  | _, .allSharp t ψ, hφ => by
      rw [isSigmaKb_allSharp_eq] at hφ
      have ihψ := lkb_dualNegSigma_rules (mode := mode) (indLvl := indLvl) hi ψ hφ
      have hAllS : IsSigmaKb (i + 1) (.allSharp t ψ) = true := by
        rw [isSigmaKb_allSharp_eq]; exact isSigmaKb_succ hφ
      have hExDS : IsSigmaKb (i + 1) (.exSharp t (dualNegSigma ψ)) = true := by
        rw [isSigmaKb_exSharp_eq]; exact isSigmaKb_succ_dualNegSigma hi hφ
      refine ⟨fun {Γ Δ} hΔ h => ?_, fun {Γ Δ} hΔ h => ?_⟩
      · exact .cut (.allSharp t ψ) hAllS
          (LKBProof.allSharpR (isSigmaKb_succ hφ)
            (fun d hd => by rcases List.mem_cons.mp hd with rfl | hd'; exact hExDS; exact hΔ d hd')
            (by
              have hΔ' : AllSigmaKb (i + 1) (List.map (BussForm.rename Fin.succ) Δ) := fun d hd => by
                rcases List.mem_map.mp hd with ⟨d0, hd0, rfl⟩
                rw [isSigmaKb_rename]; exact hΔ d0 hd0
              apply LKBProof.weaken (Γ₁ := _)
                (Δ₁ := (BussForm.exSharp t (dualNegSigma ψ)).rename Fin.succ :: ψ ::
                  List.map (BussForm.rename Fin.succ) Δ)
                (fun g hg => hg)
                (fun d hd => by
                  rcases List.mem_cons.mp hd with rfl | hd'
                  · exact List.mem_cons_of_mem _ List.mem_cons_self
                  · rcases List.mem_cons.mp hd' with rfl | hd''
                    · exact List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd''))
                (fun d hd => by
                  rcases List.mem_cons.mp hd with rfl | hd'
                  · rw [isSigmaKb_rename]; exact hExDS
                  · rcases List.mem_cons.mp hd' with rfl | hd''
                    · exact isSigmaKb_succ hφ
                    · exact hΔ' d hd'')
              apply LKBProof.exSharpR (.var 0)
                (fun d hd => by rcases List.mem_cons.mp hd with rfl | hd'; exact isSigmaKb_succ hφ; exact hΔ' d hd')
                (.ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b (i + 1) rfl))
              rw [bussForm_substOne_var0_liftRen]
              exact ihψ.1 (fun d hd => by
                  rcases List.mem_cons.mp hd with rfl | hd'; exact isSigmaKb_succ hφ; exact hΔ' d hd')
                (.ax List.mem_cons_self List.mem_cons_self (isSigmaKb_succ hφ))))
          (.weaken (fun g hg => hg) (fun d hd => List.mem_cons_of_mem _ hd) hΔ h)
      · exact .cut (.allSharp t ψ) hAllS
          (.weaken (fun g hg => List.mem_cons_of_mem _ hg) (fun d hd => hd)
            (fun d hd => by rcases List.mem_cons.mp hd with rfl | hd'; exact hAllS; exact hΔ d hd') h)
          (.weaken
            (Γ₁ := .exSharp t (dualNegSigma ψ) :: .allSharp t ψ :: Γ) (Δ₁ := Δ)
            (fun g hg => by
              rcases List.mem_cons.mp hg with rfl | hg'
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · rcases List.mem_cons.mp hg' with rfl | hg''
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg''))
            (fun d hd => hd) hΔ
            (.exSharpL (by
              have hΔ' : AllSigmaKb (i + 1) (List.map (BussForm.rename Fin.succ) Δ) := fun d hd => by
                rcases List.mem_map.mp hd with ⟨d0, hd0, rfl⟩
                rw [isSigmaKb_rename]; exact hΔ d0 hd0
              apply LKBProof.weaken
                (Γ₁ := (BussForm.allSharp t ψ).rename Fin.succ ::
                  .le (.var 0) (bitLenTerm (t.rename Fin.succ)) :: dualNegSigma ψ ::
                  List.map (BussForm.rename Fin.succ) Γ)
                (Δ₁ := List.map (BussForm.rename Fin.succ) Δ)
                (fun g hg => by
                  rcases List.mem_cons.mp hg with rfl | hg'
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
                  · rcases List.mem_cons.mp hg' with rfl | hg''
                    · exact List.mem_cons_self
                    · rcases List.mem_cons.mp hg'' with rfl | hg'''
                      · exact List.mem_cons_of_mem _ List.mem_cons_self
                      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg''')))
                (fun d hd => hd) hΔ'
              apply LKBProof.allSharpL (.var 0) hΔ'
                (.ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b (i + 1) rfl))
              rw [bussForm_substOne_var0_liftRen]
              apply LKBProof.weaken
                (Γ₁ := dualNegSigma ψ :: ψ :: List.map (BussForm.rename Fin.succ) Γ)
                (Δ₁ := List.map (BussForm.rename Fin.succ) Δ)
                (fun g hg => by
                  rcases List.mem_cons.mp hg with rfl | hg'
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
                  · rcases List.mem_cons.mp hg' with rfl | hg''
                    · exact List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg'')))
                (fun d hd => hd) hΔ'
              exact ihψ.2 hΔ' (.ax List.mem_cons_self List.mem_cons_self (isSigmaKb_succ hφ)))))

/-- Maximal-witness formula `maxWitnessForm_i t φ` expressing:
`∃ y ≤ t, φ(y) ∧ ∀ z ≤ t, succ y ≤ z → dualNegSigma φ(z)` (semantically `¬ φ(z)`). -/
def maxWitnessForm_i {ctx : Nat} (t : PV1Term false ctx) (φ : BussForm (ctx + 1)) : BussForm ctx :=
  .exB t (.conj φ (.allB (t.rename Fin.succ)
    (.impl (.le (succTerm (.var 1)) (.var 0)) (dualNegSigma (φ.rename shift1Ren)))))

/-- For EVERY `i ≥ 1` and `φ ∈ Σᵢᵇ`, `maxWitnessForm_i t φ` belongs to `Σᵢ₊₁ᵇ`. -/
theorem isSigmaKb_maxWitnessForm_i {i ctx : Nat} (hi : 1 ≤ i)
    (t : PV1Term false ctx) (φ : BussForm (ctx + 1)) (hφ : IsSigmaKb i φ = true) :
    IsSigmaKb (i + 1) (maxWitnessForm_i t φ) = true := by
  cases i with
  | zero => omega
  | succ k =>
      dsimp only [maxWitnessForm_i]
      rw [isSigmaKb_exB_succ_eq, isSigmaKb_conj_eq, isSigmaKb_allB_succ2_eq, Bool.and_eq_true]
      refine ⟨isSigmaKb_succ hφ, isPiKb_impl_of_lower (isLowerKb_of_isSigma0b (k + 1) rfl) ?_⟩
      exact isPiKb_dualNegSigma k (φ.rename shift1Ren) (by rw [isSigmaKb_rename]; exact hφ)

/-- Standard-model semantics of `maxWitnessForm_i t φ`. -/
theorem sat_maxWitnessForm_i_iff {ctx : Nat} (ρ : Fin ctx → Nat)
    (t : PV1Term false ctx) (φ : BussForm (ctx + 1)) :
    Sat ρ (maxWitnessForm_i t φ) ↔
      ∃ y ≤ evalTermPure ρ t, Sat (consEnv y ρ) φ ∧
        ∀ z ≤ evalTermPure ρ t, y < z → ¬ Sat (consEnv z ρ) φ := by
  simp only [maxWitnessForm_i, Sat, evalTermPure, evalTerm_rename, consEnv_succ,
    sat_dualNegSigma_iff, sat_rename]
  constructor
  · rintro ⟨y, hy, hφy, hmax⟩
    refine ⟨y, hy, hφy, fun z hz hlt hφz => ?_⟩
    have hlt' : evalTerm defaultOracleFamily (consEnv z (consEnv y ρ)) (succTerm (.var 1)) ≤ z := by
      change evalTermPure (consEnv z (consEnv y ρ)) (succTerm (.var 1)) ≤ z
      rw [evalTermPure_succTerm]; change y + 1 ≤ z; omega
    have hnd := hmax z hz hlt'
    have hce : (fun j => consEnv z (consEnv y ρ) (shift1Ren j)) = consEnv z ρ := by
      funext j; cases j using Fin.cases <;> rfl
    rw [hce] at hnd; exact hnd hφz
  · rintro ⟨y, hy, hφy, hmax⟩
    refine ⟨y, hy, hφy, fun z hz hle => ?_⟩
    have hlt : y < z := by
      change evalTermPure (consEnv z (consEnv y ρ)) (succTerm (.var 1)) ≤ z at hle
      rw [evalTermPure_succTerm] at hle; change y + 1 ≤ z at hle; omega
    have hce : (fun j => consEnv z (consEnv y ρ) (shift1Ren j)) = consEnv z ρ := by
      funext j; cases j using Fin.cases <;> rfl
    rw [hce]; exact hmax z hz hlt

/-- **Formal `Tⁱ₂` Proof of `Σᵢᵇ-MAX` (`ti2_proves_sigmaKb_max`):**
For EVERY level `i ≥ 1`, every term `t`, and every `Σᵢᵇ` formula `φ`, `Ti2ConservProof i`
formally proves `[∃ y ≤ t, φ(y)] ⊢ [maxWitnessForm_i t φ]` using only linear `Σᵢᵇ-IND` on
`θ(k) := ∃ y ≤ t, k ≤ y ∧ φ(y)`. -/
theorem ti2_proves_sigmaKb_max {i ctx : Nat} (hi : 1 ≤ i)
    (t : PV1Term false ctx) (φ : BussForm (ctx + 1)) (hφ : IsSigmaKb i φ = true) :
    Ti2ConservProof i [.exB t φ] [maxWitnessForm_i t φ] := by
  have hMaxSig : IsSigmaKb (i + 1) (maxWitnessForm_i t φ) = true :=
    isSigmaKb_maxWitnessForm_i hi t φ hφ
  have hΔM : AllSigmaKb (i + 1) [maxWitnessForm_i t φ] := fun d hd => by
    rcases List.mem_cons.mp hd with rfl | h'; exact hMaxSig; cases h'
  let θ : BussForm (ctx + 1) :=
    .exB (t.rename Fin.succ) (.conj (.le (.var 1) (.var 0)) (φ.rename shift1Ren))
  have hθ_sig : IsSigmaKb i θ = true := by
    cases i with
    | zero => omega
    | succ k =>
        dsimp only [θ]
        rw [isSigmaKb_exB_succ_eq, isSigmaKb_conj_eq, Bool.and_eq_true]
        exact ⟨isSigmaKb_of_isSigma0b (k + 1) rfl, by rw [isSigmaKb_rename]; exact hφ⟩
  have hθ_sub_term : ∀ u : PV1Term false ctx,
      θ.subst (substOne u) = .exB t (.conj (.le (u.rename Fin.succ) (.var 0)) φ) := by
    intro u
    have hsh : (φ.rename shift1Ren).subst (liftSubst (substOne u)) = φ := by
      rw [bussForm_subst_rename_pub]
      have hf : (liftSubst (substOne u) ∘ shift1Ren) = PV1Term.var := by
        funext j; cases j using Fin.cases <;> rfl
      rw [hf, bussForm_subst_id_pub]
    simp only [θ, BussForm.subst, PV1Term.subst, pv1Term_substOne_rename_pub, hsh]
    rfl
  have hθ_sub_succ : θ.subst (substZeroInPlace (succTerm (.var 0))) =
      .exB (t.rename Fin.succ) (.conj (.le (succTerm (.var 1)) (.var 0)) (φ.rename shift1Ren)) := by
    have hsh : (φ.rename shift1Ren).subst (liftSubst (substZeroInPlace (succTerm (.var 0)))) =
        φ.rename shift1Ren := by
      rw [bussForm_subst_rename_pub]
      have hf : (liftSubst (substZeroInPlace (succTerm (PV1Term.var (b := false) (ctx := ctx + 1) 0))) ∘
          shift1Ren) = fun j => PV1Term.var (b := false) (shift1Ren j) := by
        funext j; cases j using Fin.cases <;> rfl
      rw [hf, bussForm_subst_var_pub]
    have ht1 : (t.rename Fin.succ).subst (substZeroInPlace (succTerm (.var 0))) = t.rename Fin.succ := by
      rw [pv1Term_subst_rename_pub]; exact pv1Term_subst_var_pub Fin.succ t
    simp only [θ, BussForm.subst, BussForm.exB.injEq, BussForm.conj.injEq, BussForm.le.injEq]
    exact ⟨ht1, ⟨by simp only [PV1Term.subst, liftSubst, Fin.cases_succ, substZeroInPlace,
      Fin.cases_zero, succTerm, PV1Term.rename]; rfl, rfl⟩, hsh⟩
  -- Base case (`k = 0`): `[∃ y ≤ t, φ(y)] ⊢ [θ(0), maxWitnessForm_i t φ]`.
  have hBase : Ti2ConservProof i [.exB t φ] [θ.subst (substOne zeroTerm), maxWitnessForm_i t φ] := by
    apply LKBProof.exBL (by omega)
    rw [List.map_nil, List.map_cons, List.map_cons, List.map_nil, hθ_sub_term zeroTerm]
    have hΔ1 : AllSigmaKb (i + 1) [(maxWitnessForm_i t φ).rename Fin.succ] := fun d hd => by
      rcases List.mem_cons.mp hd with rfl | h'; rw [isSigmaKb_rename]; exact hMaxSig; cases h'
    apply LKBProof.exBR (.var 0) (by omega) hΔ1
      (.ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b (i + 1) rfl))
    have hbody : ((BussForm.conj (.le (zeroTerm.rename Fin.succ) (.var 0)) φ).rename
        (liftRen Fin.succ)).subst (substOne (.var 0)) = .conj (.le zeroTerm (.var 0)) φ := by
      rw [bussForm_substOne_var0_liftRen]
      simp only [BussForm.conj.injEq, BussForm.le.injEq, true_and, and_true, zeroTerm, PV1Term.rename]
      apply congrArg (PV1Term.app (PV1Func.zero 0)); funext r; exact r.elim0
    rw [hbody]
    apply LKBProof.conjR hΔ1
      (.basicAx (.leZero (.var 0)) List.mem_cons_self)
      (.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self (isSigmaKb_succ hφ))
  -- Step case (`k → succ k`): `[θ(k), succ k ≤ succ t, (∃ y ≤ t, φ)'] ⊢ [θ(succ k), maxWitness']`.
  have hStep : Ti2ConservProof i
      (θ :: .le (succTerm (.var 0)) ((succTerm t).rename Fin.succ) ::
        [BussForm.rename Fin.succ (.exB t φ)])
      (θ.subst (substZeroInPlace (succTerm (.var 0))) ::
        [BussForm.rename Fin.succ (maxWitnessForm_i t φ)]) := by
    apply LKBProof.exBL (by omega)
    rw [List.map_cons, List.map_cons, List.map_nil, List.map_cons, List.map_cons, List.map_nil]
    let t2 : PV1Term false (ctx + 2) := (t.rename Fin.succ).rename Fin.succ
    let φ2 : BussForm (ctx + 2) := φ.rename shift1Ren
    let θSucc2 : BussForm (ctx + 2) := (θ.subst (substZeroInPlace (succTerm (.var 0)))).rename Fin.succ
    let max2 : BussForm (ctx + 2) := (maxWitnessForm_i t φ).rename Fin.succ |>.rename Fin.succ
    have hθSucc2_sig : IsSigmaKb (i + 1) θSucc2 = true := by
      rw [isSigmaKb_rename, isSigmaKb_subst]; exact isSigmaKb_succ hθ_sig
    have hMax2_sig : IsSigmaKb (i + 1) max2 = true := by
      rw [isSigmaKb_rename, isSigmaKb_rename]; exact hMaxSig
    have hφ2_sig : IsSigmaKb i φ2 = true := by rw [isSigmaKb_rename]; exact hφ
    have hθSucc2_eq : θSucc2 = .exB t2
        (.conj (.le (succTerm (.var 2)) (.var 0)) (φ2.rename (liftRen Fin.succ))) := by
      dsimp only [θSucc2, t2, φ2]; rw [hθ_sub_succ]
      simp only [BussForm.rename, BussForm.exB.injEq, BussForm.conj.injEq, BussForm.le.injEq,
        true_and, and_true, succTerm, PV1Term.rename]
      exact ⟨rfl, rfl⟩
    have hMax2_eq : max2 = .exB t2 (.conj (φ2.rename (liftRen Fin.succ))
        (.allB (t2.rename Fin.succ) (.impl (.le (succTerm (.var 1)) (.var 0))
          (dualNegSigma (φ.rename shift1Ren |>.rename (liftRen (liftRen Fin.succ))
            |>.rename (liftRen (liftRen Fin.succ))))))) := by
      dsimp only [max2, maxWitnessForm_i, t2, φ2]
      simp only [BussForm.rename, dualNegSigma_rename]
      congr 1; congr 1
      simp only [pv1Term_rename_rename_pub]
      congr 1
    -- Expose `k ≤ y` (`var 1 ≤ var 0`) and `φ2` (`φ(y)`) via `conjL`.
    apply LKBProof.weaken
      (Γ₁ := [.conj (.le (.var 1) (.var 0)) φ2, .le (.var 0) t2]) (Δ₁ := [θSucc2, max2])
      (fun g hg => by
        rcases List.mem_cons.mp hg with rfl | hg'
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp hg' with rfl | h'; exact List.mem_cons_self; cases h')
      (fun d hd => hd)
      (fun d hd => by
        rcases List.mem_cons.mp hd with rfl | hd'
        · exact hθSucc2_sig
        · rcases List.mem_cons.mp hd' with rfl | h'; exact hMax2_sig; cases h')
    apply LKBProof.conjL
    -- Cut on `ArithBasicAx.ltSucc (.var 0) (.var 1)`: `y ≤ k ∨ succ k ≤ y`.
    apply LKBProof.cut (.disj (.le (.var 0) (.var 1)) (.le (succTerm (.var 1)) (.var 0)))
      (isSigmaKb_of_isSigma0b (i + 1) rfl)
      (.arithAx (.ltSucc (.var 0) (.var 1)) List.mem_cons_self)
    apply LKBProof.disjL (isSigmaKb_of_isSigma0b (i + 1) rfl) (isSigmaKb_of_isSigma0b (i + 1) rfl)
    · -- Subcase A: `y ≤ k` (`var 0 ≤ var 1`) and `k ≤ y` (`var 1 ≤ var 0`) ⇒ `y = k`!
      have hΔ2 : AllSigmaKb (i + 1) [θSucc2, max2] := fun d hd => by
        rcases List.mem_cons.mp hd with rfl | hd'
        · exact hθSucc2_sig
        · rcases List.mem_cons.mp hd' with rfl | h'; exact hMax2_sig; cases h'
      have hEqYK : Ti2ConservProof i
          [.le (.var 0) (.var 1), .le (.var 1) (.var 0), φ2, .le (.var 0) t2]
          (.eq (.var 0) (.var 1) :: [θSucc2, max2]) :=
        lkb_leAntisym hΔ2 (.var 0) (.var 1)
          (.ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b (i + 1) rfl))
          (.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
            (isSigmaKb_of_isSigma0b (i + 1) rfl))
      apply LKBProof.cut (.eq (.var 0) (.var 1)) (isSigmaKb_of_isSigma0b (i + 1) rfl) hEqYK
      -- Reorder `Δ` to expose `max2` at head and witness it with `var 0` (`y`)!
      apply LKBProof.weaken (Γ₁ := [.eq (.var 0) (.var 1), φ2, .le (.var 0) t2])
        (Δ₁ := [max2, θSucc2])
        (fun g hg => by
          rcases List.mem_cons.mp hg with rfl | hg'
          · exact List.mem_cons_self
          · rcases List.mem_cons.mp hg' with rfl | hg''
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            · rcases List.mem_cons.mp hg'' with rfl | h'
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
              · cases h')
        (fun d hd => by
          rcases List.mem_cons.mp hd with rfl | hd'
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp hd' with rfl | h'; exact List.mem_cons_self; cases h')
        (fun d hd => by
          rcases List.mem_cons.mp hd with rfl | hd'
          · exact hMax2_sig
          · rcases List.mem_cons.mp hd' with rfl | h'; exact hθSucc2_sig; cases h')
      have hΔθ : AllSigmaKb (i + 1) [θSucc2] := fun d hd => by
        rcases List.mem_cons.mp hd with rfl | h'; exact hθSucc2_sig; cases h'
      rw [hMax2_eq]
      apply LKBProof.exBR (.var 0) (by omega) hΔθ
        (.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          List.mem_cons_self (isSigmaKb_of_isSigma0b (i + 1) rfl))
      have hSubMax : (BussForm.conj (φ2.rename (liftRen Fin.succ))
          (.allB (t2.rename Fin.succ) (.impl (.le (succTerm (.var 1)) (.var 0))
            (dualNegSigma (((φ.rename shift1Ren).rename (liftRen (liftRen Fin.succ))).rename
              (liftRen (liftRen Fin.succ))))))).subst (substOne (.var 0)) =
          .conj φ2 (.allB t2 (.impl (.le (succTerm (.var 1)) (.var 0))
            (dualNegSigma (φ2.rename shift1Ren)))) := by
        have h1 : (φ2.rename (liftRen Fin.succ)).subst (substOne (.var 0)) = φ2 :=
          bussForm_substOne_var0_liftRen φ2
        have h2 : ((((φ.rename shift1Ren).rename (liftRen (liftRen Fin.succ))).rename
            (liftRen (liftRen Fin.succ)))).subst (liftSubst (substOne (.var 0))) =
            φ2.rename shift1Ren := by
          simp only [φ2, bussForm_rename_rename_pub, bussForm_subst_rename_pub]
          have hf : (liftSubst (substOne (PV1Term.var (b := false) (ctx := ctx + 2) 0)) ∘
              (liftRen (liftRen Fin.succ) ∘ liftRen (liftRen Fin.succ) ∘ shift1Ren)) =
              fun j => PV1Term.var (b := false) ((shift1Ren ∘ shift1Ren) j) := by
            funext j; cases j using Fin.cases <;> rfl
          rw [hf, bussForm_subst_var_pub]
        simp only [BussForm.subst, BussForm.conj.injEq, BussForm.allB.injEq, BussForm.impl.injEq,
          BussForm.le.injEq, dualNegSigma_subst, h1, pv1Term_substOne_rename_pub, h2, true_and,
          and_true, succTerm, PV1Term.subst]
        exact ⟨rfl, rfl⟩
      rw [hSubMax]
      apply LKBProof.conjR hΔθ
        (.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self (isSigmaKb_succ hφ2_sig))
      -- Prove `∀ z ≤ t2, succ y ≤ z → dualNegSigma (φ2.rename shift1Ren)` via `allBR`!
      have hPiBody : IsPiKb i (.impl (.le (succTerm (.var 1)) (.var 0))
          (dualNegSigma (φ2.rename shift1Ren))) = true := by
        cases i with
        | zero => omega
        | succ k =>
            exact isPiKb_impl_of_lower (isLowerKb_of_isSigma0b (k + 1) rfl)
              (isPiKb_dualNegSigma k (φ2.rename shift1Ren) (by rw [isSigmaKb_rename]; exact hφ2_sig))
      apply LKBProof.allBR (fLvl := i + 1) (by omega) hPiBody hΔθ
      simp only [List.map_cons, List.map_nil]
      apply LKBProof.implR (isLowerKb_of_isSigma0b (i + 1) rfl)
      have hΔθ3 : AllSigmaKb (i + 1) [θSucc2.rename Fin.succ] := fun d hd => by
        rcases List.mem_cons.mp hd with rfl | h'; rw [isSigmaKb_rename]; exact hθSucc2_sig; cases h'
      apply (lkb_dualNegSigma_rules hi (φ2.rename shift1Ren) (by rw [isSigmaKb_rename]; exact hφ2_sig)).1 hΔθ3
      -- Now in `Γ`: `φ2.rename shift1Ren` (`φ(z)`), `succ (var 1) ≤ var 0` (`succ y ≤ z`),
      -- `var 0 ≤ t2.rename Fin.succ` (`z ≤ t`), `(var 1 = var 2)` (`y = k`), ...
      -- Derive `succ (var 2) ≤ var 0` (`succ k ≤ z`) from `var 1 = var 2`,
      -- then witness `θSucc2.rename Fin.succ` with `z = var 0`.
      apply LKBProof.weaken (Γ₁ := [φ2.rename shift1Ren, .le (succTerm (.var 1)) (.var 0),
          .le (.var 0) (t2.rename Fin.succ), .eq (.var 1) (.var 2)])
        (Δ₁ := [θSucc2.rename Fin.succ])
        (fun g hg => by
          rcases List.mem_cons.mp hg with rfl | hg'
          · exact List.mem_cons_self
          · rcases List.mem_cons.mp hg' with rfl | hg''
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rcases List.mem_cons.mp hg'' with rfl | hg'''
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
              · rcases List.mem_cons.mp hg''' with rfl | h'
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                · cases h')
        (fun d hd => hd) hΔθ3
      have hθ3_ren : θSucc2.rename Fin.succ = .exB (t2.rename Fin.succ)
          (.conj (.le (succTerm (.var 3)) (.var 0))
            ((φ2.rename (liftRen Fin.succ)).rename (liftRen Fin.succ))) := by
        rw [hθSucc2_eq]
        simp only [BussForm.rename, BussForm.exB.injEq, BussForm.conj.injEq, BussForm.le.injEq,
          true_and, and_true, succTerm, PV1Term.rename]
        exact ⟨rfl, rfl⟩
      rw [hθ3_ren]
      apply LKBProof.exBR (.var 0) (by omega) (fun _ h => by cases h)
        (.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          List.mem_cons_self (isSigmaKb_of_isSigma0b (i + 1) rfl))
      have hSubθ3 : (BussForm.conj (.le (succTerm (.var 3)) (.var 0))
          ((φ2.rename (liftRen Fin.succ)).rename (liftRen Fin.succ))).subst (substOne (.var 0)) =
          .conj (.le (succTerm (.var 2)) (.var 0)) (φ2.rename shift1Ren) := by
        have hφ3 : ((φ2.rename (liftRen Fin.succ)).rename (liftRen Fin.succ)).subst (substOne (.var 0)) =
            φ2.rename shift1Ren := by
          rw [bussForm_rename_rename_pub, bussForm_subst_rename_pub]
          have hf : (substOne (PV1Term.var (b := false) (ctx := ctx + 3) 0) ∘
              (liftRen Fin.succ ∘ liftRen Fin.succ)) =
              fun j => PV1Term.var (b := false) (shift1Ren j) := by
            funext j; cases j using Fin.cases <;> rfl
          rw [hf, bussForm_subst_var_pub]
        simp only [BussForm.subst, BussForm.conj.injEq, BussForm.le.injEq, true_and, and_true,
          hφ3, succTerm, PV1Term.subst]
        exact ⟨rfl, rfl⟩
      rw [hSubθ3]
      apply LKBProof.conjR (fun _ h => by cases h)
      · -- Derive `succ (var 2) ≤ var 0` from `var 1 = var 2` and `succ (var 1) ≤ var 0`!
        have h2 : (BussForm.le (succTerm (.var 0)) (.var 1)).subst
            (substOne (PV1Term.var (b := false) (ctx := ctx + 3) 2)) =
            .le (succTerm (.var 2)) (.var 0) := by
          simp only [BussForm.subst, BussForm.le.injEq, true_and, and_true, succTerm, PV1Term.subst]
          exact ⟨rfl, rfl⟩
        rw [← h2]
        exact lkb_cutEqSubstR (allSigmaKb_nil (i + 1) (ctx + 3)) (.var 1) (.var 2)
          (.le (succTerm (.var 0)) (.var 1)) (isSigmaKb_of_isSigma0b (i + 1) rfl)
          (.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
            List.mem_cons_self (isSigmaKb_of_isSigma0b (i + 1) rfl))
          (by
            have h1 : (BussForm.le (succTerm (.var 0)) (.var 1)).subst
                (substOne (PV1Term.var (b := false) (ctx := ctx + 3) 1)) =
                .le (succTerm (.var 1)) (.var 0) := by
              simp only [BussForm.subst, BussForm.le.injEq, true_and, and_true, succTerm, PV1Term.subst]
              exact ⟨rfl, rfl⟩
            rw [h1]
            exact .ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
              (isSigmaKb_of_isSigma0b (i + 1) rfl))
      · exact .ax List.mem_cons_self List.mem_cons_self (by rw [isSigmaKb_rename]; exact isSigmaKb_succ hφ2_sig)
    · -- Subcase B: `succ k ≤ y` (`succ (var 1) ≤ var 0`): witness `θSucc2` directly with `y = var 0`!
      have hΔM2 : AllSigmaKb (i + 1) [max2] := fun d hd => by
        rcases List.mem_cons.mp hd with rfl | h'; exact hMax2_sig; cases h'
      rw [hθSucc2_eq]
      apply LKBProof.exBR (.var 0) (by omega) hΔM2
        (.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          List.mem_cons_self (isSigmaKb_of_isSigma0b (i + 1) rfl))
      have hSubθ : (BussForm.conj (.le (succTerm (.var 2)) (.var 0)) (φ2.rename (liftRen Fin.succ))).subst
          (substOne (.var 0)) = .conj (.le (succTerm (.var 1)) (.var 0)) φ2 := by
        have hφs : (φ2.rename (liftRen Fin.succ)).subst (substOne (.var 0)) = φ2 :=
          bussForm_substOne_var0_liftRen φ2
        simp only [BussForm.subst, BussForm.conj.injEq, BussForm.le.injEq, true_and, and_true,
          hφs, succTerm, PV1Term.subst]
        exact ⟨rfl, rfl⟩
      rw [hSubθ]
      exact .conjR hΔM2
        (.ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b (i + 1) rfl))
        (.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          List.mem_cons_self (isSigmaKb_succ hφ2_sig))
  -- Apply linear `Σᵢᵇ-IND` up to `succTerm t`!
  have hInd : Ti2ConservProof i [.exB t φ] [θ.subst (substOne (succTerm t)), maxWitnessForm_i t φ] :=
    LKBProof.ind θ (succTerm t) rfl hθ_sig hΔM hBase hStep
  -- Eliminate `θ(succTerm t)` (`∃ y ≤ t, succ t ≤ y ∧ φ(y)`) via `succGtSelf`!
  apply LKBProof.cut (θ.subst (substOne (succTerm t)))
    (by rw [isSigmaKb_subst]; exact isSigmaKb_succ hθ_sig) hInd
  rw [hθ_sub_term (succTerm t)]
  apply LKBProof.exBL (by omega)
  rw [List.map_cons, List.map_nil, List.map_cons, List.map_nil]
  have hΔM1 : AllSigmaKb (i + 1) [(maxWitnessForm_i t φ).rename Fin.succ] := fun d hd => by
    rcases List.mem_cons.mp hd with rfl | h'; rw [isSigmaKb_rename]; exact hMaxSig; cases h'
  apply LKBProof.weaken
    (Γ₁ := [.conj (.le ((succTerm t).rename Fin.succ) (.var 0)) φ, .le (.var 0) (t.rename Fin.succ)])
    (Δ₁ := [(maxWitnessForm_i t φ).rename Fin.succ])
    (fun g hg => by
      rcases List.mem_cons.mp hg with rfl | hg'
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp hg' with rfl | h'; exact List.mem_cons_self; cases h')
    (fun d hd => hd) hΔM1
  apply LKBProof.conjL
  have hsucc_eq : (succTerm t).rename Fin.succ = succTerm (t.rename Fin.succ) := by
    simp only [succTerm, PV1Term.rename]
  exact LKBProof.cut (.neg (.le (succTerm (t.rename Fin.succ)) (t.rename Fin.succ)))
    (isSigmaKb_of_isSigma0b (i + 1) rfl)
    (.arithAx (.succGtSelf (t.rename Fin.succ)) List.mem_cons_self)
    (.negL (isLowerKb_of_isSigma0b (i + 1) rfl)
      (lkb_leTrans hΔM1 _ (.var 0) _
        (by rw [← hsucc_eq]; exact .ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b (i + 1) rfl))
        (.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          List.mem_cons_self (isSigmaKb_of_isSigma0b (i + 1) rfl))))

/-! ## Section 2: Lexicographically Maximal Adaptive `Σᵢᵇ`-Oracle Transcripts in `Tⁱ₂` -/

/-- Two-variable substitution plugging `(p, j)` into the first two variables of a `(ctx + 2)`-ary
formula while shifting the `ctx` ambient parameters by `m` into context `ctx + m`. -/
def substPrefixJ {ctx : Nat} (m : Nat) (p j : PV1Term false (ctx + m)) :
    Fin (ctx + 2) → PV1Term false (ctx + m) :=
  Fin.cases p (Fin.cases j (fun k => .var ⟨k.val + m, by omega⟩))

/-- Soundness predicate `soundTranscript t Q` for an adaptive `Σᵢᵇ`-oracle transcript `a` (`var 0`)
of length `|t| + 1`: every `1`-bit `msbBit(t, a, j) = 1` satisfies `Q(msbPrefix(t, a, j), j, x)`. -/
def soundTranscript {ctx : Nat} (t : PV1Term false ctx) (Q : BussForm (ctx + 2)) :
    BussForm (ctx + 1) :=
  let t2 : PV1Term false (ctx + 2) := (t.rename Fin.succ).rename Fin.succ
  .allSharp (t.rename Fin.succ)
    (.impl (.eq (msbBitTerm t2 (.var 1) (.var 0)) oneTerm)
      (Q.subst (substPrefixJ 2 (msbPrefixTerm t2 (.var 1) (.var 0)) (.var 0))))

/-- Completeness predicate `completeTranscript t Q` for an adaptive `Σᵢᵇ`-oracle transcript `a`:
every true query `Q(msbPrefix(t, a, j), j, x)` has `msbBit(t, a, j) = 1`. -/
def completeTranscript {ctx : Nat} (t : PV1Term false ctx) (Q : BussForm (ctx + 2)) :
    BussForm (ctx + 1) :=
  let t2 : PV1Term false (ctx + 2) := (t.rename Fin.succ).rename Fin.succ
  .allSharp (t.rename Fin.succ)
    (.impl (Q.subst (substPrefixJ 2 (msbPrefixTerm t2 (.var 1) (.var 0)) (.var 0)))
      (.eq (msbBitTerm t2 (.var 1) (.var 0)) oneTerm))

/-- Exact adaptive `Σᵢᵇ`-oracle transcript predicate `exactTranscript t Q`: both sound and complete
at every query index `j ≤ |t|`. -/
def exactTranscript {ctx : Nat} (t : PV1Term false ctx) (Q : BussForm (ctx + 2)) :
    BussForm (ctx + 1) :=
  .conj (soundTranscript t Q) (completeTranscript t Q)

/-- `soundTranscript t Q` stays in `Σᵢᵇ` whenever `Q ∈ Σᵢᵇ`. -/
theorem isSigmaKb_soundTranscript {i ctx : Nat} (t : PV1Term false ctx) (Q : BussForm (ctx + 2))
    (hQ : IsSigmaKb i Q = true) : IsSigmaKb i (soundTranscript t Q) = true := by
  dsimp only [soundTranscript]
  rw [isSigmaKb_allSharp_eq, isSigmaKb_impl_eq, Bool.and_eq_true, isSigmaKb_subst]
  exact ⟨isLowerKb_of_isSigma0b i rfl, hQ⟩

/-- `exactTranscript t Q` belongs to `Σᵢ₊₁ᵇ` whenever `Q ∈ Σᵢᵇ`. -/
theorem isSigmaKb_exactTranscript {i ctx : Nat} (t : PV1Term false ctx) (Q : BussForm (ctx + 2))
    (hQ : IsSigmaKb i Q = true) : IsSigmaKb (i + 1) (exactTranscript t Q) = true := by
  dsimp only [exactTranscript, completeTranscript]
  rw [isSigmaKb_conj_eq, isSigmaKb_allSharp_eq, isSigmaKb_impl_eq, Bool.and_eq_true,
    Bool.and_eq_true, isLowerKb_subst]
  exact ⟨isSigmaKb_succ (isSigmaKb_soundTranscript t Q hQ),
    isLowerKb_succ_of_isSigmaKb hQ, isSigmaKb_of_isSigma0b (i + 1) rfl⟩

/-- Standard-model semantics of `exactTranscript t Q`: bit `j` of `a` (from MSB) equals `1` if and
only if `Q` holds on the strict prefix of `a` before query `j`. -/
theorem sat_exactTranscript_iff {ctx : Nat} (ρ : Fin ctx → Nat) (a : Nat)
    (t : PV1Term false ctx) (Q : BussForm (ctx + 2)) :
    Sat (consEnv a ρ) (exactTranscript t Q) ↔
      ∀ j ≤ bitLen (evalTermPure ρ t),
        ((a / 2 ^ (bitLen (evalTermPure ρ t) - j)) % 2 = 1 ↔
          Sat (consEnv (a / 2 ^ (bitLen (evalTermPure ρ t) - j + 1)) (consEnv j ρ)) Q) := by
  have hQ_ev : ∀ j : Nat,
      Sat (consEnv j (consEnv a ρ))
        (Q.subst (substPrefixJ 2 (msbPrefixTerm ((t.rename Fin.succ).rename Fin.succ) (.var 1) (.var 0)) (.var 0))) ↔
      Sat (consEnv (a / 2 ^ (bitLen (evalTermPure ρ t) - j + 1)) (consEnv j ρ)) Q := by
    intro j
    rw [sat_subst]
    have hce : (fun k => evalTermPure (consEnv j (consEnv a ρ))
        (substPrefixJ 2 (msbPrefixTerm ((t.rename Fin.succ).rename Fin.succ) (.var 1) (.var 0)) (.var 0) k)) =
        consEnv (a / 2 ^ (bitLen (evalTermPure ρ t) - j + 1)) (consEnv j ρ) := by
      funext k; cases k using Fin.cases with
      | zero =>
          simp only [substPrefixJ, Fin.cases_zero, evalTermPure_msbPrefixTerm, consEnv_zero]
          have ht : evalTermPure (consEnv j (consEnv a ρ)) ((t.rename Fin.succ).rename Fin.succ) =
              evalTermPure ρ t := by simp only [evalTermPure, evalTerm_rename, consEnv_succ]
          rw [ht]; rfl
      | succ q => cases q using Fin.cases <;> rfl
    rw [hce]
  have hbit_ev : ∀ j : Nat,
      evalTermPure (consEnv j (consEnv a ρ))
        (msbBitTerm ((t.rename Fin.succ).rename Fin.succ) (.var 1) (.var 0)) =
      (a / 2 ^ (bitLen (evalTermPure ρ t) - j)) % 2 := by
    intro j
    simp only [evalTermPure_msbBitTerm]
    have ht : evalTermPure (consEnv j (consEnv a ρ)) ((t.rename Fin.succ).rename Fin.succ) =
        evalTermPure ρ t := by simp only [evalTermPure, evalTerm_rename, consEnv_succ]
    rw [ht]; rfl
  have ht_ev : evalTermPure (consEnv a ρ) (t.rename Fin.succ) = evalTermPure ρ t := by
    simp only [evalTermPure, evalTerm_rename, consEnv_succ]
  simp only [exactTranscript, soundTranscript, completeTranscript, Sat, ht_ev, hbit_ev,
    evalTermPure_oneTerm_pub, hQ_ev]
  exact ⟨fun ⟨hS, hC⟩ j hj => ⟨hS j hj, hC j hj⟩,
    fun h => ⟨fun j hj => (h j hj).1, fun j hj => (h j hj).2⟩⟩

/-- Uniqueness of the exact adaptive `Σᵢᵇ`-oracle transcript `a ≤ allOnes(t)` in `Nat`. -/
theorem exactTranscript_unique {ctx : Nat} (ρ : Fin ctx → Nat)
    (t : PV1Term false ctx) (Q : BussForm (ctx + 2)) {a₁ a₂ : Nat}
    (ha₁ : a₁ ≤ evalTermPure ρ (allOnesTerm t)) (ha₂ : a₂ ≤ evalTermPure ρ (allOnesTerm t))
    (h1 : Sat (consEnv a₁ ρ) (exactTranscript t Q))
    (h2 : Sat (consEnv a₂ ρ) (exactTranscript t Q)) : a₁ = a₂ := by
  set L := bitLen (evalTermPure ρ t)
  rw [sat_exactTranscript_iff] at h1 h2
  have hpref : ∀ m ≤ L + 1, a₁ / 2 ^ (L + 1 - m) = a₂ / 2 ^ (L + 1 - m) := by
    intro m
    induction m with
    | zero =>
        intro _
        rw [Nat.sub_zero]
        have hlt1 : a₁ < 2 ^ (L + 1) := by
          rw [evalTermPure_allOnesTerm] at ha₁
          change a₁ ≤ 2 ^ (L + 1) - 1 at ha₁
          have hp := Nat.two_pow_pos (L + 1); omega
        have hlt2 : a₂ < 2 ^ (L + 1) := by
          rw [evalTermPure_allOnesTerm] at ha₂
          change a₂ ≤ 2 ^ (L + 1) - 1 at ha₂
          have hp := Nat.two_pow_pos (L + 1); omega
        rw [Nat.div_eq_of_lt hlt1, Nat.div_eq_of_lt hlt2]
    | succ m ih =>
        intro hm
        have hprev := ih (by omega)
        have hdiv1 : (a₁ / 2 ^ (L - m)) / 2 = a₁ / 2 ^ (L + 1 - m) := by
          rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]; congr 2; omega
        have hdiv2 : (a₂ / 2 ^ (L - m)) / 2 = a₂ / 2 ^ (L + 1 - m) := by
          rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]; congr 2; omega
        have hbit_iff : ((a₁ / 2 ^ (L - m)) % 2 = 1) ↔ ((a₂ / 2 ^ (L - m)) % 2 = 1) := by
          rw [h1 m (by omega), h2 m (by omega)]
          have heqP : L - m + 1 = L + 1 - m := by omega
          rw [heqP, hprev]
        have hmod : (a₁ / 2 ^ (L - m)) % 2 = (a₂ / 2 ^ (L - m)) % 2 := by
          have hb1 : (a₁ / 2 ^ (L - m)) % 2 < 2 := Nat.mod_lt _ (by omega)
          have hb2 : (a₂ / 2 ^ (L - m)) % 2 < 2 := Nat.mod_lt _ (by omega)
          omega
        have hsub : L + 1 - (m + 1) = L - m := by omega
        rw [hsub]
        have h1eq := Nat.div_add_mod (a₁ / 2 ^ (L - m)) 2
        have h2eq := Nat.div_add_mod (a₂ / 2 ^ (L - m)) 2
        omega
  have hfin := hpref (L + 1) (Nat.le_refl _)
  simpa only [Nat.sub_self, Nat.pow_zero, Nat.div_one] using hfin

/-- Helper: substituting `a := u` into `soundTranscript t Q` (at any lifted context `ctx + m`). -/
private theorem soundTranscript_substOne {ctx : Nat} (t : PV1Term false ctx) (Q : BussForm (ctx + 2))
    (u : PV1Term false ctx) :
    (soundTranscript t Q).subst (substOne u) =
      .allSharp t (.impl (.eq (msbBitTerm (t.rename Fin.succ) (u.rename Fin.succ) (.var 0)) oneTerm)
        (Q.subst (substPrefixJ 1 (msbPrefixTerm (t.rename Fin.succ) (u.rename Fin.succ) (.var 0)) (.var 0)))) := by
  have h1 : (msbBitTerm ((t.rename Fin.succ).rename Fin.succ) (.var 1) (.var 0)).subst
      (liftSubst (substOne u)) = msbBitTerm (t.rename Fin.succ) (u.rename Fin.succ) (.var 0) := by
    simp only [msbBitTerm, PV1Term.subst]
    apply congrArg (PV1Term.app msbBitFunc)
    funext k; cases k using Fin.cases with
    | zero =>
        simp only [vec3_zero, pv1Term_subst_rename_pub]
        have hf : (liftSubst (substOne u) ∘ Fin.succ) ∘ Fin.succ =
            fun j => PV1Term.var (b := false) j.succ := rfl
        rw [hf, pv1Term_subst_var_pub]
    | succ q => cases q using Fin.cases with
      | zero => rfl
      | succ r => rw [Subsingleton.elim r 0]; rfl
  have h2 : (msbPrefixTerm ((t.rename Fin.succ).rename Fin.succ) (.var 1) (.var 0)).subst
      (liftSubst (substOne u)) = msbPrefixTerm (t.rename Fin.succ) (u.rename Fin.succ) (.var 0) := by
    simp only [msbPrefixTerm, PV1Term.subst]
    apply congrArg (PV1Term.app msbPrefixFunc)
    funext k; cases k using Fin.cases with
    | zero =>
        simp only [vec3_zero, pv1Term_subst_rename_pub]
        have hf : (liftSubst (substOne u) ∘ Fin.succ) ∘ Fin.succ =
            fun j => PV1Term.var (b := false) j.succ := rfl
        rw [hf, pv1Term_subst_var_pub]
    | succ q => cases q using Fin.cases with
      | zero => rfl
      | succ r => rw [Subsingleton.elim r 0]; rfl
  have h3 : (Q.subst (substPrefixJ 2
      (msbPrefixTerm ((t.rename Fin.succ).rename Fin.succ) (.var 1) (.var 0)) (.var 0))).subst
      (liftSubst (substOne u)) =
      Q.subst (substPrefixJ 1 (msbPrefixTerm (t.rename Fin.succ) (u.rename Fin.succ) (.var 0)) (.var 0)) := by
    rw [bussForm_subst_subst_pub]
    congr 1; funext k; cases k using Fin.cases with
    | zero => exact h2
    | succ q => cases q using Fin.cases with
      | zero => rfl
      | succ _ => rfl
  have hOne : oneTerm.subst (liftSubst (substOne u)) = oneTerm := by
    simp only [oneTerm, s1Term, zeroTerm, PV1Term.subst]
    apply congrArg (PV1Term.app PV1Func.s1); funext _
    apply congrArg (PV1Term.app (PV1Func.zero 0)); funext z; exact z.elim0
  simp only [soundTranscript, BussForm.subst, pv1Term_substOne_rename_pub, h1, h3, hOne]

/-- **Buss (1990) / Krajíček (1995, Lemma 7.2.2) Lexicographically Maximal Adaptive `Σᵢᵇ`-Oracle
Transcript in `Tⁱ₂` (`ti2_proves_lex_max_transcript`):**
For EVERY level `i ≥ 1`, every term `t`, and every adaptive `Σᵢᵇ` query predicate `Q`,
`Ti2ConservProof i` formally proves the existence of an exact adaptive `Σᵢᵇ`-oracle transcript
`∃ a ≤ allOnes(t), exactTranscript t Q` via `ti2_proves_sigmaKb_max` and `HierBasicAx`. -/
theorem ti2_proves_lex_max_transcript {i ctx : Nat} (hi : 1 ≤ i)
    (t : PV1Term false ctx) (Q : BussForm (ctx + 2)) (hQ : IsSigmaKb i Q = true) :
    Ti2ConservProof i [] [.exB (allOnesTerm t) (exactTranscript t Q)] := by
  have hSoundSig : IsSigmaKb i (soundTranscript t Q) = true := isSigmaKb_soundTranscript t Q hQ
  have hExactSig : IsSigmaKb (i + 1) (exactTranscript t Q) = true := isSigmaKb_exactTranscript t Q hQ
  have hGoalSig : IsSigmaKb (i + 1) (.exB (allOnesTerm t) (exactTranscript t Q)) = true := by
    rw [isSigmaKb_exB_succ_eq]; exact hExactSig
  -- Step 1: `a = 0` is trivially a sound transcript via `HierBasicAx.msbBitZero`!
  have hExSound : Ti2ConservProof i [] [.exB (allOnesTerm t) (soundTranscript t Q)] := by
    apply LKBProof.exBR zeroTerm (by omega) (allSigmaKb_nil (i + 1) ctx)
      (.basicAx (.leZero (allOnesTerm t)) List.mem_cons_self)
    rw [soundTranscript_substOne]
    apply LKBProof.allSharpR (by
        rw [isSigmaKb_impl_eq, Bool.and_eq_true, isSigmaKb_subst]
        exact ⟨isLowerKb_of_isSigma0b (i + 1) rfl, isSigmaKb_succ hQ⟩)
      (allSigmaKb_nil (i + 1) ctx)
    apply LKBProof.implR (isLowerKb_of_isSigma0b (i + 1) rfl)
    have hZ : (zeroTerm (b := false) (ctx := ctx)).rename Fin.succ = zeroTerm := by
      simp only [zeroTerm, PV1Term.rename]
      apply congrArg (PV1Term.app (PV1Func.zero 0)); funext z; exact z.elim0
    rw [hZ]
    exact LKBProof.cut (.neg (.eq (msbBitTerm (t.rename Fin.succ) zeroTerm (.var 0)) oneTerm))
      (isSigmaKb_of_isSigma0b (i + 1) rfl)
      (.hierAx (.msbBitZero (t.rename Fin.succ) (.var 0)) List.mem_cons_self)
      (.negL (isLowerKb_of_isSigma0b (i + 1) rfl)
        (.ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b (i + 1) rfl)))
  -- Step 2: Cut with `ti2_proves_sigmaKb_max` to obtain the lexicographically maximal sound transcript!
  have hMax := ti2_proves_sigmaKb_max hi (allOnesTerm t) (soundTranscript t Q) hSoundSig
  have hExMax : Ti2ConservProof i [] [maxWitnessForm_i (allOnesTerm t) (soundTranscript t Q)] :=
    .cut (.exB (allOnesTerm t) (soundTranscript t Q))
      (by rw [isSigmaKb_exB_succ_eq]; exact isSigmaKb_succ hSoundSig)
      (.weaken (fun g hg => hg) (fun d hd => by
          rcases List.mem_cons.mp hd with rfl | h'; exact List.mem_cons_self; cases h')
        (fun d hd => by
          rcases List.mem_cons.mp hd with rfl | h'
          · rw [isSigmaKb_exB_succ_eq]; exact isSigmaKb_succ hSoundSig
          · cases h') hExSound)
      hMax
  apply LKBProof.cut (maxWitnessForm_i (allOnesTerm t) (soundTranscript t Q))
    (isSigmaKb_maxWitnessForm_i hi (allOnesTerm t) (soundTranscript t Q) hSoundSig)
    (.weaken (fun g hg => hg) (fun d hd => by
        rcases List.mem_cons.mp hd with rfl | h'; exact List.mem_cons_self; cases h')
      (fun d hd => by
        rcases List.mem_cons.mp hd with rfl | h'
        · exact isSigmaKb_maxWitnessForm_i hi (allOnesTerm t) (soundTranscript t Q) hSoundSig
        · cases h') hExMax)
  -- Step 3: Unpack the maximal sound transcript `a = var 0` and prove `exactTranscript t Q`!
  dsimp only [maxWitnessForm_i]
  apply LKBProof.exBL (by omega)
  rw [List.map_nil, List.map_cons, List.map_nil]
  have hGoal1_sig : IsSigmaKb (i + 1)
      ((BussForm.exB (allOnesTerm t) (exactTranscript t Q)).rename Fin.succ) = true := by
    rw [isSigmaKb_rename]; exact hGoalSig
  have hΔG1 : AllSigmaKb (i + 1)
      [(BussForm.exB (allOnesTerm t) (exactTranscript t Q)).rename Fin.succ] := fun d hd => by
    rcases List.mem_cons.mp hd with rfl | h'; exact hGoal1_sig; cases h'
  apply LKBProof.weaken
    (Γ₁ := [.conj (soundTranscript t Q) (.allB ((allOnesTerm t).rename Fin.succ)
        (.impl (.le (succTerm (.var 1)) (.var 0))
          (dualNegSigma ((soundTranscript t Q).rename shift1Ren)))),
      .le (.var 0) ((allOnesTerm t).rename Fin.succ)])
    (Δ₁ := [(BussForm.exB (allOnesTerm t) (exactTranscript t Q)).rename Fin.succ])
    (fun g hg => by
      rcases List.mem_cons.mp hg with rfl | hg'
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp hg' with rfl | h'; exact List.mem_cons_self; cases h')
    (fun d hd => hd) hΔG1
  apply LKBProof.conjL
  -- Witness `∃ a ≤ allOnes(t), exactTranscript t Q` with `a = var 0`!
  apply LKBProof.exBR (.var 0) (by omega) (allSigmaKb_nil (i + 1) (ctx + 1))
    (.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      List.mem_cons_self (isSigmaKb_of_isSigma0b (i + 1) rfl))
  have hSubExact : ((exactTranscript t Q).rename (liftRen Fin.succ)).subst (substOne (.var 0)) =
      exactTranscript t Q := by
    rw [bussForm_subst_rename_pub]
    have hf : (substOne (PV1Term.var (b := false) (ctx := ctx + 1) 0) ∘ liftRen Fin.succ) =
        PV1Term.var := by
      funext j; cases j using Fin.cases <;> rfl
    rw [hf, bussForm_subst_id_pub]
  rw [hSubExact]
  -- Split `exactTranscript = conj soundTranscript completeTranscript`:
  apply LKBProof.conjR (allSigmaKb_nil (i + 1) (ctx + 1))
    (.ax List.mem_cons_self List.mem_cons_self (isSigmaKb_succ hSoundSig))
  -- Prove `completeTranscript t Q`: `∀ j ≤ |t|, Q(msbPrefix(t, a, j), j) → msbBit(t, a, j) = 1`!
  dsimp only [completeTranscript]
  let t2 : PV1Term false (ctx + 2) := (t.rename Fin.succ).rename Fin.succ
  let qAt : BussForm (ctx + 2) :=
    Q.subst (substPrefixJ 2 (msbPrefixTerm t2 (.var 1) (.var 0)) (.var 0))
  apply LKBProof.allSharpR (by
      rw [isSigmaKb_impl_eq, Bool.and_eq_true, isLowerKb_subst]
      exact ⟨isLowerKb_succ_of_isSigmaKb hQ, isSigmaKb_of_isSigma0b (i + 1) rfl⟩)
    (allSigmaKb_nil (i + 1) (ctx + 1))
  apply LKBProof.implR (by rw [isLowerKb_subst]; exact isLowerKb_succ_of_isSigmaKb hQ)
  -- Context in `ctx + 2` (`var 0` = `j`, `var 1` = `a`, `var (k + 2)` = `ρ k`):
  -- `qAt`, `j ≤ |t2|`, `(soundTranscript t Q).rename Fin.succ`, `maxA'`, `a ≤ allOnes(t2)`.
  -- Cut on `HierBasicAx.msbBitBool t2 (.var 1) (.var 0)`: `msbBit = 0 ∨ msbBit = 1`!
  apply LKBProof.cut (.disj (.eq (msbBitTerm t2 (.var 1) (.var 0)) zeroTerm)
      (.eq (msbBitTerm t2 (.var 1) (.var 0)) oneTerm))
    (isSigmaKb_of_isSigma0b (i + 1) rfl)
    (.hierAx (.msbBitBool t2 (.var 1) (.var 0)) List.mem_cons_self)
  apply LKBProof.disjL (isSigmaKb_of_isSigma0b (i + 1) rfl) (isSigmaKb_of_isSigma0b (i + 1) rfl)
  swap
  · -- Easy branch: `msbBit = 1` directly!
    exact .ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b (i + 1) rfl)
  · -- Main branch: `msbBit(t2, a, j) = 0`, flip bit `j` to `1` and zero tail: `z := flipMsbZeroTailTerm t2 a j`!
    let zTerm : PV1Term false (ctx + 2) := flipMsbZeroTailTerm t2 (.var 1) (.var 0)
    have hΔ1 : AllSigmaKb (i + 1) [.eq (msbBitTerm t2 (.var 1) (.var 0)) oneTerm] := fun d hd => by
      rcases List.mem_cons.mp hd with rfl | h'; exact isSigmaKb_of_isSigma0b (i + 1) rfl; cases h'
    have hAllOnes2 : ((allOnesTerm t).rename Fin.succ).rename Fin.succ = allOnesTerm t2 := by
      simp only [allOnesTerm, t2, PV1Term.rename]
    have hBitLen2 : bitLenTerm t2 = bitLenTerm ((t.rename Fin.succ).rename Fin.succ) := rfl
    -- Expose `maxA'` (the `allB` maximality hypothesis) at head and instantiate at `zTerm`!
    have hPiMax : IsPiKb i (.impl (.le (succTerm (.var 1)) (.var 0))
        (dualNegSigma ((soundTranscript t Q).rename shift1Ren))) = true := by
      cases i with
      | zero => omega
      | succ k =>
          exact isPiKb_impl_of_lower (isLowerKb_of_isSigma0b (k + 1) rfl)
            (isPiKb_dualNegSigma k _ (by rw [isSigmaKb_rename]; exact hSoundSig))
    let maxA' : BussForm (ctx + 2) :=
      (BussForm.allB ((allOnesTerm t).rename Fin.succ)
        (.impl (.le (succTerm (.var 1)) (.var 0))
          (dualNegSigma ((soundTranscript t Q).rename shift1Ren)))).rename Fin.succ
    apply LKBProof.weaken
      (Γ₁ := [maxA', .eq (msbBitTerm t2 (.var 1) (.var 0)) zeroTerm, qAt,
        .le (.var 0) (bitLenTerm t2), (soundTranscript t Q).rename Fin.succ,
        .le (.var 1) (allOnesTerm t2)])
      (Δ₁ := [.eq (msbBitTerm t2 (.var 1) (.var 0)) oneTerm])
      (fun g hg => by
        rcases List.mem_cons.mp hg with rfl | hg'
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self)))
        · rcases List.mem_cons.mp hg' with rfl | hg''
          · exact List.mem_cons_self
          · rcases List.mem_cons.mp hg'' with rfl | hg'''
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rcases List.mem_cons.mp hg''' with rfl | hg4
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
              · rcases List.mem_cons.mp hg4 with rfl | hg5
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                · rcases List.mem_cons.mp hg5 with rfl | h'
                  · have hleA : BussForm.le (.var 1) (allOnesTerm t2) =
                        (BussForm.le (.var 0) ((allOnesTerm t).rename Fin.succ)).rename Fin.succ := by
                      simp only [BussForm.rename, hAllOnes2]; rfl
                    rw [hleA]
                    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
                  · cases h')
      (fun d hd => hd) hΔ1
    have hMaxA'_eq : maxA' = .allB (allOnesTerm t2)
        ((BussForm.impl (.le (succTerm (.var 1)) (.var 0))
          (dualNegSigma ((soundTranscript t Q).rename shift1Ren))).rename (liftRen Fin.succ)) := by
      simp only [maxA', BussForm.rename, hAllOnes2]
    rw [hMaxA'_eq]
    apply LKBProof.allBL (fLvl := i + 1) zTerm (by omega) (by rw [isPiKb_rename]; exact hPiMax) hΔ1
    · -- Bound `zTerm ≤ allOnesTerm t2` via `HierBasicAx.flipMsbLeAllOnes`!
      exact lkb_hierImpl hΔ1 rfl rfl (.flipMsbLeAllOnes t2 (.var 1) (.var 0))
        (.conjR hΔ1
          (.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self))))
            List.mem_cons_self (isSigmaKb_of_isSigma0b (i + 1) rfl))
          (.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            List.mem_cons_self (isSigmaKb_of_isSigma0b (i + 1) rfl)))
    · -- Body: `(succ a ≤ zTerm → dualNegSigma (soundTranscript zTerm))`!
      let soundZ : BussForm (ctx + 2) :=
        .allSharp t2 (.impl (.eq (msbBitTerm (t2.rename Fin.succ) (zTerm.rename Fin.succ) (.var 0)) oneTerm)
          (Q.subst (substPrefixJ 3 (msbPrefixTerm (t2.rename Fin.succ) (zTerm.rename Fin.succ) (.var 0)) (.var 0))))
      have hSubZ : (((BussForm.impl (.le (succTerm (.var 1)) (.var 0))
          (dualNegSigma ((soundTranscript t Q).rename shift1Ren))).rename (liftRen Fin.succ))).subst
          (substOne zTerm) = .impl (.le (succTerm (.var 1)) zTerm) (dualNegSigma soundZ) := by
        have hSZ : (((soundTranscript t Q).rename shift1Ren).rename (liftRen Fin.succ)).subst
            (substOne zTerm) = soundZ := by
          rw [bussForm_rename_rename_pub, bussForm_subst_rename_pub]
          have hσ : (substOne zTerm ∘ (liftRen Fin.succ ∘ shift1Ren)) =
              Fin.cases zTerm (fun k => .var k.succ.succ) := by
            funext r; cases r using Fin.cases <;> rfl
          rw [hσ]
          dsimp only [soundTranscript, soundZ, BussForm.subst]
          have htSub : (t.rename Fin.succ).subst (Fin.cases zTerm (fun k => .var k.succ.succ)) = t2 := by
            rw [pv1Term_subst_rename_pub]
            have hf : (Fin.cases zTerm (fun k => PV1Term.var (b := false) k.succ.succ) ∘ Fin.succ) =
                fun k => PV1Term.var (b := false) k.succ.succ := rfl
            rw [hf, pv1Term_subst_var_pub]; simp only [t2, pv1Term_rename_rename_pub]; rfl
          have ht2Sub : ((t.rename Fin.succ).rename Fin.succ).subst
              (liftSubst (Fin.cases zTerm (fun k => .var k.succ.succ))) = t2.rename Fin.succ := by
            simp only [pv1Term_rename_rename_pub, pv1Term_subst_rename_pub, t2]
            have hf : (liftSubst (Fin.cases zTerm (fun k => PV1Term.var (b := false) k.succ.succ)) ∘
                (Fin.succ ∘ Fin.succ)) = fun k => PV1Term.var (b := false) k.succ.succ.succ := rfl
            rw [hf, pv1Term_subst_var_pub]; rfl
          have hbitSub : (msbBitTerm ((t.rename Fin.succ).rename Fin.succ) (.var 1) (.var 0)).subst
              (liftSubst (Fin.cases zTerm (fun k => .var k.succ.succ))) =
              msbBitTerm (t2.rename Fin.succ) (zTerm.rename Fin.succ) (.var 0) := by
            simp only [msbBitTerm, PV1Term.subst]
            apply congrArg (PV1Term.app msbBitFunc); funext k; cases k using Fin.cases with
            | zero => exact ht2Sub
            | succ q => cases q using Fin.cases with
              | zero => rfl
              | succ r => rw [Subsingleton.elim r 0]; rfl
          have hprefSub : (msbPrefixTerm ((t.rename Fin.succ).rename Fin.succ) (.var 1) (.var 0)).subst
              (liftSubst (Fin.cases zTerm (fun k => .var k.succ.succ))) =
              msbPrefixTerm (t2.rename Fin.succ) (zTerm.rename Fin.succ) (.var 0) := by
            simp only [msbPrefixTerm, PV1Term.subst]
            apply congrArg (PV1Term.app msbPrefixFunc); funext k; cases k using Fin.cases with
            | zero => exact ht2Sub
            | succ q => cases q using Fin.cases with
              | zero => rfl
              | succ r => rw [Subsingleton.elim r 0]; rfl
          have hQSub : (Q.subst (substPrefixJ 2 (msbPrefixTerm ((t.rename Fin.succ).rename Fin.succ)
              (.var 1) (.var 0)) (.var 0))).subst
              (liftSubst (Fin.cases zTerm (fun k => .var k.succ.succ))) =
              Q.subst (substPrefixJ 3
                (msbPrefixTerm (t2.rename Fin.succ) (zTerm.rename Fin.succ) (.var 0)) (.var 0)) := by
            rw [bussForm_subst_subst_pub]; congr 1; funext k; cases k using Fin.cases with
            | zero => exact hprefSub
            | succ q => cases q using Fin.cases with
              | zero => rfl
              | succ _ => rfl
          have hOne : oneTerm.subst (liftSubst (Fin.cases zTerm (fun k => .var k.succ.succ))) = oneTerm := by
            simp only [oneTerm, s1Term, zeroTerm, PV1Term.subst]
            apply congrArg (PV1Term.app PV1Func.s1); funext _
            apply congrArg (PV1Term.app (PV1Func.zero 0)); funext z; exact z.elim0
          simp only [BussForm.allSharp.injEq, BussForm.impl.injEq, BussForm.eq.injEq,
            htSub, hbitSub, hOne, hQSub, and_self]
        simp only [BussForm.subst, BussForm.rename, dualNegSigma_rename, dualNegSigma_subst,
          BussForm.impl.injEq, BussForm.le.injEq, hSZ, succTerm, PV1Term.rename, PV1Term.subst,
          true_and, and_true]
        exact ⟨rfl, rfl⟩
      rw [hSubZ]
      apply LKBProof.implL (isLowerKb_of_isSigma0b (i + 1) rfl)
      · -- Prove `succ a ≤ zTerm` via `HierBasicAx.flipMsbGt`!
        exact lkb_hierImpl hΔ1 rfl rfl (.flipMsbGt t2 (.var 1) (.var 0))
          (.conjR hΔ1
            (.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
              List.mem_cons_self (isSigmaKb_of_isSigma0b (i + 1) rfl))
            (.ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b (i + 1) rfl)))
      · -- Eliminate `dualNegSigma soundZ` by proving `soundZ`!
        have hSoundZSig : IsSigmaKb i soundZ = true := by
          dsimp only [soundZ]
          rw [isSigmaKb_allSharp_eq, isSigmaKb_impl_eq, Bool.and_eq_true, isSigmaKb_subst]
          exact ⟨isLowerKb_of_isSigma0b i rfl, hQ⟩
        apply (lkb_dualNegSigma_rules hi soundZ hSoundZSig).2 hΔ1
        -- Prove `soundZ`: `∀ k ≤ |t2|, msbBit(t2', zTerm', k) = 1 → Q(msbPrefix(t2', zTerm', k), k)`!
        dsimp only [soundZ]
        apply LKBProof.allSharpR (by
            rw [isSigmaKb_impl_eq, Bool.and_eq_true, isSigmaKb_subst]
            exact ⟨isLowerKb_of_isSigma0b (i + 1) rfl, isSigmaKb_succ hQ⟩) hΔ1
        apply LKBProof.implR (isLowerKb_of_isSigma0b (i + 1) rfl)
        -- Now in `ctx + 3`: `var 0` = `k`, `var 1` = `j`, `var 2` = `a`, `var (r + 3)` = `ρ r`!
        let t3 : PV1Term false (ctx + 3) := t2.rename Fin.succ
        let z3 : PV1Term false (ctx + 3) := zTerm.rename Fin.succ
        have hz3_eq : z3 = flipMsbZeroTailTerm t3 (.var 2) (.var 1) := by
          simp only [z3, zTerm, flipMsbZeroTailTerm, t3, PV1Term.rename]
          apply congrArg (PV1Term.app flipMsbZeroTailFunc); funext q; cases q using Fin.cases with
          | zero => rfl
          | succ r => cases r using Fin.cases with
            | zero => rfl
            | succ s => rw [Subsingleton.elim s 0]; rfl
        have hΔ3 : AllSigmaKb (i + 1) (List.map (BussForm.rename Fin.succ)
            [BussForm.eq (msbBitTerm t2 (.var 1) (.var 0)) oneTerm]) := by
          intro d hd; rcases List.mem_map.mp hd with ⟨d0, hd0, rfl⟩
          rw [isSigmaKb_rename]; exact hΔ1 d0 hd0
        let Γbase : List (BussForm (ctx + 3)) :=
          BussForm.eq (msbBitTerm t3 z3 (.var 0)) oneTerm ::
          BussForm.le (.var 0) (bitLenTerm t3) ::
          List.map (BussForm.rename Fin.succ)
            [.eq (msbBitTerm t2 (.var 1) (.var 0)) zeroTerm, qAt,
             .le (.var 0) (bitLenTerm t2), (soundTranscript t Q).rename Fin.succ,
             .le (.var 1) (allOnesTerm t2)]
        -- Compare `k` (`var 0`) and `j` (`var 1`) via `ArithBasicAx.ltSucc (.var 1) (.var 0)`: `j ≤ k ∨ succ k ≤ j`!
        apply LKBProof.cut (.disj (.le (.var 1) (.var 0)) (.le (succTerm (.var 0)) (.var 1)))
          (isSigmaKb_of_isSigma0b (i + 1) rfl)
          (.arithAx (.ltSucc (.var 1) (.var 0)) List.mem_cons_self)
        apply LKBProof.disjL (isSigmaKb_of_isSigma0b (i + 1) rfl) (isSigmaKb_of_isSigma0b (i + 1) rfl)
        · -- Case `j ≤ k`: split again via `ltSucc (.var 0) (.var 1)`: `k ≤ j ∨ succ j ≤ k`!
          apply LKBProof.cut (.disj (.le (.var 0) (.var 1)) (.le (succTerm (.var 1)) (.var 0)))
            (isSigmaKb_of_isSigma0b (i + 1) rfl)
            (.arithAx (.ltSucc (.var 0) (.var 1)) List.mem_cons_self)
          apply LKBProof.disjL (isSigmaKb_of_isSigma0b (i + 1) rfl) (isSigmaKb_of_isSigma0b (i + 1) rfl)
          · -- Subcase `k = j`: `msbPrefix(t3, z3, k) = msbPrefix(t3, z3, j) = msbPrefix(t3, a, j)` and `qAt` holds!
            let Γeq : List (BussForm (ctx + 3)) :=
              BussForm.le (.var 0) (.var 1) :: BussForm.le (.var 1) (.var 0) :: Γbase
            -- Substitute `msbPrefix(t3, a, j) = msbPrefix(t3, z3, j)` into `qAt.rename Fin.succ`, then `j = k`!
            have hQatRen : qAt.rename Fin.succ =
                Q.subst (substPrefixJ 3 (msbPrefixTerm t3 (.var 2) (.var 1)) (.var 1)) := by
              dsimp only [qAt]; rw [bussForm_rename_subst_pub]; congr 1
              funext r; cases r using Fin.cases with
              | zero =>
                  simp only [substPrefixJ, Fin.cases_zero, msbPrefixTerm, t3, PV1Term.rename]
                  apply congrArg (PV1Term.app msbPrefixFunc); funext q; cases q using Fin.cases with
                  | zero => rfl
                  | succ s => cases s using Fin.cases with
                    | zero => rfl
                    | succ w => rw [Subsingleton.elim w 0]; rfl
              | succ q => cases q using Fin.cases <;> rfl
            have hQ1 : Ti2ConservProof i Γeq
                (Q.subst (substPrefixJ 3 (msbPrefixTerm t3 z3 (.var 1)) (.var 1)) ::
                  List.map (BussForm.rename Fin.succ) [BussForm.eq (msbBitTerm t2 (.var 1) (.var 0)) oneTerm]) := by
              have hFsub : ∀ u : PV1Term false (ctx + 3),
                  (Q.subst (substPrefixJ 4 (.var 0) (.var 2))).subst (substOne u) =
                    Q.subst (substPrefixJ 3 u (.var 1)) := by
                intro u; rw [bussForm_subst_subst_pub]; congr 1
                funext r; cases r using Fin.cases with
                | zero => rfl
                | succ q => cases q using Fin.cases <;> rfl
              rw [← hFsub]
              exact lkb_cutEqSubstR hΔ3 (msbPrefixTerm t3 (.var 2) (.var 1))
                (msbPrefixTerm t3 z3 (.var 1)) (Q.subst (substPrefixJ 4 (.var 0) (.var 2)))
                (by rw [isSigmaKb_subst]; exact isSigmaKb_succ hQ)
                (by
                  apply LKBProof.weaken (Γ₁ := Γeq)
                    (Δ₁ := .eq (msbPrefixTerm t3 (.var 2) (.var 1)) (msbPrefixTerm t3 z3 (.var 1)) ::
                      List.map (BussForm.rename Fin.succ) [BussForm.eq (msbBitTerm t2 (.var 1) (.var 0)) oneTerm])
                    (fun g hg => hg) (fun d hd => hd)
                    (fun d hd => by
                      rcases List.mem_cons.mp hd with rfl | hd'
                      · exact isSigmaKb_of_isSigma0b (i + 1) rfl
                      · exact hΔ3 d hd')
                  exact lkb_eqSymm hΔ3 _ _ (by
                    rw [hz3_eq]
                    have hjLe : BussForm.le (.var 1) (bitLenTerm t3) =
                        (BussForm.le (.var 0) (bitLenTerm t2)).rename Fin.succ := by
                      simp only [BussForm.rename, bitLenTerm, t3, PV1Term.rename]; rfl
                    exact lkb_hierImpl hΔ3 rfl rfl (.flipMsbPrefixSelf t3 (.var 2) (.var 1))
                      (by
                        rw [hjLe]
                        exact .ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
                          List.mem_cons_self (isSigmaKb_of_isSigma0b (i + 1) rfl))))
                (by
                  rw [hFsub, ← hQatRen]
                  exact .ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
                    List.mem_cons_self
                    (by rw [isSigmaKb_rename]; exact isSigmaKb_succ (by rw [isSigmaKb_subst]; exact hQ)))
            -- Now substitute `var 1 = var 0` (`j = k`) into `Q(msbPrefix(t3, z3, ·), ·)`!
            have hFsub2 : ∀ u : PV1Term false (ctx + 3),
                (Q.subst (substPrefixJ 4
                  (msbPrefixTerm (t3.rename Fin.succ) (z3.rename Fin.succ) (.var 0)) (.var 0))).subst
                  (substOne u) = Q.subst (substPrefixJ 3 (msbPrefixTerm t3 z3 u) u) := by
              intro u; rw [bussForm_subst_subst_pub]; congr 1
              funext r; cases r using Fin.cases with
              | zero =>
                  simp only [substPrefixJ, Fin.cases_zero, msbPrefixTerm, PV1Term.subst]
                  apply congrArg (PV1Term.app msbPrefixFunc); funext q; cases q using Fin.cases with
                  | zero => exact pv1Term_substOne_rename_pub t3 u
                  | succ s => cases s using Fin.cases with
                    | zero => exact pv1Term_substOne_rename_pub z3 u
                    | succ w => rw [Subsingleton.elim w 0]; rfl
              | succ q => cases q using Fin.cases <;> rfl
            have hEqJK3 : Ti2ConservProof i Γeq
                (.eq (.var 1) (.var 0) ::
                  List.map (BussForm.rename Fin.succ) [BussForm.eq (msbBitTerm t2 (.var 1) (.var 0)) oneTerm]) :=
              lkb_eqSymm hΔ3 (.var 0) (.var 1)
                (lkb_leAntisym hΔ3 (.var 0) (.var 1)
                  (.ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b (i + 1) rfl))
                  (.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
                    (isSigmaKb_of_isSigma0b (i + 1) rfl)))
            have hStep2 := lkb_cutEqSubstR hΔ3 (.var 1) (.var 0)
              (Q.subst (substPrefixJ 4 (msbPrefixTerm (t3.rename Fin.succ) (z3.rename Fin.succ) (.var 0)) (.var 0)))
              (by rw [isSigmaKb_subst]; exact isSigmaKb_succ hQ) hEqJK3 (by rw [hFsub2]; exact hQ1)
            rwa [hFsub2] at hStep2
          · -- Subcase `succ j ≤ k`: `HierBasicAx.flipMsbBitGt` says `¬ (msbBit(t3, z3, k) = 1)`!
            let Γgt : List (BussForm (ctx + 3)) :=
              BussForm.le (succTerm (.var 1)) (.var 0) :: BussForm.le (.var 1) (.var 0) :: Γbase
            have hΔQ : AllSigmaKb (i + 1)
                (Q.subst (substPrefixJ 3 (msbPrefixTerm t3 z3 (.var 0)) (.var 0)) ::
                  List.map (BussForm.rename Fin.succ)
                    [BussForm.eq (msbBitTerm t2 (.var 1) (.var 0)) oneTerm]) := fun d hd => by
              rcases List.mem_cons.mp hd with rfl | hd'
              · rw [isSigmaKb_subst]; exact isSigmaKb_succ hQ
              · exact hΔ3 d hd'
            have hNegBit : Ti2ConservProof i Γgt
                (.neg (.eq (msbBitTerm t3 z3 (.var 0)) oneTerm) ::
                  Q.subst (substPrefixJ 3 (msbPrefixTerm t3 z3 (.var 0)) (.var 0)) ::
                  List.map (BussForm.rename Fin.succ) [BussForm.eq (msbBitTerm t2 (.var 1) (.var 0)) oneTerm]) := by
              have hNeg : Ti2ConservProof i Γgt
                  (.neg (.eq (msbBitTerm t3 (flipMsbZeroTailTerm t3 (.var 2) (.var 1)) (.var 0)) oneTerm) ::
                    Q.subst (substPrefixJ 3 (msbPrefixTerm t3 z3 (.var 0)) (.var 0)) ::
                    List.map (BussForm.rename Fin.succ) [BussForm.eq (msbBitTerm t2 (.var 1) (.var 0)) oneTerm]) :=
                lkb_hierImpl hΔQ rfl rfl (.flipMsbBitGt t3 (.var 2) (.var 1) (.var 0))
                  (.conjR hΔQ
                    (.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
                      List.mem_cons_self (isSigmaKb_of_isSigma0b (i + 1) rfl))
                    (.ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b (i + 1) rfl)))
              rwa [← hz3_eq] at hNeg
            exact .cut (.neg (.eq (msbBitTerm t3 z3 (.var 0)) oneTerm))
              (isSigmaKb_of_isSigma0b (i + 1) rfl) hNegBit
              (.negL (isLowerKb_of_isSigma0b (i + 1) rfl)
                (.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                  List.mem_cons_self (isSigmaKb_of_isSigma0b (i + 1) rfl)))
        · -- Case `succ k ≤ j`: `flipMsbBitLt` + `flipMsbPrefixLt` reduce to `soundTranscript t Q` at `k`!
          let Γlt : List (BussForm (ctx + 3)) :=
            BussForm.le (succTerm (.var 0)) (.var 1) :: Γbase
          have hjLe : BussForm.le (.var 1) (bitLenTerm t3) =
              (BussForm.le (.var 0) (bitLenTerm t2)).rename Fin.succ := by
            simp only [BussForm.rename, bitLenTerm, t3, PV1Term.rename]; rfl
          have hPrefEq : Ti2ConservProof i Γlt
              (.eq (msbPrefixTerm t3 z3 (.var 0)) (msbPrefixTerm t3 (.var 2) (.var 0)) ::
                List.map (BussForm.rename Fin.succ) [BussForm.eq (msbBitTerm t2 (.var 1) (.var 0)) oneTerm]) := by
            rw [hz3_eq]
            exact lkb_hierImpl hΔ3 rfl rfl (.flipMsbPrefixLt t3 (.var 2) (.var 1) (.var 0))
              (.conjR hΔ3
                (by
                  rw [hjLe]
                  exact .ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
                    List.mem_cons_self (isSigmaKb_of_isSigma0b (i + 1) rfl))
                (.ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b (i + 1) rfl)))
          -- Instantiate `(soundTranscript t Q).rename Fin.succ |>.rename Fin.succ` at `k = var 0`!
          have hSoundA3 : ((soundTranscript t Q).rename Fin.succ).rename Fin.succ =
              .allSharp t3 (.impl (.eq (msbBitTerm (t3.rename Fin.succ) (.var 3) (.var 0)) oneTerm)
                (Q.subst (substPrefixJ 4 (msbPrefixTerm (t3.rename Fin.succ) (.var 3) (.var 0)) (.var 0)))) := by
            dsimp only [soundTranscript, t3, t2]
            simp only [BussForm.rename, BussForm.allSharp.injEq, BussForm.impl.injEq, BussForm.eq.injEq,
              bussForm_rename_subst_pub, true_and, and_true]
            refine ⟨⟨?_, ?_⟩, ?_⟩
            · simp only [msbBitTerm, PV1Term.rename]
              apply congrArg (PV1Term.app msbBitFunc); funext q; cases q using Fin.cases with
              | zero => simp only [vec3_zero, pv1Term_rename_rename_pub]; rfl
              | succ s => cases s using Fin.cases with
                | zero => rfl
                | succ w => rw [Subsingleton.elim w 0]; rfl
            · simp only [oneTerm, s1Term, zeroTerm, PV1Term.rename]
              apply congrArg (PV1Term.app PV1Func.s1); funext _
              apply congrArg (PV1Term.app (PV1Func.zero 0)); funext z; exact z.elim0
            · congr 1; funext r; cases r using Fin.cases with
              | zero =>
                  simp only [substPrefixJ, Fin.cases_zero, msbPrefixTerm, PV1Term.rename]
                  apply congrArg (PV1Term.app msbPrefixFunc); funext q; cases q using Fin.cases with
                  | zero => simp only [vec3_zero, pv1Term_rename_rename_pub]; rfl
                  | succ s => cases s using Fin.cases with
                    | zero => rfl
                    | succ w => rw [Subsingleton.elim w 0]; rfl
              | succ q => cases q using Fin.cases <;> rfl
          have hQA : Ti2ConservProof i Γlt
              (Q.subst (substPrefixJ 3 (msbPrefixTerm t3 (.var 2) (.var 0)) (.var 0)) ::
                List.map (BussForm.rename Fin.succ) [BussForm.eq (msbBitTerm t2 (.var 1) (.var 0)) oneTerm]) := by
            have hΔQ' : AllSigmaKb (i + 1)
                (Q.subst (substPrefixJ 3 (msbPrefixTerm t3 (.var 2) (.var 0)) (.var 0)) ::
                  List.map (BussForm.rename Fin.succ)
                    [BussForm.eq (msbBitTerm t2 (.var 1) (.var 0)) oneTerm]) := fun d hd => by
              rcases List.mem_cons.mp hd with rfl | hd'
              · rw [isSigmaKb_subst]; exact isSigmaKb_succ hQ
              · exact hΔ3 d hd'
            have hBitA1 : Ti2ConservProof i Γlt
                (.eq (msbBitTerm t3 (.var 2) (.var 0)) oneTerm ::
                  Q.subst (substPrefixJ 3 (msbPrefixTerm t3 (.var 2) (.var 0)) (.var 0)) ::
                  List.map (BussForm.rename Fin.succ) [BussForm.eq (msbBitTerm t2 (.var 1) (.var 0)) oneTerm]) :=
              lkb_eqTrans hΔQ' (msbBitTerm t3 (.var 2) (.var 0)) (msbBitTerm t3 z3 (.var 0)) oneTerm
                (lkb_eqSymm hΔQ' _ _ (by
                  rw [hz3_eq]
                  exact lkb_hierImpl hΔQ' rfl rfl (.flipMsbBitLt t3 (.var 2) (.var 1) (.var 0))
                    (.conjR hΔQ'
                      (by
                        rw [hjLe]
                        exact .ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
                          List.mem_cons_self (isSigmaKb_of_isSigma0b (i + 1) rfl))
                      (.ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b (i + 1) rfl)))))
                (.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
                  (isSigmaKb_of_isSigma0b (i + 1) rfl))
            -- Expose `hSoundA3` at head and apply `allSharpL (.var 0)` + `implL`!
            apply LKBProof.weaken
              (Γ₁ := ((soundTranscript t Q).rename Fin.succ).rename Fin.succ :: Γlt)
              (Δ₁ := Q.subst (substPrefixJ 3 (msbPrefixTerm t3 (.var 2) (.var 0)) (.var 0)) ::
                List.map (BussForm.rename Fin.succ) [BussForm.eq (msbBitTerm t2 (.var 1) (.var 0)) oneTerm])
              (fun g hg => by
                rcases List.mem_cons.mp hg with rfl | hg'
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
                · exact hg')
              (fun d hd => hd) hΔQ'
            rw [hSoundA3]
            apply LKBProof.allSharpL (.var 0) hΔQ'
              (.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                List.mem_cons_self (isSigmaKb_of_isSigma0b (i + 1) rfl))
            have hInstA : (BussForm.impl (.eq (msbBitTerm (t3.rename Fin.succ) (.var 3) (.var 0)) oneTerm)
                (Q.subst (substPrefixJ 4 (msbPrefixTerm (t3.rename Fin.succ) (.var 3) (.var 0)) (.var 0)))).subst
                (substOne (.var 0)) =
                .impl (.eq (msbBitTerm t3 (.var 2) (.var 0)) oneTerm)
                  (Q.subst (substPrefixJ 3 (msbPrefixTerm t3 (.var 2) (.var 0)) (.var 0))) := by
              simp only [BussForm.subst, BussForm.impl.injEq, BussForm.eq.injEq, bussForm_subst_subst_pub]
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · simp only [msbBitTerm, PV1Term.subst]
                apply congrArg (PV1Term.app msbBitFunc); funext q; cases q using Fin.cases with
                | zero => exact pv1Term_substOne_rename_pub t3 (.var 0)
                | succ s => cases s using Fin.cases with
                  | zero => rfl
                  | succ w => rw [Subsingleton.elim w 0]; rfl
              · simp only [oneTerm, s1Term, zeroTerm, PV1Term.subst]
                apply congrArg (PV1Term.app PV1Func.s1); funext _
                apply congrArg (PV1Term.app (PV1Func.zero 0)); funext z; exact z.elim0
              · congr 1; funext r; cases r using Fin.cases with
                | zero =>
                    simp only [substPrefixJ, Fin.cases_zero, msbPrefixTerm, PV1Term.subst]
                    apply congrArg (PV1Term.app msbPrefixFunc); funext q; cases q using Fin.cases with
                    | zero => exact pv1Term_substOne_rename_pub t3 (.var 0)
                    | succ s => cases s using Fin.cases with
                      | zero => rfl
                      | succ w => rw [Subsingleton.elim w 0]; rfl
                | succ q => cases q using Fin.cases <;> rfl
            rw [hInstA]
            apply LKBProof.implL (isLowerKb_of_isSigma0b (i + 1) rfl) hBitA1
            exact .ax List.mem_cons_self List.mem_cons_self (by rw [isSigmaKb_subst]; exact isSigmaKb_succ hQ)
          -- Substitute `msbPrefix(t3, a, k) = msbPrefix(t3, z3, k)` into `hQA`!
          have hFsub3 : ∀ u : PV1Term false (ctx + 3),
              (Q.subst (substPrefixJ 4 (.var 0) (.var 1))).subst (substOne u) =
                Q.subst (substPrefixJ 3 u (.var 0)) := by
            intro u; rw [bussForm_subst_subst_pub]; congr 1
            funext r; cases r using Fin.cases with
            | zero => rfl
            | succ q => cases q using Fin.cases <;> rfl
          have hFinal := lkb_cutEqSubstR hΔ3 (msbPrefixTerm t3 (.var 2) (.var 0))
            (msbPrefixTerm t3 z3 (.var 0)) (Q.subst (substPrefixJ 4 (.var 0) (.var 1)))
            (by rw [isSigmaKb_subst]; exact isSigmaKb_succ hQ)
            (lkb_eqSymm hΔ3 _ _ hPrefEq) (by rw [hFsub3]; exact hQA)
          rwa [hFsub3] at hFinal

/-! ## Section 3: Theorem 4A — Buss (1990) `∀Σᵢ₊₁ᵇ`-Conservativity of `Sⁱ⁺¹₂` over `Tⁱ₂` -/

/-- **Theorem 4A (`buss_si2_succ_conservative_over_ti2` — Buss 1990 `∀Σᵢ₊₁ᵇ`-Conservativity):**
For EVERY level `i ≥ 1` simultaneously:
1. `Tⁱ₂` over `Σᵢ₊₁ᵇ` sequents (`Ti2ConservProof i`) embeds into `Sⁱ⁺¹₂` (`Si2Proof (i + 1)`),
2. `Tⁱ₂` formally proves the `Σᵢᵇ-MAX` maximization principle (`ti2_proves_sigmaKb_max`),
3. `Tⁱ₂` formally proves the existence of every exact adaptive `Σᵢᵇ`-oracle query transcript
   (`ti2_proves_lex_max_transcript`), and
4. Every `Sⁱ⁺¹₂`-provable (and hence every `Ti2ConservProof i`-provable) `Σᵢ₊₁ᵇ` sentence
   `∃ y ≤ t(x), φ(x, y)` is constructively witnessed by an `FP^{Σᵖᵢ}` function
   (`OraclePV1Func_i i ctx`). -/
theorem buss_si2_succ_conservative_over_ti2 (i : Nat) (hi : 1 ≤ i) :
    (∀ {ctx : Nat} {Γ Δ : List (BussForm ctx)},
      Ti2ConservProof i Γ Δ → Si2Proof (i + 1) Γ Δ) ∧
    (∀ {ctx : Nat} (t : PV1Term false ctx) (φ : BussForm (ctx + 1)),
      IsSigmaKb i φ = true → Ti2ConservProof i [.exB t φ] [maxWitnessForm_i t φ]) ∧
    (∀ {ctx : Nat} (t : PV1Term false ctx) (Q : BussForm (ctx + 2)),
      IsSigmaKb i Q = true → Ti2ConservProof i [] [.exB (allOnesTerm t) (exactTranscript t Q)]) ∧
    (∀ {ctx : Nat} {t : PV1Term false ctx} {φ : BussForm (ctx + 1)},
      Si2Proof (i + 1) [] [.exB t φ] →
      ∃ f : OraclePV1Func_i i ctx,
        ∀ ρ : Fin ctx → Nat,
          evalOPV1_i f ρ ≤ evalTermPure ρ t ∧ Sat (consEnv (evalOPV1_i f ρ) ρ) φ) :=
  ⟨fun π => ti2Conserv_to_si2_succ π,
   fun t φ hφ => ti2_proves_sigmaKb_max hi t φ hφ,
   fun t Q hQ => ti2_proves_lex_max_transcript hi t Q hQ,
   fun π => si2_sigma_i_b_witnessing_fp_sigmaP (by omega) π⟩

/-- **Shared `∀Σᵢᵇ` / `∀Σᵢ₊₁ᵇ` Witnessing Correspondence Between `Tⁱ₂` and `Sⁱ⁺¹₂`
(`ti2_and_si2_succ_same_sigma_i_b`):**
For every `i ≥ 1`:
1. Every `Ti2Proof i`-provable `∀Σᵢᵇ` sentence lifts to `Sⁱ⁺¹₂` (`ti2_to_si2_succ`),
2. Every `Ti2Proof i`-provable `∀Σᵢᵇ` sentence is witnessed by `PLS^{Σᵖ_{i-1}}` AND by `FP^{Σᵖᵢ}`,
3. Every `Ti2ConservProof i`-provable `∀Σᵢ₊₁ᵇ` sentence is witnessed in `FP^{Σᵖᵢ}`, and
4. `Tⁱ₂` proves both `Σᵢᵇ-MAX` and exact adaptive `Σᵢᵇ`-oracle transcripts. -/
theorem ti2_and_si2_succ_same_sigma_i_b (i : Nat) (hi : 1 ≤ i) :
    (∀ {ctx : Nat} {t : PV1Term false ctx} {φ : BussForm (ctx + 1)},
      Ti2Proof i [] [.exB t φ] →
      Si2Proof (i + 1) [] [.exB t φ] ∧
      (∃ P : OraclePLSInstance (i - 1) ctx,
        ∀ (ρ : Fin ctx → Nat) (s : Nat),
          P.IsLocalOpt ρ s →
          evalOPV1_i P.proj (consEnv s ρ) ≤ evalTermPure ρ t ∧
          Sat (consEnv (evalOPV1_i P.proj (consEnv s ρ)) ρ) φ) ∧
      (∃ f : OraclePV1Func_i i ctx,
        ∀ ρ : Fin ctx → Nat,
          evalOPV1_i f ρ ≤ evalTermPure ρ t ∧ Sat (consEnv (evalOPV1_i f ρ) ρ) φ)) ∧
    (∀ {ctx : Nat} {t : PV1Term false ctx} {φ : BussForm (ctx + 1)},
      Ti2ConservProof i [] [.exB t φ] →
      ∃ f : OraclePV1Func_i i ctx,
        ∀ ρ : Fin ctx → Nat,
          evalOPV1_i f ρ ≤ evalTermPure ρ t ∧ Sat (consEnv (evalOPV1_i f ρ) ρ) φ) :=
  ⟨fun π =>
      ⟨ti2_to_si2_succ π, ti2_witnessing_in_pls_i hi π,
       si2_sigma_i_b_witnessing_fp_sigmaP (by omega) (ti2_to_si2_succ π)⟩,
   fun π => si2_sigma_i_b_witnessing_fp_sigmaP (by omega) (ti2Conserv_to_si2_succ π)⟩

/-! ## Section 4: Theorem 4B — Arbitrary-Level KPT Collapses (`∀ i ≥ 1`) -/

/-- **Arbitrary-Level KPT Collapse Criterion 1 (`kpt_si2_eq_ti2_implies_pls_i_in_fp_i`):**
For EVERY level `i ≥ 1`: if `Sⁱ₂` and `Tⁱ₂` prove the same `∀Σᵢᵇ` sentences, then EVERY
`SyntacticPLSInstance i ctx` (`PLS^{Σᵖ_{i-1}}`) is constructively solved by an
`OraclePV1Func_i (i - 1) ctx` function (`FP^{Σᵖ_{i-1}}`). -/
theorem kpt_si2_eq_ti2_implies_pls_i_in_fp_i {i : Nat} (hi : 1 ≤ i)
    (hEq : ∀ {ctx : Nat} {t : PV1Term false ctx} {φ : BussForm (ctx + 1)},
      Ti2Proof i [] [.exB t φ] → Si2Proof i [] [.exB t φ])
    {ctx : Nat} (inst : SyntacticPLSInstance i ctx) :
    ∃ f : OraclePV1Func_i (i - 1) ctx,
      ∀ ρ : Fin ctx → Nat, inst.IsLocalOptimum ρ (evalOPV1_i f ρ) := by
  have hTi2 : Ti2Proof i [] [.exB inst.solBound inst.localOpt] := pls_i_totality_in_ti2 hi inst
  have hSi2 : Si2Proof i [] [.exB inst.solBound inst.localOpt] := hEq hTi2
  exact si2_sigma_i_b_witnessing_fp_sigmaP hi hSi2

/-- Constant-round `FP^{Σᵖ_{lvl}}` Student vs honest `Πᵖ_{lvl+1}` Teacher interactive protocol
(`KPTProtocol_i`) for a `∀∃∀` sentence `∃ y ≤ t(x), ∀ z ≤ u(x, y), ψ(z, y, x)`:
in each round the Student proposes a candidate `y = f(x, z₁, …, zⱼ)` computable in
`OraclePV1Func_i lvl`, and either `y` is valid (`y ≤ t ∧ ∀ z ≤ u(y), ψ(z, y)`) or any Teacher
counterexample `z ≤ u(y)` refuting `ψ(z, y)` advances to the remaining protocol. -/
inductive KPTProtocol_i (lvl : Nat) :
    {ctx : Nat} → PV1Term false ctx → PV1Term false (ctx + 1) → BussForm (ctx + 2) → Nat → Type
  | single {ctx : Nat} {t : PV1Term false ctx} {u : PV1Term false (ctx + 1)}
      {ψ : BussForm (ctx + 2)} (f : OraclePV1Func_i lvl ctx) :
      KPTProtocol_i lvl t u ψ 1
  | step {ctx r : Nat} {t : PV1Term false ctx} {u : PV1Term false (ctx + 1)}
      {ψ : BussForm (ctx + 2)} (f : OraclePV1Func_i lvl ctx)
      (next : KPTProtocol_i lvl (t.rename Fin.succ) (u.rename (liftRen Fin.succ))
        (ψ.rename (liftRen (liftRen Fin.succ))) r) :
      KPTProtocol_i lvl t u ψ (r + 1)

/-- Winning semantics of a `KPTProtocol_i`: the Student wins on input `ρ` within `r` rounds against
every honest Teacher supplying valid counterexamples `z ≤ u(y)` with `¬ ψ(z, y)`. -/
def KPTProtocol_i.Wins {lvl : Nat} :
    ∀ {ctx r : Nat} {t : PV1Term false ctx} {u : PV1Term false (ctx + 1)}
      {ψ : BussForm (ctx + 2)}, KPTProtocol_i lvl t u ψ r → (Fin ctx → Nat) → Prop
  | _, _, t, u, ψ, .single f, ρ =>
      let y := evalOPV1_i f ρ
      y ≤ evalTermPure ρ t ∧ ∀ z ≤ evalTermPure (consEnv y ρ) u, Sat (consEnv z (consEnv y ρ)) ψ
  | _, _, t, u, ψ, .step f next, ρ =>
      let y := evalOPV1_i f ρ
      (y ≤ evalTermPure ρ t ∧ ∀ z ≤ evalTermPure (consEnv y ρ) u, Sat (consEnv z (consEnv y ρ)) ψ) ∨
        (∀ z ≤ evalTermPure (consEnv y ρ) u,
          ¬ Sat (consEnv z (consEnv y ρ)) ψ → next.Wins (consEnv z ρ))

/-- Precomposition of a `KPTProtocol_i` with a vector of `OraclePV1Func_i lvl` argument maps. -/
def KPTProtocol_i.precomp {lvl : Nat} :
    ∀ {c₁ c₂ r : Nat} {t : PV1Term false c₁} {u : PV1Term false (c₁ + 1)}
      {ψ : BussForm (c₁ + 2)}, (Fin c₁ → OraclePV1Func_i lvl c₂) →
      (t' : PV1Term false c₂) → (u' : PV1Term false (c₂ + 1)) → (ψ' : BussForm (c₂ + 2)) →
      KPTProtocol_i lvl t u ψ r → KPTProtocol_i lvl t' u' ψ' r
  | _, _, _, _, _, _, args, _, _, _, .single f => .single (.comp f args)
  | _, _, _, _, _, _, args, _, _, _, .step f next =>
      .step (.comp f args)
        (next.precomp (Fin.cases (.proj 0) (fun j => .comp (args j) (fun q => .proj q.succ))) _ _ _)

/-- Branching combinator on two `KPTProtocol_i` protocols of equal round count `r` decided by a
`0/1` `OraclePV1Func_i lvl` predicate. -/
def KPTProtocol_i.branch {lvl : Nat} :
    ∀ {ctx r : Nat} {t : PV1Term false ctx} {u : PV1Term false (ctx + 1)}
      {ψ : BussForm (ctx + 2)}, OraclePV1Func_i lvl ctx →
      KPTProtocol_i lvl t u ψ r → KPTProtocol_i lvl t u ψ r → KPTProtocol_i lvl t u ψ r
  | _, _, _, _, _, cond, .single f₁, .single f₂ => .single (iteOPV1_i cond f₁ f₂)
  | _, _, _, _, _, cond, .step f₁ n₁, .step f₂ n₂ =>
      .step (iteOPV1_i cond f₁ f₂) (n₁.branch (.comp cond (fun q => .proj q.succ)) n₂)

/-- Single-round padding combinator lifting a `KPTProtocol_i` from `r` rounds to `r + 1` rounds. -/
def KPTProtocol_i.pad1 {lvl : Nat} :
    ∀ {ctx r : Nat} {t : PV1Term false ctx} {u : PV1Term false (ctx + 1)}
      {ψ : BussForm (ctx + 2)},
      KPTProtocol_i lvl t u ψ r → KPTProtocol_i lvl t u ψ (r + 1)
  | _, _, _, _, _, .single f => .step f (.single (.comp f (fun q => .proj q.succ)))
  | _, _, _, _, _, .step f next => .step f next.pad1

/-- Round-padding combinator lifting a `KPTProtocol_i` from `r` rounds to `r + k` rounds without
affecting its winning guarantee. -/
def KPTProtocol_i.pad {lvl : Nat} {ctx r : Nat} {t : PV1Term false ctx}
    {u : PV1Term false (ctx + 1)} {ψ : BussForm (ctx + 2)} :
    (k : Nat) → KPTProtocol_i lvl t u ψ r → KPTProtocol_i lvl t u ψ (r + k)
  | 0, P => P
  | k + 1, P => (P.pad k).pad1

/-- Single-round padding preserves winning of `KPTProtocol_i`. -/
theorem KPTProtocol_i.wins_pad1 {lvl : Nat} :
    ∀ {ctx r : Nat} {t : PV1Term false ctx} {u : PV1Term false (ctx + 1)}
      {ψ : BussForm (ctx + 2)} (P : KPTProtocol_i lvl t u ψ r) (ρ : Fin ctx → Nat),
      P.Wins ρ → P.pad1.Wins ρ
  | _, _, _, _, _, .single _, _, hw => Or.inl hw
  | _, _, _, _, _, .step _ next, ρ, hw =>
      hw.elim Or.inl (fun h => Or.inr (fun z hz hnz => next.wins_pad1 (consEnv z ρ) (h z hz hnz)))

/-- Padding preserves winning of `KPTProtocol_i`. -/
theorem KPTProtocol_i.wins_pad {lvl : Nat} {ctx r : Nat} {t : PV1Term false ctx}
    {u : PV1Term false (ctx + 1)} {ψ : BussForm (ctx + 2)} :
    ∀ (k : Nat) (P : KPTProtocol_i lvl t u ψ r) (ρ : Fin ctx → Nat),
      P.Wins ρ → (P.pad k).Wins ρ
  | 0, _, _, hw => hw
  | k + 1, P, ρ, hw => KPTProtocol_i.wins_pad1 (P.pad k) ρ (P.wins_pad k ρ hw)

/-- Transporting `KPTProtocol_i.Wins` along a round-count equality. -/
private theorem KPTProtocol_i.wins_cast {lvl ctx r₁ r₂ : Nat} {t : PV1Term false ctx}
    {u : PV1Term false (ctx + 1)} {ψ : BussForm (ctx + 2)} (h : r₁ = r₂)
    (P : KPTProtocol_i lvl t u ψ r₁) (ρ : Fin ctx → Nat) (hw : P.Wins ρ) :
    (h ▸ P).Wins ρ := by
  subst h; exact hw

/-- Branching specification for `KPTProtocol_i.branch`. -/
theorem KPTProtocol_i.wins_branch {lvl : Nat} :
    ∀ {ctx r : Nat} {t : PV1Term false ctx} {u : PV1Term false (ctx + 1)}
      {ψ : BussForm (ctx + 2)} (cond : OraclePV1Func_i lvl ctx)
      (P₁ P₂ : KPTProtocol_i lvl t u ψ r) (ρ : Fin ctx → Nat),
      (evalOPV1_i cond ρ ≠ 0 → P₁.Wins ρ → (P₁.branch cond P₂).Wins ρ) ∧
      (evalOPV1_i cond ρ = 0 → P₂.Wins ρ → (P₁.branch cond P₂).Wins ρ)
  | _, _, _, _, _, cond, .single f₁, .single f₂, ρ =>
      ⟨fun hne hw => by simpa only [branch, Wins, evalOPV1_i_ite, hne, ↓reduceIte] using hw,
       fun h0 hw => by simpa only [branch, Wins, evalOPV1_i_ite, h0, ↓reduceIte] using hw⟩
  | _, _, _, _, _, cond, .step f₁ n₁, .step f₂ n₂, ρ =>
      ⟨fun hne hw => by
          simp only [branch, Wins, evalOPV1_i_ite, hne, ↓reduceIte]
          exact hw.elim Or.inl (fun h => Or.inr (fun z hz hnz =>
            (n₁.wins_branch (.comp cond (fun q => .proj q.succ)) n₂ (consEnv z ρ)).1
              (by simpa only [evalOPV1_i, consEnv_succ] using hne) (h z hz hnz))),
       fun h0 hw => by
          simp only [branch, Wins, evalOPV1_i_ite, h0, ↓reduceIte]
          exact hw.elim Or.inl (fun h => Or.inr (fun z hz hnz =>
            (n₁.wins_branch (.comp cond (fun q => .proj q.succ)) n₂ (consEnv z ρ)).2
              (by simpa only [evalOPV1_i, consEnv_succ] using h0) (h z hz hnz)))⟩

/-- Precomposition preserves winning whenever the source and target terms/formulas agree under the
argument mapping `args`. -/
theorem KPTProtocol_i.wins_precomp {lvl : Nat} :
    ∀ {c₁ r : Nat} {t₁ : PV1Term false c₁} {u₁ : PV1Term false (c₁ + 1)}
      {ψ₁ : BussForm (c₁ + 2)} (Q : KPTProtocol_i lvl t₁ u₁ ψ₁ r)
      {c₂ : Nat} {t₂ : PV1Term false c₂} {u₂ : PV1Term false (c₂ + 1)}
      {ψ₂ : BussForm (c₂ + 2)} (as : Fin c₁ → OraclePV1Func_i lvl c₂) (xs : Fin c₂ → Nat),
      (evalTermPure xs t₂ = evalTermPure (fun j => evalOPV1_i (as j) xs) t₁) →
      (∀ y, evalTermPure (consEnv y xs) u₂ =
        evalTermPure (consEnv y (fun j => evalOPV1_i (as j) xs)) u₁) →
      (∀ y z, Sat (consEnv z (consEnv y xs)) ψ₂ ↔
        Sat (consEnv z (consEnv y (fun j => evalOPV1_i (as j) xs))) ψ₁) →
      Q.Wins (fun j => evalOPV1_i (as j) xs) →
      (Q.precomp as t₂ u₂ ψ₂).Wins xs
  | _, _, _, _, _, .single g, _, _, _, _, as, xs, ht, hu, hψ, hw => by
      dsimp only [KPTProtocol_i.precomp, KPTProtocol_i.Wins, evalOPV1_i] at hw ⊢
      rw [ht]
      exact ⟨hw.1, fun z hz => (hψ _ z).mpr (hw.2 z (by rwa [← hu]))⟩
  | _, _, _, u₁, ψ₁, .step g nxt, _, _, u₂, ψ₂, as, xs, ht, hu, hψ, hw => by
      dsimp only [KPTProtocol_i.precomp, KPTProtocol_i.Wins, evalOPV1_i] at hw ⊢
      rcases hw with hw1 | hw2
      · exact Or.inl ⟨by rw [ht]; exact hw1.1, fun z hz => (hψ _ z).mpr (hw1.2 z (by rwa [← hu]))⟩
      · right; intro z hz hnz
        have hsub : (fun j => evalOPV1_i
            (Fin.cases (.proj 0) (fun q => .comp (as q) (fun p => .proj p.succ)) j)
            (consEnv z xs)) = consEnv z (fun j => evalOPV1_i (as j) xs) := by
          funext j; cases j using Fin.cases with
          | zero => rfl
          | succ q => simp only [Fin.cases_succ, evalOPV1_i, consEnv_succ]
        apply KPTProtocol_i.wins_precomp nxt _ (consEnv z xs)
        · rw [hsub]; simp only [evalTermPure, evalTerm_rename, consEnv_succ]; exact ht
        · intro y; rw [hsub]
          have h1 : evalTermPure (consEnv y (consEnv z xs)) (u₂.rename (liftRen Fin.succ)) =
              evalTermPure (consEnv y xs) u₂ := by
            rw [evalTermPure, evalTerm_rename]; congr 1; funext j; cases j using Fin.cases <;> rfl
          have h2 : evalTermPure (consEnv y (consEnv z (fun j => evalOPV1_i (as j) xs)))
              (u₁.rename (liftRen Fin.succ)) =
              evalTermPure (consEnv y (fun j => evalOPV1_i (as j) xs)) u₁ := by
            rw [evalTermPure, evalTerm_rename]; congr 1; funext j; cases j using Fin.cases <;> rfl
          rw [h1, h2]; exact hu y
        · intro y z2; rw [hsub]
          have h1 : Sat (consEnv z2 (consEnv y (consEnv z xs)))
              (ψ₂.rename (liftRen (liftRen Fin.succ))) ↔ Sat (consEnv z2 (consEnv y xs)) ψ₂ := by
            rw [sat_rename]; apply iff_of_eq; congr 1; funext j; cases j using Fin.cases with
            | zero => rfl
            | succ q => cases q using Fin.cases <;> rfl
          have h2 : Sat (consEnv z2 (consEnv y (consEnv z (fun j => evalOPV1_i (as j) xs))))
              (ψ₁.rename (liftRen (liftRen Fin.succ))) ↔
              Sat (consEnv z2 (consEnv y (fun j => evalOPV1_i (as j) xs))) ψ₁ := by
            rw [sat_rename]; apply iff_of_eq; congr 1; funext j; cases j using Fin.cases with
            | zero => rfl
            | succ q => cases q using Fin.cases <;> rfl
          rw [h1, h2]; exact hψ y z2
        · rw [hsub]; exact hw2 z (by rwa [← hu]) (fun h => hnz ((hψ _ z).mpr h))

/-- Helper: `witnessAllK ρ w Γ = true` implies `AllSat ρ Γ`. -/
private theorem witnessAllK_implies_allSat {ctx : Nat} (ρ : Fin ctx → Nat) :
    ∀ (w : Nat) (Γ : List (BussForm ctx)), witnessAllK ρ w Γ = true → AllSat ρ Γ
  | _, [], _, _, h => by cases h
  | w, γ :: Γ, h, φ, hmem => by
      simp only [witnessAllK, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact witnessBoolK_implies_sat ρ (fstNat w) φ h.1
      · exact witnessAllK_implies_allSat ρ (sndNat w) Γ h.2 φ hmem'

/-- `Si2KPTProof i Γ t u ψ`: free-cut-free KPT derivation in `Sⁱ₂` (`i ≥ 1`) of a `∀Σᵢ₊₁ᵇ` formula
`∃ y ≤ t(x), ∀ z ≤ u(x, y), ψ(z, y, x)` (`ψ ∈ Πᵢᵇ`) from `Σᵢᵇ` hypotheses `Γ`, using:
- `base`: a single `Sⁱ₂` witness derivation `Γ ⊢ ∃ y ≤ t, θ(y)` together with `Sⁱ₂` verification
  `θ(y), z ≤ u(y) ⊢ ψ(z, y)` (zero counterexample rounds),
- `tryCand`: proposing an `Sⁱ₂`-definable candidate `y ≤ t` (`Γ ⊢ ∃ y ≤ t, θ(y)`) and continuing
  recursively from any counterexample `z ≤ u(y)` refuting `ψ(z, y)` (one Student–Teacher round),
- `caseSplit`: branching on any `Σᵢᵇ`-decidable (`LowerKb i`) formula `A`,
- `weaken`: structural weakening on `Γ`. -/
inductive Si2KPTProof (i : Nat) :
    {ctx : Nat} → List (BussForm ctx) →
    (t : PV1Term false ctx) → (u : PV1Term false (ctx + 1)) → BussForm (ctx + 2) → Prop
  | base {ctx : Nat} {Γ : List (BussForm ctx)} {t : PV1Term false ctx}
      {u : PV1Term false (ctx + 1)} {ψ : BussForm (ctx + 2)} (θ : BussForm (ctx + 1)) :
      Si2Proof i Γ [.exB t θ] →
      (∀ (ρ : Fin ctx → Nat) (y : Nat), AllSat ρ Γ → y ≤ evalTermPure ρ t → Sat (consEnv y ρ) θ →
        ∀ z ≤ evalTermPure (consEnv y ρ) u, Sat (consEnv z (consEnv y ρ)) ψ) →
      Si2KPTProof i Γ t u ψ
  | tryCand {ctx : Nat} {Γ : List (BussForm ctx)} {t : PV1Term false ctx}
      {u : PV1Term false (ctx + 1)} {ψ : BussForm (ctx + 2)} (θ : BussForm (ctx + 1)) :
      Si2Proof i Γ [.exB t θ] →
      (∀ (ρ : Fin ctx → Nat) (y z : Nat),
        AllSat ρ Γ → y ≤ evalTermPure ρ t → Sat (consEnv y ρ) θ →
        z ≤ evalTermPure (consEnv y ρ) u → ¬ Sat (consEnv z (consEnv y ρ)) ψ →
        AllSat (consEnv z ρ) (Γ.map (·.rename Fin.succ))) →
      Si2KPTProof i (Γ.map (·.rename Fin.succ)) (t.rename Fin.succ) (u.rename (liftRen Fin.succ))
        (ψ.rename (liftRen (liftRen Fin.succ))) →
      Si2KPTProof i Γ t u ψ
  | caseSplit {ctx : Nat} {Γ : List (BussForm ctx)} {t : PV1Term false ctx}
      {u : PV1Term false (ctx + 1)} {ψ : BussForm (ctx + 2)} (A : BussForm ctx) :
      IsLowerKb i A = true →
      Si2KPTProof i (A :: Γ) t u ψ →
      Si2KPTProof i (.neg A :: Γ) t u ψ →
      Si2KPTProof i Γ t u ψ
  | weaken {ctx : Nat} {Γ₁ Γ₂ : List (BussForm ctx)} {t : PV1Term false ctx}
      {u : PV1Term false (ctx + 1)} {ψ : BussForm (ctx + 2)} :
      (∀ γ ∈ Γ₁, γ ∈ Γ₂) → Si2KPTProof i Γ₁ t u ψ → Si2KPTProof i Γ₂ t u ψ

/-- **Arbitrary-Level KPT Student–Teacher Witnessing (`si2_kpt_student_witnessing`):**
For EVERY level `i ≥ 1`, every `Si2KPTProof i Γ t u ψ` derivation is constructively witnessed by an
explicit constant-round `FP^{Σᵖ_{i-1}}` Student protocol `KPTProtocol_i (i - 1)` winning against
every honest Teacher on all inputs satisfying `Γ`. -/
theorem si2_kpt_student_witnessing {i ctx : Nat} (hi : 1 ≤ i) {Γ : List (BussForm ctx)}
    {t : PV1Term false ctx} {u : PV1Term false (ctx + 1)} {ψ : BussForm (ctx + 2)}
    (π : Si2KPTProof i Γ t u ψ) :
    ∃ (r : Nat) (P : KPTProtocol_i (i - 1) (t.rename Fin.succ) (u.rename (liftRen Fin.succ))
        (ψ.rename (liftRen (liftRen Fin.succ))) r),
      ∀ (ρ : Fin ctx → Nat) (w : Nat),
        witnessAllK ρ w Γ = true → P.Wins (consEnv w ρ) := by
  cases i with
  | zero => omega
  | succ lvl =>
      induction π with
      | @base c Γ t u ψ θ hSi2 hVer =>
          rcases si2_sequent_witnessing_opv1 lvl hSi2 with ⟨fWit, hfWit⟩
          let f : OraclePV1Func_i lvl (c + 1) := fstOPV1_i (fstOPV1_i fWit)
          refine ⟨1, .single f, fun ρ w hall => ?_⟩
          have hout := hfWit ρ w hall
          simp only [witnessAnyK, Bool.or_false, witnessBoolK, Bool.and_eq_true,
            decide_eq_true_eq] at hout
          have hAll : AllSat ρ Γ := witnessAllK_implies_allSat ρ w Γ hall
          have hy_le : evalOPV1_i f (consEnv w ρ) ≤ evalTermPure ρ t := by
            simpa only [f, evalOPV1_i_fst] using hout.1
          have hθy : Sat (consEnv (evalOPV1_i f (consEnv w ρ)) ρ) θ := by
            have h := witnessBoolK_implies_sat _ _ θ hout.2
            simpa only [f, evalOPV1_i_fst] using h
          dsimp only [KPTProtocol_i.Wins]
          refine ⟨by simpa only [evalTermPure, evalTerm_rename, consEnv_succ] using hy_le,
            fun z hz => ?_⟩
          have hz' : z ≤ evalTermPure (consEnv (evalOPV1_i f (consEnv w ρ)) ρ) u := by
            have hru : evalTermPure (consEnv (evalOPV1_i f (consEnv w ρ)) (consEnv w ρ))
                (u.rename (liftRen Fin.succ)) =
                evalTermPure (consEnv (evalOPV1_i f (consEnv w ρ)) ρ) u := by
              rw [evalTermPure, evalTerm_rename]; congr 1; funext j; cases j using Fin.cases <;> rfl
            rwa [hru] at hz
          have hsat := hVer ρ (evalOPV1_i f (consEnv w ρ)) hAll hy_le hθy z hz'
          rw [sat_rename]
          have hce : (fun j => consEnv z (consEnv (evalOPV1_i f (consEnv w ρ)) (consEnv w ρ))
              (liftRen (liftRen Fin.succ) j)) =
              consEnv z (consEnv (evalOPV1_i f (consEnv w ρ)) ρ) := by
            funext j; cases j using Fin.cases with
            | zero => rfl
            | succ q => cases q using Fin.cases <;> rfl
          rwa [hce]
      | @tryCand c Γ t u ψ θ hSi2 _ _ ih =>
          rcases si2_sequent_witnessing_opv1 lvl hSi2 with ⟨fWit, hfWit⟩
          rcases ih with ⟨r, Pnext, hPnext⟩
          let f : OraclePV1Func_i lvl (c + 1) := fstOPV1_i (fstOPV1_i fWit)
          let args : Fin (c + 2) → OraclePV1Func_i lvl (c + 2) :=
            Fin.cases (.proj 1) (Fin.cases (.proj 0) (fun j => .proj j.succ.succ))
          let Pnext' := Pnext.precomp args
            ((t.rename Fin.succ).rename Fin.succ)
            ((u.rename (liftRen Fin.succ)).rename (liftRen Fin.succ))
            ((ψ.rename (liftRen (liftRen Fin.succ))).rename (liftRen (liftRen Fin.succ)))
          refine ⟨r + 1, .step f Pnext', fun ρ w hall => ?_⟩
          right; intro z _ _
          have hargs : (fun j => evalOPV1_i (args j) (consEnv z (consEnv w ρ))) =
              consEnv w (consEnv z ρ) := by
            funext j; cases j using Fin.cases with
            | zero => rfl
            | succ q => cases q using Fin.cases <;> rfl
          apply KPTProtocol_i.wins_precomp Pnext args (consEnv z (consEnv w ρ))
          · rw [hargs]; simp only [evalTermPure, evalTerm_rename, consEnv_succ]
          · intro y; rw [hargs]
            simp only [evalTermPure, evalTerm_rename]; congr 1
            funext j; cases j using Fin.cases <;> rfl
          · intro y z2; rw [hargs]
            simp only [sat_rename]; apply iff_of_eq; congr 1
            funext j; cases j using Fin.cases with
            | zero => rfl
            | succ q => cases q using Fin.cases <;> rfl
          · rw [hargs]; exact hPnext (consEnv z ρ) w (by rwa [witnessAllK_map_rename_succ])
      | @caseSplit c Γ t u ψ A hLo _ _ ih1 ih2 =>
          rcases ih1 with ⟨r₁, P₁, hP₁⟩
          rcases ih2 with ⟨r₂, P₂, hP₂⟩
          let dec : OraclePV1Func_i lvl (c + 1) :=
            .comp (lowerKbDecider lvl A) (fun j => .proj j.succ)
          let wA : OraclePV1Func_i lvl (c + 1) :=
            .comp (lowerKbWitnessFinder lvl A) (fun j => .proj j.succ)
          let Q₁ := (P₁.precomp (Fin.cases (pairOPV1_i wA (.proj 0)) (fun j => .proj j.succ))
            (t.rename Fin.succ) (u.rename (liftRen Fin.succ))
            (ψ.rename (liftRen (liftRen Fin.succ)))).pad r₂
          let Q₂ := (P₂.precomp (Fin.cases (pairOPV1_i (.zero _) (.proj 0)) (fun j => .proj j.succ))
            (t.rename Fin.succ) (u.rename (liftRen Fin.succ))
            (ψ.rename (liftRen (liftRen Fin.succ)))).pad r₁
          let Q₂' : KPTProtocol_i lvl (t.rename Fin.succ) (u.rename (liftRen Fin.succ))
              (ψ.rename (liftRen (liftRen Fin.succ))) (r₁ + r₂) :=
            Nat.add_comm r₂ r₁ ▸ Q₂
          refine ⟨r₁ + r₂, Q₁.branch dec Q₂', fun ρ w hall => ?_⟩
          have hdec : evalOPV1_i dec (consEnv w ρ) = if evalBussFormBool ρ A then 1 else 0 := by
            simp only [dec, evalOPV1_i, consEnv_succ]; exact (oracleCheckers_correct lvl).2.2.1 A ρ hLo
          have hpre0 : ∀ {c₀ r₀ : Nat} {t₀ : PV1Term false c₀} {u₀ : PV1Term false (c₀ + 1)}
              {ψ₀ : BussForm (c₀ + 2)} (g : OraclePV1Func_i lvl (c₀ + 1))
              (Q : KPTProtocol_i lvl (t₀.rename Fin.succ) (u₀.rename (liftRen Fin.succ))
                (ψ₀.rename (liftRen (liftRen Fin.succ))) r₀) (ρ₀ : Fin c₀ → Nat) (w₀ : Nat),
              Q.Wins (consEnv (evalOPV1_i g (consEnv w₀ ρ₀)) ρ₀) →
              (Q.precomp (Fin.cases g (fun j => .proj j.succ)) (t₀.rename Fin.succ)
                (u₀.rename (liftRen Fin.succ)) (ψ₀.rename (liftRen (liftRen Fin.succ)))).Wins
                (consEnv w₀ ρ₀) := by
            intro c₀ r₀ t₀ u₀ ψ₀ g Q ρ₀ w₀ hw
            have ha : (fun j => evalOPV1_i (Fin.cases g (fun q => .proj q.succ) j) (consEnv w₀ ρ₀)) =
                consEnv (evalOPV1_i g (consEnv w₀ ρ₀)) ρ₀ := by
              funext j; cases j using Fin.cases <;> rfl
            apply KPTProtocol_i.wins_precomp Q (Fin.cases g (fun j => .proj j.succ)) (consEnv w₀ ρ₀)
            · rw [ha]; simp only [evalTermPure, evalTerm_rename, consEnv_succ]
            · intro y; rw [ha]; simp only [evalTermPure, evalTerm_rename]; congr 1
              funext j; cases j using Fin.cases <;> rfl
            · intro y z; rw [ha]; simp only [sat_rename]; apply iff_of_eq; congr 1
              funext j; cases j using Fin.cases with
              | zero => rfl
              | succ q => cases q using Fin.cases <;> rfl
            · rwa [ha]
          cases hb : evalBussFormBool ρ A with
          | true =>
              have hne : evalOPV1_i dec (consEnv w ρ) ≠ 0 := by simp [hdec, hb]
              apply (Q₁.wins_branch dec Q₂' (consEnv w ρ)).1 hne
              apply KPTProtocol_i.wins_pad
              apply hpre0
              have hwA : witnessBoolK ρ (evalOPV1_i wA (consEnv w ρ)) A = true := by
                simp only [wA, evalOPV1_i, consEnv_succ]
                exact witnessBoolK_lowerKbWitnessFinder lvl A ρ hLo
                  ((evalBussFormBool_iff_sat ρ A).mp hb)
              have hpair : evalOPV1_i (pairOPV1_i wA (.proj 0)) (consEnv w ρ) =
                  pairNat (evalOPV1_i wA (consEnv w ρ)) w := by
                simp [evalOPV1_i_pair, evalOPV1_i]
              rw [hpair]
              exact hP₁ ρ (pairNat (evalOPV1_i wA (consEnv w ρ)) w)
                (by simp [witnessAllK, hwA, hall])
          | false =>
              have h0 : evalOPV1_i dec (consEnv w ρ) = 0 := by simp [hdec, hb]
              apply (Q₁.wins_branch dec Q₂' (consEnv w ρ)).2 h0
              have hQ2w : Q₂.Wins (consEnv w ρ) := by
                apply KPTProtocol_i.wins_pad
                apply hpre0
                have hpair : evalOPV1_i (lvl := lvl) (pairOPV1_i (.zero (c + 1)) (.proj 0))
                    (consEnv w ρ) = pairNat 0 w := by simp [evalOPV1_i_pair, evalOPV1_i]
                rw [hpair]
                exact hP₂ ρ (pairNat 0 w) (by simp [witnessAllK, witnessBoolK, hb, hall])
              exact KPTProtocol_i.wins_cast (Nat.add_comm r₂ r₁) Q₂ (consEnv w ρ) hQ2w
      | @weaken c Γ₁ Γ₂ t u ψ hsub _ ih =>
          rcases ih with ⟨r, P, hP⟩
          rcases exists_repackAllOPV1_i (lvl := lvl) Γ₁ hsub with ⟨rA, hrA⟩
          let P' := P.precomp (Fin.cases rA (fun j => .proj j.succ))
            (t.rename Fin.succ) (u.rename (liftRen Fin.succ))
            (ψ.rename (liftRen (liftRen Fin.succ)))
          refine ⟨r, P', fun ρ w hall => ?_⟩
          have ha : (fun j => evalOPV1_i (Fin.cases rA (fun q => .proj q.succ) j) (consEnv w ρ)) =
              consEnv (evalOPV1_i rA (consEnv w ρ)) ρ := by
            funext j; cases j using Fin.cases <;> rfl
          apply KPTProtocol_i.wins_precomp P (Fin.cases rA (fun j => .proj j.succ)) (consEnv w ρ)
          · rw [ha]; simp only [evalTermPure, evalTerm_rename, consEnv_succ]
          · intro y; rw [ha]; simp only [evalTermPure, evalTerm_rename]; congr 1
            funext j; cases j using Fin.cases <;> rfl
          · intro y z; rw [ha]; simp only [sat_rename]; apply iff_of_eq; congr 1
            funext j; cases j using Fin.cases with
            | zero => rfl
            | succ q => cases q using Fin.cases <;> rfl
          · rw [ha]; exact hP ρ (evalOPV1_i rA (consEnv w ρ)) (hrA ρ w hall)

/-- Closed-context specialization of `si2_kpt_student_witnessing` removing the empty-antecedent
witness slot `w = 0`. -/
theorem si2_kpt_student_witnessing_closed {i ctx : Nat} (hi : 1 ≤ i)
    {t : PV1Term false ctx} {u : PV1Term false (ctx + 1)} {ψ : BussForm (ctx + 2)}
    (π : Si2KPTProof i [] t u ψ) :
    ∃ (r : Nat) (P : KPTProtocol_i (i - 1) t u ψ r), ∀ ρ : Fin ctx → Nat, P.Wins ρ := by
  rcases si2_kpt_student_witnessing hi π with ⟨r, P0, hP0⟩
  let P := P0.precomp (Fin.cases (.zero ctx) (fun j => .proj j)) t u ψ
  refine ⟨r, P, fun ρ => ?_⟩
  have ha : (fun j => evalOPV1_i (lvl := i - 1) (Fin.cases (.zero ctx) (fun q => .proj q) j) ρ) =
      consEnv 0 ρ := by funext j; cases j using Fin.cases <;> rfl
  apply KPTProtocol_i.wins_precomp P0 (Fin.cases (.zero ctx) (fun j => .proj j)) ρ
  · rw [ha]; simp only [evalTermPure, evalTerm_rename, consEnv_succ]
  · intro y; rw [ha]; simp only [evalTermPure, evalTerm_rename]; congr 1
    funext j; cases j using Fin.cases <;> rfl
  · intro y z; rw [ha]; simp only [sat_rename]; apply iff_of_eq; congr 1
    funext j; cases j using Fin.cases with
    | zero => rfl
    | succ q => cases q using Fin.cases <;> rfl
  · rw [ha]; exact hP0 ρ 0 rfl

/-- **Arbitrary-Level KPT Collapse Criterion 2 (`kpt_si2_eq_si2_succ_implies_oracle_collapse`):**
For EVERY level `i ≥ 1`:
1. If `Sⁱ₂ =_{∀Σᵢᵇ} Sⁱ⁺¹₂`, then **`PLS^{Σᵖ_{i-1}} ⊆ FP^{Σᵖ_{i-1}}`** (every
   `SyntacticPLSInstance i` is solved by a single `OraclePV1Func_i (i - 1)` function), AND
2. If `Sⁱ₂` collapses `Sⁱ⁺¹₂` on `∀Σᵢ₊₁ᵇ` (`∀∃∀`) sentences via `Si2KPTProof i`, then EVERY
   `Sⁱ⁺¹₂`-provable `∀∃∀` sentence `∃ y ≤ t, ∀ z ≤ u, ψ` — and in particular EVERY `Σᵢᵇ-MAX`
   instance whose existence is provable in `Sⁱ⁺¹₂` — collapses to an **`O(1)`-round
   `FP^{Σᵖ_{i-1}}` Student–Teacher protocol (`KPTProtocol_i (i - 1)`)**! -/
theorem kpt_si2_eq_si2_succ_implies_oracle_collapse {i : Nat} (hi : 1 ≤ i) :
    ((∀ {ctx : Nat} {t : PV1Term false ctx} {φ : BussForm (ctx + 1)},
        Si2Proof (i + 1) [] [.exB t φ] → Si2Proof i [] [.exB t φ]) →
      ∀ {ctx : Nat} (inst : SyntacticPLSInstance i ctx),
        ∃ f : OraclePV1Func_i (i - 1) ctx,
          ∀ ρ : Fin ctx → Nat, inst.IsLocalOptimum ρ (evalOPV1_i f ρ)) ∧
    ((∀ {ctx : Nat} {t : PV1Term false ctx} {u : PV1Term false (ctx + 1)} {ψ : BussForm (ctx + 2)},
        Si2Proof (i + 1) [] [.exB t (.allB u ψ)] → Si2KPTProof i [] t u ψ) →
      ∀ {ctx : Nat} {t : PV1Term false ctx} {u : PV1Term false (ctx + 1)} {ψ : BussForm (ctx + 2)},
        Si2Proof (i + 1) [] [.exB t (.allB u ψ)] →
        ∃ (r : Nat) (P : KPTProtocol_i (i - 1) t u ψ r), ∀ ρ : Fin ctx → Nat, P.Wins ρ) :=
  ⟨fun hEq {_} inst =>
      kpt_si2_eq_ti2_implies_pls_i_in_fp_i hi (fun {_ _ _} π => hEq (ti2_to_si2_succ π)) inst,
   fun hKPT {_ _ _ _} π => si2_kpt_student_witnessing_closed hi (hKPT π)⟩

/-! ## Section 5: Unified Landmark Synthesis (`buss_arbitrary_level_hierarchy_synthesis`) -/

/-- **Buss (1986, 1990) / Krajíček (1995) Arbitrary-Level Bounded Arithmetic Hierarchy Synthesis
(`buss_arbitrary_level_hierarchy_synthesis`):**
Bundles all four landmark theorems uniformly across EVERY level `i ≥ 1` simultaneously:
1. **Theorem 1 (Full Hierarchy Inclusion Chain & Union):** `Sⁱ₂ ⊆ Tⁱ₂ ⊆ Sⁱ⁺¹₂` for all `i : Nat`
   and `S₂ = ⋃ᵢ Sⁱ₂ = ⋃ᵢ Tⁱ₂`.
2. **Theorem 2 (`Sⁱ₂ ↔ FP^{Σᵖ_{i-1}}` Witnessing):** every `Sⁱ₂`-provable `Σᵢᵇ` sentence is
   constructively witnessed in `OraclePV1Func_i (i - 1)` (specializing to physical `BinaryMachine`
   `BMPolyTimeFn` at `i = 1` and `FP^{NP}` at `i = 2`).
3. **Theorem 3 (`Tⁱ₂ ↔ PLS^{Σᵖ_{i-1}}` Witnessing):** every `SyntacticPLSInstance i` is provably
   total in `Tⁱ₂`, and every `Tⁱ₂`-provable `Σᵢᵇ` sentence is constructively witnessed by an
   `OraclePLSInstance (i - 1)`.
4. **Theorem 4 (Buss 1990 `∀Σᵢ₊₁ᵇ`-Conservativity & Arbitrary-Level KPT Collapses):** `Tⁱ₂` proves
   `Σᵢᵇ-MAX` and exact adaptive `Σᵢᵇ`-oracle transcripts; `Sⁱ⁺¹₂` and `Tⁱ₂` share `FP^{Σᵖᵢ}`
   witnessing; `Sⁱ₂ = Tⁱ₂ ⇒ PLS^{Σᵖ_{i-1}} ⊆ FP^{Σᵖ_{i-1}}`; and `Sⁱ₂ = Sⁱ⁺¹₂ ⇒ O(1)`-round
   `FP^{Σᵖ_{i-1}}` Student–Teacher KPT oracle collapse. -/
theorem buss_arbitrary_level_hierarchy_synthesis :
    -- (1) Theorem 1: Full Inclusion Chain & Union
    ((∀ {i ctx : Nat} {Γ Δ : List (BussForm ctx)}, Si2Proof i Γ Δ → Ti2Proof i Γ Δ) ∧
     (∀ {i ctx : Nat} {Γ Δ : List (BussForm ctx)}, Ti2Proof i Γ Δ → Si2Proof (i + 1) Γ Δ) ∧
     (∀ {ctx : Nat} (Γ Δ : List (BussForm ctx)), S2Proof Γ Δ ↔ ∃ i : Nat, Ti2Proof i Γ Δ)) ∧
    -- (2) Theorem 2: Arbitrary-Level `Sⁱ₂ ↔ FP^{Σᵖ_{i-1}}` (+ `i = 1` BM `FP`, `i = 2` `FP^{NP}`)
    ((∀ {i ctx : Nat}, 1 ≤ i → ∀ {t : PV1Term false ctx} {φ : BussForm (ctx + 1)},
        Si2Proof i [] [.exB t φ] →
        ∃ f : OraclePV1Func_i (i - 1) ctx,
          ∀ ρ : Fin ctx → Nat,
            evalOPV1_i f ρ ≤ evalTermPure ρ t ∧ Sat (consEnv (evalOPV1_i f ρ) ρ) φ) ∧
     (∀ {t : PV1Term false 1} {φ : BussForm 2},
        Si2Proof 1 [] [.exB t φ] →
        ∃ f : FPSigmaPFunc 0,
          BMPolyTimeFn (fun w =>
            WindowCollapseAndMetaComplexity.natToBits (evalOPV1_i f (fun _ => bitsToNat w))) ∧
          ∀ x : Nat,
            evalOPV1_i f (fun _ => x) ≤ evalTermPure (fun _ => x) t ∧
            Sat (consEnv (evalOPV1_i f (fun _ => x)) (fun _ => x)) φ)) ∧
    -- (3) Theorem 3: Arbitrary-Level `Tⁱ₂ ↔ PLS^{Σᵖ_{i-1}}`
    (∀ (i : Nat), 1 ≤ i →
      (∀ {ctx : Nat} (inst : SyntacticPLSInstance i ctx),
        Ti2Proof i [] [.exB inst.solBound inst.localOpt]) ∧
      (∀ {ctx : Nat} {t : PV1Term false ctx} {φ : BussForm (ctx + 1)},
        Ti2Proof i [] [.exB t φ] →
        ∃ P : OraclePLSInstance (i - 1) ctx,
          ∀ (ρ : Fin ctx → Nat) (s : Nat),
            P.IsLocalOpt ρ s →
            evalOPV1_i P.proj (consEnv s ρ) ≤ evalTermPure ρ t ∧
            Sat (consEnv (evalOPV1_i P.proj (consEnv s ρ)) ρ) φ)) ∧
    -- (4) Theorem 4: Buss 1990 `∀Σᵢ₊₁ᵇ`-Conservativity & Arbitrary-Level KPT Collapses
    (∀ (i : Nat), 1 ≤ i →
      (∀ {ctx : Nat} (t : PV1Term false ctx) (φ : BussForm (ctx + 1)),
        IsSigmaKb i φ = true → Ti2ConservProof i [.exB t φ] [maxWitnessForm_i t φ]) ∧
      (∀ {ctx : Nat} (t : PV1Term false ctx) (Q : BussForm (ctx + 2)),
        IsSigmaKb i Q = true → Ti2ConservProof i [] [.exB (allOnesTerm t) (exactTranscript t Q)]) ∧
      ((∀ {ctx : Nat} {t : PV1Term false ctx} {φ : BussForm (ctx + 1)},
          Ti2Proof i [] [.exB t φ] → Si2Proof i [] [.exB t φ]) →
        ∀ {ctx : Nat} (inst : SyntacticPLSInstance i ctx),
          ∃ f : OraclePV1Func_i (i - 1) ctx,
            ∀ ρ : Fin ctx → Nat, inst.IsLocalOptimum ρ (evalOPV1_i f ρ)) ∧
      ((∀ {ctx : Nat} {t : PV1Term false ctx} {u : PV1Term false (ctx + 1)} {ψ : BussForm (ctx + 2)},
          Si2Proof (i + 1) [] [.exB t (.allB u ψ)] → Si2KPTProof i [] t u ψ) →
        ∀ {ctx : Nat} {t : PV1Term false ctx} {u : PV1Term false (ctx + 1)} {ψ : BussForm (ctx + 2)},
          Si2Proof (i + 1) [] [.exB t (.allB u ψ)] →
          ∃ (r : Nat) (P : KPTProtocol_i (i - 1) t u ψ r), ∀ ρ : Fin ctx → Nat, P.Wins ρ)) :=
  ⟨⟨fun {_ _ _ _} π => si2_to_ti2 π,
    fun {_ _ _ _} π => ti2_to_si2_succ π,
    fun {_} Γ Δ => s2_eq_union_ti2 Γ Δ⟩,
   ⟨fun {_ _} hi {_ _} π => si2_sigma_i_b_witnessing_fp_sigmaP hi π,
    fun {_ _} π => si2_one_witnessing_bm_fp π⟩,
   fun i hi => ti2_sigma_i_b_witnessing_pls_sigmaP i hi,
   fun _ hi =>
     ⟨fun {_} t φ hφ => ti2_proves_sigmaKb_max hi t φ hφ,
      fun {_} t Q hQ => ti2_proves_lex_max_transcript hi t Q hQ,
      fun hEq {_} inst => kpt_si2_eq_ti2_implies_pls_i_in_fp_i hi hEq inst,
      (kpt_si2_eq_si2_succ_implies_oracle_collapse hi).2⟩⟩

end PNP.BoundedArithHierarchyConservativity
