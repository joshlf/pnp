/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BoundedLinearLogicComplete
import PNP.BoundedLinearLogicConfluence
import PNP.BoundedLinearLogicSound
import PNP.ElementaryLinearLogicEquiv

/-!
# Girard–Scedrov–Scott Exact Characterization (`BLL2 = SLL2 = FP`) & Substructural Atlas
(`PNP.BoundedLinearLogicFPEquiv`)

This module completes the Girard–Scedrov–Scott (1992, *Bounded linear logic: a modular approach to
polynomial-time computability*, Theoretical Computer Science 97(1), 1–66) exact characterization of
deterministic polynomial time via second-order Bounded Linear Logic (`BLL2`), and unifies it with
Lafont's Soft Linear Logic (`SLL2 = FP`, 2004) and Girard / Danos–Joinet's Elementary Linear Logic
(`ELL2 = ELEMENTARY`, 1998 / 2003).

## Main Results

1. **Girard–Scedrov–Scott Characterization (`girard_scedrov_scott_bll_iff_fp`):**
   `InBLLComputable F ↔ BMPolyTimeFn F` (`BLL2 = FP`): a binary word function is computable by a
   generically resource-typed closed `BLL2` proof term if and only if it is computable in
   deterministic polynomial time on a physical 3-symbol `BinaryMachine`.
2. **Substructural Equivalence Chain (`bll_iff_sll`, `bll_equiv_sll_equiv_fp`):**
   `(InBLLComputable F ↔ InSLLComputable F) ∧ (InSLLComputable F ↔ BMPolyTimeFn F)`
   (`BLL2 = SLL2 = FP`), and every `BLL2`-computable function is `ELL2`-computable
   (`bllComputable_implies_ellComputable`, `FP ⊆ ELEMENTARY`).
3. **Three-Discipline Substructural Atlas (`substructural_exponential_disciplines_atlas`):**
   Side-by-side formal synthesis contrasting how three tame exponential modalities keep cut
   elimination inside complexity classes while unindexed dereliction + digging escapes:
   - **Resource-Indexed `!_{x < p}` (`BLL2 = FP`):** retains dereliction, contraction, and digging
     with polynomial weight tracking and cubic polynomial strong normalization.
   - **Multiplexing Without Digging (`SLL2 = FP`):** replaces dereliction and digging by rank-`r`
     multiplexing; adding digging gives `2 ^ n` blowup.
   - **Box-Depth Stratification (`ELL2 = ELEMENTARY`):** drops dereliction and digging with
     unrestricted multi-premise promotion; restoring unindexed dereliction + digging gives
     non-elementary `Tower(n)` blowup.

Prior art and the exact formalized `BLL2` fragment are documented in
`PNP.BoundedLinearLogicCore`.
-/

set_option autoImplicit false

namespace PNP.BoundedLinearLogic

open PNP.SoftLinearLogic
open PNP.HeytingRefutationLattice PNP.HeytingFPBinaryBridge

/-! ## Section 1: Exact `BLL2 = FP` and `BLL2 = SLL2 = FP` Equivalences -/

/-- **Girard–Scedrov–Scott Exact Characterization (`BLL2 = FP`,
Girard, Scedrov, and Scott 1992):** a binary word function `F : SLLWord → SLLWord` is computable
by a generically resource-typed closed second-order Bounded Linear Logic (`BLL2`) proof term if and
only if it is computable in deterministic polynomial time by a physical `BinaryMachine`. -/
theorem girard_scedrov_scott_bll_iff_fp (F : SLLWord → SLLWord) :
    InBLLComputable F ↔ BMPolyTimeFn F :=
  ⟨bllComputable_implies_bmPolyTimeFn F, bmPolyTimeFn_implies_bllComputable F⟩

/-- Exact extensional equivalence between `BLL2`-computable and `SLL2`-computable word
functions. -/
theorem bll_iff_sll (F : SLLWord → SLLWord) :
    InBLLComputable F ↔ InSLLComputable F :=
  ⟨fun hF => (lafont_soft_linear_logic_iff_fp F).mpr (bllComputable_implies_bmPolyTimeFn F hF),
   inSLLComputable_implies_inBLLComputable F⟩

/-- **Exact Substructural Equivalence Chain (`BLL2 = SLL2 = FP`):** second-order Bounded Linear
Logic (`BLL2`) and second-order Soft Linear Logic (`SLL2`) compute the exact same binary word
functions as deterministic polynomial-time `BinaryMachine` transducers (`BMPolyTimeFn`). -/
theorem bll_equiv_sll_equiv_fp (F : SLLWord → SLLWord) :
    (InBLLComputable F ↔ InSLLComputable F) ∧ (InSLLComputable F ↔ BMPolyTimeFn F) :=
  ⟨bll_iff_sll F, lafont_soft_linear_logic_iff_fp F⟩

/-- Every `BLL2`-computable word function is `ELL2`-computable (`FP ⊆ ELEMENTARY`), chained
through physical `BinaryMachine` transducers (`InBLLComputable → BMPolyTimeFn → BMElementaryFn →
ELLComputable`). -/
theorem bllComputable_implies_ellComputable (F : SLLWord → SLLWord)
    (hF : InBLLComputable F) : PNP.ElementaryLinearLogic.ELLComputable F :=
  (PNP.ElementaryLinearLogic.ellComputable_iff_bmElementaryFn F).mpr
    (PNP.ElementaryLinearLogic.bmPolyTimeFn_implies_bmElementaryFn
      (bllComputable_implies_bmPolyTimeFn F hF))

/-! ## Section 2: Three-Discipline Substructural Exponential Atlas -/

/-- **Three-Discipline Substructural Exponential Atlas (`BLL2` vs `SLL2` vs `ELL2`):**
Unifies the three substructural mechanisms by which Linear Logic restricts exponential storage `!A`
on physical `BinaryMachine`s:

1. **Girard–Scedrov–Scott Bounded Linear Logic (`BLL2 = FP`):**
   - Exact computational equivalence `InBLLComputable F ↔ BMPolyTimeFn F`.
   - Safe resource-indexed dereliction (`!_p A ⊸ A`), contraction (`!_{p+q} A ⊸ !_p A ⊗ !_q A`),
     and digging (`!_{p*q} A ⊸ !_p !_q A`) with `degree (p * q) = degree p + degree q`.
   - Explicit polynomial strong normalization, weighted subject reduction, confluence, and unique
     normal forms.
2. **Lafont Soft Linear Logic (`SLL2 = FP`):**
   - Exact equivalence `InSLLComputable F ↔ BMPolyTimeFn F` via rank-`r` multiplexing without
     digging or general contraction.
   - Universal polynomial strong normalization in `|w|` and exponential `2 ^ n` blowup once digging
     is added back.
3. **Girard / Danos–Joinet Elementary Linear Logic (`ELL2 = ELEMENTARY`, with `BLL2 ⊆ ELL2`):**
   - Exact equivalence `ELLComputable f ↔ BMElementaryFn f` and embedding `InBLLComputable →
     ELLComputable` (`FP ⊆ ELEMENTARY`).
   - Box-depth-stratified `iterExp d (poly S)` cut-elimination and `Tower(n)` non-elementary
     separation once unindexed dereliction and digging return. -/
theorem substructural_exponential_disciplines_atlas :
    -- Discipline 1 (BLL2 = FP): explicit resource polynomials + safe dereliction/digging + confluence
    ((∀ F : SLLWord → SLLWord, InBLLComputable F ↔ BMPolyTimeFn F) ∧
      ((∀ (p : ResPoly) (A : BLLTy), ResPolyLe 1 p →
          HasBLLType [] (.lam (.letBang 1 (.var 0) (.var 0))) (.lolli (.bang p A) A) 2) ∧
        (∀ (p q : ResPoly) (A : BLLTy), ResPolyLe 1 p → ResPolyLe 1 q →
          HasBLLType [] (.lam (bllContr (.var 0)))
            (.lolli (.bang (p + q) A) (.tensor (.bang p A) (.bang q A))) 4) ∧
        (∀ (p q : ResPoly) (A : BLLTy), ResPolyLe 1 p → ResPolyLe 1 q →
          HasBLLType [] (.lam (bllDig (.var 0)))
            (.lolli (.bang (p * q) A) (.bang p (.bang q A))) (p + 2)) ∧
        (∀ p q : ResPoly, (p * q).degree = p.degree + q.degree) ∧
        (∀ {Γ : BLLCtx} {t t' : BLLTerm} {A : BLLTy} {w : ResPoly} {n : Nat},
          HasBLLType Γ t A w → BLLSteps t n t' →
          ∀ {ρ : Nat → Nat} {B : Nat}, 1 ≤ B → (∀ i, ρ i ≤ B) →
            n ≤ (3 * (w.coeffSum * B ^ w.degree) + 2) ^ 3 ∧
              termSize t' ≤ 3 * (w.coeffSum * B ^ w.degree) + 1)) ∧
      (∀ {Γ : BLLCtx} {t t' : BLLTerm} {A : BLLTy} {w : ResPoly},
        HasBLLType Γ t A w → BLLStep t t' → ∃ w', HasBLLType Γ t' A w' ∧ ResPolyLe w' w) ∧
      (∀ {Γ : BLLCtx} {t nf₁ nf₂ : BLLTerm} {A : BLLTy} {w : ResPoly},
        HasBLLType Γ t A w → BLLReducesTo t nf₁ → BLLNormal nf₁ →
        BLLReducesTo t nf₂ → BLLNormal nf₂ → nf₁ = nf₂)) ∧
    -- Discipline 2 (SLL2 = FP): multiplexing without digging + 2^n digging obstruction
    ((∀ F : SLLWord → SLLWord, InSLLComputable F ↔ BMPolyTimeFn F) ∧
      (∀ (P : SLLTerm) (m : Nat),
        ∃ C : Nat, ∀ (w : SLLWord) (t' : SLLTerm) (n : Nat),
          SLLSteps (.app P (promoteWordSLL m w)) n t' →
            n ≤ C * (w.length + 1) ^ (3 * Nat.max (boxDepth P) (m + 1))) ∧
      (∀ n : Nat,
        HasTypeDig [] (digExpTerm n) .one ∧
          digTermSize (digExpTerm n) = 13 * n + 7 ∧
          digBoxDepth (digExpTerm n) = 1 ∧
          digMaxRank (digExpTerm n) ≤ 2 ∧
          ∃ k : Nat, 2 ^ n ≤ k ∧ SLLDigSteps (digExpTerm n) k .unitVal)) ∧
    -- Discipline 3 (ELL2 = ELEMENTARY, FP <= ELEMENTARY): box-depth stratification vs Tower(n)
    ((∀ f : Word → Word,
        PNP.ElementaryLinearLogic.ELLComputable f ↔
          PNP.ElementaryLinearLogic.BMElementaryFn f) ∧
      (∀ f : SLLWord → SLLWord,
        InBLLComputable f → PNP.ElementaryLinearLogic.ELLComputable f) ∧
      (∀ d : Nat,
        (∀ {Δ : List PNP.ElementaryLinearLogic.ELLTy}
            {Γ : List (Option PNP.ElementaryLinearLogic.ELLTy)}
            {A : PNP.ElementaryLinearLogic.ELLTy} {t : PNP.ElementaryLinearLogic.ELLTerm},
          PNP.ElementaryLinearLogic.HasType Δ Γ t A →
          PNP.ElementaryLinearLogic.boxDepth t ≤ d →
          ∃ nf k,
            PNP.ElementaryLinearLogic.ELLSteps t nf ∧
            PNP.ElementaryLinearLogic.IsNormal nf ∧
            k ≤ PNP.ElementaryLinearLogic.iterExp d
              ((PNP.ElementaryLinearLogic.fullSize t + 4) ^ 3) ∧
            PNP.ElementaryLinearLogic.fullSize nf ≤
              PNP.ElementaryLinearLogic.iterExp d
                ((PNP.ElementaryLinearLogic.fullSize t + 4) ^ 3)) ∧
        (∃ N : Nat, ∀ n ≥ N,
          let t := PNP.ElementaryLinearLogic.LLTerm.app
            PNP.ElementaryLinearLogic.towerLL
            (PNP.ElementaryLinearLogic.churchNatLL n)
          let nf := PNP.ElementaryLinearLogic.churchNatLL
            (PNP.StatmanOrevkovNonelementarySpeedup.tower n)
          PNP.ElementaryLinearLogic.LLHasType [] [] t
            PNP.ElementaryLinearLogic.natLLTy ∧
          PNP.ElementaryLinearLogic.LLSteps t nf ∧
          PNP.ElementaryLinearLogic.IsLLNormal nf ∧
          PNP.ElementaryLinearLogic.iterExp d
            ((PNP.ElementaryLinearLogic.llSize t + 4) ^ 3) <
              PNP.ElementaryLinearLogic.llSize nf))) := by
  refine ⟨⟨girard_scedrov_scott_bll_iff_fp, bll_safe_dereliction_and_digging_poly_bound,
      fun ht hs => bllStep_preserves_typing hs ht,
      fun ht h₁ hn₁ h₂ hn₂ => bllStep_unique_nf ht h₁ hn₁ h₂ hn₂⟩,
    lafont_sll2_fp_synthesis,
    PNP.ElementaryLinearLogic.ell_bounded_arith_three_regimes_synthesis.2.1.1,
    bllComputable_implies_ellComputable,
    PNP.ElementaryLinearLogic.ell_bounded_arith_three_regimes_synthesis.2.2⟩

end PNP.BoundedLinearLogic
