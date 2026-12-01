/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.S12ToG1StarBussComplete

/-!
# `S¹₂ → G_1^*` Bit-Length Monotonicity, `BASIC` Dispatch, Polarity Equivalence, & Quantifier Rules

This module completes the `BussBasicAx` propositional compiler (via synchronized `bitLenMono`
monotonicity and unified `BussBasicAxData` dispatch), and establishes the core structural
infrastructure needed for the recursive `S¹₂ → G_1^*` sequent proof compiler:

1. **Synchronized `bitLenMono` & Unified `BussBasicAxData` Compiler**:
   - `g1StarB_buss_bitLenMono`: `t₁ ≤ t₂ → |t₁| ≤ |t₂|` in `G_1^*` with polynomial proof size.
   - `BussBasicAxData`, `bussBasicAx_to_nonempty_data` (choice-free), and `g1StarB_bussBasicAxData`:
     uniform polynomial-size `G_1^*` compilation of all 15 `BussBasicAx` constructors.
2. **Polarity Equivalence for Sharply Bounded (`Σ^b_0`) Formulas**:
   - Bidirectional `G_1^*` proof equivalence between `translateBussFormPol true` (`Σ^q_1`) and
     `translateBussFormPol false` (`Π^q_1`) for every `IsSigma0b φ = true`.
3. **Environment Congruence, Term Substitution (`eqSubst`), & Quantifier Rules**:
   - Congruence of `translateBussFormPol` under bitwise-equal environments, first-order single-variable
     substitution `φ.subst (substOne u)`, sharply bounded quantifiers `exSharpL/R`, `allSharpL/R`,
     and bounded existential quantifiers `exBL/R`.
-/

namespace PNP.S12ToG1Star

open PNP.QuantifiedFregeG
open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing

/-! ## Section 1: Synchronized `bitLenMono` & Unified `BussBasicAxData` Compiler -/

/-- Rewrite `GStarBounded r Γ Δ B` to `GStarBounded r Γ Δ (0 + B)`. -/
private def GStarBounded.toZeroAdd {r : Nat} {Γ Δ : List QForm} {B : Nat}
    (d : GStarBounded r Γ Δ B) : GStarBounded r Γ Δ (0 + B) :=
  d.mono (Nat.le_of_eq (Nat.zero_add B).symm)

/-- Rewrite `GStarBounded r Γ Δ (0 + B)` back to `GStarBounded r Γ Δ B`. -/
private def GStarBounded.ofZeroAdd {r : Nat} {Γ Δ : List QForm} {B : Nat}
    (d : GStarBounded r Γ Δ (0 + B)) : GStarBounded r Γ Δ B :=
  d.mono (Nat.le_of_eq (Nat.zero_add B))

/-- Cast the leading RHS formula of a `GStarBounded` derivation along an equality `R₁ = R₂`. -/
private def GStarBounded.castHeadR {r : Nat} {Γ Δ : List QForm} {R₁ R₂ : QForm} {B : Nat}
    (d : GStarBounded r Γ (R₁ :: Δ) B) (h : R₁ = R₂) : GStarBounded r Γ (R₂ :: Δ) B :=
  h ▸ d

/-- Modus ponens for unit-size atoms: from `A ∈ Γ` and `Γ ⊢ A → B, B :: Δ`, derive `Γ ⊢ B :: Δ`. -/
private def g0StarB_mp_atom {Γ Δ : List QForm} {P : Nat} (A B : QForm)
    (hAQF : IsQFree A = true) (hASz : qSize A = 1)
    (hBQF : IsQFree B = true) (hBSz : qSize B = 1) (hA : A ∈ Γ)
    (dImp : GStarBounded 0 Γ (.imp A B :: B :: Δ) (polyCost P Γ (B :: Δ))) :
    GStarBounded 0 Γ (B :: Δ) (polyCost (P + 1500) Γ Δ) :=
  have hImpQF : IsQFree (.imp A B) = true := by
    simp only [IsQFree, noQuant, lcQ, Bool.and_eq_true] at hAQF hBQF ⊢
    exact ⟨⟨hAQF.1, hBQF.1⟩, ⟨hAQF.2, hBQF.2⟩⟩
  have hImpSz : qSize (.imp A B) ≤ 3 := by simp only [qSize, hASz, hBSz]; decide
  let dR := g0StarBRuleR (k := 2) ![A, B]
    (fun r => by fin_cases r; exact hAQF; exact hBQF)
    [.var 0, .imp (.var 0) (.var 1)] (.var 1) (.imp A B :: Γ) Δ (by decide)
    (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact List.mem_cons_of_mem _ hA
      · exact List.mem_cons_self)
    1 (Nat.le_refl 1) (fun r => by fin_cases r; exact Nat.le_of_eq hASz; exact Nat.le_of_eq hBSz)
    (by decide) (by decide)
    ⟨(fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> decide), by decide⟩
  ((g0StarBCutPolyGen 3 hImpQF hImpSz dImp (dR.castHeadR rfl)).dropRPoly
    (Nat.le_of_eq hBSz)).mono (polyCost_mono (by omega) Γ Δ)

/-! ### Reusable `G_r^*` Structural Connective & Quantifier-Free Context Combinators -/

/-- Pure `polyCost` step lemma for any unary sequent rule whose premise increases total list length
by at most `1` and does not increase `seqSize`. -/
private theorem polyCost_unary_step {Γ₁ Δ₁ Γ₂ Δ₂ : List QForm} {P : Nat}
    (hLen : Γ₁.length + Δ₁.length ≤ Γ₂.length + Δ₂.length + 1)
    (hSz : seqSize Γ₁ Δ₁ ≤ seqSize Γ₂ Δ₂) :
    seqSize Γ₂ Δ₂ + polyCost P Γ₁ Δ₁ ≤ polyCost (P + 2) Γ₂ Δ₂ := by
  have hS : seqSize Γ₂ Δ₂ ≤ 1 * (Γ₂.length + Δ₂.length + (P + 2) + 20) ^ 2 *
      (seqSize Γ₂ Δ₂ + (P + 2) + 20) := by
    have h1 := seqSize_le_polyCost Γ₂ Δ₂
    have h2 := polyCost_ext (P₁ := 1) (P₂ := P + 2) (K := 0) (Q := 0) Γ₂ Δ₂ [] []
      (by simp) (by simp [qListSize]) (by omega) (by omega)
    simp only [List.nil_append] at h2
    exact Nat.le_trans h1 h2
  have hP : polyCost P Γ₁ Δ₁ ≤ P * (Γ₂.length + Δ₂.length + (P + 2) + 20) ^ 2 *
      (seqSize Γ₂ Δ₂ + (P + 2) + 20) := by
    dsimp only [polyCost]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left P (Nat.pow_le_pow_left (by omega) 2)) (by omega)
  have hSum : (1 + P) * (Γ₂.length + Δ₂.length + (P + 2) + 20) ^ 2 *
      (seqSize Γ₂ Δ₂ + (P + 2) + 20) ≤ polyCost (P + 2) Γ₂ Δ₂ :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  rw [Nat.add_mul, Nat.add_mul] at hSum
  exact Nat.le_trans (Nat.add_le_add hS hP) hSum

/-- Pure `polyCost` step lemma for any binary sequent rule whose premises do not increase length or
`seqSize`. -/
private theorem polyCost_binary_step {Γ₁ Δ₁ Γ₂ Δ₂ Γ Δ : List QForm} {P₁ P₂ : Nat}
    (hLen₁ : Γ₁.length + Δ₁.length ≤ Γ.length + Δ.length + 1)
    (hSz₁ : seqSize Γ₁ Δ₁ ≤ seqSize Γ Δ)
    (hLen₂ : Γ₂.length + Δ₂.length ≤ Γ.length + Δ.length + 1)
    (hSz₂ : seqSize Γ₂ Δ₂ ≤ seqSize Γ Δ) :
    seqSize Γ Δ + (polyCost P₁ Γ₁ Δ₁ + polyCost P₂ Γ₂ Δ₂) ≤ polyCost (P₁ + P₂ + 2) Γ Δ := by
  let P := P₁ + P₂ + 2
  have hS : seqSize Γ Δ ≤ 1 * (Γ.length + Δ.length + P + 20) ^ 2 * (seqSize Γ Δ + P + 20) := by
    have h1 := seqSize_le_polyCost Γ Δ
    have h2 := polyCost_ext (P₁ := 1) (P₂ := P) (K := 0) (Q := 0) Γ Δ [] []
      (by simp) (by simp [qListSize]) (by dsimp only [P]; omega) (by dsimp only [P]; omega)
    simp only [List.nil_append] at h2
    exact Nat.le_trans h1 h2
  have h1 : polyCost P₁ Γ₁ Δ₁ ≤ P₁ * (Γ.length + Δ.length + P + 20) ^ 2 * (seqSize Γ Δ + P + 20) := by
    dsimp only [polyCost]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left P₁ (Nat.pow_le_pow_left (by dsimp only [P]; omega) 2))
      (by dsimp only [P]; omega)
  have h2 : polyCost P₂ Γ₂ Δ₂ ≤ P₂ * (Γ.length + Δ.length + P + 20) ^ 2 * (seqSize Γ Δ + P + 20) := by
    dsimp only [polyCost]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left P₂ (Nat.pow_le_pow_left (by dsimp only [P]; omega) 2))
      (by dsimp only [P]; omega)
  have hSum : (1 + (P₁ + P₂)) * (Γ.length + Δ.length + P + 20) ^ 2 * (seqSize Γ Δ + P + 20) ≤
      polyCost P Γ Δ :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp only [P]; omega))
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul] at hSum
  exact Nat.le_trans (Nat.add_le_add hS (Nat.add_le_add h1 h2)) hSum

/-- Axiom rule in `polyCost 1` form for arbitrary `QForm`. -/
def gStarB_ax_poly {r : Nat} {Γ Δ : List QForm} (A : QForm) (hL : A ∈ Γ) (hR : A ∈ Δ) :
    GStarBounded r Γ Δ (polyCost 1 Γ Δ) :=
  ⟨.ax A hL hR, seqSize_le_polyCost Γ Δ⟩

/-- `⊥`-left rule in `polyCost 1` form. -/
def gStarB_botL_poly {r : Nat} {Γ Δ : List QForm} (h : QForm.bot ∈ Γ) :
    GStarBounded r Γ Δ (polyCost 1 Γ Δ) :=
  ⟨.botL h, seqSize_le_polyCost Γ Δ⟩

/-- `⊤`-right rule in `polyCost 1` form. -/
def gStarB_topR_poly {r : Nat} {Γ Δ : List QForm} (h : QForm.top ∈ Δ) :
    GStarBounded r Γ Δ (polyCost 1 Γ Δ) :=
  ⟨.topR h, seqSize_le_polyCost Γ Δ⟩

/-- Left weakening `.weakenL` in `polyCost (P + 2)` form. -/
def gStarB_weakenL_poly {r : Nat} {Γ Δ : List QForm} {P : Nat} (A : QForm)
    (d : GStarBounded r Γ Δ (polyCost P Γ Δ)) :
    GStarBounded r (A :: Γ) Δ (polyCost (P + 2) (A :: Γ) Δ) :=
  ⟨.weakenL A d.proof, by
    have hd := d.size_le
    dsimp only [gStarSize]
    exact Nat.le_trans (Nat.add_le_add_left hd _)
      (polyCost_unary_step (by simp only [List.length_cons]; omega)
        (by simp only [seqSize, qListSize]; omega))⟩

/-- Right weakening `.weakenR` in `polyCost (P + 2)` form. -/
def gStarB_weakenR_poly {r : Nat} {Γ Δ : List QForm} {P : Nat} (A : QForm)
    (d : GStarBounded r Γ Δ (polyCost P Γ Δ)) :
    GStarBounded r Γ (A :: Δ) (polyCost (P + 2) Γ (A :: Δ)) :=
  ⟨.weakenR A d.proof, by
    have hd := d.size_le
    dsimp only [gStarSize]
    exact Nat.le_trans (Nat.add_le_add_left hd _)
      (polyCost_unary_step (by simp only [List.length_cons]; omega)
        (by simp only [seqSize, qListSize]; omega))⟩

/-- Left negation `.negL` in `polyCost (P + 2)` form (independent of `qSize A`). -/
def gStarB_negL_poly {r : Nat} {Γ Δ : List QForm} {P : Nat} (A : QForm)
    (d : GStarBounded r Γ (A :: Δ) (polyCost P Γ (A :: Δ))) :
    GStarBounded r (.neg A :: Γ) Δ (polyCost (P + 2) (.neg A :: Γ) Δ) :=
  ⟨.negL A d.proof, by
    have hd := d.size_le
    dsimp only [gStarSize]
    exact Nat.le_trans (Nat.add_le_add_left hd _)
      (polyCost_unary_step (by simp only [List.length_cons]; omega)
        (by simp only [seqSize, qListSize, qSize]; omega))⟩

/-- Right negation `.negR` in `polyCost (P + 2)` form (independent of `qSize A`). -/
def gStarB_negR_poly {r : Nat} {Γ Δ : List QForm} {P : Nat} (A : QForm)
    (d : GStarBounded r (A :: Γ) Δ (polyCost P (A :: Γ) Δ)) :
    GStarBounded r Γ (.neg A :: Δ) (polyCost (P + 2) Γ (.neg A :: Δ)) :=
  ⟨.negR A d.proof, by
    have hd := d.size_le
    dsimp only [gStarSize]
    exact Nat.le_trans (Nat.add_le_add_left hd _)
      (polyCost_unary_step (by simp only [List.length_cons]; omega)
        (by simp only [seqSize, qListSize, qSize]; omega))⟩

/-- Left conjunction `.andL` in `polyCost (P + 2)` form (independent of `qSize`). -/
def gStarB_andL_poly2 {r : Nat} {Γ Δ : List QForm} {P : Nat} (A B : QForm)
    (d : GStarBounded r (A :: B :: Γ) Δ (polyCost P (A :: B :: Γ) Δ)) :
    GStarBounded r (.and A B :: Γ) Δ (polyCost (P + 2) (.and A B :: Γ) Δ) :=
  ⟨.andL A B d.proof, by
    have hd := d.size_le
    dsimp only [gStarSize]
    exact Nat.le_trans (Nat.add_le_add_left hd _)
      (polyCost_unary_step (by simp only [List.length_cons]; omega)
        (by simp only [seqSize, qListSize, qSize]; omega))⟩

/-- Swap the two leading formulas on the LHS in `polyCost (P + 2)` form. -/
def gStarB_exchangeL0 {r : Nat} {Γ Δ : List QForm} {P : Nat} (A B : QForm)
    (d : GStarBounded r (A :: B :: Γ) Δ (polyCost P (A :: B :: Γ) Δ)) :
    GStarBounded r (B :: A :: Γ) Δ (polyCost (P + 2) (B :: A :: Γ) Δ) :=
  ⟨.exchangeL (Γ₁ := []) A B d.proof, by
    have hd := d.size_le
    dsimp only [gStarSize]
    exact Nat.le_trans (Nat.add_le_add_left hd _)
      (polyCost_unary_step (by simp only [List.length_cons]; omega)
        (by simp only [seqSize, qListSize]; omega))⟩

/-- Right conjunction `.andR` in `polyCost (P₁ + P₂ + 2)` form (independent of `qSize`). -/
def gStarB_andR_poly {r : Nat} {Γ Δ : List QForm} {P₁ P₂ : Nat} (A B : QForm)
    (d₁ : GStarBounded r Γ (A :: Δ) (polyCost P₁ Γ (A :: Δ)))
    (d₂ : GStarBounded r Γ (B :: Δ) (polyCost P₂ Γ (B :: Δ))) :
    GStarBounded r Γ (.and A B :: Δ) (polyCost (P₁ + P₂ + 2) Γ (.and A B :: Δ)) :=
  ⟨.andR A B d₁.proof d₂.proof, by
    have h1 := d₁.size_le; have h2 := d₂.size_le
    dsimp only [gStarSize]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add h1 h2) _)
      (polyCost_binary_step (Γ₁ := Γ) (Δ₁ := A :: Δ) (Γ₂ := Γ) (Δ₂ := B :: Δ)
        (by simp only [List.length_cons]; omega)
        (by simp only [seqSize, qListSize, qSize]; omega)
        (by simp only [List.length_cons]; omega)
        (by simp only [seqSize, qListSize, qSize]; omega))⟩

/-- Left disjunction `.orL` in `polyCost (P₁ + P₂ + 2)` form (independent of `qSize`). -/
def gStarB_orL_poly {r : Nat} {Γ Δ : List QForm} {P₁ P₂ : Nat} (A B : QForm)
    (d₁ : GStarBounded r (A :: Γ) Δ (polyCost P₁ (A :: Γ) Δ))
    (d₂ : GStarBounded r (B :: Γ) Δ (polyCost P₂ (B :: Γ) Δ)) :
    GStarBounded r (.or A B :: Γ) Δ (polyCost (P₁ + P₂ + 2) (.or A B :: Γ) Δ) :=
  ⟨.orL A B d₁.proof d₂.proof, by
    have h1 := d₁.size_le; have h2 := d₂.size_le
    dsimp only [gStarSize]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add h1 h2) _)
      (polyCost_binary_step (Γ₁ := A :: Γ) (Δ₁ := Δ) (Γ₂ := B :: Γ) (Δ₂ := Δ)
        (by simp only [List.length_cons]; omega)
        (by simp only [seqSize, qListSize, qSize]; omega)
        (by simp only [List.length_cons]; omega)
        (by simp only [seqSize, qListSize, qSize]; omega))⟩

/-- Right disjunction `.orR` in `polyCost (P + 2)` form (independent of `qSize`). -/
def gStarB_orR_poly2 {r : Nat} {Γ Δ : List QForm} {P : Nat} (A B : QForm)
    (d : GStarBounded r Γ (A :: B :: Δ) (polyCost P Γ (A :: B :: Δ))) :
    GStarBounded r Γ (.or A B :: Δ) (polyCost (P + 2) Γ (.or A B :: Δ)) :=
  ⟨.orR A B d.proof, by
    have hd := d.size_le
    dsimp only [gStarSize]
    exact Nat.le_trans (Nat.add_le_add_left hd _)
      (polyCost_unary_step (by simp only [List.length_cons]; omega)
        (by simp only [seqSize, qListSize, qSize]; omega))⟩

/-- Left implication `.impL` in `polyCost (P₁ + P₂ + 2)` form (independent of `qSize`). -/
def gStarB_impL_poly {r : Nat} {Γ Δ : List QForm} {P₁ P₂ : Nat} (A B : QForm)
    (d₁ : GStarBounded r Γ (A :: Δ) (polyCost P₁ Γ (A :: Δ)))
    (d₂ : GStarBounded r (B :: Γ) Δ (polyCost P₂ (B :: Γ) Δ)) :
    GStarBounded r (.imp A B :: Γ) Δ (polyCost (P₁ + P₂ + 2) (.imp A B :: Γ) Δ) :=
  ⟨.impL A B d₁.proof d₂.proof, by
    have h1 := d₁.size_le; have h2 := d₂.size_le
    dsimp only [gStarSize]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add h1 h2) _)
      (polyCost_binary_step (Γ₁ := Γ) (Δ₁ := A :: Δ) (Γ₂ := B :: Γ) (Δ₂ := Δ)
        (by simp only [List.length_cons]; omega)
        (by simp only [seqSize, qListSize, qSize]; omega)
        (by simp only [List.length_cons]; omega)
        (by simp only [seqSize, qListSize, qSize]; omega))⟩

/-- Right implication `.impR` in `polyCost (P + 2)` form (independent of `qSize`). -/
def gStarB_impR_poly2 {r : Nat} {Γ Δ : List QForm} {P : Nat} (A B : QForm)
    (d : GStarBounded r (A :: Γ) (B :: Δ) (polyCost P (A :: Γ) (B :: Δ))) :
    GStarBounded r Γ (.imp A B :: Δ) (polyCost (P + 2) Γ (.imp A B :: Δ)) :=
  ⟨.impR A B d.proof, by
    have hd := d.size_le
    dsimp only [gStarSize]
    exact Nat.le_trans (Nat.add_le_add_left hd _)
      (polyCost_unary_step (by simp only [List.length_cons]; omega)
        (by simp only [seqSize, qListSize, qSize]; omega))⟩

/-- General `Σ^q_r` cut combinator in `polyCost` form. -/
def gStarB_cut_poly {r : Nat} {Γ Δ : List QForm} {P₁ P₂ : Nat} (A : QForm) (ASz : Nat)
    (hSig : IsSigmaQ r A = true) (hA : qSize A ≤ ASz)
    (d₁ : GStarBounded r Γ (A :: Δ) (polyCost P₁ Γ (A :: Δ)))
    (d₂ : GStarBounded r (A :: Γ) Δ (polyCost P₂ (A :: Γ) Δ)) :
    GStarBounded r Γ Δ (polyCost (P₁ + P₂ + ASz + 4) Γ Δ) :=
  (GStarBounded.cut A hSig d₁ d₂).mono (by
    let P := P₁ + P₂ + ASz + 4
    have hS : seqSize Γ Δ ≤ 1 * (Γ.length + Δ.length + P + 20) ^ 2 * (seqSize Γ Δ + P + 20) := by
      have h1 := seqSize_le_polyCost Γ Δ
      have h2 := polyCost_ext (P₁ := 1) (P₂ := P) (K := 0) (Q := 0) Γ Δ [] []
        (by simp) (by simp [qListSize]) (by dsimp only [P]; omega) (by dsimp only [P]; omega)
      simp only [List.nil_append] at h2; exact Nat.le_trans h1 h2
    have h1 : polyCost P₁ Γ (A :: Δ) ≤
        P₁ * (Γ.length + Δ.length + P + 20) ^ 2 * (seqSize Γ Δ + P + 20) := by
      simpa only [List.nil_append, List.cons_append] using
        polyCost_ext (P₁ := P₁) (P₂ := P) (K := 1) (Q := ASz) Γ Δ [] [A]
          (by simp) (by simp only [qListSize]; omega) (by dsimp only [P]; omega) (by dsimp only [P]; omega)
    have h2 : polyCost P₂ (A :: Γ) Δ ≤
        P₂ * (Γ.length + Δ.length + P + 20) ^ 2 * (seqSize Γ Δ + P + 20) := by
      simpa only [List.nil_append, List.cons_append] using
        polyCost_ext (P₁ := P₂) (P₂ := P) (K := 1) (Q := ASz) Γ Δ [A] []
          (by simp) (by simp only [qListSize]; omega) (by dsimp only [P]; omega) (by dsimp only [P]; omega)
    have hSum : (1 + P₁ + P₂) * (Γ.length + Δ.length + P + 20) ^ 2 * (seqSize Γ Δ + P + 20) ≤
        polyCost P Γ Δ :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp only [P]; omega))
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul] at hSum
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add hS h1) h2) hSum)

/-- Exact `qSize` formula for `qConj E`. -/
theorem qSize_qConj : ∀ E : List QForm, qSize (qConj E) = qListSize E + E.length + 1
  | [] => rfl
  | e :: rest => by
      simp only [qConj, qSize, qListSize, List.length_cons, qSize_qConj rest]; omega

/-- Quantifier-freeness of `qConj E`. -/
theorem isQFree_qConj : ∀ E : List QForm, (∀ e ∈ E, IsQFree e = true) → IsQFree (qConj E) = true
  | [], _ => rfl
  | e :: rest, h => by
      have h1 := h e List.mem_cons_self
      have h2 := isQFree_qConj rest (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [qConj, IsQFree, noQuant, lcQ, Bool.and_eq_true] at h1 h2 ⊢
      exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩

/-- Derive `qConj E` on the RHS whenever every element of `E` belongs to `Γ`. -/
def gStarB_qConj_intro_mem {r : Nat} {Γ Δ : List QForm} :
    ∀ (E : List QForm), (∀ e ∈ E, e ∈ Γ) →
      GStarBounded r Γ (qConj E :: Δ) (polyCost (4 * E.length + 2) Γ (qConj E :: Δ))
  | [], _ => (gStarB_topR_poly List.mem_cons_self).mono (polyCost_mono (by omega) _ _)
  | e :: rest, hIn =>
      let d1 := gStarB_ax_poly (r := r) (Γ := Γ) (Δ := e :: Δ) e (hIn e List.mem_cons_self) List.mem_cons_self
      let d2 := gStarB_qConj_intro_mem rest (fun x hx => hIn x (List.mem_cons_of_mem _ hx))
      (gStarB_andR_poly e (qConj rest) d1 d2).mono (polyCost_mono (by simp only [List.length_cons]; omega) _ _)

/-- Unpack `qConj E :: Γ` into `E ++ Γ` on the LHS of any `G_r^*` derivation. -/
def gStarB_qConj_elim_append {r : Nat} {Δ : List QForm} :
    ∀ (E Γ : List QForm) {P : Nat},
      GStarBounded r (E ++ Γ) Δ (polyCost P (E ++ Γ) Δ) →
      GStarBounded r (qConj E :: Γ) Δ (polyCost (P + 38 * E.length + 2) (qConj E :: Γ) Δ)
  | [], Γ, _, d => (gStarB_weakenL_poly .top d).mono (polyCost_mono (by simp) _ _)
  | e :: rest, Γ, P, d => by
      have hSubL : ∀ a ∈ e :: (rest ++ Γ), a ∈ rest ++ (e :: Γ) := fun a ha => by
        rcases List.mem_cons.mp ha with rfl | h'
        · exact List.mem_append_right _ List.mem_cons_self
        · rcases List.mem_append.mp h' with hr | hg
          · exact List.mem_append_left _ hr
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ hg)
      have hLen : (e :: (rest ++ Γ)).length + Δ.length ≤ (rest ++ (e :: Γ)).length + Δ.length + 0 := by
        simp only [List.length_cons, List.length_append]; omega
      have hSz : seqSize (e :: (rest ++ Γ)) Δ ≤ seqSize (rest ++ (e :: Γ)) Δ + 0 := by
        simp only [seqSize, qListSize, qListSize_append]; omega
      have dSwap0 := d.subsetPoly hSubL (fun _ h => h) hLen hSz
      have hSwapB : polyCost P (e :: (rest ++ Γ)) Δ + polyCost (32 + 0 + 0) (rest ++ (e :: Γ)) Δ ≤
          polyCost (P + 34) (rest ++ (e :: Γ)) Δ := by
        have hEqL : (e :: (rest ++ Γ)).length = (rest ++ (e :: Γ)).length := by
          simp only [List.length_cons, List.length_append]; omega
        have hEqS : seqSize (e :: (rest ++ Γ)) Δ = seqSize (rest ++ (e :: Γ)) Δ := by
          simp only [seqSize, qListSize, qListSize_append]; omega
        have h1 : polyCost P (e :: (rest ++ Γ)) Δ ≤
            P * ((rest ++ (e :: Γ)).length + Δ.length + (P + 34) + 20) ^ 2 *
              (seqSize (rest ++ (e :: Γ)) Δ + (P + 34) + 20) := by
          dsimp only [polyCost]; rw [hEqL, hEqS]
          exact Nat.mul_le_mul (Nat.mul_le_mul_left P (Nat.pow_le_pow_left (by omega) 2)) (by omega)
        have h2 : polyCost (32 + 0 + 0) (rest ++ (e :: Γ)) Δ ≤
            32 * ((rest ++ (e :: Γ)).length + Δ.length + (P + 34) + 20) ^ 2 *
              (seqSize (rest ++ (e :: Γ)) Δ + (P + 34) + 20) := by
          dsimp only [polyCost]
          exact Nat.mul_le_mul (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left (by omega) 2)) (by omega)
        have hSum : (P + 32) * ((rest ++ (e :: Γ)).length + Δ.length + (P + 34) + 20) ^ 2 *
            (seqSize (rest ++ (e :: Γ)) Δ + (P + 34) + 20) ≤ polyCost (P + 34) (rest ++ (e :: Γ)) Δ :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        rw [Nat.add_mul, Nat.add_mul] at hSum
        exact Nat.le_trans (Nat.add_le_add h1 h2) hSum
      let dIH := gStarB_qConj_elim_append rest (e :: Γ) (dSwap0.mono hSwapB)
      let dEx : GStarBounded r (e :: qConj rest :: Γ) Δ
          (polyCost (P + 34 + 38 * rest.length + 2 + 2) (e :: qConj rest :: Γ) Δ) :=
        ⟨.exchangeL (Γ₁ := []) (qConj rest) e dIH.proof, by
          have hd := dIH.size_le
          dsimp only [gStarSize]
          exact Nat.le_trans (Nat.add_le_add_left hd _)
            (polyCost_unary_step (by simp only [List.length_cons]; omega)
              (by simp only [seqSize, qListSize]; omega))⟩
      exact (gStarB_andL_poly2 e (qConj rest) dEx).mono
        (polyCost_mono (by simp only [List.length_cons]; omega) _ _)

/-- Lift a single `G_0^*` quantifier-free context-introduction step `E ++ Γ` to any rank-`1`
(`G_1^*`) continuation `dCont` in ONE invocation of `step` via `qConj E` + `gStarBCutQFreePoly`. -/
def g1StarB_lift_qfree_ctx {Γ E Δ : List QForm} {P₁ P₂ K Q : Nat}
    (hQF : ∀ e ∈ E, IsQFree e = true) (hK : E.length ≤ K) (hQ : qListSize E ≤ Q)
    (step : ∀ {Δ' : List QForm} (B : Nat),
      GStarBounded 0 (E ++ Γ) Δ' B → GStarBounded 0 Γ Δ' (B + polyCost P₁ Γ Δ'))
    (dCont : GStarBounded 1 (E ++ Γ) Δ (polyCost P₂ (E ++ Γ) Δ)) :
    GStarBounded 1 Γ Δ (polyCost (P₁ + P₂ + 46 * K + 3 * Q + 30) Γ Δ) := by
  have hConjQF : IsQFree (qConj E) = true := isQFree_qConj E hQF
  have hConjSz : qSize (qConj E) ≤ Q + K + 1 := by rw [qSize_qConj]; omega
  let dIntro0 := gStarB_qConj_intro_mem (r := 0) (Γ := E ++ Γ) (Δ := Δ) E
    (fun e he => List.mem_append_left _ he)
  let dIntro1 := step (polyCost (4 * E.length + 2) (E ++ Γ) (qConj E :: Δ)) dIntro0
  let dIntro2 : GStarBounded 0 Γ (qConj E :: Δ)
      (polyCost (P₁ + 5 * K + Q + 6) Γ (qConj E :: Δ)) :=
    dIntro1.mono (by
      let P := P₁ + 5 * K + Q + 6
      have h1 : polyCost (4 * E.length + 2) (E ++ Γ) (qConj E :: Δ) ≤
          (4 * E.length + 2) * (Γ.length + (qConj E :: Δ).length + P + 20) ^ 2 *
            (seqSize Γ (qConj E :: Δ) + P + 20) :=
        polyCost_ext (P₁ := 4 * E.length + 2) (P₂ := P) (K := K) (Q := Q) Γ (qConj E :: Δ) E []
          (by simp; omega) (by simp only [qListSize]; omega) (by dsimp only [P]; omega) (by dsimp only [P]; omega)
      have h2 : polyCost P₁ Γ (qConj E :: Δ) ≤
          P₁ * (Γ.length + (qConj E :: Δ).length + P + 20) ^ 2 *
            (seqSize Γ (qConj E :: Δ) + P + 20) := by
        simpa only [List.nil_append] using
          polyCost_ext (P₁ := P₁) (P₂ := P) (K := 0) (Q := 0) Γ (qConj E :: Δ) [] []
            (by simp) (by simp [qListSize]) (by dsimp only [P]; omega) (by dsimp only [P]; omega)
      have hSum : (4 * E.length + 2 + P₁) * (Γ.length + (qConj E :: Δ).length + P + 20) ^ 2 *
          (seqSize Γ (qConj E :: Δ) + P + 20) ≤ polyCost P Γ (qConj E :: Δ) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp only [P]; omega))
      rw [Nat.add_mul, Nat.add_mul] at hSum
      exact Nat.le_trans (Nat.add_le_add h1 h2) hSum)
  let dIntro := (dIntro2.monoRank (Nat.zero_le 1)).dropRPoly (Rsz := Q + K + 1) hConjSz
  let dElim := gStarB_qConj_elim_append E Γ dCont
  exact (gStarBCutQFreePoly (Q + K + 1) hConjQF hConjSz dIntro dElim).mono
    (polyCost_mono (by omega) Γ Δ)

/-- Every element of `accumList F n` has the form `F k` for some `k < n`. -/
theorem mem_accumList_inv {F : Nat → QForm} :
    ∀ {n : Nat} {e : QForm}, e ∈ accumList F n → ∃ k < n, e = F k
  | 0, _, h => nomatch h
  | k + 1, e, h => by
      rcases List.mem_cons.mp h with rfl | h'
      · exact ⟨k, Nat.lt_succ_self k, rfl⟩
      · rcases mem_accumList_inv h' with ⟨j, hj, rfl⟩
        exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩

/-- Lift a `G_0^*` `bvEqList u v`-introduction step directly to a rank-`1` (`G_1^*`) continuation. -/
def g1StarB_lift_bvEq {W₁ W₂ : Nat} {u : BitVecQ W₁} {v : BitVecQ W₂}
    (hu : BitVecAtom u) (hv : BitVecAtom v) {Γ Δ : List QForm} {P₁ P₂ : Nat}
    (step : ∀ {Δ' : List QForm} (B : Nat),
      GStarBounded 0 (bvEqList u v ++ Γ) Δ' B → GStarBounded 0 Γ Δ' (B + polyCost P₁ Γ Δ'))
    (dCont : GStarBounded 1 (bvEqList u v ++ Γ) Δ (polyCost P₂ (bvEqList u v ++ Γ) Δ)) :
    GStarBounded 1 Γ Δ
      (polyCost (P₁ + P₂ + 46 * Nat.max W₁ W₂ + 3 * (7 * Nat.max W₁ W₂) + 30) Γ Δ) :=
  g1StarB_lift_qfree_ctx
    (fun e he => by
      dsimp only [bvEqList, bvEqListN] at he
      rcases mem_accumList_inv he with ⟨k, _, rfl⟩
      exact isQFree_bvBitEq hu hv k)
    (by dsimp only [bvEqList, bvEqListN]; rw [accumList_length])
    (by
      dsimp only [bvEqList, bvEqListN]
      have hq := qListSize_accumList_le (bvBitEq u v) 7 (Nat.max W₁ W₂)
        (fun k _ => Nat.le_of_eq (qSize_bvBitEq hu hv k))
      rw [Nat.mul_comm]; exact hq)
    step dCont

/-- Case `d₂ = 0` of synchronized `bitLen` loop monotonicity: when `W₁ - d₁ = W₂` and
`chIn.wire N ∈ Γ`, every high bit `x₁[k]` (`W₂ ≤ k < W₁`) is forced to `.bot`, so `rLoop₁` equals
`base₁ = 0` and `chOut.wire N` follows in `G_0^*`. -/
private def g0StarB_bitLen_d2_zero_case {W₁ W₂ Wout₁ Ws0₁ Ws1₁ Wbd₁ Wout₂ N : Nat}
    {c₁ cTot₁ : QCircuit} {x₁ : Fin W₁ → Nat} {x₂ : Fin W₂ → Nat} {z₁ : Nat}
    {hx₁ : ∀ j, x₁ j < c₁.size} {hz₁ : z₁ < c₁.size}
    {step0Fn₁ : ∀ (c' : QCircuit) (curW : Fin W₁ → Nat) (prevW : Fin Wout₁ → Nat),
      c₁.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws0₁}
    {step1Fn₁ : ∀ (c' : QCircuit) (curW : Fin W₁ → Nat) (prevW : Fin Wout₁ → Nat),
      c₁.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws1₁}
    {boundFn₁ : ∀ (c' : QCircuit) (curW : Fin W₁ → Nat),
      c₁.LogicExtends c' → (∀ j, curW j < c'.size) → CWireVec c' Wbd₁}
    {hWbd₁ : Wbd₁ ≤ Wout₁} {base₁ : Fin Wout₁ → Nat} {hbase₁ : ∀ j, base₁ j < c₁.size}
    (hWout₁ : Wout₁ = W₁) (hBasePad₁ : base₁ = padWireVec Wout₁ Fin.elim0 z₁)
    (d₁ : Nat) (hd₁ : d₁ ≤ W₁) (hSync : W₁ - d₁ = W₂) (hN : Nat.max W₁ W₂ + 1 ≤ N)
    (hExt₁ : (compileLRNLoop c₁ x₁ z₁ hx₁ hz₁ step0Fn₁ step1Fn₁ boundFn₁ hWbd₁ base₁ hbase₁
      d₁ hd₁).circuit.Extends cTot₁)
    {b₁ b₂ : Nat} {vOut : BitVecQ Wout₂} (hvOut : BitVecAtom vOut) {Γ Δ : List QForm}
    (hDef₁ : ∀ φ ∈ circuitDefList cTot₁ b₁, φ ∈ Γ) (mZ₁ : qIff (.fvar (b₁ + z₁)) .bot ∈ Γ)
    (chIn : LeChain Γ (circuitBitVec b₁ x₁) (circuitBitVec b₂ x₂) N 14000)
    (hInTop : chIn.wire N ∈ Γ)
    (chOut : LeChain Γ
      (circuitBitVec b₁ (compileLRNLoop c₁ x₁ z₁ hx₁ hz₁ step0Fn₁ step1Fn₁ boundFn₁ hWbd₁ base₁ hbase₁
        d₁ hd₁).wires) vOut N 14000) :
    GStarBounded 0 Γ (chOut.wire N :: Δ)
      (polyCost (500000 * ((4 + W₁ + W₂ + N) * (4 + W₁ + W₂ + N))) Γ Δ) := by
  let u₁ := circuitBitVec b₁ x₁
  let u₂ := circuitBitVec b₂ x₂
  have hu₁ := bitVecAtom_circuitBitVec b₁ x₁
  have hu₂ := bitVecAtom_circuitBitVec b₂ x₂
  let Γ0 := qIff .bot .bot :: Γ
  have sub0 : ∀ a ∈ Γ, a ∈ Γ0 := fun _ h => List.mem_cons_of_mem _ h
  let pHi : Nat → QForm := fun j => qIff (bitAt u₁ (W₂ + j)) .bot
  let Γ1 := accumList pHi (W₁ - W₂) ++ Γ0
  have sub1 : ∀ a ∈ Γ0, a ∈ Γ1 := fun _ h => List.mem_append_right _ h
  have hHiMem : ∀ k (hk : k < W₁), W₂ ≤ k → qIff (.fvar (b₁ + x₁ ⟨k, hk⟩)) .bot ∈ Γ1 := by
    intro k hk hW₂k
    have hj : k - W₂ < W₁ - W₂ := by omega
    have hEq : pHi (k - W₂) = qIff (.fvar (b₁ + x₁ ⟨k, hk⟩)) .bot := by
      have hkAdd : W₂ + (k - W₂) = k := by omega
      dsimp only [pHi]; rw [hkAdd]; simp only [bitAt, hk, ↓reduceDIte, u₁, circuitBitVec]
    rw [← hEq]
    exact List.mem_append_left _ (mem_accumList_of_lt pHi hj)
  have hdK : d₁ ≤ W₁ - W₂ := by omega
  let dZero := ((g0StarB_bitLen_zero_chain hBasePad₁ W₂ d₁ hd₁ hdK hExt₁ hvOut
    (fun φ hφ => sub1 _ (sub0 _ (hDef₁ φ hφ))) (sub1 _ (sub0 _ mZ₁)) hHiMem
    (chOut.weaken (fun _ h => sub1 _ (sub0 _ h))) (Δ := Δ)).mono
    (polyCost_mono_consR _ _ Δ (chOut.wire N))).toZeroAdd
  have hPLen : (accumList pHi (W₁ - W₂)).length ≤ W₁ - W₂ := by rw [accumList_length]
  have hPSz : ∀ j < W₁ - W₂, qSize (pHi j) ≤ 7 := fun j _ => by
    dsimp only [pHi, qIff, u₁]; simp only [qSize, qSize_bitAt hu₁ (W₂ + j)]; decide
  have hPSzL : qListSize (accumList pHi (W₁ - W₂)) ≤ 7 * (W₁ - W₂) := by
    have hq := qListSize_accumList_le pHi 7 (W₁ - W₂) hPSz; rw [Nat.mul_comm]; exact hq
  have hPQF : ∀ j, IsQFree (pHi j) = true := fun j => isQFree_qIff (isQFree_bitAt hu₁ (W₂ + j)) rfl
  let dAccum := (g0StarB_seq_ctx hPLen hPSzL
    (fun B dB => g0StarBAccumCuts pHi hPQF ((N + 1) * (14000 + 2000) + 2 * 14000 + 5000) 7 B (W₁ - W₂) hPSz
      (fun j hj => by
        let Γj := accumList pHi j ++ Γ0
        have subJ : ∀ a ∈ Γ0, a ∈ Γj := fun _ h => List.mem_append_right _ h
        have hVZero : ∀ r, W₂ ≤ r → r < N → qIff (bitAt u₂ r) .bot ∈ Γj := fun r hr _ => by
          have hb : bitAt u₂ r = .bot := by
            have hnr : ¬(r < W₂) := by omega
            simp only [bitAt, hnr, ↓reduceDIte]
          rw [hb]; exact subJ _ List.mem_cons_self
        have hkN : W₂ + j < N := by
          have h1 : W₁ ≤ Nat.max W₁ W₂ := Nat.le_max_left W₁ W₂; omega
        exact g0StarB_le_tail_zero hu₁ hu₂ (chIn.weaken (fun _ h => subJ _ (sub0 _ h)))
          (subJ _ (sub0 _ hInTop)) W₂ hVZero (W₂ + j) (Nat.le_add_right W₂ j) hkN) dB)
    dZero).ofZeroAdd
  let dBot := g0StarB_bot_iff_bot1400 (Γ := Γ) (Δ := chOut.wire N :: Δ)
  let dOut := (g0StarBCutPolyGen 7 rfl (by dsimp only [qIff]; simp only [qSize]; decide)
    dBot dAccum).dropRPoly (Rsz := 1) (Nat.le_of_eq (chOut.wire_atom N (Nat.le_refl N)).2)
  refine dOut.mono (polyCost_mono ?_ Γ Δ)
  set S := 4 + W₁ + W₂ + N with hSDef
  set Q := S * S with hQDef
  have hQ16 : 16 ≤ Q := Nat.mul_le_mul (by omega : 4 ≤ S) (by omega : 4 ≤ S)
  have h1S : 4 + W₁ + Wout₁ + N ≤ 2 * S := by omega
  have hQ1 : (4 + W₁ + Wout₁ + N) * (4 + W₁ + Wout₁ + N) ≤ 4 * Q := by
    have hm := Nat.mul_le_mul h1S h1S
    have hRe : 2 * S * (2 * S) = 4 * Q := by
      rw [Nat.mul_assoc 2, Nat.mul_left_comm S 2, ← Nat.mul_assoc 2 2]
    rw [hRe] at hm; exact hm
  have hA1 : 50000 * ((4 + W₁ + Wout₁ + N) * (4 + W₁ + Wout₁ + N)) ≤ 200000 * Q := by
    have hm := Nat.mul_le_mul_left 50000 hQ1
    have hRe : 50000 * (4 * Q) = 200000 * Q := by rw [← Nat.mul_assoc]
    rw [hRe] at hm; exact hm
  have hR1 : (N + 1) * (14000 + 2000) = 16000 * (N + 1) := Nat.mul_comm (N + 1) 16000
  rw [hR1]
  have hStep : 16000 * (N + 1) + 2 * 14000 + 5000 + 7 + 2 ≤ 30000 * S := by omega
  have hA2 : (W₁ - W₂) * (16000 * (N + 1) + 2 * 14000 + 5000 + 7 + 2) ≤ 30000 * Q := by
    have hm := Nat.mul_le_mul (by omega : W₁ - W₂ ≤ S) hStep
    have hRe : S * (30000 * S) = 30000 * Q := by rw [Nat.mul_left_comm S 30000 S]
    rw [hRe] at hm; exact hm
  have h4N : 4 * (N + 1) ≤ Q := Nat.mul_le_mul (by omega : 4 ≤ S) (by omega : N + 1 ≤ S)
  have h4W : 4 * (W₁ - W₂) ≤ Q := Nat.mul_le_mul (by omega : 4 ≤ S) (by omega : W₁ - W₂ ≤ S)
  clear hSDef hQDef h1S hQ1 hStep hR1 dOut dBot dAccum dZero chIn chOut hInTop hDef₁ mZ₁ hExt₁
  clear hHiMem hPQF hPSz hPSzL hPLen
  omega

/-- Pure arithmetic bound for `g0StarB_bitLen_t1_branch`. -/
private theorem bitLen_t1_arith (W₁ W₂ Wout₁ N d₁ : Nat) (hWout₁ : Wout₁ = W₁) (hd₁ : d₁ ≤ W₁) :
    d₁ * (W₁ * 1500 + 1500 + 7 + 2) + (W₁ * 1500 + 1500) + 1 +
      50000 * ((4 + W₁ + Wout₁ + N) * (4 + W₁ + Wout₁ + N)) + d₁ + 7 * d₁ + 1 + 2 ≤
      500000 * ((4 + W₁ + W₂ + N) * (4 + W₁ + W₂ + N)) := by
  set S := 4 + W₁ + W₂ + N with hSDef
  set Q := S * S with hQDef
  have hQ16 : 16 ≤ Q := Nat.mul_le_mul (by omega : 4 ≤ S) (by omega : 4 ≤ S)
  have h1S : 4 + W₁ + Wout₁ + N ≤ 2 * S := by omega
  have hQ1 : (4 + W₁ + Wout₁ + N) * (4 + W₁ + Wout₁ + N) ≤ 4 * Q := by
    have hm := Nat.mul_le_mul h1S h1S
    have hRe : 2 * S * (2 * S) = 4 * Q := by
      rw [Nat.mul_assoc 2, Nat.mul_left_comm S 2, ← Nat.mul_assoc 2 2]
    rw [hRe] at hm; exact hm
  have hA1 : 50000 * ((4 + W₁ + Wout₁ + N) * (4 + W₁ + Wout₁ + N)) ≤ 200000 * Q := by
    have hm := Nat.mul_le_mul_left 50000 hQ1
    have hRe : 50000 * (4 * Q) = 200000 * Q := by rw [← Nat.mul_assoc]
    rw [hRe] at hm; exact hm
  have hR1 : W₁ * 1500 = 1500 * W₁ := Nat.mul_comm W₁ 1500
  rw [hR1]
  have hStep : 1500 * W₁ + 1500 + 7 + 2 ≤ 2000 * S := by omega
  have hA2 : d₁ * (1500 * W₁ + 1500 + 7 + 2) ≤ 2000 * Q := by
    have hm := Nat.mul_le_mul (by omega : d₁ ≤ S) hStep
    have hRe : S * (2000 * S) = 2000 * Q := by rw [Nat.mul_left_comm S 2000 S]
    rw [hRe] at hm; exact hm
  have h4W : 4 * W₁ ≤ Q := Nat.mul_le_mul (by omega : 4 ≤ S) (by omega : W₁ ≤ S)
  have h4D : 4 * d₁ ≤ Q := Nat.mul_le_mul (by omega : 4 ≤ S) (by omega : d₁ ≤ S)
  change d₁ * (1500 * W₁ + 1500 + 7 + 2) + (1500 * W₁ + 1500) + 1 +
      50000 * ((4 + W₁ + Wout₁ + N) * (4 + W₁ + Wout₁ + N)) + d₁ + 7 * d₁ + 1 + 2 ≤ 500000 * Q
  clear hSDef hQDef h1S hQ1 hStep hR1 hWout₁
  generalize 50000 * ((4 + W₁ + Wout₁ + N) * (4 + W₁ + Wout₁ + N)) = A1 at hA1 ⊢
  generalize d₁ * (1500 * W₁ + 1500 + 7 + 2) = A2 at hA2 ⊢
  omega

/-- Branch T1 in `G_0^*`: when `isZero(shiftRightWires (W₁ - d₁) x₁ z₁) ∈ Γ`, all bits
`x₁[k]` (`W₁ - d₁ ≤ k < W₁`) are `.bot`, so `rLoop₁` equals `base₁ = 0` and `chOut.wire N` follows. -/
private def g0StarB_bitLen_t1_branch {W₁ W₂ Wout₁ Ws0₁ Ws1₁ Wbd₁ Wout₂ N : Nat}
    {c₁ cZ₁ cTot₁ : QCircuit} {x₁ : Fin W₁ → Nat} {z₁ : Nat}
    {hx₁ : ∀ j, x₁ j < c₁.size} {hz₁ : z₁ < c₁.size}
    {step0Fn₁ : ∀ (c' : QCircuit) (curW : Fin W₁ → Nat) (prevW : Fin Wout₁ → Nat),
      c₁.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws0₁}
    {step1Fn₁ : ∀ (c' : QCircuit) (curW : Fin W₁ → Nat) (prevW : Fin Wout₁ → Nat),
      c₁.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws1₁}
    {boundFn₁ : ∀ (c' : QCircuit) (curW : Fin W₁ → Nat),
      c₁.LogicExtends c' → (∀ j, curW j < c'.size) → CWireVec c' Wbd₁}
    {hWbd₁ : Wbd₁ ≤ Wout₁} {base₁ : Fin Wout₁ → Nat} {hbase₁ : ∀ j, base₁ j < c₁.size}
    (hWout₁ : Wout₁ = W₁) (hBasePad₁ : base₁ = padWireVec Wout₁ Fin.elim0 z₁)
    (d₁ : Nat) (hd₁ : d₁ ≤ W₁)
    {hcur₁ : ∀ j, shiftRightWires (W₁ - d₁) x₁ z₁ j < cZ₁.size}
    (eZ₁ : (addIsZero cZ₁ (shiftRightWires (W₁ - d₁) x₁ z₁) hcur₁).circuit.Extends cTot₁)
    (hExt₁ : (compileLRNLoop c₁ x₁ z₁ hx₁ hz₁ step0Fn₁ step1Fn₁ boundFn₁ hWbd₁ base₁ hbase₁
      d₁ hd₁).circuit.Extends cTot₁)
    {b₁ : Nat} {vOut : BitVecQ Wout₂} (hvOut : BitVecAtom vOut) {Γ Δ : List QForm}
    (hDef₁ : ∀ φ ∈ circuitDefList cTot₁ b₁, φ ∈ Γ) (mZ₁ : qIff (.fvar (b₁ + z₁)) .bot ∈ Γ)
    (hPosZ₁ : .fvar (b₁ + (addIsZero cZ₁ (shiftRightWires (W₁ - d₁) x₁ z₁) hcur₁).wire) ∈ Γ)
    (chOut : LeChain Γ
      (circuitBitVec b₁ (compileLRNLoop c₁ x₁ z₁ hx₁ hz₁ step0Fn₁ step1Fn₁ boundFn₁ hWbd₁ base₁ hbase₁
        d₁ hd₁).wires) vOut N 14000) :
    GStarBounded 0 Γ (chOut.wire N :: Δ)
      (polyCost (500000 * ((4 + W₁ + W₂ + N) * (4 + W₁ + W₂ + N))) Γ Δ) := by
  let s₁ := W₁ - d₁
  let u₁ := circuitBitVec b₁ x₁
  have hu₁ := bitVecAtom_circuitBitVec b₁ x₁
  let pHi : Nat → QForm := fun j => qIff (bitAt u₁ (s₁ + j)) .bot
  let Γ1 := accumList pHi d₁ ++ Γ
  have sub1 : ∀ a ∈ Γ, a ∈ Γ1 := fun _ h => List.mem_append_right _ h
  have hHiMem : ∀ k (hk : k < W₁), s₁ ≤ k → qIff (.fvar (b₁ + x₁ ⟨k, hk⟩)) .bot ∈ Γ1 := by
    intro k hk hsk
    have hj : k - s₁ < d₁ := by dsimp only [s₁]; omega
    have hEq : pHi (k - s₁) = qIff (.fvar (b₁ + x₁ ⟨k, hk⟩)) .bot := by
      have hkAdd : s₁ + (k - s₁) = k := by omega
      dsimp only [pHi]; rw [hkAdd]; simp only [bitAt, hk, ↓reduceDIte, u₁, circuitBitVec]
    rw [← hEq]; exact List.mem_append_left _ (mem_accumList_of_lt pHi hj)
  have hdK : d₁ ≤ W₁ - s₁ := by dsimp only [s₁]; omega
  let dZero := ((g0StarB_bitLen_zero_chain hBasePad₁ s₁ d₁ hd₁ hdK hExt₁ hvOut
    (fun φ hφ => sub1 _ (hDef₁ φ hφ)) (sub1 _ mZ₁) hHiMem (chOut.weaken sub1) (Δ := Δ)).mono
    (polyCost_mono_consR _ _ Δ (chOut.wire N))).toZeroAdd
  have hPLen : (accumList pHi d₁).length ≤ d₁ := by rw [accumList_length]
  have hPSz : ∀ j < d₁, qSize (pHi j) ≤ 7 := fun j _ => by
    dsimp only [pHi, qIff, u₁]; simp only [qSize, qSize_bitAt hu₁ (s₁ + j)]; decide
  have hPSzL : qListSize (accumList pHi d₁) ≤ 7 * d₁ := by
    have hq := qListSize_accumList_le pHi 7 d₁ hPSz; rw [Nat.mul_comm]; exact hq
  have hPQF : ∀ j, IsQFree (pHi j) = true := fun j => isQFree_qIff (isQFree_bitAt hu₁ (s₁ + j)) rfl
  let dAll := (g0StarB_seq_ctx hPLen hPSzL
    (fun B dB => g0StarBAccumCuts pHi hPQF (W₁ * 1500 + 1500) 7 B d₁ hPSz
      (fun j hj => by
        let Γj := accumList pHi j ++ Γ
        have subJ : ∀ a ∈ Γ, a ∈ Γj := fun _ h => List.mem_append_right _ h
        have hjW : j < W₁ := by omega
        have hjs : j + s₁ < W₁ := by dsimp only [s₁]; omega
        have hsj : s₁ + j < W₁ := by omega
        have hEq : qIff (.fvar (b₁ + shiftRightWires s₁ x₁ z₁ ⟨j, hjW⟩)) .bot = pHi j := by
          dsimp only [pHi, shiftRightWires, u₁]
          simp only [hjs, hsj, bitAt, ↓reduceDIte, circuitBitVec]
          exact congrArg (fun p : Fin W₁ => qIff (.fvar (b₁ + x₁ p)) .bot) (Fin.ext (Nat.add_comm j s₁))
        exact (g0StarB_addIsZero_elim_bit (shiftRightWires s₁ x₁ z₁) hcur₁ eZ₁
          (b := b₁) (Γ := Γj) (Δ := chOut.wire N :: Δ)
          (fun φ hφ => subJ _ (hDef₁ φ hφ)) (subJ _ hPosZ₁) ⟨j, hjW⟩).castHeadR hEq) dB)
    dZero).ofZeroAdd.dropRPoly (Rsz := 1) (Nat.le_of_eq (chOut.wire_atom N (Nat.le_refl N)).2)
  refine dAll.mono (polyCost_mono (bitLen_t1_arith W₁ W₂ Wout₁ N d₁ hWout₁ hd₁) Γ Δ)

/-- Branch F1T2 contradiction in `G_0^*`: from `isZero(curW₂) ∈ Γ`, `¬isZero(curW₁) ∈ Γ`, and
`chCur.wire N ∈ Γ` (where `curW₁ ≤ curW₂`), derive `Γ ⊢ Δ`. -/
private def g0StarB_bitLen_f1t2_contra {W₁ W₂ N : Nat} {c₁ c₂ cTot₁ cTot₂ : QCircuit}
    {curW₁ : Fin W₁ → Nat} {curW₂ : Fin W₂ → Nat}
    {hcur₁ : ∀ j, curW₁ j < c₁.size} {hcur₂ : ∀ j, curW₂ j < c₂.size}
    (hN : Nat.max W₁ W₂ + 1 ≤ N)
    (eZ₁ : (addIsZero c₁ curW₁ hcur₁).circuit.Extends cTot₁)
    (eZ₂ : (addIsZero c₂ curW₂ hcur₂).circuit.Extends cTot₂)
    {b₁ b₂ : Nat} {Γ Δ : List QForm}
    (hDef₁ : ∀ φ ∈ circuitDefList cTot₁ b₁, φ ∈ Γ)
    (hDef₂ : ∀ φ ∈ circuitDefList cTot₂ b₂, φ ∈ Γ)
    (hNegZ1 : .neg (.fvar (b₁ + (addIsZero c₁ curW₁ hcur₁).wire)) ∈ Γ)
    (hPosZ2 : .fvar (b₂ + (addIsZero c₂ curW₂ hcur₂).wire) ∈ Γ)
    (chCur : LeChain Γ (circuitBitVec b₁ curW₁) (circuitBitVec b₂ curW₂) N 14000)
    (hCurTop : chCur.wire N ∈ Γ) :
    GStarBounded 0 Γ Δ (polyCost (500000 * ((4 + W₁ + W₂ + N) * (4 + W₁ + W₂ + N))) Γ Δ) := by
  let z1F := QForm.fvar (b₁ + (addIsZero c₁ curW₁ hcur₁).wire)
  let u₁ := circuitBitVec b₁ curW₁
  let u₂ := circuitBitVec b₂ curW₂
  have hu₁ := bitVecAtom_circuitBitVec b₁ curW₁
  have hu₂ := bitVecAtom_circuitBitVec b₂ curW₂
  let Γ0 := qIff .bot .bot :: Γ
  have sub0 : ∀ a ∈ Γ, a ∈ Γ0 := fun _ h => List.mem_cons_of_mem _ h
  let pZ2 : Nat → QForm := fun j => qIff (bitAt u₂ j) .bot
  let Γ1 := accumList pZ2 W₂ ++ Γ0
  have sub1 : ∀ a ∈ Γ0, a ∈ Γ1 := fun _ h => List.mem_append_right _ h
  let pZ1 : Nat → QForm := fun j => qIff (bitAt u₁ j) .bot
  let Γ2 := accumList pZ1 W₁ ++ Γ1
  have sub2 : ∀ a ∈ Γ1, a ∈ Γ2 := fun _ h => List.mem_append_right _ h
  have hCur1Zero : ∀ j : Fin W₁, qIff (.fvar (b₁ + curW₁ j)) .bot ∈ Γ2 := fun j => by
    have hEq : pZ1 j.val = qIff (.fvar (b₁ + curW₁ j)) .bot := by
      dsimp only [pZ1]; simp only [bitAt, j.isLt, ↓reduceDIte, u₁, circuitBitVec]
    rw [← hEq]; exact List.mem_append_left _ (mem_accumList_of_lt pZ1 j.isLt)
  let dIntro := g0StarB_addIsZero_intro curW₁ hcur₁ eZ₁ (b := b₁) (Γ := Γ2) (Δ := Δ)
    (fun φ hφ => sub2 _ (sub1 _ (sub0 _ (hDef₁ φ hφ)))) hCur1Zero
  let dBotContra := g0StarBRuleBot (k := 1) ![z1F] (fun r => by fin_cases r; rfl)
    [.var 0, .neg (.var 0)] (z1F :: Γ2) Δ (by decide)
    (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (sub2 _ (sub1 _ (sub0 _ hNegZ1))))
    1 (Nat.le_refl 1) (fun r => by fin_cases r; rfl) (by decide) (by decide)
    (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> decide)
  let dLeaf := (g0StarBCutPolyGen (Q := z1F) 1 rfl (Nat.le_refl 1) dIntro dBotContra).toZeroAdd
  have h1QF : ∀ j, IsQFree (pZ1 j) = true := fun j => isQFree_qIff (isQFree_bitAt hu₁ j) rfl
  have h1Sz : ∀ j < W₁, qSize (pZ1 j) ≤ 7 := fun j _ => by
    dsimp only [pZ1, qIff, u₁]; simp only [qSize, qSize_bitAt hu₁ j]; decide
  have h1Len : (accumList pZ1 W₁).length ≤ W₁ := by rw [accumList_length]
  have h1SzL : qListSize (accumList pZ1 W₁) ≤ 7 * W₁ := by
    have hq := qListSize_accumList_le pZ1 7 W₁ h1Sz; rw [Nat.mul_comm]; exact hq
  let dStep1 := g0StarB_seq_ctx h1Len h1SzL
    (fun B dB => g0StarBAccumCuts pZ1 h1QF ((N + 1) * (14000 + 2000) + 2 * 14000 + 5000) 7 B W₁ h1Sz
      (fun j hj => by
        let Γj := accumList pZ1 j ++ Γ1
        have subJ : ∀ a ∈ Γ1, a ∈ Γj := fun _ h => List.mem_append_right _ h
        have hVZero : ∀ r, 0 ≤ r → r < N → qIff (bitAt u₂ r) .bot ∈ Γj := fun r _ _ => by
          by_cases hr : r < W₂
          · exact subJ _ (List.mem_append_left _ (mem_accumList_of_lt pZ2 hr))
          · have hb : bitAt u₂ r = .bot := by simp only [bitAt, hr, ↓reduceDIte]
            rw [hb]; exact subJ _ (sub1 _ List.mem_cons_self)
        have hjN : j < N := by have h1 : W₁ ≤ Nat.max W₁ W₂ := Nat.le_max_left W₁ W₂; omega
        exact g0StarB_le_tail_zero hu₁ hu₂ (chCur.weaken (fun _ h => subJ _ (sub1 _ (sub0 _ h))))
          (subJ _ (sub1 _ (sub0 _ hCurTop))) 0 hVZero j (Nat.zero_le j) hjN) dB)
    dLeaf
  have h2QF : ∀ j, IsQFree (pZ2 j) = true := fun j => isQFree_qIff (isQFree_bitAt hu₂ j) rfl
  have h2Sz : ∀ j < W₂, qSize (pZ2 j) ≤ 7 := fun j _ => by
    dsimp only [pZ2, qIff, u₂]; simp only [qSize, qSize_bitAt hu₂ j]; decide
  have h2Len : (accumList pZ2 W₂).length ≤ W₂ := by rw [accumList_length]
  have h2SzL : qListSize (accumList pZ2 W₂) ≤ 7 * W₂ := by
    have hq := qListSize_accumList_le pZ2 7 W₂ h2Sz; rw [Nat.mul_comm]; exact hq
  let dStep2 := (g0StarB_seq_ctx h2Len h2SzL
    (fun B dB => g0StarBAccumCuts pZ2 h2QF (W₂ * 1500 + 1500) 7 B W₂ h2Sz
      (fun j hj => by
        let Γj := accumList pZ2 j ++ Γ0
        have subJ : ∀ a ∈ Γ0, a ∈ Γj := fun _ h => List.mem_append_right _ h
        have hEq : qIff (.fvar (b₂ + curW₂ ⟨j, hj⟩)) .bot = pZ2 j := by
          dsimp only [pZ2]; simp only [bitAt, hj, ↓reduceDIte, u₂, circuitBitVec]
        exact (g0StarB_addIsZero_elim_bit curW₂ hcur₂ eZ₂ (b := b₂) (Γ := Γj) (Δ := Δ)
          (fun φ hφ => subJ _ (sub0 _ (hDef₂ φ hφ))) (subJ _ (sub0 _ hPosZ2)) ⟨j, hj⟩).castHeadR hEq) dB)
    dStep1).ofZeroAdd
  let dBot := g0StarB_bot_iff_bot1400 (Γ := Γ) (Δ := Δ)
  let dOut := g0StarBCutPolyGen 7 rfl (by dsimp only [qIff]; simp only [qSize]; decide) dBot dStep2
  refine dOut.mono (polyCost_mono ?_ Γ Δ)
  set S := 4 + W₁ + W₂ + N with hSDef
  set Q := S * S with hQDef
  have hQ16 : 16 ≤ Q := Nat.mul_le_mul (by omega : 4 ≤ S) (by omega : 4 ≤ S)
  have hR1 : (N + 1) * (14000 + 2000) = 16000 * (N + 1) := Nat.mul_comm (N + 1) 16000
  have hR2 : W₁ * 1500 = 1500 * W₁ := Nat.mul_comm W₁ 1500
  have hR3 : W₂ * 1500 = 1500 * W₂ := Nat.mul_comm W₂ 1500
  rw [hR1, hR2, hR3]
  have hStep1 : 16000 * (N + 1) + 2 * 14000 + 5000 + 7 + 2 ≤ 30000 * S := by omega
  have hA1 : W₁ * (16000 * (N + 1) + 2 * 14000 + 5000 + 7 + 2) ≤ 30000 * Q := by
    have hm := Nat.mul_le_mul (by omega : W₁ ≤ S) hStep1
    have hRe : S * (30000 * S) = 30000 * Q := by rw [Nat.mul_left_comm S 30000 S]
    rw [hRe] at hm; exact hm
  have hStep2 : 1500 * W₂ + 1500 + 7 + 2 ≤ 2000 * S := by omega
  have hA2 : W₂ * (1500 * W₂ + 1500 + 7 + 2) ≤ 2000 * Q := by
    have hm := Nat.mul_le_mul (by omega : W₂ ≤ S) hStep2
    have hRe : S * (2000 * S) = 2000 * Q := by rw [Nat.mul_left_comm S 2000 S]
    rw [hRe] at hm; exact hm
  have h4N : 4 * (N + 1) ≤ Q := Nat.mul_le_mul (by omega : 4 ≤ S) (by omega : N + 1 ≤ S)
  have h4W1 : 4 * W₁ ≤ Q := Nat.mul_le_mul (by omega : 4 ≤ S) (by omega : W₁ ≤ S)
  have h4W2 : 4 * W₂ ≤ Q := Nat.mul_le_mul (by omega : 4 ≤ S) (by omega : W₂ ≤ S)
  clear hSDef hQDef hStep1 hStep2 hR1 hR2 hR3 dOut dBot dStep2 dStep1 dLeaf dBotContra dIntro
  clear chCur hCurTop hDef₁ hDef₂ hNegZ1 hPosZ2 eZ₁ eZ₂ hCur1Zero h1QF h1Sz h1Len h1SzL h2QF h2Sz h2Len h2SzL
  omega

/-- Branch F1F2 core in `G_0^*` (after `chRaw` is allocated): combines `hStep0/1` successor specs,
`g0StarB_bitLenStep_bvSuccBit`, `g0StarB_succ_mono`, `g0StarB_addBvIte_false_bvEq`, and
`g0StarB_addBvMin_mono` to derive `chOut.wire N`. -/
private def g0StarB_bitLen_f1f2_body
    {W₁ W₂ Wout₁ Ws0₁ Ws1₁ Wbd₁ Wout₂ Ws0₂ Ws1₂ Wbd₂ N : Nat}
    {cS1₁ cRaw₁ cMin₁ cTot₁ cS1₂ cRaw₂ cMin₂ cTot₂ : QCircuit}
    {prevW₁ : Fin Wout₁ → Nat} {prevW₂ : Fin Wout₂ → Nat}
    {curW₁ : Fin W₁ → Nat} {curW₂ : Fin W₂ → Nat}
    {s0₁ : Fin Ws0₁ → Nat} {s1₁ : Fin Ws1₁ → Nat} {bit0₁ : Nat}
    {hbit0₁ : bit0₁ < cS1₁.size} {hs1₁ : ∀ j, s1₁ j < cS1₁.size} {hs0₁ : ∀ j, s0₁ j < cS1₁.size}
    {s0₂ : Fin Ws0₂ → Nat} {s1₂ : Fin Ws1₂ → Nat} {bit0₂ : Nat}
    {hbit0₂ : bit0₂ < cS1₂.size} {hs1₂ : ∀ j, s1₂ j < cS1₂.size} {hs0₂ : ∀ j, s0₂ j < cS1₂.size}
    {bdW₁ : Fin Wbd₁ → Nat} {bdW₂ : Fin Wbd₂ → Nat}
    {hrawM₁ : ∀ j, (addBvIte cS1₁ (Nat.max Ws0₁ Ws1₁) bit0₁ s1₁ s0₁ hbit0₁ hs1₁ hs0₁).wires j < cRaw₁.size}
    {hbdM₁ : ∀ j, bdW₁ j < cRaw₁.size}
    {hrawM₂ : ∀ j, (addBvIte cS1₂ (Nat.max Ws0₂ Ws1₂) bit0₂ s1₂ s0₂ hbit0₂ hs1₂ hs0₂).wires j < cRaw₂.size}
    {hbdM₂ : ∀ j, bdW₂ j < cRaw₂.size}
    {zW₁ : Nat} {base₁ : Fin Wout₁ → Nat}
    {hzW₁ : zW₁ < cMin₁.size} {hbaseM₁ : ∀ j, base₁ j < cMin₁.size}
    {hminM₁ : ∀ j, (addBvMin cRaw₁ Wout₁
      (addBvIte cS1₁ (Nat.max Ws0₁ Ws1₁) bit0₁ s1₁ s0₁ hbit0₁ hs1₁ hs0₁).wires bdW₁ hrawM₁ hbdM₁).wires j < cMin₁.size}
    {zW₂ : Nat} {base₂ : Fin Wout₂ → Nat}
    {hzW₂ : zW₂ < cMin₂.size} {hbaseM₂ : ∀ j, base₂ j < cMin₂.size}
    {hminM₂ : ∀ j, (addBvMin cRaw₂ Wout₂
      (addBvIte cS1₂ (Nat.max Ws0₂ Ws1₂) bit0₂ s1₂ s0₂ hbit0₂ hs1₂ hs0₂).wires bdW₂ hrawM₂ hbdM₂).wires j < cMin₂.size}
    (hWout₁ : Wout₁ = W₁) (hWbd₁ : Wbd₁ = W₁) (hWs0₁ : Ws0₁ = W₁ + 1) (hWs1₁ : Ws1₁ = W₁ + 1)
    (hWout₂ : Wout₂ = W₂) (hWbd₂ : Wbd₂ = W₂) (hWs0₂ : Ws0₂ = W₂ + 1) (hWs1₂ : Ws1₂ = W₂ + 1)
    (hWbdLe₁ : Wbd₁ ≤ Wout₁) (hWbdLe₂ : Wbd₂ ≤ Wout₂)
    (hN : Nat.max W₁ W₂ + 1 ≤ N)
    (hBdEq₁ : ∀ j : Fin Wbd₁, bdW₁ j = curW₁ ⟨j.val, by rw [← hWbd₁]; exact j.isLt⟩)
    (hBdEq₂ : ∀ j : Fin Wbd₂, bdW₂ j = curW₂ ⟨j.val, by rw [← hWbd₂]; exact j.isLt⟩)
    (eRaw₁ : (addBvIte cS1₁ (Nat.max Ws0₁ Ws1₁) bit0₁ s1₁ s0₁ hbit0₁ hs1₁ hs0₁).circuit.Extends cTot₁)
    (eMin₁ : (addBvMin cRaw₁ Wout₁
      (addBvIte cS1₁ (Nat.max Ws0₁ Ws1₁) bit0₁ s1₁ s0₁ hbit0₁ hs1₁ hs0₁).wires bdW₁ hrawM₁ hbdM₁).circuit.Extends cTot₁)
    (eNext₁ : (addBvIte cMin₁ Wout₁ zW₁ base₁
      (addBvMin cRaw₁ Wout₁
        (addBvIte cS1₁ (Nat.max Ws0₁ Ws1₁) bit0₁ s1₁ s0₁ hbit0₁ hs1₁ hs0₁).wires bdW₁ hrawM₁ hbdM₁).wires
      hzW₁ hbaseM₁ hminM₁).circuit.Extends cTot₁)
    (eRaw₂ : (addBvIte cS1₂ (Nat.max Ws0₂ Ws1₂) bit0₂ s1₂ s0₂ hbit0₂ hs1₂ hs0₂).circuit.Extends cTot₂)
    (eMin₂ : (addBvMin cRaw₂ Wout₂
      (addBvIte cS1₂ (Nat.max Ws0₂ Ws1₂) bit0₂ s1₂ s0₂ hbit0₂ hs1₂ hs0₂).wires bdW₂ hrawM₂ hbdM₂).circuit.Extends cTot₂)
    (eNext₂ : (addBvIte cMin₂ Wout₂ zW₂ base₂
      (addBvMin cRaw₂ Wout₂
        (addBvIte cS1₂ (Nat.max Ws0₂ Ws1₂) bit0₂ s1₂ s0₂ hbit0₂ hs1₂ hs0₂).wires bdW₂ hrawM₂ hbdM₂).wires
      hzW₂ hbaseM₂ hminM₂).circuit.Extends cTot₂)
    {b₁ b₂ : Nat} {Γ Δ : List QForm}
    (hDef₁ : ∀ φ ∈ circuitDefList cTot₁ b₁, φ ∈ Γ)
    (hDef₂ : ∀ φ ∈ circuitDefList cTot₂ b₂, φ ∈ Γ)
    (hNegZ₁ : .neg (.fvar (b₁ + zW₁)) ∈ Γ) (hNegZ₂ : .neg (.fvar (b₂ + zW₂)) ∈ Γ)
    (chPrev : LeChain Γ (circuitBitVec b₁ prevW₁) (circuitBitVec b₂ prevW₂) N 14000)
    (hPrevTop : chPrev.wire N ∈ Γ)
    (chCur : LeChain Γ (circuitBitVec b₁ curW₁) (circuitBitVec b₂ curW₂) N 14000)
    (hCurTop : chCur.wire N ∈ Γ)
    (chRaw : LeChain Γ
      (circuitBitVec b₁ (addBvIte cS1₁ (Nat.max Ws0₁ Ws1₁) bit0₁ s1₁ s0₁ hbit0₁ hs1₁ hs0₁).wires)
      (circuitBitVec b₂ (addBvIte cS1₂ (Nat.max Ws0₂ Ws1₂) bit0₂ s1₂ s0₂ hbit0₂ hs1₂ hs0₂).wires) N 14000)
    (chOut : LeChain Γ
      (circuitBitVec b₁ (addBvIte cMin₁ Wout₁ zW₁ base₁
        (addBvMin cRaw₁ Wout₁
          (addBvIte cS1₁ (Nat.max Ws0₁ Ws1₁) bit0₁ s1₁ s0₁ hbit0₁ hs1₁ hs0₁).wires bdW₁ hrawM₁ hbdM₁).wires
        hzW₁ hbaseM₁ hminM₁).wires)
      (circuitBitVec b₂ (addBvIte cMin₂ Wout₂ zW₂ base₂
        (addBvMin cRaw₂ Wout₂
          (addBvIte cS1₂ (Nat.max Ws0₂ Ws1₂) bit0₂ s1₂ s0₂ hbit0₂ hs1₂ hs0₂).wires bdW₂ hrawM₂ hbdM₂).wires
        hzW₂ hbaseM₂ hminM₂).wires) N 14000)
    (hStep0₁ : ∀ {Γ' Δ' : List QForm} (BCont : Nat), (∀ φ ∈ circuitDefList cTot₁ b₁, φ ∈ Γ') →
      GStarBounded 0 (accumList (bvSuccBit (circuitBitVec b₁ prevW₁) (circuitBitVec b₁ s0₁)) (Wout₁ + 2) ++ Γ')
        Δ' BCont →
      GStarBounded 0 Γ' Δ'
        (BCont + polyCost ((Wout₁ + 1) * (45000 * ((4 + Wout₁) * (4 + Wout₁) * (4 + Wout₁)))) Γ' Δ'))
    (hStep1₁ : ∀ {Γ' Δ' : List QForm} (BCont : Nat), (∀ φ ∈ circuitDefList cTot₁ b₁, φ ∈ Γ') →
      GStarBounded 0 (accumList (bvSuccBit (circuitBitVec b₁ prevW₁) (circuitBitVec b₁ s1₁)) (Wout₁ + 2) ++ Γ')
        Δ' BCont →
      GStarBounded 0 Γ' Δ'
        (BCont + polyCost ((Wout₁ + 1) * (45000 * ((4 + Wout₁) * (4 + Wout₁) * (4 + Wout₁)))) Γ' Δ'))
    (hStep0₂ : ∀ {Γ' Δ' : List QForm} (BCont : Nat), (∀ φ ∈ circuitDefList cTot₂ b₂, φ ∈ Γ') →
      GStarBounded 0 (accumList (bvSuccBit (circuitBitVec b₂ prevW₂) (circuitBitVec b₂ s0₂)) (Wout₂ + 2) ++ Γ')
        Δ' BCont →
      GStarBounded 0 Γ' Δ'
        (BCont + polyCost ((Wout₂ + 1) * (45000 * ((4 + Wout₂) * (4 + Wout₂) * (4 + Wout₂)))) Γ' Δ'))
    (hStep1₂ : ∀ {Γ' Δ' : List QForm} (BCont : Nat), (∀ φ ∈ circuitDefList cTot₂ b₂, φ ∈ Γ') →
      GStarBounded 0 (accumList (bvSuccBit (circuitBitVec b₂ prevW₂) (circuitBitVec b₂ s1₂)) (Wout₂ + 2) ++ Γ')
        Δ' BCont →
      GStarBounded 0 Γ' Δ'
        (BCont + polyCost ((Wout₂ + 1) * (45000 * ((4 + Wout₂) * (4 + Wout₂) * (4 + Wout₂)))) Γ' Δ')) :
    GStarBounded 0 Γ (chOut.wire N :: Δ)
      (polyCost (20000000 * ((4 + W₁ + W₂ + N) * (4 + W₁ + W₂ + N) *
        (4 + W₁ + W₂ + N) * (4 + W₁ + W₂ + N))) Γ Δ) := by
  let S := 4 + W₁ + W₂ + N
  let S2 := S * S
  let S4 := S * S * S * S
  let rRaw₁ := addBvIte cS1₁ (Nat.max Ws0₁ Ws1₁) bit0₁ s1₁ s0₁ hbit0₁ hs1₁ hs0₁
  let rRaw₂ := addBvIte cS1₂ (Nat.max Ws0₂ Ws1₂) bit0₂ s1₂ s0₂ hbit0₂ hs1₂ hs0₂
  let rMin₁ := addBvMin cRaw₁ Wout₁ rRaw₁.wires bdW₁ hrawM₁ hbdM₁
  let rMin₂ := addBvMin cRaw₂ Wout₂ rRaw₂.wires bdW₂ hrawM₂ hbdM₂
  let rNext₁ := addBvIte cMin₁ Wout₁ zW₁ base₁ rMin₁.wires hzW₁ hbaseM₁ hminM₁
  let rNext₂ := addBvIte cMin₂ Wout₂ zW₂ base₂ rMin₂.wires hzW₂ hbaseM₂ hminM₂
  let E0₁ := accumList (bvSuccBit (circuitBitVec b₁ prevW₁) (circuitBitVec b₁ s0₁)) (Wout₁ + 2)
  let E1₁ := accumList (bvSuccBit (circuitBitVec b₁ prevW₁) (circuitBitVec b₁ s1₁)) (Wout₁ + 2)
  let ER₁ := accumList (bvSuccBit (circuitBitVec b₁ prevW₁) (circuitBitVec b₁ rRaw₁.wires)) N
  let E0₂ := accumList (bvSuccBit (circuitBitVec b₂ prevW₂) (circuitBitVec b₂ s0₂)) (Wout₂ + 2)
  let E1₂ := accumList (bvSuccBit (circuitBitVec b₂ prevW₂) (circuitBitVec b₂ s1₂)) (Wout₂ + 2)
  let ER₂ := accumList (bvSuccBit (circuitBitVec b₂ prevW₂) (circuitBitVec b₂ rRaw₂.wires)) N
  let Γ1 := E0₁ ++ Γ
  let Γ2 := E1₁ ++ Γ1
  let Γ3 := ER₁ ++ Γ2
  let Γ4 := E0₂ ++ Γ3
  let Γ5 := E1₂ ++ Γ4
  let Γ6 := ER₂ ++ Γ5
  let Γ7 := chRaw.wire N :: Γ6
  let Γ8 := bvEqList (circuitBitVec b₁ rMin₁.wires) (circuitBitVec b₁ rNext₁.wires) ++ Γ7
  let Γ9 := bvEqList (circuitBitVec b₂ rMin₂.wires) (circuitBitVec b₂ rNext₂.wires) ++ Γ8
  have s01 : ∀ a ∈ Γ, a ∈ Γ1 := fun _ h => List.mem_append_right _ h
  have s12 : ∀ a ∈ Γ1, a ∈ Γ2 := fun _ h => List.mem_append_right _ h
  have s23 : ∀ a ∈ Γ2, a ∈ Γ3 := fun _ h => List.mem_append_right _ h
  have s34 : ∀ a ∈ Γ3, a ∈ Γ4 := fun _ h => List.mem_append_right _ h
  have s45 : ∀ a ∈ Γ4, a ∈ Γ5 := fun _ h => List.mem_append_right _ h
  have s56 : ∀ a ∈ Γ5, a ∈ Γ6 := fun _ h => List.mem_append_right _ h
  have s67 : ∀ a ∈ Γ6, a ∈ Γ7 := fun _ h => List.mem_cons_of_mem _ h
  have s78 : ∀ a ∈ Γ7, a ∈ Γ8 := fun _ h => List.mem_append_right _ h
  have s89 : ∀ a ∈ Γ8, a ∈ Γ9 := fun _ h => List.mem_append_right _ h
  have s06 : ∀ a ∈ Γ, a ∈ Γ6 := fun _ h => s56 _ (s45 _ (s34 _ (s23 _ (s12 _ (s01 _ h)))))
  have s09 : ∀ a ∈ Γ, a ∈ Γ9 := fun _ h => s89 _ (s78 _ (s67 _ (s06 _ h)))
  have hBdBit₁ : ∀ k, bitAt (circuitBitVec b₁ curW₁) k = bitAt (circuitBitVec b₁ bdW₁) k := fun k => by
    by_cases hk : k < W₁
    · have hkb : k < Wbd₁ := by omega
      simp only [bitAt, hk, hkb, ↓reduceDIte, circuitBitVec, hBdEq₁ ⟨k, hkb⟩]
    · have hkb : ¬(k < Wbd₁) := by omega
      simp only [bitAt, hk, hkb, ↓reduceDIte]
  have hBdBit₂ : ∀ k, bitAt (circuitBitVec b₂ curW₂) k = bitAt (circuitBitVec b₂ bdW₂) k := fun k => by
    by_cases hk : k < W₂
    · have hkb : k < Wbd₂ := by omega
      simp only [bitAt, hk, hkb, ↓reduceDIte, circuitBitVec, hBdEq₂ ⟨k, hkb⟩]
    · have hkb : ¬(k < Wbd₂) := by omega
      simp only [bitAt, hk, hkb, ↓reduceDIte]
  let chBd := (chCur.weaken s09).castBitAt hBdBit₁ hBdBit₂
  let chMin := (chOut.weaken s09).transferBvEq
    (bitVecAtom_circuitBitVec b₁ rNext₁.wires) (bitVecAtom_circuitBitVec b₂ rNext₂.wires)
    (bitVecAtom_circuitBitVec b₁ rMin₁.wires) (bitVecAtom_circuitBitVec b₂ rMin₂.wires)
    (fun k hk => s89 _ (List.mem_append_left _ (mem_accumList_of_lt _ hk)))
    (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))
  have hNa : Nat.max (Nat.max Ws0₁ Ws1₁) Wbd₁ ≤ N := by
    rw [hWs0₁, hWs1₁, hWbd₁]; simp only [Nat.max_self]
    have h1 : W₁ ≤ Nat.max W₁ W₂ := Nat.le_max_left W₁ W₂
    exact Nat.max_le.mpr ⟨by omega, by omega⟩
  have hNb : Nat.max (Nat.max Ws0₂ Ws1₂) Wbd₂ ≤ N := by
    rw [hWs0₂, hWs1₂, hWbd₂]; simp only [Nat.max_self]
    have h2 : W₂ ≤ Nat.max W₁ W₂ := Nat.le_max_right W₁ W₂
    exact Nat.max_le.mpr ⟨by omega, by omega⟩
  let dMin := ((g0StarB_addBvMin_mono hWbdLe₁ hWbdLe₂ hNa hNb eMin₁ eMin₂
    (fun φ hφ => s09 _ (hDef₁ φ hφ)) (fun φ hφ => s09 _ (hDef₂ φ hφ))
    (chRaw.weaken s09) chBd chMin
    (s89 _ (s78 _ List.mem_cons_self)) (s09 _ hCurTop) (Δ := Δ)).mono
    (polyCost_mono_consR _ _ Δ (chOut.wire N))).toZeroAdd
  let dIte2 := g0StarB_seq_bvEq (bitVecAtom_circuitBitVec b₂ rMin₂.wires) (bitVecAtom_circuitBitVec b₂ rNext₂.wires)
    (fun B dB => g0StarB_addBvIte_false_bvEq (Nat.le_refl Wout₂) eNext₂ B
      (fun φ hφ => s78 _ (s67 _ (s06 _ (hDef₂ φ hφ)))) (s78 _ (s67 _ (s06 _ hNegZ₂))) dB) dMin
  let dIte1 := (g0StarB_seq_bvEq (bitVecAtom_circuitBitVec b₁ rMin₁.wires) (bitVecAtom_circuitBitVec b₁ rNext₁.wires)
    (fun B dB => g0StarB_addBvIte_false_bvEq (Nat.le_refl Wout₁) eNext₁ B
      (fun φ hφ => s67 _ (s06 _ (hDef₁ φ hφ))) (s67 _ (s06 _ hNegZ₁)) dB) dIte2).ofZeroAdd
  have hW₂LtN : Wout₂ < N := by
    have h2 : W₂ ≤ Nat.max W₁ W₂ := Nat.le_max_right W₁ W₂; omega
  let dSuccImp := g0StarB_succ_mono
    (bitVecAtom_circuitBitVec b₁ prevW₁) (bitVecAtom_circuitBitVec b₂ prevW₂)
    (bitVecAtom_circuitBitVec b₁ rRaw₁.wires) (bitVecAtom_circuitBitVec b₂ rRaw₂.wires)
    (chPrev.weaken s06) (chRaw.weaken s06) hW₂LtN
    (fun k hk => s56 _ (s45 _ (s34 _ (List.mem_append_left _ (mem_accumList_of_lt _ hk)))))
    (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))
    (Δ := chRaw.wire N :: chOut.wire N :: Δ)
  let dRawOk := g0StarB_mp_atom (chPrev.wire N) (chRaw.wire N)
    (chPrev.wire_atom N (Nat.le_refl N)).1 (chPrev.wire_atom N (Nat.le_refl N)).2
    (chRaw.wire_atom N (Nat.le_refl N)).1 (chRaw.wire_atom N (Nat.le_refl N)).2
    (s06 _ hPrevTop) dSuccImp
  let dCutRaw0 := g0StarBCutPolyGen 1 (chRaw.wire_atom N (Nat.le_refl N)).1
    (Nat.le_of_eq (chRaw.wire_atom N (Nat.le_refl N)).2) dRawOk dIte1
  let dCutRaw : GStarBounded 0 Γ6 (chOut.wire N :: Δ) (0 + polyCost (15000000 * S2) Γ6 (chOut.wire N :: Δ)) :=
    (dCutRaw0.mono (polyCost_mono (by
      rw [hWout₁, hWout₂, hWs0₁, hWs1₁, hWbd₁, hWs0₂, hWs1₂, hWbd₂]
      simp only [Nat.max_self]
      have hS4 : 4 ≤ S := by dsimp only [S]; omega
      have hS2_16 : 16 ≤ S2 := Nat.mul_le_mul hS4 hS4
      have h4S : 4 * S ≤ S2 := Nat.mul_le_mul hS4 (Nat.le_refl S)
      have hSucc : (N + 1) * (14000 + 14000 + 13000 * N + 50000) ≤ 100000 * S2 := by
        have hm := Nat.mul_le_mul (by dsimp only [S]; omega : N + 1 ≤ S)
          (by dsimp only [S]; omega : 14000 + 14000 + 13000 * N + 50000 ≤ 100000 * S)
        have hRe : S * (100000 * S) = 100000 * S2 := by rw [Nat.mul_left_comm S 100000 S]
        rw [hRe] at hm; exact hm
      have hMinW : W₁ + (W₁ + 1) + W₁ + W₂ + (W₂ + 1) + W₂ + N + 4 ≤ 3 * S := by dsimp only [S]; omega
      have hMinSq : (W₁ + (W₁ + 1) + W₁ + W₂ + (W₂ + 1) + W₂ + N + 4) *
          (W₁ + (W₁ + 1) + W₁ + W₂ + (W₂ + 1) + W₂ + N + 4) ≤ 9 * S2 := by
        have hm := Nat.mul_le_mul hMinW hMinW
        have hRe : 3 * S * (3 * S) = 9 * S2 := by
          rw [Nat.mul_assoc 3, Nat.mul_left_comm S 3, ← Nat.mul_assoc 3 3]
        rw [hRe] at hm; exact hm
      have hMinB : (W₁ + (W₁ + 1) + W₁ + W₂ + (W₂ + 1) + W₂ + N + 4) *
          (W₁ + (W₁ + 1) + W₁ + W₂ + (W₂ + 1) + W₂ + N + 4) *
          (4 * 14000 + 4 * 14000 + 4 * (14000 + 5000) + 1200000) ≤ 13000000 * S2 := by
        have hC : 4 * 14000 + 4 * 14000 + 4 * (14000 + 5000) + 1200000 = 1388000 := by decide
        rw [hC]
        have hm := Nat.mul_le_mul_right 1388000 hMinSq
        have hRe : 9 * S2 * 1388000 = 12492000 * S2 := by
          rw [Nat.mul_comm (9 * S2) 1388000, ← Nat.mul_assoc 1388000 9]
        rw [hRe] at hm
        exact Nat.le_trans hm (Nat.mul_le_mul_right S2 (by decide))
      have hIte1 : (W₁ + 1) * 10500 = 10500 * (W₁ + 1) := Nat.mul_comm (W₁ + 1) 10500
      have hIte2 : (W₂ + 1) * 10500 = 10500 * (W₂ + 1) := Nat.mul_comm (W₂ + 1) 10500
      rw [hIte1, hIte2]
      dsimp only [S] at h4S
      omega) Γ6 (chOut.wire N :: Δ))).toZeroAdd
  have hLenSz : ∀ {Wa Wb : Nat} (u : BitVecQ Wa) (v : BitVecQ Wb),
      BitVecAtom u → BitVecAtom v → ∀ K,
      (accumList (bvSuccBit u v) K).length ≤ K ∧
      qListSize (accumList (bvSuccBit u v) K) ≤ K * (8 * K + 25) := fun u v hu hv K =>
    ⟨by rw [accumList_length], qListSize_accumList_le (bvSuccBit u v) (8 * K + 25) K
      (fun k hk => Nat.le_trans (qSize_bvSuccBit_le hu hv k) (by omega))⟩
  have pER₂ := hLenSz _ _ (bitVecAtom_circuitBitVec b₂ prevW₂) (bitVecAtom_circuitBitVec b₂ rRaw₂.wires) N
  have pE1₂ := hLenSz _ _ (bitVecAtom_circuitBitVec b₂ prevW₂) (bitVecAtom_circuitBitVec b₂ s1₂) (Wout₂ + 2)
  have pE0₂ := hLenSz _ _ (bitVecAtom_circuitBitVec b₂ prevW₂) (bitVecAtom_circuitBitVec b₂ s0₂) (Wout₂ + 2)
  have pER₁ := hLenSz _ _ (bitVecAtom_circuitBitVec b₁ prevW₁) (bitVecAtom_circuitBitVec b₁ rRaw₁.wires) N
  have pE1₁ := hLenSz _ _ (bitVecAtom_circuitBitVec b₁ prevW₁) (bitVecAtom_circuitBitVec b₁ s1₁) (Wout₁ + 2)
  have pE0₁ := hLenSz _ _ (bitVecAtom_circuitBitVec b₁ prevW₁) (bitVecAtom_circuitBitVec b₁ s0₁) (Wout₁ + 2)
  let dRaw₂ := g0StarB_seq_ctx pER₂.1 pER₂.2
    (fun B dB => g0StarB_bitLenStep_bvSuccBit (by omega) (by omega) eRaw₂ B
      (fun φ hφ => s45 _ (s34 _ (s23 _ (s12 _ (s01 _ (hDef₂ φ hφ))))))
      (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))
      (fun k hk => s45 _ (List.mem_append_left _ (mem_accumList_of_lt _ hk))) dB) dCutRaw
  let dS1₂ := g0StarB_seq_ctx pE1₂.1 pE1₂.2
    (fun B dB => hStep1₂ B (fun φ hφ => s34 _ (s23 _ (s12 _ (s01 _ (hDef₂ φ hφ))))) dB) dRaw₂
  let dS0₂ := g0StarB_seq_ctx pE0₂.1 pE0₂.2
    (fun B dB => hStep0₂ B (fun φ hφ => s23 _ (s12 _ (s01 _ (hDef₂ φ hφ)))) dB) dS1₂
  let dRaw₁ := g0StarB_seq_ctx pER₁.1 pER₁.2
    (fun B dB => g0StarB_bitLenStep_bvSuccBit (by omega) (by omega) eRaw₁ B
      (fun φ hφ => s12 _ (s01 _ (hDef₁ φ hφ)))
      (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))
      (fun k hk => s12 _ (List.mem_append_left _ (mem_accumList_of_lt _ hk))) dB) dS0₂
  let dS1₁ := g0StarB_seq_ctx pE1₁.1 pE1₁.2
    (fun B dB => hStep1₁ B (fun φ hφ => s01 _ (hDef₁ φ hφ)) dB) dRaw₁
  let dAll := (g0StarB_seq_ctx pE0₁.1 pE0₁.2
    (fun B dB => hStep0₁ B hDef₁ dB) dS1₁).ofZeroAdd.dropRPoly
    (Rsz := 1) (Nat.le_of_eq (chOut.wire_atom N (Nat.le_refl N)).2)
  refine dAll.mono (polyCost_mono ?_ Γ Δ)
  rw [hWout₁, hWout₂]
  have hS4 : 4 ≤ S := by dsimp only [S]; omega
  have hS2_16 : 16 ≤ S2 := Nat.mul_le_mul hS4 hS4
  have hS2S4 : 16 * S2 ≤ S4 := by
    have hm := Nat.mul_le_mul hS2_16 (Nat.le_refl S2)
    have hRe : S2 * S2 = S4 := by dsimp only [S4, S2]; rw [← Nat.mul_assoc]
    rw [hRe] at hm; exact hm
  have h4S : 4 * S ≤ S2 := Nat.mul_le_mul hS4 (Nat.le_refl S)
  have h4W1 : (4 + W₁) * (4 + W₁) * (4 + W₁) ≤ S * S * S :=
    Nat.mul_le_mul (Nat.mul_le_mul (by dsimp only [S]; omega) (by dsimp only [S]; omega)) (by dsimp only [S]; omega)
  have h4W2 : (4 + W₂) * (4 + W₂) * (4 + W₂) ≤ S * S * S :=
    Nat.mul_le_mul (Nat.mul_le_mul (by dsimp only [S]; omega) (by dsimp only [S]; omega)) (by dsimp only [S]; omega)
  have hSt1 : (W₁ + 1) * (45000 * ((4 + W₁) * (4 + W₁) * (4 + W₁))) ≤ 45000 * S4 := by
    have hm := Nat.mul_le_mul (by dsimp only [S]; omega : W₁ + 1 ≤ S) (Nat.mul_le_mul_left 45000 h4W1)
    have hRe : S * (45000 * (S * S * S)) = 45000 * S4 := by
      dsimp only [S4]; rw [Nat.mul_left_comm S 45000, Nat.mul_comm S (S * S * S)]
    rw [hRe] at hm; exact hm
  have hSt2 : (W₂ + 1) * (45000 * ((4 + W₂) * (4 + W₂) * (4 + W₂))) ≤ 45000 * S4 := by
    have hm := Nat.mul_le_mul (by dsimp only [S]; omega : W₂ + 1 ≤ S) (Nat.mul_le_mul_left 45000 h4W2)
    have hRe : S * (45000 * (S * S * S)) = 45000 * S4 := by
      dsimp only [S4]; rw [Nat.mul_left_comm S 45000, Nat.mul_comm S (S * S * S)]
    rw [hRe] at hm; exact hm
  have hR1 : 25000 * ((4 + W₁ + N) * (4 + W₁ + N)) ≤ 25000 * S2 :=
    Nat.mul_le_mul_left 25000 (Nat.mul_le_mul (by dsimp only [S]; omega) (by dsimp only [S]; omega))
  have hR2 : 25000 * ((4 + W₂ + N) * (4 + W₂ + N)) ≤ 25000 * S2 :=
    Nat.mul_le_mul_left 25000 (Nat.mul_le_mul (by dsimp only [S]; omega) (by dsimp only [S]; omega))
  have hCtxN : N * (8 * N + 25) ≤ 40 * S2 := by
    have hm := Nat.mul_le_mul (by dsimp only [S]; omega : N ≤ S) (by dsimp only [S]; omega : 8 * N + 25 ≤ 40 * S)
    have hRe : S * (40 * S) = 40 * S2 := by rw [Nat.mul_left_comm S 40 S]
    rw [hRe] at hm; exact hm
  have hCtx1 : (W₁ + 2) * (8 * (W₁ + 2) + 25) ≤ 40 * S2 := by
    have hm := Nat.mul_le_mul (by dsimp only [S]; omega : W₁ + 2 ≤ S)
      (by dsimp only [S]; omega : 8 * (W₁ + 2) + 25 ≤ 40 * S)
    have hRe : S * (40 * S) = 40 * S2 := by rw [Nat.mul_left_comm S 40 S]
    rw [hRe] at hm; exact hm
  have hCtx2 : (W₂ + 2) * (8 * (W₂ + 2) + 25) ≤ 40 * S2 := by
    have hm := Nat.mul_le_mul (by dsimp only [S]; omega : W₂ + 2 ≤ S)
      (by dsimp only [S]; omega : 8 * (W₂ + 2) + 25 ≤ 40 * S)
    have hRe : S * (40 * S) = 40 * S2 := by rw [Nat.mul_left_comm S 40 S]
    rw [hRe] at hm; exact hm
  dsimp only [S, S2, S4] at hS2_16 hS2S4 h4S hSt1 hSt2 hR1 hR2 hCtxN hCtx1 hCtx2 ⊢
  omega

/-- Synchronized `G_1^*` monotonicity of two abstract `bitLenFunc`-shaped `compileLRNLoop`
executions running `d₁ ≤ W₁` and `d₂ ≤ W₂` iterations with `W₁ - d₁ = W₂ - d₂`. -/
private def g1StarB_bitLenLoop_sync_mono
    {W₁ W₂ Wout₁ Ws0₁ Ws1₁ Wbd₁ Wout₂ Ws0₂ Ws1₂ Wbd₂ N : Nat}
    {c₁ c₂ cTot₁ cTot₂ : QCircuit}
    {x₁ : Fin W₁ → Nat} {x₂ : Fin W₂ → Nat} {z₁ z₂ : Nat}
    {hx₁ : ∀ j, x₁ j < c₁.size} {hx₂ : ∀ j, x₂ j < c₂.size}
    {hz₁ : z₁ < c₁.size} {hz₂ : z₂ < c₂.size}
    {step0Fn₁ : ∀ (c' : QCircuit) (curW : Fin W₁ → Nat) (prevW : Fin Wout₁ → Nat),
      c₁.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws0₁}
    {step1Fn₁ : ∀ (c' : QCircuit) (curW : Fin W₁ → Nat) (prevW : Fin Wout₁ → Nat),
      c₁.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws1₁}
    {boundFn₁ : ∀ (c' : QCircuit) (curW : Fin W₁ → Nat),
      c₁.LogicExtends c' → (∀ j, curW j < c'.size) → CWireVec c' Wbd₁}
    {hWbd₁ : Wbd₁ ≤ Wout₁} {base₁ : Fin Wout₁ → Nat} {hbase₁ : ∀ j, base₁ j < c₁.size}
    {step0Fn₂ : ∀ (c' : QCircuit) (curW : Fin W₂ → Nat) (prevW : Fin Wout₂ → Nat),
      c₂.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws0₂}
    {step1Fn₂ : ∀ (c' : QCircuit) (curW : Fin W₂ → Nat) (prevW : Fin Wout₂ → Nat),
      c₂.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws1₂}
    {boundFn₂ : ∀ (c' : QCircuit) (curW : Fin W₂ → Nat),
      c₂.LogicExtends c' → (∀ j, curW j < c'.size) → CWireVec c' Wbd₂}
    {hWbd₂ : Wbd₂ ≤ Wout₂} {base₂ : Fin Wout₂ → Nat} {hbase₂ : ∀ j, base₂ j < c₂.size}
    (hWout₁ : Wout₁ = W₁) (hWbdEq₁ : Wbd₁ = W₁) (hWs0₁ : Ws0₁ = W₁ + 1) (hWs1₁ : Ws1₁ = W₁ + 1)
    (hWout₂ : Wout₂ = W₂) (hWbdEq₂ : Wbd₂ = W₂) (hWs0₂ : Ws0₂ = W₂ + 1) (hWs1₂ : Ws1₂ = W₂ + 1)
    (hBasePad₁ : base₁ = padWireVec Wout₁ Fin.elim0 z₁)
    (hBdEq₁ : ∀ c' curW he hc (j : Fin Wbd₁),
      (boundFn₁ c' curW he hc).wires j = curW ⟨j.val, by rw [← hWbdEq₁]; exact j.isLt⟩)
    (hBdEq₂ : ∀ c' curW he hc (j : Fin Wbd₂),
      (boundFn₂ c' curW he hc).wires j = curW ⟨j.val, by rw [← hWbdEq₂]; exact j.isLt⟩)
    {b₁ b₂ : Nat}
    (hStep0₁ : ∀ c' curW prevW he hcur hprev,
      (step0Fn₁ c' curW prevW he hcur hprev).circuit.Extends cTot₁ →
      ∀ {Γ' Δ' : List QForm} (BCont : Nat), (∀ φ ∈ circuitDefList cTot₁ b₁, φ ∈ Γ') →
      GStarBounded 0 (accumList (bvSuccBit (circuitBitVec b₁ prevW)
        (circuitBitVec b₁ (step0Fn₁ c' curW prevW he hcur hprev).wires)) (Wout₁ + 2) ++ Γ') Δ' BCont →
      GStarBounded 0 Γ' Δ'
        (BCont + polyCost ((Wout₁ + 1) * (45000 * ((4 + Wout₁) * (4 + Wout₁) * (4 + Wout₁)))) Γ' Δ'))
    (hStep1₁ : ∀ c' curW prevW he hcur hprev,
      (step1Fn₁ c' curW prevW he hcur hprev).circuit.Extends cTot₁ →
      ∀ {Γ' Δ' : List QForm} (BCont : Nat), (∀ φ ∈ circuitDefList cTot₁ b₁, φ ∈ Γ') →
      GStarBounded 0 (accumList (bvSuccBit (circuitBitVec b₁ prevW)
        (circuitBitVec b₁ (step1Fn₁ c' curW prevW he hcur hprev).wires)) (Wout₁ + 2) ++ Γ') Δ' BCont →
      GStarBounded 0 Γ' Δ'
        (BCont + polyCost ((Wout₁ + 1) * (45000 * ((4 + Wout₁) * (4 + Wout₁) * (4 + Wout₁)))) Γ' Δ'))
    (hStep0₂ : ∀ c' curW prevW he hcur hprev,
      (step0Fn₂ c' curW prevW he hcur hprev).circuit.Extends cTot₂ →
      ∀ {Γ' Δ' : List QForm} (BCont : Nat), (∀ φ ∈ circuitDefList cTot₂ b₂, φ ∈ Γ') →
      GStarBounded 0 (accumList (bvSuccBit (circuitBitVec b₂ prevW)
        (circuitBitVec b₂ (step0Fn₂ c' curW prevW he hcur hprev).wires)) (Wout₂ + 2) ++ Γ') Δ' BCont →
      GStarBounded 0 Γ' Δ'
        (BCont + polyCost ((Wout₂ + 1) * (45000 * ((4 + Wout₂) * (4 + Wout₂) * (4 + Wout₂)))) Γ' Δ'))
    (hStep1₂ : ∀ c' curW prevW he hcur hprev,
      (step1Fn₂ c' curW prevW he hcur hprev).circuit.Extends cTot₂ →
      ∀ {Γ' Δ' : List QForm} (BCont : Nat), (∀ φ ∈ circuitDefList cTot₂ b₂, φ ∈ Γ') →
      GStarBounded 0 (accumList (bvSuccBit (circuitBitVec b₂ prevW)
        (circuitBitVec b₂ (step1Fn₂ c' curW prevW he hcur hprev).wires)) (Wout₂ + 2) ++ Γ') Δ' BCont →
      GStarBounded 0 Γ' Δ'
        (BCont + polyCost ((Wout₂ + 1) * (45000 * ((4 + Wout₂) * (4 + Wout₂) * (4 + Wout₂)))) Γ' Δ'))
    (hN : Nat.max W₁ W₂ + 1 ≤ N) :
    ∀ (d₁ d₂ : Nat) (hd₁ : d₁ ≤ W₁) (hd₂ : d₂ ≤ W₂), W₁ - d₁ = W₂ - d₂ →
      (compileLRNLoop c₁ x₁ z₁ hx₁ hz₁ step0Fn₁ step1Fn₁ boundFn₁ hWbd₁ base₁ hbase₁
        d₁ hd₁).circuit.Extends cTot₁ →
      (compileLRNLoop c₂ x₂ z₂ hx₂ hz₂ step0Fn₂ step1Fn₂ boundFn₂ hWbd₂ base₂ hbase₂
        d₂ hd₂).circuit.Extends cTot₂ →
      ∀ {Γ Δ : List QForm},
        (∀ φ ∈ circuitDefList cTot₁ b₁, φ ∈ Γ) → (∀ φ ∈ circuitDefList cTot₂ b₂, φ ∈ Γ) →
        qIff (.fvar (b₁ + z₁)) .bot ∈ Γ → qIff (.fvar (b₂ + z₂)) .bot ∈ Γ →
        (chIn : LeChain Γ (circuitBitVec b₁ x₁) (circuitBitVec b₂ x₂) N 14000) →
        chIn.wire N ∈ Γ →
        (chOut : LeChain Γ
          (circuitBitVec b₁ (compileLRNLoop c₁ x₁ z₁ hx₁ hz₁ step0Fn₁ step1Fn₁ boundFn₁ hWbd₁ base₁ hbase₁
            d₁ hd₁).wires)
          (circuitBitVec b₂ (compileLRNLoop c₂ x₂ z₂ hx₂ hz₂ step0Fn₂ step1Fn₂ boundFn₂ hWbd₂ base₂ hbase₂
            d₂ hd₂).wires) N 14000) →
        GStarBounded 1 Γ (chOut.wire N :: Δ)
          (polyCost ((d₁ + 1) * (25000000 * ((4 + W₁ + W₂ + N) * (4 + W₁ + W₂ + N) *
            (4 + W₁ + W₂ + N) * (4 + W₁ + W₂ + N)))) Γ Δ)
  | 0, d₂, hd₁, hd₂, _, hExt₁, _, Γ, Δ, hDef₁, _, mZ₁, _, _, _, chOut => by
      let S := 4 + W₁ + W₂ + N
      let S4 := S * S * S * S
      let d0 := g0StarB_bitLen_zero_chain hBasePad₁ W₁ 0 hd₁ (Nat.zero_le _) hExt₁
        (bitVecAtom_circuitBitVec b₂ _) hDef₁ mZ₁ (fun k hk hW => absurd hW (Nat.not_le.mpr hk))
        chOut (Δ := Δ)
      refine (d0.monoRank (Nat.zero_le 1)).mono (polyCost_mono ?_ Γ Δ)
      have hS4 : 4 ≤ S := by dsimp only [S]; omega
      have h1S : 4 + W₁ + Wout₁ + N ≤ 2 * S := by dsimp only [S]; omega
      have hQ1 : (4 + W₁ + Wout₁ + N) * (4 + W₁ + Wout₁ + N) ≤ 4 * (S * S) := by
        have hm := Nat.mul_le_mul h1S h1S
        have hRe : 2 * S * (2 * S) = 4 * (S * S) := by
          rw [Nat.mul_assoc 2, Nat.mul_left_comm S 2, ← Nat.mul_assoc 2 2]
        rw [hRe] at hm; exact hm
      have hSS : 16 * (S * S) ≤ S4 := by
        have hm := Nat.mul_le_mul (Nat.mul_le_mul hS4 hS4) (Nat.le_refl (S * S))
        have hRe : S * S * (S * S) = S4 := by dsimp only [S4]; rw [← Nat.mul_assoc]
        rw [hRe] at hm; exact hm
      have hA : 50000 * ((4 + W₁ + Wout₁ + N) * (4 + W₁ + Wout₁ + N)) ≤ 200000 * (S * S) := by
        have hm := Nat.mul_le_mul_left 50000 hQ1
        have hRe : 50000 * (4 * (S * S)) = 200000 * (S * S) := by rw [← Nat.mul_assoc]
        rw [hRe] at hm; exact hm
      rw [Nat.zero_add, Nat.one_mul]
      dsimp only [S, S4] at hSS hA ⊢
      omega
  | d₁' + 1, 0, hd₁, hd₂, hSync, hExt₁, _, Γ, Δ, hDef₁, _, mZ₁, _, chIn, hInTop, chOut => by
      let S := 4 + W₁ + W₂ + N
      let S4 := S * S * S * S
      let d0 := g0StarB_bitLen_d2_zero_case hWout₁ hBasePad₁ (d₁' + 1) hd₁ hSync hN hExt₁
        (bitVecAtom_circuitBitVec b₂ _) hDef₁ mZ₁ chIn hInTop chOut (Δ := Δ)
      refine (d0.monoRank (Nat.zero_le 1)).mono (polyCost_mono ?_ Γ Δ)
      have hS4 : 4 ≤ S := by dsimp only [S]; omega
      have hSS : 16 * (S * S) ≤ S4 := by
        have hm := Nat.mul_le_mul (Nat.mul_le_mul hS4 hS4) (Nat.le_refl (S * S))
        have hRe : S * S * (S * S) = S4 := by dsimp only [S4]; rw [← Nat.mul_assoc]
        rw [hRe] at hm; exact hm
      have hMul : 1 * (25000000 * S4) ≤ (d₁' + 1 + 1) * (25000000 * S4) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.one_mul] at hMul
      dsimp only [S, S4] at hSS hMul ⊢
      rw [Nat.sub_zero]
      omega
  | d₁' + 1, d₂' + 1, hd₁, hd₂, hSync, hExt₁, hExt₂, Γ, Δ, hDef₁, hDef₂, mZ₁, mZ₂, chIn, hInTop, chOut => by
      let S := 4 + W₁ + W₂ + N
      let S2 := S * S
      let S4 := S * S * S * S
      let StepC := 25000000 * S4
      -- Unfold one step of `compileLRNLoop` on side 1
      let rPrev₁ := compileLRNLoop c₁ x₁ z₁ hx₁ hz₁ step0Fn₁ step1Fn₁ boundFn₁ hWbd₁ base₁ hbase₁
        d₁' (Nat.le_of_succ_le hd₁)
      let h1₁ := c₁.size_le_of_extends (c₁.extends_of_logicExtends rPrev₁.ext)
      let curW₁ : Fin W₁ → Nat := shiftRightWires (W₁ - (d₁' + 1)) x₁ z₁
      let hcur₁ : ∀ j, curW₁ j < rPrev₁.circuit.size := fun j =>
        Nat.lt_of_lt_of_le (shiftRightWires_lt (W₁ - (d₁' + 1)) hx₁ hz₁ j) h1₁
      let rZero₁ := addIsZero rPrev₁.circuit curW₁ hcur₁
      let h2₁ := rPrev₁.circuit.size_le_of_extends (rPrev₁.circuit.extends_of_logicExtends rZero₁.ext)
      let eZ₁L := c₁.logicExtends_trans rPrev₁.ext rZero₁.ext
      let rS0₁ := step0Fn₁ rZero₁.circuit curW₁ rPrev₁.wires eZ₁L
        (fun j => Nat.lt_of_lt_of_le (hcur₁ j) h2₁) (fun j => Nat.lt_of_lt_of_le (rPrev₁.lt j) h2₁)
      let h3₁ := rZero₁.circuit.size_le_of_extends (rZero₁.circuit.extends_of_logicExtends rS0₁.ext)
      let eS0₁L := c₁.logicExtends_trans eZ₁L rS0₁.ext
      let rS1₁ := step1Fn₁ rS0₁.circuit curW₁ rPrev₁.wires eS0₁L
        (fun j => Nat.lt_of_lt_of_le (hcur₁ j) (Nat.le_trans h2₁ h3₁))
        (fun j => Nat.lt_of_lt_of_le (rPrev₁.lt j) (Nat.le_trans h2₁ h3₁))
      let h4₁ := rS0₁.circuit.size_le_of_extends (rS0₁.circuit.extends_of_logicExtends rS1₁.ext)
      let curBit0₁ := x₁ ⟨W₁ - (d₁' + 1), Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.succ_pos d₁') hd₁) (Nat.succ_pos d₁')⟩
      let hBit0₁ : curBit0₁ < rS1₁.circuit.size :=
        Nat.lt_of_lt_of_le (hx₁ ⟨W₁ - (d₁' + 1), _⟩) (Nat.le_trans h1₁ (Nat.le_trans h2₁ (Nat.le_trans h3₁ h4₁)))
      let rRaw₁ := addBvIte rS1₁.circuit (Nat.max Ws0₁ Ws1₁) curBit0₁ rS1₁.wires rS0₁.wires hBit0₁
        rS1₁.lt (fun j => Nat.lt_of_lt_of_le (rS0₁.lt j) h4₁)
      let h5₁ := rS1₁.circuit.size_le_of_extends (rS1₁.circuit.extends_of_logicExtends rRaw₁.ext)
      let rBd₁ := boundFn₁ rRaw₁.circuit curW₁
        (c₁.logicExtends_trans eS0₁L (rS0₁.circuit.logicExtends_trans rS1₁.ext rRaw₁.ext))
        (fun j => Nat.lt_of_lt_of_le (hcur₁ j) (Nat.le_trans h2₁ (Nat.le_trans h3₁ (Nat.le_trans h4₁ h5₁))))
      let h6₁ := rRaw₁.circuit.size_le_of_extends (rRaw₁.circuit.extends_of_logicExtends rBd₁.ext)
      let rMin₁ := addBvMin rBd₁.circuit Wout₁ rRaw₁.wires rBd₁.wires
        (fun j => Nat.lt_of_lt_of_le (rRaw₁.lt j) h6₁) rBd₁.lt
      let h7₁ := rBd₁.circuit.size_le_of_extends (rBd₁.circuit.extends_of_logicExtends rMin₁.ext)
      let rNext₁ := addBvIte rMin₁.circuit Wout₁ rZero₁.wire rPrev₁.wires rMin₁.wires
        (Nat.lt_of_lt_of_le rZero₁.lt (Nat.le_trans h3₁ (Nat.le_trans h4₁ (Nat.le_trans h5₁ (Nat.le_trans h6₁ h7₁)))))
        (fun j => Nat.lt_of_lt_of_le (rPrev₁.lt j)
          (Nat.le_trans h2₁ (Nat.le_trans h3₁
            (Nat.le_trans h4₁ (Nat.le_trans h5₁ (Nat.le_trans h6₁ h7₁))))))
        rMin₁.lt
      have eNext₁ : rNext₁.circuit.Extends cTot₁ := hExt₁
      have eMin₁ : rMin₁.circuit.Extends cTot₁ :=
        rMin₁.circuit.extends_trans (rMin₁.circuit.extends_of_logicExtends rNext₁.ext) eNext₁
      have eBd₁ : rBd₁.circuit.Extends cTot₁ :=
        rBd₁.circuit.extends_trans (rBd₁.circuit.extends_of_logicExtends rMin₁.ext) eMin₁
      have eRaw₁ : rRaw₁.circuit.Extends cTot₁ :=
        rRaw₁.circuit.extends_trans (rRaw₁.circuit.extends_of_logicExtends rBd₁.ext) eBd₁
      have eS1₁ : rS1₁.circuit.Extends cTot₁ :=
        rS1₁.circuit.extends_trans (rS1₁.circuit.extends_of_logicExtends rRaw₁.ext) eRaw₁
      have eS0₁ : rS0₁.circuit.Extends cTot₁ :=
        rS0₁.circuit.extends_trans (rS0₁.circuit.extends_of_logicExtends rS1₁.ext) eS1₁
      have eZ₁ : rZero₁.circuit.Extends cTot₁ :=
        rZero₁.circuit.extends_trans (rZero₁.circuit.extends_of_logicExtends rS0₁.ext) eS0₁
      have ePrev₁ : rPrev₁.circuit.Extends cTot₁ :=
        rPrev₁.circuit.extends_trans (rPrev₁.circuit.extends_of_logicExtends rZero₁.ext) eZ₁
      -- Unfold one step of `compileLRNLoop` on side 2
      let rPrev₂ := compileLRNLoop c₂ x₂ z₂ hx₂ hz₂ step0Fn₂ step1Fn₂ boundFn₂ hWbd₂ base₂ hbase₂
        d₂' (Nat.le_of_succ_le hd₂)
      let h1₂ := c₂.size_le_of_extends (c₂.extends_of_logicExtends rPrev₂.ext)
      let curW₂ : Fin W₂ → Nat := shiftRightWires (W₂ - (d₂' + 1)) x₂ z₂
      let hcur₂ : ∀ j, curW₂ j < rPrev₂.circuit.size := fun j =>
        Nat.lt_of_lt_of_le (shiftRightWires_lt (W₂ - (d₂' + 1)) hx₂ hz₂ j) h1₂
      let rZero₂ := addIsZero rPrev₂.circuit curW₂ hcur₂
      let h2₂ := rPrev₂.circuit.size_le_of_extends (rPrev₂.circuit.extends_of_logicExtends rZero₂.ext)
      let eZ₂L := c₂.logicExtends_trans rPrev₂.ext rZero₂.ext
      let rS0₂ := step0Fn₂ rZero₂.circuit curW₂ rPrev₂.wires eZ₂L
        (fun j => Nat.lt_of_lt_of_le (hcur₂ j) h2₂) (fun j => Nat.lt_of_lt_of_le (rPrev₂.lt j) h2₂)
      let h3₂ := rZero₂.circuit.size_le_of_extends (rZero₂.circuit.extends_of_logicExtends rS0₂.ext)
      let eS0₂L := c₂.logicExtends_trans eZ₂L rS0₂.ext
      let rS1₂ := step1Fn₂ rS0₂.circuit curW₂ rPrev₂.wires eS0₂L
        (fun j => Nat.lt_of_lt_of_le (hcur₂ j) (Nat.le_trans h2₂ h3₂))
        (fun j => Nat.lt_of_lt_of_le (rPrev₂.lt j) (Nat.le_trans h2₂ h3₂))
      let h4₂ := rS0₂.circuit.size_le_of_extends (rS0₂.circuit.extends_of_logicExtends rS1₂.ext)
      let curBit0₂ := x₂ ⟨W₂ - (d₂' + 1), Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.succ_pos d₂') hd₂) (Nat.succ_pos d₂')⟩
      let hBit0₂ : curBit0₂ < rS1₂.circuit.size :=
        Nat.lt_of_lt_of_le (hx₂ ⟨W₂ - (d₂' + 1), _⟩) (Nat.le_trans h1₂ (Nat.le_trans h2₂ (Nat.le_trans h3₂ h4₂)))
      let rRaw₂ := addBvIte rS1₂.circuit (Nat.max Ws0₂ Ws1₂) curBit0₂ rS1₂.wires rS0₂.wires hBit0₂
        rS1₂.lt (fun j => Nat.lt_of_lt_of_le (rS0₂.lt j) h4₂)
      let h5₂ := rS1₂.circuit.size_le_of_extends (rS1₂.circuit.extends_of_logicExtends rRaw₂.ext)
      let rBd₂ := boundFn₂ rRaw₂.circuit curW₂
        (c₂.logicExtends_trans eS0₂L (rS0₂.circuit.logicExtends_trans rS1₂.ext rRaw₂.ext))
        (fun j => Nat.lt_of_lt_of_le (hcur₂ j) (Nat.le_trans h2₂ (Nat.le_trans h3₂ (Nat.le_trans h4₂ h5₂))))
      let h6₂ := rRaw₂.circuit.size_le_of_extends (rRaw₂.circuit.extends_of_logicExtends rBd₂.ext)
      let rMin₂ := addBvMin rBd₂.circuit Wout₂ rRaw₂.wires rBd₂.wires
        (fun j => Nat.lt_of_lt_of_le (rRaw₂.lt j) h6₂) rBd₂.lt
      let h7₂ := rBd₂.circuit.size_le_of_extends (rBd₂.circuit.extends_of_logicExtends rMin₂.ext)
      let rNext₂ := addBvIte rMin₂.circuit Wout₂ rZero₂.wire rPrev₂.wires rMin₂.wires
        (Nat.lt_of_lt_of_le rZero₂.lt (Nat.le_trans h3₂ (Nat.le_trans h4₂ (Nat.le_trans h5₂ (Nat.le_trans h6₂ h7₂)))))
        (fun j => Nat.lt_of_lt_of_le (rPrev₂.lt j)
          (Nat.le_trans h2₂ (Nat.le_trans h3₂
            (Nat.le_trans h4₂ (Nat.le_trans h5₂ (Nat.le_trans h6₂ h7₂))))))
        rMin₂.lt
      have eNext₂ : rNext₂.circuit.Extends cTot₂ := hExt₂
      have eMin₂ : rMin₂.circuit.Extends cTot₂ :=
        rMin₂.circuit.extends_trans (rMin₂.circuit.extends_of_logicExtends rNext₂.ext) eNext₂
      have eBd₂ : rBd₂.circuit.Extends cTot₂ :=
        rBd₂.circuit.extends_trans (rBd₂.circuit.extends_of_logicExtends rMin₂.ext) eMin₂
      have eRaw₂ : rRaw₂.circuit.Extends cTot₂ :=
        rRaw₂.circuit.extends_trans (rRaw₂.circuit.extends_of_logicExtends rBd₂.ext) eBd₂
      have eS1₂ : rS1₂.circuit.Extends cTot₂ :=
        rS1₂.circuit.extends_trans (rS1₂.circuit.extends_of_logicExtends rRaw₂.ext) eRaw₂
      have eS0₂ : rS0₂.circuit.Extends cTot₂ :=
        rS0₂.circuit.extends_trans (rS0₂.circuit.extends_of_logicExtends rS1₂.ext) eS1₂
      have eZ₂ : rZero₂.circuit.Extends cTot₂ :=
        rZero₂.circuit.extends_trans (rZero₂.circuit.extends_of_logicExtends rS0₂.ext) eS0₂
      have ePrev₂ : rPrev₂.circuit.Extends cTot₂ :=
        rPrev₂.circuit.extends_trans (rPrev₂.circuit.extends_of_logicExtends rZero₂.ext) eZ₂
      -- Step 1: Allocate `chPrev` for `(rPrev₁, rPrev₂)` and cut `chPrev.wire N` via IH
      have hNPrev : Nat.max Wout₁ Wout₂ ≤ N := by rw [hWout₁, hWout₂]; omega
      have hNCur : Nat.max W₁ W₂ ≤ N := by omega
      have hNRaw : Nat.max (Nat.max Ws0₁ Ws1₁) (Nat.max Ws0₂ Ws1₂) ≤ N := by
        rw [hWs0₁, hWs1₁, hWs0₂, hWs1₂]; simp only [Nat.max_self]
        have h1 : W₁ ≤ Nat.max W₁ W₂ := Nat.le_max_left W₁ W₂
        have h2 : W₂ ≤ Nat.max W₁ W₂ := Nat.le_max_right W₁ W₂
        exact Nat.max_le.mpr ⟨by omega, by omega⟩
      let dTop := g1StarB_withLeChain (bitVecAtom_circuitBitVec b₁ rPrev₁.wires)
        (bitVecAtom_circuitBitVec b₂ rPrev₂.wires) N
        ((d₁' + 1) * StepC + 23000000 * S4) hNPrev (Γ := Γ) (Δ := chOut.wire N :: Δ)
        (fun {Γ1} s01 chPrev => by
          let dIH := (g1StarB_bitLenLoop_sync_mono hWout₁ hWbdEq₁ hWs0₁ hWs1₁ hWout₂ hWbdEq₂ hWs0₂ hWs1₂
            hBasePad₁ hBdEq₁ hBdEq₂ hStep0₁ hStep1₁ hStep0₂ hStep1₂ hN d₁' d₂'
            (Nat.le_of_succ_le hd₁) (Nat.le_of_succ_le hd₂) (by omega) ePrev₁ ePrev₂
            (fun φ hφ => s01 _ (hDef₁ φ hφ)) (fun φ hφ => s01 _ (hDef₂ φ hφ))
            (s01 _ mZ₁) (s01 _ mZ₂) (chIn.weaken s01) (s01 _ hInTop) chPrev
            (Δ := chOut.wire N :: Δ))
          let Γ2 := chPrev.wire N :: Γ1
          have s12 : ∀ a ∈ Γ1, a ∈ Γ2 := fun _ h => List.mem_cons_of_mem _ h
          -- Step 2: Allocate `chCur` for `(curW₁, curW₂)` and cut `chCur.wire N` via shift-right mono
          let dWithCur := g1StarB_withLeChain (bitVecAtom_circuitBitVec b₁ curW₁)
            (bitVecAtom_circuitBitVec b₂ curW₂) N (22000000 * S4) hNCur
            (Γ := Γ2) (Δ := chOut.wire N :: Δ)
            (fun {Γ3} s23 chCur => by
              have s03 : ∀ a ∈ Γ, a ∈ Γ3 := fun _ h => s23 _ (s12 _ (s01 _ h))
              have hCur2Bit : ∀ k, bitAt (circuitBitVec b₂ curW₂) k =
                  bitAt (circuitBitVec b₂ (shiftRightWires (W₁ - (d₁' + 1)) x₂ z₂)) k := fun k => by
                dsimp only [curW₂]; rw [hSync]
              let chCurShift := chCur.castBitAt (fun _ => rfl) hCur2Bit
              let dShift := (g0StarB_le_shiftRight_chain b₁ b₂ (W₁ - (d₁' + 1)) hNCur
                (s03 _ mZ₁) (s03 _ mZ₂) (chIn.weaken s03) (s03 _ hInTop) chCurShift
                (Δ := chOut.wire N :: Δ)).monoRank (Nat.zero_le 1)
              let Γ4 := chCur.wire N :: Γ3
              have s34 : ∀ a ∈ Γ3, a ∈ Γ4 := fun _ h => List.mem_cons_of_mem _ h
              have s04 : ∀ a ∈ Γ, a ∈ Γ4 := fun _ h => s34 _ (s03 _ h)
              -- Step 3: Case split on `z1F := isZero(curW₁)`
              let z1F := QForm.fvar (b₁ + rZero₁.wire)
              let z2F := QForm.fvar (b₂ + rZero₂.wire)
              let dT1 := ((g0StarB_bitLen_t1_branch (W₂ := W₂) hWout₁ hBasePad₁ (d₁' + 1) hd₁ eZ₁ hExt₁
                (bitVecAtom_circuitBitVec b₂ _)
                (fun φ hφ => List.mem_cons_of_mem _ (s04 _ (hDef₁ φ hφ)))
                (List.mem_cons_of_mem _ (s04 _ mZ₁)) List.mem_cons_self
                (chOut.weaken (fun _ h => List.mem_cons_of_mem _ (s04 _ h)))
                (Δ := Δ)).mono (polyCost_mono_consR _ _ Δ (chOut.wire N))).monoRank (Nat.zero_le 1)
              let dF1T2 := (g0StarB_bitLen_f1t2_contra hN eZ₁ eZ₂
                (fun φ hφ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (s04 _ (hDef₁ φ hφ))))
                (fun φ hφ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (s04 _ (hDef₂ φ hφ))))
                (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
                (chCur.weaken (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (s34 _ h))))
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                (Δ := chOut.wire N :: Δ)).monoRank (Nat.zero_le 1)
              let ΓF1F2 := .neg z2F :: .neg z1F :: Γ4
              have s4F : ∀ a ∈ Γ4, a ∈ ΓF1F2 := fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
              let dF1F2 := g1StarB_withLeChain
                (bitVecAtom_circuitBitVec b₁ rRaw₁.wires) (bitVecAtom_circuitBitVec b₂ rRaw₂.wires)
                N (20000000 * S4) hNRaw (Γ := ΓF1F2) (Δ := chOut.wire N :: Δ)
                (fun {ΓA} sFA chRaw => by
                  have s0A : ∀ a ∈ Γ, a ∈ ΓA := fun _ h => sFA _ (s4F _ (s04 _ h))
                  exact ((g0StarB_bitLen_f1f2_body hWout₁ hWbdEq₁ hWs0₁ hWs1₁ hWout₂ hWbdEq₂ hWs0₂ hWs1₂
                    hWbd₁ hWbd₂ hN (hBdEq₁ _ _ _ _) (hBdEq₂ _ _ _ _)
                    eRaw₁ eMin₁ eNext₁ eRaw₂ eMin₂ eNext₂
                    (fun φ hφ => s0A _ (hDef₁ φ hφ)) (fun φ hφ => s0A _ (hDef₂ φ hφ))
                    (sFA _ (List.mem_cons_of_mem _ List.mem_cons_self)) (sFA _ List.mem_cons_self)
                    (chPrev.weaken (fun _ h => sFA _ (s4F _ (s34 _ (s23 _ (s12 _ h))))))
                    (sFA _ (s4F _ (s34 _ (s23 _ List.mem_cons_self))))
                    (chCur.weaken (fun _ h => sFA _ (s4F _ (s34 _ h))))
                    (sFA _ (s4F _ List.mem_cons_self))
                    chRaw (chOut.weaken s0A)
                    (fun B hD dB => hStep0₁ _ _ _ _ _ _ eS0₁ B hD dB)
                    (fun B hD dB => hStep1₁ _ _ _ _ _ _ eS1₁ B hD dB)
                    (fun B hD dB => hStep0₂ _ _ _ _ _ _ eS0₂ B hD dB)
                    (fun B hD dB => hStep1₂ _ _ _ _ _ _ eS1₂ B hD dB) (Δ := Δ)).mono
                    (polyCost_mono_consR _ _ Δ (chOut.wire N))).monoRank (Nat.zero_le 1))
              let dF1 := gStarB_caseSplit z2F 1 rfl (Nat.le_refl 1) dF1T2 dF1F2
              let dSplit := gStarB_caseSplit z1F 1 rfl (Nat.le_refl 1) dT1 dF1
              let dCutCur := gStarBCutQFreePoly 1 (chCur.wire_atom N (Nat.le_refl N)).1
                (Nat.le_of_eq (chCur.wire_atom N (Nat.le_refl N)).2) dShift dSplit
              refine dCutCur.mono (polyCost_mono ?_ Γ3 (chOut.wire N :: Δ))
              have hS4 : 4 ≤ S := by dsimp only [S]; omega
              have hS2_16 : 16 ≤ S2 := Nat.mul_le_mul hS4 hS4
              have hSS : 16 * S2 ≤ S4 := by
                have hm := Nat.mul_le_mul hS2_16 (Nat.le_refl S2)
                have hRe : S2 * S2 = S4 := by dsimp only [S4, S2]; rw [← Nat.mul_assoc]
                rw [hRe] at hm; exact hm
              have h4S : 4 * S ≤ S2 := Nat.mul_le_mul hS4 (Nat.le_refl S)
              dsimp only [S, S2, S4] at hS2_16 hSS h4S ⊢
              omega)
          let dCutPrev := gStarBCutQFreePoly 1 (chPrev.wire_atom N (Nat.le_refl N)).1
            (Nat.le_of_eq (chPrev.wire_atom N (Nat.le_refl N)).2) dIH dWithCur
          refine dCutPrev.mono (polyCost_mono ?_ Γ1 (chOut.wire N :: Δ))
          have hS4 : 4 ≤ S := by dsimp only [S]; omega
          have hS2_16 : 16 ≤ S2 := Nat.mul_le_mul hS4 hS4
          have hSS : 16 * S2 ≤ S4 := by
            have hm := Nat.mul_le_mul hS2_16 (Nat.le_refl S2)
            have hRe : S2 * S2 = S4 := by dsimp only [S4, S2]; rw [← Nat.mul_assoc]
            rw [hRe] at hm; exact hm
          have h4S : 4 * S ≤ S2 := Nat.mul_le_mul hS4 (Nat.le_refl S)
          dsimp only [StepC, S, S2, S4] at hS2_16 hSS h4S ⊢
          omega)
      refine (dTop.dropRPoly (Rsz := 1) (Nat.le_of_eq (chOut.wire_atom N (Nat.le_refl N)).2)).mono
        (polyCost_mono ?_ Γ Δ)
      have hS4 : 4 ≤ S := by dsimp only [S]; omega
      have hS2_16 : 16 ≤ S2 := Nat.mul_le_mul hS4 hS4
      have hSS : 16 * S2 ≤ S4 := by
        have hm := Nat.mul_le_mul hS2_16 (Nat.le_refl S2)
        have hRe : S2 * S2 = S4 := by dsimp only [S4, S2]; rw [← Nat.mul_assoc]
        rw [hRe] at hm; exact hm
      have h4S : 4 * S ≤ S2 := Nat.mul_le_mul hS4 (Nat.le_refl S)
      have hStepAdd : (d₁' + 1 + 1) * StepC = (d₁' + 1) * StepC + StepC := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hStepAdd]
      dsimp only [StepC, S, S2, S4] at hS2_16 hSS h4S ⊢
      omega

/-- Circuit-level bit-length monotonicity `x₁ ≤ x₂ ⊢ |x₁| ≤ |x₂|` in `G_1^*` for arbitrary bit-widths
`W₁, W₂` and any `N ≥ Nat.max W₁ W₂ + 1`. -/
def g1StarB_compileBitLen_mono {W₁ W₂ N : Nat} {c₁ c₂ cTot₁ cTot₂ : QCircuit}
    (x₁ : Fin W₁ → Nat) (hx₁ : ∀ j, x₁ j < c₁.size)
    (x₂ : Fin W₂ → Nat) (hx₂ : ∀ j, x₂ j < c₂.size)
    (hExt₁ : (compileFunc c₁ bitLenFunc (fun _ : Fin 1 => x₁) (fun _ => hx₁)).circuit.Extends cTot₁)
    (hExt₂ : (compileFunc c₂ bitLenFunc (fun _ : Fin 1 => x₂) (fun _ => hx₂)).circuit.Extends cTot₂)
    {b₁ b₂ : Nat} {Γ Δ : List QForm}
    (hDef₁ : ∀ φ ∈ circuitDefList cTot₁ b₁, φ ∈ Γ)
    (hDef₂ : ∀ φ ∈ circuitDefList cTot₂ b₂, φ ∈ Γ)
    (hN : Nat.max W₁ W₂ + 1 ≤ N)
    (chIn : LeChain Γ (circuitBitVec b₁ x₁) (circuitBitVec b₂ x₂) N 14000)
    (hInTop : chIn.wire N ∈ Γ)
    (chOut : LeChain Γ
      (circuitBitVec b₁ (compileFunc c₁ bitLenFunc (fun _ : Fin 1 => x₁) (fun _ => hx₁)).wires)
      (circuitBitVec b₂ (compileFunc c₂ bitLenFunc (fun _ : Fin 1 => x₂) (fun _ => hx₂)).wires) N 14000) :
    GStarBounded 1 Γ (chOut.wire N :: Δ)
      (polyCost ((W₁ + 1) * (25000000 * ((4 + W₁ + W₂ + N) * (4 + W₁ + W₂ + N) *
        (4 + W₁ + W₂ + N) * (4 + W₁ + W₂ + N)))) Γ Δ) := by
  have hExt10 : (compileFuncCore bitLenFunc c₁ (fun _ : Fin 1 => x₁) (fun _ => hx₁)).circuit.Extends cTot₁ := hExt₁
  have hExt20 : (compileFuncCore bitLenFunc c₂ (fun _ : Fin 1 => x₂) (fun _ => hx₂)).circuit.Extends cTot₂ := hExt₂
  have eRZ₁ : (addConstFalse c₁).circuit.Extends cTot₁ := by
    dsimp only [compileFunc, compileFuncCore, bitLenFunc] at hExt10
    exact (addConstFalse c₁).circuit.extends_trans
      ((addConstFalse c₁).circuit.extends_of_logicExtends
        (compileLRNLoop (addConstFalse c₁).circuit x₁ (addConstFalse c₁).wire _ (addConstFalse c₁).lt
          _ _ _ (Nat.le_max_right 0 W₁) _ _ W₁ (Nat.le_refl W₁)).ext) hExt10
  have eRZ₂ : (addConstFalse c₂).circuit.Extends cTot₂ := by
    dsimp only [compileFunc, compileFuncCore, bitLenFunc] at hExt20
    exact (addConstFalse c₂).circuit.extends_trans
      ((addConstFalse c₂).circuit.extends_of_logicExtends
        (compileLRNLoop (addConstFalse c₂).circuit x₂ (addConstFalse c₂).wire _ (addConstFalse c₂).lt
          _ _ _ (Nat.le_max_right 0 W₂) _ _ W₂ (Nat.le_refl W₂)).ext) hExt20
  have mZ₁ : qIff (.fvar (b₁ + (addConstFalse c₁).wire)) .bot ∈ Γ := mem_addConstFalse eRZ₁ hDef₁
  have mZ₂ : qIff (.fvar (b₂ + (addConstFalse c₂).wire)) .bot ∈ Γ := mem_addConstFalse eRZ₂ hDef₂
  exact g1StarB_bitLenLoop_sync_mono (hWbd₁ := Nat.le_max_right 0 W₁) (hWbd₂ := Nat.le_max_right 0 W₂)
    (Nat.zero_max W₁) rfl
    (by change Nat.max 0 (Nat.max 0 W₁ + 1) = W₁ + 1; simp only [Nat.zero_max])
    (by change Nat.max 0 (Nat.max 0 W₁ + 1) = W₁ + 1; simp only [Nat.zero_max])
    (Nat.zero_max W₂) rfl
    (by change Nat.max 0 (Nat.max 0 W₂ + 1) = W₂ + 1; simp only [Nat.zero_max])
    (by change Nat.max 0 (Nat.max 0 W₂ + 1) = W₂ + 1; simp only [Nat.zero_max])
    rfl (fun _ curW _ _ j => rfl) (fun _ curW _ _ j => rfl)
    (fun c' curW prevW _ hcur hprev hEx {_ _} B hD dB =>
      g0StarB_bitLen_succStep_spec c' cTot₁ curW prevW hcur hprev hEx B hD dB)
    (fun c' curW prevW _ hcur hprev hEx {_ _} B hD dB =>
      g0StarB_bitLen_succStep_spec c' cTot₁ curW prevW hcur hprev hEx B hD dB)
    (fun c' curW prevW _ hcur hprev hEx {_ _} B hD dB =>
      g0StarB_bitLen_succStep_spec c' cTot₂ curW prevW hcur hprev hEx B hD dB)
    (fun c' curW prevW _ hcur hprev hEx {_ _} B hD dB =>
      g0StarB_bitLen_succStep_spec c' cTot₂ curW prevW hcur hprev hEx B hD dB)
    hN W₁ W₂ (Nat.le_refl W₁) (Nat.le_refl W₂) (by omega)
    hExt10 hExt20 hDef₁ hDef₂ mZ₁ mZ₂ chIn hInTop chOut

/-- Body polynomial bound for `g1StarB_buss_bitLenMono`. -/
def bussBitLenMonoBodyPoly {ctx : Nat} (t₁ t₂ : PV1Term false ctx) : PolyBound :=
  let wP := ((termBitPoly t₁).add (termBitPoly t₂)).add (PolyBound.const 5)
  let cP := (termCongrPoly t₁).add (termCongrPoly t₂)
  let w5 := (wP.mul wP).mul ((wP.mul wP).mul wP)
  (cP.add ((PolyBound.const 2000000000).mul w5)).add (PolyBound.const 50000)

/-- Pure arithmetic outer budget lemma for `g1StarB_buss_bitLenMono`. -/
private theorem buss_bitLenMono_arith (C1 C2 W1 W2 N wP cP : Nat)
    (hW1 : W1 + 1 ≤ wP) (hS : 4 + W1 + W2 + N ≤ 2 * wP) (hC : C1 + C2 ≤ cP)
    (hwP : 1 ≤ wP) :
    C1 + (C2 + (W1 + 1) * (25000000 * ((4 + W1 + W2 + N) * (4 + W1 + W2 + N) *
      (4 + W1 + W2 + N) * (4 + W1 + W2 + N))) + 46 * W2 + 3 * (7 * W2) + 30) +
      46 * W1 + 3 * (7 * W1) + 30 + 1 + 2 ≤
      cP + (2000000000 + 1) * ((wP * wP) * ((wP * wP) * wP)) + (50000 + 1) := by
  set S := 4 + W1 + W2 + N with hSDef
  set W5 := (wP * wP) * ((wP * wP) * wP) with hW5Def
  have hS2 : S * S ≤ 4 * (wP * wP) := by
    have hm := Nat.mul_le_mul hS hS
    have hRe : 2 * wP * (2 * wP) = 4 * (wP * wP) := by
      rw [Nat.mul_assoc 2, Nat.mul_left_comm wP 2, ← Nat.mul_assoc 2 2]
    rw [hRe] at hm; exact hm
  have hS4 : S * S * S * S ≤ 16 * ((wP * wP) * (wP * wP)) := by
    have hm := Nat.mul_le_mul hS2 hS2
    have hReL : S * S * (S * S) = S * S * S * S := by rw [← Nat.mul_assoc]
    have hReR : 4 * (wP * wP) * (4 * (wP * wP)) = 16 * ((wP * wP) * (wP * wP)) := by
      rw [Nat.mul_assoc 4, Nat.mul_left_comm (wP * wP) 4, ← Nat.mul_assoc 4 4]
    rw [hReL, hReR] at hm; exact hm
  have hMain : (W1 + 1) * (25000000 * (S * S * S * S)) ≤ 400000000 * W5 := by
    have hm := Nat.mul_le_mul hW1 (Nat.mul_le_mul_left 25000000 hS4)
    have hRe : wP * (25000000 * (16 * ((wP * wP) * (wP * wP)))) = 400000000 * W5 := by
      dsimp only [W5]
      have hC25 : 25000000 * 16 = 400000000 := by decide
      rw [← Nat.mul_assoc 25000000 16, hC25, Nat.mul_left_comm wP 400000000]
      congr 1
      rw [Nat.mul_comm wP ((wP * wP) * (wP * wP)), Nat.mul_assoc (wP * wP)]
    rw [hRe] at hm; exact hm
  have hw2 : wP ≤ wP * wP := Nat.le_mul_of_pos_right wP hwP
  have hw3 : wP ≤ (wP * wP) * wP := Nat.le_mul_of_pos_left _ (Nat.mul_pos hwP hwP)
  have hw5 : wP ≤ W5 := Nat.le_trans hw3 (Nat.le_mul_of_pos_left _ (Nat.mul_pos hwP hwP))
  clear hSDef hW5Def hS2 hS4 hw2 hw3
  omega

/-- `BussBasicAx.bitLenMono`: `t₁ ≤ t₂ → |t₁| ≤ |t₂|` in `G_1^*` with polynomial proof size. -/
def g1StarB_buss_bitLenMono {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M) (t₁ t₂ : PV1Term false ctx) (Γ Δ : List QForm) :
    GStarBounded 1 Γ
      (translateBussFormPol true m env (.impl (.le t₁ t₂) (.le (bitLenTerm t₁) (bitLenTerm t₂))) :: Δ)
      (polyCost ((impAtomLePoly (bussBitLenMonoBodyPoly t₁ t₂) t₁ t₂
        (bitLenTerm t₁) (bitLenTerm t₂)).eval M) Γ Δ) :=
  g1StarB_proveImpLeLeR_g1 env hA hM t₁ t₂ (bitLenTerm t₁) (bitLenTerm t₂)
    (bussBitLenMonoBodyPoly t₁ t₂) Γ Δ
    (fun bL bR {Γ' Δ'} hInTop hDefL hDefR => by
      let W1 := termWidth m t₁
      let W2 := termWidth m t₂
      have hW1 : W1 ≤ (termBitPoly t₁).eval M :=
        Nat.le_trans (termWidth_le_poly m t₁) (PolyBound.eval_mono _ hM)
      have hW2 : W2 ≤ (termBitPoly t₂).eval M :=
        Nat.le_trans (termWidth_le_poly m t₂) (PolyBound.eval_mono _ hM)
      have hWBL1 : termWidth m (bitLenTerm t₁) = W1 := Nat.zero_max W1
      have hWBL2 : termWidth m (bitLenTerm t₂) = W2 := Nat.zero_max W2
      let N := Nat.max W1 W2 + 1
      -- Unpack `compileLeCircuit m env t₁ t₂` (wires `rL1, rL2`)
      let rL1 := compileTerm QCircuit.empty m env t₁
      let rL2 := compileTerm rL1.circuit m env t₂
      have eL12 : rL1.circuit.Extends rL2.circuit := rL2.ext
      have eL2 : rL2.circuit.Extends (compileLeCircuit m env t₁ t₂).1 :=
        rL2.circuit.extends_of_logicExtends (addBvLeFlex rL2.circuit rL1.wires rL2.wires
          (fun j => Nat.lt_of_lt_of_le (rL1.lt j) (rL1.circuit.size_le_of_extends eL12)) rL2.lt).ext
      have eL1 : rL1.circuit.Extends (compileLeCircuit m env t₁ t₂).1 := rL1.circuit.extends_trans eL12 eL2
      -- Unpack `compileLeCircuit m env (bitLenTerm t₁) (bitLenTerm t₂)` (`rT1 -> rBL1 -> rT2 -> rBL2`)
      let rR1 := compileTerm QCircuit.empty m env (bitLenTerm t₁)
      let rR2 := compileTerm rR1.circuit m env (bitLenTerm t₂)
      have eR12 : rR1.circuit.Extends rR2.circuit := rR2.ext
      have eR2 : rR2.circuit.Extends (compileLeCircuit m env (bitLenTerm t₁) (bitLenTerm t₂)).1 :=
        rR2.circuit.extends_of_logicExtends (addBvLeFlex rR2.circuit rR1.wires rR2.wires
          (fun j => Nat.lt_of_lt_of_le (rR1.lt j) (rR1.circuit.size_le_of_extends eR12)) rR2.lt).ext
      have eR1 : rR1.circuit.Extends (compileLeCircuit m env (bitLenTerm t₁) (bitLenTerm t₂)).1 :=
        rR1.circuit.extends_trans eR12 eR2
      let rT1 := compileTerm QCircuit.empty m env t₁
      let rBL1 := compileFunc rT1.circuit bitLenFunc (fun _ : Fin 1 => rT1.wires) (fun _ => rT1.lt)
      have eBL1 : rBL1.circuit.Extends (compileLeCircuit m env (bitLenTerm t₁) (bitLenTerm t₂)).1 := eR1
      have eT1 : rT1.circuit.Extends (compileLeCircuit m env (bitLenTerm t₁) (bitLenTerm t₂)).1 :=
        rT1.circuit.extends_trans (rT1.circuit.extends_of_logicExtends rBL1.ext) eBL1
      let rT2 := compileTerm rR1.circuit m env t₂
      let rBL2 := compileFunc rT2.circuit bitLenFunc (fun _ : Fin 1 => rT2.wires) (fun _ => rT2.lt)
      have eBL2 : rBL2.circuit.Extends (compileLeCircuit m env (bitLenTerm t₁) (bitLenTerm t₂)).1 := eR2
      have eT2 : rT2.circuit.Extends (compileLeCircuit m env (bitLenTerm t₁) (bitLenTerm t₂)).1 :=
        rT2.circuit.extends_trans (rT2.circuit.extends_of_logicExtends rBL2.ext) eBL2
      let Γ1 := bvEqList (circuitBitVec bR rT1.wires) (circuitBitVec bL rL1.wires) ++ Γ'
      let Γ2 := bvEqList (circuitBitVec bR rT2.wires) (circuitBitVec bL rL2.wires) ++ Γ1
      have s01 : ∀ a ∈ Γ', a ∈ Γ1 := fun _ h => List.mem_append_right _ h
      have s12 : ∀ a ∈ Γ1, a ∈ Γ2 := fun _ h => List.mem_append_right _ h
      have s02 : ∀ a ∈ Γ', a ∈ Γ2 := fun _ h => s12 _ (s01 _ h)
      have hNLeL : Nat.max W1 W2 ≤ N := Nat.le_succ _
      have hNLeR : Nat.max (termWidth m (bitLenTerm t₁)) (termWidth m (bitLenTerm t₂)) ≤ N := by
        rw [hWBL1, hWBL2]; exact Nat.le_succ _
      let chInRaw := leChain_compileLe m env t₁ t₂ N hNLeL bL Γ2 (fun φ hφ => s02 _ (hDefL φ hφ))
      let chIn := chInRaw.transferBvEq
        (bitVecAtom_circuitBitVec bL rL1.wires) (bitVecAtom_circuitBitVec bL rL2.wires)
        (bitVecAtom_circuitBitVec bR rT1.wires) (bitVecAtom_circuitBitVec bR rT2.wires)
        (fun k hk => s12 _ (List.mem_append_left _ (mem_accumList_of_lt _ hk)))
        (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))
      have hInWire : chIn.wire N = .fvar (bL + (compileLeCircuit m env t₁ t₂).2) :=
        leChain_compileLe_wire_top m env t₁ t₂ N hNLeL bL Γ2 (fun φ hφ => s02 _ (hDefL φ hφ))
      let chOutRaw := leChain_compileLe m env (bitLenTerm t₁) (bitLenTerm t₂) N hNLeR bR Γ2
        (fun φ hφ => s02 _ (hDefR φ hφ))
      let chOut := chOutRaw.monoP (by decide : 9000 ≤ 14000)
      have hOutWire : chOut.wire N = .fvar (bR + (compileLeCircuit m env (bitLenTerm t₁) (bitLenTerm t₂)).2) :=
        leChain_compileLe_wire_top m env (bitLenTerm t₁) (bitLenTerm t₂) N hNLeR bR Γ2
          (fun φ hφ => s02 _ (hDefR φ hφ))
      let dLeaf := ((g1StarB_compileBitLen_mono rT1.wires rT1.lt rT2.wires rT2.lt eBL1 eBL2
        (b₁ := bR) (b₂ := bR) (Γ := Γ2) (Δ := Δ')
        (fun φ hφ => s02 _ (hDefR φ hφ)) (fun φ hφ => s02 _ (hDefR φ hφ))
        (Nat.le_refl N) chIn (by rw [hInWire]; exact s02 _ hInTop) chOut).castHeadR hOutWire).mono
        (polyCost_mono_consR _ Γ2 Δ'
          (.fvar (bR + (compileLeCircuit m env (bitLenTerm t₁) (bitLenTerm t₂)).2)))
      let d2 := g1StarB_lift_bvEq (bitVecAtom_circuitBitVec bR rT2.wires)
        (bitVecAtom_circuitBitVec bL rL2.wires)
        (fun {Δ''} B dB => g0StarB_compileTerm_sameEnv_congr t₂ env hA M hM eT2 eL2 B
          (fun φ hφ => s01 _ (hDefR φ hφ)) (fun φ hφ => s01 _ (hDefL φ hφ)) dB)
        dLeaf
      let dAll := (g1StarB_lift_bvEq (bitVecAtom_circuitBitVec bR rT1.wires)
        (bitVecAtom_circuitBitVec bL rL1.wires)
        (fun {Δ''} B dB => g0StarB_compileTerm_sameEnv_congr t₁ env hA M hM eT1 eL1 B
          hDefR hDefL dB)
        d2).dropRPoly
        (R := .fvar (bR + (compileLeCircuit m env (bitLenTerm t₁) (bitLenTerm t₂)).2))
        (Rsz := 1) (Nat.le_refl 1)
      refine dAll.mono (polyCost_mono ?_ Γ' Δ')
      let wP := ((termBitPoly t₁).add (termBitPoly t₂)).add (PolyBound.const 5)
      let cP := (termCongrPoly t₁).add (termCongrPoly t₂)
      let w5 := (wP.mul wP).mul ((wP.mul wP).mul wP)
      have hw12 : (termBitPoly t₁).eval M + (termBitPoly t₂).eval M ≤
          ((termBitPoly t₁).add (termBitPoly t₂)).eval M :=
        PolyBound.le_eval_add (termBitPoly t₁) (termBitPoly t₂) M
      have hwP : ((termBitPoly t₁).add (termBitPoly t₂)).eval M + (5 + 1) ≤ wP.eval M := by
        have h0 := PolyBound.le_eval_add ((termBitPoly t₁).add (termBitPoly t₂)) (PolyBound.const 5) M
        rw [PolyBound.eval_const] at h0; exact h0
      have hcP : (termCongrPoly t₁).eval M + (termCongrPoly t₂).eval M ≤ cP.eval M :=
        PolyBound.le_eval_add (termCongrPoly t₁) (termCongrPoly t₂) M
      have ha1 := PolyBound.le_eval_add cP ((PolyBound.const 2000000000).mul w5) M
      have ha2 := PolyBound.le_eval_add
        (cP.add ((PolyBound.const 2000000000).mul w5)) (PolyBound.const 50000) M
      rw [PolyBound.eval_mul, PolyBound.eval_const] at ha1
      rw [PolyBound.eval_const] at ha2
      have hw5Eq : w5.eval M = (wP.eval M * wP.eval M) * ((wP.eval M * wP.eval M) * wP.eval M) := by
        dsimp only [w5]; simp only [PolyBound.eval_mul]
      rw [hw5Eq] at ha1
      have hNLe : N ≤ W1 + W2 + 1 := by
        dsimp only [N]
        have hm : Nat.max W1 W2 ≤ W1 + W2 := Nat.max_le.mpr ⟨Nat.le_add_right W1 W2, Nat.le_add_left W2 W1⟩
        omega
      simp only [Nat.max_self]
      exact Nat.le_trans
        (buss_bitLenMono_arith ((termCongrPoly t₁).eval M) ((termCongrPoly t₂).eval M)
          W1 W2 N (wP.eval M) (cP.eval M) (by omega) (by omega) hcP (by omega))
        (Nat.le_trans (Nat.add_le_add_right ha1 _) ha2))

/-- `Type`-valued computational representation of a `BussBasicAx` derivation, allowing
structural recursion into `GStarBounded 1` without invoking `Classical.choice`. -/
inductive BussBasicAxData (ctx : Nat) : BussForm ctx → Type
  | pv1Eq {φ : PV1QFFormula false ctx} (d : PV1EqAxData ctx φ) :
      BussBasicAxData ctx (ofPV1QF φ)
  | leZero (t : PV1Term false ctx) : BussBasicAxData ctx (.le zeroTerm t)
  | leRefl (t : PV1Term false ctx) : BussBasicAxData ctx (.le t t)
  | leTrans (t₁ t₂ t₃ : PV1Term false ctx) :
      BussBasicAxData ctx (.impl (.conj (.le t₁ t₂) (.le t₂ t₃)) (.le t₁ t₃))
  | leAntisym (t₁ t₂ : PV1Term false ctx) :
      BussBasicAxData ctx (.impl (.conj (.le t₁ t₂) (.le t₂ t₁)) (.eq t₁ t₂))
  | leTotal (t₁ t₂ : PV1Term false ctx) :
      BussBasicAxData ctx (.disj (.le t₁ t₂) (.le t₂ t₁))
  | eqDec (t₁ t₂ : PV1Term false ctx) :
      BussBasicAxData ctx (.disj (.eq t₁ t₂) (.neg (.eq t₁ t₂)))
  | leDec (t₁ t₂ : PV1Term false ctx) :
      BussBasicAxData ctx (.disj (.le t₁ t₂) (.neg (.le t₁ t₂)))
  | halfLe (t : PV1Term false ctx) : BussBasicAxData ctx (.le (halfTerm t) t)
  | leS0 (t : PV1Term false ctx) : BussBasicAxData ctx (.le t (s0Term t))
  | s0LeS1 (t : PV1Term false ctx) : BussBasicAxData ctx (.le (s0Term t) (s1Term t))
  | bitLenLeSelf (t : PV1Term false ctx) : BussBasicAxData ctx (.le (bitLenTerm t) t)
  | bitLenZero : BussBasicAxData ctx (.eq (bitLenTerm zeroTerm) zeroTerm)
  | bitLenMono (t₁ t₂ : PV1Term false ctx) :
      BussBasicAxData ctx (.impl (.le t₁ t₂) (.le (bitLenTerm t₁) (bitLenTerm t₂)))
  | binaryCases (t : PV1Term false ctx) :
      BussBasicAxData ctx (.disj (.eq t zeroTerm)
        (.disj (.eq t (s0Term (halfTerm t))) (.eq t (s1Term (halfTerm t)))))

/-- Choice-free (`[propext, Quot.sound]`) lifting of `BussBasicAx` (`Prop`) into
`Nonempty (BussBasicAxData ctx φ)`. -/
theorem bussBasicAx_to_nonempty_data {ctx : Nat} {φ : BussForm ctx}
    (h : BussBasicAx ctx φ) : Nonempty (BussBasicAxData ctx φ) := by
  cases h with
  | pv1Eq hq =>
      rcases pv1EqAx_to_nonempty_data hq with ⟨d⟩
      exact ⟨.pv1Eq d⟩
  | leZero t => exact ⟨.leZero t⟩
  | leRefl t => exact ⟨.leRefl t⟩
  | leTrans t₁ t₂ t₃ => exact ⟨.leTrans t₁ t₂ t₃⟩
  | leAntisym t₁ t₂ => exact ⟨.leAntisym t₁ t₂⟩
  | leTotal t₁ t₂ => exact ⟨.leTotal t₁ t₂⟩
  | eqDec t₁ t₂ => exact ⟨.eqDec t₁ t₂⟩
  | leDec t₁ t₂ => exact ⟨.leDec t₁ t₂⟩
  | halfLe t => exact ⟨.halfLe t⟩
  | leS0 t => exact ⟨.leS0 t⟩
  | s0LeS1 t => exact ⟨.s0LeS1 t⟩
  | bitLenLeSelf t => exact ⟨.bitLenLeSelf t⟩
  | bitLenZero => exact ⟨.bitLenZero⟩
  | bitLenMono t₁ t₂ => exact ⟨.bitLenMono t₁ t₂⟩
  | binaryCases t => exact ⟨.binaryCases t⟩

/-- Polynomial size bound for compiling any `BussBasicAxData` instance in `G_1^*`. -/
def bussBasicAxPoly {ctx : Nat} {φ : BussForm ctx} : BussBasicAxData ctx φ → PolyBound
  | .pv1Eq d => pv1EqAxPoly d
  | .leZero t => proveLePoly (bussLeZeroBodyPoly t) zeroTerm t
  | .leRefl t => proveLePoly (bussLeReflBodyPoly t) t t
  | .leTrans t₁ t₂ t₃ =>
      impConjLeWrapperPoly (proveLePoly (bussLeTransBodyPoly t₁ t₂ t₃) t₁ t₃) t₁ t₂ t₂ t₃ t₁ t₃
  | .leAntisym t₁ t₂ =>
      impConjLeWrapperPoly (proveEqPoly (bussLeAntisymBodyPoly t₁ t₂) t₁ t₂) t₁ t₂ t₂ t₁ t₁ t₂
  | .leTotal t₁ t₂ => bussLeTotalPoly t₁ t₂
  | .eqDec t₁ t₂ => bussAtomDecPoly t₁ t₂
  | .leDec t₁ t₂ => bussAtomDecPoly t₁ t₂
  | .halfLe t => proveLePoly (bussUnaryOrderBodyPoly t) (halfTerm t) t
  | .leS0 t => proveLePoly (bussUnaryOrderBodyPoly t) t (s0Term t)
  | .s0LeS1 t => proveLePoly (bussUnaryOrderBodyPoly t) (s0Term t) (s1Term t)
  | .bitLenLeSelf t => proveLePoly (bussBitLenLeSelfBodyPoly t) (bitLenTerm t) t
  | .bitLenZero => proveEqPoly (PolyBound.const 10) (bitLenTerm (zeroTerm (ctx := ctx))) zeroTerm
  | .bitLenMono t₁ t₂ =>
      impAtomLePoly (bussBitLenMonoBodyPoly t₁ t₂) t₁ t₂ (bitLenTerm t₁) (bitLenTerm t₂)
  | .binaryCases t => bussBinaryCasesPoly t

/-- Unified `G_1^*` compiler for every `BussBasicAxData` axiom (all 15 `BASIC` schemas). -/
def g1StarB_bussBasicAxData {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    {φ : BussForm ctx} (d : BussBasicAxData ctx φ) (Γ Δ : List QForm) :
    GStarBounded 1 Γ (translateBussFormPol true m env φ :: Δ)
      (polyCost ((bussBasicAxPoly d).eval M) Γ Δ) :=
  match d with
  | .pv1Eq d => g1StarB_pv1EqAxData env hA hM d Γ Δ
  | .leZero t => g1StarB_buss_leZero env hA hM t Γ Δ
  | .leRefl t => g1StarB_buss_leRefl env hA hM t Γ Δ
  | .leTrans t₁ t₂ t₃ => g1StarB_buss_leTrans env hA hM t₁ t₂ t₃ Γ Δ
  | .leAntisym t₁ t₂ => g1StarB_buss_leAntisym env hA hM t₁ t₂ Γ Δ
  | .leTotal t₁ t₂ => g1StarB_buss_leTotal env hA hM t₁ t₂ Γ Δ
  | .eqDec t₁ t₂ => g1StarB_buss_eqDec env hA hM t₁ t₂ Γ Δ
  | .leDec t₁ t₂ => g1StarB_buss_leDec env hA hM t₁ t₂ Γ Δ
  | .halfLe t => g1StarB_buss_halfLe env hA hM t Γ Δ
  | .leS0 t => g1StarB_buss_leS0 env hA hM t Γ Δ
  | .s0LeS1 t => g1StarB_buss_s0LeS1 env hA hM t Γ Δ
  | .bitLenLeSelf t => g1StarB_buss_bitLenLeSelf env hA hM t Γ Δ
  | .bitLenZero => g1StarB_buss_bitLenZero env hA hM Γ Δ
  | .bitLenMono t₁ t₂ => g1StarB_buss_bitLenMono env hA hM t₁ t₂ Γ Δ
  | .binaryCases t => g1StarB_buss_binaryCases env hA hM t Γ Δ

/-! ## Section 2: `qDisj`/`qConj` List Combinators & `Σ^b_0` Polarity Equivalence -/

/-- Pointwise map lifting over `qDisj` in `G_r^*` (size overhead independent of element sizes). -/
def gStarB_qDisj_map {r Pstep : Nat} :
    ∀ (fs gs : List QForm) (hLen : fs.length = gs.length),
      (∀ (k : Nat) (hk : k < fs.length) {Γ' Δ' : List QForm},
        GStarBounded r (fs[k] :: Γ') (gs[k]'(by omega) :: Δ')
          (polyCost Pstep (fs[k] :: Γ') (gs[k]'(by omega) :: Δ'))) →
      ∀ {Γ Δ : List QForm},
        GStarBounded r (qDisj fs :: Γ) (qDisj gs :: Δ)
          (polyCost (fs.length * (Pstep + 8) + 2) (qDisj fs :: Γ) (qDisj gs :: Δ))
  | [], [], _, _, _, _ => (gStarB_botL_poly List.mem_cons_self).mono (polyCost_mono (by omega) _ _)
  | [], _ :: _, hLen, _, _, _ => nomatch hLen
  | _ :: _, [], hLen, _, _, _ => nomatch hLen
  | f :: fs, g :: gs, hLen, hStep, Γ, Δ =>
      let dH := hStep 0 (Nat.zero_lt_succ _) (Γ' := Γ) (Δ' := qDisj gs :: Δ)
      let dT0 := gStarB_qDisj_map fs gs (by simp only [List.length_cons] at hLen; omega)
        (fun k hk => hStep (k + 1) (Nat.succ_lt_succ hk)) (Γ := Γ) (Δ := Δ)
      let dT := gStarB_weakenR_poly g dT0
      let dOrL := gStarB_orL_poly f (qDisj fs) dH dT
      (gStarB_orR_poly2 g (qDisj gs) dOrL).mono
        (polyCost_mono (by simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega) _ _)

/-- Pointwise map lifting over `qConj` in `G_r^*` (size overhead independent of element sizes). -/
def gStarB_qConj_map {r Pstep : Nat} :
    ∀ (fs gs : List QForm) (hLen : fs.length = gs.length),
      (∀ (k : Nat) (hk : k < fs.length) {Γ' Δ' : List QForm},
        GStarBounded r (fs[k] :: Γ') (gs[k]'(by omega) :: Δ')
          (polyCost Pstep (fs[k] :: Γ') (gs[k]'(by omega) :: Δ'))) →
      ∀ {Γ Δ : List QForm},
        GStarBounded r (qConj fs :: Γ) (qConj gs :: Δ)
          (polyCost (fs.length * (Pstep + 8) + 2) (qConj fs :: Γ) (qConj gs :: Δ))
  | [], [], _, _, _, _ => (gStarB_topR_poly List.mem_cons_self).mono (polyCost_mono (by omega) _ _)
  | [], _ :: _, hLen, _, _, _ => nomatch hLen
  | _ :: _, [], hLen, _, _, _ => nomatch hLen
  | f :: fs, g :: gs, hLen, hStep, Γ, Δ =>
      let dH := gStarB_andL_poly2 f (qConj fs)
        (hStep 0 (Nat.zero_lt_succ _) (Γ' := qConj fs :: Γ) (Δ' := Δ))
      let dT0 := gStarB_qConj_map fs gs (by simp only [List.length_cons] at hLen; omega)
        (fun k hk => hStep (k + 1) (Nat.succ_lt_succ hk)) (Γ := Γ) (Δ := Δ)
      let dT := gStarB_andL_poly2 f (qConj fs) (gStarB_weakenL_poly f dT0)
      (gStarB_andR_poly g (qConj gs) dH dT).mono
        (polyCost_mono (by simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega) _ _)

/-- Eliminate `qDisj fs` on the LHS by branching over every `fs[k]`. -/
def gStarB_qDisj_elimL {r Pstep : Nat} {Γ Δ : List QForm} :
    ∀ (fs : List QForm),
      (∀ (k : Nat) (hk : k < fs.length), GStarBounded r (fs[k] :: Γ) Δ (polyCost Pstep (fs[k] :: Γ) Δ)) →
      GStarBounded r (qDisj fs :: Γ) Δ (polyCost (fs.length * (Pstep + 3) + 2) (qDisj fs :: Γ) Δ)
  | [], _ => (gStarB_botL_poly List.mem_cons_self).mono (polyCost_mono (by omega) _ _)
  | f :: fs, hStep =>
      let dH := hStep 0 (Nat.zero_lt_succ _)
      let dT := gStarB_qDisj_elimL fs (fun k hk => hStep (k + 1) (Nat.succ_lt_succ hk))
      (gStarB_orL_poly f (qDisj fs) dH dT).mono
        (polyCost_mono (by simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega) _ _)

/-- Introduce `qDisj fs` on the RHS from any single disjunct `fs[k]`. -/
def gStarB_qDisj_memR {r P : Nat} {Γ Δ : List QForm} :
    ∀ (fs : List QForm) (k : Nat) (hk : k < fs.length),
      GStarBounded r Γ (fs[k] :: Δ) (polyCost P Γ (fs[k] :: Δ)) →
      GStarBounded r Γ (qDisj fs :: Δ) (polyCost (P + 4 * fs.length + 40) Γ (qDisj fs :: Δ))
  | [], _, hk, _ => nomatch hk
  | f :: fs, 0, _, d =>
      let dW : GStarBounded r Γ (f :: qDisj fs :: Δ) (polyCost (P + 36) Γ (f :: qDisj fs :: Δ)) := by
        have hSub : ∀ a ∈ f :: Δ, a ∈ f :: qDisj fs :: Δ := fun a ha => by
          rcases List.mem_cons.mp ha with rfl | h'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h')
        let d0 := d.subsetPoly (K := 0) (Q := 0) (fun _ h => h) hSub
          (by simp only [List.length_cons]; omega)
          (by simp only [seqSize, qListSize]; omega)
        refine d0.mono ?_
        have h1 : polyCost P Γ (f :: Δ) ≤
            P * (Γ.length + (f :: qDisj fs :: Δ).length + (P + 36) + 20) ^ 2 *
              (seqSize Γ (f :: qDisj fs :: Δ) + (P + 36) + 20) := by
          dsimp only [polyCost]
          exact Nat.mul_le_mul
            (Nat.mul_le_mul_left P (Nat.pow_le_pow_left (by simp only [List.length_cons]; omega) 2))
            (by simp only [seqSize, qListSize]; omega)
        have h2 : polyCost (32 + 0 + 0) Γ (f :: qDisj fs :: Δ) ≤
            32 * (Γ.length + (f :: qDisj fs :: Δ).length + (P + 36) + 20) ^ 2 *
              (seqSize Γ (f :: qDisj fs :: Δ) + (P + 36) + 20) := by
          dsimp only [polyCost]
          exact Nat.mul_le_mul (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left (by omega) 2)) (by omega)
        have hSum : (P + 32) * (Γ.length + (f :: qDisj fs :: Δ).length + (P + 36) + 20) ^ 2 *
            (seqSize Γ (f :: qDisj fs :: Δ) + (P + 36) + 20) ≤
            polyCost (P + 36) Γ (f :: qDisj fs :: Δ) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        rw [Nat.add_mul, Nat.add_mul] at hSum
        exact Nat.le_trans (Nat.add_le_add h1 h2) hSum
      (gStarB_orR_poly2 f (qDisj fs) dW).mono (polyCost_mono (by omega) _ _)
  | f :: fs, k + 1, hk, d =>
      let dT := gStarB_qDisj_memR fs k (Nat.lt_of_succ_lt_succ hk) d
      let dW := gStarB_weakenR_poly f dT
      (gStarB_orR_poly2 f (qDisj fs) dW).mono
        (polyCost_mono (by simp only [List.length_cons]; omega) _ _)

/-- Introduce `qConj fs` on the RHS by proving every conjunct `fs[k]`. -/
def gStarB_qConj_introR {r Pstep : Nat} {Γ Δ : List QForm} :
    ∀ (fs : List QForm),
      (∀ (k : Nat) (hk : k < fs.length), GStarBounded r Γ (fs[k] :: Δ) (polyCost Pstep Γ (fs[k] :: Δ))) →
      GStarBounded r Γ (qConj fs :: Δ) (polyCost (fs.length * (Pstep + 3) + 2) Γ (qConj fs :: Δ))
  | [], _ => (gStarB_topR_poly List.mem_cons_self).mono (polyCost_mono (by omega) _ _)
  | f :: fs, hStep =>
      let dH := hStep 0 (Nat.zero_lt_succ _)
      let dT := gStarB_qConj_introR fs (fun k hk => hStep (k + 1) (Nat.succ_lt_succ hk))
      (gStarB_andR_poly f (qConj fs) dH dT).mono
        (polyCost_mono (by simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega) _ _)

/-- Use a single conjunct `fs[k]` from `qConj fs` on the LHS. -/
def gStarB_qConj_memL {r P : Nat} {Γ Δ : List QForm} :
    ∀ (fs : List QForm) (k : Nat) (hk : k < fs.length),
      GStarBounded r (fs[k] :: Γ) Δ (polyCost P (fs[k] :: Γ) Δ) →
      GStarBounded r (qConj fs :: Γ) Δ (polyCost (P + 4 * fs.length + 40) (qConj fs :: Γ) Δ)
  | [], _, hk, _ => nomatch hk
  | f :: fs, 0, _, d =>
      let dW : GStarBounded r (f :: qConj fs :: Γ) Δ (polyCost (P + 36) (f :: qConj fs :: Γ) Δ) := by
        have hSub : ∀ a ∈ f :: Γ, a ∈ f :: qConj fs :: Γ := fun a ha => by
          rcases List.mem_cons.mp ha with rfl | h'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h')
        let d0 := d.subsetPoly (K := 0) (Q := 0) hSub (fun _ h => h)
          (by simp only [List.length_cons]; omega)
          (by simp only [seqSize, qListSize]; omega)
        refine d0.mono ?_
        have h1 : polyCost P (f :: Γ) Δ ≤
            P * ((f :: qConj fs :: Γ).length + Δ.length + (P + 36) + 20) ^ 2 *
              (seqSize (f :: qConj fs :: Γ) Δ + (P + 36) + 20) := by
          dsimp only [polyCost]
          exact Nat.mul_le_mul
            (Nat.mul_le_mul_left P (Nat.pow_le_pow_left (by simp only [List.length_cons]; omega) 2))
            (by simp only [seqSize, qListSize]; omega)
        have h2 : polyCost (32 + 0 + 0) (f :: qConj fs :: Γ) Δ ≤
            32 * ((f :: qConj fs :: Γ).length + Δ.length + (P + 36) + 20) ^ 2 *
              (seqSize (f :: qConj fs :: Γ) Δ + (P + 36) + 20) := by
          dsimp only [polyCost]
          exact Nat.mul_le_mul (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left (by omega) 2)) (by omega)
        have hSum : (P + 32) * ((f :: qConj fs :: Γ).length + Δ.length + (P + 36) + 20) ^ 2 *
            (seqSize (f :: qConj fs :: Γ) Δ + (P + 36) + 20) ≤
            polyCost (P + 36) (f :: qConj fs :: Γ) Δ :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        rw [Nat.add_mul, Nat.add_mul] at hSum
        exact Nat.le_trans (Nat.add_le_add h1 h2) hSum
      (gStarB_andL_poly2 f (qConj fs) dW).mono (polyCost_mono (by omega) _ _)
  | f :: fs, k + 1, hk, d =>
      let dT := gStarB_qConj_memL fs k (Nat.lt_of_succ_lt_succ hk) d
      let dW := gStarB_weakenL_poly f dT
      (gStarB_andL_poly2 f (qConj fs) dW).mono
        (polyCost_mono (by simp only [List.length_cons]; omega) _ _)

/-- Polynomial envelope for `g1StarB_sigma0b_pol_equiv`. -/
def polEquivPoly {ctx : Nat} : BussForm ctx → PolyBound
  | .bot | .top => PolyBound.const 5
  | .eq t₁ t₂ | .le t₁ t₂ =>
      ((PolyBound.const 1200000).mul ((atomCircuitPoly t₁ t₂).add (PolyBound.const 1))).add
        (PolyBound.const 10000)
  | .neg φ => (polEquivPoly φ).add (PolyBound.const 10)
  | .conj φ ψ | .disj φ ψ | .impl φ ψ =>
      ((polEquivPoly φ).add (polEquivPoly ψ)).add (PolyBound.const 20)
  | .exSharp t φ | .allSharp t φ =>
      let pW := termBitPoly t
      let pEnv := pW.max PolyBound.id
      let pG := (((PolyBound.const 1200000).mul
        ((atomCircuitPoly (.var 0) (bitLenTerm (t.rename Fin.succ))).add (PolyBound.const 1))).add
        (PolyBound.const 10000)).comp pEnv
      let pB := (polEquivPoly φ).comp pEnv
      ((pW.add (PolyBound.const 1)).mul ((pG.add pB).add (PolyBound.const 30))).add (PolyBound.const 10)
  | .exB _ _ | .allB _ _ => PolyBound.const 1

/-- Pure arithmetic bound for atomic circuit polarity equivalence. -/
private theorem atom_pol_equiv_arith (cs ml A : Nat) (hcs : cs ≤ A) (hml : ml ≤ 1) :
    5200 * (cs + 1) * (120 * ml + 75) + 5200 ≤
      (1200000 + 1) * (A + (1 + 1)) + (10000 + 1) ∧
    100 * (cs + 1) * (2 * ml + 20) + 200 ≤
      (1200000 + 1) * (A + (1 + 1)) + (10000 + 1) := by
  have h1 : (cs + 1) * (120 * ml + 75) ≤ (A + 2) * 195 :=
    Nat.mul_le_mul (by omega) (by omega)
  have h1' : 5200 * (cs + 1) * (120 * ml + 75) ≤ 1014000 * (A + 2) := by
    rw [Nat.mul_assoc 5200]
    have hm := Nat.mul_le_mul_left 5200 h1
    have hRe : 5200 * ((A + 2) * 195) = 1014000 * (A + 2) := by
      rw [Nat.mul_left_comm 5200 (A + 2) 195, Nat.mul_comm (A + 2)]
    rw [hRe] at hm; exact hm
  have h2 : (cs + 1) * (2 * ml + 20) ≤ (A + 2) * 22 :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2' : 100 * (cs + 1) * (2 * ml + 20) ≤ 2200 * (A + 2) := by
    rw [Nat.mul_assoc 100]
    have hm := Nat.mul_le_mul_left 100 h2
    have hRe : 100 * ((A + 2) * 22) = 2200 * (A + 2) := by
      rw [Nat.mul_left_comm 100 (A + 2) 22, Nat.mul_comm (A + 2)]
    rw [hRe] at hm; exact hm
  have hR1 : 1014000 * (A + 2) ≤ (1200000 + 1) * (A + (1 + 1)) :=
    Nat.mul_le_mul_right (A + 2) (by decide)
  have hR2 : 2200 * (A + 2) ≤ (1200000 + 1) * (A + (1 + 1)) :=
    Nat.mul_le_mul_right (A + 2) (by decide)
  omega

/-- Bidirectional polarity equivalence in `G_1^*` for atomic `.le` (`translateLePol`). -/
private def g1StarB_translateLePol_equiv {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M) (t₁ t₂ : PV1Term false ctx) {Γ Δ : List QForm} :
    GStarBounded 1 (translateLePol true m env t₁ t₂ :: Γ) (translateLePol false m env t₁ t₂ :: Δ)
      (polyCost ((((PolyBound.const 1200000).mul ((atomCircuitPoly t₁ t₂).add (PolyBound.const 1))).add
        (PolyBound.const 10000)).eval M)
        (translateLePol true m env t₁ t₂ :: Γ) (translateLePol false m env t₁ t₂ :: Δ)) ×
    GStarBounded 1 (translateLePol false m env t₁ t₂ :: Γ) (translateLePol true m env t₁ t₂ :: Δ)
      (polyCost ((((PolyBound.const 1200000).mul ((atomCircuitPoly t₁ t₂).add (PolyBound.const 1))).add
        (PolyBound.const 10000)).eval M)
        (translateLePol false m env t₁ t₂ :: Γ) (translateLePol true m env t₁ t₂ :: Δ)) := by
  have hspec := compileLeCircuit_spec (fun _ => false) m env (fun i => bitVecQFree_of_atom (hA i)) t₁ t₂
  have hcs : (compileLeCircuit m env t₁ t₂).1.size ≤ (atomCircuitPoly t₁ t₂).eval M :=
    Nat.le_trans hspec.2.1 (PolyBound.eval_mono _ hM)
  have hml : (compileLeCircuit m env t₁ t₂).1.maxLeafSize ≤ 1 :=
    Nat.le_trans hspec.2.2.2.2.1 (envMaxQSize_of_atom m env hA)
  have ha1 := PolyBound.le_eval_add (atomCircuitPoly t₁ t₂) (PolyBound.const 1) M
  have ha2 := PolyBound.le_eval_add
    ((PolyBound.const 1200000).mul ((atomCircuitPoly t₁ t₂).add (PolyBound.const 1)))
    (PolyBound.const 10000) M
  rw [PolyBound.eval_const] at ha1
  rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_const] at ha2
  have hEnv := atom_pol_equiv_arith _ _ _ hcs hml
  have hB : (1200000 + 1) * ((atomCircuitPoly t₁ t₂).eval M + (1 + 1)) + (10000 + 1) ≤
      (((PolyBound.const 1200000).mul ((atomCircuitPoly t₁ t₂).add (PolyBound.const 1))).add
        (PolyBound.const 10000)).eval M :=
    Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ ha1) _) ha2
  exact ⟨(g1StarB_circuitSigma_to_Pi_poly (compileLeCircuit m env t₁ t₂).1
      (compileLeCircuit m env t₁ t₂).2 Γ Δ hspec.1 hspec.2.2.1).mono
      (polyCost_mono (Nat.le_trans hEnv.1 hB) _ _),
    (g1StarB_circuitPi_to_Sigma_poly (compileLeCircuit m env t₁ t₂).1
      (compileLeCircuit m env t₁ t₂).2 Γ Δ hspec.1 hspec.2.2.1).mono
      (polyCost_mono (Nat.le_trans hEnv.2 hB) _ _)⟩

/-- **Bidirectional Polarity Equivalence for `Σ^b_0` Formulas (`g1StarB_sigma0b_pol_equiv`):**
For every sharply bounded formula `φ` (`IsSigma0b φ = true`), `translateBussFormPol true m env φ`
(`Σ^q_1`) and `translateBussFormPol false m env φ` (`Π^q_1`) are mutually provable in `G_1^*` in
uniform polynomial size `(polEquivPoly φ).eval M`. -/
def g1StarB_sigma0b_pol_equiv {ctx : Nat} (φ : BussForm ctx) :
    IsSigma0b φ = true →
    ∀ {m : Fin ctx → Nat} (env : ∀ i : Fin ctx, BitVecQ (m i)) (_hA : ∀ i, BitVecAtom (env i))
      {M : Nat} (_hM : maxBitBound m ≤ M) {Γ Δ : List QForm},
      GStarBounded 1 (translateBussFormPol true m env φ :: Γ)
        (translateBussFormPol false m env φ :: Δ)
        (polyCost ((polEquivPoly φ).eval M) (translateBussFormPol true m env φ :: Γ)
          (translateBussFormPol false m env φ :: Δ)) ×
      GStarBounded 1 (translateBussFormPol false m env φ :: Γ)
        (translateBussFormPol true m env φ :: Δ)
        (polyCost ((polEquivPoly φ).eval M) (translateBussFormPol false m env φ :: Γ)
          (translateBussFormPol true m env φ :: Δ)) :=
  match φ with
  | .bot => fun _ _ _ _ _ _ _ =>
      ⟨(gStarB_botL_poly List.mem_cons_self).mono
          (polyCost_mono (by rw [polEquivPoly, PolyBound.eval_const]; omega) _ _),
       (gStarB_botL_poly List.mem_cons_self).mono
          (polyCost_mono (by rw [polEquivPoly, PolyBound.eval_const]; omega) _ _)⟩
  | .top => fun _ _ _ _ _ _ _ =>
      ⟨(gStarB_topR_poly List.mem_cons_self).mono
          (polyCost_mono (by rw [polEquivPoly, PolyBound.eval_const]; omega) _ _),
       (gStarB_topR_poly List.mem_cons_self).mono
          (polyCost_mono (by rw [polEquivPoly, PolyBound.eval_const]; omega) _ _)⟩
  | .eq t₁ t₂ => fun _ {m} env hA {M} hM {Γ Δ} => by
      have hspec := compileEqCircuit_spec (fun _ => false) m env (fun i => bitVecQFree_of_atom (hA i)) t₁ t₂
      have hcs : (compileEqCircuit m env t₁ t₂).1.size ≤ (atomCircuitPoly t₁ t₂).eval M :=
        Nat.le_trans hspec.2.1 (PolyBound.eval_mono _ hM)
      have hml : (compileEqCircuit m env t₁ t₂).1.maxLeafSize ≤ 1 :=
        Nat.le_trans hspec.2.2.2.2.1 (envMaxQSize_of_atom m env hA)
      have ha1 := PolyBound.le_eval_add (atomCircuitPoly t₁ t₂) (PolyBound.const 1) M
      have ha2 := PolyBound.le_eval_add
        ((PolyBound.const 1200000).mul ((atomCircuitPoly t₁ t₂).add (PolyBound.const 1)))
        (PolyBound.const 10000) M
      rw [PolyBound.eval_const] at ha1
      rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_const] at ha2
      have hEnv := atom_pol_equiv_arith _ _ _ hcs hml
      have hB : (1200000 + 1) * ((atomCircuitPoly t₁ t₂).eval M + (1 + 1)) + (10000 + 1) ≤
          (polEquivPoly (.eq t₁ t₂)).eval M :=
        Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ ha1) _) ha2
      exact ⟨(g1StarB_circuitSigma_to_Pi_poly (compileEqCircuit m env t₁ t₂).1
          (compileEqCircuit m env t₁ t₂).2 Γ Δ hspec.1 hspec.2.2.1).mono
          (polyCost_mono (Nat.le_trans hEnv.1 hB) _ _),
        (g1StarB_circuitPi_to_Sigma_poly (compileEqCircuit m env t₁ t₂).1
          (compileEqCircuit m env t₁ t₂).2 Γ Δ hspec.1 hspec.2.2.1).mono
          (polyCost_mono (Nat.le_trans hEnv.2 hB) _ _)⟩
  | .le t₁ t₂ => fun _ {_} env hA {_} hM => g1StarB_translateLePol_equiv env hA hM t₁ t₂
  | .neg ψ => fun h0 {m} env hA {M} hM {Γ Δ} => by
      have hBound : (polEquivPoly ψ).eval M + 6 ≤ (polEquivPoly (.neg ψ)).eval M := by
        have ha := PolyBound.le_eval_add (polEquivPoly ψ) (PolyBound.const 10) M
        rw [PolyBound.eval_const] at ha; exact Nat.le_trans (by omega) ha
      let ih := g1StarB_sigma0b_pol_equiv ψ h0 env hA hM (Γ := Γ) (Δ := Δ)
      let dTF := gStarB_negR_poly (translateBussFormPol true m env ψ)
        (gStarB_exchangeL0 _ _
          (gStarB_negL_poly (translateBussFormPol false m env ψ) ih.1))
      let dFT := gStarB_negR_poly (translateBussFormPol false m env ψ)
        (gStarB_exchangeL0 _ _
          (gStarB_negL_poly (translateBussFormPol true m env ψ) ih.2))
      exact ⟨dTF.mono (polyCost_mono hBound _ _), dFT.mono (polyCost_mono hBound _ _)⟩
  | .conj ψ₁ ψ₂ => fun h0 {m} env hA {M} hM {Γ Δ} => by
      have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h0
      have hBound : (polEquivPoly ψ₁).eval M + (polEquivPoly ψ₂).eval M + 8 ≤
          (polEquivPoly (.conj ψ₁ ψ₂)).eval M := by
        have ha1 := PolyBound.le_eval_add (polEquivPoly ψ₁) (polEquivPoly ψ₂) M
        have ha2 := PolyBound.le_eval_add ((polEquivPoly ψ₁).add (polEquivPoly ψ₂)) (PolyBound.const 20) M
        rw [PolyBound.eval_const] at ha2; exact Nat.le_trans (by omega) (Nat.le_trans (Nat.add_le_add_right ha1 _) ha2)
      let dTF := gStarB_andL_poly2 (translateBussFormPol true m env ψ₁) (translateBussFormPol true m env ψ₂)
        (gStarB_andR_poly (translateBussFormPol false m env ψ₁) (translateBussFormPol false m env ψ₂)
          (g1StarB_sigma0b_pol_equiv ψ₁ h1 env hA hM (Γ := translateBussFormPol true m env ψ₂ :: Γ) (Δ := Δ)).1
          (gStarB_weakenL_poly (translateBussFormPol true m env ψ₁)
            (g1StarB_sigma0b_pol_equiv ψ₂ h2 env hA hM (Γ := Γ) (Δ := Δ)).1))
      let dFT := gStarB_andL_poly2 (translateBussFormPol false m env ψ₁) (translateBussFormPol false m env ψ₂)
        (gStarB_andR_poly (translateBussFormPol true m env ψ₁) (translateBussFormPol true m env ψ₂)
          (g1StarB_sigma0b_pol_equiv ψ₁ h1 env hA hM (Γ := translateBussFormPol false m env ψ₂ :: Γ) (Δ := Δ)).2
          (gStarB_weakenL_poly (translateBussFormPol false m env ψ₁)
            (g1StarB_sigma0b_pol_equiv ψ₂ h2 env hA hM (Γ := Γ) (Δ := Δ)).2))
      exact ⟨dTF.mono (polyCost_mono (by omega) _ _), dFT.mono (polyCost_mono (by omega) _ _)⟩
  | .disj ψ₁ ψ₂ => fun h0 {m} env hA {M} hM {Γ Δ} => by
      have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h0
      have hBound : (polEquivPoly ψ₁).eval M + (polEquivPoly ψ₂).eval M + 8 ≤
          (polEquivPoly (.disj ψ₁ ψ₂)).eval M := by
        have ha1 := PolyBound.le_eval_add (polEquivPoly ψ₁) (polEquivPoly ψ₂) M
        have ha2 := PolyBound.le_eval_add ((polEquivPoly ψ₁).add (polEquivPoly ψ₂)) (PolyBound.const 20) M
        rw [PolyBound.eval_const] at ha2; exact Nat.le_trans (by omega) (Nat.le_trans (Nat.add_le_add_right ha1 _) ha2)
      let dTF := gStarB_orR_poly2 (translateBussFormPol false m env ψ₁) (translateBussFormPol false m env ψ₂)
        (gStarB_orL_poly (translateBussFormPol true m env ψ₁) (translateBussFormPol true m env ψ₂)
          (g1StarB_sigma0b_pol_equiv ψ₁ h1 env hA hM (Γ := Γ) (Δ := translateBussFormPol false m env ψ₂ :: Δ)).1
          (gStarB_weakenR_poly (translateBussFormPol false m env ψ₁)
            (g1StarB_sigma0b_pol_equiv ψ₂ h2 env hA hM (Γ := Γ) (Δ := Δ)).1))
      let dFT := gStarB_orR_poly2 (translateBussFormPol true m env ψ₁) (translateBussFormPol true m env ψ₂)
        (gStarB_orL_poly (translateBussFormPol false m env ψ₁) (translateBussFormPol false m env ψ₂)
          (g1StarB_sigma0b_pol_equiv ψ₁ h1 env hA hM (Γ := Γ) (Δ := translateBussFormPol true m env ψ₂ :: Δ)).2
          (gStarB_weakenR_poly (translateBussFormPol true m env ψ₁)
            (g1StarB_sigma0b_pol_equiv ψ₂ h2 env hA hM (Γ := Γ) (Δ := Δ)).2))
      exact ⟨dTF.mono (polyCost_mono (by omega) _ _), dFT.mono (polyCost_mono (by omega) _ _)⟩
  | .impl ψ₁ ψ₂ => fun h0 {m} env hA {M} hM {Γ Δ} => by
      have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h0
      have hBound : (polEquivPoly ψ₁).eval M + (polEquivPoly ψ₂).eval M + 10 ≤
          (polEquivPoly (.impl ψ₁ ψ₂)).eval M := by
        have ha1 := PolyBound.le_eval_add (polEquivPoly ψ₁) (polEquivPoly ψ₂) M
        have ha2 := PolyBound.le_eval_add ((polEquivPoly ψ₁).add (polEquivPoly ψ₂)) (PolyBound.const 20) M
        rw [PolyBound.eval_const] at ha2; exact Nat.le_trans (by omega) (Nat.le_trans (Nat.add_le_add_right ha1 _) ha2)
      let dTF := gStarB_impR_poly2 (translateBussFormPol true m env ψ₁) (translateBussFormPol false m env ψ₂)
        (gStarB_exchangeL0 _ _
          (gStarB_impL_poly (translateBussFormPol false m env ψ₁) (translateBussFormPol true m env ψ₂)
            (g1StarB_sigma0b_pol_equiv ψ₁ h1 env hA hM (Γ := Γ) (Δ := translateBussFormPol false m env ψ₂ :: Δ)).1
            (g1StarB_sigma0b_pol_equiv ψ₂ h2 env hA hM (Γ := translateBussFormPol true m env ψ₁ :: Γ) (Δ := Δ)).1))
      let dFT := gStarB_impR_poly2 (translateBussFormPol false m env ψ₁) (translateBussFormPol true m env ψ₂)
        (gStarB_exchangeL0 _ _
          (gStarB_impL_poly (translateBussFormPol true m env ψ₁) (translateBussFormPol false m env ψ₂)
            (g1StarB_sigma0b_pol_equiv ψ₁ h1 env hA hM (Γ := Γ) (Δ := translateBussFormPol true m env ψ₂ :: Δ)).2
            (g1StarB_sigma0b_pol_equiv ψ₂ h2 env hA hM (Γ := translateBussFormPol false m env ψ₁ :: Γ) (Δ := Δ)).2))
      exact ⟨dTF.mono (polyCost_mono (by omega) _ _), dFT.mono (polyCost_mono (by omega) _ _)⟩
  | .exSharp t ψ => fun h0 {m} env hA {M} hM {Γ Δ} => by
      let W := termWidth m t
      let Wy := bitLen W
      let pW := termBitPoly t
      let pEnv := pW.max PolyBound.id
      let M' := pEnv.eval M
      have hW : W ≤ pW.eval M := Nat.le_trans (termWidth_le_poly m t) (PolyBound.eval_mono _ hM)
      have hMEnv : maxBitBound (consBounds Wy m) ≤ M' := by
        have h1 : Wy ≤ pW.eval M := Nat.le_trans (bitLen_le_self W) hW
        have h2 : pW.eval M ≤ M' := PolyBound.le_eval_max_left pW PolyBound.id M
        have h3 : M ≤ M' := by
          have h := PolyBound.le_eval_max_right pW PolyBound.id M
          rw [PolyBound.eval_id] at h; exact Nat.le_trans (Nat.le_succ M) h
        exact Nat.max_le.mpr ⟨Nat.le_trans h1 h2, Nat.le_trans hM h3⟩
      let pG := ((PolyBound.const 1200000).mul
        ((atomCircuitPoly (.var 0) (bitLenTerm (t.rename Fin.succ))).add (PolyBound.const 1))).add
        (PolyBound.const 10000)
      let Pstep := pG.eval M' + (polEquivPoly ψ).eval M' + 8
      have hBound : (W + 1) * (Pstep + 8) + 2 ≤ (polEquivPoly (.exSharp t ψ)).eval M := by
        have hW1 : W + 1 ≤ (pW.add (PolyBound.const 1)).eval M := by
          have h := PolyBound.le_eval_add pW (PolyBound.const 1) M
          rw [PolyBound.eval_const] at h; omega
        have hB1 : pG.eval M' + (polEquivPoly ψ).eval M' ≤
            ((pG.comp pEnv).add ((polEquivPoly ψ).comp pEnv)).eval M :=
          Nat.le_trans (Nat.add_le_add (PolyBound.le_eval_comp pG pEnv M)
            (PolyBound.le_eval_comp (polEquivPoly ψ) pEnv M))
            (PolyBound.le_eval_add (pG.comp pEnv) ((polEquivPoly ψ).comp pEnv) M)
        have hB2 : Pstep + 8 ≤
            (((pG.comp pEnv).add ((polEquivPoly ψ).comp pEnv)).add (PolyBound.const 30)).eval M := by
          have h := PolyBound.le_eval_add
            ((pG.comp pEnv).add ((polEquivPoly ψ).comp pEnv)) (PolyBound.const 30) M
          rw [PolyBound.eval_const] at h; dsimp only [Pstep]; omega
        have hMul : (W + 1) * (Pstep + 8) ≤
            ((pW.add (PolyBound.const 1)).mul (((pG.comp pEnv).add ((polEquivPoly ψ).comp pEnv)).add
              (PolyBound.const 30))).eval M := by
          rw [PolyBound.eval_mul]; exact Nat.mul_le_mul hW1 hB2
        have hOut := PolyBound.le_eval_add
          ((pW.add (PolyBound.const 1)).mul (((pG.comp pEnv).add ((polEquivPoly ψ).comp pEnv)).add
            (PolyBound.const 30))) (PolyBound.const 10) M
        rw [PolyBound.eval_const] at hOut
        exact Nat.le_trans (by omega : (W + 1) * (Pstep + 8) + 2 ≤
          ((pW.add (PolyBound.const 1)).mul (((pG.comp pEnv).add ((polEquivPoly ψ).comp pEnv)).add
            (PolyBound.const 30))).eval M + (10 + 1)) hOut
      let mkY : Bool → Nat → QForm := fun pol y =>
        let mY := consBounds Wy m
        let envY := consBitVec (bvConst Wy y) env
        .and (translateLePol pol mY envY (.var 0) (bitLenTerm (t.rename Fin.succ)))
          (translateBussFormPol pol mY envY ψ)
      let fsT := (List.range (W + 1)).map (mkY true)
      let fsF := (List.range (W + 1)).map (mkY false)
      have hLenT : fsT.length = W + 1 := by simp only [fsT, List.length_map, List.length_range]
      have hLenF : fsF.length = W + 1 := by simp only [fsF, List.length_map, List.length_range]
      have hStepTF : ∀ k (hk : k < fsT.length) {Γ' Δ' : List QForm},
          GStarBounded 1 (fsT[k] :: Γ') (fsF[k]'(by omega) :: Δ')
            (polyCost Pstep (fsT[k] :: Γ') (fsF[k]'(by omega) :: Δ')) := fun k hk {Γ' Δ'} => by
        have hEqT : fsT[k] = mkY true k := by simp [fsT]
        have hEqF : fsF[k]'(by omega) = mkY false k := by simp [fsF]
        rw [hEqT, hEqF]
        let envY := consBitVec (bvConst Wy k) env
        have hAY : ∀ i, BitVecAtom (envY i) := fun i => by
          cases i using Fin.cases with
          | zero => exact bitVecAtom_bvConst Wy k
          | succ j => exact hA j
        let dG := (g1StarB_translateLePol_equiv envY hAY hMEnv (.var 0) (bitLenTerm (t.rename Fin.succ))
          (Γ := translateBussFormPol true (consBounds Wy m) envY ψ :: Γ') (Δ := Δ')).1
        let dB := gStarB_weakenL_poly
          (translateLePol true (consBounds Wy m) envY (.var 0) (bitLenTerm (t.rename Fin.succ)))
          (g1StarB_sigma0b_pol_equiv ψ h0 envY hAY hMEnv (Γ := Γ') (Δ := Δ')).1
        exact (gStarB_andL_poly2 _ _ (gStarB_andR_poly _ _ dG dB)).mono
          (polyCost_mono (by dsimp only [Pstep, pG]; omega) _ _)
      have hStepFT : ∀ k (hk : k < fsF.length) {Γ' Δ' : List QForm},
          GStarBounded 1 (fsF[k] :: Γ') (fsT[k]'(by omega) :: Δ')
            (polyCost Pstep (fsF[k] :: Γ') (fsT[k]'(by omega) :: Δ')) := fun k hk {Γ' Δ'} => by
        have hEqF : fsF[k] = mkY false k := by simp [fsF]
        have hEqT : fsT[k]'(by omega) = mkY true k := by simp [fsT]
        rw [hEqF, hEqT]
        let envY := consBitVec (bvConst Wy k) env
        have hAY : ∀ i, BitVecAtom (envY i) := fun i => by
          cases i using Fin.cases with
          | zero => exact bitVecAtom_bvConst Wy k
          | succ j => exact hA j
        let dG := (g1StarB_translateLePol_equiv envY hAY hMEnv (.var 0) (bitLenTerm (t.rename Fin.succ))
          (Γ := translateBussFormPol false (consBounds Wy m) envY ψ :: Γ') (Δ := Δ')).2
        let dB := gStarB_weakenL_poly
          (translateLePol false (consBounds Wy m) envY (.var 0) (bitLenTerm (t.rename Fin.succ)))
          (g1StarB_sigma0b_pol_equiv ψ h0 envY hAY hMEnv (Γ := Γ') (Δ := Δ')).2
        exact (gStarB_andL_poly2 _ _ (gStarB_andR_poly _ _ dG dB)).mono
          (polyCost_mono (by dsimp only [Pstep, pG]; omega) _ _)
      exact ⟨(gStarB_qDisj_map fsT fsF (by omega) hStepTF (Γ := Γ) (Δ := Δ)).mono
          (polyCost_mono (by rw [hLenT]; exact hBound) _ _),
        (gStarB_qDisj_map fsF fsT (by omega) hStepFT (Γ := Γ) (Δ := Δ)).mono
          (polyCost_mono (by rw [hLenF]; exact hBound) _ _)⟩
  | .allSharp t ψ => fun h0 {m} env hA {M} hM {Γ Δ} => by
      let W := termWidth m t
      let Wy := bitLen W
      let pW := termBitPoly t
      let pEnv := pW.max PolyBound.id
      let M' := pEnv.eval M
      have hW : W ≤ pW.eval M := Nat.le_trans (termWidth_le_poly m t) (PolyBound.eval_mono _ hM)
      have hMEnv : maxBitBound (consBounds Wy m) ≤ M' := by
        have h1 : Wy ≤ pW.eval M := Nat.le_trans (bitLen_le_self W) hW
        have h2 : pW.eval M ≤ M' := PolyBound.le_eval_max_left pW PolyBound.id M
        have h3 : M ≤ M' := by
          have h := PolyBound.le_eval_max_right pW PolyBound.id M
          rw [PolyBound.eval_id] at h; exact Nat.le_trans (Nat.le_succ M) h
        exact Nat.max_le.mpr ⟨Nat.le_trans h1 h2, Nat.le_trans hM h3⟩
      let pG := ((PolyBound.const 1200000).mul
        ((atomCircuitPoly (.var 0) (bitLenTerm (t.rename Fin.succ))).add (PolyBound.const 1))).add
        (PolyBound.const 10000)
      let Pstep := pG.eval M' + (polEquivPoly ψ).eval M' + 10
      have hBound : (W + 1) * (Pstep + 8) + 2 ≤ (polEquivPoly (.allSharp t ψ)).eval M := by
        have hW1 : W + 1 ≤ (pW.add (PolyBound.const 1)).eval M := by
          have h := PolyBound.le_eval_add pW (PolyBound.const 1) M
          rw [PolyBound.eval_const] at h; omega
        have hB1 : pG.eval M' + (polEquivPoly ψ).eval M' ≤
            ((pG.comp pEnv).add ((polEquivPoly ψ).comp pEnv)).eval M :=
          Nat.le_trans (Nat.add_le_add (PolyBound.le_eval_comp pG pEnv M)
            (PolyBound.le_eval_comp (polEquivPoly ψ) pEnv M))
            (PolyBound.le_eval_add (pG.comp pEnv) ((polEquivPoly ψ).comp pEnv) M)
        have hB2 : Pstep + 8 ≤
            (((pG.comp pEnv).add ((polEquivPoly ψ).comp pEnv)).add (PolyBound.const 30)).eval M := by
          have h := PolyBound.le_eval_add
            ((pG.comp pEnv).add ((polEquivPoly ψ).comp pEnv)) (PolyBound.const 30) M
          rw [PolyBound.eval_const] at h; dsimp only [Pstep]; omega
        have hMul : (W + 1) * (Pstep + 8) ≤
            ((pW.add (PolyBound.const 1)).mul (((pG.comp pEnv).add ((polEquivPoly ψ).comp pEnv)).add
              (PolyBound.const 30))).eval M := by
          rw [PolyBound.eval_mul]; exact Nat.mul_le_mul hW1 hB2
        have hOut := PolyBound.le_eval_add
          ((pW.add (PolyBound.const 1)).mul (((pG.comp pEnv).add ((polEquivPoly ψ).comp pEnv)).add
            (PolyBound.const 30))) (PolyBound.const 10) M
        rw [PolyBound.eval_const] at hOut
        exact Nat.le_trans (by omega : (W + 1) * (Pstep + 8) + 2 ≤
          ((pW.add (PolyBound.const 1)).mul (((pG.comp pEnv).add ((polEquivPoly ψ).comp pEnv)).add
            (PolyBound.const 30))).eval M + (10 + 1)) hOut
      let mkY : Bool → Nat → QForm := fun pol y =>
        let mY := consBounds Wy m
        let envY := consBitVec (bvConst Wy y) env
        .imp (translateLePol (!pol) mY envY (.var 0) (bitLenTerm (t.rename Fin.succ)))
          (translateBussFormPol pol mY envY ψ)
      let fsT := (List.range (W + 1)).map (mkY true)
      let fsF := (List.range (W + 1)).map (mkY false)
      have hLenT : fsT.length = W + 1 := by simp only [fsT, List.length_map, List.length_range]
      have hLenF : fsF.length = W + 1 := by simp only [fsF, List.length_map, List.length_range]
      have hStepTF : ∀ k (hk : k < fsT.length) {Γ' Δ' : List QForm},
          GStarBounded 1 (fsT[k] :: Γ') (fsF[k]'(by omega) :: Δ')
            (polyCost Pstep (fsT[k] :: Γ') (fsF[k]'(by omega) :: Δ')) := fun k hk {Γ' Δ'} => by
        have hEqT : fsT[k] = mkY true k := by simp [fsT]
        have hEqF : fsF[k]'(by omega) = mkY false k := by simp [fsF]
        rw [hEqT, hEqF]
        let envY := consBitVec (bvConst Wy k) env
        have hAY : ∀ i, BitVecAtom (envY i) := fun i => by
          cases i using Fin.cases with
          | zero => exact bitVecAtom_bvConst Wy k
          | succ j => exact hA j
        let dG := (g1StarB_translateLePol_equiv envY hAY hMEnv (.var 0) (bitLenTerm (t.rename Fin.succ))
          (Γ := Γ') (Δ := translateBussFormPol false (consBounds Wy m) envY ψ :: Δ')).1
        let dB := (g1StarB_sigma0b_pol_equiv ψ h0 envY hAY hMEnv
          (Γ := translateLePol true (consBounds Wy m) envY (.var 0) (bitLenTerm (t.rename Fin.succ)) :: Γ')
          (Δ := Δ')).1
        exact (gStarB_impR_poly2 _ _ (gStarB_exchangeL0 _ _ (gStarB_impL_poly _ _ dG dB))).mono
          (polyCost_mono (by dsimp only [Pstep, pG]; omega) _ _)
      have hStepFT : ∀ k (hk : k < fsF.length) {Γ' Δ' : List QForm},
          GStarBounded 1 (fsF[k] :: Γ') (fsT[k]'(by omega) :: Δ')
            (polyCost Pstep (fsF[k] :: Γ') (fsT[k]'(by omega) :: Δ')) := fun k hk {Γ' Δ'} => by
        have hEqF : fsF[k] = mkY false k := by simp [fsF]
        have hEqT : fsT[k]'(by omega) = mkY true k := by simp [fsT]
        rw [hEqF, hEqT]
        let envY := consBitVec (bvConst Wy k) env
        have hAY : ∀ i, BitVecAtom (envY i) := fun i => by
          cases i using Fin.cases with
          | zero => exact bitVecAtom_bvConst Wy k
          | succ j => exact hA j
        let dG := (g1StarB_translateLePol_equiv envY hAY hMEnv (.var 0) (bitLenTerm (t.rename Fin.succ))
          (Γ := Γ') (Δ := translateBussFormPol true (consBounds Wy m) envY ψ :: Δ')).2
        let dB := (g1StarB_sigma0b_pol_equiv ψ h0 envY hAY hMEnv
          (Γ := translateLePol false (consBounds Wy m) envY (.var 0) (bitLenTerm (t.rename Fin.succ)) :: Γ')
          (Δ := Δ')).2
        exact (gStarB_impR_poly2 _ _ (gStarB_exchangeL0 _ _ (gStarB_impL_poly _ _ dG dB))).mono
          (polyCost_mono (by dsimp only [Pstep, pG]; omega) _ _)
      exact ⟨(gStarB_qConj_map fsT fsF (by omega) hStepTF (Γ := Γ) (Δ := Δ)).mono
          (polyCost_mono (by rw [hLenT]; exact hBound) _ _),
        (gStarB_qConj_map fsF fsT (by omega) hStepFT (Γ := Γ) (Δ := Δ)).mono
          (polyCost_mono (by rw [hLenF]; exact hBound) _ _)⟩
  | .exB _ _ => fun h0 => nomatch h0
  | .allB _ _ => fun h0 => nomatch h0

/-! ## Section 3: Closed Constant Evaluation, `|x| ≤ W`, & Bounded Constant Case-Split -/

/-- Structural `G_0^*` decision procedure for every closed quantifier-free formula `A`: proves
`Γ ⊢ A :: Δ` when `qEval (fun _ => false) A = true` and `A :: Γ ⊢ Δ` when `false`, in linear
`polyCost (4 * qSize A + 2)`. -/
def g0StarB_closed_qfree_eval :
    ∀ (A : QForm), IsQFree A = true → (∀ v, usesVarQ v A = false) →
      ∀ {Γ Δ : List QForm},
        (qEval (fun _ => false) A = true →
          GStarBounded 0 Γ (A :: Δ) (polyCost (4 * qSize A + 2) Γ (A :: Δ))) ×
        (qEval (fun _ => false) A = false →
          GStarBounded 0 (A :: Γ) Δ (polyCost (4 * qSize A + 2) (A :: Γ) Δ))
  | .bot, _, _, _, _ =>
      ⟨(fun h => nomatch h),
       (fun _ => (gStarB_botL_poly List.mem_cons_self).mono (polyCost_mono (by simp [qSize]) _ _))⟩
  | .top, _, _, _, _ =>
      ⟨(fun _ => (gStarB_topR_poly List.mem_cons_self).mono (polyCost_mono (by simp [qSize]) _ _)),
       (fun h => nomatch h)⟩
  | .fvar v, _, hCl, _, _ => by
      have h := hCl v; simp [usesVarQ] at h
  | .bvar _, hQF, _, _, _ => by simp [IsQFree, lcQ] at hQF
  | .ex _, hQF, _, _, _ => by simp [IsQFree, noQuant] at hQF
  | .all _, hQF, _, _, _ => by simp [IsQFree, noQuant] at hQF
  | .neg A, hQF, hCl, Γ, Δ => by
      have hQFA : IsQFree A = true := by simpa [IsQFree, noQuant, lcQ] using hQF
      have hClA : ∀ v, usesVarQ v A = false := fun v => by simpa [usesVarQ] using hCl v
      exact ⟨fun ht => by
          have hf : qEval (fun _ => false) A = false := by
            simp only [qEval, evalQ, Bool.not_eq_true'] at ht; exact ht
          exact (gStarB_negR_poly A ((g0StarB_closed_qfree_eval A hQFA hClA (Γ := Γ) (Δ := Δ)).2 hf)).mono
            (polyCost_mono (by simp only [qSize]; omega) _ _),
        fun hf => by
          have ht : qEval (fun _ => false) A = true := by
            simp only [qEval, evalQ, Bool.not_eq_false'] at hf; exact hf
          exact (gStarB_negL_poly A ((g0StarB_closed_qfree_eval A hQFA hClA (Γ := Γ) (Δ := Δ)).1 ht)).mono
            (polyCost_mono (by simp only [qSize]; omega) _ _)⟩
  | .and A B, hQF, hCl, Γ, Δ => by
      have hQFA : IsQFree A = true := by
        simp only [IsQFree, noQuant, lcQ, Bool.and_eq_true] at hQF ⊢; exact ⟨hQF.1.1, hQF.2.1⟩
      have hQFB : IsQFree B = true := by
        simp only [IsQFree, noQuant, lcQ, Bool.and_eq_true] at hQF ⊢; exact ⟨hQF.1.2, hQF.2.2⟩
      have hClA : ∀ v, usesVarQ v A = false := fun v =>
        (Bool.or_eq_false_iff.mp (by simpa [usesVarQ] using hCl v)).1
      have hClB : ∀ v, usesVarQ v B = false := fun v =>
        (Bool.or_eq_false_iff.mp (by simpa [usesVarQ] using hCl v)).2
      exact ⟨fun ht => by
          have hAB : qEval (fun _ => false) A = true ∧ qEval (fun _ => false) B = true :=
            Bool.and_eq_true_iff.mp (by simpa [qEval, evalQ] using ht)
          exact (gStarB_andR_poly A B
            ((g0StarB_closed_qfree_eval A hQFA hClA (Γ := Γ) (Δ := Δ)).1 hAB.1)
            ((g0StarB_closed_qfree_eval B hQFB hClB (Γ := Γ) (Δ := Δ)).1 hAB.2)).mono
            (polyCost_mono (by simp only [qSize]; omega) _ _),
        fun hf => by
          cases hA : qEval (fun _ => false) A with
          | false =>
              exact (gStarB_andL_poly2 A B
                ((g0StarB_closed_qfree_eval A hQFA hClA (Γ := B :: Γ) (Δ := Δ)).2 hA)).mono
                (polyCost_mono (by simp only [qSize]; omega) _ _)
          | true =>
              have hB : qEval (fun _ => false) B = false := by
                simp only [qEval, evalQ] at hA hf ⊢; rw [hA, Bool.true_and] at hf; exact hf
              exact (gStarB_andL_poly2 A B
                (gStarB_weakenL_poly A
                  ((g0StarB_closed_qfree_eval B hQFB hClB (Γ := Γ) (Δ := Δ)).2 hB))).mono
                (polyCost_mono (by simp only [qSize]; omega) _ _)⟩
  | .or A B, hQF, hCl, Γ, Δ => by
      have hQFA : IsQFree A = true := by
        simp only [IsQFree, noQuant, lcQ, Bool.and_eq_true] at hQF ⊢; exact ⟨hQF.1.1, hQF.2.1⟩
      have hQFB : IsQFree B = true := by
        simp only [IsQFree, noQuant, lcQ, Bool.and_eq_true] at hQF ⊢; exact ⟨hQF.1.2, hQF.2.2⟩
      have hClA : ∀ v, usesVarQ v A = false := fun v =>
        (Bool.or_eq_false_iff.mp (by simpa [usesVarQ] using hCl v)).1
      have hClB : ∀ v, usesVarQ v B = false := fun v =>
        (Bool.or_eq_false_iff.mp (by simpa [usesVarQ] using hCl v)).2
      exact ⟨fun ht => by
          cases hA : qEval (fun _ => false) A with
          | true =>
              exact (gStarB_orR_poly2 A B
                ((g0StarB_closed_qfree_eval A hQFA hClA (Γ := Γ) (Δ := B :: Δ)).1 hA)).mono
                (polyCost_mono (by simp only [qSize]; omega) _ _)
          | false =>
              have hB : qEval (fun _ => false) B = true := by
                simp only [qEval, evalQ] at hA ht ⊢; rw [hA, Bool.false_or] at ht; exact ht
              exact (gStarB_orR_poly2 A B
                (gStarB_weakenR_poly A
                  ((g0StarB_closed_qfree_eval B hQFB hClB (Γ := Γ) (Δ := Δ)).1 hB))).mono
                (polyCost_mono (by simp only [qSize]; omega) _ _)
        , fun hf => by
          have hAB : qEval (fun _ => false) A = false ∧ qEval (fun _ => false) B = false :=
            Bool.or_eq_false_iff.mp (by simpa [qEval, evalQ] using hf)
          exact (gStarB_orL_poly A B
            ((g0StarB_closed_qfree_eval A hQFA hClA (Γ := Γ) (Δ := Δ)).2 hAB.1)
            ((g0StarB_closed_qfree_eval B hQFB hClB (Γ := Γ) (Δ := Δ)).2 hAB.2)).mono
            (polyCost_mono (by simp only [qSize]; omega) _ _)⟩
  | .imp A B, hQF, hCl, Γ, Δ => by
      have hQFA : IsQFree A = true := by
        simp only [IsQFree, noQuant, lcQ, Bool.and_eq_true] at hQF ⊢; exact ⟨hQF.1.1, hQF.2.1⟩
      have hQFB : IsQFree B = true := by
        simp only [IsQFree, noQuant, lcQ, Bool.and_eq_true] at hQF ⊢; exact ⟨hQF.1.2, hQF.2.2⟩
      have hClA : ∀ v, usesVarQ v A = false := fun v =>
        (Bool.or_eq_false_iff.mp (by simpa [usesVarQ] using hCl v)).1
      have hClB : ∀ v, usesVarQ v B = false := fun v =>
        (Bool.or_eq_false_iff.mp (by simpa [usesVarQ] using hCl v)).2
      exact ⟨fun ht => by
          cases hA : qEval (fun _ => false) A with
          | false =>
              exact (gStarB_impR_poly2 A B
                ((g0StarB_closed_qfree_eval A hQFA hClA (Γ := Γ) (Δ := B :: Δ)).2 hA)).mono
                (polyCost_mono (by simp only [qSize]; omega) _ _)
          | true =>
              have hB : qEval (fun _ => false) B = true := by
                simp only [qEval, evalQ] at hA ht ⊢; rw [hA, Bool.not_true, Bool.false_or] at ht; exact ht
              exact (gStarB_impR_poly2 A B
                (gStarB_weakenL_poly A
                  ((g0StarB_closed_qfree_eval B hQFB hClB (Γ := Γ) (Δ := Δ)).1 hB))).mono
                (polyCost_mono (by simp only [qSize]; omega) _ _)
        , fun hf => by
          have hAB : (!qEval (fun _ => false) A) = false ∧ qEval (fun _ => false) B = false :=
            Bool.or_eq_false_iff.mp (by simpa [qEval, evalQ] using hf)
          have hA : qEval (fun _ => false) A = true := by
            cases h : qEval (fun _ => false) A <;> simp [h] at hAB ⊢
          exact (gStarB_impL_poly A B
            ((g0StarB_closed_qfree_eval A hQFA hClA (Γ := Γ) (Δ := Δ)).1 hA)
            ((g0StarB_closed_qfree_eval B hQFB hClB (Γ := Γ) (Δ := Δ)).2 hAB.2)).mono
            (polyCost_mono (by simp only [qSize]; omega) _ _)⟩

/-- `bitAt (bvConst W y) k` uses no free variables. -/
private theorem usesVarQ_bitAt_bvConst (W y k v : Nat) :
    usesVarQ v (bitAt (bvConst W y) k) = false := by
  dsimp only [bitAt, bvConst]
  split
  · split <;> rfl
  · rfl

/-- `andPrefix (bvConst W y) k` uses no free variables. -/
private theorem usesVarQ_andPrefix_bvConst (W y : Nat) :
    ∀ k v, usesVarQ v (andPrefix (bvConst W y) k) = false
  | 0, _ => rfl
  | k + 1, v => by
      simp only [andPrefix, usesVarQ, usesVarQ_andPrefix_bvConst W y k v,
        usesVarQ_bitAt_bvConst W y k v, Bool.or_self]

/-- Semantic evaluation of `bitAt (bvConst W y) k` equals `y.testBit k` whenever `y < 2 ^ W`. -/
private theorem qEval_bitAt_bvConst (ρ : Nat → Bool) {W y : Nat} (hy : y < 2 ^ W) (k : Nat) :
    qEval ρ (bitAt (bvConst W y) k) = y.testBit k := by
  dsimp only [bitAt, bvConst]
  by_cases hk : k < W
  · simp only [hk, ↓reduceDIte]
    cases htb : y.testBit k <;> rfl
  · simp only [hk, ↓reduceDIte, qEval]
    have hlt : y < 2 ^ k := Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) (by omega))
    exact (Nat.testBit_lt_two_pow hlt).symm

/-- Binary carry predicate: `allOnesBelow y k = true` iff `y % 2 ^ k = 2 ^ k - 1`. -/
private def allOnesBelow (y : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => allOnesBelow y k && y.testBit k

/-- `qEval ρ (andPrefix (bvConst W y) k) = allOnesBelow y k` whenever `y < 2 ^ W`. -/
private theorem qEval_andPrefix_bvConst (ρ : Nat → Bool) {W y : Nat} (hy : y < 2 ^ W) :
    ∀ k, qEval ρ (andPrefix (bvConst W y) k) = allOnesBelow y k
  | 0 => rfl
  | k + 1 => by
      simp only [andPrefix, allOnesBelow, qEval, evalQ]
      have h1 := qEval_andPrefix_bvConst ρ hy k
      have h2 := qEval_bitAt_bvConst ρ hy k
      dsimp only [qEval] at h1 h2
      rw [h1, h2]

/-- Shift identity for `allOnesBelow`: `allOnesBelow y (k + 1) = y.testBit 0 && allOnesBelow (y / 2) k`. -/
private theorem allOnesBelow_succ_shift :
    ∀ k y, allOnesBelow y (k + 1) = (y.testBit 0 && allOnesBelow (y / 2) k)
  | 0, y => by simp only [allOnesBelow, Bool.true_and, Bool.and_true]
  | k + 1, y => by
      change (allOnesBelow y (k + 1) && y.testBit (k + 1)) =
        (y.testBit 0 && (allOnesBelow (y / 2) k && (y / 2).testBit k))
      rw [allOnesBelow_succ_shift k y, Nat.testBit_succ, Bool.and_assoc]

/-- Binary successor bit law: `(y + 1).testBit k = xor (y.testBit k) (allOnesBelow y k)`. -/
private theorem testBit_succ_eq_xor :
    ∀ k y, (y + 1).testBit k = xor (y.testBit k) (allOnesBelow y k)
  | 0, y => by
      simp only [allOnesBelow, Nat.testBit_zero, Bool.xor_true]
      by_cases h : y % 2 = 0
      · have h1 : (y + 1) % 2 = 1 := by omega
        simp [h, h1]
      · have h0 : y % 2 = 1 := by omega
        have h1 : (y + 1) % 2 = 0 := by omega
        simp [h0, h1]
  | k + 1, y => by
      rw [Nat.testBit_succ, Nat.testBit_succ, allOnesBelow_succ_shift]
      by_cases h : y % 2 = 0
      · have hd : (y + 1) / 2 = y / 2 := by omega
        have ht0 : y.testBit 0 = false := by simp [Nat.testBit_zero, h]
        rw [hd, ht0, Bool.false_and, Bool.xor_false]
      · have h1 : y % 2 = 1 := by omega
        have hd : (y + 1) / 2 = y / 2 + 1 := by omega
        have ht0 : y.testBit 0 = true := by simp [Nat.testBit_zero, h1]
        rw [hd, ht0, Bool.true_and]
        exact testBit_succ_eq_xor k (y / 2)

/-- `G_0^*` bitwise successor specification `bvSuccBit (bvConst W y) (bvConst W (y + 1)) k`
whenever `y + 1 < 2 ^ W`. -/
def g0StarB_bvSuccBit_bvConst {W y : Nat} (hy1 : y + 1 < 2 ^ W) (k : Nat) {Γ Δ : List QForm} :
    GStarBounded 0 Γ (bvSuccBit (bvConst W y) (bvConst W (y + 1)) k :: Δ)
      (polyCost (36 * k + 120) Γ (bvSuccBit (bvConst W y) (bvConst W (y + 1)) k :: Δ)) := by
  have hy : y < 2 ^ W := Nat.lt_of_succ_lt hy1
  have hQF := isQFree_bvSuccBit (bitVecAtom_bvConst W y) (bitVecAtom_bvConst W (y + 1)) k
  have hCl : ∀ v, usesVarQ v (bvSuccBit (bvConst W y) (bvConst W (y + 1)) k) = false := fun v => by
    simp only [bvSuccBit, qIff, qXor, usesVarQ, usesVarQ_bitAt_bvConst, usesVarQ_andPrefix_bvConst,
      Bool.or_self]
  have hEval : qEval (fun _ => false) (bvSuccBit (bvConst W y) (bvConst W (y + 1)) k) = true := by
    have h1 := qEval_bitAt_bvConst (fun _ => false) hy k
    have h2 := qEval_bitAt_bvConst (fun _ => false) hy1 k
    have h3 := qEval_andPrefix_bvConst (fun _ => false) hy k
    dsimp only [qEval] at h1 h2 h3 ⊢
    simp only [bvSuccBit, qIff, qXor, evalQ, h1, h2, h3, testBit_succ_eq_xor k y]
    cases y.testBit k <;> cases allOnesBelow y k <;> rfl
  have hSz := qSize_bvSuccBit_le (bitVecAtom_bvConst W y) (bitVecAtom_bvConst W (y + 1)) k
  exact ((g0StarB_closed_qfree_eval _ hQF hCl).1 hEval).mono (polyCost_mono (by omega) _ _)

/-- `G_0^*` bitwise equality of `bvConst W₁ y` and `bvConst W₂ y` whenever `y < 2 ^ W₁` and
`y < 2 ^ W₂`. -/
def g0StarB_bvEq_bvConst_same {W₁ W₂ y : Nat} (h1 : y < 2 ^ W₁) (h2 : y < 2 ^ W₂)
    (k : Nat) {Γ Δ : List QForm} :
    GStarBounded 0 Γ (bvBitEq (bvConst W₁ y) (bvConst W₂ y) k :: Δ)
      (polyCost 40 Γ (bvBitEq (bvConst W₁ y) (bvConst W₂ y) k :: Δ)) := by
  have hQF := isQFree_bvBitEq (bitVecAtom_bvConst W₁ y) (bitVecAtom_bvConst W₂ y) k
  have hCl : ∀ v, usesVarQ v (bvBitEq (bvConst W₁ y) (bvConst W₂ y) k) = false := fun v => by
    simp only [bvBitEq, qIff, usesVarQ, usesVarQ_bitAt_bvConst, Bool.or_self]
  have hEval : qEval (fun _ => false) (bvBitEq (bvConst W₁ y) (bvConst W₂ y) k) = true := by
    have ha := qEval_bitAt_bvConst (fun _ => false) h1 k
    have hb := qEval_bitAt_bvConst (fun _ => false) h2 k
    dsimp only [qEval] at ha hb ⊢
    simp only [bvBitEq, qIff, evalQ, ha, hb]
    cases y.testBit k <;> rfl
  have hSz := qSize_bvBitEq (bitVecAtom_bvConst W₁ y) (bitVecAtom_bvConst W₂ y) k
  exact ((g0StarB_closed_qfree_eval _ hQF hCl).1 hEval).mono (polyCost_mono (by omega) _ _)

/-- Exact decomposition of `x % 2 ^ (j + 1)` via `x % 2 ^ j` and `x.testBit j`. -/
private theorem mod_two_pow_succ (x j : Nat) :
    x % 2 ^ (j + 1) = x % 2 ^ j + (if x.testBit j then 2 ^ j else 0) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h1 := Nat.div_add_mod x (2 ^ j)
  have h2 := Nat.div_add_mod (x / 2 ^ j) 2
  have hLt : x % 2 ^ j < 2 ^ j := Nat.mod_lt x (Nat.two_pow_pos j)
  have hBit : (x / 2 ^ j) % 2 = 0 ∨ (x / 2 ^ j) % 2 = 1 := by omega
  have hEq : x = 2 ^ (j + 1) * ((x / 2 ^ j) / 2) + (x % 2 ^ j + 2 ^ j * ((x / 2 ^ j) % 2)) := by
    rw [Nat.pow_succ]
    calc x = 2 ^ j * (x / 2 ^ j) + x % 2 ^ j := h1.symm
      _ = 2 ^ j * (2 * ((x / 2 ^ j) / 2) + (x / 2 ^ j) % 2) + x % 2 ^ j := by rw [h2]
      _ = 2 ^ j * 2 * ((x / 2 ^ j) / 2) + (x % 2 ^ j + 2 ^ j * ((x / 2 ^ j) % 2)) := by
            rw [Nat.mul_add, Nat.mul_assoc]; omega
  rcases hBit with h0 | h1'
  · have hRem : x % 2 ^ j + 2 ^ j * ((x / 2 ^ j) % 2) < 2 ^ (j + 1) := by rw [h0, Nat.pow_succ]; omega
    conv_lhs => rw [hEq]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hRem, h0]; simp
  · have hRem : x % 2 ^ j + 2 ^ j * ((x / 2 ^ j) % 2) < 2 ^ (j + 1) := by rw [h1', Nat.pow_succ]; omega
    conv_lhs => rw [hEq]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hRem, h1']; simp

/-- Inductive `G_0^*` decision of `ch.wire j` on two constant bit-vectors `bvConst W₁ y` and
`bvConst W₂ K` according to `y % 2 ^ j ≤ K % 2 ^ j`. -/
private def g0StarB_le_bvConst_decide {W₁ W₂ N PStep y K : Nat}
    (hy : y < 2 ^ W₁) (hK : K < 2 ^ W₂) {Γ : List QForm}
    (ch : LeChain Γ (bvConst W₁ y) (bvConst W₂ K) N PStep) :
    ∀ (j : Nat) (_hj : j ≤ N) {Δ : List QForm},
      (y % 2 ^ j ≤ K % 2 ^ j →
        GStarBounded 0 Γ (ch.wire j :: Δ) (polyCost ((j + 1) * (PStep + 1500)) Γ Δ)) ×
      (K % 2 ^ j < y % 2 ^ j →
        GStarBounded 0 (ch.wire j :: Γ) Δ (polyCost ((j + 1) * (PStep + 1500)) (ch.wire j :: Γ) Δ))
  | 0, _, Δ =>
      ⟨fun _ => by
        let qB := qIff (ch.wire 0) .top
        have hQFB : IsQFree qB = true := isQFree_qIff (ch.wire_atom 0 (Nat.zero_le N)).1 rfl
        have hSzB : qSize qB ≤ 7 := by
          dsimp only [qB, qIff]; simp only [qSize, (ch.wire_atom 0 (Nat.zero_le N)).2]; decide
        let dB := ch.base Γ (ch.wire 0 :: Δ) (fun _ h => h)
        let dR := g0StarBRuleR (k := 1) ![ch.wire 0]
          (fun r => by fin_cases r; exact (ch.wire_atom 0 (Nat.zero_le N)).1)
          [BoolForm.iff (.var 0) .top] (.var 0) (qB :: Γ) Δ (by decide)
          (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact List.mem_cons_self)
          1 (Nat.le_refl 1) (fun r => by fin_cases r; exact Nat.le_of_eq (ch.wire_atom 0 (Nat.zero_le N)).2)
          (by decide) (by decide)
          ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩
        exact ((g0StarBCutPolyGen 7 hQFB hSzB dB (dR.castHeadR rfl)).dropRPoly
          (Rsz := 1) (Nat.le_of_eq (ch.wire_atom 0 (Nat.zero_le N)).2)).mono
          (polyCost_mono (by omega) Γ Δ),
       fun hlt => by simp only [Nat.pow_zero, Nat.mod_one] at hlt; omega⟩
  | j + 1, hj, Δ => by
      have hjN : j < N := Nat.lt_of_succ_le hj
      have hjLe : j ≤ N := Nat.le_of_lt hjN
      have hbitY : bitAt (bvConst W₁ y) j = if y.testBit j then .top else .bot := by
        have heq := qEval_bitAt_bvConst (fun _ => false) hy j
        dsimp only [bitAt, bvConst] at heq ⊢
        by_cases h1 : j < W₁
        · simp only [h1, ↓reduceDIte]
        · simp only [h1, ↓reduceDIte, qEval, evalQ] at heq ⊢
          rw [← heq]; rfl
      have hbitK : bitAt (bvConst W₂ K) j = if K.testBit j then .top else .bot := by
        have heq := qEval_bitAt_bvConst (fun _ => false) hK j
        dsimp only [bitAt, bvConst] at heq ⊢
        by_cases h1 : j < W₂
        · simp only [h1, ↓reduceDIte]
        · simp only [h1, ↓reduceDIte, qEval, evalQ] at heq ⊢
          rw [← heq]; rfl
      have hModY := mod_two_pow_succ y j
      have hModK := mod_two_pow_succ K j
      have hMyLt : y % 2 ^ j < 2 ^ j := Nat.mod_lt y (Nat.two_pow_pos j)
      have hMkLt : K % 2 ^ j < 2 ^ j := Nat.mod_lt K (Nat.two_pow_pos j)
      let qS := qIff (ch.wire (j + 1)) (bvLeStepForm (bitAt (bvConst W₁ y) j)
        (bitAt (bvConst W₂ K) j) (ch.wire j))
      have hQFS : IsQFree qS = true := isQFree_qIff (ch.wire_atom (j + 1) hj).1
        (isQFree_bvLeStepForm (isQFree_bitAt (bitVecAtom_bvConst W₁ y) j)
          (isQFree_bitAt (bitVecAtom_bvConst W₂ K) j) (ch.wire_atom j hjLe).1)
      have hSzS : qSize qS ≤ 30 := by
        dsimp only [qS, qIff]
        simp only [qSize, (ch.wire_atom (j + 1) hj).2,
          qSize_bvLeStepForm (qSize_bitAt (bitVecAtom_bvConst W₁ y) j)
            (qSize_bitAt (bitVecAtom_bvConst W₂ K) j) (ch.wire_atom j hjLe).2]; decide
      have h2QF : ∀ r : Fin 2, IsQFree ((![ch.wire (j + 1), ch.wire j]) r) = true := fun r => by
        fin_cases r
        · exact (ch.wire_atom (j + 1) hj).1
        · exact (ch.wire_atom j hjLe).1
      have h2Sz : ∀ r : Fin 2, qSize ((![ch.wire (j + 1), ch.wire j]) r) ≤ 1 := fun r => by
        fin_cases r
        · exact Nat.le_of_eq (ch.wire_atom (j + 1) hj).2
        · exact Nat.le_of_eq (ch.wire_atom j hjLe).2
      refine ⟨fun hle => ?_, fun hlt => ?_⟩
      · cases hty : y.testBit j <;> cases htk : K.testBit j
        · have hle' : y % 2 ^ j ≤ K % 2 ^ j := by simp [hModY, hModK, hty, htk] at hle; omega
          let dIH := (g0StarB_le_bvConst_decide hy hK ch j hjLe (Δ := ch.wire (j + 1) :: Δ)).1 hle'
          let dS := ch.step j hjN (ch.wire j :: Γ) (ch.wire (j + 1) :: Δ) (fun _ h => List.mem_cons_of_mem _ h)
          let dR := g0StarBRuleR (k := 2) ![ch.wire (j + 1), ch.wire j] h2QF
            [.var 1, BoolForm.iff (.var 0) (bvLeStepBF .bot .bot (.var 1))] (.var 0)
            (qS :: ch.wire j :: Γ) Δ (by decide)
            (fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · change qIff (ch.wire (j + 1)) (bvLeStepForm .bot .bot (ch.wire j)) ∈ _
                have hqEq : qIff (ch.wire (j + 1)) (bvLeStepForm .bot .bot (ch.wire j)) = qS := by
                  dsimp only [qS]; rw [hbitY, hbitK, hty, htk]; rfl
                rw [hqEq]; exact List.mem_cons_self)
            1 (Nat.le_refl 1) h2Sz (by decide) (by decide)
            ⟨(fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl <;> decide), by decide⟩
          let dCut := g0StarBCutPolyGen 30 hQFS hSzS dS (dR.castHeadR rfl)
          exact ((g0StarBCutPolyGen 1 (ch.wire_atom j hjLe).1 (Nat.le_of_eq (ch.wire_atom j hjLe).2)
            dIH dCut).dropRPoly (Rsz := 1) (Nat.le_of_eq (ch.wire_atom (j + 1) hj).2)).mono
            (polyCost_mono (by simp only [Nat.add_mul, Nat.one_mul]; omega) Γ Δ)
        · let dS := ch.step j hjN Γ (ch.wire (j + 1) :: Δ) (fun _ h => h)
          let dR := g0StarBRuleR (k := 2) ![ch.wire (j + 1), ch.wire j] h2QF
            [BoolForm.iff (.var 0) (bvLeStepBF .bot .top (.var 1))] (.var 0)
            (qS :: Γ) Δ (by decide)
            (fun g hg => by
              rcases List.mem_singleton.mp hg with rfl
              change qIff (ch.wire (j + 1)) (bvLeStepForm .bot .top (ch.wire j)) ∈ _
              have hqEq : qIff (ch.wire (j + 1)) (bvLeStepForm .bot .top (ch.wire j)) = qS := by
                dsimp only [qS]; rw [hbitY, hbitK, hty, htk]; rfl
              rw [hqEq]; exact List.mem_cons_self)
            1 (Nat.le_refl 1) h2Sz (by decide) (by decide)
            ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩
          exact ((g0StarBCutPolyGen 30 hQFS hSzS dS (dR.castHeadR rfl)).dropRPoly
            (Rsz := 1) (Nat.le_of_eq (ch.wire_atom (j + 1) hj).2)).mono
            (polyCost_mono (by simp only [Nat.add_mul, Nat.one_mul]; omega) Γ Δ)
        · simp [hModY, hModK, hty, htk] at hle; omega
        · have hle' : y % 2 ^ j ≤ K % 2 ^ j := by simp [hModY, hModK, hty, htk] at hle; omega
          let dIH := (g0StarB_le_bvConst_decide hy hK ch j hjLe (Δ := ch.wire (j + 1) :: Δ)).1 hle'
          let dS := ch.step j hjN (ch.wire j :: Γ) (ch.wire (j + 1) :: Δ) (fun _ h => List.mem_cons_of_mem _ h)
          let dR := g0StarBRuleR (k := 2) ![ch.wire (j + 1), ch.wire j] h2QF
            [.var 1, BoolForm.iff (.var 0) (bvLeStepBF .top .top (.var 1))] (.var 0)
            (qS :: ch.wire j :: Γ) Δ (by decide)
            (fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · change qIff (ch.wire (j + 1)) (bvLeStepForm .top .top (ch.wire j)) ∈ _
                have hqEq : qIff (ch.wire (j + 1)) (bvLeStepForm .top .top (ch.wire j)) = qS := by
                  dsimp only [qS]; rw [hbitY, hbitK, hty, htk]; rfl
                rw [hqEq]; exact List.mem_cons_self)
            1 (Nat.le_refl 1) h2Sz (by decide) (by decide)
            ⟨(fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl <;> decide), by decide⟩
          let dCut := g0StarBCutPolyGen 30 hQFS hSzS dS (dR.castHeadR rfl)
          exact ((g0StarBCutPolyGen 1 (ch.wire_atom j hjLe).1 (Nat.le_of_eq (ch.wire_atom j hjLe).2)
            dIH dCut).dropRPoly (Rsz := 1) (Nat.le_of_eq (ch.wire_atom (j + 1) hj).2)).mono
            (polyCost_mono (by simp only [Nat.add_mul, Nat.one_mul]; omega) Γ Δ)
      · cases hty : y.testBit j <;> cases htk : K.testBit j
        · have hlt' : K % 2 ^ j < y % 2 ^ j := by simp [hModY, hModK, hty, htk] at hlt; omega
          let dS := ch.step j hjN (ch.wire (j + 1) :: Γ) (ch.wire j :: Δ) (fun _ h => List.mem_cons_of_mem _ h)
          let dR := g0StarBRuleR (k := 2) ![ch.wire (j + 1), ch.wire j] h2QF
            [.var 0, BoolForm.iff (.var 0) (bvLeStepBF .bot .bot (.var 1))] (.var 1)
            (qS :: ch.wire (j + 1) :: Γ) Δ (by decide)
            (fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · change qIff (ch.wire (j + 1)) (bvLeStepForm .bot .bot (ch.wire j)) ∈ _
                have hqEq : qIff (ch.wire (j + 1)) (bvLeStepForm .bot .bot (ch.wire j)) = qS := by
                  dsimp only [qS]; rw [hbitY, hbitK, hty, htk]; rfl
                rw [hqEq]; exact List.mem_cons_self)
            1 (Nat.le_refl 1) h2Sz (by decide) (by decide)
            ⟨(fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl <;> decide), by decide⟩
          let dDerJ := (g0StarBCutPolyGen 30 hQFS hSzS dS (dR.castHeadR rfl)).dropRPoly
            (Rsz := 1) (Nat.le_of_eq (ch.wire_atom j hjLe).2)
          let dIH := gStarB_exchangeL0 _ _ (gStarB_weakenL_poly (ch.wire (j + 1))
            ((g0StarB_le_bvConst_decide hy hK ch j hjLe (Δ := Δ)).2 hlt'))
          exact (g0StarBCutPolyGen 1 (ch.wire_atom j hjLe).1 (Nat.le_of_eq (ch.wire_atom j hjLe).2)
            dDerJ dIH).mono (polyCost_mono (by simp only [Nat.add_mul, Nat.one_mul]; omega) _ Δ)
        · simp [hModY, hModK, hty, htk] at hlt; omega
        · let dS := ch.step j hjN (ch.wire (j + 1) :: Γ) Δ (fun _ h => List.mem_cons_of_mem _ h)
          let dR := g0StarBRuleBot (k := 2) ![ch.wire (j + 1), ch.wire j] h2QF
            [.var 0, BoolForm.iff (.var 0) (bvLeStepBF .top .bot (.var 1))]
            (qS :: ch.wire (j + 1) :: Γ) Δ (by decide)
            (fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · change qIff (ch.wire (j + 1)) (bvLeStepForm .top .bot (ch.wire j)) ∈ _
                have hqEq : qIff (ch.wire (j + 1)) (bvLeStepForm .top .bot (ch.wire j)) = qS := by
                  dsimp only [qS]; rw [hbitY, hbitK, hty, htk]; rfl
                rw [hqEq]; exact List.mem_cons_self)
            1 (Nat.le_refl 1) h2Sz (by decide) (by decide)
            (fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl <;> decide)
          exact (g0StarBCutPolyGen 30 hQFS hSzS dS dR).mono
            (polyCost_mono (by simp only [Nat.add_mul, Nat.one_mul]; omega) _ Δ)
        · have hlt' : K % 2 ^ j < y % 2 ^ j := by simp [hModY, hModK, hty, htk] at hlt; omega
          let dS := ch.step j hjN (ch.wire (j + 1) :: Γ) (ch.wire j :: Δ) (fun _ h => List.mem_cons_of_mem _ h)
          let dR := g0StarBRuleR (k := 2) ![ch.wire (j + 1), ch.wire j] h2QF
            [.var 0, BoolForm.iff (.var 0) (bvLeStepBF .top .top (.var 1))] (.var 1)
            (qS :: ch.wire (j + 1) :: Γ) Δ (by decide)
            (fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · change qIff (ch.wire (j + 1)) (bvLeStepForm .top .top (ch.wire j)) ∈ _
                have hqEq : qIff (ch.wire (j + 1)) (bvLeStepForm .top .top (ch.wire j)) = qS := by
                  dsimp only [qS]; rw [hbitY, hbitK, hty, htk]; rfl
                rw [hqEq]; exact List.mem_cons_self)
            1 (Nat.le_refl 1) h2Sz (by decide) (by decide)
            ⟨(fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl <;> decide), by decide⟩
          let dDerJ := (g0StarBCutPolyGen 30 hQFS hSzS dS (dR.castHeadR rfl)).dropRPoly
            (Rsz := 1) (Nat.le_of_eq (ch.wire_atom j hjLe).2)
          let dIH := gStarB_exchangeL0 _ _ (gStarB_weakenL_poly (ch.wire (j + 1))
            ((g0StarB_le_bvConst_decide hy hK ch j hjLe (Δ := Δ)).2 hlt'))
          exact (g0StarBCutPolyGen 1 (ch.wire_atom j hjLe).1 (Nat.le_of_eq (ch.wire_atom j hjLe).2)
            dDerJ dIH).mono (polyCost_mono (by simp only [Nat.add_mul, Nat.one_mul]; omega) _ Δ)

/-- `G_0^*` refutation of `bvConst W₁ y ≤ bvConst W₂ K` whenever `K < y`, `y < 2 ^ W₁`,
`K < 2 ^ W₂`, and `max W₁ W₂ ≤ N`. -/
def g0StarB_le_bvConst_contra {W₁ W₂ N PStep y K : Nat}
    (hy : y < 2 ^ W₁) (hK : K < 2 ^ W₂) (hKy : K < y) (hN : Nat.max W₁ W₂ ≤ N)
    {Γ Δ : List QForm} (ch : LeChain Γ (bvConst W₁ y) (bvConst W₂ K) N PStep)
    (hTop : ch.wire N ∈ Γ) :
    GStarBounded 0 Γ Δ (polyCost ((N + 1) * (PStep + 1500) + 40) Γ Δ) := by
  have hyN : y < 2 ^ N := Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega)
    (Nat.le_trans (Nat.le_max_left W₁ W₂) hN))
  have hKN : K < 2 ^ N := Nat.lt_of_lt_of_le hK (Nat.pow_le_pow_right (by omega)
    (Nat.le_trans (Nat.le_max_right W₁ W₂) hN))
  have hMod : K % 2 ^ N < y % 2 ^ N := by rw [Nat.mod_eq_of_lt hyN, Nat.mod_eq_of_lt hKN]; exact hKy
  let d0 := (g0StarB_le_bvConst_decide hy hK ch N (Nat.le_refl N) (Δ := Δ)).2 hMod
  let dC := d0.subsetPoly (K := 1) (Q := 1)
    (fun a ha => by rcases List.mem_cons.mp ha with rfl | h'; exact hTop; exact h')
    (fun _ h => h) (by simp only [List.length_cons]; omega)
    (by simp only [seqSize, qListSize, (ch.wire_atom N (Nat.le_refl N)).2]; omega)
  refine dC.mono ?_
  let P := (N + 1) * (PStep + 1500) + 40
  have h1 : polyCost ((N + 1) * (PStep + 1500)) (ch.wire N :: Γ) Δ ≤
      ((N + 1) * (PStep + 1500)) * (Γ.length + Δ.length + P + 20) ^ 2 * (seqSize Γ Δ + P + 20) := by
    simpa only [List.nil_append, List.cons_append] using
      polyCost_ext (P₁ := (N + 1) * (PStep + 1500)) (P₂ := P) (K := 1) (Q := 1) Γ Δ [ch.wire N] []
        (by simp) (by simp only [qListSize, (ch.wire_atom N (Nat.le_refl N)).2]; omega)
        (by dsimp only [P]; omega) (by dsimp only [P]; omega)
  have h2 : polyCost (32 + 1 + 1) Γ Δ ≤
      34 * (Γ.length + Δ.length + P + 20) ^ 2 * (seqSize Γ Δ + P + 20) := by
    simpa only [List.nil_append] using
      polyCost_ext (P₁ := 34) (P₂ := P) (K := 0) (Q := 0) Γ Δ [] []
        (by simp) (by simp [qListSize]) (by dsimp only [P]; omega) (by dsimp only [P]; omega)
  have hSum : ((N + 1) * (PStep + 1500) + 34) * (Γ.length + Δ.length + P + 20) ^ 2 *
      (seqSize Γ Δ + P + 20) ≤ polyCost P Γ Δ :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp only [P]; omega))
  rw [Nat.add_mul, Nat.add_mul] at hSum
  exact Nat.le_trans (Nat.add_le_add h1 h2) hSum

/-- Binary modus ponens for unit-size atoms: from `A, B ∈ Γ` and `Γ ⊢ (A ∧ B) → C, C :: Δ`,
derive `Γ ⊢ C :: Δ`. -/
private def g0StarB_mp_and_atoms {Γ Δ : List QForm} {P : Nat} (A B C : QForm)
    (hAQF : IsQFree A = true) (hASz : qSize A = 1)
    (hBQF : IsQFree B = true) (hBSz : qSize B = 1)
    (hCQF : IsQFree C = true) (hCSz : qSize C = 1) (hA : A ∈ Γ) (hB : B ∈ Γ)
    (dImp : GStarBounded 0 Γ (.imp (.and A B) C :: C :: Δ) (polyCost P Γ (C :: Δ))) :
    GStarBounded 0 Γ (C :: Δ) (polyCost (P + 1500) Γ Δ) :=
  have hImpQF : IsQFree (.imp (.and A B) C) = true := by
    simp only [IsQFree, noQuant, lcQ, Bool.and_eq_true] at hAQF hBQF hCQF ⊢
    exact ⟨⟨⟨hAQF.1, hBQF.1⟩, hCQF.1⟩, ⟨⟨hAQF.2, hBQF.2⟩, hCQF.2⟩⟩
  have hImpSz : qSize (.imp (.and A B) C) ≤ 5 := by simp only [qSize, hASz, hBSz, hCSz]; decide
  let dR := g0StarBRuleR (k := 3) ![A, B, C]
    (fun r => by fin_cases r; exact hAQF; exact hBQF; exact hCQF)
    [.var 0, .var 1, .imp (.and (.var 0) (.var 1)) (.var 2)] (.var 2)
    (.imp (.and A B) C :: Γ) Δ (by decide)
    (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · exact List.mem_cons_of_mem _ hA
      · exact List.mem_cons_of_mem _ hB
      · exact List.mem_cons_self)
    1 (Nat.le_refl 1)
    (fun r => by fin_cases r; exact Nat.le_of_eq hASz; exact Nat.le_of_eq hBSz; exact Nat.le_of_eq hCSz)
    (by decide) (by decide)
    ⟨(fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> decide), by decide⟩
  ((g0StarBCutPolyGen 5 hImpQF hImpSz dImp (dR.castHeadR rfl)).dropRPoly
    (Nat.le_of_eq hCSz)).mono (polyCost_mono (by omega) Γ Δ)

/-- `G_1^*` upper bound `compileLRNLoop ... d ≤ bvConst Wy d` for any abstract `bitLenFunc`-shaped
loop whenever `d ≤ W`, `W < 2 ^ Wy`, and `Nat.max W Wy + 1 ≤ N`. -/
private def g1StarB_bitLenLoop_le_const {W Wout Ws0 Ws1 Wbd Wy N : Nat}
    {c cTot : QCircuit} {x : Fin W → Nat} {z : Nat}
    {hx : ∀ j, x j < c.size} {hz : z < c.size}
    {step0Fn : ∀ (c' : QCircuit) (curW : Fin W → Nat) (prevW : Fin Wout → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws0}
    {step1Fn : ∀ (c' : QCircuit) (curW : Fin W → Nat) (prevW : Fin Wout → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws1}
    {boundFn : ∀ (c' : QCircuit) (curW : Fin W → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → CWireVec c' Wbd}
    {hWbd : Wbd ≤ Wout} {base : Fin Wout → Nat} {hbase : ∀ j, base j < c.size}
    (hWout : Wout = W) (hWbdEq : Wbd = W) (hWs0 : Ws0 = W + 1) (hWs1 : Ws1 = W + 1)
    (hBasePad : base = padWireVec Wout Fin.elim0 z) (hWy : W < 2 ^ Wy)
    (hN : Nat.max W Wy + 1 ≤ N) {b : Nat}
    (hStep0 : ∀ c' curW prevW he hcur hprev,
      (step0Fn c' curW prevW he hcur hprev).circuit.Extends cTot →
      ∀ {Γ' Δ' : List QForm} (BCont : Nat), (∀ φ ∈ circuitDefList cTot b, φ ∈ Γ') →
      GStarBounded 0 (accumList (bvSuccBit (circuitBitVec b prevW)
        (circuitBitVec b (step0Fn c' curW prevW he hcur hprev).wires)) (Wout + 2) ++ Γ') Δ' BCont →
      GStarBounded 0 Γ' Δ'
        (BCont + polyCost ((Wout + 1) * (45000 * ((4 + Wout) * (4 + Wout) * (4 + Wout)))) Γ' Δ'))
    (hStep1 : ∀ c' curW prevW he hcur hprev,
      (step1Fn c' curW prevW he hcur hprev).circuit.Extends cTot →
      ∀ {Γ' Δ' : List QForm} (BCont : Nat), (∀ φ ∈ circuitDefList cTot b, φ ∈ Γ') →
      GStarBounded 0 (accumList (bvSuccBit (circuitBitVec b prevW)
        (circuitBitVec b (step1Fn c' curW prevW he hcur hprev).wires)) (Wout + 2) ++ Γ') Δ' BCont →
      GStarBounded 0 Γ' Δ'
        (BCont + polyCost ((Wout + 1) * (45000 * ((4 + Wout) * (4 + Wout) * (4 + Wout)))) Γ' Δ')) :
    ∀ (d : Nat) (hd : d ≤ W),
      (compileLRNLoop c x z hx hz step0Fn step1Fn boundFn hWbd base hbase d hd).circuit.Extends cTot →
      ∀ {Γ Δ : List QForm}, (∀ φ ∈ circuitDefList cTot b, φ ∈ Γ) →
        qIff (.fvar (b + z)) .bot ∈ Γ →
        (chOut : LeChain Γ
          (circuitBitVec b (compileLRNLoop c x z hx hz step0Fn step1Fn boundFn hWbd base hbase
            d hd).wires) (bvConst Wy d) N 14000) →
        GStarBounded 1 Γ (chOut.wire N :: Δ)
          (polyCost ((d + 1) * (15000000 * ((4 + W + Wy + N) * (4 + W + Wy + N) *
            (4 + W + Wy + N) * (4 + W + Wy + N)))) Γ Δ)
  | 0, hd, hExt, Γ, Δ, hDef, mZ, chOut => by
      let S := 4 + W + Wy + N
      let S4 := S * S * S * S
      let d0 := g0StarB_bitLen_zero_chain hBasePad W 0 hd (Nat.zero_le _) hExt
        (bitVecAtom_bvConst Wy 0) hDef mZ (fun k hk hW => absurd hW (Nat.not_le.mpr hk)) chOut (Δ := Δ)
      refine (d0.monoRank (Nat.zero_le 1)).mono (polyCost_mono ?_ Γ Δ)
      have hS4 : 4 ≤ S := by dsimp only [S]; omega
      have h1S : 4 + W + Wout + N ≤ 2 * S := by dsimp only [S]; omega
      have hQ1 : (4 + W + Wout + N) * (4 + W + Wout + N) ≤ 4 * (S * S) := by
        have hm := Nat.mul_le_mul h1S h1S
        have hRe : 2 * S * (2 * S) = 4 * (S * S) := by
          rw [Nat.mul_assoc 2, Nat.mul_left_comm S 2, ← Nat.mul_assoc 2 2]
        rw [hRe] at hm; exact hm
      have hSS : 16 * (S * S) ≤ S4 := by
        have hm := Nat.mul_le_mul (Nat.mul_le_mul hS4 hS4) (Nat.le_refl (S * S))
        have hRe : S * S * (S * S) = S4 := by dsimp only [S4]; rw [← Nat.mul_assoc]
        rw [hRe] at hm; exact hm
      have hA : 50000 * ((4 + W + Wout + N) * (4 + W + Wout + N)) ≤ 200000 * (S * S) := by
        have hm := Nat.mul_le_mul_left 50000 hQ1
        have hRe : 50000 * (4 * (S * S)) = 200000 * (S * S) := by rw [← Nat.mul_assoc]
        rw [hRe] at hm; exact hm
      rw [Nat.zero_add, Nat.one_mul]
      dsimp only [S, S4] at hSS hA ⊢; omega
  | d' + 1, hd, hExt, Γ, Δ, hDef, mZ, chOut => by
      let S := 4 + W + Wy + N
      let S2 := S * S
      let S4 := S * S * S * S
      let StepC := 15000000 * S4
      let rPrev := compileLRNLoop c x z hx hz step0Fn step1Fn boundFn hWbd base hbase d' (Nat.le_of_succ_le hd)
      let h1 := c.size_le_of_extends (c.extends_of_logicExtends rPrev.ext)
      let curW : Fin W → Nat := shiftRightWires (W - (d' + 1)) x z
      let hcur : ∀ j, curW j < rPrev.circuit.size := fun j =>
        Nat.lt_of_lt_of_le (shiftRightWires_lt (W - (d' + 1)) hx hz j) h1
      let rZero := addIsZero rPrev.circuit curW hcur
      let h2 := rPrev.circuit.size_le_of_extends (rPrev.circuit.extends_of_logicExtends rZero.ext)
      let eZL := c.logicExtends_trans rPrev.ext rZero.ext
      let rS0 := step0Fn rZero.circuit curW rPrev.wires eZL
        (fun j => Nat.lt_of_lt_of_le (hcur j) h2) (fun j => Nat.lt_of_lt_of_le (rPrev.lt j) h2)
      let h3 := rZero.circuit.size_le_of_extends (rZero.circuit.extends_of_logicExtends rS0.ext)
      let eS0L := c.logicExtends_trans eZL rS0.ext
      let rS1 := step1Fn rS0.circuit curW rPrev.wires eS0L
        (fun j => Nat.lt_of_lt_of_le (hcur j) (Nat.le_trans h2 h3))
        (fun j => Nat.lt_of_lt_of_le (rPrev.lt j) (Nat.le_trans h2 h3))
      let h4 := rS0.circuit.size_le_of_extends (rS0.circuit.extends_of_logicExtends rS1.ext)
      let curBit0 := x ⟨W - (d' + 1), Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.succ_pos d') hd) (Nat.succ_pos d')⟩
      let hBit0 : curBit0 < rS1.circuit.size :=
        Nat.lt_of_lt_of_le (hx ⟨W - (d' + 1), _⟩) (Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans h3 h4)))
      let rRaw := addBvIte rS1.circuit (Nat.max Ws0 Ws1) curBit0 rS1.wires rS0.wires hBit0
        rS1.lt (fun j => Nat.lt_of_lt_of_le (rS0.lt j) h4)
      let h5 := rS1.circuit.size_le_of_extends (rS1.circuit.extends_of_logicExtends rRaw.ext)
      let rBd := boundFn rRaw.circuit curW
        (c.logicExtends_trans eS0L (rS0.circuit.logicExtends_trans rS1.ext rRaw.ext))
        (fun j => Nat.lt_of_lt_of_le (hcur j) (Nat.le_trans h2 (Nat.le_trans h3 (Nat.le_trans h4 h5))))
      let h6 := rRaw.circuit.size_le_of_extends (rRaw.circuit.extends_of_logicExtends rBd.ext)
      let rMin := addBvMin rBd.circuit Wout rRaw.wires rBd.wires
        (fun j => Nat.lt_of_lt_of_le (rRaw.lt j) h6) rBd.lt
      let h7 := rBd.circuit.size_le_of_extends (rBd.circuit.extends_of_logicExtends rMin.ext)
      let rNext := addBvIte rMin.circuit Wout rZero.wire rPrev.wires rMin.wires
        (Nat.lt_of_lt_of_le rZero.lt (Nat.le_trans h3 (Nat.le_trans h4 (Nat.le_trans h5 (Nat.le_trans h6 h7)))))
        (fun j => Nat.lt_of_lt_of_le (rPrev.lt j)
          (Nat.le_trans h2 (Nat.le_trans h3
            (Nat.le_trans h4 (Nat.le_trans h5 (Nat.le_trans h6 h7))))))
        rMin.lt
      have eNext : rNext.circuit.Extends cTot := hExt
      have eMin : rMin.circuit.Extends cTot :=
        rMin.circuit.extends_trans (rMin.circuit.extends_of_logicExtends rNext.ext) eNext
      have eBd : rBd.circuit.Extends cTot :=
        rBd.circuit.extends_trans (rBd.circuit.extends_of_logicExtends rMin.ext) eMin
      have eRaw : rRaw.circuit.Extends cTot :=
        rRaw.circuit.extends_trans (rRaw.circuit.extends_of_logicExtends rBd.ext) eBd
      have eS1 : rS1.circuit.Extends cTot :=
        rS1.circuit.extends_trans (rS1.circuit.extends_of_logicExtends rRaw.ext) eRaw
      have eS0 : rS0.circuit.Extends cTot :=
        rS0.circuit.extends_trans (rS0.circuit.extends_of_logicExtends rS1.ext) eS1
      have eZ : rZero.circuit.Extends cTot :=
        rZero.circuit.extends_trans (rZero.circuit.extends_of_logicExtends rS0.ext) eS0
      have ePrev : rPrev.circuit.Extends cTot :=
        rPrev.circuit.extends_trans (rPrev.circuit.extends_of_logicExtends rZero.ext) eZ
      have hNPrev : Nat.max Wout Wy ≤ N := by rw [hWout]; omega
      have hNRaw : Nat.max (Nat.max Ws0 Ws1) Wy ≤ N := by
        rw [hWs0, hWs1]; simp only [Nat.max_self]
        have h1' : W ≤ Nat.max W Wy := Nat.le_max_left W Wy
        have h2' : Wy ≤ Nat.max W Wy := Nat.le_max_right W Wy
        exact Nat.max_le.mpr ⟨by omega, by omega⟩
      have hNMinRaw : Nat.max Wout (Nat.max Ws0 Ws1) ≤ N := by
        rw [hWout, hWs0, hWs1]; simp only [Nat.max_self]
        have h1' : W ≤ Nat.max W Wy := Nat.le_max_left W Wy
        exact Nat.max_le.mpr ⟨by omega, by omega⟩
      have hNMinIn : Nat.max (Nat.max Ws0 Ws1) Wbd ≤ N := by
        rw [hWs0, hWs1, hWbdEq]; simp only [Nat.max_self]
        have h1' : W ≤ Nat.max W Wy := Nat.le_max_left W Wy
        exact Nat.max_le.mpr ⟨by omega, by omega⟩
      have hdLt : d' + 1 < 2 ^ Wy := Nat.lt_of_le_of_lt hd hWy
      have hWyLtN : Wy < N := by have h2' : Wy ≤ Nat.max W Wy := Nat.le_max_right W Wy; omega
      let dTop := g1StarB_withLeChain (bitVecAtom_circuitBitVec b rPrev.wires) (bitVecAtom_bvConst Wy d')
        N ((d' + 1) * StepC + 13000000 * S4) hNPrev (Γ := Γ) (Δ := chOut.wire N :: Δ)
        (fun {Γ1} s01 chPrev => by
          let dIH := g1StarB_bitLenLoop_le_const hWout hWbdEq hWs0 hWs1 hBasePad hWy hN hStep0 hStep1
            d' (Nat.le_of_succ_le hd) ePrev (fun φ hφ => s01 _ (hDef φ hφ)) (s01 _ mZ) chPrev
            (Δ := chOut.wire N :: Δ)
          let Γ2 := chPrev.wire N :: Γ1
          have s12 : ∀ a ∈ Γ1, a ∈ Γ2 := fun _ h => List.mem_cons_of_mem _ h
          have s02 : ∀ a ∈ Γ, a ∈ Γ2 := fun _ h => s12 _ (s01 _ h)
          let zF := QForm.fvar (b + rZero.wire)
          let dT := ((g0StarB_bitLen_t1_branch (W₂ := Wy) hWout hBasePad (d' + 1) hd eZ hExt
            (bitVecAtom_bvConst Wy (d' + 1))
            (fun φ hφ => List.mem_cons_of_mem _ (s02 _ (hDef φ hφ)))
            (List.mem_cons_of_mem _ (s02 _ mZ)) List.mem_cons_self
            (chOut.weaken (fun _ h => List.mem_cons_of_mem _ (s02 _ h)))
            (Δ := Δ)).mono (polyCost_mono_consR _ _ Δ (chOut.wire N))).monoRank (Nat.zero_le 1)
          let ΓF := .neg zF :: Γ2
          have s2F : ∀ a ∈ Γ2, a ∈ ΓF := fun _ h => List.mem_cons_of_mem _ h
          let dF := g1StarB_withLeChain (bitVecAtom_circuitBitVec b rRaw.wires)
            (bitVecAtom_bvConst Wy (d' + 1)) N (11000000 * S4) hNRaw (Γ := ΓF) (Δ := chOut.wire N :: Δ)
            (fun {ΓA} sFA chRaw => (g1StarB_withLeChain (bitVecAtom_circuitBitVec b rMin.wires)
              (bitVecAtom_circuitBitVec b rRaw.wires) N (10000000 * S4) hNMinRaw
              (Γ := ΓA) (Δ := chOut.wire N :: Δ)
              (fun {ΓB} sAB chMinRaw => by
                have s2B : ∀ a ∈ Γ2, a ∈ ΓB := fun _ h => sAB _ (sFA _ (s2F _ h))
                have s0B : ∀ a ∈ Γ, a ∈ ΓB := fun _ h => s2B _ (s02 _ h)
                let pSC : Nat → QForm := bvSuccBit (bvConst Wy d') (bvConst Wy (d' + 1))
                let E0 := accumList (bvSuccBit (circuitBitVec b rPrev.wires) (circuitBitVec b rS0.wires)) (Wout + 2)
                let E1 := accumList (bvSuccBit (circuitBitVec b rPrev.wires) (circuitBitVec b rS1.wires)) (Wout + 2)
                let ER := accumList (bvSuccBit (circuitBitVec b rPrev.wires) (circuitBitVec b rRaw.wires)) N
                let EC := accumList pSC N
                let ΓB1 := E0 ++ ΓB; let ΓB2 := E1 ++ ΓB1; let ΓB3 := ER ++ ΓB2; let ΓB4 := EC ++ ΓB3
                let ΓB5 := chRaw.wire N :: ΓB4; let ΓB6 := chMinRaw.wire N :: ΓB5
                let ΓB7 := bvEqList (circuitBitVec b rMin.wires) (circuitBitVec b rNext.wires) ++ ΓB6
                have r01 : ∀ a ∈ ΓB, a ∈ ΓB1 := fun _ h => List.mem_append_right _ h
                have r12 : ∀ a ∈ ΓB1, a ∈ ΓB2 := fun _ h => List.mem_append_right _ h
                have r23 : ∀ a ∈ ΓB2, a ∈ ΓB3 := fun _ h => List.mem_append_right _ h
                have r34 : ∀ a ∈ ΓB3, a ∈ ΓB4 := fun _ h => List.mem_append_right _ h
                have r45 : ∀ a ∈ ΓB4, a ∈ ΓB5 := fun _ h => List.mem_cons_of_mem _ h
                have r56 : ∀ a ∈ ΓB5, a ∈ ΓB6 := fun _ h => List.mem_cons_of_mem _ h
                have r67 : ∀ a ∈ ΓB6, a ∈ ΓB7 := fun _ h => List.mem_append_right _ h
                have r04 : ∀ a ∈ ΓB, a ∈ ΓB4 := fun _ h => r34 _ (r23 _ (r12 _ (r01 _ h)))
                have r07 : ∀ a ∈ ΓB, a ∈ ΓB7 := fun _ h => r67 _ (r56 _ (r45 _ (r04 _ h)))
                let chMinOut := (chOut.weaken (fun _ h => r07 _ (s0B _ h))).transferBvEqL
                  (bitVecAtom_circuitBitVec b rNext.wires) (bitVecAtom_bvConst Wy (d' + 1))
                  (bitVecAtom_circuitBitVec b rMin.wires)
                  (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))
                let dTransImp := g0StarB_leTrans (bitVecAtom_circuitBitVec b rMin.wires)
                  (bitVecAtom_circuitBitVec b rRaw.wires) (bitVecAtom_bvConst Wy (d' + 1))
                  (chMinRaw.weaken r07) (chRaw.weaken (fun _ h => r07 _ (sAB _ h))) chMinOut
                  (Δ := chOut.wire N :: Δ)
                let dLeaf0 := ((g0StarB_mp_and_atoms (chMinRaw.wire N) (chRaw.wire N) (chOut.wire N)
                  (chMinRaw.wire_atom N (Nat.le_refl N)).1 (chMinRaw.wire_atom N (Nat.le_refl N)).2
                  (chRaw.wire_atom N (Nat.le_refl N)).1 (chRaw.wire_atom N (Nat.le_refl N)).2
                  (chOut.wire_atom N (Nat.le_refl N)).1 (chOut.wire_atom N (Nat.le_refl N)).2
                  (r67 _ List.mem_cons_self) (r67 _ (r56 _ List.mem_cons_self)) dTransImp).mono
                  (polyCost_mono_consR _ _ Δ (chOut.wire N))).toZeroAdd
                let dIte := (g0StarB_seq_bvEq (bitVecAtom_circuitBitVec b rMin.wires)
                  (bitVecAtom_circuitBitVec b rNext.wires)
                  (fun B dB => g0StarB_addBvIte_false_bvEq (Nat.le_refl Wout) eNext B
                    (fun φ hφ => r56 _ (r45 _ (r04 _ (s0B _ (hDef φ hφ)))))
                    (r56 _ (r45 _ (r04 _ (sAB _ (sFA _ List.mem_cons_self))))) dB) dLeaf0).ofZeroAdd
                let dMinLe := (g0StarB_addBvMin_le_left hWbd hNMinIn eMin
                  (fun φ hφ => r45 _ (r04 _ (s0B _ (hDef φ hφ))))
                  (chMinRaw.weaken (fun _ h => r45 _ (r04 _ h))) (Δ := chOut.wire N :: Δ))
                let dCutMin := g0StarBCutPolyGen 1 (chMinRaw.wire_atom N (Nat.le_refl N)).1
                  (Nat.le_of_eq (chMinRaw.wire_atom N (Nat.le_refl N)).2) dMinLe dIte
                let dSuccImp := g0StarB_succ_mono (bitVecAtom_circuitBitVec b rPrev.wires)
                  (bitVecAtom_bvConst Wy d') (bitVecAtom_circuitBitVec b rRaw.wires)
                  (bitVecAtom_bvConst Wy (d' + 1))
                  (chPrev.weaken (fun _ h => r04 _ (s2B _ (s12 _ h))))
                  (chRaw.weaken (fun _ h => r04 _ (sAB _ h))) hWyLtN
                  (fun k hk => r34 _ (List.mem_append_left _ (mem_accumList_of_lt _ hk)))
                  (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))
                  (Δ := chRaw.wire N :: chOut.wire N :: Δ)
                let dRawOk := g0StarB_mp_atom (chPrev.wire N) (chRaw.wire N)
                  (chPrev.wire_atom N (Nat.le_refl N)).1 (chPrev.wire_atom N (Nat.le_refl N)).2
                  (chRaw.wire_atom N (Nat.le_refl N)).1 (chRaw.wire_atom N (Nat.le_refl N)).2
                  (r04 _ (s2B _ List.mem_cons_self)) dSuccImp
                let dCutRaw0 := g0StarBCutPolyGen 1 (chRaw.wire_atom N (Nat.le_refl N)).1
                  (Nat.le_of_eq (chRaw.wire_atom N (Nat.le_refl N)).2) dRawOk dCutMin
                let dCutRaw : GStarBounded 0 ΓB4 (chOut.wire N :: Δ)
                    (0 + polyCost (5000000 * S2) ΓB4 (chOut.wire N :: Δ)) :=
                  (dCutRaw0.mono (polyCost_mono (by
                    rw [hWout, hWs0, hWs1, hWbdEq]; simp only [Nat.max_self]
                    have hS4 : 4 ≤ S := by dsimp only [S]; omega
                    have hS2_16 : 16 ≤ S2 := Nat.mul_le_mul hS4 hS4
                    have h4S : 4 * S ≤ S2 := Nat.mul_le_mul hS4 (Nat.le_refl S)
                    have hSucc : (N + 1) * (14000 + 14000 + 13000 * N + 50000) ≤ 100000 * S2 := by
                      have hm := Nat.mul_le_mul (by dsimp only [S]; omega : N + 1 ≤ S)
                        (by dsimp only [S]; omega : 14000 + 14000 + 13000 * N + 50000 ≤ 100000 * S)
                      have hRe : S * (100000 * S) = 100000 * S2 := by rw [Nat.mul_left_comm S 100000 S]
                      rw [hRe] at hm; exact hm
                    have hMinS : W + (W + 1) + W + N + 4 ≤ 3 * S := by dsimp only [S]; omega
                    have hMinSq : (W + (W + 1) + W + N + 4) * (W + (W + 1) + W + N + 4) ≤ 9 * S2 := by
                      have hm := Nat.mul_le_mul hMinS hMinS
                      have hRe : 3 * S * (3 * S) = 9 * S2 := by
                        rw [Nat.mul_assoc 3, Nat.mul_left_comm S 3, ← Nat.mul_assoc 3 3]
                      rw [hRe] at hm; exact hm
                    have hMinB : (W + (W + 1) + W + N + 4) * (W + (W + 1) + W + N + 4) *
                        (14000 + 300000) ≤ 3000000 * S2 := by
                      have hm := Nat.mul_le_mul_right (14000 + 300000) hMinSq
                      have hRe : 9 * S2 * (14000 + 300000) = 2826000 * S2 := by
                        rw [Nat.mul_comm (9 * S2), ← Nat.mul_assoc]
                      rw [hRe] at hm; exact Nat.le_trans hm (Nat.mul_le_mul_right S2 (by decide))
                    have hTr : (N + 1) * (14000 + 14000 + (14000 + 3500) + 7100) = 52600 * (N + 1) :=
                      Nat.mul_comm (N + 1) 52600
                    have hIteR : (W + 1) * 10500 = 10500 * (W + 1) := Nat.mul_comm (W + 1) 10500
                    rw [hTr, hIteR]
                    dsimp only [S, S2] at hS2_16 h4S hSucc hMinB ⊢; omega) _ _)).toZeroAdd
                have hLenSz : ∀ {Wa Wb : Nat} (u : BitVecQ Wa) (v : BitVecQ Wb),
                    BitVecAtom u → BitVecAtom v → ∀ K,
                    (accumList (bvSuccBit u v) K).length ≤ K ∧
                    qListSize (accumList (bvSuccBit u v) K) ≤ K * (8 * K + 25) := fun u v hu hv K =>
                  ⟨by rw [accumList_length], qListSize_accumList_le (bvSuccBit u v) (8 * K + 25) K
                    (fun k hk => Nat.le_trans (qSize_bvSuccBit_le hu hv k) (by omega))⟩
                have pEC := hLenSz _ _ (bitVecAtom_bvConst Wy d') (bitVecAtom_bvConst Wy (d' + 1)) N
                have pER := hLenSz _ _
                  (bitVecAtom_circuitBitVec b rPrev.wires) (bitVecAtom_circuitBitVec b rRaw.wires) N
                have pE1 := hLenSz _ _
                  (bitVecAtom_circuitBitVec b rPrev.wires) (bitVecAtom_circuitBitVec b rS1.wires) (Wout + 2)
                have pE0 := hLenSz _ _
                  (bitVecAtom_circuitBitVec b rPrev.wires) (bitVecAtom_circuitBitVec b rS0.wires) (Wout + 2)
                let dC := g0StarB_seq_ctx pEC.1 pEC.2
                  (fun B dB => g0StarBAccumCuts pSC
                    (fun k => isQFree_bvSuccBit (bitVecAtom_bvConst Wy d') (bitVecAtom_bvConst Wy (d' + 1)) k)
                    (44 * N + 150) (8 * N + 25) B N
                    (fun k hk => Nat.le_trans (qSize_bvSuccBit_le (bitVecAtom_bvConst Wy d')
                      (bitVecAtom_bvConst Wy (d' + 1)) k) (by omega))
                    (fun k hk => ((g0StarB_bvSuccBit_bvConst hdLt k).dropRPoly
                      (Rsz := 8 * N + 25) (Nat.le_trans (qSize_bvSuccBit_le (bitVecAtom_bvConst Wy d')
                        (bitVecAtom_bvConst Wy (d' + 1)) k) (by omega))).mono
                      (polyCost_mono (by omega) _ _)) dB) dCutRaw
                let dR := g0StarB_seq_ctx pER.1 pER.2
                  (fun B dB => g0StarB_bitLenStep_bvSuccBit (by omega) (by omega) eRaw B
                    (fun φ hφ => r12 _ (r01 _ (s0B _ (hDef φ hφ))))
                    (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))
                    (fun k hk => r12 _ (List.mem_append_left _ (mem_accumList_of_lt _ hk))) dB) dC
                let dS1 := g0StarB_seq_ctx pE1.1 pE1.2
                  (fun B dB => hStep1 _ _ _ _ _ _ eS1 B (fun φ hφ => r01 _ (s0B _ (hDef φ hφ))) dB) dR
                let dAll := ((g0StarB_seq_ctx pE0.1 pE0.2
                  (fun B dB => hStep0 _ _ _ _ _ _ eS0 B (fun φ hφ => s0B _ (hDef φ hφ)) dB)
                  dS1).ofZeroAdd).monoRank (Nat.zero_le 1)
                refine dAll.mono (polyCost_mono ?_ ΓB (chOut.wire N :: Δ))
                rw [hWout]
                have hS4 : 4 ≤ S := by dsimp only [S]; omega
                have hS2_16 : 16 ≤ S2 := Nat.mul_le_mul hS4 hS4
                have hSS : 16 * S2 ≤ S4 := by
                  have hm := Nat.mul_le_mul hS2_16 (Nat.le_refl S2)
                  have hRe : S2 * S2 = S4 := by dsimp only [S4, S2]; rw [← Nat.mul_assoc]
                  rw [hRe] at hm; exact hm
                have h4S : 4 * S ≤ S2 := Nat.mul_le_mul hS4 (Nat.le_refl S)
                have h4W : (4 + W) * (4 + W) * (4 + W) ≤ S * S * S :=
                  Nat.mul_le_mul (Nat.mul_le_mul (by dsimp only [S]; omega) (by dsimp only [S]; omega))
                    (by dsimp only [S]; omega)
                have hSt : (W + 1) * (45000 * ((4 + W) * (4 + W) * (4 + W))) ≤ 45000 * S4 := by
                  have hm := Nat.mul_le_mul (by dsimp only [S]; omega : W + 1 ≤ S) (Nat.mul_le_mul_left 45000 h4W)
                  have hRe : S * (45000 * (S * S * S)) = 45000 * S4 := by
                    dsimp only [S4]; rw [Nat.mul_left_comm S 45000, Nat.mul_comm S (S * S * S)]
                  rw [hRe] at hm; exact hm
                have hR1 : 25000 * ((4 + W + N) * (4 + W + N)) ≤ 25000 * S2 :=
                  Nat.mul_le_mul_left 25000 (Nat.mul_le_mul (by dsimp only [S]; omega) (by dsimp only [S]; omega))
                have hCS : N * (44 * N + 150 + (8 * N + 25) + 2) ≤ 200 * S2 := by
                  have hm := Nat.mul_le_mul (by dsimp only [S]; omega : N ≤ S)
                    (by dsimp only [S]; omega : 44 * N + 150 + (8 * N + 25) + 2 ≤ 200 * S)
                  have hRe : S * (200 * S) = 200 * S2 := by rw [Nat.mul_left_comm S 200 S]
                  rw [hRe] at hm; exact hm
                have hCtxN : N * (8 * N + 25) ≤ 40 * S2 := by
                  have hm := Nat.mul_le_mul (by dsimp only [S]; omega : N ≤ S)
                    (by dsimp only [S]; omega : 8 * N + 25 ≤ 40 * S)
                  have hRe : S * (40 * S) = 40 * S2 := by rw [Nat.mul_left_comm S 40 S]
                  rw [hRe] at hm; exact hm
                have hCtxW : (W + 2) * (8 * (W + 2) + 25) ≤ 40 * S2 := by
                  have hm := Nat.mul_le_mul (by dsimp only [S]; omega : W + 2 ≤ S)
                    (by dsimp only [S]; omega : 8 * (W + 2) + 25 ≤ 40 * S)
                  have hRe : S * (40 * S) = 40 * S2 := by rw [Nat.mul_left_comm S 40 S]
                  rw [hRe] at hm; exact hm
                dsimp only [S, S2, S4] at hS2_16 hSS h4S hSt hR1 hCS hCtxN hCtxW ⊢; omega)).mono
              (polyCost_mono (by
                have hS4 : 4 ≤ S := by dsimp only [S]; omega
                have hS2_16 : 16 ≤ S2 := Nat.mul_le_mul hS4 hS4
                have hSS : 16 * S2 ≤ S4 := by
                  have hm := Nat.mul_le_mul hS2_16 (Nat.le_refl S2)
                  have hRe : S2 * S2 = S4 := by dsimp only [S4, S2]; rw [← Nat.mul_assoc]
                  rw [hRe] at hm; exact hm
                have h4S : 4 * S ≤ S2 := Nat.mul_le_mul hS4 (Nat.le_refl S)
                dsimp only [S, S2, S4] at hS2_16 hSS h4S ⊢; omega) _ _))
          let dSplit := gStarB_caseSplit zF 1 rfl (Nat.le_refl 1) dT dF
          let dCut := gStarBCutQFreePoly 1 (chPrev.wire_atom N (Nat.le_refl N)).1
            (Nat.le_of_eq (chPrev.wire_atom N (Nat.le_refl N)).2) dIH dSplit
          refine dCut.mono (polyCost_mono ?_ Γ1 (chOut.wire N :: Δ))
          have hS4 : 4 ≤ S := by dsimp only [S]; omega
          have hS2_16 : 16 ≤ S2 := Nat.mul_le_mul hS4 hS4
          have hSS : 16 * S2 ≤ S4 := by
            have hm := Nat.mul_le_mul hS2_16 (Nat.le_refl S2)
            have hRe : S2 * S2 = S4 := by dsimp only [S4, S2]; rw [← Nat.mul_assoc]
            rw [hRe] at hm; exact hm
          have h4S : 4 * S ≤ S2 := Nat.mul_le_mul hS4 (Nat.le_refl S)
          dsimp only [StepC, S, S2, S4] at hS2_16 hSS h4S ⊢; omega)
      refine (dTop.dropRPoly (Rsz := 1) (Nat.le_of_eq (chOut.wire_atom N (Nat.le_refl N)).2)).mono
        (polyCost_mono ?_ Γ Δ)
      have hS4 : 4 ≤ S := by dsimp only [S]; omega
      have hS2_16 : 16 ≤ S2 := Nat.mul_le_mul hS4 hS4
      have hSS : 16 * S2 ≤ S4 := by
        have hm := Nat.mul_le_mul hS2_16 (Nat.le_refl S2)
        have hRe : S2 * S2 = S4 := by dsimp only [S4, S2]; rw [← Nat.mul_assoc]
        rw [hRe] at hm; exact hm
      have h4S : 4 * S ≤ S2 := Nat.mul_le_mul hS4 (Nat.le_refl S)
      have hStepAdd : (d' + 1 + 1) * StepC = (d' + 1) * StepC + StepC := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hStepAdd]
      dsimp only [StepC, S, S2, S4] at hS2_16 hSS h4S ⊢; omega

/-- Circuit-level bit-length width bound `|x| ≤ W` in `G_1^*` (`Wy := bitLen W`, `W + 1 ≤ N`). -/
def g1StarB_compileBitLen_le_width {W N : Nat} {c cTot : QCircuit}
    (x : Fin W → Nat) (hx : ∀ j, x j < c.size)
    (hExt : (compileFunc c bitLenFunc (fun _ : Fin 1 => x) (fun _ => hx)).circuit.Extends cTot)
    {b : Nat} {Γ Δ : List QForm} (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ)
    (hN : W + 1 ≤ N)
    (chOut : LeChain Γ
      (circuitBitVec b (compileFunc c bitLenFunc (fun _ : Fin 1 => x) (fun _ => hx)).wires)
      (bvConst (bitLen W) W) N 14000) :
    GStarBounded 1 Γ (chOut.wire N :: Δ)
      (polyCost ((W + 1) * (15000000 * ((4 + W + bitLen W + N) * (4 + W + bitLen W + N) *
        (4 + W + bitLen W + N) * (4 + W + bitLen W + N)))) Γ Δ) := by
  have hExt0 : (compileFuncCore bitLenFunc c (fun _ : Fin 1 => x) (fun _ => hx)).circuit.Extends cTot := hExt
  have eRZ : (addConstFalse c).circuit.Extends cTot := by
    dsimp only [compileFunc, compileFuncCore, bitLenFunc] at hExt0
    exact (addConstFalse c).circuit.extends_trans
      ((addConstFalse c).circuit.extends_of_logicExtends
        (compileLRNLoop (addConstFalse c).circuit x (addConstFalse c).wire _ (addConstFalse c).lt
          _ _ _ (Nat.le_max_right 0 W) _ _ W (Nat.le_refl W)).ext) hExt0
  have mZ : qIff (.fvar (b + (addConstFalse c).wire)) .bot ∈ Γ := mem_addConstFalse eRZ hDef
  have hNMax : Nat.max W (bitLen W) + 1 ≤ N := by
    have hbl := bitLen_le_self W
    have hm : Nat.max W (bitLen W) = W := Nat.max_eq_left hbl
    rw [hm]; exact hN
  exact g1StarB_bitLenLoop_le_const (hWbd := Nat.le_max_right 0 W)
    (Nat.zero_max W) rfl
    (by change Nat.max 0 (Nat.max 0 W + 1) = W + 1; simp only [Nat.zero_max])
    (by change Nat.max 0 (Nat.max 0 W + 1) = W + 1; simp only [Nat.zero_max])
    rfl (lt_two_pow_bitLen W) hNMax
    (fun c' curW prevW _ hcur hprev hEx {_ _} B hD dB =>
      g0StarB_bitLen_succStep_spec c' cTot curW prevW hcur hprev hEx B hD dB)
    (fun c' curW prevW _ hcur hprev hEx {_ _} B hD dB =>
      g0StarB_bitLen_succStep_spec c' cTot curW prevW hcur hprev hEx B hD dB)
    W (Nat.le_refl W) hExt0 hDef mZ chOut

/-- Bounded constant case-split in `G_1^*`: from `u ≤ bvConst Wy K` (`K < 2 ^ Wy`,
`Nat.max Wu Wy + 1 ≤ N`) and a branch proof `bvEqList (bvConst Wy y) u ++ Γ ⊢ Δ` for every
`y ≤ K`, derive `Γ ⊢ Δ` in size linear in `K + 1`. -/
def g1StarB_le_const_cases {Wu Wy N Pcase : Nat} {u : BitVecQ Wu} (hu : BitVecAtom u)
    (hN : Nat.max Wu Wy + 1 ≤ N) :
    ∀ (K : Nat) (_hK : K < 2 ^ Wy) {Γ Δ : List QForm}
      (ch : LeChain Γ u (bvConst Wy K) N 14000), ch.wire N ∈ Γ →
      (∀ (y : Nat) (_hy : y ≤ K) {Γ' : List QForm}, (∀ a ∈ Γ, a ∈ Γ') →
        GStarBounded 1 (bvEqList (bvConst Wy y) u ++ Γ') Δ
          (polyCost Pcase (bvEqList (bvConst Wy y) u ++ Γ') Δ)) →
      GStarBounded 1 Γ Δ
        (polyCost ((K + 1) * (Pcase + 400000 * ((4 + Wu + Wy + N) * (4 + Wu + Wy + N)))) Γ Δ)
  | 0, _, Γ, Δ, ch, hTop, hCase => by
      let S := 4 + Wu + Wy + N
      let S2 := S * S
      let Γ0 := qIff .bot .bot :: Γ
      have s0 : ∀ a ∈ Γ, a ∈ Γ0 := fun _ h => List.mem_cons_of_mem _ h
      have hBotV : ∀ j, 0 ≤ j → j < N → qIff (bitAt (bvConst Wy 0) j) .bot ∈ Γ0 := fun j _ _ => by
        have hb : bitAt (bvConst Wy 0) j = .bot := by
          dsimp only [bitAt, bvConst]
          split
          · simp
          · rfl
        rw [hb]; exact List.mem_cons_self
      let Pstep := (N + 1) * 16000 + 35000
      let dStep : ∀ {Δ' : List QForm} (B : Nat),
          GStarBounded 0 (bvEqList (bvConst Wy 0) u ++ Γ0) Δ' B →
          GStarBounded 0 Γ0 Δ' (B + polyCost (Nat.max Wy Wu * (Pstep + 7 + 2) + Pstep + 1) Γ0 Δ') :=
        fun {Δ'} B dB =>
          g0StarBAccumCuts (Γ := Γ0) (Δ := Δ')
            (bvBitEq (bvConst Wy 0) u) (isQFree_bvBitEq (bitVecAtom_bvConst Wy 0) hu)
            Pstep 7 B (Nat.max Wy Wu)
            (fun k _ => Nat.le_of_eq (qSize_bvBitEq (bitVecAtom_bvConst Wy 0) hu k))
            (fun k hk => by
              have hkN : k < N := by
                have hLe1 : Wu ≤ N := Nat.le_trans (Nat.le_max_left Wu Wy) (Nat.le_of_lt hN)
                have hLe2 : Wy ≤ N := Nat.le_trans (Nat.le_max_right Wu Wy) (Nat.le_of_lt hN)
                have hm : Nat.max Wy Wu ≤ N := Nat.max_le.mpr ⟨hLe2, hLe1⟩
                exact Nat.lt_of_lt_of_le hk hm
              let Γk := accumList (bvBitEq (bvConst Wy 0) u) k ++ Γ0
              have sK : ∀ a ∈ Γ0, a ∈ Γk := fun _ h => List.mem_append_right _ h
              have hb0 : bitAt (bvConst Wy 0) k = .bot := by
                dsimp only [bitAt, bvConst]; split <;> simp
              let dZ := g0StarB_le_tail_zero hu (bitVecAtom_bvConst Wy 0)
                (ch.weaken (fun _ h => sK _ (s0 _ h))) (sK _ (s0 _ hTop)) 0
                (fun j h0 hj => sK _ (hBotV j h0 hj)) k (Nat.zero_le k) hkN (Δ := bvBitEq (bvConst Wy 0) u k :: Δ')
              let dFlip := g0StarBRuleR (k := 1) ![bitAt u k] (fun r => by fin_cases r; exact isQFree_bitAt hu k)
                [BoolForm.iff (.var 0) .bot] (BoolForm.iff .bot (.var 0))
                (qIff (bitAt u k) .bot :: Γk) Δ' (by decide)
                (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact List.mem_cons_self)
                1 (Nat.le_refl 1) (fun r => by fin_cases r; exact Nat.le_of_eq (qSize_bitAt hu k))
                (by decide) (by decide)
                ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩
              have hEqB : BoolForm.inst ![bitAt u k] (BoolForm.iff .bot (.var 0)) = bvBitEq (bvConst Wy 0) u k := by
                change qIff .bot (bitAt u k) = bvBitEq (bvConst Wy 0) u k
                dsimp only [bvBitEq]; rw [hb0]
              have hQFZ : IsQFree (qIff (bitAt u k) .bot) = true := isQFree_qIff (isQFree_bitAt hu k) rfl
              have hSzZ : qSize (qIff (bitAt u k) .bot) ≤ 7 := by
                dsimp only [qIff]; simp only [qSize, qSize_bitAt hu k]; decide
              let dFlipC : GStarBounded 0 (qIff (bitAt u k) .bot :: Γk) (bvBitEq (bvConst Wy 0) u k :: Δ')
                  (polyCost (400 * 1 + 1000) (qIff (bitAt u k) .bot :: Γk) (bvBitEq (bvConst Wy 0) u k :: Δ')) :=
                (dFlip.castHeadR hEqB).mono (by rw [hEqB])
              exact ((g0StarBCutPolyGen 7 hQFZ hSzZ dZ dFlipC).dropRPoly
                (Rsz := 7) (Nat.le_of_eq (qSize_bvBitEq (bitVecAtom_bvConst Wy 0) hu k))).mono
                (polyCost_mono (by
                  have hR : (N + 1) * (14000 + 2000) = (N + 1) * 16000 := rfl
                  dsimp only [Pstep]; omega) Γk Δ')) dB
      let dLifted := g1StarB_lift_bvEq (bitVecAtom_bvConst Wy 0) hu dStep
        (hCase 0 (Nat.le_refl 0) s0)
      let dBot := (g0StarB_bot_iff_bot1400 (Γ := Γ) (Δ := Δ)).monoRank (Nat.zero_le 1)
      let dOut := gStarBCutQFreePoly 7 rfl (by dsimp only [qIff]; simp only [qSize]; decide) dBot dLifted
      refine dOut.mono (polyCost_mono ?_ Γ Δ)
      have hS4 : 4 ≤ S := by dsimp only [S]; omega
      have hS2_16 : 16 ≤ S2 := Nat.mul_le_mul hS4 hS4
      have h4S : 4 * S ≤ S2 := Nat.mul_le_mul hS4 (Nat.le_refl S)
      have hMaxS : Nat.max Wy Wu ≤ S := Nat.max_le.mpr ⟨by dsimp only [S]; omega, by dsimp only [S]; omega⟩
      have hR1 : (N + 1) * 16000 = 16000 * (N + 1) := Nat.mul_comm (N + 1) 16000
      have hStepB : Pstep + 7 + 2 ≤ 30000 * S := by dsimp only [Pstep, S]; rw [hR1]; omega
      have hProd : Nat.max Wy Wu * (Pstep + 7 + 2) ≤ 30000 * S2 := by
        have hm := Nat.mul_le_mul hMaxS hStepB
        have hRe : S * (30000 * S) = 30000 * S2 := by rw [Nat.mul_left_comm S 30000 S]
        rw [hRe] at hm; exact hm
      have hPstepLe : Pstep ≤ 30000 * S := by dsimp only [Pstep, S]; rw [hR1]; omega
      rw [Nat.zero_add, Nat.one_mul]
      dsimp only [S, S2] at hS2_16 h4S hMaxS hProd hPstepLe ⊢; omega
  | K' + 1, hK, Γ, Δ, ch, hTop, hCase => by
      let S := 4 + Wu + Wy + N
      let S2 := S * S
      let StepC := Pcase + 400000 * S2
      have hNMax : Nat.max Wu Wy ≤ N := by omega
      have hNMaxRev : Nat.max Wy Wu ≤ N :=
        Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_max_right Wu Wy) hNMax,
          Nat.le_trans (Nat.le_max_left Wu Wy) hNMax⟩
      have hWyLtN : Wy < N := by have h2 : Wy ≤ Nat.max Wu Wy := Nat.le_max_right Wu Wy; omega
      let dTop := g1StarB_withLeChain hu (bitVecAtom_bvConst Wy K') N
        ((K' + 1) * StepC + Pcase + 350000 * S2) hNMax
        (Γ := Γ) (Δ := Δ)
        (fun {Γ1} s01 chPrev => by
          let dT := g1StarB_le_const_cases hu hN K' (Nat.lt_of_succ_lt hK)
            (chPrev.weaken (fun _ h => List.mem_cons_of_mem _ h)) List.mem_cons_self
            (fun y hy {_} s' => hCase y (Nat.le_succ_of_le hy)
              (fun _ h => s' _ (List.mem_cons_of_mem _ (s01 _ h)))) (Δ := Δ)
          let ΓF := .neg (chPrev.wire N) :: Γ1
          have s1F : ∀ a ∈ Γ1, a ∈ ΓF := fun _ h => List.mem_cons_of_mem _ h
          let dF := g1StarB_withLeChain (bitVecAtom_bvConst Wy (K' + 1)) hu N
            (Pcase + 300000 * S2) hNMaxRev (Γ := ΓF) (Δ := Δ)
            (fun {Γ2} sF2 chRev => by
              have s02 : ∀ a ∈ Γ, a ∈ Γ2 := fun _ h => sF2 _ (s1F _ (s01 _ h))
              let pSC : Nat → QForm := bvSuccBit (bvConst Wy K') (bvConst Wy (K' + 1))
              let dStepEq : ∀ {Δ' : List QForm} (B : Nat),
                  GStarBounded 0 (bvEqList (bvConst Wy (K' + 1)) u ++ Γ2) Δ' B →
                  GStarBounded 0 Γ2 Δ' (B + polyCost (250000 * S2) Γ2 Δ') := fun {Δ'} B dB => by
                let Γ2S := accumList pSC N ++ Γ2
                have sS : ∀ a ∈ Γ2, a ∈ Γ2S := fun _ h => List.mem_append_right _ h
                let dAnti := g0StarB_leAntisym (bitVecAtom_bvConst Wy (K' + 1)) hu
                  (B + polyCost (32 + 0 + 0)
                    (bvEqListN (bvConst Wy (K' + 1)) u N ++ (chRev.wire N :: Γ2S)) Δ')
                  (chRev.weaken (fun _ h => List.mem_cons_of_mem _ (sS _ h)))
                  (ch.weaken (fun _ h => List.mem_cons_of_mem _ (sS _ (s02 _ h))))
                  List.mem_cons_self (List.mem_cons_of_mem _ (sS _ (s02 _ hTop)))
                  (by
                    have hSub : ∀ a ∈ bvEqList (bvConst Wy (K' + 1)) u ++ Γ2,
                        a ∈ bvEqListN (bvConst Wy (K' + 1)) u N ++ (chRev.wire N :: Γ2S) := fun a ha => by
                      rcases List.mem_append.mp ha with h1 | h2
                      · dsimp only [bvEqList, bvEqListN] at h1
                        rcases mem_accumList_inv h1 with ⟨k, hk, rfl⟩
                        exact List.mem_append_left _ (mem_accumList_of_lt _ (Nat.lt_of_lt_of_le hk hNMaxRev))
                      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (sS _ h2))
                    exact dB.subsetPoly (K := 0) (Q := 0) hSub (fun _ h => h)
                      (by
                        simp only [List.length_append, List.length_cons, bvEqList, bvEqListN,
                          accumList_length, Γ2S]; omega)
                      (by
                        have hSubQ : qListSize (bvEqList (bvConst Wy (K' + 1)) u) ≤
                            qListSize (bvEqListN (bvConst Wy (K' + 1)) u N) := by
                          dsimp only [bvEqList, bvEqListN]
                          have hMono : ∀ a b, a ≤ b → qListSize (accumList (bvBitEq (bvConst Wy (K' + 1)) u) a) ≤
                              qListSize (accumList (bvBitEq (bvConst Wy (K' + 1)) u) b) := by
                            intro a b hab
                            induction hab with
                            | refl => exact Nat.le_refl _
                            | step _ ih => simp only [accumList, qListSize]; omega
                          exact hMono _ _ hNMaxRev
                        simp only [seqSize, qListSize_append, qListSize, Γ2S]; omega))
                let dIff := g0StarB_succ_le_iff_not_le hu (bitVecAtom_bvConst Wy K')
                  (bitVecAtom_bvConst Wy (K' + 1))
                  (chPrev.weaken (fun _ h => sS _ (sF2 _ (s1F _ h)))) (chRev.weaken sS) hWyLtN
                  (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))
                  (Δ := chRev.wire N :: Δ')
                let qI := qIff (chRev.wire N) (.neg (chPrev.wire N))
                have hQFI : IsQFree qI = true := isQFree_qIff (chRev.wire_atom N (Nat.le_refl N)).1
                  (by have h := (chPrev.wire_atom N (Nat.le_refl N)).1
                      simp only [IsQFree, noQuant, lcQ, Bool.and_eq_true] at h ⊢; exact h)
                have hSzI : qSize qI ≤ 9 := by
                  dsimp only [qI, qIff]; simp only [qSize, (chRev.wire_atom N (Nat.le_refl N)).2,
                    (chPrev.wire_atom N (Nat.le_refl N)).2]; decide
                let dMpRev := g0StarBRuleR (k := 2) ![chRev.wire N, chPrev.wire N]
                  (fun r => by
                    fin_cases r
                    · exact (chRev.wire_atom N (Nat.le_refl N)).1
                    · exact (chPrev.wire_atom N (Nat.le_refl N)).1)
                  [BoolForm.iff (.var 0) (.neg (.var 1)), .neg (.var 1)] (.var 0)
                  (qI :: Γ2S) Δ' (by decide)
                  (fun g hg => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                    rcases hg with rfl | rfl
                    · exact List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (sS _ (sF2 _ List.mem_cons_self)))
                  1 (Nat.le_refl 1)
                  (fun r => by
                    fin_cases r
                    · exact Nat.le_of_eq (chRev.wire_atom N (Nat.le_refl N)).2
                    · exact Nat.le_of_eq (chPrev.wire_atom N (Nat.le_refl N)).2)
                  (by decide) (by decide)
                  ⟨(fun g hg => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                    rcases hg with rfl | rfl <;> decide), by decide⟩
                let dRev := (g0StarBCutPolyGen 9 hQFI hSzI dIff (dMpRev.castHeadR rfl)).dropRPoly
                  (Rsz := 1) (Nat.le_of_eq (chRev.wire_atom N (Nat.le_refl N)).2)
                let dCutRev : GStarBounded 0 Γ2S Δ' (B + polyCost (200000 * S2) Γ2S Δ') :=
                  ⟨.cut (chRev.wire N) (isSigmaQ_of_isQFree 0 (chRev.wire_atom N (Nat.le_refl N)).1)
                      dRev.proof dAnti.proof, by
                    have h32 : polyCost (32 + 0 + 0)
                        (bvEqListN (bvConst Wy (K' + 1)) u N ++ (chRev.wire N :: Γ2S)) Δ' ≤
                        polyCost (32 + N + 7 * N) (chRev.wire N :: Γ2S) Δ' :=
                      Nat.le_trans
                        (polyCost_ext (P₁ := 32) (P₂ := 32 + N + 7 * N) (K := N) (Q := 7 * N)
                          (chRev.wire N :: Γ2S) Δ' (bvEqListN (bvConst Wy (K' + 1)) u N) []
                          (by simp [bvEqListN, accumList_length])
                          (by simp only [bvEqListN, qListSize, Nat.add_zero]
                              have hq := qListSize_accumList_le (bvBitEq (bvConst Wy (K' + 1)) u) 7 N
                                (fun k _ => Nat.le_of_eq (qSize_bvBitEq (bitVecAtom_bvConst Wy (K' + 1)) hu k))
                              rw [Nat.mul_comm]; exact hq)
                          (by omega) (by omega))
                        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
                    have hAntiB : gStarSize dAnti.proof ≤
                        B + polyCost ((N + 1) * 60000 + 60000) (chRev.wire N :: Γ2S) Δ' := by
                      refine Nat.le_trans dAnti.size_le ?_
                      rw [Nat.add_assoc]
                      refine Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_right h32 _) ?_) B
                      have hS := polyCost_add_self (P₁ := 32 + N + 7 * N)
                        (P₂ := (N + 1) * (2 * 14000 + 2 * 14000 + 3200) + 2 * 14000 + 2 * 14000 + 3200)
                        (chRev.wire N :: Γ2S) Δ'
                      exact Nat.le_trans hS (polyCost_mono (by
                        have hR : (N + 1) * (2 * 14000 + 2 * 14000 + 3200) = 59200 * (N + 1) :=
                          Nat.mul_comm (N + 1) 59200
                        have hR2 : (N + 1) * 60000 = 60000 * (N + 1) := Nat.mul_comm (N + 1) 60000
                        rw [hR, hR2]; omega) _ _)
                    have hC1 : polyCost ((N + 1) * 60000 + 60000) (chRev.wire N :: Γ2S) Δ' ≤
                        polyCost ((N + 1) * 60000 + 60002) Γ2S Δ' :=
                      Nat.le_trans (by
                        simpa only [List.nil_append, List.cons_append] using
                          polyCost_ext (P₁ := (N + 1) * 60000 + 60000) (P₂ := (N + 1) * 60000 + 60002)
                            (K := 1) (Q := 1) Γ2S Δ' [chRev.wire N] []
                            (by simp) (by simp only [qListSize, (chRev.wire_atom N (Nat.le_refl N)).2]; omega)
                            (by omega) (by omega))
                        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
                    have hSeq : seqSize Γ2S Δ' ≤ polyCost 1 Γ2S Δ' := seqSize_le_polyCost Γ2S Δ'
                    have hS4 : 4 ≤ S := by dsimp only [S]; omega
                    have hS2_16 : 16 ≤ S2 := Nat.mul_le_mul hS4 hS4
                    have h4S : 4 * S ≤ S2 := Nat.mul_le_mul hS4 (Nat.le_refl S)
                    have hSucc : (N + 1) * (14000 + 14000 + 8000 * N + 26000) ≤ 65000 * S2 := by
                      have hm := Nat.mul_le_mul (by dsimp only [S]; omega : N + 1 ≤ S)
                        (by dsimp only [S]; omega : 14000 + 14000 + 8000 * N + 26000 ≤ 65000 * S)
                      have hRe' : S * (65000 * S) = 65000 * S2 := by rw [Nat.mul_left_comm S 65000 S]
                      rw [hRe'] at hm; exact hm
                    have hTr : (N + 1) * 60000 = 60000 * (N + 1) := Nat.mul_comm (N + 1) 60000
                    have hSum1 := polyCost_add_self (P₁ := (N + 1) * 60000 + 60002)
                      (P₂ := ((N + 1) * (14000 + 14000 + 8000 * N + 26000) + 14000 + 14000 +
                        9000 * N + 28000) + (400 * 1 + 1000) + 9 + 5 + 1 + 2) Γ2S Δ'
                    have hSum2 := polyCost_add_self
                      (P₁ := ((N + 1) * 60000 + 60002) +
                        (((N + 1) * (14000 + 14000 + 8000 * N + 26000) + 14000 + 14000 +
                          9000 * N + 28000) + (400 * 1 + 1000) + 9 + 5 + 1 + 2))
                      (P₂ := 1) Γ2S Δ'
                    have hAll : polyCost ((N + 1) * 60000 + 60000) (chRev.wire N :: Γ2S) Δ' +
                        polyCost (((N + 1) * (14000 + 14000 + 8000 * N + 26000) + 14000 + 14000 +
                          9000 * N + 28000) + (400 * 1 + 1000) + 9 + 5 + 1 + 2) Γ2S Δ' +
                        seqSize Γ2S Δ' ≤ polyCost (200000 * S2) Γ2S Δ' := by
                      refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right hC1 _) hSeq) ?_
                      refine Nat.le_trans (Nat.add_le_add_right hSum1 _)
                        (Nat.le_trans hSum2 (polyCost_mono ?_ Γ2S Δ'))
                      rw [hTr]; dsimp only [S, S2] at hS2_16 h4S hSucc ⊢; omega
                    have hRevB := dRev.size_le
                    simp only [gStarSize]; omega⟩
                have pECLen : (accumList pSC N).length ≤ N := by rw [accumList_length]
                have pECSz : qListSize (accumList pSC N) ≤ N * (8 * N + 25) :=
                  qListSize_accumList_le pSC (8 * N + 25) N
                    (fun k hk => Nat.le_trans (qSize_bvSuccBit_le (bitVecAtom_bvConst Wy K')
                      (bitVecAtom_bvConst Wy (K' + 1)) k) (by omega))
                refine (g0StarB_seq_ctx pECLen pECSz
                  (fun B' dB' => g0StarBAccumCuts pSC
                    (fun k => isQFree_bvSuccBit (bitVecAtom_bvConst Wy K') (bitVecAtom_bvConst Wy (K' + 1)) k)
                    (44 * N + 150) (8 * N + 25) B' N
                    (fun k hk => Nat.le_trans (qSize_bvSuccBit_le (bitVecAtom_bvConst Wy K')
                      (bitVecAtom_bvConst Wy (K' + 1)) k) (by omega))
                    (fun k hk => ((g0StarB_bvSuccBit_bvConst hK k).dropRPoly
                      (Rsz := 8 * N + 25) (Nat.le_trans (qSize_bvSuccBit_le (bitVecAtom_bvConst Wy K')
                        (bitVecAtom_bvConst Wy (K' + 1)) k) (by omega))).mono
                      (polyCost_mono (by omega) _ _)) dB')
                  dCutRev).mono (Nat.add_le_add_left (polyCost_mono (by
                    have hS4 : 4 ≤ S := by dsimp only [S]; omega
                    have hS2_16 : 16 ≤ S2 := Nat.mul_le_mul hS4 hS4
                    have h4S : 4 * S ≤ S2 := Nat.mul_le_mul hS4 (Nat.le_refl S)
                    have hCS : N * (44 * N + 150 + (8 * N + 25) + 2) ≤ 200 * S2 := by
                      have hm := Nat.mul_le_mul (by dsimp only [S]; omega : N ≤ S)
                        (by dsimp only [S]; omega : 44 * N + 150 + (8 * N + 25) + 2 ≤ 200 * S)
                      have hRe : S * (200 * S) = 200 * S2 := by rw [Nat.mul_left_comm S 200 S]
                      rw [hRe] at hm; exact hm
                    have hCtxN : N * (8 * N + 25) ≤ 40 * S2 := by
                      have hm := Nat.mul_le_mul (by dsimp only [S]; omega : N ≤ S)
                        (by dsimp only [S]; omega : 8 * N + 25 ≤ 40 * S)
                      have hRe : S * (40 * S) = 40 * S2 := by rw [Nat.mul_left_comm S 40 S]
                      rw [hRe] at hm; exact hm
                    dsimp only [S, S2] at hS2_16 h4S hCS hCtxN ⊢; omega) Γ2 Δ') B)
              exact (g1StarB_lift_bvEq (bitVecAtom_bvConst Wy (K' + 1)) hu dStepEq
                (hCase (K' + 1) (Nat.le_refl _) s02)).mono (polyCost_mono (by
                  have hS4 : 4 ≤ S := by dsimp only [S]; omega
                  have hS2_16 : 16 ≤ S2 := Nat.mul_le_mul hS4 hS4
                  have h4S : 4 * S ≤ S2 := Nat.mul_le_mul hS4 (Nat.le_refl S)
                  have hMaxS : Nat.max Wy Wu ≤ S :=
                    Nat.max_le.mpr ⟨by dsimp only [S]; omega, by dsimp only [S]; omega⟩
                  dsimp only [S, S2] at hS2_16 h4S hMaxS ⊢; omega) Γ2 Δ))
          exact (gStarB_caseSplit (chPrev.wire N) 1 (isSigmaQ_of_isQFree 1 (by
              have h := (chPrev.wire_atom N (Nat.le_refl N)).1
              simp only [IsQFree, noQuant, lcQ, Bool.and_eq_true] at h ⊢
              exact h)) (Nat.le_of_eq (chPrev.wire_atom N (Nat.le_refl N)).2) dT dF).mono
            (polyCost_mono (by
              have hS4 : 4 ≤ S := by dsimp only [S]; omega
              have hS2_16 : 16 ≤ S2 := Nat.mul_le_mul hS4 hS4
              have h4S : 4 * S ≤ S2 := Nat.mul_le_mul hS4 (Nat.le_refl S)
              dsimp only [StepC, S, S2] at hS2_16 h4S ⊢; omega) Γ1 Δ))
      refine dTop.mono (polyCost_mono ?_ Γ Δ)
      have hS4 : 4 ≤ S := by dsimp only [S]; omega
      have hS2_16 : 16 ≤ S2 := Nat.mul_le_mul hS4 hS4
      have h4S : 4 * S ≤ S2 := Nat.mul_le_mul hS4 (Nat.le_refl S)
      have hStepAdd : (K' + 1 + 1) * StepC = (K' + 1) * StepC + StepC := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hStepAdd]
      dsimp only [StepC, S, S2] at hS2_16 h4S ⊢; omega

end PNP.S12ToG1Star
