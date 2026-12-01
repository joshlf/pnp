/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SOToQBFTranslation

/-!
# Constructive `G_i^*` Block-Quantifier, Substitution, and Comprehension Combinators

Building on `PNP.SOToQBFTranslation`, this module constructs the choice-free propositional sequent
combinators and polynomial size bounds in `GStarProof` needed to compile arbitrary-level
second-order bounded arithmetic proofs (`V⁰`, `V⁰_ext`, `V^i`, `V`) into quantified propositional
proofs (`G_i^*`, `G_i`, `G`):

1. **`Π^q_r` & `Σ^q_r ∪ Π^q_r` Cuts and General Structural Exchange (`gStarPiCut`,
   `gStarSigOrPiCut`, `gStarStruct`):** Admissible dual cuts and polynomial-overhead structural
   weakening, contraction, and permutation.
2. **Bounded-Quantifier & Simultaneous Block-Quantifier Combinators (`gStarQConjProj`,
   `gStarQDisjInj`, `gStarExBlockR`, `gStarAllBlockL`, `gStarAllBlockR`, `gStarExBlockL`,
   `gStarExBlockCongr`, `gStarAllBlockCongr`):** Capture-free simultaneous `m`-bit quantifier
   introduction, elimination, and congruence with linear-in-`m` size growth (avoiding iterated
   exponential substitution blowup).
3. **Cut-Free `Σ^B_0`-String Substitution & Comprehension (`gStarSubstStrEquiv`,
   `gStarCompAxiom`):** Explicit cut-free `G_0^*` equivalence proofs for `SOFormula.substStr`
   and `Σ^B_0`-Comprehension axioms with uniform `PolyDom` size bounds.
-/

set_option autoImplicit false

namespace PNP.SecondOrderPHHierarchy

open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith
open PNP.SecondOrderPSpaceExpArith
open PNP.QuantifiedFregeG hiding updateEnv

/-! ## Section 1: Constructive `GStarProof` Structural & Block-Quantifier Combinators -/

/-- Cast the antecedent list of a `GStarProof` along propositional equality. -/
def gStarCastL {r : Nat} {Γ₁ Γ₂ Δ : List QForm} (h : Γ₁ = Γ₂)
    (d : GStarProof r Γ₁ Δ) : GStarProof r Γ₂ Δ :=
  h ▸ d

/-- Cast the succedent list of a `GStarProof` along propositional equality. -/
def gStarCastR {r : Nat} {Γ Δ₁ Δ₂ : List QForm} (h : Δ₁ = Δ₂)
    (d : GStarProof r Γ Δ₁) : GStarProof r Γ Δ₂ :=
  h ▸ d

/-- `gStarCastL` preserves `gStarSize` identically. -/
@[simp] theorem gStarSize_castL {r : Nat} {Γ₁ Γ₂ Δ : List QForm} (h : Γ₁ = Γ₂)
    (d : GStarProof r Γ₁ Δ) : gStarSize (gStarCastL h d) = gStarSize d := by
  subst h; rfl

/-- `gStarCastR` preserves `gStarSize` identically. -/
@[simp] theorem gStarSize_castR {r : Nat} {Γ Δ₁ Δ₂ : List QForm} (h : Δ₁ = Δ₂)
    (d : GStarProof r Γ Δ₁) : gStarSize (gStarCastR h d) = gStarSize d := by
  subst h; rfl

/-- `gStarSize` unfolding for `GStarProof.exR`. -/
@[simp] theorem gStarSize_exR {r : Nat} {Γ Δ : List QForm} (A B : QForm) (hB : IsQFree B = true)
    (d : GStarProof r Γ (openQ 0 B A :: Δ)) :
    gStarSize (.exR A B hB d) = seqSize Γ (.ex A :: Δ) + gStarSize d := rfl

/-- `gStarSize` unfolding for `GStarProof.allL`. -/
@[simp] theorem gStarSize_allL {r : Nat} {Γ Δ : List QForm} (A B : QForm) (hB : IsQFree B = true)
    (d : GStarProof r (openQ 0 B A :: Γ) Δ) :
    gStarSize (.allL A B hB d) = seqSize (.all A :: Γ) Δ + gStarSize d := rfl

/-- `gStarSize` unfolding for `GStarProof.allR`. -/
@[simp] theorem gStarSize_allR {r : Nat} {Γ Δ : List QForm} (A : QForm) (q : Nat)
    (hF : freshForSeq q Γ Δ A = true) (d : GStarProof r Γ (openQ 0 (.fvar q) A :: Δ)) :
    gStarSize (.allR A q hF d) = seqSize Γ (.all A :: Δ) + gStarSize d := rfl

/-- `gStarSize` unfolding for `GStarProof.exL`. -/
@[simp] theorem gStarSize_exL {r : Nat} {Γ Δ : List QForm} (A : QForm) (q : Nat)
    (hF : freshForSeq q Γ Δ A = true) (d : GStarProof r (openQ 0 (.fvar q) A :: Γ) Δ) :
    gStarSize (.exL A q hF d) = seqSize (.ex A :: Γ) Δ + gStarSize d := rfl

/-- Cut on a `Π^q_r` formula `A` in `GStarProof r` by cutting its `Σ^q_r` negation `.neg A`. -/
def gStarPiCut {r : Nat} {Γ Δ : List QForm} (A : QForm) (hPi : IsPiQ r A = true)
    (d₁ : GStarProof r Γ (A :: Δ)) (d₂ : GStarProof r (A :: Γ) Δ) :
    GStarProof r Γ Δ :=
  .cut (.neg A) (by simpa [isSigmaQ_neg] using hPi) (.negR A d₂) (.negL A d₁)

/-- Linear size bound for `gStarPiCut`. -/
theorem gStarPiCut_size {r : Nat} {Γ Δ : List QForm} (A : QForm) (hPi : IsPiQ r A = true)
    (d₁ : GStarProof r Γ (A :: Δ)) (d₂ : GStarProof r (A :: Γ) Δ) :
    gStarSize (gStarPiCut A hPi d₁ d₂) ≤
      gStarSize d₁ + gStarSize d₂ + 3 * seqSize Γ Δ + 2 * qSize A + 4 := by
  simp only [gStarPiCut, gStarSize, seqSize, qListSize, qSize]
  omega

/-- Cut on any `Σ^q_r ∪ Π^q_r` formula `A` in `GStarProof r`. -/
def gStarSigOrPiCut {r : Nat} {Γ Δ : List QForm} (A : QForm) (h : isSigOrPi r A = true)
    (d₁ : GStarProof r Γ (A :: Δ)) (d₂ : GStarProof r (A :: Γ) Δ) :
    GStarProof r Γ Δ :=
  if hS : IsSigmaQ r A = true then
    .cut A hS d₁ d₂
  else
    have hP : IsPiQ r A = true := by
      simp only [isSigOrPi, Bool.or_eq_true] at h
      exact h.resolve_left hS
    gStarPiCut A hP d₁ d₂

/-- Linear size bound for `gStarSigOrPiCut`. -/
theorem gStarSigOrPiCut_size {r : Nat} {Γ Δ : List QForm} (A : QForm) (h : isSigOrPi r A = true)
    (d₁ : GStarProof r Γ (A :: Δ)) (d₂ : GStarProof r (A :: Γ) Δ) :
    gStarSize (gStarSigOrPiCut A h d₁ d₂) ≤
      gStarSize d₁ + gStarSize d₂ + 3 * seqSize Γ Δ + 2 * qSize A + 4 := by
  dsimp only [gStarSigOrPiCut]
  split_ifs with hS
  · simp only [gStarSize]; omega
  · exact gStarPiCut_size A _ d₁ d₂

/-- Computable decomposition `xs = p.1 ++ A :: p.2` given `A ∈ xs`. -/
def findSplitMem (A : QForm) : (xs : List QForm) → A ∈ xs →
    { p : List QForm × List QForm // xs = p.1 ++ A :: p.2 }
  | [], h => False.elim (List.not_mem_nil h)
  | x :: rest, h =>
      if hx : x = A then
        ⟨([], rest), by subst hx; rfl⟩
      else
        let ⟨(pre, post), heq⟩ := findSplitMem A rest (by
          rcases List.mem_cons.mp h with rfl | hr
          · exact False.elim (hx rfl)
          · exact hr)
        ⟨(x :: pre, post), by simp [heq]⟩

/-- Contract a leading formula `A` into an existing occurrence of `A ∈ Γ'`. -/
def gStarAbsorbOneL {r : Nat} {Γ' Δ : List QForm} (A : QForm) (hA : A ∈ Γ')
    (d : GStarProof r (A :: Γ') Δ) : GStarProof r Γ' Δ :=
  let ⟨(pre, post), heq⟩ := findSplitMem A Γ' hA
  have heq1 : A :: Γ' = ([A] ++ pre) ++ A :: post := by simp [heq]
  let d1 : GStarProof r (A :: A :: (pre ++ post)) Δ :=
    gStarCastL (by simp) (gStarMoveLLeft [A] A pre (suf := post) (gStarCastL heq1 d))
  let d2 : GStarProof r ([] ++ A :: (pre ++ post)) Δ := .contractL A d1
  gStarCastL heq.symm (gStarCastL (by simp) (gStarMoveLRight [] A pre (suf := post) d2))

/-- Size bound for `gStarAbsorbOneL`. -/
theorem gStarAbsorbOneL_size {r : Nat} {Γ' Δ : List QForm} (A : QForm) (hA : A ∈ Γ')
    (d : GStarProof r (A :: Γ') Δ) :
    gStarSize (gStarAbsorbOneL A hA d) ≤
      gStarSize d + (2 * Γ'.length + 2) * (qSize A + seqSize Γ' Δ + 2) := by
  dsimp only [gStarAbsorbOneL]
  rcases findSplitMem A Γ' hA with ⟨⟨pre, post⟩, heq⟩
  dsimp only
  have hlen : pre.length < Γ'.length := by simp [heq]
  have hsz_eq : qListSize pre + qSize A + qListSize post = qListSize Γ' := by
    simp only [heq, qListSize_append, qListSize]; omega
  have hm1 := gStarMoveLLeft_size [A] A pre (suf := post)
    (gStarCastL (by simp [heq]) d)
  have hm2 := gStarMoveLRight_size [] A pre (suf := post)
    (.contractL A (gStarCastL (by simp) (gStarMoveLLeft [A] A pre (suf := post)
      (gStarCastL (by simp [heq]) d))))
  simp only [gStarSize_castL, gStarSize, seqSize, qListSize_append, qListSize,
    List.nil_append, Nat.add_zero, Nat.add_assoc] at hm1 hm2 hsz_eq ⊢
  have hb1 : pre.length * (qSize A + (qListSize pre + (qSize A + (qListSize post + (qListSize Δ + 1))))) ≤
      Γ'.length * (qSize A + (qListSize Γ' + (qListSize Δ + 3))) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hb2 : pre.length * (qListSize pre + (qSize A + (qListSize post + (qListSize Δ + 1)))) ≤
      Γ'.length * (qSize A + (qListSize Γ' + (qListSize Δ + 3))) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

/-- Contract a leading RHS formula `A` into an existing occurrence of `A ∈ Δ'`. -/
def gStarAbsorbOneR {r : Nat} {Γ Δ' : List QForm} (A : QForm) (hA : A ∈ Δ')
    (d : GStarProof r Γ (A :: Δ')) : GStarProof r Γ Δ' :=
  let ⟨(pre, post), heq⟩ := findSplitMem A Δ' hA
  have heq1 : A :: Δ' = ([A] ++ pre) ++ A :: post := by simp [heq]
  let d1 : GStarProof r Γ (A :: A :: (pre ++ post)) :=
    gStarCastR (by simp) (gStarMoveRLeft [A] A pre (suf := post) (gStarCastR heq1 d))
  let d2 : GStarProof r Γ ([] ++ A :: (pre ++ post)) := .contractR A d1
  gStarCastR heq.symm (gStarCastR (by simp) (gStarMoveRRight [] A pre (suf := post) d2))

/-- Size bound for `gStarAbsorbOneR`. -/
theorem gStarAbsorbOneR_size {r : Nat} {Γ Δ' : List QForm} (A : QForm) (hA : A ∈ Δ')
    (d : GStarProof r Γ (A :: Δ')) :
    gStarSize (gStarAbsorbOneR A hA d) ≤
      gStarSize d + (2 * Δ'.length + 2) * (qSize A + seqSize Γ Δ' + 2) := by
  dsimp only [gStarAbsorbOneR]
  rcases findSplitMem A Δ' hA with ⟨⟨pre, post⟩, heq⟩
  dsimp only
  have hlen : pre.length < Δ'.length := by simp [heq]
  have hsz_eq : qListSize pre + qSize A + qListSize post = qListSize Δ' := by
    simp only [heq, qListSize_append, qListSize]; omega
  have hm1 := gStarMoveRLeft_size [A] A pre (suf := post)
    (gStarCastR (by simp [heq]) d)
  have hm2 := gStarMoveRRight_size [] A pre (suf := post)
    (.contractR A (gStarCastR (by simp) (gStarMoveRLeft [A] A pre (suf := post)
      (gStarCastR (by simp [heq]) d))))
  simp only [gStarSize_castR, gStarSize, seqSize, qListSize_append, qListSize,
    List.nil_append, Nat.add_zero, Nat.add_assoc] at hm1 hm2 hsz_eq ⊢
  have hb1 : pre.length * (qListSize Γ + (qSize A + (qListSize pre + (qSize A + (qListSize post + 1))))) ≤
      Δ'.length * (qSize A + (qListSize Γ + (qListSize Δ' + 3))) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hb2 : pre.length * (qListSize Γ + (qListSize pre + (qSize A + (qListSize post + 1)))) ≤
      Δ'.length * (qSize A + (qListSize Γ + (qListSize Δ' + 3))) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

/-- Weaken `extra` onto the back of `Γ` (`GStarProof r Γ Δ → GStarProof r (Γ ++ extra) Δ`). -/
def gStarWeakenBackL {r : Nat} : (extra : List QForm) → {Γ Δ : List QForm} →
    GStarProof r Γ Δ → GStarProof r (Γ ++ extra) Δ
  | [], _, _, d => gStarCastL (by simp) d
  | B :: rest, Γ, _, d =>
      let d1 : GStarProof r (Γ ++ [B]) _ :=
        gStarCastL (by simp) (gStarMoveLRight [] B Γ (suf := []) (gStarCastL (by simp) (.weakenL B d)))
      gStarCastL (by simp) (gStarWeakenBackL rest d1)

/-- Size bound for `gStarWeakenBackL`. -/
theorem gStarWeakenBackL_size {r : Nat} : (extra : List QForm) → {Γ Δ : List QForm} →
    (d : GStarProof r Γ Δ) →
    gStarSize (gStarWeakenBackL extra d) ≤
      gStarSize d + extra.length * (Γ.length + extra.length + 2) * (seqSize (Γ ++ extra) Δ + 2)
  | [], _, _, d => by simp [gStarWeakenBackL]
  | B :: rest, Γ, Δ, d => by
      dsimp only [gStarWeakenBackL]
      let d1 : GStarProof r (Γ ++ [B]) Δ :=
        gStarCastL (by simp) (gStarMoveLRight [] B Γ (suf := []) (gStarCastL (by simp) (.weakenL B d)))
      have hm := gStarMoveLRight_size [] B Γ (suf := []) (gStarCastL (by simp) (.weakenL B d))
      have hih := gStarWeakenBackL_size rest d1
      set S := seqSize (Γ ++ (B :: rest)) Δ + 2
      have hd1 : gStarSize d1 ≤ gStarSize d + (Γ.length + 1) * S := by
        dsimp only [d1]
        simp only [gStarSize_castL, gStarSize, List.nil_append, List.append_nil,
          seqSize, qListSize_append, qListSize] at hm ⊢
        have hle : qSize B + qListSize Γ + qListSize Δ + 1 ≤ S := by
          simp only [S, seqSize, qListSize_append, qListSize]; omega
        have hle2 : qListSize Γ + (qSize B + 0) + qListSize Δ + 1 ≤ S := by
          simp only [S, seqSize, qListSize_append, qListSize]; omega
        have hm' := Nat.mul_le_mul_left Γ.length hle2
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hS_eq : seqSize ((Γ ++ [B]) ++ rest) Δ + 2 = S := by
        simp only [S, seqSize, qListSize_append, qListSize]; omega
      rw [gStarSize_castL]
      change gStarSize (gStarWeakenBackL rest d1) ≤ _
      simp only [List.length_append, List.length_cons, List.length_nil, hS_eq] at hih ⊢
      nlinarith

/-- Weaken `extra` onto the back of `Δ` (`GStarProof r Γ Δ → GStarProof r Γ (Δ ++ extra)`). -/
def gStarWeakenBackR {r : Nat} : (extra : List QForm) → {Γ Δ : List QForm} →
    GStarProof r Γ Δ → GStarProof r Γ (Δ ++ extra)
  | [], _, _, d => gStarCastR (by simp) d
  | B :: rest, _, Δ, d =>
      let d1 : GStarProof r _ (Δ ++ [B]) :=
        gStarCastR (by simp) (gStarMoveRRight [] B Δ (suf := []) (gStarCastR (by simp) (.weakenR B d)))
      gStarCastR (by simp) (gStarWeakenBackR rest d1)

/-- Size bound for `gStarWeakenBackR`. -/
theorem gStarWeakenBackR_size {r : Nat} : (extra : List QForm) → {Γ Δ : List QForm} →
    (d : GStarProof r Γ Δ) →
    gStarSize (gStarWeakenBackR extra d) ≤
      gStarSize d + extra.length * (Δ.length + extra.length + 2) * (seqSize Γ (Δ ++ extra) + 2)
  | [], _, _, d => by simp [gStarWeakenBackR]
  | B :: rest, Γ, Δ, d => by
      dsimp only [gStarWeakenBackR]
      let d1 : GStarProof r Γ (Δ ++ [B]) :=
        gStarCastR (by simp) (gStarMoveRRight [] B Δ (suf := []) (gStarCastR (by simp) (.weakenR B d)))
      have hm := gStarMoveRRight_size [] B Δ (suf := []) (gStarCastR (by simp) (.weakenR B d))
      have hih := gStarWeakenBackR_size rest d1
      set S := seqSize Γ (Δ ++ (B :: rest)) + 2
      have hd1 : gStarSize d1 ≤ gStarSize d + (Δ.length + 1) * S := by
        dsimp only [d1]
        simp only [gStarSize_castR, gStarSize, List.nil_append, List.append_nil,
          seqSize, qListSize_append, qListSize] at hm ⊢
        have hle : qListSize Γ + (qSize B + qListSize Δ) + 1 ≤ S := by
          simp only [S, seqSize, qListSize_append, qListSize]; omega
        have hle2 : qListSize Γ + (qListSize Δ + (qSize B + 0)) + 1 ≤ S := by
          simp only [S, seqSize, qListSize_append, qListSize]; omega
        have hm' := Nat.mul_le_mul_left Δ.length hle2
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hS_eq : seqSize Γ ((Δ ++ [B]) ++ rest) + 2 = S := by
        simp only [S, seqSize, qListSize_append, qListSize]; omega
      rw [gStarSize_castR]
      change gStarSize (gStarWeakenBackR rest d1) ≤ _
      simp only [List.length_append, List.length_cons, List.length_nil, hS_eq] at hih ⊢
      nlinarith

private def gStarAbsorbListL {r : Nat} (Γ' : List QForm) : (Γ : List QForm) → {Δ : List QForm} →
    (∀ f ∈ Γ, f ∈ Γ') → GStarProof r (Γ ++ Γ') Δ → GStarProof r Γ' Δ
  | [], _, _, d => d
  | A :: rest, _, hL, d =>
      let d_rest : GStarProof r (rest ++ A :: Γ') _ :=
        gStarMoveLRight [] A rest (suf := Γ') d
      have hmem' : ∀ f ∈ rest, f ∈ A :: Γ' := fun f hf =>
        List.mem_cons_of_mem _ (hL f (List.mem_cons_of_mem _ hf))
      gStarAbsorbOneL A (hL A List.mem_cons_self) (gStarAbsorbListL (A :: Γ') rest hmem' d_rest)

private theorem gStarAbsorbListL_size {r : Nat} : (Γ : List QForm) → (Γ' Δ : List QForm) →
    (hL : ∀ f ∈ Γ, f ∈ Γ') → (d : GStarProof r (Γ ++ Γ') Δ) →
    gStarSize (gStarAbsorbListL Γ' Γ hL d) ≤
      gStarSize d + Γ.length * (3 * (Γ.length + Γ'.length) + 4) * (seqSize (Γ ++ Γ') Δ + 2)
  | [], _, _, _, d => by simp [gStarAbsorbListL]
  | A :: rest, Γ', Δ, hL, d => by
      dsimp only [gStarAbsorbListL]
      let d_rest := gStarMoveLRight [] A rest (suf := Γ') d
      let hmem' : ∀ f ∈ rest, f ∈ A :: Γ' := fun f hf =>
        List.mem_cons_of_mem _ (hL f (List.mem_cons_of_mem _ hf))
      have hm := gStarMoveLRight_size [] A rest (suf := Γ') d
      have hih := gStarAbsorbListL_size rest (A :: Γ') Δ hmem' d_rest
      have hab := gStarAbsorbOneL_size A (hL A List.mem_cons_self)
        (gStarAbsorbListL (A :: Γ') rest hmem' d_rest)
      set S := seqSize ((A :: rest) ++ Γ') Δ + 2
      have hS1 : seqSize ([] ++ rest ++ [A] ++ Γ') Δ ≤ S := by
        simp only [S, List.nil_append, seqSize, qListSize_append, qListSize]; omega
      have hS2 : seqSize (rest ++ (A :: Γ')) Δ + 2 = S := by
        simp only [S, seqSize, qListSize_append, qListSize]; omega
      have hS3 : qSize A + seqSize Γ' Δ + 2 ≤ S := by
        simp only [S, seqSize, qListSize_append, qListSize]; omega
      have hm' : gStarSize d_rest ≤ gStarSize d + rest.length * S :=
        Nat.le_trans hm (Nat.add_le_add_left (Nat.mul_le_mul_left rest.length hS1) _)
      rw [hS2] at hih
      simp only [List.length_cons] at hih ⊢
      have hab' : gStarSize (gStarAbsorbOneL A (hL A List.mem_cons_self)
          (gStarAbsorbListL (A :: Γ') rest hmem' d_rest)) ≤
          gStarSize (gStarAbsorbListL (A :: Γ') rest hmem' d_rest) + (2 * Γ'.length + 2) * S :=
        Nat.le_trans hab (Nat.add_le_add_left (Nat.mul_le_mul_left (2 * Γ'.length + 2) hS3) _)
      have hcoef : rest.length + rest.length * (3 * (rest.length + (Γ'.length + 1)) + 4) +
          (2 * Γ'.length + 2) ≤
          (rest.length + 1) * (3 * (rest.length + 1 + Γ'.length) + 4) := by nlinarith
      nlinarith

private def gStarAbsorbListR {r : Nat} (Δ' : List QForm) : (Δ : List QForm) → {Γ : List QForm} →
    (∀ g ∈ Δ, g ∈ Δ') → GStarProof r Γ (Δ ++ Δ') → GStarProof r Γ Δ'
  | [], _, _, d => d
  | A :: rest, _, hR, d =>
      let d_rest : GStarProof r _ (rest ++ A :: Δ') :=
        gStarMoveRRight [] A rest (suf := Δ') d
      have hmem' : ∀ g ∈ rest, g ∈ A :: Δ' := fun g hg =>
        List.mem_cons_of_mem _ (hR g (List.mem_cons_of_mem _ hg))
      gStarAbsorbOneR A (hR A List.mem_cons_self) (gStarAbsorbListR (A :: Δ') rest hmem' d_rest)

private theorem gStarAbsorbListR_size {r : Nat} : (Δ : List QForm) → (Γ Δ' : List QForm) →
    (hR : ∀ g ∈ Δ, g ∈ Δ') → (d : GStarProof r Γ (Δ ++ Δ')) →
    gStarSize (gStarAbsorbListR Δ' Δ hR d) ≤
      gStarSize d + Δ.length * (3 * (Δ.length + Δ'.length) + 4) * (seqSize Γ (Δ ++ Δ') + 2)
  | [], _, _, _, d => by simp [gStarAbsorbListR]
  | A :: rest, Γ, Δ', hR, d => by
      dsimp only [gStarAbsorbListR]
      let d_rest := gStarMoveRRight [] A rest (suf := Δ') d
      let hmem' : ∀ g ∈ rest, g ∈ A :: Δ' := fun g hg =>
        List.mem_cons_of_mem _ (hR g (List.mem_cons_of_mem _ hg))
      have hm := gStarMoveRRight_size [] A rest (suf := Δ') d
      have hih := gStarAbsorbListR_size rest Γ (A :: Δ') hmem' d_rest
      have hab := gStarAbsorbOneR_size A (hR A List.mem_cons_self)
        (gStarAbsorbListR (A :: Δ') rest hmem' d_rest)
      set S := seqSize Γ ((A :: rest) ++ Δ') + 2
      have hS1 : seqSize Γ ([] ++ rest ++ [A] ++ Δ') ≤ S := by
        simp only [S, List.nil_append, seqSize, qListSize_append, qListSize]; omega
      have hS2 : seqSize Γ (rest ++ (A :: Δ')) + 2 = S := by
        simp only [S, seqSize, qListSize_append, qListSize]; omega
      have hS3 : qSize A + seqSize Γ Δ' + 2 ≤ S := by
        simp only [S, seqSize, qListSize_append, qListSize]; omega
      have hm' : gStarSize d_rest ≤ gStarSize d + rest.length * S :=
        Nat.le_trans hm (Nat.add_le_add_left (Nat.mul_le_mul_left rest.length hS1) _)
      rw [hS2] at hih
      simp only [List.length_cons] at hih ⊢
      have hab' : gStarSize (gStarAbsorbOneR A (hR A List.mem_cons_self)
          (gStarAbsorbListR (A :: Δ') rest hmem' d_rest)) ≤
          gStarSize (gStarAbsorbListR (A :: Δ') rest hmem' d_rest) + (2 * Δ'.length + 2) * S :=
        Nat.le_trans hab (Nat.add_le_add_left (Nat.mul_le_mul_left (2 * Δ'.length + 2) hS3) _)
      have hcoef : rest.length + rest.length * (3 * (rest.length + (Δ'.length + 1)) + 4) +
          (2 * Δ'.length + 2) ≤
          (rest.length + 1) * (3 * (rest.length + 1 + Δ'.length) + 4) := by nlinarith
      nlinarith

/-- General structural rule in `GStarProof r` (`Γ ⊆ Γ'`, `Δ ⊆ Δ'`). -/
def gStarStruct {r : Nat} {Γ Γ' Δ Δ' : List QForm}
    (hL : ∀ f ∈ Γ, f ∈ Γ') (hR : ∀ g ∈ Δ, g ∈ Δ')
    (d : GStarProof r Γ Δ) : GStarProof r Γ' Δ' :=
  let d1 := gStarAbsorbListL Γ' Γ hL (gStarWeakenBackL Γ' d)
  gStarAbsorbListR Δ' Δ hR (gStarWeakenBackR Δ' d1)

/-- Explicit polynomial `gStarSize` bound for `gStarStruct`. -/
theorem gStarStruct_size {r : Nat} {Γ Γ' Δ Δ' : List QForm}
    (hL : ∀ f ∈ Γ, f ∈ Γ') (hR : ∀ g ∈ Δ, g ∈ Δ')
    (d : GStarProof r Γ Δ) :
    gStarSize (gStarStruct hL hR d) ≤
      gStarSize d + 8 * (Γ.length + Γ'.length + Δ.length + Δ'.length + 2) ^ 2 *
        (seqSize Γ Δ + seqSize Γ' Δ' + 2) := by
  dsimp only [gStarStruct]
  let wL := gStarWeakenBackL Γ' d
  let d1 := gStarAbsorbListL Γ' Γ hL wL
  let wR := gStarWeakenBackR Δ' d1
  have h1 := gStarWeakenBackL_size Γ' d
  have h2 := gStarAbsorbListL_size Γ Γ' Δ hL wL
  have h3 := gStarWeakenBackR_size Δ' d1
  have h4 := gStarAbsorbListR_size Δ Γ' Δ' hR wR
  set M := seqSize Γ Δ + seqSize Γ' Δ' + 2
  have hM1 : seqSize (Γ ++ Γ') Δ + 2 ≤ M := by
    simp [M, seqSize, qListSize_append]; omega
  have hM2 : seqSize Γ' (Δ ++ Δ') + 2 ≤ M := by
    simp [M, seqSize, qListSize_append]; omega
  have b1 := Nat.le_trans h1 (Nat.add_le_add_left (Nat.mul_le_mul_left _ hM1) _)
  have b2 := Nat.le_trans h2 (Nat.add_le_add_left (Nat.mul_le_mul_left _ hM1) _)
  have b3 := Nat.le_trans h3 (Nat.add_le_add_left (Nat.mul_le_mul_left _ hM2) _)
  have b4 := Nat.le_trans h4 (Nat.add_le_add_left (Nat.mul_le_mul_left _ hM2) _)
  set K := Γ.length + Γ'.length + Δ.length + Δ'.length + 2
  have hcoef : Γ'.length * (Γ.length + Γ'.length + 2) +
      Γ.length * (3 * (Γ.length + Γ'.length) + 4) +
      Δ'.length * (Δ.length + Δ'.length + 2) +
      Δ.length * (3 * (Δ.length + Δ'.length) + 4) ≤ 8 * K ^ 2 := by
    dsimp only [K]; nlinarith
  nlinarith

private theorem qListSize_ge_length : ∀ xs : List QForm, xs.length ≤ qListSize xs
  | [] => by simp [qListSize]
  | g :: gs => by
      have hg1 : 1 ≤ qSize g := by cases g <;> dsimp only [qSize] <;> omega
      have ih := qListSize_ge_length gs
      simp only [List.length_cons, qListSize]; omega

/-- Size bound for `gStarConjRList`. -/
theorem gStarConjRList_size {r : Nat} {Γ Δ : List QForm} (fs : List QForm) (B : Nat)
    (h : (f : QForm) → f ∈ fs → GStarProof r Γ (f :: Δ))
    (hB : ∀ f (hf : f ∈ fs), gStarSize (h f hf) ≤ B) :
    gStarSize (gStarConjRList fs h) ≤
      (fs.length + 1) * (B + 2 * qListSize fs + seqSize Γ Δ + 4) := by
  induction fs with
  | nil =>
      simp only [gStarConjRList, gStarSize, seqSize, qListSize, qConj, qSize, List.length_nil]
      omega
  | cons f rest ih =>
      have hf := hB f List.mem_cons_self
      have hrest := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
        (fun g hg => hB g (List.mem_cons_of_mem _ hg))
      have hlen_le := qListSize_ge_length rest
      simp only [gStarConjRList, gStarSize, seqSize, qListSize, qSize_qConj, List.length_cons] at hrest ⊢
      set S := B + 2 * (qSize f + qListSize rest) + (qListSize Γ + qListSize Δ + 1) + 4
      have hS_rest : B + 2 * qListSize rest + (qListSize Γ + qListSize Δ + 1) + 4 ≤ S := by
        dsimp only [S]; omega
      have hrest' := Nat.le_trans hrest (Nat.mul_le_mul_left (rest.length + 1) hS_rest)
      have htop : qListSize Γ + (qSize f + (qListSize rest + rest.length + 1 + 1) + qListSize Δ) + 1 + B ≤ S := by
        dsimp only [S]; omega
      rw [Nat.add_mul, Nat.one_mul]; omega

/-- Size bound for `gStarDisjLList`. -/
theorem gStarDisjLList_size {r : Nat} {Γ Δ : List QForm} (fs : List QForm) (B : Nat)
    (h : (f : QForm) → f ∈ fs → GStarProof r (f :: Γ) Δ)
    (hB : ∀ f (hf : f ∈ fs), gStarSize (h f hf) ≤ B) :
    gStarSize (gStarDisjLList fs h) ≤
      (fs.length + 1) * (B + 2 * qListSize fs + seqSize Γ Δ + 4) := by
  induction fs with
  | nil =>
      simp only [gStarDisjLList, gStarSize, seqSize, qListSize, qDisj, qSize, List.length_nil]
      omega
  | cons f rest ih =>
      have hf := hB f List.mem_cons_self
      have hrest := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
        (fun g hg => hB g (List.mem_cons_of_mem _ hg))
      have hlen_le := qListSize_ge_length rest
      simp only [gStarDisjLList, gStarSize, seqSize, qListSize, qSize_qDisj, List.length_cons] at hrest ⊢
      set S := B + 2 * (qSize f + qListSize rest) + (qListSize Γ + qListSize Δ + 1) + 4
      have hS_rest : B + 2 * qListSize rest + (qListSize Γ + qListSize Δ + 1) + 4 ≤ S := by
        dsimp only [S]; omega
      have hrest' := Nat.le_trans hrest (Nat.mul_le_mul_left (rest.length + 1) hS_rest)
      have htop : qSize f + (qListSize rest + rest.length + 1 + 1) + qListSize Γ + qListSize Δ + 1 + B ≤ S := by
        dsimp only [S]; omega
      rw [Nat.add_mul, Nat.one_mul]; omega

/-- Project the `idx`-th conjunct of `qConj fs` on the LHS
(`GStarProof r (fs[idx] :: Γ) Δ → GStarProof r (qConj fs :: Γ) Δ`). -/
def gStarQConjProj {r : Nat} {Γ Δ : List QForm} :
    (fs : List QForm) → (idx : Nat) → (hidx : idx < fs.length) →
    GStarProof r (fs[idx] :: Γ) Δ → GStarProof r (qConj fs :: Γ) Δ
  | [], _, hidx, _ => absurd hidx (Nat.not_lt_zero _)
  | f :: rest, 0, _, d =>
      .andL f (qConj rest) (.exchangeL (Γ₁ := []) (qConj rest) f (.weakenL (qConj rest) d))
  | f :: rest, k + 1, hidx, d =>
      .andL f (qConj rest) (.weakenL f
        (gStarQConjProj rest k (Nat.lt_of_succ_lt_succ hidx) d))

/-- Linear `gStarSize` bound for `gStarQConjProj`. -/
theorem gStarQConjProj_size {r : Nat} {Γ Δ : List QForm} :
    ∀ (fs : List QForm) (idx : Nat) (hidx : idx < fs.length)
      (d : GStarProof r (fs[idx] :: Γ) Δ),
      gStarSize (gStarQConjProj fs idx hidx d) ≤
        gStarSize d + 3 * (fs.length + 1) * (2 * qListSize fs + seqSize Γ Δ + 4)
  | [], _, hidx, _ => absurd hidx (Nat.not_lt_zero _)
  | f :: rest, 0, _, d => by
      have hlen_le := qListSize_ge_length rest
      simp only [gStarQConjProj, gStarSize, seqSize, qListSize, qSize_qConj,
        List.length_cons, List.nil_append, List.getElem_cons_zero]
      set S := 2 * (qSize f + qListSize rest) + (qListSize Γ + qListSize Δ + 1) + 4
      have hstep : 3 * S ≤ 3 * (rest.length + 1 + 1) * S :=
        Nat.mul_le_mul_right S (by omega)
      have hsum : qSize f + (qListSize rest + rest.length + 1) + 1 + qListSize Γ + qListSize Δ + 1 +
          (qSize f + ((qListSize rest + rest.length + 1) + qListSize Γ) + qListSize Δ + 1 +
            ((qListSize rest + rest.length + 1) + (qSize f + qListSize Γ) + qListSize Δ + 1)) ≤
          3 * S := by dsimp only [S]; omega
      omega
  | f :: rest, k + 1, hidx, d => by
      have hlen_le := qListSize_ge_length rest
      have hih := gStarQConjProj_size rest k (Nat.lt_of_succ_lt_succ hidx) d
      dsimp only [gStarQConjProj]
      simp only [gStarSize, seqSize, qListSize, qSize_qConj, List.length_cons] at hih ⊢
      set S := 2 * (qSize f + qListSize rest) + (qListSize Γ + qListSize Δ + 1) + 4
      have hS : 2 * qListSize rest + (qListSize Γ + qListSize Δ + 1) + 4 ≤ S := by
        dsimp only [S]; omega
      have hih' := Nat.le_trans hih
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ hS) _)
      have h2 : qSize f + (qListSize rest + rest.length + 1) + 1 + qListSize Γ + qListSize Δ + 1 +
          (qSize f + ((qListSize rest + rest.length + 1) + qListSize Γ) + qListSize Δ + 1) ≤
          3 * S := by dsimp only [S]; omega
      have hmul : 3 * (rest.length + 1) * S + 3 * S = 3 * (rest.length + 1 + 1) * S := by ring
      omega

/-- Inject the `idx`-th disjunct into `qDisj fs` on the RHS
(`GStarProof r Γ (fs[idx] :: Δ) → GStarProof r Γ (qDisj fs :: Δ)`). -/
def gStarQDisjInj {r : Nat} {Γ Δ : List QForm} :
    (fs : List QForm) → (idx : Nat) → (hidx : idx < fs.length) →
    GStarProof r Γ (fs[idx] :: Δ) → GStarProof r Γ (qDisj fs :: Δ)
  | [], _, hidx, _ => absurd hidx (Nat.not_lt_zero _)
  | f :: rest, 0, _, d =>
      .orR f (qDisj rest) (.exchangeR (Δ₁ := []) (qDisj rest) f (.weakenR (qDisj rest) d))
  | f :: rest, k + 1, hidx, d =>
      .orR f (qDisj rest) (.weakenR f
        (gStarQDisjInj rest k (Nat.lt_of_succ_lt_succ hidx) d))

/-- Linear `gStarSize` bound for `gStarQDisjInj`. -/
theorem gStarQDisjInj_size {r : Nat} {Γ Δ : List QForm} :
    ∀ (fs : List QForm) (idx : Nat) (hidx : idx < fs.length)
      (d : GStarProof r Γ (fs[idx] :: Δ)),
      gStarSize (gStarQDisjInj fs idx hidx d) ≤
        gStarSize d + 3 * (fs.length + 1) * (2 * qListSize fs + seqSize Γ Δ + 4)
  | [], _, hidx, _ => absurd hidx (Nat.not_lt_zero _)
  | f :: rest, 0, _, d => by
      have hlen_le := qListSize_ge_length rest
      simp only [gStarQDisjInj, gStarSize, seqSize, qListSize, qSize_qDisj,
        List.length_cons, List.nil_append, List.getElem_cons_zero]
      set S := 2 * (qSize f + qListSize rest) + (qListSize Γ + qListSize Δ + 1) + 4
      have hstep : 3 * S ≤ 3 * (rest.length + 1 + 1) * S :=
        Nat.mul_le_mul_right S (by omega)
      have hsum : qListSize Γ + (qSize f + (qListSize rest + rest.length + 1) + 1 + qListSize Δ) + 1 +
          (qListSize Γ + (qSize f + ((qListSize rest + rest.length + 1) + qListSize Δ)) + 1 +
            (qListSize Γ + ((qListSize rest + rest.length + 1) + (qSize f + qListSize Δ)) + 1)) ≤
          3 * S := by dsimp only [S]; omega
      omega
  | f :: rest, k + 1, hidx, d => by
      have hlen_le := qListSize_ge_length rest
      have hih := gStarQDisjInj_size rest k (Nat.lt_of_succ_lt_succ hidx) d
      dsimp only [gStarQDisjInj]
      simp only [gStarSize, seqSize, qListSize, qSize_qDisj, List.length_cons] at hih ⊢
      set S := 2 * (qSize f + qListSize rest) + (qListSize Γ + qListSize Δ + 1) + 4
      have hS : 2 * qListSize rest + (qListSize Γ + qListSize Δ + 1) + 4 ≤ S := by
        dsimp only [S]; omega
      have hih' := Nat.le_trans hih
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ hS) _)
      have h2 : qListSize Γ + (qSize f + (qListSize rest + rest.length + 1) + 1 + qListSize Δ) + 1 +
          (qListSize Γ + (qSize f + ((qListSize rest + rest.length + 1) + qListSize Δ)) + 1) ≤
          3 * S := by dsimp only [S]; omega
      have hmul : 3 * (rest.length + 1) * S + 3 * S = 3 * (rest.length + 1 + 1) * S := by ring
      omega

/-- Strict upper bound on all free variable indices `u` occurring in a `QForm`. -/
def maxVarUsedQ : QForm → Nat
  | .bot | .top | .bvar _ => 0
  | .fvar u => u + 1
  | .neg φ | .ex φ | .all φ => maxVarUsedQ φ
  | .and φ ψ | .or φ ψ | .imp φ ψ => max (maxVarUsedQ φ) (maxVarUsedQ ψ)

/-- Any variable `u ≥ maxVarUsedQ φ` does not occur free in `φ`. -/
theorem usesVarQ_false_of_ge_maxVarUsedQ {u : Nat} :
    ∀ φ : QForm, maxVarUsedQ φ ≤ u → usesVarQ u φ = false
  | .bot, _ | .top, _ | .bvar _, _ => rfl
  | .fvar v, h => by
      simp only [maxVarUsedQ] at h
      simp only [usesVarQ, decide_eq_false_iff_not]; omega
  | .neg φ, h | .ex φ, h | .all φ, h => usesVarQ_false_of_ge_maxVarUsedQ φ h
  | .and φ ψ, h | .or φ ψ, h | .imp φ ψ, h => by
      simp only [maxVarUsedQ, Nat.max_le] at h
      simp [usesVarQ, usesVarQ_false_of_ge_maxVarUsedQ φ h.1, usesVarQ_false_of_ge_maxVarUsedQ ψ h.2]

private theorem lcQ_substFVar_zero (σ : Nat → QForm) (hσ : ∀ u, lcQ 0 (σ u) = true) :
    ∀ (d : Nat) (φ : QForm), lcQ d φ = true → lcQ d (substFVar σ φ) = true
  | _, .bot, _ | _, .top, _ => rfl
  | _, .bvar _, h => h
  | d, .fvar u, _ => lcQ_mono (Nat.zero_le d) (σ u) (hσ u)
  | d, .neg φ, h => lcQ_substFVar_zero σ hσ d φ h
  | d, .and φ ψ, h | d, .or φ ψ, h | d, .imp φ ψ, h => by
      simp only [lcQ, Bool.and_eq_true] at h
      simp only [substFVar, lcQ, Bool.and_eq_true]
      exact ⟨lcQ_substFVar_zero σ hσ d φ h.1, lcQ_substFVar_zero σ hσ d ψ h.2⟩
  | d, .ex φ, h | d, .all φ, h => lcQ_substFVar_zero σ hσ (d + 1) φ h

private theorem le_strBitVar_fst (X k : Nat) : X ≤ strBitVar X k := by
  dsimp only [strBitVar]; exact Nat.le_add_left X _

private def maxBUsed : Nat → (Nat → QForm) → Nat
  | 0, _ => 0
  | k + 1, B => max (maxVarUsedQ (B k)) (maxBUsed k B)

private theorem maxVarUsedQ_le_maxBUsed (B : Nat → QForm) :
    ∀ {m j : Nat}, j < m → maxVarUsedQ (B j) ≤ maxBUsed m B
  | 0, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, j, hj => by
      dsimp only [maxBUsed]
      by_cases hjk : j = k
      · subst hjk; exact Nat.le_max_left _ _
      · exact Nat.le_trans (maxVarUsedQ_le_maxBUsed B (by omega)) (Nat.le_max_right _ _)

private theorem qSize_substFVar_le (M : Nat) (σ : Nat → QForm) :
    ∀ φ : QForm, (∀ u, usesVarQ u φ = true → qSize (σ u) ≤ M) →
      qSize (substFVar σ φ) ≤ qSize φ * (M + 1)
  | .bot, _ | .top, _ | .bvar _, _ => by simp [substFVar, qSize]
  | .fvar u, h => by
      have hu := h u (by simp [usesVarQ])
      simp only [substFVar, qSize, Nat.one_mul]; omega
  | .neg φ, h => by
      have ih := qSize_substFVar_le M σ φ h
      simp only [substFVar, qSize, Nat.add_mul, Nat.one_mul]; omega
  | .and φ ψ, h | .or φ ψ, h | .imp φ ψ, h => by
      have ih1 := qSize_substFVar_le M σ φ fun u hu => h u (by simp [usesVarQ, hu])
      have ih2 := qSize_substFVar_le M σ ψ fun u hu => h u (by simp [usesVarQ, hu])
      simp only [substFVar, qSize, Nat.add_mul, Nat.one_mul]; omega
  | .ex φ, h | .all φ, h => by
      have ih := qSize_substFVar_le M σ φ h
      simp only [substFVar, qSize, Nat.add_mul, Nat.one_mul]; omega

private theorem substFVar_comp (σ₁ σ₂ : Nat → QForm) :
    ∀ φ : QForm, substFVar σ₁ (substFVar σ₂ φ) = substFVar (fun u => substFVar σ₁ (σ₂ u)) φ
  | .bot | .top | .bvar _ | .fvar _ => rfl
  | .neg φ => congrArg QForm.neg (substFVar_comp σ₁ σ₂ φ)
  | .and φ ψ => congrArg₂ QForm.and (substFVar_comp σ₁ σ₂ φ) (substFVar_comp σ₁ σ₂ ψ)
  | .or φ ψ => congrArg₂ QForm.or (substFVar_comp σ₁ σ₂ φ) (substFVar_comp σ₁ σ₂ ψ)
  | .imp φ ψ => congrArg₂ QForm.imp (substFVar_comp σ₁ σ₂ φ) (substFVar_comp σ₁ σ₂ ψ)
  | .ex φ => congrArg QForm.ex (substFVar_comp σ₁ σ₂ φ)
  | .all φ => congrArg QForm.all (substFVar_comp σ₁ σ₂ φ)

private theorem openQ_closeOne_self (v : Nat) :
    ∀ (k : Nat) (ψ : QForm), lcQ k ψ = true → openQ k (.fvar v) (closeOne k v ψ) = ψ := by
  intro k ψ hlc
  have h1 := openQ_substFVar_closeOne v (.fvar v) QForm.fvar rfl (fun _ => rfl) k ψ hlc
  rw [substFVar_id] at h1
  rw [h1]
  calc
    substFVar (fun u => if u = v then .fvar v else .fvar u) ψ = substFVar QForm.fvar ψ :=
      substFVar_congr ψ fun u _ => by by_cases huv : u = v <;> simp [huv]
    _ = ψ := substFVar_id ψ

private theorem substBlockMap_step_eq (W : Nat) (B : Nat → QForm) (k : Nat) (ψ : QForm)
    (hFreshBk : ∀ j < k, usesVarQ (strBitVar W j) (B k) = false) :
    substFVar (substBlockMap W (k + 1) B) ψ =
      substFVar (substBlockMap W k B)
        (substFVar (fun u => if u = strBitVar W k then B k else .fvar u) ψ) := by
  rw [substFVar_comp]
  apply substFVar_congr; intro u _
  dsimp only [substBlockMap]
  by_cases huk : u = strBitVar W k
  · subst huk
    simp only [↓reduceIte]
    calc
      B k = substFVar QForm.fvar (B k) := (substFVar_id _).symm
      _ = substFVar (substBlockMap W k B) (B k) :=
        substFVar_congr _ fun q hq => (substBlockMap_other W k B q fun j hj hqj => by
          have hf := hFreshBk j hj
          rw [← hqj] at hf; exact Bool.noConfusion (hf.symm.trans hq)).symm
  · simp only [huk, ↓reduceIte, substFVar]

private def gStarExBlockR_fresh {r : Nat} {Γ Δ : List QForm} (W : Nat) (B : Nat → QForm) :
    (m : Nat) → (ψ : QForm) → lcQ 0 ψ = true →
    (∀ j < m, IsQFree (B j) = true) →
    (∀ k < m, ∀ j < m, usesVarQ (strBitVar W j) (B k) = false) →
    GStarProof r Γ (substFVar (substBlockMap W m B) ψ :: Δ) →
    GStarProof r Γ (exBlockQ W m ψ :: Δ)
  | 0, _, _, _, _, d => gStarCastR (by simp [exBlockQ, substBlockMap, substFVar_id]) d
  | k + 1, ψ, hlc, hQF, hFreshB, d =>
      let σk : Nat → QForm := fun u => if u = strBitVar W k then B k else .fvar u
      let ψ' := substFVar σk ψ
      have hBk_lc : lcQ 0 (B k) = true := (Bool.and_eq_true _ _).mp (hQF k (Nat.lt_succ_self k)) |>.2
      have hσk_lc : ∀ u, lcQ 0 (σk u) = true := fun u => by
        dsimp only [σk]; split <;> [exact hBk_lc; rfl]
      have hlc' : lcQ 0 ψ' = true := lcQ_substFVar_zero σk hσk_lc 0 ψ hlc
      have heq_in : substFVar (substBlockMap W (k + 1) B) ψ = substFVar (substBlockMap W k B) ψ' :=
        substBlockMap_step_eq W B k ψ
          (fun j hj => hFreshB k (Nat.lt_succ_self k) j (Nat.lt_succ_of_lt hj))
      let d_ih := gStarExBlockR_fresh W B k ψ' hlc'
        (fun j hj => hQF j (Nat.lt_succ_of_lt hj))
        (fun i hi j hj => hFreshB i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj))
        (gStarCastR (congrArg (· :: Δ) heq_in) d)
      have heq_open : exBlockQ W k ψ' = openQ 0 (B k) (closeOne 0 (strBitVar W k) (exBlockQ W k ψ)) := by
        have hopen := openQ_substFVar_closeOne (strBitVar W k) (B k) QForm.fvar hBk_lc
          (fun _ => rfl) 0 (exBlockQ W k ψ) (lcQ_exBlockQ W k ψ hlc)
        rw [substFVar_id] at hopen
        rw [hopen]
        change exBlockQ W k (substFVar σk ψ) = substFVar σk (exBlockQ W k ψ)
        symm
        rw [substFVar_exBlockQ W k σk ψ (fun u hu _ j hj => by
          dsimp only [σk]
          by_cases huk : u = strBitVar W k
          · subst huk; simp only [↓reduceIte]
            exact hFreshB k (Nat.lt_succ_self k) j (Nat.lt_succ_of_lt hj)
          · simp only [huk, ↓reduceIte, usesVarQ, decide_eq_false_iff_not]
            intro heq; exact hu j hj heq)]
        congr 1; apply substFVar_congr; intro u _
        by_cases hex : ∃ j, j < k ∧ u = strBitVar W j
        · rcases hex with ⟨j, hj, rfl⟩
          have hex' : ∃ j', j' < k ∧ strBitVar W j = strBitVar W j' := ⟨j, hj, rfl⟩
          have hne : strBitVar W j ≠ strBitVar W k := fun heq => Nat.ne_of_lt hj (strBitVar_inj heq).2
          simp only [hex', ↓reduceIte, σk, hne]
        · simp only [hex, ↓reduceIte]
      .exR (closeOne 0 (strBitVar W k) (exBlockQ W k ψ)) (B k) (hQF k (Nat.lt_succ_self k))
        (gStarCastR (congrArg (· :: Δ) heq_open) d_ih)

private theorem gStarExBlockR_fresh_size {r : Nat} {Γ Δ : List QForm} (W : Nat) (B : Nat → QForm)
    (M m_top : Nat) (hBM : ∀ j < m_top, qSize (B j) ≤ M)
    (hFreshTop : ∀ k < m_top, ∀ j < m_top, usesVarQ (strBitVar W j) (B k) = false) :
    ∀ (m : Nat) (_hm : m ≤ m_top) (σ_rem : Nat → QForm) (ψ₀ : QForm)
      (_hσ_sz : ∀ u, usesVarQ u ψ₀ = true → qSize (σ_rem u) ≤ M + 1)
      (_hσ_inv : ∀ u, usesVarQ u ψ₀ = true → ∀ j < m,
        σ_rem u = .fvar (strBitVar W j) ∨ usesVarQ (strBitVar W j) (σ_rem u) = false)
      (hlc : lcQ 0 (substFVar σ_rem ψ₀) = true)
      (hQF : ∀ j < m, IsQFree (B j) = true)
      (hFreshB : ∀ k < m, ∀ j < m, usesVarQ (strBitVar W j) (B k) = false)
      (d : GStarProof r Γ (substFVar (substBlockMap W m B) (substFVar σ_rem ψ₀) :: Δ)),
      gStarSize (gStarExBlockR_fresh W B m (substFVar σ_rem ψ₀) hlc hQF hFreshB d) ≤
        gStarSize d + m * (qSize ψ₀ * (M + 2) + m + seqSize Γ Δ + 2)
  | 0, _, _, _, _, _, _, _, _, d => by
      dsimp only [gStarExBlockR_fresh, exBlockQ]; simp only [gStarSize_castR]; omega
  | k + 1, hmk, σ_rem, ψ₀, hσ_sz, hσ_inv, hlc, hQF, hFreshB, d => by
      dsimp only [gStarExBlockR_fresh, exBlockQ]
      let σk : Nat → QForm := fun u => if u = strBitVar W k then B k else .fvar u
      let σ_next : Nat → QForm := fun u => substFVar σk (σ_rem u)
      have hBk_lc : lcQ 0 (B k) = true := (Bool.and_eq_true _ _).mp (hQF k (Nat.lt_succ_self k)) |>.2
      have hσk_lc : ∀ u, lcQ 0 (σk u) = true := fun u => by
        dsimp only [σk]; split <;> [exact hBk_lc; rfl]
      have hlc' : lcQ 0 (substFVar σk (substFVar σ_rem ψ₀)) = true :=
        lcQ_substFVar_zero σk hσk_lc 0 _ hlc
      have hcomp : substFVar σk (substFVar σ_rem ψ₀) = substFVar σ_next ψ₀ :=
        substFVar_comp σk σ_rem ψ₀
      have hnext_props : ∀ u, usesVarQ u ψ₀ = true →
          qSize (σ_next u) ≤ M + 1 ∧
          ∀ j < k, σ_next u = .fvar (strBitVar W j) ∨
            usesVarQ (strBitVar W j) (σ_next u) = false := by
        intro u hu
        rcases hσ_inv u hu k (Nat.lt_succ_self k) with heqW | hnotk
        · have hneval : σ_next u = B k := by
            dsimp only [σ_next]; rw [heqW]; simp [σk, substFVar]
          rw [hneval]
          exact ⟨Nat.le_trans (hBM k (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hmk)) (Nat.le_succ M),
            fun j hj => Or.inr (hFreshTop k (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hmk)
              j (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt hj) hmk))⟩
        · have hneval : σ_next u = σ_rem u := by
            dsimp only [σ_next]
            calc
              substFVar σk (σ_rem u) = substFVar QForm.fvar (σ_rem u) :=
                substFVar_congr _ fun q hq => by
                  dsimp only [σk]
                  have hne : q ≠ strBitVar W k := fun h => by
                    rw [h, hnotk] at hq; exact Bool.noConfusion hq
                  simp [hne]
              _ = σ_rem u := substFVar_id _
          rw [hneval]
          exact ⟨hσ_sz u hu, fun j hj => hσ_inv u hu j (Nat.lt_succ_of_lt hj)⟩
      have hstep_ih : ∀ (d₁ : GStarProof r Γ
          (substFVar (substBlockMap W k B) (substFVar σk (substFVar σ_rem ψ₀)) :: Δ)),
          gStarSize (gStarExBlockR_fresh W B k (substFVar σk (substFVar σ_rem ψ₀)) hlc'
            (fun j hj => hQF j (Nat.lt_succ_of_lt hj))
            (fun i hi j hj => hFreshB i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj)) d₁) ≤
          gStarSize d₁ + k * (qSize ψ₀ * (M + 2) + k + seqSize Γ Δ + 2) := by
        intro d₁
        have hlc_next : lcQ 0 (substFVar σ_next ψ₀) = true := hcomp ▸ hlc'
        have hih := gStarExBlockR_fresh_size (Γ := Γ) (Δ := Δ) W B M m_top hBM hFreshTop k
          (Nat.le_of_lt hmk) σ_next ψ₀
          (fun u hu => (hnext_props u hu).1) (fun u hu => (hnext_props u hu).2) hlc_next
          (fun j hj => hQF j (Nat.lt_succ_of_lt hj))
          (fun i hi j hj => hFreshB i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj))
          (gStarCastR (congrArg (· :: Δ) (by rw [hcomp])) d₁)
        simp only [gStarSize_castR] at hih
        have hgen : ∀ (ψ₁ ψ₂ : QForm) (he : ψ₁ = ψ₂) (hl₁ : lcQ 0 ψ₁ = true) (hl₂ : lcQ 0 ψ₂ = true)
            (d₀ : GStarProof r Γ (substFVar (substBlockMap W k B) ψ₁ :: Δ)),
            gStarSize (gStarExBlockR_fresh W B k ψ₁ hl₁
              (fun j hj => hQF j (Nat.lt_succ_of_lt hj))
              (fun i hi j hj => hFreshB i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj)) d₀) =
            gStarSize (gStarExBlockR_fresh W B k ψ₂ hl₂
              (fun j hj => hQF j (Nat.lt_succ_of_lt hj))
              (fun i hi j hj => hFreshB i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj))
              (gStarCastR (congrArg (· :: Δ) (by rw [he])) d₀)) := by
          intro ψ₁ ψ₂ he hl₁ hl₂ d₀; subst he
          have hhl : hl₁ = hl₂ := Subsingleton.elim _ _
          subst hhl; rfl
        rw [hgen _ _ hcomp hlc' hlc_next d₁]
        exact hih
      have hψ_sz : qSize (substFVar σ_rem ψ₀) ≤ qSize ψ₀ * (M + 2) :=
        qSize_substFVar_le (M + 1) σ_rem ψ₀ hσ_sz
      have hsz_cast : ∀ {Δ₁ : List QForm}
          (heq : Δ₁ = substFVar (substBlockMap W k B) (substFVar σk (substFVar σ_rem ψ₀)) :: Δ)
          (d₀ : GStarProof r Γ Δ₁),
          gStarSize (gStarExBlockR_fresh W B k (substFVar σk (substFVar σ_rem ψ₀)) hlc'
            (fun j hj => hQF j (Nat.lt_succ_of_lt hj))
            (fun i hi j hj => hFreshB i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj))
            (gStarCastR heq d₀)) ≤
          gStarSize d₀ + k * (qSize ψ₀ * (M + 2) + k + seqSize Γ Δ + 2) := by
        intro Δ₁ heq d₀; subst heq; exact hstep_ih d₀
      simp only [gStarSize_exR, gStarSize_castR, seqSize, qListSize, qSize,
        qSize_closeOne, qSize_exBlockQ]
      have heq_step := substBlockMap_step_eq W B k (substFVar σ_rem ψ₀)
        (fun j hj => hFreshB k (Nat.lt_succ_self k) j (Nat.lt_succ_of_lt hj))
      have hcast_sz := hsz_cast (congrArg (· :: Δ) heq_step) d
      simp only [seqSize] at hcast_sz
      set S := qSize ψ₀ * (M + 2) + (k + 1) + (qListSize Γ + qListSize Δ + 1) + 2
      have hS_k : qSize ψ₀ * (M + 2) + k + (qListSize Γ + qListSize Δ + 1) + 2 ≤ S := by
        dsimp only [S]; omega
      have hcast_sz' := Nat.le_trans hcast_sz
        (Nat.add_le_add_left (Nat.mul_le_mul_left k hS_k) _)
      have hnode : qListSize Γ + (qSize (substFVar σ_rem ψ₀) + k + 1 + qListSize Δ) + 1 ≤ S := by
        dsimp only [S]; omega
      dsimp only [σk] at hcast_sz'
      rw [Nat.add_mul, Nat.one_mul]; omega

/-- Simultaneous capture-free existential block introduction (`gStarExBlockR`): from
`Γ ⊢ substFVar (substBlockMap Y m B) ψ :: Δ` with quantifier-free `B j` (`j < m`), derives
`Γ ⊢ exBlockQ Y m ψ :: Δ` in `m` steps with zero freshness side conditions on `Y`. -/
def gStarExBlockR {r : Nat} {Γ Δ : List QForm} (Y m : Nat) (B : Nat → QForm) (ψ : QForm)
    (hlc : lcQ 0 ψ = true) (hQF : ∀ j < m, IsQFree (B j) = true)
    (d : GStarProof r Γ (substFVar (substBlockMap Y m B) ψ :: Δ)) :
    GStarProof r Γ (exBlockQ Y m ψ :: Δ) :=
  let W := max Y (max (maxVarUsedQ ψ) (maxBUsed m B)) + 1
  let ψ_W := substFVar (substBlockMap Y m fun j => .fvar (strBitVar W j)) ψ
  have hYW : Y ≠ W := by dsimp only [W]; omega
  have hW_ψ : ∀ j < m, usesVarQ (strBitVar W j) ψ = false := fun j _ =>
    usesVarQ_false_of_ge_maxVarUsedQ ψ (by
      have h1 := le_strBitVar_fst W j; dsimp only [W] at h1 ⊢; omega)
  have hW_B : ∀ k < m, ∀ j < m, usesVarQ (strBitVar W j) (B k) = false := fun k hk j _ =>
    usesVarQ_false_of_ge_maxVarUsedQ (B k) (by
      have hbu := maxVarUsedQ_le_maxBUsed B hk
      have h1 := le_strBitVar_fst W j; dsimp only [W] at h1 ⊢; omega)
  have hlc_W : lcQ 0 ψ_W = true :=
    lcQ_substFVar_zero _ (lcQ_substBlockMap Y m _ fun _ _ => rfl) 0 ψ hlc
  have hsub_eq : substFVar (substBlockMap Y m B) ψ = substFVar (substBlockMap W m B) ψ_W := by
    dsimp only [ψ_W]; rw [substFVar_comp]
    apply substFVar_congr; intro u hu
    by_cases hex : ∃ j, j < m ∧ u = strBitVar Y j
    · rcases hex with ⟨j, hj, rfl⟩
      rw [substBlockMap_same Y m B j hj, substBlockMap_same Y m _ j hj]
      dsimp only [substFVar]; rw [substBlockMap_same W m B j hj]
    · rw [substBlockMap_other Y m B u (fun j hj h => hex ⟨j, hj, h⟩),
        substBlockMap_other Y m _ u (fun j hj h => hex ⟨j, hj, h⟩)]
      dsimp only [substFVar]
      exact (substBlockMap_other W m B u fun j hj huW => by
        have hf := hW_ψ j hj; rw [← huW] at hf
        exact Bool.noConfusion (hf.symm.trans hu)).symm
  have hblk_eq : exBlockQ W m ψ_W = exBlockQ Y m ψ := exBlockQ_rename_eq Y W hYW m ψ hW_ψ
  gStarCastR (congrArg (· :: Δ) hblk_eq)
    (gStarExBlockR_fresh W B m ψ_W hlc_W hQF hW_B (gStarCastR (congrArg (· :: Δ) hsub_eq) d))

/-- Polynomial `gStarSize` bound for `gStarExBlockR`. -/
theorem gStarExBlockR_size {r : Nat} {Γ Δ : List QForm} (Y m : Nat) (B : Nat → QForm) (ψ : QForm)
    (M : Nat) (hBM : ∀ j < m, qSize (B j) ≤ M)
    (hlc : lcQ 0 ψ = true) (hQF : ∀ j < m, IsQFree (B j) = true)
    (d : GStarProof r Γ (substFVar (substBlockMap Y m B) ψ :: Δ)) :
    gStarSize (gStarExBlockR Y m B ψ hlc hQF d) ≤
      gStarSize d + m * (qSize ψ * (M + 2) + m + seqSize Γ Δ + 2) := by
  dsimp only [gStarExBlockR]
  let W := max Y (max (maxVarUsedQ ψ) (maxBUsed m B)) + 1
  let σW := substBlockMap Y m fun j => QForm.fvar (strBitVar W j)
  have hW_ψ : ∀ j < m, usesVarQ (strBitVar W j) ψ = false := fun j _ =>
    usesVarQ_false_of_ge_maxVarUsedQ ψ (by
      have h1 := le_strBitVar_fst W j; dsimp only [W] at h1 ⊢; omega)
  have hW_B : ∀ k < m, ∀ j < m, usesVarQ (strBitVar W j) (B k) = false := fun k hk j _ =>
    usesVarQ_false_of_ge_maxVarUsedQ (B k) (by
      have hbu := maxVarUsedQ_le_maxBUsed B hk
      have h1 := le_strBitVar_fst W j; dsimp only [W] at h1 ⊢; omega)
  have hlc_W : lcQ 0 (substFVar σW ψ) = true :=
    lcQ_substFVar_zero _ (lcQ_substBlockMap Y m _ fun _ _ => rfl) 0 ψ hlc
  have hsub_eq : substFVar (substBlockMap Y m B) ψ =
      substFVar (substBlockMap W m B) (substFVar σW ψ) := by
    dsimp only [σW]; rw [substFVar_comp]
    apply substFVar_congr; intro u hu
    by_cases hex : ∃ j, j < m ∧ u = strBitVar Y j
    · rcases hex with ⟨j, hj, rfl⟩
      rw [substBlockMap_same Y m B j hj, substBlockMap_same Y m _ j hj]
      dsimp only [substFVar]; rw [substBlockMap_same W m B j hj]
    · rw [substBlockMap_other Y m B u (fun j hj h => hex ⟨j, hj, h⟩),
        substBlockMap_other Y m _ u (fun j hj h => hex ⟨j, hj, h⟩)]
      dsimp only [substFVar]
      exact (substBlockMap_other W m B u fun j hj huW => by
        have hf := hW_ψ j hj; rw [← huW] at hf
        exact Bool.noConfusion (hf.symm.trans hu)).symm
  have hσW_sz : ∀ u, usesVarQ u ψ = true → qSize (σW u) ≤ M + 1 := fun u _ => by
    dsimp only [σW]
    by_cases hex : ∃ j, j < m ∧ u = strBitVar Y j
    · rcases hex with ⟨j, hj, rfl⟩; rw [substBlockMap_same Y m _ j hj]; simp [qSize]
    · rw [substBlockMap_other Y m _ u (fun j hj h => hex ⟨j, hj, h⟩)]; simp [qSize]
  have hσW_inv : ∀ u, usesVarQ u ψ = true → ∀ j < m,
      σW u = .fvar (strBitVar W j) ∨ usesVarQ (strBitVar W j) (σW u) = false := by
    intro u hu j hj
    dsimp only [σW]
    by_cases hex : ∃ i, i < m ∧ u = strBitVar Y i
    · rcases hex with ⟨i, hi, rfl⟩
      rw [substBlockMap_same Y m _ i hi]
      by_cases hij : i = j
      · subst hij; exact Or.inl rfl
      · refine Or.inr ?_
        simp only [usesVarQ, decide_eq_false_iff_not]
        intro heq; exact hij (strBitVar_inj heq).2
    · rw [substBlockMap_other Y m _ u (fun i hi h => hex ⟨i, hi, h⟩)]
      refine Or.inr ?_
      simp only [usesVarQ, decide_eq_false_iff_not]
      intro heq
      have hf := hW_ψ j hj; rw [← heq] at hf
      exact Bool.noConfusion (hf.symm.trans hu)
  rw [gStarSize_castR]
  have hbound := gStarExBlockR_fresh_size (Γ := Γ) (Δ := Δ) W B M m hBM hW_B m (Nat.le_refl m)
    σW ψ hσW_sz hσW_inv hlc_W hQF hW_B (gStarCastR (congrArg (· :: Δ) hsub_eq) d)
  simpa [gStarSize_castR] using hbound

private def gStarAllBlockL_fresh {r : Nat} {Γ Δ : List QForm} (W : Nat) (B : Nat → QForm) :
    (m : Nat) → (ψ : QForm) → lcQ 0 ψ = true →
    (∀ j < m, IsQFree (B j) = true) →
    (∀ k < m, ∀ j < m, usesVarQ (strBitVar W j) (B k) = false) →
    GStarProof r (substFVar (substBlockMap W m B) ψ :: Γ) Δ →
    GStarProof r (allBlockQ W m ψ :: Γ) Δ
  | 0, _, _, _, _, d => gStarCastL (by simp [allBlockQ, substBlockMap, substFVar_id]) d
  | k + 1, ψ, hlc, hQF, hFreshB, d =>
      let σk : Nat → QForm := fun u => if u = strBitVar W k then B k else .fvar u
      let ψ' := substFVar σk ψ
      have hBk_lc : lcQ 0 (B k) = true := (Bool.and_eq_true _ _).mp (hQF k (Nat.lt_succ_self k)) |>.2
      have hσk_lc : ∀ u, lcQ 0 (σk u) = true := fun u => by
        dsimp only [σk]; split <;> [exact hBk_lc; rfl]
      have hlc' : lcQ 0 ψ' = true := lcQ_substFVar_zero σk hσk_lc 0 ψ hlc
      have heq_in : substFVar (substBlockMap W (k + 1) B) ψ = substFVar (substBlockMap W k B) ψ' :=
        substBlockMap_step_eq W B k ψ
          (fun j hj => hFreshB k (Nat.lt_succ_self k) j (Nat.lt_succ_of_lt hj))
      let d_ih := gStarAllBlockL_fresh W B k ψ' hlc'
        (fun j hj => hQF j (Nat.lt_succ_of_lt hj))
        (fun i hi j hj => hFreshB i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj))
        (gStarCastL (congrArg (· :: Γ) heq_in) d)
      have heq_open : allBlockQ W k ψ' = openQ 0 (B k) (closeOne 0 (strBitVar W k) (allBlockQ W k ψ)) := by
        have hopen := openQ_substFVar_closeOne (strBitVar W k) (B k) QForm.fvar hBk_lc
          (fun _ => rfl) 0 (allBlockQ W k ψ) (lcQ_allBlockQ W k ψ hlc)
        rw [substFVar_id] at hopen
        rw [hopen]
        change allBlockQ W k (substFVar σk ψ) = substFVar σk (allBlockQ W k ψ)
        symm
        rw [substFVar_allBlockQ W k σk ψ (fun u hu _ j hj => by
          dsimp only [σk]
          by_cases huk : u = strBitVar W k
          · subst huk; simp only [↓reduceIte]
            exact hFreshB k (Nat.lt_succ_self k) j (Nat.lt_succ_of_lt hj)
          · simp only [huk, ↓reduceIte, usesVarQ, decide_eq_false_iff_not]
            intro heq; exact hu j hj heq)]
        congr 1; apply substFVar_congr; intro u _
        by_cases hex : ∃ j, j < k ∧ u = strBitVar W j
        · rcases hex with ⟨j, hj, rfl⟩
          have hex' : ∃ j', j' < k ∧ strBitVar W j = strBitVar W j' := ⟨j, hj, rfl⟩
          have hne : strBitVar W j ≠ strBitVar W k := fun heq => Nat.ne_of_lt hj (strBitVar_inj heq).2
          simp only [hex', ↓reduceIte, σk, hne]
        · simp only [hex, ↓reduceIte]
      .allL (closeOne 0 (strBitVar W k) (allBlockQ W k ψ)) (B k) (hQF k (Nat.lt_succ_self k))
        (gStarCastL (congrArg (· :: Γ) heq_open) d_ih)

private theorem gStarAllBlockL_fresh_size {r : Nat} {Γ Δ : List QForm} (W : Nat) (B : Nat → QForm)
    (M m_top : Nat) (hBM : ∀ j < m_top, qSize (B j) ≤ M)
    (hFreshTop : ∀ k < m_top, ∀ j < m_top, usesVarQ (strBitVar W j) (B k) = false) :
    ∀ (m : Nat) (_hm : m ≤ m_top) (σ_rem : Nat → QForm) (ψ₀ : QForm)
      (_hσ_sz : ∀ u, usesVarQ u ψ₀ = true → qSize (σ_rem u) ≤ M + 1)
      (_hσ_inv : ∀ u, usesVarQ u ψ₀ = true → ∀ j < m,
        σ_rem u = .fvar (strBitVar W j) ∨ usesVarQ (strBitVar W j) (σ_rem u) = false)
      (hlc : lcQ 0 (substFVar σ_rem ψ₀) = true)
      (hQF : ∀ j < m, IsQFree (B j) = true)
      (hFreshB : ∀ k < m, ∀ j < m, usesVarQ (strBitVar W j) (B k) = false)
      (d : GStarProof r (substFVar (substBlockMap W m B) (substFVar σ_rem ψ₀) :: Γ) Δ),
      gStarSize (gStarAllBlockL_fresh W B m (substFVar σ_rem ψ₀) hlc hQF hFreshB d) ≤
        gStarSize d + m * (qSize ψ₀ * (M + 2) + m + seqSize Γ Δ + 2)
  | 0, _, _, _, _, _, _, _, _, d => by
      dsimp only [gStarAllBlockL_fresh, allBlockQ]; simp only [gStarSize_castL]; omega
  | k + 1, hmk, σ_rem, ψ₀, hσ_sz, hσ_inv, hlc, hQF, hFreshB, d => by
      dsimp only [gStarAllBlockL_fresh, allBlockQ]
      let σk : Nat → QForm := fun u => if u = strBitVar W k then B k else .fvar u
      let σ_next : Nat → QForm := fun u => substFVar σk (σ_rem u)
      have hBk_lc : lcQ 0 (B k) = true := (Bool.and_eq_true _ _).mp (hQF k (Nat.lt_succ_self k)) |>.2
      have hσk_lc : ∀ u, lcQ 0 (σk u) = true := fun u => by
        dsimp only [σk]; split <;> [exact hBk_lc; rfl]
      have hlc' : lcQ 0 (substFVar σk (substFVar σ_rem ψ₀)) = true :=
        lcQ_substFVar_zero σk hσk_lc 0 _ hlc
      have hcomp : substFVar σk (substFVar σ_rem ψ₀) = substFVar σ_next ψ₀ :=
        substFVar_comp σk σ_rem ψ₀
      have hnext_props : ∀ u, usesVarQ u ψ₀ = true →
          qSize (σ_next u) ≤ M + 1 ∧
          ∀ j < k, σ_next u = .fvar (strBitVar W j) ∨
            usesVarQ (strBitVar W j) (σ_next u) = false := by
        intro u hu
        rcases hσ_inv u hu k (Nat.lt_succ_self k) with heqW | hnotk
        · have hneval : σ_next u = B k := by
            dsimp only [σ_next]; rw [heqW]; simp [σk, substFVar]
          rw [hneval]
          exact ⟨Nat.le_trans (hBM k (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hmk)) (Nat.le_succ M),
            fun j hj => Or.inr (hFreshTop k (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hmk)
              j (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt hj) hmk))⟩
        · have hneval : σ_next u = σ_rem u := by
            dsimp only [σ_next]
            calc
              substFVar σk (σ_rem u) = substFVar QForm.fvar (σ_rem u) :=
                substFVar_congr _ fun q hq => by
                  dsimp only [σk]
                  have hne : q ≠ strBitVar W k := fun h => by
                    rw [h, hnotk] at hq; exact Bool.noConfusion hq
                  simp [hne]
              _ = σ_rem u := substFVar_id _
          rw [hneval]
          exact ⟨hσ_sz u hu, fun j hj => hσ_inv u hu j (Nat.lt_succ_of_lt hj)⟩
      have hstep_ih : ∀ (d₁ : GStarProof r
          (substFVar (substBlockMap W k B) (substFVar σk (substFVar σ_rem ψ₀)) :: Γ) Δ),
          gStarSize (gStarAllBlockL_fresh W B k (substFVar σk (substFVar σ_rem ψ₀)) hlc'
            (fun j hj => hQF j (Nat.lt_succ_of_lt hj))
            (fun i hi j hj => hFreshB i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj)) d₁) ≤
          gStarSize d₁ + k * (qSize ψ₀ * (M + 2) + k + seqSize Γ Δ + 2) := by
        intro d₁
        have hlc_next : lcQ 0 (substFVar σ_next ψ₀) = true := hcomp ▸ hlc'
        have hih := gStarAllBlockL_fresh_size (Γ := Γ) (Δ := Δ) W B M m_top hBM hFreshTop k
          (Nat.le_of_lt hmk) σ_next ψ₀
          (fun u hu => (hnext_props u hu).1) (fun u hu => (hnext_props u hu).2) hlc_next
          (fun j hj => hQF j (Nat.lt_succ_of_lt hj))
          (fun i hi j hj => hFreshB i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj))
          (gStarCastL (congrArg (· :: Γ) (by rw [hcomp])) d₁)
        simp only [gStarSize_castL] at hih
        have hgen : ∀ (ψ₁ ψ₂ : QForm) (he : ψ₁ = ψ₂) (hl₁ : lcQ 0 ψ₁ = true) (hl₂ : lcQ 0 ψ₂ = true)
            (d₀ : GStarProof r (substFVar (substBlockMap W k B) ψ₁ :: Γ) Δ),
            gStarSize (gStarAllBlockL_fresh W B k ψ₁ hl₁
              (fun j hj => hQF j (Nat.lt_succ_of_lt hj))
              (fun i hi j hj => hFreshB i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj)) d₀) =
            gStarSize (gStarAllBlockL_fresh W B k ψ₂ hl₂
              (fun j hj => hQF j (Nat.lt_succ_of_lt hj))
              (fun i hi j hj => hFreshB i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj))
              (gStarCastL (congrArg (· :: Γ) (by rw [he])) d₀)) := by
          intro ψ₁ ψ₂ he hl₁ hl₂ d₀; subst he
          have hhl : hl₁ = hl₂ := Subsingleton.elim _ _
          subst hhl; rfl
        rw [hgen _ _ hcomp hlc' hlc_next d₁]
        exact hih
      have hψ_sz : qSize (substFVar σ_rem ψ₀) ≤ qSize ψ₀ * (M + 2) :=
        qSize_substFVar_le (M + 1) σ_rem ψ₀ hσ_sz
      have hsz_cast : ∀ {Γ₁ : List QForm}
          (heq : Γ₁ = substFVar (substBlockMap W k B) (substFVar σk (substFVar σ_rem ψ₀)) :: Γ)
          (d₀ : GStarProof r Γ₁ Δ),
          gStarSize (gStarAllBlockL_fresh W B k (substFVar σk (substFVar σ_rem ψ₀)) hlc'
            (fun j hj => hQF j (Nat.lt_succ_of_lt hj))
            (fun i hi j hj => hFreshB i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj))
            (gStarCastL heq d₀)) ≤
          gStarSize d₀ + k * (qSize ψ₀ * (M + 2) + k + seqSize Γ Δ + 2) := by
        intro Γ₁ heq d₀; subst heq; exact hstep_ih d₀
      simp only [gStarSize_allL, gStarSize_castL, seqSize, qListSize, qSize,
        qSize_closeOne, qSize_allBlockQ]
      have heq_step := substBlockMap_step_eq W B k (substFVar σ_rem ψ₀)
        (fun j hj => hFreshB k (Nat.lt_succ_self k) j (Nat.lt_succ_of_lt hj))
      have hcast_sz := hsz_cast (congrArg (· :: Γ) heq_step) d
      simp only [seqSize] at hcast_sz
      set S := qSize ψ₀ * (M + 2) + (k + 1) + (qListSize Γ + qListSize Δ + 1) + 2
      have hS_k : qSize ψ₀ * (M + 2) + k + (qListSize Γ + qListSize Δ + 1) + 2 ≤ S := by
        dsimp only [S]; omega
      have hcast_sz' := Nat.le_trans hcast_sz
        (Nat.add_le_add_left (Nat.mul_le_mul_left k hS_k) _)
      have hnode : qSize (substFVar σ_rem ψ₀) + k + 1 + qListSize Γ + qListSize Δ + 1 ≤ S := by
        dsimp only [S]; omega
      dsimp only [σk] at hcast_sz'
      rw [Nat.add_mul, Nat.one_mul]; omega

/-- Simultaneous capture-free universal block instantiation on the LHS (`gStarAllBlockL`). -/
def gStarAllBlockL {r : Nat} {Γ Δ : List QForm} (Y m : Nat) (B : Nat → QForm) (ψ : QForm)
    (hlc : lcQ 0 ψ = true) (hQF : ∀ j < m, IsQFree (B j) = true)
    (d : GStarProof r (substFVar (substBlockMap Y m B) ψ :: Γ) Δ) :
    GStarProof r (allBlockQ Y m ψ :: Γ) Δ :=
  let W := max Y (max (maxVarUsedQ ψ) (maxBUsed m B)) + 1
  let ψ_W := substFVar (substBlockMap Y m fun j => .fvar (strBitVar W j)) ψ
  have hYW : Y ≠ W := by dsimp only [W]; omega
  have hW_ψ : ∀ j < m, usesVarQ (strBitVar W j) ψ = false := fun j _ =>
    usesVarQ_false_of_ge_maxVarUsedQ ψ (by
      have h1 := le_strBitVar_fst W j; dsimp only [W] at h1 ⊢; omega)
  have hW_B : ∀ k < m, ∀ j < m, usesVarQ (strBitVar W j) (B k) = false := fun k hk j _ =>
    usesVarQ_false_of_ge_maxVarUsedQ (B k) (by
      have hbu := maxVarUsedQ_le_maxBUsed B hk
      have h1 := le_strBitVar_fst W j; dsimp only [W] at h1 ⊢; omega)
  have hlc_W : lcQ 0 ψ_W = true :=
    lcQ_substFVar_zero _ (lcQ_substBlockMap Y m _ fun _ _ => rfl) 0 ψ hlc
  have hsub_eq : substFVar (substBlockMap Y m B) ψ = substFVar (substBlockMap W m B) ψ_W := by
    dsimp only [ψ_W]; rw [substFVar_comp]
    apply substFVar_congr; intro u hu
    by_cases hex : ∃ j, j < m ∧ u = strBitVar Y j
    · rcases hex with ⟨j, hj, rfl⟩
      rw [substBlockMap_same Y m B j hj, substBlockMap_same Y m _ j hj]
      dsimp only [substFVar]; rw [substBlockMap_same W m B j hj]
    · rw [substBlockMap_other Y m B u (fun j hj h => hex ⟨j, hj, h⟩),
        substBlockMap_other Y m _ u (fun j hj h => hex ⟨j, hj, h⟩)]
      dsimp only [substFVar]
      exact (substBlockMap_other W m B u fun j hj huW => by
        have hf := hW_ψ j hj; rw [← huW] at hf
        exact Bool.noConfusion (hf.symm.trans hu)).symm
  have hblk_eq : allBlockQ W m ψ_W = allBlockQ Y m ψ := allBlockQ_rename_eq Y W hYW m ψ hW_ψ
  gStarCastL (congrArg (· :: Γ) hblk_eq)
    (gStarAllBlockL_fresh W B m ψ_W hlc_W hQF hW_B (gStarCastL (congrArg (· :: Γ) hsub_eq) d))

/-- Polynomial `gStarSize` bound for `gStarAllBlockL`. -/
theorem gStarAllBlockL_size {r : Nat} {Γ Δ : List QForm} (Y m : Nat) (B : Nat → QForm) (ψ : QForm)
    (M : Nat) (hBM : ∀ j < m, qSize (B j) ≤ M)
    (hlc : lcQ 0 ψ = true) (hQF : ∀ j < m, IsQFree (B j) = true)
    (d : GStarProof r (substFVar (substBlockMap Y m B) ψ :: Γ) Δ) :
    gStarSize (gStarAllBlockL Y m B ψ hlc hQF d) ≤
      gStarSize d + m * (qSize ψ * (M + 2) + m + seqSize Γ Δ + 2) := by
  dsimp only [gStarAllBlockL]
  let W := max Y (max (maxVarUsedQ ψ) (maxBUsed m B)) + 1
  let σW := substBlockMap Y m fun j => QForm.fvar (strBitVar W j)
  have hW_ψ : ∀ j < m, usesVarQ (strBitVar W j) ψ = false := fun j _ =>
    usesVarQ_false_of_ge_maxVarUsedQ ψ (by
      have h1 := le_strBitVar_fst W j; dsimp only [W] at h1 ⊢; omega)
  have hW_B : ∀ k < m, ∀ j < m, usesVarQ (strBitVar W j) (B k) = false := fun k hk j _ =>
    usesVarQ_false_of_ge_maxVarUsedQ (B k) (by
      have hbu := maxVarUsedQ_le_maxBUsed B hk
      have h1 := le_strBitVar_fst W j; dsimp only [W] at h1 ⊢; omega)
  have hlc_W : lcQ 0 (substFVar σW ψ) = true :=
    lcQ_substFVar_zero _ (lcQ_substBlockMap Y m _ fun _ _ => rfl) 0 ψ hlc
  have hsub_eq : substFVar (substBlockMap Y m B) ψ =
      substFVar (substBlockMap W m B) (substFVar σW ψ) := by
    dsimp only [σW]; rw [substFVar_comp]
    apply substFVar_congr; intro u hu
    by_cases hex : ∃ j, j < m ∧ u = strBitVar Y j
    · rcases hex with ⟨j, hj, rfl⟩
      rw [substBlockMap_same Y m B j hj, substBlockMap_same Y m _ j hj]
      dsimp only [substFVar]; rw [substBlockMap_same W m B j hj]
    · rw [substBlockMap_other Y m B u (fun j hj h => hex ⟨j, hj, h⟩),
        substBlockMap_other Y m _ u (fun j hj h => hex ⟨j, hj, h⟩)]
      dsimp only [substFVar]
      exact (substBlockMap_other W m B u fun j hj huW => by
        have hf := hW_ψ j hj; rw [← huW] at hf
        exact Bool.noConfusion (hf.symm.trans hu)).symm
  have hσW_sz : ∀ u, usesVarQ u ψ = true → qSize (σW u) ≤ M + 1 := fun u _ => by
    dsimp only [σW]
    by_cases hex : ∃ j, j < m ∧ u = strBitVar Y j
    · rcases hex with ⟨j, hj, rfl⟩; rw [substBlockMap_same Y m _ j hj]; simp [qSize]
    · rw [substBlockMap_other Y m _ u (fun j hj h => hex ⟨j, hj, h⟩)]; simp [qSize]
  have hσW_inv : ∀ u, usesVarQ u ψ = true → ∀ j < m,
      σW u = .fvar (strBitVar W j) ∨ usesVarQ (strBitVar W j) (σW u) = false := by
    intro u hu j hj
    dsimp only [σW]
    by_cases hex : ∃ i, i < m ∧ u = strBitVar Y i
    · rcases hex with ⟨i, hi, rfl⟩
      rw [substBlockMap_same Y m _ i hi]
      by_cases hij : i = j
      · subst hij; exact Or.inl rfl
      · refine Or.inr ?_
        simp only [usesVarQ, decide_eq_false_iff_not]
        intro heq; exact hij (strBitVar_inj heq).2
    · rw [substBlockMap_other Y m _ u (fun i hi h => hex ⟨i, hi, h⟩)]
      refine Or.inr ?_
      simp only [usesVarQ, decide_eq_false_iff_not]
      intro heq
      have hf := hW_ψ j hj; rw [← heq] at hf
      exact Bool.noConfusion (hf.symm.trans hu)
  rw [gStarSize_castL]
  have hbound := gStarAllBlockL_fresh_size (Γ := Γ) (Δ := Δ) W B M m hBM hW_B m (Nat.le_refl m)
    σW ψ hσW_sz hσW_inv hlc_W hQF hW_B (gStarCastL (congrArg (· :: Γ) hsub_eq) d)
  simpa [gStarSize_castL] using hbound

/-- Eigen-variable block universal introduction (`gStarAllBlockR`): derives
`Γ ⊢ allBlockQ Z m ψ :: Δ` from `Γ ⊢ ψ :: Δ` when `strBitVar Z k` (`k < m`) is unused in `Γ, Δ`. -/
def gStarAllBlockR {r : Nat} {Γ Δ : List QForm} (Z : Nat) :
    (m : Nat) → (ψ : QForm) → lcQ 0 ψ = true →
    (∀ k < m, ∀ γ ∈ Γ, usesVarQ (strBitVar Z k) γ = false) →
    (∀ k < m, ∀ δ ∈ Δ, usesVarQ (strBitVar Z k) δ = false) →
    GStarProof r Γ (ψ :: Δ) → GStarProof r Γ (allBlockQ Z m ψ :: Δ)
  | 0, _, _, _, _, d => d
  | k + 1, ψ, hlc, hΓ, hΔ, d =>
      let ih := gStarAllBlockR Z k ψ hlc
        (fun j hj => hΓ j (Nat.lt_succ_of_lt hj))
        (fun j hj => hΔ j (Nat.lt_succ_of_lt hj)) d
      let A := closeOne 0 (strBitVar Z k) (allBlockQ Z k ψ)
      have hopen : openQ 0 (.fvar (strBitVar Z k)) A = allBlockQ Z k ψ :=
        openQ_closeOne_self (strBitVar Z k) 0 (allBlockQ Z k ψ) (lcQ_allBlockQ Z k ψ hlc)
      have hFresh : freshForSeq (strBitVar Z k) Γ Δ A = true := by
        simp only [freshForSeq, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false]
        refine ⟨⟨fun γ hγ => by simp [hΓ k (Nat.lt_succ_self k) γ hγ],
          fun δ hδ => by simp [hΔ k (Nat.lt_succ_self k) δ hδ]⟩, ?_⟩
        dsimp only [A]; simp [usesVarQ_closeOne]
      .allR A (strBitVar Z k) hFresh (gStarCastR (congrArg (· :: Δ) hopen.symm) ih)

/-- Polynomial `gStarSize` bound for `gStarAllBlockR`. -/
theorem gStarAllBlockR_size {r : Nat} {Γ Δ : List QForm} (Z : Nat) :
    ∀ (m : Nat) (ψ : QForm) (hlc : lcQ 0 ψ = true)
      (hΓ : ∀ k < m, ∀ γ ∈ Γ, usesVarQ (strBitVar Z k) γ = false)
      (hΔ : ∀ k < m, ∀ δ ∈ Δ, usesVarQ (strBitVar Z k) δ = false)
      (d : GStarProof r Γ (ψ :: Δ)),
      gStarSize (gStarAllBlockR Z m ψ hlc hΓ hΔ d) ≤
        gStarSize d + m * (qSize ψ + m + seqSize Γ Δ + 2)
  | 0, _, _, _, _, d => by dsimp only [gStarAllBlockR, allBlockQ]; omega
  | k + 1, ψ, hlc, hΓ, hΔ, d => by
      dsimp only [gStarAllBlockR, allBlockQ]
      have hih := gStarAllBlockR_size Z k ψ hlc
        (fun j hj => hΓ j (Nat.lt_succ_of_lt hj))
        (fun j hj => hΔ j (Nat.lt_succ_of_lt hj)) d
      simp only [gStarSize_allR, gStarSize_castR, seqSize, qListSize, qSize,
        qSize_closeOne, qSize_allBlockQ]
      simp only [seqSize] at hih
      set S := qSize ψ + (k + 1) + (qListSize Γ + qListSize Δ + 1) + 2
      have hS_k : qSize ψ + k + (qListSize Γ + qListSize Δ + 1) + 2 ≤ S := by
        dsimp only [S]; omega
      have hih' := Nat.le_trans hih (Nat.add_le_add_left (Nat.mul_le_mul_left k hS_k) _)
      have hnode : qListSize Γ + (qSize ψ + k + 1 + qListSize Δ) + 1 ≤ S := by
        dsimp only [S]; omega
      rw [Nat.add_mul, Nat.one_mul]; omega

/-- Eigen-variable block existential elimination (`gStarExBlockL`): derives
`exBlockQ Z m ψ :: Γ ⊢ Δ` from `ψ :: Γ ⊢ Δ` when `strBitVar Z k` (`k < m`) is unused in `Γ, Δ`. -/
def gStarExBlockL {r : Nat} {Γ Δ : List QForm} (Z : Nat) :
    (m : Nat) → (ψ : QForm) → lcQ 0 ψ = true →
    (∀ k < m, ∀ γ ∈ Γ, usesVarQ (strBitVar Z k) γ = false) →
    (∀ k < m, ∀ δ ∈ Δ, usesVarQ (strBitVar Z k) δ = false) →
    GStarProof r (ψ :: Γ) Δ → GStarProof r (exBlockQ Z m ψ :: Γ) Δ
  | 0, _, _, _, _, d => d
  | k + 1, ψ, hlc, hΓ, hΔ, d =>
      let ih := gStarExBlockL Z k ψ hlc
        (fun j hj => hΓ j (Nat.lt_succ_of_lt hj))
        (fun j hj => hΔ j (Nat.lt_succ_of_lt hj)) d
      let A := closeOne 0 (strBitVar Z k) (exBlockQ Z k ψ)
      have hopen : openQ 0 (.fvar (strBitVar Z k)) A = exBlockQ Z k ψ :=
        openQ_closeOne_self (strBitVar Z k) 0 (exBlockQ Z k ψ) (lcQ_exBlockQ Z k ψ hlc)
      have hFresh : freshForSeq (strBitVar Z k) Γ Δ A = true := by
        simp only [freshForSeq, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false]
        refine ⟨⟨fun γ hγ => by simp [hΓ k (Nat.lt_succ_self k) γ hγ],
          fun δ hδ => by simp [hΔ k (Nat.lt_succ_self k) δ hδ]⟩, ?_⟩
        dsimp only [A]; simp [usesVarQ_closeOne]
      .exL A (strBitVar Z k) hFresh (gStarCastL (congrArg (· :: Γ) hopen.symm) ih)

/-- Polynomial `gStarSize` bound for `gStarExBlockL`. -/
theorem gStarExBlockL_size {r : Nat} {Γ Δ : List QForm} (Z : Nat) :
    ∀ (m : Nat) (ψ : QForm) (hlc : lcQ 0 ψ = true)
      (hΓ : ∀ k < m, ∀ γ ∈ Γ, usesVarQ (strBitVar Z k) γ = false)
      (hΔ : ∀ k < m, ∀ δ ∈ Δ, usesVarQ (strBitVar Z k) δ = false)
      (d : GStarProof r (ψ :: Γ) Δ),
      gStarSize (gStarExBlockL Z m ψ hlc hΓ hΔ d) ≤
        gStarSize d + m * (qSize ψ + m + seqSize Γ Δ + 2)
  | 0, _, _, _, _, d => by dsimp only [gStarExBlockL, exBlockQ]; omega
  | k + 1, ψ, hlc, hΓ, hΔ, d => by
      dsimp only [gStarExBlockL, exBlockQ]
      have hih := gStarExBlockL_size Z k ψ hlc
        (fun j hj => hΓ j (Nat.lt_succ_of_lt hj))
        (fun j hj => hΔ j (Nat.lt_succ_of_lt hj)) d
      simp only [gStarSize_exL, gStarSize_castL, seqSize, qListSize, qSize,
        qSize_closeOne, qSize_exBlockQ]
      simp only [seqSize] at hih
      set S := qSize ψ + (k + 1) + (qListSize Γ + qListSize Δ + 1) + 2
      have hS_k : qSize ψ + k + (qListSize Γ + qListSize Δ + 1) + 2 ≤ S := by
        dsimp only [S]; omega
      have hih' := Nat.le_trans hih (Nat.add_le_add_left (Nat.mul_le_mul_left k hS_k) _)
      have hnode : qSize ψ + k + 1 + qListSize Γ + qListSize Δ + 1 ≤ S := by
        dsimp only [S]; omega
      rw [Nat.add_mul, Nat.one_mul]; omega

private theorem substBlockMap_self_id (U m : Nat) (ψ : QForm) :
    ψ = substFVar (substBlockMap U m fun j => .fvar (strBitVar U j)) ψ := by
  calc
    ψ = substFVar QForm.fvar ψ := (substFVar_id ψ).symm
    _ = substFVar (substBlockMap U m fun j => .fvar (strBitVar U j)) ψ :=
      substFVar_congr ψ fun q _ => by
        by_cases hex : ∃ j, j < m ∧ q = strBitVar U j
        · rcases hex with ⟨j, hj, rfl⟩
          exact (substBlockMap_same U m (fun j => QForm.fvar (strBitVar U j)) j hj).symm
        · exact (substBlockMap_other U m (fun j => QForm.fvar (strBitVar U j)) q
            fun j hj h => hex ⟨j, hj, h⟩).symm

private theorem exBlockQ_self_fresh (U m : Nat) (A' : QForm) :
    ∀ k < m, ∀ δ ∈ [exBlockQ U m A'], usesVarQ (strBitVar U k) δ = false := by
  intro k hk δ hδ
  rcases List.mem_singleton.mp hδ with rfl
  rw [usesVarQ_exBlockQ]
  have hex : ∃ j, j < m ∧ strBitVar U k = strBitVar U j := ⟨k, hk, rfl⟩
  simp only [hex, ↓reduceIte]

private theorem allBlockQ_self_fresh (U m : Nat) (A : QForm) :
    ∀ k < m, ∀ γ ∈ [allBlockQ U m A], usesVarQ (strBitVar U k) γ = false := by
  intro k hk γ hγ
  rcases List.mem_singleton.mp hγ with rfl
  rw [usesVarQ_allBlockQ]
  have hex : ∃ j, j < m ∧ strBitVar U k = strBitVar U j := ⟨k, hk, rfl⟩
  simp only [hex, ↓reduceIte]

/-- Cut-free congruence for `exBlockQ`: `[A] ⊢ [A']` lifts to `[exBlockQ U m A] ⊢ [exBlockQ U m A']`. -/
def gStarExBlockCongr {r : Nat} (U m : Nat) {A A' : QForm}
    (hlcA : lcQ 0 A = true) (hlcA' : lcQ 0 A' = true)
    (d : GStarProof r [A] [A']) : GStarProof r [exBlockQ U m A] [exBlockQ U m A'] :=
  let fU : Nat → QForm := fun j => .fvar (strBitVar U j)
  let d1 : GStarProof r [A] [exBlockQ U m A'] :=
    gStarExBlockR (Δ := []) U m fU A' hlcA' (fun _ _ => rfl)
      (gStarCastR (congrArg (· :: []) (substBlockMap_self_id U m A')) d)
  gStarExBlockL U m A hlcA (fun _ _ _ h => False.elim (List.not_mem_nil h))
    (exBlockQ_self_fresh U m A') d1

/-- Polynomial `gStarSize` bound for `gStarExBlockCongr`. -/
theorem gStarExBlockCongr_size {r : Nat} (U m : Nat) {A A' : QForm}
    (hlcA : lcQ 0 A = true) (hlcA' : lcQ 0 A' = true)
    (d : GStarProof r [A] [A']) :
    gStarSize (gStarExBlockCongr U m hlcA hlcA' d) ≤
      gStarSize d + m * (4 * qSize A + 5 * qSize A' + 3 * m + 10) := by
  dsimp only [gStarExBlockCongr]
  let fU : Nat → QForm := fun j => .fvar (strBitVar U j)
  have h1 := gStarExBlockR_size (Γ := [A]) (Δ := []) U m fU A' 1
    (fun _ _ => by simp [fU, qSize]) hlcA' (fun _ _ => rfl)
    (gStarCastR (congrArg (· :: []) (substBlockMap_self_id U m A')) d)
  have h2 := gStarExBlockL_size (Γ := []) (Δ := [exBlockQ U m A']) U m A hlcA
    (fun _ _ _ h => False.elim (List.not_mem_nil h)) (exBlockQ_self_fresh U m A')
    (gStarExBlockR (Δ := []) U m fU A' hlcA' (fun _ _ => rfl)
      (gStarCastR (congrArg (· :: []) (substBlockMap_self_id U m A')) d))
  dsimp only [fU] at h1 h2
  simp only [gStarSize_castR, seqSize, qListSize, qSize_exBlockQ] at h1 h2
  nlinarith

/-- Cut-free congruence for `allBlockQ`: `[A] ⊢ [A']` lifts to `[allBlockQ U m A] ⊢ [allBlockQ U m A']`. -/
def gStarAllBlockCongr {r : Nat} (U m : Nat) {A A' : QForm}
    (hlcA : lcQ 0 A = true) (hlcA' : lcQ 0 A' = true)
    (d : GStarProof r [A] [A']) : GStarProof r [allBlockQ U m A] [allBlockQ U m A'] :=
  let fU : Nat → QForm := fun j => .fvar (strBitVar U j)
  let d1 : GStarProof r [allBlockQ U m A] [A'] :=
    gStarAllBlockL (Γ := []) U m fU A hlcA (fun _ _ => rfl)
      (gStarCastL (congrArg (· :: []) (substBlockMap_self_id U m A)) d)
  gStarAllBlockR U m A' hlcA' (allBlockQ_self_fresh U m A)
    (fun _ _ _ h => False.elim (List.not_mem_nil h)) d1

/-- Polynomial `gStarSize` bound for `gStarAllBlockCongr`. -/
theorem gStarAllBlockCongr_size {r : Nat} (U m : Nat) {A A' : QForm}
    (hlcA : lcQ 0 A = true) (hlcA' : lcQ 0 A' = true)
    (d : GStarProof r [A] [A']) :
    gStarSize (gStarAllBlockCongr U m hlcA hlcA' d) ≤
      gStarSize d + m * (5 * qSize A + 4 * qSize A' + 3 * m + 10) := by
  dsimp only [gStarAllBlockCongr]
  let fU : Nat → QForm := fun j => .fvar (strBitVar U j)
  have h1 := gStarAllBlockL_size (Γ := []) (Δ := [A']) U m fU A 1
    (fun _ _ => by simp [fU, qSize]) hlcA (fun _ _ => rfl)
    (gStarCastL (congrArg (· :: []) (substBlockMap_self_id U m A)) d)
  have h2 := gStarAllBlockR_size (Γ := [allBlockQ U m A]) (Δ := []) U m A' hlcA'
    (allBlockQ_self_fresh U m A) (fun _ _ _ h => False.elim (List.not_mem_nil h))
    (gStarAllBlockL (Γ := []) U m fU A hlcA (fun _ _ => rfl)
      (gStarCastL (congrArg (· :: []) (substBlockMap_self_id U m A)) d))
  dsimp only [fU] at h1 h2
  simp only [gStarSize_castL, seqSize, qListSize, qSize_allBlockQ] at h1 h2
  nlinarith


/-! ### Polynomial Dominance Combinators & Cut-Free `substStr` / Comprehension Proofs -/

/-- Uniform polynomial upper bound on a `(ρ, L)`-indexed quantity. -/
def PolyDom (f : (Nat → Nat) → (Nat → Nat) → Nat) : Prop :=
  ∃ C E : Nat, 1 ≤ C ∧ ∀ (ρ L : Nat → Nat) (B : Nat),
    2 ≤ B → (∀ y, ρ y ≤ B) → (∀ X, L X ≤ B) → f ρ L ≤ C * B ^ E

/-- Any constant `K` satisfies `PolyDom`. -/
theorem polyDom_const (K : Nat) : PolyDom (fun _ _ => K) :=
  ⟨K + 1, 0, by omega, fun _ _ _ _ _ _ => by simp⟩

/-- Pointwise dominance preserves `PolyDom`. -/
theorem polyDom_mono {f g : (Nat → Nat) → (Nat → Nat) → Nat}
    (hf : PolyDom f) (hle : ∀ ρ L, g ρ L ≤ f ρ L) : PolyDom g := by
  obtain ⟨C, E, hC, hb⟩ := hf
  exact ⟨C, E, hC, fun ρ L B hB hρ hL => Nat.le_trans (hle ρ L) (hb ρ L B hB hρ hL)⟩

/-- Pointwise sum preserves `PolyDom`. -/
theorem polyDom_add {f g : (Nat → Nat) → (Nat → Nat) → Nat}
    (hf : PolyDom f) (hg : PolyDom g) : PolyDom (fun ρ L => f ρ L + g ρ L) := by
  obtain ⟨C₁, E₁, _, h1⟩ := hf
  obtain ⟨C₂, E₂, _, h2⟩ := hg
  refine ⟨C₁ + C₂, max E₁ E₂, by omega, fun ρ L B hB hρ hL => ?_⟩
  have a1 := Nat.le_trans (h1 ρ L B hB hρ hL)
    (Nat.mul_le_mul_left C₁ (Nat.pow_le_pow_right (by omega) (Nat.le_max_left E₁ E₂)))
  have a2 := Nat.le_trans (h2 ρ L B hB hρ hL)
    (Nat.mul_le_mul_left C₂ (Nat.pow_le_pow_right (by omega) (Nat.le_max_right E₁ E₂)))
  dsimp only
  rw [Nat.add_mul]; omega

/-- Pointwise product preserves `PolyDom`. -/
theorem polyDom_mul {f g : (Nat → Nat) → (Nat → Nat) → Nat}
    (hf : PolyDom f) (hg : PolyDom g) : PolyDom (fun ρ L => f ρ L * g ρ L) := by
  obtain ⟨C₁, E₁, hC₁, h1⟩ := hf
  obtain ⟨C₂, E₂, hC₂, h2⟩ := hg
  refine ⟨C₁ * C₂, E₁ + E₂, Nat.mul_le_mul hC₁ hC₂, fun ρ L B hB hρ hL => ?_⟩
  have hm := Nat.mul_le_mul (h1 ρ L B hB hρ hL) (h2 ρ L B hB hρ hL)
  have heq : (C₁ * B ^ E₁) * (C₂ * B ^ E₂) = (C₁ * C₂) * B ^ (E₁ + E₂) := by
    rw [Nat.pow_add]; ring
  rwa [heq] at hm

/-- Number-term evaluation `t.evalLen ρ L` satisfies `PolyDom`. -/
theorem polyDom_evalLen (t : NumTerm) : PolyDom (fun ρ L => t.evalLen ρ L) :=
  ⟨1, t.polyExp, Nat.le_refl 1, fun ρ L B hB hρ hL => by
    simpa using numTerm_evalLen_poly_bound t ρ L B hB hρ hL⟩

/-- Propositional size `qSize (translateS0 ρ L φ)` satisfies `PolyDom`. -/
theorem polyDom_qSizeS0 (φ : SigmaB0Form) :
    PolyDom (fun ρ L => qSize (translateS0 ρ L φ)) :=
  qSize_translateS0_poly φ

/-- Propositional size `qSize (translateSOForm ρ L φ)` satisfies `PolyDom`. -/
theorem polyDom_qSizeSO (φ : SOFormula) :
    PolyDom (fun ρ L => qSize (translateSOForm ρ L φ)) :=
  qSize_translateSOForm_le φ

/-- Propositional sequent size of `(Γ, Δ)` under `translateSOForm` satisfies `PolyDom`. -/
theorem polyDom_seqSizeSO (Γ Δ : List SOFormula) :
    PolyDom (fun ρ L => seqSize (Γ.map (translateSOForm ρ L)) (Δ.map (translateSOForm ρ L))) :=
  seqSize_translateSOForm_poly Γ Δ

/-- Propositional sequent size of `(Γ, Δ)` under `translateS0` satisfies `PolyDom`. -/
theorem polyDom_seqSizeS0 (Γ Δ : List SigmaB0Form) :
    PolyDom (fun ρ L => seqSize (Γ.map (translateS0 ρ L)) (Δ.map (translateS0 ρ L))) := by
  refine polyDom_mono (polyDom_seqSizeSO (Γ.map .s0) (Δ.map .s0)) fun ρ L => ?_
  simp only [List.map_map]
  exact Nat.le_refl _

/-- Uniform polynomial bound across `k ≤ b.evalLen ρ L` when updating `ρ[x := k]`. -/
theorem polyDom_updateNum_bound (x : Nat) (b : NumTerm)
    {f : (Nat → Nat) → (Nat → Nat) → Nat} (hf : PolyDom f) :
    ∃ C E : Nat, 1 ≤ C ∧ ∀ (ρ L : Nat → Nat) (B : Nat),
      2 ≤ B → (∀ y, ρ y ≤ B) → (∀ X, L X ≤ B) →
      ∀ k ≤ b.evalLen ρ L, f (updateEnv ρ x k) L ≤ C * B ^ E := by
  obtain ⟨C, E, hC, hb⟩ := hf
  let eb := max 1 b.polyExp
  refine ⟨C, eb * E, hC, fun ρ L B hB hρ hL k hk => ?_⟩
  have hbe : b.evalLen ρ L ≤ B ^ eb :=
    Nat.le_trans (numTerm_evalLen_poly_bound b ρ L B hB hρ hL)
      (Nat.pow_le_pow_right (by omega) (Nat.le_max_right 1 b.polyExp))
  have hB' : 2 ≤ B ^ eb := Nat.le_trans hB (Nat.le_self_pow (by omega : eb ≠ 0) B)
  have hρ' : ∀ y, updateEnv ρ x k y ≤ B ^ eb := fun y => by
    by_cases hyx : y = x
    · subst hyx; simp only [updateEnv_same]; exact Nat.le_trans hk hbe
    · simp only [updateEnv_ne _ _ hyx]
      exact Nat.le_trans (hρ y) (Nat.le_self_pow (by omega : eb ≠ 0) B)
  have hL' : ∀ X, L X ≤ B ^ eb := fun X =>
    Nat.le_trans (hL X) (Nat.le_self_pow (by omega : eb ≠ 0) B)
  have res := hb (updateEnv ρ x k) L (B ^ eb) hB' hρ' hL'
  rwa [← Nat.pow_mul] at res

/-- Updating string length `L[Z := t.evalLen ρ L]` preserves `PolyDom`. -/
theorem polyDom_updateLen (Z : Nat) (t : NumTerm)
    {f : (Nat → Nat) → (Nat → Nat) → Nat} (hf : PolyDom f) :
    PolyDom (fun ρ L => f ρ (updateEnv L Z (t.evalLen ρ L))) := by
  obtain ⟨C, E, hC, hb⟩ := hf
  let et := max 1 t.polyExp
  refine ⟨C, et * E, hC, fun ρ L B hB hρ hL => ?_⟩
  have hte : t.evalLen ρ L ≤ B ^ et :=
    Nat.le_trans (numTerm_evalLen_poly_bound t ρ L B hB hρ hL)
      (Nat.pow_le_pow_right (by omega) (Nat.le_max_right 1 t.polyExp))
  have hB' : 2 ≤ B ^ et := Nat.le_trans hB (Nat.le_self_pow (by omega : et ≠ 0) B)
  have hρ' : ∀ y, ρ y ≤ B ^ et := fun y =>
    Nat.le_trans (hρ y) (Nat.le_self_pow (by omega : et ≠ 0) B)
  have hL' : ∀ X, updateEnv L Z (t.evalLen ρ L) X ≤ B ^ et := fun X => by
    by_cases hXZ : X = Z
    · subst hXZ; simp only [updateEnv_same]; exact hte
    · simp only [updateEnv_ne _ _ hXZ]
      exact Nat.le_trans (hL X) (Nat.le_self_pow (by omega : et ≠ 0) B)
  have res := hb ρ (updateEnv L Z (t.evalLen ρ L)) (B ^ et) hB' hρ' hL'
  rwa [← Nat.pow_mul] at res

private def gStarNegCongr {r : Nat} {A B : QForm} (d : GStarProof r [B] [A]) :
    GStarProof r [.neg A] [.neg B] :=
  .negL A (.exchangeR (Δ₁ := []) (.neg B) A (.negR B d))

private theorem gStarNegCongr_size {r : Nat} {A B : QForm} (d : GStarProof r [B] [A]) :
    gStarSize (gStarNegCongr d) ≤ gStarSize d + 3 * (qSize A + qSize B) + 12 := by
  dsimp only [gStarNegCongr, gStarSize, seqSize, qListSize, qSize, List.nil_append]
  omega

private def gStarAndCongr {r : Nat} {A₁ A₂ B₁ B₂ : QForm}
    (d₁ : GStarProof r [A₁] [B₁]) (d₂ : GStarProof r [A₂] [B₂]) :
    GStarProof r [.and A₁ A₂] [.and B₁ B₂] :=
  .andL A₁ A₂ (.andR B₁ B₂
    (.exchangeL (Γ₁ := []) A₂ A₁ (.weakenL A₂ d₁))
    (.weakenL A₁ d₂))

private theorem gStarAndCongr_size {r : Nat} {A₁ A₂ B₁ B₂ : QForm}
    (d₁ : GStarProof r [A₁] [B₁]) (d₂ : GStarProof r [A₂] [B₂]) :
    gStarSize (gStarAndCongr d₁ d₂) ≤
      gStarSize d₁ + gStarSize d₂ + 6 * (qSize A₁ + qSize A₂ + qSize B₁ + qSize B₂) + 20 := by
  dsimp only [gStarAndCongr, gStarSize, seqSize, qListSize, qSize, List.nil_append]
  omega

private def gStarOrCongr {r : Nat} {A₁ A₂ B₁ B₂ : QForm}
    (d₁ : GStarProof r [A₁] [B₁]) (d₂ : GStarProof r [A₂] [B₂]) :
    GStarProof r [.or A₁ A₂] [.or B₁ B₂] :=
  .orR B₁ B₂ (.orL A₁ A₂
    (.exchangeR (Δ₁ := []) B₂ B₁ (.weakenR B₂ d₁))
    (.weakenR B₁ d₂))

private theorem gStarOrCongr_size {r : Nat} {A₁ A₂ B₁ B₂ : QForm}
    (d₁ : GStarProof r [A₁] [B₁]) (d₂ : GStarProof r [A₂] [B₂]) :
    gStarSize (gStarOrCongr d₁ d₂) ≤
      gStarSize d₁ + gStarSize d₂ + 6 * (qSize A₁ + qSize A₂ + qSize B₁ + qSize B₂) + 20 := by
  dsimp only [gStarOrCongr, gStarSize, seqSize, qListSize, qSize, List.nil_append]
  omega

private def gStarImpCongr {r : Nat} {A₁ A₂ B₁ B₂ : QForm}
    (d₁ : GStarProof r [B₁] [A₁]) (d₂ : GStarProof r [A₂] [B₂]) :
    GStarProof r [.imp A₁ A₂] [.imp B₁ B₂] :=
  .impR B₁ B₂ (.exchangeL (Γ₁ := []) (.imp A₁ A₂) B₁
    (.impL A₁ A₂
      (.exchangeR (Δ₁ := []) B₂ A₁ (.weakenR B₂ d₁))
      (.exchangeL (Γ₁ := []) B₁ A₂ (.weakenL B₁ d₂))))

private theorem gStarImpCongr_size {r : Nat} {A₁ A₂ B₁ B₂ : QForm}
    (d₁ : GStarProof r [B₁] [A₁]) (d₂ : GStarProof r [A₂] [B₂]) :
    gStarSize (gStarImpCongr d₁ d₂) ≤
      gStarSize d₁ + gStarSize d₂ + 8 * (qSize A₁ + qSize A₂ + qSize B₁ + qSize B₂) + 30 := by
  dsimp only [gStarImpCongr, gStarSize, seqSize, qListSize, qSize, List.nil_append]
  omega

private def gStarQConjCongr {r : Nat} : (ks : List Nat) → (f g : Nat → QForm) →
    (∀ k ∈ ks, GStarProof r [f k] [g k]) →
    GStarProof r [qConj (ks.map f)] [qConj (ks.map g)]
  | [], _, _, _ => gStarId [] [] .top
  | k :: rest, f, g, h =>
      gStarAndCongr (h k List.mem_cons_self)
        (gStarQConjCongr rest f g fun j hj => h j (List.mem_cons_of_mem _ hj))

private theorem gStarQConjCongr_size {r : Nat} : (ks : List Nat) → (f g : Nat → QForm) →
    (B : Nat) → (h : ∀ k ∈ ks, GStarProof r [f k] [g k]) →
    (hB : ∀ k (hk : k ∈ ks), gStarSize (h k hk) ≤ B) →
    gStarSize (gStarQConjCongr ks f g h) ≤
      (ks.length + 1) * (B + 18 * (qListSize (ks.map f) + qListSize (ks.map g)) + 40)
  | [], _, _, _, _, _ => by
      dsimp only [gStarQConjCongr, gStarId, gStarSize, seqSize]
      simp only [List.map_nil, List.length_nil, qConj, qSize, qListSize]
      omega
  | k :: rest, f, g, B, h, hB => by
      dsimp only [gStarQConjCongr]
      refine Nat.le_trans (gStarAndCongr_size (h k List.mem_cons_self)
        (gStarQConjCongr rest f g fun j hj => h j (List.mem_cons_of_mem _ hj))) ?_
      have hk := hB k List.mem_cons_self
      have hih := gStarQConjCongr_size rest f g B
        (fun j hj => h j (List.mem_cons_of_mem _ hj))
        (fun j hj => hB j (List.mem_cons_of_mem _ hj))
      have hlen1 := qListSize_ge_length (rest.map f)
      have hlen2 := qListSize_ge_length (rest.map g)
      simp only [List.map_cons, qListSize, qSize_qConj, List.length_map, List.length_cons] at hih hlen1 hlen2 ⊢
      set S := B + 18 * (qSize (f k) + qListSize (rest.map f) + (qSize (g k) + qListSize (rest.map g))) + 40
      have hS_rest : B + 18 * (qListSize (rest.map f) + qListSize (rest.map g)) + 40 ≤ S := by
        dsimp only [S]; omega
      have hih' := Nat.le_trans hih (Nat.mul_le_mul_left (rest.length + 1) hS_rest)
      have hstep : B + 6 * (qSize (f k) + (qListSize (rest.map f) + rest.length + 1) +
          qSize (g k) + (qListSize (rest.map g) + rest.length + 1)) + 20 ≤ S := by
        dsimp only [S]; omega
      rw [Nat.add_mul, Nat.one_mul]; omega

private def gStarQDisjCongr {r : Nat} : (ks : List Nat) → (f g : Nat → QForm) →
    (∀ k ∈ ks, GStarProof r [f k] [g k]) →
    GStarProof r [qDisj (ks.map f)] [qDisj (ks.map g)]
  | [], _, _, _ => gStarId [] [] .bot
  | k :: rest, f, g, h =>
      gStarOrCongr (h k List.mem_cons_self)
        (gStarQDisjCongr rest f g fun j hj => h j (List.mem_cons_of_mem _ hj))

private theorem gStarQDisjCongr_size {r : Nat} : (ks : List Nat) → (f g : Nat → QForm) →
    (B : Nat) → (h : ∀ k ∈ ks, GStarProof r [f k] [g k]) →
    (hB : ∀ k (hk : k ∈ ks), gStarSize (h k hk) ≤ B) →
    gStarSize (gStarQDisjCongr ks f g h) ≤
      (ks.length + 1) * (B + 18 * (qListSize (ks.map f) + qListSize (ks.map g)) + 40)
  | [], _, _, _, _, _ => by
      dsimp only [gStarQDisjCongr, gStarId, gStarSize, seqSize]
      simp only [List.map_nil, List.length_nil, qDisj, qSize, qListSize]
      omega
  | k :: rest, f, g, B, h, hB => by
      dsimp only [gStarQDisjCongr]
      refine Nat.le_trans (gStarOrCongr_size (h k List.mem_cons_self)
        (gStarQDisjCongr rest f g fun j hj => h j (List.mem_cons_of_mem _ hj))) ?_
      have hk := hB k List.mem_cons_self
      have hih := gStarQDisjCongr_size rest f g B
        (fun j hj => h j (List.mem_cons_of_mem _ hj))
        (fun j hj => hB j (List.mem_cons_of_mem _ hj))
      have hlen1 := qListSize_ge_length (rest.map f)
      have hlen2 := qListSize_ge_length (rest.map g)
      simp only [List.map_cons, qListSize, qSize_qDisj, List.length_map, List.length_cons] at hih hlen1 hlen2 ⊢
      set S := B + 18 * (qSize (f k) + qListSize (rest.map f) + (qSize (g k) + qListSize (rest.map g))) + 40
      have hS_rest : B + 18 * (qListSize (rest.map f) + qListSize (rest.map g)) + 40 ≤ S := by
        dsimp only [S]; omega
      have hih' := Nat.le_trans hih (Nat.mul_le_mul_left (rest.length + 1) hS_rest)
      have hstep : B + 6 * (qSize (f k) + (qListSize (rest.map f) + rest.length + 1) +
          qSize (g k) + (qListSize (rest.map g) + rest.length + 1)) + 20 ≤ S := by
        dsimp only [S]; omega
      rw [Nat.add_mul, Nat.one_mul]; omega

private theorem evalLen_substStrLen_eq_len (Y : Nat) (s : NumTerm) (ρ L : Nat → Nat) :
    ∀ t : NumTerm, (t.substStrLen Y s).evalLen ρ L = t.evalLen ρ (updateEnv L Y (s.evalLen ρ L))
  | .var _ | .zero | .one => rfl
  | .len Z => by
      dsimp only [NumTerm.substStrLen]
      by_cases hZY : Z = Y <;> simp [hZY, NumTerm.evalLen, updateEnv]
  | .add t₁ t₂ => by
      dsimp only [NumTerm.substStrLen, NumTerm.evalLen]
      rw [evalLen_substStrLen_eq_len Y s ρ L t₁, evalLen_substStrLen_eq_len Y s ρ L t₂]
  | .mul t₁ t₂ => by
      dsimp only [NumTerm.substStrLen, NumTerm.evalLen]
      rw [evalLen_substStrLen_eq_len Y s ρ L t₁, evalLen_substStrLen_eq_len Y s ρ L t₂]

/-- Propositional bit formula for index `j` of a `Σ^B_0`-string definition `F` under `(ρ, L)`. -/
abbrev strDefBitQ (F : SigmaB0StrDef) (ρ L : Nat → Nat) (j : Nat) : QForm :=
  translateS0 (updateEnv ρ F.bitVar j) L F.bitForm

private theorem numTerm_evalLen_congr_num' (ρ₁ ρ₂ L : Nat → Nat) :
    ∀ (t : NumTerm), (∀ u ≤ t.maxVar, ρ₁ u = ρ₂ u) → t.evalLen ρ₁ L = t.evalLen ρ₂ L
  | .var x, h => h x (Nat.le_refl x)
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .add a b, h => congrArg₂ (· + ·)
      (numTerm_evalLen_congr_num' ρ₁ ρ₂ L a fun u hu => h u (Nat.le_trans hu (Nat.le_max_left _ _)))
      (numTerm_evalLen_congr_num' ρ₁ ρ₂ L b fun u hu => h u (Nat.le_trans hu (Nat.le_max_right _ _)))
  | .mul a b, h => congrArg₂ (· * ·)
      (numTerm_evalLen_congr_num' ρ₁ ρ₂ L a fun u hu => h u (Nat.le_trans hu (Nat.le_max_left _ _)))
      (numTerm_evalLen_congr_num' ρ₁ ρ₂ L b fun u hu => h u (Nat.le_trans hu (Nat.le_max_right _ _)))

private theorem numTerm_evalLen_updateLen_unused (X m : Nat) (ρ L : Nat → Nat) :
    ∀ (t : NumTerm), t.hasStrVar X = false → t.evalLen ρ (updateEnv L X m) = t.evalLen ρ L
  | .var _, _ | .zero, _ | .one, _ => rfl
  | .len Y, h => by
      simp only [NumTerm.hasStrVar, decide_eq_false_iff_not] at h
      simp [NumTerm.evalLen, updateEnv, h]
  | .add t₁ t₂, h => by
      simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [NumTerm.evalLen]
      rw [numTerm_evalLen_updateLen_unused X m ρ L t₁ h.1,
          numTerm_evalLen_updateLen_unused X m ρ L t₂ h.2]
  | .mul t₁ t₂, h => by
      simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [NumTerm.evalLen]
      rw [numTerm_evalLen_updateLen_unused X m ρ L t₁ h.1,
          numTerm_evalLen_updateLen_unused X m ρ L t₂ h.2]

private theorem strDefBitQ_updateNum_unused (F : SigmaB0StrDef) (x v : Nat) (ρ L : Nat → Nat)
    (hx : F.maxVar < x) :
    strDefBitQ F (updateEnv ρ x v) L = strDefBitQ F ρ L := by
  funext j
  dsimp only [strDefBitQ]
  dsimp only [SigmaB0StrDef.maxVar] at hx
  have hbx : F.bitVar ≠ x := by omega
  rw [SecondOrderPSpaceExpArith.updateEnv_comm ρ v j hbx.symm]
  exact translateS0_congr_num F.bitForm _ _ L fun u hu => by
    simp [updateEnv, show u ≠ x by omega]

private theorem numTerm_hasStrVar_false_of_gt' :
    ∀ (t : NumTerm) (W : Nat), numTermMaxStrVar t < W → t.hasStrVar W = false
  | .var _, _, _ | .zero, _, _ | .one, _, _ => rfl
  | .len U, W, h => by simp [numTermMaxStrVar] at h; simp [NumTerm.hasStrVar, show U ≠ W by omega]
  | .add a b, W, h | .mul a b, W, h => by
      simp only [numTermMaxStrVar, Nat.max_lt] at h
      simp [NumTerm.hasStrVar, numTerm_hasStrVar_false_of_gt' a W h.1,
        numTerm_hasStrVar_false_of_gt' b W h.2]

private theorem sigmaB0_hasStrVar_false_of_gt' :
    ∀ (φ : SigmaB0Form) (W : Nat), sigmaB0MaxStrVar φ < W → φ.hasStrVar W = false
  | .eq a b, W, h | .le a b, W, h | .lt a b, W, h => by
      simp only [sigmaB0MaxStrVar, Nat.max_lt] at h
      simp [SigmaB0Form.hasStrVar, numTerm_hasStrVar_false_of_gt' a W h.1,
        numTerm_hasStrVar_false_of_gt' b W h.2]
  | .mem a U, W, h => by
      simp only [sigmaB0MaxStrVar, Nat.max_lt] at h
      simp [SigmaB0Form.hasStrVar, numTerm_hasStrVar_false_of_gt' a W h.1, show U ≠ W by omega]
  | .const _, _, _ => rfl
  | .neg φ, W, h => sigmaB0_hasStrVar_false_of_gt' φ W h
  | .and φ ψ, W, h | .or φ ψ, W, h => by
      simp only [sigmaB0MaxStrVar, Nat.max_lt] at h
      simp [SigmaB0Form.hasStrVar, sigmaB0_hasStrVar_false_of_gt' φ W h.1,
        sigmaB0_hasStrVar_false_of_gt' ψ W h.2]
  | .bAll _ b φ, W, h | .bEx _ b φ, W, h => by
      simp only [sigmaB0MaxStrVar, Nat.max_lt] at h
      simp [SigmaB0Form.hasStrVar, numTerm_hasStrVar_false_of_gt' b W h.1,
        sigmaB0_hasStrVar_false_of_gt' φ W h.2]

private theorem strDefBitQ_updateLen_unused (F : SigmaB0StrDef) (W m₀ : Nat) (ρ L : Nat → Nat)
    (hW : strDefMaxStrVar F < W) :
    strDefBitQ F ρ (updateEnv L W m₀) = strDefBitQ F ρ L := by
  funext j
  dsimp only [strDefBitQ]
  dsimp only [strDefMaxStrVar] at hW
  exact translateS0_updateLen_unused W m₀ F.bitForm _ L
    (sigmaB0_hasStrVar_false_of_gt' F.bitForm W (by omega))

private def gStarSubstStrS0Raw (Y : Nat) (F : SigmaB0StrDef) :
    (φ : SigmaB0Form) → (ρ L : Nat → Nat) → φ.boundVarsGe (F.maxVar + 1) →
    GStarProof 0 [translateS0 ρ L (φ.substStrRaw Y F)]
      [substFVar (substBlockMap Y (F.lenTerm.evalLen ρ L) (strDefBitQ F ρ L))
        (translateS0 ρ (updateEnv L Y (F.lenTerm.evalLen ρ L)) φ)] ×
    GStarProof 0
      [substFVar (substBlockMap Y (F.lenTerm.evalLen ρ L) (strDefBitQ F ρ L))
        (translateS0 ρ (updateEnv L Y (F.lenTerm.evalLen ρ L)) φ)]
      [translateS0 ρ L (φ.substStrRaw Y F)]
  | .eq t₁ t₂, ρ, L, _ =>
      have heq : translateS0 ρ L ((SigmaB0Form.eq t₁ t₂).substStrRaw Y F) =
          substFVar (substBlockMap Y (F.lenTerm.evalLen ρ L) (strDefBitQ F ρ L))
            (translateS0 ρ (updateEnv L Y (F.lenTerm.evalLen ρ L)) (.eq t₁ t₂)) := by
        dsimp only [SigmaB0Form.substStrRaw, translateS0]
        rw [evalLen_substStrLen_eq_len Y F.lenTerm ρ L t₁,
          evalLen_substStrLen_eq_len Y F.lenTerm ρ L t₂]
        cases decide (t₁.evalLen ρ (updateEnv L Y (F.lenTerm.evalLen ρ L)) =
          t₂.evalLen ρ (updateEnv L Y (F.lenTerm.evalLen ρ L))) <;> rfl
      ⟨gStarCastR (congrArg (· :: []) heq) (gStarId [] [] _),
       gStarCastL (congrArg (· :: []) heq) (gStarId [] [] _)⟩
  | .le t₁ t₂, ρ, L, _ =>
      have heq : translateS0 ρ L ((SigmaB0Form.le t₁ t₂).substStrRaw Y F) =
          substFVar (substBlockMap Y (F.lenTerm.evalLen ρ L) (strDefBitQ F ρ L))
            (translateS0 ρ (updateEnv L Y (F.lenTerm.evalLen ρ L)) (.le t₁ t₂)) := by
        dsimp only [SigmaB0Form.substStrRaw, translateS0]
        rw [evalLen_substStrLen_eq_len Y F.lenTerm ρ L t₁,
          evalLen_substStrLen_eq_len Y F.lenTerm ρ L t₂]
        cases decide (t₁.evalLen ρ (updateEnv L Y (F.lenTerm.evalLen ρ L)) ≤
          t₂.evalLen ρ (updateEnv L Y (F.lenTerm.evalLen ρ L))) <;> rfl
      ⟨gStarCastR (congrArg (· :: []) heq) (gStarId [] [] _),
       gStarCastL (congrArg (· :: []) heq) (gStarId [] [] _)⟩
  | .lt t₁ t₂, ρ, L, _ =>
      have heq : translateS0 ρ L ((SigmaB0Form.lt t₁ t₂).substStrRaw Y F) =
          substFVar (substBlockMap Y (F.lenTerm.evalLen ρ L) (strDefBitQ F ρ L))
            (translateS0 ρ (updateEnv L Y (F.lenTerm.evalLen ρ L)) (.lt t₁ t₂)) := by
        dsimp only [SigmaB0Form.substStrRaw, translateS0]
        rw [evalLen_substStrLen_eq_len Y F.lenTerm ρ L t₁,
          evalLen_substStrLen_eq_len Y F.lenTerm ρ L t₂]
        cases decide (t₁.evalLen ρ (updateEnv L Y (F.lenTerm.evalLen ρ L)) <
          t₂.evalLen ρ (updateEnv L Y (F.lenTerm.evalLen ρ L))) <;> rfl
      ⟨gStarCastR (congrArg (· :: []) heq) (gStarId [] [] _),
       gStarCastL (congrArg (· :: []) heq) (gStarId [] [] _)⟩
  | .const b, _, _, _ =>
      have heq : ∀ σ, substFVar σ (qBool b) = qBool b := fun _ => by cases b <;> rfl
      ⟨gStarCastR (congrArg (· :: []) (heq _).symm) (gStarId [] [] _),
       gStarCastL (congrArg (· :: []) (heq _).symm) (gStarId [] [] _)⟩
  | .mem t Z, ρ, L, _ =>
      let m := F.lenTerm.evalLen ρ L
      let t' := t.substStrLen Y F.lenTerm
      let k := t'.evalLen ρ L
      have hk_eq : t.evalLen ρ (updateEnv L Y m) = k :=
        (evalLen_substStrLen_eq_len Y F.lenTerm ρ L t).symm
      if hZY : Z = Y then
        have hlhs : translateS0 ρ L ((SigmaB0Form.mem t Z).substStrRaw Y F) =
            .and (qBool (decide (k < m))) (strDefBitQ F ρ L k) := by
          dsimp only [SigmaB0Form.substStrRaw]
          simp only [hZY, ↓reduceIte, translateS0, translateS0_substNum]
          rfl
        if hlt : k < m then
          have hlhs' : translateS0 ρ L ((SigmaB0Form.mem t Z).substStrRaw Y F) =
              .and .top (strDefBitQ F ρ L k) := by
            rw [hlhs]; simp [qBool, hlt]
          have hrhs' : substFVar (substBlockMap Y m (strDefBitQ F ρ L))
              (translateS0 ρ (updateEnv L Y m) (.mem t Z)) = strDefBitQ F ρ L k := by
            subst hZY
            simp only [translateS0, hk_eq, updateEnv_same, hlt, ↓reduceIte, substFVar]
            exact substBlockMap_same Z m (strDefBitQ F ρ L) k hlt
          ⟨gStarCastL (congrArg (· :: []) hlhs'.symm)
            (gStarCastR (congrArg (· :: []) hrhs'.symm)
              (.andL .top (strDefBitQ F ρ L k) (.weakenL .top (gStarId [] [] _)))),
           gStarCastL (congrArg (· :: []) hrhs'.symm)
            (gStarCastR (congrArg (· :: []) hlhs'.symm)
              (.andR .top (strDefBitQ F ρ L k) (.topR List.mem_cons_self) (gStarId [] [] _)))⟩
        else
          have hlhs' : translateS0 ρ L ((SigmaB0Form.mem t Z).substStrRaw Y F) =
              .and .bot (strDefBitQ F ρ L k) := by
            rw [hlhs]; simp [qBool, hlt]
          have hrhs' : substFVar (substBlockMap Y m (strDefBitQ F ρ L))
              (translateS0 ρ (updateEnv L Y m) (.mem t Z)) = .bot := by
            subst hZY
            simp only [translateS0, hk_eq, updateEnv_same, hlt, ↓reduceIte, substFVar]
          ⟨gStarCastL (congrArg (· :: []) hlhs'.symm)
            (gStarCastR (congrArg (· :: []) hrhs'.symm)
              (.andL .bot (strDefBitQ F ρ L k) (.botL List.mem_cons_self))),
           gStarCastL (congrArg (· :: []) hrhs'.symm)
            (gStarCastR (congrArg (· :: []) hlhs'.symm)
              (.botL List.mem_cons_self))⟩
      else
        have heq : translateS0 ρ L ((SigmaB0Form.mem t Z).substStrRaw Y F) =
            substFVar (substBlockMap Y m (strDefBitQ F ρ L))
              (translateS0 ρ (updateEnv L Y m) (.mem t Z)) := by
          dsimp only [SigmaB0Form.substStrRaw]
          simp only [hZY, ↓reduceIte, translateS0, updateEnv_ne _ _ hZY]
          rw [hk_eq]
          change (if k < L Z then QForm.fvar (strBitVar Z k) else QForm.bot) = _
          by_cases hlt : k < L Z
          · simp only [hlt, ↓reduceIte, substFVar]
            exact (substBlockMap_other Y m _ (strBitVar Z k)
              fun _ _ h => hZY (strBitVar_inj h).1).symm
          · simp [hlt, substFVar]
        ⟨gStarCastR (congrArg (· :: []) heq) (gStarId [] [] _),
         gStarCastL (congrArg (· :: []) heq) (gStarId [] [] _)⟩
  | .neg φ, ρ, L, h =>
      let ih := gStarSubstStrS0Raw Y F φ ρ L h
      ⟨gStarNegCongr ih.2, gStarNegCongr ih.1⟩
  | .and φ ψ, ρ, L, ⟨h1, h2⟩ =>
      let ih1 := gStarSubstStrS0Raw Y F φ ρ L h1
      let ih2 := gStarSubstStrS0Raw Y F ψ ρ L h2
      ⟨gStarAndCongr ih1.1 ih2.1, gStarAndCongr ih1.2 ih2.2⟩
  | .or φ ψ, ρ, L, ⟨h1, h2⟩ =>
      let ih1 := gStarSubstStrS0Raw Y F φ ρ L h1
      let ih2 := gStarSubstStrS0Raw Y F ψ ρ L h2
      ⟨gStarOrCongr ih1.1 ih2.1, gStarOrCongr ih1.2 ih2.2⟩
  | .bAll x b φ, ρ, L, ⟨hx, hφ⟩ =>
      let m := F.lenTerm.evalLen ρ L
      let mb := b.evalLen ρ (updateEnv L Y m)
      have hb_eq : (b.substStrLen Y F.lenTerm).evalLen ρ L = mb :=
        evalLen_substStrLen_eq_len Y F.lenTerm ρ L b
      have hlenF : ∀ k, F.lenTerm.evalLen (updateEnv ρ x k) L = m := fun k => by
        dsimp only [SigmaB0StrDef.maxVar] at hx
        exact numTerm_evalLen_congr_num' _ _ L F.lenTerm fun u hu => by
          simp [updateEnv, show u ≠ x by omega]
      have hB_eq : ∀ k, strDefBitQ F (updateEnv ρ x k) L = strDefBitQ F ρ L := fun k =>
        strDefBitQ_updateNum_unused F x k ρ L (by omega)
      have hlhs : translateS0 ρ L ((SigmaB0Form.bAll x b φ).substStrRaw Y F) =
          qConj ((List.range mb).map fun k => translateS0 (updateEnv ρ x k) L (φ.substStrRaw Y F)) := by
        dsimp only [SigmaB0Form.substStrRaw, translateS0]; rw [hb_eq]
      have hrhs : substFVar (substBlockMap Y m (strDefBitQ F ρ L))
            (translateS0 ρ (updateEnv L Y m) (.bAll x b φ)) =
          qConj ((List.range mb).map fun k =>
            substFVar (substBlockMap Y m (strDefBitQ F ρ L))
              (translateS0 (updateEnv ρ x k) (updateEnv L Y m) φ)) := by
        dsimp only [translateS0]; rw [substFVar_qConj, List.map_map]; rfl
      ⟨gStarCastL (congrArg (· :: []) hlhs.symm)
        (gStarCastR (congrArg (· :: []) hrhs.symm)
          (gStarQConjCongr (List.range mb) _ _ fun k _ =>
            gStarCastR (by rw [hlenF k, hB_eq k])
              (gStarSubstStrS0Raw Y F φ (updateEnv ρ x k) L hφ).1)),
       gStarCastL (congrArg (· :: []) hrhs.symm)
        (gStarCastR (congrArg (· :: []) hlhs.symm)
          (gStarQConjCongr (List.range mb) _ _ fun k _ =>
            gStarCastL (by rw [hlenF k, hB_eq k])
              (gStarSubstStrS0Raw Y F φ (updateEnv ρ x k) L hφ).2))⟩
  | .bEx x b φ, ρ, L, ⟨hx, hφ⟩ =>
      let m := F.lenTerm.evalLen ρ L
      let mb := b.evalLen ρ (updateEnv L Y m)
      have hb_eq : (b.substStrLen Y F.lenTerm).evalLen ρ L = mb :=
        evalLen_substStrLen_eq_len Y F.lenTerm ρ L b
      have hlenF : ∀ k, F.lenTerm.evalLen (updateEnv ρ x k) L = m := fun k => by
        dsimp only [SigmaB0StrDef.maxVar] at hx
        exact numTerm_evalLen_congr_num' _ _ L F.lenTerm fun u hu => by
          simp [updateEnv, show u ≠ x by omega]
      have hB_eq : ∀ k, strDefBitQ F (updateEnv ρ x k) L = strDefBitQ F ρ L := fun k =>
        strDefBitQ_updateNum_unused F x k ρ L (by omega)
      have hlhs : translateS0 ρ L ((SigmaB0Form.bEx x b φ).substStrRaw Y F) =
          qDisj ((List.range mb).map fun k => translateS0 (updateEnv ρ x k) L (φ.substStrRaw Y F)) := by
        dsimp only [SigmaB0Form.substStrRaw, translateS0]; rw [hb_eq]
      have hrhs : substFVar (substBlockMap Y m (strDefBitQ F ρ L))
            (translateS0 ρ (updateEnv L Y m) (.bEx x b φ)) =
          qDisj ((List.range mb).map fun k =>
            substFVar (substBlockMap Y m (strDefBitQ F ρ L))
              (translateS0 (updateEnv ρ x k) (updateEnv L Y m) φ)) := by
        dsimp only [translateS0]; rw [substFVar_qDisj, List.map_map]; rfl
      ⟨gStarCastL (congrArg (· :: []) hlhs.symm)
        (gStarCastR (congrArg (· :: []) hrhs.symm)
          (gStarQDisjCongr (List.range mb) _ _ fun k _ =>
            gStarCastR (by rw [hlenF k, hB_eq k])
              (gStarSubstStrS0Raw Y F φ (updateEnv ρ x k) L hφ).1)),
       gStarCastL (congrArg (· :: []) hrhs.symm)
        (gStarCastR (congrArg (· :: []) hlhs.symm)
          (gStarQDisjCongr (List.range mb) _ _ fun k _ =>
            gStarCastL (by rw [hlenF k, hB_eq k])
              (gStarSubstStrS0Raw Y F φ (updateEnv ρ x k) L hφ).2))⟩

/-- Maximum propositional size among the bit formulas of `F` up to `F.lenTerm.evalLen ρ L`. -/
def maxStrDefBitSize (F : SigmaB0StrDef) (ρ L : Nat → Nat) : Nat :=
  (List.range (F.lenTerm.evalLen ρ L)).foldr
    (fun j acc => max (qSize (strDefBitQ F ρ L j)) acc) 1

/-- Every image of `substBlockMap Y _ (strDefBitQ F ρ L)` has `qSize ≤ maxStrDefBitSize F ρ L`. -/
theorem qSize_substBlockMap_strDef_le (Y : Nat) (F : SigmaB0StrDef) (ρ L : Nat → Nat)
    (u : Nat) :
    qSize (substBlockMap Y (F.lenTerm.evalLen ρ L) (strDefBitQ F ρ L) u) ≤
      maxStrDefBitSize F ρ L := by
  have hge1 : 1 ≤ maxStrDefBitSize F ρ L := by
    dsimp only [maxStrDefBitSize]
    generalize List.range (F.lenTerm.evalLen ρ L) = js
    induction js with
    | nil => exact Nat.le_refl 1
    | cons _ _ ih => simp only [List.foldr_cons]; exact Nat.le_trans ih (Nat.le_max_right _ _)
  by_cases hex : ∃ j, j < F.lenTerm.evalLen ρ L ∧ u = strBitVar Y j
  · rcases hex with ⟨j, hj, rfl⟩
    rw [substBlockMap_same Y _ _ j hj]
    have hmem : j ∈ List.range (F.lenTerm.evalLen ρ L) := List.mem_range.mpr hj
    dsimp only [maxStrDefBitSize]
    generalize List.range (F.lenTerm.evalLen ρ L) = js at hmem
    induction js with
    | nil => cases hmem
    | cons a rest ih =>
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hmem with rfl | hr
        · exact Nat.le_max_left _ _
        · exact Nat.le_trans (ih hr) (Nat.le_max_right _ _)
  · rw [substBlockMap_other Y _ _ u (fun j hj h => hex ⟨j, hj, h⟩)]
    simpa [qSize] using hge1

/-- `maxStrDefBitSize F` satisfies `PolyDom`. -/
theorem polyDom_maxStrDefBitSize (F : SigmaB0StrDef) :
    PolyDom (maxStrDefBitSize F) := by
  obtain ⟨C, E, hC, hb⟩ := polyDom_updateNum_bound F.bitVar F.lenTerm (polyDom_qSizeS0 F.bitForm)
  refine ⟨C + 1, E, by omega, fun ρ L B hB hρ hL => ?_⟩
  have hp : 1 ≤ B ^ E := Nat.pow_pos (by omega)
  have h1 : 1 ≤ (C + 1) * B ^ E := by rw [Nat.add_mul, Nat.one_mul]; omega
  dsimp only [maxStrDefBitSize]
  have hgen : ∀ js : List Nat, (∀ j ∈ js, j ≤ F.lenTerm.evalLen ρ L) →
      js.foldr (fun j acc => max (qSize (strDefBitQ F ρ L j)) acc) 1 ≤ (C + 1) * B ^ E := by
    intro js; induction js with
    | nil => intro _; exact h1
    | cons j rest ih =>
        intro hm
        simp only [List.foldr_cons, Nat.max_le]
        refine ⟨Nat.le_trans (hb ρ L B hB hρ hL j (hm j List.mem_cons_self))
          (Nat.mul_le_mul_right _ (by omega)),
          ih fun i hi => hm i (List.mem_cons_of_mem _ hi)⟩
  exact hgen _ fun j hj => Nat.le_of_lt (List.mem_range.mp hj)

private theorem polyDom_qSize_substStrSO (Y : Nat) (F : SigmaB0StrDef) (φ : SOFormula) :
    PolyDom (fun ρ L =>
      qSize (substFVar (substBlockMap Y (F.lenTerm.evalLen ρ L) (strDefBitQ F ρ L))
        (translateSOForm ρ (updateEnv L Y (F.lenTerm.evalLen ρ L)) φ))) :=
  polyDom_mono
    (polyDom_mul (polyDom_updateLen Y F.lenTerm (polyDom_qSizeSO φ))
      (polyDom_add (polyDom_maxStrDefBitSize F) (polyDom_const 1)))
    fun ρ L => qSize_substFVar_le (maxStrDefBitSize F ρ L) _ _ fun u _ =>
      qSize_substBlockMap_strDef_le Y F ρ L u

private theorem polyDom_rangeCongr_aux (x : Nat) (b' : NumTerm)
    {stepSz listSzA listSzB outSz : (Nat → Nat) → (Nat → Nat) → Nat}
    (hpStep : PolyDom stepSz) (hpA : PolyDom listSzA) (hpB : PolyDom listSzB)
    (hBound : ∀ (ρ L : Nat → Nat) (M : Nat),
      (∀ k < b'.evalLen ρ L, stepSz (updateEnv ρ x k) L ≤ M) →
      outSz ρ L ≤ (b'.evalLen ρ L + 1) * (M + 18 * (listSzA ρ L + listSzB ρ L) + 40)) :
    PolyDom outSz := by
  obtain ⟨CS, ES, _, hbS⟩ := polyDom_updateNum_bound x b' hpStep
  obtain ⟨CA, EA, _, hCA⟩ := hpA
  obtain ⟨CB, EB, _, hCB⟩ := hpB
  obtain ⟨Cm, Em, _, hCm⟩ := polyDom_add (polyDom_evalLen b') (polyDom_const 1)
  let E := max ES (max EA EB)
  refine ⟨Cm * (CS + 18 * (CA + CB) + 40), Em + E, by nlinarith, fun ρ L B hB hρ hL => ?_⟩
  have h1 := hBound ρ L (CS * B ^ ES) fun k hk => hbS ρ L B hB hρ hL k (Nat.le_of_lt hk)
  have eS : B ^ ES ≤ B ^ E := Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
  have eA : B ^ EA ≤ B ^ E := Nat.pow_le_pow_right (by omega)
    (Nat.le_trans (Nat.le_max_left EA EB) (Nat.le_max_right _ _))
  have eB : B ^ EB ≤ B ^ E := Nat.pow_le_pow_right (by omega)
    (Nat.le_trans (Nat.le_max_right EA EB) (Nat.le_max_right _ _))
  have hpE : 1 ≤ B ^ E := Nat.pow_pos (by omega)
  have sA := Nat.le_trans (hCA ρ L B hB hρ hL) (Nat.mul_le_mul_left CA eA)
  have sB := Nat.le_trans (hCB ρ L B hB hρ hL) (Nat.mul_le_mul_left CB eB)
  have sS := Nat.mul_le_mul_left CS eS
  have sm := hCm ρ L B hB hρ hL
  dsimp only at sm
  have hinner : CS * B ^ ES + 18 * (listSzA ρ L + listSzB ρ L) + 40 ≤
      (CS + 18 * (CA + CB) + 40) * B ^ E := by nlinarith
  have hprod := Nat.mul_le_mul sm hinner
  have hpow : (Cm * B ^ Em) * ((CS + 18 * (CA + CB) + 40) * B ^ E) =
      (Cm * (CS + 18 * (CA + CB) + 40)) * B ^ (Em + E) := by rw [Nat.pow_add]; ring
  rw [hpow] at hprod; omega

private theorem polyDom_qSize_substStrS0 (Y : Nat) (F : SigmaB0StrDef) (φ : SigmaB0Form) :
    PolyDom (fun ρ L =>
      qSize (substFVar (substBlockMap Y (F.lenTerm.evalLen ρ L) (strDefBitQ F ρ L))
        (translateS0 ρ (updateEnv L Y (F.lenTerm.evalLen ρ L)) φ))) :=
  polyDom_qSize_substStrSO Y F (.s0 φ)

private theorem gStarSize_id_nil {r : Nat} (A : QForm) :
    gStarSize (gStarId (i := r) [] [] A) = 2 * qSize A + 1 := by
  dsimp only [gStarId, gStarSize, seqSize, qListSize]
  omega

private theorem gStarSize_castLR {r : Nat} {Γ₁ Γ₂ Δ₁ Δ₂ : List QForm}
    (hL : Γ₁ = Γ₂) (hR : Δ₁ = Δ₂) (d : GStarProof r Γ₁ Δ₁) :
    gStarSize (gStarCastL hL (gStarCastR hR d)) = gStarSize d := by
  subst hL; subst hR; rfl

private theorem gStarSubstStrS0Raw_poly_size (Y : Nat) (F : SigmaB0StrDef) :
    ∀ (φ : SigmaB0Form) (hbv : φ.boundVarsGe (F.maxVar + 1)),
      PolyDom (fun ρ L => gStarSize (gStarSubstStrS0Raw Y F φ ρ L hbv).1) ∧
      PolyDom (fun ρ L => gStarSize (gStarSubstStrS0Raw Y F φ ρ L hbv).2) := by
  intro φ
  induction φ with
  | eq t₁ t₂ =>
      intro hbv; refine ⟨polyDom_mono (polyDom_const 10) fun ρ L => ?_,
        polyDom_mono (polyDom_const 10) fun ρ L => ?_⟩
      · rw [show gStarSize (gStarSubstStrS0Raw Y F (.eq t₁ t₂) ρ L hbv).1 =
            gStarSize (gStarId (i := 0) [] [] _) from gStarSize_castR _ _]
        rw [gStarSize_id_nil]; dsimp only [SigmaB0Form.substStrRaw, translateS0]
        rw [qSize_qBool]; omega
      · rw [show gStarSize (gStarSubstStrS0Raw Y F (.eq t₁ t₂) ρ L hbv).2 =
            gStarSize (gStarId (i := 0) [] [] _) from gStarSize_castL _ _]
        rw [gStarSize_id_nil]; dsimp only [SigmaB0Form.substStrRaw, translateS0]
        rw [qSize_qBool]; omega
  | le t₁ t₂ =>
      intro hbv; refine ⟨polyDom_mono (polyDom_const 10) fun ρ L => ?_,
        polyDom_mono (polyDom_const 10) fun ρ L => ?_⟩
      · rw [show gStarSize (gStarSubstStrS0Raw Y F (.le t₁ t₂) ρ L hbv).1 =
            gStarSize (gStarId (i := 0) [] [] _) from gStarSize_castR _ _]
        rw [gStarSize_id_nil]; dsimp only [SigmaB0Form.substStrRaw, translateS0]
        rw [qSize_qBool]; omega
      · rw [show gStarSize (gStarSubstStrS0Raw Y F (.le t₁ t₂) ρ L hbv).2 =
            gStarSize (gStarId (i := 0) [] [] _) from gStarSize_castL _ _]
        rw [gStarSize_id_nil]; dsimp only [SigmaB0Form.substStrRaw, translateS0]
        rw [qSize_qBool]; omega
  | lt t₁ t₂ =>
      intro hbv; refine ⟨polyDom_mono (polyDom_const 10) fun ρ L => ?_,
        polyDom_mono (polyDom_const 10) fun ρ L => ?_⟩
      · rw [show gStarSize (gStarSubstStrS0Raw Y F (.lt t₁ t₂) ρ L hbv).1 =
            gStarSize (gStarId (i := 0) [] [] _) from gStarSize_castR _ _]
        rw [gStarSize_id_nil]; dsimp only [SigmaB0Form.substStrRaw, translateS0]
        rw [qSize_qBool]; omega
      · rw [show gStarSize (gStarSubstStrS0Raw Y F (.lt t₁ t₂) ρ L hbv).2 =
            gStarSize (gStarId (i := 0) [] [] _) from gStarSize_castL _ _]
        rw [gStarSize_id_nil]; dsimp only [SigmaB0Form.substStrRaw, translateS0]
        rw [qSize_qBool]; omega
  | const b =>
      intro hbv; refine ⟨polyDom_mono (polyDom_const 10) fun ρ L => ?_,
        polyDom_mono (polyDom_const 10) fun ρ L => ?_⟩
      · rw [show gStarSize (gStarSubstStrS0Raw Y F (.const b) ρ L hbv).1 =
            gStarSize (gStarId (i := 0) [] [] _) from gStarSize_castR _ _]
        rw [gStarSize_id_nil]; dsimp only [SigmaB0Form.substStrRaw, translateS0]
        rw [qSize_qBool]; omega
      · rw [show gStarSize (gStarSubstStrS0Raw Y F (.const b) ρ L hbv).2 =
            gStarSize (gStarId (i := 0) [] [] (qBool b)) from gStarSize_castL _ _]
        rw [gStarSize_id_nil, qSize_qBool]; omega
  | mem t Z =>
      intro hbv
      have hdom : PolyDom (fun ρ L =>
          8 * qSize (strDefBitQ F ρ L ((t.substStrLen Y F.lenTerm).evalLen ρ L)) + 30) :=
        polyDom_add
          (polyDom_mul (polyDom_const 8)
            (by
              obtain ⟨C, E, hC, hb⟩ := polyDom_updateNum_bound F.bitVar (t.substStrLen Y F.lenTerm)
                (polyDom_qSizeS0 F.bitForm)
              exact ⟨C, E, hC, fun ρ L B hB hρ hL => hb ρ L B hB hρ hL _ (Nat.le_refl _)⟩))
          (polyDom_const 30)
      refine ⟨polyDom_mono hdom fun ρ L => ?_, polyDom_mono hdom fun ρ L => ?_⟩
      · dsimp only [gStarSubstStrS0Raw]
        split_ifs with hZY hlt
        · rw [gStarSize_castLR]
          dsimp only [gStarId, gStarSize, seqSize, qListSize, qSize]; omega
        · rw [gStarSize_castLR]
          dsimp only [gStarSize, seqSize, qListSize, qSize]; omega
        · rw [gStarSize_castR, gStarSize_id_nil]
          dsimp only [SigmaB0Form.substStrRaw]; simp only [hZY, ↓reduceIte, translateS0]
          split <;> (dsimp only [qSize]; omega)
      · dsimp only [gStarSubstStrS0Raw]
        split_ifs with hZY hlt
        · rw [gStarSize_castLR]
          dsimp only [gStarId, gStarSize, seqSize, qListSize, qSize]; omega
        · rw [gStarSize_castLR]
          dsimp only [gStarSize, seqSize, qListSize, qSize]; omega
        · rw [gStarSize_castL, gStarSize_id_nil]
          dsimp only [SigmaB0Form.substStrRaw]; simp only [hZY, ↓reduceIte, translateS0]
          split <;> (dsimp only [qSize]; omega)
  | neg φ ih =>
      intro hbv
      dsimp only [SigmaB0Form.boundVarsGe] at hbv
      obtain ⟨p1, p2⟩ := ih hbv
      have hdom := polyDom_add (polyDom_add p1 p2)
        (polyDom_add (polyDom_mul (polyDom_const 3)
          (polyDom_add (polyDom_qSizeS0 (φ.substStrRaw Y F)) (polyDom_qSize_substStrS0 Y F φ)))
          (polyDom_const 12))
      refine ⟨polyDom_mono hdom fun ρ L => ?_, polyDom_mono hdom fun ρ L => ?_⟩
      · exact Nat.le_trans (gStarNegCongr_size (gStarSubstStrS0Raw Y F φ ρ L hbv).2) (by omega)
      · exact Nat.le_trans (gStarNegCongr_size (gStarSubstStrS0Raw Y F φ ρ L hbv).1) (by omega)
  | and φ ψ ih1 ih2 =>
      intro ⟨hb1, hb2⟩
      obtain ⟨p1L, p1R⟩ := ih1 hb1
      obtain ⟨p2L, p2R⟩ := ih2 hb2
      have hsz := polyDom_add
        (polyDom_add (polyDom_qSizeS0 (φ.substStrRaw Y F)) (polyDom_qSizeS0 (ψ.substStrRaw Y F)))
        (polyDom_add (polyDom_qSize_substStrS0 Y F φ) (polyDom_qSize_substStrS0 Y F ψ))
      have hdom := polyDom_add (polyDom_add (polyDom_add p1L p2L) (polyDom_add p1R p2R))
        (polyDom_add (polyDom_mul (polyDom_const 6) hsz) (polyDom_const 20))
      refine ⟨polyDom_mono hdom fun ρ L => ?_, polyDom_mono hdom fun ρ L => ?_⟩
      · exact Nat.le_trans (gStarAndCongr_size (gStarSubstStrS0Raw Y F φ ρ L hb1).1
          (gStarSubstStrS0Raw Y F ψ ρ L hb2).1) (by omega)
      · exact Nat.le_trans (gStarAndCongr_size (gStarSubstStrS0Raw Y F φ ρ L hb1).2
          (gStarSubstStrS0Raw Y F ψ ρ L hb2).2) (by omega)
  | or φ ψ ih1 ih2 =>
      intro ⟨hb1, hb2⟩
      obtain ⟨p1L, p1R⟩ := ih1 hb1
      obtain ⟨p2L, p2R⟩ := ih2 hb2
      have hsz := polyDom_add
        (polyDom_add (polyDom_qSizeS0 (φ.substStrRaw Y F)) (polyDom_qSizeS0 (ψ.substStrRaw Y F)))
        (polyDom_add (polyDom_qSize_substStrS0 Y F φ) (polyDom_qSize_substStrS0 Y F ψ))
      have hdom := polyDom_add (polyDom_add (polyDom_add p1L p2L) (polyDom_add p1R p2R))
        (polyDom_add (polyDom_mul (polyDom_const 6) hsz) (polyDom_const 20))
      refine ⟨polyDom_mono hdom fun ρ L => ?_, polyDom_mono hdom fun ρ L => ?_⟩
      · exact Nat.le_trans (gStarOrCongr_size (gStarSubstStrS0Raw Y F φ ρ L hb1).1
          (gStarSubstStrS0Raw Y F ψ ρ L hb2).1) (by omega)
      · exact Nat.le_trans (gStarOrCongr_size (gStarSubstStrS0Raw Y F φ ρ L hb1).2
          (gStarSubstStrS0Raw Y F ψ ρ L hb2).2) (by omega)
  | bAll x b φ ih =>
      intro ⟨hx, hbφ⟩
      obtain ⟨pL, pR⟩ := ih hbφ
      let b' := b.substStrLen Y F.lenTerm
      have hA := polyDom_qSizeS0 ((SigmaB0Form.bAll x b φ).substStrRaw Y F)
      have hB := polyDom_qSize_substStrS0 Y F (.bAll x b φ)
      refine ⟨polyDom_rangeCongr_aux x b' pL hA hB fun ρ L M hM => ?_,
              polyDom_rangeCongr_aux x b' pR hB hA fun ρ L M hM => ?_⟩
      · dsimp only [gStarSubstStrS0Raw]; rw [gStarSize_castLR]
        have hmb : b.evalLen ρ (updateEnv L Y (F.lenTerm.evalLen ρ L)) = b'.evalLen ρ L :=
          (evalLen_substStrLen_eq_len Y F.lenTerm ρ L b).symm
        refine Nat.le_trans (gStarQConjCongr_size _ _ _ M _ fun k hk => by
          rw [gStarSize_castR]; exact hM k (by rw [← hmb]; exact List.mem_range.mp hk)) ?_
        simp only [List.length_range, hmb]
        have s1 : qListSize ((List.range (b'.evalLen ρ L)).map
            fun k => translateS0 (updateEnv ρ x k) L (φ.substStrRaw Y F)) ≤
            qSize (translateS0 ρ L ((SigmaB0Form.bAll x b φ).substStrRaw Y F)) := by
          dsimp only [b', SigmaB0Form.substStrRaw, translateS0]; rw [qSize_qConj]; omega
        have s2 : qListSize ((List.range (b'.evalLen ρ L)).map fun k =>
            substFVar (substBlockMap Y (F.lenTerm.evalLen ρ L) (strDefBitQ F ρ L))
              (translateS0 (updateEnv ρ x k) (updateEnv L Y (F.lenTerm.evalLen ρ L)) φ)) ≤
            qSize (substFVar (substBlockMap Y (F.lenTerm.evalLen ρ L) (strDefBitQ F ρ L))
              (translateS0 ρ (updateEnv L Y (F.lenTerm.evalLen ρ L)) (.bAll x b φ))) := by
          dsimp only [translateS0]; rw [substFVar_qConj, List.map_map, qSize_qConj, hmb]
          dsimp only [Function.comp_def]; omega
        exact Nat.mul_le_mul_left _ (by omega)
      · dsimp only [gStarSubstStrS0Raw]; rw [gStarSize_castLR]
        have hmb : b.evalLen ρ (updateEnv L Y (F.lenTerm.evalLen ρ L)) = b'.evalLen ρ L :=
          (evalLen_substStrLen_eq_len Y F.lenTerm ρ L b).symm
        refine Nat.le_trans (gStarQConjCongr_size _ _ _ M _ fun k hk => by
          rw [gStarSize_castL]; exact hM k (by rw [← hmb]; exact List.mem_range.mp hk)) ?_
        simp only [List.length_range, hmb]
        have s1 : qListSize ((List.range (b'.evalLen ρ L)).map
            fun k => translateS0 (updateEnv ρ x k) L (φ.substStrRaw Y F)) ≤
            qSize (translateS0 ρ L ((SigmaB0Form.bAll x b φ).substStrRaw Y F)) := by
          dsimp only [b', SigmaB0Form.substStrRaw, translateS0]; rw [qSize_qConj]; omega
        have s2 : qListSize ((List.range (b'.evalLen ρ L)).map fun k =>
            substFVar (substBlockMap Y (F.lenTerm.evalLen ρ L) (strDefBitQ F ρ L))
              (translateS0 (updateEnv ρ x k) (updateEnv L Y (F.lenTerm.evalLen ρ L)) φ)) ≤
            qSize (substFVar (substBlockMap Y (F.lenTerm.evalLen ρ L) (strDefBitQ F ρ L))
              (translateS0 ρ (updateEnv L Y (F.lenTerm.evalLen ρ L)) (.bAll x b φ))) := by
          dsimp only [translateS0]; rw [substFVar_qConj, List.map_map, qSize_qConj, hmb]
          dsimp only [Function.comp_def]; omega
        exact Nat.mul_le_mul_left _ (by omega)
  | bEx x b φ ih =>
      intro ⟨hx, hbφ⟩
      obtain ⟨pL, pR⟩ := ih hbφ
      let b' := b.substStrLen Y F.lenTerm
      have hA := polyDom_qSizeS0 ((SigmaB0Form.bEx x b φ).substStrRaw Y F)
      have hB := polyDom_qSize_substStrS0 Y F (.bEx x b φ)
      refine ⟨polyDom_rangeCongr_aux x b' pL hA hB fun ρ L M hM => ?_,
              polyDom_rangeCongr_aux x b' pR hB hA fun ρ L M hM => ?_⟩
      · dsimp only [gStarSubstStrS0Raw]; rw [gStarSize_castLR]
        have hmb : b.evalLen ρ (updateEnv L Y (F.lenTerm.evalLen ρ L)) = b'.evalLen ρ L :=
          (evalLen_substStrLen_eq_len Y F.lenTerm ρ L b).symm
        refine Nat.le_trans (gStarQDisjCongr_size _ _ _ M _ fun k hk => by
          rw [gStarSize_castR]; exact hM k (by rw [← hmb]; exact List.mem_range.mp hk)) ?_
        simp only [List.length_range, hmb]
        have s1 : qListSize ((List.range (b'.evalLen ρ L)).map
            fun k => translateS0 (updateEnv ρ x k) L (φ.substStrRaw Y F)) ≤
            qSize (translateS0 ρ L ((SigmaB0Form.bEx x b φ).substStrRaw Y F)) := by
          dsimp only [b', SigmaB0Form.substStrRaw, translateS0]; rw [qSize_qDisj]; omega
        have s2 : qListSize ((List.range (b'.evalLen ρ L)).map fun k =>
            substFVar (substBlockMap Y (F.lenTerm.evalLen ρ L) (strDefBitQ F ρ L))
              (translateS0 (updateEnv ρ x k) (updateEnv L Y (F.lenTerm.evalLen ρ L)) φ)) ≤
            qSize (substFVar (substBlockMap Y (F.lenTerm.evalLen ρ L) (strDefBitQ F ρ L))
              (translateS0 ρ (updateEnv L Y (F.lenTerm.evalLen ρ L)) (.bEx x b φ))) := by
          dsimp only [translateS0]; rw [substFVar_qDisj, List.map_map, qSize_qDisj, hmb]
          dsimp only [Function.comp_def]; omega
        exact Nat.mul_le_mul_left _ (by omega)
      · dsimp only [gStarSubstStrS0Raw]; rw [gStarSize_castLR]
        have hmb : b.evalLen ρ (updateEnv L Y (F.lenTerm.evalLen ρ L)) = b'.evalLen ρ L :=
          (evalLen_substStrLen_eq_len Y F.lenTerm ρ L b).symm
        refine Nat.le_trans (gStarQDisjCongr_size _ _ _ M _ fun k hk => by
          rw [gStarSize_castL]; exact hM k (by rw [← hmb]; exact List.mem_range.mp hk)) ?_
        simp only [List.length_range, hmb]
        have s1 : qListSize ((List.range (b'.evalLen ρ L)).map
            fun k => translateS0 (updateEnv ρ x k) L (φ.substStrRaw Y F)) ≤
            qSize (translateS0 ρ L ((SigmaB0Form.bEx x b φ).substStrRaw Y F)) := by
          dsimp only [b', SigmaB0Form.substStrRaw, translateS0]; rw [qSize_qDisj]; omega
        have s2 : qListSize ((List.range (b'.evalLen ρ L)).map fun k =>
            substFVar (substBlockMap Y (F.lenTerm.evalLen ρ L) (strDefBitQ F ρ L))
              (translateS0 (updateEnv ρ x k) (updateEnv L Y (F.lenTerm.evalLen ρ L)) φ)) ≤
            qSize (substFVar (substBlockMap Y (F.lenTerm.evalLen ρ L) (strDefBitQ F ρ L))
              (translateS0 ρ (updateEnv L Y (F.lenTerm.evalLen ρ L)) (.bEx x b φ))) := by
          dsimp only [translateS0]; rw [substFVar_qDisj, List.map_map, qSize_qDisj, hmb]
          dsimp only [Function.comp_def]; omega
        exact Nat.mul_le_mul_left _ (by omega)

private theorem numTermMapStr_id : ∀ t : NumTerm, numTermMapStr id t = t
  | .var _ | .zero | .one | .len _ => rfl
  | .add a b => congrArg₂ NumTerm.add (numTermMapStr_id a) (numTermMapStr_id b)
  | .mul a b => congrArg₂ NumTerm.mul (numTermMapStr_id a) (numTermMapStr_id b)

private theorem sigmaB0MapStr_id : ∀ φ : SigmaB0Form, sigmaB0MapStr id φ = φ
  | .eq a b => congrArg₂ SigmaB0Form.eq (numTermMapStr_id a) (numTermMapStr_id b)
  | .le a b => congrArg₂ SigmaB0Form.le (numTermMapStr_id a) (numTermMapStr_id b)
  | .lt a b => congrArg₂ SigmaB0Form.lt (numTermMapStr_id a) (numTermMapStr_id b)
  | .mem a X => congrArg (SigmaB0Form.mem · X) (numTermMapStr_id a)
  | .const _ => rfl
  | .neg φ => congrArg SigmaB0Form.neg (sigmaB0MapStr_id φ)
  | .and φ ψ => congrArg₂ SigmaB0Form.and (sigmaB0MapStr_id φ) (sigmaB0MapStr_id ψ)
  | .or φ ψ => congrArg₂ SigmaB0Form.or (sigmaB0MapStr_id φ) (sigmaB0MapStr_id ψ)
  | .bAll x b φ => congrArg₂ (SigmaB0Form.bAll x) (numTermMapStr_id b) (sigmaB0MapStr_id φ)
  | .bEx x b φ => congrArg₂ (SigmaB0Form.bEx x) (numTermMapStr_id b) (sigmaB0MapStr_id φ)

private def gStarSubstStrS0 (Y : Nat) (F : SigmaB0StrDef) (φ : SigmaB0Form) (ρ L : Nat → Nat) :
    GStarProof 0 [translateS0 ρ L (φ.substStr Y F)]
      [substFVar (substBlockMap Y (F.lenTerm.evalLen ρ L) (strDefBitQ F ρ L))
        (translateS0 ρ (updateEnv L Y (F.lenTerm.evalLen ρ L)) φ)] ×
    GStarProof 0
      [substFVar (substBlockMap Y (F.lenTerm.evalLen ρ L) (strDefBitQ F ρ L))
        (translateS0 ρ (updateEnv L Y (F.lenTerm.evalLen ρ L)) φ)]
      [translateS0 ρ L (φ.substStr Y F)] :=
  let next := max φ.maxVar F.maxVar + 1
  have hbv : (φ.freshen id next).1.boundVarsGe (F.maxVar + 1) :=
    boundVarsGe_mono (by dsimp only [next]; omega) _ (φ.freshen_boundVarsGe id next)
  have hf : translateS0 ρ (updateEnv L Y (F.lenTerm.evalLen ρ L)) (φ.freshen id next).1 =
      translateS0 ρ (updateEnv L Y (F.lenTerm.evalLen ρ L)) φ := by
    have h0 := translateSOForm_freshen_id (.s0 φ) next (φ.maxVar + sigmaB0MaxStrVar φ + 1)
      ρ (updateEnv L Y (F.lenTerm.evalLen ρ L))
      (by dsimp only [SOFormula.maxNumVar, next]; omega)
      (by dsimp only [SOFormula.maxStrVar]; omega)
    dsimp only [SOFormula.freshen, translateSOForm] at h0
    rwa [sigmaB0MapStr_id] at h0
  let raw := gStarSubstStrS0Raw Y F (φ.freshen id next).1 ρ L hbv
  ⟨gStarCastR (by rw [hf]) raw.1, gStarCastL (by rw [hf]) raw.2⟩

private theorem gStarSubstStrS0_poly_size (Y : Nat) (F : SigmaB0StrDef) (φ : SigmaB0Form) :
    PolyDom (fun ρ L => gStarSize (gStarSubstStrS0 Y F φ ρ L).1) ∧
    PolyDom (fun ρ L => gStarSize (gStarSubstStrS0 Y F φ ρ L).2) := by
  dsimp only [gStarSubstStrS0]
  obtain ⟨p1, p2⟩ := gStarSubstStrS0Raw_poly_size Y F _ _
  exact ⟨polyDom_mono p1 fun _ _ => (gStarSize_castR _ _).le,
    polyDom_mono p2 fun _ _ => (gStarSize_castL _ _).le⟩

private def gStarSubstStrSORaw (Y : Nat) (F : SigmaB0StrDef) :
    (φ : SOFormula) → (ρ L : Nat → Nat) →
    φ.boundsGe (F.maxVar + 1) (max Y (strDefMaxStrVar F) + 1) →
    GStarProof 0 [translateSOForm ρ L (φ.substStrRaw Y F)]
      [substFVar (substBlockMap Y (F.lenTerm.evalLen ρ L) (strDefBitQ F ρ L))
        (translateSOForm ρ (updateEnv L Y (F.lenTerm.evalLen ρ L)) φ)] ×
    GStarProof 0
      [substFVar (substBlockMap Y (F.lenTerm.evalLen ρ L) (strDefBitQ F ρ L))
        (translateSOForm ρ (updateEnv L Y (F.lenTerm.evalLen ρ L)) φ)]
      [translateSOForm ρ L (φ.substStrRaw Y F)]
  | .s0 φ₀, ρ, L, _ => gStarSubstStrS0 Y F φ₀ ρ L
  | .neg φ, ρ, L, h =>
      let ih := gStarSubstStrSORaw Y F φ ρ L h
      ⟨gStarNegCongr ih.2, gStarNegCongr ih.1⟩
  | .and φ ψ, ρ, L, ⟨h1, h2⟩ =>
      let ih1 := gStarSubstStrSORaw Y F φ ρ L h1
      let ih2 := gStarSubstStrSORaw Y F ψ ρ L h2
      ⟨gStarAndCongr ih1.1 ih2.1, gStarAndCongr ih1.2 ih2.2⟩
  | .or φ ψ, ρ, L, ⟨h1, h2⟩ =>
      let ih1 := gStarSubstStrSORaw Y F φ ρ L h1
      let ih2 := gStarSubstStrSORaw Y F ψ ρ L h2
      ⟨gStarOrCongr ih1.1 ih2.1, gStarOrCongr ih1.2 ih2.2⟩
  | .imp φ ψ, ρ, L, ⟨h1, h2⟩ =>
      let ih1 := gStarSubstStrSORaw Y F φ ρ L h1
      let ih2 := gStarSubstStrSORaw Y F ψ ρ L h2
      ⟨gStarImpCongr ih1.2 ih2.1, gStarImpCongr ih1.1 ih2.2⟩
  | .bAll x b φ, ρ, L, ⟨hx, hφ⟩ =>
      let m := F.lenTerm.evalLen ρ L
      let mb := b.evalLen ρ (updateEnv L Y m)
      have hb_eq : (b.substStrLen Y F.lenTerm).evalLen ρ L = mb :=
        evalLen_substStrLen_eq_len Y F.lenTerm ρ L b
      have hlenF : ∀ k, F.lenTerm.evalLen (updateEnv ρ x k) L = m := fun k => by
        dsimp only [SigmaB0StrDef.maxVar] at hx
        exact numTerm_evalLen_congr_num' _ _ L F.lenTerm fun u hu => by
          simp [updateEnv, show u ≠ x by omega]
      have hB_eq : ∀ k, strDefBitQ F (updateEnv ρ x k) L = strDefBitQ F ρ L := fun k =>
        strDefBitQ_updateNum_unused F x k ρ L (by omega)
      have hlhs : translateSOForm ρ L ((SOFormula.bAll x b φ).substStrRaw Y F) =
          qConj ((List.range mb).map fun k => translateSOForm (updateEnv ρ x k) L (φ.substStrRaw Y F)) := by
        dsimp only [SOFormula.substStrRaw, translateSOForm]; rw [hb_eq]
      have hrhs : substFVar (substBlockMap Y m (strDefBitQ F ρ L))
            (translateSOForm ρ (updateEnv L Y m) (.bAll x b φ)) =
          qConj ((List.range mb).map fun k =>
            substFVar (substBlockMap Y m (strDefBitQ F ρ L))
              (translateSOForm (updateEnv ρ x k) (updateEnv L Y m) φ)) := by
        dsimp only [translateSOForm]; rw [substFVar_qConj, List.map_map]; rfl
      ⟨gStarCastL (congrArg (· :: []) hlhs.symm)
        (gStarCastR (congrArg (· :: []) hrhs.symm)
          (gStarQConjCongr (List.range mb) _ _ fun k _ =>
            gStarCastR (by rw [hlenF k, hB_eq k])
              (gStarSubstStrSORaw Y F φ (updateEnv ρ x k) L hφ).1)),
       gStarCastL (congrArg (· :: []) hrhs.symm)
        (gStarCastR (congrArg (· :: []) hlhs.symm)
          (gStarQConjCongr (List.range mb) _ _ fun k _ =>
            gStarCastL (by rw [hlenF k, hB_eq k])
              (gStarSubstStrSORaw Y F φ (updateEnv ρ x k) L hφ).2))⟩
  | .bEx x b φ, ρ, L, ⟨hx, hφ⟩ =>
      let m := F.lenTerm.evalLen ρ L
      let mb := b.evalLen ρ (updateEnv L Y m)
      have hb_eq : (b.substStrLen Y F.lenTerm).evalLen ρ L = mb :=
        evalLen_substStrLen_eq_len Y F.lenTerm ρ L b
      have hlenF : ∀ k, F.lenTerm.evalLen (updateEnv ρ x k) L = m := fun k => by
        dsimp only [SigmaB0StrDef.maxVar] at hx
        exact numTerm_evalLen_congr_num' _ _ L F.lenTerm fun u hu => by
          simp [updateEnv, show u ≠ x by omega]
      have hB_eq : ∀ k, strDefBitQ F (updateEnv ρ x k) L = strDefBitQ F ρ L := fun k =>
        strDefBitQ_updateNum_unused F x k ρ L (by omega)
      have hlhs : translateSOForm ρ L ((SOFormula.bEx x b φ).substStrRaw Y F) =
          qDisj ((List.range mb).map fun k => translateSOForm (updateEnv ρ x k) L (φ.substStrRaw Y F)) := by
        dsimp only [SOFormula.substStrRaw, translateSOForm]; rw [hb_eq]
      have hrhs : substFVar (substBlockMap Y m (strDefBitQ F ρ L))
            (translateSOForm ρ (updateEnv L Y m) (.bEx x b φ)) =
          qDisj ((List.range mb).map fun k =>
            substFVar (substBlockMap Y m (strDefBitQ F ρ L))
              (translateSOForm (updateEnv ρ x k) (updateEnv L Y m) φ)) := by
        dsimp only [translateSOForm]; rw [substFVar_qDisj, List.map_map]; rfl
      ⟨gStarCastL (congrArg (· :: []) hlhs.symm)
        (gStarCastR (congrArg (· :: []) hrhs.symm)
          (gStarQDisjCongr (List.range mb) _ _ fun k _ =>
            gStarCastR (by rw [hlenF k, hB_eq k])
              (gStarSubstStrSORaw Y F φ (updateEnv ρ x k) L hφ).1)),
       gStarCastL (congrArg (· :: []) hrhs.symm)
        (gStarCastR (congrArg (· :: []) hlhs.symm)
          (gStarQDisjCongr (List.range mb) _ _ fun k _ =>
            gStarCastL (by rw [hlenF k, hB_eq k])
              (gStarSubstStrSORaw Y F φ (updateEnv ρ x k) L hφ).2))⟩
  | .exStr W t φ, ρ, L, ⟨hW, hφ⟩ =>
      let m := F.lenTerm.evalLen ρ L
      let m₀ := t.evalLen ρ (updateEnv L Y m)
      have hWY : W ≠ Y := by omega
      have hWF : strDefMaxStrVar F < W := by omega
      have ht_eq : (t.substStrLen Y F.lenTerm).evalLen ρ L = m₀ :=
        evalLen_substStrLen_eq_len Y F.lenTerm ρ L t
      have hlenF : F.lenTerm.evalLen ρ (updateEnv L W m₀) = m :=
        numTerm_evalLen_updateLen_unused W m₀ ρ L F.lenTerm
          (numTerm_hasStrVar_false_of_gt' F.lenTerm W
            (by dsimp only [strDefMaxStrVar] at hWF; omega))
      have hB_eq : strDefBitQ F ρ (updateEnv L W m₀) = strDefBitQ F ρ L :=
        strDefBitQ_updateLen_unused F W m₀ ρ L hWF
      have hLcomm : updateEnv (updateEnv L W m₀) Y m = updateEnv (updateEnv L Y m) W m₀ :=
        SecondOrderPSpaceExpArith.updateEnv_comm L m₀ m hWY
      have hlhs : translateSOForm ρ L ((SOFormula.exStr W t φ).substStrRaw Y F) =
          exBlockQ W m₀ (translateSOForm ρ (updateEnv L W m₀) (φ.substStrRaw Y F)) := by
        dsimp only [SOFormula.substStrRaw]; simp only [hWY, ↓reduceIte, translateSOForm, ht_eq]
      have hrhs : substFVar (substBlockMap Y m (strDefBitQ F ρ L))
            (translateSOForm ρ (updateEnv L Y m) (.exStr W t φ)) =
          exBlockQ W m₀ (substFVar (substBlockMap Y m (strDefBitQ F ρ L))
            (translateSOForm ρ (updateEnv (updateEnv L W m₀) Y m) φ)) := by
        dsimp only [translateSOForm]
        rw [substFVar_exBlockQ W m₀ (substBlockMap Y m (strDefBitQ F ρ L)) _
          (fun u hu _ k _ => by
            by_cases hex : ∃ j, j < m ∧ u = strBitVar Y j
            · rcases hex with ⟨j, hj, rfl⟩
              rw [substBlockMap_same Y m _ j hj]
              exact usesVarQ_translateS0_false W k F.bitForm _ L
                (sigmaB0_hasStrVar_false_of_gt' F.bitForm W
                  (by dsimp only [strDefMaxStrVar] at hWF; omega))
            · rw [substBlockMap_other Y m _ u (fun j hj h => hex ⟨j, hj, h⟩)]
              simp only [usesVarQ, decide_eq_false_iff_not]
              intro heq; exact hu k ‹_› heq)]
        congr 1; rw [hLcomm]
        apply substFVar_congr; intro q _
        by_cases hex : ∃ j, j < m₀ ∧ q = strBitVar W j
        · rcases hex with ⟨j, hj, rfl⟩
          have hex' : ∃ j', j' < m₀ ∧ strBitVar W j = strBitVar W j' := ⟨j, hj, rfl⟩
          simp only [hex', ↓reduceIte]
          exact (substBlockMap_other Y m _ (strBitVar W j)
            fun _ _ heq => hWY (strBitVar_inj heq).1).symm
        · simp only [hex, ↓reduceIte]
      have hlc1 : lcQ 0 (translateSOForm ρ (updateEnv L W m₀) (φ.substStrRaw Y F)) = true :=
        lcQ_translateSOForm _ _ _
      have hlc2 : lcQ 0 (substFVar (substBlockMap Y m (strDefBitQ F ρ L))
          (translateSOForm ρ (updateEnv (updateEnv L W m₀) Y m) φ)) = true :=
        lcQ_substFVar_zero _ (lcQ_substBlockMap Y m _ fun j _ =>
          lcQ_translateSOForm (.s0 F.bitForm) _ L) 0 _ (lcQ_translateSOForm _ _ _)
      let ih := gStarSubstStrSORaw Y F φ ρ (updateEnv L W m₀) hφ
      let d1 : GStarProof 0 [translateSOForm ρ (updateEnv L W m₀) (φ.substStrRaw Y F)]
          [substFVar (substBlockMap Y m (strDefBitQ F ρ L))
            (translateSOForm ρ (updateEnv (updateEnv L W m₀) Y m) φ)] :=
        gStarCastR (by rw [hlenF, hB_eq]) ih.1
      let d2 : GStarProof 0
          [substFVar (substBlockMap Y m (strDefBitQ F ρ L))
            (translateSOForm ρ (updateEnv (updateEnv L W m₀) Y m) φ)]
          [translateSOForm ρ (updateEnv L W m₀) (φ.substStrRaw Y F)] :=
        gStarCastL (by rw [hlenF, hB_eq]) ih.2
      ⟨gStarCastL (congrArg (· :: []) hlhs.symm)
        (gStarCastR (congrArg (· :: []) hrhs.symm) (gStarExBlockCongr W m₀ hlc1 hlc2 d1)),
       gStarCastL (congrArg (· :: []) hrhs.symm)
        (gStarCastR (congrArg (· :: []) hlhs.symm) (gStarExBlockCongr W m₀ hlc2 hlc1 d2))⟩
  | .allStr W t φ, ρ, L, ⟨hW, hφ⟩ =>
      let m := F.lenTerm.evalLen ρ L
      let m₀ := t.evalLen ρ (updateEnv L Y m)
      have hWY : W ≠ Y := by omega
      have hWF : strDefMaxStrVar F < W := by omega
      have ht_eq : (t.substStrLen Y F.lenTerm).evalLen ρ L = m₀ :=
        evalLen_substStrLen_eq_len Y F.lenTerm ρ L t
      have hlenF : F.lenTerm.evalLen ρ (updateEnv L W m₀) = m :=
        numTerm_evalLen_updateLen_unused W m₀ ρ L F.lenTerm
          (numTerm_hasStrVar_false_of_gt' F.lenTerm W
            (by dsimp only [strDefMaxStrVar] at hWF; omega))
      have hB_eq : strDefBitQ F ρ (updateEnv L W m₀) = strDefBitQ F ρ L :=
        strDefBitQ_updateLen_unused F W m₀ ρ L hWF
      have hLcomm : updateEnv (updateEnv L W m₀) Y m = updateEnv (updateEnv L Y m) W m₀ :=
        SecondOrderPSpaceExpArith.updateEnv_comm L m₀ m hWY
      have hlhs : translateSOForm ρ L ((SOFormula.allStr W t φ).substStrRaw Y F) =
          allBlockQ W m₀ (translateSOForm ρ (updateEnv L W m₀) (φ.substStrRaw Y F)) := by
        dsimp only [SOFormula.substStrRaw]; simp only [hWY, ↓reduceIte, translateSOForm, ht_eq]
      have hrhs : substFVar (substBlockMap Y m (strDefBitQ F ρ L))
            (translateSOForm ρ (updateEnv L Y m) (.allStr W t φ)) =
          allBlockQ W m₀ (substFVar (substBlockMap Y m (strDefBitQ F ρ L))
            (translateSOForm ρ (updateEnv (updateEnv L W m₀) Y m) φ)) := by
        dsimp only [translateSOForm]
        rw [substFVar_allBlockQ W m₀ (substBlockMap Y m (strDefBitQ F ρ L)) _
          (fun u hu _ k _ => by
            by_cases hex : ∃ j, j < m ∧ u = strBitVar Y j
            · rcases hex with ⟨j, hj, rfl⟩
              rw [substBlockMap_same Y m _ j hj]
              exact usesVarQ_translateS0_false W k F.bitForm _ L
                (sigmaB0_hasStrVar_false_of_gt' F.bitForm W
                  (by dsimp only [strDefMaxStrVar] at hWF; omega))
            · rw [substBlockMap_other Y m _ u (fun j hj h => hex ⟨j, hj, h⟩)]
              simp only [usesVarQ, decide_eq_false_iff_not]
              intro heq; exact hu k ‹_› heq)]
        congr 1; rw [hLcomm]
        apply substFVar_congr; intro q _
        by_cases hex : ∃ j, j < m₀ ∧ q = strBitVar W j
        · rcases hex with ⟨j, hj, rfl⟩
          have hex' : ∃ j', j' < m₀ ∧ strBitVar W j = strBitVar W j' := ⟨j, hj, rfl⟩
          simp only [hex', ↓reduceIte]
          exact (substBlockMap_other Y m _ (strBitVar W j)
            fun _ _ heq => hWY (strBitVar_inj heq).1).symm
        · simp only [hex, ↓reduceIte]
      have hlc1 : lcQ 0 (translateSOForm ρ (updateEnv L W m₀) (φ.substStrRaw Y F)) = true :=
        lcQ_translateSOForm _ _ _
      have hlc2 : lcQ 0 (substFVar (substBlockMap Y m (strDefBitQ F ρ L))
          (translateSOForm ρ (updateEnv (updateEnv L W m₀) Y m) φ)) = true :=
        lcQ_substFVar_zero _ (lcQ_substBlockMap Y m _ fun j _ =>
          lcQ_translateSOForm (.s0 F.bitForm) _ L) 0 _ (lcQ_translateSOForm _ _ _)
      let ih := gStarSubstStrSORaw Y F φ ρ (updateEnv L W m₀) hφ
      let d1 : GStarProof 0 [translateSOForm ρ (updateEnv L W m₀) (φ.substStrRaw Y F)]
          [substFVar (substBlockMap Y m (strDefBitQ F ρ L))
            (translateSOForm ρ (updateEnv (updateEnv L W m₀) Y m) φ)] :=
        gStarCastR (by rw [hlenF, hB_eq]) ih.1
      let d2 : GStarProof 0
          [substFVar (substBlockMap Y m (strDefBitQ F ρ L))
            (translateSOForm ρ (updateEnv (updateEnv L W m₀) Y m) φ)]
          [translateSOForm ρ (updateEnv L W m₀) (φ.substStrRaw Y F)] :=
        gStarCastL (by rw [hlenF, hB_eq]) ih.2
      ⟨gStarCastL (congrArg (· :: []) hlhs.symm)
        (gStarCastR (congrArg (· :: []) hrhs.symm) (gStarAllBlockCongr W m₀ hlc1 hlc2 d1)),
       gStarCastL (congrArg (· :: []) hrhs.symm)
        (gStarCastR (congrArg (· :: []) hlhs.symm) (gStarAllBlockCongr W m₀ hlc2 hlc1 d2))⟩

private theorem gStarSubstStrSORaw_poly_size (Y : Nat) (F : SigmaB0StrDef) :
    ∀ (φ : SOFormula) (hbv : φ.boundsGe (F.maxVar + 1) (max Y (strDefMaxStrVar F) + 1)),
      PolyDom (fun ρ L => gStarSize (gStarSubstStrSORaw Y F φ ρ L hbv).1) ∧
      PolyDom (fun ρ L => gStarSize (gStarSubstStrSORaw Y F φ ρ L hbv).2) := by
  intro φ
  induction φ with
  | s0 φ₀ => intro _; exact gStarSubstStrS0_poly_size Y F φ₀
  | neg φ ih =>
      intro hbv
      dsimp only [SOFormula.boundsGe] at hbv
      obtain ⟨p1, p2⟩ := ih hbv
      have hdom := polyDom_add (polyDom_add p1 p2)
        (polyDom_add (polyDom_mul (polyDom_const 3)
          (polyDom_add (polyDom_qSizeSO (φ.substStrRaw Y F)) (polyDom_qSize_substStrSO Y F φ)))
          (polyDom_const 12))
      refine ⟨polyDom_mono hdom fun ρ L => ?_, polyDom_mono hdom fun ρ L => ?_⟩
      · exact Nat.le_trans (gStarNegCongr_size (gStarSubstStrSORaw Y F φ ρ L hbv).2) (by omega)
      · exact Nat.le_trans (gStarNegCongr_size (gStarSubstStrSORaw Y F φ ρ L hbv).1) (by omega)
  | and φ ψ ih1 ih2 =>
      intro ⟨hb1, hb2⟩
      obtain ⟨p1L, p1R⟩ := ih1 hb1; obtain ⟨p2L, p2R⟩ := ih2 hb2
      have hsz := polyDom_add
        (polyDom_add (polyDom_qSizeSO (φ.substStrRaw Y F)) (polyDom_qSizeSO (ψ.substStrRaw Y F)))
        (polyDom_add (polyDom_qSize_substStrSO Y F φ) (polyDom_qSize_substStrSO Y F ψ))
      have hdom := polyDom_add (polyDom_add (polyDom_add p1L p2L) (polyDom_add p1R p2R))
        (polyDom_add (polyDom_mul (polyDom_const 6) hsz) (polyDom_const 20))
      refine ⟨polyDom_mono hdom fun ρ L => ?_, polyDom_mono hdom fun ρ L => ?_⟩
      · exact Nat.le_trans (gStarAndCongr_size (gStarSubstStrSORaw Y F φ ρ L hb1).1
          (gStarSubstStrSORaw Y F ψ ρ L hb2).1) (by omega)
      · exact Nat.le_trans (gStarAndCongr_size (gStarSubstStrSORaw Y F φ ρ L hb1).2
          (gStarSubstStrSORaw Y F ψ ρ L hb2).2) (by omega)
  | or φ ψ ih1 ih2 =>
      intro ⟨hb1, hb2⟩
      obtain ⟨p1L, p1R⟩ := ih1 hb1; obtain ⟨p2L, p2R⟩ := ih2 hb2
      have hsz := polyDom_add
        (polyDom_add (polyDom_qSizeSO (φ.substStrRaw Y F)) (polyDom_qSizeSO (ψ.substStrRaw Y F)))
        (polyDom_add (polyDom_qSize_substStrSO Y F φ) (polyDom_qSize_substStrSO Y F ψ))
      have hdom := polyDom_add (polyDom_add (polyDom_add p1L p2L) (polyDom_add p1R p2R))
        (polyDom_add (polyDom_mul (polyDom_const 6) hsz) (polyDom_const 20))
      refine ⟨polyDom_mono hdom fun ρ L => ?_, polyDom_mono hdom fun ρ L => ?_⟩
      · exact Nat.le_trans (gStarOrCongr_size (gStarSubstStrSORaw Y F φ ρ L hb1).1
          (gStarSubstStrSORaw Y F ψ ρ L hb2).1) (by omega)
      · exact Nat.le_trans (gStarOrCongr_size (gStarSubstStrSORaw Y F φ ρ L hb1).2
          (gStarSubstStrSORaw Y F ψ ρ L hb2).2) (by omega)
  | imp φ ψ ih1 ih2 =>
      intro ⟨hb1, hb2⟩
      obtain ⟨p1L, p1R⟩ := ih1 hb1; obtain ⟨p2L, p2R⟩ := ih2 hb2
      have hsz := polyDom_add
        (polyDom_add (polyDom_qSizeSO (φ.substStrRaw Y F)) (polyDom_qSizeSO (ψ.substStrRaw Y F)))
        (polyDom_add (polyDom_qSize_substStrSO Y F φ) (polyDom_qSize_substStrSO Y F ψ))
      have hdom := polyDom_add (polyDom_add (polyDom_add p1L p2L) (polyDom_add p1R p2R))
        (polyDom_add (polyDom_mul (polyDom_const 8) hsz) (polyDom_const 30))
      refine ⟨polyDom_mono hdom fun ρ L => ?_, polyDom_mono hdom fun ρ L => ?_⟩
      · exact Nat.le_trans (gStarImpCongr_size (gStarSubstStrSORaw Y F φ ρ L hb1).2
          (gStarSubstStrSORaw Y F ψ ρ L hb2).1) (by omega)
      · exact Nat.le_trans (gStarImpCongr_size (gStarSubstStrSORaw Y F φ ρ L hb1).1
          (gStarSubstStrSORaw Y F ψ ρ L hb2).2) (by omega)
  | bAll x b φ ih =>
      intro ⟨hx, hbφ⟩
      obtain ⟨pL, pR⟩ := ih hbφ
      let b' := b.substStrLen Y F.lenTerm
      have hA := polyDom_qSizeSO ((SOFormula.bAll x b φ).substStrRaw Y F)
      have hB := polyDom_qSize_substStrSO Y F (.bAll x b φ)
      refine ⟨polyDom_rangeCongr_aux x b' pL hA hB fun ρ L M hM => ?_,
              polyDom_rangeCongr_aux x b' pR hB hA fun ρ L M hM => ?_⟩
      · dsimp only [gStarSubstStrSORaw]; rw [gStarSize_castLR]
        have hmb : b.evalLen ρ (updateEnv L Y (F.lenTerm.evalLen ρ L)) = b'.evalLen ρ L :=
          (evalLen_substStrLen_eq_len Y F.lenTerm ρ L b).symm
        refine Nat.le_trans (gStarQConjCongr_size _ _ _ M _ fun k hk => by
          rw [gStarSize_castR]; exact hM k (by rw [← hmb]; exact List.mem_range.mp hk)) ?_
        simp only [List.length_range, hmb]
        have s1 : qListSize ((List.range (b'.evalLen ρ L)).map
            fun k => translateSOForm (updateEnv ρ x k) L (φ.substStrRaw Y F)) ≤
            qSize (translateSOForm ρ L ((SOFormula.bAll x b φ).substStrRaw Y F)) := by
          dsimp only [b', SOFormula.substStrRaw, translateSOForm]; rw [qSize_qConj]; omega
        have s2 : qListSize ((List.range (b'.evalLen ρ L)).map fun k =>
            substFVar (substBlockMap Y (F.lenTerm.evalLen ρ L) (strDefBitQ F ρ L))
              (translateSOForm (updateEnv ρ x k) (updateEnv L Y (F.lenTerm.evalLen ρ L)) φ)) ≤
            qSize (substFVar (substBlockMap Y (F.lenTerm.evalLen ρ L) (strDefBitQ F ρ L))
              (translateSOForm ρ (updateEnv L Y (F.lenTerm.evalLen ρ L)) (.bAll x b φ))) := by
          dsimp only [translateSOForm]; rw [substFVar_qConj, List.map_map, qSize_qConj, hmb]
          dsimp only [Function.comp_def]; omega
        exact Nat.mul_le_mul_left _ (by omega)
      · dsimp only [gStarSubstStrSORaw]; rw [gStarSize_castLR]
        have hmb : b.evalLen ρ (updateEnv L Y (F.lenTerm.evalLen ρ L)) = b'.evalLen ρ L :=
          (evalLen_substStrLen_eq_len Y F.lenTerm ρ L b).symm
        refine Nat.le_trans (gStarQConjCongr_size _ _ _ M _ fun k hk => by
          rw [gStarSize_castL]; exact hM k (by rw [← hmb]; exact List.mem_range.mp hk)) ?_
        simp only [List.length_range, hmb]
        have s1 : qListSize ((List.range (b'.evalLen ρ L)).map
            fun k => translateSOForm (updateEnv ρ x k) L (φ.substStrRaw Y F)) ≤
            qSize (translateSOForm ρ L ((SOFormula.bAll x b φ).substStrRaw Y F)) := by
          dsimp only [b', SOFormula.substStrRaw, translateSOForm]; rw [qSize_qConj]; omega
        have s2 : qListSize ((List.range (b'.evalLen ρ L)).map fun k =>
            substFVar (substBlockMap Y (F.lenTerm.evalLen ρ L) (strDefBitQ F ρ L))
              (translateSOForm (updateEnv ρ x k) (updateEnv L Y (F.lenTerm.evalLen ρ L)) φ)) ≤
            qSize (substFVar (substBlockMap Y (F.lenTerm.evalLen ρ L) (strDefBitQ F ρ L))
              (translateSOForm ρ (updateEnv L Y (F.lenTerm.evalLen ρ L)) (.bAll x b φ))) := by
          dsimp only [translateSOForm]; rw [substFVar_qConj, List.map_map, qSize_qConj, hmb]
          dsimp only [Function.comp_def]; omega
        exact Nat.mul_le_mul_left _ (by omega)
  | bEx x b φ ih =>
      intro ⟨hx, hbφ⟩
      obtain ⟨pL, pR⟩ := ih hbφ
      let b' := b.substStrLen Y F.lenTerm
      have hA := polyDom_qSizeSO ((SOFormula.bEx x b φ).substStrRaw Y F)
      have hB := polyDom_qSize_substStrSO Y F (.bEx x b φ)
      refine ⟨polyDom_rangeCongr_aux x b' pL hA hB fun ρ L M hM => ?_,
              polyDom_rangeCongr_aux x b' pR hB hA fun ρ L M hM => ?_⟩
      · dsimp only [gStarSubstStrSORaw]; rw [gStarSize_castLR]
        have hmb : b.evalLen ρ (updateEnv L Y (F.lenTerm.evalLen ρ L)) = b'.evalLen ρ L :=
          (evalLen_substStrLen_eq_len Y F.lenTerm ρ L b).symm
        refine Nat.le_trans (gStarQDisjCongr_size _ _ _ M _ fun k hk => by
          rw [gStarSize_castR]; exact hM k (by rw [← hmb]; exact List.mem_range.mp hk)) ?_
        simp only [List.length_range, hmb]
        have s1 : qListSize ((List.range (b'.evalLen ρ L)).map
            fun k => translateSOForm (updateEnv ρ x k) L (φ.substStrRaw Y F)) ≤
            qSize (translateSOForm ρ L ((SOFormula.bEx x b φ).substStrRaw Y F)) := by
          dsimp only [b', SOFormula.substStrRaw, translateSOForm]; rw [qSize_qDisj]; omega
        have s2 : qListSize ((List.range (b'.evalLen ρ L)).map fun k =>
            substFVar (substBlockMap Y (F.lenTerm.evalLen ρ L) (strDefBitQ F ρ L))
              (translateSOForm (updateEnv ρ x k) (updateEnv L Y (F.lenTerm.evalLen ρ L)) φ)) ≤
            qSize (substFVar (substBlockMap Y (F.lenTerm.evalLen ρ L) (strDefBitQ F ρ L))
              (translateSOForm ρ (updateEnv L Y (F.lenTerm.evalLen ρ L)) (.bEx x b φ))) := by
          dsimp only [translateSOForm]; rw [substFVar_qDisj, List.map_map, qSize_qDisj, hmb]
          dsimp only [Function.comp_def]; omega
        exact Nat.mul_le_mul_left _ (by omega)
      · dsimp only [gStarSubstStrSORaw]; rw [gStarSize_castLR]
        have hmb : b.evalLen ρ (updateEnv L Y (F.lenTerm.evalLen ρ L)) = b'.evalLen ρ L :=
          (evalLen_substStrLen_eq_len Y F.lenTerm ρ L b).symm
        refine Nat.le_trans (gStarQDisjCongr_size _ _ _ M _ fun k hk => by
          rw [gStarSize_castL]; exact hM k (by rw [← hmb]; exact List.mem_range.mp hk)) ?_
        simp only [List.length_range, hmb]
        have s1 : qListSize ((List.range (b'.evalLen ρ L)).map
            fun k => translateSOForm (updateEnv ρ x k) L (φ.substStrRaw Y F)) ≤
            qSize (translateSOForm ρ L ((SOFormula.bEx x b φ).substStrRaw Y F)) := by
          dsimp only [b', SOFormula.substStrRaw, translateSOForm]; rw [qSize_qDisj]; omega
        have s2 : qListSize ((List.range (b'.evalLen ρ L)).map fun k =>
            substFVar (substBlockMap Y (F.lenTerm.evalLen ρ L) (strDefBitQ F ρ L))
              (translateSOForm (updateEnv ρ x k) (updateEnv L Y (F.lenTerm.evalLen ρ L)) φ)) ≤
            qSize (substFVar (substBlockMap Y (F.lenTerm.evalLen ρ L) (strDefBitQ F ρ L))
              (translateSOForm ρ (updateEnv L Y (F.lenTerm.evalLen ρ L)) (.bEx x b φ))) := by
          dsimp only [translateSOForm]; rw [substFVar_qDisj, List.map_map, qSize_qDisj, hmb]
          dsimp only [Function.comp_def]; omega
        exact Nat.mul_le_mul_left _ (by omega)
  | exStr W t φ ih =>
      intro ⟨hW, hbφ⟩
      obtain ⟨pL, pR⟩ := ih hbφ
      let t' := t.substStrLen Y F.lenTerm
      have dL := polyDom_updateLen W t' pL
      have dR := polyDom_updateLen W t' pR
      have sz1 := polyDom_updateLen W t' (polyDom_qSizeSO (φ.substStrRaw Y F))
      have sz2 := polyDom_updateLen W t' (polyDom_qSize_substStrSO Y F φ)
      have dm := polyDom_evalLen t'
      have hdom := polyDom_add (polyDom_add dL dR)
        (polyDom_mul dm
          (polyDom_add
            (polyDom_add (polyDom_mul (polyDom_const 5) sz1) (polyDom_mul (polyDom_const 5) sz2))
            (polyDom_add (polyDom_mul (polyDom_const 3) dm) (polyDom_const 10))))
      refine ⟨polyDom_mono hdom fun ρ L => ?_, polyDom_mono hdom fun ρ L => ?_⟩
      · dsimp only [gStarSubstStrSORaw]; rw [gStarSize_castLR]
        refine Nat.le_trans (gStarExBlockCongr_size W _ _ _ _) ?_
        have hWF : strDefMaxStrVar F < W := by omega
        have ht_eq : t'.evalLen ρ L = t.evalLen ρ (updateEnv L Y (F.lenTerm.evalLen ρ L)) :=
          evalLen_substStrLen_eq_len Y F.lenTerm ρ L t
        have hlenF : F.lenTerm.evalLen ρ (updateEnv L W (t'.evalLen ρ L)) = F.lenTerm.evalLen ρ L :=
          numTerm_evalLen_updateLen_unused W _ ρ L F.lenTerm
            (numTerm_hasStrVar_false_of_gt' F.lenTerm W (by dsimp only [strDefMaxStrVar] at hWF; omega))
        have hB_eq : strDefBitQ F ρ (updateEnv L W (t'.evalLen ρ L)) = strDefBitQ F ρ L :=
          strDefBitQ_updateLen_unused F W _ ρ L hWF
        have hq_eq :
            qSize (substFVar (substBlockMap Y (F.lenTerm.evalLen ρ L) (strDefBitQ F ρ L))
              (translateSOForm ρ (updateEnv (updateEnv L W (t'.evalLen ρ L)) Y (F.lenTerm.evalLen ρ L)) φ)) =
            qSize (substFVar
              (substBlockMap Y (F.lenTerm.evalLen ρ (updateEnv L W (t'.evalLen ρ L)))
                (strDefBitQ F ρ (updateEnv L W (t'.evalLen ρ L))))
              (translateSOForm ρ
                (updateEnv (updateEnv L W (t'.evalLen ρ L)) Y
                  (F.lenTerm.evalLen ρ (updateEnv L W (t'.evalLen ρ L)))) φ)) := by
          rw [hlenF, hB_eq]
        rw [gStarSize_castR, ← ht_eq, hq_eq]
        exact Nat.add_le_add (Nat.le_add_right _ _) (Nat.mul_le_mul_left _ (by omega))
      · dsimp only [gStarSubstStrSORaw]; rw [gStarSize_castLR]
        refine Nat.le_trans (gStarExBlockCongr_size W _ _ _ _) ?_
        have hWF : strDefMaxStrVar F < W := by omega
        have ht_eq : t'.evalLen ρ L = t.evalLen ρ (updateEnv L Y (F.lenTerm.evalLen ρ L)) :=
          evalLen_substStrLen_eq_len Y F.lenTerm ρ L t
        have hlenF : F.lenTerm.evalLen ρ (updateEnv L W (t'.evalLen ρ L)) = F.lenTerm.evalLen ρ L :=
          numTerm_evalLen_updateLen_unused W _ ρ L F.lenTerm
            (numTerm_hasStrVar_false_of_gt' F.lenTerm W (by dsimp only [strDefMaxStrVar] at hWF; omega))
        have hB_eq : strDefBitQ F ρ (updateEnv L W (t'.evalLen ρ L)) = strDefBitQ F ρ L :=
          strDefBitQ_updateLen_unused F W _ ρ L hWF
        have hq_eq :
            qSize (substFVar (substBlockMap Y (F.lenTerm.evalLen ρ L) (strDefBitQ F ρ L))
              (translateSOForm ρ (updateEnv (updateEnv L W (t'.evalLen ρ L)) Y (F.lenTerm.evalLen ρ L)) φ)) =
            qSize (substFVar
              (substBlockMap Y (F.lenTerm.evalLen ρ (updateEnv L W (t'.evalLen ρ L)))
                (strDefBitQ F ρ (updateEnv L W (t'.evalLen ρ L))))
              (translateSOForm ρ
                (updateEnv (updateEnv L W (t'.evalLen ρ L)) Y
                  (F.lenTerm.evalLen ρ (updateEnv L W (t'.evalLen ρ L)))) φ)) := by
          rw [hlenF, hB_eq]
        rw [gStarSize_castL, ← ht_eq, hq_eq]
        exact Nat.add_le_add (Nat.le_add_left _ _) (Nat.mul_le_mul_left _ (by omega))
  | allStr W t φ ih =>
      intro ⟨hW, hbφ⟩
      obtain ⟨pL, pR⟩ := ih hbφ
      let t' := t.substStrLen Y F.lenTerm
      have dL := polyDom_updateLen W t' pL
      have dR := polyDom_updateLen W t' pR
      have sz1 := polyDom_updateLen W t' (polyDom_qSizeSO (φ.substStrRaw Y F))
      have sz2 := polyDom_updateLen W t' (polyDom_qSize_substStrSO Y F φ)
      have dm := polyDom_evalLen t'
      have hdom := polyDom_add (polyDom_add dL dR)
        (polyDom_mul dm
          (polyDom_add
            (polyDom_add (polyDom_mul (polyDom_const 5) sz1) (polyDom_mul (polyDom_const 5) sz2))
            (polyDom_add (polyDom_mul (polyDom_const 3) dm) (polyDom_const 10))))
      refine ⟨polyDom_mono hdom fun ρ L => ?_, polyDom_mono hdom fun ρ L => ?_⟩
      · dsimp only [gStarSubstStrSORaw]; rw [gStarSize_castLR]
        refine Nat.le_trans (gStarAllBlockCongr_size W _ _ _ _) ?_
        have hWF : strDefMaxStrVar F < W := by omega
        have ht_eq : t'.evalLen ρ L = t.evalLen ρ (updateEnv L Y (F.lenTerm.evalLen ρ L)) :=
          evalLen_substStrLen_eq_len Y F.lenTerm ρ L t
        have hlenF : F.lenTerm.evalLen ρ (updateEnv L W (t'.evalLen ρ L)) = F.lenTerm.evalLen ρ L :=
          numTerm_evalLen_updateLen_unused W _ ρ L F.lenTerm
            (numTerm_hasStrVar_false_of_gt' F.lenTerm W (by dsimp only [strDefMaxStrVar] at hWF; omega))
        have hB_eq : strDefBitQ F ρ (updateEnv L W (t'.evalLen ρ L)) = strDefBitQ F ρ L :=
          strDefBitQ_updateLen_unused F W _ ρ L hWF
        have hq_eq :
            qSize (substFVar (substBlockMap Y (F.lenTerm.evalLen ρ L) (strDefBitQ F ρ L))
              (translateSOForm ρ (updateEnv (updateEnv L W (t'.evalLen ρ L)) Y (F.lenTerm.evalLen ρ L)) φ)) =
            qSize (substFVar
              (substBlockMap Y (F.lenTerm.evalLen ρ (updateEnv L W (t'.evalLen ρ L)))
                (strDefBitQ F ρ (updateEnv L W (t'.evalLen ρ L))))
              (translateSOForm ρ
                (updateEnv (updateEnv L W (t'.evalLen ρ L)) Y
                  (F.lenTerm.evalLen ρ (updateEnv L W (t'.evalLen ρ L)))) φ)) := by
          rw [hlenF, hB_eq]
        rw [gStarSize_castR, ← ht_eq, hq_eq]
        exact Nat.add_le_add (Nat.le_add_right _ _) (Nat.mul_le_mul_left _ (by omega))
      · dsimp only [gStarSubstStrSORaw]; rw [gStarSize_castLR]
        refine Nat.le_trans (gStarAllBlockCongr_size W _ _ _ _) ?_
        have hWF : strDefMaxStrVar F < W := by omega
        have ht_eq : t'.evalLen ρ L = t.evalLen ρ (updateEnv L Y (F.lenTerm.evalLen ρ L)) :=
          evalLen_substStrLen_eq_len Y F.lenTerm ρ L t
        have hlenF : F.lenTerm.evalLen ρ (updateEnv L W (t'.evalLen ρ L)) = F.lenTerm.evalLen ρ L :=
          numTerm_evalLen_updateLen_unused W _ ρ L F.lenTerm
            (numTerm_hasStrVar_false_of_gt' F.lenTerm W (by dsimp only [strDefMaxStrVar] at hWF; omega))
        have hB_eq : strDefBitQ F ρ (updateEnv L W (t'.evalLen ρ L)) = strDefBitQ F ρ L :=
          strDefBitQ_updateLen_unused F W _ ρ L hWF
        have hq_eq :
            qSize (substFVar (substBlockMap Y (F.lenTerm.evalLen ρ L) (strDefBitQ F ρ L))
              (translateSOForm ρ (updateEnv (updateEnv L W (t'.evalLen ρ L)) Y (F.lenTerm.evalLen ρ L)) φ)) =
            qSize (substFVar
              (substBlockMap Y (F.lenTerm.evalLen ρ (updateEnv L W (t'.evalLen ρ L)))
                (strDefBitQ F ρ (updateEnv L W (t'.evalLen ρ L))))
              (translateSOForm ρ
                (updateEnv (updateEnv L W (t'.evalLen ρ L)) Y
                  (F.lenTerm.evalLen ρ (updateEnv L W (t'.evalLen ρ L)))) φ)) := by
          rw [hlenF, hB_eq]
        rw [gStarSize_castL, ← ht_eq, hq_eq]
        exact Nat.add_le_add (Nat.le_add_left _ _) (Nat.mul_le_mul_left _ (by omega))

private theorem soFormula_freshen_id_boundsGe (φ : SOFormula) (nextN nextS : Nat) :
    (φ.freshen id id nextN nextS).1.boundsGe nextN nextS := by
  have aux : ∀ (ψ : SOFormula) (renN renS : Nat → Nat) (nN nS : Nat),
      (ψ.freshen renN renS nN nS).1.boundsGe nN nS := by
    have mono : ∀ {n₁ n₂ s₁ s₂ : Nat}, n₁ ≤ n₂ → s₁ ≤ s₂ → ∀ χ : SOFormula,
        χ.boundsGe n₂ s₂ → χ.boundsGe n₁ s₁ := by
      intro n₁ n₂ s₁ s₂ hn hs χ
      induction χ with
      | s0 f => exact boundVarsGe_mono hn f
      | neg _ ih => exact ih
      | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 => exact fun ⟨h1, h2⟩ => ⟨ih1 h1, ih2 h2⟩
      | bAll _ _ _ ih | bEx _ _ _ ih => exact fun ⟨hy, hf⟩ => ⟨Nat.le_trans hn hy, ih hf⟩
      | exStr _ _ _ ih | allStr _ _ _ ih => exact fun ⟨hX, hf⟩ => ⟨Nat.le_trans hs hX, ih hf⟩
    have next_le : ∀ (ψ : SOFormula) (renN renS : Nat → Nat) (nN nS : Nat),
        nN ≤ (ψ.freshen renN renS nN nS).2.1 ∧ nS ≤ (ψ.freshen renN renS nN nS).2.2 := by
      intro ψ; induction ψ with
      | s0 f => intro renN renS nN nS; exact ⟨(sigmaB0MapStr renS f).freshen_le_snd renN nN, Nat.le_refl nS⟩
      | neg _ ih => exact ih
      | and a b ih1 ih2 | or a b ih1 ih2 | imp a b ih1 ih2 =>
          intro renN renS nN nS
          have h1 := ih1 renN renS nN nS
          let p := a.freshen renN renS nN nS
          have h2 := ih2 renN renS p.2.1 p.2.2
          exact ⟨Nat.le_trans h1.1 h2.1, Nat.le_trans h1.2 h2.2⟩
      | bAll x _ _ ih | bEx x _ _ ih =>
          intro renN renS nN nS
          have h := ih (updateEnv renN x nN) renS (nN + 1) nS
          exact ⟨Nat.le_trans (Nat.le_succ nN) h.1, h.2⟩
      | exStr X _ _ ih | allStr X _ _ ih =>
          intro renN renS nN nS
          have h := ih renN (updateEnv renS X nS) nN (nS + 1)
          exact ⟨h.1, Nat.le_trans (Nat.le_succ nS) h.2⟩
    intro ψ; induction ψ with
    | s0 f => intro renN renS nN _; exact (sigmaB0MapStr renS f).freshen_boundVarsGe renN nN
    | neg _ ih => exact ih
    | and a b ih1 ih2 | or a b ih1 ih2 | imp a b ih1 ih2 =>
        intro renN renS nN nS
        have hle := next_le a renN renS nN nS
        let p := a.freshen renN renS nN nS
        exact ⟨ih1 renN renS nN nS, mono hle.1 hle.2 _ (ih2 renN renS p.2.1 p.2.2)⟩
    | bAll x _ _ ih | bEx x _ _ ih =>
        intro renN renS nN nS
        exact ⟨Nat.le_refl nN, mono (Nat.le_succ nN) (Nat.le_refl nS) _
          (ih (updateEnv renN x nN) renS (nN + 1) nS)⟩
    | exStr X _ _ ih | allStr X _ _ ih =>
        intro renN renS nN nS
        exact ⟨Nat.le_refl nS, mono (Nat.le_refl nN) (Nat.le_succ nS) _
          (ih renN (updateEnv renS X nS) nN (nS + 1))⟩
  exact aux φ id id nextN nextS

private def gStarSubstStrNonS0 (Y : Nat) (F : SigmaB0StrDef) (φ : SOFormula)
    (hnot : ∀ φ₀, φ ≠ .s0 φ₀) (ρ L : Nat → Nat) :
    GStarProof 0 [translateSOForm ρ L (φ.substStr Y F)]
      [substFVar (substBlockMap Y (F.lenTerm.evalLen ρ L) (strDefBitQ F ρ L))
        (translateSOForm ρ (updateEnv L Y (F.lenTerm.evalLen ρ L)) φ)] ×
    GStarProof 0
      [substFVar (substBlockMap Y (F.lenTerm.evalLen ρ L) (strDefBitQ F ρ L))
        (translateSOForm ρ (updateEnv L Y (F.lenTerm.evalLen ρ L)) φ)]
      [translateSOForm ρ L (φ.substStr Y F)] :=
  let nextN := max φ.maxNumVar F.maxVar + 1
  let nextS := max φ.maxStrVar (max Y (strDefMaxStrVar F)) + 1
  have hdef : φ.substStr Y F = (φ.freshen id id nextN nextS).1.substStrRaw Y F := by
    cases φ with
    | s0 φ₀ => exact False.elim (hnot φ₀ rfl)
    | neg _ | and _ _ | or _ _ | imp _ _ | bAll _ _ _ | bEx _ _ _ | exStr _ _ _ | allStr _ _ _ => rfl
  have hbv : (φ.freshen id id nextN nextS).1.boundsGe (F.maxVar + 1)
      (max Y (strDefMaxStrVar F) + 1) := by
    have h0 := soFormula_freshen_id_boundsGe φ nextN nextS
    have hn : F.maxVar + 1 ≤ nextN := by dsimp only [nextN]; omega
    have hs : max Y (strDefMaxStrVar F) + 1 ≤ nextS := by dsimp only [nextS]; omega
    generalize (φ.freshen id id nextN nextS).1 = χ at h0
    induction χ with
    | s0 f => exact boundVarsGe_mono hn f h0
    | neg _ ih => exact ih h0
    | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 => exact ⟨ih1 h0.1, ih2 h0.2⟩
    | bAll _ _ _ ih | bEx _ _ _ ih => exact ⟨Nat.le_trans hn h0.1, ih h0.2⟩
    | exStr _ _ _ ih | allStr _ _ _ ih => exact ⟨Nat.le_trans hs h0.1, ih h0.2⟩
  have hf := translateSOForm_freshen_id φ nextN nextS ρ
    (updateEnv L Y (F.lenTerm.evalLen ρ L))
    (by dsimp only [nextN]; omega) (by dsimp only [nextS]; omega)
  let raw := gStarSubstStrSORaw Y F (φ.freshen id id nextN nextS).1 ρ L hbv
  ⟨gStarCastL (by rw [hdef]) (gStarCastR (by rw [hf]) raw.1),
   gStarCastR (by rw [hdef]) (gStarCastL (by rw [hf]) raw.2)⟩

/-- Cut-free bidirectional `GStarProof 0` equivalence between `translateSOForm ρ L (φ.substStr Y F)`
and simultaneous block substitution of `F`'s bit formulas into `translateSOForm`. -/
def gStarSubstStrEquiv (Y : Nat) (F : SigmaB0StrDef) (φ : SOFormula) (ρ L : Nat → Nat) :
    GStarProof 0 [translateSOForm ρ L (φ.substStr Y F)]
      [substFVar (substBlockMap Y (F.lenTerm.evalLen ρ L) (strDefBitQ F ρ L))
        (translateSOForm ρ (updateEnv L Y (F.lenTerm.evalLen ρ L)) φ)] ×
    GStarProof 0
      [substFVar (substBlockMap Y (F.lenTerm.evalLen ρ L) (strDefBitQ F ρ L))
        (translateSOForm ρ (updateEnv L Y (F.lenTerm.evalLen ρ L)) φ)]
      [translateSOForm ρ L (φ.substStr Y F)] :=
  match φ with
  | .s0 φ₀ => gStarSubstStrS0 Y F φ₀ ρ L
  | .neg _ => gStarSubstStrNonS0 Y F _ (fun _ hc => SOFormula.noConfusion hc) ρ L
  | .and _ _ => gStarSubstStrNonS0 Y F _ (fun _ hc => SOFormula.noConfusion hc) ρ L
  | .or _ _ => gStarSubstStrNonS0 Y F _ (fun _ hc => SOFormula.noConfusion hc) ρ L
  | .imp _ _ => gStarSubstStrNonS0 Y F _ (fun _ hc => SOFormula.noConfusion hc) ρ L
  | .bAll _ _ _ => gStarSubstStrNonS0 Y F _ (fun _ hc => SOFormula.noConfusion hc) ρ L
  | .bEx _ _ _ => gStarSubstStrNonS0 Y F _ (fun _ hc => SOFormula.noConfusion hc) ρ L
  | .exStr _ _ _ => gStarSubstStrNonS0 Y F _ (fun _ hc => SOFormula.noConfusion hc) ρ L
  | .allStr _ _ _ => gStarSubstStrNonS0 Y F _ (fun _ hc => SOFormula.noConfusion hc) ρ L

private theorem gStarSubstStrNonS0_poly_size (Y : Nat) (F : SigmaB0StrDef) (φ : SOFormula)
    (hnot : ∀ φ₀, φ ≠ .s0 φ₀) :
    PolyDom (fun ρ L => gStarSize (gStarSubstStrNonS0 Y F φ hnot ρ L).1) ∧
    PolyDom (fun ρ L => gStarSize (gStarSubstStrNonS0 Y F φ hnot ρ L).2) := by
  dsimp only [gStarSubstStrNonS0]
  obtain ⟨p1, p2⟩ := gStarSubstStrSORaw_poly_size Y F _ _
  exact ⟨polyDom_mono p1 fun _ _ => by simp only [gStarSize_castL, gStarSize_castR]; exact Nat.le_refl _,
    polyDom_mono p2 fun _ _ => by simp only [gStarSize_castL, gStarSize_castR]; exact Nat.le_refl _⟩

/-- Polynomial `gStarSize` bound for both directions of `gStarSubstStrEquiv`. -/
theorem gStarSubstStrEquiv_poly_size (Y : Nat) (F : SigmaB0StrDef) (φ : SOFormula) :
    PolyDom (fun ρ L => gStarSize (gStarSubstStrEquiv Y F φ ρ L).1) ∧
    PolyDom (fun ρ L => gStarSize (gStarSubstStrEquiv Y F φ ρ L).2) := by
  cases φ with
  | s0 φ₀ => dsimp only [gStarSubstStrEquiv]; exact gStarSubstStrS0_poly_size Y F φ₀
  | neg _ => dsimp only [gStarSubstStrEquiv]; exact gStarSubstStrNonS0_poly_size Y F _ _
  | and _ _ => dsimp only [gStarSubstStrEquiv]; exact gStarSubstStrNonS0_poly_size Y F _ _
  | or _ _ => dsimp only [gStarSubstStrEquiv]; exact gStarSubstStrNonS0_poly_size Y F _ _
  | imp _ _ => dsimp only [gStarSubstStrEquiv]; exact gStarSubstStrNonS0_poly_size Y F _ _
  | bAll _ _ _ => dsimp only [gStarSubstStrEquiv]; exact gStarSubstStrNonS0_poly_size Y F _ _
  | bEx _ _ _ => dsimp only [gStarSubstStrEquiv]; exact gStarSubstStrNonS0_poly_size Y F _ _
  | exStr _ _ _ => dsimp only [gStarSubstStrEquiv]; exact gStarSubstStrNonS0_poly_size Y F _ _
  | allStr _ _ _ => dsimp only [gStarSubstStrEquiv]; exact gStarSubstStrNonS0_poly_size Y F _ _

/--Indexed conjunction introduction over `ks.map F` (100% computable and choice-free). -/
def gStarConjRMap {r : Nat} {Γ Δ : List QForm} :
    (ks : List Nat) → (F : Nat → QForm) →
    (∀ k ∈ ks, GStarProof r Γ (F k :: Δ)) →
    GStarProof r Γ (qConj (ks.map F) :: Δ)
  | [], _, _ => .topR List.mem_cons_self
  | k :: rest, F, h =>
      .andR (F k) (qConj (rest.map F)) (h k List.mem_cons_self)
        (gStarConjRMap rest F fun j hj => h j (List.mem_cons_of_mem _ hj))

/-- Size bound for `gStarConjRMap`. -/
theorem gStarConjRMap_size {r : Nat} {Γ Δ : List QForm} :
    (ks : List Nat) → (F : Nat → QForm) → (B : Nat) →
    (h : ∀ k ∈ ks, GStarProof r Γ (F k :: Δ)) →
    (hB : ∀ k (hk : k ∈ ks), gStarSize (h k hk) ≤ B) →
    gStarSize (gStarConjRMap ks F h) ≤
      (ks.length + 1) * (B + 2 * qListSize (ks.map F) + seqSize Γ Δ + 4)
  | [], _, _, _, _ => by
      dsimp only [gStarConjRMap, gStarSize, seqSize, qListSize]
      simp only [List.map_nil, List.length_nil, qConj, qSize, qListSize]
      omega
  | k :: rest, F, B, h, hB => by
      have hk := hB k List.mem_cons_self
      have hrest := gStarConjRMap_size rest F B
        (fun j hj => h j (List.mem_cons_of_mem _ hj))
        (fun j hj => hB j (List.mem_cons_of_mem _ hj))
      have hlen := qListSize_ge_length (rest.map F)
      dsimp only [gStarConjRMap, gStarSize]
      simp only [seqSize, qListSize, qSize_qConj,
        List.map_cons, List.length_cons, List.length_map] at hrest hlen ⊢
      set S := B + 2 * (qSize (F k) + qListSize (rest.map F)) + (qListSize Γ + qListSize Δ + 1) + 4
      have hS_r : B + 2 * qListSize (rest.map F) + (qListSize Γ + qListSize Δ + 1) + 4 ≤ S := by
        dsimp only [S]; omega
      have hrest' := Nat.le_trans hrest (Nat.mul_le_mul_left (rest.length + 1) hS_r)
      have htop : qListSize Γ + (qSize (F k) + (qListSize (rest.map F) + rest.length + 1) + 1 +
          qListSize Δ) + 1 + B ≤ S := by dsimp only [S]; omega
      rw [Nat.add_mul, Nat.one_mul]; omega

/-- Indexed disjunction elimination over `ks.map F` (100% computable and choice-free). -/
def gStarDisjLMap {r : Nat} {Γ Δ : List QForm} :
    (ks : List Nat) → (F : Nat → QForm) →
    (∀ k ∈ ks, GStarProof r (F k :: Γ) Δ) →
    GStarProof r (qDisj (ks.map F) :: Γ) Δ
  | [], _, _ => .botL List.mem_cons_self
  | k :: rest, F, h =>
      .orL (F k) (qDisj (rest.map F)) (h k List.mem_cons_self)
        (gStarDisjLMap rest F fun j hj => h j (List.mem_cons_of_mem _ hj))

/-- Size bound for `gStarDisjLMap`. -/
theorem gStarDisjLMap_size {r : Nat} {Γ Δ : List QForm} :
    (ks : List Nat) → (F : Nat → QForm) → (B : Nat) →
    (h : ∀ k ∈ ks, GStarProof r (F k :: Γ) Δ) →
    (hB : ∀ k (hk : k ∈ ks), gStarSize (h k hk) ≤ B) →
    gStarSize (gStarDisjLMap ks F h) ≤
      (ks.length + 1) * (B + 2 * qListSize (ks.map F) + seqSize Γ Δ + 4)
  | [], _, _, _, _ => by
      dsimp only [gStarDisjLMap, gStarSize, seqSize, qListSize]
      simp only [List.map_nil, List.length_nil, qDisj, qSize, qListSize]
      omega
  | k :: rest, F, B, h, hB => by
      have hk := hB k List.mem_cons_self
      have hrest := gStarDisjLMap_size rest F B
        (fun j hj => h j (List.mem_cons_of_mem _ hj))
        (fun j hj => hB j (List.mem_cons_of_mem _ hj))
      have hlen := qListSize_ge_length (rest.map F)
      dsimp only [gStarDisjLMap, gStarSize]
      simp only [seqSize, qListSize, qSize_qDisj,
        List.map_cons, List.length_cons, List.length_map] at hrest hlen ⊢
      set S := B + 2 * (qSize (F k) + qListSize (rest.map F)) + (qListSize Γ + qListSize Δ + 1) + 4
      have hS_r : B + 2 * qListSize (rest.map F) + (qListSize Γ + qListSize Δ + 1) + 4 ≤ S := by
        dsimp only [S]; omega
      have hrest' := Nat.le_trans hrest (Nat.mul_le_mul_left (rest.length + 1) hS_r)
      have htop : qSize (F k) + (qListSize (rest.map F) + rest.length + 1) + 1 +
          qListSize Γ + qListSize Δ + 1 + B ≤ S := by dsimp only [S]; omega
      rw [Nat.add_mul, Nat.one_mul]; omega

/-- Cut-free derivation of the `Σ^B_0`-Comprehension axiom in `GStarProof 0`. -/
def gStarCompAxiom {Γ Δ : List QForm} (Y : Nat) (t : NumTerm) (ψ : SigmaB0Form) (x : Nat)
    (_hx : t.maxVar < x) (hYt : t.hasStrVar Y = false) (hYψ : ψ.hasStrVar Y = false)
    (ρ L : Nat → Nat) :
    GStarProof 0 Γ
      (translateSOForm ρ L (.exStr Y t (.s0 (.bAll x t (.iff (.mem (.var x) Y) ψ)))) :: Δ) :=
  let m := t.evalLen ρ L
  let B : Nat → QForm := fun j => translateS0 (updateEnv ρ x j) L ψ
  let body := translateSOForm ρ (updateEnv L Y m) (.s0 (.bAll x t (.iff (.mem (.var x) Y) ψ)))
  have hQF : ∀ j < m, IsQFree (B j) = true := fun j _ => isQFree_translateS0 _ L ψ
  have hlc : lcQ 0 body = true := lcQ_translateSOForm _ _ _
  have hsub_eq : substFVar (substBlockMap Y m B) body =
      qConj ((List.range m).map fun k =>
        .and (.or (.neg (B k)) (B k)) (.or (.neg (B k)) (B k))) := by
    dsimp only [body, translateSOForm, translateS0]
    have ht_eq : t.evalLen ρ (updateEnv L Y m) = m :=
      numTerm_evalLen_updateLen_unused Y m ρ L t hYt
    rw [ht_eq, substFVar_qConj, List.map_map]
    congr 1; apply List.map_congr_left; intro k hk
    have hk_lt : k < m := List.mem_range.mp hk
    dsimp only [Function.comp_def, SigmaB0Form.iff, SigmaB0Form.imp, translateS0, substFVar]
    have hvar : (NumTerm.var x).evalLen (updateEnv ρ x k) (updateEnv L Y m) = k := by
      simp [NumTerm.evalLen, updateEnv]
    simp only [hvar, updateEnv_same, hk_lt, ↓reduceIte, substFVar]
    rw [substBlockMap_same Y m B k hk_lt]
    have hψ_len : translateS0 (updateEnv ρ x k) (updateEnv L Y m) ψ = B k :=
      translateS0_updateLen_unused Y m ψ (updateEnv ρ x k) L hYψ
    have hψ_sub : substFVar (substBlockMap Y m B) (B k) = B k := by
      calc
        substFVar (substBlockMap Y m B) (B k) = substFVar QForm.fvar (B k) :=
          substFVar_congr (B k) fun q hq =>
            substBlockMap_other Y m B q fun j _ hqY => by
              have hf := usesVarQ_translateS0_false Y j ψ (updateEnv ρ x k) L hYψ
              rw [← hqY] at hf; exact Bool.noConfusion (hf.symm.trans hq)
        _ = B k := substFVar_id (B k)
    rw [hψ_len, hψ_sub]
  let dConj : GStarProof 0 Γ
      (qConj ((List.range m).map fun k =>
        .and (.or (.neg (B k)) (B k)) (.or (.neg (B k)) (B k))) :: Δ) :=
    gStarConjRMap (List.range m)
      (fun k => .and (.or (.neg (B k)) (B k)) (.or (.neg (B k)) (B k)))
      fun k _ =>
        let hor : GStarProof 0 Γ (.or (.neg (B k)) (B k) :: Δ) :=
          .orR (.neg (B k)) (B k)
            (.negR (B k) (.ax (B k) List.mem_cons_self List.mem_cons_self))
        .andR _ _ hor hor
  gStarExBlockR Y m B body hlc hQF (gStarCastR (congrArg (· :: Δ) hsub_eq.symm) dConj)

/-- Polynomial `gStarSize` bound for `gStarCompAxiom`. -/
theorem gStarCompAxiom_poly_size (Γ Δ : List SOFormula) (Y : Nat) (t : NumTerm)
    (ψ : SigmaB0Form) (x : Nat) (hx : t.maxVar < x)
    (hYt : t.hasStrVar Y = false) (hYψ : ψ.hasStrVar Y = false) :
    PolyDom (fun ρ L =>
      gStarSize (gStarCompAxiom (Γ := Γ.map (translateSOForm ρ L))
        (Δ := Δ.map (translateSOForm ρ L)) Y t ψ x hx hYt hYψ ρ L)) := by
  obtain ⟨CB, EB, hCB, hbB⟩ := polyDom_updateNum_bound x t (polyDom_qSizeS0 ψ)
  have hBdom : PolyDom (fun ρ L =>
      (List.range (t.evalLen ρ L)).foldr
        (fun j acc => max (qSize (translateS0 (updateEnv ρ x j) L ψ)) acc) 1) := by
    refine ⟨CB + 1, EB, by omega, fun ρ L B hB hρ hL => ?_⟩
    have hp : 1 ≤ B ^ EB := Nat.pow_pos (by omega)
    have h1 : 1 ≤ (CB + 1) * B ^ EB := by rw [Nat.add_mul, Nat.one_mul]; omega
    have hgen : ∀ js : List Nat, (∀ j ∈ js, j ≤ t.evalLen ρ L) →
        js.foldr (fun j acc => max (qSize (translateS0 (updateEnv ρ x j) L ψ)) acc) 1 ≤
          (CB + 1) * B ^ EB := by
      intro js; induction js with
      | nil => intro _; exact h1
      | cons j rest ih =>
          intro hm; simp only [List.foldr_cons, Nat.max_le]
          exact ⟨Nat.le_trans (hbB ρ L B hB hρ hL j (hm j List.mem_cons_self))
            (Nat.mul_le_mul_right _ (by omega)),
            ih fun i hi => hm i (List.mem_cons_of_mem _ hi)⟩
    exact hgen _ fun j hj => Nat.le_of_lt (List.mem_range.mp hj)
  have pM := hBdom
  have pm := polyDom_evalLen t
  have pSeq := polyDom_seqSizeSO Γ Δ
  have pBody := polyDom_updateLen Y t
    (polyDom_qSizeSO (.s0 (.bAll x t (.iff (.mem (.var x) Y) ψ))))
  have hdom := polyDom_add
    (polyDom_mul (polyDom_add pm (polyDom_const 1))
      (polyDom_add
        (polyDom_add (polyDom_mul (polyDom_const 16) pM) (polyDom_mul (polyDom_const 8) pSeq))
        (polyDom_add (polyDom_mul (polyDom_const 12) (polyDom_mul pm pM))
          (polyDom_add (polyDom_mul (polyDom_const 12) pm) (polyDom_const 32)))))
    (polyDom_mul pm
      (polyDom_add (polyDom_mul pBody (polyDom_add pM (polyDom_const 2)))
        (polyDom_add pm (polyDom_add pSeq (polyDom_const 2)))))
  refine polyDom_mono hdom fun ρ L => ?_
  let m := t.evalLen ρ L
  let B : Nat → QForm := fun j => translateS0 (updateEnv ρ x j) L ψ
  let body := translateSOForm ρ (updateEnv L Y m) (.s0 (.bAll x t (.iff (.mem (.var x) Y) ψ)))
  have hQF : ∀ j < m, IsQFree (B j) = true := fun j _ => isQFree_translateS0 _ L ψ
  have hlc : lcQ 0 body = true := lcQ_translateSOForm _ _ _
  have hsub_eq : substFVar (substBlockMap Y m B) body =
      qConj ((List.range m).map fun k =>
        .and (.or (.neg (B k)) (B k)) (.or (.neg (B k)) (B k))) := by
    dsimp only [body, translateSOForm, translateS0]
    have ht_eq : t.evalLen ρ (updateEnv L Y m) = m :=
      numTerm_evalLen_updateLen_unused Y m ρ L t hYt
    rw [ht_eq, substFVar_qConj, List.map_map]
    congr 1; apply List.map_congr_left; intro k hk
    have hk_lt : k < m := List.mem_range.mp hk
    dsimp only [Function.comp_def, SigmaB0Form.iff, SigmaB0Form.imp, translateS0, substFVar]
    have hvar : (NumTerm.var x).evalLen (updateEnv ρ x k) (updateEnv L Y m) = k := by
      simp [NumTerm.evalLen, updateEnv]
    simp only [hvar, updateEnv_same, hk_lt, ↓reduceIte, substFVar]
    rw [substBlockMap_same Y m B k hk_lt]
    have hψ_len : translateS0 (updateEnv ρ x k) (updateEnv L Y m) ψ = B k :=
      translateS0_updateLen_unused Y m ψ (updateEnv ρ x k) L hYψ
    have hψ_sub : substFVar (substBlockMap Y m B) (B k) = B k := by
      calc
        substFVar (substBlockMap Y m B) (B k) = substFVar QForm.fvar (B k) :=
          substFVar_congr (B k) fun q hq =>
            substBlockMap_other Y m B q fun j _ hqY => by
              have hf := usesVarQ_translateS0_false Y j ψ (updateEnv ρ x k) L hYψ
              rw [← hqY] at hf; exact Bool.noConfusion (hf.symm.trans hq)
        _ = B k := substFVar_id (B k)
    rw [hψ_len, hψ_sub]
  let hLeaf : ∀ k ∈ List.range m, GStarProof 0 (Γ.map (translateSOForm ρ L))
      (QForm.and (.or (.neg (B k)) (B k)) (.or (.neg (B k)) (B k)) :: Δ.map (translateSOForm ρ L)) :=
    fun k _ =>
      let hor : GStarProof 0 (Γ.map (translateSOForm ρ L))
          (.or (.neg (B k)) (B k) :: Δ.map (translateSOForm ρ L)) :=
        .orR (.neg (B k)) (B k)
          (.negR (B k) (.ax (B k) List.mem_cons_self List.mem_cons_self))
      .andR _ _ hor hor
  let dConj := gStarConjRMap (List.range m)
    (fun k => .and (.or (.neg (B k)) (B k)) (.or (.neg (B k)) (B k))) hLeaf
  let M := (List.range m).foldr (fun j acc => max (qSize (B j)) acc) 1
  have hBM : ∀ j < m, qSize (B j) ≤ M := by
    intro j hj
    have hmem : j ∈ List.range m := List.mem_range.mpr hj
    dsimp only [M]
    generalize List.range m = js at hmem
    induction js with
    | nil => cases hmem
    | cons a rest ih =>
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hmem with rfl | hr
        · exact Nat.le_max_left _ _
        · exact Nat.le_trans (ih hr) (Nat.le_max_right _ _)
  have hex := gStarExBlockR_size (Γ := Γ.map (translateSOForm ρ L))
    (Δ := Δ.map (translateSOForm ρ L)) Y m B body M hBM hlc hQF
    (gStarCastR (congrArg (· :: Δ.map (translateSOForm ρ L)) hsub_eq.symm) dConj)
  simp only [gStarSize_castR] at hex
  let stepB := 16 * M + 7 * seqSize (Γ.map (translateSOForm ρ L)) (Δ.map (translateSOForm ρ L)) + 24
  have hconj := gStarConjRMap_size (Γ := Γ.map (translateSOForm ρ L))
    (Δ := Δ.map (translateSOForm ρ L)) (List.range m)
    (fun k => .and (.or (.neg (B k)) (B k)) (.or (.neg (B k)) (B k))) stepB hLeaf fun k hk => by
      have hkM := hBM k (List.mem_range.mp hk)
      dsimp only [hLeaf, gStarSize, seqSize, qListSize, qSize, stepB]
      omega
  simp only [List.length_range] at hconj
  have hls : qListSize ((List.range m).map
      fun k => QForm.and (.or (.neg (B k)) (B k)) (.or (.neg (B k)) (B k))) ≤
      m * (4 * M + 6) := by
    have hgen : ∀ ks : List Nat, (∀ k ∈ ks, k < m) →
        qListSize (ks.map fun k => QForm.and (.or (.neg (B k)) (B k)) (.or (.neg (B k)) (B k))) ≤
          ks.length * (4 * M + 6) := by
      intro ks; induction ks with
      | nil => intro _; simp [qListSize]
      | cons k rest ih =>
          intro hm
          have hkM := hBM k (hm k List.mem_cons_self)
          have hr := ih fun j hj => hm j (List.mem_cons_of_mem _ hj)
          simp only [List.map_cons, qListSize, qSize, List.length_cons, Nat.add_mul, Nat.one_mul]
          omega
    simpa [List.length_range] using hgen (List.range m) fun k hk => List.mem_range.mp hk
  have hconj' : gStarSize dConj ≤
      (m + 1) * (16 * M + 8 * seqSize (Γ.map (translateSOForm ρ L)) (Δ.map (translateSOForm ρ L)) +
        12 * (m * M) + 12 * m + 32) :=
    Nat.le_trans hconj (Nat.mul_le_mul_left (m + 1) (by dsimp only [stepB]; nlinarith))
  have htot := Nat.le_trans hex (Nat.add_le_add_right hconj' _)
  exact Nat.le_trans htot (Nat.le_of_eq (by dsimp only [m, B, M, body]; ring))

end PNP.SecondOrderPHHierarchy
