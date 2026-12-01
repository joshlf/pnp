import PNP.S12ToG1StarFormulaTrans

/-!
# Quantified Propositional Proof Combinators & Circuit/Bit-Vector Arithmetic Core (`S12ToG1StarArithCore`)

This module builds the reusable `G_0^*` / `G_1^*` proof-theoretic infrastructure needed to compile
first-order `S¹₂` and `T¹₂` sequent derivations into polynomial-size quantified propositional
proofs (`PNP.S12ToG1StarCompiler` and `PNP.S12AndT12ToGProofCompiler`):

1. **Section 1 — `GStarProof` Structural Combinators & Constructive `G_0^*` Completeness:**
   - Rank monotonicity (`gStarMonoRank`), list-subset structural transfer (`gStarSubset`),
     `Π^q_1`-cut (`gStarCutPi1`), additive cut chains (`gStarCutChain`), multi-variable quantifier
     rules (`gStarMultiExL/R`, `gStarMultiAllL/R`), and biconditional congruence across every
     `QForm` connective and quantifier block.
   - Choice-free constructive `G_0^*` completeness (`g0StarOfBoolValid`) over `BoolForm k` schemas
     for constant-arity quantifier-free tautologies (`k ≤ 4`), giving uniform linear-in-`seqSize`
     derivations for all local Boolean gate and bit-slice lemmas.
2. **Section 2 — Tseitin Circuit Proof Engine in `G_0^*` & `G_1^*`:**
   - Polynomial-size `G_1^*` circuit totality (`g1Star_circuit_totality`), continuation-style
     linear-step `G_0^*` circuit determinism & leaf congruence (`g0Star_circuit_congr_elim`,
     `g0Star_circuit_det_elim`), dual Tseitin equivalence (`g1Star_circuitSigma_iff_circuitPi`),
     and polarity equivalence (`g1Star_translate_pol_equiv`) for all `Σ₀ᵇ` formulas.
3. **Section 3 — Bit-Vector Wire Algebra & Circuit Arithmetic Laws in `G_0^*`:**
   - Quantifier-free wire-vector equality (`bvEqAt`) and order (`bvLeAt`), equivalence with
     `addBvEqFlex` / `addBvLeFlex`, order/case axioms (`leZero`, `leRefl`, `leTrans`, `leAntisym`,
     `leTotal`, `halfLe`, `leS0`, `s0LeS1`, `binaryCases`, `minLeLeft/Right`), and bit-vector
     equality congruence for all `PV₁` circuit primitives and `compileFunc` / `compileTerm`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.S12ToG1Star

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.QuantifiedFregeG
open PNP.S12FreeCutElimination
open PNP.KPTStudentTeacherAndT12PLS hiding evalTermPure bitLenTerm bitLen_le_self

/-! ## Section 1: `GStarProof` Structural Combinators & `G_0^*` Boolean Completeness -/

/-- Transport the antecedent list of a `GStarProof` along a propositional equality. -/
def gStarCastL {i : Nat} {Γ₁ Γ₂ Δ : List QForm} (h : Γ₁ = Γ₂) (d : GStarProof i Γ₁ Δ) :
    GStarProof i Γ₂ Δ :=
  h ▸ d

/-- Transport the succedent list of a `GStarProof` along a propositional equality. -/
def gStarCastR {i : Nat} {Γ Δ₁ Δ₂ : List QForm} (h : Δ₁ = Δ₂) (d : GStarProof i Γ Δ₁) :
    GStarProof i Γ Δ₂ :=
  h ▸ d

/-- `gStarCastL` preserves `gStarSize` identically. -/
@[simp] theorem gStarSize_castL {i : Nat} {Γ₁ Γ₂ Δ : List QForm} (h : Γ₁ = Γ₂)
    (d : GStarProof i Γ₁ Δ) : gStarSize (gStarCastL h d) = gStarSize d := by
  subst h; rfl

/-- `gStarCastR` preserves `gStarSize` identically. -/
@[simp] theorem gStarSize_castR {i : Nat} {Γ Δ₁ Δ₂ : List QForm} (h : Δ₁ = Δ₂)
    (d : GStarProof i Γ Δ₁) : gStarSize (gStarCastR h d) = gStarSize d := by
  subst h; rfl

/-- `seqSize` positivity (`1 ≤ seqSize Γ Δ`). -/
theorem seqSize_pos (Γ Δ : List QForm) : 1 ≤ seqSize Γ Δ := by
  simp only [seqSize]; omega

/-- List length is bounded by `qListSize`. -/
theorem length_le_qListSize : ∀ fs : List QForm, fs.length ≤ qListSize fs
  | [] => Nat.le_refl 0
  | f :: rest => by
      have h1 := qSize_pos f
      have h2 := length_le_qListSize rest
      simp only [List.length_cons, qListSize]; omega

/-- Computably split a list around a known member `a ∈ xs` using `DecidableEq`. -/
def splitMem {α : Type} [DecidableEq α] (a : α) :
    (xs : List α) → a ∈ xs → { p : List α × List α // xs = p.1 ++ a :: p.2 }
  | [], h => absurd h List.not_mem_nil
  | x :: rest, h =>
      if heq : x = a then
        ⟨([], rest), by subst heq; rfl⟩
      else
        let hm : a ∈ rest := by
          rcases List.mem_cons.mp h with rfl | h'
          · exact absurd rfl heq
          · exact h'
        let r := splitMem a rest hm
        ⟨(x :: r.1.1, r.1.2), by simp only [List.cons_append]; exact congrArg (List.cons x) r.2⟩

/-- Contract an extra leading copy `a` on the LHS into an existing occurrence `a ∈ Γ`. -/
def gStarContractIntoL {i : Nat} {a : QForm} {Γ Δ : List QForm} (hm : a ∈ Γ)
    (d : GStarProof i (a :: Γ) Δ) : GStarProof i Γ Δ :=
  let sp := splitMem a Γ hm
  let p₁ := sp.1.1
  let p₂ := sp.1.2
  have hEq : Γ = p₁ ++ a :: p₂ := sp.2
  let d1 : GStarProof i (([a] ++ p₁) ++ a :: p₂) Δ := gStarCastL (by simp [hEq]) d
  let d2 : GStarProof i (a :: a :: (p₁ ++ p₂)) Δ :=
    gStarCastL (by simp) (gStarMoveLLeft [a] a p₁ (suf := p₂) d1)
  let d3 : GStarProof i ([] ++ a :: (p₁ ++ p₂)) Δ :=
    gStarCastL (by simp) (.contractL a d2)
  let d4 : GStarProof i (p₁ ++ a :: p₂) Δ :=
    gStarCastL (by simp) (gStarMoveLRight [] a p₁ (suf := p₂) d3)
  gStarCastL hEq.symm d4

/-- Size bound for `gStarContractIntoL`. -/
theorem gStarContractIntoL_size {i : Nat} {a : QForm} {Γ Δ : List QForm} (hm : a ∈ Γ)
    (d : GStarProof i (a :: Γ) Δ) :
    gStarSize (gStarContractIntoL hm d) ≤
      gStarSize d + (2 * Γ.length + 1) * seqSize (a :: Γ) Δ := by
  dsimp only [gStarContractIntoL]
  set sp := splitMem a Γ hm
  set p₁ := sp.1.1
  set p₂ := sp.1.2
  have hEq : Γ = p₁ ++ a :: p₂ := sp.2
  set d1 : GStarProof i (([a] ++ p₁) ++ a :: p₂) Δ := gStarCastL (by simp [hEq]) d
  set d2 : GStarProof i (a :: a :: (p₁ ++ p₂)) Δ :=
    gStarCastL (by simp) (gStarMoveLLeft [a] a p₁ (suf := p₂) d1)
  set d3 : GStarProof i ([] ++ a :: (p₁ ++ p₂)) Δ :=
    gStarCastL (by simp) (.contractL a d2)
  have hLen : p₁.length ≤ Γ.length := by
    rw [hEq, List.length_append, List.length_cons]; omega
  have hS1 : seqSize ([a] ++ p₁ ++ [a] ++ p₂) Δ = seqSize (a :: Γ) Δ := by
    rw [hEq]; simp only [seqSize, qListSize_append, qListSize]; omega
  have hS2 : seqSize ([] ++ p₁ ++ [a] ++ p₂) Δ ≤ seqSize (a :: Γ) Δ := by
    rw [hEq]; simp only [seqSize, qListSize_append, qListSize, List.nil_append]; omega
  have hS3 : seqSize (a :: (p₁ ++ p₂)) Δ ≤ seqSize (a :: Γ) Δ := by
    rw [hEq]; simp only [seqSize, qListSize_append, qListSize]; omega
  have hm1 := gStarMoveLLeft_size [a] a p₁ (suf := p₂) d1
  have hm2 := gStarMoveLRight_size [] a p₁ (suf := p₂) d3
  have hd1 : gStarSize d1 = gStarSize d := gStarSize_castL _ d
  have hd2 : gStarSize d2 = gStarSize (gStarMoveLLeft [a] a p₁ (suf := p₂) d1) :=
    gStarSize_castL _ _
  have hd3 : gStarSize d3 = seqSize (a :: (p₁ ++ p₂)) Δ + gStarSize d2 := by
    dsimp only [d3]; rw [gStarSize_castL]; rfl
  rw [gStarSize_castL, gStarSize_castL]
  change gStarSize (gStarMoveLRight [] a p₁ (suf := p₂) d3) ≤ _
  rw [hS1] at hm1
  have h2le : p₁.length * seqSize ([] ++ p₁ ++ [a] ++ p₂) Δ ≤ p₁.length * seqSize (a :: Γ) Δ :=
    Nat.mul_le_mul_left _ hS2
  have hMulLen : 2 * (p₁.length * seqSize (a :: Γ) Δ) ≤ 2 * Γ.length * seqSize (a :: Γ) Δ := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  simp only [Nat.add_mul, Nat.one_mul] at hMulLen ⊢
  omega

/-- Contract an extra leading copy `a` on the RHS into an existing occurrence `a ∈ Δ`. -/
def gStarContractIntoR {i : Nat} {a : QForm} {Γ Δ : List QForm} (hm : a ∈ Δ)
    (d : GStarProof i Γ (a :: Δ)) : GStarProof i Γ Δ :=
  let sp := splitMem a Δ hm
  let p₁ := sp.1.1
  let p₂ := sp.1.2
  have hEq : Δ = p₁ ++ a :: p₂ := sp.2
  let d1 : GStarProof i Γ (([a] ++ p₁) ++ a :: p₂) := gStarCastR (by simp [hEq]) d
  let d2 : GStarProof i Γ (a :: a :: (p₁ ++ p₂)) :=
    gStarCastR (by simp) (gStarMoveRLeft [a] a p₁ (suf := p₂) d1)
  let d3 : GStarProof i Γ ([] ++ a :: (p₁ ++ p₂)) :=
    gStarCastR (by simp) (.contractR a d2)
  let d4 : GStarProof i Γ (p₁ ++ a :: p₂) :=
    gStarCastR (by simp) (gStarMoveRRight [] a p₁ (suf := p₂) d3)
  gStarCastR hEq.symm d4

/-- Size bound for `gStarContractIntoR`. -/
theorem gStarContractIntoR_size {i : Nat} {a : QForm} {Γ Δ : List QForm} (hm : a ∈ Δ)
    (d : GStarProof i Γ (a :: Δ)) :
    gStarSize (gStarContractIntoR hm d) ≤
      gStarSize d + (2 * Δ.length + 1) * seqSize Γ (a :: Δ) := by
  dsimp only [gStarContractIntoR]
  set sp := splitMem a Δ hm
  set p₁ := sp.1.1
  set p₂ := sp.1.2
  have hEq : Δ = p₁ ++ a :: p₂ := sp.2
  set d1 : GStarProof i Γ (([a] ++ p₁) ++ a :: p₂) := gStarCastR (by simp [hEq]) d
  set d2 : GStarProof i Γ (a :: a :: (p₁ ++ p₂)) :=
    gStarCastR (by simp) (gStarMoveRLeft [a] a p₁ (suf := p₂) d1)
  set d3 : GStarProof i Γ ([] ++ a :: (p₁ ++ p₂)) :=
    gStarCastR (by simp) (.contractR a d2)
  have hLen : p₁.length ≤ Δ.length := by
    rw [hEq, List.length_append, List.length_cons]; omega
  have hS1 : seqSize Γ ([a] ++ p₁ ++ [a] ++ p₂) = seqSize Γ (a :: Δ) := by
    rw [hEq]; simp only [seqSize, qListSize_append, qListSize]; omega
  have hS2 : seqSize Γ ([] ++ p₁ ++ [a] ++ p₂) ≤ seqSize Γ (a :: Δ) := by
    rw [hEq]; simp only [seqSize, qListSize_append, qListSize, List.nil_append]; omega
  have hS3 : seqSize Γ (a :: (p₁ ++ p₂)) ≤ seqSize Γ (a :: Δ) := by
    rw [hEq]; simp only [seqSize, qListSize_append, qListSize]; omega
  have hm1 := gStarMoveRLeft_size [a] a p₁ (suf := p₂) d1
  have hm2 := gStarMoveRRight_size [] a p₁ (suf := p₂) d3
  have hd1 : gStarSize d1 = gStarSize d := gStarSize_castR _ d
  have hd2 : gStarSize d2 = gStarSize (gStarMoveRLeft [a] a p₁ (suf := p₂) d1) :=
    gStarSize_castR _ _
  have hd3 : gStarSize d3 = seqSize Γ (a :: (p₁ ++ p₂)) + gStarSize d2 := by
    dsimp only [d3]; rw [gStarSize_castR]; rfl
  rw [gStarSize_castR, gStarSize_castR]
  change gStarSize (gStarMoveRRight [] a p₁ (suf := p₂) d3) ≤ _
  rw [hS1] at hm1
  have h2le : p₁.length * seqSize Γ ([] ++ p₁ ++ [a] ++ p₂) ≤ p₁.length * seqSize Γ (a :: Δ) :=
    Nat.mul_le_mul_left _ hS2
  have hMulLen : 2 * (p₁.length * seqSize Γ (a :: Δ)) ≤ 2 * Δ.length * seqSize Γ (a :: Δ) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  simp only [Nat.add_mul, Nat.one_mul] at hMulLen ⊢
  omega

/-- Eliminate a prefix `extra` from the LHS when every element of `extra` already occurs in `Γ`. -/
def gStarAbsorbPrefixL {i : Nat} : (extra : List QForm) → {Γ Δ : List QForm} →
    (∀ a ∈ extra, a ∈ Γ) → GStarProof i (extra ++ Γ) Δ → GStarProof i Γ Δ
  | [], _, _, _, d => d
  | a :: rest, Γ, _, hsub, d =>
      let hm : a ∈ rest ++ Γ := List.mem_append_right rest (hsub a List.mem_cons_self)
      let d1 := gStarContractIntoL hm d
      gStarAbsorbPrefixL rest (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) d1

/-- Size bound for `gStarAbsorbPrefixL`. -/
theorem gStarAbsorbPrefixL_size {i : Nat} :
    ∀ (extra : List QForm) {Γ Δ : List QForm} (hsub : ∀ a ∈ extra, a ∈ Γ)
      (d : GStarProof i (extra ++ Γ) Δ),
      gStarSize (gStarAbsorbPrefixL extra hsub d) ≤
        gStarSize d + extra.length * (2 * (extra.length + Γ.length) + 1) * seqSize (extra ++ Γ) Δ
  | [], _, _, _, d => by
      simp only [gStarAbsorbPrefixL, List.length_nil, Nat.zero_mul, Nat.add_zero]
      exact Nat.le_refl _
  | a :: rest, Γ, Δ, hsub, d => by
      dsimp only [gStarAbsorbPrefixL]
      have h1 := gStarContractIntoL_size (List.mem_append_right rest (hsub a List.mem_cons_self)) d
      have h2 := gStarAbsorbPrefixL_size rest (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
        (gStarContractIntoL (List.mem_append_right rest (hsub a List.mem_cons_self)) d)
      have hS : seqSize (rest ++ Γ) Δ ≤ seqSize ((a :: rest) ++ Γ) Δ := by
        simp only [seqSize, List.cons_append, qListSize]; omega
      have hL1 : 2 * (rest ++ Γ).length + 1 ≤ 2 * ((a :: rest).length + Γ.length) + 1 := by
        simp only [List.length_append, List.length_cons]; omega
      have hL2 : 2 * (rest.length + Γ.length) + 1 ≤ 2 * ((a :: rest).length + Γ.length) + 1 := by
        simp only [List.length_cons]; omega
      have h1' : gStarSize (gStarContractIntoL (List.mem_append_right rest (hsub a List.mem_cons_self)) d) ≤
          gStarSize d + (2 * ((a :: rest).length + Γ.length) + 1) * seqSize ((a :: rest) ++ Γ) Δ :=
        Nat.le_trans h1 (Nat.add_le_add_left (Nat.mul_le_mul_right _ hL1) _)
      have h2' : rest.length * (2 * (rest.length + Γ.length) + 1) * seqSize (rest ++ Γ) Δ ≤
          rest.length * (2 * ((a :: rest).length + Γ.length) + 1) * seqSize ((a :: rest) ++ Γ) Δ :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hL2) hS
      have hStep : (rest.length + 1) * (2 * ((a :: rest).length + Γ.length) + 1) *
            seqSize ((a :: rest) ++ Γ) Δ =
          rest.length * (2 * ((a :: rest).length + Γ.length) + 1) * seqSize ((a :: rest) ++ Γ) Δ +
            (2 * ((a :: rest).length + Γ.length) + 1) * seqSize ((a :: rest) ++ Γ) Δ := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      simp only [List.length_cons] at h1' h2' hStep ⊢
      omega

/-- Eliminate a prefix `extra` from the RHS when every element of `extra` already occurs in `Δ`. -/
def gStarAbsorbPrefixR {i : Nat} : (extra : List QForm) → {Γ Δ : List QForm} →
    (∀ a ∈ extra, a ∈ Δ) → GStarProof i Γ (extra ++ Δ) → GStarProof i Γ Δ
  | [], _, _, _, d => d
  | a :: rest, _, Δ, hsub, d =>
      let hm : a ∈ rest ++ Δ := List.mem_append_right rest (hsub a List.mem_cons_self)
      let d1 := gStarContractIntoR hm d
      gStarAbsorbPrefixR rest (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) d1

/-- Size bound for `gStarAbsorbPrefixR`. -/
theorem gStarAbsorbPrefixR_size {i : Nat} :
    ∀ (extra : List QForm) {Γ Δ : List QForm} (hsub : ∀ a ∈ extra, a ∈ Δ)
      (d : GStarProof i Γ (extra ++ Δ)),
      gStarSize (gStarAbsorbPrefixR extra hsub d) ≤
        gStarSize d + extra.length * (2 * (extra.length + Δ.length) + 1) * seqSize Γ (extra ++ Δ)
  | [], _, _, _, d => by
      simp only [gStarAbsorbPrefixR, List.length_nil, Nat.zero_mul, Nat.add_zero]
      exact Nat.le_refl _
  | a :: rest, Γ, Δ, hsub, d => by
      dsimp only [gStarAbsorbPrefixR]
      have h1 := gStarContractIntoR_size (List.mem_append_right rest (hsub a List.mem_cons_self)) d
      have h2 := gStarAbsorbPrefixR_size rest (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
        (gStarContractIntoR (List.mem_append_right rest (hsub a List.mem_cons_self)) d)
      have hS : seqSize Γ (rest ++ Δ) ≤ seqSize Γ ((a :: rest) ++ Δ) := by
        simp only [seqSize, List.cons_append, qListSize]; omega
      have hL1 : 2 * (rest ++ Δ).length + 1 ≤ 2 * ((a :: rest).length + Δ.length) + 1 := by
        simp only [List.length_append, List.length_cons]; omega
      have hL2 : 2 * (rest.length + Δ.length) + 1 ≤ 2 * ((a :: rest).length + Δ.length) + 1 := by
        simp only [List.length_cons]; omega
      have h1' : gStarSize (gStarContractIntoR (List.mem_append_right rest (hsub a List.mem_cons_self)) d) ≤
          gStarSize d + (2 * ((a :: rest).length + Δ.length) + 1) * seqSize Γ ((a :: rest) ++ Δ) :=
        Nat.le_trans h1 (Nat.add_le_add_left (Nat.mul_le_mul_right _ hL1) _)
      have h2' : rest.length * (2 * (rest.length + Δ.length) + 1) * seqSize Γ (rest ++ Δ) ≤
          rest.length * (2 * ((a :: rest).length + Δ.length) + 1) * seqSize Γ ((a :: rest) ++ Δ) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hL2) hS
      have hStep : (rest.length + 1) * (2 * ((a :: rest).length + Δ.length) + 1) *
            seqSize Γ ((a :: rest) ++ Δ) =
          rest.length * (2 * ((a :: rest).length + Δ.length) + 1) * seqSize Γ ((a :: rest) ++ Δ) +
            (2 * ((a :: rest).length + Δ.length) + 1) * seqSize Γ ((a :: rest) ++ Δ) := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      simp only [List.length_cons] at h1' h2' hStep ⊢
      omega

/-- Swap two appended blocks `A ++ B` to `B ++ A` on the LHS using `gStarMoveLRight`. -/
def gStarSwapBlocksL {i : Nat} : (A : List QForm) → {B Δ : List QForm} →
    GStarProof i (A ++ B) Δ → GStarProof i (B ++ A) Δ
  | [], _, _, d => gStarCastL (by simp) d
  | a :: rest, B, Δ, d =>
      let d1 : GStarProof i ([] ++ a :: ((rest ++ B) ++ [])) Δ := gStarCastL (by simp) d
      let d2 : GStarProof i (rest ++ (B ++ [a])) Δ :=
        gStarCastL (by simp [List.append_assoc]) (gStarMoveLRight [] a (rest ++ B) (suf := []) d1)
      gStarCastL (by simp [List.append_assoc]) (gStarSwapBlocksL rest d2)

/-- Size bound for `gStarSwapBlocksL`. -/
theorem gStarSwapBlocksL_size {i : Nat} :
    ∀ (A : List QForm) {B Δ : List QForm} (d : GStarProof i (A ++ B) Δ),
      gStarSize (gStarSwapBlocksL A d) ≤
        gStarSize d + A.length * (A.length + B.length) * seqSize (A ++ B) Δ
  | [], _, _, d => by
      simp only [gStarSwapBlocksL, gStarSize_castL, List.length_nil, Nat.zero_mul, Nat.add_zero]
      exact Nat.le_refl _
  | a :: rest, B, Δ, d => by
      dsimp only [gStarSwapBlocksL]
      set d1 : GStarProof i ([] ++ a :: ((rest ++ B) ++ [])) Δ := gStarCastL (by simp) d
      have h1 := gStarMoveLRight_size [] a (rest ++ B) (suf := []) d1
      set d2 : GStarProof i (rest ++ (B ++ [a])) Δ :=
        gStarCastL (by simp [List.append_assoc]) (gStarMoveLRight [] a (rest ++ B) (suf := []) d1)
      have h2 := gStarSwapBlocksL_size rest (B := B ++ [a]) d2
      have hS1 : seqSize ([] ++ (rest ++ B) ++ [a] ++ []) Δ = seqSize ((a :: rest) ++ B) Δ := by
        simp only [seqSize, qListSize_append, qListSize, List.cons_append, List.nil_append]; omega
      have hS2 : seqSize (rest ++ (B ++ [a])) Δ = seqSize ((a :: rest) ++ B) Δ := by
        simp only [seqSize, qListSize_append, qListSize, List.cons_append]; omega
      have hd1 : gStarSize d1 = gStarSize d := gStarSize_castL _ d
      have hd2 : gStarSize d2 = gStarSize (gStarMoveLRight [] a (rest ++ B) (suf := []) d1) :=
        gStarSize_castL _ _
      rw [gStarSize_castL]
      rw [hS1] at h1; rw [hS2] at h2
      have hL1 : (rest ++ B).length ≤ (a :: rest).length + B.length := by
        simp only [List.length_append, List.length_cons]; omega
      have hL2 : rest.length + (B ++ [a]).length = (a :: rest).length + B.length := by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
      rw [hL2] at h2
      have h1' : gStarSize d2 ≤
          gStarSize d + ((a :: rest).length + B.length) * seqSize ((a :: rest) ++ B) Δ := by
        rw [hd2]
        exact Nat.le_trans h1 (by rw [hd1]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hL1) _)
      have hStep : (rest.length + 1) * ((a :: rest).length + B.length) *
            seqSize ((a :: rest) ++ B) Δ =
          rest.length * ((a :: rest).length + B.length) * seqSize ((a :: rest) ++ B) Δ +
            ((a :: rest).length + B.length) * seqSize ((a :: rest) ++ B) Δ := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      simp only [List.length_cons] at h1' h2 hStep ⊢
      omega

/-- Swap two appended blocks `A ++ B` to `B ++ A` on the RHS using `gStarMoveRRight`. -/
def gStarSwapBlocksR {i : Nat} : (A : List QForm) → {Γ B : List QForm} →
    GStarProof i Γ (A ++ B) → GStarProof i Γ (B ++ A)
  | [], _, _, d => gStarCastR (by simp) d
  | a :: rest, Γ, B, d =>
      let d1 : GStarProof i Γ ([] ++ a :: ((rest ++ B) ++ [])) := gStarCastR (by simp) d
      let d2 : GStarProof i Γ (rest ++ (B ++ [a])) :=
        gStarCastR (by simp [List.append_assoc]) (gStarMoveRRight [] a (rest ++ B) (suf := []) d1)
      gStarCastR (by simp [List.append_assoc]) (gStarSwapBlocksR rest d2)

/-- Size bound for `gStarSwapBlocksR`. -/
theorem gStarSwapBlocksR_size {i : Nat} :
    ∀ (A : List QForm) {Γ B : List QForm} (d : GStarProof i Γ (A ++ B)),
      gStarSize (gStarSwapBlocksR A d) ≤
        gStarSize d + A.length * (A.length + B.length) * seqSize Γ (A ++ B)
  | [], _, _, d => by
      simp only [gStarSwapBlocksR, gStarSize_castR, List.length_nil, Nat.zero_mul, Nat.add_zero]
      exact Nat.le_refl _
  | a :: rest, Γ, B, d => by
      dsimp only [gStarSwapBlocksR]
      set d1 : GStarProof i Γ ([] ++ a :: ((rest ++ B) ++ [])) := gStarCastR (by simp) d
      have h1 := gStarMoveRRight_size [] a (rest ++ B) (suf := []) d1
      set d2 : GStarProof i Γ (rest ++ (B ++ [a])) :=
        gStarCastR (by simp [List.append_assoc]) (gStarMoveRRight [] a (rest ++ B) (suf := []) d1)
      have h2 := gStarSwapBlocksR_size rest (B := B ++ [a]) d2
      have hS1 : seqSize Γ ([] ++ (rest ++ B) ++ [a] ++ []) = seqSize Γ ((a :: rest) ++ B) := by
        simp only [seqSize, qListSize_append, qListSize, List.cons_append, List.nil_append]; omega
      have hS2 : seqSize Γ (rest ++ (B ++ [a])) = seqSize Γ ((a :: rest) ++ B) := by
        simp only [seqSize, qListSize_append, qListSize, List.cons_append]; omega
      have hd1 : gStarSize d1 = gStarSize d := gStarSize_castR _ d
      have hd2 : gStarSize d2 = gStarSize (gStarMoveRRight [] a (rest ++ B) (suf := []) d1) :=
        gStarSize_castR _ _
      rw [gStarSize_castR]
      rw [hS1] at h1; rw [hS2] at h2
      have hL1 : (rest ++ B).length ≤ (a :: rest).length + B.length := by
        simp only [List.length_append, List.length_cons]; omega
      have hL2 : rest.length + (B ++ [a]).length = (a :: rest).length + B.length := by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
      rw [hL2] at h2
      have h1' : gStarSize d2 ≤
          gStarSize d + ((a :: rest).length + B.length) * seqSize Γ ((a :: rest) ++ B) := by
        rw [hd2]
        exact Nat.le_trans h1 (by rw [hd1]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hL1) _)
      have hStep : (rest.length + 1) * ((a :: rest).length + B.length) *
            seqSize Γ ((a :: rest) ++ B) =
          rest.length * ((a :: rest).length + B.length) * seqSize Γ ((a :: rest) ++ B) +
            ((a :: rest).length + B.length) * seqSize Γ ((a :: rest) ++ B) := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      simp only [List.length_cons] at h1' h2 hStep ⊢
      omega

/-- **General Structural Subset Transfer (`gStarSubset`):**
Any `G_i^*` proof of `Γ₁ ⊢ Δ₁` lifts to `Γ₂ ⊢ Δ₂` whenever `Γ₁ ⊆ Γ₂` and `Δ₁ ⊆ Δ₂`, using only
weakening, exchange, and contraction (zero cuts; works at every rank `i ≥ 0`). -/
def gStarSubset {i : Nat} {Γ₁ Γ₂ Δ₁ Δ₂ : List QForm}
    (hL : ∀ a ∈ Γ₁, a ∈ Γ₂) (hR : ∀ b ∈ Δ₁, b ∈ Δ₂)
    (d : GStarProof i Γ₁ Δ₁) : GStarProof i Γ₂ Δ₂ :=
  let d1 : GStarProof i (Γ₂ ++ Γ₁) Δ₁ := gStarWeakenLList Γ₂ d
  let d2 : GStarProof i (Γ₁ ++ Γ₂) Δ₁ := gStarSwapBlocksL Γ₂ d1
  let d3 : GStarProof i Γ₂ Δ₁ := gStarAbsorbPrefixL Γ₁ hL d2
  let d4 : GStarProof i Γ₂ (Δ₂ ++ Δ₁) := gStarWeakenRList Δ₂ d3
  let d5 : GStarProof i Γ₂ (Δ₁ ++ Δ₂) := gStarSwapBlocksR Δ₂ d4
  gStarAbsorbPrefixR Δ₁ hR d5

/-- Polynomial size bound for `gStarSubset`: additive overhead `O((|Γ₁|+|Γ₂|+|Δ₁|+|Δ₂|)² · seqSize)`. -/
theorem gStarSubset_size {i : Nat} {Γ₁ Γ₂ Δ₁ Δ₂ : List QForm}
    (hL : ∀ a ∈ Γ₁, a ∈ Γ₂) (hR : ∀ b ∈ Δ₁, b ∈ Δ₂)
    (d : GStarProof i Γ₁ Δ₁) :
    gStarSize (gStarSubset hL hR d) ≤
      gStarSize d +
        4 * (Γ₁.length + Γ₂.length + Δ₁.length + Δ₂.length + 1) ^ 2 *
          (seqSize Γ₁ Δ₁ + seqSize Γ₂ Δ₂) := by
  dsimp only [gStarSubset]
  set d1 := gStarWeakenLList Γ₂ d
  set d2 := gStarSwapBlocksL Γ₂ d1
  set d3 := gStarAbsorbPrefixL Γ₁ hL d2
  set d4 := gStarWeakenRList Δ₂ d3
  set d5 := gStarSwapBlocksR Δ₂ d4
  have h1 : gStarSize d1 ≤ gStarSize d + Γ₂.length * (qListSize Γ₂ + seqSize Γ₁ Δ₁) :=
    gStarWeakenLList_size Γ₂ d
  have h2 : gStarSize d2 ≤ gStarSize d1 + Γ₂.length * (Γ₂.length + Γ₁.length) * seqSize (Γ₂ ++ Γ₁) Δ₁ :=
    gStarSwapBlocksL_size Γ₂ d1
  have h3 : gStarSize d3 ≤ gStarSize d2 + Γ₁.length * (2 * (Γ₁.length + Γ₂.length) + 1) * seqSize (Γ₁ ++ Γ₂) Δ₁ :=
    gStarAbsorbPrefixL_size Γ₁ hL d2
  have h4 : gStarSize d4 ≤ gStarSize d3 + Δ₂.length * (qListSize Δ₂ + seqSize Γ₂ Δ₁) :=
    gStarWeakenRList_size Δ₂ d3
  have h5 : gStarSize d5 ≤ gStarSize d4 + Δ₂.length * (Δ₂.length + Δ₁.length) * seqSize Γ₂ (Δ₂ ++ Δ₁) :=
    gStarSwapBlocksR_size Δ₂ d4
  have h6 := gStarAbsorbPrefixR_size Δ₁ hR d5
  set N := Γ₁.length + Γ₂.length + Δ₁.length + Δ₂.length + 1
  set S := seqSize Γ₁ Δ₁ + seqSize Γ₂ Δ₂
  have hS1 : qListSize Γ₂ + seqSize Γ₁ Δ₁ ≤ S := by simp only [S, seqSize]; omega
  have hS2 : seqSize (Γ₂ ++ Γ₁) Δ₁ ≤ S := by simp only [S, seqSize, qListSize_append]; omega
  have hS3 : seqSize (Γ₁ ++ Γ₂) Δ₁ ≤ S := by simp only [S, seqSize, qListSize_append]; omega
  have hS4 : qListSize Δ₂ + seqSize Γ₂ Δ₁ ≤ S := by simp only [S, seqSize]; omega
  have hS5 : seqSize Γ₂ (Δ₂ ++ Δ₁) ≤ S := by simp only [S, seqSize, qListSize_append]; omega
  have hS6 : seqSize Γ₂ (Δ₁ ++ Δ₂) ≤ S := by simp only [S, seqSize, qListSize_append]; omega
  have hN1 : 1 ≤ N := by simp only [N]; omega
  have hsq : N ^ 2 = N * N := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  have hp1' : N * S ≤ N * N * S := Nat.mul_le_mul_right S (Nat.le_mul_of_pos_right N hN1)
  have hp36 : Γ₁.length * (2 * (Γ₁.length + Γ₂.length) + 1) * seqSize (Γ₁ ++ Γ₂) Δ₁ +
      Δ₁.length * (2 * (Δ₁.length + Δ₂.length) + 1) * seqSize Γ₂ (Δ₁ ++ Δ₂) ≤
      2 * (N * N) * S := by
    have h2a : 2 * (Γ₁.length + Γ₂.length) + 1 ≤ 2 * N := by simp only [N]; omega
    have h2b : 2 * (Δ₁.length + Δ₂.length) + 1 ≤ 2 * N := by simp only [N]; omega
    have hA := Nat.mul_le_mul (Nat.mul_le_mul_left Γ₁.length h2a) hS3
    have hB := Nat.mul_le_mul (Nat.mul_le_mul_left Δ₁.length h2b) hS6
    have hSum : Γ₁.length * (2 * N) * S + Δ₁.length * (2 * N) * S =
        (Γ₁.length + Δ₁.length) * (2 * N) * S := by
      rw [← Nat.add_mul, ← Nat.add_mul]
    have hLe : (Γ₁.length + Δ₁.length) * (2 * N) * S ≤ N * (2 * N) * S :=
      Nat.mul_le_mul_right S (Nat.mul_le_mul_right (2 * N) (by simp only [N]; omega))
    have hc : N * (2 * N) = 2 * (N * N) := by rw [Nat.mul_left_comm]
    rw [hc] at hLe
    omega
  have hp14 : Γ₂.length * (qListSize Γ₂ + seqSize Γ₁ Δ₁) +
      Δ₂.length * (qListSize Δ₂ + seqSize Γ₂ Δ₁) ≤ N * N * S := by
    have hA := Nat.mul_le_mul_left Γ₂.length hS1
    have hB := Nat.mul_le_mul_left Δ₂.length hS4
    have hSum : Γ₂.length * S + Δ₂.length * S = (Γ₂.length + Δ₂.length) * S := (Nat.add_mul ..).symm
    have hLe : (Γ₂.length + Δ₂.length) * S ≤ N * S := Nat.mul_le_mul_right S (by simp only [N]; omega)
    omega
  have hp25 : Γ₂.length * (Γ₂.length + Γ₁.length) * seqSize (Γ₂ ++ Γ₁) Δ₁ +
      Δ₂.length * (Δ₂.length + Δ₁.length) * seqSize Γ₂ (Δ₂ ++ Δ₁) ≤ N * N * S := by
    have hA := Nat.mul_le_mul (Nat.mul_le_mul_left Γ₂.length (by simp only [N]; omega : Γ₂.length + Γ₁.length ≤ N)) hS2
    have hB := Nat.mul_le_mul (Nat.mul_le_mul_left Δ₂.length (by simp only [N]; omega : Δ₂.length + Δ₁.length ≤ N)) hS5
    have hSum : Γ₂.length * N * S + Δ₂.length * N * S = (Γ₂.length + Δ₂.length) * N * S := by
      rw [← Nat.add_mul, ← Nat.add_mul]
    have hLe : (Γ₂.length + Δ₂.length) * N * S ≤ N * N * S :=
      Nat.mul_le_mul_right S (Nat.mul_le_mul_right N (by simp only [N]; omega))
    omega
  have h4eq : 4 * (N * N) * S = 2 * (N * N) * S + N * N * S + N * N * S := by
    have : 2 * (N * N) + N * N + N * N = 4 * (N * N) := by omega
    rw [← Nat.add_mul, ← Nat.add_mul, this]
  rw [hsq, h4eq]
  omega

/-- Derived `Π^q_i`-cut in `G_i^*` via `.cut (.neg A)` (since `IsSigmaQ i (.neg A) = IsPiQ i A`). -/
def gStarCutPi {i : Nat} {Γ Δ : List QForm} (A : QForm) (hPi : IsPiQ i A = true)
    (d₁ : GStarProof i Γ (A :: Δ)) (d₂ : GStarProof i (A :: Γ) Δ) : GStarProof i Γ Δ :=
  .cut (.neg A) (by simpa only [isSigmaQ_neg] using hPi) (.negR A d₂) (.negL A d₁)

/-- Exact size formula for `gStarCutPi`. -/
theorem gStarCutPi_size {i : Nat} {Γ Δ : List QForm} (A : QForm) (hPi : IsPiQ i A = true)
    (d₁ : GStarProof i Γ (A :: Δ)) (d₂ : GStarProof i (A :: Γ) Δ) :
    gStarSize (gStarCutPi A hPi d₁ d₂) =
      gStarSize d₁ + gStarSize d₂ + 3 * seqSize Γ Δ + 2 * qSize A + 2 := by
  simp only [gStarCutPi, gStarSize, seqSize, qListSize, qSize]; omega

/-- Derived quantifier-free cut in `G_i^*` (valid for every `i ≥ 0`). -/
def gStarCutQFree {i : Nat} {Γ Δ : List QForm} (A : QForm) (hQF : IsQFree A = true)
    (d₁ : GStarProof i Γ (A :: Δ)) (d₂ : GStarProof i (A :: Γ) Δ) : GStarProof i Γ Δ :=
  .cut A (isSigmaQ_of_isQFree i hQF) d₁ d₂

/-- Exact size formula for `gStarCutQFree`. -/
theorem gStarCutQFree_size {i : Nat} {Γ Δ : List QForm} (A : QForm) (hQF : IsQFree A = true)
    (d₁ : GStarProof i Γ (A :: Δ)) (d₂ : GStarProof i (A :: Γ) Δ) :
    gStarSize (gStarCutQFree A hQF d₁ d₂) = gStarSize d₁ + gStarSize d₂ + seqSize Γ Δ := by
  simp only [gStarCutQFree, gStarSize]; omega

/-- Additive `Σ^q_i`-cut chain: given `Γ, F 0 ⊢ F 1, Δ`, ..., `Γ, F (n-1) ⊢ F n, Δ`, derive
`Γ, F 0 ⊢ F n, Δ` in strictly additive size (zero exponential blowup). -/
def gStarCutChain {i : Nat} {Γ Δ : List QForm} (F : Nat → QForm)
    (hSig : ∀ k, IsSigmaQ i (F k) = true) :
    (n : Nat) → (∀ k < n, GStarProof i (F k :: Γ) (F (k + 1) :: Δ)) →
    GStarProof i (F 0 :: Γ) (F n :: Δ)
  | 0, _ => .ax (F 0) List.mem_cons_self List.mem_cons_self
  | n + 1, steps =>
      let prev := gStarCutChain F hSig n (fun k hk => steps k (Nat.lt_succ_of_lt hk))
      let step := steps n (Nat.lt_succ_self n)
      let p1 : GStarProof i (F 0 :: Γ) (F n :: F (n + 1) :: Δ) :=
        .exchangeR (Δ₁ := []) (F (n + 1)) (F n) (.weakenR (F (n + 1)) prev)
      let p2 : GStarProof i (F n :: F 0 :: Γ) (F (n + 1) :: Δ) :=
        .exchangeL (Γ₁ := []) (F 0) (F n) (.weakenL (F 0) step)
      .cut (F n) (hSig n) p1 p2

/-- Uniform additive size bound for `gStarCutChain`. -/
theorem gStarCutChain_size {i : Nat} {Γ Δ : List QForm} (F : Nat → QForm)
    (hSig : ∀ k, IsSigmaQ i (F k) = true) (B S : Nat) :
    ∀ (n : Nat) (steps : ∀ k < n, GStarProof i (F k :: Γ) (F (k + 1) :: Δ)),
      (∀ k ≤ n, qSize (F k) ≤ S) →
      (∀ k (hk : k < n), gStarSize (steps k hk) ≤ B) →
      gStarSize (gStarCutChain F hSig n steps) ≤
        n * (B + 5 * (seqSize Γ Δ + 3 * S)) + (seqSize Γ Δ + 2 * S)
  | 0, _, hF, _ => by
      have h0 := hF 0 (Nat.le_refl 0)
      simp only [gStarCutChain, gStarSize, seqSize, qListSize, Nat.zero_mul, Nat.zero_add]
      omega
  | n + 1, steps, hF, hB => by
      dsimp only [gStarCutChain]
      have ih := gStarCutChain_size F hSig B S n
        (fun k hk => steps k (Nat.lt_succ_of_lt hk))
        (fun k hk => hF k (Nat.le_succ_of_le hk))
        (fun k hk => hB k (Nat.lt_succ_of_lt hk))
      have hs := hB n (Nat.lt_succ_self n)
      have h0 := hF 0 (Nat.zero_le _)
      have hn := hF n (Nat.le_succ n)
      have hn1 := hF (n + 1) (Nat.le_refl _)
      simp only [gStarSize, seqSize, qListSize, List.nil_append, Nat.add_mul, Nat.one_mul] at ih ⊢
      omega

/-- Biconditional symmetry `qIff A B :: Γ ⊢ qIff B A :: Δ`. -/
def gStarIffSymm {i : Nat} (Γ Δ : List QForm) (A B : QForm) :
    GStarProof i (qIff A B :: Γ) (qIff B A :: Δ) :=
  .andL (.imp A B) (.imp B A)
    (.andR (.imp B A) (.imp A B)
      (.ax (.imp B A) (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
      (.ax (.imp A B) List.mem_cons_self List.mem_cons_self))

/-- Biconditional modus ponens `qIff A B :: A :: Γ ⊢ B :: Δ`. -/
def gStarIffMP {i : Nat} (Γ Δ : List QForm) (A B : QForm) :
    GStarProof i (qIff A B :: A :: Γ) (B :: Δ) :=
  .andL (.imp A B) (.imp B A)
    (.impL A B
      (.ax A (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
      (.ax B List.mem_cons_self List.mem_cons_self))

/-- Biconditional reverse modus ponens `qIff A B :: B :: Γ ⊢ A :: Δ`. -/
def gStarIffMPR {i : Nat} (Γ Δ : List QForm) (A B : QForm) :
    GStarProof i (qIff A B :: B :: Γ) (A :: Δ) :=
  .andL (.imp A B) (.imp B A)
    (.exchangeL (Γ₁ := []) (.imp B A) (.imp A B)
      (.impL B A
        (.ax B (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
        (.ax A List.mem_cons_self List.mem_cons_self)))

/-- Biconditional transitivity `qIff A B :: qIff B C :: Γ ⊢ qIff A C :: Δ`. -/
def gStarIffTrans {i : Nat} (Γ Δ : List QForm) (A B C : QForm) :
    GStarProof i (qIff A B :: qIff B C :: Γ) (qIff A C :: Δ) :=
  let hFwd : GStarProof i (A :: qIff A B :: qIff B C :: Γ) (C :: Δ) :=
    .exchangeL (Γ₁ := []) (qIff A B) A
      (.andL (.imp A B) (.imp B A)
        (.impL A B
          (.ax A (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
          (.exchangeL (Γ₁ := [B, .imp B A]) (qIff B C) A
            (.exchangeL (Γ₁ := [B]) (qIff B C) (.imp B A)
              (.exchangeL (Γ₁ := []) (qIff B C) B
                (gStarIffMP (.imp B A :: A :: Γ) Δ B C))))))
  let hBwd : GStarProof i (C :: qIff A B :: qIff B C :: Γ) (A :: Δ) :=
    .exchangeL (Γ₁ := []) (qIff A B) C
      (.exchangeL (Γ₁ := [qIff A B]) (qIff B C) C
        (.exchangeL (Γ₁ := []) (qIff B C) (qIff A B)
          (.andL (.imp B C) (.imp C B)
            (.exchangeL (Γ₁ := []) (.imp C B) (.imp B C)
              (.impL C B
                (.ax C (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                  List.mem_cons_self)
                (.exchangeL (Γ₁ := [B]) (qIff A B) (.imp B C)
                  (.exchangeL (Γ₁ := []) (qIff A B) B
                    (gStarIffMPR (.imp B C :: C :: Γ) Δ A B))))))))
  .andR (.imp A C) (.imp C A) (.impR A C hFwd) (.impR C A hBwd)

/-- Build `Γ ⊢ qIff A B :: Δ` from `A :: Γ ⊢ B :: Δ` and `B :: Γ ⊢ A :: Δ`. -/
def gStarIffIntro {i : Nat} {Γ Δ : List QForm} {A B : QForm}
    (d₁ : GStarProof i (A :: Γ) (B :: Δ)) (d₂ : GStarProof i (B :: Γ) (A :: Δ)) :
    GStarProof i Γ (qIff A B :: Δ) :=
  .andR (.imp A B) (.imp B A) (.impR A B d₁) (.impR B A d₂)

/-- Exact size formula for `gStarIffIntro`. -/
theorem gStarIffIntro_size {i : Nat} {Γ Δ : List QForm} {A B : QForm}
    (d₁ : GStarProof i (A :: Γ) (B :: Δ)) (d₂ : GStarProof i (B :: Γ) (A :: Δ)) :
    gStarSize (gStarIffIntro d₁ d₂) =
      gStarSize d₁ + gStarSize d₂ + 3 * seqSize Γ Δ + 4 * qSize A + 4 * qSize B + 5 := by
  simp only [gStarIffIntro, gStarSize, seqSize, qListSize, qIff, qSize]; omega

/-- Biconditional congruence for negation (`A ↔ B ⊢ ¬A ↔ ¬B`). -/
def gStarIffCongrNeg {i : Nat} {Γ Δ : List QForm} {A B : QForm}
    (dAB : GStarProof i (A :: Γ) (B :: Δ)) (dBA : GStarProof i (B :: Γ) (A :: Δ)) :
    GStarProof i Γ (qIff (.neg A) (.neg B) :: Δ) :=
  gStarIffIntro (.negR B (.exchangeL (Γ₁ := []) (.neg A) B (.negL A dBA)))
    (.negR A (.exchangeL (Γ₁ := []) (.neg B) A (.negL B dAB)))

/-- Biconditional congruence for conjunction (`A₁ ↔ B₁, A₂ ↔ B₂ ⊢ (A₁ ∧ A₂) ↔ (B₁ ∧ B₂)`). -/
def gStarIffCongrAnd {i : Nat} {Γ Δ : List QForm} {A₁ B₁ A₂ B₂ : QForm}
    (d1f : GStarProof i (A₁ :: Γ) (B₁ :: Δ)) (d1b : GStarProof i (B₁ :: Γ) (A₁ :: Δ))
    (d2f : GStarProof i (A₂ :: Γ) (B₂ :: Δ)) (d2b : GStarProof i (B₂ :: Γ) (A₂ :: Δ)) :
    GStarProof i Γ (qIff (.and A₁ A₂) (.and B₁ B₂) :: Δ) :=
  gStarIffIntro
    (.andL A₁ A₂ (.andR B₁ B₂
      (.exchangeL (Γ₁ := []) A₂ A₁ (.weakenL A₂ d1f))
      (.weakenL A₁ d2f)))
    (.andL B₁ B₂ (.andR A₁ A₂
      (.exchangeL (Γ₁ := []) B₂ B₁ (.weakenL B₂ d1b))
      (.weakenL B₁ d2b)))

/-- Biconditional congruence for disjunction (`A₁ ↔ B₁, A₂ ↔ B₂ ⊢ (A₁ ∨ A₂) ↔ (B₁ ∨ B₂)`). -/
def gStarIffCongrOr {i : Nat} {Γ Δ : List QForm} {A₁ B₁ A₂ B₂ : QForm}
    (d1f : GStarProof i (A₁ :: Γ) (B₁ :: Δ)) (d1b : GStarProof i (B₁ :: Γ) (A₁ :: Δ))
    (d2f : GStarProof i (A₂ :: Γ) (B₂ :: Δ)) (d2b : GStarProof i (B₂ :: Γ) (A₂ :: Δ)) :
    GStarProof i Γ (qIff (.or A₁ A₂) (.or B₁ B₂) :: Δ) :=
  gStarIffIntro
    (.orR B₁ B₂ (.orL A₁ A₂
      (.exchangeR (Δ₁ := []) B₂ B₁ (.weakenR B₂ d1f))
      (.weakenR B₁ d2f)))
    (.orR A₁ A₂ (.orL B₁ B₂
      (.exchangeR (Δ₁ := []) A₂ A₁ (.weakenR A₂ d1b))
      (.weakenR A₁ d2b)))

/-- Biconditional congruence for implication (`A₁ ↔ B₁, A₂ ↔ B₂ ⊢ (A₁ → A₂) ↔ (B₁ → B₂)`). -/
def gStarIffCongrImp {i : Nat} {Γ Δ : List QForm} {A₁ B₁ A₂ B₂ : QForm}
    (d1f : GStarProof i (A₁ :: Γ) (B₁ :: Δ)) (d1b : GStarProof i (B₁ :: Γ) (A₁ :: Δ))
    (d2f : GStarProof i (A₂ :: Γ) (B₂ :: Δ)) (d2b : GStarProof i (B₂ :: Γ) (A₂ :: Δ)) :
    GStarProof i Γ (qIff (.imp A₁ A₂) (.imp B₁ B₂) :: Δ) :=
  gStarIffIntro
    (.impR B₁ B₂ (.exchangeL (Γ₁ := []) (.imp A₁ A₂) B₁
      (.impL A₁ A₂ (.exchangeR (Δ₁ := []) B₂ A₁ (.weakenR B₂ d1b))
        (.exchangeL (Γ₁ := []) B₁ A₂ (.weakenL B₁ d2f)))))
    (.impR A₁ A₂ (.exchangeL (Γ₁ := []) (.imp B₁ B₂) A₁
      (.impL B₁ B₂ (.exchangeR (Δ₁ := []) A₂ B₁ (.weakenR A₂ d1f))
        (.exchangeL (Γ₁ := []) A₁ B₂ (.weakenL A₁ d2b)))))

/-- Append-decomposition of `closeExVars`. -/
theorem closeExVars_append (vs₁ vs₂ : List Nat) (φ : QForm) :
    closeExVars (vs₁ ++ vs₂) φ = closeExVars vs₁ (closeExVars vs₂ φ) := by
  induction vs₁ with
  | nil => rfl
  | cons v rest ih => simp only [List.cons_append, closeExVars, ih]

/-- Append-decomposition of `closeVars`. -/
theorem closeVars_append (vs₁ vs₂ : List Nat) (φ : QForm) :
    closeVars (vs₁ ++ vs₂) φ = closeVars vs₁ (closeVars vs₂ φ) := by
  induction vs₁ with
  | nil => rfl
  | cons v rest ih => simp only [List.cons_append, closeVars, ih]

/-- Append-decomposition of `varRange`. -/
theorem varRange_add (base n m : Nat) :
    varRange base (n + m) = varRange base n ++ varRange (base + n) m := by
  simp only [varRange, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply]
  omega

/-- Single-step opening of `closeExVars (v :: vs) φ` at `.fvar v` recovers `closeExVars vs φ`. -/
theorem openQ_closeExVars_self (v : Nat) (vs : List Nat) {φ : QForm} (hlc : lcQ 0 φ = true) :
    openQ 0 (.fvar v) (closeOne 0 v (closeExVars vs φ)) = closeExVars vs φ :=
  openQ_closeOne v 0 (closeExVars vs φ) (lcQ_closeExVars hlc vs)

/-- Single-step opening of `closeVars (v :: vs) φ` at `.fvar v` recovers `closeVars vs φ`. -/
theorem openQ_closeVars_self (v : Nat) (vs : List Nat) {φ : QForm} (hlc : lcQ 0 φ = true) :
    openQ 0 (.fvar v) (closeOne 0 v (closeVars vs φ)) = closeVars vs φ :=
  openQ_closeOne v 0 (closeVars vs φ) (lcQ_closeVars hlc vs)

/-- Exact freshness helper for a list of formulas against a single variable `q`. -/
theorem freshForSeq_of_forall {q : Nat} {Γ Δ : List QForm} {A : QForm}
    (hΓ : ∀ g ∈ Γ, usesVarQ q g = false) (hΔ : ∀ d ∈ Δ, usesVarQ q d = false)
    (hA : usesVarQ q A = false) : freshForSeq q Γ Δ A = true := by
  simp only [freshForSeq, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false]
  refine ⟨⟨fun g hg => ?_, fun d hd => ?_⟩, hA⟩
  · rw [hΓ g hg]; decide
  · rw [hΔ d hd]; decide

/-- Peel a block of closed existentials `closeExVars vs φ` on the LHS using the variables `vs`
themselves as fresh eigenvariables. -/
def gStarMultiExL {i : Nat} {Γ Δ : List QForm} {φ : QForm} (hlc : lcQ 0 φ = true) :
    (vs : List Nat) →
    (∀ v ∈ vs, ∀ g ∈ Γ, usesVarQ v g = false) →
    (∀ v ∈ vs, ∀ d ∈ Δ, usesVarQ v d = false) →
    GStarProof i (φ :: Γ) Δ →
    GStarProof i (closeExVars vs φ :: Γ) Δ
  | [], _, _, d => d
  | v :: rest, hΓ, hΔ, d =>
      let dRest := gStarMultiExL hlc rest
        (fun u hu => hΓ u (List.mem_cons_of_mem _ hu))
        (fun u hu => hΔ u (List.mem_cons_of_mem _ hu)) d
      let hF : freshForSeq v Γ Δ (closeOne 0 v (closeExVars rest φ)) = true :=
        freshForSeq_of_forall (hΓ v List.mem_cons_self) (hΔ v List.mem_cons_self)
          (by simp [usesVarQ_closeOne])
      .exL (closeOne 0 v (closeExVars rest φ)) v hF
        (gStarCastL (by rw [openQ_closeExVars_self v rest hlc]) dRest)

/-- Exact size bound for `gStarMultiExL`. -/
theorem gStarMultiExL_size {i : Nat} {Γ Δ : List QForm} {φ : QForm} (hlc : lcQ 0 φ = true) :
    ∀ (vs : List Nat) (hΓ : ∀ v ∈ vs, ∀ g ∈ Γ, usesVarQ v g = false)
      (hΔ : ∀ v ∈ vs, ∀ d ∈ Δ, usesVarQ v d = false) (d : GStarProof i (φ :: Γ) Δ),
      gStarSize (gStarMultiExL hlc vs hΓ hΔ d) ≤
        gStarSize d + vs.length * (seqSize (φ :: Γ) Δ + vs.length)
  | [], _, _, d => by simp only [gStarMultiExL, List.length_nil, Nat.zero_mul, Nat.add_zero]; exact Nat.le_refl _
  | v :: rest, hΓ, hΔ, d => by
      dsimp only [gStarMultiExL]
      have ih := gStarMultiExL_size hlc rest
        (fun u hu => hΓ u (List.mem_cons_of_mem _ hu))
        (fun u hu => hΔ u (List.mem_cons_of_mem _ hu)) d
      simp only [gStarSize, gStarSize_castL, seqSize, qListSize, qSize, qSize_closeOne,
        qSize_closeExVars, List.length_cons, Nat.add_mul, Nat.one_mul] at ih ⊢
      have hMul : rest.length * (qSize φ + qListSize Γ + qListSize Δ + 1 + rest.length) ≤
          rest.length * (qSize φ + qListSize Γ + qListSize Δ + 1 + (rest.length + 1)) :=
        Nat.mul_le_mul_left _ (by omega)
      omega

/-- Introduce a block of closed existentials `closeExVars vs φ` on the RHS by self-instantiating
every variable `v ∈ vs` with `.fvar v`. -/
def gStarMultiExRSelf {i : Nat} {Γ Δ : List QForm} {φ : QForm} (hlc : lcQ 0 φ = true) :
    (vs : List Nat) → GStarProof i Γ (φ :: Δ) → GStarProof i Γ (closeExVars vs φ :: Δ)
  | [], d => d
  | v :: rest, d =>
      let dRest := gStarMultiExRSelf hlc rest d
      .exR (closeOne 0 v (closeExVars rest φ)) (.fvar v) rfl
        (gStarCastR (by rw [openQ_closeExVars_self v rest hlc]) dRest)

/-- Size bound for `gStarMultiExRSelf`. -/
theorem gStarMultiExRSelf_size {i : Nat} {Γ Δ : List QForm} {φ : QForm} (hlc : lcQ 0 φ = true) :
    ∀ (vs : List Nat) (d : GStarProof i Γ (φ :: Δ)),
      gStarSize (gStarMultiExRSelf hlc vs d) ≤
        gStarSize d + vs.length * (seqSize Γ (φ :: Δ) + vs.length)
  | [], d => by simp only [gStarMultiExRSelf, List.length_nil, Nat.zero_mul, Nat.add_zero]; exact Nat.le_refl _
  | v :: rest, d => by
      dsimp only [gStarMultiExRSelf]
      have ih := gStarMultiExRSelf_size hlc rest d
      simp only [gStarSize, gStarSize_castR, seqSize, qListSize, qSize, qSize_closeOne,
        qSize_closeExVars, List.length_cons, Nat.add_mul, Nat.one_mul] at ih ⊢
      have hMul : rest.length * (qListSize Γ + (qSize φ + qListSize Δ) + 1 + rest.length) ≤
          rest.length * (qListSize Γ + (qSize φ + qListSize Δ) + 1 + (rest.length + 1)) :=
        Nat.mul_le_mul_left _ (by omega)
      omega

/-- Introduce a block of closed universals `closeVars vs φ` on the RHS using `vs` as fresh
eigenvariables. -/
def gStarMultiAllR {i : Nat} {Γ Δ : List QForm} {φ : QForm} (hlc : lcQ 0 φ = true) :
    (vs : List Nat) →
    (∀ v ∈ vs, ∀ g ∈ Γ, usesVarQ v g = false) →
    (∀ v ∈ vs, ∀ d ∈ Δ, usesVarQ v d = false) →
    GStarProof i Γ (φ :: Δ) →
    GStarProof i Γ (closeVars vs φ :: Δ)
  | [], _, _, d => d
  | v :: rest, hΓ, hΔ, d =>
      let dRest := gStarMultiAllR hlc rest
        (fun u hu => hΓ u (List.mem_cons_of_mem _ hu))
        (fun u hu => hΔ u (List.mem_cons_of_mem _ hu)) d
      let hF : freshForSeq v Γ Δ (closeOne 0 v (closeVars rest φ)) = true :=
        freshForSeq_of_forall (hΓ v List.mem_cons_self) (hΔ v List.mem_cons_self)
          (by simp [usesVarQ_closeOne])
      .allR (closeOne 0 v (closeVars rest φ)) v hF
        (gStarCastR (by rw [openQ_closeVars_self v rest hlc]) dRest)

/-- Size formula for `closeVars`. -/
theorem qSize_closeVars (vs : List Nat) (φ : QForm) :
    qSize (closeVars vs φ) = qSize φ + vs.length := by
  induction vs with
  | nil => simp [closeVars]
  | cons v rest ih => simp only [closeVars, qSize, qSize_closeOne, ih, List.length_cons]; omega

/-- Size bound for `gStarMultiAllR`. -/
theorem gStarMultiAllR_size {i : Nat} {Γ Δ : List QForm} {φ : QForm} (hlc : lcQ 0 φ = true) :
    ∀ (vs : List Nat) (hΓ : ∀ v ∈ vs, ∀ g ∈ Γ, usesVarQ v g = false)
      (hΔ : ∀ v ∈ vs, ∀ d ∈ Δ, usesVarQ v d = false) (d : GStarProof i Γ (φ :: Δ)),
      gStarSize (gStarMultiAllR hlc vs hΓ hΔ d) ≤
        gStarSize d + vs.length * (seqSize Γ (φ :: Δ) + vs.length)
  | [], _, _, d => by simp only [gStarMultiAllR, List.length_nil, Nat.zero_mul, Nat.add_zero]; exact Nat.le_refl _
  | v :: rest, hΓ, hΔ, d => by
      dsimp only [gStarMultiAllR]
      have ih := gStarMultiAllR_size hlc rest
        (fun u hu => hΓ u (List.mem_cons_of_mem _ hu))
        (fun u hu => hΔ u (List.mem_cons_of_mem _ hu)) d
      simp only [gStarSize, gStarSize_castR, seqSize, qListSize, qSize, qSize_closeOne,
        qSize_closeVars, List.length_cons, Nat.add_mul, Nat.one_mul] at ih ⊢
      have hMul : rest.length * (qListSize Γ + (qSize φ + qListSize Δ) + 1 + rest.length) ≤
          rest.length * (qListSize Γ + (qSize φ + qListSize Δ) + 1 + (rest.length + 1)) :=
        Nat.mul_le_mul_left _ (by omega)
      omega

/-- Instantiate a block of closed universals `closeVars vs φ` on the LHS with `.fvar v` for each
`v ∈ vs`. -/
def gStarMultiAllLSelf {i : Nat} {Γ Δ : List QForm} {φ : QForm} (hlc : lcQ 0 φ = true) :
    (vs : List Nat) → GStarProof i (φ :: Γ) Δ → GStarProof i (closeVars vs φ :: Γ) Δ
  | [], d => d
  | v :: rest, d =>
      let dRest := gStarMultiAllLSelf hlc rest d
      .allL (closeOne 0 v (closeVars rest φ)) (.fvar v) rfl
        (gStarCastL (by rw [openQ_closeVars_self v rest hlc]) dRest)

/-- Size bound for `gStarMultiAllLSelf`. -/
theorem gStarMultiAllLSelf_size {i : Nat} {Γ Δ : List QForm} {φ : QForm} (hlc : lcQ 0 φ = true) :
    ∀ (vs : List Nat) (d : GStarProof i (φ :: Γ) Δ),
      gStarSize (gStarMultiAllLSelf hlc vs d) ≤
        gStarSize d + vs.length * (seqSize (φ :: Γ) Δ + vs.length)
  | [], d => by simp only [gStarMultiAllLSelf, List.length_nil, Nat.zero_mul, Nat.add_zero]; exact Nat.le_refl _
  | v :: rest, d => by
      dsimp only [gStarMultiAllLSelf]
      have ih := gStarMultiAllLSelf_size hlc rest d
      simp only [gStarSize, gStarSize_castL, seqSize, qListSize, qSize, qSize_closeOne,
        qSize_closeVars, List.length_cons, Nat.add_mul, Nat.one_mul] at ih ⊢
      have hMul : rest.length * (qSize φ + qListSize Γ + qListSize Δ + 1 + rest.length) ≤
          rest.length * (qSize φ + qListSize Γ + qListSize Δ + 1 + (rest.length + 1)) :=
        Nat.mul_le_mul_left _ (by omega)
      omega

/-- Substituting `.fvar` is the identity on `QForm`. -/
theorem substFVar_id : ∀ φ : QForm, substFVar QForm.fvar φ = φ
  | .bot | .top | .bvar _ | .fvar _ => rfl
  | .neg a => congrArg QForm.neg (substFVar_id a)
  | .ex a => congrArg QForm.ex (substFVar_id a)
  | .all a => congrArg QForm.all (substFVar_id a)
  | .and a b => congrArg₂ QForm.and (substFVar_id a) (substFVar_id b)
  | .or a b => congrArg₂ QForm.or (substFVar_id a) (substFVar_id b)
  | .imp a b => congrArg₂ QForm.imp (substFVar_id a) (substFVar_id b)

/-- Composition law for `substFVar`. -/
theorem substFVar_comp (σ₂ σ₁ : Nat → QForm) :
    ∀ φ : QForm, substFVar σ₂ (substFVar σ₁ φ) = substFVar (fun u => substFVar σ₂ (σ₁ u)) φ
  | .bot | .top | .bvar _ | .fvar _ => rfl
  | .neg a => congrArg QForm.neg (substFVar_comp σ₂ σ₁ a)
  | .ex a => congrArg QForm.ex (substFVar_comp σ₂ σ₁ a)
  | .all a => congrArg QForm.all (substFVar_comp σ₂ σ₁ a)
  | .and a b => congrArg₂ QForm.and (substFVar_comp σ₂ σ₁ a) (substFVar_comp σ₂ σ₁ b)
  | .or a b => congrArg₂ QForm.or (substFVar_comp σ₂ σ₁ a) (substFVar_comp σ₂ σ₁ b)
  | .imp a b => congrArg₂ QForm.imp (substFVar_comp σ₂ σ₁ a) (substFVar_comp σ₂ σ₁ b)

/-- `substFVar` preserves local closure `lcQ d` when every substituted formula is `lcQ 0`. -/
theorem lcQ_substFVar {σ : Nat → QForm} (hσ : ∀ u, lcQ 0 (σ u) = true) :
    ∀ (d : Nat) (φ : QForm), lcQ d φ = true → lcQ d (substFVar σ φ) = true
  | _, .bot, _ | _, .top, _ => rfl
  | _, .bvar _, h => h
  | d, .fvar u, _ => lcQ_mono (Nat.zero_le d) (σ u) (hσ u)
  | d, .neg a, h => lcQ_substFVar hσ d a h
  | d, .ex a, h => lcQ_substFVar hσ (d + 1) a h
  | d, .all a, h => lcQ_substFVar hσ (d + 1) a h
  | d, .and a b, h | d, .or a b, h | d, .imp a b, h => by
      simp only [lcQ, substFVar, Bool.and_eq_true] at h ⊢
      exact ⟨lcQ_substFVar hσ d a h.1, lcQ_substFVar hσ d b h.2⟩

/-- Simultaneous quantifier-free witness substitution on `closeExVars vs φ`:
given `vs = [v_0, ..., v_{k-1}]` (pairwise distinct and disjoint from free variables of `ws`) and
quantifier-free witnesses `ws : Fin vs.length → QForm`, introduce `closeExVars vs φ` on the RHS
from the simultaneously substituted body `substFVar σ φ`. -/
def listSubst (vs : List Nat) (ws : List QForm) : Nat → QForm :=
  fun u =>
    match vs, ws with
    | v :: vs', w :: ws' => if u = v then w else listSubst vs' ws' u
    | _, _ => .fvar u

private theorem substOneFVar_closeExVars {v : Nat} {B : QForm}
    {vs : List Nat} (hv : v ∉ vs) (hFr : ∀ u ∈ vs, usesVarQ u B = false) {φ : QForm} :
    substOneFVar v B (closeExVars vs φ) = closeExVars vs (substOneFVar v B φ) := by
  have hFix : ∀ u ∈ vs, (if u = v then B else .fvar u) = .fvar u := by
    intro u hu
    have hne : u ≠ v := fun h => hv (h ▸ hu)
    simp [hne]
  have hFr' : ∀ u ∈ vs, ∀ x, x ≠ u → usesVarQ x φ = true →
      usesVarQ u (if x = v then B else .fvar x) = false := by
    intro u hu x hne _
    by_cases hxv : x = v
    · subst hxv; simp only [↓reduceIte]; exact hFr u hu
    · simp only [hxv, ↓reduceIte, usesVarQ]; exact decide_eq_false hne
  exact substFVar_closeExVars_fresh _ vs hFix hFr'

private theorem substOneFVar_closeVars {v : Nat} {B : QForm}
    {vs : List Nat} (hv : v ∉ vs) (hFr : ∀ u ∈ vs, usesVarQ u B = false) {φ : QForm} :
    substOneFVar v B (closeVars vs φ) = closeVars vs (substOneFVar v B φ) := by
  have hFix : ∀ u ∈ vs, (if u = v then B else .fvar u) = .fvar u := by
    intro u hu
    have hne : u ≠ v := fun h => hv (h ▸ hu)
    simp [hne]
  have hFr' : ∀ u ∈ vs, ∀ x, x ≠ u → usesVarQ x φ = true →
      usesVarQ u (if x = v then B else .fvar x) = false := by
    intro u hu x hne _
    by_cases hxv : x = v
    · subst hxv; simp only [↓reduceIte]; exact hFr u hu
    · simp only [hxv, ↓reduceIte, usesVarQ]; exact decide_eq_false hne
  exact substFVar_closeVars_fresh _ vs hFix hFr'

/-- Introduce `closeExVars vs φ` on the RHS by instantiating `vs` sequentially with quantifier-free
witnesses `ws` whose free variables do not collide with remaining variables in `vs`. -/
def gStarMultiExR {i : Nat} {Γ Δ : List QForm} :
    (vs : List Nat) → (ws : List QForm) → (φ : QForm) →
    vs.length = ws.length → vs.Nodup →
    (∀ w ∈ ws, IsQFree w = true) →
    (∀ w ∈ ws, ∀ v ∈ vs, usesVarQ v w = false) →
    lcQ 0 φ = true →
    GStarProof i Γ (substFVar (listSubst vs ws) φ :: Δ) →
    GStarProof i Γ (closeExVars vs φ :: Δ)
  | [], [], φ, _, _, _, _, _, d => by
      have hid : substFVar (listSubst [] []) φ = φ := by
        have : listSubst [] [] = QForm.fvar := rfl
        rw [this]; exact substFVar_id φ
      exact gStarCastR (by simp [closeExVars, hid]) d
  | v :: vs, w :: ws, φ, hlen, hnd, hQF, hFr, hlc, d => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [List.nodup_cons] at hnd
      have hwQF : IsQFree w = true := hQF w List.mem_cons_self
      have hwLc : lcQ 0 w = true := (Bool.and_eq_true_iff.mp hwQF).2
      have hφ'Lc : lcQ 0 (substOneFVar v w φ) = true :=
        lcQ_substFVar (fun u => by split <;> [exact hwLc; rfl]) 0 φ hlc
      have hSubEq : substFVar (listSubst vs ws) (substOneFVar v w φ) =
          substFVar (listSubst (v :: vs) (w :: ws)) φ := by
        rw [substOneFVar, substFVar_comp]
        apply substFVar_congr
        intro u _
        dsimp only [listSubst]
        by_cases huv : u = v
        · subst huv
          simp only [↓reduceIte]
          have hid : substFVar (listSubst vs ws) w = substFVar QForm.fvar w := by
            apply substFVar_congr
            intro x hx
            have hnm : x ∉ vs := fun hm => by
              have h1 := hFr w List.mem_cons_self x (List.mem_cons_of_mem _ hm)
              rw [h1] at hx; exact Bool.noConfusion hx
            have hgen : ∀ (a : List Nat) (b : List QForm), x ∉ a → listSubst a b x = .fvar x := by
              intro a
              induction a with
              | nil => intro _ _; rfl
              | cons z zs ih =>
                  intro b hnx
                  cases b with
                  | nil => rfl
                  | cons y ys =>
                      have hne : x ≠ z := fun h => hnx (h ▸ List.mem_cons_self)
                      simp only [listSubst, hne, ↓reduceIte]
                      exact ih ys (fun h => hnx (List.mem_cons_of_mem _ h))
            exact hgen vs ws hnm
          rw [hid, substFVar_id]
        · simp only [huv, ↓reduceIte, substFVar]
      have dRest : GStarProof i Γ (closeExVars vs (substOneFVar v w φ) :: Δ) :=
        gStarMultiExR vs ws (substOneFVar v w φ) hlen hnd.2
          (fun x hx => hQF x (List.mem_cons_of_mem _ hx))
          (fun x hx u hu => hFr x (List.mem_cons_of_mem _ hx) u (List.mem_cons_of_mem _ hu))
          hφ'Lc (gStarCastR (by rw [hSubEq]) d)
      have hOpen : openQ 0 w (closeOne 0 v (closeExVars vs φ)) =
          closeExVars vs (substOneFVar v w φ) := by
        rw [openQ_closeOne_eq_substOne v w 0 _ (lcQ_closeExVars hlc vs)]
        exact substOneFVar_closeExVars hnd.1
          (fun u hu => hFr w List.mem_cons_self u (List.mem_cons_of_mem _ hu))
      exact .exR (closeOne 0 v (closeExVars vs φ)) w hwQF
        (gStarCastR (by rw [hOpen]) dRest)
  | [], _ :: _, _, hlen, _, _, _, _, _ => nomatch hlen
  | _ :: _, [], _, hlen, _, _, _, _, _ => nomatch hlen

private theorem qSize_substFVar_le (σ : Nat → QForm) (WSz : Nat) (hW1 : 1 ≤ WSz)
    (hσ : ∀ u, qSize (σ u) ≤ WSz) : ∀ ψ : QForm, qSize (substFVar σ ψ) ≤ qSize ψ * WSz
  | .bot | .top | .bvar _ => by simp only [substFVar, qSize, Nat.one_mul]; exact hW1
  | .fvar u => by simpa only [substFVar, qSize, Nat.one_mul] using hσ u
  | .neg a | .ex a | .all a => by
      have ih := qSize_substFVar_le σ WSz hW1 hσ a
      simp only [substFVar, qSize, Nat.add_mul, Nat.one_mul]; omega
  | .and a b | .or a b | .imp a b => by
      have ih1 := qSize_substFVar_le σ WSz hW1 hσ a
      have ih2 := qSize_substFVar_le σ WSz hW1 hσ b
      simp only [substFVar, qSize, Nat.add_mul, Nat.one_mul]; omega

private theorem gStarMultiExR_size_aux {i : Nat} {Γ Δ : List QForm} (WSz : Nat) (hW1 : 1 ≤ WSz)
    (φ₀ : QForm) :
    ∀ (vs : List Nat) (ws : List QForm) (σ : Nat → QForm)
      (_hσSz : ∀ u, qSize (σ u) ≤ WSz)
      (_hσFix : ∀ v ∈ vs, σ v = .fvar v)
      (_hσAvoid : ∀ u, ∀ v ∈ vs, u ≠ v → usesVarQ v (σ u) = false)
      (hlen : vs.length = ws.length) (hnd : vs.Nodup)
      (hQF : ∀ w ∈ ws, IsQFree w = true)
      (hFr : ∀ w ∈ ws, ∀ v ∈ vs, usesVarQ v w = false)
      (hlc : lcQ 0 (substFVar σ φ₀) = true)
      (_hWSz : ∀ w ∈ ws, qSize w ≤ WSz)
      (d : GStarProof i Γ (substFVar (listSubst vs ws) (substFVar σ φ₀) :: Δ)),
      gStarSize (gStarMultiExR vs ws (substFVar σ φ₀) hlen hnd hQF hFr hlc d) ≤
        gStarSize d + vs.length * (seqSize Γ Δ + qSize φ₀ * WSz + vs.length)
  | [], [], _, _, _, _, _, _, _, _, _, _, d => by
      simp only [gStarMultiExR, closeExVars, gStarSize_castR, List.length_nil, Nat.zero_mul, Nat.add_zero]
      exact Nat.le_refl _
  | v :: vs, w :: ws, σ, hσSz, hσFix, hσAvoid, hlen, hnd, hQF, hFr, hlc, hWSz, d => by
      dsimp only [gStarMultiExR]
      rw [List.nodup_cons] at hnd
      let σ' : Nat → QForm := fun u => if u = v then w else σ u
      have hSubEq : substOneFVar v w (substFVar σ φ₀) = substFVar σ' φ₀ := by
        rw [substOneFVar, substFVar_comp]
        apply substFVar_congr
        intro u _
        dsimp only [σ']
        by_cases huv : u = v
        · subst huv
          rw [hσFix u List.mem_cons_self]
          simp [substFVar]
        · simp only [huv, ↓reduceIte]
          have hid : substFVar (fun x => if x = v then w else .fvar x) (σ u) =
              substFVar QForm.fvar (σ u) := by
            apply substFVar_congr
            intro x hx
            have hne : x ≠ v := fun h => by
              rw [h, hσAvoid u v List.mem_cons_self huv] at hx
              exact Bool.noConfusion hx
            simp [hne]
          rw [hid, substFVar_id]
      have hσ'Sz : ∀ u, qSize (σ' u) ≤ WSz := by
        intro u; dsimp only [σ']
        split
        · exact hWSz w List.mem_cons_self
        · exact hσSz u
      have hσ'Fix : ∀ u ∈ vs, σ' u = .fvar u := by
        intro u hu; dsimp only [σ']
        have hne : u ≠ v := fun h => hnd.1 (h ▸ hu)
        simp only [hne, ↓reduceIte]
        exact hσFix u (List.mem_cons_of_mem _ hu)
      have hσ'Avoid : ∀ u, ∀ z ∈ vs, u ≠ z → usesVarQ z (σ' u) = false := by
        intro u z hz hne; dsimp only [σ']
        split
        · exact hFr w List.mem_cons_self z (List.mem_cons_of_mem _ hz)
        · exact hσAvoid u z (List.mem_cons_of_mem _ hz) hne
      have hφSz : qSize (substFVar σ φ₀) ≤ qSize φ₀ * WSz := qSize_substFVar_le σ WSz hW1 hσSz φ₀
      have hCast : ∀ (hE : substOneFVar v w (substFVar σ φ₀) = substFVar σ' φ₀)
          (hlc1 : lcQ 0 (substOneFVar v w (substFVar σ φ₀)) = true)
          (d1 : GStarProof i Γ (substFVar (listSubst vs ws) (substOneFVar v w (substFVar σ φ₀)) :: Δ)),
          gStarSize (gStarMultiExR vs ws (substOneFVar v w (substFVar σ φ₀))
            (by simpa [List.length_cons] using hlen) hnd.2
            (fun x hx => hQF x (List.mem_cons_of_mem _ hx))
            (fun x hx u hu => hFr x (List.mem_cons_of_mem _ hx) u (List.mem_cons_of_mem _ hu))
            hlc1 d1) ≤
            gStarSize d1 + vs.length * (seqSize Γ Δ + qSize φ₀ * WSz + vs.length) := by
        intro hE hlc1 d1
        revert hlc1 d1
        rw [hE]
        intro hlc1 d1
        exact gStarMultiExR_size_aux WSz hW1 φ₀ vs ws σ' hσ'Sz hσ'Fix hσ'Avoid
          (by simpa [List.length_cons] using hlen) hnd.2
          (fun x hx => hQF x (List.mem_cons_of_mem _ hx))
          (fun x hx u hu => hFr x (List.mem_cons_of_mem _ hx) u (List.mem_cons_of_mem _ hu))
          hlc1 (fun x hx => hWSz x (List.mem_cons_of_mem _ hx)) d1
      simp only [gStarSize, gStarSize_castR]
      refine Nat.le_trans (Nat.add_le_add_left (hCast hSubEq _ _) _) ?_
      rw [gStarSize_castR]
      simp only [seqSize, qListSize, qSize, qSize_closeOne,
        qSize_closeExVars, List.length_cons, Nat.add_mul, Nat.one_mul]
      have hMul : vs.length * (qListSize Γ + qListSize Δ + 1 + qSize φ₀ * WSz + vs.length) ≤
          vs.length * (qListSize Γ + qListSize Δ + 1 + qSize φ₀ * WSz + (vs.length + 1)) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
  | [], _ :: _, _, _, _, _, hlen, _, _, _, _, _, _ => nomatch hlen
  | _ :: _, [], _, _, _, _, hlen, _, _, _, _, _, _ => nomatch hlen

/-- Size bound for `gStarMultiExR` when every witness formula has size `≤ WSz`. -/
theorem gStarMultiExR_size {i : Nat} {Γ Δ : List QForm} (WSz : Nat) (hW1 : 1 ≤ WSz)
    (vs : List Nat) (ws : List QForm) (φ : QForm) (hlen : vs.length = ws.length)
    (hnd : vs.Nodup) (hQF : ∀ w ∈ ws, IsQFree w = true)
    (hFr : ∀ w ∈ ws, ∀ v ∈ vs, usesVarQ v w = false) (hlc : lcQ 0 φ = true)
    (hWSz : ∀ w ∈ ws, qSize w ≤ WSz)
    (d : GStarProof i Γ (substFVar (listSubst vs ws) φ :: Δ)) :
    gStarSize (gStarMultiExR vs ws φ hlen hnd hQF hFr hlc d) ≤
      gStarSize d + vs.length * (seqSize Γ Δ + qSize φ * WSz + vs.length) := by
  revert hlc d
  have hid : substFVar QForm.fvar φ = φ := substFVar_id φ
  have haux : ∀ (hlc' : lcQ 0 (substFVar QForm.fvar φ) = true)
      (d' : GStarProof i Γ (substFVar (listSubst vs ws) (substFVar QForm.fvar φ) :: Δ)),
      gStarSize (gStarMultiExR vs ws (substFVar QForm.fvar φ) hlen hnd hQF hFr hlc' d') ≤
        gStarSize d' + vs.length * (seqSize Γ Δ + qSize φ * WSz + vs.length) :=
    fun hlc' d' =>
      gStarMultiExR_size_aux WSz hW1 φ vs ws QForm.fvar
        (fun _ => by simpa only [qSize] using hW1)
        (fun _ _ => rfl)
        (fun u v _ hne => by simp only [usesVarQ]; exact decide_eq_false hne)
        hlen hnd hQF hFr hlc' hWSz d'
  rw [hid] at haux
  exact haux

/-- Propositional Boolean schema AST over `k` quantifier-free schematic atoms (`Fin k → QForm`). -/
inductive BoolForm (k : Nat) : Type
  | bot : BoolForm k
  | top : BoolForm k
  | var (i : Fin k) : BoolForm k
  | neg (φ : BoolForm k) : BoolForm k
  | and (φ ψ : BoolForm k) : BoolForm k
  | or (φ ψ : BoolForm k) : BoolForm k
  | imp (φ ψ : BoolForm k) : BoolForm k
  deriving DecidableEq, Repr

/-- Biconditional abbreviation on `BoolForm k`. -/
def BoolForm.iff {k : Nat} (φ ψ : BoolForm k) : BoolForm k :=
  .and (.imp φ ψ) (.imp ψ φ)

/-- Boolean evaluation of `BoolForm k` under valuation `v : Fin k → Bool`. -/
def BoolForm.eval {k : Nat} (v : Fin k → Bool) : BoolForm k → Bool
  | .bot => false
  | .top => true
  | .var i => v i
  | .neg φ => !(φ.eval v)
  | .and φ ψ => φ.eval v && ψ.eval v
  | .or φ ψ => φ.eval v || ψ.eval v
  | .imp φ ψ => !(φ.eval v) || ψ.eval v

/-- Schematic instantiation of `BoolForm k` into `QForm` via atoms `xs : Fin k → QForm`. -/
def BoolForm.inst {k : Nat} (xs : Fin k → QForm) : BoolForm k → QForm
  | .bot => .bot
  | .top => .top
  | .var i => xs i
  | .neg φ => .neg (φ.inst xs)
  | .and φ ψ => .and (φ.inst xs) (ψ.inst xs)
  | .or φ ψ => .or (φ.inst xs) (ψ.inst xs)
  | .imp φ ψ => .imp (φ.inst xs) (ψ.inst xs)

/-- `BoolForm.iff` instantiates definitionally to `qIff`. -/
@[simp] theorem BoolForm.inst_iff {k : Nat} (xs : Fin k → QForm) (φ ψ : BoolForm k) :
    (φ.iff ψ).inst xs = qIff (φ.inst xs) (ψ.inst xs) := rfl

/-- Syntactic AST size of `BoolForm k`. -/
def BoolForm.size {k : Nat} : BoolForm k → Nat
  | .bot | .top | .var _ => 1
  | .neg φ => φ.size + 1
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.size + ψ.size + 1

/-- Every `BoolForm.inst xs φ` has `qSize ≤ φ.size * A` when `∀ j, qSize (xs j) ≤ A` (`1 ≤ A`). -/
theorem BoolForm.qSize_inst_le {k : Nat} (xs : Fin k → QForm) (A : Nat) (hA : 1 ≤ A)
    (hxs : ∀ j, qSize (xs j) ≤ A) : ∀ φ : BoolForm k, qSize (φ.inst xs) ≤ φ.size * A
  | .bot | .top => by simp only [BoolForm.inst, BoolForm.size, qSize, Nat.one_mul]; exact hA
  | .var j => by simpa only [BoolForm.inst, BoolForm.size, Nat.one_mul] using hxs j
  | .neg φ => by
      have ih := BoolForm.qSize_inst_le xs A hA hxs φ
      simp only [BoolForm.inst, BoolForm.size, qSize, Nat.add_mul, Nat.one_mul]; omega
  | .and φ ψ | .or φ ψ | .imp φ ψ => by
      have ih1 := BoolForm.qSize_inst_le xs A hA hxs φ
      have ih2 := BoolForm.qSize_inst_le xs A hA hxs ψ
      simp only [BoolForm.inst, BoolForm.size, qSize, Nat.add_mul, Nat.one_mul]; omega

/-- Positive literals (`xs i` with `v i = true`) for valuation `v` on the LHS. -/
def posLits : ∀ {k : Nat}, (Fin k → Bool) → (Fin k → QForm) → List QForm
  | 0, _, _ => []
  | _ + 1, v, xs =>
      (if v 0 then [xs 0] else []) ++ posLits (fun j => v j.succ) (fun j => xs j.succ)

/-- Negative literals (`xs i` with `v i = false`) for valuation `v` on the RHS. -/
def negLits : ∀ {k : Nat}, (Fin k → Bool) → (Fin k → QForm) → List QForm
  | 0, _, _ => []
  | _ + 1, v, xs =>
      (if v 0 then [] else [xs 0]) ++ negLits (fun j => v j.succ) (fun j => xs j.succ)

private theorem mem_posLits {k : Nat} (v : Fin k → Bool) (xs : Fin k → QForm) (i : Fin k)
    (hv : v i = true) : xs i ∈ posLits v xs := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k' ih =>
      cases i using Fin.cases with
      | zero => simp only [posLits, hv, ↓reduceIte, List.cons_append, List.mem_cons, true_or]
      | succ i' =>
          simp only [posLits, List.mem_append]
          exact Or.inr (ih (fun j => v j.succ) (fun j => xs j.succ) i' hv)

private theorem mem_negLits {k : Nat} (v : Fin k → Bool) (xs : Fin k → QForm) (i : Fin k)
    (hv : v i = false) : xs i ∈ negLits v xs := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k' ih =>
      cases i using Fin.cases with
      | zero => simp only [negLits, hv, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.mem_cons, true_or]
      | succ i' =>
          simp only [negLits, List.mem_append]
          exact Or.inr (ih (fun j => v j.succ) (fun j => xs j.succ) i' hv)

private theorem qListSize_posLits_add_negLits {k : Nat} (v : Fin k → Bool) (xs : Fin k → QForm)
    (A : Nat) (hxs : ∀ j, qSize (xs j) ≤ A) :
    qListSize (posLits v xs) + qListSize (negLits v xs) ≤ k * A := by
  induction k with
  | zero => simp [posLits, negLits, qListSize]
  | succ k' ih =>
      have ih' := ih (fun j => v j.succ) (fun j => xs j.succ) (fun j => hxs j.succ)
      have h0 := hxs 0
      simp only [posLits, negLits, qListSize_append, Nat.add_mul, Nat.one_mul]
      cases v 0 <;> simp only [Bool.false_eq_true, ↓reduceIte, qListSize] <;> omega

/-- Constructive cut-free `G_0^*` truth-evaluation derivation for any `BoolForm k` under a fixed
Boolean valuation `v : Fin k → Bool`:
- if `φ.eval v = true`, proves `posLits v xs ++ Γ ⊢ φ.inst xs :: negLits v xs ++ Δ`;
- if `φ.eval v = false`, proves `φ.inst xs :: posLits v xs ++ Γ ⊢ negLits v xs ++ Δ`. -/
def g0StarBoolEval {k : Nat} (v : Fin k → Bool) (xs : Fin k → QForm) :
    ∀ (φ : BoolForm k) (Γ Δ : List QForm),
      (φ.eval v = true → GStarProof 0 (posLits v xs ++ Γ) (φ.inst xs :: (negLits v xs ++ Δ))) ×
      (φ.eval v = false → GStarProof 0 (φ.inst xs :: (posLits v xs ++ Γ)) (negLits v xs ++ Δ))
  | .bot, _, _ => ⟨fun h => Bool.noConfusion h, fun _ => .botL List.mem_cons_self⟩
  | .top, _, _ => ⟨fun _ => .topR List.mem_cons_self, fun h => Bool.noConfusion h⟩
  | .var i, _, _ =>
      ⟨fun h => .ax (xs i) (List.mem_append_left _ (mem_posLits v xs i h)) List.mem_cons_self,
       fun h => .ax (xs i) List.mem_cons_self (List.mem_append_left _ (mem_negLits v xs i h))⟩
  | .neg φ, Γ, Δ =>
      ⟨fun h =>
        let hf : φ.eval v = false := by simpa only [BoolForm.eval, Bool.not_eq_true'] using h
        .negR (φ.inst xs) ((g0StarBoolEval v xs φ Γ Δ).2 hf),
       fun h =>
        let ht : φ.eval v = true := by simpa only [BoolForm.eval, Bool.not_eq_false'] using h
        .negL (φ.inst xs) ((g0StarBoolEval v xs φ Γ Δ).1 ht)⟩
  | .and φ ψ, Γ, Δ =>
      ⟨fun h =>
        let h12 : φ.eval v = true ∧ ψ.eval v = true := Bool.and_eq_true_iff.mp h
        .andR (φ.inst xs) (ψ.inst xs)
          ((g0StarBoolEval v xs φ Γ Δ).1 h12.1) ((g0StarBoolEval v xs ψ Γ Δ).1 h12.2),
       fun h =>
        match hφ : φ.eval v with
        | false =>
            .andL (φ.inst xs) (ψ.inst xs)
              (.exchangeL (Γ₁ := []) (ψ.inst xs) (φ.inst xs)
                (.weakenL (ψ.inst xs) ((g0StarBoolEval v xs φ Γ Δ).2 hφ)))
        | true =>
            let hψ : ψ.eval v = false := by
              simp only [BoolForm.eval, hφ, Bool.true_and] at h; exact h
            .andL (φ.inst xs) (ψ.inst xs)
              (.weakenL (φ.inst xs) ((g0StarBoolEval v xs ψ Γ Δ).2 hψ))⟩
  | .or φ ψ, Γ, Δ =>
      ⟨fun h =>
        match hφ : φ.eval v with
        | true =>
            .orR (φ.inst xs) (ψ.inst xs)
              (.exchangeR (Δ₁ := []) (ψ.inst xs) (φ.inst xs)
                (.weakenR (ψ.inst xs) ((g0StarBoolEval v xs φ Γ Δ).1 hφ)))
        | false =>
            let hψ : ψ.eval v = true := by
              simp only [BoolForm.eval, hφ, Bool.false_or] at h; exact h
            .orR (φ.inst xs) (ψ.inst xs)
              (.weakenR (φ.inst xs) ((g0StarBoolEval v xs ψ Γ Δ).1 hψ)),
       fun h =>
        let h12 : φ.eval v = false ∧ ψ.eval v = false := Bool.or_eq_false_iff.mp h
        .orL (φ.inst xs) (ψ.inst xs)
          ((g0StarBoolEval v xs φ Γ Δ).2 h12.1) ((g0StarBoolEval v xs ψ Γ Δ).2 h12.2)⟩
  | .imp φ ψ, Γ, Δ =>
      ⟨fun h =>
        match hφ : φ.eval v with
        | false =>
            .impR (φ.inst xs) (ψ.inst xs)
              (.weakenR (ψ.inst xs) ((g0StarBoolEval v xs φ Γ Δ).2 hφ))
        | true =>
            let hψ : ψ.eval v = true := by
              simp only [BoolForm.eval, hφ, Bool.not_true, Bool.false_or] at h; exact h
            .impR (φ.inst xs) (ψ.inst xs)
              (.weakenL (φ.inst xs) ((g0StarBoolEval v xs ψ Γ Δ).1 hψ)),
       fun h =>
        let h12 : φ.eval v = true ∧ ψ.eval v = false := by
          simp only [BoolForm.eval, Bool.or_eq_false_iff, Bool.not_eq_false'] at h; exact h
        .impL (φ.inst xs) (ψ.inst xs)
          ((g0StarBoolEval v xs φ Γ Δ).1 h12.1) ((g0StarBoolEval v xs ψ Γ Δ).2 h12.2)⟩

/-- Linear-in-`φ.size` proof-size bound for `g0StarBoolEval`. -/
theorem g0StarBoolEval_size {k : Nat} (v : Fin k → Bool) (xs : Fin k → QForm) :
    ∀ (φ : BoolForm k) (Γ Δ : List QForm),
      (∀ ht : φ.eval v = true,
        gStarSize ((g0StarBoolEval v xs φ Γ Δ).1 ht) ≤
          3 * φ.size * (seqSize (posLits v xs ++ Γ) (negLits v xs ++ Δ) + qSize (φ.inst xs))) ∧
      (∀ hf : φ.eval v = false,
        gStarSize ((g0StarBoolEval v xs φ Γ Δ).2 hf) ≤
          3 * φ.size * (seqSize (posLits v xs ++ Γ) (negLits v xs ++ Δ) + qSize (φ.inst xs)))
  | .bot, Γ, Δ =>
      ⟨fun h => Bool.noConfusion h, fun _ => by
        simp only [g0StarBoolEval, gStarSize, BoolForm.size, seqSize, qListSize, qSize]; omega⟩
  | .top, Γ, Δ =>
      ⟨fun _ => by
        simp only [g0StarBoolEval, gStarSize, BoolForm.size, seqSize, qListSize, qSize]; omega,
       fun h => Bool.noConfusion h⟩
  | .var i, Γ, Δ =>
      ⟨fun _ => by
        simp only [g0StarBoolEval, gStarSize, BoolForm.size, seqSize, qListSize]; omega,
       fun _ => by
        simp only [g0StarBoolEval, gStarSize, BoolForm.size, seqSize, qListSize]; omega⟩
  | .neg φ, Γ, Δ => by
      have ih := g0StarBoolEval_size v xs φ Γ Δ
      set S := seqSize (posLits v xs ++ Γ) (negLits v xs ++ Δ)
      have hDist : 3 * (φ.size + 1) * (S + (qSize (φ.inst xs) + 1)) =
          3 * φ.size * (S + (qSize (φ.inst xs) + 1)) + 3 * (S + (qSize (φ.inst xs) + 1)) := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]; omega
      refine ⟨fun ht => ?_, fun hf => ?_⟩
      · have h1 := Nat.le_trans (ih.2 (by simpa only [BoolForm.eval, Bool.not_eq_true'] using ht))
          (Nat.mul_le_mul_left _ (by omega : S + qSize (φ.inst xs) ≤ S + (qSize (φ.inst xs) + 1)))
        have hSdef : seqSize (posLits v xs ++ Γ) (QForm.neg (φ.inst xs) :: (negLits v xs ++ Δ)) =
            S + (qSize (φ.inst xs) + 1) := by
          simp only [S, seqSize, qListSize, qSize]; omega
        simp only [g0StarBoolEval, gStarSize, BoolForm.size, BoolForm.inst, qSize]
        rw [hSdef, hDist]
        exact Nat.le_trans (Nat.add_le_add_left h1 _) (by omega)
      · have h1 := Nat.le_trans (ih.1 (by simpa only [BoolForm.eval, Bool.not_eq_false'] using hf))
          (Nat.mul_le_mul_left _ (by omega : S + qSize (φ.inst xs) ≤ S + (qSize (φ.inst xs) + 1)))
        have hSdef : seqSize (QForm.neg (φ.inst xs) :: (posLits v xs ++ Γ)) (negLits v xs ++ Δ) =
            S + (qSize (φ.inst xs) + 1) := by
          simp only [S, seqSize, qListSize, qSize]; omega
        simp only [g0StarBoolEval, gStarSize, BoolForm.size, BoolForm.inst, qSize]
        rw [hSdef, hDist]
        exact Nat.le_trans (Nat.add_le_add_left h1 _) (by omega)
  | .and φ ψ, Γ, Δ => by
      have ih1 := g0StarBoolEval_size v xs φ Γ Δ
      have ih2 := g0StarBoolEval_size v xs ψ Γ Δ
      set S := seqSize (posLits v xs ++ Γ) (negLits v xs ++ Δ)
      set Q := qSize (φ.inst xs) + qSize (ψ.inst xs) + 1
      have hDist : 3 * (φ.size + ψ.size + 1) * (S + Q) =
          3 * φ.size * (S + Q) + 3 * ψ.size * (S + Q) + 3 * (S + Q) := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]; omega
      refine ⟨fun ht => ?_, fun hf => ?_⟩
      · have h12 := Bool.and_eq_true_iff.mp ht
        have b1 := Nat.le_trans (ih1.1 h12.1) (Nat.mul_le_mul_left _ (by omega : S + qSize (φ.inst xs) ≤ S + Q))
        have b2 := Nat.le_trans (ih2.1 h12.2) (Nat.mul_le_mul_left _ (by omega : S + qSize (ψ.inst xs) ≤ S + Q))
        simp only [g0StarBoolEval, gStarSize, BoolForm.size, BoolForm.inst, qSize]
        change _ ≤ 3 * (φ.size + ψ.size + 1) * (S + Q)
        rw [hDist]
        have hRoot : seqSize (posLits v xs ++ Γ)
            (QForm.and (φ.inst xs) (ψ.inst xs) :: (negLits v xs ++ Δ)) ≤ S + Q := by
          simp only [S, Q, seqSize, qListSize, qSize]; omega
        exact Nat.le_trans (Nat.add_le_add hRoot (Nat.add_le_add b1 b2)) (by omega)
      · simp only [g0StarBoolEval]
        split
        · next hφ =>
            have b1 := Nat.le_trans (ih1.2 hφ) (Nat.mul_le_mul_left _ (by omega : S + qSize (φ.inst xs) ≤ S + Q))
            simp only [gStarSize, BoolForm.size, BoolForm.inst, qSize, List.nil_append]
            change _ ≤ 3 * (φ.size + ψ.size + 1) * (S + Q)
            rw [hDist]
            have hR1 : seqSize (QForm.and (φ.inst xs) (ψ.inst xs) :: (posLits v xs ++ Γ))
                (negLits v xs ++ Δ) ≤ S + Q := by
              simp only [S, Q, seqSize, qListSize, qSize]; omega
            have hR2 : seqSize (φ.inst xs :: ψ.inst xs :: (posLits v xs ++ Γ)) (negLits v xs ++ Δ) ≤ S + Q := by
              simp only [S, Q, seqSize, qListSize, qSize]; omega
            have hR3 : seqSize (ψ.inst xs :: φ.inst xs :: (posLits v xs ++ Γ)) (negLits v xs ++ Δ) ≤ S + Q := by
              simp only [S, Q, seqSize, qListSize, qSize]; omega
            exact Nat.le_trans (Nat.add_le_add hR1 (Nat.add_le_add hR2 (Nat.add_le_add hR3 b1))) (by omega)
        · next hφ =>
            have hψ : ψ.eval v = false := by simp only [BoolForm.eval, hφ, Bool.true_and] at hf; exact hf
            have b2 := Nat.le_trans (ih2.2 hψ) (Nat.mul_le_mul_left _ (by omega : S + qSize (ψ.inst xs) ≤ S + Q))
            simp only [gStarSize, BoolForm.size, BoolForm.inst, qSize]
            change _ ≤ 3 * (φ.size + ψ.size + 1) * (S + Q)
            rw [hDist]
            have hR1 : seqSize (QForm.and (φ.inst xs) (ψ.inst xs) :: (posLits v xs ++ Γ))
                (negLits v xs ++ Δ) ≤ S + Q := by
              simp only [S, Q, seqSize, qListSize, qSize]; omega
            have hR2 : seqSize (φ.inst xs :: ψ.inst xs :: (posLits v xs ++ Γ)) (negLits v xs ++ Δ) ≤ S + Q := by
              simp only [S, Q, seqSize, qListSize, qSize]; omega
            exact Nat.le_trans (Nat.add_le_add hR1 (Nat.add_le_add hR2 b2)) (by omega)
  | .or φ ψ, Γ, Δ => by
      have ih1 := g0StarBoolEval_size v xs φ Γ Δ
      have ih2 := g0StarBoolEval_size v xs ψ Γ Δ
      set S := seqSize (posLits v xs ++ Γ) (negLits v xs ++ Δ)
      set Q := qSize (φ.inst xs) + qSize (ψ.inst xs) + 1
      have hDist : 3 * (φ.size + ψ.size + 1) * (S + Q) =
          3 * φ.size * (S + Q) + 3 * ψ.size * (S + Q) + 3 * (S + Q) := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]; omega
      refine ⟨fun ht => ?_, fun hf => ?_⟩
      · simp only [g0StarBoolEval]
        split
        · next hφ =>
            have b1 := Nat.le_trans (ih1.1 hφ) (Nat.mul_le_mul_left _ (by omega : S + qSize (φ.inst xs) ≤ S + Q))
            simp only [gStarSize, BoolForm.size, BoolForm.inst, qSize, List.nil_append]
            change _ ≤ 3 * (φ.size + ψ.size + 1) * (S + Q)
            rw [hDist]
            have hR1 : seqSize (posLits v xs ++ Γ)
                (QForm.or (φ.inst xs) (ψ.inst xs) :: (negLits v xs ++ Δ)) ≤ S + Q := by
              simp only [S, Q, seqSize, qListSize, qSize]; omega
            have hR2 : seqSize (posLits v xs ++ Γ) (φ.inst xs :: ψ.inst xs :: (negLits v xs ++ Δ)) ≤ S + Q := by
              simp only [S, Q, seqSize, qListSize, qSize]; omega
            have hR3 : seqSize (posLits v xs ++ Γ) (ψ.inst xs :: φ.inst xs :: (negLits v xs ++ Δ)) ≤ S + Q := by
              simp only [S, Q, seqSize, qListSize, qSize]; omega
            exact Nat.le_trans (Nat.add_le_add hR1 (Nat.add_le_add hR2 (Nat.add_le_add hR3 b1))) (by omega)
        · next hφ =>
            have hψ : ψ.eval v = true := by simp only [BoolForm.eval, hφ, Bool.false_or] at ht; exact ht
            have b2 := Nat.le_trans (ih2.1 hψ) (Nat.mul_le_mul_left _ (by omega : S + qSize (ψ.inst xs) ≤ S + Q))
            simp only [gStarSize, BoolForm.size, BoolForm.inst, qSize]
            change _ ≤ 3 * (φ.size + ψ.size + 1) * (S + Q)
            rw [hDist]
            have hR1 : seqSize (posLits v xs ++ Γ)
                (QForm.or (φ.inst xs) (ψ.inst xs) :: (negLits v xs ++ Δ)) ≤ S + Q := by
              simp only [S, Q, seqSize, qListSize, qSize]; omega
            have hR2 : seqSize (posLits v xs ++ Γ) (φ.inst xs :: ψ.inst xs :: (negLits v xs ++ Δ)) ≤ S + Q := by
              simp only [S, Q, seqSize, qListSize, qSize]; omega
            exact Nat.le_trans (Nat.add_le_add hR1 (Nat.add_le_add hR2 b2)) (by omega)
      · have h12 := Bool.or_eq_false_iff.mp hf
        have b1 := Nat.le_trans (ih1.2 h12.1) (Nat.mul_le_mul_left _ (by omega : S + qSize (φ.inst xs) ≤ S + Q))
        have b2 := Nat.le_trans (ih2.2 h12.2) (Nat.mul_le_mul_left _ (by omega : S + qSize (ψ.inst xs) ≤ S + Q))
        simp only [g0StarBoolEval, gStarSize, BoolForm.size, BoolForm.inst, qSize]
        change _ ≤ 3 * (φ.size + ψ.size + 1) * (S + Q)
        rw [hDist]
        have hRoot : seqSize (QForm.or (φ.inst xs) (ψ.inst xs) :: (posLits v xs ++ Γ)) (negLits v xs ++ Δ) ≤ S + Q := by
          simp only [S, Q, seqSize, qListSize, qSize]; omega
        exact Nat.le_trans (Nat.add_le_add hRoot (Nat.add_le_add b1 b2)) (by omega)
  | .imp φ ψ, Γ, Δ => by
      have ih1 := g0StarBoolEval_size v xs φ Γ Δ
      have ih2 := g0StarBoolEval_size v xs ψ Γ Δ
      set S := seqSize (posLits v xs ++ Γ) (negLits v xs ++ Δ)
      set Q := qSize (φ.inst xs) + qSize (ψ.inst xs) + 1
      have hDist : 3 * (φ.size + ψ.size + 1) * (S + Q) =
          3 * φ.size * (S + Q) + 3 * ψ.size * (S + Q) + 3 * (S + Q) := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]; omega
      refine ⟨fun ht => ?_, fun hf => ?_⟩
      · simp only [g0StarBoolEval]
        split
        · next hφ =>
            have b1 := Nat.le_trans (ih1.2 hφ) (Nat.mul_le_mul_left _ (by omega : S + qSize (φ.inst xs) ≤ S + Q))
            simp only [gStarSize, BoolForm.size, BoolForm.inst, qSize]
            change _ ≤ 3 * (φ.size + ψ.size + 1) * (S + Q)
            rw [hDist]
            have hR1 : seqSize (posLits v xs ++ Γ)
                (QForm.imp (φ.inst xs) (ψ.inst xs) :: (negLits v xs ++ Δ)) ≤ S + Q := by
              simp only [S, Q, seqSize, qListSize, qSize]; omega
            have hR2 : seqSize (φ.inst xs :: (posLits v xs ++ Γ)) (ψ.inst xs :: (negLits v xs ++ Δ)) ≤ S + Q := by
              simp only [S, Q, seqSize, qListSize, qSize]; omega
            exact Nat.le_trans (Nat.add_le_add hR1 (Nat.add_le_add hR2 b1)) (by omega)
        · next hφ =>
            have hψ : ψ.eval v = true := by
              simp only [BoolForm.eval, hφ, Bool.not_true, Bool.false_or] at ht; exact ht
            have b2 := Nat.le_trans (ih2.1 hψ) (Nat.mul_le_mul_left _ (by omega : S + qSize (ψ.inst xs) ≤ S + Q))
            simp only [gStarSize, BoolForm.size, BoolForm.inst, qSize]
            change _ ≤ 3 * (φ.size + ψ.size + 1) * (S + Q)
            rw [hDist]
            have hR1 : seqSize (posLits v xs ++ Γ)
                (QForm.imp (φ.inst xs) (ψ.inst xs) :: (negLits v xs ++ Δ)) ≤ S + Q := by
              simp only [S, Q, seqSize, qListSize, qSize]; omega
            have hR2 : seqSize (φ.inst xs :: (posLits v xs ++ Γ)) (ψ.inst xs :: (negLits v xs ++ Δ)) ≤ S + Q := by
              simp only [S, Q, seqSize, qListSize, qSize]; omega
            exact Nat.le_trans (Nat.add_le_add hR1 (Nat.add_le_add hR2 b2)) (by omega)
      · have h12 : φ.eval v = true ∧ ψ.eval v = false := by
          simp only [BoolForm.eval, Bool.or_eq_false_iff, Bool.not_eq_false'] at hf; exact hf
        have b1 := Nat.le_trans (ih1.1 h12.1) (Nat.mul_le_mul_left _ (by omega : S + qSize (φ.inst xs) ≤ S + Q))
        have b2 := Nat.le_trans (ih2.2 h12.2) (Nat.mul_le_mul_left _ (by omega : S + qSize (ψ.inst xs) ≤ S + Q))
        simp only [g0StarBoolEval, gStarSize, BoolForm.size, BoolForm.inst, qSize]
        change _ ≤ 3 * (φ.size + ψ.size + 1) * (S + Q)
        rw [hDist]
        have hRoot : seqSize (QForm.imp (φ.inst xs) (ψ.inst xs) :: (posLits v xs ++ Γ))
            (negLits v xs ++ Δ) ≤ S + Q := by
          simp only [S, Q, seqSize, qListSize, qSize]; omega
        exact Nat.le_trans (Nat.add_le_add hRoot (Nat.add_le_add b1 b2)) (by omega)

/-- Decidable semantic check whether a `BoolForm k` sequent `Γs ⊢ Δs` holds under valuation `v`. -/
def boolSeqHoldsAt {k : Nat} (v : Fin k → Bool) (Γs Δs : List (BoolForm k)) : Bool :=
  Γs.any (fun g => !(g.eval v)) || Δs.any (fun d => d.eval v)

/-- Constructive `G_0^*` derivation of `posLits v xs ++ Γs.inst ++ Γ ⊢ Δs.inst ++ negLits v xs ++ Δ`
for a single valuation `v` where `boolSeqHoldsAt v Γs Δs = true`. -/
def g0StarBoolSeqAt {k : Nat} (v : Fin k → Bool) (xs : Fin k → QForm)
    (Γs Δs : List (BoolForm k)) (Γ Δ : List QForm)
    (h : boolSeqHoldsAt v Γs Δs = true) :
    GStarProof 0 (posLits v xs ++ (Γs.map (BoolForm.inst xs) ++ Γ))
      (negLits v xs ++ (Δs.map (BoolForm.inst xs) ++ Δ)) :=
  match hL : Γs.find? (fun g => !(g.eval v)) with
  | some g =>
      have hgMem : g ∈ Γs := List.mem_of_find?_eq_some hL
      have hgFalse : g.eval v = false := by
        have h1 := List.find?_some hL; simpa only [Bool.not_eq_true'] using h1
      let d0 := (g0StarBoolEval v xs g (Γs.map (BoolForm.inst xs) ++ Γ)
        (Δs.map (BoolForm.inst xs) ++ Δ)).2 hgFalse
      have hIn : g.inst xs ∈ posLits v xs ++ (Γs.map (BoolForm.inst xs) ++ Γ) :=
        List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨g, hgMem, rfl⟩))
      gStarContractIntoL hIn d0
  | none =>
      match hR : Δs.find? (fun d => d.eval v) with
      | some d =>
          have hdMem : d ∈ Δs := List.mem_of_find?_eq_some hR
          have hdTrue : d.eval v = true := List.find?_some hR
          let d0 := (g0StarBoolEval v xs d (Γs.map (BoolForm.inst xs) ++ Γ)
            (Δs.map (BoolForm.inst xs) ++ Δ)).1 hdTrue
          have hIn : d.inst xs ∈ negLits v xs ++ (Δs.map (BoolForm.inst xs) ++ Δ) :=
            List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨d, hdMem, rfl⟩))
          gStarContractIntoR hIn d0
      | none =>
          absurd h (by
            have h1 : Γs.any (fun g => !(g.eval v)) = false := by
              rw [List.any_eq_false]; intro g hg
              have := List.find?_eq_none.mp hL g hg
              cases hgv : g.eval v <;> simp_all
            have h2 : Δs.any (fun d => d.eval v) = false := by
              rw [List.any_eq_false]; intro d hd
              have := List.find?_eq_none.mp hR d hd
              cases hdv : d.eval v <;> simp_all
            simp [boolSeqHoldsAt, h1, h2])

private def g0StarStepTrue {k : Nat} (xs : Fin (k + 1) → QForm) (Γ Δ : List QForm)
    (h : ∀ v : Fin (k + 1) → Bool, GStarProof 0 (posLits v xs ++ Γ) (negLits v xs ++ Δ))
    (v' : Fin k → Bool) :
    GStarProof 0 (posLits v' (fun j => xs j.succ) ++ (xs 0 :: Γ))
      (negLits v' (fun j => xs j.succ) ++ Δ) :=
  let v : Fin (k + 1) → Bool := Fin.cases true v'
  let d0 : GStarProof 0 (posLits v xs ++ Γ) (negLits v xs ++ Δ) := h v
  let d1 : GStarProof 0 ([] ++ xs 0 :: (posLits v' (fun j => xs j.succ) ++ Γ))
      (negLits v' (fun j => xs j.succ) ++ Δ) :=
    gStarCastL (by simp [posLits, v]) (gStarCastR (by simp [negLits, v]) d0)
  gStarCastL (by simp) (gStarMoveLRight [] (xs 0) (posLits v' (fun j => xs j.succ)) (suf := Γ) d1)

private def g0StarStepFalse {k : Nat} (xs : Fin (k + 1) → QForm) (Γ Δ : List QForm)
    (h : ∀ v : Fin (k + 1) → Bool, GStarProof 0 (posLits v xs ++ Γ) (negLits v xs ++ Δ))
    (v' : Fin k → Bool) :
    GStarProof 0 (posLits v' (fun j => xs j.succ) ++ Γ)
      (negLits v' (fun j => xs j.succ) ++ (xs 0 :: Δ)) :=
  let v : Fin (k + 1) → Bool := Fin.cases false v'
  let d0 : GStarProof 0 (posLits v xs ++ Γ) (negLits v xs ++ Δ) := h v
  let d1 : GStarProof 0 (posLits v' (fun j => xs j.succ) ++ Γ)
      ([] ++ xs 0 :: (negLits v' (fun j => xs j.succ) ++ Δ)) :=
    gStarCastL (by simp [posLits, v]) (gStarCastR (by simp [negLits, v]) d0)
  gStarCastR (by simp) (gStarMoveRRight [] (xs 0) (negLits v' (fun j => xs j.succ)) (suf := Δ) d1)

/-- Eliminate all `k` Boolean variables from a family of valuation-indexed `G_0^*` proofs
`posLits v xs ++ Γ ⊢ negLits v xs ++ Δ` via `k` quantifier-free cuts, yielding `Γ ⊢ Δ`. -/
def g0StarCutElimBool :
    ∀ {k : Nat} (xs : Fin k → QForm) (_hQF : ∀ j, IsQFree (xs j) = true)
      (Γ Δ : List QForm),
      (∀ v : Fin k → Bool, GStarProof 0 (posLits v xs ++ Γ) (negLits v xs ++ Δ)) →
      GStarProof 0 Γ Δ
  | 0, _, _, _, _, h => h Fin.elim0
  | _ + 1, xs, hQF, Γ, Δ, h =>
      let dTrue : GStarProof 0 (xs 0 :: Γ) Δ :=
        g0StarCutElimBool (fun j => xs j.succ) (fun j => hQF j.succ) (xs 0 :: Γ) Δ
          (g0StarStepTrue xs Γ Δ h)
      let dFalse : GStarProof 0 Γ (xs 0 :: Δ) :=
        g0StarCutElimBool (fun j => xs j.succ) (fun j => hQF j.succ) Γ (xs 0 :: Δ)
          (g0StarStepFalse xs Γ Δ h)
      .cut (xs 0) (hQF 0) dFalse dTrue

/-- **Constructive `G_0^*` Propositional Completeness (`g0StarOfBoolValid`):**
For any quantifier-free atoms `xs : Fin k → QForm` and valid `BoolForm k` sequent `Γs ⊢ Δs`,
produces an explicit choice-free `GStarProof 0 (Γs.inst ++ Γ) (Δs.inst ++ Δ)`. -/
def g0StarOfBoolValid {k : Nat} (xs : Fin k → QForm) (hQF : ∀ j, IsQFree (xs j) = true)
    (Γs Δs : List (BoolForm k)) (Γ Δ : List QForm)
    (hValid : ∀ v : Fin k → Bool, boolSeqHoldsAt v Γs Δs = true) :
    GStarProof 0 (Γs.map (BoolForm.inst xs) ++ Γ) (Δs.map (BoolForm.inst xs) ++ Δ) :=
  g0StarCutElimBool xs hQF (Γs.map (BoolForm.inst xs) ++ Γ) (Δs.map (BoolForm.inst xs) ++ Δ)
    (fun v => g0StarBoolSeqAt v xs Γs Δs Γ Δ (hValid v))

/-- Auxiliary size bound for `g0StarCutElimBool` when every valuation leaf has size `≤ B` and every
atom `xs j` has `qSize (xs j) ≤ A`. -/
theorem g0StarCutElimBool_size :
    ∀ {k : Nat} (xs : Fin k → QForm) (hQF : ∀ j, IsQFree (xs j) = true)
      (Γ Δ : List QForm) (B A : Nat)
      (_hxs : ∀ j, qSize (xs j) ≤ A)
      (h : ∀ v : Fin k → Bool, GStarProof 0 (posLits v xs ++ Γ) (negLits v xs ++ Δ))
      (_hB : ∀ v, gStarSize (h v) ≤ B),
      gStarSize (g0StarCutElimBool xs hQF Γ Δ h) ≤
        2 ^ k * (B + (k * k + k) * (seqSize Γ Δ + k * A))
  | 0, _, _, _, _, _, _, _, _, hB => by
      have h0 := hB Fin.elim0
      simp only [g0StarCutElimBool, Nat.pow_zero, Nat.one_mul, Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
      exact h0
  | k + 1, xs, hQF, Γ, Δ, B, A, hxs, h, hB => by
      dsimp only [g0StarCutElimBool]
      set S := seqSize Γ Δ
      set M := S + (k + 1) * A
      have h0 : qSize (xs 0) ≤ A := hxs 0
      have hS_t : seqSize (xs 0 :: Γ) Δ ≤ S + A := by simp only [S, seqSize, qListSize]; omega
      have hS_f : seqSize Γ (xs 0 :: Δ) ≤ S + A := by simp only [S, seqSize, qListSize]; omega
      have hLenPos : ∀ v' : Fin k → Bool, (posLits v' (fun j => xs j.succ)).length ≤ k := by
        intro v'
        have hgen : ∀ {m : Nat} (w : Fin m → Bool) (ys : Fin m → QForm), (posLits w ys).length ≤ m := by
          intro m
          induction m with
          | zero => intro _ _; exact Nat.le_refl 0
          | succ m' ih =>
              intro w ys; simp only [posLits, List.length_append]
              have := ih (fun j => w j.succ) (fun j => ys j.succ)
              cases w 0 <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_singleton, List.length_nil] <;> omega
        exact hgen v' _
      have hLenNeg : ∀ v' : Fin k → Bool, (negLits v' (fun j => xs j.succ)).length ≤ k := by
        intro v'
        have hgen : ∀ {m : Nat} (w : Fin m → Bool) (ys : Fin m → QForm), (negLits w ys).length ≤ m := by
          intro m
          induction m with
          | zero => intro _ _; exact Nat.le_refl 0
          | succ m' ih =>
              intro w ys; simp only [negLits, List.length_append]
              have := ih (fun j => w j.succ) (fun j => ys j.succ)
              cases w 0 <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_singleton, List.length_nil] <;> omega
        exact hgen v' _
      have hBt : ∀ v' : Fin k → Bool, gStarSize (g0StarStepTrue xs Γ Δ h v') ≤ B + k * M := by
        intro v'
        dsimp only [g0StarStepTrue]
        rw [gStarSize_castL]
        refine Nat.le_trans (gStarMoveLRight_size [] (xs 0) (posLits v' (fun j => xs j.succ)) (suf := Γ) _) ?_
        simp only [gStarSize_castL, gStarSize_castR]
        have hPN := qListSize_posLits_add_negLits v' (fun j => xs j.succ) A (fun j => hxs j.succ)
        have hSeq : seqSize ([] ++ posLits v' (fun j => xs j.succ) ++ [xs 0] ++ Γ)
            (negLits v' (fun j => xs j.succ) ++ Δ) ≤ M := by
          simp only [M, S, seqSize, List.nil_append, qListSize_append, qListSize, Nat.add_mul, Nat.one_mul]; omega
        have hProd := Nat.mul_le_mul (hLenPos v') hSeq
        have hBv := hB (Fin.cases true v')
        omega
      have hBf : ∀ v' : Fin k → Bool, gStarSize (g0StarStepFalse xs Γ Δ h v') ≤ B + k * M := by
        intro v'
        dsimp only [g0StarStepFalse]
        rw [gStarSize_castR]
        refine Nat.le_trans (gStarMoveRRight_size [] (xs 0) (negLits v' (fun j => xs j.succ)) (suf := Δ) _) ?_
        simp only [gStarSize_castL, gStarSize_castR]
        have hPN := qListSize_posLits_add_negLits v' (fun j => xs j.succ) A (fun j => hxs j.succ)
        have hSeq : seqSize (posLits v' (fun j => xs j.succ) ++ Γ)
            ([] ++ negLits v' (fun j => xs j.succ) ++ [xs 0] ++ Δ) ≤ M := by
          simp only [M, S, seqSize, List.nil_append, qListSize_append, qListSize, Nat.add_mul, Nat.one_mul]; omega
        have hProd := Nat.mul_le_mul (hLenNeg v') hSeq
        have hBv := hB (Fin.cases false v')
        omega
      have ihT := g0StarCutElimBool_size (fun j => xs j.succ) (fun j => hQF j.succ) (xs 0 :: Γ) Δ
        (B + k * M) A (fun j => hxs j.succ) (g0StarStepTrue xs Γ Δ h) hBt
      have ihF := g0StarCutElimBool_size (fun j => xs j.succ) (fun j => hQF j.succ) Γ (xs 0 :: Δ)
        (B + k * M) A (fun j => hxs j.succ) (g0StarStepFalse xs Γ Δ h) hBf
      have hM1 : (k * k + k) * (seqSize (xs 0 :: Γ) Δ + k * A) ≤ (k * k + k) * M := by
        apply Nat.mul_le_mul_left
        simp only [M, Nat.add_mul, Nat.one_mul]; omega
      have hM2 : (k * k + k) * (seqSize Γ (xs 0 :: Δ) + k * A) ≤ (k * k + k) * M := by
        apply Nat.mul_le_mul_left
        simp only [M, Nat.add_mul, Nat.one_mul]; omega
      have hSumKM : k * M + (k * k + k) * M = (k * k + 2 * k) * M := by
        rw [← Nat.add_mul]; congr 1; omega
      have hT' : 2 ^ k * (B + k * M + (k * k + k) * (seqSize (xs 0 :: Γ) Δ + k * A)) ≤
          2 ^ k * (B + (k * k + 2 * k) * M) := by
        apply Nat.mul_le_mul_left
        omega
      have hF' : 2 ^ k * (B + k * M + (k * k + k) * (seqSize Γ (xs 0 :: Δ) + k * A)) ≤
          2 ^ k * (B + (k * k + 2 * k) * M) := by
        apply Nat.mul_le_mul_left
        omega
      have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hSLe : S ≤ 2 ^ k * M :=
        Nat.le_trans (by simp only [M]; omega) (Nat.le_mul_of_pos_left _ h2k)
      have hCoeff : 2 * (k * k + 2 * k) + 1 ≤ 2 * ((k + 1) * (k + 1) + (k + 1)) := by
        have hsq : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
          simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
        omega
      have hComb : 2 ^ k * (B + (k * k + 2 * k) * M) + 2 ^ k * (B + (k * k + 2 * k) * M) + 2 ^ k * M ≤
          2 ^ (k + 1) * (B + ((k + 1) * (k + 1) + (k + 1)) * M) := by
        have hPow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
        rw [hPow, Nat.mul_assoc]
        have hL : 2 ^ k * (B + (k * k + 2 * k) * M) + 2 ^ k * (B + (k * k + 2 * k) * M) + 2 ^ k * M =
            2 ^ k * (2 * B + (2 * (k * k + 2 * k) + 1) * M) := by
          rw [← Nat.mul_add, ← Nat.mul_add]
          congr 1
          simp only [Nat.add_mul, Nat.one_mul, Nat.two_mul]
          omega
        have hR : 2 * (B + ((k + 1) * (k + 1) + (k + 1)) * M) =
            2 * B + 2 * ((k + 1) * (k + 1) + (k + 1)) * M := by
          rw [Nat.mul_add, Nat.mul_assoc]
        rw [hL, hR]
        exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right M hCoeff) _)
      simp only [gStarSize]
      omega

/-- Concrete `BoolForm` variables `0, 1, 2, 3` for ergonomic small tautologies. -/
abbrev bf0 {k : Nat} [NeZero k] : BoolForm k := .var ⟨0, Nat.pos_of_ne_zero (NeZero.ne k)⟩

/-- Helper: `BoolForm` variable `1` for `k ≥ 2`. -/
abbrev bf1 {k : Nat} (h : 1 < k := by decide) : BoolForm k := .var ⟨1, h⟩

/-- Helper: `BoolForm` variable `2` for `k ≥ 3`. -/
abbrev bf2 {k : Nat} (h : 2 < k := by decide) : BoolForm k := .var ⟨2, h⟩

/-- Helper: `BoolForm` variable `3` for `k ≥ 4`. -/
abbrev bf3 {k : Nat} (h : 3 < k := by decide) : BoolForm k := .var ⟨3, h⟩

/-- Substitute constant Boolean `b` for variable `0` of `BoolForm (k + 1)`. -/
def BoolForm.subst0 {k : Nat} (b : Bool) : BoolForm (k + 1) → BoolForm k
  | .bot => .bot
  | .top => .top
  | .var i => Fin.cases (if b then .top else .bot) BoolForm.var i
  | .neg φ => .neg (φ.subst0 b)
  | .and φ ψ => .and (φ.subst0 b) (ψ.subst0 b)
  | .or φ ψ => .or (φ.subst0 b) (ψ.subst0 b)
  | .imp φ ψ => .imp (φ.subst0 b) (ψ.subst0 b)

/-- Exhaustive decidable check that `boolSeqHoldsAt v Γs Δs = true` for all `v : Fin k → Bool`. -/
def boolSeqValidAll : ∀ {k : Nat}, List (BoolForm k) → List (BoolForm k) → Bool
  | 0, Γs, Δs => boolSeqHoldsAt Fin.elim0 Γs Δs
  | _ + 1, Γs, Δs =>
      boolSeqValidAll (Γs.map (BoolForm.subst0 false)) (Δs.map (BoolForm.subst0 false)) &&
      boolSeqValidAll (Γs.map (BoolForm.subst0 true)) (Δs.map (BoolForm.subst0 true))

private theorem boolForm_eval_subst0 {k : Nat} (b : Bool) (v : Fin k → Bool) :
    ∀ φ : BoolForm (k + 1), (φ.subst0 b).eval v = φ.eval (Fin.cases b v)
  | .bot | .top => rfl
  | .var i => by
      cases i using Fin.cases with
      | zero => cases b <;> rfl
      | succ j => rfl
  | .neg φ => congrArg Bool.not (boolForm_eval_subst0 b v φ)
  | .and φ ψ => congrArg₂ Bool.and (boolForm_eval_subst0 b v φ) (boolForm_eval_subst0 b v ψ)
  | .or φ ψ => congrArg₂ Bool.or (boolForm_eval_subst0 b v φ) (boolForm_eval_subst0 b v ψ)
  | .imp φ ψ => congrArg₂ (fun x y => !x || y) (boolForm_eval_subst0 b v φ) (boolForm_eval_subst0 b v ψ)

/-- Soundness of the decidable tautology checker `boolSeqValidAll`. -/
theorem boolSeqValidAll_sound :
    ∀ {k : Nat} {Γs Δs : List (BoolForm k)},
      boolSeqValidAll Γs Δs = true → ∀ v : Fin k → Bool, boolSeqHoldsAt v Γs Δs = true
  | 0, Γs, Δs, h, v => by
      have hv : v = Fin.elim0 := funext fun i => Fin.elim0 i
      rw [hv]; exact h
  | k + 1, Γs, Δs, h, v => by
      simp only [boolSeqValidAll, Bool.and_eq_true] at h
      have hCases : v = Fin.cases (v 0) (fun j => v j.succ) := by
        funext i; cases i using Fin.cases <;> rfl
      have hSub : ∀ (b : Bool),
          boolSeqValidAll (Γs.map (BoolForm.subst0 b)) (Δs.map (BoolForm.subst0 b)) = true →
          boolSeqHoldsAt (Fin.cases b (fun j => v j.succ)) Γs Δs = true := by
        intro b hb
        have hih := boolSeqValidAll_sound hb (fun j => v j.succ)
        simp only [boolSeqHoldsAt, List.any_map, Bool.or_eq_true, List.any_eq_true] at hih ⊢
        rcases hih with ⟨g, hg, hgv⟩ | ⟨d, hd, hdv⟩
        · left; refine ⟨g, hg, ?_⟩
          simpa only [Function.comp_apply, boolForm_eval_subst0] using hgv
        · right; refine ⟨d, hd, ?_⟩
          simpa only [Function.comp_apply, boolForm_eval_subst0] using hdv
      rw [hCases]
      cases hb : v 0
      · exact hSub false h.1
      · exact hSub true h.2

private theorem g0StarBoolSeqAt_size {k : Nat} (v : Fin k → Bool) (xs : Fin k → QForm)
    (Γs Δs : List (BoolForm k)) (Γ Δ : List QForm) (h : boolSeqHoldsAt v Γs Δs = true)
    (A M : Nat) (hA : 1 ≤ A) (hxs : ∀ j, qSize (xs j) ≤ A)
    (hM : (∀ g ∈ Γs, g.size ≤ M) ∧ (∀ d ∈ Δs, d.size ≤ M)) :
    gStarSize (g0StarBoolSeqAt v xs Γs Δs Γ Δ h) ≤
      (3 * M + 2 * (k + Γs.length + Δs.length + Γ.length + Δ.length) + 1) *
        (seqSize (Γs.map (BoolForm.inst xs) ++ Γ) (Δs.map (BoolForm.inst xs) ++ Δ) + (k + M) * A) := by
  dsimp only [g0StarBoolSeqAt]
  set Γ' := Γs.map (BoolForm.inst xs) ++ Γ
  set Δ' := Δs.map (BoolForm.inst xs) ++ Δ
  set S := seqSize Γ' Δ'
  have hPN := qListSize_posLits_add_negLits v xs A hxs
  have hLenPos : (posLits v xs).length ≤ k := by
    have hgen : ∀ {m : Nat} (w : Fin m → Bool) (ys : Fin m → QForm), (posLits w ys).length ≤ m := by
      intro m; induction m with
      | zero => intro _ _; exact Nat.le_refl 0
      | succ m' ih =>
          intro w ys; simp only [posLits, List.length_append]
          have := ih (fun j => w j.succ) (fun j => ys j.succ)
          cases w 0 <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_singleton, List.length_nil] <;> omega
    exact hgen v xs
  have hLenNeg : (negLits v xs).length ≤ k := by
    have hgen : ∀ {m : Nat} (w : Fin m → Bool) (ys : Fin m → QForm), (negLits w ys).length ≤ m := by
      intro m; induction m with
      | zero => intro _ _; exact Nat.le_refl 0
      | succ m' ih =>
          intro w ys; simp only [negLits, List.length_append]
          have := ih (fun j => w j.succ) (fun j => ys j.succ)
          cases w 0 <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_singleton, List.length_nil] <;> omega
    exact hgen v xs
  split
  · next g hL =>
      have hgMem : g ∈ Γs := List.mem_of_find?_eq_some hL
      have hgFalse : g.eval v = false := by
        have := List.find?_some hL; simpa only [Bool.not_eq_true'] using this
      have hgSz : g.size ≤ M := hM.1 g hgMem
      have hqSz : qSize (g.inst xs) ≤ M * A :=
        Nat.le_trans (BoolForm.qSize_inst_le xs A hA hxs g) (Nat.mul_le_mul_right A hgSz)
      have hIn : g.inst xs ∈ posLits v xs ++ Γ' :=
        List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨g, hgMem, rfl⟩))
      set d0 := (g0StarBoolEval v xs g Γ' Δ').2 hgFalse
      have h1 := gStarContractIntoL_size hIn d0
      have h2 := (g0StarBoolEval_size v xs g Γ' Δ').2 hgFalse
      have hSeq : seqSize (posLits v xs ++ Γ') (negLits v xs ++ Δ') + qSize (g.inst xs) ≤
          S + (k + M) * A := by
        simp only [S, seqSize, qListSize_append, Nat.add_mul]; omega
      have hSeq2 : seqSize (g.inst xs :: (posLits v xs ++ Γ')) (negLits v xs ++ Δ') ≤
          S + (k + M) * A := by
        simp only [S, seqSize, qListSize_append, qListSize, Nat.add_mul]; omega
      have hLlen : (posLits v xs ++ Γ').length ≤ k + Γs.length + Δs.length + Γ.length + Δ.length := by
        simp only [Γ', List.length_append, List.length_map]; omega
      have hA1 : 3 * g.size * (seqSize (posLits v xs ++ Γ') (negLits v xs ++ Δ') + qSize (g.inst xs)) ≤
          3 * M * (S + (k + M) * A) := Nat.mul_le_mul (by omega) hSeq
      have hA2 : (2 * (posLits v xs ++ Γ').length + 1) *
            seqSize (g.inst xs :: (posLits v xs ++ Γ')) (negLits v xs ++ Δ') ≤
          (2 * (k + Γs.length + Δs.length + Γ.length + Δ.length) + 1) * (S + (k + M) * A) :=
        Nat.mul_le_mul (by omega) hSeq2
      rw [Nat.add_assoc, Nat.add_mul]
      exact Nat.le_trans h1 (Nat.add_le_add (Nat.le_trans h2 hA1) hA2)
  · next hL =>
      split
      · next d hR =>
          have hdMem : d ∈ Δs := List.mem_of_find?_eq_some hR
          have hdTrue : d.eval v = true := List.find?_some hR
          have hdSz : d.size ≤ M := hM.2 d hdMem
          have hqSz : qSize (d.inst xs) ≤ M * A :=
            Nat.le_trans (BoolForm.qSize_inst_le xs A hA hxs d) (Nat.mul_le_mul_right A hdSz)
          have hIn : d.inst xs ∈ negLits v xs ++ Δ' :=
            List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨d, hdMem, rfl⟩))
          set d0 := (g0StarBoolEval v xs d Γ' Δ').1 hdTrue
          have h1 := gStarContractIntoR_size hIn d0
          have h2 := (g0StarBoolEval_size v xs d Γ' Δ').1 hdTrue
          have hSeq : seqSize (posLits v xs ++ Γ') (negLits v xs ++ Δ') + qSize (d.inst xs) ≤
              S + (k + M) * A := by
            simp only [S, seqSize, qListSize_append, Nat.add_mul]; omega
          have hSeq2 : seqSize (posLits v xs ++ Γ') (d.inst xs :: (negLits v xs ++ Δ')) ≤
              S + (k + M) * A := by
            simp only [S, seqSize, qListSize_append, qListSize, Nat.add_mul]; omega
          have hLlen : (negLits v xs ++ Δ').length ≤ k + Γs.length + Δs.length + Γ.length + Δ.length := by
            simp only [Δ', List.length_append, List.length_map]; omega
          have hA1 : 3 * d.size * (seqSize (posLits v xs ++ Γ') (negLits v xs ++ Δ') + qSize (d.inst xs)) ≤
              3 * M * (S + (k + M) * A) := Nat.mul_le_mul (by omega) hSeq
          have hA2 : (2 * (negLits v xs ++ Δ').length + 1) *
                seqSize (posLits v xs ++ Γ') (d.inst xs :: (negLits v xs ++ Δ')) ≤
              (2 * (k + Γs.length + Δs.length + Γ.length + Δ.length) + 1) * (S + (k + M) * A) :=
            Nat.mul_le_mul (by omega) hSeq2
          rw [Nat.add_assoc, Nat.add_mul]
          exact Nat.le_trans h1 (Nat.add_le_add (Nat.le_trans h2 hA1) hA2)
      · next hR =>
          exfalso
          have h1 : Γs.any (fun g => !(g.eval v)) = false := by
            rw [List.any_eq_false]; intro g hg
            have := List.find?_eq_none.mp hL g hg
            cases hgv : g.eval v <;> simp_all
          have h2 : Δs.any (fun d => d.eval v) = false := by
            rw [List.any_eq_false]; intro d hd
            have := List.find?_eq_none.mp hR d hd
            cases hdv : d.eval v <;> simp_all
          simp [boolSeqHoldsAt, h1, h2] at h

/-- Clean `O(seqSize)` size bound for `g0StarOfBoolValid` for fixed `k` and fixed schema `Γs, Δs`. -/
theorem g0StarOfBoolValid_size {k : Nat} (xs : Fin k → QForm) (hQF : ∀ j, IsQFree (xs j) = true)
    (Γs Δs : List (BoolForm k)) (Γ Δ : List QForm)
    (hValid : ∀ v : Fin k → Bool, boolSeqHoldsAt v Γs Δs = true)
    (A M : Nat) (hA : 1 ≤ A) (hxs : ∀ j, qSize (xs j) ≤ A)
    (hM : (∀ g ∈ Γs, g.size ≤ M) ∧ (∀ d ∈ Δs, d.size ≤ M)) :
    gStarSize (g0StarOfBoolValid xs hQF Γs Δs Γ Δ hValid) ≤
      2 ^ k * ((3 * M + 2 * (k + Γs.length + Δs.length + Γ.length + Δ.length) + 1 + (k * k + k)) *
        (seqSize (Γs.map (BoolForm.inst xs) ++ Γ) (Δs.map (BoolForm.inst xs) ++ Δ) + (k + M) * A)) := by
  dsimp only [g0StarOfBoolValid]
  set Γ' := Γs.map (BoolForm.inst xs) ++ Γ
  set Δ' := Δs.map (BoolForm.inst xs) ++ Δ
  set S := seqSize Γ' Δ'
  set C := 3 * M + 2 * (k + Γs.length + Δs.length + Γ.length + Δ.length) + 1
  set B := C * (S + (k + M) * A)
  have h1 := g0StarCutElimBool_size xs hQF Γ' Δ' B A hxs
    (fun v => g0StarBoolSeqAt v xs Γs Δs Γ Δ (hValid v))
    (fun v => g0StarBoolSeqAt_size v xs Γs Δs Γ Δ (hValid v) A M hA hxs hM)
  refine Nat.le_trans h1 (Nat.mul_le_mul_left (2 ^ k) ?_)
  have hKM : S + k * A ≤ S + (k + M) * A := by simp only [Nat.add_mul]; omega
  have h2 : (k * k + k) * (S + k * A) ≤ (k * k + k) * (S + (k + M) * A) :=
    Nat.mul_le_mul_left _ hKM
  have hSplit : (C + (k * k + k)) * (S + (k + M) * A) =
      B + (k * k + k) * (S + (k + M) * A) := Nat.add_mul C (k * k + k) (S + (k + M) * A)
  rw [hSplit]
  exact Nat.add_le_add_left h2 B

/-- Instantiating any `BoolForm k` with quantifier-free atoms produces a quantifier-free `QForm`. -/
theorem BoolForm.isQFree_inst {k : Nat} {xs : Fin k → QForm} (hQF : ∀ j, IsQFree (xs j) = true) :
    ∀ φ : BoolForm k, IsQFree (φ.inst xs) = true
  | .bot | .top => rfl
  | .var j => hQF j
  | .neg φ => BoolForm.isQFree_inst hQF φ
  | .and φ ψ | .or φ ψ | .imp φ ψ => by
      have h1 := BoolForm.isQFree_inst hQF φ
      have h2 := BoolForm.isQFree_inst hQF ψ
      simp only [BoolForm.inst, IsQFree, noQuant, lcQ, Bool.and_eq_true] at h1 h2 ⊢
      exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩

/-- Apply a decidably valid `k`-atom Boolean inference `Γs ⊢ goal` inside any ambient sequent
`Γ ⊢ goal.inst xs :: Δ` whenever every premise in `Γs` already appears in `Γ`. -/
def g0StarRule {k : Nat} (xs : Fin k → QForm) (hQF : ∀ j, IsQFree (xs j) = true)
    (Γs : List (BoolForm k)) (goal : BoolForm k) (Γ Δ : List QForm)
    (hValid : boolSeqValidAll Γs [goal] = true)
    (hIn : ∀ g ∈ Γs, g.inst xs ∈ Γ) :
    GStarProof 0 Γ (goal.inst xs :: Δ) :=
  gStarAbsorbPrefixL (Γs.map (BoolForm.inst xs))
    (fun f hf => by rcases List.mem_map.mp hf with ⟨g, hg, rfl⟩; exact hIn g hg)
    (g0StarOfBoolValid xs hQF Γs [goal] Γ Δ (boolSeqValidAll_sound hValid))

/-- Apply a decidably valid `k`-atom refutation `Γs ⊢ ∅` inside `Γ ⊢ Δ` whenever every premise in
`Γs` already appears in `Γ`. -/
def g0StarRuleBot {k : Nat} (xs : Fin k → QForm) (hQF : ∀ j, IsQFree (xs j) = true)
    (Γs : List (BoolForm k)) (Γ Δ : List QForm)
    (hValid : boolSeqValidAll Γs [] = true)
    (hIn : ∀ g ∈ Γs, g.inst xs ∈ Γ) :
    GStarProof 0 Γ Δ :=
  gStarAbsorbPrefixL (Γs.map (BoolForm.inst xs))
    (fun f hf => by rcases List.mem_map.mp hf with ⟨g, hg, rfl⟩; exact hIn g hg)
    (g0StarOfBoolValid xs hQF Γs [] Γ Δ (boolSeqValidAll_sound hValid))

private theorem qListSize_map_inst_le {k : Nat} (xs : Fin k → QForm) (A M : Nat) (hA : 1 ≤ A)
    (hxs : ∀ j, qSize (xs j) ≤ A) :
    ∀ (fs : List (BoolForm k)), (∀ g ∈ fs, g.size ≤ M) →
      qListSize (fs.map (BoolForm.inst xs)) ≤ fs.length * (M * A)
  | [], _ => Nat.zero_le _
  | g :: rest, hM => by
      have ih := qListSize_map_inst_le xs A M hA hxs rest (fun x hx => hM x (List.mem_cons_of_mem _ hx))
      have h1 : qSize (g.inst xs) ≤ M * A :=
        Nat.le_trans (BoolForm.qSize_inst_le xs A hA hxs g) (Nat.mul_le_mul_right A (hM g List.mem_cons_self))
      simp only [List.map_cons, qListSize, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

/-- Uniform linear-in-`seqSize` size bound for `g0StarRule`. -/
theorem g0StarRule_size {k : Nat} (xs : Fin k → QForm) (hQF : ∀ j, IsQFree (xs j) = true)
    (Γs : List (BoolForm k)) (goal : BoolForm k) (Γ Δ : List QForm)
    (hValid : boolSeqValidAll Γs [goal] = true) (hIn : ∀ g ∈ Γs, g.inst xs ∈ Γ)
    (A M : Nat) (hA : 1 ≤ A) (hxs : ∀ j, qSize (xs j) ≤ A)
    (hM : (∀ g ∈ Γs, g.size ≤ M) ∧ goal.size ≤ M) :
    gStarSize (g0StarRule xs hQF Γs goal Γ Δ hValid hIn) ≤
      (2 ^ k * (3 * M + 2 * (k + Γs.length + 1 + Γ.length + Δ.length) + 1 + (k * k + k)) +
        Γs.length * (2 * (Γs.length + Γ.length) + 1)) *
        (seqSize Γ (goal.inst xs :: Δ) + (k + (Γs.length + 1) * M) * A) := by
  dsimp only [g0StarRule]
  set Γp := Γs.map (BoolForm.inst xs)
  have h1 := gStarAbsorbPrefixL_size Γp
    (fun f hf => by rcases List.mem_map.mp hf with ⟨g, hg, rfl⟩; exact hIn g hg)
    (g0StarOfBoolValid xs hQF Γs [goal] Γ Δ (boolSeqValidAll_sound hValid))
  have h2 := g0StarOfBoolValid_size xs hQF Γs [goal] Γ Δ (boolSeqValidAll_sound hValid) A M hA hxs
    ⟨hM.1, fun d hd => by rcases List.mem_singleton.mp hd with rfl; exact hM.2⟩
  have hLen : Γp.length = Γs.length := List.length_map ..
  have hQ : qListSize Γp ≤ Γs.length * (M * A) := qListSize_map_inst_le xs A M hA hxs Γs hM.1
  set S := seqSize Γ (goal.inst xs :: Δ)
  have hS1 : seqSize (Γp ++ Γ) (goal.inst xs :: Δ) + (k + M) * A ≤
      S + (k + (Γs.length + 1) * M) * A := by
    have hMul : Γs.length * (M * A) + (k + M) * A = (k + (Γs.length + 1) * M) * A := by
      simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]; omega
    simp only [S, seqSize, qListSize_append] at hQ ⊢
    omega
  have hS2 : seqSize (Γp ++ Γ) (goal.inst xs :: Δ) ≤ S + (k + (Γs.length + 1) * M) * A := by
    omega
  have hB1 : gStarSize (g0StarOfBoolValid xs hQF Γs [goal] Γ Δ (boolSeqValidAll_sound hValid)) ≤
      2 ^ k * (3 * M + 2 * (k + Γs.length + 1 + Γ.length + Δ.length) + 1 + (k * k + k)) *
        (S + (k + (Γs.length + 1) * M) * A) := by
    rw [Nat.mul_assoc]
    refine Nat.le_trans h2 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_))
    simpa only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] using hS1
  have hB2 : Γp.length * (2 * (Γp.length + Γ.length) + 1) * seqSize (Γp ++ Γ) (goal.inst xs :: Δ) ≤
      Γs.length * (2 * (Γs.length + Γ.length) + 1) * (S + (k + (Γs.length + 1) * M) * A) := by
    rw [hLen]
    exact Nat.mul_le_mul_left _ hS2
  rw [Nat.add_mul]
  exact Nat.le_trans h1 (Nat.add_le_add hB1 hB2)

/-- Uniform linear-in-`seqSize` size bound for `g0StarRuleBot`. -/
theorem g0StarRuleBot_size {k : Nat} (xs : Fin k → QForm) (hQF : ∀ j, IsQFree (xs j) = true)
    (Γs : List (BoolForm k)) (Γ Δ : List QForm)
    (hValid : boolSeqValidAll Γs [] = true) (hIn : ∀ g ∈ Γs, g.inst xs ∈ Γ)
    (A M : Nat) (hA : 1 ≤ A) (hxs : ∀ j, qSize (xs j) ≤ A) (hM : ∀ g ∈ Γs, g.size ≤ M) :
    gStarSize (g0StarRuleBot xs hQF Γs Γ Δ hValid hIn) ≤
      (2 ^ k * (3 * M + 2 * (k + Γs.length + 0 + Γ.length + Δ.length) + 1 + (k * k + k)) +
        Γs.length * (2 * (Γs.length + Γ.length) + 1)) *
        (seqSize Γ Δ + (k + (Γs.length + 1) * M) * A) := by
  dsimp only [g0StarRuleBot]
  set Γp := Γs.map (BoolForm.inst xs)
  have h1 := gStarAbsorbPrefixL_size Γp
    (fun f hf => by rcases List.mem_map.mp hf with ⟨g, hg, rfl⟩; exact hIn g hg)
    (g0StarOfBoolValid xs hQF Γs [] Γ Δ (boolSeqValidAll_sound hValid))
  have h2 := g0StarOfBoolValid_size xs hQF Γs [] Γ Δ (boolSeqValidAll_sound hValid) A M hA hxs
    ⟨hM, fun _ h => nomatch h⟩
  have hLen : Γp.length = Γs.length := List.length_map ..
  have hQ : qListSize Γp ≤ Γs.length * (M * A) := qListSize_map_inst_le xs A M hA hxs Γs hM
  set S := seqSize Γ Δ
  have hS1 : seqSize (Γp ++ Γ) Δ + (k + M) * A ≤ S + (k + (Γs.length + 1) * M) * A := by
    have hMul : Γs.length * (M * A) + (k + M) * A = (k + (Γs.length + 1) * M) * A := by
      simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]; omega
    simp only [S, seqSize, qListSize_append] at hQ ⊢
    omega
  have hS2 : seqSize (Γp ++ Γ) Δ ≤ S + (k + (Γs.length + 1) * M) * A := by omega
  have hB1 : gStarSize (g0StarOfBoolValid xs hQF Γs [] Γ Δ (boolSeqValidAll_sound hValid)) ≤
      2 ^ k * (3 * M + 2 * (k + Γs.length + 0 + Γ.length + Δ.length) + 1 + (k * k + k)) *
        (S + (k + (Γs.length + 1) * M) * A) := by
    rw [Nat.mul_assoc]
    refine Nat.le_trans h2 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_))
    simpa only [List.map_nil, List.nil_append] using hS1
  have hB2 : Γp.length * (2 * (Γp.length + Γ.length) + 1) * seqSize (Γp ++ Γ) Δ ≤
      Γs.length * (2 * (Γs.length + Γ.length) + 1) * (S + (k + (Γs.length + 1) * M) * A) := by
    rw [hLen]
    exact Nat.mul_le_mul_left _ hS2
  rw [Nat.add_mul]
  exact Nat.le_trans h1 (Nat.add_le_add hB1 hB2)

/-- Prefix accumulator list `[F (k - 1), ..., F 0]` for continuation-style `G_0^*` cut loops. -/
def accumList (F : Nat → QForm) : Nat → List QForm
  | 0 => []
  | k + 1 => F k :: accumList F k

/-- Length of `accumList F n` equals `n`. -/
@[simp] theorem accumList_length (F : Nat → QForm) : ∀ n, (accumList F n).length = n
  | 0 => rfl
  | k + 1 => congrArg Nat.succ (accumList_length F k)

/-- Membership characterization of `accumList F n`: `F j ∈ accumList F n` for every `j < n`. -/
theorem mem_accumList_of_lt (F : Nat → QForm) : ∀ {j n : Nat}, j < n → F j ∈ accumList F n
  | j, k + 1, hlt => by
      by_cases hjk : j = k
      · subst hjk; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_accumList_of_lt F (by omega))

/-- Total `qListSize` of `accumList F n` is at most `n * S` when every `F k` has size `≤ S`. -/
theorem qListSize_accumList_le (F : Nat → QForm) (S : Nat) :
    ∀ n, (∀ k < n, qSize (F k) ≤ S) → qListSize (accumList F n) ≤ n * S
  | 0, _ => Nat.zero_le _
  | k + 1, hS => by
      have ih := qListSize_accumList_le F S k (fun j hj => hS j (Nat.lt_succ_of_lt hj))
      have hk := hS k (Nat.lt_succ_self k)
      simp only [accumList, qListSize, Nat.add_mul, Nat.one_mul]; omega

/-- **Continuation-Style `G_0^*` Cut-Accumulator (`g0StarAccumCuts`):**
Given a base context `Γ`, a sequence of quantifier-free intermediate facts `F 0, ..., F (n - 1)`,
step derivations `accumList F k ++ Γ ⊢ F k :: Δ`, and a continuation `accumList F n ++ Γ ⊢ Δ`,
eliminates all `n` intermediate facts in strictly additive proof size (zero tree blowup). -/
def g0StarAccumCuts {Γ Δ : List QForm} (F : Nat → QForm) (hQF : ∀ k, IsQFree (F k) = true) :
    (n : Nat) →
    (∀ k < n, GStarProof 0 (accumList F k ++ Γ) (F k :: Δ)) →
    GStarProof 0 (accumList F n ++ Γ) Δ →
    GStarProof 0 Γ Δ
  | 0, _, dCont => dCont
  | n + 1, steps, dCont =>
      let dCut : GStarProof 0 (accumList F n ++ Γ) Δ :=
        .cut (F n) (hQF n) (steps n (Nat.lt_succ_self n)) dCont
      g0StarAccumCuts F hQF n (fun k hk => steps k (Nat.lt_succ_of_lt hk)) dCut

/-- Strictly additive size bound for `g0StarAccumCuts`. -/
theorem g0StarAccumCuts_size {Γ Δ : List QForm} (F : Nat → QForm) (hQF : ∀ k, IsQFree (F k) = true)
    (B S : Nat) :
    ∀ (n : Nat) (steps : ∀ k < n, GStarProof 0 (accumList F k ++ Γ) (F k :: Δ))
      (dCont : GStarProof 0 (accumList F n ++ Γ) Δ),
      (∀ k < n, qSize (F k) ≤ S) →
      (∀ k (hk : k < n), gStarSize (steps k hk) ≤ B) →
      gStarSize (g0StarAccumCuts F hQF n steps dCont) ≤
        gStarSize dCont + n * (B + seqSize Γ Δ + n * S)
  | 0, _, dCont, _, _ => by simp only [g0StarAccumCuts, Nat.zero_mul, Nat.add_zero]; exact Nat.le_refl _
  | n + 1, steps, dCont, hS, hB => by
      dsimp only [g0StarAccumCuts]
      set dCut : GStarProof 0 (accumList F n ++ Γ) Δ :=
        .cut (F n) (hQF n) (steps n (Nat.lt_succ_self n)) dCont
      have ih := g0StarAccumCuts_size F hQF B S n
        (fun k hk => steps k (Nat.lt_succ_of_lt hk)) dCut
        (fun k hk => hS k (Nat.lt_succ_of_lt hk))
        (fun k hk => hB k (Nat.lt_succ_of_lt hk))
      have hQ := qListSize_accumList_le F S n (fun k hk => hS k (Nat.lt_succ_of_lt hk))
      have hStep := hB n (Nat.lt_succ_self n)
      have hCutSz : gStarSize dCut ≤ gStarSize dCont + B + seqSize Γ Δ + n * S := by
        have hEq : gStarSize dCut =
            seqSize (accumList F n ++ Γ) Δ + (gStarSize (steps n (Nat.lt_succ_self n)) + gStarSize dCont) := rfl
        rw [hEq]
        simp only [seqSize, qListSize_append]
        omega
      have hMono : n * (B + seqSize Γ Δ + n * S) ≤ n * (B + seqSize Γ Δ + (n + 1) * S) :=
        Nat.mul_le_mul_left n (by simp only [Nat.add_mul, Nat.one_mul]; omega)
      have hStepAdd : (n + 1) * (B + seqSize Γ Δ + (n + 1) * S) =
          n * (B + seqSize Γ Δ + (n + 1) * S) + (B + seqSize Γ Δ + (n + 1) * S) := by
        rw [Nat.add_mul, Nat.one_mul]
      have hNS : n * S ≤ (n + 1) * S := by simp only [Nat.add_mul, Nat.one_mul]; omega
      rw [hStepAdd]
      omega

/-- Strict upper bound on all free variable indices appearing anywhere in a formula list. -/
def maxFVarList : List QForm → Nat
  | [] => 0
  | φ :: rest => Nat.max (maxFVarQ φ) (maxFVarList rest)

/-- Every variable `u ≥ maxFVarList fs` is absent (`usesVarQ u φ = false`) from every `φ ∈ fs`. -/
theorem usesVarQ_of_ge_maxFVarList :
    ∀ {fs : List QForm} {φ : QForm}, φ ∈ fs → ∀ {u : Nat}, maxFVarList fs ≤ u → usesVarQ u φ = false
  | [], _, h, _, _ => nomatch h
  | a :: rest, φ, hm, u, hge => by
      simp only [maxFVarList] at hge
      rcases List.mem_cons.mp hm with rfl | hm'
      · cases hu : usesVarQ u φ with
        | false => rfl
        | true =>
            have hlt := lt_maxFVarQ_of_usesVarQ φ hu
            have : maxFVarQ φ ≤ u := Nat.le_trans (Nat.le_max_left _ _) hge
            omega
      · exact usesVarQ_of_ge_maxFVarList hm' (Nat.le_trans (Nat.le_max_right _ _) hge)

/-! ## Section 2: Tseitin Circuit Proof Engine in `G_0^*` & `G_1^*` -/

/-- Single-step existential introduction on the LAST variable `v` of `varRange base (n + 1)`
with a quantifier-free witness `w` avoiding `base .. base + n - 1`: derives
`closeExVars (varRange base (n + 1)) (qIff (.fvar (base + n)) w ∧ A)` from `closeExVars (varRange base n) A`. -/
def g1StarCircuitTotalityAux (base : Nat) :
    ∀ (gs : List GateOp) (Γ Δ : List QForm),
      gatesWf gs = true →
      gatesInputsQFree gs = true →
      gatesMaxFVar gs ≤ base →
      (∀ g ∈ Γ, ∀ u, base ≤ u → u < base + gs.length → usesVarQ u g = false) →
      (∀ d ∈ Δ, ∀ u, base ≤ u → u < base + gs.length → usesVarQ u d = false) →
      GStarProof 1 Γ (closeExVars (varRange base gs.length) (qConj (circuitDefListAux base gs)) :: Δ)
  | [], _, _, _, _, _, _, _ => .topR List.mem_cons_self
  | op :: prev, Γ, Δ, hwf, hqf, hmfv, hΓ, hΔ => by
      simp only [gatesWf, gatesInputsQFree, Bool.and_eq_true] at hwf hqf
      have hmfvOp : op.maxFVar ≤ base := Nat.le_trans (Nat.le_max_left _ _) hmfv
      have hmfvPrev : gatesMaxFVar prev ≤ base := Nat.le_trans (Nat.le_max_right _ _) hmfv
      let prevDef := qConj (circuitDefListAux base prev)
      let prevEx := closeExVars (varRange base prev.length) prevDef
      have hPrevQF : IsQFree prevDef = true :=
        isQFree_qConj (isQFree_mem_circuitDefListAux base hqf.2)
      have hPrevLc : lcQ 0 prevDef = true := (Bool.and_eq_true_iff.mp hPrevQF).2
      have hPrevSig : IsSigmaQ 1 prevEx = true :=
        isSigmaQ_closeExVars (isSigmaQ_of_isQFree 1 hPrevQF) _
      let newV := base + prev.length
      let w := op.toQForm base
      have hwQF : IsQFree w = true := isQFree_gateOp_toQForm base hqf.1
      have hNewNotInW : usesVarQ newV w = false := by
        cases h : usesVarQ newV w with
        | false => rfl
        | true =>
            rcases usesVarQ_gateOp_toQForm base prev.length hwf.1 h with h1 | h2
            · omega
            · omega
      have hNewNotInPrev : usesVarQ newV prevDef = false := by
        cases h : usesVarQ newV prevDef with
        | false => rfl
        | true =>
            rcases usesVarQ_circuitDef_aux base hwf.2 h with h1 | h2
            · omega
            · omega
      let newBody := QForm.and (qIff (.fvar newV) w) prevDef
      have hNewBodyLc : lcQ 0 newBody = true := by
        have hwLc : lcQ 0 w = true := (Bool.and_eq_true_iff.mp hwQF).2
        simp only [newBody, qIff, lcQ, hwLc, hPrevLc, Bool.and_self]
      have hTargetEq : closeExVars (varRange base (op :: prev).length)
            (qConj (circuitDefListAux base (op :: prev))) =
          closeExVars (varRange base prev.length) (.ex (closeOne 0 newV newBody)) := by
        have hVR : varRange base (op :: prev).length = varRange base prev.length ++ [newV] := by
          have h1 := varRange_add base prev.length 1
          simp only [List.length_cons, varRange, List.range_one, List.map_cons, List.map_nil,
            Nat.add_zero] at h1 ⊢
          exact h1
        rw [hVR, closeExVars_append]; rfl
      have hSubNew : openQ 0 w (closeOne 0 newV newBody) = QForm.and (qIff w w) prevDef := by
        rw [openQ_closeOne_eq_substOne newV w 0 newBody hNewBodyLc]
        have hWId : substOneFVar newV w w = w := by
          have : substOneFVar newV w w = substFVar QForm.fvar w := by
            apply substFVar_congr; intro u hu
            have hne : u ≠ newV := fun h => by rw [h, hNewNotInW] at hu; exact Bool.noConfusion hu
            simp [hne]
          rw [this, substFVar_id]
        have hPId : substOneFVar newV w prevDef = prevDef := by
          have : substOneFVar newV w prevDef = substFVar QForm.fvar prevDef := by
            apply substFVar_congr; intro u hu
            have hne : u ≠ newV := fun h => by rw [h, hNewNotInPrev] at hu; exact Bool.noConfusion hu
            simp [hne]
          rw [this, substFVar_id]
        simp only [newBody, substOneFVar, substFVar, qIff, ↓reduceIte]
        change QForm.and (qIff w (substOneFVar newV w w)) (substOneFVar newV w prevDef) = _
        rw [hWId, hPId]; rfl
      let dStepCore : GStarProof 1 (prevDef :: Γ)
          (closeExVars (varRange base prev.length) (.ex (closeOne 0 newV newBody)) :: Δ) :=
        gStarMultiExRSelf (φ := .ex (closeOne 0 newV newBody))
          (lcQ_closeOne newV 0 newBody hNewBodyLc) (varRange base prev.length)
          (.exR (closeOne 0 newV newBody) w hwQF
            (gStarCastR (by rw [hSubNew])
              (.andR (qIff w w) prevDef (gStarIffRefl (prevDef :: Γ) Δ w)
                (.ax prevDef List.mem_cons_self List.mem_cons_self))))
      let dStep : GStarProof 1 (prevEx :: Γ)
          (closeExVars (varRange base (op :: prev).length)
            (qConj (circuitDefListAux base (op :: prev))) :: Δ) :=
        gStarMultiExL hPrevLc (varRange base prev.length)
          (fun v hv g hg =>
            have hR := mem_varRange_iff.mp hv
            hΓ g hg v hR.1 (by simp only [List.length_cons]; omega))
          (fun v hv d hd => by
            rcases List.mem_cons.mp hd with rfl | hd'
            · exact usesVarQ_closeExVars_of_mem
                (mem_varRange_iff.mpr (by have hR := mem_varRange_iff.mp hv; simp only [List.length_cons]; omega))
            · have hR := mem_varRange_iff.mp hv
              exact hΔ d hd' v hR.1 (by simp only [List.length_cons]; omega))
          (gStarCastR (congrArg (· :: Δ) hTargetEq.symm) dStepCore)
      let dPrev := g1StarCircuitTotalityAux base prev Γ Δ hwf.2 hqf.2 hmfvPrev
        (fun g hg u hu1 hu2 => hΓ g hg u hu1 (by simp only [List.length_cons]; omega))
        (fun d hd u hu1 hu2 => hΔ d hd u hu1 (by simp only [List.length_cons]; omega))
      let dPrevW : GStarProof 1 Γ
          (prevEx :: closeExVars (varRange base (op :: prev).length)
            (qConj (circuitDefListAux base (op :: prev))) :: Δ) :=
        GStarProof.exchangeR (Δ₁ := [])
          (closeExVars (varRange base (op :: prev).length) (qConj (circuitDefListAux base (op :: prev))))
          prevEx
          (.weakenR (closeExVars (varRange base (op :: prev).length) (qConj (circuitDefListAux base (op :: prev))))
            dPrev)
      exact .cut prevEx hPrevSig dPrevW dStep

/-- Polynomial size bound for `g1StarCircuitTotalityAux`: quadratic in `gs.length`, linear in
`seqSize Γ Δ` and `gatesMaxLeafSize gs`. -/
theorem g1StarCircuitTotalityAux_size (base : Nat) :
    ∀ (gs : List GateOp) (Γ Δ : List QForm)
      (hwf : gatesWf gs = true) (hqf : gatesInputsQFree gs = true) (hmfv : gatesMaxFVar gs ≤ base)
      (hΓ : ∀ g ∈ Γ, ∀ u, base ≤ u → u < base + gs.length → usesVarQ u g = false)
      (hΔ : ∀ d ∈ Δ, ∀ u, base ≤ u → u < base + gs.length → usesVarQ u d = false),
      gStarSize (g1StarCircuitTotalityAux base gs Γ Δ hwf hqf hmfv hΓ hΔ) ≤
        (gs.length + 1) * (4 * gs.length + 15) *
          (seqSize Γ Δ + (gs.length + 1) * (2 * gatesMaxLeafSize gs + 12))
  | [], Γ, Δ, _, _, _, _, _ => by
      simp only [g1StarCircuitTotalityAux, gStarSize, List.length_nil, varRange, List.range_zero,
        List.map_nil, closeExVars, circuitDefListAux, qConj, seqSize, qListSize, qSize,
        Nat.zero_add, Nat.mul_zero, Nat.one_mul]
      omega
  | op :: prev, Γ, Δ, hwf, hqf, hmfv, hΓ, hΔ => by
      dsimp only [g1StarCircuitTotalityAux]
      simp only [gatesWf, gatesInputsQFree, Bool.and_eq_true] at hwf hqf
      set L := gatesMaxLeafSize (op :: prev)
      have hL1 : 1 ≤ L := one_le_gatesMaxLeafSize (op :: prev)
      have hLOp : op.leafSize ≤ L := Nat.le_max_left _ _
      have hLPrev : gatesMaxLeafSize prev ≤ L := Nat.le_max_right _ _
      set n := prev.length
      set M := seqSize Γ Δ + (n + 2) * (2 * L + 12)
      set prevDef := qConj (circuitDefListAux base prev)
      set prevEx := closeExVars (varRange base n) prevDef
      set curEx := closeExVars (varRange base (n + 1)) (qConj (circuitDefListAux base (op :: prev)))
      set w := op.toQForm base
      have hwSz : qSize w ≤ L + 2 := Nat.le_trans (qSize_gateOp_toQForm_le base op) (by omega)
      have hPrevDefSz : qSize prevDef ≤ n * (2 * L + 10) + 1 := by
        have h1 : qListSize (circuitDefListAux base prev) ≤ n * (2 * L + 9) :=
          Nat.le_trans (qListSize_circuitDefListAux_le base prev) (Nat.mul_le_mul_left n (by omega))
        have h2 : qSize prevDef = qListSize (circuitDefListAux base prev) + n + 1 := by
          simp only [prevDef, qSize_qConj, circuitDefListAux_length, n]
        have h3 : n * (2 * L + 9) + n = n * (2 * L + 10) := by
          simp only [Nat.mul_add]; omega
        omega
      have hPrevExSz : qSize prevEx ≤ n * (2 * L + 11) + 1 := by
        have h1 : qSize prevEx = qSize prevDef + n := by
          simp only [prevEx, qSize_closeExVars, varRange_length]
        have h2 : n * (2 * L + 10) + n = n * (2 * L + 11) := by
          simp only [Nat.mul_add]; omega
        omega
      have hCurDefSz : qSize (qConj (circuitDefListAux base (op :: prev))) ≤ (n + 1) * (2 * L + 10) + 1 := by
        have h1 : qListSize (circuitDefListAux base (op :: prev)) ≤ (n + 1) * (2 * L + 9) := by
          simpa only [List.length_cons, n, L] using qListSize_circuitDefListAux_le base (op :: prev)
        have h2 : qSize (qConj (circuitDefListAux base (op :: prev))) =
            qListSize (circuitDefListAux base (op :: prev)) + (n + 1) + 1 := by
          simp only [qSize_qConj, circuitDefListAux_length, List.length_cons, n]
        have h3 : (n + 1) * (2 * L + 9) + (n + 1) = (n + 1) * (2 * L + 10) := by
          simp only [Nat.mul_add]; omega
        omega
      have hCurExSz : qSize curEx ≤ (n + 1) * (2 * L + 11) + 1 := by
        have h1 : qSize curEx = qSize (qConj (circuitDefListAux base (op :: prev))) + (n + 1) := by
          simp only [curEx, qSize_closeExVars, varRange_length]
        have h2 : (n + 1) * (2 * L + 10) + (n + 1) = (n + 1) * (2 * L + 11) := by
          simp only [Nat.mul_add]; omega
        omega
      have hMexp : M = qListSize Γ + qListSize Δ + 1 + n * (2 * L + 12) + 2 * (2 * L + 12) := by
        simp only [M, seqSize, Nat.add_mul, Nat.two_mul]; omega
      have hN10 : n * (2 * L + 10) ≤ n * (2 * L + 12) := Nat.mul_le_mul_left n (by omega)
      have hN11 : n * (2 * L + 11) ≤ n * (2 * L + 12) := Nat.mul_le_mul_left n (by omega)
      have hN1_10 : (n + 1) * (2 * L + 10) ≤ n * (2 * L + 12) + (2 * L + 12) := by
        have h := Nat.mul_le_mul_left (n + 1) (by omega : 2 * L + 10 ≤ 2 * L + 12)
        rw [Nat.add_mul n 1 (2 * L + 12), Nat.one_mul] at h
        exact h
      have hN1_11 : (n + 1) * (2 * L + 11) ≤ n * (2 * L + 12) + (2 * L + 12) := by
        have h := Nat.mul_le_mul_left (n + 1) (by omega : 2 * L + 11 ≤ 2 * L + 12)
        rw [Nat.add_mul n 1 (2 * L + 12), Nat.one_mul] at h
        exact h
      have hIffReflSz : gStarSize (gStarIffRefl (i := 1) (prevDef :: Γ) Δ w) ≤
          5 * (qListSize Γ + qListSize Δ + 1 + qSize prevDef + 4 * qSize w + 5) := by
        simp only [gStarIffRefl, gStarSize, seqSize, qListSize, qIff, qSize]; omega
      have hS1 : seqSize (prevDef :: Γ) (QForm.and (qIff w w) prevDef :: Δ) ≤ 2 * M := by
        simp only [seqSize, qListSize, qIff, qSize]; omega
      have hS2 : seqSize (prevDef :: Γ) (prevDef :: Δ) ≤ 2 * M := by
        simp only [seqSize, qListSize]; omega
      have hAndSz : gStarSize (GStarProof.andR (i := 1) (qIff w w) prevDef
          (gStarIffRefl (prevDef :: Γ) Δ w)
          (.ax prevDef List.mem_cons_self List.mem_cons_self)) ≤ 9 * M := by
        simp only [gStarSize]
        have hM1 : qListSize Γ + qListSize Δ + 1 + qSize prevDef + 4 * qSize w + 5 ≤ M := by omega
        omega
      have hNewBodySz : qSize (QForm.and (qIff (.fvar (base + n)) w) prevDef) + 1 ≤
          n * (2 * L + 12) + (2 * L + 12) := by
        simp only [qSize, qIff]; omega
      have ih := g1StarCircuitTotalityAux_size base prev Γ Δ hwf.2 hqf.2
        (Nat.le_trans (Nat.le_max_right _ _) hmfv)
        (fun g hg u hu1 hu2 => hΓ g hg u hu1 (by simp only [List.length_cons]; omega))
        (fun d hd u hu1 hu2 => hΔ d hd u hu1 (by simp only [List.length_cons]; omega))
      have hIhM : gStarSize (g1StarCircuitTotalityAux base prev Γ Δ hwf.2 hqf.2
          (Nat.le_trans (Nat.le_max_right _ _) hmfv)
          (fun g hg u hu1 hu2 => hΓ g hg u hu1 (by simp only [List.length_cons]; omega))
          (fun d hd u hu1 hu2 => hΔ d hd u hu1 (by simp only [List.length_cons]; omega))) ≤
          (n + 1) * (4 * n + 15) * M := by
        refine Nat.le_trans ih (Nat.mul_le_mul_left _ ?_)
        have hLm : (prev.length + 1) * (2 * gatesMaxLeafSize prev + 12) ≤ (n + 2) * (2 * L + 12) :=
          Nat.mul_le_mul (by omega) (by omega)
        simp only [M]; omega
      have hCutS1 : seqSize Γ (curEx :: Δ) ≤ 2 * M := by
        simp only [seqSize, qListSize]; omega
      have hCutS2 : seqSize Γ (prevEx :: curEx :: Δ) ≤ 2 * M := by
        simp only [seqSize, qListSize]; omega
      have hCutS3 : seqSize Γ (curEx :: prevEx :: Δ) ≤ 2 * M := by
        simp only [seqSize, qListSize]; omega
      have hAlg : (n + 1) * (4 * n + 15) + (4 * n + 17) ≤ (n + 2) * (4 * (n + 1) + 15) := by
        have h4nn : n * (4 * n) = 4 * (n * n) := by rw [Nat.mul_left_comm]
        have h1 : (n + 1) * (4 * n + 15) = 4 * (n * n) + 19 * n + 15 := by
          simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, h4nn]; omega
        have h2 : (n + 2) * (4 * (n + 1) + 15) = 4 * (n * n) + 27 * n + 38 := by
          simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, h4nn]; omega
        omega
      have hGoalAlg : (n + 1) * (4 * n + 15) * M + (4 * n + 17) * M ≤
          (n + 2) * (4 * (n + 1) + 15) * M := by
        rw [← Nat.add_mul]
        exact Nat.mul_le_mul_right M hAlg
      simp only [gStarSize, List.nil_append, List.length_cons]
      refine Nat.le_trans
        (Nat.add_le_add hCutS1
          (Nat.add_le_add
            (Nat.add_le_add hCutS2 (Nat.add_le_add hCutS3 hIhM))
            (gStarMultiExL_size _ (varRange base n) _ _ _))) ?_
      rw [gStarSize_castR, varRange_length]
      refine Nat.le_trans
        (Nat.add_le_add_left
          (Nat.add_le_add_left
            (Nat.add_le_add (gStarMultiExRSelf_size _ (varRange base n) _) (Nat.le_refl _)) _) _) ?_
      simp only [gStarSize, gStarSize_castR, varRange_length]
      have hnL : n ≤ n * (2 * L + 12) := Nat.le_mul_of_pos_right n (by omega)
      have hEx1 : seqSize (prevDef :: Γ)
          (QForm.ex (closeOne 0 (base + n) (QForm.and (qIff (.fvar (base + n)) w) prevDef)) :: Δ) + n ≤ 2 * M := by
        have h1 : qSize prevDef + n ≤ n * (2 * L + 12) + 1 := by
          have := Nat.mul_le_mul_left n (by omega : 2 * L + 11 ≤ 2 * L + 12)
          have hadd : n * (2 * L + 10) + n = n * (2 * L + 11) := by simp only [Nat.mul_add]; omega
          omega
        simp only [seqSize, qListSize, qSize, qSize_closeOne, qIff]; omega
      have hSeqL : seqSize (prevDef :: Γ) (curEx :: Δ) + n ≤ 2 * M := by
        have h1 : qSize prevDef + n ≤ n * (2 * L + 12) + 1 := by
          have := Nat.mul_le_mul_left n (by omega : 2 * L + 11 ≤ 2 * L + 12)
          have hadd : n * (2 * L + 10) + n = n * (2 * L + 11) := by simp only [Nat.mul_add]; omega
          omega
        simp only [seqSize, qListSize]; omega
      have hMul1 : n * (seqSize (prevDef :: Γ)
          (QForm.ex (closeOne 0 (base + n) (QForm.and (qIff (.fvar (base + n)) w) prevDef)) :: Δ) + n) ≤
          2 * n * M := by
        have := Nat.mul_le_mul_left n hEx1
        rw [← Nat.mul_assoc, Nat.mul_comm n 2] at this
        exact this
      have hMul2 : n * (seqSize (prevDef :: Γ) (curEx :: Δ) + n) ≤ 2 * n * M := by
        have := Nat.mul_le_mul_left n hSeqL
        rw [← Nat.mul_assoc, Nat.mul_comm n 2] at this
        exact this
      have hDist4n : (4 * n + 17) * M = 2 * n * M + 2 * n * M + 17 * M := by
        have : 4 * n + 17 = 2 * n + 2 * n + 17 := by omega
        rw [this, Nat.add_mul, Nat.add_mul]
      have hAndSz' : seqSize (prevDef :: Γ) (QForm.and (qIff w w) prevDef :: Δ) +
          (gStarSize (gStarIffRefl (i := 1) (prevDef :: Γ) Δ w) +
            seqSize (prevDef :: Γ) (prevDef :: Δ)) ≤ 9 * M := hAndSz
      change 2 * M + (2 * M + (2 * M + (n + 1) * (4 * n + 15) * M) +
          (seqSize (prevDef :: Γ)
              (QForm.ex (closeOne 0 (base + n) (QForm.and (qIff (.fvar (base + n)) w) prevDef)) :: Δ) +
            (seqSize (prevDef :: Γ) (QForm.and (qIff w w) prevDef :: Δ) +
              (gStarSize (gStarIffRefl (i := 1) (prevDef :: Γ) Δ w) +
                seqSize (prevDef :: Γ) (prevDef :: Δ))) +
            n * (seqSize (prevDef :: Γ)
              (QForm.ex (closeOne 0 (base + n) (QForm.and (qIff (.fvar (base + n)) w) prevDef)) :: Δ) + n) +
            n * (seqSize (prevDef :: Γ) (curEx :: Δ) + n))) ≤
        (n + 2) * (4 * (n + 1) + 15) * M
      omega

/-- **Tseitin Circuit Totality in `G_1^*` (`g1Star_circuit_totality`):**
For any quantifier-free circuit `c` and wire base `base ≥ c.maxFVar` fresh for `Γ, Δ`, derives
`Γ ⊢ ∃ w⃗, circuitDef c base :: Δ` in `G_1^*`. -/
def g1Star_circuit_totality (c : QCircuit) (base : Nat) (Γ Δ : List QForm)
    (hqf : c.inputsQFree = true) (hmfv : c.maxFVar ≤ base)
    (hΓ : ∀ g ∈ Γ, ∀ u, base ≤ u → u < base + c.size → usesVarQ u g = false)
    (hΔ : ∀ d ∈ Δ, ∀ u, base ≤ u → u < base + c.size → usesVarQ u d = false) :
    GStarProof 1 Γ (closeExVars (varRange base c.size) (circuitDef c base) :: Δ) :=
  g1StarCircuitTotalityAux base c.gatesRev Γ Δ c.wf hqf hmfv hΓ hΔ

/-- Polynomial size bound for `g1Star_circuit_totality`. -/
theorem g1Star_circuit_totality_size (c : QCircuit) (base : Nat) (Γ Δ : List QForm)
    (hqf : c.inputsQFree = true) (hmfv : c.maxFVar ≤ base)
    (hΓ : ∀ g ∈ Γ, ∀ u, base ≤ u → u < base + c.size → usesVarQ u g = false)
    (hΔ : ∀ d ∈ Δ, ∀ u, base ≤ u → u < base + c.size → usesVarQ u d = false) :
    gStarSize (g1Star_circuit_totality c base Γ Δ hqf hmfv hΓ hΔ) ≤
      (c.size + 1) * (4 * c.size + 15) *
        (seqSize Γ Δ + (c.size + 1) * (2 * c.maxLeafSize + 12)) :=
  g1StarCircuitTotalityAux_size base c.gatesRev Γ Δ c.wf hqf hmfv hΓ hΔ

/-- Look up the `j`-th gate (0-indexed from circuit bottom) in a reverse-ordered gate list. -/
def gateAtAux : List GateOp → Nat → Option GateOp
  | [], _ => none
  | op :: prev, j => if j = prev.length then some op else gateAtAux prev j

/-- `gateAtAux` returns `some op` for every `j < gs.length`. -/
def gateAtLt : (gs : List GateOp) → (j : Nat) → j < gs.length → { op : GateOp // gateAtAux gs j = some op }
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | op :: prev, j, h =>
      if hjeq : j = prev.length then
        ⟨op, by simp [gateAtAux, hjeq]⟩
      else
        let hlt : j < prev.length := by simp only [List.length_cons] at h; omega
        let r := gateAtLt prev j hlt
        ⟨r.1, by simp only [gateAtAux, hjeq, ↓reduceIte]; exact r.2⟩

/-- Every gate returned by `gateAtAux gs j = some op` has its Tseitin equation in `circuitDefListAux`. -/
theorem mem_circuitDefListAux_of_gateAtAux (base : Nat) :
    ∀ {gs : List GateOp} {j : Nat} {op : GateOp},
      gateAtAux gs j = some op → qIff (.fvar (base + j)) (op.toQForm base) ∈ circuitDefListAux base gs
  | [], _, _, h => nomatch h
  | op' :: prev, j, op, h => by
      dsimp only [gateAtAux] at h
      split at h
      · next hjeq =>
          subst hjeq
          have heq : op' = op := Option.some.inj h
          subst heq
          exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_circuitDefListAux_of_gateAtAux base h)

/-- Every gate returned by `gateAtAux gs j = some op` satisfies `op.wf j = true` when `gatesWf gs`. -/
theorem wf_of_gateAtAux :
    ∀ {gs : List GateOp} {j : Nat} {op : GateOp},
      gatesWf gs = true → gateAtAux gs j = some op → op.wf j = true
  | [], _, _, _, h => nomatch h
  | op' :: prev, j, op, hwf, h => by
      simp only [gatesWf, Bool.and_eq_true] at hwf
      dsimp only [gateAtAux] at h
      split at h
      · next hjeq =>
          subst hjeq
          have heq : op' = op := Option.some.inj h
          subst heq
          exact hwf.1
      · exact wf_of_gateAtAux hwf.2 h

/-- Every gate returned by `gateAtAux gs j = some op` satisfies `op.inputQFree = true`. -/
theorem inputQFree_of_gateAtAux :
    ∀ {gs : List GateOp} {j : Nat} {op : GateOp},
      gatesInputsQFree gs = true → gateAtAux gs j = some op → op.inputQFree = true
  | [], _, _, _, h => nomatch h
  | op' :: prev, j, op, hqf, h => by
      simp only [gatesInputsQFree, Bool.and_eq_true] at hqf
      dsimp only [gateAtAux] at h
      split at h
      · next hjeq =>
          have heq : op' = op := Option.some.inj h
          subst heq
          exact hqf.1
      · exact inputQFree_of_gateAtAux hqf.2 h

/-- Every gate returned by `gateAtAux gs j = some op` has `op.leafSize ≤ gatesMaxLeafSize gs`. -/
theorem leafSize_of_gateAtAux :
    ∀ {gs : List GateOp} {j : Nat} {op : GateOp},
      gateAtAux gs j = some op → op.leafSize ≤ gatesMaxLeafSize gs
  | [], _, _, h => nomatch h
  | op' :: prev, j, op, h => by
      dsimp only [gateAtAux] at h
      split at h
      · next hjeq =>
          have heq : op' = op := Option.some.inj h
          subst heq
          exact Nat.le_max_left _ _
      · exact Nat.le_trans (leafSize_of_gateAtAux h) (Nat.le_max_right _ _)

/-- Monotonicity of `circuitDefList` under circuit extension `c₁.Extends c₂`. -/
theorem mem_circuitDefList_of_extends {c₁ c₂ : QCircuit} (hExt : c₁.Extends c₂) (base : Nat) :
    ∀ {φ : QForm}, φ ∈ circuitDefList c₁ base → φ ∈ circuitDefList c₂ base := by
  rcases hExt with ⟨extra, he⟩
  intro φ hmem
  simp only [circuitDefList, he]
  clear he
  induction extra with
  | nil => exact hmem
  | cons _ rest ih => exact List.mem_cons_of_mem _ ih

/-- Wire equivalence formula `w_{b₁ + j} ↔ w_{b₂ + j}` for continuation-style `G_0^*` proofs. -/
def wireEqF (b₁ b₂ j : Nat) : QForm :=
  qIff (.fvar (b₁ + j)) (.fvar (b₂ + j))

/-- `wireEqF` is quantifier-free. -/
@[simp] theorem isQFree_wireEqF (b₁ b₂ j : Nat) : IsQFree (wireEqF b₁ b₂ j) = true := rfl

/-- `wireEqF` is `Σ^q_1`. -/
theorem isSigmaQ1_wireEqF (b₁ b₂ j : Nat) : IsSigmaQ 1 (wireEqF b₁ b₂ j) = true := rfl

private theorem wireEqF_eq_qIff (b₁ b₂ j : Nat) :
    qIff (.fvar (b₁ + j)) (.fvar (b₂ + j)) = wireEqF b₁ b₂ j := rfl

/-- `wireEqF` has constant `qSize = 7`. -/
@[simp] theorem qSize_wireEqF (b₁ b₂ j : Nat) : qSize (wireEqF b₁ b₂ j) = 7 := rfl

/-- Correspondence witness between gate `j` of two circuits: either identical gates or two `.input`
leaves equipped with a `G_0^*` biconditional proof. -/
inductive GateMatch (op₁ op₂ : GateOp) (Γ Δ : List QForm) : Type
  | eq (h : op₁ = op₂) : GateMatch op₁ op₂ Γ Δ
  | inputCongr (q₁ q₂ : QForm) (h₁ : op₁ = .input q₁) (h₂ : op₂ = .input q₂)
      (d : GStarProof 0 Γ (qIff q₁ q₂ :: Δ)) : GateMatch op₁ op₂ Γ Δ

/-- Upper bound predicate on the leaf congruence proof inside a `GateMatch` witness. -/
def GateMatch.leafSizeLe {op₁ op₂ : GateOp} {Γ Δ : List QForm} (B : Nat) :
    GateMatch op₁ op₂ Γ Δ → Prop
  | .eq _ => True
  | .inputCongr _ _ _ _ d => gStarSize d ≤ B

/-- Single-gate congruence step in `G_0^*`: given Tseitin equations for `op₁` at `b₁ + j` and
`op₂` at `b₂ + j`, accumulated prior wire equivalences `accumList (wireEqF b₁ b₂) j`, and a
`GateMatch` witness, derives `wireEqF b₁ b₂ j` using at most two constant-arity `g0StarRule` calls
(`k ≤ 4`). -/
def g0StarGateCongrStep (b₁ b₂ j : Nat) (op₁ op₂ : GateOp) (Γ Δ : List QForm)
    (hwf₁ : op₁.wf j = true) (_hwf₂ : op₂.wf j = true)
    (hqf₁ : op₁.inputQFree = true) (hqf₂ : op₂.inputQFree = true)
    (hMem₁ : qIff (.fvar (b₁ + j)) (op₁.toQForm b₁) ∈ Γ)
    (hMem₂ : qIff (.fvar (b₂ + j)) (op₂.toQForm b₂) ∈ Γ)
    (hPrior : ∀ r < j, wireEqF b₁ b₂ r ∈ Γ)
    (hMatch : GateMatch op₁ op₂ Γ Δ) :
    GStarProof 0 Γ (wireEqF b₁ b₂ j :: Δ) :=
  match hMatch with
  | .inputCongr q₁ q₂ h1 h2 dLeaf =>
      let hM1 : qIff (.fvar (b₁ + j)) q₁ ∈ Γ := by subst h1; exact hMem₁
      let hM2 : qIff (.fvar (b₂ + j)) q₂ ∈ Γ := by subst h2; exact hMem₂
      let hq1 : IsQFree q₁ = true := by subst h1; exact hqf₁
      let hq2 : IsQFree q₂ = true := by subst h2; exact hqf₂
      let xs : Fin 4 → QForm := ![.fvar (b₁ + j), .fvar (b₂ + j), q₁, q₂]
      let hQF : ∀ r : Fin 4, IsQFree (xs r) = true := fun r => by
        fin_cases r <;> first | rfl | exact hq1 | exact hq2
      let dStep : GStarProof 0 (qIff q₁ q₂ :: Γ) (wireEqF b₁ b₂ j :: Δ) :=
        g0StarRule xs hQF
          [BoolForm.iff (.var 0) (.var 2), BoolForm.iff (.var 1) (.var 3), BoolForm.iff (.var 2) (.var 3)]
          (BoolForm.iff (.var 0) (.var 1)) (qIff q₁ q₂ :: Γ) Δ (by decide)
          (fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl
            · exact List.mem_cons_of_mem _ hM1
            · exact List.mem_cons_of_mem _ hM2
            · exact List.mem_cons_self)
      .cut (qIff q₁ q₂) (isQFree_qIff hq1 hq2)
        (.exchangeR (Δ₁ := []) (wireEqF b₁ b₂ j) (qIff q₁ q₂) (.weakenR (wireEqF b₁ b₂ j) dLeaf))
        dStep
  | .eq hEq => by
      subst hEq
      cases op₁ with
      | constFalse =>
          let xs : Fin 2 → QForm := ![.fvar (b₁ + j), .fvar (b₂ + j)]
          exact g0StarRule xs (fun r => by fin_cases r <;> rfl)
            [BoolForm.iff (.var 0) .bot, BoolForm.iff (.var 1) .bot] (BoolForm.iff (.var 0) (.var 1)) Γ Δ (by decide)
            (fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl <;> assumption)
      | constTrue =>
          let xs : Fin 2 → QForm := ![.fvar (b₁ + j), .fvar (b₂ + j)]
          exact g0StarRule xs (fun r => by fin_cases r <;> rfl)
            [BoolForm.iff (.var 0) .top, BoolForm.iff (.var 1) .top] (BoolForm.iff (.var 0) (.var 1)) Γ Δ (by decide)
            (fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl <;> assumption)
      | input q =>
          let xs : Fin 3 → QForm := ![.fvar (b₁ + j), .fvar (b₂ + j), q]
          exact g0StarRule xs (fun r => by fin_cases r <;> first | rfl | exact hqf₁)
            [BoolForm.iff (.var 0) (.var 2), BoolForm.iff (.var 1) (.var 2)]
            (BoolForm.iff (.var 0) (.var 1)) Γ Δ (by decide)
            (fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl <;> assumption)
      | copy a =>
          have ha : a < j := of_decide_eq_true hwf₁
          let xs : Fin 4 → QForm := ![.fvar (b₁ + j), .fvar (b₂ + j), .fvar (b₁ + a), .fvar (b₂ + a)]
          exact g0StarRule xs (fun r => by fin_cases r <;> rfl)
            [BoolForm.iff (.var 0) (.var 2), BoolForm.iff (.var 1) (.var 3), BoolForm.iff (.var 2) (.var 3)]
            (BoolForm.iff (.var 0) (.var 1)) Γ Δ (by decide)
            (fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl | rfl
              · exact hMem₁
              · exact hMem₂
              · exact hPrior a ha)
      | neg a =>
          have ha : a < j := of_decide_eq_true hwf₁
          let xs : Fin 4 → QForm := ![.fvar (b₁ + j), .fvar (b₂ + j), .fvar (b₁ + a), .fvar (b₂ + a)]
          exact g0StarRule xs (fun r => by fin_cases r <;> rfl)
            [BoolForm.iff (.var 0) (.neg (.var 2)), BoolForm.iff (.var 1) (.neg (.var 3)),
              BoolForm.iff (.var 2) (.var 3)]
            (BoolForm.iff (.var 0) (.var 1)) Γ Δ (by decide)
            (fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl | rfl
              · exact hMem₁
              · exact hMem₂
              · exact hPrior a ha)
      | and a b =>
          simp only [GateOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf₁
          let op1 := QForm.and (.fvar (b₁ + a)) (.fvar (b₁ + b))
          let op2 := QForm.and (.fvar (b₂ + a)) (.fvar (b₂ + b))
          let xs1 : Fin 4 → QForm := ![.fvar (b₁ + a), .fvar (b₂ + a), .fvar (b₁ + b), .fvar (b₂ + b)]
          let dOp : GStarProof 0 Γ (qIff op1 op2 :: (wireEqF b₁ b₂ j :: Δ)) :=
            g0StarRule xs1 (fun r => by fin_cases r <;> rfl)
              [BoolForm.iff (.var 0) (.var 1), BoolForm.iff (.var 2) (.var 3)]
              (BoolForm.iff (.and (.var 0) (.var 2)) (.and (.var 1) (.var 3)))
              Γ (wireEqF b₁ b₂ j :: Δ) (by decide)
              (fun g hg => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                rcases hg with rfl | rfl
                · exact hPrior a hwf₁.1
                · exact hPrior b hwf₁.2)
          let xs2 : Fin 4 → QForm := ![.fvar (b₁ + j), .fvar (b₂ + j), op1, op2]
          let dFinish : GStarProof 0 (qIff op1 op2 :: Γ) (wireEqF b₁ b₂ j :: Δ) :=
            g0StarRule xs2 (fun r => by fin_cases r <;> rfl)
              [BoolForm.iff (.var 0) (.var 2), BoolForm.iff (.var 1) (.var 3), BoolForm.iff (.var 2) (.var 3)]
              (BoolForm.iff (.var 0) (.var 1)) (qIff op1 op2 :: Γ) Δ (by decide)
              (fun g hg => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                rcases hg with rfl | rfl | rfl
                · exact List.mem_cons_of_mem _ hMem₁
                · exact List.mem_cons_of_mem _ hMem₂
                · exact List.mem_cons_self)
          exact .cut (qIff op1 op2) rfl dOp dFinish
      | or a b =>
          simp only [GateOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf₁
          let op1 := QForm.or (.fvar (b₁ + a)) (.fvar (b₁ + b))
          let op2 := QForm.or (.fvar (b₂ + a)) (.fvar (b₂ + b))
          let xs1 : Fin 4 → QForm := ![.fvar (b₁ + a), .fvar (b₂ + a), .fvar (b₁ + b), .fvar (b₂ + b)]
          let dOp : GStarProof 0 Γ (qIff op1 op2 :: (wireEqF b₁ b₂ j :: Δ)) :=
            g0StarRule xs1 (fun r => by fin_cases r <;> rfl)
              [BoolForm.iff (.var 0) (.var 1), BoolForm.iff (.var 2) (.var 3)]
              (BoolForm.iff (.or (.var 0) (.var 2)) (.or (.var 1) (.var 3)))
              Γ (wireEqF b₁ b₂ j :: Δ) (by decide)
              (fun g hg => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                rcases hg with rfl | rfl
                · exact hPrior a hwf₁.1
                · exact hPrior b hwf₁.2)
          let xs2 : Fin 4 → QForm := ![.fvar (b₁ + j), .fvar (b₂ + j), op1, op2]
          let dFinish : GStarProof 0 (qIff op1 op2 :: Γ) (wireEqF b₁ b₂ j :: Δ) :=
            g0StarRule xs2 (fun r => by fin_cases r <;> rfl)
              [BoolForm.iff (.var 0) (.var 2), BoolForm.iff (.var 1) (.var 3), BoolForm.iff (.var 2) (.var 3)]
              (BoolForm.iff (.var 0) (.var 1)) (qIff op1 op2 :: Γ) Δ (by decide)
              (fun g hg => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                rcases hg with rfl | rfl | rfl
                · exact List.mem_cons_of_mem _ hMem₁
                · exact List.mem_cons_of_mem _ hMem₂
                · exact List.mem_cons_self)
          exact .cut (qIff op1 op2) rfl dOp dFinish

private theorem g0StarRule_small_le {k : Nat} (xs : Fin k → QForm) (hQF : ∀ j, IsQFree (xs j) = true)
    (Γs : List (BoolForm k)) (goal : BoolForm k) (Γ Δ : List QForm)
    (hValid : boolSeqValidAll Γs [goal] = true) (hIn : ∀ g ∈ Γs, g.inst xs ∈ Γ)
    (L BLeaf : Nat) (hL : 1 ≤ L) (hxs : ∀ j, qSize (xs j) ≤ L)
    (hk : k ≤ 4) (hLen : Γs.length ≤ 3) (hM : (∀ g ∈ Γs, g.size ≤ 9) ∧ goal.size ≤ 9)
    (hGoalSz : qSize (goal.inst xs) ≤ 7) :
    gStarSize (g0StarRule xs hQF Γs goal Γ Δ hValid hIn) ≤
      BLeaf + 400 * (Γ.length + Δ.length + 10) * (seqSize Γ Δ + 120 * L) := by
  have hRule := g0StarRule_size xs hQF Γs goal Γ Δ hValid hIn L 9 hL hxs hM
  have h2k : 2 ^ k ≤ 16 := Nat.pow_le_pow_right (Nat.le_succ 1) hk
  have hk2 : k * k ≤ 16 := Nat.mul_le_mul hk hk
  have hC1 : 2 ^ k * (3 * 9 + 2 * (k + Γs.length + 1 + Γ.length + Δ.length) + 1 + (k * k + k)) +
      Γs.length * (2 * (Γs.length + Γ.length) + 1) ≤ 400 * (Γ.length + Δ.length + 10) := by
    have hA : 2 ^ k * (3 * 9 + 2 * (k + Γs.length + 1 + Γ.length + Δ.length) + 1 + (k * k + k)) ≤
        16 * (2 * Γ.length + 2 * Δ.length + 64) := Nat.mul_le_mul h2k (by omega)
    have hB : Γs.length * (2 * (Γs.length + Γ.length) + 1) ≤ 3 * (2 * Γ.length + 7) :=
      Nat.mul_le_mul hLen (by omega)
    omega
  have hC2 : seqSize Γ (goal.inst xs :: Δ) + (k + (Γs.length + 1) * 9) * L ≤ seqSize Γ Δ + 120 * L := by
    have hKL : (k + (Γs.length + 1) * 9) * L ≤ 40 * L := Nat.mul_le_mul_right L (by omega)
    simp only [seqSize, qListSize]; omega
  exact Nat.le_trans hRule (Nat.le_trans (Nat.mul_le_mul hC1 hC2) (Nat.le_add_left _ BLeaf))

private theorem g0StarBinOp_step_le (b₁ b₂ j : Nat) (op1 op2 : QForm) (Γ Δ : List QForm)
    (L BLeaf : Nat) (hL : 1 ≤ L)
    (dOp : GStarProof 0 Γ (qIff op1 op2 :: (wireEqF b₁ b₂ j :: Δ)))
    (dFinish : GStarProof 0 (qIff op1 op2 :: Γ) (wireEqF b₁ b₂ j :: Δ))
    (h1 : gStarSize dOp ≤ 190 * (Γ.length + Δ.length + 10) * (seqSize Γ Δ + 120 * L))
    (h2 : gStarSize dFinish ≤ 190 * (Γ.length + Δ.length + 10) * (seqSize Γ Δ + 120 * L))
    (hsig : IsSigmaQ 0 (qIff op1 op2) = true) :
    gStarSize (.cut (qIff op1 op2) hsig dOp dFinish) ≤
      BLeaf + 400 * (Γ.length + Δ.length + 10) * (seqSize Γ Δ + 120 * L) := by
  simp only [gStarSize]
  have h3 : seqSize Γ (wireEqF b₁ b₂ j :: Δ) ≤
      20 * (Γ.length + Δ.length + 10) * (seqSize Γ Δ + 120 * L) := by
    have hS : seqSize Γ (wireEqF b₁ b₂ j :: Δ) ≤ seqSize Γ Δ + 120 * L := by
      simp only [seqSize, qListSize, wireEqF, qIff, qSize]; omega
    exact Nat.le_trans hS (Nat.le_mul_of_pos_left _ (by omega))
  have h400 : 400 * (Γ.length + Δ.length + 10) * (seqSize Γ Δ + 120 * L) =
      190 * (Γ.length + Δ.length + 10) * (seqSize Γ Δ + 120 * L) +
      190 * (Γ.length + Δ.length + 10) * (seqSize Γ Δ + 120 * L) +
      20 * (Γ.length + Δ.length + 10) * (seqSize Γ Δ + 120 * L) := by
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
  rw [h400]; omega

private theorem g0StarBinOp_r1_le (xs : Fin 4 → QForm) (hQF : ∀ r, IsQFree (xs r) = true)
    (goal : BoolForm 4) (b₁ b₂ j : Nat) (Γ Δ : List QForm) (L : Nat) (hL : 1 ≤ L)
    (hValid : boolSeqValidAll [BoolForm.iff (.var 0) (.var 1), BoolForm.iff (.var 2) (.var 3)] [goal] = true)
    (hIn : ∀ g ∈ [BoolForm.iff (.var 0) (.var 1), BoolForm.iff (.var 2) (.var 3)], g.inst xs ∈ Γ)
    (hxs : ∀ r, qSize (xs r) ≤ L) (hG : goal.size ≤ 15) (hGSz : qSize (goal.inst xs) ≤ 15) :
    gStarSize (g0StarRule xs hQF [BoolForm.iff (.var 0) (.var 1), BoolForm.iff (.var 2) (.var 3)]
      goal Γ (wireEqF b₁ b₂ j :: Δ) hValid hIn) ≤
      190 * (Γ.length + Δ.length + 10) * (seqSize Γ Δ + 120 * L) := by
  have hR := g0StarRule_size xs hQF _ goal Γ (wireEqF b₁ b₂ j :: Δ) hValid hIn L 15 hL hxs
    ⟨fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> decide, hG⟩
  refine Nat.le_trans hR (Nat.mul_le_mul (by simp only [List.length_cons, List.length_nil]; omega) ?_)
  simp only [List.length_cons, List.length_nil, seqSize, qListSize, wireEqF, qIff, qSize]
  omega

private theorem g0StarBinOp_r2_le (op1 op2 : QForm) (Γ Δ : List QForm) (L : Nat) (hL : 1 ≤ L)
    (hop1 : qSize op1 ≤ 3) (hop2 : qSize op2 ≤ 3)
    (xs : Fin 4 → QForm) (hQF : ∀ r, IsQFree (xs r) = true)
    (hValid : boolSeqValidAll
      [BoolForm.iff (.var 0) (.var 2), BoolForm.iff (.var 1) (.var 3), BoolForm.iff (.var 2) (.var 3)]
      [BoolForm.iff (.var 0) (.var 1)] = true)
    (hIn : ∀ g ∈ [BoolForm.iff (.var 0) (.var 2), BoolForm.iff (.var 1) (.var 3), BoolForm.iff (.var 2) (.var 3)],
      g.inst xs ∈ qIff op1 op2 :: Γ)
    (hxs : ∀ r, qSize (xs r) ≤ 3 * L) (hGSz : qSize ((BoolForm.iff (.var 0) (.var 1)).inst xs) ≤ 7) :
    gStarSize (g0StarRule xs hQF
      [BoolForm.iff (.var 0) (.var 2), BoolForm.iff (.var 1) (.var 3), BoolForm.iff (.var 2) (.var 3)]
      (BoolForm.iff (.var 0) (.var 1)) (qIff op1 op2 :: Γ) Δ hValid hIn) ≤
      190 * (Γ.length + Δ.length + 10) * (seqSize Γ Δ + 120 * L) := by
  have hR := g0StarRule_size xs hQF _ _ (qIff op1 op2 :: Γ) Δ hValid hIn (3 * L) 7 (by omega) hxs
    ⟨fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> decide, by decide⟩
  refine Nat.le_trans hR (Nat.mul_le_mul (by simp only [List.length_cons, List.length_nil]; omega) ?_)
  have hMul : (4 + (3 + 1) * 7) * (3 * L) = 96 * L := by
    rw [← Nat.mul_assoc]
  simp only [List.length_cons, List.length_nil, seqSize, qListSize, qIff, qSize] at hR ⊢
  omega

/-- Uniform linear-in-`seqSize` size bound for `g0StarGateCongrStep`. -/
theorem g0StarGateCongrStep_size (b₁ b₂ j : Nat) (op₁ op₂ : GateOp) (Γ Δ : List QForm)
    (hwf₁ : op₁.wf j = true) (hwf₂ : op₂.wf j = true)
    (hqf₁ : op₁.inputQFree = true) (hqf₂ : op₂.inputQFree = true)
    (hMem₁ : qIff (.fvar (b₁ + j)) (op₁.toQForm b₁) ∈ Γ)
    (hMem₂ : qIff (.fvar (b₂ + j)) (op₂.toQForm b₂) ∈ Γ)
    (hPrior : ∀ r < j, wireEqF b₁ b₂ r ∈ Γ)
    (hMatch : GateMatch op₁ op₂ Γ Δ)
    (L BLeaf : Nat) (hL : 1 ≤ L) (hL1 : op₁.leafSize ≤ L) (hL2 : op₂.leafSize ≤ L)
    (hBL : hMatch.leafSizeLe BLeaf) :
    gStarSize (g0StarGateCongrStep b₁ b₂ j op₁ op₂ Γ Δ hwf₁ hwf₂ hqf₁ hqf₂ hMem₁ hMem₂ hPrior hMatch) ≤
      BLeaf + 400 * (Γ.length + Δ.length + 10) * (seqSize Γ Δ + 120 * L) := by
  have hSpos := seqSize_pos Γ Δ
  rcases hMatch with ⟨rfl⟩ | ⟨q₁, q₂, rfl, rfl, dLeaf⟩
  · cases op₁ with
    | constFalse =>
        dsimp only [g0StarGateCongrStep]
        exact g0StarRule_small_le ![.fvar (b₁ + j), .fvar (b₂ + j)] _ _ _ Γ Δ (by decide) _ L BLeaf hL
          (fun r => by fin_cases r <;> dsimp <;> simp only [qSize] <;> omega) (by decide) (by decide)
          ⟨fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl <;> decide,
           by decide⟩ (by simp [BoolForm.inst, BoolForm.iff, qIff, qSize])
    | constTrue =>
        dsimp only [g0StarGateCongrStep]
        exact g0StarRule_small_le ![.fvar (b₁ + j), .fvar (b₂ + j)] _ _ _ Γ Δ (by decide) _ L BLeaf hL
          (fun r => by fin_cases r <;> dsimp <;> simp only [qSize] <;> omega) (by decide) (by decide)
          ⟨fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl <;> decide,
           by decide⟩ (by simp [BoolForm.inst, BoolForm.iff, qIff, qSize])
    | input q =>
        dsimp only [g0StarGateCongrStep]
        simp only [GateOp.leafSize] at hL1
        exact g0StarRule_small_le ![.fvar (b₁ + j), .fvar (b₂ + j), q] _ _ _ Γ Δ (by decide) _ L BLeaf hL
          (fun r => by fin_cases r <;> dsimp <;> first | (simp only [qSize]; omega) | omega)
          (by decide) (by decide)
          ⟨fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl <;> decide,
           by decide⟩ (by simp [BoolForm.inst, BoolForm.iff, qIff, qSize])
    | copy a =>
        dsimp only [g0StarGateCongrStep]
        exact g0StarRule_small_le ![.fvar (b₁ + j), .fvar (b₂ + j), .fvar (b₁ + a), .fvar (b₂ + a)] _ _ _ Γ Δ
          (by decide) _ L BLeaf hL (fun r => by fin_cases r <;> dsimp <;> simp only [qSize] <;> omega)
          (by decide) (by decide)
          ⟨fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl <;> decide,
           by decide⟩ (by simp [BoolForm.inst, BoolForm.iff, qIff, qSize])
    | neg a =>
        dsimp only [g0StarGateCongrStep]
        exact g0StarRule_small_le ![.fvar (b₁ + j), .fvar (b₂ + j), .fvar (b₁ + a), .fvar (b₂ + a)] _ _ _ Γ Δ
          (by decide) _ L BLeaf hL (fun r => by fin_cases r <;> dsimp <;> simp only [qSize] <;> omega)
          (by decide) (by decide)
          ⟨fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl <;> decide,
           by decide⟩ (by simp [BoolForm.inst, BoolForm.iff, qIff, qSize])
    | and a b =>
        dsimp only [g0StarGateCongrStep]
        set op1 := QForm.and (.fvar (b₁ + a)) (.fvar (b₁ + b))
        set op2 := QForm.and (.fvar (b₂ + a)) (.fvar (b₂ + b))
        refine g0StarBinOp_step_le b₁ b₂ j op1 op2 Γ Δ L BLeaf hL _ _ ?_ ?_ rfl
        · exact g0StarBinOp_r1_le _ _ _ b₁ b₂ j Γ Δ L hL (by decide) _
            (fun r => by fin_cases r <;> dsimp <;> simp only [qSize] <;> omega)
            (by decide) (by simp [BoolForm.inst, BoolForm.iff, qIff, qSize])
        · exact g0StarBinOp_r2_le op1 op2 Γ Δ L hL (by simp [op1, qSize]) (by simp [op2, qSize])
            _ _ (by decide) _
            (fun r => by fin_cases r <;> dsimp <;> simp only [op1, op2, qSize] <;> omega)
            (by simp [BoolForm.inst, BoolForm.iff, qIff, qSize])
    | or a b =>
        dsimp only [g0StarGateCongrStep]
        set op1 := QForm.or (.fvar (b₁ + a)) (.fvar (b₁ + b))
        set op2 := QForm.or (.fvar (b₂ + a)) (.fvar (b₂ + b))
        refine g0StarBinOp_step_le b₁ b₂ j op1 op2 Γ Δ L BLeaf hL _ _ ?_ ?_ rfl
        · exact g0StarBinOp_r1_le _ _ _ b₁ b₂ j Γ Δ L hL (by decide) _
            (fun r => by fin_cases r <;> dsimp <;> simp only [qSize] <;> omega)
            (by decide) (by simp [BoolForm.inst, BoolForm.iff, qIff, qSize])
        · exact g0StarBinOp_r2_le op1 op2 Γ Δ L hL (by simp [op1, qSize]) (by simp [op2, qSize])
            _ _ (by decide) _
            (fun r => by fin_cases r <;> dsimp <;> simp only [op1, op2, qSize] <;> omega)
            (by simp [BoolForm.inst, BoolForm.iff, qIff, qSize])
  · dsimp only [g0StarGateCongrStep]
    simp only [GateOp.leafSize] at hL1 hL2
    have hBL' : gStarSize dLeaf ≤ BLeaf := hBL
    simp only [gStarSize, List.nil_append]
    refine Nat.le_trans (Nat.add_le_add (Nat.le_refl _) (Nat.add_le_add (Nat.le_refl _)
      (g0StarRule_size ![.fvar (b₁ + j), .fvar (b₂ + j), q₁, q₂] _ _ _
        (qIff q₁ q₂ :: Γ) Δ (by decide) _ L 7 hL
        (fun r => by fin_cases r <;> dsimp <;> first | (simp only [qSize]; omega) | omega)
        ⟨fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl <;> decide,
         by decide⟩))) ?_
    have hC1 : 2 ^ 4 * (3 * 7 + 2 * (4 + 3 + 1 + (Γ.length + 1) + Δ.length) + 1 + (4 * 4 + 4)) +
        3 * (2 * (3 + (Γ.length + 1)) + 1) ≤ 200 * (Γ.length + Δ.length + 10) := by omega
    have hC2 : seqSize (qIff q₁ q₂ :: Γ)
          ((BoolForm.iff (.var 0) (.var 1)).inst ![.fvar (b₁ + j), .fvar (b₂ + j), q₁, q₂] :: Δ) +
        (4 + (3 + 1) * 7) * L ≤ seqSize Γ Δ + 120 * L := by
      simp only [seqSize, qListSize, BoolForm.inst, BoolForm.iff, qIff, qSize]
      dsimp
      simp only [qSize]; omega
    have hProd : (2 ^ 4 * (3 * 7 + 2 * (4 +
          ([BoolForm.iff (.var 0) (.var 2), BoolForm.iff (.var 1) (.var 3),
            BoolForm.iff (.var 2) (.var 3)] : List (BoolForm 4)).length +
          1 + (qIff q₁ q₂ :: Γ).length + Δ.length) + 1 + (4 * 4 + 4)) +
        ([BoolForm.iff (.var 0) (.var 2), BoolForm.iff (.var 1) (.var 3),
          BoolForm.iff (.var 2) (.var 3)] : List (BoolForm 4)).length *
          (2 * (([BoolForm.iff (.var 0) (.var 2), BoolForm.iff (.var 1) (.var 3),
            BoolForm.iff (.var 2) (.var 3)] : List (BoolForm 4)).length + (qIff q₁ q₂ :: Γ).length) + 1)) *
        (seqSize (qIff q₁ q₂ :: Γ)
          ((BoolForm.iff (.var 0) (.var 1)).inst ![.fvar (b₁ + j), .fvar (b₂ + j), q₁, q₂] :: Δ) +
        (4 + (([BoolForm.iff (.var 0) (.var 2), BoolForm.iff (.var 1) (.var 3),
          BoolForm.iff (.var 2) (.var 3)] : List (BoolForm 4)).length + 1) * 7) * L) ≤
        200 * (Γ.length + Δ.length + 10) * (seqSize Γ Δ + 120 * L) := by
      simp only [List.length_cons, List.length_nil]
      exact Nat.mul_le_mul hC1 hC2
    have hHead : seqSize Γ (wireEqF b₁ b₂ j :: Δ) +
        (seqSize Γ (qIff q₁ q₂ :: wireEqF b₁ b₂ j :: Δ) +
          seqSize Γ (wireEqF b₁ b₂ j :: qIff q₁ q₂ :: Δ)) ≤
        3 * (seqSize Γ Δ + 120 * L) := by
      simp only [seqSize, qListSize, wireEqF, qIff, qSize]; omega
    have hEx : 3 * (seqSize Γ Δ + 120 * L) ≤
        200 * (Γ.length + Δ.length + 10) * (seqSize Γ Δ + 120 * L) :=
      Nat.mul_le_mul_right _ (by omega)
    have h400 : 400 * (Γ.length + Δ.length + 10) * (seqSize Γ Δ + 120 * L) =
        200 * (Γ.length + Δ.length + 10) * (seqSize Γ Δ + 120 * L) +
        200 * (Γ.length + Δ.length + 10) * (seqSize Γ Δ + 120 * L) := by
      rw [← Nat.add_mul, ← Nat.add_mul]
    rw [h400]
    have h4eq : Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))) = 4 := rfl
    simp only [h4eq]
    omega

/-- **Continuation-Style `G_0^*` Circuit Congruence Elimination (`g0Star_circuit_congr_elim`):**
Given two circuits `c₁, c₂` of equal size whose Tseitin definitions sit in `Γ` at bases `b₁, b₂`
and whose gates match (`GateMatch`), discharges all `c₁.size` wire equivalences
`accumList (wireEqF b₁ b₂) c₁.size` from a continuation `dCont` in strictly polynomial `G_0^*` size
via `g0StarAccumCuts`. -/
def g0Star_circuit_congr_elim (c₁ c₂ : QCircuit) (b₁ b₂ : Nat) (Γ Δ : List QForm)
    (hlen : c₁.size = c₂.size) (hqf₁ : c₁.inputsQFree = true) (hqf₂ : c₂.inputsQFree = true)
    (hDef₁ : ∀ φ ∈ circuitDefList c₁ b₁, φ ∈ Γ)
    (hDef₂ : ∀ φ ∈ circuitDefList c₂ b₂, φ ∈ Γ)
    (hMatch : ∀ (j : Nat) (hj : j < c₁.size),
      GateMatch (gateAtLt c₁.gatesRev j hj).1 (gateAtLt c₂.gatesRev j (Nat.lt_of_lt_of_eq hj hlen)).1
        (accumList (wireEqF b₁ b₂) j ++ Γ) Δ)
    (dCont : GStarProof 0 (accumList (wireEqF b₁ b₂) c₁.size ++ Γ) Δ) :
    GStarProof 0 Γ Δ :=
  g0StarAccumCuts (wireEqF b₁ b₂) (fun _ => rfl) c₁.size
    (fun j hj =>
      let r₁ := gateAtLt c₁.gatesRev j hj
      let r₂ := gateAtLt c₂.gatesRev j (Nat.lt_of_lt_of_eq hj hlen)
      g0StarGateCongrStep b₁ b₂ j r₁.1 r₂.1 (accumList (wireEqF b₁ b₂) j ++ Γ) Δ
        (wf_of_gateAtAux c₁.wf r₁.2) (wf_of_gateAtAux c₂.wf r₂.2)
        (inputQFree_of_gateAtAux hqf₁ r₁.2) (inputQFree_of_gateAtAux hqf₂ r₂.2)
        (List.mem_append_right _ (hDef₁ _ (mem_circuitDefListAux_of_gateAtAux b₁ r₁.2)))
        (List.mem_append_right _ (hDef₂ _ (mem_circuitDefListAux_of_gateAtAux b₂ r₂.2)))
        (fun _ hr => List.mem_append_left _ (mem_accumList_of_lt (wireEqF b₁ b₂) hr))
        (hMatch j hj))
    dCont

/-- Polynomial size bound for `g0Star_circuit_congr_elim`. -/
theorem g0Star_circuit_congr_elim_size (c₁ c₂ : QCircuit) (b₁ b₂ : Nat) (Γ Δ : List QForm)
    (hlen : c₁.size = c₂.size) (hqf₁ : c₁.inputsQFree = true) (hqf₂ : c₂.inputsQFree = true)
    (hDef₁ : ∀ φ ∈ circuitDefList c₁ b₁, φ ∈ Γ)
    (hDef₂ : ∀ φ ∈ circuitDefList c₂ b₂, φ ∈ Γ)
    (hMatch : ∀ (j : Nat) (hj : j < c₁.size),
      GateMatch (gateAtLt c₁.gatesRev j hj).1 (gateAtLt c₂.gatesRev j (Nat.lt_of_lt_of_eq hj hlen)).1
        (accumList (wireEqF b₁ b₂) j ++ Γ) Δ)
    (dCont : GStarProof 0 (accumList (wireEqF b₁ b₂) c₁.size ++ Γ) Δ)
    (BLeaf : Nat)
    (hBL : ∀ (j : Nat) (hj : j < c₁.size), (hMatch j hj).leafSizeLe BLeaf) :
    gStarSize (g0Star_circuit_congr_elim c₁ c₂ b₁ b₂ Γ Δ hlen hqf₁ hqf₂ hDef₁ hDef₂ hMatch dCont) ≤
      gStarSize dCont +
        c₁.size * (BLeaf + 401 * (c₁.size + Γ.length + Δ.length + 10) *
          (seqSize Γ Δ + 7 * c₁.size + 120 * Nat.max c₁.maxLeafSize c₂.maxLeafSize)) := by
  dsimp only [g0Star_circuit_congr_elim]
  set L := Nat.max c₁.maxLeafSize c₂.maxLeafSize
  have hL : 1 ≤ L := Nat.le_trans (one_le_gatesMaxLeafSize c₁.gatesRev) (Nat.le_max_left _ _)
  set BStep := BLeaf + 400 * (c₁.size + Γ.length + Δ.length + 10) * (seqSize Γ Δ + 7 * c₁.size + 120 * L)
  refine Nat.le_trans (g0StarAccumCuts_size (wireEqF b₁ b₂) (fun _ => rfl) BStep 7 c₁.size _ dCont
    (fun _ _ => Nat.le_refl 7) ?_) ?_
  · intro j hj
    have h1 := g0StarGateCongrStep_size b₁ b₂ j
      (gateAtLt c₁.gatesRev j hj).1
      (gateAtLt c₂.gatesRev j (Nat.lt_of_lt_of_eq hj hlen)).1
      (accumList (wireEqF b₁ b₂) j ++ Γ) Δ
      (wf_of_gateAtAux c₁.wf (gateAtLt c₁.gatesRev j hj).2)
      (wf_of_gateAtAux c₂.wf (gateAtLt c₂.gatesRev j (Nat.lt_of_lt_of_eq hj hlen)).2)
      (inputQFree_of_gateAtAux hqf₁ (gateAtLt c₁.gatesRev j hj).2)
      (inputQFree_of_gateAtAux hqf₂ (gateAtLt c₂.gatesRev j (Nat.lt_of_lt_of_eq hj hlen)).2)
      (List.mem_append_right _ (hDef₁ _ (mem_circuitDefListAux_of_gateAtAux b₁ (gateAtLt c₁.gatesRev j hj).2)))
      (List.mem_append_right _ (hDef₂ _
        (mem_circuitDefListAux_of_gateAtAux b₂ (gateAtLt c₂.gatesRev j (Nat.lt_of_lt_of_eq hj hlen)).2)))
      (fun _ hr => List.mem_append_left _ (mem_accumList_of_lt (wireEqF b₁ b₂) hr))
      (hMatch j hj) L BLeaf hL
      (Nat.le_trans (leafSize_of_gateAtAux (gateAtLt c₁.gatesRev j hj).2) (Nat.le_max_left _ _))
      (Nat.le_trans (leafSize_of_gateAtAux (gateAtLt c₂.gatesRev j (Nat.lt_of_lt_of_eq hj hlen)).2)
        (Nat.le_max_right _ _))
      (hBL j hj)
    have hQ : qListSize (accumList (wireEqF b₁ b₂) j) ≤ j * 7 :=
      qListSize_accumList_le (wireEqF b₁ b₂) 7 j (fun _ _ => Nat.le_refl 7)
    have hLen : (accumList (wireEqF b₁ b₂) j ++ Γ).length + Δ.length + 10 ≤
        c₁.size + Γ.length + Δ.length + 10 := by
      simp only [List.length_append, accumList_length]; omega
    have hSeq : seqSize (accumList (wireEqF b₁ b₂) j ++ Γ) Δ + 120 * L ≤
        seqSize Γ Δ + 7 * c₁.size + 120 * L := by
      simp only [seqSize, qListSize_append]; omega
    exact Nat.le_trans h1 (Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left 400 hLen) hSeq) BLeaf)
  · apply Nat.add_le_add_left
    apply Nat.mul_le_mul_left
    have hTail : seqSize Γ Δ + c₁.size * 7 ≤
        (c₁.size + Γ.length + Δ.length + 10) * (seqSize Γ Δ + 7 * c₁.size + 120 * L) :=
      Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    have h401 : 401 * (c₁.size + Γ.length + Δ.length + 10) * (seqSize Γ Δ + 7 * c₁.size + 120 * L) =
        400 * (c₁.size + Γ.length + Δ.length + 10) * (seqSize Γ Δ + 7 * c₁.size + 120 * L) +
        (c₁.size + Γ.length + Δ.length + 10) * (seqSize Γ Δ + 7 * c₁.size + 120 * L) := by
      have h : 400 * (c₁.size + Γ.length + Δ.length + 10) + (c₁.size + Γ.length + Δ.length + 10) =
          401 * (c₁.size + Γ.length + Δ.length + 10) := by omega
      rw [← Nat.add_mul, h]
    dsimp only [BStep]
    omega

/-- **Continuation-Style `G_0^*` Circuit Determinism (`g0Star_circuit_det_elim`):**
For a single circuit `c` evaluated at two wire bases `b₁, b₂`, discharges all wire equivalences
`accumList (wireEqF b₁ b₂) c.size` from `dCont` with zero leaf proofs needed. -/
def g0Star_circuit_det_elim (c : QCircuit) (b₁ b₂ : Nat) (Γ Δ : List QForm)
    (hqf : c.inputsQFree = true)
    (hDef₁ : ∀ φ ∈ circuitDefList c b₁, φ ∈ Γ)
    (hDef₂ : ∀ φ ∈ circuitDefList c b₂, φ ∈ Γ)
    (dCont : GStarProof 0 (accumList (wireEqF b₁ b₂) c.size ++ Γ) Δ) :
    GStarProof 0 Γ Δ :=
  g0Star_circuit_congr_elim c c b₁ b₂ Γ Δ rfl hqf hqf hDef₁ hDef₂ (fun _ _ => .eq rfl) dCont

/-- Polynomial size bound for `g0Star_circuit_det_elim`. -/
theorem g0Star_circuit_det_elim_size (c : QCircuit) (b₁ b₂ : Nat) (Γ Δ : List QForm)
    (hqf : c.inputsQFree = true)
    (hDef₁ : ∀ φ ∈ circuitDefList c b₁, φ ∈ Γ)
    (hDef₂ : ∀ φ ∈ circuitDefList c b₂, φ ∈ Γ)
    (dCont : GStarProof 0 (accumList (wireEqF b₁ b₂) c.size ++ Γ) Δ) :
    gStarSize (g0Star_circuit_det_elim c b₁ b₂ Γ Δ hqf hDef₁ hDef₂ dCont) ≤
      gStarSize dCont +
        c.size * (401 * (c.size + Γ.length + Δ.length + 10) *
          (seqSize Γ Δ + 7 * c.size + 120 * c.maxLeafSize)) := by
  simpa only [g0Star_circuit_det_elim, Nat.zero_add, Nat.max_self] using
    g0Star_circuit_congr_elim_size c c b₁ b₂ Γ Δ rfl hqf hqf hDef₁ hDef₂ (fun _ _ => .eq rfl) dCont 0
      (fun _ _ => trivial)

private theorem circuitDef_eq_qConj (c : QCircuit) (b : Nat) :
    qConj (circuitDefList c b) = circuitDef c b := rfl

private theorem mul_sq_k_le {a b k N M : Nat} (ha : a ≤ N * N) (hb : b ≤ k * M) :
    a * b ≤ k * (N * N) * M := by
  have hm := Nat.mul_le_mul ha hb
  have hc : N * N * (k * M) = k * (N * N) * M := by
    rw [Nat.mul_left_comm (N * N) k M, ← Nat.mul_assoc]
  rw [← hc]; exact hm

private theorem mul_k1_k2_le {a b k₁ k₂ N M : Nat}
    (ha : a ≤ k₁ * (N * N)) (hb : b ≤ k₂ * M) :
    a * b ≤ (k₁ * k₂) * (N * N) * M := by
  have hm := Nat.mul_le_mul ha hb
  have hc : k₁ * (N * N) * (k₂ * M) = (k₁ * k₂) * (N * N) * M := by
    calc k₁ * (N * N) * (k₂ * M)
        = k₁ * (N * N) * k₂ * M := (Nat.mul_assoc _ _ _).symm
      _ = k₁ * (N * N * k₂) * M := by rw [Nat.mul_assoc k₁ (N * N) k₂]
      _ = k₁ * (k₂ * (N * N)) * M := by rw [Nat.mul_comm (N * N) k₂]
      _ = (k₁ * k₂) * (N * N) * M := by rw [← Nat.mul_assoc k₁ k₂ (N * N)]
  rw [← hc]; exact hm

private theorem mul_one_sq_le {k N M : Nat} (hN : 1 ≤ N) : k * M ≤ k * (N * N) * M := by
  have hNN : 1 ≤ N * N := Nat.mul_le_mul hN hN
  have := Nat.mul_le_mul_right M (Nat.mul_le_mul_left k hNN)
  simpa only [Nat.mul_one] using this

private theorem mul_lin_sq_le {a b k N M : Nat} (hN : 1 ≤ N) (ha : a ≤ N) (hb : b ≤ k * M) :
    a * b ≤ k * (N * N) * M :=
  mul_sq_k_le (Nat.le_trans ha (Nat.le_mul_of_pos_right N hN)) hb

private theorem sum4_sq_le {a₁ a₂ a₃ a₄ c N M : Nat} (h : a₁ + a₂ + a₃ + a₄ ≤ c) :
    a₁ * (N * N) * M + a₂ * (N * N) * M + a₃ * (N * N) * M + a₄ * (N * N) * M ≤ c * (N * N) * M := by
  rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
  exact Nat.mul_le_mul_right M
    (by rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]; exact Nat.mul_le_mul_right (N * N) h)

private theorem sum5_sq_le {a₁ a₂ a₃ a₄ a₅ c N M : Nat} (h : a₁ + a₂ + a₃ + a₄ + a₅ ≤ c) :
    a₁ * (N * N) * M + a₂ * (N * N) * M + a₃ * (N * N) * M + a₄ * (N * N) * M + a₅ * (N * N) * M ≤
      c * (N * N) * M := by
  rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
  exact Nat.mul_le_mul_right M
    (by rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]; exact Nat.mul_le_mul_right (N * N) h)

/-- Derive `circuitDef c b₁, circuitDef c b₂, Γ ⊢ (.fvar (b₁ + outWire) ↔ .fvar (b₂ + outWire)), Δ`
in `G_0^*` with polynomial size. -/
def g0Star_circuit_det (c : QCircuit) (b₁ b₂ outWire : Nat) (Γ Δ : List QForm)
    (hout : outWire < c.size) (hqf : c.inputsQFree = true) :
    GStarProof 0 (circuitDef c b₁ :: circuitDef c b₂ :: Γ) (wireEqF b₁ b₂ outWire :: Δ) :=
  let dInner : GStarProof 0 (circuitDefList c b₂ ++ circuitDefList c b₁ ++ Γ) (wireEqF b₁ b₂ outWire :: Δ) :=
    g0Star_circuit_det_elim c b₁ b₂
      (circuitDefList c b₂ ++ circuitDefList c b₁ ++ Γ) (wireEqF b₁ b₂ outWire :: Δ) hqf
      (fun _ h => List.mem_append_left _ (List.mem_append_right _ h))
      (fun _ h => List.mem_append_left _ (List.mem_append_left _ h))
      (.ax (wireEqF b₁ b₂ outWire)
        (List.mem_append_left _ (mem_accumList_of_lt (wireEqF b₁ b₂) hout))
        List.mem_cons_self)
  let dUnp2 : GStarProof 0 (circuitDef c b₂ :: (circuitDefList c b₁ ++ Γ)) (wireEqF b₁ b₂ outWire :: Δ) :=
    gStarCastL (congrArg (· :: _) (circuitDef_eq_qConj c b₂))
      (gStarUnpackConjL (circuitDefList c b₂) (gStarCastL (by simp [List.append_assoc]) dInner))
  let dSwap : GStarProof 0 (circuitDefList c b₁ ++ (circuitDef c b₂ :: Γ)) (wireEqF b₁ b₂ outWire :: Δ) :=
    gStarCastL (by simp) (gStarMoveLRight [] (circuitDef c b₂) (circuitDefList c b₁) (suf := Γ)
      (gStarCastL (by simp) dUnp2))
  gStarCastL (congrArg (· :: _) (circuitDef_eq_qConj c b₁)) (gStarUnpackConjL (circuitDefList c b₁) dSwap)

/-- Polynomial size bound for `g0Star_circuit_det`. -/
theorem g0Star_circuit_det_size (c : QCircuit) (b₁ b₂ outWire : Nat) (Γ Δ : List QForm)
    (hout : outWire < c.size) (hqf : c.inputsQFree = true) :
    gStarSize (g0Star_circuit_det c b₁ b₂ outWire Γ Δ hout hqf) ≤
      5000 * (c.size + Γ.length + Δ.length + 10) ^ 2 *
        (seqSize Γ Δ + (c.size + 1) * (120 * c.maxLeafSize + 70)) := by
  dsimp only [g0Star_circuit_det]
  rw [gStarSize_castL]
  set dInner : GStarProof 0 (circuitDefList c b₂ ++ circuitDefList c b₁ ++ Γ) (wireEqF b₁ b₂ outWire :: Δ) :=
    g0Star_circuit_det_elim c b₁ b₂
      (circuitDefList c b₂ ++ circuitDefList c b₁ ++ Γ) (wireEqF b₁ b₂ outWire :: Δ) hqf
      (fun _ h => List.mem_append_left _ (List.mem_append_right _ h))
      (fun _ h => List.mem_append_left _ (List.mem_append_left _ h))
      (.ax (wireEqF b₁ b₂ outWire)
        (List.mem_append_left _ (mem_accumList_of_lt (wireEqF b₁ b₂) hout))
        List.mem_cons_self)
  set dUnp2 : GStarProof 0 (circuitDef c b₂ :: (circuitDefList c b₁ ++ Γ)) (wireEqF b₁ b₂ outWire :: Δ) :=
    gStarCastL (congrArg (· :: _) (circuitDef_eq_qConj c b₂))
      (gStarUnpackConjL (circuitDefList c b₂) (gStarCastL (by simp [List.append_assoc]) dInner))
  set dSwap : GStarProof 0 (circuitDefList c b₁ ++ (circuitDef c b₂ :: Γ)) (wireEqF b₁ b₂ outWire :: Δ) :=
    gStarCastL (by simp) (gStarMoveLRight [] (circuitDef c b₂) (circuitDefList c b₁) (suf := Γ)
      (gStarCastL (by simp) dUnp2))
  have h1 := gStarUnpackConjL_size (circuitDefList c b₁) (Γ := circuitDef c b₂ :: Γ)
    (Δ := wireEqF b₁ b₂ outWire :: Δ) dSwap
  have h2 : gStarSize dSwap ≤
      gStarSize dUnp2 + (circuitDefList c b₁).length *
        seqSize ([] ++ circuitDefList c b₁ ++ [circuitDef c b₂] ++ Γ) (wireEqF b₁ b₂ outWire :: Δ) := by
    dsimp only [dSwap]; rw [gStarSize_castL]
    have hm := gStarMoveLRight_size [] (circuitDef c b₂) (circuitDefList c b₁) (suf := Γ)
      (gStarCastL (by simp) dUnp2)
    rw [gStarSize_castL] at hm; exact hm
  have h3 : gStarSize dUnp2 ≤
      gStarSize dInner + ((circuitDefList c b₂).length + 1) * ((circuitDefList c b₂).length + 1) *
        (qListSize (circuitDefList c b₂) + seqSize (circuitDefList c b₁ ++ Γ) (wireEqF b₁ b₂ outWire :: Δ) + 2) := by
    dsimp only [dUnp2]; rw [gStarSize_castL]
    have hm := gStarUnpackConjL_size (circuitDefList c b₂) (Γ := circuitDefList c b₁ ++ Γ)
      (Δ := wireEqF b₁ b₂ outWire :: Δ) (gStarCastL (by simp [List.append_assoc]) dInner)
    rw [gStarSize_castL] at hm; exact hm
  have h4 := g0Star_circuit_det_elim_size c b₁ b₂
    (circuitDefList c b₂ ++ circuitDefList c b₁ ++ Γ) (wireEqF b₁ b₂ outWire :: Δ) hqf
    (fun _ h => List.mem_append_left _ (List.mem_append_right _ h))
    (fun _ h => List.mem_append_left _ (List.mem_append_left _ h))
    (.ax (wireEqF b₁ b₂ outWire)
      (List.mem_append_left _ (mem_accumList_of_lt (wireEqF b₁ b₂) hout))
      List.mem_cons_self)
  have hL1 : (circuitDefList c b₁).length = c.size := circuitDefListAux_length b₁ c.gatesRev
  have hL2 : (circuitDefList c b₂).length = c.size := circuitDefListAux_length b₂ c.gatesRev
  have hQ1 : qListSize (circuitDefList c b₁) ≤ c.size * (2 * c.maxLeafSize + 9) :=
    qListSize_circuitDefListAux_le b₁ c.gatesRev
  have hQ2 : qListSize (circuitDefList c b₂) ≤ c.size * (2 * c.maxLeafSize + 9) :=
    qListSize_circuitDefListAux_le b₂ c.gatesRev
  have hDef2 : qSize (circuitDef c b₂) ≤ c.size * (2 * c.maxLeafSize + 10) + 1 :=
    qSize_circuitDef_le c b₂
  set N := c.size + Γ.length + Δ.length + 10
  set K := (c.size + 1) * (120 * c.maxLeafSize + 70)
  set M := seqSize Γ Δ + K
  have hN1 : 1 ≤ N := by simp only [N]; omega
  have hSq : N ^ 2 = N * N := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  have hKexp : K = c.size * (120 * c.maxLeafSize + 70) + (120 * c.maxLeafSize + 70) := by
    simp only [K, Nat.add_mul, Nat.one_mul]
  have hC1 : c.size * (2 * c.maxLeafSize + 9) ≤ K := by
    have := Nat.mul_le_mul_left c.size (by omega : 2 * c.maxLeafSize + 9 ≤ 120 * c.maxLeafSize + 70)
    omega
  have hC2 : c.size * (2 * c.maxLeafSize + 10) ≤ K := by
    have := Nat.mul_le_mul_left c.size (by omega : 2 * c.maxLeafSize + 10 ≤ 120 * c.maxLeafSize + 70)
    omega
  have hC7 : c.size * 7 ≤ K := by
    have := Nat.mul_le_mul_left c.size (by omega : 7 ≤ 120 * c.maxLeafSize + 70)
    omega
  have hAx : gStarSize (.ax (wireEqF b₁ b₂ outWire)
      (List.mem_append_left _ (mem_accumList_of_lt (wireEqF b₁ b₂) hout))
      List.mem_cons_self : GStarProof 0
        (accumList (wireEqF b₁ b₂) c.size ++ (circuitDefList c b₂ ++ circuitDefList c b₁ ++ Γ))
        (wireEqF b₁ b₂ outWire :: Δ)) ≤ 4 * M := by
    have hAcc := qListSize_accumList_le (wireEqF b₁ b₂) 7 c.size (fun _ _ => Nat.le_refl 7)
    simp only [gStarSize, M, seqSize, qListSize_append, qListSize, wireEqF, qIff, qSize] at hQ1 hQ2 hAcc ⊢
    omega
  have hM1 : seqSize (circuitDefList c b₂ ++ circuitDefList c b₁ ++ Γ) (wireEqF b₁ b₂ outWire :: Δ) +
      7 * c.size + 120 * c.maxLeafSize ≤ 4 * M := by
    simp only [M, seqSize, qListSize_append, qListSize, wireEqF, qIff, qSize] at hQ1 hQ2 ⊢; omega
  have hS1 : qListSize (circuitDefList c b₁) +
      seqSize (circuitDef c b₂ :: Γ) (wireEqF b₁ b₂ outWire :: Δ) + 2 ≤ 3 * M := by
    simp only [M, seqSize, qListSize, wireEqF, qIff, qSize] at hQ1 hDef2 ⊢; omega
  have hS2 : seqSize ([] ++ circuitDefList c b₁ ++ [circuitDef c b₂] ++ Γ)
      (wireEqF b₁ b₂ outWire :: Δ) ≤ 3 * M := by
    simp only [M, seqSize, List.nil_append, qListSize_append, qListSize, wireEqF, qIff, qSize] at hQ1 hDef2 ⊢; omega
  have hS3 : qListSize (circuitDefList c b₂) +
      seqSize (circuitDefList c b₁ ++ Γ) (wireEqF b₁ b₂ outWire :: Δ) + 2 ≤ 3 * M := by
    simp only [M, seqSize, qListSize_append, qListSize, wireEqF, qIff, qSize] at hQ1 hQ2 ⊢; omega
  have hD4 : c.size * (401 * (c.size + (circuitDefList c b₂ ++ circuitDefList c b₁ ++ Γ).length +
        (wireEqF b₁ b₂ outWire :: Δ).length + 10) *
      (seqSize (circuitDefList c b₂ ++ circuitDefList c b₁ ++ Γ) (wireEqF b₁ b₂ outWire :: Δ) +
        7 * c.size + 120 * c.maxLeafSize)) ≤ (1203 * 4) * (N * N) * M := by
    have hB : c.size * (401 * (c.size + (circuitDefList c b₂ ++ circuitDefList c b₁ ++ Γ).length +
        (wireEqF b₁ b₂ outWire :: Δ).length + 10)) ≤ 1203 * (N * N) := by
      have hL : c.size + (circuitDefList c b₂ ++ circuitDefList c b₁ ++ Γ).length +
          (wireEqF b₁ b₂ outWire :: Δ).length + 10 ≤ 3 * N := by
        simp only [N, List.length_append, List.length_cons, hL1, hL2]; omega
      have h401 : 401 * (c.size + (circuitDefList c b₂ ++ circuitDefList c b₁ ++ Γ).length +
          (wireEqF b₁ b₂ outWire :: Δ).length + 10) ≤ 1203 * N := by
        have := Nat.mul_le_mul_left 401 hL
        rw [← Nat.mul_assoc] at this; exact this
      have hm := Nat.mul_le_mul (by simp only [N]; omega : c.size ≤ N) h401
      have hc : N * (1203 * N) = 1203 * (N * N) := by rw [Nat.mul_left_comm]
      rw [← hc]; exact hm
    rw [← Nat.mul_assoc]
    exact mul_k1_k2_le hB hM1
  have hAxN : 4 * M ≤ 4 * (N * N) * M := mul_one_sq_le hN1
  have hT1 := mul_sq_k_le (N := N) (M := M)
    (Nat.mul_le_mul (by simp only [N, hL1]; omega : (circuitDefList c b₁).length + 1 ≤ N)
      (by simp only [N, hL1]; omega : (circuitDefList c b₁).length + 1 ≤ N)) hS1
  have hT2 := mul_lin_sq_le (N := N) (M := M) hN1
    (by simp only [N, hL1]; omega : (circuitDefList c b₁).length ≤ N) hS2
  have hT3 := mul_sq_k_le (N := N) (M := M)
    (Nat.mul_le_mul (by simp only [N, hL2]; omega : (circuitDefList c b₂).length + 1 ≤ N)
      (by simp only [N, hL2]; omega : (circuitDefList c b₂).length + 1 ≤ N)) hS3
  have hTot := sum5_sq_le (N := N) (M := M) (a₁ := 1203 * 4) (a₂ := 4) (a₃ := 3) (a₄ := 3) (a₅ := 3) (c := 5000)
    (by omega)
  have h4' : gStarSize dInner ≤
      4 * M + c.size * (401 * (c.size + (circuitDefList c b₂ ++ circuitDefList c b₁ ++ Γ).length +
        (wireEqF b₁ b₂ outWire :: Δ).length + 10) *
      (seqSize (circuitDefList c b₂ ++ circuitDefList c b₁ ++ Γ) (wireEqF b₁ b₂ outWire :: Δ) +
        7 * c.size + 120 * c.maxLeafSize)) := Nat.le_trans h4 (Nat.add_le_add_right hAx _)
  rw [hSq]
  change gStarSize (gStarUnpackConjL (circuitDefList c b₁) dSwap) ≤ 5000 * (N * N) * M
  omega

private def g1StarCircuitSigmaToPiAt (c : QCircuit) (outWire b₁ : Nat) (Γ Δ : List QForm)
    (hout : outWire < c.size) (hqf : c.inputsQFree = true)
    (hb₁ : c.maxFVar ≤ b₁)
    (hΓ : ∀ g ∈ Γ, ∀ u, b₁ ≤ u → usesVarQ u g = false)
    (hΔ : ∀ d ∈ Δ, ∀ u, b₁ ≤ u → usesVarQ u d = false) :
    GStarProof 1 (circuitSigma c outWire :: Γ) (circuitPi c outWire :: Δ) :=
  let b₂ := b₁ + c.size
  have hb₂ : c.maxFVar ≤ b₂ := Nat.le_trans hb₁ (Nat.le_add_right _ _)
  have hDet : GStarProof 1 (circuitDef c b₁ :: circuitDef c b₂ :: .fvar (b₁ + outWire) :: Γ)
      (wireEqF b₁ b₂ outWire :: .fvar (b₂ + outWire) :: Δ) :=
    gStarMonoRank (Nat.zero_le 1)
      (g0Star_circuit_det c b₁ b₂ outWire (.fvar (b₁ + outWire) :: Γ) (.fvar (b₂ + outWire) :: Δ) hout hqf)
  have hMP0 : GStarProof 1 (wireEqF b₁ b₂ outWire :: .fvar (b₁ + outWire) :: circuitDef c b₂ :: circuitDef c b₁ :: Γ)
      (.fvar (b₂ + outWire) :: Δ) :=
    gStarCastL (congrArg (· :: _) (wireEqF_eq_qIff b₁ b₂ outWire))
      (gStarIffMP (circuitDef c b₂ :: circuitDef c b₁ :: Γ) Δ (.fvar (b₁ + outWire)) (.fvar (b₂ + outWire)))
  have hMP : GStarProof 1 (wireEqF b₁ b₂ outWire :: circuitDef c b₁ :: circuitDef c b₂ :: .fvar (b₁ + outWire) :: Γ)
      (.fvar (b₂ + outWire) :: Δ) :=
    .exchangeL (Γ₁ := [wireEqF b₁ b₂ outWire]) (circuitDef c b₂) (circuitDef c b₁)
      (.exchangeL (Γ₁ := [wireEqF b₁ b₂ outWire, circuitDef c b₂]) (.fvar (b₁ + outWire)) (circuitDef c b₁)
        (.exchangeL (Γ₁ := [wireEqF b₁ b₂ outWire]) (.fvar (b₁ + outWire)) (circuitDef c b₂) hMP0))
  have hBody : GStarProof 1 (circuitDef c b₁ :: circuitDef c b₂ :: .fvar (b₁ + outWire) :: Γ)
      (.fvar (b₂ + outWire) :: Δ) :=
    .cut (wireEqF b₁ b₂ outWire) (isSigmaQ1_wireEqF b₁ b₂ outWire) hDet hMP
  have hImp : GStarProof 1 (QForm.and (circuitDef c b₁) (.fvar (b₁ + outWire)) :: Γ)
      (.imp (circuitDef c b₂) (.fvar (b₂ + outWire)) :: Δ) :=
    .impR (circuitDef c b₂) (.fvar (b₂ + outWire))
      (.exchangeL (Γ₁ := []) (QForm.and (circuitDef c b₁) (.fvar (b₁ + outWire))) (circuitDef c b₂)
        (.andL (circuitDef c b₁) (.fvar (b₁ + outWire))
          (.exchangeL (Γ₁ := [circuitDef c b₁]) (circuitDef c b₂) (.fvar (b₁ + outWire)) hBody)))
  have hLcImp : lcQ 0 (.imp (circuitDef c b₂) (.fvar (b₂ + outWire))) = true := by
    have hdef := (Bool.and_eq_true_iff.mp (isQFree_circuitDef c b₂ hqf)).2
    simp only [lcQ, hdef, Bool.and_self]
  have hLcAnd : lcQ 0 (.and (circuitDef c b₁) (.fvar (b₁ + outWire))) = true := by
    have hdef := (Bool.and_eq_true_iff.mp (isQFree_circuitDef c b₁ hqf)).2
    simp only [lcQ, hdef, Bool.and_self]
  have hAllR : GStarProof 1 (QForm.and (circuitDef c b₁) (.fvar (b₁ + outWire)) :: Γ)
      (closeVars (varRange b₂ c.size) (.imp (circuitDef c b₂) (.fvar (b₂ + outWire))) :: Δ) :=
    gStarMultiAllR hLcImp (varRange b₂ c.size)
      (fun v hv g hg => by
        have hR := mem_varRange_iff.mp hv
        rcases List.mem_cons.mp hg with rfl | hg'
        · cases hu : usesVarQ v (QForm.and (circuitDef c b₁) (.fvar (b₁ + outWire))) with
          | false => rfl
          | true =>
              simp only [usesVarQ, Bool.or_eq_true, decide_eq_true_eq] at hu
              rcases hu with hdef | hEq
              · rcases usesVarQ_circuitDef_aux b₁ c.wf hdef with hlt | hblk
                · have h1 : gatesMaxFVar c.gatesRev ≤ b₁ := hb₁; omega
                · have h2 : c.gatesRev.length = c.size := rfl; omega
              · omega
        · exact hΓ g hg' v (Nat.le_trans (Nat.le_add_right b₁ c.size) hR.1))
      (fun v hv d hd =>
        have hR := mem_varRange_iff.mp hv
        hΔ d hd v (Nat.le_trans (Nat.le_add_right b₁ c.size) hR.1))
      hImp
  have hPiEq : closeVars (varRange b₂ c.size) (.imp (circuitDef c b₂) (.fvar (b₂ + outWire))) =
      circuitPi c outWire := circuitPiAt_eq_circuitPi c hout hb₂
  have hSigEq : closeExVars (varRange b₁ c.size) (.and (circuitDef c b₁) (.fvar (b₁ + outWire))) =
      circuitSigma c outWire := circuitSigmaAt_eq_circuitSigma c hout hb₁
  have hExL : GStarProof 1
      (closeExVars (varRange b₁ c.size) (.and (circuitDef c b₁) (.fvar (b₁ + outWire))) :: Γ)
      (circuitPi c outWire :: Δ) :=
    gStarMultiExL hLcAnd (varRange b₁ c.size)
      (fun v hv g hg => hΓ g hg v (mem_varRange_iff.mp hv).1)
      (fun v hv d hd => by
        have hR := mem_varRange_iff.mp hv
        rcases List.mem_cons.mp hd with rfl | hd'
        · cases hu : usesVarQ v (circuitPi c outWire) with
          | false => rfl
          | true => have hlt := usesVarQ_circuitPiAt_lt c hout hu; omega
        · exact hΔ d hd' v hR.1)
      (gStarCastR (congrArg (· :: Δ) hPiEq) hAllR)
  gStarCastL (congrArg (· :: Γ) hSigEq) hExL

/-- **Dual Tseitin Equivalence (Forward `Σ^q_1 → Π^q_1` in `G_1^*`):**
Derives `circuitSigma c outWire, Γ ⊢ circuitPi c outWire, Δ` in `G_1^*` with polynomial size via
`g0Star_circuit_det` on two disjoint fresh wire blocks `b₁` and `b₂ = b₁ + c.size`. -/
def g1Star_circuitSigma_to_circuitPi (c : QCircuit) (outWire : Nat) (Γ Δ : List QForm)
    (hout : outWire < c.size) (hqf : c.inputsQFree = true) :
    GStarProof 1 (circuitSigma c outWire :: Γ) (circuitPi c outWire :: Δ) :=
  let b₁ := Nat.max c.maxFVar (Nat.max (maxFVarList Γ) (maxFVarList Δ))
  g1StarCircuitSigmaToPiAt c outWire b₁ Γ Δ hout hqf (Nat.le_max_left _ _)
    (fun _ hg _ hu =>
      usesVarQ_of_ge_maxFVarList hg
        (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hu))
    (fun _ hd _ hu =>
      usesVarQ_of_ge_maxFVarList hd
        (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hu))

private def g1StarCircuitPiToSigmaAt (c : QCircuit) (outWire b : Nat) (Γ Δ : List QForm)
    (hout : outWire < c.size) (hqf : c.inputsQFree = true)
    (hb : c.maxFVar ≤ b)
    (hΓ : ∀ g ∈ Γ, ∀ u, b ≤ u → usesVarQ u g = false)
    (hΔ : ∀ d ∈ Δ, ∀ u, b ≤ u → usesVarQ u d = false) :
    GStarProof 1 (circuitPi c outWire :: Γ) (circuitSigma c outWire :: Δ) :=
  have hDefQF : IsQFree (circuitDef c b) = true := isQFree_circuitDef c b hqf
  have hDefLc : lcQ 0 (circuitDef c b) = true := (Bool.and_eq_true_iff.mp hDefQF).2
  have hLcImp : lcQ 0 (.imp (circuitDef c b) (.fvar (b + outWire))) = true := by
    simp only [lcQ, hDefLc, Bool.and_self]
  have hLcAnd : lcQ 0 (.and (circuitDef c b) (.fvar (b + outWire))) = true := by
    simp only [lcQ, hDefLc, Bool.and_self]
  have hTotSig : IsSigmaQ 1 (closeExVars (varRange b c.size) (circuitDef c b)) = true :=
    isSigmaQ_closeExVars (isSigmaQ_of_isQFree 1 hDefQF) _
  have hPiEq : closeVars (varRange b c.size) (.imp (circuitDef c b) (.fvar (b + outWire))) =
      circuitPi c outWire := circuitPiAt_eq_circuitPi c hout hb
  have hSigEq : closeExVars (varRange b c.size) (.and (circuitDef c b) (.fvar (b + outWire))) =
      circuitSigma c outWire := circuitSigmaAt_eq_circuitSigma c hout hb
  have hTot : GStarProof 1 (circuitPi c outWire :: Γ)
      (closeExVars (varRange b c.size) (circuitDef c b) :: circuitSigma c outWire :: Δ) :=
    g1Star_circuit_totality c b (circuitPi c outWire :: Γ) (circuitSigma c outWire :: Δ) hqf hb
      (fun g hg u hu _ => by
        rcases List.mem_cons.mp hg with rfl | hg'
        · cases huv : usesVarQ u (circuitPi c outWire) with
          | false => rfl
          | true => have hlt := usesVarQ_circuitPiAt_lt c hout huv; omega
        · exact hΓ g hg' u hu)
      (fun d hd u hu _ => by
        rcases List.mem_cons.mp hd with rfl | hd'
        · cases huv : usesVarQ u (circuitSigma c outWire) with
          | false => rfl
          | true => have hlt := usesVarQ_circuitSigmaAt_lt c hout huv; omega
        · exact hΔ d hd' u hu)
  have hCore : GStarProof 1 (.imp (circuitDef c b) (.fvar (b + outWire)) :: circuitDef c b :: Γ)
      (.and (circuitDef c b) (.fvar (b + outWire)) :: Δ) :=
    .impL (circuitDef c b) (.fvar (b + outWire))
      (.ax (circuitDef c b) List.mem_cons_self List.mem_cons_self)
      (.andR (circuitDef c b) (.fvar (b + outWire))
        (.ax (circuitDef c b) (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
        (.ax (.fvar (b + outWire)) List.mem_cons_self List.mem_cons_self))
  have hExR : GStarProof 1 (.imp (circuitDef c b) (.fvar (b + outWire)) :: circuitDef c b :: Γ)
      (circuitSigma c outWire :: Δ) :=
    gStarCastR (congrArg (· :: Δ) hSigEq) (gStarMultiExRSelf hLcAnd (varRange b c.size) hCore)
  have hAllL : GStarProof 1 (circuitDef c b :: circuitPi c outWire :: Γ) (circuitSigma c outWire :: Δ) :=
    .exchangeL (Γ₁ := []) (circuitPi c outWire) (circuitDef c b)
      (gStarCastL (congrArg (· :: circuitDef c b :: Γ) hPiEq)
        (gStarMultiAllLSelf hLcImp (varRange b c.size) hExR))
  have hExL : GStarProof 1 (closeExVars (varRange b c.size) (circuitDef c b) :: circuitPi c outWire :: Γ)
      (circuitSigma c outWire :: Δ) :=
    gStarMultiExL hDefLc (varRange b c.size)
      (fun v hv g hg => by
        have hR := mem_varRange_iff.mp hv
        rcases List.mem_cons.mp hg with rfl | hg'
        · cases huv : usesVarQ v (circuitPi c outWire) with
          | false => rfl
          | true => have hlt := usesVarQ_circuitPiAt_lt c hout huv; omega
        · exact hΓ g hg' v hR.1)
      (fun v hv d hd => by
        have hR := mem_varRange_iff.mp hv
        rcases List.mem_cons.mp hd with rfl | hd'
        · cases huv : usesVarQ v (circuitSigma c outWire) with
          | false => rfl
          | true => have hlt := usesVarQ_circuitSigmaAt_lt c hout huv; omega
        · exact hΔ d hd' v hR.1)
      hAllL
  .cut (closeExVars (varRange b c.size) (circuitDef c b)) hTotSig hTot hExL

/-- **Dual Tseitin Equivalence (Backward `Π^q_1 → Σ^q_1` in `G_1^*`):**
Derives `circuitPi c outWire, Γ ⊢ circuitSigma c outWire, Δ` in `G_1^*` with polynomial size via
`g1Star_circuit_totality` at a single fresh wire block `b`. -/
def g1Star_circuitPi_to_circuitSigma (c : QCircuit) (outWire : Nat) (Γ Δ : List QForm)
    (hout : outWire < c.size) (hqf : c.inputsQFree = true) :
    GStarProof 1 (circuitPi c outWire :: Γ) (circuitSigma c outWire :: Δ) :=
  let b := Nat.max c.maxFVar (Nat.max (maxFVarList Γ) (maxFVarList Δ))
  g1StarCircuitPiToSigmaAt c outWire b Γ Δ hout hqf (Nat.le_max_left _ _)
    (fun _ hg _ hu =>
      usesVarQ_of_ge_maxFVarList hg
        (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hu))
    (fun _ hd _ hu =>
      usesVarQ_of_ge_maxFVarList hd
        (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hu))

private theorem g1StarCircuitSigmaToPiAt_size (c : QCircuit) (outWire b₁ : Nat) (Γ Δ : List QForm)
    (hout : outWire < c.size) (hqf : c.inputsQFree = true)
    (hb₁ : c.maxFVar ≤ b₁)
    (hΓ : ∀ g ∈ Γ, ∀ u, b₁ ≤ u → usesVarQ u g = false)
    (hΔ : ∀ d ∈ Δ, ∀ u, b₁ ≤ u → usesVarQ u d = false) :
    gStarSize (g1StarCircuitSigmaToPiAt c outWire b₁ Γ Δ hout hqf hb₁ hΓ hΔ) ≤
      5200 * (c.size + Γ.length + Δ.length + 12) ^ 2 *
        (seqSize Γ Δ + (c.size + 1) * (120 * c.maxLeafSize + 75)) := by
  dsimp only [g1StarCircuitSigmaToPiAt]
  set N := c.size + Γ.length + Δ.length + 12
  set K := (c.size + 1) * (120 * c.maxLeafSize + 75)
  set M := seqSize Γ Δ + K
  have hN1 : 1 ≤ N := by simp only [N]; omega
  have hSq : N ^ 2 = N * N := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  have hDef1 := qSize_circuitDef_le c b₁
  have hDef2 := qSize_circuitDef_le c (b₁ + c.size)
  have hPi := qSize_circuitPiAt_le c outWire c.maxFVar
  have hC1 : c.size * (2 * c.maxLeafSize + 11) ≤ K := by
    have := Nat.mul_le_mul_left c.size (by omega : 2 * c.maxLeafSize + 11 ≤ 120 * c.maxLeafSize + 75)
    simp only [K, Nat.add_mul, Nat.one_mul]; omega
  have hC0 : c.size * (2 * c.maxLeafSize + 10) ≤ K :=
    Nat.le_trans (Nat.mul_le_mul_left c.size (by omega)) hC1
  have hK75 : 75 ≤ K := Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.succ_pos c.size))
  have hDet := g0Star_circuit_det_size c b₁ (b₁ + c.size) outWire (.fvar (b₁ + outWire) :: Γ)
    (.fvar (b₁ + c.size + outWire) :: Δ) hout hqf
  have hDetM : gStarSize (g0Star_circuit_det c b₁ (b₁ + c.size) outWire (.fvar (b₁ + outWire) :: Γ)
      (.fvar (b₁ + c.size + outWire) :: Δ) hout hqf) ≤ 5000 * (N * N) * M := by
    refine Nat.le_trans hDet ?_
    have hL : (c.size + (QForm.fvar (b₁ + outWire) :: Γ).length +
        (QForm.fvar (b₁ + c.size + outWire) :: Δ).length + 10) ^ 2 ≤ N * N := by
      rw [← hSq]; exact Nat.pow_le_pow_left (by simp only [N, List.length_cons]; omega) 2
    have hR : seqSize (.fvar (b₁ + outWire) :: Γ) (.fvar (b₁ + c.size + outWire) :: Δ) +
        (c.size + 1) * (120 * c.maxLeafSize + 70) ≤ M := by
      have hK' : (c.size + 1) * (120 * c.maxLeafSize + 70) + 2 ≤ K := by
        simp only [K, Nat.mul_add, Nat.add_mul, Nat.one_mul]; omega
      simp only [M, seqSize, qListSize, qSize]; omega
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 5000 hL) hR
  rw [gStarSize_castL]
  refine Nat.le_trans (gStarMultiExL_size _ (varRange b₁ c.size) _ _ _) ?_
  rw [gStarSize_castR, varRange_length]
  refine Nat.le_trans (Nat.add_le_add (gStarMultiAllR_size _ (varRange (b₁ + c.size) c.size) _ _ _) (Nat.le_refl _)) ?_
  rw [varRange_length]
  simp only [gStarSize, gStar_mono_rank, List.nil_append]
  rw [gStarSize_castL]
  simp only [gStarIffMP, gStarSize, List.cons_append, List.nil_append, qListSize, seqSize, qSize, qIff, wireEqF]
  have hSeqAll : qListSize Γ + qListSize Δ + qSize (circuitDef c b₁) + qSize (circuitDef c (b₁ + c.size)) +
      qSize (circuitPi c outWire) + c.size + 40 ≤ 6 * M := by
    simp only [M, seqSize, circuitPi] at hDef1 hDef2 hPi ⊢
    have hcs : c.size ≤ K :=
      Nat.le_trans (Nat.le_mul_of_pos_right c.size (by omega : 0 < 120 * c.maxLeafSize + 75))
        (by simp only [K, Nat.add_mul, Nat.one_mul]; omega)
    omega
  have hMEx := mul_lin_sq_le (N := N) (M := M) hN1 (by simp only [N]; omega : c.size ≤ N)
    (by omega : qSize (circuitDef c b₁) + 1 + 1 + qListSize Γ +
      (qSize (circuitPi c outWire) + qListSize Δ) + 1 + c.size ≤ 6 * M)
  have hMAll := mul_lin_sq_le (N := N) (M := M) hN1 (by simp only [N]; omega : c.size ≤ N)
    (by omega : qSize (circuitDef c b₁) + 1 + 1 + qListSize Γ +
      (qSize (circuitDef c (b₁ + c.size)) + 1 + 1 + qListSize Δ) + 1 + c.size ≤ 6 * M)
  have hConst : 120 * M ≤ 120 * (N * N) * M := mul_one_sq_le hN1
  have hComb := sum4_sq_le (N := N) (M := M) (a₁ := 5000) (a₂ := 120) (a₃ := 6) (a₄ := 6) (c := 5200) (by omega)
  simp only [qIff, wireEqF] at hDetM
  rw [hSq]
  omega

/-- Polynomial size bound for `g1Star_circuitSigma_to_circuitPi`. -/
theorem g1Star_circuitSigma_to_circuitPi_size (c : QCircuit) (outWire : Nat) (Γ Δ : List QForm)
    (hout : outWire < c.size) (hqf : c.inputsQFree = true) :
    gStarSize (g1Star_circuitSigma_to_circuitPi c outWire Γ Δ hout hqf) ≤
      5200 * (c.size + Γ.length + Δ.length + 12) ^ 2 *
        (seqSize Γ Δ + (c.size + 1) * (120 * c.maxLeafSize + 75)) := by
  dsimp only [g1Star_circuitSigma_to_circuitPi]
  exact g1StarCircuitSigmaToPiAt_size c outWire _ Γ Δ hout hqf _ _ _

private theorem g1StarCircuitPiToSigmaAt_size (c : QCircuit) (outWire b : Nat) (Γ Δ : List QForm)
    (hout : outWire < c.size) (hqf : c.inputsQFree = true)
    (hb : c.maxFVar ≤ b)
    (hΓ : ∀ g ∈ Γ, ∀ u, b ≤ u → usesVarQ u g = false)
    (hΔ : ∀ d ∈ Δ, ∀ u, b ≤ u → usesVarQ u d = false) :
    gStarSize (g1StarCircuitPiToSigmaAt c outWire b Γ Δ hout hqf hb hΓ hΔ) ≤
      100 * (c.size + Γ.length + Δ.length + 12) ^ 2 *
        (seqSize Γ Δ + (c.size + 1) * (2 * c.maxLeafSize + 20)) := by
  dsimp only [g1StarCircuitPiToSigmaAt]
  set N := c.size + Γ.length + Δ.length + 12
  set K := (c.size + 1) * (2 * c.maxLeafSize + 20)
  set M := seqSize Γ Δ + K
  have hN1 : 1 ≤ N := by simp only [N]; omega
  have hSq : N ^ 2 = N * N := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  have hDef := qSize_circuitDef_le c b
  have hSig := qSize_circuitSigmaAt_le c outWire c.maxFVar
  have hPi := qSize_circuitPiAt_le c outWire c.maxFVar
  have hK20 : 20 ≤ K := Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.succ_pos c.size))
  have hC1 : c.size * (2 * c.maxLeafSize + 11) ≤ K := by
    have := Nat.mul_le_mul_left c.size (by omega : 2 * c.maxLeafSize + 11 ≤ 2 * c.maxLeafSize + 20)
    simp only [K, Nat.add_mul, Nat.one_mul]; omega
  have hC0 : c.size * (2 * c.maxLeafSize + 10) ≤ K :=
    Nat.le_trans (Nat.mul_le_mul_left c.size (by omega)) hC1
  have hcs : c.size ≤ K := by
    have := Nat.mul_le_mul_left c.size (by omega : 1 ≤ 2 * c.maxLeafSize + 20)
    simp only [K, Nat.add_mul, Nat.one_mul, Nat.mul_one] at this ⊢; omega
  have hTotBound : (c.size + 1) * (4 * c.size + 15) *
      (seqSize (circuitPi c outWire :: Γ) (circuitSigma c outWire :: Δ) +
        (c.size + 1) * (2 * c.maxLeafSize + 12)) ≤ (4 * 4) * (N * N) * M := by
    have hL : (c.size + 1) * (4 * c.size + 15) ≤ 4 * (N * N) := by
      have hm := Nat.mul_le_mul (by simp only [N]; omega : c.size + 1 ≤ N)
        (by simp only [N]; omega : 4 * c.size + 15 ≤ 4 * N)
      have hc : N * (4 * N) = 4 * (N * N) := by rw [Nat.mul_left_comm]
      rw [← hc]; exact hm
    have hR : seqSize (circuitPi c outWire :: Γ) (circuitSigma c outWire :: Δ) +
        (c.size + 1) * (2 * c.maxLeafSize + 12) ≤ 4 * M := by
      have hK' : (c.size + 1) * (2 * c.maxLeafSize + 12) ≤ K := Nat.mul_le_mul_left _ (by omega)
      simp only [M, seqSize, qListSize, circuitPi, circuitSigma] at hSig hPi ⊢; omega
    exact mul_k1_k2_le hL hR
  have hS : qListSize Γ + qListSize Δ + qSize (circuitDef c b) + qSize (circuitPi c outWire) +
      qSize (circuitSigma c outWire) + c.size + 20 ≤ 6 * M := by
    simp only [M, seqSize, circuitPi, circuitSigma] at hDef hSig hPi ⊢; omega
  rw [show gStarSize (GStarProof.cut _ _ _ _) =
      seqSize (circuitPi c outWire :: Γ) (circuitSigma c outWire :: Δ) +
        (gStarSize _ + gStarSize _) from rfl]
  refine Nat.le_trans (Nat.add_le_add (Nat.le_refl _) (Nat.add_le_add
    (Nat.le_trans (g1Star_circuit_totality_size c b _ _ hqf hb _ _) hTotBound)
    (gStarMultiExL_size _ (varRange b c.size) _ _ _))) ?_
  rw [varRange_length]
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add
    (show gStarSize (GStarProof.exchangeL (Γ₁ := []) (circuitPi c outWire) (circuitDef c b) _) ≤
        seqSize (circuitDef c b :: circuitPi c outWire :: Γ) (circuitSigma c outWire :: Δ) +
          (gStarSize (gStarMultiExRSelf _ (varRange b c.size) _) +
            c.size * (seqSize (.imp (circuitDef c b) (.fvar (b + outWire)) :: circuitDef c b :: Γ)
              (circuitSigma c outWire :: Δ) + c.size)) from by
      dsimp only [gStarSize]
      rw [gStarSize_castL]
      refine Nat.add_le_add_left ?_ _
      refine Nat.le_trans (gStarMultiAllLSelf_size _ (varRange b c.size) _) ?_
      rw [gStarSize_castR, varRange_length])
    (Nat.le_refl _)) _) _) ?_
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add
    (Nat.add_le_add_left (Nat.add_le_add
      (gStarMultiExRSelf_size _ (varRange b c.size) _) (Nat.le_refl _)) _)
    (Nat.le_refl _)) _) _) ?_
  rw [varRange_length]
  simp only [gStarSize, seqSize, qListSize, qSize]
  have hM1 := mul_lin_sq_le (N := N) (M := M) hN1 (by simp only [N]; omega : c.size ≤ N)
    (by simp only [M, seqSize] at hDef ⊢; omega :
      qSize (circuitDef c b) + 1 + 1 + (qSize (circuitDef c b) + qListSize Γ) +
      (qSize (circuitDef c b) + 1 + 1 + qListSize Δ) + 1 + c.size ≤ 6 * M)
  have hM2 := mul_lin_sq_le (N := N) (M := M) hN1 (by simp only [N]; omega : c.size ≤ N)
    (by simp only [M, seqSize, circuitSigma] at hDef hSig ⊢; omega :
      qSize (circuitDef c b) + 1 + 1 + (qSize (circuitDef c b) + qListSize Γ) +
      (qSize (circuitSigma c outWire) + qListSize Δ) + 1 + c.size ≤ 6 * M)
  have hM3 := mul_lin_sq_le (N := N) (M := M) hN1 (by simp only [N]; omega : c.size ≤ N)
    (by simp only [M, seqSize, circuitPi, circuitSigma] at hDef hSig hPi ⊢; omega :
      qSize (circuitDef c b) + (qSize (circuitPi c outWire) + qListSize Γ) +
      (qSize (circuitSigma c outWire) + qListSize Δ) + 1 + c.size ≤ 6 * M)
  have hConst : 60 * M ≤ 60 * (N * N) * M := mul_one_sq_le hN1
  have hComb := sum5_sq_le (N := N) (M := M) (a₁ := 4 * 4) (a₂ := 60) (a₃ := 6) (a₄ := 6) (a₅ := 6) (c := 100)
    (by omega)
  rw [hSq]
  omega

/-- Polynomial size bound for `g1Star_circuitPi_to_circuitSigma`. -/
theorem g1Star_circuitPi_to_circuitSigma_size (c : QCircuit) (outWire : Nat) (Γ Δ : List QForm)
    (hout : outWire < c.size) (hqf : c.inputsQFree = true) :
    gStarSize (g1Star_circuitPi_to_circuitSigma c outWire Γ Δ hout hqf) ≤
      100 * (c.size + Γ.length + Δ.length + 12) ^ 2 *
        (seqSize Γ Δ + (c.size + 1) * (2 * c.maxLeafSize + 20)) := by
  dsimp only [g1Star_circuitPi_to_circuitSigma]
  exact g1StarCircuitPiToSigmaAt_size c outWire _ Γ Δ hout hqf _ _ _

end PNP.S12ToG1Star
