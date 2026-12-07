/-
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 or MIT license; see LICENSE for details.
-/
import PNP.FregeTreeAndDepthCore

/-!
# Spira (1971) Formula Balancing and Bonet–Buss (1994) Theorem 2.2 Inside Frege

This module mechanizes binary-tree centroid decomposition, Spira's logarithmic-depth formula
balancing transformation `spiraBalance`, additive-size `DAGFregeProof` combinators, single-use
context substitution, nested `iteForm` associativity (`tfIteCompose`), and Bonet–Buss (1994)
Theorem 2.2 constructing polynomial-size Frege proofs of `φ ↔ spiraBalance φ`.

## Main Results

1. **One-Hole Contexts & Centroid Balancing (`Section 1`):**
   - `Ctx`, `findCentroid_spec`, `exists_centroid_subtree`,
   - `spiraBalance`, `bEval_spiraBalance`,
   - `bDepth_spiraBalance_le` (`≤ 6 * Nat.log2 (φ.bSize + 2) + 4`),
   - `bSize_spiraBalance_le` (`≤ 6 * (φ.bSize + 1) ^ 4`).
2. **`DAGFrege` Algebra, Context Substitution, & Bonet–Buss Theorem 2.2 (`Section 2`):**
   - Additive-size `DAGFregeProof` combinators (`dagMP`, `dagIffTrans`, `dagCong*`, `dagCongIteBal`),
   - Single-use context substitution (`frege_ctx_case_split`, `frege_ctx_shannon`),
   - Nested `iteForm` associativity (`tfIteCompose`, `tfIteCompose_bounds`),
   - `frege_proves_spiraBalance_iff` & `frege_proves_spiraBalance_iff_size`
     (`≤ 10 ^ 10 * (φ.bSize + 1) ^ 4`).
-/

namespace PNP.SpiraFormulaBalancing

open PNP.FregeTreeAndDepth

/-! ## Section 1: One-Hole Contexts, Centroid Lemma, & Spira (1971) Formula Balancing -/

/-- One-hole context for a binary propositional formula `BForm`. -/
inductive Ctx where
  | hole
  | neg (C : Ctx)
  | andL (C : Ctx) (r : BForm)
  | andR (l : BForm) (C : Ctx)
  | orL (C : Ctx) (r : BForm)
  | orR (l : BForm) (C : Ctx)
  | impL (C : Ctx) (r : BForm)
  | impR (l : BForm) (C : Ctx)
  deriving DecidableEq, Repr

/-- Plug a formula `ψ` into the single hole of context `C`. -/
def Ctx.fill : Ctx → BForm → BForm
  | .hole, ψ => ψ
  | .neg C, ψ => .neg (C.fill ψ)
  | .andL C r, ψ => .and (C.fill ψ) r
  | .andR l C, ψ => .and l (C.fill ψ)
  | .orL C r, ψ => .or (C.fill ψ) r
  | .orR l C, ψ => .or l (C.fill ψ)
  | .impL C r, ψ => .imp (C.fill ψ) r
  | .impR l C, ψ => .imp l (C.fill ψ)

/-- Compose two one-hole contexts: `(C.comp D).fill ψ = C.fill (D.fill ψ)`. -/
def Ctx.comp : Ctx → Ctx → Ctx
  | .hole, D => D
  | .neg C, D => .neg (C.comp D)
  | .andL C r, D => .andL (C.comp D) r
  | .andR l C, D => .andR l (C.comp D)
  | .orL C r, D => .orL (C.comp D) r
  | .orR l C, D => .orR l (C.comp D)
  | .impL C r, D => .impL (C.comp D) r
  | .impR l C, D => .impR l (C.comp D)

/-- Composition law for `Ctx.fill`. -/
theorem Ctx.fill_comp : ∀ (C D : Ctx) (ψ : BForm), (C.comp D).fill ψ = C.fill (D.fill ψ)
  | .hole, _, _ => rfl
  | .neg C, D, ψ => congrArg BForm.neg (C.fill_comp D ψ)
  | .andL C r, D, ψ => congrArg (fun x => BForm.and x r) (C.fill_comp D ψ)
  | .andR l C, D, ψ => congrArg (BForm.and l) (C.fill_comp D ψ)
  | .orL C r, D, ψ => congrArg (fun x => BForm.or x r) (C.fill_comp D ψ)
  | .orR l C, D, ψ => congrArg (BForm.or l) (C.fill_comp D ψ)
  | .impL C r, D, ψ => congrArg (fun x => BForm.imp x r) (C.fill_comp D ψ)
  | .impR l C, D, ψ => congrArg (BForm.imp l) (C.fill_comp D ψ)

/-- Exact AST weight contributed by a context `C` outside its hole (`0` for `.hole`). -/
def Ctx.weight : Ctx → Nat
  | .hole => 0
  | .neg C => C.weight + 1
  | .andL C r | .orL C r | .impL C r => C.weight + r.bSize + 1
  | .andR l C | .orR l C | .impR l C => l.bSize + C.weight + 1

/-- Exact additive size identity: `(C.fill ψ).bSize = C.weight + ψ.bSize`. -/
theorem Ctx.bSize_fill : ∀ (C : Ctx) (ψ : BForm), (C.fill ψ).bSize = C.weight + ψ.bSize
  | .hole, ψ => (Nat.zero_add ψ.bSize).symm
  | .neg C, ψ => by
      dsimp only [Ctx.fill, Ctx.weight, BForm.bSize]
      rw [C.bSize_fill ψ]; omega
  | .andL C r, ψ | .orL C r, ψ | .impL C r, ψ => by
      dsimp only [Ctx.fill, Ctx.weight, BForm.bSize]
      rw [C.bSize_fill ψ]; omega
  | .andR l C, ψ | .orR l C, ψ | .impR l C, ψ => by
      dsimp only [Ctx.fill, Ctx.weight, BForm.bSize]
      rw [C.bSize_fill ψ]; omega

/-- Number of connective wrappers around the hole of `C`. -/
def Ctx.holeDepth : Ctx → Nat
  | .hole => 0
  | .neg C | .andL C _ | .andR _ C | .orL C _ | .orR _ C | .impL C _ | .impR _ C =>
      C.holeDepth + 1

/-- Every context has `holeDepth ≤ weight`. -/
theorem Ctx.holeDepth_le_weight : ∀ C : Ctx, C.holeDepth ≤ C.weight
  | .hole => Nat.le_refl 0
  | .neg C => by dsimp only [Ctx.holeDepth, Ctx.weight]; have := C.holeDepth_le_weight; omega
  | .andL C r | .orL C r | .impL C r => by
      dsimp only [Ctx.holeDepth, Ctx.weight]; have := C.holeDepth_le_weight; omega
  | .andR l C | .orR l C | .impR l C => by
      dsimp only [Ctx.holeDepth, Ctx.weight]; have := C.holeDepth_le_weight; omega

/-- Semantic congruence of `Ctx.fill`: if `ψ₁` and `ψ₂` agree under `ρ`, then `C.fill ψ₁` and
`C.fill ψ₂` agree under `ρ`. -/
theorem Ctx.bEval_fill_congr (ρ : Nat → Bool) {ψ₁ ψ₂ : BForm} (h : ψ₁.bEval ρ = ψ₂.bEval ρ) :
    ∀ C : Ctx, (C.fill ψ₁).bEval ρ = (C.fill ψ₂).bEval ρ
  | .hole => h
  | .neg C => by dsimp only [Ctx.fill, BForm.bEval]; rw [C.bEval_fill_congr ρ h]
  | .andL C r => by dsimp only [Ctx.fill, BForm.bEval]; rw [C.bEval_fill_congr ρ h]
  | .andR l C => by dsimp only [Ctx.fill, BForm.bEval]; rw [C.bEval_fill_congr ρ h]
  | .orL C r => by dsimp only [Ctx.fill, BForm.bEval]; rw [C.bEval_fill_congr ρ h]
  | .orR l C => by dsimp only [Ctx.fill, BForm.bEval]; rw [C.bEval_fill_congr ρ h]
  | .impL C r => by dsimp only [Ctx.fill, BForm.bEval]; rw [C.bEval_fill_congr ρ h]
  | .impR l C => by dsimp only [Ctx.fill, BForm.bEval]; rw [C.bEval_fill_congr ρ h]

/-- Shannon expansion of a one-hole context: `(C.fill ψ).bEval ρ` equals `(iteForm ψ (C.fill ⊤) (C.fill ⊥)).bEval ρ`. -/
theorem Ctx.bEval_fill_ite (ρ : Nat → Bool) (C : Ctx) (ψ : BForm) :
    (C.fill ψ).bEval ρ = (iteForm ψ (C.fill .top) (C.fill .bot)).bEval ρ := by
  rw [bEval_iteForm]
  cases hψ : ψ.bEval ρ
  · exact C.bEval_fill_congr ρ hψ
  · exact C.bEval_fill_congr ρ hψ

/-- Helper: descend along the heaviest child while `cur.bSize > thresh`. -/
private def walkCentroid (thresh : Nat) (C : Ctx) : BForm → Ctx × BForm
  | .var n => (C, .var n)
  | .bot => (C, .bot)
  | .top => (C, .top)
  | .neg a =>
      if a.bSize ≤ thresh then (C.comp (.neg .hole), a)
      else walkCentroid thresh (C.comp (.neg .hole)) a
  | .and a b =>
      if b.bSize ≤ a.bSize then
        if a.bSize ≤ thresh then (C.comp (.andL .hole b), a)
        else walkCentroid thresh (C.comp (.andL .hole b)) a
      else
        if b.bSize ≤ thresh then (C.comp (.andR a .hole), b)
        else walkCentroid thresh (C.comp (.andR a .hole)) b
  | .or a b =>
      if b.bSize ≤ a.bSize then
        if a.bSize ≤ thresh then (C.comp (.orL .hole b), a)
        else walkCentroid thresh (C.comp (.orL .hole b)) a
      else
        if b.bSize ≤ thresh then (C.comp (.orR a .hole), b)
        else walkCentroid thresh (C.comp (.orR a .hole)) b
  | .imp a b =>
      if b.bSize ≤ a.bSize then
        if a.bSize ≤ thresh then (C.comp (.impL .hole b), a)
        else walkCentroid thresh (C.comp (.impL .hole b)) a
      else
        if b.bSize ≤ thresh then (C.comp (.impR a .hole), b)
        else walkCentroid thresh (C.comp (.impR a .hole)) b

/-- Specification of `walkCentroid`: when `thresh < cur.bSize`, `walkCentroid thresh C cur` returns
`(C', ψ)` with `C'.fill ψ = C.fill cur`, `ψ.bSize ≤ thresh`, and `thresh ≤ 2 * ψ.bSize`. -/
private theorem walkCentroid_spec (thresh : Nat) (C : Ctx) (cur : BForm)
    (h1 : 1 ≤ thresh) (hgt : thresh < cur.bSize) :
    let res := walkCentroid thresh C cur
    res.1.fill res.2 = C.fill cur ∧
    res.2.bSize ≤ thresh ∧
    thresh ≤ 2 * res.2.bSize := by
  induction cur generalizing C with
  | var n | bot | top =>
      dsimp only [BForm.bSize] at hgt; omega
  | neg a ih =>
      dsimp only [walkCentroid]
      by_cases hle : a.bSize ≤ thresh
      · simp only [hle, ↓reduceIte, Ctx.fill_comp, Ctx.fill]
        dsimp only [BForm.bSize] at hgt
        exact ⟨trivial, trivial, by omega⟩
      · simp only [hle, ↓reduceIte]
        have h := ih (C.comp (.neg .hole)) (by omega)
        simpa only [Ctx.fill_comp, Ctx.fill] using h
  | and a b iha ihb =>
      dsimp only [walkCentroid]
      by_cases hba : b.bSize ≤ a.bSize
      · simp only [hba, ↓reduceIte]
        by_cases hle : a.bSize ≤ thresh
        · simp only [hle, ↓reduceIte, Ctx.fill_comp, Ctx.fill]
          dsimp only [BForm.bSize] at hgt
          exact ⟨trivial, trivial, by omega⟩
        · simp only [hle, ↓reduceIte]
          have h := iha (C.comp (.andL .hole b)) (by omega)
          simpa only [Ctx.fill_comp, Ctx.fill] using h
      · simp only [hba, ↓reduceIte]
        by_cases hle : b.bSize ≤ thresh
        · simp only [hle, ↓reduceIte, Ctx.fill_comp, Ctx.fill]
          dsimp only [BForm.bSize] at hgt
          exact ⟨trivial, trivial, by omega⟩
        · simp only [hle, ↓reduceIte]
          have h := ihb (C.comp (.andR a .hole)) (by omega)
          simpa only [Ctx.fill_comp, Ctx.fill] using h
  | or a b iha ihb =>
      dsimp only [walkCentroid]
      by_cases hba : b.bSize ≤ a.bSize
      · simp only [hba, ↓reduceIte]
        by_cases hle : a.bSize ≤ thresh
        · simp only [hle, ↓reduceIte, Ctx.fill_comp, Ctx.fill]
          dsimp only [BForm.bSize] at hgt
          exact ⟨trivial, trivial, by omega⟩
        · simp only [hle, ↓reduceIte]
          have h := iha (C.comp (.orL .hole b)) (by omega)
          simpa only [Ctx.fill_comp, Ctx.fill] using h
      · simp only [hba, ↓reduceIte]
        by_cases hle : b.bSize ≤ thresh
        · simp only [hle, ↓reduceIte, Ctx.fill_comp, Ctx.fill]
          dsimp only [BForm.bSize] at hgt
          exact ⟨trivial, trivial, by omega⟩
        · simp only [hle, ↓reduceIte]
          have h := ihb (C.comp (.orR a .hole)) (by omega)
          simpa only [Ctx.fill_comp, Ctx.fill] using h
  | imp a b iha ihb =>
      dsimp only [walkCentroid]
      by_cases hba : b.bSize ≤ a.bSize
      · simp only [hba, ↓reduceIte]
        by_cases hle : a.bSize ≤ thresh
        · simp only [hle, ↓reduceIte, Ctx.fill_comp, Ctx.fill]
          dsimp only [BForm.bSize] at hgt
          exact ⟨trivial, trivial, by omega⟩
        · simp only [hle, ↓reduceIte]
          have h := iha (C.comp (.impL .hole b)) (by omega)
          simpa only [Ctx.fill_comp, Ctx.fill] using h
      · simp only [hba, ↓reduceIte]
        by_cases hle : b.bSize ≤ thresh
        · simp only [hle, ↓reduceIte, Ctx.fill_comp, Ctx.fill]
          dsimp only [BForm.bSize] at hgt
          exact ⟨trivial, trivial, by omega⟩
        · simp only [hle, ↓reduceIte]
          have h := ihb (C.comp (.impR a .hole)) (by omega)
          simpa only [Ctx.fill_comp, Ctx.fill] using h

/-- Computable binary-tree centroid decomposition for any formula `φ`. -/
def findCentroid (φ : BForm) : Ctx × BForm :=
  walkCentroid ((2 * φ.bSize + 1) / 3) .hole φ

/-- **Binary-Tree Centroid Lemma (`findCentroid_spec`):**
For every formula `φ` with `5 ≤ φ.bSize`, `(C, ψ) := findCentroid φ` satisfies:
1. `C.fill ψ = φ`;
2. `φ.bSize / 3 ≤ ψ.bSize ∧ ψ.bSize ≤ (2 * φ.bSize + 1) / 3` and `φ.bSize ≤ 3 * ψ.bSize`;
3. Strict termination `ψ.bSize < φ.bSize`, `(C.fill .top).bSize < φ.bSize`, and
   `(C.fill .bot).bSize < φ.bSize`;
4. Exact `(2/3)` potential contraction: `3 * (ψ.bSize - 3) ≤ 2 * (φ.bSize - 3)` and
   `3 * ((C.fill c).bSize - 3) ≤ 2 * (φ.bSize - 3)` for `c ∈ {.top, .bot}`. -/
theorem findCentroid_spec (φ : BForm) (h5 : 5 ≤ φ.bSize) :
    let res := findCentroid φ
    res.1.fill res.2 = φ ∧
    φ.bSize / 3 ≤ res.2.bSize ∧
    φ.bSize ≤ 3 * res.2.bSize ∧
    res.2.bSize ≤ (2 * φ.bSize + 1) / 3 ∧
    res.2.bSize < φ.bSize ∧
    (res.1.fill .top).bSize < φ.bSize ∧
    (res.1.fill .bot).bSize < φ.bSize ∧
    3 * (res.2.bSize - 3) ≤ 2 * (φ.bSize - 3) ∧
    3 * ((res.1.fill .top).bSize - 3) ≤ 2 * (φ.bSize - 3) ∧
    3 * ((res.1.fill .bot).bSize - 3) ≤ 2 * (φ.bSize - 3) := by
  dsimp only [findCentroid]
  have hlt : (2 * φ.bSize + 1) / 3 < φ.bSize := by omega
  obtain ⟨hfill, hle, hge⟩ := walkCentroid_spec ((2 * φ.bSize + 1) / 3) .hole φ (by omega) hlt
  dsimp only [Ctx.fill] at hfill
  have hsz := congrArg BForm.bSize hfill
  rw [Ctx.bSize_fill] at hsz
  have htop : ((walkCentroid ((2 * φ.bSize + 1) / 3) .hole φ).1.fill .top).bSize =
      (walkCentroid ((2 * φ.bSize + 1) / 3) .hole φ).1.weight + 1 := by
    rw [Ctx.bSize_fill]; rfl
  have hbot : ((walkCentroid ((2 * φ.bSize + 1) / 3) .hole φ).1.fill .bot).bSize =
      (walkCentroid ((2 * φ.bSize + 1) / 3) .hole φ).1.weight + 1 := by
    rw [Ctx.bSize_fill]; rfl
  refine ⟨hfill, by omega, by omega, hle, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- **Existential Binary-Tree Centroid Lemma (`exists_centroid_subtree`):**
Every binary propositional formula `φ` with `5 ≤ φ.bSize` decomposes as `C.fill ψ = φ` where
`φ.bSize / 3 ≤ ψ.bSize ≤ (2 * φ.bSize + 1) / 3` and both `ψ` and `C.fill c` (`c ∈ {⊤, ⊥}`)
strictly shrink `φ.bSize - 3` by a factor `≤ 2/3`. -/
theorem exists_centroid_subtree (φ : BForm) (h5 : 5 ≤ φ.bSize) :
    ∃ (C : Ctx) (ψ : BForm),
      C.fill ψ = φ ∧
      φ.bSize / 3 ≤ ψ.bSize ∧
      ψ.bSize ≤ (2 * φ.bSize + 1) / 3 ∧
      3 * (ψ.bSize - 3) ≤ 2 * (φ.bSize - 3) ∧
      3 * ((C.fill .top).bSize - 3) ≤ 2 * (φ.bSize - 3) ∧
      3 * ((C.fill .bot).bSize - 3) ≤ 2 * (φ.bSize - 3) := by
  have h := findCentroid_spec φ h5
  exact ⟨(findCentroid φ).1, (findCentroid φ).2, h.1, h.2.1, h.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

/-- **Spira (1971) Formula Balancing (`spiraBalance`):**
Recursively decomposes `φ` at its centroid `(C, ψ) := findCentroid φ` whenever `5 ≤ φ.bSize`,
returning `iteForm (spiraBalance ψ) (spiraBalance (C.fill ⊤)) (spiraBalance (C.fill ⊥))`. -/
def spiraBalance (φ : BForm) : BForm :=
  if h5 : 5 ≤ φ.bSize then
    let res := findCentroid φ
    have : res.2.bSize < φ.bSize := (findCentroid_spec φ h5).2.2.2.2.1
    have : (res.1.fill .top).bSize < φ.bSize := (findCentroid_spec φ h5).2.2.2.2.2.1
    have : (res.1.fill .bot).bSize < φ.bSize := (findCentroid_spec φ h5).2.2.2.2.2.2.1
    iteForm (spiraBalance res.2) (spiraBalance (res.1.fill .top)) (spiraBalance (res.1.fill .bot))
  else
    φ
termination_by φ.bSize

/-- Unfolding equation for `spiraBalance` when `φ.bSize < 5`. -/
theorem spiraBalance_of_lt_five {φ : BForm} (h : φ.bSize < 5) : spiraBalance φ = φ := by
  rw [spiraBalance]
  have hnot : ¬(5 ≤ φ.bSize) := by omega
  simp only [hnot, ↓reduceDIte]

/-- Unfolding equation for `spiraBalance` when `5 ≤ φ.bSize`. -/
theorem spiraBalance_of_ge_five {φ : BForm} (h5 : 5 ≤ φ.bSize) :
    spiraBalance φ =
      iteForm (spiraBalance (findCentroid φ).2)
        (spiraBalance ((findCentroid φ).1.fill .top))
        (spiraBalance ((findCentroid φ).1.fill .bot)) := by
  conv => lhs; rw [spiraBalance]
  simp only [h5, ↓reduceDIte]

/-- **Exact Semantic Equivalence of `spiraBalance`:**
For every formula `φ` and truth assignment `ρ`, `(spiraBalance φ).bEval ρ = φ.bEval ρ`. -/
theorem bEval_spiraBalance (ρ : Nat → Bool) (φ : BForm) :
    (spiraBalance φ).bEval ρ = φ.bEval ρ := by
  induction hn : φ.bSize using Nat.strongRecOn generalizing φ with
  | ind n ih =>
      by_cases h5 : 5 ≤ φ.bSize
      · rw [spiraBalance_of_ge_five h5, bEval_iteForm]
        have hs := findCentroid_spec φ h5
        have hψ := ih (findCentroid φ).2.bSize (by omega) (findCentroid φ).2 rfl
        have hT := ih ((findCentroid φ).1.fill .top).bSize (by omega)
          ((findCentroid φ).1.fill .top) rfl
        have hF := ih ((findCentroid φ).1.fill .bot).bSize (by omega)
          ((findCentroid φ).1.fill .bot) rfl
        rw [hψ, hT, hF, ← bEval_iteForm, ← Ctx.bEval_fill_ite, hs.1]
      · rw [spiraBalance_of_lt_five (by omega)]

/-- Exact `(3/2)` capacity sequence for Spira's recursion depth. -/
private def spiraCap : Nat → Nat
  | 0 => 0
  | m + 1 => (3 * spiraCap m + 2) / 2

/-- Depth bound parameterized by `spiraCap`: if `φ.bSize - 3 ≤ spiraCap m`, then
`(spiraBalance φ).bDepth ≤ 3 * m + 2`. -/
private theorem bDepth_spiraBalance_of_cap : ∀ (m : Nat) (φ : BForm),
    φ.bSize - 3 ≤ spiraCap m → (spiraBalance φ).bDepth ≤ 3 * m + 2
  | 0, φ, h => by
      dsimp only [spiraCap] at h
      rw [spiraBalance_of_lt_five (by omega)]
      have hlt := φ.bDepth_lt_bSize
      omega
  | m + 1, φ, h => by
      by_cases h5 : 5 ≤ φ.bSize
      · rw [spiraBalance_of_ge_five h5]
        have hs := findCentroid_spec φ h5
        dsimp only [spiraCap] at h
        have hψ := bDepth_spiraBalance_of_cap m (findCentroid φ).2 (by omega)
        have hT := bDepth_spiraBalance_of_cap m ((findCentroid φ).1.fill .top) (by omega)
        have hF := bDepth_spiraBalance_of_cap m ((findCentroid φ).1.fill .bot) (by omega)
        have hite := bDepth_iteForm_le (spiraBalance (findCentroid φ).2)
          (spiraBalance ((findCentroid φ).1.fill .top))
          (spiraBalance ((findCentroid φ).1.fill .bot))
        omega
      · rw [spiraBalance_of_lt_five (by omega)]
        have hlt := φ.bDepth_lt_bSize
        omega

/-- Helper: `spiraCap` at least doubles every two steps. -/
private theorem spiraCap_add_two_ge (m : Nat) :
    2 * spiraCap m ≤ spiraCap (m + 2) := by
  dsimp only [spiraCap]
  omega

/-- Helper: `2 ^ (L + 1) ≤ spiraCap (2 * L)` for all `L ≥ 3`. -/
private theorem two_pow_le_spiraCap_double : ∀ L : Nat, 3 ≤ L → 2 ^ (L + 1) ≤ spiraCap (2 * L)
  | 0, h | 1, h | 2, h => by omega
  | 3, _ => by decide
  | L + 4, _ => by
      have ih := two_pow_le_spiraCap_double (L + 3) (by omega)
      have hstep := spiraCap_add_two_ge (2 * (L + 3))
      have heq : 2 * (L + 4) = 2 * (L + 3) + 2 := by omega
      have hpow : 2 ^ (L + 4 + 1) = 2 * 2 ^ (L + 3 + 1) := by
        rw [show L + 4 + 1 = (L + 3 + 1) + 1 from rfl, Nat.pow_succ, Nat.mul_comm]
      rw [heq, hpow]
      omega

/-- **Spira (1971) Logarithmic Depth Theorem (`bDepth_spiraBalance_le`):**
For every formula `φ`, `(spiraBalance φ).bDepth ≤ 6 * Nat.log2 (φ.bSize + 2) + 4`. -/
theorem bDepth_spiraBalance_le (φ : BForm) :
    (spiraBalance φ).bDepth ≤ 6 * Nat.log2 (φ.bSize + 2) + 4 := by
  let L := Nat.log2 (φ.bSize + 2)
  have hlt_pow : φ.bSize + 2 < 2 ^ (L + 1) := Nat.lt_log2_self
  have hcap : φ.bSize - 3 ≤ spiraCap (2 * L) := by
    by_cases hL3 : 3 ≤ L
    · have h1 := two_pow_le_spiraCap_double L hL3; omega
    · have hL_lt : L ≤ 2 := by omega
      have hpow : 2 ^ (L + 1) ≤ 8 := by
        calc 2 ^ (L + 1) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
          _ = 8 := rfl
      have hL1 : 1 ≤ L := by
        have hpos : φ.bSize + 2 ≠ 0 := by omega
        exact (Nat.le_log2 hpos).mpr (by have := φ.bSize_pos; omega)
      have hcap2 : 2 ≤ spiraCap (2 * L) := by
        have hcases : L = 1 ∨ L = 2 := by omega
        rcases hcases with h1 | h2
        · rw [h1]; decide
        · rw [h2]; decide
      omega
  have hd := bDepth_spiraBalance_of_cap (2 * L) φ hcap
  omega

/-- **Spira (1971) Quartic Formula-Size Bound (`bSize_spiraBalance_le`):**
For every formula `φ`, `(spiraBalance φ).bSize ≤ 6 * (φ.bSize + 1) ^ 4`. -/
theorem bSize_spiraBalance_le (φ : BForm) :
    (spiraBalance φ).bSize ≤ 6 * (φ.bSize + 1) ^ 4 := by
  have haux : ∀ (n : Nat) (ψ : BForm), ψ.bSize = n →
      (spiraBalance ψ).bSize + 2 ≤ 6 * (max 1 (ψ.bSize - 3)) ^ 4 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        intro ψ hψn
        by_cases h5 : 5 ≤ ψ.bSize
        · rw [spiraBalance_of_ge_five h5, bSize_iteForm]
          have hs := findCentroid_spec ψ h5
          let K := ψ.bSize - 3
          have hK2 : 2 ≤ K := by omega
          have hmaxK : max 1 K = K := Nat.max_eq_right (by omega)
          rw [hmaxK]
          have child_bound : ∀ u : BForm, u.bSize < ψ.bSize → 3 * (u.bSize - 3) ≤ 2 * K →
              81 * ((spiraBalance u).bSize + 2) ≤ 96 * K ^ 4 := by
            intro u hu hcu
            have hiu := ih u.bSize (by omega) u rfl
            have h3m : 3 * max 1 (u.bSize - 3) ≤ 2 * K := by omega
            have hpow : (3 * max 1 (u.bSize - 3)) ^ 4 ≤ (2 * K) ^ 4 :=
              Nat.pow_le_pow_left h3m 4
            rw [Nat.mul_pow, Nat.mul_pow] at hpow
            have hmul := Nat.mul_le_mul_left 81 hiu
            have h81 : 81 * (6 * (max 1 (u.bSize - 3)) ^ 4) =
                6 * (3 ^ 4 * (max 1 (u.bSize - 3)) ^ 4) := by
              have : (81 : Nat) = 3 ^ 4 := rfl
              rw [this, Nat.mul_left_comm]
            have h96 : 6 * (2 ^ 4 * K ^ 4) = 96 * K ^ 4 := by
              have : (2 ^ 4 : Nat) = 16 := rfl
              rw [this, ← Nat.mul_assoc]
            have hle6 := Nat.mul_le_mul_left 6 hpow
            omega
          have h1 := child_bound (findCentroid ψ).2 hs.2.2.2.2.1 hs.2.2.2.2.2.2.2.1
          have h2 := child_bound ((findCentroid ψ).1.fill .top) hs.2.2.2.2.2.1
            hs.2.2.2.2.2.2.2.2.1
          have h3 := child_bound ((findCentroid ψ).1.fill .bot) hs.2.2.2.2.2.2.1
            hs.2.2.2.2.2.2.2.2.2
          omega
        · rw [spiraBalance_of_lt_five (by omega)]
          have hmax1 : max 1 (ψ.bSize - 3) = 1 := by omega
          rw [hmax1]
          omega
  have h := haux φ.bSize φ rfl
  have hle : max 1 (φ.bSize - 3) ≤ φ.bSize + 1 := by omega
  have hpow := Nat.pow_le_pow_left hle 4
  omega

/-! ## Section 2: `DAGFrege` Algebra, Context Substitution, & Bonet–Buss Theorem 2.2 -/

/-- Lift a `TreeFregeProof φ` directly to a `DAGFregeProof φ`. -/
def dagOfTree {φ : BForm} (π : TreeFregeProof φ) : DAGFregeProof φ :=
  treeToDAGFrege π

/-- Size identity for `dagOfTree`. -/
theorem dagOfTree_size {φ : BForm} (π : TreeFregeProof φ) :
    (dagOfTree π).dagSize = π.treeSize :=
  treeToDAGFrege_size π

/-- Depth identity for `dagOfTree`. -/
theorem dagOfTree_depth {φ : BForm} (π : TreeFregeProof φ) :
    (dagOfTree π).dagMaxDepth = π.treeMaxDepth :=
  treeToDAGFrege_maxDepth π

/-- Modus Ponens on `DAGFregeProof`s with exact additive size and max depth. -/
def dagMP {φ ψ : BForm} (p1 : DAGFregeProof (.imp φ ψ)) (p2 : DAGFregeProof φ) :
    DAGFregeProof ψ :=
  let B0 := DAGBuilder.empty
  let r1 := B0.appendProof p1
  let r2 := r1.1.appendProof p2
  have h1 : (r2.1.steps.map DAGStep.formula)[r1.2]? = some (.imp φ ψ) := by
    have ha := B0.appendProof_getElem? p1
    dsimp only [r2, DAGBuilder.appendProof]
    rw [List.map_append]
    exact getElem?_append_preserve _ _ ha
  have h2 : (r2.1.steps.map DAGStep.formula)[r2.2]? = some φ := r1.1.appendProof_getElem? p2
  let r3 := r2.1.pushMP r1.2 r2.2 φ ψ h1 h2
  have hne : r3.1.steps ≠ [] := by dsimp only [r3, DAGBuilder.pushMP]; simp
  have hlast : (r3.1.steps.getLast hne).formula = ψ := by
    dsimp only [r3, DAGBuilder.pushMP] at hne ⊢
    rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
  r3.1.toProof hne hlast

/-- Exact additive size law for `dagMP`: `dagSize (dagMP p1 p2) = p1.dagSize + p2.dagSize + ψ.bSize`. -/
theorem dagMP_size {φ ψ : BForm} (p1 : DAGFregeProof (.imp φ ψ)) (p2 : DAGFregeProof φ) :
    (dagMP p1 p2).dagSize = p1.dagSize + p2.dagSize + ψ.bSize := by
  have h1 := DAGBuilder.appendProof_size DAGBuilder.empty p1
  have h2 := DAGBuilder.appendProof_size (DAGBuilder.empty.appendProof p1).1 p2
  have h0 : DAGBuilder.empty.size = 0 := rfl
  have hpush : (dagMP p1 p2).dagSize =
      ((DAGBuilder.empty.appendProof p1).1.appendProof p2).1.size + ψ.bSize := by
    dsimp only [dagMP, DAGBuilder.toProof, DAGBuilder.pushMP, DAGBuilder.size,
      DAGFregeProof.dagSize, DAGFregeProof.lines]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, DAGStep.formula]
    omega
  rw [hpush, h2, h1, h0]; omega

/-- Exact depth law for `dagMP`: `dagMaxDepth (dagMP p1 p2) = max (max p1.dagMaxDepth p2.dagMaxDepth) ψ.bDepth`. -/
theorem dagMP_depth {φ ψ : BForm} (p1 : DAGFregeProof (.imp φ ψ)) (p2 : DAGFregeProof φ) :
    (dagMP p1 p2).dagMaxDepth = max (max p1.dagMaxDepth p2.dagMaxDepth) ψ.bDepth := by
  have h1 := DAGBuilder.appendProof_maxDepth DAGBuilder.empty p1
  have h2 := DAGBuilder.appendProof_maxDepth (DAGBuilder.empty.appendProof p1).1 p2
  have h0 : DAGBuilder.empty.maxDepth = 0 := rfl
  have hpush : (dagMP p1 p2).dagMaxDepth =
      max ((DAGBuilder.empty.appendProof p1).1.appendProof p2).1.maxDepth ψ.bDepth := by
    dsimp only [dagMP, DAGBuilder.toProof, DAGBuilder.pushMP, DAGBuilder.maxDepth,
      DAGFregeProof.dagMaxDepth, DAGFregeProof.lines]
    simp only [List.map_append, List.foldl_append, List.map_cons, List.map_nil, List.foldl_cons,
      List.foldl_nil, DAGStep.formula]
  rw [hpush, h2, h1, h0, Nat.zero_max]

attribute [irreducible] dagOfTree dagMP

/-- Helper: apply a 1-premise `TreeFregeProof (.imp a b)` to a `DAGFregeProof a`. -/
def dagApply1 {a b : BForm} (πf : TreeFregeProof (.imp a b)) (πa : DAGFregeProof a) :
    DAGFregeProof b :=
  dagMP (dagOfTree πf) πa

/-- Size identity for `dagApply1`. -/
theorem dagApply1_size {a b : BForm} (πf : TreeFregeProof (.imp a b)) (πa : DAGFregeProof a) :
    (dagApply1 πf πa).dagSize = πf.treeSize + πa.dagSize + b.bSize := by
  dsimp only [dagApply1]; rw [dagMP_size, dagOfTree_size]

/-- Depth identity for `dagApply1`. -/
theorem dagApply1_depth {a b : BForm} (πf : TreeFregeProof (.imp a b)) (πa : DAGFregeProof a) :
    (dagApply1 πf πa).dagMaxDepth = max (max πf.treeMaxDepth πa.dagMaxDepth) b.bDepth := by
  dsimp only [dagApply1]; rw [dagMP_depth, dagOfTree_depth]

/-- Helper: apply a 2-premise `TreeFregeProof (.imp a (.imp b c))` to two `DAGFregeProof`s
with coefficient `1` on both subproofs! -/
def dagApply2 {a b c : BForm} (πf : TreeFregeProof (.imp a (.imp b c)))
    (πa : DAGFregeProof a) (πb : DAGFregeProof b) : DAGFregeProof c :=
  dagMP (dagMP (dagOfTree πf) πa) πb

/-- Size identity for `dagApply2`. -/
theorem dagApply2_size {a b c : BForm} (πf : TreeFregeProof (.imp a (.imp b c)))
    (πa : DAGFregeProof a) (πb : DAGFregeProof b) :
    (dagApply2 πf πa πb).dagSize = πf.treeSize + πa.dagSize + πb.dagSize + b.bSize + 2 * c.bSize + 1 := by
  dsimp only [dagApply2]; rw [dagMP_size, dagMP_size, dagOfTree_size]
  dsimp only [BForm.bSize]; omega

/-- Depth bound for `dagApply2`. -/
theorem dagApply2_depth {a b c : BForm} (πf : TreeFregeProof (.imp a (.imp b c)))
    (πa : DAGFregeProof a) (πb : DAGFregeProof b) :
    (dagApply2 πf πa πb).dagMaxDepth ≤
      max (max πf.treeMaxDepth (max πa.dagMaxDepth πb.dagMaxDepth)) (max b.bDepth c.bDepth + 1) := by
  dsimp only [dagApply2]; rw [dagMP_depth, dagMP_depth, dagOfTree_depth]
  dsimp only [BForm.bDepth]; omega

attribute [irreducible] dagApply1 dagApply2

private theorem ax_d (a : FregeAxiom) {M : Nat} (h : a.formula.bDepth ≤ M) :
    (TreeFregeProof.ax a).treeMaxDepth ≤ M := h

private theorem tfSyl_d {a b c : BForm} {p : TreeFregeProof (.imp a b)} {q : TreeFregeProof (.imp b c)}
    {M : Nat} (hp : p.treeMaxDepth ≤ M) (hq : q.treeMaxDepth ≤ M)
    (hb : max a.bDepth (max b.bDepth c.bDepth) + 3 ≤ M) : (tfSyl p q).treeMaxDepth ≤ M :=
  Nat.le_trans (tfSyl_depth p q) (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hp, hq⟩, hb⟩)

private theorem tfMP_d {g a b : BForm} {p : TreeFregeProof (.imp g (.imp a b))}
    {q : TreeFregeProof (.imp g a)} {M : Nat} (hp : p.treeMaxDepth ≤ M) (hq : q.treeMaxDepth ≤ M)
    (hb : max g.bDepth (max a.bDepth b.bDepth) + 3 ≤ M) : (tfMP_under p q).treeMaxDepth ≤ M :=
  Nat.le_trans (tfMP_under_depth p q) (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hp, hq⟩, hb⟩)

private theorem tfCurry_d {a b c : BForm} {p : TreeFregeProof (.imp (.and a b) c)} {M : Nat}
    (hp : p.treeMaxDepth ≤ M) (hb : max a.bDepth (max b.bDepth c.bDepth) + 7 ≤ M) :
    (tfCurry p).treeMaxDepth ≤ M :=
  Nat.le_trans (tfCurry_depth p) (Nat.max_le.mpr ⟨hp, hb⟩)

private theorem tfUncurry_d {a b c : BForm} {p : TreeFregeProof (.imp a (.imp b c))} {M : Nat}
    (hp : p.treeMaxDepth ≤ M) (hb : max a.bDepth (max b.bDepth c.bDepth) + 4 ≤ M) :
    (tfUncurry p).treeMaxDepth ≤ M :=
  Nat.le_trans (tfUncurry_depth p) (Nat.max_le.mpr ⟨hp, hb⟩)

private theorem tfFlip_d {a b c : BForm} {p : TreeFregeProof (.imp a (.imp b c))} {M : Nat}
    (hp : p.treeMaxDepth ≤ M) (hb : max a.bDepth (max b.bDepth c.bDepth) + 7 ≤ M) :
    (tfFlip p).treeMaxDepth ≤ M :=
  Nat.le_trans (tfFlip_depth p) (Nat.max_le.mpr ⟨hp, hb⟩)

private theorem tfWeaken_d {a b : BForm} {p : TreeFregeProof b} {M : Nat}
    (hp : p.treeMaxDepth ≤ M) (hb : max a.bDepth b.bDepth + 2 ≤ M) :
    (tfWeaken a p).treeMaxDepth ≤ M :=
  Nat.le_trans (tfWeaken_depth a p) (Nat.max_le.mpr ⟨hp, hb⟩)

private theorem tfOrE_d {a b c : BForm} {p : TreeFregeProof (.imp a c)} {q : TreeFregeProof (.imp b c)}
    {M : Nat} (hp : p.treeMaxDepth ≤ M) (hq : q.treeMaxDepth ≤ M)
    (hb : max a.bDepth (max b.bDepth c.bDepth) + 4 ≤ M) : (tfOrE p q).treeMaxDepth ≤ M :=
  Nat.le_trans (tfOrE_depth p q) (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hp, hq⟩, hb⟩)

private theorem tfAndI_d {g a b : BForm} {p : TreeFregeProof (.imp g a)} {q : TreeFregeProof (.imp g b)}
    {M : Nat} (hp : p.treeMaxDepth ≤ M) (hq : q.treeMaxDepth ≤ M)
    (hb : max g.bDepth (max a.bDepth b.bDepth) + 5 ≤ M) : (tfAndI_under p q).treeMaxDepth ≤ M :=
  Nat.le_trans (tfAndI_under_depth p q) (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hp, hq⟩, hb⟩)

private theorem lS {c k : Nat} (hc : c ≤ 3500) (hk : k ≤ 5500) {a u u' s1 s2 : Nat}
    (hu : u ≤ u') (hs : s1 = s2) (h : a ≤ u + c * s1 + k) : a ≤ u' + 3500 * s2 + 5500 := by
  subst hs; exact Nat.le_trans h (Nat.add_le_add (Nat.add_le_add hu (Nat.mul_le_mul_right _ hc)) hk)

private theorem lD {o : Nat} (ho : o ≤ 14) {a u u' m1 m2 : Nat} (hu : u ≤ u')
    (hm : m1 = m2) (h : a ≤ max u (m1 + o)) : a ≤ max u' (m2 + 14) := by
  subst hm; exact Nat.le_trans h (Nat.max_le.mpr ⟨Nat.le_trans hu (Nat.le_max_left _ _),
    Nat.le_trans (Nat.add_le_add_left ho _) (Nat.le_max_right _ _)⟩)

private theorem add_sw {g x y r : Nat} : g + y + x + r = g + x + y + r :=
  congrArg (· + r) (Nat.add_right_comm g y x)

private theorem max_sw {g x y z : Nat} :
    max g (max (max y x) z) = max g (max (max x y) z) :=
  congrArg (fun t => max g (max t z)) (Nat.max_comm y x)

private theorem tfCompUnder_s {ctx x y z : BForm}
    (p1 : TreeFregeProof (.imp ctx (.imp x y))) (p2 : TreeFregeProof (.imp ctx (.imp y z))) :
    (tfCurry (tfMP_under (tfSyl (.ax (.axAndEL ctx x)) p2)
      (tfMP_under (tfSyl (.ax (.axAndEL ctx x)) p1) (.ax (.axAndER ctx x))))).treeSize ≤
      p1.treeSize + p2.treeSize + 130 * (ctx.bSize + x.bSize + y.bSize + z.bSize) + 250 := by
  have c1 := tfCurry_size (tfMP_under (tfSyl (.ax (.axAndEL ctx x)) p2)
    (tfMP_under (tfSyl (.ax (.axAndEL ctx x)) p1) (.ax (.axAndER ctx x))))
  have c2 := tfMP_under_size (tfSyl (.ax (.axAndEL ctx x)) p2)
    (tfMP_under (tfSyl (.ax (.axAndEL ctx x)) p1) (.ax (.axAndER ctx x)))
  have c3 := tfSyl_size (.ax (.axAndEL ctx x)) p2
  have c4 := tfMP_under_size (tfSyl (.ax (.axAndEL ctx x)) p1) (.ax (.axAndER ctx x))
  have c5 := tfSyl_size (.ax (.axAndEL ctx x)) p1
  dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at c1 c2 c3 c4 c5
  omega

private theorem tfCompUnder_d {ctx x y z : BForm}
    {p1 : TreeFregeProof (.imp ctx (.imp x y))} {p2 : TreeFregeProof (.imp ctx (.imp y z))} {M : Nat}
    (h1 : p1.treeMaxDepth ≤ M) (h2 : p2.treeMaxDepth ≤ M)
    (hb : max (max ctx.bDepth x.bDepth) (max y.bDepth z.bDepth) + 12 ≤ M) :
    (tfCurry (tfMP_under (tfSyl (.ax (.axAndEL ctx x)) p2)
      (tfMP_under (tfSyl (.ax (.axAndEL ctx x)) p1) (.ax (.axAndER ctx x))))).treeMaxDepth ≤ M := by
  have hEL : (TreeFregeProof.ax (.axAndEL ctx x)).treeMaxDepth ≤ M := by
    dsimp [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth]; omega
  have hER : (TreeFregeProof.ax (.axAndER ctx x)).treeMaxDepth ≤ M := by
    dsimp [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth]; omega
  exact tfCurry_d (tfMP_d (tfSyl_d hEL h2 (by dsimp [BForm.bDepth]; omega))
    (tfMP_d (tfSyl_d hEL h1 (by dsimp [BForm.bDepth]; omega)) hER (by dsimp [BForm.bDepth]; omega))
    (by dsimp [BForm.bDepth]; omega)) (by omega)

/-- Pure tree-like proof of biconditional transitivity as a curried implication:
`⊢ (a ↔ b) → ((b ↔ c) → (a ↔ c))`. -/
private def tfIffTransAx (a b c : BForm) :
    TreeFregeProof (.imp (a.iff b) (.imp (b.iff c) (a.iff c))) :=
  let ctx := BForm.and (a.iff b) (b.iff c)
  let hab : TreeFregeProof (.imp ctx (.imp a b)) :=
    tfSyl (.ax (.axAndEL (a.iff b) (b.iff c))) (.ax (.axAndEL (.imp a b) (.imp b a)))
  let hba : TreeFregeProof (.imp ctx (.imp b a)) :=
    tfSyl (.ax (.axAndEL (a.iff b) (b.iff c))) (.ax (.axAndER (.imp a b) (.imp b a)))
  let hbc : TreeFregeProof (.imp ctx (.imp b c)) :=
    tfSyl (.ax (.axAndER (a.iff b) (b.iff c))) (.ax (.axAndEL (.imp b c) (.imp c b)))
  let hcb : TreeFregeProof (.imp ctx (.imp c b)) :=
    tfSyl (.ax (.axAndER (a.iff b) (b.iff c))) (.ax (.axAndER (.imp b c) (.imp c b)))
  let hac : TreeFregeProof (.imp ctx (.imp a c)) :=
    tfCurry (tfMP_under (tfSyl (.ax (.axAndEL ctx a)) hbc)
      (tfMP_under (tfSyl (.ax (.axAndEL ctx a)) hab) (.ax (.axAndER ctx a))))
  let hca : TreeFregeProof (.imp ctx (.imp c a)) :=
    tfCurry (tfMP_under (tfSyl (.ax (.axAndEL ctx c)) hba)
      (tfMP_under (tfSyl (.ax (.axAndEL ctx c)) hcb) (.ax (.axAndER ctx c))))
  tfCurry (tfAndI_under hac hca)

private theorem tfIffTransAx_bounds (a b c : BForm) :
    (tfIffTransAx a b c).treeSize ≤ 5000 * (a.bSize + b.bSize + c.bSize) + 8000 ∧
    (tfIffTransAx a b c).treeMaxDepth ≤ max a.bDepth (max b.bDepth c.bDepth) + 16 := by
  dsimp only [tfIffTransAx]
  let ctx := BForm.and (a.iff b) (b.iff c)
  let hab := tfSyl (.ax (.axAndEL (a.iff b) (b.iff c))) (.ax (.axAndEL (.imp a b) (.imp b a)))
  let hba := tfSyl (.ax (.axAndEL (a.iff b) (b.iff c))) (.ax (.axAndER (.imp a b) (.imp b a)))
  let hbc := tfSyl (.ax (.axAndER (a.iff b) (b.iff c))) (.ax (.axAndEL (.imp b c) (.imp c b)))
  let hcb := tfSyl (.ax (.axAndER (a.iff b) (b.iff c))) (.ax (.axAndER (.imp b c) (.imp c b)))
  let hac := tfCurry (tfMP_under (tfSyl (.ax (.axAndEL ctx a)) hbc)
    (tfMP_under (tfSyl (.ax (.axAndEL ctx a)) hab) (.ax (.axAndER ctx a))))
  let hca := tfCurry (tfMP_under (tfSyl (.ax (.axAndEL ctx c)) hba)
    (tfMP_under (tfSyl (.ax (.axAndEL ctx c)) hcb) (.ax (.axAndER ctx c))))
  constructor
  · let S := a.bSize + b.bSize + c.bSize
    have hctx : ctx.bSize = 2 * a.bSize + 4 * b.bSize + 2 * c.bSize + 7 := by
      dsimp only [ctx, BForm.iff, BForm.bSize]; omega
    have h1 : hab.treeSize ≤ 70 * S + 120 := Nat.le_trans (tfSyl_size _ _)
      (by dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.iff, BForm.bSize]; omega)
    have h2 : hba.treeSize ≤ 70 * S + 120 := Nat.le_trans (tfSyl_size _ _)
      (by dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.iff, BForm.bSize]; omega)
    have h3 : hbc.treeSize ≤ 70 * S + 120 := Nat.le_trans (tfSyl_size _ _)
      (by dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.iff, BForm.bSize]; omega)
    have h4 : hcb.treeSize ≤ 70 * S + 120 := Nat.le_trans (tfSyl_size _ _)
      (by dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.iff, BForm.bSize]; omega)
    have h5 : hac.treeSize ≤ 1200 * S + 2000 := by
      have s := tfCompUnder_s hab hbc; rw [hctx] at s; dsimp only [hac, ctx]; clear h2 h4 hctx; omega
    have h6 : hca.treeSize ≤ 1200 * S + 2000 := by
      have s := tfCompUnder_s hcb hba; rw [hctx] at s; dsimp only [hca, ctx]; clear h1 h3 h5 hctx; omega
    have h7 := tfAndI_under_size hac hca
    have h8 := tfCurry_size (tfAndI_under hac hca)
    dsimp only [ctx, BForm.iff, BForm.bSize] at h5 h6 h7 h8
    clear h1 h2 h3 h4 hctx; exact Nat.le_trans h8 (by omega)
  · let D := max a.bDepth (max b.bDepth c.bDepth)
    let M := D + 16
    have hB : a.bDepth ≤ D ∧ b.bDepth ≤ D ∧ c.bDepth ≤ D := by omega
    have axL := ax_d (.axAndEL (a.iff b) (b.iff c)) (M := M)
      (by dsimp [FregeAxiom.formula, BForm.iff, BForm.bDepth]; omega)
    have axR := ax_d (.axAndER (a.iff b) (b.iff c)) (M := M)
      (by dsimp [FregeAxiom.formula, BForm.iff, BForm.bDepth]; omega)
    have d1 : hab.treeMaxDepth ≤ M := tfSyl_d axL
      (ax_d (.axAndEL (.imp a b) (.imp b a)) (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
      (by dsimp [BForm.iff, BForm.bDepth]; omega)
    have d2 : hba.treeMaxDepth ≤ M := tfSyl_d axL
      (ax_d (.axAndER (.imp a b) (.imp b a)) (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
      (by dsimp [BForm.iff, BForm.bDepth]; omega)
    have d3 : hbc.treeMaxDepth ≤ M := tfSyl_d axR
      (ax_d (.axAndEL (.imp b c) (.imp c b)) (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
      (by dsimp [BForm.iff, BForm.bDepth]; omega)
    have d4 : hcb.treeMaxDepth ≤ M := tfSyl_d axR
      (ax_d (.axAndER (.imp b c) (.imp c b)) (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
      (by dsimp [BForm.iff, BForm.bDepth]; omega)
    have d5 := tfCompUnder_d d1 d3 (by dsimp [ctx, BForm.iff, BForm.bDepth]; omega)
    have d6 := tfCompUnder_d d4 d2 (by dsimp [ctx, BForm.iff, BForm.bDepth]; omega)
    exact tfCurry_d (tfAndI_d d5 d6 (by dsimp [ctx, BForm.iff, BForm.bDepth]; omega))
      (by dsimp [BForm.iff, BForm.bDepth]; omega)
attribute [irreducible] tfIffTransAx

/-- Additive-size DAG biconditional transitivity (`p1.dagSize + p2.dagSize + O(|a|+|b|+|c|)`). -/
def dagIffTrans {a b c : BForm} (p1 : DAGFregeProof (a.iff b)) (p2 : DAGFregeProof (b.iff c)) :
    DAGFregeProof (a.iff c) :=
  dagApply2 (tfIffTransAx a b c) p1 p2

/-- Size bound for `dagIffTrans`. -/
theorem dagIffTrans_size {a b c : BForm} (p1 : DAGFregeProof (a.iff b))
    (p2 : DAGFregeProof (b.iff c)) :
    (dagIffTrans p1 p2).dagSize ≤
      p1.dagSize + p2.dagSize + 5100 * (a.bSize + b.bSize + c.bSize) + 8100 := by
  dsimp only [dagIffTrans]; rw [dagApply2_size]
  have h := (tfIffTransAx_bounds a b c).1
  dsimp only [BForm.iff, BForm.bSize] at h ⊢; omega

/-- Depth bound for `dagIffTrans`. -/
theorem dagIffTrans_depth {a b c : BForm} (p1 : DAGFregeProof (a.iff b))
    (p2 : DAGFregeProof (b.iff c)) :
    (dagIffTrans p1 p2).dagMaxDepth ≤
      max (max p1.dagMaxDepth p2.dagMaxDepth) (max a.bDepth (max b.bDepth c.bDepth) + 16) := by
  have hax := (tfIffTransAx_bounds a b c).2
  exact Nat.le_trans (dagApply2_depth (tfIffTransAx a b c) p1 p2)
    (by dsimp [BForm.iff, BForm.bDepth] at hax ⊢; omega)
/-- DAG biconditional reflexivity. -/
def dagIffRefl (φ : BForm) : DAGFregeProof (φ.iff φ) := dagOfTree (tfIffRefl φ)

/-- Size bound for `dagIffRefl`. -/
theorem dagIffRefl_size (φ : BForm) : (dagIffRefl φ).dagSize ≤ 70 * φ.bSize + 60 := by
  dsimp only [dagIffRefl]; rw [dagOfTree_size]; exact tfIffRefl_size φ

/-- Depth bound for `dagIffRefl`. -/
theorem dagIffRefl_depth (φ : BForm) : (dagIffRefl φ).dagMaxDepth ≤ φ.bDepth + 4 := by
  dsimp only [dagIffRefl]; rw [dagOfTree_depth]; exact tfIffRefl_depth φ

/-- DAG biconditional symmetry (`dagSize = π.dagSize + O(|a|+|b|)`). -/
def dagIffSymm {a b : BForm} (π : DAGFregeProof (a.iff b)) : DAGFregeProof (b.iff a) :=
  dagApply1 (tfAndComm (.imp a b) (.imp b a)) π

/-- Size bound for `dagIffSymm`. -/
theorem dagIffSymm_size {a b : BForm} (π : DAGFregeProof (a.iff b)) :
    (dagIffSymm π).dagSize ≤ π.dagSize + 160 * (a.bSize + b.bSize) + 260 := by
  refine Nat.le_trans (Nat.le_of_eq (dagApply1_size (tfAndComm (.imp a b) (.imp b a)) π)) ?_
  change (tfAndComm (.imp a b) (.imp b a)).treeSize + π.dagSize + (b.iff a).bSize ≤ _
  have h := tfAndComm_size (.imp a b) (.imp b a)
  dsimp only [BForm.iff, BForm.bSize] at h ⊢; omega

/-- Depth bound for `dagIffSymm`. -/
theorem dagIffSymm_depth {a b : BForm} (π : DAGFregeProof (a.iff b)) :
    (dagIffSymm π).dagMaxDepth ≤ max π.dagMaxDepth (max a.bDepth b.bDepth + 7) := by
  refine Nat.le_trans (Nat.le_of_eq (dagApply1_depth (tfAndComm (.imp a b) (.imp b a)) π)) ?_
  change max (max (tfAndComm (.imp a b) (.imp b a)).treeMaxDepth π.dagMaxDepth) (b.iff a).bDepth ≤ _
  have h := tfAndComm_depth (.imp a b) (.imp b a)
  dsimp only [BForm.iff, BForm.bDepth] at h ⊢; omega

/-- DAG biconditional forward elimination: from `⊢ a ↔ b`, derive `⊢ a → b`. -/
def dagIffMP {a b : BForm} (π : DAGFregeProof (a.iff b)) : DAGFregeProof (.imp a b) :=
  dagApply1 (.ax (.axAndEL (.imp a b) (.imp b a))) π

/-- Size bound for `dagIffMP`. -/
theorem dagIffMP_size {a b : BForm} (π : DAGFregeProof (a.iff b)) :
    (dagIffMP π).dagSize ≤ π.dagSize + 4 * (a.bSize + b.bSize) + 6 := by
  refine Nat.le_trans (Nat.le_of_eq (dagApply1_size (.ax (.axAndEL (.imp a b) (.imp b a))) π)) ?_
  change (TreeFregeProof.ax (.axAndEL (.imp a b) (.imp b a))).treeSize + π.dagSize + (a.imp b).bSize ≤ _
  dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize]; omega

/-- Depth bound for `dagIffMP`. -/
theorem dagIffMP_depth {a b : BForm} (π : DAGFregeProof (a.iff b)) :
    (dagIffMP π).dagMaxDepth ≤ max π.dagMaxDepth (max a.bDepth b.bDepth + 3) := by
  refine Nat.le_trans (Nat.le_of_eq (dagApply1_depth (.ax (.axAndEL (.imp a b) (.imp b a))) π)) ?_
  change max (max (TreeFregeProof.ax (.axAndEL (.imp a b) (.imp b a))).treeMaxDepth π.dagMaxDepth)
    (a.imp b).bDepth ≤ _
  dsimp only [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth]; omega

/-- DAG biconditional backward elimination: from `⊢ a ↔ b`, derive `⊢ b → a`. -/
def dagIffMPR {a b : BForm} (π : DAGFregeProof (a.iff b)) : DAGFregeProof (.imp b a) :=
  dagApply1 (.ax (.axAndER (.imp a b) (.imp b a))) π

/-- Size bound for `dagIffMPR`. -/
theorem dagIffMPR_size {a b : BForm} (π : DAGFregeProof (a.iff b)) :
    (dagIffMPR π).dagSize ≤ π.dagSize + 4 * (a.bSize + b.bSize) + 6 := by
  refine Nat.le_trans (Nat.le_of_eq (dagApply1_size (.ax (.axAndER (.imp a b) (.imp b a))) π)) ?_
  change (TreeFregeProof.ax (.axAndER (.imp a b) (.imp b a))).treeSize + π.dagSize + (b.imp a).bSize ≤ _
  dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize]; omega

/-- Depth bound for `dagIffMPR`. -/
theorem dagIffMPR_depth {a b : BForm} (π : DAGFregeProof (a.iff b)) :
    (dagIffMPR π).dagMaxDepth ≤ max π.dagMaxDepth (max a.bDepth b.bDepth + 3) := by
  refine Nat.le_trans (Nat.le_of_eq (dagApply1_depth (.ax (.axAndER (.imp a b) (.imp b a))) π)) ?_
  change max (max (TreeFregeProof.ax (.axAndER (.imp a b) (.imp b a))).treeMaxDepth π.dagMaxDepth)
    (b.imp a).bDepth ≤ _
  dsimp only [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth]; omega

/-- Helper: under outer premise `g`, lift `g → (b → a)` to `g → (¬a → ¬b)` using `h` ONCE. -/
def tfLiftNeg {g a b : BForm} (h : TreeFregeProof (.imp g (.imp b a))) :
    TreeFregeProof (.imp g (.imp (.neg a) (.neg b))) :=
  let ctx := BForm.and (.and g (.neg a)) b
  let h_g : TreeFregeProof (.imp ctx g) :=
    tfSyl (.ax (.axAndEL (.and g (.neg a)) b)) (.ax (.axAndEL g (.neg a)))
  let h_na : TreeFregeProof (.imp ctx (.neg a)) :=
    tfSyl (.ax (.axAndEL (.and g (.neg a)) b)) (.ax (.axAndER g (.neg a)))
  let h_a : TreeFregeProof (.imp ctx a) :=
    tfMP_under (tfSyl h_g h) (.ax (.axAndER (.and g (.neg a)) b))
  let h_bot : TreeFregeProof (.imp ctx .bot) :=
    tfMP_under (tfSyl h_na (.ax (.axNegE a))) h_a
  tfCurry (tfSyl (tfCurry h_bot) (.ax (.axNegI b)))

/-- Size and depth bounds for `tfLiftNeg`. -/
theorem tfLiftNeg_bounds {g a b : BForm} (h : TreeFregeProof (.imp g (.imp b a))) :
    (tfLiftNeg h).treeSize ≤ h.treeSize + 2000 * (g.bSize + a.bSize + b.bSize) + 3500 ∧
    (tfLiftNeg h).treeMaxDepth ≤ max h.treeMaxDepth (max g.bDepth (max a.bDepth b.bDepth) + 14) := by
  dsimp only [tfLiftNeg]
  let ctx := BForm.and (.and g (.neg a)) b
  let h_g := tfSyl (.ax (.axAndEL (.and g (.neg a)) b)) (.ax (.axAndEL g (.neg a)))
  let h_na := tfSyl (.ax (.axAndEL (.and g (.neg a)) b)) (.ax (.axAndER g (.neg a)))
  let h_a := tfMP_under (tfSyl h_g h) (.ax (.axAndER (.and g (.neg a)) b))
  let h_bot := tfMP_under (tfSyl h_na (.ax (.axNegE a))) h_a
  constructor
  · let S := g.bSize + a.bSize + b.bSize
    have sg : h_g.treeSize ≤ 60 * S + 100 := Nat.le_trans (tfSyl_size _ _)
      (by dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize]; omega)
    have sna : h_na.treeSize ≤ 60 * S + 100 := Nat.le_trans (tfSyl_size _ _)
      (by dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize]; omega)
    have sa : h_a.treeSize ≤ h.treeSize + 150 * S + 260 := by
      have c1 := tfMP_under_size (tfSyl h_g h) (.ax (.axAndER (.and g (.neg a)) b))
      have c2 := tfSyl_size h_g h
      dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at c1 c2
      clear sna; exact Nat.le_trans c1 (by omega)
    have sbot : h_bot.treeSize ≤ h.treeSize + 350 * S + 600 := by
      have c1 := tfMP_under_size (tfSyl h_na (.ax (.axNegE a))) h_a
      have c2 := tfSyl_size h_na (.ax (.axNegE a))
      dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at c1 c2
      clear sg; exact Nat.le_trans c1 (by omega)
    have c1 := tfCurry_size (tfSyl (tfCurry h_bot) (.ax (.axNegI b)))
    have c2 := tfSyl_size (tfCurry h_bot) (.ax (.axNegI b))
    have c3 := tfCurry_size h_bot
    dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at c1 c2 c3
    clear sg sna sa; exact Nat.le_trans c1 (by omega)
  · let D := max g.bDepth (max a.bDepth b.bDepth)
    let M := max h.treeMaxDepth (D + 14)
    have hB : g.bDepth ≤ D ∧ a.bDepth ≤ D ∧ b.bDepth ≤ D := by omega
    have hM : h.treeMaxDepth ≤ M ∧ D + 14 ≤ M := by omega
    have axEL : (TreeFregeProof.ax (.axAndEL (.and g (.neg a)) b)).treeMaxDepth ≤ M := by
      dsimp [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth]; omega
    have dg : h_g.treeMaxDepth ≤ M := tfSyl_d axEL
      (by dsimp [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth]; omega)
      (by dsimp [BForm.bDepth]; omega)
    have dna : h_na.treeMaxDepth ≤ M := tfSyl_d axEL
      (by dsimp [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth]; omega)
      (by dsimp [BForm.bDepth]; omega)
    have da : h_a.treeMaxDepth ≤ M := tfMP_d (tfSyl_d dg hM.1 (by dsimp [BForm.bDepth]; omega))
      (by dsimp [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth]; omega)
      (by dsimp [BForm.bDepth]; omega)
    have dbot : h_bot.treeMaxDepth ≤ M := tfMP_d (tfSyl_d dna
      (by dsimp [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth]; omega)
      (by dsimp [BForm.bDepth]; omega)) da (by dsimp [BForm.bDepth]; omega)
    exact tfCurry_d (tfSyl_d (tfCurry_d dbot (by dsimp [BForm.bDepth]; omega))
      (by dsimp [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth]; omega)
      (by dsimp [BForm.bDepth]; omega)) (by dsimp [BForm.bDepth]; omega)
/-- Helper: lift `g → (a → b)` to `g → ((a ∧ r) → (b ∧ r))` using `h` ONCE. -/
private def tfLiftAndL {g a b : BForm} (r : BForm) (h : TreeFregeProof (.imp g (.imp a b))) :
    TreeFregeProof (.imp g (.imp (.and a r) (.and b r))) :=
  let h_b := tfMP_under (tfSyl (.ax (.axAndEL g (.and a r))) h)
    (tfSyl (.ax (.axAndER g (.and a r))) (.ax (.axAndEL a r)))
  let h_r := tfSyl (.ax (.axAndER g (.and a r))) (.ax (.axAndER a r))
  tfCurry (tfAndI_under h_b h_r)

/-- Helper: lift `g → (a → b)` to `g → ((l ∧ a) → (l ∧ b))` using `h` ONCE. -/
private def tfLiftAndR {g a b : BForm} (l : BForm) (h : TreeFregeProof (.imp g (.imp a b))) :
    TreeFregeProof (.imp g (.imp (.and l a) (.and l b))) :=
  let h_l := tfSyl (.ax (.axAndER g (.and l a))) (.ax (.axAndEL l a))
  let h_b := tfMP_under (tfSyl (.ax (.axAndEL g (.and l a))) h)
    (tfSyl (.ax (.axAndER g (.and l a))) (.ax (.axAndER l a)))
  tfCurry (tfAndI_under h_l h_b)

/-- Helper: lift `g → (a → b)` to `g → ((a ∨ r) → (b ∨ r))` using `h` ONCE. -/
private def tfLiftOrL {g a b : BForm} (r : BForm) (h : TreeFregeProof (.imp g (.imp a b))) :
    TreeFregeProof (.imp g (.imp (.or a r) (.or b r))) :=
  let h1 := tfFlip (tfCurry (tfSyl (tfUncurry h) (.ax (.axOrIL b r))))
  let h2 := tfFlip (tfWeaken g (.ax (.axOrIR b r)))
  tfFlip (tfOrE h1 h2)

/-- Helper: lift `g → (a → b)` to `g → ((l ∨ a) → (l ∨ b))` using `h` ONCE. -/
private def tfLiftOrR {g a b : BForm} (l : BForm) (h : TreeFregeProof (.imp g (.imp a b))) :
    TreeFregeProof (.imp g (.imp (.or l a) (.or l b))) :=
  let h1 := tfFlip (tfWeaken g (.ax (.axOrIL l b)))
  let h2 := tfFlip (tfCurry (tfSyl (tfUncurry h) (.ax (.axOrIR l b))))
  tfFlip (tfOrE h1 h2)

/-- Helper: lift `g → (b → a)` to `g → ((a → r) → (b → r))` using `h` ONCE. -/
private def tfLiftImpL {g a b : BForm} (r : BForm) (h : TreeFregeProof (.imp g (.imp b a))) :
    TreeFregeProof (.imp g (.imp (.imp a r) (.imp b r))) :=
  let h_g := tfSyl (.ax (.axAndEL (.and g (.imp a r)) b)) (.ax (.axAndEL g (.imp a r)))
  let h_ar := tfSyl (.ax (.axAndEL (.and g (.imp a r)) b)) (.ax (.axAndER g (.imp a r)))
  let h_a := tfMP_under (tfSyl h_g h) (.ax (.axAndER (.and g (.imp a r)) b))
  tfCurry (tfCurry (tfMP_under h_ar h_a))

/-- Helper: lift `g → (a → b)` to `g → ((l → a) → (l → b))` using `h` ONCE. -/
private def tfLiftImpR {g a b : BForm} (l : BForm) (h : TreeFregeProof (.imp g (.imp a b))) :
    TreeFregeProof (.imp g (.imp (.imp l a) (.imp l b))) :=
  let h_g := tfSyl (.ax (.axAndEL (.and g (.imp l a)) l)) (.ax (.axAndEL g (.imp l a)))
  let h_la := tfSyl (.ax (.axAndEL (.and g (.imp l a)) l)) (.ax (.axAndER g (.imp l a)))
  let h_a := tfMP_under h_la (.ax (.axAndER (.and g (.imp l a)) l))
  tfCurry (tfCurry (tfMP_under (tfSyl h_g h) h_a))

private theorem tfLiftAndL_size {g a b : BForm} (r : BForm) (h : TreeFregeProof (.imp g (.imp a b))) :
    (tfLiftAndL r h).treeSize ≤ h.treeSize + 2000 * (g.bSize + a.bSize + b.bSize + r.bSize) + 3500 := by
  dsimp only [tfLiftAndL]
  let S := g.bSize + a.bSize + b.bSize + r.bSize
  let h_b := tfMP_under (tfSyl (.ax (.axAndEL g (.and a r))) h)
    (tfSyl (.ax (.axAndER g (.and a r))) (.ax (.axAndEL a r)))
  let h_r := tfSyl (.ax (.axAndER g (.and a r))) (.ax (.axAndER a r))
  have sb : h_b.treeSize ≤ h.treeSize + 200 * S + 350 := by
    have c1 := tfMP_under_size (tfSyl (.ax (.axAndEL g (.and a r))) h)
      (tfSyl (.ax (.axAndER g (.and a r))) (.ax (.axAndEL a r)))
    have c2 := tfSyl_size (.ax (.axAndEL g (.and a r))) h
    have c3 := tfSyl_size (.ax (.axAndER g (.and a r))) (.ax (.axAndEL a r))
    dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at c1 c2 c3
    exact Nat.le_trans c1 (by omega)
  have sr : h_r.treeSize ≤ 60 * S + 100 := by
    have c := tfSyl_size (.ax (.axAndER g (.and a r))) (.ax (.axAndER a r))
    dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at c
    exact Nat.le_trans c (by omega)
  have c1 := tfCurry_size (tfAndI_under h_b h_r)
  have c2 := tfAndI_under_size h_b h_r
  dsimp only [BForm.bSize] at c1 c2
  exact Nat.le_trans c1 (by omega)

private theorem tfLiftAndR_size {g a b : BForm} (l : BForm) (h : TreeFregeProof (.imp g (.imp a b))) :
    (tfLiftAndR l h).treeSize ≤ h.treeSize + 2000 * (g.bSize + a.bSize + b.bSize + l.bSize) + 3500 := by
  dsimp only [tfLiftAndR]
  let S := g.bSize + a.bSize + b.bSize + l.bSize
  let h_l := tfSyl (.ax (.axAndER g (.and l a))) (.ax (.axAndEL l a))
  let h_b := tfMP_under (tfSyl (.ax (.axAndEL g (.and l a))) h)
    (tfSyl (.ax (.axAndER g (.and l a))) (.ax (.axAndER l a)))
  have sl : h_l.treeSize ≤ 60 * S + 100 := by
    have c := tfSyl_size (.ax (.axAndER g (.and l a))) (.ax (.axAndEL l a))
    dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at c
    exact Nat.le_trans c (by omega)
  have sb : h_b.treeSize ≤ h.treeSize + 200 * S + 350 := by
    have c1 := tfMP_under_size (tfSyl (.ax (.axAndEL g (.and l a))) h)
      (tfSyl (.ax (.axAndER g (.and l a))) (.ax (.axAndER l a)))
    have c2 := tfSyl_size (.ax (.axAndEL g (.and l a))) h
    have c3 := tfSyl_size (.ax (.axAndER g (.and l a))) (.ax (.axAndER l a))
    dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at c1 c2 c3
    exact Nat.le_trans c1 (by omega)
  have c1 := tfCurry_size (tfAndI_under h_l h_b)
  have c2 := tfAndI_under_size h_l h_b
  dsimp only [BForm.bSize] at c1 c2
  exact Nat.le_trans c1 (by omega)

private theorem tfLiftOrL_size {g a b : BForm} (r : BForm) (h : TreeFregeProof (.imp g (.imp a b))) :
    (tfLiftOrL r h).treeSize ≤ h.treeSize + 3500 * (g.bSize + a.bSize + b.bSize + r.bSize) + 5500 := by
  dsimp only [tfLiftOrL]
  let S := g.bSize + a.bSize + b.bSize + r.bSize
  let h1 := tfFlip (tfCurry (tfSyl (tfUncurry h) (.ax (.axOrIL b r))))
  let h2 := tfFlip (tfWeaken g (.ax (.axOrIR b r)))
  have s1 : h1.treeSize ≤ h.treeSize + 1000 * S + 1500 := by
    have c1 := tfFlip_size (tfCurry (tfSyl (tfUncurry h) (.ax (.axOrIL b r))))
    have c2 := tfCurry_size (tfSyl (tfUncurry h) (.ax (.axOrIL b r)))
    have c3 := tfSyl_size (tfUncurry h) (.ax (.axOrIL b r))
    have c4 := tfUncurry_size h
    dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at c1 c2 c3 c4
    exact Nat.le_trans c1 (by omega)
  have s2 : h2.treeSize ≤ 1000 * S + 1500 := by
    have c1 := tfFlip_size (tfWeaken g (.ax (.axOrIR b r)))
    have c2 := tfWeaken_size g (.ax (.axOrIR b r))
    dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at c1 c2
    exact Nat.le_trans c1 (by omega)
  have c1 := tfFlip_size (tfOrE h1 h2)
  have c2 := tfOrE_size h1 h2
  dsimp only [BForm.bSize] at c1 c2
  exact Nat.le_trans c1 (by omega)

private theorem tfLiftOrR_size {g a b : BForm} (l : BForm) (h : TreeFregeProof (.imp g (.imp a b))) :
    (tfLiftOrR l h).treeSize ≤ h.treeSize + 3500 * (g.bSize + a.bSize + b.bSize + l.bSize) + 5500 := by
  dsimp only [tfLiftOrR]
  let S := g.bSize + a.bSize + b.bSize + l.bSize
  let h1 := tfFlip (tfWeaken g (.ax (.axOrIL l b)))
  let h2 := tfFlip (tfCurry (tfSyl (tfUncurry h) (.ax (.axOrIR l b))))
  have s1 : h1.treeSize ≤ 1000 * S + 1500 := by
    have c1 := tfFlip_size (tfWeaken g (.ax (.axOrIL l b)))
    have c2 := tfWeaken_size g (.ax (.axOrIL l b))
    dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at c1 c2
    exact Nat.le_trans c1 (by omega)
  have s2 : h2.treeSize ≤ h.treeSize + 1000 * S + 1500 := by
    have c1 := tfFlip_size (tfCurry (tfSyl (tfUncurry h) (.ax (.axOrIR l b))))
    have c2 := tfCurry_size (tfSyl (tfUncurry h) (.ax (.axOrIR l b)))
    have c3 := tfSyl_size (tfUncurry h) (.ax (.axOrIR l b))
    have c4 := tfUncurry_size h
    dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at c1 c2 c3 c4
    exact Nat.le_trans c1 (by omega)
  have c1 := tfFlip_size (tfOrE h1 h2)
  have c2 := tfOrE_size h1 h2
  dsimp only [BForm.bSize] at c1 c2
  exact Nat.le_trans c1 (by omega)

private theorem tfLiftImpL_size {g a b : BForm} (r : BForm) (h : TreeFregeProof (.imp g (.imp b a))) :
    (tfLiftImpL r h).treeSize ≤ h.treeSize + 2000 * (g.bSize + a.bSize + b.bSize + r.bSize) + 3500 := by
  dsimp only [tfLiftImpL]
  let S := g.bSize + a.bSize + b.bSize + r.bSize
  let h_g := tfSyl (.ax (.axAndEL (.and g (.imp a r)) b)) (.ax (.axAndEL g (.imp a r)))
  let h_ar := tfSyl (.ax (.axAndEL (.and g (.imp a r)) b)) (.ax (.axAndER g (.imp a r)))
  let h_a := tfMP_under (tfSyl h_g h) (.ax (.axAndER (.and g (.imp a r)) b))
  have sg : h_g.treeSize ≤ 80 * S + 140 := by
    have c := tfSyl_size (.ax (.axAndEL (.and g (.imp a r)) b)) (.ax (.axAndEL g (.imp a r)))
    dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at c
    exact Nat.le_trans c (by omega)
  have sar : h_ar.treeSize ≤ 80 * S + 140 := by
    have c := tfSyl_size (.ax (.axAndEL (.and g (.imp a r)) b)) (.ax (.axAndER g (.imp a r)))
    dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at c
    exact Nat.le_trans c (by omega)
  have sa : h_a.treeSize ≤ h.treeSize + 200 * S + 350 := by
    have c1 := tfMP_under_size (tfSyl h_g h) (.ax (.axAndER (.and g (.imp a r)) b))
    have c2 := tfSyl_size h_g h
    dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at c1 c2
    exact Nat.le_trans c1 (by omega)
  have c1 := tfCurry_size (tfCurry (tfMP_under h_ar h_a))
  have c2 := tfCurry_size (tfMP_under h_ar h_a)
  have c3 := tfMP_under_size h_ar h_a
  dsimp only [BForm.bSize] at c1 c2 c3
  exact Nat.le_trans c1 (by omega)

private theorem tfLiftImpR_size {g a b : BForm} (l : BForm) (h : TreeFregeProof (.imp g (.imp a b))) :
    (tfLiftImpR l h).treeSize ≤ h.treeSize + 2000 * (g.bSize + a.bSize + b.bSize + l.bSize) + 3500 := by
  dsimp only [tfLiftImpR]
  let S := g.bSize + a.bSize + b.bSize + l.bSize
  let h_g := tfSyl (.ax (.axAndEL (.and g (.imp l a)) l)) (.ax (.axAndEL g (.imp l a)))
  let h_la := tfSyl (.ax (.axAndEL (.and g (.imp l a)) l)) (.ax (.axAndER g (.imp l a)))
  let h_a := tfMP_under h_la (.ax (.axAndER (.and g (.imp l a)) l))
  have sg : h_g.treeSize ≤ 80 * S + 140 := by
    have c := tfSyl_size (.ax (.axAndEL (.and g (.imp l a)) l)) (.ax (.axAndEL g (.imp l a)))
    dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at c
    exact Nat.le_trans c (by omega)
  have sla : h_la.treeSize ≤ 80 * S + 140 := by
    have c := tfSyl_size (.ax (.axAndEL (.and g (.imp l a)) l)) (.ax (.axAndER g (.imp l a)))
    dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at c
    exact Nat.le_trans c (by omega)
  have sa : h_a.treeSize ≤ 200 * S + 350 := by
    have c1 := tfMP_under_size h_la (.ax (.axAndER (.and g (.imp l a)) l))
    dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at c1
    exact Nat.le_trans c1 (by omega)
  have c1 := tfCurry_size (tfCurry (tfMP_under (tfSyl h_g h) h_a))
  have c2 := tfCurry_size (tfMP_under (tfSyl h_g h) h_a)
  have c3 := tfMP_under_size (tfSyl h_g h) h_a
  have c4 := tfSyl_size h_g h
  dsimp only [BForm.bSize] at c1 c2 c3 c4
  exact Nat.le_trans c1 (by omega)

attribute [irreducible] tfLiftNeg

/-- Pair of conditional implications `g → (a → b)` and `g → (b → a)`. -/
structure UnderIff (g a b : BForm) where
  fwd : TreeFregeProof (.imp g (.imp a b))
  bwd : TreeFregeProof (.imp g (.imp b a))

/-- Lift an `UnderIff g a b` through an arbitrary one-hole context `C` using each proof ONCE per
wrapper (zero exponential blowup!). -/
def liftUnderIffCtx {g a b : BForm} (u : UnderIff g a b) :
    (C : Ctx) → UnderIff g (C.fill a) (C.fill b)
  | .hole => u
  | .neg C =>
      let ih := liftUnderIffCtx u C
      ⟨tfLiftNeg ih.bwd, tfLiftNeg ih.fwd⟩
  | .andL C r =>
      let ih := liftUnderIffCtx u C
      ⟨tfLiftAndL r ih.fwd, tfLiftAndL r ih.bwd⟩
  | .andR l C =>
      let ih := liftUnderIffCtx u C
      ⟨tfLiftAndR l ih.fwd, tfLiftAndR l ih.bwd⟩
  | .orL C r =>
      let ih := liftUnderIffCtx u C
      ⟨tfLiftOrL r ih.fwd, tfLiftOrL r ih.bwd⟩
  | .orR l C =>
      let ih := liftUnderIffCtx u C
      ⟨tfLiftOrR l ih.fwd, tfLiftOrR l ih.bwd⟩
  | .impL C r =>
      let ih := liftUnderIffCtx u C
      ⟨tfLiftImpL r ih.bwd, tfLiftImpL r ih.fwd⟩
  | .impR l C =>
      let ih := liftUnderIffCtx u C
      ⟨tfLiftImpR l ih.fwd, tfLiftImpR l ih.bwd⟩

private theorem liftUnderIffCtx_step_arith {d w w' s u f1 f2 : Nat}
    (hw : w ≤ w') (hih : s ≤ u + d * (20000 * w + 15000))
    (h12 : f1 + f2 ≤ s + (20000 * w' + 15000)) :
    f1 + f2 ≤ u + (d + 1) * (20000 * w' + 15000) := by
  have hm : d * (20000 * w + 15000) ≤ d * (20000 * w' + 15000) :=
    Nat.mul_le_mul_left d (by omega)
  have h1 : f1 + f2 ≤ (u + d * (20000 * w' + 15000)) + (20000 * w' + 15000) :=
    Nat.le_trans h12 (Nat.add_le_add_right (Nat.le_trans hih (Nat.add_le_add_left hm u)) _)
  rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
  exact h1

/-- Quadratic tree-size bound for `liftUnderIffCtx`:
`(fwd.treeSize + bwd.treeSize) ≤ u.fwd + u.bwd + C.holeDepth * (20000 * (g + C.weight + a + b) + 15000)`. -/
theorem liftUnderIffCtx_size {g a b : BForm} (u : UnderIff g a b) : ∀ C : Ctx,
    (liftUnderIffCtx u C).fwd.treeSize + (liftUnderIffCtx u C).bwd.treeSize ≤
      u.fwd.treeSize + u.bwd.treeSize +
        C.holeDepth * (20000 * (g.bSize + C.weight + a.bSize + b.bSize) + 15000)
  | .hole => Nat.le_add_right _ _
  | .neg C => by
      have ih := liftUnderIffCtx_size u C
      have h1 := (tfLiftNeg_bounds (liftUnderIffCtx u C).bwd).1
      have h2 := (tfLiftNeg_bounds (liftUnderIffCtx u C).fwd).1
      rw [C.bSize_fill a, C.bSize_fill b] at h1 h2
      exact liftUnderIffCtx_step_arith (by dsimp [Ctx.weight]; omega) ih
        (Nat.le_trans (Nat.add_le_add h1 h2) (by dsimp only [Ctx.weight]; omega))
  | .andL C r => by
      have h1 := tfLiftAndL_size r (liftUnderIffCtx u C).fwd
      have h2 := tfLiftAndL_size r (liftUnderIffCtx u C).bwd
      rw [C.bSize_fill a, C.bSize_fill b] at h1 h2
      exact liftUnderIffCtx_step_arith (by dsimp [Ctx.weight]; omega) (liftUnderIffCtx_size u C)
        (Nat.le_trans (Nat.add_le_add h1 h2) (by dsimp only [Ctx.weight]; omega))
  | .andR l C => by
      have h1 := tfLiftAndR_size l (liftUnderIffCtx u C).fwd
      have h2 := tfLiftAndR_size l (liftUnderIffCtx u C).bwd
      rw [C.bSize_fill a, C.bSize_fill b] at h1 h2
      exact liftUnderIffCtx_step_arith (by dsimp [Ctx.weight]; omega) (liftUnderIffCtx_size u C)
        (Nat.le_trans (Nat.add_le_add h1 h2) (by dsimp only [Ctx.weight]; omega))
  | .orL C r => by
      have h1 := tfLiftOrL_size r (liftUnderIffCtx u C).fwd
      have h2 := tfLiftOrL_size r (liftUnderIffCtx u C).bwd
      rw [C.bSize_fill a, C.bSize_fill b] at h1 h2
      exact liftUnderIffCtx_step_arith (by dsimp [Ctx.weight]; omega) (liftUnderIffCtx_size u C)
        (Nat.le_trans (Nat.add_le_add h1 h2) (by dsimp only [Ctx.weight]; omega))
  | .orR l C => by
      have h1 := tfLiftOrR_size l (liftUnderIffCtx u C).fwd
      have h2 := tfLiftOrR_size l (liftUnderIffCtx u C).bwd
      rw [C.bSize_fill a, C.bSize_fill b] at h1 h2
      exact liftUnderIffCtx_step_arith (by dsimp [Ctx.weight]; omega) (liftUnderIffCtx_size u C)
        (Nat.le_trans (Nat.add_le_add h1 h2) (by dsimp only [Ctx.weight]; omega))
  | .impL C r => by
      have h1 := tfLiftImpL_size r (liftUnderIffCtx u C).bwd
      have h2 := tfLiftImpL_size r (liftUnderIffCtx u C).fwd
      rw [C.bSize_fill a, C.bSize_fill b] at h1 h2
      exact liftUnderIffCtx_step_arith (by dsimp [Ctx.weight]; omega) (liftUnderIffCtx_size u C)
        (Nat.le_trans (Nat.add_le_add h1 h2) (by dsimp only [Ctx.weight]; omega))
  | .impR l C => by
      have h1 := tfLiftImpR_size l (liftUnderIffCtx u C).fwd
      have h2 := tfLiftImpR_size l (liftUnderIffCtx u C).bwd
      rw [C.bSize_fill a, C.bSize_fill b] at h1 h2
      exact liftUnderIffCtx_step_arith (by dsimp [Ctx.weight]; omega) (liftUnderIffCtx_size u C)
        (Nat.le_trans (Nat.add_le_add h1 h2) (by dsimp only [Ctx.weight]; omega))
/-- **Context Substitution Lemma in Frege (`frege_ctx_case_split`):**
Constructs explicit `TreeFregeProof`s (hence `DAGFregeProof`s) of:
1. `ψ → (C.fill ψ → C.fill ⊤)` and `ψ → (C.fill ⊤ → C.fill ψ)`,
2. `¬ψ → (C.fill ψ → C.fill ⊥)` and `¬ψ → (C.fill ⊥ → C.fill ψ)`,
3. `C.fill ψ ↔ iteForm ψ (C.fill ⊤) (C.fill ⊥)`
all in `O((C.weight + ψ.bSize)^2)` size! -/
def frege_ctx_case_split (C : Ctx) (ψ : BForm) :
    UnderIff ψ (C.fill ψ) (C.fill .top) × UnderIff (.neg ψ) (C.fill ψ) (C.fill .bot) :=
  let uT : UnderIff ψ ψ .top :=
    ⟨tfWeaken ψ (tfWeaken ψ (.ax .axTop)), .ax (.axK ψ .top)⟩
  let uF : UnderIff (.neg ψ) ψ .bot :=
    ⟨.ax (.axNegE ψ), tfWeaken (.neg ψ) (.ax (.axBotE ψ))⟩
  (liftUnderIffCtx uT C, liftUnderIffCtx uF C)

/-- Frege Shannon expansion for a one-hole context: `⊢ C.fill ψ ↔ iteForm ψ (C.fill ⊤) (C.fill ⊥)`. -/
def frege_ctx_shannon (C : Ctx) (ψ : BForm) :
    TreeFregeProof ((C.fill ψ).iff (iteForm ψ (C.fill .top) (C.fill .bot))) :=
  let (uT, uF) := frege_ctx_case_split C ψ
  tfIffIteOfCases uT.fwd uT.bwd uF.fwd uF.bwd

private theorem hd_mul_S_sq {hd S k : Nat} (h1 : hd ≤ S) (h2 : k ≤ 60000 * S) :
    hd * k ≤ 60000 * S ^ 2 := by
  have a := Nat.mul_le_mul h1 h2
  rw [Nat.mul_left_comm, ← Nat.pow_two] at a; exact a

/-- Quadratic size bound for `frege_ctx_shannon`:
`treeSize ≤ 200000 * (C.weight + ψ.bSize + 1) ^ 2`. -/
theorem frege_ctx_shannon_size (C : Ctx) (ψ : BForm) :
    (frege_ctx_shannon C ψ).treeSize ≤ 200000 * (C.weight + ψ.bSize + 1) ^ 2 := by
  dsimp only [frege_ctx_shannon, frege_ctx_case_split]
  let uT : UnderIff ψ ψ .top := ⟨tfWeaken ψ (tfWeaken ψ (.ax .axTop)), .ax (.axK ψ .top)⟩
  let uF : UnderIff (.neg ψ) ψ .bot := ⟨.ax (.axNegE ψ), tfWeaken (.neg ψ) (.ax (.axBotE ψ))⟩
  have h1 := tfIffIteOfCases_size (liftUnderIffCtx uT C).fwd (liftUnderIffCtx uT C).bwd
    (liftUnderIffCtx uF C).fwd (liftUnderIffCtx uF C).bwd
  have hT := liftUnderIffCtx_size uT C; have hF := liftUnderIffCtx_size uF C
  have huT : uT.fwd.treeSize + uT.bwd.treeSize ≤ 20 * ψ.bSize + 20 := by
    have w1 := tfWeaken_size ψ (tfWeaken ψ (.ax .axTop)); have w2 := tfWeaken_size ψ (.ax .axTop)
    dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, uT, BForm.bSize] at w1 w2 ⊢; omega
  have huF : uF.fwd.treeSize + uF.bwd.treeSize ≤ 20 * ψ.bSize + 20 := by
    have w1 := tfWeaken_size (.neg ψ) (.ax (.axBotE ψ))
    dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, uF, BForm.bSize] at w1 ⊢; omega
  rw [C.bSize_fill ψ, C.bSize_fill .top, C.bSize_fill .bot] at h1
  dsimp only [BForm.bSize] at hT hF h1
  have hhd := C.holeDepth_le_weight; let S := C.weight + ψ.bSize + 1
  have hlin : S ≤ S ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right S (by omega)
  have hm1 := hd_mul_S_sq (show C.holeDepth ≤ S by omega)
    (show 20000 * (ψ.bSize + C.weight + ψ.bSize + 1) + 15000 ≤ 60000 * S by omega)
  have hm2 := hd_mul_S_sq (show C.holeDepth ≤ S by omega)
    (show 20000 * (ψ.bSize + 1 + C.weight + ψ.bSize + 1) + 15000 ≤ 60000 * S by omega)
  have hS2 : S ^ 2 = (C.weight + ψ.bSize + 1) ^ 2 := rfl
  exact Nat.le_trans h1 (by omega)

/-- Helper: compose two conditional implications `ctx → (x → y)` and `ctx → (y → z)` in linear size. -/
private theorem tfCompUnder_size {ctx x y z : BForm}
    (p1 : TreeFregeProof (.imp ctx (.imp x y))) (p2 : TreeFregeProof (.imp ctx (.imp y z))) :
    (tfCurry (tfMP_under (tfSyl (.ax (.axAndEL ctx x)) p2)
      (tfMP_under (tfSyl (.ax (.axAndEL ctx x)) p1) (.ax (.axAndER ctx x))))).treeSize ≤
      p1.treeSize + p2.treeSize + 200 * (ctx.bSize + x.bSize + y.bSize + z.bSize) + 400 :=
  Nat.le_trans (tfCompUnder_s p1 p2) (by omega)
/-- Helper: binary congruence of equality on two arguments. -/
theorem congrArg2 {α β γ : Type} (f : α → β → γ) {a₁ a₂ : α} {b₁ b₂ : β}
    (ha : a₁ = a₂) (hb : b₁ = b₂) : f a₁ b₁ = f a₂ b₂ :=
  ha ▸ hb ▸ rfl

/-- Helper: cast a `DAGFregeProof` along an equality of formulas. -/
def dagProofCast {φ ψ : BForm} (h : φ = ψ) (π : DAGFregeProof φ) : DAGFregeProof ψ :=
  h ▸ π

/-- Helper: casting `DAGFregeProof` along an equality preserves `dagSize`. -/
theorem dagProof_cast_size {φ ψ : BForm} (h : φ = ψ) (π : DAGFregeProof φ) :
    (Eq.mp (congrArg DAGFregeProof h) π).dagSize = π.dagSize := by
  subst h; rfl

/-- Helper: casting `DAGFregeProof` along an equality preserves `dagMaxDepth`. -/
theorem dagProof_cast_depth {φ ψ : BForm} (h : φ = ψ) (π : DAGFregeProof φ) :
    (Eq.mp (congrArg DAGFregeProof h) π).dagMaxDepth = π.dagMaxDepth := by
  subst h; rfl

/-- Helper: `dagProofCast` preserves `dagSize`. -/
theorem dagProofCast_size {φ ψ : BForm} (h : φ = ψ) (π : DAGFregeProof φ) :
    (dagProofCast h π).dagSize = π.dagSize := by
  subst h; rfl

/-- Helper: `dagProofCast` preserves `dagMaxDepth`. -/
theorem dagProofCast_depth {φ ψ : BForm} (h : φ = ψ) (π : DAGFregeProof φ) :
    (dagProofCast h π).dagMaxDepth = π.dagMaxDepth := by
  subst h; rfl

/-! ## Section 3: Depth Bounds, `iteForm` Associativity, DAG Congruences, & Bonet–Buss Theorem 2.2 -/

/-- Depth bound for `tfLiftAndL`. -/
private theorem tfLiftAndL_depth {g a b : BForm} (r : BForm)
    (h : TreeFregeProof (.imp g (.imp a b))) :
    (tfLiftAndL r h).treeMaxDepth ≤
      max h.treeMaxDepth (max g.bDepth (max (max a.bDepth b.bDepth) r.bDepth) + 12) := by
  let D := max g.bDepth (max (max a.bDepth b.bDepth) r.bDepth)
  let M := max h.treeMaxDepth (D + 12)
  have hB : g.bDepth ≤ D ∧ a.bDepth ≤ D ∧ b.bDepth ≤ D ∧ r.bDepth ≤ D := by omega
  have hM : h.treeMaxDepth ≤ M ∧ D + 12 ≤ M := by omega
  have dEL := ax_d (.axAndEL g (.and a r)) (M := M) (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega)
  have dER := ax_d (.axAndER g (.and a r)) (M := M) (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega)
  have d_b := tfMP_d (tfSyl_d dEL hM.1 (by dsimp [BForm.bDepth]; omega))
    (tfSyl_d dER (ax_d (.axAndEL a r) (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
      (by dsimp [BForm.bDepth]; omega)) (by dsimp [BForm.bDepth]; omega)
  have d_r := tfSyl_d dER (ax_d (.axAndER a r) (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
    (by dsimp [BForm.bDepth]; omega)
  exact tfCurry_d (tfAndI_d d_b d_r (by dsimp [BForm.bDepth]; omega)) (by dsimp [BForm.bDepth]; omega)

/-- Depth bound for `tfLiftAndR`. -/
private theorem tfLiftAndR_depth {g a b : BForm} (l : BForm)
    (h : TreeFregeProof (.imp g (.imp a b))) :
    (tfLiftAndR l h).treeMaxDepth ≤
      max h.treeMaxDepth (max g.bDepth (max (max a.bDepth b.bDepth) l.bDepth) + 12) := by
  let D := max g.bDepth (max (max a.bDepth b.bDepth) l.bDepth)
  let M := max h.treeMaxDepth (D + 12)
  have hB : g.bDepth ≤ D ∧ a.bDepth ≤ D ∧ b.bDepth ≤ D ∧ l.bDepth ≤ D := by omega
  have hM : h.treeMaxDepth ≤ M ∧ D + 12 ≤ M := by omega
  have dEL := ax_d (.axAndEL g (.and l a)) (M := M) (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega)
  have dER := ax_d (.axAndER g (.and l a)) (M := M) (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega)
  have d_l := tfSyl_d dER (ax_d (.axAndEL l a) (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
    (by dsimp [BForm.bDepth]; omega)
  have d_b := tfMP_d (tfSyl_d dEL hM.1 (by dsimp [BForm.bDepth]; omega))
    (tfSyl_d dER (ax_d (.axAndER l a) (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
      (by dsimp [BForm.bDepth]; omega)) (by dsimp [BForm.bDepth]; omega)
  exact tfCurry_d (tfAndI_d d_l d_b (by dsimp [BForm.bDepth]; omega)) (by dsimp [BForm.bDepth]; omega)

/-- Depth bound for `tfLiftOrL`. -/
private theorem tfLiftOrL_depth {g a b : BForm} (r : BForm)
    (h : TreeFregeProof (.imp g (.imp a b))) :
    (tfLiftOrL r h).treeMaxDepth ≤
      max h.treeMaxDepth (max g.bDepth (max (max a.bDepth b.bDepth) r.bDepth) + 12) := by
  let D := max g.bDepth (max (max a.bDepth b.bDepth) r.bDepth)
  let M := max h.treeMaxDepth (D + 12)
  have hB : g.bDepth ≤ D ∧ a.bDepth ≤ D ∧ b.bDepth ≤ D ∧ r.bDepth ≤ D := by omega
  have hM : h.treeMaxDepth ≤ M ∧ D + 12 ≤ M := by omega
  have h1 := tfFlip_d (tfCurry_d (tfSyl_d (tfUncurry_d hM.1 (by omega))
    (ax_d (.axOrIL b r) (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
    (by dsimp [BForm.bDepth]; omega)) (by dsimp [BForm.bDepth]; omega)) (by dsimp [BForm.bDepth]; omega)
  have h2 := tfFlip_d (tfWeaken_d (a := g)
    (ax_d (.axOrIR b r) (M := M) (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
    (by dsimp [BForm.bDepth]; omega)) (by dsimp [BForm.bDepth]; omega)
  exact tfFlip_d (tfOrE_d h1 h2 (by dsimp [BForm.bDepth]; omega)) (by dsimp [BForm.bDepth]; omega)

/-- Depth bound for `tfLiftOrR`. -/
private theorem tfLiftOrR_depth {g a b : BForm} (l : BForm)
    (h : TreeFregeProof (.imp g (.imp a b))) :
    (tfLiftOrR l h).treeMaxDepth ≤
      max h.treeMaxDepth (max g.bDepth (max (max a.bDepth b.bDepth) l.bDepth) + 12) := by
  let D := max g.bDepth (max (max a.bDepth b.bDepth) l.bDepth)
  let M := max h.treeMaxDepth (D + 12)
  have hB : g.bDepth ≤ D ∧ a.bDepth ≤ D ∧ b.bDepth ≤ D ∧ l.bDepth ≤ D := by omega
  have hM : h.treeMaxDepth ≤ M ∧ D + 12 ≤ M := by omega
  have h1 := tfFlip_d (tfWeaken_d (a := g)
    (ax_d (.axOrIL l b) (M := M) (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
    (by dsimp [BForm.bDepth]; omega)) (by dsimp [BForm.bDepth]; omega)
  have h2 := tfFlip_d (tfCurry_d (tfSyl_d (tfUncurry_d hM.1 (by omega))
    (ax_d (.axOrIR l b) (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
    (by dsimp [BForm.bDepth]; omega)) (by dsimp [BForm.bDepth]; omega)) (by dsimp [BForm.bDepth]; omega)
  exact tfFlip_d (tfOrE_d h1 h2 (by dsimp [BForm.bDepth]; omega)) (by dsimp [BForm.bDepth]; omega)

/-- Depth bound for `tfLiftImpL`. -/
private theorem tfLiftImpL_depth {g a b : BForm} (r : BForm)
    (h : TreeFregeProof (.imp g (.imp b a))) :
    (tfLiftImpL r h).treeMaxDepth ≤
      max h.treeMaxDepth (max g.bDepth (max (max a.bDepth b.bDepth) r.bDepth) + 14) := by
  let D := max g.bDepth (max (max a.bDepth b.bDepth) r.bDepth)
  let M := max h.treeMaxDepth (D + 14)
  have hB : g.bDepth ≤ D ∧ a.bDepth ≤ D ∧ b.bDepth ≤ D ∧ r.bDepth ≤ D := by omega
  have hM : h.treeMaxDepth ≤ M ∧ D + 14 ≤ M := by omega
  have dEL : (TreeFregeProof.ax (.axAndEL (.and g (.imp a r)) b)).treeMaxDepth ≤ M := by
    dsimp [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth]; omega
  have d_g := tfSyl_d dEL (show (TreeFregeProof.ax (.axAndEL g (.imp a r))).treeMaxDepth ≤ M by
      dsimp [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth]; omega)
    (by dsimp [BForm.bDepth]; omega)
  have d_ar := tfSyl_d dEL (show (TreeFregeProof.ax (.axAndER g (.imp a r))).treeMaxDepth ≤ M by
      dsimp [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth]; omega)
    (by dsimp [BForm.bDepth]; omega)
  have d_a := tfMP_d (tfSyl_d d_g hM.1 (by dsimp [BForm.bDepth]; omega))
    (show (TreeFregeProof.ax (.axAndER (.and g (.imp a r)) b)).treeMaxDepth ≤ M by
      dsimp [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth]; omega)
    (by dsimp [BForm.bDepth]; omega)
  exact tfCurry_d (tfCurry_d (tfMP_d d_ar d_a (by dsimp [BForm.bDepth]; omega))
    (by dsimp [BForm.bDepth]; omega)) (by dsimp [BForm.bDepth]; omega)

/-- Depth bound for `tfLiftImpR`. -/
private theorem tfLiftImpR_depth {g a b : BForm} (l : BForm)
    (h : TreeFregeProof (.imp g (.imp a b))) :
    (tfLiftImpR l h).treeMaxDepth ≤
      max h.treeMaxDepth (max g.bDepth (max (max a.bDepth b.bDepth) l.bDepth) + 14) := by
  let D := max g.bDepth (max (max a.bDepth b.bDepth) l.bDepth)
  let M := max h.treeMaxDepth (D + 14)
  have hB : g.bDepth ≤ D ∧ a.bDepth ≤ D ∧ b.bDepth ≤ D ∧ l.bDepth ≤ D := by omega
  have hM : h.treeMaxDepth ≤ M ∧ D + 14 ≤ M := by omega
  have dEL : (TreeFregeProof.ax (.axAndEL (.and g (.imp l a)) l)).treeMaxDepth ≤ M := by
    dsimp [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth]; omega
  have d_g := tfSyl_d dEL (show (TreeFregeProof.ax (.axAndEL g (.imp l a))).treeMaxDepth ≤ M by
      dsimp [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth]; omega)
    (by dsimp [BForm.bDepth]; omega)
  have d_la := tfSyl_d dEL (show (TreeFregeProof.ax (.axAndER g (.imp l a))).treeMaxDepth ≤ M by
      dsimp [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth]; omega)
    (by dsimp [BForm.bDepth]; omega)
  have d_a := tfMP_d d_la (show (TreeFregeProof.ax (.axAndER (.and g (.imp l a)) l)).treeMaxDepth ≤ M by
      dsimp [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth]; omega)
    (by dsimp [BForm.bDepth]; omega)
  exact tfCurry_d (tfCurry_d (tfMP_d (tfSyl_d d_g hM.1 (by dsimp [BForm.bDepth]; omega)) d_a
    (by dsimp [BForm.bDepth]; omega)) (by dsimp [BForm.bDepth]; omega)) (by dsimp [BForm.bDepth]; omega)

attribute [irreducible] tfLiftAndL tfLiftAndR tfLiftOrL tfLiftOrR tfLiftImpL tfLiftImpR

/-- Depth bound for conditional implication composition `tfCompUnder`. -/
private theorem tfCompUnder_depth {ctx x y z : BForm}
    (p1 : TreeFregeProof (.imp ctx (.imp x y))) (p2 : TreeFregeProof (.imp ctx (.imp y z))) :
    (tfCurry (tfMP_under (tfSyl (.ax (.axAndEL ctx x)) p2)
      (tfMP_under (tfSyl (.ax (.axAndEL ctx x)) p1) (.ax (.axAndER ctx x))))).treeMaxDepth ≤
      max (max p1.treeMaxDepth p2.treeMaxDepth)
        (max (max ctx.bDepth x.bDepth) (max y.bDepth z.bDepth) + 12) :=
  tfCompUnder_d (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) (Nat.le_max_right _ _)
/-- Helper: under outer premise `g`, lift `u : UnderIff g a b` to `g → (iteForm a t₁ f₁ → iteForm b t₁ f₁)`. -/
private def tfIteCondLift {g a b t₁ f₁ : BForm} (u : UnderIff g a b) :
    TreeFregeProof (.imp g (.imp (iteForm a t₁ f₁) (iteForm b t₁ f₁))) :=
  let p1 := tfLiftOrL (.and (.neg a) f₁) (tfLiftAndL t₁ u.fwd)
  let p2 := tfLiftOrR (.and b t₁) (tfLiftAndL f₁ (tfLiftNeg u.bwd))
  tfCurry (tfMP_under (tfSyl (.ax (.axAndEL g (iteForm a t₁ f₁))) p2)
    (tfMP_under (tfSyl (.ax (.axAndEL g (iteForm a t₁ f₁))) p1)
      (.ax (.axAndER g (iteForm a t₁ f₁)))))

private theorem tfIteCondLift_bounds {g a b t₁ f₁ : BForm} (u : UnderIff g a b) :
    (tfIteCondLift (t₁ := t₁) (f₁ := f₁) u).treeSize ≤
      u.fwd.treeSize + u.bwd.treeSize +
        50000 * (g.bSize + a.bSize + b.bSize + t₁.bSize + f₁.bSize) + 90000 ∧
    (tfIteCondLift (t₁ := t₁) (f₁ := f₁) u).treeMaxDepth ≤
      max (max u.fwd.treeMaxDepth u.bwd.treeMaxDepth)
        (max g.bDepth (max (max a.bDepth b.bDepth) (max t₁.bDepth f₁.bDepth)) + 20) := by
  dsimp only [tfIteCondLift]
  let p1 := tfLiftOrL (.and (.neg a) f₁) (tfLiftAndL t₁ u.fwd)
  let p2 := tfLiftOrR (.and b t₁) (tfLiftAndL f₁ (tfLiftNeg u.bwd))
  constructor
  · let S := g.bSize + a.bSize + b.bSize + t₁.bSize + f₁.bSize
    have s1 : p1.treeSize ≤ u.fwd.treeSize + 20000 * S + 35000 := by
      have c1 := tfLiftOrL_size (.and (.neg a) f₁) (tfLiftAndL t₁ u.fwd)
      have c2 := tfLiftAndL_size t₁ u.fwd
      dsimp only [BForm.bSize] at c1 c2; exact Nat.le_trans c1 (by omega)
    have s2 : p2.treeSize ≤ u.bwd.treeSize + 25000 * S + 45000 := by
      have c1 := tfLiftOrR_size (.and b t₁) (tfLiftAndL f₁ (tfLiftNeg u.bwd))
      have c2 := tfLiftAndL_size f₁ (tfLiftNeg u.bwd)
      have c3 := (tfLiftNeg_bounds u.bwd).1
      dsimp only [BForm.bSize] at c1 c2 c3; clear s1; exact Nat.le_trans c1 (by omega)
    have hcomp := tfCompUnder_s p1 p2
    dsimp only [iteForm, BForm.bSize] at hcomp; exact Nat.le_trans hcomp (by omega)
  · let D := max g.bDepth (max (max a.bDepth b.bDepth) (max t₁.bDepth f₁.bDepth))
    let M := max (max u.fwd.treeMaxDepth u.bwd.treeMaxDepth) (D + 20)
    have hB : g.bDepth ≤ D ∧ a.bDepth ≤ D ∧ b.bDepth ≤ D ∧ t₁.bDepth ≤ D ∧ f₁.bDepth ≤ D := by omega
    have hM : u.fwd.treeMaxDepth ≤ M ∧ u.bwd.treeMaxDepth ≤ M ∧ D + 20 ≤ M := by omega
    have d1 : p1.treeMaxDepth ≤ M := Nat.le_trans (tfLiftOrL_depth _ _) (Nat.max_le.mpr
      ⟨Nat.le_trans (tfLiftAndL_depth _ _) (Nat.max_le.mpr ⟨hM.1, by omega⟩), by dsimp [BForm.bDepth]; omega⟩)
    have d2 : p2.treeMaxDepth ≤ M := Nat.le_trans (tfLiftOrR_depth _ _) (Nat.max_le.mpr
      ⟨Nat.le_trans (tfLiftAndL_depth _ _) (Nat.max_le.mpr
        ⟨Nat.le_trans (tfLiftNeg_bounds u.bwd).2 (Nat.max_le.mpr ⟨hM.2.1, by omega⟩),
         by dsimp [BForm.bDepth]; omega⟩), by dsimp [BForm.bDepth]; omega⟩)
    exact tfCompUnder_d d1 d2 (by dsimp [iteForm, BForm.bDepth]; omega)

attribute [irreducible] tfIteCondLift

/-- **Nested `iteForm` Associativity (`tfIteCompose`):**
`⊢ iteForm (iteForm c t₂ f₂) t₁ f₁ ↔ iteForm c (iteForm t₂ t₁ f₁) (iteForm f₂ t₁ f₁)`,
with linear tree size and constant `+ 36` depth overhead. -/
def tfIteCompose (c t₁ f₁ t₂ f₂ : BForm) :
    TreeFregeProof ((iteForm (iteForm c t₂ f₂) t₁ f₁).iff
      (iteForm c (iteForm t₂ t₁ f₁) (iteForm f₂ t₁ f₁))) :=
  tfIffIteOfCases
    (tfIteCondLift ⟨tfIteTrueFwd c t₂ f₂, tfIteTrueBwd c t₂ f₂⟩)
    (tfIteCondLift ⟨tfIteTrueBwd c t₂ f₂, tfIteTrueFwd c t₂ f₂⟩)
    (tfIteCondLift ⟨tfIteFalseFwd c t₂ f₂, tfIteFalseBwd c t₂ f₂⟩)
    (tfIteCondLift ⟨tfIteFalseBwd c t₂ f₂, tfIteFalseFwd c t₂ f₂⟩)

/-- Size and depth bounds for `tfIteCompose`. -/
theorem tfIteCompose_bounds (c t₁ f₁ t₂ f₂ : BForm) :
    (tfIteCompose c t₁ f₁ t₂ f₂).treeSize ≤
      1000000 * (c.bSize + t₁.bSize + f₁.bSize + t₂.bSize + f₂.bSize) + 2000000 ∧
    (tfIteCompose c t₁ f₁ t₂ f₂).treeMaxDepth ≤
      max c.bDepth (max (max t₁.bDepth f₁.bDepth) (max t₂.bDepth f₂.bDepth)) + 36 := by
  dsimp only [tfIteCompose]
  let pTF := tfIteCondLift (t₁ := t₁) (f₁ := f₁) ⟨tfIteTrueFwd c t₂ f₂, tfIteTrueBwd c t₂ f₂⟩
  let pTB := tfIteCondLift (t₁ := t₁) (f₁ := f₁) ⟨tfIteTrueBwd c t₂ f₂, tfIteTrueFwd c t₂ f₂⟩
  let pFF := tfIteCondLift (t₁ := t₁) (f₁ := f₁) ⟨tfIteFalseFwd c t₂ f₂, tfIteFalseBwd c t₂ f₂⟩
  let pFB := tfIteCondLift (t₁ := t₁) (f₁ := f₁) ⟨tfIteFalseBwd c t₂ f₂, tfIteFalseFwd c t₂ f₂⟩
  constructor
  · have h0 := tfIffIteOfCases_size pTF pTB pFF pFB
    let S := c.bSize + t₁.bSize + f₁.bSize + t₂.bSize + f₂.bSize
    have hi0 := bSize_iteForm c t₂ f₂; have hiA := bSize_iteForm (iteForm c t₂ f₂) t₁ f₁
    have hiB := bSize_iteForm t₂ t₁ f₁; have hiC := bSize_iteForm f₂ t₁ f₁
    have hcn : c.neg.bSize = c.bSize + 1 := rfl
    have h1 := (tfIteCondLift_bounds (t₁ := t₁) (f₁ := f₁) ⟨tfIteTrueFwd c t₂ f₂, tfIteTrueBwd c t₂ f₂⟩).1
    have h2 := (tfIteCondLift_bounds (t₁ := t₁) (f₁ := f₁) ⟨tfIteTrueBwd c t₂ f₂, tfIteTrueFwd c t₂ f₂⟩).1
    have h3 := (tfIteCondLift_bounds (t₁ := t₁) (f₁ := f₁) ⟨tfIteFalseFwd c t₂ f₂, tfIteFalseBwd c t₂ f₂⟩).1
    have h4 := (tfIteCondLift_bounds (t₁ := t₁) (f₁ := f₁) ⟨tfIteFalseBwd c t₂ f₂, tfIteFalseFwd c t₂ f₂⟩).1
    have h5 := tfIteTrueFwd_size c t₂ f₂; have h6 := tfIteTrueBwd_size c t₂ f₂
    have h7 := tfIteFalseFwd_size c t₂ f₂; have h8 := tfIteFalseBwd_size c t₂ f₂
    dsimp only at h1 h2 h3 h4
    have hx1 : pTF.treeSize ≤ 210000 * S + 360000 :=
      Nat.le_trans h1 (by clear h0 h2 h3 h4 h7 h8; omega)
    have hx2 : pTB.treeSize ≤ 210000 * S + 360000 :=
      Nat.le_trans h2 (by clear h0 h1 h3 h4 h7 h8; omega)
    have hx3 : pFF.treeSize ≤ 210000 * S + 360000 :=
      Nat.le_trans h3 (by clear h0 h1 h2 h4 h5 h6; omega)
    have hx4 : pFB.treeSize ≤ 210000 * S + 360000 :=
      Nat.le_trans h4 (by clear h0 h1 h2 h3 h5 h6; omega)
    clear h1 h2 h3 h4 h5 h6 h7 h8
    exact Nat.le_trans h0 (by omega)
  · let D := max c.bDepth (max (max t₁.bDepth f₁.bDepth) (max t₂.bDepth f₂.bDepth))
    have hB : c.bDepth ≤ D ∧ t₁.bDepth ≤ D ∧ f₁.bDepth ≤ D ∧ t₂.bDepth ≤ D ∧ f₂.bDepth ≤ D := by omega
    have hi2 : (iteForm c t₂ f₂).bDepth ≤ D + 3 := Nat.le_trans (bDepth_iteForm_le c t₂ f₂) (by omega)
    have dTF := tfIteTrueFwd_depth c t₂ f₂; have dTB := tfIteTrueBwd_depth c t₂ f₂
    have dFF := tfIteFalseFwd_depth c t₂ f₂; have dFB := tfIteFalseBwd_depth c t₂ f₂
    have h1 : pTF.treeMaxDepth ≤ D + 36 := Nat.le_trans (tfIteCondLift_bounds _).2 (by dsimp only; omega)
    have h2 : pTB.treeMaxDepth ≤ D + 36 := Nat.le_trans (tfIteCondLift_bounds _).2 (by dsimp only; omega)
    have h3 : pFF.treeMaxDepth ≤ D + 36 :=
      Nat.le_trans (tfIteCondLift_bounds _).2 (by dsimp only [BForm.bDepth]; omega)
    have h4 : pFB.treeMaxDepth ≤ D + 36 :=
      Nat.le_trans (tfIteCondLift_bounds _).2 (by dsimp only [BForm.bDepth]; omega)
    have hiA : (iteForm (iteForm c t₂ f₂) t₁ f₁).bDepth ≤ D + 6 := Nat.le_trans (bDepth_iteForm_le _ _ _) (by omega)
    have hiB : (iteForm t₂ t₁ f₁).bDepth ≤ D + 3 := Nat.le_trans (bDepth_iteForm_le _ _ _) (by omega)
    have hiC : (iteForm f₂ t₁ f₁).bDepth ≤ D + 3 := Nat.le_trans (bDepth_iteForm_le _ _ _) (by omega)
    exact Nat.le_trans (tfIffIteOfCases_depth pTF pTB pFF pFB)
      (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨h1, h2⟩, Nat.max_le.mpr ⟨h3, h4⟩⟩, by omega⟩)

attribute [irreducible] tfIteCompose
/-- Additive-size, `O(1)`-depth DAG congruence for negation. -/
def dagCongNeg {a b : BForm} (π : DAGFregeProof (a.iff b)) :
    DAGFregeProof (BForm.iff (.neg a) (.neg b)) :=
  dagApply1 (tfAndI_under (tfLiftNeg (.ax (.axAndER (.imp a b) (.imp b a))))
    (tfLiftNeg (.ax (.axAndEL (.imp a b) (.imp b a))))) π

/-- Size and depth bounds for `dagCongNeg`. -/
theorem dagCongNeg_bounds {a b : BForm} (π : DAGFregeProof (a.iff b)) :
    (dagCongNeg π).dagSize ≤ π.dagSize + 15000 * (a.bSize + b.bSize) + 25000 ∧
    (dagCongNeg π).dagMaxDepth ≤ max π.dagMaxDepth (max a.bDepth b.bDepth + 18) := by
  constructor
  · refine Nat.le_trans (Nat.le_of_eq (dagApply1_size _ π)) ?_
    have h0 := tfAndI_under_size (tfLiftNeg (.ax (.axAndER (.imp a b) (.imp b a))))
      (tfLiftNeg (.ax (.axAndEL (.imp a b) (.imp b a))))
    have h1 := (tfLiftNeg_bounds (.ax (.axAndER (.imp a b) (.imp b a)))).1
    have h2 := (tfLiftNeg_bounds (.ax (.axAndEL (.imp a b) (.imp b a)))).1
    dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.iff, BForm.bSize] at h0 h1 h2 ⊢
    omega
  · refine Nat.le_trans (Nat.le_of_eq (dagApply1_depth _ π)) ?_
    let D := max a.bDepth b.bDepth; let M := max π.dagMaxDepth (D + 18)
    have hB : a.bDepth ≤ D ∧ b.bDepth ≤ D := by omega
    have hM : π.dagMaxDepth ≤ M ∧ D + 18 ≤ M := by omega
    have d1 : (tfLiftNeg (.ax (.axAndER (.imp a b) (.imp b a)))).treeMaxDepth ≤ M :=
      Nat.le_trans (tfLiftNeg_bounds _).2
        (by dsimp [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.iff, BForm.bDepth]; omega)
    have d2 : (tfLiftNeg (.ax (.axAndEL (.imp a b) (.imp b a)))).treeMaxDepth ≤ M :=
      Nat.le_trans (tfLiftNeg_bounds _).2
        (by dsimp [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.iff, BForm.bDepth]; omega)
    have d0 := tfAndI_d d1 d2 (by dsimp [BForm.iff, BForm.bDepth]; omega)
    exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨d0, hM.1⟩, by dsimp [BForm.iff, BForm.bDepth]; omega⟩
/-- Additive-size, `O(1)`-depth DAG congruence for binary connectives via 2-premise curried proof. -/
private def tfCongBinAx (op : BForm → BForm → BForm)
    (liftL : ∀ {g x y : BForm} (r : BForm), UnderIff g x y → UnderIff g (op x r) (op y r))
    (liftR : ∀ {g x y : BForm} (l : BForm), UnderIff g x y → UnderIff g (op l x) (op l y))
    (a₁ a₂ b₁ b₂ : BForm) :
    TreeFregeProof (.imp (a₁.iff a₂) (.imp (b₁.iff b₂) ((op a₁ b₁).iff (op a₂ b₂)))) :=
  let ctx := BForm.and (a₁.iff a₂) (b₁.iff b₂)
  let uA : UnderIff ctx a₁ a₂ :=
    ⟨tfSyl (.ax (.axAndEL _ _)) (.ax (.axAndEL _ _)),
     tfSyl (.ax (.axAndEL _ _)) (.ax (.axAndER _ _))⟩
  let uB : UnderIff ctx b₁ b₂ :=
    ⟨tfSyl (.ax (.axAndER _ _)) (.ax (.axAndEL _ _)),
     tfSyl (.ax (.axAndER _ _)) (.ax (.axAndER _ _))⟩
  let p1 := liftL b₁ uA
  let p2 := liftR a₂ uB
  let fwd := tfCurry (tfMP_under (tfSyl (.ax (.axAndEL ctx _)) p2.fwd)
    (tfMP_under (tfSyl (.ax (.axAndEL ctx _)) p1.fwd) (.ax (.axAndER ctx _))))
  let bwd := tfCurry (tfMP_under (tfSyl (.ax (.axAndEL ctx _)) p1.bwd)
    (tfMP_under (tfSyl (.ax (.axAndEL ctx _)) p2.bwd) (.ax (.axAndER ctx _))))
  tfCurry (tfAndI_under fwd bwd)

/-- Additive-size, `O(1)`-depth DAG congruence for conjunction. -/
def dagCongAnd {a₁ a₂ b₁ b₂ : BForm}
    (πa : DAGFregeProof (a₁.iff a₂)) (πb : DAGFregeProof (b₁.iff b₂)) :
    DAGFregeProof (BForm.iff (.and a₁ b₁) (.and a₂ b₂)) :=
  dagApply2 (tfCongBinAx BForm.and (fun r u => ⟨tfLiftAndL r u.fwd, tfLiftAndL r u.bwd⟩)
    (fun l u => ⟨tfLiftAndR l u.fwd, tfLiftAndR l u.bwd⟩) a₁ a₂ b₁ b₂) πa πb

/-- Additive-size, `O(1)`-depth DAG congruence for disjunction. -/
def dagCongOr {a₁ a₂ b₁ b₂ : BForm}
    (πa : DAGFregeProof (a₁.iff a₂)) (πb : DAGFregeProof (b₁.iff b₂)) :
    DAGFregeProof (BForm.iff (.or a₁ b₁) (.or a₂ b₂)) :=
  dagApply2 (tfCongBinAx BForm.or (fun r u => ⟨tfLiftOrL r u.fwd, tfLiftOrL r u.bwd⟩)
    (fun l u => ⟨tfLiftOrR l u.fwd, tfLiftOrR l u.bwd⟩) a₁ a₂ b₁ b₂) πa πb

/-- Additive-size, `O(1)`-depth DAG congruence for implication. -/
def dagCongImp {a₁ a₂ b₁ b₂ : BForm}
    (πa : DAGFregeProof (a₁.iff a₂)) (πb : DAGFregeProof (b₁.iff b₂)) :
    DAGFregeProof (BForm.iff (.imp a₁ b₁) (.imp a₂ b₂)) :=
  dagApply2 (tfCongBinAx BForm.imp (fun r u => ⟨tfLiftImpL r u.bwd, tfLiftImpL r u.fwd⟩)
    (fun l u => ⟨tfLiftImpR l u.fwd, tfLiftImpR l u.bwd⟩) a₁ a₂ b₁ b₂) πa πb

/-- Generic size/depth bound for `tfCongBinAx` whenever the two lifts have linear size and `+ 14` depth. -/
private theorem tfCongBinAx_bounds (op : BForm → BForm → BForm)
    (hopSz : ∀ x y, (op x y).bSize = x.bSize + y.bSize + 1)
    (hopD : ∀ x y, (op x y).bDepth = max x.bDepth y.bDepth + 1)
    (liftL : ∀ {g x y : BForm} (r : BForm), UnderIff g x y → UnderIff g (op x r) (op y r))
    (liftR : ∀ {g x y : BForm} (l : BForm), UnderIff g x y → UnderIff g (op l x) (op l y))
    (hLSz : ∀ {g x y : BForm} (r : BForm) (u : UnderIff g x y),
      (liftL r u).fwd.treeSize ≤
        u.fwd.treeSize + u.bwd.treeSize + 3500 * (g.bSize + x.bSize + y.bSize + r.bSize) + 5500 ∧
      (liftL r u).bwd.treeSize ≤
        u.fwd.treeSize + u.bwd.treeSize + 3500 * (g.bSize + x.bSize + y.bSize + r.bSize) + 5500)
    (hRSz : ∀ {g x y : BForm} (l : BForm) (u : UnderIff g x y),
      (liftR l u).fwd.treeSize ≤
        u.fwd.treeSize + u.bwd.treeSize + 3500 * (g.bSize + x.bSize + y.bSize + l.bSize) + 5500 ∧
      (liftR l u).bwd.treeSize ≤
        u.fwd.treeSize + u.bwd.treeSize + 3500 * (g.bSize + x.bSize + y.bSize + l.bSize) + 5500)
    (hLD : ∀ {g x y : BForm} (r : BForm) (u : UnderIff g x y),
      (liftL r u).fwd.treeMaxDepth ≤ max (max u.fwd.treeMaxDepth u.bwd.treeMaxDepth)
        (max g.bDepth (max (max x.bDepth y.bDepth) r.bDepth) + 14) ∧
      (liftL r u).bwd.treeMaxDepth ≤ max (max u.fwd.treeMaxDepth u.bwd.treeMaxDepth)
        (max g.bDepth (max (max x.bDepth y.bDepth) r.bDepth) + 14))
    (hRD : ∀ {g x y : BForm} (l : BForm) (u : UnderIff g x y),
      (liftR l u).fwd.treeMaxDepth ≤ max (max u.fwd.treeMaxDepth u.bwd.treeMaxDepth)
        (max g.bDepth (max (max x.bDepth y.bDepth) l.bDepth) + 14) ∧
      (liftR l u).bwd.treeMaxDepth ≤ max (max u.fwd.treeMaxDepth u.bwd.treeMaxDepth)
        (max g.bDepth (max (max x.bDepth y.bDepth) l.bDepth) + 14))
    (a₁ a₂ b₁ b₂ : BForm) :
    (tfCongBinAx op liftL liftR a₁ a₂ b₁ b₂).treeSize ≤
      100000 * (a₁.bSize + a₂.bSize + b₁.bSize + b₂.bSize) + 150000 ∧
    (tfCongBinAx op liftL liftR a₁ a₂ b₁ b₂).treeMaxDepth ≤
      max (max a₁.bDepth a₂.bDepth) (max b₁.bDepth b₂.bDepth) + 25 := by
  dsimp only [tfCongBinAx]
  let ctx := BForm.and (a₁.iff a₂) (b₁.iff b₂)
  let uA : UnderIff ctx a₁ a₂ :=
    ⟨tfSyl (.ax (.axAndEL (a₁.iff a₂) (b₁.iff b₂))) (.ax (.axAndEL (.imp a₁ a₂) (.imp a₂ a₁))),
     tfSyl (.ax (.axAndEL (a₁.iff a₂) (b₁.iff b₂))) (.ax (.axAndER (.imp a₁ a₂) (.imp a₂ a₁)))⟩
  let uB : UnderIff ctx b₁ b₂ :=
    ⟨tfSyl (.ax (.axAndER (a₁.iff a₂) (b₁.iff b₂))) (.ax (.axAndEL (.imp b₁ b₂) (.imp b₂ b₁))),
     tfSyl (.ax (.axAndER (a₁.iff a₂) (b₁.iff b₂))) (.ax (.axAndER (.imp b₁ b₂) (.imp b₂ b₁)))⟩
  let p1 := liftL b₁ uA; let p2 := liftR a₂ uB
  let fwd := tfCurry (tfMP_under (tfSyl (.ax (.axAndEL ctx _)) p2.fwd)
    (tfMP_under (tfSyl (.ax (.axAndEL ctx _)) p1.fwd) (.ax (.axAndER ctx _))))
  let bwd := tfCurry (tfMP_under (tfSyl (.ax (.axAndEL ctx _)) p1.bwd)
    (tfMP_under (tfSyl (.ax (.axAndEL ctx _)) p2.bwd) (.ax (.axAndER ctx _))))
  constructor
  · let S := a₁.bSize + a₂.bSize + b₁.bSize + b₂.bSize
    have hctx : ctx.bSize = 2 * S + 7 := by dsimp only [ctx, S, BForm.iff, BForm.bSize]; omega
    have suA : uA.fwd.treeSize + uA.bwd.treeSize ≤ 1000 * S + 1500 := by
      have c1 := tfSyl_size (.ax (.axAndEL (a₁.iff a₂) (b₁.iff b₂))) (.ax (.axAndEL (.imp a₁ a₂) (.imp a₂ a₁)))
      have c2 := tfSyl_size (.ax (.axAndEL (a₁.iff a₂) (b₁.iff b₂))) (.ax (.axAndER (.imp a₁ a₂) (.imp a₂ a₁)))
      refine Nat.le_trans (Nat.add_le_add c1 c2) ?_
      dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.iff, BForm.bSize]; omega
    have suB : uB.fwd.treeSize + uB.bwd.treeSize ≤ 1000 * S + 1500 := by
      have c1 := tfSyl_size (.ax (.axAndER (a₁.iff a₂) (b₁.iff b₂))) (.ax (.axAndEL (.imp b₁ b₂) (.imp b₂ b₁)))
      have c2 := tfSyl_size (.ax (.axAndER (a₁.iff a₂) (b₁.iff b₂))) (.ax (.axAndER (.imp b₁ b₂) (.imp b₂ b₁)))
      refine Nat.le_trans (Nat.add_le_add c1 c2) ?_
      dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.iff, BForm.bSize]; omega
    have hL := hLSz b₁ uA; have hR := hRSz a₂ uB
    rw [hctx] at hL hR
    have hp1f : p1.fwd.treeSize ≤ 12000 * S + 32000 := by
      have := hL.1; dsimp only [p1]; clear hL hR suB; omega
    have hp1b : p1.bwd.treeSize ≤ 12000 * S + 32000 := by
      have := hL.2; dsimp only [p1]; clear hL hR suB; omega
    have hp2f : p2.fwd.treeSize ≤ 12000 * S + 32000 := by
      have := hR.1; dsimp only [p2]; clear hL hR suA; omega
    have hp2b : p2.bwd.treeSize ≤ 12000 * S + 32000 := by
      have := hR.2; dsimp only [p2]; clear hL hR suA; omega
    have hf := tfCompUnder_s p1.fwd p2.fwd; have hb := tfCompUnder_s p2.bwd p1.bwd
    rw [hctx, hopSz, hopSz, hopSz] at hf hb
    have hfw : fwd.treeSize ≤ 25000 * S + 68000 := by
      dsimp only [fwd]; clear hb suA suB hL hR hp1b hp2b; omega
    have hbw : bwd.treeSize ≤ 25000 * S + 68000 := by
      dsimp only [bwd]; clear hf suA suB hL hR hp1f hp2f; omega
    have s2 := tfAndI_under_size fwd bwd
    have s1 := tfCurry_size (tfAndI_under fwd bwd)
    rw [BForm.bSize_iff, BForm.bSize_iff] at s1
    rw [hctx] at s2; dsimp only [BForm.bSize] at s1 s2; rw [hopSz, hopSz] at s1 s2
    clear suA suB hL hR hp1f hp1b hp2f hp2b hf hb hctx
    exact Nat.le_trans s1 (by omega)
  · let D := max (max a₁.bDepth a₂.bDepth) (max b₁.bDepth b₂.bDepth)
    have hB : a₁.bDepth ≤ D ∧ a₂.bDepth ≤ D ∧ b₁.bDepth ≤ D ∧ b₂.bDepth ≤ D := by omega
    have hctx : ctx.bDepth ≤ D + 3 := by dsimp [ctx, BForm.iff, BForm.bDepth]; omega
    have axL := ax_d (.axAndEL (a₁.iff a₂) (b₁.iff b₂)) (M := D + 8)
      (by dsimp [FregeAxiom.formula, BForm.iff, BForm.bDepth]; omega)
    have axR := ax_d (.axAndER (a₁.iff a₂) (b₁.iff b₂)) (M := D + 8)
      (by dsimp [FregeAxiom.formula, BForm.iff, BForm.bDepth]; omega)
    have duA1 : uA.fwd.treeMaxDepth ≤ D + 8 := tfSyl_d axL
      (ax_d (.axAndEL (.imp a₁ a₂) (.imp a₂ a₁)) (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
      (by dsimp [ctx, BForm.iff, BForm.bDepth]; omega)
    have duA2 : uA.bwd.treeMaxDepth ≤ D + 8 := tfSyl_d axL
      (ax_d (.axAndER (.imp a₁ a₂) (.imp a₂ a₁)) (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
      (by dsimp [ctx, BForm.iff, BForm.bDepth]; omega)
    have duB1 : uB.fwd.treeMaxDepth ≤ D + 8 := tfSyl_d axR
      (ax_d (.axAndEL (.imp b₁ b₂) (.imp b₂ b₁)) (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
      (by dsimp [ctx, BForm.iff, BForm.bDepth]; omega)
    have duB2 : uB.bwd.treeMaxDepth ≤ D + 8 := tfSyl_d axR
      (ax_d (.axAndER (.imp b₁ b₂) (.imp b₂ b₁)) (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
      (by dsimp [ctx, BForm.iff, BForm.bDepth]; omega)
    have dp1f : p1.fwd.treeMaxDepth ≤ D + 17 := Nat.le_trans (hLD b₁ uA).1 (by omega)
    have dp1b : p1.bwd.treeMaxDepth ≤ D + 17 := Nat.le_trans (hLD b₁ uA).2 (by omega)
    have dp2f : p2.fwd.treeMaxDepth ≤ D + 17 := Nat.le_trans (hRD a₂ uB).1 (by omega)
    have dp2b : p2.bwd.treeMaxDepth ≤ D + 17 := Nat.le_trans (hRD a₂ uB).2 (by omega)
    have o1 := hopD a₁ b₁; have o2 := hopD a₂ b₁; have o3 := hopD a₂ b₂
    clear axL axR duA1 duA2 duB1 duB2
    have df := tfCompUnder_d (M := D + 25) (Nat.le_trans dp1f (by omega)) (Nat.le_trans dp2f (by omega))
      (by clear dp1f dp1b dp2f dp2b; rw [o1, o2, o3]; omega)
    have db := tfCompUnder_d (M := D + 25) (Nat.le_trans dp2b (by omega)) (Nat.le_trans dp1b (by omega))
      (by clear dp1f dp1b dp2f dp2b; rw [o1, o2, o3]; omega)
    clear dp1f dp1b dp2f dp2b
    exact tfCurry_d (tfAndI_d df db (by clear df db; dsimp only [BForm.iff, BForm.bDepth]; rw [o1, o3]; omega))
      (by clear df db; dsimp only [BForm.iff, BForm.bDepth]; rw [o1, o3]; omega)

private theorem dagCongBin_finish {op : BForm → BForm → BForm} {a₁ a₂ b₁ b₂ : BForm}
    (hopSz : ∀ x y, (op x y).bSize = x.bSize + y.bSize + 1)
    (hopD : ∀ x y, (op x y).bDepth = max x.bDepth y.bDepth + 1)
    (p : TreeFregeProof (.imp (a₁.iff a₂) (.imp (b₁.iff b₂) ((op a₁ b₁).iff (op a₂ b₂)))))
    (hp : p.treeSize ≤ 100000 * (a₁.bSize + a₂.bSize + b₁.bSize + b₂.bSize) + 150000 ∧
          p.treeMaxDepth ≤ max (max a₁.bDepth a₂.bDepth) (max b₁.bDepth b₂.bDepth) + 25)
    (πa : DAGFregeProof (a₁.iff a₂)) (πb : DAGFregeProof (b₁.iff b₂)) :
    (dagApply2 p πa πb).dagSize ≤
      πa.dagSize + πb.dagSize + 100100 * (a₁.bSize + a₂.bSize + b₁.bSize + b₂.bSize) + 150100 ∧
    (dagApply2 p πa πb).dagMaxDepth ≤
      max (max πa.dagMaxDepth πb.dagMaxDepth)
        (max (max a₁.bDepth a₂.bDepth) (max b₁.bDepth b₂.bDepth) + 25) := by
  constructor
  · have hds := dagApply2_size p πa πb
    rw [BForm.bSize_iff, BForm.bSize_iff, hopSz, hopSz] at hds; have := hp.1; omega
  · have hpd := hp.2; have o1 := hopD a₁ b₁; have o2 := hopD a₂ b₂
    have hsub : max (b₁.iff b₂).bDepth ((op a₁ b₁).iff (op a₂ b₂)).bDepth + 1 ≤
        max (max a₁.bDepth a₂.bDepth) (max b₁.bDepth b₂.bDepth) + 25 := by
      dsimp only [BForm.iff, BForm.bDepth]; rw [o1, o2]; omega
    exact Nat.le_trans (dagApply2_depth p πa πb) (Nat.max_le.mpr ⟨Nat.max_le.mpr
      ⟨Nat.le_trans hpd (Nat.le_max_right _ _), Nat.le_max_left _ _⟩, Nat.le_trans hsub (Nat.le_max_right _ _)⟩)

/-- Size and depth bounds for `dagCongAnd`. -/
theorem dagCongAnd_bounds {a₁ a₂ b₁ b₂ : BForm}
    (πa : DAGFregeProof (a₁.iff a₂)) (πb : DAGFregeProof (b₁.iff b₂)) :
    (dagCongAnd πa πb).dagSize ≤
      πa.dagSize + πb.dagSize + 100100 * (a₁.bSize + a₂.bSize + b₁.bSize + b₂.bSize) + 150100 ∧
    (dagCongAnd πa πb).dagMaxDepth ≤
      max (max πa.dagMaxDepth πb.dagMaxDepth)
        (max (max a₁.bDepth a₂.bDepth) (max b₁.bDepth b₂.bDepth) + 25) :=
  dagCongBin_finish (fun _ _ => rfl) (fun _ _ => rfl) _
    (tfCongBinAx_bounds BForm.and (fun _ _ => rfl) (fun _ _ => rfl)
      (fun r u => ⟨tfLiftAndL r u.fwd, tfLiftAndL r u.bwd⟩)
      (fun l u => ⟨tfLiftAndR l u.fwd, tfLiftAndR l u.bwd⟩)
      (fun r u => ⟨lS (by decide) (by decide) (Nat.le_add_right _ _) rfl (tfLiftAndL_size r u.fwd),
        lS (by decide) (by decide) (Nat.le_add_left _ _) add_sw (tfLiftAndL_size r u.bwd)⟩)
      (fun l u => ⟨lS (by decide) (by decide) (Nat.le_add_right _ _) rfl (tfLiftAndR_size l u.fwd),
        lS (by decide) (by decide) (Nat.le_add_left _ _) add_sw (tfLiftAndR_size l u.bwd)⟩)
      (fun r u => ⟨lD (by decide) (Nat.le_max_left _ _) rfl (tfLiftAndL_depth r u.fwd),
        lD (by decide) (Nat.le_max_right _ _) max_sw (tfLiftAndL_depth r u.bwd)⟩)
      (fun l u => ⟨lD (by decide) (Nat.le_max_left _ _) rfl (tfLiftAndR_depth l u.fwd),
        lD (by decide) (Nat.le_max_right _ _) max_sw (tfLiftAndR_depth l u.bwd)⟩)
      a₁ a₂ b₁ b₂) πa πb

/-- Size and depth bounds for `dagCongOr`. -/
theorem dagCongOr_bounds {a₁ a₂ b₁ b₂ : BForm}
    (πa : DAGFregeProof (a₁.iff a₂)) (πb : DAGFregeProof (b₁.iff b₂)) :
    (dagCongOr πa πb).dagSize ≤
      πa.dagSize + πb.dagSize + 100100 * (a₁.bSize + a₂.bSize + b₁.bSize + b₂.bSize) + 150100 ∧
    (dagCongOr πa πb).dagMaxDepth ≤
      max (max πa.dagMaxDepth πb.dagMaxDepth)
        (max (max a₁.bDepth a₂.bDepth) (max b₁.bDepth b₂.bDepth) + 25) :=
  dagCongBin_finish (fun _ _ => rfl) (fun _ _ => rfl) _
    (tfCongBinAx_bounds BForm.or (fun _ _ => rfl) (fun _ _ => rfl)
      (fun r u => ⟨tfLiftOrL r u.fwd, tfLiftOrL r u.bwd⟩)
      (fun l u => ⟨tfLiftOrR l u.fwd, tfLiftOrR l u.bwd⟩)
      (fun r u => ⟨lS (Nat.le_refl _) (Nat.le_refl _) (Nat.le_add_right _ _) rfl (tfLiftOrL_size r u.fwd),
        lS (Nat.le_refl _) (Nat.le_refl _) (Nat.le_add_left _ _) add_sw (tfLiftOrL_size r u.bwd)⟩)
      (fun l u => ⟨lS (Nat.le_refl _) (Nat.le_refl _) (Nat.le_add_right _ _) rfl (tfLiftOrR_size l u.fwd),
        lS (Nat.le_refl _) (Nat.le_refl _) (Nat.le_add_left _ _) add_sw (tfLiftOrR_size l u.bwd)⟩)
      (fun r u => ⟨lD (by decide) (Nat.le_max_left _ _) rfl (tfLiftOrL_depth r u.fwd),
        lD (by decide) (Nat.le_max_right _ _) max_sw (tfLiftOrL_depth r u.bwd)⟩)
      (fun l u => ⟨lD (by decide) (Nat.le_max_left _ _) rfl (tfLiftOrR_depth l u.fwd),
        lD (by decide) (Nat.le_max_right _ _) max_sw (tfLiftOrR_depth l u.bwd)⟩)
      a₁ a₂ b₁ b₂) πa πb

/-- Size and depth bounds for `dagCongImp`. -/
theorem dagCongImp_bounds {a₁ a₂ b₁ b₂ : BForm}
    (πa : DAGFregeProof (a₁.iff a₂)) (πb : DAGFregeProof (b₁.iff b₂)) :
    (dagCongImp πa πb).dagSize ≤
      πa.dagSize + πb.dagSize + 100100 * (a₁.bSize + a₂.bSize + b₁.bSize + b₂.bSize) + 150100 ∧
    (dagCongImp πa πb).dagMaxDepth ≤
      max (max πa.dagMaxDepth πb.dagMaxDepth)
        (max (max a₁.bDepth a₂.bDepth) (max b₁.bDepth b₂.bDepth) + 25) :=
  dagCongBin_finish (fun _ _ => rfl) (fun _ _ => rfl) _
    (tfCongBinAx_bounds BForm.imp (fun _ _ => rfl) (fun _ _ => rfl)
      (fun r u => ⟨tfLiftImpL r u.bwd, tfLiftImpL r u.fwd⟩)
      (fun l u => ⟨tfLiftImpR l u.fwd, tfLiftImpR l u.bwd⟩)
      (fun r u => ⟨lS (by decide) (by decide) (Nat.le_add_left _ _) rfl (tfLiftImpL_size r u.bwd),
        lS (by decide) (by decide) (Nat.le_add_right _ _) add_sw (tfLiftImpL_size r u.fwd)⟩)
      (fun l u => ⟨lS (by decide) (by decide) (Nat.le_add_right _ _) rfl (tfLiftImpR_size l u.fwd),
        lS (by decide) (by decide) (Nat.le_add_left _ _) add_sw (tfLiftImpR_size l u.bwd)⟩)
      (fun r u => ⟨lD (Nat.le_refl _) (Nat.le_max_right _ _) rfl (tfLiftImpL_depth r u.bwd),
        lD (Nat.le_refl _) (Nat.le_max_left _ _) max_sw (tfLiftImpL_depth r u.fwd)⟩)
      (fun l u => ⟨lD (Nat.le_refl _) (Nat.le_max_left _ _) rfl (tfLiftImpR_depth l u.fwd),
        lD (Nat.le_refl _) (Nat.le_max_right _ _) max_sw (tfLiftImpR_depth l u.bwd)⟩)
      a₁ a₂ b₁ b₂) πa πb
attribute [irreducible] dagCongNeg dagCongAnd dagCongOr dagCongImp

/-- Depth bound for `dagCongIte` via direct composition of `dagCongOr`, `dagCongAnd`, `dagCongNeg`. -/
def dagCongIteBal {c₁ c₂ t₁ t₂ f₁ f₂ : BForm}
    (πc : DAGFregeProof (c₁.iff c₂))
    (πt : DAGFregeProof (t₁.iff t₂))
    (πf : DAGFregeProof (f₁.iff f₂)) :
    DAGFregeProof ((iteForm c₁ t₁ f₁).iff (iteForm c₂ t₂ f₂)) :=
  dagCongOr (dagCongAnd πc πt) (dagCongAnd (dagCongNeg πc) πf)

/-- Size and depth bounds for `dagCongIteBal` (used in `O(log S)`-depth `dyadicBal` proofs). -/
theorem dagCongIteBal_bounds {c₁ c₂ t₁ t₂ f₁ f₂ : BForm}
    (πc : DAGFregeProof (c₁.iff c₂))
    (πt : DAGFregeProof (t₁.iff t₂))
    (πf : DAGFregeProof (f₁.iff f₂)) :
    (dagCongIteBal πc πt πf).dagSize ≤
      2 * πc.dagSize + πt.dagSize + πf.dagSize +
        800000 * (c₁.bSize + c₂.bSize + t₁.bSize + t₂.bSize + f₁.bSize + f₂.bSize) + 1500000 ∧
    (dagCongIteBal πc πt πf).dagMaxDepth ≤
      max (max πc.dagMaxDepth (max πt.dagMaxDepth πf.dagMaxDepth))
        (max (max c₁.bDepth c₂.bDepth)
          (max (max t₁.bDepth t₂.bDepth) (max f₁.bDepth f₂.bDepth)) + 28) := by
  dsimp only [dagCongIteBal]
  have hn := dagCongNeg_bounds πc
  have ha1 := dagCongAnd_bounds πc πt
  have ha2 := dagCongAnd_bounds (dagCongNeg πc) πf
  have ho := dagCongOr_bounds (dagCongAnd πc πt) (dagCongAnd (dagCongNeg πc) πf)
  constructor
  · have h0 := ho.1; have h1 := hn.1; have h2 := ha1.1; have h3 := ha2.1
    have ha2' : (dagCongAnd (dagCongNeg πc) πf).dagSize ≤
        πc.dagSize + πf.dagSize + 120000 * (c₁.bSize + c₂.bSize + f₁.bSize + f₂.bSize) + 400000 := by
      clear ha1 ho h0 h2; dsimp only [BForm.bSize] at h1 h3; omega
    clear hn ha1 ha2 ho h1 h3
    dsimp only [BForm.bSize] at h0 h2; exact Nat.le_trans h0 (by omega)
  · let D := max (max c₁.bDepth c₂.bDepth) (max (max t₁.bDepth t₂.bDepth) (max f₁.bDepth f₂.bDepth))
    let M := max (max πc.dagMaxDepth (max πt.dagMaxDepth πf.dagMaxDepth)) (D + 28)
    have hB : c₁.bDepth ≤ D ∧ c₂.bDepth ≤ D ∧ t₁.bDepth ≤ D ∧ t₂.bDepth ≤ D ∧
        f₁.bDepth ≤ D ∧ f₂.bDepth ≤ D := by omega
    have hM : πc.dagMaxDepth ≤ M ∧ πt.dagMaxDepth ≤ M ∧ πf.dagMaxDepth ≤ M ∧ D + 28 ≤ M := by omega
    have dn : (dagCongNeg πc).dagMaxDepth ≤ M := by
      have := hn.2; clear hn ha1 ha2 ho; exact Nat.le_trans this (Nat.max_le.mpr ⟨hM.1, by omega⟩)
    have d1 : (dagCongAnd πc πt).dagMaxDepth ≤ M := by
      have := ha1.2; clear hn ha1 ha2 ho
      exact Nat.le_trans this (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hM.1, hM.2.1⟩, by omega⟩)
    have d2 : (dagCongAnd (dagCongNeg πc) πf).dagMaxDepth ≤ M := by
      have := ha2.2; clear hn ha1 ha2 ho
      exact Nat.le_trans this (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨dn, hM.2.2.1⟩, by dsimp only [BForm.bDepth]; omega⟩)
    have hho := ho.2; clear hn ha1 ha2 ho
    exact Nat.le_trans hho (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨d1, d2⟩, by dsimp only [BForm.bDepth]; omega⟩)
attribute [irreducible] dagCongIteBal

/-- **Bonet–Buss (1994) Theorem 2.2 (`frege_proves_spiraBalance_iff`):**
Constructively builds a `DAGFregeProof` of `φ ↔ spiraBalance φ` for every formula `φ`. -/
def frege_proves_spiraBalance_iff (φ : BForm) : DAGFregeProof (φ.iff (spiraBalance φ)) :=
  if h5 : 5 ≤ φ.bSize then
    let res := findCentroid φ
    have : res.2.bSize < φ.bSize := (findCentroid_spec φ h5).2.2.2.2.1
    have : (res.1.fill .top).bSize < φ.bSize := (findCentroid_spec φ h5).2.2.2.2.2.1
    have : (res.1.fill .bot).bSize < φ.bSize := (findCentroid_spec φ h5).2.2.2.2.2.2.1
    let pψ := frege_proves_spiraBalance_iff res.2
    let pT := frege_proves_spiraBalance_iff (res.1.fill .top)
    let pF := frege_proves_spiraBalance_iff (res.1.fill .bot)
    let pSh : DAGFregeProof ((res.1.fill res.2).iff
        (iteForm res.2 (res.1.fill .top) (res.1.fill .bot))) :=
      dagOfTree (frege_ctx_shannon res.1 res.2)
    let pAll := dagIffTrans pSh (dagCongIteBal pψ pT pF)
    have heq1 : res.1.fill res.2 = φ := (findCentroid_spec φ h5).1
    have heq2 : iteForm (spiraBalance res.2) (spiraBalance (res.1.fill .top))
        (spiraBalance (res.1.fill .bot)) = spiraBalance φ :=
      (spiraBalance_of_ge_five h5).symm
    dagProofCast (congrArg2 BForm.iff heq1 heq2) pAll
  else
    dagProofCast (congrArg (BForm.iff φ) (spiraBalance_of_lt_five (by omega)).symm)
      (dagIffRefl φ)
termination_by φ.bSize

private theorem spira_rec_arith
    {ψsz subSz tSz fSz pSub pT pF tr cg sh spSub spT spF cw ite1 ite2 K4 pow2 sub4 T4 F4 : Nat}
    (hpow2 : pow2 ≤ 9 * K4) (hsub4 : sub4 ≤ 81 * K4) (hT4 : T4 ≤ 81 * K4) (hF4 : F4 ≤ 81 * K4)
    (hlinK : ψsz ≤ 3 * K4) (hr1 : 81 * pSub ≤ 16 * 10 ^ 10 * K4)
    (hr2 : 81 * pT ≤ 16 * 10 ^ 10 * K4) (hr3 : 81 * pF ≤ 16 * 10 ^ 10 * K4)
    (htr : tr ≤ sh + cg + 5100 * (cw + subSz + ite1 + ite2) + 8100)
    (hcg : cg ≤ 2 * pSub + pT + pF + 800000 * (subSz + spSub + tSz + spT + fSz + spF) + 1500000)
    (hsh : sh ≤ 200000 * pow2) (hsp1 : spSub ≤ 6 * sub4) (hsp2 : spT ≤ 6 * T4) (hsp3 : spF ≤ 6 * F4)
    (hT_lt : tSz < ψsz) (hF_lt : fSz < ψsz) (hfill1 : cw + subSz = ψsz)
    (hite1 : ite1 = 2 * subSz + tSz + fSz + 4) (hite2 : ite2 = 2 * spSub + spT + spF + 4) :
    tr ≤ 10 ^ 10 * K4 := by
  have hsum : 2 * pSub + pT + pF ≤ 8 * 10 ^ 9 * K4 := by omega
  omega

/-- **Polynomial Size Bound for Bonet–Buss Theorem 2.2 (`frege_proves_spiraBalance_iff_size`):**
For every formula `φ`, `(frege_proves_spiraBalance_iff φ).dagSize ≤ 10 ^ 10 * (φ.bSize + 1) ^ 4`. -/
theorem frege_proves_spiraBalance_iff_size (φ : BForm) :
    (frege_proves_spiraBalance_iff φ).dagSize ≤ 10 ^ 10 * (φ.bSize + 1) ^ 4 := by
  have haux : ∀ (n : Nat) (ψ : BForm), ψ.bSize = n →
      (frege_proves_spiraBalance_iff ψ).dagSize ≤ 10 ^ 10 * (max 1 (ψ.bSize - 3)) ^ 4 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        intro ψ hψn
        conv => lhs; rw [frege_proves_spiraBalance_iff]
        by_cases h5 : 5 ≤ ψ.bSize
        · simp only [h5, ↓reduceDIte]
          rw [dagProofCast_size]
          have hs := findCentroid_spec ψ h5
          let C := (findCentroid ψ).1; let sub := (findCentroid ψ).2; let K := ψ.bSize - 3
          have hK2 : 2 ≤ K := by omega
          have hmaxK : max 1 K = K := Nat.max_eq_right (by omega)
          rw [hmaxK]
          have child_rec : ∀ u : BForm, u.bSize < ψ.bSize → 3 * (u.bSize - 3) ≤ 2 * K →
              81 * (frege_proves_spiraBalance_iff u).dagSize ≤ 16 * 10 ^ 10 * K ^ 4 := by
            intro u hu hcu
            have hiu := ih u.bSize (by omega) u rfl
            have hpow : (3 * max 1 (u.bSize - 3)) ^ 4 ≤ (2 * K) ^ 4 :=
              Nat.pow_le_pow_left (by omega) 4
            rw [Nat.mul_pow, Nat.mul_pow] at hpow
            have h81 : 81 * (10 ^ 10 * (max 1 (u.bSize - 3)) ^ 4) =
                10 ^ 10 * (3 ^ 4 * (max 1 (u.bSize - 3)) ^ 4) := by
              have : (81 : Nat) = 3 ^ 4 := rfl; rw [this, Nat.mul_left_comm]
            have h16 : 10 ^ 10 * (2 ^ 4 * K ^ 4) = 16 * 10 ^ 10 * K ^ 4 := by
              have : (2 ^ 4 : Nat) = 16 := rfl; rw [this, Nat.mul_left_comm, ← Nat.mul_assoc]
            have hmul := Nat.mul_le_mul_left 81 hiu
            have hle := Nat.mul_le_mul_left (10 ^ 10) hpow; omega
          have hr1 := child_rec sub hs.2.2.2.2.1 hs.2.2.2.2.2.2.2.1
          have hr2 := child_rec (C.fill .top) hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.1
          have hr3 := child_rec (C.fill .bot) hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2
          have htr := dagIffTrans_size (dagOfTree (frege_ctx_shannon C sub))
            (dagCongIteBal (frege_proves_spiraBalance_iff sub)
              (frege_proves_spiraBalance_iff (C.fill .top))
              (frege_proves_spiraBalance_iff (C.fill .bot)))
          have hcg := (dagCongIteBal_bounds (frege_proves_spiraBalance_iff sub)
            (frege_proves_spiraBalance_iff (C.fill .top))
            (frege_proves_spiraBalance_iff (C.fill .bot))).1
          have hfill_sz : C.weight + sub.bSize = ψ.bSize := by
            have := congrArg BForm.bSize hs.1; rw [Ctx.bSize_fill] at this; exact this
          have hsh : (dagOfTree (frege_ctx_shannon C sub)).dagSize ≤ 200000 * (ψ.bSize + 1) ^ 2 := by
            rw [dagOfTree_size, ← hfill_sz]; exact frege_ctx_shannon_size C sub
          have hsp_sub := bSize_spiraBalance_le sub
          have hsp_T := bSize_spiraBalance_le (C.fill .top)
          have hsp_F := bSize_spiraBalance_le (C.fill .bot)
          have hpow4 : (ψ.bSize + 1) ^ 4 ≤ 81 * K ^ 4 := by
            have h := Nat.pow_le_pow_left (show ψ.bSize + 1 ≤ 3 * K by omega) 4
            rw [Nat.mul_pow] at h; exact h
          have hpow2 : (ψ.bSize + 1) ^ 2 ≤ 9 * K ^ 4 := by
            have h1 := Nat.pow_le_pow_left (show ψ.bSize + 1 ≤ 3 * K by omega) 2
            rw [Nat.mul_pow] at h1
            have : K ^ 2 ≤ K ^ 4 := Nat.pow_le_pow_right (by omega) (by omega); omega
          have hsub_lt : sub.bSize < ψ.bSize := hs.2.2.2.2.1
          have hT_lt : (C.fill .top).bSize < ψ.bSize := hs.2.2.2.2.2.1
          have hF_lt : (C.fill .bot).bSize < ψ.bSize := hs.2.2.2.2.2.2.1
          have hsub_4 : (sub.bSize + 1) ^ 4 ≤ (ψ.bSize + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
          have hT_4 : ((C.fill .top).bSize + 1) ^ 4 ≤ (ψ.bSize + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
          have hF_4 : ((C.fill .bot).bSize + 1) ^ 4 ≤ (ψ.bSize + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
          have hK4_pos : 16 ≤ K ^ 4 := by
            calc 16 = 2 ^ 4 := rfl
              _ ≤ K ^ 4 := Nat.pow_le_pow_left hK2 4
          have hlin_K : ψ.bSize ≤ 3 * K ^ 4 := by
            have : K ≤ K ^ 4 := by
              calc K = K ^ 1 := (Nat.pow_one K).symm
                _ ≤ K ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          have hfill_sz2 := C.bSize_fill sub
          have hite1 := bSize_iteForm sub (C.fill .top) (C.fill .bot)
          have hite2 := bSize_iteForm (spiraBalance sub) (spiraBalance (C.fill .top))
            (spiraBalance (C.fill .bot))
          dsimp only [C, sub] at htr hfill_sz2
          rw [hfill_sz2] at htr
          exact spira_rec_arith hpow2 (Nat.le_trans hsub_4 hpow4) (Nat.le_trans hT_4 hpow4)
            (Nat.le_trans hF_4 hpow4) hlin_K hr1 hr2 hr3 htr hcg hsh hsp_sub hsp_T hsp_F
            hT_lt hF_lt hfill_sz hite1 hite2
        · simp only [h5, ↓reduceDIte]; rw [dagProofCast_size]
          have h := dagIffRefl_size ψ
          have hmax1 : max 1 (ψ.bSize - 3) = 1 := by omega
          rw [hmax1]; omega
  have h := haux φ.bSize φ rfl
  have hpow := Nat.pow_le_pow_left (show max 1 (φ.bSize - 3) ≤ φ.bSize + 1 by omega) 4
  omega


end PNP.SpiraFormulaBalancing
