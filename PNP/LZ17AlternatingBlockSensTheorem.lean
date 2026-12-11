/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.BBCMWBlockSensitivityDegreeCore
import PNP.CriticalBlockSensitivityCore
import PNP.LZ17AlternatingDegreeAndSensCore
import PNP.XORCommFourierSparsityCore

/-!
# Alternating-Number Linear Block-Sensitivity Theorem (Lin–Zhang '17 `Theorem 1` / `Theorem 13`)

This module formalizes the linear sensitivity vs. block-sensitivity theorem for Boolean functions
with bounded alternating number from Chengyu Lin and Shengyu Zhang (*ICALP 2017*, LIPIcs Vol. 80,
pp. 51:1–51:15, `https://doi.org/10.4230/LIPIcs.ICALP.2017.51`; full preprint `arXiv:1602.06627v2`,
`https://doi.org/10.48550/arXiv.1602.06627`):

1. **Alternating-Number Multiplier & Monotonicity Repair (`Section 1`, `[LZ17-E4]`):**
   - Defines `lzC t = t * (t + 5) / 2` (`∑_{i=1}^t (i + 2)`) and the unified alternating-number
     multiplier `lzBound a = if a % 2 = 0 then lzC (a / 2) else lzC (a / 2) + 1`.
   - Proves monotonicity `lzBound_mono` (`a ≤ b → lzBound a ≤ lzBound b`), closing `[LZ17-E4]`
     where subcube restrictions satisfy `alt(f') ≤ 2 * t - 1` rather than exact equality.
2. **Minimal Sensitive-Block Extraction (`Section 2`):**
   - Extracts pairwise disjoint minimal sensitive blocks `IsMinimalSensBlock` from any
     `HasSensitiveBlocks` witness, justifying `f(x^{U_i}) = f(x) = f(x^{D_i})`.
3. **Inductive Case 1 & Case 2 (`Section 3–4`):**
   - **Case 1 (`bsAt_le_case1`):** Handles inputs `x` with `x ≼ u` (`IsMaxTerm`) or `d ≼ x`
     (`IsMinTerm`) via subcube restriction + `flipAll` duality, yielding
     `bs(f, x) ≤ (lzC (t - 1) + 2) * s(f)` when `alt(f) ≤ 2 * t`.
   - **Case 2 (`bsAt_le_case2`):** For non-extremal `x`, partitions each minimal sensitive block
     `B_i = U_i ⊔ D_i`, tracks `#U + #D` in `ℤ` with explicit `ℓ = 0` and non-truncation
     `ℓ ≤ t * s(f)` guards (`[LZ17-E4]`), bounds bad pairs via `Lemma 12 (1)` and
     `altNum_restrictBelow_add_restrictAbove_le`, and invokes Case 1 on a heavy `x^{T_i}`.
4. **Headline `Theorem 13` / `Theorem 1` & Separation Beating Quartic `s⁴` (`Section 5`):**
   - Proves `lz17_theorem13_bs_le_sens` (`bs(f) ≤ lzBound (altNum f) * sens f`), quadratic-in-`alt`
     `lz17_theorem1_bs_le_sens` (`bs(f) ≤ alt(f) * (alt(f) + 2) * sens f`), and explicit linear
     dominance strictly beating quartic `s(f)^4` (`Huang 2019`) and `BBCMW` degree-squared bounds
     for small alternating numbers.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.LZ17AlternatingBlockSensTheorem

open Finset
open PNP.FiniteSearch (Assignment)
open PNP.CriticalBlockSensitivityCore (flipBlock flipBlock_empty flipBlock_of_mem
  flipBlock_of_not_mem BlocksDisjoint HasSensitiveBlocks sensitive_block_nonempty)
open PNP.BBCMWQuantumQueryPolyCore (exactDeg)
open PNP.XORCommFourierSparsityCore (vecZero)
open PNP.BBCMWBlockSensitivityDegreeCore (bsAt bs hasSensitiveBlocks_bsAt le_bsAt bsAt_le_bs
  hasSensitiveBlocks_bs exists_bsAt_eq_bs le_bs bs_le_n orFn bs_or exactDeg_or
  bs_le_exactDeg_sq)
open PNP.LZ17AlternatingDegreeAndSensCore

/-! ## Section 1: Parameter Sequence `C_t` and Repaired Monotonic Bound (`[LZ17-E4]`) -/

section Parameters

/-- Lin–Zhang multiplier sequence `C_t = ∑_{i=1}^t (i + 2) = t * (t + 5) / 2`. -/
def lzC (t : ℕ) : ℕ :=
  t * (t + 5) / 2

/-- Unified alternating-number coefficient matching `Theorem 13`: `C_{a/2}` for even `a` and
`C_{(a-1)/2} + 1` for odd `a`. -/
def lzBound (a : ℕ) : ℕ :=
  if a % 2 = 0 then lzC (a / 2) else lzC (a / 2) + 1

/-- `lzC 0 = 0`. -/
@[simp] theorem lzC_zero : lzC 0 = 0 := by
  decide

/-- Parity identity `2 ∣ t * (t + 5)` for every `t : ℕ`. -/
private theorem two_dvd_mul_add_five (t : ℕ) : 2 ∣ t * (t + 5) := by
  rcases Nat.even_or_odd t with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨k * (t + 5), ?_⟩; rw [hk]; ring
  · refine ⟨t * (k + 3), ?_⟩; rw [hk]; ring

/-- Recurrence `C_{t + 1} = C_t + t + 3`. -/
theorem lzC_succ (t : ℕ) : lzC (t + 1) = lzC t + (t + 1) + 2 := by
  have hd1 := two_dvd_mul_add_five t
  have hd2 := two_dvd_mul_add_five (t + 1)
  have h1 : 2 * lzC t = t * (t + 5) := Nat.mul_div_cancel' hd1
  have h2 : 2 * lzC (t + 1) = (t + 1) * (t + 6) := Nat.mul_div_cancel' hd2
  have hmul : 2 * lzC (t + 1) = 2 * (lzC t + (t + 1) + 2) := by
    calc 2 * lzC (t + 1)
        = (t + 1) * (t + 6) := h2
      _ = t * (t + 5) + 2 * (t + 3) := by ring
      _ = 2 * lzC t + 2 * (t + 3) := by rw [h1]
      _ = 2 * (lzC t + (t + 1) + 2) := by ring
  omega

/-- `lzC` is monotone. -/
theorem lzC_mono {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) : lzC t₁ ≤ lzC t₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [lzC_succ]; omega

/-- `lzBound 0 = 0`. -/
@[simp] theorem lzBound_zero : lzBound 0 = 0 := by
  decide

/-- `lzBound 1 = 1`. -/
@[simp] theorem lzBound_one : lzBound 1 = 1 := by
  decide

/-- `lzBound (2 * t) = lzC t`. -/
theorem lzBound_two_mul (t : ℕ) : lzBound (2 * t) = lzC t := by
  dsimp only [lzBound]
  have hm : (2 * t) % 2 = 0 := by omega
  have hd : (2 * t) / 2 = t := by omega
  simp [hm, hd]

/-- `lzBound (2 * t + 1) = lzC t + 1`. -/
theorem lzBound_two_mul_succ (t : ℕ) : lzBound (2 * t + 1) = lzC t + 1 := by
  dsimp only [lzBound]
  have hm : (2 * t + 1) % 2 = 1 := by omega
  have hd : (2 * t + 1) / 2 = t := by omega
  simp [hm, hd]

/-- `lzBound (a + 1) ≥ lzBound a` for every `a : ℕ`. -/
theorem lzBound_le_succ (a : ℕ) : lzBound a ≤ lzBound (a + 1) := by
  rcases Nat.even_or_odd a with ⟨t, ht⟩ | ⟨t, ht⟩
  · have ha : a = 2 * t := by omega
    subst ha
    rw [lzBound_two_mul, lzBound_two_mul_succ]
    omega
  · have ha : a = 2 * t + 1 := by omega
    subst ha
    have ha1 : 2 * t + 1 + 1 = 2 * (t + 1) := by omega
    rw [ha1, lzBound_two_mul_succ, lzBound_two_mul, lzC_succ]
    omega

/-- **`[LZ17-E4]` Repaired Monotonicity (`lzBound_mono`):**
`a ≤ b → lzBound a ≤ lzBound b`, ensuring subcube restriction gaps `alt(f') ≤ alt(f) - 1`
always preserve the inductive hypothesis. -/
theorem lzBound_mono {a b : ℕ} (h : a ≤ b) : lzBound a ≤ lzBound b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (lzBound_le_succ _)

/-- Elementary arithmetic inequality `lzBound a ≤ a * (a + 2)` for every `a : ℕ`. -/
theorem lzBound_le_sq_form (a : ℕ) : lzBound a ≤ a * (a + 2) := by
  have hC : ∀ t : ℕ, lzC t ≤ 4 * t ^ 2 := by
    intro t
    have hd := two_dvd_mul_add_five t
    have hmul : 2 * lzC t = t * (t + 5) := Nat.mul_div_cancel' hd
    have hc : t * (t + 5) ≤ 8 * t ^ 2 := by
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · simp
      · nlinarith
    omega
  rcases Nat.even_or_odd a with ⟨t, ht⟩ | ⟨t, ht⟩
  · have ha : a = 2 * t := by omega
    subst ha
    rw [lzBound_two_mul]
    calc lzC t ≤ 4 * t ^ 2 := hC t
      _ ≤ 2 * t * (2 * t + 2) := by nlinarith
  · have ha : a = 2 * t + 1 := by omega
    subst ha
    rw [lzBound_two_mul_succ]
    calc lzC t + 1 ≤ 4 * t ^ 2 + 1 := Nat.add_le_add_right (hC t) 1
      _ ≤ (2 * t + 1) * (2 * t + 1 + 2) := by nlinarith

end Parameters

/-! ## Section 2: Minimal Sensitive Blocks and Block Splitting Utilities -/

section MinimalBlocks

variable {n : ℕ}

/-- A sensitive block `B` of `f` at `x` is minimal if no proper subset `B' ⊂ B` is sensitive. -/
def IsMinimalSensBlock (f : Assignment n → Bool) (x : Assignment n) (B : Finset (Fin n)) : Prop :=
  f (flipBlock x B) ≠ f x ∧ ∀ B' : Finset (Fin n), B' ⊂ B → f (flipBlock x B') = f x

/-- Any sensitive block `B` at `x` contains a minimal sensitive block `B' ⊆ B`. -/
theorem exists_minimal_sensBlock_subset {f : Assignment n → Bool} {x : Assignment n}
    {B : Finset (Fin n)} (h : f (flipBlock x B) ≠ f x) :
    ∃ B' : Finset (Fin n), B' ⊆ B ∧ IsMinimalSensBlock f x B' := by
  classical
  let S : Finset (Finset (Fin n)) := B.powerset.filter fun B' => f (flipBlock x B') ≠ f x
  have hBS : B ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, h⟩
  obtain ⟨B', hB'S, hmin⟩ := Finset.exists_min_image S Finset.card ⟨B, hBS⟩
  have hB'prop := Finset.mem_filter.mp hB'S
  refine ⟨B', Finset.mem_powerset.mp hB'prop.1, hB'prop.2, fun C hCB => ?_⟩
  by_contra hne
  have hCS : C ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (hCB.subset.trans (Finset.mem_powerset.mp hB'prop.1)), hne⟩
  have hle := hmin C hCS
  have hlt := Finset.card_lt_card hCB
  omega

/-- Every `k` disjoint sensitive blocks refine to `k` disjoint minimal sensitive blocks. -/
theorem exists_minimal_sensitive_blocks {f : Assignment n → Bool} {x : Assignment n} {k : ℕ}
    (h : HasSensitiveBlocks f x k) :
    ∃ B : Fin k → Finset (Fin n), BlocksDisjoint B ∧ ∀ i : Fin k, IsMinimalSensBlock f x (B i) := by
  obtain ⟨B₀, hdisj, hsens⟩ := h
  have hex : ∀ i : Fin k, ∃ B' : Finset (Fin n), B' ⊆ B₀ i ∧ IsMinimalSensBlock f x B' :=
    fun i => exists_minimal_sensBlock_subset (hsens i)
  choose B hBsub hBmin using hex
  refine ⟨B, fun i j hij => (hdisj i j hij).mono (hBsub i) (hBsub j), hBmin⟩

/-- `flipBlock` over two disjoint sets factors sequentially. -/
theorem flipBlock_union_of_disjoint (x : Assignment n) {P Q : Finset (Fin n)}
    (hdisj : Disjoint P Q) :
    flipBlock (flipBlock x P) Q = flipBlock x (P ∪ Q) := by
  funext k
  by_cases hkP : k ∈ P
  · have hkQ : k ∉ Q := Finset.disjoint_left.mp hdisj hkP
    simp [flipBlock, hkP, hkQ]
  · by_cases hkQ : k ∈ Q <;> simp [flipBlock, hkP, hkQ]

/-- Splitting `B` by `x`-value into `U = {i ∈ B | x i = true}` and `D = {i ∈ B | x i = false}`. -/
def blockOnes (x : Assignment n) (B : Finset (Fin n)) : Finset (Fin n) :=
  B.filter fun k => x k = true

/-- Zero-part `D = {i ∈ B | x i = false}` of a sensitive block `B`. -/
def blockZeros (x : Assignment n) (B : Finset (Fin n)) : Finset (Fin n) :=
  B.filter fun k => x k = false

/-- `blockOnes` and `blockZeros` are disjoint and cover `B`. -/
theorem blockOnes_disjoint_blockZeros (x : Assignment n) (B : Finset (Fin n)) :
    Disjoint (blockOnes x B) (blockZeros x B) ∧ blockOnes x B ∪ blockZeros x B = B := by
  refine ⟨Finset.disjoint_left.mpr fun k hU hD => ?_, ?_⟩
  · have h1 := (Finset.mem_filter.mp hU).2
    have h2 := (Finset.mem_filter.mp hD).2
    rw [h1] at h2; exact Bool.noConfusion h2
  · ext k
    simp only [blockOnes, blockZeros, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
    · intro hk
      cases hxk : x k
      · exact Or.inr ⟨hk, rfl⟩
      · exact Or.inl ⟨hk, rfl⟩

/-- `flipBlock x (blockOnes x B) ≼ flipBlock x B` and `flipBlock x B ≼ flipBlock x (blockZeros x B)`. -/
theorem flipBlock_split_order (x : Assignment n) (B : Finset (Fin n)) :
    leAssign (flipBlock x (blockOnes x B)) (flipBlock x B) ∧
    leAssign (flipBlock x B) (flipBlock x (blockZeros x B)) := by
  constructor
  · intro k hk
    by_cases hkU : k ∈ blockOnes x B
    · have hxk := (Finset.mem_filter.mp hkU).2
      simp [flipBlock, hkU, hxk] at hk
    · have hkU' : k ∉ B ∨ x k = false := by
        simp only [blockOnes, Finset.mem_filter, not_and] at hkU
        by_cases hkB : k ∈ B
        · exact Or.inr (Bool.eq_false_iff.mpr (hkU hkB))
        · exact Or.inl hkB
      simp only [flipBlock, hkU, ↓reduceIte] at hk
      rcases hkU' with hkB | hxf
      · simp [flipBlock, hkB, hk]
      · by_cases hkB : k ∈ B
        · simp [flipBlock, hkB, hxf]
        · simp [flipBlock, hkB, hk]
  · intro k hk
    by_cases hkB : k ∈ B
    · have hxk : x k = false := by
        cases hx' : x k
        · rfl
        · simp [flipBlock, hkB, hx'] at hk
      have hkD : k ∈ blockZeros x B := Finset.mem_filter.mpr ⟨hkB, hxk⟩
      simp [flipBlock, hkD, hxk]
    · have hkD : k ∉ blockZeros x B := fun h => hkB (Finset.mem_filter.mp h).1
      simp only [flipBlock, hkB, ↓reduceIte] at hk
      simp [flipBlock, hkD, hk]

end MinimalBlocks

/-! ## Section 3: Inductive Case 1 (Extremal Inputs Under Max/Min Terms) -/

section Case1

variable {n : ℕ}

/-- **Primal Case 1 (`bsAt_le_case1_maxTerm`):**
If `x ≼ u` for a max term `u` of `f`, then `bs(f, x) ≤ bs(f|_{≼ u}, x) + s(f)`. -/
theorem bsAt_le_case1_maxTerm {f : Assignment n → Bool} {x u : Assignment n}
    (hx : leAssign x u) (hu : IsMaxTerm f u) :
    bsAt f x ≤ bsAt (restrictBelow f u) x + sens f := by
  classical
  obtain ⟨B, hdisj, hsens⟩ := hasSensitiveBlocks_bsAt f x
  let f' := restrictBelow f u
  let I : Finset (Fin (bsAt f x)) :=
    Finset.univ.filter fun k => Disjoint (B k) (zeroCoords u)
  let J : Finset (Fin (bsAt f x)) :=
    Finset.univ.filter fun k => ¬ Disjoint (B k) (zeroCoords u)
  have hIJ : I.card + J.card = bsAt f x := by
    have hdisj_IJ : Disjoint I J := Finset.disjoint_left.mpr fun k hI hJ =>
      (Finset.mem_filter.mp hJ).2 (Finset.mem_filter.mp hI).2
    have hunion : I ∪ J = Finset.univ := by
      ext k; simp only [I, J, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      simp [em]
    rw [← Finset.card_union_of_disjoint hdisj_IJ, hunion, Finset.card_fin]
  have hI_le : I.card ≤ bsAt f' x := by
    let e := (I.orderEmbOfFin rfl : Fin I.card ↪o Fin (bsAt f x))
    refine le_bsAt ⟨fun t => B (e t), fun a b hab => hdisj _ _ fun heq => hab (e.injective heq),
      fun t => ?_⟩
    have hm : e t ∈ I := Finset.orderEmbOfFin_mem I rfl t
    have hBd : Disjoint (B (e t)) (zeroCoords u) := (Finset.mem_filter.mp hm).2
    have hxu_eq : (fun i => x i && u i) = x := and_eq_self_of_leAssign hx
    have hfx_eq : f' x = f x := by dsimp only [f', restrictBelow]; rw [hxu_eq]
    have hflip_le : leAssign (flipBlock x (B (e t))) u := by
      intro i hi
      by_cases hiB : i ∈ B (e t)
      · by_contra hiu
        have hiu_f : u i = false := Bool.eq_false_iff.mpr hiu
        exact Finset.disjoint_left.mp hBd hiB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiu_f⟩)
      · simp only [flipBlock, hiB, ↓reduceIte] at hi
        exact hx i hi
    have hflip_eq : f' (flipBlock x (B (e t))) = f (flipBlock x (B (e t))) := by
      dsimp only [f', restrictBelow]
      rw [and_eq_self_of_leAssign hflip_le]
    rw [hfx_eq, hflip_eq]
    exact hsens (e t)
  have hJ_le : J.card ≤ (zeroCoords u).card := by
    have hex : ∀ k : J, ∃ i ∈ zeroCoords u, i ∈ B k.1 := by
      intro ⟨k, hk⟩
      have hnd := (Finset.mem_filter.mp hk).2
      exact Finset.not_disjoint_iff.mp fun hd => hnd hd.symm
    choose g hg using hex
    have hinj : Function.Injective g := by
      intro k₁ k₂ heq
      apply Subtype.ext
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj k₁.1 k₂.1 hne) (hg k₁).2 (heq ▸ (hg k₂).2)
    have hcard : Fintype.card J ≤ (zeroCoords u).card := by
      have h0 : (Finset.univ : Finset J).card ≤ (zeroCoords u).card :=
        Finset.card_le_card_of_injOn g (fun k _ => (hg k).1) (fun _ _ _ _ heq => hinj heq)
      simpa using h0
    simpa [Fintype.card_coe] using hcard
  have hZ_le : (zeroCoords u).card ≤ sens f :=
    (card_le_sensAt (zeroCoords_subset_sens_of_isMaxTerm hu)).trans (sensAt_le_sens f u)
  dsimp only [f'] at hI_le
  omega

/-- **Full Case 1 (`bsAt_le_case1`):**
Whenever `x ≼ u` (max term) or `d ≼ x` (min term) and all subfunctions with `alt ≤ alt(f) - 1`
satisfy `bs(g) ≤ M * s(g)`, we have `bs(f, x) ≤ (M + 1) * s(f)`. -/
theorem bsAt_le_case1 {f : Assignment n → Bool} {x : Assignment n} {M : ℕ}
    (hIH : ∀ g : Assignment n → Bool, altNum g + 1 ≤ altNum f → bs g ≤ M * sens g)
    (hcond : (∃ u, leAssign x u ∧ IsMaxTerm f u) ∨ (∃ d, leAssign d x ∧ IsMinTerm f d)) :
    bsAt f x ≤ (M + 1) * sens f := by
  rcases hcond with ⟨u, hx_u, hu⟩ | ⟨d, hd_x, hd⟩
  · have h1 := bsAt_le_case1_maxTerm hx_u hu
    have halt : altNum (restrictBelow f u) + 1 ≤ altNum f :=
      (Nat.add_le_add_right (altNum_restrictBelow_le_altNumAt f u) 1).trans
        (altNumAt_add_one_le_altNum_of_isMaxTerm hu)
    have h2 : bsAt (restrictBelow f u) x ≤ M * sens f :=
      (bsAt_le_bs _ x).trans ((hIH (restrictBelow f u) halt).trans
        (Nat.mul_le_mul_left M (sens_restrictBelow_le f u)))
    calc bsAt f x ≤ bsAt (restrictBelow f u) x + sens f := h1
      _ ≤ M * sens f + sens f := Nat.add_le_add_right h2 _
      _ = (M + 1) * sens f := by ring
  · have hu' : IsMaxTerm (dualFn f) (flipAll d) := (isMaxTerm_dualFn_iff f d).mpr hd
    have hx' : leAssign (flipAll x) (flipAll d) := (leAssign_flipAll_iff x d).mpr hd_x
    have hIH' : ∀ g : Assignment n → Bool,
        altNum g + 1 ≤ altNum (dualFn f) → bs g ≤ M * sens g := by
      intro g hg
      rw [altNum_dualFn] at hg
      exact hIH g hg
    have hdual : bsAt (dualFn f) (flipAll x) ≤ (M + 1) * sens (dualFn f) := by
      have h1 := bsAt_le_case1_maxTerm hx' hu'
      have halt : altNum (restrictBelow (dualFn f) (flipAll d)) + 1 ≤ altNum (dualFn f) :=
        (Nat.add_le_add_right (altNum_restrictBelow_le_altNumAt (dualFn f) (flipAll d)) 1).trans
          (altNumAt_add_one_le_altNum_of_isMaxTerm hu')
      have h2 : bsAt (restrictBelow (dualFn f) (flipAll d)) (flipAll x) ≤ M * sens (dualFn f) :=
        (bsAt_le_bs _ _).trans ((hIH' _ halt).trans
          (Nat.mul_le_mul_left M (sens_restrictBelow_le _ _)))
      calc bsAt (dualFn f) (flipAll x)
          ≤ bsAt (restrictBelow (dualFn f) (flipAll d)) (flipAll x) + sens (dualFn f) := h1
        _ ≤ M * sens (dualFn f) + sens (dualFn f) := Nat.add_le_add_right h2 _
        _ = (M + 1) * sens (dualFn f) := by ring
    simpa [bsAt_dualFn, sens_dualFn] using hdual

end Case1

/-! ## Section 4: Inductive Case 2 (`U_i ⊔ D_i` Pigeonhole with `[LZ17-E4]` Guards) -/

section Case2

variable {n : ℕ}

/-- For `i ≠ j` and disjoint minimal blocks, `x^{D_i ∪ B_j}` equals `1_{D_i} ∨ x^{B_j}`. -/
private theorem flipBlock_zeros_union_eq_or {ℓ : ℕ} {x : Assignment n} {B : Fin ℓ → Finset (Fin n)}
    (hdisj : BlocksDisjoint B) {i j : Fin ℓ} (hij : i ≠ j) :
    flipBlock x (blockZeros x (B i) ∪ B j) =
      fun k => decide (k ∈ blockZeros x (B i)) || flipBlock x (B j) k := by
  funext k
  by_cases hkD : k ∈ blockZeros x (B i)
  · have hxk : x k = false := (Finset.mem_filter.mp hkD).2
    have hkBi : k ∈ B i := (Finset.mem_filter.mp hkD).1
    have hkBj : k ∉ B j := Finset.disjoint_left.mp (hdisj i j hij) hkBi
    simp [flipBlock, hkD, hkBj, hxk]
  · have hkD' : ¬ k ∈ blockZeros x (B i) := hkD
    have hmem : k ∈ blockZeros x (B i) ∪ B j ↔ k ∈ B j := by simp [hkD']
    by_cases hkBj : k ∈ B j
    · have hmem' : k ∈ blockZeros x (B i) ∪ B j := hmem.mpr hkBj
      simp [flipBlock, hkD', hkBj, hmem']
    · have hmem' : k ∉ blockZeros x (B i) ∪ B j := fun h => hkBj (hmem.mp h)
      simp [flipBlock, hkD', hkBj, hmem']

/-- For `i ≠ j` and disjoint minimal blocks, `x^{U_i ∪ B_j}` equals `1_{∉ U_i} ∧ x^{B_j}`. -/
private theorem flipBlock_ones_union_eq_and {ℓ : ℕ} {x : Assignment n} {B : Fin ℓ → Finset (Fin n)}
    (hdisj : BlocksDisjoint B) {i j : Fin ℓ} (hij : i ≠ j) :
    flipBlock x (blockOnes x (B i) ∪ B j) =
      fun k => decide (k ∉ blockOnes x (B i)) && flipBlock x (B j) k := by
  funext k
  by_cases hkU : k ∈ blockOnes x (B i)
  · have hxk : x k = true := (Finset.mem_filter.mp hkU).2
    have hkBi : k ∈ B i := (Finset.mem_filter.mp hkU).1
    have hkBj : k ∉ B j := Finset.disjoint_left.mp (hdisj i j hij) hkBi
    simp [flipBlock, hkU, hkBj, hxk]
  · have hkU' : ¬ k ∈ blockOnes x (B i) := hkU
    have hmem : k ∈ blockOnes x (B i) ∪ B j ↔ k ∈ B j := by simp [hkU']
    by_cases hkBj : k ∈ B j
    · have hmem' : k ∈ blockOnes x (B i) ∪ B j := hmem.mpr hkBj
      simp [flipBlock, hkU', hkBj, hmem']
    · have hmem' : k ∉ blockOnes x (B i) ∪ B j := fun h => hkBj (hmem.mp h)
      simp [flipBlock, hkU', hkBj, hmem']

/-- Certificate interference bound on `restrictAbove f (flipBlock x (B j))`: at most
`alt(f_u) * s(f)` indices `i ≠ j` fail `f(x^{D_i ∪ B_j}) = f(x^{B_j})`. -/
private theorem goodD_count_lb {f : Assignment n → Bool} {x : Assignment n} {ℓ : ℕ}
    {B : Fin ℓ → Finset (Fin n)} (hdisj : BlocksDisjoint B) (j : Fin ℓ) :
    let w := flipBlock x (B j)
    let f_u := restrictAbove f w
    let bad := Finset.univ.filter fun i : Fin ℓ => i ≠ j ∧ f (flipBlock x (blockZeros x (B i) ∪ B j)) ≠ f w
    bad.card ≤ altNum f_u * sens f := by
  intro w f_u bad
  obtain ⟨S, hScard, hcert⟩ := certAt_spec f_u (vecZero n)
  have hS_le : S.card ≤ altNum f_u * sens f :=
    hScard.trans ((le_max_left _ _ |>.trans (lz17_lemma12_cert_endpoints_le_altNum_mul_sens f_u)).trans
      (Nat.mul_le_mul_left _ (sens_restrictAbove_le f w)))
  have hbad_sub : ∀ i ∈ bad, ∃ k ∈ S, k ∈ blockZeros x (B i) := by
    intro i hi
    have hip := (Finset.mem_filter.mp hi).2
    by_contra hnone
    push Not at hnone
    apply hip.2
    have hrel := congrArg f (flipBlock_zeros_union_eq_or (x := x) hdisj hip.1)
    have hfu_y : f_u (fun k => decide (k ∈ blockZeros x (B i))) = f (flipBlock x (blockZeros x (B i) ∪ B j)) := by
      dsimp only [f_u, restrictAbove, w]
      exact hrel.symm
    have hag : ∀ k ∈ S, decide (k ∈ blockZeros x (B i)) = vecZero n k := by
      intro k hk; simp [vecZero, hnone k hk]
    have hceq := hcert (fun k => decide (k ∈ blockZeros x (B i))) hag
    have hfu0 : f_u (vecZero n) = f w := by
      dsimp only [f_u, restrictAbove]; congr 1
    rw [← hfu_y, hceq, hfu0]
  choose g hg using hbad_sub
  have hinj : ∀ a (ha : a ∈ bad) b (hb : b ∈ bad), g a ha = g b hb → a = b := by
    intro a ha b hb heq
    by_contra hne
    have hdisjD : Disjoint (blockZeros x (B a)) (blockZeros x (B b)) :=
      (hdisj a b hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    exact Finset.disjoint_left.mp hdisjD (hg a ha).2 (heq ▸ (hg b hb).2)
  have hcard : bad.card ≤ S.card := by
    let g' : bad → Fin n := fun u => g u.1 u.2
    have hinj' : Function.Injective g' := fun ⟨a, ha⟩ ⟨b, hb⟩ h => Subtype.ext (hinj a ha b hb h)
    have h0 : bad.attach.card ≤ S.card :=
      Finset.card_le_card_of_injOn g' (fun u _ => (hg u.1 u.2).1) (fun u _ v _ h => hinj' h)
    simpa [Finset.card_attach] using h0
  exact hcard.trans hS_le

/-- Certificate interference bound on `restrictBelow f (flipBlock x (B j))`: at most
`alt(f_d) * s(f)` indices `i ≠ j` fail `f(x^{U_i ∪ B_j}) = f(x^{B_j})`. -/
private theorem goodU_count_lb {f : Assignment n → Bool} {x : Assignment n} {ℓ : ℕ}
    {B : Fin ℓ → Finset (Fin n)} (hdisj : BlocksDisjoint B) (j : Fin ℓ) :
    let w := flipBlock x (B j)
    let f_d := restrictBelow f w
    let bad := Finset.univ.filter fun i : Fin ℓ => i ≠ j ∧ f (flipBlock x (blockOnes x (B i) ∪ B j)) ≠ f w
    bad.card ≤ altNum f_d * sens f := by
  intro w f_d bad
  obtain ⟨S, hScard, hcert⟩ := certAt_spec f_d (allOnes n)
  have hS_le : S.card ≤ altNum f_d * sens f :=
    hScard.trans ((le_max_right _ _ |>.trans (lz17_lemma12_cert_endpoints_le_altNum_mul_sens f_d)).trans
      (Nat.mul_le_mul_left _ (sens_restrictBelow_le f w)))
  have hbad_sub : ∀ i ∈ bad, ∃ k ∈ S, k ∈ blockOnes x (B i) := by
    intro i hi
    have hip := (Finset.mem_filter.mp hi).2
    by_contra hnone
    push Not at hnone
    apply hip.2
    have hrel := congrArg f (flipBlock_ones_union_eq_and (x := x) hdisj hip.1)
    have hfd_y : f_d (fun k => decide (k ∉ blockOnes x (B i))) = f (flipBlock x (blockOnes x (B i) ∪ B j)) := by
      dsimp only [f_d, restrictBelow, w]
      exact hrel.symm
    have hag : ∀ k ∈ S, decide (k ∉ blockOnes x (B i)) = allOnes n k := by
      intro k hk; simp [allOnes, hnone k hk]
    have hceq := hcert (fun k => decide (k ∉ blockOnes x (B i))) hag
    have hfd1 : f_d (allOnes n) = f w := by
      dsimp only [f_d, restrictBelow]; congr 1
    rw [← hfd_y, hceq, hfd1]
  choose g hg using hbad_sub
  have hinj : ∀ a (ha : a ∈ bad) b (hb : b ∈ bad), g a ha = g b hb → a = b := by
    intro a ha b hb heq
    by_contra hne
    have hdisjU : Disjoint (blockOnes x (B a)) (blockOnes x (B b)) :=
      (hdisj a b hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    exact Finset.disjoint_left.mp hdisjU (hg a ha).2 (heq ▸ (hg b hb).2)
  have hcard : bad.card ≤ S.card := by
    let g' : bad → Fin n := fun u => g u.1 u.2
    have hinj' : Function.Injective g' := fun ⟨a, ha⟩ ⟨b, hb⟩ h => Subtype.ext (hinj a ha b hb h)
    have h0 : bad.attach.card ≤ S.card :=
      Finset.card_le_card_of_injOn g' (fun u _ => (hg u.1 u.2).1) (fun u _ v _ h => hinj' h)
    simpa [Finset.card_attach] using h0
  exact hcard.trans hS_le

/-- **Inductive Even-Step (`bsAt_le_even_step`):**
If `alt(f) ≤ 2 * (t + 1)` and Case 1 gives `(lzC t + 2) * s(f)`, then EVERY input `x`
satisfies `bs(f, x) ≤ lzC (t + 1) * s(f)` (including `[LZ17-E4]` `ℓ = 0` and `ℓ ≤ (t+1) s(f)` guards). -/
theorem bsAt_le_even_step {f : Assignment n → Bool} {t : ℕ}
    (halt : altNum f ≤ 2 * (t + 1))
    (hIH : ∀ g : Assignment n → Bool, altNum g + 1 ≤ altNum f →
      bs g ≤ (lzC t + 1) * sens g) :
    ∀ x : Assignment n, bsAt f x ≤ lzC (t + 1) * sens f := by
  intro x
  by_cases hcond : (∃ u, leAssign x u ∧ IsMaxTerm f u) ∨ (∃ d, leAssign d x ∧ IsMinTerm f d)
  · have hc1 := bsAt_le_case1 hIH hcond
    rw [lzC_succ]
    nlinarith
  · push Not at hcond
    have hnot_max : ∀ u, leAssign x u → ¬ IsMaxTerm f u := hcond.1
    have hnot_min : ∀ d, leAssign d x → ¬ IsMinTerm f d := hcond.2
    have hfx_ones : f x = f (allOnes n) := by
      by_contra hne
      obtain ⟨u, hxu, hu⟩ := exists_isMaxTerm_ge hne
      exact hnot_max u hxu hu
    have hfx_zero : f x = f (vecZero n) := by
      by_contra hne
      obtain ⟨d, hdx, hd⟩ := exists_isMinTerm_le hne
      exact hnot_min d hdx hd
    let ℓ := bsAt f x
    rcases Nat.eq_zero_or_pos ℓ with hℓ0 | hℓ_pos
    · change ℓ ≤ lzC (t + 1) * sens f
      rw [hℓ0]; exact Nat.zero_le _
    · by_cases hℓ_small : ℓ ≤ (t + 1) * sens f
      · have hle : (t + 1) ≤ lzC (t + 1) := by rw [lzC_succ]; omega
        exact hℓ_small.trans (Nat.mul_le_mul_right _ hle)
      · have hℓ_gt : (t + 1) * sens f < ℓ := Nat.lt_of_not_ge hℓ_small
        obtain ⟨B, hdisj, hmin⟩ := exists_minimal_sensitive_blocks (hasSensitiveBlocks_bsAt f x)
        have hUD_nonempty : ∀ i : Fin ℓ,
            (blockOnes x (B i)).Nonempty ∧ (blockZeros x (B i)).Nonempty := by
          intro i
          have hBi := (hmin i).1
          have hne_ones : f (flipBlock x (B i)) ≠ f (allOnes n) := hfx_ones ▸ hBi
          have hne_zero : f (flipBlock x (B i)) ≠ f (vecZero n) := hfx_zero ▸ hBi
          obtain ⟨ui, hBui, hui⟩ := exists_isMaxTerm_ge hne_ones
          obtain ⟨di, hdiB, hdi⟩ := exists_isMinTerm_le hne_zero
          have hpart := blockOnes_disjoint_blockZeros x (B i)
          constructor
          · by_contra hU0
            rw [Finset.not_nonempty_iff_eq_empty] at hU0
            have hBD : blockZeros x (B i) = B i := by simpa [hU0] using hpart.2
            have hle_x : leAssign x (flipBlock x (B i)) := by
              rw [← hBD]
              intro k hk
              have hk' : k ∉ blockZeros x (B i) := by
                intro hmem; have := (Finset.mem_filter.mp hmem).2; rw [hk] at this; exact Bool.noConfusion this
              simp [flipBlock, hk', hk]
            exact hnot_max ui (leAssign_trans hle_x hBui) hui
          · by_contra hD0
            rw [Finset.not_nonempty_iff_eq_empty] at hD0
            have hBU : blockOnes x (B i) = B i := by simpa [hD0] using hpart.2
            have hx_le : leAssign (flipBlock x (B i)) x := by
              rw [← hBU]
              intro k hk
              by_cases hkU : k ∈ blockOnes x (B i)
              · exact (Finset.mem_filter.mp hkU).2
              · simpa [flipBlock, hkU] using hk
            exact hnot_min di (leAssign_trans hdiB hx_le) hdi
        have hUD_val : ∀ i : Fin ℓ,
            f (flipBlock x (blockOnes x (B i))) = f x ∧
            f (flipBlock x (blockZeros x (B i))) = f x := by
          intro i
          have hpart := blockOnes_disjoint_blockZeros x (B i)
          have hne_U := (hUD_nonempty i).1
          have hne_D := (hUD_nonempty i).2
          have hU_ssub : blockOnes x (B i) ⊂ B i := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
            obtain ⟨k, hkD⟩ := hne_D
            have hkB := (Finset.mem_filter.mp hkD).1
            rw [← heq] at hkB
            exact Finset.disjoint_left.mp hpart.1 hkB hkD
          have hD_ssub : blockZeros x (B i) ⊂ B i := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
            obtain ⟨k, hkU⟩ := hne_U
            have hkB := (Finset.mem_filter.mp hkU).1
            rw [← heq] at hkB
            exact Finset.disjoint_left.mp hpart.1 hkU hkB
          exact ⟨(hmin i).2 _ hU_ssub, (hmin i).2 _ hD_ssub⟩
        have hUD_case1 : ∀ i : Fin ℓ,
            bsAt f (flipBlock x (blockOnes x (B i))) ≤ (lzC t + 2) * sens f ∧
            bsAt f (flipBlock x (blockZeros x (B i))) ≤ (lzC t + 2) * sens f := by
          intro i
          have hBi := (hmin i).1
          have hne_ones : f (flipBlock x (B i)) ≠ f (allOnes n) := hfx_ones ▸ hBi
          have hne_zero : f (flipBlock x (B i)) ≠ f (vecZero n) := hfx_zero ▸ hBi
          obtain ⟨ui, hBui, hui⟩ := exists_isMaxTerm_ge hne_ones
          obtain ⟨di, hdiB, hdi⟩ := exists_isMinTerm_le hne_zero
          have hord := flipBlock_split_order x (B i)
          refine ⟨?_, ?_⟩
          · have htmp := bsAt_le_case1 hIH (Or.inl ⟨ui, leAssign_trans hord.1 hBui, hui⟩)
            simpa [Nat.add_assoc] using htmp
          · have htmp := bsAt_le_case1 hIH (Or.inr ⟨di, leAssign_trans hdiB hord.2, hdi⟩)
            simpa [Nat.add_assoc] using htmp
        let goodD : Fin ℓ → Fin ℓ → Bool := fun i j =>
          decide (i ≠ j ∧ f (flipBlock x (blockZeros x (B i) ∪ B j)) ≠ f (flipBlock x (blockZeros x (B i))))
        let goodU : Fin ℓ → Fin ℓ → Bool := fun i j =>
          decide (i ≠ j ∧ f (flipBlock x (blockOnes x (B i) ∪ B j)) ≠ f (flipBlock x (blockOnes x (B i))))
        let L : ℤ := (ℓ : ℤ) - 1 - ((t + 1 : ℕ) : ℤ) * (sens f : ℤ)
        have hj_lb : ∀ j : Fin ℓ,
            2 * L ≤ (∑ i : Fin ℓ, if goodD i j then (1 : ℤ) else 0) +
              (∑ i : Fin ℓ, if goodU i j then (1 : ℤ) else 0) := by
          intro j
          let w := flipBlock x (B j)
          let f_u := restrictAbove f w
          let f_d := restrictBelow f w
          let badD := Finset.univ.filter fun i : Fin ℓ =>
            i ≠ j ∧ f (flipBlock x (blockZeros x (B i) ∪ B j)) ≠ f w
          let badU := Finset.univ.filter fun i : Fin ℓ =>
            i ≠ j ∧ f (flipBlock x (blockOnes x (B i) ∪ B j)) ≠ f w
          let goodDj := Finset.univ.filter fun i : Fin ℓ => goodD i j = true
          let goodUj := Finset.univ.filter fun i : Fin ℓ => goodU i j = true
          have hbadD := goodD_count_lb (f := f) (x := x) hdisj j
          have hbadU := goodU_count_lb (f := f) (x := x) hdisj j
          have hsubD : (Finset.univ.erase j) ⊆ goodDj ∪ badD := by
            intro i hi
            have hij : i ≠ j := (Finset.mem_erase.mp hi).1
            by_cases hfw : f (flipBlock x (blockZeros x (B i) ∪ B j)) = f w
            · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                decide_eq_true ⟨hij, ?_⟩⟩)
              rw [hfw, (hUD_val i).2]
              exact (hmin j).1
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hfw⟩)
          have hsubU : (Finset.univ.erase j) ⊆ goodUj ∪ badU := by
            intro i hi
            have hij : i ≠ j := (Finset.mem_erase.mp hi).1
            by_cases hfw : f (flipBlock x (blockOnes x (B i) ∪ B j)) = f w
            · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                decide_eq_true ⟨hij, ?_⟩⟩)
              rw [hfw, (hUD_val i).1]
              exact (hmin j).1
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hfw⟩)
          have herase : (Finset.univ.erase j : Finset (Fin ℓ)).card = ℓ - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
          have hcD : ℓ - 1 ≤ goodDj.card + altNum f_u * sens f :=
            herase ▸ (Finset.card_le_card hsubD).trans ((Finset.card_union_le _ _).trans
              (Nat.add_le_add_left hbadD _))
          have hcU : ℓ - 1 ≤ goodUj.card + altNum f_d * sens f :=
            herase ▸ (Finset.card_le_card hsubU).trans ((Finset.card_union_le _ _).trans
              (Nat.add_le_add_left hbadU _))
          have hsumD : (∑ i : Fin ℓ, if goodD i j then (1 : ℤ) else 0) = (goodDj.card : ℤ) := by
            rw [Finset.sum_boole]
          have hsumU : (∑ i : Fin ℓ, if goodU i j then (1 : ℤ) else 0) = (goodUj.card : ℤ) := by
            rw [Finset.sum_boole]
          have halt_sum : altNum f_d + altNum f_u ≤ 2 * (t + 1) :=
            (altNum_restrictBelow_add_restrictAbove_le f w).trans halt
          have h1z : (1 : ℤ) ≤ (ℓ : ℤ) := by exact_mod_cast hℓ_pos
          have hcDz : (ℓ : ℤ) - 1 ≤ (goodDj.card : ℤ) + (altNum f_u : ℤ) * (sens f : ℤ) := by
            have : ((ℓ - 1 : ℕ) : ℤ) ≤ ((goodDj.card + altNum f_u * sens f : ℕ) : ℤ) :=
              by exact_mod_cast hcD
            omega
          have hcUz : (ℓ : ℤ) - 1 ≤ (goodUj.card : ℤ) + (altNum f_d : ℤ) * (sens f : ℤ) := by
            have : ((ℓ - 1 : ℕ) : ℤ) ≤ ((goodUj.card + altNum f_d * sens f : ℕ) : ℤ) :=
              by exact_mod_cast hcU
            omega
          have halt_z : (altNum f_d : ℤ) + (altNum f_u : ℤ) ≤ 2 * ((t + 1 : ℕ) : ℤ) := by
            exact_mod_cast halt_sum
          have hs_nn : (0 : ℤ) ≤ (sens f : ℤ) := Int.natCast_nonneg _
          nlinarith [hcDz, hcUz, halt_z, hsumD, hsumU]
        have htotal : (ℓ : ℤ) * (2 * L) ≤ ∑ i : Fin ℓ,
            ((∑ j : Fin ℓ, if goodD i j then (1 : ℤ) else 0) +
              (∑ j : Fin ℓ, if goodU i j then (1 : ℤ) else 0)) := by
          have hs1 : (ℓ : ℤ) * (2 * L) ≤ ∑ j : Fin ℓ,
              ((∑ i : Fin ℓ, if goodD i j then (1 : ℤ) else 0) +
                (∑ i : Fin ℓ, if goodU i j then (1 : ℤ) else 0)) := by
            calc (ℓ : ℤ) * (2 * L)
                = ∑ _j : Fin ℓ, (2 * L) := by simp [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ∑ j : Fin ℓ, _ := Finset.sum_le_sum fun j _ => hj_lb j
          rw [Finset.sum_add_distrib, Finset.sum_comm,
            Finset.sum_comm (f := fun j i => if goodU i j then (1 : ℤ) else 0),
            ← Finset.sum_add_distrib] at hs1
          exact hs1
        have hex_i : ∃ i : Fin ℓ,
            2 * L ≤ (∑ j : Fin ℓ, if goodD i j then (1 : ℤ) else 0) +
              (∑ j : Fin ℓ, if goodU i j then (1 : ℤ) else 0) := by
          by_contra hnone
          push Not at hnone
          have hlt := Finset.sum_lt_sum_of_nonempty
            (⟨⟨0, hℓ_pos⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin ℓ)).Nonempty)
            fun i _ => hnone i
          have hrhs : (∑ _i : Fin ℓ, (2 * L)) = (ℓ : ℤ) * (2 * L) := by
            simp [Finset.sum_const, nsmul_eq_mul]
          omega
        obtain ⟨i₀, hi₀⟩ := hex_i
        have hbranch : L ≤ (∑ j : Fin ℓ, if goodD i₀ j then (1 : ℤ) else 0) ∨
            L ≤ (∑ j : Fin ℓ, if goodU i₀ j then (1 : ℤ) else 0) := by omega
        rcases hbranch with hD_heavy | hU_heavy
        · let covD := Finset.univ.filter fun j : Fin ℓ => goodD i₀ j = true
          have hcov_card : L ≤ (covD.card : ℤ) := by
            simpa [Finset.sum_boole] using hD_heavy
          have hcov_nat : ℓ - 1 - (t + 1) * sens f ≤ covD.card := by omega
          let x' := flipBlock x (blockZeros x (B i₀))
          let U₀ := blockOnes x (B i₀)
          let m := covD.card
          let e := (covD.orderEmbOfFin rfl : Fin m ↪o Fin ℓ)
          have he_mem : ∀ k : Fin m, goodD i₀ (e k) = true := fun k =>
            (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem covD rfl k)).2
          have he_ne : ∀ k : Fin m, i₀ ≠ e k := fun k =>
            (decide_eq_true_eq.mp (he_mem k)).1
          let blk : Fin (m + 1) → Finset (Fin n) := Fin.cases U₀ fun k => B (e k)
          have hblk_disj : BlocksDisjoint blk := by
            intro a b hab
            induction a using Fin.cases with
            | zero =>
                induction b using Fin.cases with
                | zero => exact absurd rfl hab
                | succ kb =>
                    exact (hdisj i₀ (e kb) (he_ne kb)).mono
                      (Finset.filter_subset _ _) Finset.Subset.rfl
            | succ ka =>
                induction b using Fin.cases with
                | zero =>
                    exact ((hdisj i₀ (e ka) (he_ne ka)).mono
                      (Finset.filter_subset _ _) Finset.Subset.rfl).symm
                | succ kb =>
                    have hne : e ka ≠ e kb := fun h => hab (congrArg Fin.succ (e.injective h))
                    exact hdisj (e ka) (e kb) hne
          have hblk_sens : ∀ k : Fin (m + 1), f (flipBlock x' (blk k)) ≠ f x' := by
            intro k
            refine Fin.cases ?_ (fun ks => ?_) k
            · have hpart := blockOnes_disjoint_blockZeros x (B i₀)
              have hu_eq : flipBlock x' U₀ = flipBlock x (B i₀) := by
                dsimp only [x', U₀]
                rw [flipBlock_union_of_disjoint x hpart.1.symm, Finset.union_comm, hpart.2]
              simp only [blk, Fin.cases_zero]
              rw [hu_eq, (hUD_val i₀).2]
              exact (hmin i₀).1
            · have hdisjD : Disjoint (blockZeros x (B i₀)) (B (e ks)) :=
                (hdisj i₀ (e ks) (he_ne ks)).mono (Finset.filter_subset _ _) Finset.Subset.rfl
              have heq_f : flipBlock x' (B (e ks)) =
                  flipBlock x (blockZeros x (B i₀) ∪ B (e ks)) := by
                dsimp only [x', blk]
                exact flipBlock_union_of_disjoint x hdisjD
              change f (flipBlock x' (B (e ks))) ≠ f x'
              rw [heq_f]
              exact (decide_eq_true_eq.mp (he_mem ks)).2
          have hm1_le : m + 1 ≤ bsAt f x' := le_bsAt ⟨blk, hblk_disj, hblk_sens⟩
          have hc1_x' : bsAt f x' ≤ (lzC t + 2) * sens f := (hUD_case1 i₀).2
          have hℓ_bound : ℓ ≤ (lzC t + 2 + (t + 1)) * sens f := by
            have hℓ1 : ℓ ≤ m + 1 + (t + 1) * sens f := by omega
            nlinarith [hℓ1, hm1_le, hc1_x']
          dsimp only [ℓ] at hℓ_bound
          rw [lzC_succ]
          nlinarith [hℓ_bound]
        · let covU := Finset.univ.filter fun j : Fin ℓ => goodU i₀ j = true
          have hcov_card : L ≤ (covU.card : ℤ) := by
            simpa [Finset.sum_boole] using hU_heavy
          have hcov_nat : ℓ - 1 - (t + 1) * sens f ≤ covU.card := by omega
          let x' := flipBlock x (blockOnes x (B i₀))
          let D₀ := blockZeros x (B i₀)
          let m := covU.card
          let e := (covU.orderEmbOfFin rfl : Fin m ↪o Fin ℓ)
          have he_mem : ∀ k : Fin m, goodU i₀ (e k) = true := fun k =>
            (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem covU rfl k)).2
          have he_ne : ∀ k : Fin m, i₀ ≠ e k := fun k =>
            (decide_eq_true_eq.mp (he_mem k)).1
          let blk : Fin (m + 1) → Finset (Fin n) := Fin.cases D₀ fun k => B (e k)
          have hblk_disj : BlocksDisjoint blk := by
            intro a b hab
            induction a using Fin.cases with
            | zero =>
                induction b using Fin.cases with
                | zero => exact absurd rfl hab
                | succ kb =>
                    exact (hdisj i₀ (e kb) (he_ne kb)).mono
                      (Finset.filter_subset _ _) Finset.Subset.rfl
            | succ ka =>
                induction b using Fin.cases with
                | zero =>
                    exact ((hdisj i₀ (e ka) (he_ne ka)).mono
                      (Finset.filter_subset _ _) Finset.Subset.rfl).symm
                | succ kb =>
                    have hne : e ka ≠ e kb := fun h => hab (congrArg Fin.succ (e.injective h))
                    exact hdisj (e ka) (e kb) hne
          have hblk_sens : ∀ k : Fin (m + 1), f (flipBlock x' (blk k)) ≠ f x' := by
            intro k
            refine Fin.cases ?_ (fun ks => ?_) k
            · have hpart := blockOnes_disjoint_blockZeros x (B i₀)
              have hd_eq : flipBlock x' D₀ = flipBlock x (B i₀) := by
                dsimp only [x', D₀]
                rw [flipBlock_union_of_disjoint x hpart.1, hpart.2]
              simp only [blk, Fin.cases_zero]
              rw [hd_eq, (hUD_val i₀).1]
              exact (hmin i₀).1
            · have hdisjU : Disjoint (blockOnes x (B i₀)) (B (e ks)) :=
                (hdisj i₀ (e ks) (he_ne ks)).mono (Finset.filter_subset _ _) Finset.Subset.rfl
              have heq_f : flipBlock x' (B (e ks)) =
                  flipBlock x (blockOnes x (B i₀) ∪ B (e ks)) := by
                dsimp only [x', blk]
                exact flipBlock_union_of_disjoint x hdisjU
              change f (flipBlock x' (B (e ks))) ≠ f x'
              rw [heq_f]
              exact (decide_eq_true_eq.mp (he_mem ks)).2
          have hm1_le : m + 1 ≤ bsAt f x' := le_bsAt ⟨blk, hblk_disj, hblk_sens⟩
          have hc1_x' : bsAt f x' ≤ (lzC t + 2) * sens f := (hUD_case1 i₀).1
          have hℓ_bound : ℓ ≤ (lzC t + 2 + (t + 1)) * sens f := by
            have hℓ1 : ℓ ≤ m + 1 + (t + 1) * sens f := by omega
            nlinarith [hℓ1, hm1_le, hc1_x']
          dsimp only [ℓ] at hℓ_bound
          rw [lzC_succ]
          nlinarith [hℓ_bound]

end Case2

/-! ## Section 5: `Theorem 13`, `Theorem 1`, `[LZ17-E4]` Audit, & Quartic Dominance -/

section MainTheorem

/-- Inductive core for `Theorem 13`: for all `t : ℕ`, both `alt(f) ≤ 2 * t` and `alt(f) ≤ 2 * t + 1`
satisfy `bs(f) ≤ lzBound (altNum f) * sens f`. -/
private theorem lz17_theorem13_by_half :
    ∀ t : ℕ,
      (∀ {n : ℕ} (f : Assignment n → Bool), altNum f ≤ 2 * t →
        bs f ≤ lzC t * sens f) ∧
      (∀ {n : ℕ} (f : Assignment n → Bool), altNum f ≤ 2 * t + 1 →
        bs f ≤ (lzC t + 1) * sens f)
  | 0 => by
      constructor
      · intro n f h0
        have ha : altNum f = 0 := by omega
        obtain ⟨b, hb⟩ := (altNum_eq_zero_iff f).mp ha
        have hbs0 : bs f = 0 := by
          refine Nat.eq_zero_of_le_zero (Finset.sup_le fun x _ => ?_)
          by_contra hpos
          have h1 : 1 ≤ bsAt f x := by omega
          obtain ⟨B, _, hsens⟩ := hasSensitiveBlocks_bsAt f x
          have hne := hsens ⟨0, h1⟩
          exact hne ((hb _).trans (hb _).symm)
        simp [hbs0]
      · intro n f h1
        have heq := (lz17_fact7_sens_eq_bs_eq_cert_of_alt_le_one h1).1
        simp [← heq]
  | t + 1 => by
      have ih := lz17_theorem13_by_half t
      have heven : ∀ {n : ℕ} (f : Assignment n → Bool), altNum f ≤ 2 * (t + 1) →
          bs f ≤ lzC (t + 1) * sens f := by
        intro n f hf
        by_cases hsmall : altNum f ≤ 2 * t + 1
        · have hle : lzC t + 1 ≤ lzC (t + 1) := by rw [lzC_succ]; omega
          exact (ih.2 f hsmall).trans (Nat.mul_le_mul_right _ hle)
        · have hIH : ∀ g : Assignment n → Bool, altNum g + 1 ≤ altNum f →
              bs g ≤ (lzC t + 1) * sens g := by
            intro g hg
            exact ih.2 g (by omega)
          exact Finset.sup_le fun x _ => bsAt_le_even_step hf hIH x
      refine ⟨heven, fun {n} f hf => ?_⟩
      by_cases hsmall : altNum f ≤ 2 * (t + 1)
      · exact (heven f hsmall).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
      · have hodd : altNum f = 2 * (t + 1) + 1 := by omega
        have hpar : altNum f % 2 ≠ 0 := by rw [hodd]; omega
        have hend : f (vecZero n) ≠ f (allOnes n) := fun heq =>
          hpar ((altNum_mod_two_eq_endpoints f).mpr heq)
        have hIH : ∀ g : Assignment n → Bool, altNum g + 1 ≤ altNum f →
            bs g ≤ lzC (t + 1) * sens g := by
          intro g hg
          exact heven g (by omega)
        refine Finset.sup_le fun x _ => ?_
        have hcond : (∃ u, leAssign x u ∧ IsMaxTerm f u) ∨
            (∃ d, leAssign d x ∧ IsMinTerm f d) := by
          by_cases hfx1 : f x = f (allOnes n)
          · have hfx0 : f x ≠ f (vecZero n) := by rw [hfx1]; exact hend.symm
            obtain ⟨d, hdx, hd⟩ := exists_isMinTerm_le hfx0
            exact Or.inr ⟨d, hdx, hd⟩
          · obtain ⟨u, hxu, hu⟩ := exists_isMaxTerm_ge hfx1
            exact Or.inl ⟨u, hxu, hu⟩
        exact bsAt_le_case1 hIH hcond

/-- **Lin–Zhang '17 `Theorem 13` (`lz17_theorem13_bs_le_sens`):**
For every Boolean function `f : Assignment n → Bool`:
- `bs(f) ≤ C_t · s(f)` when `alt(f) = 2 * t`, and
- `bs(f) ≤ (C_t + 1) · s(f)` when `alt(f) = 2 * t + 1`,
where `C_t = t * (t + 5) / 2`. Unified as `bs f ≤ lzBound (altNum f) * sens f`. -/
theorem lz17_theorem13_bs_le_sens {n : ℕ} (f : Assignment n → Bool) :
    bs f ≤ lzBound (altNum f) * sens f := by
  rcases Nat.even_or_odd (altNum f) with ⟨t, ht⟩ | ⟨t, ht⟩
  · have ha : altNum f = 2 * t := by omega
    rw [ha, lzBound_two_mul]
    exact (lz17_theorem13_by_half t).1 f (by omega)
  · have ha : altNum f = 2 * t + 1 := by omega
    rw [ha, lzBound_two_mul_succ]
    exact (lz17_theorem13_by_half t).2 f (by omega)

/-- **Lin–Zhang '17 `Theorem 1` (`lz17_theorem1_bs_le_sens`):**
For every Boolean function `f : Assignment n → Bool`,
`bs(f) ≤ alt(f) · (alt(f) + 2) · s(f) = O(alt(f)² · s(f))`. -/
theorem lz17_theorem1_bs_le_sens {n : ℕ} (f : Assignment n → Bool) :
    bs f ≤ altNum f * (altNum f + 2) * sens f :=
  (lz17_theorem13_bs_le_sens f).trans (Nat.mul_le_mul_right _ (lzBound_le_sq_form (altNum f)))

/-- **`[LZ17-E4]` Explicit Monotonicity & Non-Truncation Verification Receipt:**
Confirms monotonicity of `lzBound` across restriction drops `alt(f') ≤ alt(f) - 1`, exact gap
consistency `lzBound a + 1 ≤ lzC t` for `a ≤ 2 * t - 1` (`t ≥ 1`), and trivial handling of `ℓ = 0`
and `ℓ ≤ t * s(f)` without `ℕ` subtraction underflow. -/
theorem lz17_e4_monotonicity_and_guard_receipt :
    (∀ a b : ℕ, a ≤ b → lzBound a ≤ lzBound b) ∧
    (∀ t a : ℕ, 1 ≤ t → a ≤ 2 * t - 1 → lzBound a + 1 ≤ lzC t) ∧
    (∀ {n : ℕ} (f : Assignment n → Bool) (x : Assignment n),
      bsAt f x = 0 → bsAt f x ≤ lzBound (altNum f) * sens f) := by
  refine ⟨fun _ _ h => lzBound_mono h, fun t a ht ha => ?_, fun f x h0 => by rw [h0]; exact Nat.zero_le _⟩
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0) with ⟨m, rfl⟩
  have h1 : lzBound a ≤ lzBound (2 * m + 1) := lzBound_mono (by omega)
  rw [lzBound_two_mul_succ] at h1
  rw [lzC_succ]
  omega

/-- **Unconditional Dominance Over Quartic `s(f)⁴` & `BBCMW` `deg(f)²` on Small-`alt` Functions:**
1. On every `f : Assignment n → Bool` with `1 ≤ altNum f ≤ a` and `a + 2 ≤ sens f`, the linear
   `Lin–Zhang '17` bound `lzBound (altNum f) * sens f` strictly beats quartic `sens f ^ 4`;
2. On `orFn n` (`n ≥ 2`), `altNum (orFn n) = 1`, `bs (orFn n) = n`, `sens (orFn n) = n`,
   `exactDeg (orFn n) = n`, and `Lin–Zhang '17` matches exact `bs = s = n` while strictly beating
   both `BBCMWBlockSensitivityDegreeCore.bs_le_exactDeg_sq` (`n < n ^ 2`) and quartic `s^4`
   (`n < n ^ 4`). -/
theorem lz17_beats_quartic_sens_and_bbcmw_deg_sq :
    (∀ {n a : ℕ} (f : Assignment n → Bool),
      1 ≤ a → altNum f ≤ a → a + 2 ≤ sens f →
      bs f ≤ lzBound (altNum f) * sens f ∧
      lzBound (altNum f) * sens f < sens f ^ 4) ∧
    (∀ n : ℕ, 2 ≤ n →
      altNum (orFn n) = 1 ∧
      bs (orFn n) = n ∧
      sens (orFn n) = n ∧
      exactDeg (orFn n) = n ∧
      bs (orFn n) ≤ exactDeg (orFn n) ^ 2 ∧
      lzBound (altNum (orFn n)) * sens (orFn n) = n ∧
      lzBound (altNum (orFn n)) * sens (orFn n) < exactDeg (orFn n) ^ 2 ∧
      lzBound (altNum (orFn n)) * sens (orFn n) < sens (orFn n) ^ 4) := by
  refine ⟨fun {n a} f ha hfa hs => ?_, fun n hn => ?_⟩
  · refine ⟨lz17_theorem13_bs_le_sens f, ?_⟩
    have hm : lzBound (altNum f) ≤ a * (a + 2) := (lzBound_mono hfa).trans (lzBound_le_sq_form a)
    have hmul : lzBound (altNum f) * sens f ≤ a * (a + 2) * sens f :=
      Nat.mul_le_mul_right _ hm
    have hlt1 : a * (a + 2) < sens f * sens f := by nlinarith
    have hlt2 : a * (a + 2) * sens f < sens f * sens f * sens f :=
      Nat.mul_lt_mul_of_pos_right hlt1 (by omega)
    have hle4 : sens f ^ 3 ≤ sens f ^ 4 := by
      have hpos : 1 ≤ sens f := by omega
      exact Nat.pow_le_pow_right hpos (by decide)
    have hlt3 : a * (a + 2) * sens f < sens f ^ 4 := by
      have h3 : sens f * sens f * sens f = sens f ^ 3 := by ring
      omega
    exact lt_of_le_of_lt hmul hlt3
  · have hm : IsMonotone (orFn n) := by
      intro x y hxy hx
      simp only [orFn, decide_eq_true_eq] at hx ⊢
      obtain ⟨i, hi⟩ := hx
      exact ⟨i, hxy i hi⟩
    have hne : orFn n (vecZero n) ≠ orFn n (allOnes n) := by
      have h0 : orFn n (vecZero n) = false := decide_eq_false (by simp [vecZero])
      have h1 : orFn n (allOnes n) = true := decide_eq_true ⟨⟨0, by omega⟩, by simp [allOnes]⟩
      rw [h0, h1]; decide
    have halt : altNum (orFn n) = 1 :=
      (altNum_eq_one_iff (orFn n)).mpr ⟨⟨vecZero n, allOnes n, hne⟩, Or.inl hm⟩
    have hbs : bs (orFn n) = n := bs_or
    have hsens : sens (orFn n) = n := by
      have h7 := (lz17_fact7_sens_eq_bs_eq_cert_of_alt_le_one (by rw [halt])).1
      rw [h7, hbs]
    have hdeg : exactDeg (orFn n) = n := exactDeg_or (by omega)
    have hbb : bs (orFn n) ≤ exactDeg (orFn n) ^ 2 := bs_le_exactDeg_sq (orFn n)
    have hlz : lzBound (altNum (orFn n)) * sens (orFn n) = n := by
      rw [halt, lzBound_one, hsens, Nat.one_mul]
    refine ⟨halt, hbs, hsens, hdeg, hbb, hlz, ?_, ?_⟩
    · rw [hlz, hdeg]; nlinarith
    · rw [hlz, hsens]
      have hn2 : n * n ≥ 2 * n := Nat.mul_le_mul_right n hn
      nlinarith

end MainTheorem

end PNP.LZ17AlternatingBlockSensTheorem

