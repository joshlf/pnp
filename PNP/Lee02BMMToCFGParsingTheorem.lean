/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Val75CNFNonAssocClosureCore
import PNP.Val75SubcubicDivideConquerCore
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Converse Fine-Grained Reduction `BMM ≤ CFG-Parsing` and Equivalence (Lee 2002)

This module formalizes the converse fine-grained reduction of **Lillian Lee**,
*"Fast context-free grammar parsing requires fast boolean matrix multiplication"*,
*Journal of the ACM* **49**(1):1–15 (2002), `doi:10.1145/505241.505242`
(*ACL 1997*, pp. 9–15, `doi:10.3115/976909.979619`), combines it with Valiant (1975) into a
bidirectional equivalence, and supplies concrete kernel-verified witnesses:

1. **Lee (2002) Explicit C-Grammar Reduction (`leeGrammar`, `leeString`):**
   - Given `m × m` Boolean matrices `A, B` and block parameters `g = ⌈m / ℓ⌉`, `ℓ = ⌈m^{1/3}⌉`
     (`leeG m`, `leeEll m`), pads `A, B` to `(g · ℓ) × (g · ℓ)` and constructs an explicit
     strictly CNF grammar `leeGrammar` over a constant `3`-symbol alphabet (`Fin 3`) with
     `3 g² + 3 ℓ + 1` nonterminals (`LeeNT g ℓ`) and at most `25 m²` rules (`O(m²)`), together
     with a fixed delimiter string `leeString ℓ = [0]^ℓ ++ [1]^{ℓ+1} ++ [2]^ℓ` of length
     `3 ℓ + 1 = O(m^{1/3})`.
   - Proves the exact bidirectional characterization (`lee02_derives_iff_bmmMul`):
     `(A ·_{BMM} B)_{i, j} = true ↔ Derives G_{A, B} (.S i₁ j₁) (leeString[ℓ - 1 - i₂ .. 2ℓ + 2 + j₂))`.
2. **Subcubic Fine-Grained Reduction & Bidirectional Equivalence:**
   - **`lee02_bmm_reduces_to_cfg_parsing`:** Any CFG c-parser returning the derivation chart
     in time `C · |G| · (|w| + 1)^{3 - ε}` (`ε > 0`) yields a Boolean matrix multiplication
     algorithm running in strictly subcubic time `O(m^{3 - min (ε / 3) 1})` (explicitly
     `O(m^{3 - ε / 3})` for `ε ≤ 3`). More generally, any `O(|G|^c · (|w| + 1)^{3 - ε})`
     c-parser breaks `m³` whenever `0 ≤ c < 1 + ε / 6`, while the `c ≥ 3 / 2` barrier from
     `|G| = Θ(m²)` is explicitly documented.
   - **`valiant75_lee02_cfg_bmm_equivalence`:** Proves the two-way equivalence
     `HasSubcubicCFGCParser ↔ HasSubcubicBMM` uniting Valiant (1975) and Lee (2002).
3. **Concrete Kernel-Verified Witnesses & Sharpness:**
   - Explicit fast Boolean-vector runner `fastValiantComplete` proved equivalent to
     `valiantComplete` (`fastValiantComplete_eq_valiantComplete`), enabling pure kernel
     `decide` verification.
   - Right-branching non-associative grammar witness `rightAssocWitnessGrammar` on which
     naive increasing-`k` Floyd–Warshall fails (`6 ∉ naiveFloydWarshall ... 0 4`) while
     `valiantComplete` succeeds (`6 ∈ valiantParseTable ... 0 4`).
   - Balanced-parentheses Dyck grammar `dyckGrammar` (`"(()())"` accepted, `"())("` rejected)
     and concrete `2 × 2` and `3 × 3` Boolean matrix products recovered via `leeGrammar`.
-/

namespace PNP.Lee02BMMToCFGParsingTheorem

open PNP.Val75CNFNonAssocClosureCore
open PNP.Val75SubcubicDivideConquerCore

/-! ## Section 1: Padding, Block Factorization (`g ≈ m^{2/3}`, `ℓ ≈ m^{1/3}`), and `leeGrammar` -/

/-- Zero-pad an `m × m` Boolean matrix to size `M × M` (`m ≤ M`). -/
def padBoolMat {m M : Nat} (_hm : m ≤ M) (A : BoolMat m) : BoolMat M :=
  fun i j =>
    if hi : i.val < m then
      if hj : j.val < m then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else false
    else false

/-- `bmmMul` on the `m × m` prefix of zero-padded matrices equals `bmmMul` on the originals. -/
theorem bmmMul_padBoolMat {m M : Nat} (hm : m ≤ M) (A B : BoolMat m) (i j : Fin m) :
    bmmMul (padBoolMat hm A) (padBoolMat hm B)
      ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ =
    bmmMul A B i j := by
  apply Bool.eq_iff_iff.mpr
  rw [bmmMul_eq_true_iff, bmmMul_eq_true_iff]
  constructor
  · rintro ⟨k, hk1, hk2⟩
    by_cases hk : k.val < m
    · simp only [padBoolMat, i.isLt, j.isLt, hk, ↓reduceDIte] at hk1 hk2
      exact ⟨⟨k.val, hk⟩, hk1, hk2⟩
    · simp only [padBoolMat, i.isLt, hk, ↓reduceDIte] at hk1
      exact absurd hk1 Bool.false_ne_true
  · rintro ⟨k, hk1, hk2⟩
    refine ⟨⟨k.val, lt_of_lt_of_le k.isLt hm⟩, ?_, ?_⟩
    · simp [padBoolMat, i.isLt, k.isLt, hk1]
    · simp [padBoolMat, k.isLt, j.isLt, hk2]

/-- Fuel-bounded search for the smallest `cur ≥ 1` with `m ≤ cur ^ 3`. -/
def leeEllAux (m fuel cur : Nat) : Nat :=
  match fuel with
  | 0 => cur
  | fuel + 1 => if m ≤ cur ^ 3 then cur else leeEllAux m fuel (cur + 1)

/-- Canonical block length parameter `ℓ = ⌈m^{1/3}⌉` (`max 1 ℓ`). -/
def leeEll (m : Nat) : Nat :=
  leeEllAux m m 1

/-- Canonical group count `g = ⌈m / leeEll m⌉`. -/
def leeG (m : Nat) : Nat :=
  (m + leeEll m - 1) / leeEll m

private theorem leeEllAux_spec (m : Nat) :
    ∀ (fuel cur : Nat), 1 ≤ cur → m ≤ (cur + fuel) ^ 3 →
      1 ≤ leeEllAux m fuel cur ∧
      m ≤ (leeEllAux m fuel cur) ^ 3 ∧
      (leeEllAux m fuel cur = cur ∨ (leeEllAux m fuel cur - 1) ^ 3 < m) ∧
      leeEllAux m fuel cur ≤ cur + fuel := by
  intro fuel
  induction fuel with
  | zero =>
      intro cur hcur hm
      dsimp only [leeEllAux]
      rw [Nat.add_zero] at hm
      exact ⟨hcur, hm, Or.inl rfl, Nat.le_add_right _ _⟩
  | succ fuel ih =>
      intro cur hcur hm
      by_cases hle : m ≤ cur ^ 3
      · have hite : leeEllAux m (fuel + 1) cur = cur := by simp [leeEllAux, hle]
        rw [hite]
        exact ⟨hcur, hle, Or.inl rfl, by omega⟩
      · have hite : leeEllAux m (fuel + 1) cur = leeEllAux m fuel (cur + 1) := by
          simp [leeEllAux, hle]
        rw [hite]
        have hm' : m ≤ (cur + 1 + fuel) ^ 3 := by
          have : cur + 1 + fuel = cur + (fuel + 1) := by omega
          rw [this]; exact hm
        obtain ⟨h1, h2, h3, h4⟩ := ih (cur + 1) (by omega) hm'
        refine ⟨h1, h2, ?_, by omega⟩
        rcases h3 with heq | hlt
        · right; rw [heq]; simp only [Nat.add_sub_cancel]; omega
        · exact Or.inr hlt

private theorem le_one_add_cube (m : Nat) : m ≤ (1 + m) ^ 3 := by
  have h : (1 + m) ^ 3 = 1 + 3 * m + 3 * m ^ 2 + m ^ 3 := by ring
  omega

/-- `1 ≤ leeEll m` for all `m`. -/
theorem leeEll_pos (m : Nat) : 1 ≤ leeEll m :=
  (leeEllAux_spec m m 1 (le_refl 1) (le_one_add_cube m)).1

/-- `m ≤ (leeEll m) ^ 3` for all `m`. -/
theorem le_leeEll_cube (m : Nat) : m ≤ (leeEll m) ^ 3 :=
  (leeEllAux_spec m m 1 (le_refl 1) (le_one_add_cube m)).2.1

/-- Tight upper bound `leeEll m ≤ m` whenever `1 ≤ m`. -/
theorem leeEll_le_self {m : Nat} (hm : 1 ≤ m) : leeEll m ≤ m := by
  unfold leeEll
  obtain ⟨h1, _, h3, _⟩ := leeEllAux_spec m m 1 (le_refl 1) (le_one_add_cube m)
  rcases h3 with h_eq | h_lt
  · rw [h_eq]; exact hm
  · have hsub1 : leeEllAux m m 1 - 1 ≤ (leeEllAux m m 1 - 1) ^ 3 := by
      rcases Nat.eq_zero_or_pos (leeEllAux m m 1 - 1) with hz | hp
      · rw [hz]; exact le_refl 0
      · exact Nat.le_self_pow (by decide : 3 ≠ 0) _
    omega

/-- Real cube-root upper bound `(leeEll m : ℝ) ≤ 2 * (m : ℝ) ^ (1 / 3 : ℝ)` for `1 ≤ m`. -/
theorem leeEll_cast_le_rpow {m : Nat} (hm : 1 ≤ m) :
    (leeEll m : ℝ) ≤ 2 * (m : ℝ) ^ ((1 : ℝ) / 3) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  obtain ⟨_, _, h3, _⟩ := leeEllAux_spec m m 1 (le_refl 1) (le_one_add_cube m)
  rcases h3 with h_eq | h_lt
  · change (leeEllAux m m 1 : ℝ) ≤ _
    rw [h_eq]
    have hpow : (1 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.one_le_rpow hm1 (by norm_num)
    linarith
  · have hreal : ((leeEll m - 1 : Nat) : ℝ) ^ (3 : Nat) < (m : ℝ) := by
      exact_mod_cast h_lt
    have h1 : 1 ≤ leeEll m := leeEll_pos m
    have hsub_nonneg : (0 : ℝ) ≤ ((leeEll m : ℝ) - 1) := by
      have : (1 : ℝ) ≤ (leeEll m : ℝ) := by exact_mod_cast h1
      linarith
    have hsub_cube : ((leeEll m : ℝ) - 1) ^ (3 : Nat) < (m : ℝ) := by
      have hcast : ((leeEll m - 1 : Nat) : ℝ) = (leeEll m : ℝ) - 1 := by
        rw [Nat.cast_sub h1]; simp
      rwa [← hcast]
    have hsub_le : (leeEll m : ℝ) - 1 ≤ (m : ℝ) ^ ((1 : ℝ) / 3) := by
      have hle := le_of_lt hsub_cube
      have hr := Real.rpow_le_rpow (by positivity) hle (by norm_num : (0 : ℝ) ≤ 1 / 3)
      have h3 : ((3 : Nat) : ℝ) * ((1 : ℝ) / 3) = 1 := by norm_num
      rw [← Real.rpow_natCast, ← Real.rpow_mul hsub_nonneg, h3, Real.rpow_one] at hr
      exact hr
    have hpow1 : (1 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.one_le_rpow hm1 (by norm_num)
    linarith

/-- `1 ≤ leeG m` whenever `1 ≤ m`. -/
theorem leeG_pos {m : Nat} (hm : 1 ≤ m) : 1 ≤ leeG m := by
  unfold leeG
  have hℓ : 1 ≤ leeEll m := leeEll_pos m
  exact Nat.div_pos (by omega) hℓ

/-- `m ≤ leeG m * leeEll m` whenever `1 ≤ m`. -/
theorem le_leeG_mul_leeEll {m : Nat} (_hm : 1 ≤ m) : m ≤ leeG m * leeEll m := by
  unfold leeG
  have hℓ : 0 < leeEll m := leeEll_pos m
  have hlt : m + leeEll m - 1 < ((m + leeEll m - 1) / leeEll m + 1) * leeEll m := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    have hdiv := Nat.div_add_mod (m + leeEll m - 1) (leeEll m)
    have hmod := Nat.mod_lt (m + leeEll m - 1) hℓ
    omega
  rw [Nat.add_mul, Nat.one_mul] at hlt
  omega

/-- Tight upper bound `leeG m * leeEll m ≤ 2 * m` whenever `1 ≤ m`. -/
theorem leeG_mul_leeEll_le {m : Nat} (hm : 1 ≤ m) : leeG m * leeEll m ≤ 2 * m := by
  unfold leeG
  have hdiv : ((m + leeEll m - 1) / leeEll m) * leeEll m ≤ m + leeEll m - 1 :=
    Nat.div_mul_le_self _ _
  have hℓ : leeEll m ≤ m := leeEll_le_self hm
  omega

/-- Cubic group-count bound `(leeG m) ^ 3 ≤ 8 * m ^ 2` whenever `1 ≤ m`. -/
theorem leeG_cube_le {m : Nat} (hm : 1 ≤ m) : (leeG m) ^ 3 ≤ 8 * m ^ 2 := by
  have hm_pos : 0 < m := hm
  have h1 : (leeG m) ^ 3 * m ≤ (leeG m) ^ 3 * (leeEll m) ^ 3 :=
    Nat.mul_le_mul_left _ (le_leeEll_cube m)
  have h2 : (leeG m) ^ 3 * (leeEll m) ^ 3 = (leeG m * leeEll m) ^ 3 := by ring
  have h3 : (leeG m * leeEll m) ^ 3 ≤ (2 * m) ^ 3 :=
    Nat.pow_le_pow_left (leeG_mul_leeEll_le hm) 3
  have h4 : (2 * m) ^ 3 = (8 * m ^ 2) * m := by ring
  exact Nat.le_of_mul_le_mul_right (by omega) hm_pos

/-- Nonterminal type of Lee (2002)'s C-grammar with `g` groups and `ℓ` positions. -/
inductive LeeNT (g ℓ : Nat) : Type where
  -- Start/output nonterminals `S_{i₁, j₁}`.
  | S (i₁ j₁ : Fin g)
  -- Left-matrix nonterminals `X_{i₁, k₁}`.
  | X (i₁ k₁ : Fin g)
  -- Right-matrix nonterminals `Y_{k₁, j₁}`.
  | Y (k₁ j₁ : Fin g)
  -- Prefix `0`-chain nonterminals `Z_p` deriving `0^{p+1}`.
  | Z (p : Fin ℓ)
  -- Middle `1`-chain nonterminals `O_q` deriving `1^{q+1}`.
  | O (q : Fin (ℓ + 1))
  -- Suffix `2`-chain nonterminals `T_r` deriving `2^{r+1}`.
  | T (r : Fin ℓ)
  deriving DecidableEq

/-- Explicit equivalence from `LeeNT g ℓ` to a finite sum of `Fin` products. -/
def leeNTEquiv (g ℓ : Nat) :
    LeeNT g ℓ ≃
      (Fin g × Fin g) ⊕ (Fin g × Fin g) ⊕ (Fin g × Fin g) ⊕
        Fin ℓ ⊕ Fin (ℓ + 1) ⊕ Fin ℓ where
  toFun
    | .S i j => .inl (i, j)
    | .X i k => .inr (.inl (i, k))
    | .Y k j => .inr (.inr (.inl (k, j)))
    | .Z p => .inr (.inr (.inr (.inl p)))
    | .O q => .inr (.inr (.inr (.inr (.inl q))))
    | .T r => .inr (.inr (.inr (.inr (.inr r))))
  invFun
    | .inl (i, j) => .S i j
    | .inr (.inl (i, k)) => .X i k
    | .inr (.inr (.inl (k, j))) => .Y k j
    | .inr (.inr (.inr (.inl p))) => .Z p
    | .inr (.inr (.inr (.inr (.inl q)))) => .O q
    | .inr (.inr (.inr (.inr (.inr r)))) => .T r
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | _ | _ | _ <;> rfl

/-- `Fintype` instance for `LeeNT g ℓ`. -/
instance (g ℓ : Nat) : Fintype (LeeNT g ℓ) :=
  Fintype.ofEquiv _ (leeNTEquiv g ℓ).symm

/-- Exact nonterminal count `|LeeNT g ℓ| = 3 * g² + 3 * ℓ + 1`. -/
theorem card_leeNT (g ℓ : Nat) :
    Fintype.card (LeeNT g ℓ) = 3 * g ^ 2 + 3 * ℓ + 1 := by
  rw [Fintype.card_congr (leeNTEquiv g ℓ)]
  simp [Fintype.card_sum, Fintype.card_prod]
  ring

/-- Helper packing `(i₁ : Fin g)` and `(i₂ : Fin ℓ)` into `Fin (g * ℓ)`. -/
def packIdx {g ℓ : Nat} (i₁ : Fin g) (i₂ : Fin ℓ) : Fin (g * ℓ) :=
  ⟨i₁.val * ℓ + i₂.val, by
    have h1 : i₁.val + 1 ≤ g := i₁.isLt
    have h2 : i₂.val < ℓ := i₂.isLt
    nlinarith⟩

/-- **Lee (2002) Explicit CNF C-Grammar (`leeGrammar`):**
Encodes `(g * ℓ) × (g * ℓ)` Boolean matrices `A, B` into binary rules `X_{i₁, k₁} → Z_{i₂} O_{k₂}`,
`Y_{k₁, j₁} → O_{ℓ - 1 - k₂} T_{j₂}`, and `S_{i₁, j₁} → X_{i₁, k₁} Y_{k₁, j₁}` over the
constant `3`-symbol alphabet `Fin 3`. -/
def leeGrammar {g ℓ : Nat} (hg : 0 < g) (_hℓ : 0 < ℓ) (A B : BoolMat (g * ℓ)) :
    CNFGrammar (Fin 3) (LeeNT g ℓ) where
  start := .S ⟨0, hg⟩ ⟨0, hg⟩
  terminal nt sym :=
    match nt with
    | .Z p => decide (p.val = 0 ∧ sym = 0)
    | .O q => decide (q.val = 0 ∧ sym = 1)
    | .T r => decide (r.val = 0 ∧ sym = 2)
    | _ => false
  binary lhs b c :=
    match lhs with
    | .Z p' =>
        match b, c with
        | .Z p0, .Z p => decide (p0.val = 0 ∧ p'.val = p.val + 1)
        | _, _ => false
    | .O q' =>
        match b, c with
        | .O q0, .O q => decide (q0.val = 0 ∧ q'.val = q.val + 1)
        | _, _ => false
    | .T r' =>
        match b, c with
        | .T r0, .T r => decide (r0.val = 0 ∧ r'.val = r.val + 1)
        | _, _ => false
    | .X i₁ k₁ =>
        match b, c with
        | .Z i₂, .O k₂ =>
            if hk : k₂.val < ℓ then A (packIdx i₁ i₂) (packIdx k₁ ⟨k₂.val, hk⟩) else false
        | _, _ => false
    | .Y k₁ j₁ =>
        match b, c with
        | .O k₂', .T j₂ =>
            if hk : k₂'.val < ℓ then
              B (packIdx k₁ ⟨ℓ - 1 - k₂'.val, by omega⟩) (packIdx j₁ j₂)
            else false
        | _, _ => false
    | .S i₁ j₁ =>
        match b, c with
        | .X i₁' k₁, .Y k₁' j₁' => decide (i₁ = i₁' ∧ j₁ = j₁' ∧ k₁ = k₁')
        | _, _ => false

/-- Fixed `3`-symbol delimiter string `w = 0^ℓ ++ 1^{ℓ+1} ++ 2^ℓ` of length `3 * ℓ + 1`. -/
def leeString (ℓ : Nat) : List (Fin 3) :=
  List.replicate ℓ 0 ++ List.replicate (ℓ + 1) 1 ++ List.replicate ℓ 2

/-- Length of `leeString ℓ` is `3 * ℓ + 1`. -/
theorem leeString_length (ℓ : Nat) : (leeString ℓ).length = 3 * ℓ + 1 := by
  simp only [leeString, List.length_append, List.length_replicate]
  omega

/-- Exact substring of `leeString ℓ` between `L = ℓ - 1 - i₂` and `R = 2 * ℓ + 2 + j₂`. -/
theorem wordSlice_leeString (ℓ : Nat) (i₂ j₂ : Fin ℓ) :
    wordSlice (leeString ℓ) (ℓ - 1 - i₂.val) (2 * ℓ + 2 + j₂.val) =
      List.replicate (i₂.val + 1) 0 ++ List.replicate (ℓ + 1) 1 ++
        List.replicate (j₂.val + 1) 2 := by
  have hi₂ : i₂.val < ℓ := i₂.isLt
  have hj₂ : j₂.val < ℓ := j₂.isLt
  let L := ℓ - 1 - i₂.val
  let R := 2 * ℓ + 2 + j₂.val
  have hL : L ≤ ℓ := by omega
  have hdrop : (leeString ℓ).drop L =
      (List.replicate (i₂.val + 1) 0 ++ List.replicate (ℓ + 1) 1) ++ List.replicate ℓ 2 := by
    have hL_len : L ≤ (List.replicate ℓ (0 : Fin 3)).length := by simp; omega
    simp only [leeString, List.append_assoc, List.drop_append_of_le_length hL_len]
    rw [List.drop_replicate]
    congr 1
    · congr 1; omega
  have hsub : R - L = (i₂.val + 1) + (ℓ + 1) + (j₂.val + 1) := by omega
  rw [wordSlice, hdrop, hsub, List.take_append]
  let pre : List (Fin 3) := List.replicate (i₂.val + 1) 0 ++ List.replicate (ℓ + 1) 1
  have hlen_pre : pre.length = (i₂.val + 1) + (ℓ + 1) := by simp [pre]
  have htake_pre : pre.take ((i₂.val + 1) + (ℓ + 1) + (j₂.val + 1)) = pre :=
    List.take_of_length_le (by omega)
  have hsub_pre : (i₂.val + 1) + (ℓ + 1) + (j₂.val + 1) - pre.length = j₂.val + 1 := by omega
  change pre.take ((i₂.val + 1) + (ℓ + 1) + (j₂.val + 1)) ++
      (List.replicate ℓ (2 : Fin 3)).take
        ((i₂.val + 1) + (ℓ + 1) + (j₂.val + 1) - pre.length) =
      pre ++ List.replicate (j₂.val + 1) 2
  rw [htake_pre, hsub_pre, List.take_replicate, Nat.min_eq_left (by omega)]

private theorem derives_Z_iff {g ℓ : Nat} (hg : 0 < g) (hℓ : 0 < ℓ) (A B : BoolMat (g * ℓ))
    (p : Fin ℓ) (u : List (Fin 3)) :
    Derives (leeGrammar hg hℓ A B) (.Z p) u ↔ u = List.replicate (p.val + 1) 0 := by
  constructor
  · intro hder
    suffices hgen : ∀ (nt : LeeNT g ℓ) (v : List (Fin 3)),
        Derives (leeGrammar hg hℓ A B) nt v →
        ∀ p' : Fin ℓ, nt = .Z p' → v = List.replicate (p'.val + 1) 0 from
      hgen (.Z p) u hder p rfl
    intro nt v h
    induction h with
    | @term nt a ht =>
        intro p' hnt
        subst hnt
        simp [leeGrammar] at ht
        rcases ht with ⟨hp0, rfl⟩
        simp [hp0]
    | @bin nt b c u₁ u₂ hbin hb hc ihb ihc =>
        intro p' hnt
        subst hnt
        dsimp only [leeGrammar] at hbin
        split at hbin <;> try exact absurd hbin Bool.false_ne_true
        rename_i p0 p1
        simp only [decide_eq_true_eq] at hbin
        rcases hbin with ⟨hp0, hpeq⟩
        have hu1 := ihb p0 rfl
        have hu2 := ihc p1 rfl
        rw [hu1, hu2, hp0, hpeq]
        simp only [Nat.zero_add, List.replicate_one, List.singleton_append]
        rfl
  · intro hu
    subst hu
    suffices hgen : ∀ n : Nat, ∀ p : Fin ℓ, p.val = n →
        Derives (leeGrammar hg hℓ A B) (.Z p) (List.replicate (n + 1) 0) from
      hgen p.val p rfl
    intro n
    induction n with
    | zero =>
        intro p hp
        have ht : (leeGrammar hg hℓ A B).terminal (.Z p) 0 = true := by
          simp [leeGrammar, hp]
        exact Derives.term ht
    | succ n ih =>
        intro p hp
        have hp_lt : n < ℓ := by omega
        have hb : (leeGrammar hg hℓ A B).binary (.Z p) (.Z ⟨0, hℓ⟩) (.Z ⟨n, hp_lt⟩) = true := by
          simp [leeGrammar, hp]
        have h1 : Derives (leeGrammar hg hℓ A B) (.Z ⟨0, hℓ⟩) [0] :=
          Derives.term (by simp [leeGrammar] : (leeGrammar hg hℓ A B).terminal (.Z ⟨0, hℓ⟩) 0 = true)
        have h2 := ih ⟨n, hp_lt⟩ rfl
        exact Derives.bin hb h1 h2

private theorem derives_O_iff {g ℓ : Nat} (hg : 0 < g) (hℓ : 0 < ℓ) (A B : BoolMat (g * ℓ))
    (q : Fin (ℓ + 1)) (u : List (Fin 3)) :
    Derives (leeGrammar hg hℓ A B) (.O q) u ↔ u = List.replicate (q.val + 1) 1 := by
  constructor
  · intro hder
    suffices hgen : ∀ (nt : LeeNT g ℓ) (v : List (Fin 3)),
        Derives (leeGrammar hg hℓ A B) nt v →
        ∀ q' : Fin (ℓ + 1), nt = .O q' → v = List.replicate (q'.val + 1) 1 from
      hgen (.O q) u hder q rfl
    intro nt v h
    induction h with
    | @term nt a ht =>
        intro q' hnt
        subst hnt
        simp [leeGrammar] at ht
        rcases ht with ⟨hq0, rfl⟩
        simp [hq0]
    | @bin nt b c u₁ u₂ hbin hb hc ihb ihc =>
        intro q' hnt
        subst hnt
        dsimp only [leeGrammar] at hbin
        split at hbin <;> try exact absurd hbin Bool.false_ne_true
        rename_i q0 q1
        simp only [decide_eq_true_eq] at hbin
        rcases hbin with ⟨hq0, hqeq⟩
        have hu1 := ihb q0 rfl
        have hu2 := ihc q1 rfl
        rw [hu1, hu2, hq0, hqeq]
        simp only [Nat.zero_add, List.replicate_one, List.singleton_append]
        rfl
  · intro hu
    subst hu
    suffices hgen : ∀ n : Nat, ∀ q : Fin (ℓ + 1), q.val = n →
        Derives (leeGrammar hg hℓ A B) (.O q) (List.replicate (n + 1) 1) from
      hgen q.val q rfl
    intro n
    induction n with
    | zero =>
        intro q hq
        have hqz : q = 0 := Fin.ext hq
        have ht : (leeGrammar hg hℓ A B).terminal (.O q) 1 = true := by
          simp [leeGrammar, hqz]
        exact Derives.term ht
    | succ n ih =>
        intro q hq
        have hq_lt : n < ℓ + 1 := by omega
        have hb : (leeGrammar hg hℓ A B).binary (.O q)
            (.O ⟨0, Nat.zero_lt_succ ℓ⟩) (.O ⟨n, hq_lt⟩) = true := by
          simp [leeGrammar, hq]
        have h1 : Derives (leeGrammar hg hℓ A B) (.O ⟨0, Nat.zero_lt_succ ℓ⟩) [1] :=
          Derives.term (by simp [leeGrammar] :
            (leeGrammar hg hℓ A B).terminal (.O ⟨0, Nat.zero_lt_succ ℓ⟩) 1 = true)
        have h2 := ih ⟨n, hq_lt⟩ rfl
        exact Derives.bin hb h1 h2

private theorem derives_T_iff {g ℓ : Nat} (hg : 0 < g) (hℓ : 0 < ℓ) (A B : BoolMat (g * ℓ))
    (r : Fin ℓ) (u : List (Fin 3)) :
    Derives (leeGrammar hg hℓ A B) (.T r) u ↔ u = List.replicate (r.val + 1) 2 := by
  constructor
  · intro hder
    suffices hgen : ∀ (nt : LeeNT g ℓ) (v : List (Fin 3)),
        Derives (leeGrammar hg hℓ A B) nt v →
        ∀ r' : Fin ℓ, nt = .T r' → v = List.replicate (r'.val + 1) 2 from
      hgen (.T r) u hder r rfl
    intro nt v h
    induction h with
    | @term nt a ht =>
        intro r' hnt
        subst hnt
        simp [leeGrammar] at ht
        rcases ht with ⟨hr0, rfl⟩
        simp [hr0]
    | @bin nt b c u₁ u₂ hbin hb hc ihb ihc =>
        intro r' hnt
        subst hnt
        dsimp only [leeGrammar] at hbin
        split at hbin <;> try exact absurd hbin Bool.false_ne_true
        rename_i r0 r1
        simp only [decide_eq_true_eq] at hbin
        rcases hbin with ⟨hr0, hreq⟩
        have hu1 := ihb r0 rfl
        have hu2 := ihc r1 rfl
        rw [hu1, hu2, hr0, hreq]
        simp only [Nat.zero_add, List.replicate_one, List.singleton_append]
        rfl
  · intro hu
    subst hu
    suffices hgen : ∀ n : Nat, ∀ r : Fin ℓ, r.val = n →
        Derives (leeGrammar hg hℓ A B) (.T r) (List.replicate (n + 1) 2) from
      hgen r.val r rfl
    intro n
    induction n with
    | zero =>
        intro r hr
        have ht : (leeGrammar hg hℓ A B).terminal (.T r) 2 = true := by
          simp [leeGrammar, hr]
        exact Derives.term ht
    | succ n ih =>
        intro r hr
        have hr_lt : n < ℓ := by omega
        have hb : (leeGrammar hg hℓ A B).binary (.T r) (.T ⟨0, hℓ⟩) (.T ⟨n, hr_lt⟩) = true := by
          simp [leeGrammar, hr]
        have h1 : Derives (leeGrammar hg hℓ A B) (.T ⟨0, hℓ⟩) [2] :=
          Derives.term (by simp [leeGrammar] : (leeGrammar hg hℓ A B).terminal (.T ⟨0, hℓ⟩) 2 = true)
        have h2 := ih ⟨n, hr_lt⟩ rfl
        exact Derives.bin hb h1 h2

private theorem derives_X_iff {g ℓ : Nat} (hg : 0 < g) (hℓ : 0 < ℓ) (A B : BoolMat (g * ℓ))
    (i₁ k₁ : Fin g) (u : List (Fin 3)) :
    Derives (leeGrammar hg hℓ A B) (.X i₁ k₁) u ↔
      ∃ i₂ k₂ : Fin ℓ, A (packIdx i₁ i₂) (packIdx k₁ k₂) = true ∧
        u = List.replicate (i₂.val + 1) 0 ++ List.replicate (k₂.val + 1) 1 := by
  constructor
  · intro hder
    cases hder with
    | term ht => simp [leeGrammar] at ht
    | @bin _ b c u₁ u₂ hbin hb hc =>
        dsimp only [leeGrammar] at hbin
        split at hbin <;> try exact absurd hbin Bool.false_ne_true
        rename_i i₂ k₂'
        split at hbin
        · next hk =>
          have hu1 := (derives_Z_iff hg hℓ A B i₂ u₁).mp hb
          have hu2 := (derives_O_iff hg hℓ A B k₂' u₂).mp hc
          refine ⟨i₂, ⟨k₂'.val, hk⟩, hbin, ?_⟩
          rw [hu1, hu2]
        · cases hbin
  · rintro ⟨i₂, k₂, hA, rfl⟩
    let k₂' : Fin (ℓ + 1) := ⟨k₂.val, Nat.lt_succ_of_lt k₂.isLt⟩
    have hbin : (leeGrammar hg hℓ A B).binary (.X i₁ k₁) (.Z i₂) (.O k₂') = true := by
      simp [leeGrammar, k₂', k₂.isLt, hA]
    have h1 := (derives_Z_iff hg hℓ A B i₂ (List.replicate (i₂.val + 1) 0)).mpr rfl
    have h2 := (derives_O_iff hg hℓ A B k₂' (List.replicate (k₂.val + 1) 1)).mpr rfl
    exact Derives.bin hbin h1 h2

private theorem derives_Y_iff {g ℓ : Nat} (hg : 0 < g) (hℓ : 0 < ℓ) (A B : BoolMat (g * ℓ))
    (k₁ j₁ : Fin g) (u : List (Fin 3)) :
    Derives (leeGrammar hg hℓ A B) (.Y k₁ j₁) u ↔
      ∃ k₂ j₂ : Fin ℓ, B (packIdx k₁ k₂) (packIdx j₁ j₂) = true ∧
        u = List.replicate (ℓ - k₂.val) 1 ++ List.replicate (j₂.val + 1) 2 := by
  constructor
  · intro hder
    cases hder with
    | term ht => simp [leeGrammar] at ht
    | @bin _ b c u₁ u₂ hbin hb hc =>
        dsimp only [leeGrammar] at hbin
        split at hbin <;> try exact absurd hbin Bool.false_ne_true
        rename_i k₂' j₂
        split at hbin
        · next hk =>
          have hu1 := (derives_O_iff hg hℓ A B k₂' u₁).mp hb
          have hu2 := (derives_T_iff hg hℓ A B j₂ u₂).mp hc
          let k₂ : Fin ℓ := ⟨ℓ - 1 - k₂'.val, by omega⟩
          have hsub : ℓ - k₂.val = k₂'.val + 1 := by simp [k₂]; omega
          refine ⟨k₂, j₂, hbin, ?_⟩
          rw [hu1, hu2, hsub]
        · cases hbin
  · rintro ⟨k₂, j₂, hB, rfl⟩
    let k₂' : Fin (ℓ + 1) := ⟨ℓ - 1 - k₂.val, by omega⟩
    have hk' : k₂'.val < ℓ := by simp [k₂']; omega
    have hsub : ℓ - 1 - k₂'.val = k₂.val := by simp [k₂']; omega
    have hbin : (leeGrammar hg hℓ A B).binary (.Y k₁ j₁) (.O k₂') (.T j₂) = true := by
      simp [leeGrammar, hk']
      have hfin : (⟨ℓ - 1 - k₂'.val, by omega⟩ : Fin ℓ) = k₂ := Fin.ext hsub
      rwa [hfin]
    have hsub2 : k₂'.val + 1 = ℓ - k₂.val := by simp [k₂']; omega
    have h1 := (derives_O_iff hg hℓ A B k₂' (List.replicate (ℓ - k₂.val) 1)).mpr
      (by rw [hsub2])
    have h2 := (derives_T_iff hg hℓ A B j₂ (List.replicate (j₂.val + 1) 2)).mpr rfl
    exact Derives.bin hbin h1 h2

private theorem replicate_012_eq {a₁ a₂ b₁ b₂ c₁ c₂ : Nat}
    (h : List.replicate a₁ (0 : Fin 3) ++ List.replicate b₁ 1 ++ List.replicate c₁ 2 =
         List.replicate a₂ (0 : Fin 3) ++ List.replicate b₂ 1 ++ List.replicate c₂ 2) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have h0 := congrArg (List.count (0 : Fin 3)) h
  have h1 := congrArg (List.count (1 : Fin 3)) h
  have h2 := congrArg (List.count (2 : Fin 3)) h
  simp only [List.count_append, List.count_replicate] at h0 h1 h2
  norm_num at h0 h1 h2
  exact ⟨h0, h1, h2⟩

/-- **Exact Bidirectional Equivalence for Lee (2002) (`lee02_derives_iff_bmmMul`):**
For every block pair `(i₁, j₁)` and offset pair `(i₂, j₂)`, entry `(i, j)` of `A ·_{BMM} B`
(where `i = i₁ · ℓ + i₂`, `j = j₁ · ℓ + j₂`) is `true` iff `leeGrammar` derives the corresponding
slice of `leeString ℓ` from nonterminal `.S i₁ j₁`. -/
theorem lee02_derives_iff_bmmMul {g ℓ : Nat} (hg : 0 < g) (hℓ : 0 < ℓ)
    (A B : BoolMat (g * ℓ)) (i₁ j₁ : Fin g) (i₂ j₂ : Fin ℓ) :
    bmmMul A B (packIdx i₁ i₂) (packIdx j₁ j₂) = true ↔
      Derives (leeGrammar hg hℓ A B) (.S i₁ j₁)
        (wordSlice (leeString ℓ) (ℓ - 1 - i₂.val) (2 * ℓ + 2 + j₂.val)) := by
  rw [wordSlice_leeString, bmmMul_eq_true_iff]
  constructor
  · rintro ⟨k, hA, hB⟩
    let k₁ : Fin g := ⟨k.val / ℓ, Nat.div_lt_of_lt_mul (Nat.mul_comm g ℓ ▸ k.isLt)⟩
    let k₂ : Fin ℓ := ⟨k.val % ℓ, Nat.mod_lt _ hℓ⟩
    have hk_eq : packIdx k₁ k₂ = k := by
      apply Fin.ext
      simp only [packIdx, k₁, k₂]
      rw [Nat.mul_comm (k.val / ℓ) ℓ, Nat.div_add_mod]
    rw [← hk_eq] at hA hB
    have hbin : (leeGrammar hg hℓ A B).binary (.S i₁ j₁) (.X i₁ k₁) (.Y k₁ j₁) = true := by
      simp [leeGrammar]
    have hX := (derives_X_iff hg hℓ A B i₁ k₁ _).mpr ⟨i₂, k₂, hA, rfl⟩
    have hY := (derives_Y_iff hg hℓ A B k₁ j₁ _).mpr ⟨k₂, j₂, hB, rfl⟩
    have hjoin := Derives.bin hbin hX hY
    have hrep : (List.replicate (i₂.val + 1) (0 : Fin 3) ++ List.replicate (k₂.val + 1) 1) ++
        (List.replicate (ℓ - k₂.val) 1 ++ List.replicate (j₂.val + 1) 2) =
        List.replicate (i₂.val + 1) 0 ++ List.replicate (ℓ + 1) 1 ++
          List.replicate (j₂.val + 1) 2 := by
      have h1sum : (k₂.val + 1) + (ℓ - k₂.val) = ℓ + 1 := by omega
      simp only [List.append_assoc]
      congr 1
      rw [← List.append_assoc, ← List.replicate_add, h1sum]
    rwa [hrep] at hjoin
  · intro hder
    generalize hu : (List.replicate (i₂.val + 1) (0 : Fin 3) ++ List.replicate (ℓ + 1) 1 ++
      List.replicate (j₂.val + 1) 2) = u at hder
    cases hder with
    | term ht => simp [leeGrammar] at ht
    | @bin _ b c u₁ u₂ hbin hb hc =>
        dsimp only [leeGrammar] at hbin
        split at hbin <;> try exact absurd hbin Bool.false_ne_true
        rename_i i₁' k₁' k₁'' j₁'
        simp only [decide_eq_true_eq] at hbin
        rcases hbin with ⟨rfl, rfl, hkeq⟩
        subst hkeq
        obtain ⟨i₂', k₂', hA, hu1⟩ := (derives_X_iff hg hℓ A B i₁ k₁' u₁).mp hb
        obtain ⟨k₂'', j₂', hB, hu2⟩ := (derives_Y_iff hg hℓ A B k₁' j₁ u₂).mp hc
        have hEq : List.replicate (i₂'.val + 1) (0 : Fin 3) ++
            List.replicate ((k₂'.val + 1) + (ℓ - k₂''.val)) 1 ++
            List.replicate (j₂'.val + 1) 2 =
            List.replicate (i₂.val + 1) 0 ++ List.replicate (ℓ + 1) 1 ++
            List.replicate (j₂.val + 1) 2 := by
          have h11 : List.replicate ((k₂'.val + 1) + (ℓ - k₂''.val)) (1 : Fin 3) =
              List.replicate (k₂'.val + 1) 1 ++ List.replicate (ℓ - k₂''.val) 1 :=
            List.replicate_add _ _ _
          rw [h11, hu, hu1, hu2]
          simp only [List.append_assoc]
        obtain ⟨h0, h1, h2⟩ := replicate_012_eq hEq
        have hi_eq : i₂' = i₂ := Fin.ext (by omega)
        have hj_eq : j₂' = j₂ := Fin.ext (by omega)
        have hk_eq : k₂'' = k₂' := Fin.ext (by have := k₂'.isLt; have := k₂''.isLt; omega)
        rw [hi_eq] at hA
        rw [hk_eq, hj_eq] at hB
        exact ⟨packIdx k₁' k₂', hA, hB⟩

/-- Exact rule-count bound for `leeGrammar`: at most `g³ + 2(g·ℓ)² + 3ℓ + 4` rules. -/
theorem leeGrammar_ruleCount_le {g ℓ : Nat} (hg : 0 < g) (hℓ : 0 < ℓ) (A B : BoolMat (g * ℓ)) :
    (leeGrammar hg hℓ A B).ruleCount ≤ g ^ 3 + 2 * (g * ℓ) ^ 2 + 3 * ℓ + 4 := by
  let G := leeGrammar hg hℓ A B
  let zSet : Finset (LeeNT g ℓ × LeeNT g ℓ × LeeNT g ℓ) :=
    (Finset.univ : Finset (Fin ℓ)).image fun p =>
      if h : p.val + 1 < ℓ then (.Z ⟨p.val + 1, h⟩, .Z ⟨0, hℓ⟩, .Z p)
      else (.Z ⟨0, hℓ⟩, .Z ⟨0, hℓ⟩, .Z p)
  let oSet : Finset (LeeNT g ℓ × LeeNT g ℓ × LeeNT g ℓ) :=
    (Finset.univ : Finset (Fin (ℓ + 1))).image fun q =>
      if h : q.val + 1 < ℓ + 1 then (.O ⟨q.val + 1, h⟩, .O ⟨0, Nat.zero_lt_succ ℓ⟩, .O q)
      else (.O ⟨0, Nat.zero_lt_succ ℓ⟩, .O ⟨0, Nat.zero_lt_succ ℓ⟩, .O q)
  let tSet : Finset (LeeNT g ℓ × LeeNT g ℓ × LeeNT g ℓ) :=
    (Finset.univ : Finset (Fin ℓ)).image fun r =>
      if h : r.val + 1 < ℓ then (.T ⟨r.val + 1, h⟩, .T ⟨0, hℓ⟩, .T r)
      else (.T ⟨0, hℓ⟩, .T ⟨0, hℓ⟩, .T r)
  let xSet : Finset (LeeNT g ℓ × LeeNT g ℓ × LeeNT g ℓ) :=
    (Finset.univ : Finset (Fin g × Fin g × Fin ℓ × Fin ℓ)).image fun p =>
      (.X p.1 p.2.1, .Z p.2.2.1, .O ⟨p.2.2.2.val, Nat.lt_succ_of_lt p.2.2.2.isLt⟩)
  let ySet : Finset (LeeNT g ℓ × LeeNT g ℓ × LeeNT g ℓ) :=
    (Finset.univ : Finset (Fin g × Fin g × Fin ℓ × Fin ℓ)).image fun p =>
      (.Y p.1 p.2.1, .O ⟨p.2.2.1.val, Nat.lt_succ_of_lt p.2.2.1.isLt⟩, .T p.2.2.2)
  let sSet : Finset (LeeNT g ℓ × LeeNT g ℓ × LeeNT g ℓ) :=
    (Finset.univ : Finset (Fin g × Fin g × Fin g)).image fun p =>
      (.S p.1 p.2.1, .X p.1 p.2.2, .Y p.2.2 p.2.1)
  have hbin_sub : G.binaryRules ⊆ zSet ∪ oSet ∪ tSet ∪ xSet ∪ ySet ∪ sSet := by
    intro r hr
    rw [CNFGrammar.binaryRules, Finset.mem_filter] at hr
    rcases r with ⟨lhs, b, c⟩
    have htrue := hr.2
    cases lhs with
    | S i₁ j₁ =>
        dsimp only [G, leeGrammar] at htrue
        split at htrue <;> try exact absurd htrue Bool.false_ne_true
        rename_i i₁' k₁ k₁' j₁'
        simp only [decide_eq_true_eq] at htrue
        rcases htrue with ⟨rfl, rfl, rfl⟩
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, sSet]
        right; exact ⟨(i₁, j₁, k₁), rfl⟩
    | X i₁ k₁ =>
        dsimp only [G, leeGrammar] at htrue
        split at htrue <;> try exact absurd htrue Bool.false_ne_true
        rename_i i₂ k₂
        split at htrue
        · next hk =>
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, xSet]
          left; left; right; exact ⟨(i₁, k₁, i₂, ⟨k₂.val, hk⟩), rfl⟩
        · cases htrue
    | Y k₁ j₁ =>
        dsimp only [G, leeGrammar] at htrue
        split at htrue <;> try exact absurd htrue Bool.false_ne_true
        rename_i k₂' j₂
        split at htrue
        · next hk =>
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, ySet]
          left; right; exact ⟨(k₁, j₁, ⟨k₂'.val, hk⟩, j₂), rfl⟩
        · cases htrue
    | Z p' =>
        dsimp only [G, leeGrammar] at htrue
        split at htrue <;> try exact absurd htrue Bool.false_ne_true
        rename_i p0 p
        simp only [decide_eq_true_eq] at htrue
        rcases htrue with ⟨hp0, hpeq⟩
        have hp0' : p0 = ⟨0, hℓ⟩ := Fin.ext hp0
        have hplt : p.val + 1 < ℓ := by omega
        have hp'' : p' = ⟨p.val + 1, hplt⟩ := Fin.ext hpeq
        subst hp0'; subst hp''
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, zSet]
        left; left; left; left; left; exact ⟨p, by simp [hplt]⟩
    | O q' =>
        dsimp only [G, leeGrammar] at htrue
        split at htrue <;> try exact absurd htrue Bool.false_ne_true
        rename_i q0 q
        simp only [decide_eq_true_eq] at htrue
        rcases htrue with ⟨hq0, hqeq⟩
        have hq0' : q0 = ⟨0, Nat.zero_lt_succ ℓ⟩ := Fin.ext hq0
        have hqlt : q.val + 1 < ℓ + 1 := by omega
        have hq'' : q' = ⟨q.val + 1, hqlt⟩ := Fin.ext hqeq
        subst hq0'; subst hq''
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, oSet]
        left; left; left; left; right; exact ⟨q, by simp [hqlt]⟩
    | T r' =>
        dsimp only [G, leeGrammar] at htrue
        split at htrue <;> try exact absurd htrue Bool.false_ne_true
        rename_i r0 r
        simp only [decide_eq_true_eq] at htrue
        rcases htrue with ⟨hr0, hreq⟩
        have hr0' : r0 = ⟨0, hℓ⟩ := Fin.ext hr0
        have hrlt : r.val + 1 < ℓ := by omega
        have hr'' : r' = ⟨r.val + 1, hrlt⟩ := Fin.ext hreq
        subst hr0'; subst hr''
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, tSet]
        left; left; left; right; exact ⟨r, by simp [hrlt]⟩
  have hz : zSet.card ≤ ℓ := le_trans Finset.card_image_le (by simp)
  have ho : oSet.card ≤ ℓ + 1 := le_trans Finset.card_image_le (by simp)
  have ht : tSet.card ≤ ℓ := le_trans Finset.card_image_le (by simp)
  have hx : xSet.card ≤ (g * ℓ) ^ 2 := by
    have hc : xSet.card ≤ (Finset.univ : Finset (Fin g × Fin g × Fin ℓ × Fin ℓ)).card :=
      Finset.card_image_le
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hc
    have hmul : g * (g * (ℓ * ℓ)) = (g * ℓ) ^ 2 := by ring
    omega
  have hy : ySet.card ≤ (g * ℓ) ^ 2 := by
    have hc : ySet.card ≤ (Finset.univ : Finset (Fin g × Fin g × Fin ℓ × Fin ℓ)).card :=
      Finset.card_image_le
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hc
    have hmul : g * (g * (ℓ * ℓ)) = (g * ℓ) ^ 2 := by ring
    omega
  have hs : sSet.card ≤ g ^ 3 := by
    have hc : sSet.card ≤ (Finset.univ : Finset (Fin g × Fin g × Fin g)).card :=
      Finset.card_image_le
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hc
    have hmul : g * (g * g) = g ^ 3 := by ring
    omega
  have hterm_sub : G.terminalRules ⊆
      ({(LeeNT.Z ⟨0, hℓ⟩, (0 : Fin 3)),
        (LeeNT.O ⟨0, Nat.zero_lt_succ ℓ⟩, 1),
        (LeeNT.T ⟨0, hℓ⟩, 2)} : Finset (LeeNT g ℓ × Fin 3)) := by
    intro r hr
    rw [CNFGrammar.terminalRules, Finset.mem_filter] at hr
    rcases r with ⟨nt, sym⟩
    have htrue := hr.2
    dsimp only [G, leeGrammar] at htrue
    cases nt <;> try exact absurd htrue Bool.false_ne_true
    · rename_i p
      simp only [decide_eq_true_eq] at htrue
      rcases htrue with ⟨h0, rfl⟩
      have hp : p = ⟨0, hℓ⟩ := Fin.ext h0
      subst hp; simp
    · rename_i q
      simp only [decide_eq_true_eq] at htrue
      rcases htrue with ⟨h0, rfl⟩
      have hq : q = ⟨0, Nat.zero_lt_succ ℓ⟩ := Fin.ext h0
      subst hq; simp
    · rename_i t
      simp only [decide_eq_true_eq] at htrue
      rcases htrue with ⟨h0, rfl⟩
      have ht : t = ⟨0, hℓ⟩ := Fin.ext h0
      subst ht; simp
  have hterm_card : G.terminalRules.card ≤ 3 :=
    le_trans (Finset.card_le_card hterm_sub) (by
      have : ({(LeeNT.Z ⟨0, hℓ⟩, (0 : Fin 3)),
        (LeeNT.O ⟨0, Nat.zero_lt_succ ℓ⟩, 1),
        (LeeNT.T ⟨0, hℓ⟩, 2)} : Finset (LeeNT g ℓ × Fin 3)).card ≤ 3 :=
        Finset.card_le_three
      exact this)
  have hbin_card : G.binaryRules.card ≤ g ^ 3 + 2 * (g * ℓ) ^ 2 + 3 * ℓ + 1 := by
    have h1 := Finset.card_le_card hbin_sub
    have h2 := Finset.card_union_le (zSet ∪ oSet ∪ tSet ∪ xSet ∪ ySet) sSet
    have h3 := Finset.card_union_le (zSet ∪ oSet ∪ tSet ∪ xSet) ySet
    have h4 := Finset.card_union_le (zSet ∪ oSet ∪ tSet) xSet
    have h5 := Finset.card_union_le (zSet ∪ oSet) tSet
    have h6 := Finset.card_union_le zSet oSet
    omega
  change G.ruleCount ≤ g ^ 3 + 2 * (g * ℓ) ^ 2 + 3 * ℓ + 4
  rw [CNFGrammar.ruleCount]
  omega

/-- For canonical parameters `leeG m` and `leeEll m` (`1 ≤ m`), `leeGrammar` has at most
`25 * m²` rules. -/
theorem leeGrammar_canonical_ruleCount_le {m : Nat} (hm : 1 ≤ m) (A B : BoolMat m) :
    (leeGrammar (leeG_pos hm) (leeEll_pos m)
      (padBoolMat (le_leeG_mul_leeEll hm) A)
      (padBoolMat (le_leeG_mul_leeEll hm) B)).ruleCount ≤ 25 * m ^ 2 := by
  have hle := leeGrammar_ruleCount_le (leeG_pos hm) (leeEll_pos m)
    (padBoolMat (le_leeG_mul_leeEll hm) A) (padBoolMat (le_leeG_mul_leeEll hm) B)
  have hg3 := leeG_cube_le hm
  have hgl : (leeG m * leeEll m) ^ 2 ≤ (2 * m) ^ 2 :=
    Nat.pow_le_pow_left (leeG_mul_leeEll_le hm) 2
  have hℓ : leeEll m ≤ m := leeEll_le_self hm
  have hm2 : m ≤ m ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) m
  have h1m2 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm
  nlinarith

/-! ## Section 2: Fine-Grained BMM-to-CFG Reduction and Bidirectional Equivalence -/

/-- A CFG c-parser returns the full `(n + 1) × (n + 1)` nonterminal derivation table
`nonAssocClosure G (initWordMat G w)` for every CNF grammar `G` and word `w`, paired with a
declared operation cost `cost G w`. -/
structure CFGCParser where
  -- Parse table evaluation returning an `(n + 1) × (n + 1)` nonterminal closure matrix.
  parse : {Alpha V : Type} → [Fintype V] → [DecidableEq V] →
    CNFGrammar Alpha V → (w : List Alpha) → NTMat (w.length + 1) V
  -- Declared operation cost on grammar `G` and input word `w`.
  cost : {Alpha V : Type} → [Fintype V] → [Fintype Alpha] → [DecidableEq V] → [DecidableEq Alpha] →
    CNFGrammar Alpha V → List Alpha → ℝ
  -- Nonnegativity of cost.
  cost_nonneg : ∀ {Alpha V : Type} [Fintype V] [Fintype Alpha] [DecidableEq V] [DecidableEq Alpha]
    (G : CNFGrammar Alpha V) (w : List Alpha), 0 ≤ cost G w
  -- Exact equivalence with the non-associative transitive closure of `initWordMat G w`.
  correct : ∀ {Alpha V : Type} [Fintype V] [DecidableEq V]
    (G : CNFGrammar Alpha V) (w : List Alpha),
    parse G w = nonAssocClosure G (initWordMat G w)

/-- A Boolean matrix multiplication solver computing `bmmMul A B` for every `m × m` pair, paired
with a declared operation cost `cost A B`. -/
structure BMMSolver where
  -- Matrix product evaluation function.
  solve : {m : Nat} → BoolMat m → BoolMat m → BoolMat m
  -- Declared operation cost on `(A, B)`.
  cost : {m : Nat} → BoolMat m → BoolMat m → ℝ
  -- Nonnegativity of cost.
  cost_nonneg : ∀ {m : Nat} (A B : BoolMat m), 0 ≤ cost A B
  -- Exact semantic agreement with `bmmMul`.
  correct : ∀ {m : Nat} (A B : BoolMat m), solve A B = bmmMul A B

/-- Existence of a CFG c-parser running in time `O(|G|^c · (|w| + 1)^{3 - ε})` for `ε > 0`. -/
def HasPolyGrammarSubcubicCFGCParser (c : ℝ) : Prop :=
  ∃ (P : CFGCParser) (C ε : ℝ), 0 ≤ C ∧ 0 < ε ∧
    ∀ {Alpha V : Type} [Fintype V] [Fintype Alpha] [DecidableEq V] [DecidableEq Alpha]
      (G : CNFGrammar Alpha V) (w : List Alpha),
      P.cost G w ≤ C * ((G.ruleCount + 1 : Nat) : ℝ) ^ c * ((w.length + 1 : Nat) : ℝ) ^ (3 - ε)

/-- Standard Lee (2002) hypothesis: existence of a CFG c-parser running in time
`O(|G| · (|w| + 1)^{3 - ε})` (`c = 1`, `ε > 0`). -/
def HasSubcubicCFGCParser : Prop :=
  HasPolyGrammarSubcubicCFGCParser 1

/-- Existence of a Boolean matrix multiplication solver running in subcubic time `O(m^ω)`
(`2 ≤ ω < 3`). -/
def HasSubcubicBMM : Prop :=
  ∃ (S : BMMSolver) (C ω : ℝ), 0 ≤ C ∧ 2 ≤ ω ∧ ω < 3 ∧
    ∀ {m : Nat} (_hm : 1 ≤ m) (A B : BoolMat m), S.cost A B ≤ C * (m : ℝ) ^ ω

/-- Extract entry `(i, j)` of the `m × m` BMM product from a `CFGCParser` table on `leeGrammar`
and `leeString (leeEll m)`. -/
def leeExtractBMM (P : CFGCParser) {m : Nat} (hm : 1 ≤ m) (A B : BoolMat m) : BoolMat m :=
  let ℓ := leeEll m
  let g := leeG m
  let A' := padBoolMat (le_leeG_mul_leeEll hm) A
  let B' := padBoolMat (le_leeG_mul_leeEll hm) B
  let G := leeGrammar (leeG_pos hm) (leeEll_pos m) A' B'
  let w := leeString ℓ
  let tbl := P.parse G w
  fun i j =>
    let i₁ : Fin g := ⟨i.val / ℓ, Nat.div_lt_of_lt_mul (by
      rw [Nat.mul_comm]; exact lt_of_lt_of_le i.isLt (le_leeG_mul_leeEll hm))⟩
    let i₂ : Fin ℓ := ⟨i.val % ℓ, Nat.mod_lt _ (leeEll_pos m)⟩
    let j₁ : Fin g := ⟨j.val / ℓ, Nat.div_lt_of_lt_mul (by
      rw [Nat.mul_comm]; exact lt_of_lt_of_le j.isLt (le_leeG_mul_leeEll hm))⟩
    let j₂ : Fin ℓ := ⟨j.val % ℓ, Nat.mod_lt _ (leeEll_pos m)⟩
    let L : Fin (w.length + 1) := ⟨ℓ - 1 - i₂.val, by
      rw [leeString_length]; have := i₂.isLt; omega⟩
    let R : Fin (w.length + 1) := ⟨2 * ℓ + 2 + j₂.val, by
      rw [leeString_length]; have := j₂.isLt; omega⟩
    decide (LeeNT.S i₁ j₁ ∈ tbl L R)

/-- Exactness of `leeExtractBMM`: `leeExtractBMM P hm A B = bmmMul A B`. -/
theorem leeExtractBMM_eq_bmmMul (P : CFGCParser) {m : Nat} (hm : 1 ≤ m) (A B : BoolMat m) :
    leeExtractBMM P hm A B = bmmMul A B := by
  ext i j
  dsimp only [leeExtractBMM]
  rw [P.correct]
  let ℓ := leeEll m
  let g := leeG m
  let A' := padBoolMat (le_leeG_mul_leeEll hm) A
  let B' := padBoolMat (le_leeG_mul_leeEll hm) B
  let i₁ : Fin g := ⟨i.val / ℓ, Nat.div_lt_of_lt_mul (by
    rw [Nat.mul_comm]; exact lt_of_lt_of_le i.isLt (le_leeG_mul_leeEll hm))⟩
  let i₂ : Fin ℓ := ⟨i.val % ℓ, Nat.mod_lt _ (leeEll_pos m)⟩
  let j₁ : Fin g := ⟨j.val / ℓ, Nat.div_lt_of_lt_mul (by
    rw [Nat.mul_comm]; exact lt_of_lt_of_le j.isLt (le_leeG_mul_leeEll hm))⟩
  let j₂ : Fin ℓ := ⟨j.val % ℓ, Nat.mod_lt _ (leeEll_pos m)⟩
  have hi_pack : packIdx i₁ i₂ = ⟨i.val, lt_of_lt_of_le i.isLt (le_leeG_mul_leeEll hm)⟩ := by
    apply Fin.ext
    simp only [packIdx, i₁, i₂]
    rw [Nat.mul_comm (i.val / ℓ) ℓ, Nat.div_add_mod]
  have hj_pack : packIdx j₁ j₂ = ⟨j.val, lt_of_lt_of_le j.isLt (le_leeG_mul_leeEll hm)⟩ := by
    apply Fin.ext
    simp only [packIdx, j₁, j₂]
    rw [Nat.mul_comm (j.val / ℓ) ℓ, Nat.div_add_mod]
  have hL_lt_R : (ℓ - 1 - i₂.val) < (2 * ℓ + 2 + j₂.val) := by
    have := leeEll_pos m; omega
  have hiff := lee02_derives_iff_bmmMul (leeG_pos hm) (leeEll_pos m) A' B' i₁ j₁ i₂ j₂
  rw [hi_pack, hj_pack, bmmMul_padBoolMat] at hiff
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, mem_nonAssocClosure_initWordMat_iff]
  constructor
  · rintro ⟨_, hder⟩
    exact hiff.mpr hder
  · intro hbmm
    exact ⟨hL_lt_R, hiff.mp hbmm⟩

/-- Helper bounding `(3 * leeEll m + 2 : ℝ) ^ (3 - ε)` in terms of `m` when `1 ≤ m`. -/
private theorem lee_string_cost_bound {m : Nat} (hm : 1 ≤ m) {ε : ℝ} (_hε : 0 < ε) :
    ((leeString (leeEll m)).length + 1 : ℝ) ^ (3 - ε) ≤
      (10 : ℝ) ^ (max (3 - ε) 0) * (m : ℝ) ^ (1 - min (ε / 3) 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlen_eq : ((leeString (leeEll m)).length + 1 : ℝ) = 3 * (leeEll m : ℝ) + 2 := by
    rw [leeString_length]; push_cast; ring
  have hlen1 : (1 : ℝ) ≤ ((leeString (leeEll m)).length + 1 : ℝ) := by
    have : 1 ≤ (leeString (leeEll m)).length + 1 := by omega
    exact_mod_cast this
  by_cases hε3 : ε ≤ 3
  · have h3ε : 0 ≤ 3 - ε := by linarith
    have hmax : max (3 - ε) 0 = 3 - ε := max_eq_left h3ε
    have hmin : min (ε / 3) 1 = ε / 3 := min_eq_left (by linarith)
    rw [hmax, hmin, hlen_eq]
    have hℓ_le := leeEll_cast_le_rpow hm
    have h1_le : (1 : ℝ) ≤ (leeEll m : ℝ) := by exact_mod_cast leeEll_pos m
    have hsum_le : 3 * (leeEll m : ℝ) + 2 ≤ 10 * (m : ℝ) ^ ((1 : ℝ) / 3) := by
      have : 3 * (leeEll m : ℝ) + 2 ≤ 5 * (leeEll m : ℝ) := by linarith
      linarith
    have hrpow := Real.rpow_le_rpow (by positivity) hsum_le h3ε
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity)] at hrpow
    have hexp : ((1 : ℝ) / 3) * (3 - ε) = 1 - ε / 3 := by ring
    rwa [hexp] at hrpow
  · have h3ε : 3 - ε ≤ 0 := by linarith
    have hmax : max (3 - ε) 0 = 0 := max_eq_right h3ε
    have hmin : min (ε / 3) 1 = 1 := min_eq_right (by linarith)
    rw [hmax, hmin, Real.rpow_zero, one_mul, show (1 : ℝ) - 1 = 0 by ring, Real.rpow_zero]
    exact Real.rpow_le_one_of_one_le_of_nonpos hlen1 h3ε

/-- **Lee (2002) General `|G|^c` Threshold Reduction (`lee02_poly_grammar_threshold`):**
Any CFG c-parser running in time `C · |G|^c · (|w| + 1)^{3 - ε}` (`0 ≤ c`, `ε > 0`) breaks
`m³` BMM (`O(m^{3 - δ})` with `δ > 0`) whenever `2 * c + (1 - min (ε / 3) 1) < 3`
(in particular for `0 ≤ c < 1 + ε / 6` when `ε ≤ 3`, and `0 ≤ c < 3 / 2` when `ε > 3`). -/
theorem lee02_poly_grammar_threshold (c : ℝ) (hc : 0 ≤ c)
    (P : CFGCParser) (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε)
    (hgap : 2 * c + (1 - min (ε / 3) 1) < 3)
    (hCost : ∀ {Alpha V : Type} [Fintype V] [Fintype Alpha] [DecidableEq V] [DecidableEq Alpha]
      (G : CNFGrammar Alpha V) (w : List Alpha),
      P.cost G w ≤ C * ((G.ruleCount + 1 : Nat) : ℝ) ^ c * ((w.length + 1 : Nat) : ℝ) ^ (3 - ε)) :
    HasSubcubicBMM := by
  let ω := max 2 (2 * c + (1 - min (ε / 3) 1))
  have hω2 : 2 ≤ ω := le_max_left _ _
  have hω3 : ω < 3 := max_lt (by norm_num) hgap
  let K : ℝ := 26 + C * (26 : ℝ) ^ c * (10 : ℝ) ^ (max (3 - ε) 0)
  have hK : 0 ≤ K := by positivity
  let S : BMMSolver := {
    solve := fun {m} A B =>
      if hm : 1 ≤ m then leeExtractBMM P hm A B else bmmMul A B
    cost := fun {m} A B =>
      if hm : 1 ≤ m then
        let A' := padBoolMat (le_leeG_mul_leeEll hm) A
        let B' := padBoolMat (le_leeG_mul_leeEll hm) B
        let G := leeGrammar (leeG_pos hm) (leeEll_pos m) A' B'
        26 * (m : ℝ) ^ 2 + P.cost G (leeString (leeEll m))
      else 0
    cost_nonneg := fun {m} A B => by
      by_cases hm : 1 ≤ m
      · simp only [hm, ↓reduceDIte]
        have hp := P.cost_nonneg (leeGrammar (leeG_pos hm) (leeEll_pos m)
          (padBoolMat (le_leeG_mul_leeEll hm) A) (padBoolMat (le_leeG_mul_leeEll hm) B))
          (leeString (leeEll m))
        positivity
      · simp [hm]
    correct := fun {m} A B => by
      by_cases hm : 1 ≤ m
      · simp only [hm, ↓reduceDIte]
        exact leeExtractBMM_eq_bmmMul P hm A B
      · simp [hm]
  }
  refine ⟨S, K, ω, hK, hω2, hω3, fun {m} hm A B => ?_⟩
  simp only [S, hm, ↓reduceDIte]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  let A' := padBoolMat (le_leeG_mul_leeEll hm) A
  let B' := padBoolMat (le_leeG_mul_leeEll hm) B
  let G := leeGrammar (leeG_pos hm) (leeEll_pos m) A' B'
  have hG_nat : G.ruleCount + 1 ≤ 26 * m ^ 2 := by
    have hr := leeGrammar_canonical_ruleCount_le hm A B
    have hm2 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm
    dsimp only [G, A', B']
    omega
  have hG_real : ((G.ruleCount + 1 : Nat) : ℝ) ≤ 26 * (m : ℝ) ^ (2 : Nat) := by
    exact_mod_cast hG_nat
  have hG_rpow : ((G.ruleCount + 1 : Nat) : ℝ) ^ c ≤ (26 * (m : ℝ) ^ (2 : Nat)) ^ c :=
    Real.rpow_le_rpow (by positivity) hG_real hc
  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul (le_of_lt hm_pos)] at hG_rpow
  have hW_rpow := lee_string_cost_bound hm hε
  have hP := hCost G (leeString (leeEll m))
  have hprod : ((G.ruleCount + 1 : Nat) : ℝ) ^ c * ((leeString (leeEll m)).length + 1 : ℝ) ^ (3 - ε) ≤
      (26 : ℝ) ^ c * (10 : ℝ) ^ (max (3 - ε) 0) * (m : ℝ) ^ (2 * c + (1 - min (ε / 3) 1)) := by
    have hmul := mul_le_mul hG_rpow hW_rpow (by positivity) (by positivity)
    calc
      ((G.ruleCount + 1 : Nat) : ℝ) ^ c * ((leeString (leeEll m)).length + 1 : ℝ) ^ (3 - ε)
          ≤ ((26 : ℝ) ^ c * (m : ℝ) ^ ((2 : ℝ) * c)) *
              ((10 : ℝ) ^ (max (3 - ε) 0) * (m : ℝ) ^ (1 - min (ε / 3) 1)) := by
                simpa using hmul
      _ = (26 : ℝ) ^ c * (10 : ℝ) ^ (max (3 - ε) 0) *
            ((m : ℝ) ^ (2 * c) * (m : ℝ) ^ (1 - min (ε / 3) 1)) := by ring
      _ = (26 : ℝ) ^ c * (10 : ℝ) ^ (max (3 - ε) 0) *
            (m : ℝ) ^ (2 * c + (1 - min (ε / 3) 1)) := by
              rw [← Real.rpow_add hm_pos]
  have hm_sq : (m : ℝ) ^ (2 : Nat) ≤ (m : ℝ) ^ ω := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hm1 hω2
  have hm_exp : (m : ℝ) ^ (2 * c + (1 - min (ε / 3) 1)) ≤ (m : ℝ) ^ ω :=
    Real.rpow_le_rpow_of_exponent_le hm1 (le_max_right _ _)
  have hterm1 : 26 * (m : ℝ) ^ (2 : Nat) ≤ 26 * (m : ℝ) ^ ω := by nlinarith
  have hterm2 : P.cost G (leeString (leeEll m)) ≤
      (C * (26 : ℝ) ^ c * (10 : ℝ) ^ (max (3 - ε) 0)) * (m : ℝ) ^ ω := by
    calc
      P.cost G (leeString (leeEll m))
          ≤ C * ((G.ruleCount + 1 : Nat) : ℝ) ^ c *
              ((leeString (leeEll m)).length + 1 : ℝ) ^ (3 - ε) := by
                simpa [Nat.cast_add, Nat.cast_one] using hP
      _ = C * (((G.ruleCount + 1 : Nat) : ℝ) ^ c *
            ((leeString (leeEll m)).length + 1 : ℝ) ^ (3 - ε)) := by ring
      _ ≤ C * ((26 : ℝ) ^ c * (10 : ℝ) ^ (max (3 - ε) 0) *
            (m : ℝ) ^ (2 * c + (1 - min (ε / 3) 1))) :=
              mul_le_mul_of_nonneg_left hprod hC
      _ ≤ C * ((26 : ℝ) ^ c * (10 : ℝ) ^ (max (3 - ε) 0) * (m : ℝ) ^ ω) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm_exp (by positivity)) hC
      _ = (C * (26 : ℝ) ^ c * (10 : ℝ) ^ (max (3 - ε) 0)) * (m : ℝ) ^ ω := by ring
  calc
    26 * (m : ℝ) ^ (2 : Nat) + P.cost G (leeString (leeEll m))
        ≤ 26 * (m : ℝ) ^ ω + (C * (26 : ℝ) ^ c * (10 : ℝ) ^ (max (3 - ε) 0)) * (m : ℝ) ^ ω := by
          linarith
    _ = K * (m : ℝ) ^ ω := by dsimp [K]; ring

/-- **Flagship Lee (2002) Theorem (`lee02_bmm_reduces_to_cfg_parsing`):**
1. Exact bidirectional BMM-to-CFG equivalence: for any `1 ≤ m` and `A, B : BoolMat m`,
   `(A ·_{BMM} B)_{i, j} = true ↔ Derives G_{A, B} (.S i₁ j₁) (leeString[ℓ - 1 - i₂ .. 2ℓ + 2 + j₂))`.
2. Subcubic BMM upper bound: any CFG c-parser running in time `O(|G| · (|w| + 1)^{3 - ε})`
   (`ε > 0`) implies `HasSubcubicBMM` with exponent `3 - min (ε / 3) 1` (i.e., `3 - ε / 3`
   for `ε ≤ 3`). -/
theorem lee02_bmm_reduces_to_cfg_parsing :
    (∀ {m : Nat} (hm : 1 ≤ m) (A B : BoolMat m) (i j : Fin m),
      let ℓ := leeEll m
      let g := leeG m
      let A' := padBoolMat (le_leeG_mul_leeEll hm) A
      let B' := padBoolMat (le_leeG_mul_leeEll hm) B
      let i₁ : Fin g := ⟨i.val / ℓ, Nat.div_lt_of_lt_mul (by
        rw [Nat.mul_comm]; exact lt_of_lt_of_le i.isLt (le_leeG_mul_leeEll hm))⟩
      let i₂ : Fin ℓ := ⟨i.val % ℓ, Nat.mod_lt _ (leeEll_pos m)⟩
      let j₁ : Fin g := ⟨j.val / ℓ, Nat.div_lt_of_lt_mul (by
        rw [Nat.mul_comm]; exact lt_of_lt_of_le j.isLt (le_leeG_mul_leeEll hm))⟩
      let j₂ : Fin ℓ := ⟨j.val % ℓ, Nat.mod_lt _ (leeEll_pos m)⟩
      bmmMul A B i j = true ↔
        Derives (leeGrammar (leeG_pos hm) (leeEll_pos m) A' B') (.S i₁ j₁)
          (wordSlice (leeString ℓ) (ℓ - 1 - i₂.val) (2 * ℓ + 2 + j₂.val))) ∧
    (HasSubcubicCFGCParser → HasSubcubicBMM) := by
  refine ⟨fun {m} hm A B i j => ?_, fun ⟨P, C, ε, hC, hε, hCost⟩ => ?_⟩
  · let ℓ := leeEll m
    let g := leeG m
    let A' := padBoolMat (le_leeG_mul_leeEll hm) A
    let B' := padBoolMat (le_leeG_mul_leeEll hm) B
    let i₁ : Fin g := ⟨i.val / ℓ, Nat.div_lt_of_lt_mul (by
      rw [Nat.mul_comm]; exact lt_of_lt_of_le i.isLt (le_leeG_mul_leeEll hm))⟩
    let i₂ : Fin ℓ := ⟨i.val % ℓ, Nat.mod_lt _ (leeEll_pos m)⟩
    let j₁ : Fin g := ⟨j.val / ℓ, Nat.div_lt_of_lt_mul (by
      rw [Nat.mul_comm]; exact lt_of_lt_of_le j.isLt (le_leeG_mul_leeEll hm))⟩
    let j₂ : Fin ℓ := ⟨j.val % ℓ, Nat.mod_lt _ (leeEll_pos m)⟩
    have hi_pack : packIdx i₁ i₂ = ⟨i.val, lt_of_lt_of_le i.isLt (le_leeG_mul_leeEll hm)⟩ := by
      apply Fin.ext
      simp only [packIdx, i₁, i₂]
      rw [Nat.mul_comm (i.val / ℓ) ℓ, Nat.div_add_mod]
    have hj_pack : packIdx j₁ j₂ = ⟨j.val, lt_of_lt_of_le j.isLt (le_leeG_mul_leeEll hm)⟩ := by
      apply Fin.ext
      simp only [packIdx, j₁, j₂]
      rw [Nat.mul_comm (j.val / ℓ) ℓ, Nat.div_add_mod]
    have h := lee02_derives_iff_bmmMul (leeG_pos hm) (leeEll_pos m) A' B' i₁ j₁ i₂ j₂
    rw [hi_pack, hj_pack, bmmMul_padBoolMat] at h
    exact h
  · have hgap : (2 : ℝ) * 1 + (1 - min (ε / 3) 1) < 3 := by
      have hmpos : 0 < min (ε / 3) 1 := lt_min (by linarith) (by norm_num)
      linarith
    exact lee02_poly_grammar_threshold 1 (by norm_num) P C ε hC hε hgap hCost

private theorem nat_sq_succ_le_pow2 : ∀ k : Nat, (k + 1) ^ 2 ≤ 4 * 2 ^ k
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | k + 3 => by
      have ih := nat_sq_succ_le_pow2 (k + 2)
      have hsq : (k + 4) ^ 2 ≤ 2 * (k + 3) ^ 2 := by
        have hdiff : (k + 4) ^ 2 + (k ^ 2 + 4 * k + 2) = 2 * (k + 3) ^ 2 := by ring
        omega
      calc
        (k + 4) ^ 2 ≤ 2 * (k + 3) ^ 2 := hsq
        _ ≤ 2 * (4 * 2 ^ (k + 2)) := Nat.mul_le_mul_left 2 ih
        _ = 4 * 2 ^ (k + 3) := by rw [Nat.pow_succ]; ring

private theorem log2_add_one_le_two_sqrt (n : Nat) :
    ((Nat.log2 (n + 1) + 1 : Nat) : ℝ) ≤ 2 * ((n + 1 : Nat) : ℝ) ^ ((1 : ℝ) / 2) := by
  have h2pow : 2 ^ Nat.log2 (n + 1) ≤ n + 1 := by
    have hne : n + 1 ≠ 0 := by omega
    exact Nat.log2_self_le hne
  have hnat : (Nat.log2 (n + 1) + 1) ^ 2 ≤ 4 * (n + 1) :=
    le_trans (nat_sq_succ_le_pow2 (Nat.log2 (n + 1))) (Nat.mul_le_mul_left 4 h2pow)
  have hreal : ((Nat.log2 (n + 1) + 1 : Nat) : ℝ) ^ (2 : Nat) ≤ 4 * ((n + 1 : Nat) : ℝ) := by
    exact_mod_cast hnat
  have hr := Real.rpow_le_rpow (sq_nonneg _) hreal (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
    show ((2 : Nat) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at hr
  rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _),
    show (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : Nat) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num] at hr
  exact hr

/-- **Combined Valiant (1975) – Lee (2002) Bidirectional Equivalence
(`valiant75_lee02_cfg_bmm_equivalence`):**
Subcubic CFG parsing (`O(|G| · n^{3 - ε})`) exists **if and only if** subcubic Boolean matrix
multiplication (`O(m^ω)`, `2 ≤ ω < 3`) exists. -/
theorem valiant75_lee02_cfg_bmm_equivalence :
    HasSubcubicCFGCParser ↔ HasSubcubicBMM := by
  constructor
  · exact lee02_bmm_reduces_to_cfg_parsing.2
  · rintro ⟨S, C, ω, hC, hω2, hω3, _⟩
    let T_bmm : Nat → ℝ := fun m => C * (m : ℝ) ^ ω
    let P : CFGCParser := {
      parse := fun {Alpha V} _ _ G w =>
        let tbl := valiantParseTable G w
        fun i j =>
          tbl ⟨i.val, lt_of_lt_of_le i.isLt (le_pow_valiantPow2Exp w.length)⟩
              ⟨j.val, lt_of_lt_of_le j.isLt (le_pow_valiantPow2Exp w.length)⟩
      cost := fun {Alpha V} _ _ _ _ G w =>
        (valiantCompleteRun G T_bmm (valiantPow2Exp w.length)
          (padMat (le_pow_valiantPow2Exp w.length) (NTMat.empty (w.length + 1) V))).2
      cost_nonneg := fun {Alpha V} _ _ _ _ G w => by
        rw [(valiantCompleteRun_spec G T_bmm _ _).2]
        have hrec : ∀ (Tmul : Nat → ℝ), (∀ m, 0 ≤ Tmul m) →
            (∀ k, 0 ≤ valiantCloseCost Tmul k) ∧
            (∀ k, 0 ≤ valiantCompleteCost Tmul k) := by
          intro Tmul hTm
          have hc : ∀ k, 0 ≤ valiantCloseCost Tmul k := by
            intro k; induction k with
            | zero => simp [valiantCloseCost]
            | succ k ih => rw [valiantCloseCost]; linarith [hTm (2 ^ k)]
          refine ⟨hc, fun k => ?_⟩
          induction k with
          | zero => simp [valiantCompleteCost]
          | succ k ih => rw [valiantCompleteCost]; linarith [hc k]
        refine (hrec (fun m => (bmmQueriesPerMatMul G : ℝ) * T_bmm m) fun m => ?_).2 _
        exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      correct := fun {Alpha V} _ _ G w => by
        ext i j A
        have hpad := padMat_strictUpper (le_pow_valiantPow2Exp w.length) (initWordMat_strictUpper G w)
        have hval := valiantComplete_eq_nonAssocClosure G (valiantPow2Exp w.length) _ hpad
        have hcomm := nonAssocClosure_padMat G (le_pow_valiantPow2Exp w.length)
          (initWordMat_strictUpper G w) i j
        dsimp only [valiantParseTable]
        rw [hval, hcomm]
    }
    have hBMM_T : ∀ m : Nat, 1 ≤ m → T_bmm m ≤ C * (m : ℝ) ^ ω := fun _ _ => le_refl _
    by_cases hgt : 2 < ω
    · refine ⟨P, valiant75Const ω * C, 3 - ω,
        mul_nonneg (le_of_lt (valiant75Const_pos hgt)) hC, sub_pos.mpr hω3, ?_⟩
      intro Alpha V _ _ _ _ G w
      have hb := (valiant75_bmm_cost_bound G T_bmm C ω hC hBMM_T).1 hgt w.length
      have hG : (bmmQueriesPerMatMul G : ℝ) ≤ ((G.ruleCount + 1 : Nat) : ℝ) := by
        exact_mod_cast le_trans (bmmQueriesPerMatMul_le_ruleCount G) (Nat.le_succ _)
      have hexp : 3 - (3 - ω) = ω := by ring
      have h1 : ((G.ruleCount + 1 : Nat) : ℝ) ^ (1 : ℝ) = ((G.ruleCount + 1 : Nat) : ℝ) :=
        Real.rpow_one _
      dsimp only [P]
      rw [hexp, h1]
      refine le_trans hb ?_
      have hc0 : 0 ≤ valiant75Const ω * C * ((w.length + 1 : Nat) : ℝ) ^ ω :=
        mul_nonneg (mul_nonneg (le_of_lt (valiant75Const_pos hgt)) hC)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      calc
        valiant75Const ω * (bmmQueriesPerMatMul G : ℝ) * C * ((w.length + 1 : Nat) : ℝ) ^ ω
            = (bmmQueriesPerMatMul G : ℝ) *
                (valiant75Const ω * C * ((w.length + 1 : Nat) : ℝ) ^ ω) := by ring
        _ ≤ ((G.ruleCount + 1 : Nat) : ℝ) *
              (valiant75Const ω * C * ((w.length + 1 : Nat) : ℝ) ^ ω) :=
            mul_le_mul_of_nonneg_right hG hc0
        _ = valiant75Const ω * C * ((G.ruleCount + 1 : Nat) : ℝ) *
              ((w.length + 1 : Nat) : ℝ) ^ ω := by ring
    · have hω_eq : ω = 2 := by linarith
      subst hω_eq
      refine ⟨P, 8 * C, (1 : ℝ) / 2, by linarith, by norm_num, ?_⟩
      intro Alpha V _ _ _ _ G w
      have hb := (valiant75_bmm_cost_bound G T_bmm C 2 hC hBMM_T).2 rfl w.length
      have hG : (bmmQueriesPerMatMul G : ℝ) ≤ ((G.ruleCount + 1 : Nat) : ℝ) := by
        exact_mod_cast le_trans (bmmQueriesPerMatMul_le_ruleCount G) (Nat.le_succ _)
      have hlog := log2_add_one_le_two_sqrt w.length
      have hpow_comb : ((w.length + 1 : Nat) : ℝ) ^ ((1 : ℝ) / 2) *
          ((w.length + 1 : Nat) : ℝ) ^ (2 : Nat) =
          ((w.length + 1 : Nat) : ℝ) ^ (3 - (1 : ℝ) / 2) := by
        have hn_pos : (0 : ℝ) < ((w.length + 1 : Nat) : ℝ) := by positivity
        rw [← Real.rpow_natCast ((w.length + 1 : Nat) : ℝ) 2, ← Real.rpow_add hn_pos]
        congr 1; norm_num
      have h1 : ((G.ruleCount + 1 : Nat) : ℝ) ^ (1 : ℝ) = ((G.ruleCount + 1 : Nat) : ℝ) :=
        Real.rpow_one _
      dsimp only [P]
      rw [h1]
      refine le_trans hb ?_
      calc
        4 * (bmmQueriesPerMatMul G : ℝ) * C *
            ((Nat.log2 (w.length + 1) + 1 : Nat) : ℝ) * ((w.length + 1 : Nat) : ℝ) ^ 2
            ≤ 4 * ((G.ruleCount + 1 : Nat) : ℝ) * C *
                (2 * ((w.length + 1 : Nat) : ℝ) ^ ((1 : ℝ) / 2)) *
                ((w.length + 1 : Nat) : ℝ) ^ 2 := by
              have hA : 4 * (bmmQueriesPerMatMul G : ℝ) * C ≤
                  4 * ((G.ruleCount + 1 : Nat) : ℝ) * C := by nlinarith
              have hB := mul_le_mul hA hlog (Nat.cast_nonneg _) (by positivity)
              exact mul_le_mul_of_nonneg_right hB (sq_nonneg _)
        _ = 8 * C * ((G.ruleCount + 1 : Nat) : ℝ) *
              (((w.length + 1 : Nat) : ℝ) ^ ((1 : ℝ) / 2) *
                ((w.length + 1 : Nat) : ℝ) ^ (2 : Nat)) := by ring
        _ = 8 * C * ((G.ruleCount + 1 : Nat) : ℝ) *
              ((w.length + 1 : Nat) : ℝ) ^ (3 - (1 : ℝ) / 2) := by rw [hpow_comb]

/-! ## Section 3: Concrete Kernel-Verified Witnesses and Sharpness -/

/-- Fast Boolean-vector nonterminal matrix `Fin n → Fin n → (Fin r → Bool)` avoiding `Finset`
quotients for direct kernel evaluation. -/
abbrev FastMat (n r : Nat) := Fin n → Fin n → (Fin r → Bool)

/-- Fast empty `FastMat`. -/
def fastEmpty (n r : Nat) : FastMat n r :=
  fun _ _ _ => false

/-- Fast entrywise union on `FastMat`. -/
def fastUnion {n r : Nat} (A B : FastMat n r) : FastMat n r :=
  fun i j a => A i j a || B i j a

/-- Fast grammar product on `Fin r → Bool`. -/
def fastGrammarProd {Alpha : Type} {r : Nat} (G : CNFGrammar Alpha (Fin r))
    (S T : Fin r → Bool) : Fin r → Bool :=
  fun a => (List.finRange r).any fun b =>
    S b && (List.finRange r).any fun c => T c && G.binary a b c

/-- Fast non-associative matrix product on `FastMat n r`. -/
def fastMatMul {Alpha : Type} {n r : Nat} (G : CNFGrammar Alpha (Fin r))
    (A B : FastMat n r) : FastMat n r :=
  fun i j a => (List.finRange n).any fun k => fastGrammarProd G (A i k) (B k j) a

/-- Top-left block extraction for `FastMat (2 ^ (k + 1)) r`. -/
def fBlk11 {r k : Nat} (A : FastMat (2 ^ (k + 1)) r) : FastMat (2 ^ k) r :=
  fun i j => A (idxLo k i) (idxLo k j)

/-- Top-right block extraction for `FastMat (2 ^ (k + 1)) r`. -/
def fBlk12 {r k : Nat} (A : FastMat (2 ^ (k + 1)) r) : FastMat (2 ^ k) r :=
  fun i j => A (idxLo k i) (idxHi k j)

/-- Bottom-left block extraction for `FastMat (2 ^ (k + 1)) r`. -/
def fBlk21 {r k : Nat} (A : FastMat (2 ^ (k + 1)) r) : FastMat (2 ^ k) r :=
  fun i j => A (idxHi k i) (idxLo k j)

/-- Bottom-right block extraction for `FastMat (2 ^ (k + 1)) r`. -/
def fBlk22 {r k : Nat} (A : FastMat (2 ^ (k + 1)) r) : FastMat (2 ^ k) r :=
  fun i j => A (idxHi k i) (idxHi k j)

/-- Reassemble four `FastMat (2^k) r` blocks into `FastMat (2^(k+1)) r`. -/
def fJoinBlocks {r k : Nat} (A₁₁ A₁₂ A₂₁ A₂₂ : FastMat (2 ^ k) r) :
    FastMat (2 ^ (k + 1)) r :=
  fun x y =>
    if hx : x.val < 2 ^ k then
      if hy : y.val < 2 ^ k then A₁₁ ⟨x.val, hx⟩ ⟨y.val, hy⟩
      else A₁₂ ⟨x.val, hx⟩ ⟨y.val - 2 ^ k, by rw [Nat.pow_succ] at y; omega⟩
    else
      if hy : y.val < 2 ^ k then
        A₂₁ ⟨x.val - 2 ^ k, by rw [Nat.pow_succ] at x; omega⟩ ⟨y.val, hy⟩
      else
        A₂₂ ⟨x.val - 2 ^ k, by rw [Nat.pow_succ] at x; omega⟩
            ⟨y.val - 2 ^ k, by rw [Nat.pow_succ] at y; omega⟩

/-- Fast Boolean-vector `valiantClose`. -/
def fastValiantClose {Alpha : Type} {r : Nat} (G : CNFGrammar Alpha (Fin r)) :
    (k : Nat) → FastMat (2 ^ k) r → FastMat (2 ^ k) r → FastMat (2 ^ k) r →
      FastMat (2 ^ k) r
  | 0, _, B, _ => B
  | k + 1, L, B, R =>
      let X₂₁ := fastValiantClose G k (fBlk22 L) (fBlk21 B) (fBlk11 R)
      let B'₁₁ := fastUnion (fBlk11 B) (fastMatMul G (fBlk12 L) X₂₁)
      let X₁₁ := fastValiantClose G k (fBlk11 L) B'₁₁ (fBlk11 R)
      let B'₂₂ := fastUnion (fBlk22 B) (fastMatMul G X₂₁ (fBlk12 R))
      let X₂₂ := fastValiantClose G k (fBlk22 L) B'₂₂ (fBlk22 R)
      let B'₁₂ := fastUnion (fastUnion (fBlk12 B) (fastMatMul G (fBlk12 L) X₂₂))
                    (fastMatMul G X₁₁ (fBlk12 R))
      let X₁₂ := fastValiantClose G k (fBlk11 L) B'₁₂ (fBlk22 R)
      fJoinBlocks X₁₁ X₁₂ X₂₁ X₂₂

/-- Fast Boolean-vector `valiantComplete`. -/
def fastValiantComplete {Alpha : Type} {r : Nat} (G : CNFGrammar Alpha (Fin r)) :
    (k : Nat) → FastMat (2 ^ k) r → FastMat (2 ^ k) r
  | 0, M => M
  | k + 1, M =>
      let C₁₁ := fastValiantComplete G k (fBlk11 M)
      let C₂₂ := fastValiantComplete G k (fBlk22 M)
      let C₁₂ := fastValiantClose G k C₁₁ (fBlk12 M) C₂₂
      fJoinBlocks C₁₁ C₁₂ (fastEmpty (2 ^ k) r) C₂₂

/-- Equivalence predicate between `FastMat n r` and `NTMat n (Fin r)`. -/
def FastMatEquiv {n r : Nat} (F : FastMat n r) (M : NTMat n (Fin r)) : Prop :=
  ∀ i j a, F i j a = decide (a ∈ M i j)

private theorem fastMatMul_equiv {Alpha : Type} {n r : Nat} (G : CNFGrammar Alpha (Fin r))
    {F₁ F₂ : FastMat n r} {M₁ M₂ : NTMat n (Fin r)}
    (h1 : FastMatEquiv F₁ M₁) (h2 : FastMatEquiv F₂ M₂) :
    FastMatEquiv (fastMatMul G F₁ F₂) (matMul G M₁ M₂) := by
  intro i j a
  apply Bool.eq_iff_iff.mpr
  simp only [fastMatMul, fastGrammarProd, List.any_eq_true, List.mem_finRange, true_and,
    Bool.and_eq_true, decide_eq_true_eq, mem_matMul]
  constructor
  · rintro ⟨k, b, hb, c, hc, hbin⟩
    refine ⟨k, b, ?_, c, ?_, hbin⟩
    · simpa [h1 i k b] using hb
    · simpa [h2 k j c] using hc
  · rintro ⟨k, b, hb, c, hc, hbin⟩
    refine ⟨k, b, ?_, c, ?_, hbin⟩
    · rw [h1 i k b]; exact decide_eq_true hb
    · rw [h2 k j c]; exact decide_eq_true hc

private theorem fastValiantClose_equiv {Alpha : Type} {r : Nat} (G : CNFGrammar Alpha (Fin r)) :
    ∀ (k : Nat) {FL FB FR : FastMat (2 ^ k) r} {L B R : NTMat (2 ^ k) (Fin r)},
      FastMatEquiv FL L → FastMatEquiv FB B → FastMatEquiv FR R →
      FastMatEquiv (fastValiantClose G k FL FB FR) (valiantClose G k L B R) := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _ _ hB _; exact hB
  | succ k ih =>
      intro FL FB FR L B R hL hB hR
      have hL11 : FastMatEquiv (fBlk11 FL) (blk11 L) := fun i j a => hL _ _ a
      have hL12 : FastMatEquiv (fBlk12 FL) (blk12 L) := fun i j a => hL _ _ a
      have hL22 : FastMatEquiv (fBlk22 FL) (blk22 L) := fun i j a => hL _ _ a
      have hB11 : FastMatEquiv (fBlk11 FB) (blk11 B) := fun i j a => hB _ _ a
      have hB12 : FastMatEquiv (fBlk12 FB) (blk12 B) := fun i j a => hB _ _ a
      have hB21 : FastMatEquiv (fBlk21 FB) (blk21 B) := fun i j a => hB _ _ a
      have hB22 : FastMatEquiv (fBlk22 FB) (blk22 B) := fun i j a => hB _ _ a
      have hR11 : FastMatEquiv (fBlk11 FR) (blk11 R) := fun i j a => hR _ _ a
      have hR12 : FastMatEquiv (fBlk12 FR) (blk12 R) := fun i j a => hR _ _ a
      have hR22 : FastMatEquiv (fBlk22 FR) (blk22 R) := fun i j a => hR _ _ a
      have hUnion : ∀ {n} {F₁ F₂ : FastMat n r} {M₁ M₂ : NTMat n (Fin r)},
          FastMatEquiv F₁ M₁ → FastMatEquiv F₂ M₂ →
          FastMatEquiv (fastUnion F₁ F₂) (NTMat.union M₁ M₂) := by
        intro n F₁ F₂ M₁ M₂ ha hb i j a
        simp [fastUnion, NTMat.union, ha i j a, hb i j a]
      have hX21 := ih hL22 hB21 hR11
      have hX11 := ih hL11 (hUnion hB11 (fastMatMul_equiv G hL12 hX21)) hR11
      have hX22 := ih hL22 (hUnion hB22 (fastMatMul_equiv G hX21 hR12)) hR22
      have hX12 := ih hL11
        (hUnion (hUnion hB12 (fastMatMul_equiv G hL12 hX22)) (fastMatMul_equiv G hX11 hR12)) hR22
      intro x y a
      dsimp only [fastValiantClose, valiantClose, fJoinBlocks, joinBlocks]
      by_cases hx : x.val < 2 ^ k <;> by_cases hy : y.val < 2 ^ k <;>
        simp [hx, hy]
      · exact hX11 _ _ a
      · exact hX12 _ _ a
      · exact hX21 _ _ a
      · exact hX22 _ _ a

/-- Exact correspondence between `fastValiantComplete` and `valiantComplete` on finite
nonterminal types `Fin r`. -/
theorem fastValiantComplete_equiv {Alpha : Type} {r : Nat} (G : CNFGrammar Alpha (Fin r)) :
    ∀ (k : Nat) {FM : FastMat (2 ^ k) r} {M : NTMat (2 ^ k) (Fin r)},
      FastMatEquiv FM M →
      FastMatEquiv (fastValiantComplete G k FM) (valiantComplete G k M) := by
  intro k
  induction k with
  | zero => intro _ _ hM; exact hM
  | succ k ih =>
      intro FM M hM
      have h11 := ih (fun i j a => hM (idxLo k i) (idxLo k j) a)
      have h22 := ih (fun i j a => hM (idxHi k i) (idxHi k j) a)
      have h12 := fastValiantClose_equiv G k h11 (fun i j a => hM (idxLo k i) (idxHi k j) a) h22
      intro x y a
      dsimp only [fastValiantComplete, valiantComplete, fJoinBlocks, joinBlocks]
      by_cases hx : x.val < 2 ^ k <;> by_cases hy : y.val < 2 ^ k <;> simp [hx, hy]
      · exact h11 _ _ a
      · exact h12 _ _ a
      · simp [fastEmpty, NTMat.empty]
      · exact h22 _ _ a

/-- Fast initial word matrix padded to `2 ^ (valiantPow2Exp w.length)` for kernel execution. -/
def fastInitPad {Alpha : Type} {r : Nat} (G : CNFGrammar Alpha (Fin r)) (w : List Alpha) :
    FastMat (2 ^ valiantPow2Exp w.length) r :=
  fun i j a =>
    if hi : i.val < w.length + 1 then
      if _hj : j.val < w.length + 1 then
        if _hstep : j.val = i.val + 1 then
          G.terminal a (w[i.val]'(by omega))
        else false
      else false
    else false

/-- `fastInitPad` represents `padMat (le_pow_valiantPow2Exp w.length) (initWordMat G w)`. -/
theorem fastInitPad_equiv {Alpha : Type} {r : Nat} (G : CNFGrammar Alpha (Fin r))
    (w : List Alpha) :
    FastMatEquiv (fastInitPad G w)
      (padMat (le_pow_valiantPow2Exp w.length) (initWordMat G w)) := by
  intro i j a
  dsimp only [fastInitPad, padMat, initWordMat]
  split_ifs <;> simp_all

/-- Exact kernel decision bridge for `Accepts G w` via `fastValiantComplete`. -/
theorem accepts_iff_fastValiantComplete {Alpha : Type} {r : Nat}
    (G : CNFGrammar Alpha (Fin r)) (w : List Alpha) :
    Accepts G w ↔
      0 < w.length ∧
      fastValiantComplete G (valiantPow2Exp w.length) (fastInitPad G w)
        ⟨0, lt_of_lt_of_le (Nat.zero_lt_succ _) (le_pow_valiantPow2Exp w.length)⟩
        ⟨w.length, lt_of_lt_of_le (Nat.lt_succ_self _) (le_pow_valiantPow2Exp w.length)⟩
        G.start = true := by
  rw [valiantParseTable_iff_accepts]
  have heq := fastValiantComplete_equiv G (valiantPow2Exp w.length) (fastInitPad_equiv G w)
  dsimp only [valiantParseTable]
  rw [heq]
  simp only [decide_eq_true_eq]

/-- Increasing-`k` Floyd–Warshall sweep (`W(i,j) |= W(i,k) ⊗ W(k,j)`) for `FastMat n r`. -/
def fastFloydWarshallStep {Alpha : Type} {n r : Nat} (G : CNFGrammar Alpha (Fin r))
    (k : Fin n) (M : FastMat n r) : FastMat n r :=
  fun i j a => M i j a || fastGrammarProd G (M i k) (M k j) a

/-- Naive associative Floyd–Warshall transitive closure looping `k = 0 .. n - 1`. -/
def fastFloydWarshall {Alpha : Type} {n r : Nat} (G : CNFGrammar Alpha (Fin r))
    (M : FastMat n r) : FastMat n r :=
  (List.finRange n).foldl (fun acc k => fastFloydWarshallStep G k acc) M

/-- Initial `FastMat` on `w` of exact size `(w.length + 1) × (w.length + 1)`. -/
def fastInitWordMat {Alpha : Type} {r : Nat} (G : CNFGrammar Alpha (Fin r)) (w : List Alpha) :
    FastMat (w.length + 1) r :=
  fun i j a =>
    if _h : j.val = i.val + 1 then G.terminal a (w[i.val]'(by omega)) else false

/-- Right-branching 4-symbol witness grammar `S → a (b (c d))` (`V = Fin 7`, `start = 6`). -/
def rightAssocWitnessGrammar : CNFGrammar (Fin 4) (Fin 7) where
  start := 6
  terminal nt a :=
    (nt == 0 && a == 0) || (nt == 1 && a == 1) || (nt == 2 && a == 2) || (nt == 3 && a == 3)
  binary nt b c :=
    (nt == 4 && b == 2 && c == 3) ||
    (nt == 5 && b == 1 && c == 4) ||
    (nt == 6 && b == 0 && c == 5)

/-- **Floyd–Warshall Failure vs. Valiant Success (`rightAssoc_floydWarshall_fails_valiant_succeeds`):**
On the right-branching witness `w = [0, 1, 2, 3]` under `rightAssocWitnessGrammar`, naive
increasing-`k` Floyd–Warshall misses the start symbol at `(0, 4)` (`false`), whereas
`valiantComplete` (and `Accepts`) succeeds (`true`). -/
theorem rightAssoc_floydWarshall_fails_valiant_succeeds :
    fastFloydWarshall rightAssocWitnessGrammar
      (fastInitWordMat rightAssocWitnessGrammar [0, 1, 2, 3]) 0 4 6 = false ∧
    Accepts rightAssocWitnessGrammar [0, 1, 2, 3] ∧
    (6 : Fin 7) ∈ valiantParseTable rightAssocWitnessGrammar [0, 1, 2, 3]
      ⟨0, by decide⟩ ⟨4, by decide⟩ := by
  have h1 : fastFloydWarshall rightAssocWitnessGrammar
      (fastInitWordMat rightAssocWitnessGrammar [0, 1, 2, 3]) 0 4 6 = false := by decide
  have h2 : Accepts rightAssocWitnessGrammar [0, 1, 2, 3] := by
    rw [accepts_iff_fastValiantComplete]
    decide
  have h3 : (6 : Fin 7) ∈ valiantParseTable rightAssocWitnessGrammar [0, 1, 2, 3]
      ⟨0, by decide⟩ ⟨4, by decide⟩ := by
    have ha := (valiantParseTable_iff_accepts rightAssocWitnessGrammar [0, 1, 2, 3]).mp h2
    exact ha.2
  exact ⟨h1, h2, h3⟩

/-- Balanced-parentheses Dyck-1 grammar in strict CNF (`false = '('`, `true = ')'`,
`0 = S`, `1 = L`, `2 = R`, `3 = SR`). -/
def dyckGrammar : CNFGrammar Bool (Fin 4) where
  start := 0
  terminal nt b := (nt == 1 && b == false) || (nt == 2 && b == true)
  binary nt b c :=
    (nt == 0 && b == 1 && c == 2) ||
    (nt == 0 && b == 0 && c == 0) ||
    (nt == 0 && b == 1 && c == 3) ||
    (nt == 3 && b == 0 && c == 2)

/-- **Verified Balanced-Parentheses Execution (`dyck_valiant_witness`):**
`valiantParseTable` / `valiantComplete` accepts `"(()())"` and rejects `"())("` under
`dyckGrammar`. -/
theorem dyck_valiant_witness :
    Accepts dyckGrammar [false, false, true, false, true, true] ∧
    ¬ Accepts dyckGrammar [false, true, true, false] := by
  constructor
  · rw [accepts_iff_fastValiantComplete]
    decide
  · rw [accepts_iff_fastValiantComplete]
    decide

/-- **Verified `2 × 2` and `3 × 3` Boolean Matrix Multiplication Recovery via Lee's CFG Reduction:**
Tests `lee02_bmm_reduces_to_cfg_parsing` on concrete `2 × 2` and `3 × 3` Boolean matrices,
confirming exact agreement between `bmmMul` and `Derives (leeGrammar ...)`. -/
theorem lee02_concrete_bmm_witnesses :
    (let A₂ : BoolMat 2 := fun i j => (i == 0 && j == 1) || (i == 1 && j == 0)
     let B₂ : BoolMat 2 := fun i j => (i == 1 && j == 1) || (i == 0 && j == 0)
     ∀ i j : Fin 2,
       let hm : 1 ≤ 2 := by decide
       let ℓ := leeEll 2
       let g := leeG 2
       let A' := padBoolMat (le_leeG_mul_leeEll hm) A₂
       let B' := padBoolMat (le_leeG_mul_leeEll hm) B₂
       let i₁ : Fin g := ⟨i.val / ℓ, Nat.div_lt_of_lt_mul (by
         rw [Nat.mul_comm]; exact lt_of_lt_of_le i.isLt (le_leeG_mul_leeEll hm))⟩
       let i₂ : Fin ℓ := ⟨i.val % ℓ, Nat.mod_lt _ (leeEll_pos 2)⟩
       let j₁ : Fin g := ⟨j.val / ℓ, Nat.div_lt_of_lt_mul (by
         rw [Nat.mul_comm]; exact lt_of_lt_of_le j.isLt (le_leeG_mul_leeEll hm))⟩
       let j₂ : Fin ℓ := ⟨j.val % ℓ, Nat.mod_lt _ (leeEll_pos 2)⟩
       (((i == 0 && j == 1) || (i == 1 && j == 0)) = true ↔
         Derives (leeGrammar (leeG_pos hm) (leeEll_pos 2) A' B') (.S i₁ j₁)
           (wordSlice (leeString ℓ) (ℓ - 1 - i₂.val) (2 * ℓ + 2 + j₂.val)))) ∧
    (let A₃ : BoolMat 3 := fun i j => (i == 0 && j == 1) || (i == 1 && j == 2) || (i == 2 && j == 0)
     let B₃ : BoolMat 3 := fun i j => (i == 1 && j == 2) || (i == 2 && j == 0)
     ∀ i j : Fin 3,
       let hm : 1 ≤ 3 := by decide
       let ℓ := leeEll 3
       let g := leeG 3
       let A' := padBoolMat (le_leeG_mul_leeEll hm) A₃
       let B' := padBoolMat (le_leeG_mul_leeEll hm) B₃
       let i₁ : Fin g := ⟨i.val / ℓ, Nat.div_lt_of_lt_mul (by
         rw [Nat.mul_comm]; exact lt_of_lt_of_le i.isLt (le_leeG_mul_leeEll hm))⟩
       let i₂ : Fin ℓ := ⟨i.val % ℓ, Nat.mod_lt _ (leeEll_pos 3)⟩
       let j₁ : Fin g := ⟨j.val / ℓ, Nat.div_lt_of_lt_mul (by
         rw [Nat.mul_comm]; exact lt_of_lt_of_le j.isLt (le_leeG_mul_leeEll hm))⟩
       let j₂ : Fin ℓ := ⟨j.val % ℓ, Nat.mod_lt _ (leeEll_pos 3)⟩
       (((i == 0 && j == 2) || (i == 1 && j == 0)) = true ↔
         Derives (leeGrammar (leeG_pos hm) (leeEll_pos 3) A' B') (.S i₁ j₁)
           (wordSlice (leeString ℓ) (ℓ - 1 - i₂.val) (2 * ℓ + 2 + j₂.val)))) := by
  constructor
  · intro A₂ B₂ i j
    have h1 : ∀ i j : Fin 2, bmmMul A₂ B₂ i j = ((i == 0 && j == 1) || (i == 1 && j == 0)) := by
      decide
    rw [← h1 i j]
    exact lee02_bmm_reduces_to_cfg_parsing.1 (by decide : 1 ≤ 2) A₂ B₂ i j
  · intro A₃ B₃ i j
    have h1 : ∀ i j : Fin 3, bmmMul A₃ B₃ i j = ((i == 0 && j == 2) || (i == 1 && j == 0)) := by
      decide
    rw [← h1 i j]
    exact lee02_bmm_reduces_to_cfg_parsing.1 (by decide : 1 ≤ 3) A₃ B₃ i j

end PNP.Lee02BMMToCFGParsingTheorem

