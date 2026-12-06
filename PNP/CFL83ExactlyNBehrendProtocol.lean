/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CFL83BehrendCornerFreeColoringCore
import PNP.BPSNOFDiscrepancyAndGIPBounds

/-!
# The Chandra–Furst–Lipton Protocol for Three-Party `Exactly-N`

Three players hold `x₀, x₁, x₂ ∈ {0, …, N}`; player `i` sees every number except `xᵢ`. They must
decide `Exactly-N(x₀, x₁, x₂) ⟺ x₀ + x₁ + x₂ = N`. Chandra, Furst, and Lipton showed that the
deterministic number-on-the-forehead (NOF) complexity of this problem is governed by corner-free
colorings of the triangle `{(x, y) : x + y ≤ N}`. This module formalizes both directions in the
NOF protocol model `NOFProtocol` of `PNP.DegreeKThresholdAndCCProofCore`.

1. **Problem (Section 1).** `ExactlyNX`, `exactlyN`, and the deterministic complexity
   `detCCExactlyN N` (least cost of a protocol computing `exactlyN N`).

2. **Converse: colorings give protocols (Section 2).** From a corner-free coloring `χ` of the
   triangle with at most `2 ^ B` colors, `cflProtocol` has cost `B + 3` and computes `Exactly-N`
   (`cflProtocol_correct`, `cflProtocol_cost_le`): player 0 checks `x₁ + x₂ ≤ N` and announces
   the color of `(N - x₁ - x₂, x₁)`; player 1 checks that `(x₀, N - x₀ - x₂)` has that color;
   player 2 checks that `(x₀, x₁)` has that color. If all checks pass but the sum is not `N`,
   these three points form a monochromatic corner.

3. **Protocols give colorings (Section 3).** The leaves of a cost-`c` protocol are at most
   `2 ^ c` cylinder intersections (`nofProtocol_leaves_partition`). Coloring each yes-point by the
   leaf of its yes-input gives a corner-free coloring: a monochromatic corner places a no-input
   in the same cylinder intersection (`triCornerChromatic_le_of_protocol`).

4. **Bounds (Section 4).** Combining with `PNP.CFL83BehrendCornerFreeColoringCore`:
   `detCCExactlyN N ≤ 4 * ⌊√(log₂ (N + 1))⌋ + 11` (`detCCExactlyN_le_behrend`) and
   `detCCExactlyN N → ∞` (`detCCExactlyN_unbounded`), so `D(Exactly-N) = O(√log N)` and
   `D(Exactly-N) = ω(1)`.

**Scope:** everything here is for exactly three players. The `k ≥ 4` analogue needs the
multidimensional Szemerédi theorem, which is not available in Mathlib.

## References

- Ashok K. Chandra, Merrick L. Furst, and Richard J. Lipton, *Multi-party protocols*,
  STOC 1983, pp. 94–99, `doi:10.1145/800061.808737`.
- Prior Lean 4 work credited: https://github.com/cslib-community/cslib-frontier
  (`Communication/NOF/ExactlyN.lean`), which proves the lower bound only.
-/

namespace PNP.CFL83ExactlyNBehrendProtocol

open PNP.DegreeKThresholdAndCCProofCore
open PNP.MultipartyNOFAndLSProtocolCore
open PNP.CFL83BehrendCornerFreeColoringCore

/-! ## Section 1: The `Exactly-N` Problem -/

section Problem

/-- Each of the three players holds a number in `{0, …, N}`. -/
abbrev ExactlyNX (N : ℕ) : Fin 3 → Type := fun _ => Fin (N + 1)

/-- The three-party `Exactly-N` function: `x₀ + x₁ + x₂ = N`. -/
def exactlyN (N : ℕ) (x : NOFDomain 3 (ExactlyNX N)) : Bool :=
  decide ((x 0 : ℕ) + x 1 + x 2 = N)

/-- `π` computes `Exactly-N` on every input. -/
def ComputesExactlyN (N : ℕ) (π : NOFProtocol 3 (ExactlyNX N) Bool) : Prop :=
  ∀ x, π.eval x = exactlyN N x

/-- The deterministic three-party NOF complexity of `Exactly-N`. -/
noncomputable def detCCExactlyN (N : ℕ) : ℕ :=
  sInf {c | ∃ π : NOFProtocol 3 (ExactlyNX N) Bool, ComputesExactlyN N π ∧ π.cost ≤ c}

/-- Clamp a natural number into `{0, …, N}`. -/
def cell (N v : ℕ) : Fin (N + 1) := ⟨min v N, by omega⟩

/-- The value of a clamped in-range number. -/
theorem cell_val {N v : ℕ} (h : v ≤ N) : (cell N v : ℕ) = v := by
  simp [cell, h]

/-- The input `(a, b, c)` (clamped into range). -/
def mkInput (N a b c : ℕ) : NOFDomain 3 (ExactlyNX N) := ![cell N a, cell N b, cell N c]

/-- The yes-input determined by a point `(a, b)` of the triangle. -/
def yesInput (N : ℕ) (p : ℕ × ℕ) : NOFDomain 3 (ExactlyNX N) := mkInput N p.1 p.2 (N - p.1 - p.2)

end Problem

/-! ## Section 2: Corner-Free Colorings Give Protocols -/

section Converse

/-- Player 0's first bit: `x₁ + x₂ ≤ N`. -/
def p0Valid (N : ℕ) (w : NOFView 3 (ExactlyNX N) 0) : Bool :=
  decide ((w 1 (by decide) : ℕ) + w 2 (by decide) ≤ N)

/-- Player 0's announcement: the color of `(N - x₁ - x₂, x₁)`. -/
def p0Color (N : ℕ) (col : ℕ × ℕ → ℕ) (w : NOFView 3 (ExactlyNX N) 0) : ℕ :=
  col (N - (w 1 (by decide) : ℕ) - w 2 (by decide), w 1 (by decide))

/-- Player 1's check: `x₀ + x₂ ≤ N` and `(x₀, N - x₀ - x₂)` has color `c`. -/
def p1Check (N : ℕ) (col : ℕ × ℕ → ℕ) (c : ℕ) (w : NOFView 3 (ExactlyNX N) 1) : Bool :=
  decide ((w 0 (by decide) : ℕ) + w 2 (by decide) ≤ N) &&
    decide (col (w 0 (by decide), N - (w 0 (by decide) : ℕ) - w 2 (by decide)) = c)

/-- Player 2's check: `x₀ + x₁ ≤ N` and `(x₀, x₁)` has color `c`. -/
def p2Check (N : ℕ) (col : ℕ × ℕ → ℕ) (c : ℕ) (w : NOFView 3 (ExactlyNX N) 2) : Bool :=
  decide ((w 0 (by decide) : ℕ) + w 1 (by decide) ≤ N) &&
    decide (col (w 0 (by decide), w 1 (by decide)) = c)

/-- The Chandra–Furst–Lipton protocol built from a coloring `col` with colors `< 2 ^ B`. -/
def cflProtocol (N B : ℕ) (col : ℕ × ℕ → ℕ) : NOFProtocol 3 (ExactlyNX N) Bool :=
  .speak 0 (p0Valid N) (.leaf false)
    (nofSend 0 (p0Color N col) B (fun c =>
      .speak 1 (p1Check N col c) (.leaf false)
        (.speak 2 (p2Check N col c) (.leaf false) (.leaf true))))

/-- The protocol uses `B + 3` bits. -/
theorem cflProtocol_cost_le (N B : ℕ) (col : ℕ × ℕ → ℕ) : (cflProtocol N B col).cost ≤ B + 3 := by
  simp only [cflProtocol, NOFProtocol.cost]
  have h := nofSend_cost 0 (p0Color N col) B (fun c =>
      (.speak 1 (p1Check N col c) (.leaf false)
        (.speak 2 (p2Check N col c) (.leaf false) (.leaf true)) : NOFProtocol 3 (ExactlyNX N) Bool))
    2 (fun v => by simp [NOFProtocol.cost])
  omega

/-- Closed form of the protocol's acceptance condition. -/
theorem cflProtocol_eval_true (N B : ℕ) (col : ℕ × ℕ → ℕ) (x : NOFDomain 3 (ExactlyNX N)) :
    (cflProtocol N B col).eval x = true ↔
      ((x 1 : ℕ) + x 2 ≤ N ∧
        ((x 0 : ℕ) + x 2 ≤ N ∧ col (x 0, N - (x 0 : ℕ) - x 2) = col (N - (x 1 : ℕ) - x 2, x 1) % 2 ^ B) ∧
        ((x 0 : ℕ) + x 1 ≤ N ∧ col (x 0, x 1) = col (N - (x 1 : ℕ) - x 2, x 1) % 2 ^ B)) := by
  simp only [cflProtocol, NOFProtocol.eval, nofSend_eval, p0Valid, p0Color, p1Check, p2Check]
  by_cases ha : (x 1 : ℕ) + x 2 ≤ N <;> by_cases hb : (x 0 : ℕ) + x 2 ≤ N <;>
    by_cases hc : (x 0 : ℕ) + x 1 ≤ N <;>
    by_cases hd : col (x 0, N - (x 0 : ℕ) - x 2) = col (N - (x 1 : ℕ) - x 2, x 1) % 2 ^ B <;>
    by_cases he : col (x 0, x 1) = col (N - (x 1 : ℕ) - x 2, x 1) % 2 ^ B <;>
    simp [ha, hb, hc, hd, he]

/-- **Converse (Chandra–Furst–Lipton).** A corner-free coloring of the triangle with colors
`< 2 ^ B` yields a correct protocol for `Exactly-N`. -/
theorem cflProtocol_correct {N B : ℕ} {col : ℕ × ℕ → ℕ}
    (hcol : IsCornerFreeColoring (triangle N) (2 ^ B) col) :
    ComputesExactlyN N (cflProtocol N B col) := by
  intro x
  apply Bool.eq_iff_iff.2
  rw [cflProtocol_eval_true, exactlyN, decide_eq_true_eq]
  have h0 := (x 0).isLt
  have h1 := (x 1).isLt
  have h2 := (x 2).isLt
  constructor
  · rintro ⟨h12, ⟨h02, hB⟩, h01, hP⟩
    have hA : (N - (x 1 : ℕ) - x 2, (x 1 : ℕ)) ∈ triangle N := by rw [mem_triangle]; omega
    rw [Nat.mod_eq_of_lt (hcol.1 _ hA)] at hB hP
    have hBt : ((x 0 : ℕ), N - (x 0 : ℕ) - x 2) ∈ triangle N := by rw [mem_triangle]; omega
    have hPt : ((x 0 : ℕ), (x 1 : ℕ)) ∈ triangle N := by rw [mem_triangle]; exact h01
    have hc : IsCorner (colorClass (triangle N) col (col (N - (x 1 : ℕ) - x 2, x 1)))
        (x 0) (x 1) (N - (x 1 : ℕ) - x 2) (N - (x 0 : ℕ) - x 2) :=
      ⟨mem_colorClass.2 ⟨hPt, hP⟩, mem_colorClass.2 ⟨hBt, hB⟩, mem_colorClass.2 ⟨hA, rfl⟩,
        by omega⟩
    have := hcol.2 _ hc
    omega
  · intro hs
    have hA : (N - (x 1 : ℕ) - x 2, (x 1 : ℕ)) ∈ triangle N := by rw [mem_triangle]; omega
    rw [Nat.mod_eq_of_lt (hcol.1 _ hA)]
    have e : N - (x 1 : ℕ) - x 2 = x 0 := by omega
    have e' : N - (x 0 : ℕ) - x 2 = x 1 := by omega
    rw [e, e']
    exact ⟨by omega, ⟨by omega, rfl⟩, by omega, rfl⟩

/-- **Coloring-to-protocol bound.** `detCCExactlyN N ≤ ⌈log₂ χ⌉ + 3` for any corner-free
coloring of the triangle with `χ` colors. -/
theorem detCCExactlyN_le_of_coloring {N C : ℕ} {col : ℕ × ℕ → ℕ}
    (hcol : IsCornerFreeColoring (triangle N) C col) : detCCExactlyN N ≤ Nat.clog 2 C + 3 := by
  have hcol' := hcol.mono_colors (Nat.le_pow_clog (b := 2) (by norm_num) C)
  exact Nat.sInf_le (show ∃ π : NOFProtocol 3 (ExactlyNX N) Bool, ComputesExactlyN N π ∧
    π.cost ≤ Nat.clog 2 C + 3 from ⟨_, cflProtocol_correct hcol', cflProtocol_cost_le _ _ _⟩)

/-- Some protocol computes `Exactly-N`. -/
theorem exists_protocol (N : ℕ) :
    ∃ c, ∃ π : NOFProtocol 3 (ExactlyNX N) Bool, ComputesExactlyN N π ∧ π.cost ≤ c := by
  obtain ⟨col, hcol⟩ := chromaticOn_spec (triangle_subset_grid N)
  have hcol' := hcol.mono_colors (Nat.le_pow_clog (b := 2) (by norm_num) _)
  exact ⟨_, _, cflProtocol_correct hcol', cflProtocol_cost_le _ _ _⟩

/-- The deterministic complexity is attained by some protocol. -/
theorem detCCExactlyN_spec (N : ℕ) :
    ∃ π : NOFProtocol 3 (ExactlyNX N) Bool, ComputesExactlyN N π ∧ π.cost ≤ detCCExactlyN N :=
  Nat.sInf_mem (exists_protocol N)

end Converse

/-! ## Section 3: Protocols Give Corner-Free Colorings -/

section LowerBound

/-- The leaf index of the yes-input of a triangle point (`0` outside the triangle). -/
noncomputable def leafColoring {N : ℕ} (π : NOFProtocol 3 (ExactlyNX N) Bool) (p : ℕ × ℕ) : ℕ :=
  ((nofProtocol_leaves_partition π).2.2.1 (yesInput N p)).exists.choose.val

/-- The leaf chosen by `leafColoring` contains the yes-input. -/
theorem leafColoring_mem {N : ℕ} (π : NOFProtocol 3 (ExactlyNX N) Bool) (p : ℕ × ℕ) :
    ∃ h : leafColoring π p < (nofLeaves π).length,
      cylInterEval ((nofLeaves π).get ⟨leafColoring π p, h⟩).1 (yesInput N p) = true :=
  ⟨_, ((nofProtocol_leaves_partition π).2.2.1 (yesInput N p)).exists.choose_spec⟩

/-- Coordinates of `mkInput` for in-range entries. -/
theorem mkInput_vals {N a b c : ℕ} (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N) :
    ((mkInput N a b c 0 : ℕ) = a) ∧ ((mkInput N a b c 1 : ℕ) = b) ∧ ((mkInput N a b c 2 : ℕ) = c) :=
  ⟨cell_val ha, cell_val hb, cell_val hc⟩

/-- Two inputs whose coordinates other than `j` agree have the same view for player `j`. -/
theorem nofViewOf_eq_of_agree {N : ℕ} (j : Fin 3) (x y : NOFDomain 3 (ExactlyNX N))
    (h : ∀ i, i ≠ j → (x i : ℕ) = y i) : nofViewOf j x = nofViewOf j y := by
  funext i hi
  exact Fin.ext (h i hi)

/-- Inputs agreeing on coordinates `1, 2` look the same to player 0. -/
theorem nofViewOf_mkInput_zero (N a a' b c : ℕ) :
    nofViewOf 0 (mkInput N a b c) = nofViewOf 0 (mkInput N a' b c) := by
  funext i hi
  fin_cases i
  · exact absurd rfl hi
  · rfl
  · rfl

/-- Inputs agreeing on coordinates `0, 2` look the same to player 1. -/
theorem nofViewOf_mkInput_one (N a b b' c : ℕ) :
    nofViewOf 1 (mkInput N a b c) = nofViewOf 1 (mkInput N a b' c) := by
  funext i hi
  fin_cases i
  · rfl
  · exact absurd rfl hi
  · rfl

/-- Inputs agreeing on coordinates `0, 1` look the same to player 2. -/
theorem nofViewOf_mkInput_two (N a b c c' : ℕ) :
    nofViewOf 2 (mkInput N a b c) = nofViewOf 2 (mkInput N a b c') := by
  funext i hi
  fin_cases i
  · rfl
  · rfl
  · exact absurd rfl hi

/-- **Protocols give colorings.** A protocol of cost `c` computing `Exactly-N` yields a
corner-free coloring of the triangle with fewer than `2 ^ c + 1` colors. -/
theorem leafColoring_isCornerFree {N : ℕ} {π : NOFProtocol 3 (ExactlyNX N) Bool}
    (hπ : ComputesExactlyN N π) : IsCornerFreeColoring (triangle N) (2 ^ π.cost) (leafColoring π) := by
  have hpart := nofProtocol_leaves_partition π
  refine ⟨fun p _ => ?_, fun k => ?_⟩
  · obtain ⟨h, -⟩ := leafColoring_mem π p
    exact lt_of_lt_of_le h hpart.1
  · rintro x₁ y₁ x₂ y₂ ⟨⟨h₁, e₁⟩, ⟨h₂, e₂⟩, ⟨h₃, e₃⟩, hs⟩
    rw [mem_triangle] at h₁ h₂ h₃
    simp only at h₁ h₂ h₃
    by_contra hne
    -- The three yes-points share the leaf `L`.
    obtain ⟨hk, hL₁⟩ := leafColoring_mem π (x₁, y₁)
    obtain ⟨hk₂, hL₂⟩ := leafColoring_mem π (x₁, y₂)
    obtain ⟨hk₃, hL₃⟩ := leafColoring_mem π (x₂, y₁)
    simp only [e₁] at hk hL₁
    simp only [e₂] at hk₂ hL₂
    simp only [e₃] at hk₃ hL₃
    set L := (nofLeaves π).get ⟨k, hk⟩
    -- The no-input `z = (x₁, y₁, N - x₁ - y₂)` lies in `L`.
    set z := mkInput N x₁ y₁ (N - x₁ - y₂)
    have e : N - x₂ - y₁ = N - x₁ - y₂ := by omega
    rw [cylInterEval_eq_true_iff] at hL₁ hL₂ hL₃
    have g₀ : L.1 0 (nofViewOf 0 z) = true := by
      have := hL₃ 0
      simp only [yesInput, e] at this
      rwa [nofViewOf_mkInput_zero N x₂ x₁] at this
    have g₁ : L.1 1 (nofViewOf 1 z) = true := by
      have := hL₂ 1
      simp only [yesInput] at this
      rwa [nofViewOf_mkInput_one N x₁ y₂ y₁] at this
    have g₂ : L.1 2 (nofViewOf 2 z) = true := by
      have := hL₁ 2
      simp only [yesInput] at this
      rwa [nofViewOf_mkInput_two N x₁ y₁ (N - x₁ - y₁)] at this
    have hz : cylInterEval L.1 z = true := by
      rw [cylInterEval_eq_true_iff]
      intro j
      fin_cases j
      · exact g₀
      · exact g₁
      · exact g₂
    have o₁ := hpart.2.2.2 (yesInput N (x₁, y₁)) ⟨k, hk⟩ (by rwa [cylInterEval_eq_true_iff])
    have oz := hpart.2.2.2 z ⟨k, hk⟩ hz
    have heq := o₁.symm.trans oz
    rw [hπ, hπ] at heq
    have v₁ := mkInput_vals (N := N) (a := x₁) (b := y₁) (c := N - x₁ - y₁) (by omega) (by omega)
      (by omega)
    have vz := mkInput_vals (N := N) (a := x₁) (b := y₁) (c := N - x₁ - y₂) (by omega) (by omega)
      (by omega)
    have a₁ : exactlyN N (yesInput N (x₁, y₁)) = true := by
      unfold exactlyN
      apply decide_eq_true
      simp only [yesInput]
      rw [v₁.1, v₁.2.1, v₁.2.2]
      omega
    have az : exactlyN N z = false := by
      unfold exactlyN
      apply decide_eq_false
      simp only [z]
      rw [vz.1, vz.2.1, vz.2.2]
      omega
    rw [a₁, az] at heq
    exact Bool.noConfusion heq

/-- **Lower bound (Chandra–Furst–Lipton).** Any protocol computing `Exactly-N` has
`triCornerChromatic N ≤ 2 ^ cost`. -/
theorem triCornerChromatic_le_of_protocol {N : ℕ} {π : NOFProtocol 3 (ExactlyNX N) Bool}
    (hπ : ComputesExactlyN N π) : triCornerChromatic N ≤ 2 ^ π.cost :=
  chromaticOn_le (leafColoring_isCornerFree hπ)

/-- The corner chromatic number of the triangle is at most `2 ^ detCCExactlyN N`. -/
theorem triCornerChromatic_le_two_pow_detCC (N : ℕ) : triCornerChromatic N ≤ 2 ^ detCCExactlyN N := by
  obtain ⟨π, hπ, hc⟩ := detCCExactlyN_spec N
  exact le_trans (triCornerChromatic_le_of_protocol hπ) (Nat.pow_le_pow_right (by norm_num) hc)

end LowerBound

/-! ## Section 4: `D(Exactly-N) = O(√log N)` and `D(Exactly-N) = ω(1)` -/

section Bounds

/-- **Coloring–protocol equivalence.** `log₂ χ_△(N) ≤ D(Exactly-N) ≤ ⌈log₂ χ_△(N)⌉ + 3`. -/
theorem detCCExactlyN_chromatic_sandwich (N : ℕ) :
    Nat.log 2 (triCornerChromatic N) ≤ detCCExactlyN N ∧
      detCCExactlyN N ≤ Nat.clog 2 (triCornerChromatic N) + 3 := by
  refine ⟨?_, ?_⟩
  · have h := Nat.log_mono_right (b := 2) (triCornerChromatic_le_two_pow_detCC N)
    rwa [Nat.log_pow (by norm_num)] at h
  · obtain ⟨col, hcol⟩ := chromaticOn_spec (triangle_subset_grid N)
    exact detCCExactlyN_le_of_coloring hcol

/-- **`D(Exactly-N) = O(√log N)`.** The Behrend coloring gives a protocol of cost at most
`4 * ⌊√(log₂ (N + 1))⌋ + 11`. -/
theorem detCCExactlyN_le_behrend (N : ℕ) :
    detCCExactlyN N ≤ 4 * Nat.sqrt (Nat.log 2 (N + 1)) + 11 := by
  obtain ⟨col, hcol⟩ := chromaticOn_spec (triangle_subset_grid N)
  have h := detCCExactlyN_le_of_coloring
    (hcol.mono_colors (triCornerChromatic_le_behrend N))
  rw [Nat.clog_pow 2 _ (by norm_num)] at h
  omega

/-- **`D(Exactly-N) = ω(1)`.** For every `c`, eventually `c < detCCExactlyN N`. -/
theorem detCCExactlyN_unbounded (c : ℕ) : ∃ N₀, ∀ N ≥ N₀, c < detCCExactlyN N := by
  obtain ⟨N₀, hN₀⟩ := triCornerChromatic_unbounded (2 ^ c)
  refine ⟨N₀, fun N hN => ?_⟩
  by_contra hle
  have h1 := hN₀ N hN
  have h2 := triCornerChromatic_le_two_pow_detCC N
  have h3 : 2 ^ detCCExactlyN N ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- No protocol of bounded cost computes `Exactly-N` for all large `N`. -/
theorem no_bounded_protocol (c : ℕ) :
    ∃ N₀, ∀ N ≥ N₀, ∀ π : NOFProtocol 3 (ExactlyNX N) Bool, ComputesExactlyN N π → c < π.cost := by
  obtain ⟨N₀, hN₀⟩ := detCCExactlyN_unbounded c
  exact ⟨N₀, fun N hN π hπ => lt_of_lt_of_le (hN₀ N hN) (Nat.sInf_le ⟨π, hπ, le_rfl⟩)⟩

/-- **Chandra–Furst–Lipton package.** `ω(1) ≤ D(Exactly-N) ≤ O(√log N)` for three players,
together with the coloring sandwich. -/
theorem cfl83_exactlyN_package :
    (∀ N, detCCExactlyN N ≤ 4 * Nat.sqrt (Nat.log 2 (N + 1)) + 11) ∧
    (∀ c, ∃ N₀, ∀ N ≥ N₀, c < detCCExactlyN N) ∧
    (∀ N, Nat.log 2 (triCornerChromatic N) ≤ detCCExactlyN N ∧
      detCCExactlyN N ≤ Nat.clog 2 (triCornerChromatic N) + 3) :=
  ⟨detCCExactlyN_le_behrend, detCCExactlyN_unbounded, detCCExactlyN_chromatic_sandwich⟩

end Bounds

end PNP.CFL83ExactlyNBehrendProtocol
