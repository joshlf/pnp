/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.CDM23MultiOutputQueryCubicTheorem
import PNP.GIP21PseudodetSearchAndFind1Core
import PNP.GIP21ExpanderXORAndColoringCore

/-!
# CDM '23 Polarized Proper Hypercube Colorings & `PromiseFIND1` `Ω(n^{1/3})` Lower Bound

This module formalizes **Section 7 (Theorem 7.3 & Algorithm 1)** of Arkadev Chattopadhyay,
Yogesh Dahiya, and Meena Mahajan (*"Query Complexity of Search Problems"*, *MFCS 2023*, LIPIcs
Vol. 272, Art. 34, pp. 34:1–34:15, `https://doi.org/10.4230/LIPIcs.MFCS.2023.34`; ECCC TR23-039;
*Computational Complexity* 34, 2025, `https://doi.org/10.1007/s00037-025-00266-7`), with full
explicit handling of the odd-`n` / strict-margin invariant `[CDM23-E6]`:

1. **Integer Cube Root & `[CDM23-E6]` Strict-Margin Invariants (`Section 1`):**
   - `floorCbrt m := Nat.findGreatest (fun t => t ^ 3 ≤ m) m`, proving the exact bracket
     `floorCbrt m ^ 3 ≤ m ∧ m < (floorCbrt m + 1) ^ 3` and
     `2 * floorCbrt (n / 2) ^ 3 ≤ n < 2 * (floorCbrt (n / 2) + 1) ^ 3` for both odd and even `n`.
   - `cdm23_e6_strict_margin`: proves `t * (t - 1) ^ 2 < t ^ 3` and `2 * (t - 1) ^ 3 + 2 ≤ 2 * t ^ 3`
     for all `t ≥ 1`, guaranteeing that every intermediate reference point `β^i = 0^{C_{i-1}}`,
     every single-bit flip `β^i ⊕ {ℓ_i}`, and the terminal point `β^{t+1} = 0^{C_t}` strictly
     satisfy the promise-domain invariant `n ≤ 2 * hammingWt x` across both odd and even `n`.
2. **Promise-Domain Proper Colorings & Polarized Block Sensitivity (`Section 2`):**
   - `PromiseDom n x := n ≤ 2 * hammingWt x` (matching `GIP21PseudodetSearchAndFind1Core.find1Rel`)
     and `IsPromiseProperColoring φ`.
   - Direct bridge `properHypercubeColoring_to_promise` from
     `GIP21ExpanderXORAndColoringCore.IsProperHypercubeColoring`.
   - Promise-domain polarized block sensitivity `IsPromisePolarSensBlock`,
     `IsMinPromisePolarSensBlock`, `HasPromisePolarSensBlocks`, and `promisePolarBsAt`, with
     constructive minimal-block shrinking (`exists_min_promisePolarSensBlock`) and maximality
     (`promisePolarBsAt_max_no_disjoint`).
3. **Constructive Algorithm 1 & Theorem 7.3 (`Section 3`):**
   - `Alg1Branch` (`trivial_t0 | line12_bs1 | line16_s0 | line21_bs0`), `Alg1Output`, and the
     complete constructive loop `alg1Run` carrying the exact `|C_i| ≤ i * (t - 1) ^ 2`, disjoint
     `B_j`, certificate, and `φ(β^i) ∈ B_i` invariants.
   - **Theorem 7.3 (`properColoring_exists_polarized_bs0_or_bs1_cuberoot`):** every promise-domain
     proper coloring `φ` of `{0, 1}^n` has a point `β` with `n ≤ 2 * hammingWt β` satisfying
     `HasPromisePolarSensBlocks φ β false (floorCbrt (n / 2))` or
     `HasPromisePolarSensBlocks φ β true (floorCbrt (n / 2))` (an incomparable polarized
     `Ω(n^{1/3})` bound alongside `GIP '21` Theorem 14's unpolarized `Ω(√n)` expander bound).
4. **Deterministic Branch Witnesses (`n = 16` & `n = 54`) & `PromiseFIND1` Lower Bound (`Section 4`):**
   - Explicit proper colorings deterministically forcing each non-trivial termination branch of
     `alg1Run`:
     * `n = 16` (`t = 2`), **`line21_bs0`** via `phiFirst1`: `alg1_witness_n16_line21_bs0`.
     * `n = 16` (`t = 2`), **`line12_bs1`** via `phiLine12`: `alg1_witness_n16_line12_bs1`.
     * `n = 54` (`t = 3`), **`line16_s0`** via `phiLine16`: `alg1_witness_n54_line16_s0`.
   - **`PromiseFIND1` `Ω(n^{1/3})` Lower Bound (`promiseFind1_pseudodet_cuberoot_lb`):** plugs
     Theorem 7.3 directly into `CDM23MultiOutputQueryCubicTheorem.bs_le_three_mul_randDT_on_dom`
     to derive `floorCbrt (n / 2) ≤ 3 * d` and `n < 2 * (3 * d + 1) ^ 3` for every `d`-query
     `1/3`-error pseudodeterministic decision tree solving `find1Rel n hn`, without expanders,
     Nullstellensatz, or Huang's sensitivity theorem.

## References

- Arkadev Chattopadhyay, Yogesh Dahiya, and Meena Mahajan (2023), *Query Complexity of Search
  Problems*, *MFCS 2023*, LIPIcs Vol. 272, Art. 34, pp. 34:1–34:15,
  `https://doi.org/10.4230/LIPIcs.MFCS.2023.34` (journal version: *Computational Complexity* 34,
  2025, `https://doi.org/10.1007/s00037-025-00266-7`).
- Shafi Goldwasser, Russell Impagliazzo, Toniann Pitassi, and Rahul Santhanam (2021), *On the
  Pseudo-Deterministic Query Complexity of NP Search Problems*, *CCC 2021*, LIPIcs Vol. 200,
  Art. 36, pp. 36:1–36:22, `https://doi.org/10.4230/LIPIcs.CCC.2021.36`.
-/

set_option autoImplicit false

namespace PNP.CDM23PolarizedHypercubeColoringTheorem

open Finset

open PNP.FiniteSearch (Assignment)
open PNP.GIP21PseudodetSearchAndFind1Core (hammingWt hammingWt_le find1Rel HasPseudodetSearchDT)
open PNP.GIP21ExpanderXORAndColoringCore (IsProperHypercubeColoring)
open PNP.CriticalBlockSensitivityCore (flipBlock flipBlock_of_mem flipBlock_of_not_mem)
open PNP.CDM23MultiOutputQueryCubicTheorem (flipBlock_flipBlock_self flipBlock_erase_eq
  diffSet flipBlock_diffSet bs_le_three_mul_randDT_on_dom)

/-! ## Section 1: Integer Cube Root `floorCbrt` & `[CDM23-E6]` Strict-Margin Arithmetic -/

section CubeRootAndMargins

/-- Integer floor cube root `⌊m^{1/3}⌋` defined constructively via `Nat.findGreatest`. -/
def floorCbrt (m : Nat) : Nat :=
  Nat.findGreatest (fun t => t ^ 3 ≤ m) m

/-- Exact bracketing specification of `floorCbrt m`: `(floorCbrt m)^3 ≤ m < (floorCbrt m + 1)^3`. -/
theorem floorCbrt_spec (m : Nat) :
    floorCbrt m ^ 3 ≤ m ∧ m < (floorCbrt m + 1) ^ 3 := by
  constructor
  · by_cases h0 : floorCbrt m = 0
    · rw [h0]; simp
    · exact Nat.findGreatest_of_ne_zero (P := fun t => t ^ 3 ≤ m) (n := m) rfl h0
  · by_contra hge
    have hle : (floorCbrt m + 1) ^ 3 ≤ m := Nat.le_of_not_lt hge
    have hbound : floorCbrt m + 1 ≤ m := by
      have hsq : floorCbrt m + 1 ≤ (floorCbrt m + 1) ^ 3 := by
        have h1 : 1 ≤ (floorCbrt m + 1) * (floorCbrt m + 1) := by nlinarith
        have hpow : (floorCbrt m + 1) ^ 3 = (floorCbrt m + 1) * ((floorCbrt m + 1) * (floorCbrt m + 1)) := by ring
        nlinarith
      omega
    have hfg : floorCbrt m + 1 ≤ floorCbrt m := Nat.le_findGreatest hbound hle
    omega

/-- Monotonicity of `floorCbrt`. -/
theorem floorCbrt_mono {a b : Nat} (hab : a ≤ b) : floorCbrt a ≤ floorCbrt b := by
  have ha := (floorCbrt_spec a).1
  have hb := (floorCbrt_spec b).2
  by_contra hlt
  have hgt : floorCbrt b + 1 ≤ floorCbrt a := by omega
  have hpow : (floorCbrt b + 1) ^ 3 ≤ floorCbrt a ^ 3 := Nat.pow_le_pow_left hgt 3
  omega

/-- Exact value `floorCbrt (k ^ 3) = k`. -/
theorem floorCbrt_cube (k : Nat) : floorCbrt (k ^ 3) = k := by
  have hspec := floorCbrt_spec (k ^ 3)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : floorCbrt (k ^ 3) + 1 ≤ k := by omega
    have hpow := Nat.pow_le_pow_left h1 3
    omega
  · have h1 : k + 1 ≤ floorCbrt (k ^ 3) := by omega
    have hpow := Nat.pow_le_pow_left h1 3
    nlinarith

/-- Exact half-dimension bracket for Algorithm 1 (`t := ⌊(n / 2)^{1/3}⌋`), valid uniformly across
both odd and even `n`: `2 * t^3 ≤ n < 2 * (t + 1)^3`. -/
theorem floorCbrt_half_spec (n : Nat) :
    2 * floorCbrt (n / 2) ^ 3 ≤ n ∧ n < 2 * (floorCbrt (n / 2) + 1) ^ 3 := by
  obtain ⟨hlo, hhi⟩ := floorCbrt_spec (n / 2)
  omega

/-- Positivity of `floorCbrt (n / 2)` for all `n ≥ 2`. -/
theorem floorCbrt_half_pos {n : Nat} (hn : 2 ≤ n) : 1 ≤ floorCbrt (n / 2) := by
  have hhi := (floorCbrt_half_spec n).2
  by_contra h0
  have heq : floorCbrt (n / 2) = 0 := by omega
  rw [heq] at hhi
  omega

/-- **`[CDM23-E6]` Exact Strict-Margin Lemma for Algorithm 1:**
For every `t ≥ 1`:
1. `t * (t - 1) ^ 2 < t ^ 3` (strictly tightening `|C_t| ≤ t(t-1)^2 < t^3 ≤ n / 2` so that
   `β^{t+1} = 0^{C_t}` stays strictly inside `PromiseDom n` for both odd and even `n`);
2. `2 * (t - 1) ^ 3 + 2 ≤ 2 * t ^ 3` (guaranteeing that at every iteration `i ≤ t`, flipping
   `ℓ_i = φ(β^i)` in `β^i = 0^{C_{i-1}}` leaves at least `n / 2` ones so `{ℓ_i}` is a genuine
   promise-domain `1`-sensitive block). -/
theorem cdm23_e6_strict_margin {t : Nat} (ht : 1 ≤ t) :
    t * (t - 1) ^ 2 < t ^ 3 ∧ 2 * (t - 1) ^ 3 + 2 ≤ 2 * t ^ 3 := by
  cases t with
  | zero => omega
  | succ k =>
      simp only [Nat.add_sub_cancel]
      constructor <;> nlinarith

/-- Concrete `[CDM23-E6]` witness across odd and even `n` (`n = 2, 3, 16, 17, 54, 55`). -/
theorem cdm23_e6_odd_even_witness :
    floorCbrt (2 / 2) = 1 ∧ floorCbrt (3 / 2) = 1 ∧
    floorCbrt (16 / 2) = 2 ∧ floorCbrt (17 / 2) = 2 ∧
    floorCbrt (54 / 2) = 3 ∧ floorCbrt (55 / 2) = 3 ∧
    2 * (16 - 2 * (2 - 1) ^ 2) ≥ 16 ∧
    2 * (17 - 2 * (2 - 1) ^ 2) ≥ 17 ∧
    2 * (55 - 3 * (3 - 1) ^ 2) ≥ 55 := by
  have h1 : floorCbrt 1 = 1 := floorCbrt_cube 1
  have h2 : floorCbrt 8 = 2 := floorCbrt_cube 2
  have h3 : floorCbrt 27 = 3 := floorCbrt_cube 3
  refine ⟨h1, h1, h2, h2, h3, h3, by decide, by decide, by decide⟩

end CubeRootAndMargins

/-! ## Section 2: Promise-Domain Proper Colorings & Polarized Block Sensitivity -/

section PromiseColoring

/-- Promise domain `X = {x ∈ {0, 1}^n | |x| ≥ n / 2}` (written without integer rounding loss as
`n ≤ 2 * hammingWt x`), identical to `GIP21PseudodetSearchAndFind1Core.find1Rel`. -/
def PromiseDom (n : Nat) (x : Assignment n) : Prop :=
  n ≤ 2 * hammingWt x

/-- Promise-domain proper coloring of the `n`-dimensional Boolean hypercube (`CDM '23` Algorithm 1,
line 1): `φ(x)` names a `1`-coordinate of `x` on every `x ∈ PromiseDom n`. -/
def IsPromiseProperColoring {n : Nat} (φ : Assignment n → Fin n) : Prop :=
  ∀ x : Assignment n, PromiseDom n x → x (φ x) = true

/-- Every global proper hypercube coloring (`GIP '21` Definition 13) restricts to a promise-domain
proper coloring for all `n ≥ 1`. -/
theorem properHypercubeColoring_to_promise {n : Nat} (hn : 1 ≤ n) {φ : Assignment n → Fin n}
    (h : IsProperHypercubeColoring φ) : IsPromiseProperColoring φ := by
  intro x hx
  have hpos : 0 < hammingWt x := by dsimp only [PromiseDom] at hx; omega
  exact h x hpos

/-- Reference assignment `0^C` (`zeroOn C`) that is `false` on `C` and `true` outside `C`. -/
def zeroOn {n : Nat} (C : Finset (Fin n)) : Assignment n :=
  fun i => decide (i ∉ C)

/-- Exact Hamming weight of `zeroOn C`: `hammingWt (zeroOn C) = n - C.card`. -/
theorem hammingWt_zeroOn {n : Nat} (C : Finset (Fin n)) :
    hammingWt (zeroOn C) = n - C.card := by
  dsimp only [hammingWt]
  have hflt : (Finset.univ.filter fun i : Fin n => zeroOn C i = true) = Finset.univ \ C := by
    ext i; simp [zeroOn]
  rw [hflt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]

/-- Flipping a `0`-block `B` of `x` increases Hamming weight by `B.card`. -/
theorem hammingWt_flipBlock_zeros {n : Nat} (x : Assignment n) (B : Finset (Fin n))
    (hB : ∀ i ∈ B, x i = false) :
    hammingWt (flipBlock x B) = hammingWt x + B.card := by
  dsimp only [hammingWt]
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin n => x i = true) B := by
    rw [Finset.disjoint_left]
    intro i hi hiB
    have ht := (Finset.mem_filter.mp hi).2
    rw [hB i hiB] at ht; cases ht
  have hunion : (Finset.univ.filter fun i : Fin n => flipBlock x B i = true) =
      (Finset.univ.filter fun i : Fin n => x i = true) ∪ B := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases hiB : i ∈ B
    · simp [flipBlock_of_mem hiB, hB i hiB, hiB]
    · simp [flipBlock_of_not_mem hiB, hiB]
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-- Flipping a `1`-block `B` of `x` decreases Hamming weight by `B.card`. -/
theorem hammingWt_flipBlock_ones {n : Nat} (x : Assignment n) (B : Finset (Fin n))
    (hB : ∀ i ∈ B, x i = true) :
    hammingWt (flipBlock x B) + B.card = hammingWt x := by
  dsimp only [hammingWt]
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin n => flipBlock x B i = true) B := by
    rw [Finset.disjoint_left]
    intro i hi hiB
    have ht := (Finset.mem_filter.mp hi).2
    rw [flipBlock_of_mem hiB, hB i hiB] at ht; cases ht
  have hunion : (Finset.univ.filter fun i : Fin n => flipBlock x B i = true) ∪ B =
      (Finset.univ.filter fun i : Fin n => x i = true) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hiB : i ∈ B
    · simp [flipBlock_of_mem hiB, hB i hiB, hiB]
    · simp [flipBlock_of_not_mem hiB, hiB]
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- Any `0`-block flip from a `PromiseDom n` assignment remains in `PromiseDom n`. -/
theorem promiseDom_flipBlock_zeros {n : Nat} {x : Assignment n} (hx : PromiseDom n x)
    {B : Finset (Fin n)} (hB : ∀ i ∈ B, x i = false) :
    PromiseDom n (flipBlock x B) := by
  dsimp only [PromiseDom] at hx ⊢
  rw [hammingWt_flipBlock_zeros x B hB]
  omega

/-- A promise-domain `b`-sensitive block `B` of `φ` at `x`: `B` is nonempty, constant with value
`b` at `x`, keeps `flipBlock x B` inside `PromiseDom n`, and changes `φ`. -/
def IsPromisePolarSensBlock {n : Nat} (φ : Assignment n → Fin n) (x : Assignment n)
    (b : Bool) (B : Finset (Fin n)) : Prop :=
  B.Nonempty ∧ (∀ i ∈ B, x i = b) ∧ PromiseDom n (flipBlock x B) ∧ φ (flipBlock x B) ≠ φ x

/-- Minimality predicate for a promise-domain `b`-sensitive block `B` of `φ` at `x`. -/
def IsMinPromisePolarSensBlock {n : Nat} (φ : Assignment n → Fin n) (x : Assignment n)
    (b : Bool) (B : Finset (Fin n)) : Prop :=
  IsPromisePolarSensBlock φ x b B ∧
  ∀ B' : Finset (Fin n), B' ⊂ B → ¬ IsPromisePolarSensBlock φ x b B'

/-- Predicate asserting that `φ` has `r` pairwise disjoint promise-domain `b`-sensitive blocks at
`x`. -/
def HasPromisePolarSensBlocks {n : Nat} (φ : Assignment n → Fin n) (x : Assignment n)
    (b : Bool) (r : Nat) : Prop :=
  ∃ B : Fin r → Finset (Fin n),
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧ ∀ i, IsPromisePolarSensBlock φ x b (B i)

/-- Every promise-domain `b`-sensitive block contains a minimal promise-domain `b`-sensitive
sub-block. -/
theorem exists_min_promisePolarSensBlock {n : Nat} (φ : Assignment n → Fin n)
    (x : Assignment n) (b : Bool) :
    ∀ B : Finset (Fin n), IsPromisePolarSensBlock φ x b B →
      ∃ B' ⊆ B, IsMinPromisePolarSensBlock φ x b B' := by
  intro B
  induction hk : B.card using Nat.strongRecOn generalizing B with
  | ind k ih =>
      intro hB
      by_cases hmin : ∀ B' : Finset (Fin n), B' ⊂ B → ¬ IsPromisePolarSensBlock φ x b B'
      · exact ⟨B, Finset.Subset.refl B, hB, hmin⟩
      · push Not at hmin
        obtain ⟨B₁, hB₁_ssub, hB₁_sens⟩ := hmin
        have hlt : B₁.card < k := by rw [← hk]; exact Finset.card_lt_card hB₁_ssub
        obtain ⟨B', hB'_sub, hB'_min⟩ := ih B₁.card hlt B₁ rfl hB₁_sens
        exact ⟨B', hB'_sub.trans hB₁_ssub.subset, hB'_min⟩

/-- Any family of `r` pairwise disjoint promise-domain `b`-sensitive blocks has `r ≤ n`. -/
theorem hasPromisePolarSensBlocks_le_n {n r : Nat} {φ : Assignment n → Fin n}
    {x : Assignment n} {b : Bool} (h : HasPromisePolarSensBlocks φ x b r) : r ≤ n := by
  obtain ⟨B, hdisj, hsens⟩ := h
  have hle : r ≤ (Finset.univ.biUnion B).card := by
    rw [Finset.card_biUnion (fun i _ j _ hij => hdisj i j hij)]
    calc r = ∑ _i : Fin r, 1 := by simp
      _ ≤ ∑ i : Fin r, (B i).card :=
          Finset.sum_le_sum fun i _ => Finset.card_pos.mpr (hsens i).1
  exact hle.trans ((Finset.card_le_univ _).trans (by simp))

/-- Promise-domain polarized block sensitivity `bs_b^{X}(φ, x)`. -/
noncomputable def promisePolarBsAt {n : Nat} (φ : Assignment n → Fin n)
    (x : Assignment n) (b : Bool) : Nat := by
  classical
  exact Nat.findGreatest (HasPromisePolarSensBlocks φ x b) n

/-- `promisePolarBsAt φ x b` is achieved by a family of pairwise disjoint **minimal**
promise-domain `b`-sensitive blocks. -/
theorem exists_max_min_promisePolarSensBlocks {n : Nat} (φ : Assignment n → Fin n)
    (x : Assignment n) (b : Bool) :
    ∃ B : Fin (promisePolarBsAt φ x b) → Finset (Fin n),
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      ∀ i, IsMinPromisePolarSensBlock φ x b (B i) := by
  classical
  have hhas : HasPromisePolarSensBlocks φ x b (promisePolarBsAt φ x b) := by
    by_cases h0 : promisePolarBsAt φ x b = 0
    · rw [h0]
      exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    · exact Nat.findGreatest_of_ne_zero rfl h0
  obtain ⟨B₀, hdisj₀, hsens₀⟩ := hhas
  have hmin : ∀ i : Fin (promisePolarBsAt φ x b),
      ∃ B' ⊆ B₀ i, IsMinPromisePolarSensBlock φ x b B' :=
    fun i => exists_min_promisePolarSensBlock φ x b (B₀ i) (hsens₀ i)
  refine ⟨fun i => (hmin i).choose, ?_, fun i => (hmin i).choose_spec.2⟩
  intro i j hij
  exact (hdisj₀ i j hij).mono (hmin i).choose_spec.1 (hmin j).choose_spec.1

/-- Any upper witness `HasPromisePolarSensBlocks φ x b r` implies `r ≤ promisePolarBsAt φ x b`. -/
theorem le_promisePolarBsAt {n r : Nat} {φ : Assignment n → Fin n}
    {x : Assignment n} {b : Bool} (h : HasPromisePolarSensBlocks φ x b r) :
    r ≤ promisePolarBsAt φ x b := by
  classical
  exact Nat.le_findGreatest (hasPromisePolarSensBlocks_le_n h) h

/-- Maximality of `promisePolarBsAt`: no promise-domain `b`-sensitive block `D` can be disjoint
from the union of a maximizing family `B : Fin (promisePolarBsAt φ x b) → Finset (Fin n)`. -/
theorem promisePolarBsAt_max_no_disjoint {n : Nat} {φ : Assignment n → Fin n}
    {x : Assignment n} {b : Bool}
    (B : Fin (promisePolarBsAt φ x b) → Finset (Fin n))
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hsens : ∀ i, IsPromisePolarSensBlock φ x b (B i))
    {D : Finset (Fin n)} (hD : IsPromisePolarSensBlock φ x b D)
    (hD_disj : Disjoint D (Finset.univ.biUnion B)) : False := by
  let s := promisePolarBsAt φ x b
  let B' : Fin (s + 1) → Finset (Fin n) := fun i =>
    if hi : i.val < s then B ⟨i.val, hi⟩ else D
  have hhas : HasPromisePolarSensBlocks φ x b (s + 1) := by
    refine ⟨B', ?_, ?_⟩
    · intro i j hij
      dsimp only [B']
      by_cases hi : i.val < s <;> by_cases hj : j.val < s
      · simp only [hi, hj, ↓reduceDIte]
        exact hdisj ⟨i.val, hi⟩ ⟨j.val, hj⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
      · simp only [hi, hj, ↓reduceDIte]
        exact (hD_disj.mono_right
          (Finset.subset_biUnion_of_mem B (Finset.mem_univ (⟨i.val, hi⟩ : Fin (promisePolarBsAt φ x b))))).symm
      · simp only [hi, hj, ↓reduceDIte]
        exact hD_disj.mono_right
          (Finset.subset_biUnion_of_mem B (Finset.mem_univ (⟨j.val, hj⟩ : Fin (promisePolarBsAt φ x b))))
      · exact absurd (Fin.ext (by omega)) hij
    · intro i
      dsimp only [B']
      by_cases hi : i.val < s
      · simp only [hi, ↓reduceDIte]; exact hsens ⟨i.val, hi⟩
      · simp only [hi, ↓reduceDIte]; exact hD
  have hle := le_promisePolarBsAt hhas
  omega

/-- If `B` is a minimal promise-domain `1`-sensitive block of `φ` at `x`, then at `β' = flipBlock x B`,
every singleton `{u}` (`u ∈ B`) is a promise-domain `0`-sensitive block of `φ` at `β'`
(justifying Line 16 of Algorithm 1). -/
theorem min_one_block_gives_zero_sens_singletons {n : Nat} {φ : Assignment n → Fin n}
    {x : Assignment n} {B : Finset (Fin n)} (hmin : IsMinPromisePolarSensBlock φ x true B) :
    let β' := flipBlock x B
    PromiseDom n β' ∧ ∀ u ∈ B, IsPromisePolarSensBlock φ β' false {u} := by
  intro β'
  refine ⟨hmin.1.2.2.1, fun u hu => ?_⟩
  have hβ'_u : β' u = false := by
    dsimp only [β']
    rw [flipBlock_of_mem hu, hmin.1.2.1 u hu]; rfl
  have hβ'_dom : PromiseDom n (flipBlock β' {u}) :=
    promiseDom_flipBlock_zeros hmin.1.2.2.1 (fun w hw => by
      rw [Finset.mem_singleton.mp hw]; exact hβ'_u)
  have hflip_eq : flipBlock β' {u} = flipBlock x (B.erase u) := by
    dsimp only [β']
    exact flipBlock_erase_eq x B hu
  refine ⟨Finset.singleton_nonempty u, fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hβ'_u,
    hβ'_dom, ?_⟩
  rw [hflip_eq]
  intro hcontra
  have hne_x : φ (flipBlock x (B.erase u)) ≠ φ x := by
    rw [hcontra]; exact hmin.1.2.2.2
  by_cases hemp : B.erase u = ∅
  · have heq_x : flipBlock x (B.erase u) = x := by
      rw [hemp]; funext w; simp [flipBlock]
    rw [heq_x] at hne_x
    exact hne_x rfl
  · have hssub : B.erase u ⊂ B := Finset.erase_ssubset hu
    apply hmin.2 (B.erase u) hssub
    refine ⟨Finset.nonempty_iff_ne_empty.mpr hemp,
      fun w hw => hmin.1.2.1 w (Finset.erase_subset u B hw), ?_, hne_x⟩
    rwa [← hflip_eq]

end PromiseColoring

/-! ## Section 3: Constructive Algorithm 1 & Theorem 7.3 (`Ω(n^{1/3})` Polarized Coloring) -/

section Algorithm1

/-- Termination branch classification of `CDM '23` Algorithm 1. -/
inductive Alg1Branch where
  -- Degenerate regime `n < 2` (`t = ⌊(n/2)^{1/3}⌋ = 0`).
  | trivial_t0
  -- Early exit at Line 12: `bs₁(φ, β^i) ≥ t` (`1`-block sensitivity witness).
  | line12_bs1
  -- Early exit at Line 16: some minimal `1`-block has size `≥ t`, yielding `s₀(φ, β^i ⊕ B_{i,j}) ≥ t`.
  | line16_s0
  -- Post-loop exit at Line 21: all `t` iterations finish, yielding `bs₀(φ, β^{t+1}) ≥ t`.
  | line21_bs0
  deriving DecidableEq, Repr

/-- Certified output record of `CDM '23` Algorithm 1 on a promise-domain proper coloring `φ`. -/
structure Alg1Output (n : Nat) (φ : Assignment n → Fin n) where
  -- Which branch of Algorithm 1 produced the witness.
  branch : Alg1Branch
  -- Witness point `β ∈ PromiseDom n`.
  point : Assignment n
  -- Polarity `b ∈ {false, true}` of the returned sensitive blocks (`false` = `0`-blocks,
  -- `true` = `1`-blocks).
  polarity : Bool
  -- Family of `t = ⌊(n / 2)^{1/3}⌋` pairwise disjoint promise-domain `polarity`-sensitive blocks.
  blocks : Fin (floorCbrt (n / 2)) → Finset (Fin n)
  -- Witness point lies in `PromiseDom n` (`n ≤ 2 * hammingWt point`).
  in_dom : PromiseDom n point
  -- Returned blocks are pairwise disjoint.
  disjoint : ∀ i j, i ≠ j → Disjoint (blocks i) (blocks j)
  -- Every returned block is a promise-domain `polarity`-sensitive block at `point`.
  polar_sens : ∀ i, IsPromisePolarSensBlock φ point polarity (blocks i)

-- Loop invariant state of Algorithm 1 after `i` completed iterations (`0 ≤ i ≤ t`).
private structure Alg1State (n t : Nat) (φ : Assignment n → Fin n) (i : Nat) where
  C : Finset (Fin n)
  B : Fin i → Finset (Fin n)
  C_eq : C = Finset.univ.biUnion B
  card_le : C.card ≤ i * (t - 1) ^ 2
  B_nonempty : ∀ j : Fin i, (B j).Nonempty
  B_disj : ∀ j₁ j₂ : Fin i, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂)
  step_cert : ∀ j : Fin i,
    let C_prev : Finset (Fin n) :=
      Finset.univ.biUnion fun k : Fin i => if k.val < j.val then B k else ∅
    let C_curr : Finset (Fin n) := C_prev ∪ B j
    (∀ α : Assignment n, PromiseDom n α →
      (∀ u ∈ C_curr, α u = zeroOn C_prev u) → φ α = φ (zeroOn C_prev)) ∧
    φ (zeroOn C_prev) ∈ B j

-- Helper: extract `t` distinct elements from a Finset `D` with `t ≤ D.card`.
private noncomputable def pickDistinct {n t : Nat} (D : Finset (Fin n)) (hD : t ≤ D.card) :
    { f : Fin t → Fin n // Function.Injective f ∧ ∀ r : Fin t, f r ∈ D } := by
  classical
  let e : Fin D.card ≃ D := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
  refine ⟨fun r => (e ⟨r.val, lt_of_lt_of_le r.isLt hD⟩).val, ?_, ?_⟩
  · intro r₁ r₂ heq
    have hsub := Subtype.ext heq
    have hidx := e.injective hsub
    exact Fin.ext (Fin.mk.inj hidx)
  · intro r
    exact (e ⟨r.val, lt_of_lt_of_le r.isLt hD⟩).property

-- Recursive execution of the Algorithm 1 `for`-loop from completed iteration `i` up to `t`.
private noncomputable def alg1Loop {n : Nat} (φ : Assignment n → Fin n)
    (hφ : IsPromiseProperColoring φ) (ht : 1 ≤ floorCbrt (n / 2)) :
    ∀ (rem i : Nat), i + rem = floorCbrt (n / 2) →
      Alg1State n (floorCbrt (n / 2)) φ i → Alg1Output n φ
  | 0, i, hi_eq, st => by
      classical
      have hit : i = floorCbrt (n / 2) := by omega
      subst hit
      -- Line 20–21: `β^{t+1} = 0^{C_t}` with `t` disjoint `0`-sensitive blocks `B_0, ..., B_{t-1}`.
      let t := floorCbrt (n / 2)
      have htn : 2 * t ^ 3 ≤ n := (floorCbrt_half_spec n).1
      have hstrict : t * (t - 1) ^ 2 < t ^ 3 := (cdm23_e6_strict_margin ht).1
      have hdom : PromiseDom n (zeroOn st.C) := by
        dsimp only [PromiseDom]
        rw [hammingWt_zeroOn]
        have := st.card_le
        dsimp only [t] at htn hstrict
        omega
      refine
        { branch := .line21_bs0
          point := zeroOn st.C
          polarity := false
          blocks := st.B
          in_dom := hdom
          disjoint := st.B_disj
          polar_sens := fun j => ?_ }
      have hBj_sub : st.B j ⊆ st.C := by
        rw [st.C_eq]
        exact Finset.subset_biUnion_of_mem st.B (Finset.mem_univ j)
      have hzeros : ∀ u ∈ st.B j, zeroOn st.C u = false := by
        intro u hu
        dsimp only [zeroOn]
        simp [hBj_sub hu]
      have hflip_dom : PromiseDom n (flipBlock (zeroOn st.C) (st.B j)) :=
        promiseDom_flipBlock_zeros hdom hzeros
      refine ⟨st.B_nonempty j, hzeros, hflip_dom, ?_⟩
      let C_prev : Finset (Fin n) :=
        Finset.univ.biUnion fun k : Fin (floorCbrt (n / 2)) => if k.val < j.val then st.B k else ∅
      have hstep := st.step_cert j
      have hCprev_sub : C_prev ⊆ st.C := by
        intro u hu
        obtain ⟨k, _, huk⟩ := Finset.mem_biUnion.mp hu
        by_cases hkj : k.val < j.val
        · simp only [hkj, ↓reduceIte] at huk
          rw [st.C_eq]
          exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, huk⟩
        · simp only [hkj, ↓reduceIte] at huk; cases huk
      have hCprev_disj : Disjoint C_prev (st.B j) := by
        rw [Finset.disjoint_left]
        intro u huC huB
        obtain ⟨k, _, huk⟩ := Finset.mem_biUnion.mp huC
        by_cases hkj : k.val < j.val
        · simp only [hkj, ↓reduceIte] at huk
          have hkne : k ≠ j := fun h => by subst h; omega
          exact Finset.disjoint_left.mp (st.B_disj k j hkne) huk huB
        · simp only [hkj, ↓reduceIte] at huk; cases huk
      have hagree : ∀ u ∈ C_prev ∪ st.B j,
          flipBlock (zeroOn st.C) (st.B j) u = zeroOn C_prev u := by
        intro u hu
        rcases Finset.mem_union.mp hu with huP | huB
        · have hu_notB : u ∉ st.B j := Finset.disjoint_left.mp hCprev_disj huP
          rw [flipBlock_of_not_mem hu_notB]
          dsimp only [zeroOn]
          simp [hCprev_sub huP, huP]
        · have hu_notP : u ∉ C_prev := fun h => Finset.disjoint_left.mp hCprev_disj h huB
          rw [flipBlock_of_mem huB]
          dsimp only [zeroOn]
          simp [hBj_sub huB, hu_notP]
      have hφ_eq : φ (flipBlock (zeroOn st.C) (st.B j)) = φ (zeroOn C_prev) :=
        hstep.1 (flipBlock (zeroOn st.C) (st.B j)) hflip_dom hagree
      rw [hφ_eq]
      intro hcontra
      have hℓ_in_C : φ (zeroOn C_prev) ∈ st.C := hBj_sub hstep.2
      have htrue : zeroOn st.C (φ (zeroOn st.C)) = true := hφ (zeroOn st.C) hdom
      rw [← hcontra] at htrue
      dsimp only [zeroOn] at htrue
      simp [hℓ_in_C] at htrue
  | rem + 1, i, hi_eq, st => by
      classical
      let t := floorCbrt (n / 2)
      have hit_lt : i < t := by omega
      have htn : 2 * t ^ 3 ≤ n := (floorCbrt_half_spec n).1
      have hmargin := cdm23_e6_strict_margin ht
      let β := zeroOn st.C
      have hC_cube : st.C.card ≤ (t - 1) ^ 3 := by
        have h1 : st.C.card ≤ i * (t - 1) ^ 2 := st.card_le
        have h2 : i ≤ t - 1 := by omega
        have h3 : i * (t - 1) ^ 2 ≤ (t - 1) * (t - 1) ^ 2 := Nat.mul_le_mul_right _ h2
        have h4 : (t - 1) * (t - 1) ^ 2 = (t - 1) ^ 3 := by ring
        omega
      have hβ_dom : PromiseDom n β := by
        dsimp only [PromiseDom, β]
        rw [hammingWt_zeroOn]
        dsimp only [t] at htn hC_cube
        omega
      let s := promisePolarBsAt φ β true
      let hfam_ex := exists_max_min_promisePolarSensBlocks φ β true
      let fam : Fin s → Finset (Fin n) := hfam_ex.choose
      have hfam_disj : ∀ a b, a ≠ b → Disjoint (fam a) (fam b) := hfam_ex.choose_spec.1
      have hfam_min : ∀ a, IsMinPromisePolarSensBlock φ β true (fam a) := hfam_ex.choose_spec.2
      -- Line 11–12: if `t ≤ s`, return `β` and `t` disjoint `1`-sensitive blocks.
      if hst : t ≤ s then
        exact
          { branch := .line12_bs1
            point := β
            polarity := true
            blocks := fun r => fam ⟨r.val, lt_of_lt_of_le r.isLt hst⟩
            in_dom := hβ_dom
            disjoint := fun r₁ r₂ hne =>
              hfam_disj ⟨r₁.val, lt_of_lt_of_le r₁.isLt hst⟩
                ⟨r₂.val, lt_of_lt_of_le r₂.isLt hst⟩
                (fun h => hne (Fin.ext (Fin.mk.inj h)))
            polar_sens := fun r => (hfam_min ⟨r.val, lt_of_lt_of_le r.isLt hst⟩).1 }
      -- Line 14–16: if some minimal block `fam j` has size `≥ t`, return `β ⊕ fam j` and singletons.
      else if hbig : ∃ j : Fin s, t ≤ (fam j).card then
        let j₀ := hbig.choose
        have hj₀ : t ≤ (fam j₀).card := hbig.choose_spec
        let D := fam j₀
        let hsing := min_one_block_gives_zero_sens_singletons (hfam_min j₀)
        let picked := pickDistinct D hj₀
        exact
          { branch := .line16_s0
            point := flipBlock β D
            polarity := false
            blocks := fun r => {picked.val r}
            in_dom := hsing.1
            disjoint := fun r₁ r₂ hne =>
              Finset.disjoint_singleton.mpr (fun heq => hne (picked.property.1 heq))
            polar_sens := fun r => hsing.2 (picked.val r) (picked.property.2 r) }
      -- Line 18: extend `C` by `B_new := ⋃ fam` and advance to iteration `i + 1`.
      else
        let B_new : Finset (Fin n) := Finset.univ.biUnion fam
        have hs_lt : s < t := Nat.lt_of_not_le hst
        have hsmall : ∀ j : Fin s, (fam j).card < t := fun j =>
          Nat.lt_of_not_le fun hge => hbig ⟨j, hge⟩
        have hBnew_card : B_new.card ≤ (t - 1) ^ 2 := by
          calc B_new.card ≤ ∑ j : Fin s, (fam j).card := Finset.card_biUnion_le
            _ ≤ ∑ _j : Fin s, (t - 1) := Finset.sum_le_sum fun j _ => by have := hsmall j; omega
            _ = s * (t - 1) := by simp
            _ ≤ (t - 1) * (t - 1) := Nat.mul_le_mul_right (t - 1) (by omega)
            _ = (t - 1) ^ 2 := by ring
        have hBnew_disj_C : Disjoint st.C B_new := by
          rw [Finset.disjoint_left]
          intro u huC huB
          obtain ⟨j, _, huj⟩ := Finset.mem_biUnion.mp huB
          have htrue : β u = true := (hfam_min j).1.2.1 u huj
          dsimp only [β, zeroOn] at htrue
          simp [huC] at htrue
        -- `{φ β}` is a promise-domain `1`-sensitive block of `β`, so `φ β ∈ B_new`.
        have hℓ_sens : IsPromisePolarSensBlock φ β true {φ β} := by
          have hβ_ℓ : β (φ β) = true := hφ β hβ_dom
          have hflip_dom : PromiseDom n (flipBlock β {φ β}) := by
            dsimp only [PromiseDom]
            have h1 := hammingWt_flipBlock_ones β {φ β} (fun w hw => by
              rw [Finset.mem_singleton.mp hw]; exact hβ_ℓ)
            have hwtβ : hammingWt β = n - st.C.card := hammingWt_zeroOn st.C
            rw [Finset.card_singleton] at h1
            dsimp only [t] at htn hC_cube
            omega
          refine ⟨Finset.singleton_nonempty _, fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hβ_ℓ,
            hflip_dom, ?_⟩
          intro hcontra
          have htrue := hφ (flipBlock β {φ β}) hflip_dom
          rw [hcontra, flipBlock_of_mem (Finset.mem_singleton_self _), hβ_ℓ] at htrue
          cases htrue
        have hℓ_in_Bnew : φ β ∈ B_new := by
          by_contra hnot
          exact promisePolarBsAt_max_no_disjoint fam hfam_disj (fun a => (hfam_min a).1) hℓ_sens
            (Finset.disjoint_singleton_left.mpr hnot)
        have hcert_new : ∀ α : Assignment n, PromiseDom n α →
            (∀ u ∈ st.C ∪ B_new, α u = β u) → φ α = φ β := by
          intro α hα_dom hagree
          by_contra hne
          let diff := diffSet β α
          have hdiff_ne : diff.Nonempty := by
            by_contra hemp
            have h0 : diff = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
            have heq : α = β := by
              rw [← flipBlock_diffSet β α]; dsimp only [diff] at h0; rw [h0]
              funext u; simp [flipBlock]
            exact hne (congrArg φ heq)
          have hdiff_disj : Disjoint diff (st.C ∪ B_new) := by
            rw [Finset.disjoint_left]
            intro u huD huCB
            have hne_u : β u ≠ α u := (Finset.mem_filter.mp huD).2
            exact hne_u (hagree u huCB).symm
          have hdiff_ones : ∀ u ∈ diff, β u = true := by
            intro u huD
            have hu_notC : u ∉ st.C :=
              fun h => Finset.disjoint_left.mp hdiff_disj huD (Finset.mem_union_left _ h)
            dsimp only [β, zeroOn]; simp [hu_notC]
          have hdiff_sens : IsPromisePolarSensBlock φ β true diff := by
            refine ⟨hdiff_ne, hdiff_ones, ?_, ?_⟩
            · rwa [flipBlock_diffSet]
            · rwa [flipBlock_diffSet]
          exact promisePolarBsAt_max_no_disjoint fam hfam_disj (fun a => (hfam_min a).1) hdiff_sens
            (hdiff_disj.mono_right Finset.subset_union_right)
        let B' : Fin (i + 1) → Finset (Fin n) := fun j =>
          if hj : j.val < i then st.B ⟨j.val, hj⟩ else B_new
        have hC_eq' : st.C ∪ B_new = Finset.univ.biUnion B' := by
          ext u
          simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
          constructor
          · rintro (huC | huB)
            · rw [st.C_eq] at huC
              obtain ⟨k, _, huk⟩ := Finset.mem_biUnion.mp huC
              exact ⟨⟨k.val, Nat.lt_succ_of_lt k.isLt⟩, by simp [B', k.isLt, huk]⟩
            · exact ⟨⟨i, Nat.lt_succ_self i⟩, by simp [B', huB]⟩
          · rintro ⟨k, huk⟩
            dsimp only [B'] at huk
            by_cases hk : k.val < i
            · simp only [hk, ↓reduceDIte] at huk
              left; rw [st.C_eq]; exact Finset.mem_biUnion.mpr ⟨⟨k.val, hk⟩, Finset.mem_univ _, huk⟩
            · simp only [hk, ↓reduceDIte] at huk
              exact Or.inr huk
        let st' : Alg1State n t φ (i + 1) :=
          { C := st.C ∪ B_new
            B := B'
            C_eq := hC_eq'
            card_le := by
              have hu := Finset.card_union_le st.C B_new
              have hst_c := st.card_le
              have hmul : (i + 1) * (t - 1) ^ 2 = i * (t - 1) ^ 2 + (t - 1) ^ 2 := by ring
              dsimp only [t] at hBnew_card hmul ⊢
              omega
            B_nonempty := fun j => by
              dsimp only [B']
              by_cases hj : j.val < i
              · simp only [hj, ↓reduceDIte]; exact st.B_nonempty ⟨j.val, hj⟩
              · simp only [hj, ↓reduceDIte]; exact ⟨φ β, hℓ_in_Bnew⟩
            B_disj := fun j₁ j₂ hne => by
              dsimp only [B']
              by_cases h1 : j₁.val < i <;> by_cases h2 : j₂.val < i
              · simp only [h1, h2, ↓reduceDIte]
                exact st.B_disj ⟨j₁.val, h1⟩ ⟨j₂.val, h2⟩ (fun h => hne (Fin.ext (Fin.mk.inj h)))
              · simp only [h1, h2, ↓reduceDIte]
                have hsub : st.B ⟨j₁.val, h1⟩ ⊆ st.C := by
                  rw [st.C_eq]; exact Finset.subset_biUnion_of_mem st.B (Finset.mem_univ _)
                exact hBnew_disj_C.mono_left hsub
              · simp only [h1, h2, ↓reduceDIte]
                have hsub : st.B ⟨j₂.val, h2⟩ ⊆ st.C := by
                  rw [st.C_eq]; exact Finset.subset_biUnion_of_mem st.B (Finset.mem_univ _)
                exact (hBnew_disj_C.mono_left hsub).symm
              · exact absurd (Fin.ext (by omega)) hne
            step_cert := fun j => by
              by_cases hj : j.val < i
              · have hprev_eq : (Finset.univ.biUnion fun k : Fin (i + 1) =>
                    if k.val < j.val then B' k else ∅) =
                    (Finset.univ.biUnion fun k : Fin i =>
                      if k.val < (⟨j.val, hj⟩ : Fin i).val then st.B k else ∅) := by
                  ext u
                  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
                  constructor
                  · rintro ⟨k, huk⟩
                    by_cases hkj : k.val < j.val
                    · simp only [hkj, ↓reduceIte] at huk
                      have hki : k.val < i := lt_trans hkj hj
                      simp only [B', hki, ↓reduceDIte] at huk
                      exact ⟨⟨k.val, hki⟩, by simp [hkj, huk]⟩
                    · simp only [hkj, ↓reduceIte] at huk; cases huk
                  · rintro ⟨k, huk⟩
                    by_cases hkj : k.val < j.val
                    · simp only [hkj, ↓reduceIte] at huk
                      exact ⟨⟨k.val, Nat.lt_succ_of_lt k.isLt⟩, by simp [B', k.isLt, hkj, huk]⟩
                    · simp only [hkj, ↓reduceIte] at huk; cases huk
                have hBj_eq : B' j = st.B ⟨j.val, hj⟩ := by simp [B', hj]
                simpa only [hprev_eq, hBj_eq] using st.step_cert ⟨j.val, hj⟩
              · have hji : j.val = i := by omega
                have hprev_eq : (Finset.univ.biUnion fun k : Fin (i + 1) =>
                    if k.val < j.val then B' k else ∅) = st.C := by
                  rw [st.C_eq]
                  ext u
                  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
                  constructor
                  · rintro ⟨k, huk⟩
                    by_cases hkj : k.val < j.val
                    · simp only [hkj, ↓reduceIte] at huk
                      have hki : k.val < i := by omega
                      simp only [B', hki, ↓reduceDIte] at huk
                      exact ⟨⟨k.val, hki⟩, huk⟩
                    · simp only [hkj, ↓reduceIte] at huk; cases huk
                  · rintro ⟨k, huk⟩
                    have hkj : k.val < j.val := by omega
                    exact ⟨⟨k.val, Nat.lt_succ_of_lt k.isLt⟩, by simp [B', k.isLt, hkj, huk]⟩
                have hBj_eq : B' j = B_new := by simp [B', hj]
                simpa only [hprev_eq, hBj_eq] using And.intro hcert_new hℓ_in_Bnew }
        exact alg1Loop φ hφ ht rem (i + 1) (by omega) st'

-- Base-case characterization of `alg1Loop` at `rem = 0` (Line 21 termination).
private theorem alg1Loop_zero {n : Nat} (φ : Assignment n → Fin n)
    (hφ : IsPromiseProperColoring φ) (ht : 1 ≤ floorCbrt (n / 2))
    (i : Nat) (hi : i + 0 = floorCbrt (n / 2)) (st : Alg1State n (floorCbrt (n / 2)) φ i) :
    (alg1Loop φ hφ ht 0 i hi st).branch = Alg1Branch.line21_bs0 ∧
    (alg1Loop φ hφ ht 0 i hi st).polarity = false ∧
    (alg1Loop φ hφ ht 0 i hi st).point = zeroOn st.C := by
  have hit : i = floorCbrt (n / 2) := by omega
  subst hit
  unfold alg1Loop
  exact ⟨rfl, rfl, rfl⟩

/-- **Constructive Execution of `CDM '23` Algorithm 1 (`alg1Run`):**
Given any `n : Nat` and any promise-domain proper coloring `φ : Assignment n → Fin n`, returns a
certified `Alg1Output n φ` containing a witness point `β ∈ PromiseDom n`, polarity `b`, and
`⌊(n / 2)^{1/3}⌋` pairwise disjoint promise-domain `b`-sensitive blocks. -/
noncomputable def alg1Run {n : Nat} (φ : Assignment n → Fin n)
    (hφ : IsPromiseProperColoring φ) : Alg1Output n φ :=
  if ht : 1 ≤ floorCbrt (n / 2) then
    let st0 : Alg1State n (floorCbrt (n / 2)) φ 0 :=
      { C := ∅
        B := fun j => Fin.elim0 j
        C_eq := by ext u; simp
        card_le := by simp
        B_nonempty := fun j => Fin.elim0 j
        B_disj := fun j => Fin.elim0 j
        step_cert := fun j => Fin.elim0 j }
    alg1Loop φ hφ ht (floorCbrt (n / 2)) 0 (Nat.zero_add _) st0
  else
    have ht0 : floorCbrt (n / 2) = 0 := by omega
    { branch := .trivial_t0
      point := fun _ => true
      polarity := false
      blocks := fun r => Fin.elim0 (ht0 ▸ r)
      in_dom := by
        dsimp only [PromiseDom, hammingWt]
        simp
        omega
      disjoint := fun r => Fin.elim0 (ht0 ▸ r)
      polar_sens := fun r => Fin.elim0 (ht0 ▸ r) }

/-- **CDM '23 Theorem 7.3 (`properColoring_exists_polarized_bs0_or_bs1_cuberoot`):**
Every promise-domain proper coloring `φ` of the `n`-dimensional Boolean hypercube has a point
`β ∈ {0, 1}^n` with `n ≤ 2 * hammingWt β` satisfying either `bs₀^{X}(φ, β) ≥ ⌊(n / 2)^{1/3}⌋` or
`bs₁^{X}(φ, β) ≥ ⌊(n / 2)^{1/3}⌋` (with `2 * ⌊(n / 2)^{1/3}⌋ ^ 3 ≤ n < 2 * (⌊(n / 2)^{1/3}⌋ + 1)^3`). -/
theorem properColoring_exists_polarized_bs0_or_bs1_cuberoot {n : Nat}
    (φ : Assignment n → Fin n) (hφ : IsPromiseProperColoring φ) :
    ∃ β : Assignment n,
      PromiseDom n β ∧
      (HasPromisePolarSensBlocks φ β false (floorCbrt (n / 2)) ∨
       HasPromisePolarSensBlocks φ β true (floorCbrt (n / 2))) := by
  let out := alg1Run φ hφ
  refine ⟨out.point, out.in_dom, ?_⟩
  cases hpol : out.polarity
  · left
    exact ⟨out.blocks, out.disjoint, fun i => hpol ▸ out.polar_sens i⟩
  · right
    exact ⟨out.blocks, out.disjoint, fun i => hpol ▸ out.polar_sens i⟩

/-- Specialization of Theorem 7.3 to global proper hypercube colorings (`GIP '21` Definition 13). -/
theorem gip21_properColoring_polarized_cuberoot {n : Nat} (hn : 1 ≤ n)
    (φ : Assignment n → Fin n) (hφ : IsProperHypercubeColoring φ) :
    ∃ β : Assignment n,
      PromiseDom n β ∧
      (HasPromisePolarSensBlocks φ β false (floorCbrt (n / 2)) ∨
       HasPromisePolarSensBlocks φ β true (floorCbrt (n / 2))) :=
  properColoring_exists_polarized_bs0_or_bs1_cuberoot φ (properHypercubeColoring_to_promise hn hφ)

end Algorithm1

/-! ## Section 4: Concrete Branch Witnesses (`n = 16`, `n = 54`) & `PromiseFIND1` `Ω(n^{1/3})` LB -/

section WitnessesAndPromiseFind1

/-- Canonical `first-1` proper coloring `φ_first1`: returns the smallest index `i : Fin n` with
`x i = true` (falling back to `0` on `0^n`). -/
def phiFirst1 (n : Nat) (hn : 1 ≤ n) (x : Assignment n) : Fin n :=
  let ones := Finset.univ.filter fun i : Fin n => x i = true
  if h : ones.Nonempty then ones.min' h else ⟨0, hn⟩

/-- `phiFirst1 n hn` is a global proper hypercube coloring and hence a promise-domain proper
coloring. -/
theorem phiFirst1_isProper (n : Nat) (hn : 1 ≤ n) :
    IsProperHypercubeColoring (phiFirst1 n hn) ∧ IsPromiseProperColoring (phiFirst1 n hn) := by
  have hglob : IsProperHypercubeColoring (phiFirst1 n hn) := by
    intro x hpos
    have hne : (Finset.univ.filter fun i : Fin n => x i = true).Nonempty :=
      Finset.card_pos.mp hpos
    dsimp only [phiFirst1]
    simp only [hne, ↓reduceDIte]
    exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  exact ⟨hglob, properHypercubeColoring_to_promise hn hglob⟩

-- Helper: if `x j = true` and `∀ k < j, x k = false`, then `phiFirst1 n hn x = j`.
private theorem phiFirst1_eq_of_first {n : Nat} (hn : 1 ≤ n) {x : Assignment n} {j : Fin n}
    (hj : x j = true) (hbefore : ∀ k : Fin n, k.val < j.val → x k = false) :
    phiFirst1 n hn x = j := by
  have hne : (Finset.univ.filter fun i : Fin n => x i = true).Nonempty :=
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  dsimp only [phiFirst1]
  simp only [hne, ↓reduceDIte]
  apply le_antisymm
  · exact Finset.min'_le (Finset.univ.filter fun i : Fin n => x i = true) j
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
  · by_contra hlt
    have hlt' : (Finset.min' _ hne).val < j.val := Nat.lt_of_not_ge hlt
    have ht : x (Finset.min' _ hne) = true := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    rw [hbefore _ hlt'] at ht; cases ht

/-- **`line21_bs0` Witness (`n = 16`, `t = 2`):**
On `phiFirst1 16`, Algorithm 1 completes both iterations (`B_1 = {0}`, `B_2 = {1}`) and terminates
deterministically at **Line 21** (`branch = .line21_bs0`, `polarity = false`) on `β^3 = 0^{{0, 1}}`
with `bs₀^{X}(φ, β^3) ≥ 2`. -/
theorem alg1_witness_n16_line21_bs0 :
    let φ := phiFirst1 16 (by decide)
    let hφ := (phiFirst1_isProper 16 (by decide)).2
    let out := alg1Run φ hφ
    floorCbrt (16 / 2) = 2 ∧
    out.branch = Alg1Branch.line21_bs0 ∧
    out.polarity = false ∧
    out.point = zeroOn ({(0 : Fin 16), (1 : Fin 16)} : Finset (Fin 16)) := by
  intro φ hφ out
  have ht2 : floorCbrt (16 / 2) = 2 := floorCbrt_cube 2
  have hht : 1 ≤ floorCbrt (16 / 2) := by omega
  refine ⟨ht2, ?_⟩
  -- Every `1`-sensitive block of `zeroOn ∅` contains `0`; hence `promisePolarBsAt = 1` and the unique
  -- minimal `1`-sensitive block is `{0}`.
  have hβ1_val : φ (zeroOn (∅ : Finset (Fin 16))) = 0 :=
    phiFirst1_eq_of_first (by decide) (by simp [zeroOn]) (fun k hk => by omega)
  have hβ1_must0 : ∀ B : Finset (Fin 16),
      IsPromisePolarSensBlock φ (zeroOn ∅) true B → (0 : Fin 16) ∈ B := by
    intro B hB
    by_contra h0
    have hval : φ (flipBlock (zeroOn ∅) B) = 0 :=
      phiFirst1_eq_of_first (by decide) (by rw [flipBlock_of_not_mem h0]; simp [zeroOn])
        (fun k hk => by omega)
    exact hB.2.2.2 (hval.trans hβ1_val.symm)
  have hβ1_sing0 : IsPromisePolarSensBlock φ (zeroOn ∅) true {0} := by
    have hdom : PromiseDom 16 (flipBlock (zeroOn ∅) {0}) := by
      dsimp only [PromiseDom]
      have h1 := hammingWt_flipBlock_ones (zeroOn ∅) ({0} : Finset (Fin 16)) (by simp [zeroOn])
      rw [hammingWt_zeroOn, Finset.card_empty, Finset.card_singleton] at h1
      omega
    refine ⟨Finset.singleton_nonempty 0, by simp [zeroOn], hdom, ?_⟩
    rw [hβ1_val]
    have hval : φ (flipBlock (zeroOn ∅) {0}) = 1 :=
      phiFirst1_eq_of_first (by decide)
        (by rw [flipBlock_of_not_mem (by decide : (1 : Fin 16) ∉ ({0} : Finset (Fin 16)))]; simp [zeroOn])
        (fun k hk => by
          have hk0 : k = 0 := Fin.ext (by omega)
          subst hk0; rw [flipBlock_of_mem (Finset.mem_singleton_self 0)]; simp [zeroOn])
    rw [hval]; decide
  have hβ1_bs : promisePolarBsAt φ (zeroOn ∅) true = 1 := by
    apply le_antisymm
    · by_contra hgt
      have hge2 : 2 ≤ promisePolarBsAt φ (zeroOn ∅) true := by omega
      obtain ⟨fam, hdisj, hmin⟩ := exists_max_min_promisePolarSensBlocks φ (zeroOn ∅) true
      have h0a : (0 : Fin 16) ∈ fam ⟨0, by omega⟩ := hβ1_must0 _ (hmin ⟨0, by omega⟩).1
      have h0b : (0 : Fin 16) ∈ fam ⟨1, by omega⟩ := hβ1_must0 _ (hmin ⟨1, by omega⟩).1
      exact Finset.disjoint_left.mp
        (hdisj ⟨0, by omega⟩ ⟨1, by omega⟩ (fun h => by have := Fin.mk.inj h; omega)) h0a h0b
    · exact le_promisePolarBsAt ⟨fun _ => {0}, fun i j hij => absurd (Fin.ext (by omega)) hij,
        fun _ => hβ1_sing0⟩
  have hβ1_uniq : ∀ D : Finset (Fin 16), IsMinPromisePolarSensBlock φ (zeroOn ∅) true D → D = {0} := by
    intro D hD
    have h0D : (0 : Fin 16) ∈ D := hβ1_must0 D hD.1
    by_contra hne
    have hssub : ({0} : Finset (Fin 16)) ⊂ D :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr h0D, Ne.symm hne⟩
    exact hD.2 {0} hssub hβ1_sing0
  -- Iteration 2 (`zeroOn {0}`): every `1`-sensitive block contains `1`, unique minimal block `{1}`.
  have hβ2_val : φ (zeroOn ({0} : Finset (Fin 16))) = 1 :=
    phiFirst1_eq_of_first (by decide) (by simp [zeroOn]) (fun k hk => by
      have hk0 : k = 0 := Fin.ext (by omega); subst hk0; simp [zeroOn])
  have hβ2_must1 : ∀ B : Finset (Fin 16),
      IsPromisePolarSensBlock φ (zeroOn {0}) true B → (1 : Fin 16) ∈ B := by
    intro B hB
    by_contra h1
    have h0_not : (0 : Fin 16) ∉ B := fun h0 => by
      have ht := hB.2.1 0 h0; simp [zeroOn] at ht
    have hval : φ (flipBlock (zeroOn {0}) B) = 1 :=
      phiFirst1_eq_of_first (by decide)
        (by rw [flipBlock_of_not_mem h1]; simp [zeroOn])
        (fun k hk => by
          have hk0 : k = 0 := Fin.ext (by omega)
          subst hk0; rw [flipBlock_of_not_mem h0_not]; simp [zeroOn])
    exact hB.2.2.2 (hval.trans hβ2_val.symm)
  have hβ2_sing1 : IsPromisePolarSensBlock φ (zeroOn {0}) true {1} := by
    have hdom : PromiseDom 16 (flipBlock (zeroOn {0}) {1}) := by
      dsimp only [PromiseDom]
      have h1 := hammingWt_flipBlock_ones (zeroOn {0}) ({1} : Finset (Fin 16)) (by simp [zeroOn])
      rw [hammingWt_zeroOn, Finset.card_singleton, Finset.card_singleton] at h1
      omega
    refine ⟨Finset.singleton_nonempty 1, by simp [zeroOn], hdom, ?_⟩
    rw [hβ2_val]
    have hval : φ (flipBlock (zeroOn {0}) {1}) = 2 :=
      phiFirst1_eq_of_first (by decide)
        (by rw [flipBlock_of_not_mem (by decide : (2 : Fin 16) ∉ ({1} : Finset (Fin 16)))]; simp [zeroOn])
        (fun k hk => by
          have h01 : k = 0 ∨ k = 1 := by omega
          rcases h01 with rfl | rfl
          · rw [flipBlock_of_not_mem (by decide : (0 : Fin 16) ∉ ({1} : Finset (Fin 16)))]; simp [zeroOn]
          · rw [flipBlock_of_mem (Finset.mem_singleton_self 1)]; simp [zeroOn])
    rw [hval]; decide
  have hβ2_bs : promisePolarBsAt φ (zeroOn {0}) true = 1 := by
    apply le_antisymm
    · by_contra hgt
      have hge2 : 2 ≤ promisePolarBsAt φ (zeroOn {0}) true := by omega
      obtain ⟨fam, hdisj, hmin⟩ := exists_max_min_promisePolarSensBlocks φ (zeroOn {0}) true
      have h1a : (1 : Fin 16) ∈ fam ⟨0, by omega⟩ := hβ2_must1 _ (hmin ⟨0, by omega⟩).1
      have h1b : (1 : Fin 16) ∈ fam ⟨1, by omega⟩ := hβ2_must1 _ (hmin ⟨1, by omega⟩).1
      exact Finset.disjoint_left.mp
        (hdisj ⟨0, by omega⟩ ⟨1, by omega⟩ (fun h => by have := Fin.mk.inj h; omega)) h1a h1b
    · exact le_promisePolarBsAt ⟨fun _ => {1}, fun i j hij => absurd (Fin.ext (by omega)) hij,
        fun _ => hβ2_sing1⟩
  have hβ2_uniq : ∀ D : Finset (Fin 16), IsMinPromisePolarSensBlock φ (zeroOn {0}) true D → D = {1} := by
    intro D hD
    have h1D : (1 : Fin 16) ∈ D := hβ2_must1 D hD.1
    by_contra hne
    have hssub : ({1} : Finset (Fin 16)) ⊂ D :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr h1D, Ne.symm hne⟩
    exact hD.2 {1} hssub hβ2_sing1
  -- Trace `alg1Run` directly through the 2 iterations.
  have hstep2 : ∀ (st1 : Alg1State 16 (floorCbrt (16 / 2)) φ 1), st1.C = {0} →
      (alg1Loop φ hφ hht 1 1 (by omega) st1).branch = Alg1Branch.line21_bs0 ∧
      (alg1Loop φ hφ hht 1 1 (by omega) st1).polarity = false ∧
      (alg1Loop φ hφ hht 1 1 (by omega) st1).point =
        zeroOn ({(0 : Fin 16), (1 : Fin 16)} : Finset (Fin 16)) := by
    intro st1 hC1
    unfold alg1Loop
    have hst : ¬ floorCbrt (16 / 2) ≤ promisePolarBsAt φ (zeroOn st1.C) true := by
      rw [hC1, hβ2_bs, ht2]; decide
    have hbig : ¬ ∃ j : Fin (promisePolarBsAt φ (zeroOn st1.C) true),
        floorCbrt (16 / 2) ≤
          ((exists_max_min_promisePolarSensBlocks φ (zeroOn st1.C) true).choose j).card := by
      rintro ⟨j, hj⟩
      have hmin : IsMinPromisePolarSensBlock φ (zeroOn {0}) true
          ((exists_max_min_promisePolarSensBlocks φ (zeroOn st1.C) true).choose j) := by
        have h := (exists_max_min_promisePolarSensBlocks φ (zeroOn st1.C) true).choose_spec.2 j
        generalize (exists_max_min_promisePolarSensBlocks φ (zeroOn st1.C) true).choose j = D at h ⊢
        rwa [hC1] at h
      have heq := hβ2_uniq _ hmin
      rw [heq, Finset.card_singleton, ht2] at hj
      omega
    simp only [hst, hbig, ↓reduceDIte]
    obtain ⟨hb, hp, hpt⟩ := alg1Loop_zero φ hφ hht 2 (by omega) _
    refine ⟨hb, hp, hpt.trans ?_⟩
    dsimp only
    congr 1
    have hbi : (Finset.univ.biUnion
        (exists_max_min_promisePolarSensBlocks φ (zeroOn st1.C) true).choose) = {1} := by
      have hpos : 0 < promisePolarBsAt φ (zeroOn st1.C) true := by rw [hC1, hβ2_bs]; decide
      ext u
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨j, hj⟩
        have hmin : IsMinPromisePolarSensBlock φ (zeroOn {0}) true
            ((exists_max_min_promisePolarSensBlocks φ (zeroOn st1.C) true).choose j) := by
          have h := (exists_max_min_promisePolarSensBlocks φ (zeroOn st1.C) true).choose_spec.2 j
          generalize (exists_max_min_promisePolarSensBlocks φ (zeroOn st1.C) true).choose j = D at h ⊢
          rwa [hC1] at h
        rw [hβ2_uniq _ hmin, Finset.mem_singleton] at hj
        exact hj
      · rintro rfl
        refine ⟨⟨0, hpos⟩, ?_⟩
        have hmin : IsMinPromisePolarSensBlock φ (zeroOn {0}) true
            ((exists_max_min_promisePolarSensBlocks φ (zeroOn st1.C) true).choose ⟨0, hpos⟩) := by
          have h := (exists_max_min_promisePolarSensBlocks φ (zeroOn st1.C) true).choose_spec.2 ⟨0, hpos⟩
          generalize (exists_max_min_promisePolarSensBlocks φ (zeroOn st1.C) true).choose ⟨0, hpos⟩ = D at h ⊢
          rwa [hC1] at h
        rw [hβ2_uniq _ hmin]
        exact Finset.mem_singleton_self 1
    rw [hbi, hC1]
    ext u; simp
  have hstep1 : ∀ (st0 : Alg1State 16 (floorCbrt (16 / 2)) φ 0), st0.C = ∅ →
      (alg1Loop φ hφ hht 2 0 (by omega) st0).branch = Alg1Branch.line21_bs0 ∧
      (alg1Loop φ hφ hht 2 0 (by omega) st0).polarity = false ∧
      (alg1Loop φ hφ hht 2 0 (by omega) st0).point =
        zeroOn ({(0 : Fin 16), (1 : Fin 16)} : Finset (Fin 16)) := by
    intro st0 hC0
    unfold alg1Loop
    have hst : ¬ floorCbrt (16 / 2) ≤ promisePolarBsAt φ (zeroOn st0.C) true := by
      rw [hC0, hβ1_bs, ht2]; decide
    have hbig : ¬ ∃ j : Fin (promisePolarBsAt φ (zeroOn st0.C) true),
        floorCbrt (16 / 2) ≤
          ((exists_max_min_promisePolarSensBlocks φ (zeroOn st0.C) true).choose j).card := by
      rintro ⟨j, hj⟩
      have hmin : IsMinPromisePolarSensBlock φ (zeroOn ∅) true
          ((exists_max_min_promisePolarSensBlocks φ (zeroOn st0.C) true).choose j) := by
        have h := (exists_max_min_promisePolarSensBlocks φ (zeroOn st0.C) true).choose_spec.2 j
        generalize (exists_max_min_promisePolarSensBlocks φ (zeroOn st0.C) true).choose j = D at h ⊢
        rwa [hC0] at h
      have heq := hβ1_uniq _ hmin
      rw [heq, Finset.card_singleton, ht2] at hj
      omega
    simp only [hst, hbig, ↓reduceDIte]
    refine hstep2 _ ?_
    have hbi : (Finset.univ.biUnion
        (exists_max_min_promisePolarSensBlocks φ (zeroOn st0.C) true).choose) = {0} := by
      have hpos : 0 < promisePolarBsAt φ (zeroOn st0.C) true := by rw [hC0, hβ1_bs]; decide
      ext u
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨j, hj⟩
        have hmin : IsMinPromisePolarSensBlock φ (zeroOn ∅) true
            ((exists_max_min_promisePolarSensBlocks φ (zeroOn st0.C) true).choose j) := by
          have h := (exists_max_min_promisePolarSensBlocks φ (zeroOn st0.C) true).choose_spec.2 j
          generalize (exists_max_min_promisePolarSensBlocks φ (zeroOn st0.C) true).choose j = D at h ⊢
          rwa [hC0] at h
        rw [hβ1_uniq _ hmin, Finset.mem_singleton] at hj
        exact hj
      · rintro rfl
        refine ⟨⟨0, hpos⟩, ?_⟩
        have hmin : IsMinPromisePolarSensBlock φ (zeroOn ∅) true
            ((exists_max_min_promisePolarSensBlocks φ (zeroOn st0.C) true).choose ⟨0, hpos⟩) := by
          have h := (exists_max_min_promisePolarSensBlocks φ (zeroOn st0.C) true).choose_spec.2 ⟨0, hpos⟩
          generalize (exists_max_min_promisePolarSensBlocks φ (zeroOn st0.C) true).choose ⟨0, hpos⟩ = D at h ⊢
          rwa [hC0] at h
        rw [hβ1_uniq _ hmin]
        exact Finset.mem_singleton_self 0
    dsimp only
    rw [hbi, hC0, Finset.empty_union]
  dsimp only [out, alg1Run]
  simp only [hht, ↓reduceDIte]
  simpa only [ht2] using hstep1 _ rfl

/-- Explicit `n = 16` proper coloring `phiLine12` forcing Algorithm 1's **Line 12** (`bs₁ ≥ t`)
exit at iteration 1 (`β^1 = 1^{16}`, disjoint `1`-blocks `{15}` and `{0}`). -/
def phiLine12 (x : Assignment 16) : Fin 16 :=
  if x 15 = true ∧ x 0 = true then 15 else phiFirst1 16 (by decide) x

/-- `phiLine12` is a promise-domain proper coloring of `{0, 1}^{16}`. -/
theorem phiLine12_isProper : IsPromiseProperColoring phiLine12 := by
  intro x hx
  dsimp only [phiLine12]
  split_ifs with h
  · exact h.1
  · exact (phiFirst1_isProper 16 (by decide)).2 x hx

/-- **`line12_bs1` Witness (`n = 16`, `t = 2`):**
On `phiLine12`, `alg1Run` exits deterministically at iteration 1 on **Line 12**
(`branch = .line12_bs1`, `polarity = true`, `point = 1^{16}`). -/
theorem alg1_witness_n16_line12_bs1 :
    let out := alg1Run phiLine12 phiLine12_isProper
    floorCbrt (16 / 2) = 2 ∧
    out.branch = Alg1Branch.line12_bs1 ∧
    out.polarity = true ∧
    out.point = zeroOn (∅ : Finset (Fin 16)) := by
  intro out
  have ht2 : floorCbrt (16 / 2) = 2 := floorCbrt_cube 2
  have hht : 1 ≤ floorCbrt (16 / 2) := by omega
  have hβ1_val : phiLine12 (zeroOn (∅ : Finset (Fin 16))) = 15 := by
    simp [phiLine12, zeroOn]
  have hs_ge2 : 2 ≤ promisePolarBsAt phiLine12 (zeroOn ∅) true := by
    refine le_promisePolarBsAt ⟨fun i => if i.val = 0 then {15} else {0}, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i
      fin_cases i
      · simp only [Fin.isValue, ↓reduceIte]
        have hdom : PromiseDom 16 (flipBlock (zeroOn ∅) {15}) := by
          dsimp only [PromiseDom]
          have h1 := hammingWt_flipBlock_ones (zeroOn ∅) ({15} : Finset (Fin 16)) (by simp [zeroOn])
          rw [hammingWt_zeroOn, Finset.card_empty, Finset.card_singleton] at h1
          omega
        refine ⟨Finset.singleton_nonempty 15, by simp [zeroOn], hdom, ?_⟩
        rw [hβ1_val]
        have hfalse15 : flipBlock (zeroOn ∅) ({15} : Finset (Fin 16)) 15 = false := by
          rw [flipBlock_of_mem (Finset.mem_singleton_self 15)]; simp [zeroOn]
        intro heq
        have htrue := phiLine12_isProper _ hdom
        rw [heq, hfalse15] at htrue; cases htrue
      · simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
        have hdom : PromiseDom 16 (flipBlock (zeroOn ∅) {0}) := by
          dsimp only [PromiseDom]
          have h1 := hammingWt_flipBlock_ones (zeroOn ∅) ({0} : Finset (Fin 16)) (by simp [zeroOn])
          rw [hammingWt_zeroOn, Finset.card_empty, Finset.card_singleton] at h1
          omega
        refine ⟨Finset.singleton_nonempty 0, by simp [zeroOn], hdom, ?_⟩
        rw [hβ1_val]
        have hfalse0 : flipBlock (zeroOn ∅) ({0} : Finset (Fin 16)) 0 = false := by
          rw [flipBlock_of_mem (Finset.mem_singleton_self 0)]; simp [zeroOn]
        have hval : phiLine12 (flipBlock (zeroOn ∅) {0}) = 1 := by
          dsimp only [phiLine12]
          simp only [hfalse0, Bool.false_eq_true, and_false, ↓reduceIte]
          exact phiFirst1_eq_of_first (by decide)
            (by rw [flipBlock_of_not_mem (by decide : (1 : Fin 16) ∉ ({0} : Finset (Fin 16)))]; simp [zeroOn])
            (fun k hk => by
              have hk0 : k = 0 := Fin.ext (by omega); subst hk0; exact hfalse0)
        rw [hval]; decide
  refine ⟨ht2, ?_⟩
  have hstep : ∀ (st0 : Alg1State 16 (floorCbrt (16 / 2)) phiLine12 0), st0.C = ∅ →
      (alg1Loop phiLine12 phiLine12_isProper hht 2 0 (by omega) st0).branch = Alg1Branch.line12_bs1 ∧
      (alg1Loop phiLine12 phiLine12_isProper hht 2 0 (by omega) st0).polarity = true ∧
      (alg1Loop phiLine12 phiLine12_isProper hht 2 0 (by omega) st0).point = zeroOn ∅ := by
    intro st0 hC0
    unfold alg1Loop
    have hst : floorCbrt (16 / 2) ≤ promisePolarBsAt phiLine12 (zeroOn st0.C) true := by
      rw [hC0, ht2]; exact hs_ge2
    simp only [hst, ↓reduceDIte]
    exact ⟨trivial, trivial, congrArg zeroOn hC0⟩
  dsimp only [out, alg1Run]
  simp only [hht, ↓reduceDIte]
  simpa only [ht2] using hstep _ rfl

/-- Explicit `n = 54` (`t = 3`) proper coloring `phiLine16` forcing Algorithm 1's **Line 16**
(`s₀ ≥ t`) exit at iteration 1: at `β^1 = 1^{54}`, the exact minimal `1`-sensitive blocks are
`{53}` (size 1) and `{0, 1, 2}` (size `3 = t`), so `s = 2 < 3` and Algorithm 1 exits at Line 16
returning `β' = flipBlock 1^{54} {0, 1, 2}` (weight `51 ≥ 27`) with `3` `0`-sensitive singletons. -/
def phiLine16 (x : Assignment 54) : Fin 54 :=
  if x 53 = true ∧ (x 0 = true ∨ x 1 = true ∨ x 2 = true) then 53
  else phiFirst1 54 (by decide) x

/-- `phiLine16` is a promise-domain proper coloring of `{0, 1}^{54}`. -/
theorem phiLine16_isProper : IsPromiseProperColoring phiLine16 := by
  intro x hx
  dsimp only [phiLine16]
  split_ifs with h
  · exact h.1
  · exact (phiFirst1_isProper 54 (by decide)).2 x hx

/-- **`line16_s0` Witness (`n = 54`, `t = 3`):**
On `phiLine16`, `alg1Run` exits deterministically at iteration 1 on **Line 16**
(`branch = .line16_s0`, `polarity = false`, `point = flipBlock 1^{54} {0, 1, 2}` with Hamming
weight `51 ≥ 27` and `3` `0`-sensitive singleton blocks). -/
theorem alg1_witness_n54_line16_s0 :
    let out := alg1Run phiLine16 phiLine16_isProper
    floorCbrt (54 / 2) = 3 ∧
    out.branch = Alg1Branch.line16_s0 ∧
    out.polarity = false ∧
    out.point = flipBlock (zeroOn (∅ : Finset (Fin 54)))
      ({(0 : Fin 54), (1 : Fin 54), (2 : Fin 54)} : Finset (Fin 54)) := by
  intro out
  have ht3 : floorCbrt (54 / 2) = 3 := floorCbrt_cube 3
  have hht : 1 ≤ floorCbrt (54 / 2) := by omega
  let B3 : Finset (Fin 54) := {(0 : Fin 54), (1 : Fin 54), (2 : Fin 54)}
  have hB3_card : B3.card = 3 := by decide
  have hβ1_val : phiLine16 (zeroOn (∅ : Finset (Fin 54))) = 53 := by
    simp [phiLine16, zeroOn]
  -- Every promise-domain `1`-sensitive block of `1^{54}` either contains `53` or contains `{0, 1, 2}`.
  have hchar : ∀ B : Finset (Fin 54),
      IsPromisePolarSensBlock phiLine16 (zeroOn ∅) true B →
      (53 : Fin 54) ∈ B ∨ B3 ⊆ B := by
    intro B hB
    by_contra hneither
    push Not at hneither
    obtain ⟨h53_not, hB3_not⟩ := hneither
    rw [Finset.not_subset] at hB3_not
    obtain ⟨u, huB3, hu_notB⟩ := hB3_not
    have h53_t : flipBlock (zeroOn ∅) B 53 = true := by
      rw [flipBlock_of_not_mem h53_not]; simp [zeroOn]
    have hu_t : flipBlock (zeroOn ∅) B u = true := by
      rw [flipBlock_of_not_mem hu_notB]; simp [zeroOn]
    have hdisj_or : flipBlock (zeroOn ∅) B 0 = true ∨ flipBlock (zeroOn ∅) B 1 = true ∨
        flipBlock (zeroOn ∅) B 2 = true := by
      simp only [B3, Finset.mem_insert, Finset.mem_singleton] at huB3
      rcases huB3 with rfl | rfl | rfl
      · exact Or.inl hu_t
      · exact Or.inr (Or.inl hu_t)
      · exact Or.inr (Or.inr hu_t)
    have hval : phiLine16 (flipBlock (zeroOn ∅) B) = 53 := by
      dsimp only [phiLine16]; simp [h53_t, hdisj_or]
    exact hB.2.2.2 (hval.trans hβ1_val.symm)
  -- `{53}` and `B3 = {0, 1, 2}` are both promise-domain `1`-sensitive blocks of `1^{54}`.
  have h53_sens : IsPromisePolarSensBlock phiLine16 (zeroOn ∅) true {53} := by
    have hdom : PromiseDom 54 (flipBlock (zeroOn ∅) {53}) := by
      dsimp only [PromiseDom]
      have h1 := hammingWt_flipBlock_ones (zeroOn ∅) ({53} : Finset (Fin 54)) (by simp [zeroOn])
      rw [hammingWt_zeroOn, Finset.card_empty, Finset.card_singleton] at h1
      omega
    refine ⟨Finset.singleton_nonempty 53, by simp [zeroOn], hdom, ?_⟩
    rw [hβ1_val]
    intro heq
    have htrue := phiLine16_isProper _ hdom
    rw [heq, flipBlock_of_mem (Finset.mem_singleton_self 53)] at htrue
    simp [zeroOn] at htrue
  have hB3_sens : IsPromisePolarSensBlock phiLine16 (zeroOn ∅) true B3 := by
    have hdom : PromiseDom 54 (flipBlock (zeroOn ∅) B3) := by
      dsimp only [PromiseDom]
      have h1 := hammingWt_flipBlock_ones (zeroOn ∅) B3 (by simp [zeroOn])
      rw [hammingWt_zeroOn, Finset.card_empty, hB3_card] at h1
      omega
    refine ⟨⟨0, by decide⟩, by simp [zeroOn], hdom, ?_⟩
    rw [hβ1_val]
    have h0f : flipBlock (zeroOn ∅) B3 0 = false := by
      rw [flipBlock_of_mem (by decide : (0 : Fin 54) ∈ B3)]; simp [zeroOn]
    have h1f : flipBlock (zeroOn ∅) B3 1 = false := by
      rw [flipBlock_of_mem (by decide : (1 : Fin 54) ∈ B3)]; simp [zeroOn]
    have h2f : flipBlock (zeroOn ∅) B3 2 = false := by
      rw [flipBlock_of_mem (by decide : (2 : Fin 54) ∈ B3)]; simp [zeroOn]
    have h3t : flipBlock (zeroOn ∅) B3 3 = true := by
      rw [flipBlock_of_not_mem (by decide : (3 : Fin 54) ∉ B3)]; simp [zeroOn]
    have hval : phiLine16 (flipBlock (zeroOn ∅) B3) = 3 := by
      dsimp only [phiLine16]
      simp only [h0f, h1f, h2f, Bool.false_eq_true, or_self, and_false, ↓reduceIte]
      exact phiFirst1_eq_of_first (by decide) h3t (fun k hk => by
        have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases hk3 with rfl | rfl | rfl <;> assumption)
    rw [hval]; decide
  -- Exact value `promisePolarBsAt phiLine16 (zeroOn ∅) true = 2 < 3`.
  have hbs_eq2 : promisePolarBsAt phiLine16 (zeroOn ∅) true = 2 := by
    apply le_antisymm
    · by_contra hgt
      have hge3 : 3 ≤ promisePolarBsAt phiLine16 (zeroOn ∅) true := by omega
      obtain ⟨fam, hdisj, hmin⟩ := exists_max_min_promisePolarSensBlocks phiLine16 (zeroOn ∅) true
      have h0 := hchar _ (hmin ⟨0, by omega⟩).1
      have h1 := hchar _ (hmin ⟨1, by omega⟩).1
      have h2 := hchar _ (hmin ⟨2, by omega⟩).1
      have hne01 : (⟨0, by omega⟩ : Fin (promisePolarBsAt phiLine16 (zeroOn ∅) true)) ≠ ⟨1, by omega⟩ :=
        fun h => by have := Fin.mk.inj h; omega
      have hne02 : (⟨0, by omega⟩ : Fin (promisePolarBsAt phiLine16 (zeroOn ∅) true)) ≠ ⟨2, by omega⟩ :=
        fun h => by have := Fin.mk.inj h; omega
      have hne12 : (⟨1, by omega⟩ : Fin (promisePolarBsAt phiLine16 (zeroOn ∅) true)) ≠ ⟨2, by omega⟩ :=
        fun h => by have := Fin.mk.inj h; omega
      -- Pigeonhole: among 3 blocks each containing `53` or `0`, two must share either `53` or `0`.
      rcases h0 with h0_53 | h0_B3 <;> rcases h1 with h1_53 | h1_B3 <;> rcases h2 with h2_53 | h2_B3
      · exact Finset.disjoint_left.mp (hdisj _ _ hne01) h0_53 h1_53
      · exact Finset.disjoint_left.mp (hdisj _ _ hne01) h0_53 h1_53
      · exact Finset.disjoint_left.mp (hdisj _ _ hne02) h0_53 h2_53
      · exact Finset.disjoint_left.mp (hdisj _ _ hne12)
          (h1_B3 (by decide : (0 : Fin 54) ∈ B3)) (h2_B3 (by decide : (0 : Fin 54) ∈ B3))
      · exact Finset.disjoint_left.mp (hdisj _ _ hne12) h1_53 h2_53
      · exact Finset.disjoint_left.mp (hdisj _ _ hne02)
          (h0_B3 (by decide : (0 : Fin 54) ∈ B3)) (h2_B3 (by decide : (0 : Fin 54) ∈ B3))
      · exact Finset.disjoint_left.mp (hdisj _ _ hne01)
          (h0_B3 (by decide : (0 : Fin 54) ∈ B3)) (h1_B3 (by decide : (0 : Fin 54) ∈ B3))
      · exact Finset.disjoint_left.mp (hdisj _ _ hne01)
          (h0_B3 (by decide : (0 : Fin 54) ∈ B3)) (h1_B3 (by decide : (0 : Fin 54) ∈ B3))
    · refine le_promisePolarBsAt ⟨fun i => if i.val = 0 then {53} else B3, ?_, ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [B3]
      · intro i
        fin_cases i
        · simpa using h53_sens
        · simpa using hB3_sens
  -- Every minimal `1`-sensitive block of `1^{54}` equals `{53}` or `B3`.
  have hmin_eq : ∀ D : Finset (Fin 54),
      IsMinPromisePolarSensBlock phiLine16 (zeroOn ∅) true D → D = {53} ∨ D = B3 := by
    intro D hD
    rcases hchar D hD.1 with h53 | hsub
    · left
      by_contra hne
      have hssub : ({53} : Finset (Fin 54)) ⊂ D :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr h53, Ne.symm hne⟩
      exact hD.2 {53} hssub h53_sens
    · right
      by_contra hne
      have hssub : B3 ⊂ D := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hne⟩
      exact hD.2 B3 hssub hB3_sens
  refine ⟨ht3, ?_⟩
  have hstep : ∀ (st0 : Alg1State 54 (floorCbrt (54 / 2)) phiLine16 0), st0.C = ∅ →
      (alg1Loop phiLine16 phiLine16_isProper hht 3 0 (by omega) st0).branch = Alg1Branch.line16_s0 ∧
      (alg1Loop phiLine16 phiLine16_isProper hht 3 0 (by omega) st0).polarity = false ∧
      (alg1Loop phiLine16 phiLine16_isProper hht 3 0 (by omega) st0).point =
        flipBlock (zeroOn ∅) B3 := by
    intro st0 hC0
    unfold alg1Loop
    have hst : ¬ floorCbrt (54 / 2) ≤ promisePolarBsAt phiLine16 (zeroOn st0.C) true := by
      rw [hC0, hbs_eq2, ht3]; decide
    have hbig : ∃ j : Fin (promisePolarBsAt phiLine16 (zeroOn st0.C) true),
        floorCbrt (54 / 2) ≤
          ((exists_max_min_promisePolarSensBlocks phiLine16 (zeroOn st0.C) true).choose j).card := by
      have hspec := (exists_max_min_promisePolarSensBlocks phiLine16 (zeroOn st0.C) true).choose_spec
      have h2 : promisePolarBsAt phiLine16 (zeroOn st0.C) true = 2 := by rw [hC0, hbs_eq2]
      let j0 : Fin (promisePolarBsAt phiLine16 (zeroOn st0.C) true) := ⟨0, by omega⟩
      let j1 : Fin (promisePolarBsAt phiLine16 (zeroOn st0.C) true) := ⟨1, by omega⟩
      have hm0 : IsMinPromisePolarSensBlock phiLine16 (zeroOn ∅) true
          ((exists_max_min_promisePolarSensBlocks phiLine16 (zeroOn st0.C) true).choose j0) := by
        have h := hspec.2 j0
        generalize (exists_max_min_promisePolarSensBlocks phiLine16 (zeroOn st0.C) true).choose j0 = D at h ⊢
        rwa [hC0] at h
      have hm1 : IsMinPromisePolarSensBlock phiLine16 (zeroOn ∅) true
          ((exists_max_min_promisePolarSensBlocks phiLine16 (zeroOn st0.C) true).choose j1) := by
        have h := hspec.2 j1
        generalize (exists_max_min_promisePolarSensBlocks phiLine16 (zeroOn st0.C) true).choose j1 = D at h ⊢
        rwa [hC0] at h
      rcases hmin_eq _ hm0 with heq0 | heq0
      · rcases hmin_eq _ hm1 with heq1 | heq1
        · exfalso
          have hdj := hspec.1 j0 j1 (by intro h; have := Fin.mk.inj h; omega)
          rw [heq0, heq1] at hdj
          exact Finset.disjoint_left.mp hdj (Finset.mem_singleton_self 53)
            (Finset.mem_singleton_self 53)
        · exact ⟨j1, by rw [heq1, hB3_card, ht3]⟩
      · exact ⟨j0, by rw [heq0, hB3_card, ht3]⟩
    simp only [hst, hbig, ↓reduceDIte]
    refine ⟨trivial, trivial, ?_⟩
    have hj_card := hbig.choose_spec
    have hmin_j : IsMinPromisePolarSensBlock phiLine16 (zeroOn ∅) true
        ((exists_max_min_promisePolarSensBlocks phiLine16 (zeroOn st0.C) true).choose hbig.choose) := by
      have h := (exists_max_min_promisePolarSensBlocks phiLine16 (zeroOn st0.C) true).choose_spec.2
        hbig.choose
      generalize (exists_max_min_promisePolarSensBlocks phiLine16 (zeroOn st0.C) true).choose hbig.choose = D at h ⊢
      rwa [hC0] at h
    rcases hmin_eq _ hmin_j with heq53 | heqB3
    · rw [heq53, Finset.card_singleton, ht3] at hj_card; omega
    · rw [heqB3, hC0]
  dsimp only [out, alg1Run]
  simp only [hht, ↓reduceDIte]
  simpa only [ht3] using hstep _ rfl

/-- **CDM '23 Theorem 7.3 Corollary (`promiseFind1_pseudodet_cuberoot_lb`):**
Self-contained combinatorial `Ω(n^{1/3})` lower bound on the pseudodeterministic query complexity
of `PromiseFIND1` (`find1Rel n hn`), proved without expanders, Nullstellensatz, or Huang's
sensitivity theorem: for every `n ≥ 1`, any `d`-query `1/3`-error pseudodeterministic decision tree
solving `find1Rel n hn` satisfies `⌊(n / 2)^{1/3}⌋ ≤ 3 * d` and hence `n < 2 * (3 * d + 1) ^ 3`. -/
theorem promiseFind1_pseudodet_cuberoot_lb {n d : Nat} (hn : 1 ≤ n)
    (h : HasPseudodetSearchDT (find1Rel n hn) (1 / 3) d) :
    floorCbrt (n / 2) ≤ 3 * d ∧ n < 2 * (3 * d + 1) ^ 3 := by
  obtain ⟨φ, hφ_sol, T, hT_dep, hT_err⟩ := h
  have hφ_prop : IsPromiseProperColoring φ := fun x hx => hφ_sol x hx
  let out := alg1Run φ hφ_prop
  have hle : floorCbrt (n / 2) ≤ 3 * d :=
    bs_le_three_mul_randDT_on_dom (Dom := PromiseDom n) out.in_dom out.blocks out.disjoint
      (fun i => (out.polar_sens i).2.2.1) (fun i => (out.polar_sens i).2.2.2) T hT_dep hT_err
  have hhi := (floorCbrt_half_spec n).2
  have hpow : (floorCbrt (n / 2) + 1) ^ 3 ≤ (3 * d + 1) ^ 3 :=
    Nat.pow_le_pow_left (by omega) 3
  exact ⟨hle, by omega⟩

end WitnessesAndPromiseFind1

end PNP.CDM23PolarizedHypercubeColoringTheorem
