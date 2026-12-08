/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
import PNP.Hellman80FiatNaor00InversionTradeoffCore

/-!
# Yao (1990) & De–Trevisan–Tulsiani (2010) Compression Lower Bounds for Function Inversion

This module formalizes the information-theoretic and adaptive-query lower bounds for non-uniform
permutation and function inversion from:
- A. C.-C. Yao, *Coherent Functions and Program Checkers*, Proc. 22nd ACM STOC (1990), pp. 84–94,
  `doi:10.1145/100216.100226`, and
- A. De, L. Trevisan, & M. Tulsiani, *Time Space Tradeoffs for Attacks against One-Way Functions
  and PRGs*, CRYPTO 2010, LNCS 6223, pp. 649–665, `doi:10.1007/978-3-642-14623-7_35`.

## Main Results

1. **Deterministic & Randomized Compression Lemmas (`Yao '90`, `DTT '10` Lemma 1):**
   - `dtt10_deterministic_compression_card_lb`: No injective encoding can compress a set `G` below
     `|G|` codewords.
   - `dtt10_randomized_compression_card_lb` & `dtt10_randomized_compression_bitlen_lb`: Any
     randomized encoder–decoder pair `(Enc, Dec)` succeeding with probability `≥ δ` over
     `(x, r) ← U(α) × U(R)` requires `|β| ≥ δ * |α|`, i.e.,
     `log₂ |β| ≥ log₂ |α| - log₂(1 / δ)`.
2. **Exact Yao (1990) Adaptive Non-Uniform Permutation Inversion Lower Bound (`ST = Ω̃(ε N)`):**
   - `InverterTree N T`: Explicit inductive model of adaptive `T`-query oracle inversion algorithms.
   - `card_extPerms`: Every partial injection of size `s` on `Fin N` extends to exactly `(N - s)!`
     permutations in `Equiv.Perm (Fin N)`.
   - `yao90_perm_k_phase_sequential_hit_bound`: Exact adaptive `k`-phase hitting probability bound
     `≤ ∏_{j < k} ((T + 1) / (N - j * (T + 1)))` over uniformly random permutations.
   - `yao90_fixed_advice_perm_inversion_bound`: For ANY fixed deterministic `T`-query algorithm `A`,
     any threshold `m ≤ N`, and any `k` with `2 * k * (T + 1) ≤ m`, the number of permutations on
     which `A` inverts at least `m` targets satisfies `|GoodPerms| * k! ≤ N!` (exact `≤ 1 / k!`).
   - `yao90_nonuniform_perm_inversion_lb`: For any `S`-bit-advice, `T`-query non-uniform inverter
     achieving `|I(π)| ≥ m` on a `δ`-fraction of all permutations, `δ * k! ≤ 2 ^ S` for every `k`
     with `2 * k * (T + 1) ≤ m`.
   - `yao90_exact_compression_constants`: Exact compression constant extraction for both real bit
     budgets (`S ≥ log₂(k!)`) and natural advice lengths (`2 ^ S ≥ k!`):
     - `k = 2 ⇒ S * T_eff ≥ ε * N / 4`,
     - `k ≥ 4 ⇒ S * T_eff ≥ ε * N / 2`,
     plus the `k = 3` sharpness witness (`3! = 6 < 2^3` in `ℝ` vs. `2^2 < 6 ≤ 2^3` in `ℕ`).
3. **De–Trevisan–Tulsiani (2010) Random-Function Inversion & PRG Lower Bounds:**
   - `dtt10_func_k_phase_sequential_hit_bound`: Exact `((T + 1) / N)^k` sequential hitting bound
     over all `N ^ N` functions `f : Fin N → Fin N`.
   - `dtt10_random_function_image_inversion_lb`: For any fixed `T`-query algorithm and `k * (T + 1) ≤ m`,
     `#{f : Fin N → Fin N | m ≤ |I_img(A, f)|} * k! ≤ N ^ N` (and `δ * k! ≤ 2 ^ S` with `S`-bit
     non-uniform advice).
   - `dtt10_input_to_image_cauchy_schwarz_bridge`: Unconditional Cauchy–Schwarz bridge
     `|I_inp|² ≤ |I_img| * collisionSum f` linking input-inversion rate to image-inversion rate.
   - `dtt10_prg_nonuniform_hitting_lb`: Non-uniform `T`-query hitting bound against a random
     stretching generator `G : Fin N → Fin M` (`N < M`).
-/

set_option autoImplicit false

namespace PNP.Yao90DTT10CompressionInversionLB

open scoped BigOperators
open PNP.Hellman80FiatNaor00InversionTradeoffCore

/-! ## Section 1: Deterministic & Randomized Compression Lemmas (`Yao '90`, `DTT '10`) -/

section CompressionLemmas

/-- **Deterministic Compression Lemma:** If `Enc : α → β` and `Dec : β → Option α` recover every
element of `G : Finset α` (`∀ x ∈ G, Dec (Enc x) = some x`), then `G.card ≤ Fintype.card β`. -/
theorem dtt10_deterministic_compression_card_lb {α β : Type*} [Fintype β] [DecidableEq β]
    (Enc : α → β) (Dec : β → Option α) (G : Finset α)
    (hrec : ∀ x ∈ G, Dec (Enc x) = some x) :
    G.card ≤ Fintype.card β := by
  have hinj : Set.InjOn Enc (↑G : Set α) := by
    intro x hx y hy heq
    have hx' := hrec x hx
    have hy' := hrec y hy
    rw [heq] at hx'
    exact Option.some.inj (hx'.symm.trans hy')
  calc G.card = (G.image Enc).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset β).card := Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card β := Finset.card_univ

/-- **Randomized Compression Counting Lemma (`DTT '10` Lemma 1):**
For finite types `α, R, β` and randomized encoder/decoder `(Enc, Dec)`, the total number of
correctly decoded `(x, r)` pairs is at most `Fintype.card R * Fintype.card β`. -/
theorem dtt10_randomized_compression_card_lb {α R β : Type*}
    [Fintype α] [Fintype R] [Fintype β] [DecidableEq α] [DecidableEq R] [DecidableEq β]
    (Enc : α → R → β) (Dec : β → R → Option α) :
    (Finset.univ.filter (fun p : α × R => Dec (Enc p.1 p.2) p.2 = some p.1)).card ≤
      Fintype.card R * Fintype.card β := by
  let Good := Finset.univ.filter (fun p : α × R => Dec (Enc p.1 p.2) p.2 = some p.1)
  have hpart : Good.card = ∑ r : R,
      (Finset.univ.filter (fun x : α => Dec (Enc x r) r = some x)).card := by
    have h := Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := Good)
      (t := (Finset.univ : Finset R)) (fun _ _ => Finset.mem_univ _)
    rw [h]
    refine Finset.sum_congr rfl fun r _ => ?_
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpG, hpr⟩
      have hdec := (Finset.mem_filter.mp hpG).2
      rw [hpr] at hdec
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdec⟩
    · intro p₁ hp₁ p₂ hp₂ h1
      have hr₁ := (Finset.mem_filter.mp hp₁).2
      have hr₂ := (Finset.mem_filter.mp hp₂).2
      exact Prod.ext h1 (hr₁.trans hr₂.symm)
    · intro x hx
      have hdec := (Finset.mem_filter.mp hx).2
      exact ⟨(x, r), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdec⟩, rfl⟩,
        rfl⟩
  rw [hpart]
  calc ∑ r : R, (Finset.univ.filter (fun x : α => Dec (Enc x r) r = some x)).card
      ≤ ∑ _r : R, Fintype.card β := by
        refine Finset.sum_le_sum fun r _ => ?_
        exact dtt10_deterministic_compression_card_lb (fun x => Enc x r) (fun b => Dec b r)
          _ (fun x hx => (Finset.mem_filter.mp hx).2)
    _ = Fintype.card R * Fintype.card β := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- **Randomized Compression Bit-Length Lower Bound (`DTT '10` Fact 2.1):**
If `(Enc, Dec)` recovers `(x, r)` with probability at least `δ > 0` over uniform `α × R`, then
`δ * |α| ≤ |β|`, and taking base-2 logarithms gives `log₂ |α| - log₂(1 / δ) ≤ log₂ |β|`. -/
theorem dtt10_randomized_compression_bitlen_lb {α R β : Type*}
    [Fintype α] [Fintype R] [Fintype β] [DecidableEq α] [DecidableEq R] [DecidableEq β]
    (hα : 0 < Fintype.card α) (hR : 0 < Fintype.card R)
    (Enc : α → R → β) (Dec : β → R → Option α) {δ : ℝ} (hδ : 0 < δ)
    (hprob : δ * ((Fintype.card α : ℝ) * (Fintype.card R : ℝ)) ≤
      ((Finset.univ.filter (fun p : α × R => Dec (Enc p.1 p.2) p.2 = some p.1)).card : ℝ)) :
    δ * (Fintype.card α : ℝ) ≤ (Fintype.card β : ℝ) ∧
    Real.logb 2 (Fintype.card α : ℝ) - Real.logb 2 (1 / δ) ≤
      Real.logb 2 (Fintype.card β : ℝ) := by
  have hRpos : (0 : ℝ) < (Fintype.card R : ℝ) := Nat.cast_pos.mpr hR
  have hαpos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr hα
  have hcard_r :
      ((Finset.univ.filter (fun p : α × R => Dec (Enc p.1 p.2) p.2 = some p.1)).card : ℝ) ≤
        (Fintype.card R : ℝ) * (Fintype.card β : ℝ) := by
    exact_mod_cast dtt10_randomized_compression_card_lb Enc Dec
  have hle : δ * (Fintype.card α : ℝ) ≤ (Fintype.card β : ℝ) := by
    have hmul : (δ * (Fintype.card α : ℝ)) * (Fintype.card R : ℝ) ≤
        (Fintype.card β : ℝ) * (Fintype.card R : ℝ) := by linarith
    exact le_of_mul_le_mul_right hmul hRpos
  have hβpos : (0 : ℝ) < (Fintype.card β : ℝ) := lt_of_lt_of_le (mul_pos hδ hαpos) hle
  refine ⟨hle, ?_⟩
  have hlog : Real.logb 2 (δ * (Fintype.card α : ℝ)) ≤ Real.logb 2 (Fintype.card β : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (mul_pos hδ hαpos) hle
  have hsplit : Real.logb 2 (δ * (Fintype.card α : ℝ)) =
      Real.logb 2 (Fintype.card α : ℝ) - Real.logb 2 (1 / δ) := by
    rw [Real.logb_mul (ne_of_gt hδ) (ne_of_gt hαpos), Real.logb_div (by norm_num) (ne_of_gt hδ),
      Real.logb_one]
    ring
  linarith

end CompressionLemmas

/-! ## Section 2: Adaptive Query Trees & Exact Yao (1990) Permutation Inversion Lower Bound -/

section Yao90PermutationLB

/-- Inductive decision tree modeling an adaptive `T`-query oracle inverter over `Fin N`:
at each internal node it queries `x : Fin N` and branches on the oracle answer `v : Fin N`;
at each leaf it outputs a candidate preimage `x_out : Fin N`. -/
inductive InverterTree (N : ℕ) : ℕ → Type where
  -- Leaf node returning candidate preimage `x_out`.
  | output (x_out : Fin N) : InverterTree N 0
  -- Internal node querying `x` and continuing with `next (f x)`.
  | query {q : ℕ} (x : Fin N) (next : Fin N → InverterTree N q) : InverterTree N (q + 1)

/-- Candidate preimage returned by `t : InverterTree N T` when run with oracle `f : Fin N → Fin N`. -/
def InverterTree.eval {N : ℕ} (f : Fin N → Fin N) : {T : ℕ} → InverterTree N T → Fin N
  | 0, .output x => x
  | _ + 1, .query x next => (next (f x)).eval f

/-- Finite set of oracle outputs `{f(x_1), ..., f(x_T), f(x_out)}` revealed by running
`t : InverterTree N T` with oracle `f` and checking its output `x_out`. -/
def InverterTree.revealed {N : ℕ} (f : Fin N → Fin N) :
    {T : ℕ} → InverterTree N T → Finset (Fin N)
  | 0, .output x => {f x}
  | _ + 1, .query x next => insert (f x) ((next (f x)).revealed f)

/-- Cardinality bound: `|(t.revealed f)| ≤ T + 1`. -/
theorem InverterTree.card_revealed_le {N : ℕ} (f : Fin N → Fin N) :
    ∀ {T : ℕ} (t : InverterTree N T), (t.revealed f).card ≤ T + 1
  | 0, .output _ => by simp [InverterTree.revealed]
  | T + 1, .query x next => by
    simp only [InverterTree.revealed]
    calc (insert (f x) ((next (f x)).revealed f)).card
        ≤ ((next (f x)).revealed f).card + 1 := Finset.card_insert_le _ _
      _ ≤ (T + 1) + 1 := Nat.add_le_add_right (InverterTree.card_revealed_le f (next (f x))) 1

/-- If `t` successfully inverts `y` (`f (t.eval f) = y`), then `y ∈ t.revealed f`. -/
theorem InverterTree.mem_revealed_of_eval_eq {N : ℕ} (f : Fin N → Fin N) {y : Fin N} :
    ∀ {T : ℕ} (t : InverterTree N T), f (t.eval f) = y → y ∈ t.revealed f
  | 0, .output x, h => by
    simp only [InverterTree.eval, InverterTree.revealed, Finset.mem_singleton] at h ⊢
    exact h.symm
  | _ + 1, .query x next, h => by
    simp only [InverterTree.eval, InverterTree.revealed, Finset.mem_insert] at h ⊢
    right
    exact InverterTree.mem_revealed_of_eval_eq f (next (f x)) h

/-- Partial injection on `Fin N`, recording oracle pairs `(x, y)` already revealed for a permutation. -/
structure PartialInj (N : ℕ) where
  -- Partial assignment `x ↦ some y` or `none`.
  fn : Fin N → Option (Fin N)
  -- Injectivity on assigned inputs.
  inj : ∀ x₁ x₂ y, fn x₁ = some y → fn x₂ = some y → x₁ = x₂

/-- Empty partial injection on `Fin N`. -/
def PartialInj.empty (N : ℕ) : PartialInj N where
  fn := fun _ => none
  inj := fun _ _ _ h => by simp at h

/-- Domain of a partial injection `ρ`. -/
def PartialInj.dom {N : ℕ} (ρ : PartialInj N) : Finset (Fin N) :=
  Finset.univ.filter (fun x => (ρ.fn x).isSome)

/-- Image of a partial injection `ρ`. -/
def PartialInj.im {N : ℕ} (ρ : PartialInj N) : Finset (Fin N) :=
  Finset.univ.filter (fun y => ∃ x, ρ.fn x = some y)

/-- Number of remaining unassigned inputs `N - |dom(ρ)|`. -/
def PartialInj.rem {N : ℕ} (ρ : PartialInj N) : ℕ :=
  N - ρ.dom.card

/-- Permutations `π : Equiv.Perm (Fin N)` extending the partial injection `ρ`. -/
def PartialInj.extPerms {N : ℕ} (ρ : PartialInj N) : Finset (Equiv.Perm (Fin N)) :=
  Finset.univ.filter (fun π : Equiv.Perm (Fin N) => ∀ x y, ρ.fn x = some y → π x = y)

/-- `im(ρ)` has the same cardinality as `dom(ρ)`. -/
theorem PartialInj.card_im_eq_card_dom {N : ℕ} (ρ : PartialInj N) :
    ρ.im.card = ρ.dom.card := by
  refine Finset.card_bij (fun y hy => Classical.choose (Finset.mem_filter.mp hy).2) ?_ ?_ ?_
  · intro y hy
    have hx := Classical.choose_spec (Finset.mem_filter.mp hy).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hx]⟩
  · intro y₁ hy₁ y₂ hy₂ heq
    have hx₁ := Classical.choose_spec (Finset.mem_filter.mp hy₁).2
    have hx₂ := Classical.choose_spec (Finset.mem_filter.mp hy₂).2
    rw [heq] at hx₁
    exact Option.some.inj (hx₁.symm.trans hx₂)
  · intro x hx
    have his : (ρ.fn x).isSome := (Finset.mem_filter.mp hx).2
    rcases Option.isSome_iff_exists.mp his with ⟨y, hy⟩
    have hy_im : y ∈ ρ.im := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hy⟩⟩
    refine ⟨y, hy_im, ?_⟩
    exact ρ.inj _ x y (Classical.choose_spec (Finset.mem_filter.mp hy_im).2) hy

/-- Extend a partial injection `ρ` at an unassigned input `x₀` with an unused value `v ∉ ρ.im`. -/
def PartialInj.extend {N : ℕ} (ρ : PartialInj N) (x₀ v : Fin N)
    (_hx₀ : ρ.fn x₀ = none) (hv : v ∉ ρ.im) : PartialInj N where
  fn := fun x => if x = x₀ then some v else ρ.fn x
  inj := by
    intro x₁ x₂ y h1 h2
    by_cases hx1 : x₁ = x₀ <;> by_cases hx2 : x₂ = x₀
    · exact hx1.trans hx2.symm
    · simp only [hx1, hx2, ↓reduceIte] at h1 h2
      have hy : y = v := (Option.some.inj h1).symm
      exfalso
      exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x₂, hy ▸ h2⟩⟩)
    · simp only [hx1, hx2, ↓reduceIte] at h1 h2
      have hy : y = v := (Option.some.inj h2).symm
      exfalso
      exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x₁, hy ▸ h1⟩⟩)
    · simp only [hx1, hx2, ↓reduceIte] at h1 h2
      exact ρ.inj x₁ x₂ y h1 h2

/-- Domain of `ρ.extend x₀ v` is `insert x₀ ρ.dom`. -/
theorem PartialInj.dom_extend {N : ℕ} (ρ : PartialInj N) (x₀ v : Fin N)
    (hx₀ : ρ.fn x₀ = none) (hv : v ∉ ρ.im) :
    (ρ.extend x₀ v hx₀ hv).dom = insert x₀ ρ.dom := by
  ext x
  unfold PartialInj.dom PartialInj.extend
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  by_cases h : x = x₀
  · simp [h]
  · simp [h]

/-- Image of `ρ.extend x₀ v` is `insert v ρ.im`. -/
theorem PartialInj.im_extend {N : ℕ} (ρ : PartialInj N) (x₀ v : Fin N)
    (hx₀ : ρ.fn x₀ = none) (hv : v ∉ ρ.im) :
    (ρ.extend x₀ v hx₀ hv).im = insert v ρ.im := by
  ext y
  unfold PartialInj.im PartialInj.extend
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro ⟨x, hx⟩
    by_cases h : x = x₀
    · simp only [h, ↓reduceIte] at hx
      left; exact (Option.some.inj hx).symm
    · simp only [h, ↓reduceIte] at hx
      right; exact ⟨x, hx⟩
  · rintro (rfl | ⟨x, hx⟩)
    · exact ⟨x₀, by simp⟩
    · refine ⟨x, ?_⟩
      have hne : x ≠ x₀ := fun h => by rw [h, hx₀] at hx; simp at hx
      simp [hne, hx]

/-- `rem (ρ.extend x₀ v) = ρ.rem - 1`. -/
theorem PartialInj.rem_extend {N : ℕ} (ρ : PartialInj N) (x₀ v : Fin N)
    (hx₀ : ρ.fn x₀ = none) (hv : v ∉ ρ.im) :
    (ρ.extend x₀ v hx₀ hv).rem = ρ.rem - 1 := by
  have hxnot : x₀ ∉ ρ.dom := by
    simp [PartialInj.dom, hx₀]
  rw [PartialInj.rem, PartialInj.rem, PartialInj.dom_extend, Finset.card_insert_of_notMem hxnot]
  omega

/-- Partition of `ρ.extPerms` by the value `π x₀ = v` for `v ∈ Finset.univ \ ρ.im`. -/
theorem PartialInj.extPerms_filter_eq {N : ℕ} (ρ : PartialInj N) (x₀ v : Fin N)
    (hx₀ : ρ.fn x₀ = none) (hv : v ∉ ρ.im) :
    ρ.extPerms.filter (fun π => π x₀ = v) = (ρ.extend x₀ v hx₀ hv).extPerms := by
  ext π
  unfold PartialInj.extPerms PartialInj.extend
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hρ, hv0⟩ x y hxy
    by_cases h : x = x₀
    · simp only [h, ↓reduceIte] at hxy
      rw [h, ← Option.some.inj hxy, hv0]
    · simp only [h, ↓reduceIte] at hxy
      exact hρ x y hxy
  · intro hext
    refine ⟨fun x y hxy => ?_, ?_⟩
    · have hne : x ≠ x₀ := fun h => by rw [h, hx₀] at hxy; simp at hxy
      exact hext x y (by simp [hne, hxy])
    · exact hext x₀ v (by simp)

/-- **Exact Extension Count for Partial Injections (`(N - s)!`):**
Every partial injection `ρ` on `Fin N` with `s = |dom(ρ)|` fixed pairs has exactly
`(N - s)! = (ρ.rem)!` compatible permutations in `Equiv.Perm (Fin N)`. -/
theorem card_extPerms {N : ℕ} :
    ∀ (m : ℕ) (ρ : PartialInj N), ρ.rem = m → ρ.extPerms.card = Nat.factorial m := by
  intro m
  induction m with
  | zero =>
    intro ρ hrem
    have hdom_all : ρ.dom = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Fintype.card_fin]
      have hle : ρ.dom.card ≤ N := by
        simpa [Fintype.card_fin] using Finset.card_le_univ ρ.dom
      unfold PartialInj.rem at hrem
      omega
    have htotal : ∀ x : Fin N, ∃ y : Fin N, ρ.fn x = some y := fun x => by
      have hx : x ∈ ρ.dom := hdom_all.symm ▸ Finset.mem_univ x
      exact Option.isSome_iff_exists.mp (Finset.mem_filter.mp hx).2
    let f : Fin N → Fin N := fun x => Classical.choose (htotal x)
    have hf_spec : ∀ x, ρ.fn x = some (f x) := fun x => Classical.choose_spec (htotal x)
    have hf_inj : Function.Injective f := fun x₁ x₂ h =>
      ρ.inj x₁ x₂ (f x₁) (hf_spec x₁) (h ▸ hf_spec x₂)
    let π₀ : Equiv.Perm (Fin N) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    have hsing : ρ.extPerms = {π₀} := by
      ext π
      simp only [PartialInj.extPerms, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · intro hπ
        apply Equiv.ext
        intro x
        exact hπ x (f x) (hf_spec x)
      · rintro rfl x y hxy
        have : y = f x := Option.some.inj (hxy.symm.trans (hf_spec x))
        rw [this]; rfl
    rw [hsing, Finset.card_singleton, Nat.factorial_zero]
  | succ m ih =>
    intro ρ hrem
    have hdom_lt : ρ.dom.card < N := by
      unfold PartialInj.rem at hrem
      have hle : ρ.dom.card ≤ N := by
        simpa [Fintype.card_fin] using Finset.card_le_univ ρ.dom
      omega
    have hex_un : (Finset.univ \ ρ.dom).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub : (Finset.univ : Finset (Fin N)) ⊆ ρ.dom := Finset.sdiff_eq_empty_iff_subset.mp hempty
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_univ, Fintype.card_fin] at hcard
      omega
    rcases hex_un with ⟨x₀, hx₀_sdiff⟩
    have hx₀_not : x₀ ∉ ρ.dom := (Finset.mem_sdiff.mp hx₀_sdiff).2
    have hx₀ : ρ.fn x₀ = none := by
      cases h : ρ.fn x₀ with
      | none => rfl
      | some y =>
        exfalso
        exact hx₀_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h]⟩)
    have hpart : ρ.extPerms.card = ∑ v ∈ Finset.univ \ ρ.im,
        (ρ.extPerms.filter (fun π => π x₀ = v)).card := by
      have h := Finset.card_eq_sum_card_fiberwise (f := fun π : Equiv.Perm (Fin N) => π x₀)
        (s := ρ.extPerms) (t := Finset.univ \ ρ.im) (fun π hπ => by
          rw [Finset.mem_coe, Finset.mem_sdiff]
          refine ⟨Finset.mem_univ _, ?_⟩
          intro him
          rcases (Finset.mem_filter.mp him).2 with ⟨x, hxy⟩
          have heq : π x = π x₀ := (Finset.mem_filter.mp hπ).2 x (π x₀) hxy
          have hx_eq : x = x₀ := π.injective heq
          rw [hx_eq, hx₀] at hxy
          simp at hxy)
      exact h
    rw [hpart]
    have hterm : ∀ v ∈ Finset.univ \ ρ.im,
        (ρ.extPerms.filter (fun π => π x₀ = v)).card = Nat.factorial m := by
      intro v hv
      have hv_not : v ∉ ρ.im := (Finset.mem_sdiff.mp hv).2
      rw [ρ.extPerms_filter_eq x₀ v hx₀ hv_not]
      exact ih (ρ.extend x₀ v hx₀ hv_not) (by rw [ρ.rem_extend, hrem]; omega)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Finset.card_sdiff,
      Finset.inter_univ, Finset.card_univ, Fintype.card_fin, ρ.card_im_eq_card_dom]
    have hsub_eq : N - ρ.dom.card = m + 1 := hrem
    rw [hsub_eq, Nat.factorial_succ]

/-- Helper 1 (Leaf Averaging for Adaptive Trees):
If a predicate `P` holds on at most an `α`-fraction of `ρ'.extPerms` for EVERY extension `ρ'` of `ρ`
adding at most `T + 1` pairs while keeping `B` disjoint from `ρ'.im`, then the number of
`π ∈ ρ.extPerms` such that `t.revealed π` avoids `B` and `P π` holds is at most `α * (ρ.rem)!`. -/
theorem perm_tree_leaf_avg {N : ℕ} (B : Finset (Fin N)) (P : Equiv.Perm (Fin N) → Prop)
    [DecidablePred P] {α : ℝ} (hα : 0 ≤ α) :
    ∀ {T : ℕ} (t : InverterTree N T) (ρ : PartialInj N),
      Disjoint B ρ.im →
      (∀ ρ' : PartialInj N,
        (∀ x y, ρ.fn x = some y → ρ'.fn x = some y) →
        ρ'.dom.card ≤ ρ.dom.card + (T + 1) →
        Disjoint B ρ'.im →
        ((ρ'.extPerms.filter P).card : ℝ) ≤ α * (Nat.factorial ρ'.rem : ℝ)) →
      ((ρ.extPerms.filter (fun π => Disjoint B (t.revealed (fun x => π x)) ∧ P π)).card : ℝ) ≤
        α * (Nat.factorial ρ.rem : ℝ) := by
  intro T t
  induction t with
  | output x =>
    intro ρ hdisj hleaf
    cases hρx : ρ.fn x with
    | some v =>
      have hsub : ρ.extPerms.filter (fun π => Disjoint B (({π x} : Finset (Fin N))) ∧ P π) ⊆
          ρ.extPerms.filter P := fun π hπ => by
        rcases Finset.mem_filter.mp hπ with ⟨h1, _, h2⟩
        exact Finset.mem_filter.mpr ⟨h1, h2⟩
      calc ((ρ.extPerms.filter (fun π =>
            Disjoint B ((InverterTree.output x).revealed (fun z => π z)) ∧ P π)).card : ℝ)
          ≤ ((ρ.extPerms.filter P).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
        _ ≤ α * (Nat.factorial ρ.rem : ℝ) :=
            hleaf ρ (fun _ _ h => h) (by omega) hdisj
    | none =>
      let S := ρ.extPerms.filter (fun π =>
        Disjoint B ((InverterTree.output x).revealed (fun z => π z)) ∧ P π)
      have hpart : S.card = ∑ v ∈ (Finset.univ \ ρ.im) \ B,
          (S.filter (fun π => π x = v)).card := by
        have h := Finset.card_eq_sum_card_fiberwise (f := fun π : Equiv.Perm (Fin N) => π x)
          (s := S) (t := (Finset.univ \ ρ.im) \ B) (fun π hπ => by
            rcases Finset.mem_filter.mp hπ with ⟨hπρ, hdis, _⟩
            rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_sdiff]
            refine ⟨⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · intro him
              rcases (Finset.mem_filter.mp him).2 with ⟨z, hzy⟩
              have heq : π z = π x := (Finset.mem_filter.mp hπρ).2 z (π x) hzy
              rw [π.injective heq, hρx] at hzy
              simp at hzy
            · intro hB
              exact Finset.disjoint_left.mp hdis hB (by simp [InverterTree.revealed]))
        exact h
      have hterm : ∀ v ∈ (Finset.univ \ ρ.im) \ B,
          ((S.filter (fun π => π x = v)).card : ℝ) ≤ α * (Nat.factorial (ρ.rem - 1) : ℝ) := by
        intro v hv
        have hv_not_im : v ∉ ρ.im := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).2
        have hv_not_B : v ∉ B := (Finset.mem_sdiff.mp hv).2
        let ρ' := ρ.extend x v hρx hv_not_im
        have hsub : S.filter (fun π => π x = v) ⊆ ρ'.extPerms.filter P := by
          intro π hπ
          rcases Finset.mem_filter.mp hπ with ⟨hπS, hπx⟩
          rcases Finset.mem_filter.mp hπS with ⟨hπρ, _, hP⟩
          have hmem : π ∈ ρ'.extPerms := by
            rw [← ρ.extPerms_filter_eq x v hρx hv_not_im]
            exact Finset.mem_filter.mpr ⟨hπρ, hπx⟩
          exact Finset.mem_filter.mpr ⟨hmem, hP⟩
        have hdisj' : Disjoint B ρ'.im := by
          rw [ρ.im_extend]
          exact Finset.disjoint_insert_right.mpr ⟨hv_not_B, hdisj⟩
        have hdom' : ρ'.dom.card ≤ ρ.dom.card + 1 := by
          have hxnot : x ∉ ρ.dom := by simp [PartialInj.dom, hρx]
          rw [ρ.dom_extend, Finset.card_insert_of_notMem hxnot]
        have hext : ∀ z w, ρ.fn z = some w → ρ'.fn z = some w := by
          intro z w hzw
          have hne : z ≠ x := fun h => by rw [h, hρx] at hzw; simp at hzw
          simp [ρ', PartialInj.extend, hne, hzw]
        calc ((S.filter (fun π => π x = v)).card : ℝ)
            ≤ ((ρ'.extPerms.filter P).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
          _ ≤ α * (Nat.factorial ρ'.rem : ℝ) := hleaf ρ' hext hdom' hdisj'
          _ = α * (Nat.factorial (ρ.rem - 1) : ℝ) := by rw [ρ.rem_extend]
      have hrem_pos : 1 ≤ ρ.rem := by
        have hxnot : x ∉ ρ.dom := by simp [PartialInj.dom, hρx]
        have hlt : ρ.dom.card < N := by
          have hsub : ρ.dom ⊂ Finset.univ :=
            Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h => hxnot (h ▸ Finset.mem_univ x)⟩
          simpa [Fintype.card_fin] using Finset.card_lt_card hsub
        unfold PartialInj.rem; omega
      have hcard_le : (((Finset.univ \ ρ.im) \ B).card : ℝ) ≤ (ρ.rem : ℝ) := by
        have h1 : ((Finset.univ \ ρ.im) \ B).card ≤ (Finset.univ \ ρ.im).card :=
          Finset.card_le_card Finset.sdiff_subset
        have h2 : (Finset.univ \ ρ.im).card = ρ.rem := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
            ρ.card_im_eq_card_dom, PartialInj.rem]
        exact_mod_cast h2 ▸ h1
      calc (S.card : ℝ)
          = ∑ v ∈ (Finset.univ \ ρ.im) \ B, ((S.filter (fun π => π x = v)).card : ℝ) := by
            rw [hpart]; push_cast; rfl
        _ ≤ ∑ _v ∈ (Finset.univ \ ρ.im) \ B, α * (Nat.factorial (ρ.rem - 1) : ℝ) :=
            Finset.sum_le_sum hterm
        _ = (((Finset.univ \ ρ.im) \ B).card : ℝ) * (α * (Nat.factorial (ρ.rem - 1) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (ρ.rem : ℝ) * (α * (Nat.factorial (ρ.rem - 1) : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = α * (Nat.factorial ρ.rem : ℝ) := by
            have hfac : ρ.rem * Nat.factorial (ρ.rem - 1) = Nat.factorial ρ.rem := by
              cases h : ρ.rem with
              | zero => omega
              | succ r => simp [Nat.factorial_succ]
            have hfac_r : (ρ.rem : ℝ) * (Nat.factorial (ρ.rem - 1) : ℝ) =
                (Nat.factorial ρ.rem : ℝ) := by exact_mod_cast hfac
            linarith [show (ρ.rem : ℝ) * (α * (Nat.factorial (ρ.rem - 1) : ℝ)) =
              α * ((ρ.rem : ℝ) * (Nat.factorial (ρ.rem - 1) : ℝ)) by ring,
              congrArg (α * ·) hfac_r]
  | @query q x next ih =>
    intro ρ hdisj hleaf
    cases hρx : ρ.fn x with
    | some v =>
      have hv_not_B : v ∉ B :=
        Finset.disjoint_right.mp hdisj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hρx⟩⟩)
      have heq : ρ.extPerms.filter (fun π =>
            Disjoint B ((InverterTree.query x next).revealed (fun z => π z)) ∧ P π) =
          ρ.extPerms.filter (fun π =>
            Disjoint B ((next v).revealed (fun z => π z)) ∧ P π) := by
        ext π
        simp only [Finset.mem_filter, InverterTree.revealed]
        constructor
        · rintro ⟨hπρ, hdis, hP⟩
          have hπx : π x = v := (Finset.mem_filter.mp hπρ).2 x v hρx
          rw [hπx] at hdis
          exact ⟨hπρ, (Finset.disjoint_insert_right.mp hdis).2, hP⟩
        · rintro ⟨hπρ, hdis, hP⟩
          have hπx : π x = v := (Finset.mem_filter.mp hπρ).2 x v hρx
          rw [hπx]
          exact ⟨hπρ, Finset.disjoint_insert_right.mpr ⟨hv_not_B, hdis⟩, hP⟩
      rw [heq]
      exact ih v ρ hdisj (fun ρ' hext hdom hdisj' => hleaf ρ' hext (by omega) hdisj')
    | none =>
      let S := ρ.extPerms.filter (fun π =>
        Disjoint B ((InverterTree.query x next).revealed (fun z => π z)) ∧ P π)
      have hpart : S.card = ∑ v ∈ (Finset.univ \ ρ.im) \ B,
          (S.filter (fun π => π x = v)).card := by
        have h := Finset.card_eq_sum_card_fiberwise (f := fun π : Equiv.Perm (Fin N) => π x)
          (s := S) (t := (Finset.univ \ ρ.im) \ B) (fun π hπ => by
            rcases Finset.mem_filter.mp hπ with ⟨hπρ, hdis, _⟩
            rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_sdiff]
            refine ⟨⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · intro him
              rcases (Finset.mem_filter.mp him).2 with ⟨z, hzy⟩
              have heq : π z = π x := (Finset.mem_filter.mp hπρ).2 z (π x) hzy
              rw [π.injective heq, hρx] at hzy
              simp at hzy
            · intro hB
              exact Finset.disjoint_left.mp hdis hB (by simp [InverterTree.revealed]))
        exact h
      have hterm : ∀ v ∈ (Finset.univ \ ρ.im) \ B,
          ((S.filter (fun π => π x = v)).card : ℝ) ≤ α * (Nat.factorial (ρ.rem - 1) : ℝ) := by
        intro v hv
        have hv_not_im : v ∉ ρ.im := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).2
        have hv_not_B : v ∉ B := (Finset.mem_sdiff.mp hv).2
        let ρ' := ρ.extend x v hρx hv_not_im
        have hsub : S.filter (fun π => π x = v) ⊆
            ρ'.extPerms.filter (fun π => Disjoint B ((next v).revealed (fun z => π z)) ∧ P π) := by
          intro π hπ
          rcases Finset.mem_filter.mp hπ with ⟨hπS, hπx⟩
          rcases Finset.mem_filter.mp hπS with ⟨hπρ, hdis, hP⟩
          have hmem : π ∈ ρ'.extPerms := by
            rw [← ρ.extPerms_filter_eq x v hρx hv_not_im]
            exact Finset.mem_filter.mpr ⟨hπρ, hπx⟩
          simp only [InverterTree.revealed, hπx] at hdis
          exact Finset.mem_filter.mpr ⟨hmem, (Finset.disjoint_insert_right.mp hdis).2, hP⟩
        have hdisj' : Disjoint B ρ'.im := by
          rw [ρ.im_extend]
          exact Finset.disjoint_insert_right.mpr ⟨hv_not_B, hdisj⟩
        have hxnot : x ∉ ρ.dom := by simp [PartialInj.dom, hρx]
        have hdom_eq : ρ'.dom.card = ρ.dom.card + 1 := by
          rw [ρ.dom_extend, Finset.card_insert_of_notMem hxnot]
        have hleaf' : ∀ ρ'' : PartialInj N,
            (∀ z w, ρ'.fn z = some w → ρ''.fn z = some w) →
            ρ''.dom.card ≤ ρ'.dom.card + (q + 1) →
            Disjoint B ρ''.im →
            ((ρ''.extPerms.filter P).card : ℝ) ≤ α * (Nat.factorial ρ''.rem : ℝ) := by
          intro ρ'' hext'' hdom'' hdisj''
          refine hleaf ρ'' (fun z w hzw => ?_) (by omega) hdisj''
          have hne : z ≠ x := fun h => by rw [h, hρx] at hzw; simp at hzw
          exact hext'' z w (by simp [ρ', PartialInj.extend, hne, hzw])
        calc ((S.filter (fun π => π x = v)).card : ℝ)
            ≤ ((ρ'.extPerms.filter (fun π =>
                Disjoint B ((next v).revealed (fun z => π z)) ∧ P π)).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub
          _ ≤ α * (Nat.factorial ρ'.rem : ℝ) := ih v ρ' hdisj' hleaf'
          _ = α * (Nat.factorial (ρ.rem - 1) : ℝ) := by rw [ρ.rem_extend]
      have hrem_pos : 1 ≤ ρ.rem := by
        have hxnot : x ∉ ρ.dom := by simp [PartialInj.dom, hρx]
        have hlt : ρ.dom.card < N := by
          have hsub : ρ.dom ⊂ Finset.univ :=
            Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h => hxnot (h ▸ Finset.mem_univ x)⟩
          simpa [Fintype.card_fin] using Finset.card_lt_card hsub
        unfold PartialInj.rem; omega
      have hcard_le : (((Finset.univ \ ρ.im) \ B).card : ℝ) ≤ (ρ.rem : ℝ) := by
        have h1 : ((Finset.univ \ ρ.im) \ B).card ≤ (Finset.univ \ ρ.im).card :=
          Finset.card_le_card Finset.sdiff_subset
        have h2 : (Finset.univ \ ρ.im).card = ρ.rem := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
            ρ.card_im_eq_card_dom, PartialInj.rem]
        exact_mod_cast h2 ▸ h1
      calc (S.card : ℝ)
          = ∑ v ∈ (Finset.univ \ ρ.im) \ B, ((S.filter (fun π => π x = v)).card : ℝ) := by
            rw [hpart]; push_cast; rfl
        _ ≤ ∑ _v ∈ (Finset.univ \ ρ.im) \ B, α * (Nat.factorial (ρ.rem - 1) : ℝ) :=
            Finset.sum_le_sum hterm
        _ = (((Finset.univ \ ρ.im) \ B).card : ℝ) * (α * (Nat.factorial (ρ.rem - 1) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (ρ.rem : ℝ) * (α * (Nat.factorial (ρ.rem - 1) : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = α * (Nat.factorial ρ.rem : ℝ) := by
            have hfac : ρ.rem * Nat.factorial (ρ.rem - 1) = Nat.factorial ρ.rem := by
              cases h : ρ.rem with
              | zero => omega
              | succ r => simp [Nat.factorial_succ]
            have hfac_r : (ρ.rem : ℝ) * (Nat.factorial (ρ.rem - 1) : ℝ) =
                (Nat.factorial ρ.rem : ℝ) := by exact_mod_cast hfac
            linarith [show (ρ.rem : ℝ) * (α * (Nat.factorial (ρ.rem - 1) : ℝ)) =
              α * ((ρ.rem : ℝ) * (Nat.factorial (ρ.rem - 1) : ℝ)) by ring,
              congrArg (α * ·) hfac_r]

/-- Helper 2 (Single-Phase Hit-and-Continue Bound for Adaptive Trees):
Given target `y₀ ∉ ρ.im` and forbidden future targets `B` (`y₀ ∉ B`, `Disjoint B ρ.im`), if a
continuation predicate `P` holds on at most an `α`-fraction of `ρ'.extPerms` for every extension
`ρ'` adding `≤ T + 1` pairs while keeping `B` unrevealed, then the number of `π ∈ ρ.extPerms`
hitting `y₀` during `t`, avoiding `B` during `t`, and satisfying `P π` is at most
`((T + 1) : ℝ) * α * (Nat.factorial (ρ.rem - 1) : ℝ)`. -/
theorem perm_tree_hit_and_continue {N : ℕ} (y₀ : Fin N) (B : Finset (Fin N))
    (P : Equiv.Perm (Fin N) → Prop) [DecidablePred P] {α : ℝ} (hα : 0 ≤ α) :
    ∀ {T : ℕ} (t : InverterTree N T) (ρ : PartialInj N),
      y₀ ∉ ρ.im → y₀ ∉ B → Disjoint B ρ.im → 1 ≤ ρ.rem →
      (∀ ρ' : PartialInj N,
        (∀ x y, ρ.fn x = some y → ρ'.fn x = some y) →
        ρ'.dom.card ≤ ρ.dom.card + (T + 1) →
        Disjoint B ρ'.im →
        ((ρ'.extPerms.filter P).card : ℝ) ≤ α * (Nat.factorial ρ'.rem : ℝ)) →
      ((ρ.extPerms.filter (fun π =>
        y₀ ∈ t.revealed (fun x => π x) ∧
        Disjoint B (t.revealed (fun x => π x)) ∧ P π)).card : ℝ) ≤
        ((T + 1 : ℕ) : ℝ) * α * (Nat.factorial (ρ.rem - 1) : ℝ) := by
  intro T t
  induction t with
  | output x =>
    intro ρ hy₀ hyB hdisj hrem hleaf
    cases hρx : ρ.fn x with
    | some v =>
      have hv_ne : v ≠ y₀ := fun h =>
        hy₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, h ▸ hρx⟩⟩)
      have hempty : ρ.extPerms.filter (fun π =>
          y₀ ∈ (InverterTree.output x).revealed (fun z => π z) ∧
          Disjoint B ((InverterTree.output x).revealed (fun z => π z)) ∧ P π) = ∅ := by
        ext π
        simp only [Finset.mem_filter, InverterTree.revealed, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        intro hπρ hy_eq
        have hπx : π x = v := (Finset.mem_filter.mp hπρ).2 x v hρx
        exact False.elim (hv_ne (hπx.symm.trans hy_eq.symm))
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
    | none =>
      let ρ' := ρ.extend x y₀ hρx hy₀
      have hsub : ρ.extPerms.filter (fun π =>
          y₀ ∈ (InverterTree.output x).revealed (fun z => π z) ∧
          Disjoint B ((InverterTree.output x).revealed (fun z => π z)) ∧ P π) ⊆
          ρ'.extPerms.filter P := by
        intro π hπ
        rcases Finset.mem_filter.mp hπ with ⟨hπρ, hy_mem, _, hP⟩
        simp only [InverterTree.revealed, Finset.mem_singleton] at hy_mem
        have hmem : π ∈ ρ'.extPerms := by
          rw [← ρ.extPerms_filter_eq x y₀ hρx hy₀]
          exact Finset.mem_filter.mpr ⟨hπρ, hy_mem.symm⟩
        exact Finset.mem_filter.mpr ⟨hmem, hP⟩
      have hdisj' : Disjoint B ρ'.im := by
        rw [ρ.im_extend]
        exact Finset.disjoint_insert_right.mpr ⟨hyB, hdisj⟩
      have hxnot : x ∉ ρ.dom := by simp [PartialInj.dom, hρx]
      have hdom' : ρ'.dom.card ≤ ρ.dom.card + 1 := by
        rw [ρ.dom_extend, Finset.card_insert_of_notMem hxnot]
      have hext : ∀ z w, ρ.fn z = some w → ρ'.fn z = some w := by
        intro z w hzw
        have hne : z ≠ x := fun h => by rw [h, hρx] at hzw; simp at hzw
        simp [ρ', PartialInj.extend, hne, hzw]
      calc ((ρ.extPerms.filter (fun π =>
            y₀ ∈ (InverterTree.output x).revealed (fun z => π z) ∧
            Disjoint B ((InverterTree.output x).revealed (fun z => π z)) ∧ P π)).card : ℝ)
          ≤ ((ρ'.extPerms.filter P).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
        _ ≤ α * (Nat.factorial ρ'.rem : ℝ) := hleaf ρ' hext hdom' hdisj'
        _ = ((0 + 1 : ℕ) : ℝ) * α * (Nat.factorial (ρ.rem - 1) : ℝ) := by
            rw [ρ.rem_extend]; push_cast; ring
  | @query q x next ih =>
    intro ρ hy₀ hyB hdisj hrem hleaf
    cases hρx : ρ.fn x with
    | some v =>
      have hv_ne : v ≠ y₀ := fun h =>
        hy₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, h ▸ hρx⟩⟩)
      have hv_not_B : v ∉ B :=
        Finset.disjoint_right.mp hdisj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hρx⟩⟩)
      have hsub : ρ.extPerms.filter (fun π =>
          y₀ ∈ (InverterTree.query x next).revealed (fun z => π z) ∧
          Disjoint B ((InverterTree.query x next).revealed (fun z => π z)) ∧ P π) ⊆
          ρ.extPerms.filter (fun π =>
          y₀ ∈ (next v).revealed (fun z => π z) ∧
          Disjoint B ((next v).revealed (fun z => π z)) ∧ P π) := by
        intro π hπ
        rcases Finset.mem_filter.mp hπ with ⟨hπρ, hy_mem, hdis, hP⟩
        have hπx : π x = v := (Finset.mem_filter.mp hπρ).2 x v hρx
        simp only [InverterTree.revealed, hπx, Finset.mem_insert] at hy_mem hdis
        have hy_next : y₀ ∈ (next v).revealed (fun z => π z) :=
          hy_mem.resolve_left hv_ne.symm
        exact Finset.mem_filter.mpr ⟨hπρ, hy_next, (Finset.disjoint_insert_right.mp hdis).2, hP⟩
      have hih := ih v ρ hy₀ hyB hdisj hrem
        (fun ρ' hext hdom hdisj' => hleaf ρ' hext (by omega) hdisj')
      have hmono : ((q + 1 : ℕ) : ℝ) * α * (Nat.factorial (ρ.rem - 1) : ℝ) ≤
          ((q + 1 + 1 : ℕ) : ℝ) * α * (Nat.factorial (ρ.rem - 1) : ℝ) := by
        have : ((q + 1 : ℕ) : ℝ) ≤ ((q + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (q + 1)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right this hα) (Nat.cast_nonneg _)
      exact (show ((ρ.extPerms.filter (fun π =>
            y₀ ∈ (InverterTree.query x next).revealed (fun z => π z) ∧
            Disjoint B ((InverterTree.query x next).revealed (fun z => π z)) ∧ P π)).card : ℝ) ≤ _ from
          by exact_mod_cast Finset.card_le_card hsub).trans (hih.trans hmono)
    | none =>
      let S := ρ.extPerms.filter (fun π =>
        y₀ ∈ (InverterTree.query x next).revealed (fun z => π z) ∧
        Disjoint B ((InverterTree.query x next).revealed (fun z => π z)) ∧ P π)
      have hpart : S.card = ∑ v ∈ Finset.univ \ ρ.im, (S.filter (fun π => π x = v)).card := by
        exact Finset.card_eq_sum_card_fiberwise (f := fun π : Equiv.Perm (Fin N) => π x)
          (s := S) (t := Finset.univ \ ρ.im) (fun π hπ => by
            rcases Finset.mem_filter.mp hπ with ⟨hπρ, _, _, _⟩
            rw [Finset.mem_coe, Finset.mem_sdiff]
            refine ⟨Finset.mem_univ _, ?_⟩
            intro him
            rcases (Finset.mem_filter.mp him).2 with ⟨z, hzy⟩
            have heq : π z = π x := (Finset.mem_filter.mp hπρ).2 z (π x) hzy
            rw [π.injective heq, hρx] at hzy
            simp at hzy)
      have hy_mem_sdiff : y₀ ∈ Finset.univ \ ρ.im :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy₀⟩
      rw [hpart, ← Finset.add_sum_erase _ _ hy_mem_sdiff]
      push_cast
      -- Branch 1: `v = y₀` (hit immediately, finish `next y₀` via `perm_tree_leaf_avg`!):
      have hhit_branch : ((S.filter (fun π => π x = y₀)).card : ℝ) ≤
          α * (Nat.factorial (ρ.rem - 1) : ℝ) := by
        let ρ' := ρ.extend x y₀ hρx hy₀
        have hsub : S.filter (fun π => π x = y₀) ⊆
            ρ'.extPerms.filter (fun π => Disjoint B ((next y₀).revealed (fun z => π z)) ∧ P π) := by
          intro π hπ
          rcases Finset.mem_filter.mp hπ with ⟨hπS, hπx⟩
          rcases Finset.mem_filter.mp hπS with ⟨hπρ, _, hdis, hP⟩
          have hmem : π ∈ ρ'.extPerms := by
            rw [← ρ.extPerms_filter_eq x y₀ hρx hy₀]
            exact Finset.mem_filter.mpr ⟨hπρ, hπx⟩
          simp only [InverterTree.revealed, hπx] at hdis
          exact Finset.mem_filter.mpr ⟨hmem, (Finset.disjoint_insert_right.mp hdis).2, hP⟩
        have hdisj' : Disjoint B ρ'.im := by
          rw [ρ.im_extend]
          exact Finset.disjoint_insert_right.mpr ⟨hyB, hdisj⟩
        have hxnot : x ∉ ρ.dom := by simp [PartialInj.dom, hρx]
        have hdom_eq : ρ'.dom.card = ρ.dom.card + 1 := by
          rw [ρ.dom_extend, Finset.card_insert_of_notMem hxnot]
        have hleaf' : ∀ ρ'' : PartialInj N,
            (∀ z w, ρ'.fn z = some w → ρ''.fn z = some w) →
            ρ''.dom.card ≤ ρ'.dom.card + (q + 1) →
            Disjoint B ρ''.im →
            ((ρ''.extPerms.filter P).card : ℝ) ≤ α * (Nat.factorial ρ''.rem : ℝ) := by
          intro ρ'' hext'' hdom'' hdisj''
          refine hleaf ρ'' (fun z w hzw => ?_) (by omega) hdisj''
          have hne : z ≠ x := fun h => by rw [h, hρx] at hzw; simp at hzw
          exact hext'' z w (by simp [ρ', PartialInj.extend, hne, hzw])
        calc ((S.filter (fun π => π x = y₀)).card : ℝ)
            ≤ ((ρ'.extPerms.filter (fun π =>
                Disjoint B ((next y₀).revealed (fun z => π z)) ∧ P π)).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub
          _ ≤ α * (Nat.factorial ρ'.rem : ℝ) := perm_tree_leaf_avg B P hα (next y₀) ρ' hdisj' hleaf'
          _ = α * (Nat.factorial (ρ.rem - 1) : ℝ) := by rw [ρ.rem_extend]
      -- Branch 2: `v ≠ y₀`: if `ρ.rem = 1` then `(Finset.univ \ ρ.im).erase y₀ = ∅`, else IH!
      have hcard_sdiff : (Finset.univ \ ρ.im).card = ρ.rem := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          ρ.card_im_eq_card_dom, PartialInj.rem]
      by_cases hrem1 : ρ.rem = 1
      · have herase_empty : (Finset.univ \ ρ.im).erase y₀ = ∅ := by
          rw [← Finset.card_eq_zero, Finset.card_erase_of_mem hy_mem_sdiff, hcard_sdiff, hrem1]
        rw [herase_empty, Finset.sum_empty, add_zero]
        have hge1 : (1 : ℝ) ≤ (q : ℝ) + 1 + 1 := by linarith [Nat.cast_nonneg (α := ℝ) q]
        calc ((S.filter (fun π => π x = y₀)).card : ℝ)
            ≤ 1 * (α * (Nat.factorial (ρ.rem - 1) : ℝ)) := by simpa using hhit_branch
          _ ≤ ((q : ℝ) + 1 + 1) * (α * (Nat.factorial (ρ.rem - 1) : ℝ)) :=
              mul_le_mul_of_nonneg_right hge1 (by positivity)
          _ = ((q : ℝ) + 1 + 1) * α * (Nat.factorial (ρ.rem - 1) : ℝ) := by ring
      · have hrem2 : 2 ≤ ρ.rem := by omega
        have hother : ∀ v ∈ (Finset.univ \ ρ.im).erase y₀,
            ((S.filter (fun π => π x = v)).card : ℝ) ≤
              ((q + 1 : ℕ) : ℝ) * α * (Nat.factorial (ρ.rem - 2) : ℝ) := by
          intro v hv
          have hv_ne : v ≠ y₀ := (Finset.mem_erase.mp hv).1
          have hv_not_im : v ∉ ρ.im := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hv).2).2
          by_cases hvB : v ∈ B
          · have hempty : S.filter (fun π => π x = v) = ∅ := by
              ext π
              simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
              intro hπS hπx
              have hdis := (Finset.mem_filter.mp hπS).2.2.1
              exact Finset.disjoint_left.mp hdis hvB (by simp [InverterTree.revealed, hπx])
            rw [hempty, Finset.card_empty, Nat.cast_zero]
            positivity
          · let ρ' := ρ.extend x v hρx hv_not_im
            have hy₀' : y₀ ∉ ρ'.im := by
              rw [ρ.im_extend]
              simp [hv_ne.symm, hy₀]
            have hdisj' : Disjoint B ρ'.im := by
              rw [ρ.im_extend]
              exact Finset.disjoint_insert_right.mpr ⟨hvB, hdisj⟩
            have hsub : S.filter (fun π => π x = v) ⊆
                ρ'.extPerms.filter (fun π =>
                  y₀ ∈ (next v).revealed (fun z => π z) ∧
                  Disjoint B ((next v).revealed (fun z => π z)) ∧ P π) := by
              intro π hπ
              rcases Finset.mem_filter.mp hπ with ⟨hπS, hπx⟩
              rcases Finset.mem_filter.mp hπS with ⟨hπρ, hy_mem, hdis, hP⟩
              have hmem : π ∈ ρ'.extPerms := by
                rw [← ρ.extPerms_filter_eq x v hρx hv_not_im]
                exact Finset.mem_filter.mpr ⟨hπρ, hπx⟩
              simp only [InverterTree.revealed, hπx, Finset.mem_insert] at hy_mem hdis
              exact Finset.mem_filter.mpr ⟨hmem, hy_mem.resolve_left hv_ne.symm,
                (Finset.disjoint_insert_right.mp hdis).2, hP⟩
            have hxnot : x ∉ ρ.dom := by simp [PartialInj.dom, hρx]
            have hdom_eq : ρ'.dom.card = ρ.dom.card + 1 := by
              rw [ρ.dom_extend, Finset.card_insert_of_notMem hxnot]
            have hleaf' : ∀ ρ'' : PartialInj N,
                (∀ z w, ρ'.fn z = some w → ρ''.fn z = some w) →
                ρ''.dom.card ≤ ρ'.dom.card + (q + 1) →
                Disjoint B ρ''.im →
                ((ρ''.extPerms.filter P).card : ℝ) ≤ α * (Nat.factorial ρ''.rem : ℝ) := by
              intro ρ'' hext'' hdom'' hdisj''
              refine hleaf ρ'' (fun z w hzw => ?_) (by omega) hdisj''
              have hne : z ≠ x := fun h => by rw [h, hρx] at hzw; simp at hzw
              exact hext'' z w (by simp [ρ', PartialInj.extend, hne, hzw])
            calc ((S.filter (fun π => π x = v)).card : ℝ)
                ≤ ((ρ'.extPerms.filter (fun π =>
                    y₀ ∈ (next v).revealed (fun z => π z) ∧
                    Disjoint B ((next v).revealed (fun z => π z)) ∧ P π)).card : ℝ) := by
                  exact_mod_cast Finset.card_le_card hsub
              _ ≤ ((q + 1 : ℕ) : ℝ) * α * (Nat.factorial (ρ'.rem - 1) : ℝ) :=
                  ih v ρ' hy₀' hyB hdisj' (by rw [ρ.rem_extend]; omega) hleaf'
              _ = ((q + 1 : ℕ) : ℝ) * α * (Nat.factorial (ρ.rem - 2) : ℝ) := by
                  rw [ρ.rem_extend]; rfl
        have hsum_other : (∑ v ∈ (Finset.univ \ ρ.im).erase y₀,
              ((S.filter (fun π => π x = v)).card : ℝ)) ≤
            ((q + 1 : ℕ) : ℝ) * α * (Nat.factorial (ρ.rem - 1) : ℝ) := by
          calc (∑ v ∈ (Finset.univ \ ρ.im).erase y₀, ((S.filter (fun π => π x = v)).card : ℝ))
              ≤ ∑ _v ∈ (Finset.univ \ ρ.im).erase y₀,
                  ((q + 1 : ℕ) : ℝ) * α * (Nat.factorial (ρ.rem - 2) : ℝ) :=
                Finset.sum_le_sum hother
            _ = (((Finset.univ \ ρ.im).erase y₀).card : ℝ) *
                  (((q + 1 : ℕ) : ℝ) * α * (Nat.factorial (ρ.rem - 2) : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ = ((ρ.rem - 1 : ℕ) : ℝ) *
                  (((q + 1 : ℕ) : ℝ) * α * (Nat.factorial (ρ.rem - 2) : ℝ)) := by
                rw [Finset.card_erase_of_mem hy_mem_sdiff, hcard_sdiff]
            _ = ((q + 1 : ℕ) : ℝ) * α * (Nat.factorial (ρ.rem - 1) : ℝ) := by
                have hfac : (ρ.rem - 1) * Nat.factorial (ρ.rem - 2) =
                    Nat.factorial (ρ.rem - 1) := by
                  cases h : ρ.rem - 1 with
                  | zero => omega
                  | succ r =>
                    have hr : ρ.rem - 2 = r := by omega
                    rw [hr, Nat.factorial_succ]
                have hfac_r : ((ρ.rem - 1 : ℕ) : ℝ) * (Nat.factorial (ρ.rem - 2) : ℝ) =
                    (Nat.factorial (ρ.rem - 1) : ℝ) := by exact_mod_cast hfac
                calc ((ρ.rem - 1 : ℕ) : ℝ) *
                      (((q + 1 : ℕ) : ℝ) * α * (Nat.factorial (ρ.rem - 2) : ℝ))
                    = ((q + 1 : ℕ) : ℝ) * α *
                        (((ρ.rem - 1 : ℕ) : ℝ) * (Nat.factorial (ρ.rem - 2) : ℝ)) := by ring
                  _ = ((q + 1 : ℕ) : ℝ) * α * (Nat.factorial (ρ.rem - 1) : ℝ) := by rw [hfac_r]
        have hadd := add_le_add hhit_branch hsum_other
        have hrew : α * (Nat.factorial (ρ.rem - 1) : ℝ) +
            ((q + 1 : ℕ) : ℝ) * α * (Nat.factorial (ρ.rem - 1) : ℝ) =
            ((q : ℝ) + 1 + 1) * α * (Nat.factorial (ρ.rem - 1) : ℝ) := by
          push_cast; ring
        linarith

/-- A `k`-tuple of targets `ys : Fin k → Fin N` is *sequentially freshly revealed* by `A` on `f`
if each `ys j` is revealed when running `A (ys j)` on `f`, and was NOT revealed by any earlier
run `A (ys i)` (`i < j`). -/
def IsSeqGoodTuple {N T k : ℕ} (A : Fin N → InverterTree N T)
    (f : Fin N → Fin N) (ys : Fin k → Fin N) : Prop :=
  ∀ j : Fin k,
    ys j ∈ (A (ys j)).revealed f ∧
    ∀ i : Fin k, i < j → ys j ∉ (A (ys i)).revealed f

instance instDecidableIsSeqGoodTuple {N T k : ℕ} (A : Fin N → InverterTree N T)
    (f : Fin N → Fin N) (ys : Fin k → Fin N) : Decidable (IsSeqGoodTuple A f ys) := by
  unfold IsSeqGoodTuple
  infer_instance

/-- **Yao (1990) Exact `k`-Phase Sequential Permutation Hitting Bound:**
For any deterministic `T`-query algorithm `A : Fin N → InverterTree N T`, any partial injection `ρ`
with `k * (T + 1) ≤ ρ.rem`, and any `k` distinct unrevealed targets `ys : Fin k → Fin N`,
the number of compatible permutations `π ∈ ρ.extPerms` satisfying `IsSeqGoodTuple A π ys` is at most
`(∏ j ∈ range k, ((T + 1 : ℝ) / ((ρ.rem - j * (T + 1) : ℕ) : ℝ))) * (ρ.rem)!`. -/
theorem yao90_perm_k_phase_sequential_hit_bound {N T : ℕ} (A : Fin N → InverterTree N T) :
    ∀ (k : ℕ) (ρ : PartialInj N) (ys : Fin k → Fin N),
      Function.Injective ys →
      (∀ j : Fin k, ys j ∉ ρ.im) →
      k * (T + 1) ≤ ρ.rem →
      ((ρ.extPerms.filter (fun π => IsSeqGoodTuple A (fun x => π x) ys)).card : ℝ) ≤
        (∏ j ∈ Finset.range k, ((T + 1 : ℕ) : ℝ) / ((ρ.rem - j * (T + 1) : ℕ) : ℝ)) *
          (Nat.factorial ρ.rem : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro ρ ys _ _ _
    simp only [Finset.prod_range_zero, one_mul]
    have hle : (ρ.extPerms.filter (fun π => IsSeqGoodTuple A (fun x => π x) ys)).card ≤
        ρ.extPerms.card := Finset.card_le_card (Finset.filter_subset _ _)
    rw [card_extPerms ρ.rem ρ rfl] at hle
    exact_mod_cast hle
  | succ k ih =>
    intro ρ ys hinj hnotim hrem
    let y₀ := ys 0
    let ys_tail : Fin k → Fin N := fun j => ys j.succ
    let B : Finset (Fin N) := (Finset.univ : Finset (Fin k)).image ys_tail
    have hy₀ : y₀ ∉ ρ.im := hnotim 0
    have hyB : y₀ ∉ B := by
      simp only [B, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro j hj
      have := hinj hj
      exact Fin.succ_ne_zero j this
    have hdisj : Disjoint B ρ.im := by
      rw [Finset.disjoint_left]
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
      exact hnotim j.succ
    have hrem_pos : 1 ≤ ρ.rem := by
      have : 1 ≤ (k + 1) * (T + 1) := by nlinarith
      omega
    -- Tail bound factor `α` using `M' := ρ.rem - (T + 1)`:
    let α : ℝ := ∏ j ∈ Finset.range k,
      ((T + 1 : ℕ) : ℝ) / ((ρ.rem - (T + 1) - j * (T + 1) : ℕ) : ℝ)
    have hα_nn : 0 ≤ α := Finset.prod_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    let P : Equiv.Perm (Fin N) → Prop := fun π => IsSeqGoodTuple A (fun x => π x) ys_tail
    have hleaf : ∀ ρ' : PartialInj N,
        (∀ x y, ρ.fn x = some y → ρ'.fn x = some y) →
        ρ'.dom.card ≤ ρ.dom.card + (T + 1) →
        Disjoint B ρ'.im →
        ((ρ'.extPerms.filter P).card : ℝ) ≤ α * (Nat.factorial ρ'.rem : ℝ) := by
      intro ρ' _ hdom' hdisj'
      have hrem'_ge : ρ.rem - (T + 1) ≤ ρ'.rem := by
        unfold PartialInj.rem at *
        omega
      have hrem'_k : k * (T + 1) ≤ ρ'.rem := by
        have : k * (T + 1) ≤ ρ.rem - (T + 1) := by
          have : (k + 1) * (T + 1) = k * (T + 1) + (T + 1) := by ring
          omega
        omega
      have htail_inj : Function.Injective ys_tail := fun a b hab => Fin.succ_inj.mp (hinj hab)
      have htail_notim : ∀ j : Fin k, ys_tail j ∉ ρ'.im := fun j =>
        Finset.disjoint_left.mp hdisj' (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
      have hih := ih ρ' ys_tail htail_inj htail_notim hrem'_k
      have hprod_le :
          (∏ j ∈ Finset.range k, ((T + 1 : ℕ) : ℝ) / ((ρ'.rem - j * (T + 1) : ℕ) : ℝ)) ≤ α := by
        -- Compare factor-by-factor since `ρ.rem - (T + 1) - j * (T + 1) ≤ ρ'.rem - j * (T + 1)`:
        have hpt : ∀ j ∈ Finset.range k,
            ((T + 1 : ℕ) : ℝ) / ((ρ'.rem - j * (T + 1) : ℕ) : ℝ) ≤
              ((T + 1 : ℕ) : ℝ) / ((ρ.rem - (T + 1) - j * (T + 1) : ℕ) : ℝ) := by
          intro j hj
          have hj_lt : j < k := Finset.mem_range.mp hj
          have hpos_nat : 0 < ρ.rem - (T + 1) - j * (T + 1) := by
            have h1 : (j + 1) * (T + 1) ≤ k * (T + 1) := Nat.mul_le_mul_right _ hj_lt
            have h2 : (k + 1) * (T + 1) = k * (T + 1) + (T + 1) := by ring
            have h3 : (j + 1) * (T + 1) = j * (T + 1) + (T + 1) := by ring
            omega
          have hden_le : (ρ.rem - (T + 1) - j * (T + 1) : ℕ) ≤ ρ'.rem - j * (T + 1) := by omega
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
            (Nat.cast_pos.mpr hpos_nat) (by exact_mod_cast hden_le)
        -- Induct over range `r ≤ k` for product monotonicity:
        have hprod_aux : ∀ r ≤ k,
            (∏ j ∈ Finset.range r, ((T + 1 : ℕ) : ℝ) / ((ρ'.rem - j * (T + 1) : ℕ) : ℝ)) ≤
              ∏ j ∈ Finset.range r,
                ((T + 1 : ℕ) : ℝ) / ((ρ.rem - (T + 1) - j * (T + 1) : ℕ) : ℝ) := by
          intro r
          induction r with
          | zero => intro _; simp
          | succ r ihr =>
            intro hrk
            rw [Finset.prod_range_succ, Finset.prod_range_succ]
            exact mul_le_mul (ihr (by omega))
              (hpt r (Finset.mem_range.mpr (by omega)))
              (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              (Finset.prod_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        exact hprod_aux k (le_refl k)
      exact hih.trans (mul_le_mul_of_nonneg_right hprod_le (Nat.cast_nonneg _))
    -- Inclusion: `IsSeqGoodTuple A π ys` implies `y₀ ∈ (A y₀).revealed π`, `Disjoint B ((A y₀).revealed π)`, and `P π`:
    have hsub : ρ.extPerms.filter (fun π => IsSeqGoodTuple A (fun x => π x) ys) ⊆
        ρ.extPerms.filter (fun π =>
          y₀ ∈ (A y₀).revealed (fun x => π x) ∧
          Disjoint B ((A y₀).revealed (fun x => π x)) ∧ P π) := by
      intro π hπ
      rcases Finset.mem_filter.mp hπ with ⟨hπρ, hgood⟩
      refine Finset.mem_filter.mpr ⟨hπρ, (hgood 0).1, ?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
        exact (hgood j.succ).2 0 (Fin.succ_pos j)
      · intro j
        refine ⟨(hgood j.succ).1, fun i hij => ?_⟩
        exact (hgood j.succ).2 i.succ (Fin.succ_lt_succ_iff.mpr hij)
    have hstep := perm_tree_hit_and_continue y₀ B P hα_nn (A y₀) ρ hy₀ hyB hdisj hrem_pos hleaf
    have hcard_le : ((ρ.extPerms.filter (fun π => IsSeqGoodTuple A (fun x => π x) ys)).card : ℝ) ≤
        ((T + 1 : ℕ) : ℝ) * α * (Nat.factorial (ρ.rem - 1) : ℝ) :=
      (show _ ≤ _ from by exact_mod_cast Finset.card_le_card hsub).trans hstep
    -- Rewrite `((T + 1) : ℝ) * α * (ρ.rem - 1)! = (∏ j ∈ range (k + 1), (T + 1) / (ρ.rem - j (T + 1))) * (ρ.rem)!`:
    have hfac : (ρ.rem : ℝ) * (Nat.factorial (ρ.rem - 1) : ℝ) = (Nat.factorial ρ.rem : ℝ) := by
      have : ρ.rem * Nat.factorial (ρ.rem - 1) = Nat.factorial ρ.rem := by
        cases h : ρ.rem with
        | zero => omega
        | succ r => simp [Nat.factorial_succ]
      exact_mod_cast this
    have hrem_ne : (ρ.rem : ℝ) ≠ 0 := by exact_mod_cast (show ρ.rem ≠ 0 by omega)
    have hprod_shift :
        (∏ j ∈ Finset.range (k + 1), ((T + 1 : ℕ) : ℝ) / ((ρ.rem - j * (T + 1) : ℕ) : ℝ)) =
        (((T + 1 : ℕ) : ℝ) / (ρ.rem : ℝ)) * α := by
      rw [Finset.prod_range_succ']
      simp only [zero_mul, Nat.sub_zero]
      rw [mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      have hsub_eq : ρ.rem - (j + 1) * (T + 1) = ρ.rem - (T + 1) - j * (T + 1) := by
        have : (j + 1) * (T + 1) = (T + 1) + j * (T + 1) := by ring
        omega
      rw [hsub_eq]
    rw [hprod_shift]
    calc ((ρ.extPerms.filter (fun π => IsSeqGoodTuple A (fun x => π x) ys)).card : ℝ)
        ≤ ((T + 1 : ℕ) : ℝ) * α * (Nat.factorial (ρ.rem - 1) : ℝ) := hcard_le
      _ = (((T + 1 : ℕ) : ℝ) / (ρ.rem : ℝ)) * α * ((ρ.rem : ℝ) * (Nat.factorial (ρ.rem - 1) : ℝ)) := by
          field_simp [hrem_ne]
      _ = (((T + 1 : ℕ) : ℝ) / (ρ.rem : ℝ)) * α * (Nat.factorial ρ.rem : ℝ) := by rw [hfac]

/-- Set of targets `y : Fin N` successfully inverted by deterministic `T`-query algorithm `A` on `f`. -/
def invertedImageSet {N T : ℕ} (A : Fin N → InverterTree N T) (f : Fin N → Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun y : Fin N => f ((A y).eval f) = y)

/-- Lower bound on the number of sequentially freshly revealed `k`-tuples for any oracle `f` with
at least `m` inverted image elements: `#{ys | IsSeqGoodTuple A f ys} ≥ ∏_{i < k} (m - i * (T + 1))`. -/
theorem seqGoodTuple_count_lb {N T : ℕ} (A : Fin N → InverterTree N T) (f : Fin N → Fin N)
    {m : ℕ} (hm : m ≤ (invertedImageSet A f).card) :
    ∀ k : ℕ,
      (∏ i ∈ Finset.range k, (m - i * (T + 1))) ≤
        (Finset.univ.filter (fun ys : Fin k → Fin N => IsSeqGoodTuple A f ys)).card := by
  intro k
  induction k with
  | zero =>
    simp only [Finset.prod_range_zero]
    have hall : (Finset.univ.filter (fun ys : Fin 0 → Fin N => IsSeqGoodTuple A f ys)) = Finset.univ := by
      ext ys; simp [IsSeqGoodTuple]
    rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_zero]
  | succ k ih =>
    let G_prev := Finset.univ.filter (fun ys : Fin k → Fin N => IsSeqGoodTuple A f ys)
    let G_curr := Finset.univ.filter (fun ys : Fin (k + 1) → Fin N => IsSeqGoodTuple A f ys)
    have hpart : G_curr.card = ∑ ys ∈ G_prev,
        (G_curr.filter (fun zs => (fun i : Fin k => zs i.castSucc) = ys)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext zs
        simp only [Finset.mem_biUnion, Finset.mem_filter, G_curr, G_prev, Finset.mem_univ, true_and]
        constructor
        · intro hgood
          refine ⟨fun i => zs i.castSucc, fun j => ?_, hgood, rfl⟩
          exact ⟨(hgood j.castSucc).1, fun i hij => (hgood j.castSucc).2 i.castSucc hij⟩
        · rintro ⟨_, _, hgood, _⟩
          exact hgood
      · intro y₁ _ y₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro zs hz₁ hz₂
        exact hne ((Finset.mem_filter.mp hz₁).2.symm.trans (Finset.mem_filter.mp hz₂).2)
    have hfib : ∀ ys ∈ G_prev,
        m - k * (T + 1) ≤ (G_curr.filter (fun zs => (fun i : Fin k => zs i.castSucc) = ys)).card := by
      intro ys hys
      have hys_good : IsSeqGoodTuple A f ys := (Finset.mem_filter.mp hys).2
      let RevPrev : Finset (Fin N) := (Finset.univ : Finset (Fin k)).biUnion (fun i => (A (ys i)).revealed f)
      have hrev_card : RevPrev.card ≤ k * (T + 1) := by
        calc RevPrev.card
            ≤ ∑ i : Fin k, ((A (ys i)).revealed f).card := Finset.card_biUnion_le
          _ ≤ ∑ _i : Fin k, (T + 1) :=
              Finset.sum_le_sum fun i _ => InverterTree.card_revealed_le f (A (ys i))
          _ = k * (T + 1) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      let Avail := invertedImageSet A f \ RevPrev
      have havail_card : m - k * (T + 1) ≤ Avail.card := by
        have h1 : (invertedImageSet A f).card - RevPrev.card ≤ Avail.card :=
          Finset.le_card_sdiff RevPrev (invertedImageSet A f)
        omega
      refine havail_card.trans ?_
      refine Finset.card_le_card_of_injOn
        (fun y => fun i : Fin (k + 1) => if h : i.val < k then ys ⟨i.val, h⟩ else y) ?_ ?_
      · intro y hy
        rcases Finset.mem_sdiff.mp hy with ⟨hy_inv, hy_not_rev⟩
        have hy_eval : f ((A y).eval f) = y := (Finset.mem_filter.mp hy_inv).2
        let zs : Fin (k + 1) → Fin N := fun i => if h : i.val < k then ys ⟨i.val, h⟩ else y
        have hpref : (fun i : Fin k => zs i.castSucc) = ys := by
          funext i
          have hi : i.castSucc.val < k := i.isLt
          simp only [zs, hi, ↓reduceDIte]
          rfl
        have hlast : zs (Fin.last k) = y := by
          have hnot : ¬ ((Fin.last k).val < k) := by simp
          simp only [zs, hnot, ↓reduceDIte]
        have hgood_zs : IsSeqGoodTuple A f zs := by
          intro j
          by_cases hj : j.val < k
          · have hzj : zs j = ys ⟨j.val, hj⟩ := by simp [zs, hj]
            rw [hzj]
            refine ⟨(hys_good ⟨j.val, hj⟩).1, fun i hij => ?_⟩
            have hi : i.val < k := lt_trans hij hj
            have hzi : zs i = ys ⟨i.val, hi⟩ := by simp [zs, hi]
            rw [hzi]
            exact (hys_good ⟨j.val, hj⟩).2 ⟨i.val, hi⟩ hij
          · have hj_eq : j = Fin.last k := Fin.ext (by simp only [Fin.val_last]; omega)
            rw [hj_eq, hlast]
            refine ⟨InverterTree.mem_revealed_of_eval_eq f (A y) hy_eval, fun i hij => ?_⟩
            have hi : i.val < k := by simp only [Fin.lt_def, Fin.val_last] at hij; exact hij
            have hzi : zs i = ys ⟨i.val, hi⟩ := by simp [zs, hi]
            rw [hzi]
            intro hmem
            exact hy_not_rev (Finset.mem_biUnion.mpr ⟨⟨i.val, hi⟩, Finset.mem_univ _, hmem⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood_zs⟩, hpref⟩
      · intro y₁ _ y₂ _ heq
        have h := congrFun heq (Fin.last k)
        have hnot : ¬ ((Fin.last k).val < k) := by simp
        simpa [hnot] using h
    rw [Finset.prod_range_succ, hpart]
    calc (∏ i ∈ Finset.range k, (m - i * (T + 1))) * (m - k * (T + 1))
        ≤ G_prev.card * (m - k * (T + 1)) := Nat.mul_le_mul_right _ ih
      _ = ∑ _ys ∈ G_prev, (m - k * (T + 1)) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ ys ∈ G_prev, (G_curr.filter (fun zs => (fun i : Fin k => zs i.castSucc) = ys)).card :=
          Finset.sum_le_sum hfib

/-- Every `IsSeqGoodTuple A f ys` is necessarily injective (`ys i ≠ ys j` for `i ≠ j`). -/
theorem IsSeqGoodTuple.injective {N T k : ℕ} {A : Fin N → InverterTree N T}
    {f : Fin N → Fin N} {ys : Fin k → Fin N} (h : IsSeqGoodTuple A f ys) :
    Function.Injective ys := by
  intro i j hij
  by_contra hne
  wlog hlt : i < j generalizing i j
  · exact this hij.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  have h1 := (h i).1
  have h2 := (h j).2 i hlt
  rw [← hij] at h2
  exact h2 h1

/-- Exact count of injective `k`-tuples `Fin k → Fin N` equals `∏ i ∈ range k, (N - i)`. -/
theorem card_injective_tuples (N : ℕ) :
    ∀ k : ℕ, (Finset.univ.filter (fun ys : Fin k → Fin N => Function.Injective ys)).card =
      ∏ i ∈ Finset.range k, (N - i) := by
  intro k
  induction k with
  | zero =>
    have hall : (Finset.univ.filter (fun ys : Fin 0 → Fin N => Function.Injective ys)) = Finset.univ := by
      ext ys; simp [Function.Injective]
    rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_zero,
      Finset.prod_range_zero]
  | succ k ih =>
    let I_prev := Finset.univ.filter (fun ys : Fin k → Fin N => Function.Injective ys)
    let I_curr := Finset.univ.filter (fun ys : Fin (k + 1) → Fin N => Function.Injective ys)
    have hpart : I_curr.card = ∑ ys ∈ I_prev,
        (I_curr.filter (fun zs => (fun i : Fin k => zs i.castSucc) = ys)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext zs
        simp only [Finset.mem_biUnion, Finset.mem_filter, I_curr, I_prev, Finset.mem_univ, true_and]
        constructor
        · intro hzinj
          refine ⟨fun i => zs i.castSucc, fun a b hab => ?_, hzinj, rfl⟩
          exact Fin.ext (by simpa using congrArg Fin.val (hzinj hab))
        · rintro ⟨_, _, hzinj, _⟩
          exact hzinj
      · intro y₁ _ y₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro zs hz₁ hz₂
        exact hne ((Finset.mem_filter.mp hz₁).2.symm.trans (Finset.mem_filter.mp hz₂).2)
    have hfib : ∀ ys ∈ I_prev,
        (I_curr.filter (fun zs => (fun i : Fin k => zs i.castSucc) = ys)).card = N - k := by
      intro ys hys
      have hys_inj : Function.Injective ys := (Finset.mem_filter.mp hys).2
      let imY := (Finset.univ : Finset (Fin k)).image ys
      have him_card : imY.card = k := by
        rw [Finset.card_image_of_injective _ hys_inj, Finset.card_univ, Fintype.card_fin]
      have hbij : (I_curr.filter (fun zs => (fun i : Fin k => zs i.castSucc) = ys)).card =
          (Finset.univ \ imY).card := by
        refine Finset.card_bij (fun zs _ => zs (Fin.last k)) ?_ ?_ ?_
        · intro zs hzs
          rcases Finset.mem_filter.mp hzs with ⟨hzI, hzpref⟩
          have hzinj := (Finset.mem_filter.mp hzI).2
          rw [Finset.mem_sdiff, Finset.mem_image]
          refine ⟨Finset.mem_univ _, ?_⟩
          rintro ⟨i, _, hi⟩
          have heq : zs i.castSucc = zs (Fin.last k) := (congrFun hzpref i).trans hi
          have hval := congrArg Fin.val (hzinj heq)
          simp only [Fin.val_castSucc, Fin.val_last] at hval
          omega
        · intro z₁ hz₁ z₂ hz₂ hlast
          have h1 := (Finset.mem_filter.mp hz₁).2
          have h2 := (Finset.mem_filter.mp hz₂).2
          funext i
          refine Fin.lastCases hlast (fun j => ?_) i
          exact (congrFun h1 j).trans (congrFun h2 j).symm
        · intro v hv
          have hv_not : v ∉ imY := (Finset.mem_sdiff.mp hv).2
          let zs : Fin (k + 1) → Fin N := fun i => if h : i.val < k then ys ⟨i.val, h⟩ else v
          have hpref : (fun i : Fin k => zs i.castSucc) = ys := by
            funext i
            have hi : i.castSucc.val < k := i.isLt
            simp only [zs, hi, ↓reduceDIte]
            rfl
          have hlast : zs (Fin.last k) = v := by
            have hnot : ¬ ((Fin.last k).val < k) := by simp
            simp only [zs, hnot, ↓reduceDIte]
          have hzinj : Function.Injective zs := by
            intro a b hab
            by_cases ha : a.val < k <;> by_cases hb : b.val < k
            · simp only [zs, ha, hb, ↓reduceDIte] at hab
              exact Fin.ext (by simpa using congrArg Fin.val (hys_inj hab))
            · simp only [zs, ha, hb, ↓reduceDIte] at hab
              exfalso; exact hv_not (Finset.mem_image.mpr ⟨⟨a.val, ha⟩, Finset.mem_univ _, hab⟩)
            · simp only [zs, ha, hb, ↓reduceDIte] at hab
              exfalso; exact hv_not (Finset.mem_image.mpr ⟨⟨b.val, hb⟩, Finset.mem_univ _, hab.symm⟩)
            · exact Fin.ext (by omega)
          exact ⟨zs, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzinj⟩, hpref⟩,
            hlast⟩
      rw [hbij, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, him_card]
    rw [hpart, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, ih, Finset.prod_range_succ]

/-- **Yao (1990) Exact Fixed-Advice Permutation Inversion Bound (`≤ 1 / k!`):**
For ANY fixed deterministic `T`-query algorithm `A : Fin N → InverterTree N T`, ANY threshold
`m ≤ N`, and ANY `k : ℕ` with `2 * k * (T + 1) ≤ m`, the number of permutations
`π : Equiv.Perm (Fin N)` on which `A` inverts at least `m` targets satisfies
`|GoodPerms| * k! ≤ N!`. -/
theorem yao90_fixed_advice_perm_inversion_bound {N T m k : ℕ}
    (A : Fin N → InverterTree N T) (hmN : m ≤ N) (hk : 2 * k * (T + 1) ≤ m) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin N) =>
      m ≤ (invertedImageSet A (fun x => π x)).card)).card * Nat.factorial k ≤
      Nat.factorial N := by
  let GoodPerms := Finset.univ.filter (fun π : Equiv.Perm (Fin N) =>
    m ≤ (invertedImageSet A (fun x => π x)).card)
  let InjTuples := Finset.univ.filter (fun ys : Fin k → Fin N => Function.Injective ys)
  have hk2 : 2 * (k * (T + 1)) ≤ m := by linarith
  -- Double-count `{(π, ys) | IsSeqGoodTuple A π ys}`:
  have hdouble_lb :
      GoodPerms.card * (∏ i ∈ Finset.range k, (m - i * (T + 1))) ≤
        ∑ ys ∈ InjTuples,
          (Finset.univ.filter (fun π : Equiv.Perm (Fin N) =>
            IsSeqGoodTuple A (fun x => π x) ys)).card := by
    calc GoodPerms.card * (∏ i ∈ Finset.range k, (m - i * (T + 1)))
        = ∑ _π ∈ GoodPerms, (∏ i ∈ Finset.range k, (m - i * (T + 1))) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ π ∈ GoodPerms,
            (Finset.univ.filter (fun ys : Fin k → Fin N =>
              IsSeqGoodTuple A (fun x => π x) ys)).card := by
          refine Finset.sum_le_sum fun π hπ => ?_
          exact seqGoodTuple_count_lb A (fun x => π x) (Finset.mem_filter.mp hπ).2 k
      _ ≤ ∑ π : Equiv.Perm (Fin N),
            (Finset.univ.filter (fun ys : Fin k → Fin N =>
              IsSeqGoodTuple A (fun x => π x) ys)).card :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ = ∑ π : Equiv.Perm (Fin N), ∑ ys ∈ InjTuples,
            if IsSeqGoodTuple A (fun x => π x) ys then 1 else 0 := by
          refine Finset.sum_congr rfl fun π _ => ?_
          rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
          congr 1
          ext ys
          simp only [InjTuples, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => ⟨h.injective, h⟩, fun h => h.2⟩
      _ = ∑ ys ∈ InjTuples, ∑ π : Equiv.Perm (Fin N),
            if IsSeqGoodTuple A (fun x => π x) ys then 1 else 0 := Finset.sum_comm
      _ = ∑ ys ∈ InjTuples,
            (Finset.univ.filter (fun π : Equiv.Perm (Fin N) =>
              IsSeqGoodTuple A (fun x => π x) ys)).card := by
          refine Finset.sum_congr rfl fun ys _ => ?_
          rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
  -- Apply `yao90_perm_k_phase_sequential_hit_bound` to each `ys ∈ InjTuples` at `ρ = PartialInj.empty N`:
  have hEmpty_ext : (PartialInj.empty N).extPerms = Finset.univ := by
    ext π; simp [PartialInj.extPerms, PartialInj.empty]
  have hEmpty_rem : (PartialInj.empty N).rem = N := by
    simp [PartialInj.rem, PartialInj.dom, PartialInj.empty]
  have hEmpty_im : (PartialInj.empty N).im = ∅ := by
    ext y; simp [PartialInj.im, PartialInj.empty]
  have hdouble_ub :
      (∑ ys ∈ InjTuples,
        ((Finset.univ.filter (fun π : Equiv.Perm (Fin N) =>
          IsSeqGoodTuple A (fun x => π x) ys)).card : ℝ)) ≤
      ((∏ i ∈ Finset.range k, (N - i) : ℕ) : ℝ) *
        ((∏ j ∈ Finset.range k, ((T + 1 : ℕ) : ℝ) / ((N - j * (T + 1) : ℕ) : ℝ)) *
          (Nat.factorial N : ℝ)) := by
    have hterm : ∀ ys ∈ InjTuples,
        ((Finset.univ.filter (fun π : Equiv.Perm (Fin N) =>
          IsSeqGoodTuple A (fun x => π x) ys)).card : ℝ) ≤
        (∏ j ∈ Finset.range k, ((T + 1 : ℕ) : ℝ) / ((N - j * (T + 1) : ℕ) : ℝ)) *
          (Nat.factorial N : ℝ) := by
      intro ys hys
      have h := yao90_perm_k_phase_sequential_hit_bound A k (PartialInj.empty N) ys
        (Finset.mem_filter.mp hys).2 (fun j => by simp [hEmpty_im])
        (by rw [hEmpty_rem]; omega)
      simpa [hEmpty_ext, hEmpty_rem] using h
    calc (∑ ys ∈ InjTuples,
            ((Finset.univ.filter (fun π : Equiv.Perm (Fin N) =>
              IsSeqGoodTuple A (fun x => π x) ys)).card : ℝ))
        ≤ ∑ _ys ∈ InjTuples,
            (∏ j ∈ Finset.range k, ((T + 1 : ℕ) : ℝ) / ((N - j * (T + 1) : ℕ) : ℝ)) *
              (Nat.factorial N : ℝ) := Finset.sum_le_sum hterm
      _ = (InjTuples.card : ℝ) *
            ((∏ j ∈ Finset.range k, ((T + 1 : ℕ) : ℝ) / ((N - j * (T + 1) : ℕ) : ℝ)) *
              (Nat.factorial N : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((∏ i ∈ Finset.range k, (N - i) : ℕ) : ℝ) *
            ((∏ j ∈ Finset.range k, ((T + 1 : ℕ) : ℝ) / ((N - j * (T + 1) : ℕ) : ℝ)) *
              (Nat.factorial N : ℝ)) := by rw [card_injective_tuples]
  -- Now compare factor-by-factor for each `i < k`:
  -- `((N - i) * (T + 1) / (N - i (T + 1))) * (k - i) ≤ (m - i (T + 1))`!
  -- Indeed: `N - i ≤ N ≤ 2 * (N - i (T + 1))`, and `2 * (k - i) * (T + 1) ≤ m - i * (T + 1)`!
  have hprod_cmp :
      (∏ i ∈ Finset.range k,
        (((N - i : ℕ) : ℝ) * (((T + 1 : ℕ) : ℝ) / ((N - i * (T + 1) : ℕ) : ℝ)) *
          ((k - i : ℕ) : ℝ))) ≤
      ∏ i ∈ Finset.range k, ((m - i * (T + 1) : ℕ) : ℝ) := by
    have hpt : ∀ i ∈ Finset.range k,
        (((N - i : ℕ) : ℝ) * (((T + 1 : ℕ) : ℝ) / ((N - i * (T + 1) : ℕ) : ℝ)) *
          ((k - i : ℕ) : ℝ)) ≤
        ((m - i * (T + 1) : ℕ) : ℝ) := by
      intro i hi
      have hik : i < k := Finset.mem_range.mp hi
      have hden_pos : 0 < N - i * (T + 1) := by
        have h1 : i * (T + 1) < k * (T + 1) := Nat.mul_lt_mul_of_pos_right hik (Nat.succ_pos T)
        omega
      have hratio1 : ((N - i : ℕ) : ℝ) ≤ 2 * ((N - i * (T + 1) : ℕ) : ℝ) := by
        have h1 : 2 * (i * (T + 1)) ≤ N := by
          have : i * (T + 1) ≤ k * (T + 1) := Nat.mul_le_mul_right _ hik.le
          omega
        exact_mod_cast (show N - i ≤ 2 * (N - i * (T + 1)) by omega)
      have hratio2 : 2 * ((k - i : ℕ) : ℝ) * ((T + 1 : ℕ) : ℝ) ≤ ((m - i * (T + 1) : ℕ) : ℝ) := by
        have h1 : 2 * (k - i) * (T + 1) = 2 * k * (T + 1) - 2 * (i * (T + 1)) := by
          have hki : (k - i) + i = k := Nat.sub_add_cancel hik.le
          have hmul : (k - i) * (T + 1) + i * (T + 1) = k * (T + 1) := by
            calc (k - i) * (T + 1) + i * (T + 1) = ((k - i) + i) * (T + 1) := by ring
              _ = k * (T + 1) := by rw [hki]
          have h2a : 2 * (k - i) * (T + 1) = 2 * ((k - i) * (T + 1)) := by ring
          have h2b : 2 * k * (T + 1) = 2 * (k * (T + 1)) := by ring
          omega
        exact_mod_cast (show 2 * (k - i) * (T + 1) ≤ m - i * (T + 1) by omega)
      have hden_pos_r : (0 : ℝ) < ((N - i * (T + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr hden_pos
      have h1 : ((N - i : ℕ) : ℝ) / ((N - i * (T + 1) : ℕ) : ℝ) ≤ 2 :=
        (div_le_iff₀ hden_pos_r).mpr hratio1
      have hmul := mul_le_mul_of_nonneg_right h1
        (mul_nonneg (Nat.cast_nonneg (T + 1)) (Nat.cast_nonneg (k - i)))
      have hrew : ((N - i : ℕ) : ℝ) * (((T + 1 : ℕ) : ℝ) / ((N - i * (T + 1) : ℕ) : ℝ)) *
          ((k - i : ℕ) : ℝ) =
          (((N - i : ℕ) : ℝ) / ((N - i * (T + 1) : ℕ) : ℝ)) *
            (((T + 1 : ℕ) : ℝ) * ((k - i : ℕ) : ℝ)) := by ring
      linarith
    have haux : ∀ r ≤ k,
        (∏ i ∈ Finset.range r,
          (((N - i : ℕ) : ℝ) * (((T + 1 : ℕ) : ℝ) / ((N - i * (T + 1) : ℕ) : ℝ)) *
            ((k - i : ℕ) : ℝ))) ≤
        ∏ i ∈ Finset.range r, ((m - i * (T + 1) : ℕ) : ℝ) := by
      intro r
      induction r with
      | zero => intro _; simp
      | succ r ihr =>
        intro hrk
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        exact mul_le_mul (ihr (by omega)) (hpt r (Finset.mem_range.mpr (by omega)))
          (by positivity) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
    exact haux k (le_refl k)
  -- Product of `(k - i)` for `i ∈ range k` equals `k!`:
  have hprod_fac : (∏ i ∈ Finset.range k, ((k - i : ℕ) : ℝ)) = (Nat.factorial k : ℝ) := by
    have hnat : ∀ n : ℕ, ∏ i ∈ Finset.range n, (n - i) = Nat.factorial n := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [Finset.prod_range_succ']
        simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, ihn, Nat.factorial_succ, mul_comm]
    have h1 : (∏ i ∈ Finset.range k, ((k - i : ℕ) : ℝ)) =
        ((∏ i ∈ Finset.range k, (k - i) : ℕ) : ℝ) := by push_cast; rfl
    rw [h1, hnat k]
  -- Positivity of `∏_{i < k} (m - i * (T + 1))`:
  have hden_pos : (0 : ℝ) < ((∏ i ∈ Finset.range k, (m - i * (T + 1)) : ℕ) : ℝ) := by
    refine Nat.cast_pos.mpr (Finset.prod_pos fun i hi => ?_)
    have hik : i < k := Finset.mem_range.mp hi
    have : i * (T + 1) < k * (T + 1) := Nat.mul_lt_mul_of_pos_right hik (Nat.succ_pos T)
    omega
  -- Combine `hdouble_lb`, `hdouble_ub`, and `hprod_cmp`:
  have hlb_r :
      (GoodPerms.card : ℝ) * ((∏ i ∈ Finset.range k, (m - i * (T + 1)) : ℕ) : ℝ) ≤
        ((∏ i ∈ Finset.range k, (N - i) : ℕ) : ℝ) *
          ((∏ j ∈ Finset.range k, ((T + 1 : ℕ) : ℝ) / ((N - j * (T + 1) : ℕ) : ℝ)) *
            (Nat.factorial N : ℝ)) := by
    have h1 : (GoodPerms.card : ℝ) * ((∏ i ∈ Finset.range k, (m - i * (T + 1)) : ℕ) : ℝ) ≤
        ∑ ys ∈ InjTuples,
          ((Finset.univ.filter (fun π : Equiv.Perm (Fin N) =>
            IsSeqGoodTuple A (fun x => π x) ys)).card : ℝ) := by
      exact_mod_cast hdouble_lb
    exact h1.trans hdouble_ub
  have hsplit_prod :
      (∏ i ∈ Finset.range k,
        (((N - i : ℕ) : ℝ) * (((T + 1 : ℕ) : ℝ) / ((N - i * (T + 1) : ℕ) : ℝ)) *
          ((k - i : ℕ) : ℝ))) =
      ((∏ i ∈ Finset.range k, (N - i) : ℕ) : ℝ) *
        (∏ j ∈ Finset.range k, ((T + 1 : ℕ) : ℝ) / ((N - j * (T + 1) : ℕ) : ℝ)) *
        (Nat.factorial k : ℝ) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hprod_fac]
    congr 2
    push_cast; rfl
  have hkey :
      (GoodPerms.card : ℝ) * (Nat.factorial k : ℝ) *
        ((∏ i ∈ Finset.range k, (m - i * (T + 1)) : ℕ) : ℝ) ≤
      (Nat.factorial N : ℝ) * ((∏ i ∈ Finset.range k, (m - i * (T + 1)) : ℕ) : ℝ) := by
    have h1 : (GoodPerms.card : ℝ) * ((∏ i ∈ Finset.range k, (m - i * (T + 1)) : ℕ) : ℝ) *
        (Nat.factorial k : ℝ) ≤
        ((∏ i ∈ Finset.range k, (N - i) : ℕ) : ℝ) *
          (∏ j ∈ Finset.range k, ((T + 1 : ℕ) : ℝ) / ((N - j * (T + 1) : ℕ) : ℝ)) *
          (Nat.factorial k : ℝ) * (Nat.factorial N : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hlb_r (Nat.cast_nonneg (Nat.factorial k))
      linarith
    have h2 : ((∏ i ∈ Finset.range k, (N - i) : ℕ) : ℝ) *
        (∏ j ∈ Finset.range k, ((T + 1 : ℕ) : ℝ) / ((N - j * (T + 1) : ℕ) : ℝ)) *
        (Nat.factorial k : ℝ) * (Nat.factorial N : ℝ) ≤
        ((∏ i ∈ Finset.range k, (m - i * (T + 1)) : ℕ) : ℝ) * (Nat.factorial N : ℝ) := by
      have hcmp' : ((∏ i ∈ Finset.range k, (N - i) : ℕ) : ℝ) *
          (∏ j ∈ Finset.range k, ((T + 1 : ℕ) : ℝ) / ((N - j * (T + 1) : ℕ) : ℝ)) *
          (Nat.factorial k : ℝ) ≤ ((∏ i ∈ Finset.range k, (m - i * (T + 1)) : ℕ) : ℝ) := by
        rw [← hsplit_prod]
        have hcast : (∏ i ∈ Finset.range k, ((m - i * (T + 1) : ℕ) : ℝ)) =
            ((∏ i ∈ Finset.range k, (m - i * (T + 1)) : ℕ) : ℝ) := by push_cast; rfl
        rwa [← hcast]
      exact mul_le_mul_of_nonneg_right hcmp' (Nat.cast_nonneg _)
    linarith
  have hfinal_r : (GoodPerms.card : ℝ) * (Nat.factorial k : ℝ) ≤ (Nat.factorial N : ℝ) :=
    le_of_mul_le_mul_right hkey hden_pos
  exact_mod_cast hfinal_r

/-- **Yao (1990) Non-Uniform `S`-Bit Advice Permutation Inversion Lower Bound (`δ · k! ≤ 2^S`):**
If a non-uniform inverter with `S` bits of advice (`A : Fin (2 ^ S) → Fin N → InverterTree N T`)
achieves at least `m` inverted targets on at least `δ * N!` permutations, then for EVERY `k` with
`2 * k * (T + 1) ≤ m` (`m ≤ N`), `δ * k! ≤ 2 ^ S`. -/
theorem yao90_nonuniform_perm_inversion_lb {N S T m k : ℕ}
    (A : Fin (2 ^ S) → Fin N → InverterTree N T) (hmN : m ≤ N) (hk : 2 * k * (T + 1) ≤ m)
    {δ : ℝ}
    (hsucc : δ * (Nat.factorial N : ℝ) ≤
      ((Finset.univ.filter (fun π : Equiv.Perm (Fin N) =>
        ∃ a : Fin (2 ^ S), m ≤ (invertedImageSet (A a) (fun x => π x)).card)).card : ℝ)) :
    δ * (Nat.factorial k : ℝ) ≤ ((2 ^ S : ℕ) : ℝ) := by
  let UnionGood := Finset.univ.filter (fun π : Equiv.Perm (Fin N) =>
    ∃ a : Fin (2 ^ S), m ≤ (invertedImageSet (A a) (fun x => π x)).card)
  have hunion_le : UnionGood.card ≤ ∑ a : Fin (2 ^ S),
      (Finset.univ.filter (fun π : Equiv.Perm (Fin N) =>
        m ≤ (invertedImageSet (A a) (fun x => π x)).card)).card := by
    have hsub : UnionGood ⊆ (Finset.univ : Finset (Fin (2 ^ S))).biUnion (fun a =>
        Finset.univ.filter (fun π : Equiv.Perm (Fin N) =>
          m ≤ (invertedImageSet (A a) (fun x => π x)).card)) := by
      intro π hπ
      rcases (Finset.mem_filter.mp hπ).2 with ⟨a, ha⟩
      exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hmul_nat : UnionGood.card * Nat.factorial k ≤ 2 ^ S * Nat.factorial N := by
    calc UnionGood.card * Nat.factorial k
        ≤ (∑ a : Fin (2 ^ S),
            (Finset.univ.filter (fun π : Equiv.Perm (Fin N) =>
              m ≤ (invertedImageSet (A a) (fun x => π x)).card)).card) * Nat.factorial k :=
          Nat.mul_le_mul_right _ hunion_le
      _ = ∑ a : Fin (2 ^ S),
            (Finset.univ.filter (fun π : Equiv.Perm (Fin N) =>
              m ≤ (invertedImageSet (A a) (fun x => π x)).card)).card * Nat.factorial k :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ _a : Fin (2 ^ S), Nat.factorial N :=
          Finset.sum_le_sum fun a _ => yao90_fixed_advice_perm_inversion_bound (A a) hmN hk
      _ = 2 ^ S * Nat.factorial N := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hmul_r : (UnionGood.card : ℝ) * (Nat.factorial k : ℝ) ≤
      ((2 ^ S : ℕ) : ℝ) * (Nat.factorial N : ℝ) := by exact_mod_cast hmul_nat
  have hfacN_pos : (0 : ℝ) < (Nat.factorial N : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have h1 : (δ * (Nat.factorial k : ℝ)) * (Nat.factorial N : ℝ) ≤
      ((2 ^ S : ℕ) : ℝ) * (Nat.factorial N : ℝ) := by
    have := mul_le_mul_of_nonneg_right hsucc (Nat.cast_nonneg (Nat.factorial k))
    linarith
  exact le_of_mul_le_mul_right h1 hfacN_pos

/-- Elementary factorial-vs-power bound: `2 ^ k ≤ k!` for all `k ≥ 4`. -/
theorem pow_two_le_factorial_of_ge_four : ∀ {k : ℕ}, 4 ≤ k → 2 ^ k ≤ Nat.factorial k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk4 : k = 3
    · subst hk4; decide
    · have hge : 4 ≤ k := by omega
      have hih := ih hge
      rw [pow_succ, Nat.factorial_succ, mul_comm (k + 1)]
      exact Nat.mul_le_mul hih (by omega)

/-- **Yao (1990) Exact Compression Constants (`k = 2 ⇒ ST ≥ εN/4`, `k ≥ 4 ⇒ ST ≥ εN/2`):**
From the compression inequality `S ≥ log₂(k!)` (or equivalently `2 ^ S ≥ k!`) under `ε N ≤ 2 k T`:
1. At `k = 2`: `log₂(2!) = 1 = k / 2`, yielding exact **`ε * N / 4 ≤ S * T`**.
2. For all `k ≥ 4`: `k! ≥ 2 ^ k` ⇒ `log₂(k!) ≥ k`, yielding exact **`ε * N / 2 ≤ S * T`**.
3. Sharpness at `k = 3`: `3! = 6 < 8 = 2 ^ 3` (`log₂(3!) < 3` in `ℝ`), whereas for integer
   advice `S : ℕ`, `2 ^ S ≥ 3! = 6` already forces `S ≥ 3` (`2 ^ 2 = 4 < 6`). -/
theorem yao90_exact_compression_constants :
    -- (1) `k = 2 ⇒ ST ≥ ε N / 4`:
    (∀ {S T ε N : ℝ}, 0 ≤ T → Real.logb 2 (Nat.factorial 2 : ℝ) ≤ S →
      ε * N ≤ 2 * 2 * T → ε * N / 4 ≤ S * T) ∧
    -- (2) `k ≥ 4 ⇒ ST ≥ ε N / 2`:
    (∀ {k : ℕ}, 4 ≤ k → ∀ {S T ε N : ℝ}, 0 ≤ T → Real.logb 2 (Nat.factorial k : ℝ) ≤ S →
      ε * N ≤ 2 * (k : ℝ) * T → ε * N / 2 ≤ S * T) ∧
    -- (3) `k = 3` sharpness (`3! < 2 ^ 3` in `ℝ`, yet integer `2 ^ S ≥ 3!` forces `S ≥ 3`):
    (Nat.factorial 3 < 2 ^ 3 ∧ ∀ S : ℕ, Nat.factorial 3 ≤ 2 ^ S → 3 ≤ S) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S T ε N hT hS hbound
    have hlog2 : Real.logb 2 (Nat.factorial 2 : ℝ) = 1 := by
      simp [Nat.factorial]
    rw [hlog2] at hS
    nlinarith
  · intro k hk S T ε N hT hS hbound
    have hpow : ((2 ^ k : ℕ) : ℝ) ≤ (Nat.factorial k : ℝ) := by
      exact_mod_cast pow_two_le_factorial_of_ge_four hk
    have hk_le : (k : ℝ) ≤ Real.logb 2 (Nat.factorial k : ℝ) := by
      have h1 : Real.logb 2 ((2 ^ k : ℕ) : ℝ) ≤ Real.logb 2 (Nat.factorial k : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
      have h2 : Real.logb 2 ((2 ^ k : ℕ) : ℝ) = (k : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
          mul_one]
      linarith
    have hSk : (k : ℝ) ≤ S := hk_le.trans hS
    nlinarith
  · refine ⟨by decide, fun S hS => ?_⟩
    by_contra hlt
    have hle : S ≤ 2 := by omega
    have : 2 ^ S ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) hle
    have : Nat.factorial 3 = 6 := by decide
    omega

end Yao90PermutationLB

/-! ## Section 3: De–Trevisan–Tulsiani (2010) Random-Function & PRG Non-Uniform Tradeoffs -/

section DTT10RandomFunctionAndPRG

/-- Partial function `Fin N → Option (Fin N)` (no injectivity constraint), for uniform functions
`f : Fin N → Fin N`. -/
abbrev PartialFn (N : ℕ) := Fin N → Option (Fin N)

/-- Domain of a partial function `ρ : PartialFn N`. -/
def PartialFn.dom {N : ℕ} (ρ : PartialFn N) : Finset (Fin N) :=
  Finset.univ.filter (fun x => (ρ x).isSome)

/-- Functions `f : Fin N → Fin N` extending `ρ`. -/
def PartialFn.extFns {N : ℕ} (ρ : PartialFn N) : Finset (Fin N → Fin N) :=
  Finset.univ.filter (fun f : Fin N → Fin N => ∀ x y, ρ x = some y → f x = y)

/-- Update `ρ` at `x₀` to `some v`. -/
def PartialFn.set {N : ℕ} (ρ : PartialFn N) (x₀ v : Fin N) : PartialFn N :=
  fun x => if x = x₀ then some v else ρ x

/-- Exact extension count for `PartialFn`: `|extFns ρ| = N ^ (N - |dom ρ|)`. -/
theorem card_extFns {N : ℕ} :
    ∀ (m : ℕ) (ρ : PartialFn N), N - ρ.dom.card = m → ρ.extFns.card = N ^ m := by
  intro m
  induction m with
  | zero =>
    intro ρ hrem
    have hdom_all : ρ.dom = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Fintype.card_fin]
      have hle : ρ.dom.card ≤ N := by simpa [Fintype.card_fin] using Finset.card_le_univ ρ.dom
      omega
    have htotal : ∀ x : Fin N, ∃ y : Fin N, ρ x = some y := fun x => by
      have hx : x ∈ ρ.dom := by rw [hdom_all]; exact Finset.mem_univ x
      exact Option.isSome_iff_exists.mp (Finset.mem_filter.mp hx).2
    let f₀ : Fin N → Fin N := fun x => Classical.choose (htotal x)
    have hf₀ : ∀ x, ρ x = some (f₀ x) := fun x => Classical.choose_spec (htotal x)
    have hsing : ρ.extFns = {f₀} := by
      ext f
      simp only [PartialFn.extFns, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hf; funext x; exact hf x (f₀ x) (hf₀ x)
      · rintro rfl x y hxy
        exact Option.some.inj (hxy.symm.trans (hf₀ x)) |>.symm
    rw [hsing, Finset.card_singleton, pow_zero]
  | succ m ih =>
    intro ρ hrem
    have hdom_lt : ρ.dom.card < N := by
      have hle : ρ.dom.card ≤ N := by simpa [Fintype.card_fin] using Finset.card_le_univ ρ.dom
      omega
    have hex_un : (Finset.univ \ ρ.dom).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hcard := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hempty)
      rw [Finset.card_univ, Fintype.card_fin] at hcard
      omega
    rcases hex_un with ⟨x₀, hx₀_sdiff⟩
    have hx₀_not : x₀ ∉ ρ.dom := (Finset.mem_sdiff.mp hx₀_sdiff).2
    have hx₀ : ρ x₀ = none := by
      cases h : ρ x₀ with
      | none => rfl
      | some y => exfalso; exact hx₀_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h]⟩)
    have hpart : ρ.extFns.card = ∑ v : Fin N, (ρ.extFns.filter (fun f => f x₀ = v)).card :=
      Finset.card_eq_sum_card_fiberwise (f := fun f : Fin N → Fin N => f x₀)
        (s := ρ.extFns) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    have hterm : ∀ v : Fin N, (ρ.extFns.filter (fun f => f x₀ = v)).card = N ^ m := by
      intro v
      have hfilt : ρ.extFns.filter (fun f => f x₀ = v) = (ρ.set x₀ v).extFns := by
        ext f
        unfold PartialFn.extFns PartialFn.set
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hρ, hv⟩ x y hxy
          by_cases h : x = x₀
          · simp only [h, ↓reduceIte] at hxy
            rw [h, ← Option.some.inj hxy, hv]
          · simp only [h, ↓reduceIte] at hxy
            exact hρ x y hxy
        · intro hext
          refine ⟨fun x y hxy => ?_, hext x₀ v (by simp)⟩
          have hne : x ≠ x₀ := fun h => by rw [h, hx₀] at hxy; simp at hxy
          exact hext x y (by simp [hne, hxy])
      have hdom_set : (ρ.set x₀ v).dom = insert x₀ ρ.dom := by
        ext x
        unfold PartialFn.dom PartialFn.set
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases h : x = x₀ <;> simp [h]
      rw [hfilt]
      exact ih (ρ.set x₀ v) (by rw [hdom_set, Finset.card_insert_of_notMem hx₀_not]; omega)
    rw [hpart, Finset.sum_congr rfl (fun v _ => hterm v), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, pow_succ']

/-- Helper (Leaf Averaging for Uniform Random Functions `f : Fin N → Fin N`). -/
theorem func_tree_leaf_avg {N : ℕ} (hN : 0 < N) (B : Finset (Fin N))
    (P : (Fin N → Fin N) → Prop) [DecidablePred P] {α : ℝ} (hα : 0 ≤ α) :
    ∀ {T : ℕ} (t : InverterTree N T) (ρ : PartialFn N),
      (∀ x v, ρ x = some v → v ∉ B) →
      (∀ ρ' : PartialFn N,
        (∀ x y, ρ x = some y → ρ' x = some y) →
        (∀ x v, ρ' x = some v → v ∉ B) →
        ((ρ'.extFns.filter P).card : ℝ) ≤ α * ((N ^ (N - ρ'.dom.card) : ℕ) : ℝ)) →
      ((ρ.extFns.filter (fun f => Disjoint B (t.revealed f) ∧ P f)).card : ℝ) ≤
        α * ((N ^ (N - ρ.dom.card) : ℕ) : ℝ) := by
  intro T t
  induction t with
  | output x =>
    intro ρ _ hleaf
    cases hρx : ρ x with
    | some v =>
      have hsub : ρ.extFns.filter (fun f =>
          Disjoint B ((InverterTree.output x).revealed f) ∧ P f) ⊆ ρ.extFns.filter P :=
        fun f hf => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1, (Finset.mem_filter.mp hf).2.2⟩
      exact (show _ ≤ _ from by exact_mod_cast Finset.card_le_card hsub).trans
        (hleaf ρ (fun _ _ h => h) (by assumption))
    | none =>
      let S := ρ.extFns.filter (fun f => Disjoint B ((InverterTree.output x).revealed f) ∧ P f)
      have hpart : S.card = ∑ v ∈ Finset.univ \ B, (S.filter (fun f => f x = v)).card :=
        Finset.card_eq_sum_card_fiberwise (f := fun f : Fin N → Fin N => f x)
          (s := S) (t := Finset.univ \ B) (fun f hf => by
            rcases Finset.mem_filter.mp hf with ⟨_, hdis, _⟩
            rw [Finset.mem_coe, Finset.mem_sdiff]
            exact ⟨Finset.mem_univ _, fun hB =>
              Finset.disjoint_left.mp hdis hB (by simp [InverterTree.revealed])⟩)
      have hxnot : x ∉ ρ.dom := by simp [PartialFn.dom, hρx]
      have hdom_lt : ρ.dom.card < N := by
        have hsub : ρ.dom ⊂ Finset.univ :=
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h => hxnot (h ▸ Finset.mem_univ x)⟩
        simpa [Fintype.card_fin] using Finset.card_lt_card hsub
      have hterm : ∀ v ∈ Finset.univ \ B,
          ((S.filter (fun f => f x = v)).card : ℝ) ≤ α * ((N ^ (N - ρ.dom.card - 1) : ℕ) : ℝ) := by
        intro v hv
        have hvB : v ∉ B := (Finset.mem_sdiff.mp hv).2
        let ρ' := ρ.set x v
        have hsub : S.filter (fun f => f x = v) ⊆ ρ'.extFns.filter P := by
          intro f hf
          rcases Finset.mem_filter.mp hf with ⟨hfS, hfx⟩
          rcases Finset.mem_filter.mp hfS with ⟨hfρ, _, hP⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z w hzw => ?_⟩, hP⟩
          by_cases hzx : z = x
          · simp only [ρ', PartialFn.set, hzx, ↓reduceIte] at hzw
            rw [hzx, ← Option.some.inj hzw, hfx]
          · simp only [ρ', PartialFn.set, hzx, ↓reduceIte] at hzw
            exact (Finset.mem_filter.mp hfρ).2 z w hzw
        have hdom_set : ρ'.dom.card = ρ.dom.card + 1 := by
          have : ρ'.dom = insert x ρ.dom := by
            ext z; simp only [ρ', PartialFn.dom, PartialFn.set, Finset.mem_filter,
              Finset.mem_univ, true_and, Finset.mem_insert]
            by_cases h : z = x <;> simp [h]
          rw [this, Finset.card_insert_of_notMem hxnot]
        have hleaf' := hleaf ρ'
          (fun z w hzw => by
            have hne : z ≠ x := fun h => by rw [h, hρx] at hzw; simp at hzw
            simp [ρ', PartialFn.set, hne, hzw])
          (fun z w hzw => by
            by_cases hzx : z = x
            · simp only [ρ', PartialFn.set, hzx, ↓reduceIte] at hzw
              rw [← Option.some.inj hzw]; exact hvB
            · simp only [ρ', PartialFn.set, hzx, ↓reduceIte] at hzw
              exact ‹∀ x v, ρ x = some v → v ∉ B› z w hzw)
        have hsub_eq : N - ρ'.dom.card = N - ρ.dom.card - 1 := by omega
        calc ((S.filter (fun f => f x = v)).card : ℝ)
            ≤ ((ρ'.extFns.filter P).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
          _ ≤ α * ((N ^ (N - ρ'.dom.card) : ℕ) : ℝ) := hleaf'
          _ = α * ((N ^ (N - ρ.dom.card - 1) : ℕ) : ℝ) := by rw [hsub_eq]
      have hcard_le : ((Finset.univ \ B).card : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (show (Finset.univ \ B).card ≤ N by
          simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ \ B))
      calc (S.card : ℝ)
          = ∑ v ∈ Finset.univ \ B, ((S.filter (fun f => f x = v)).card : ℝ) := by
            rw [hpart]; push_cast; rfl
        _ ≤ ∑ _v ∈ Finset.univ \ B, α * ((N ^ (N - ρ.dom.card - 1) : ℕ) : ℝ) :=
            Finset.sum_le_sum hterm
        _ = ((Finset.univ \ B).card : ℝ) * (α * ((N ^ (N - ρ.dom.card - 1) : ℕ) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) * (α * ((N ^ (N - ρ.dom.card - 1) : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = α * ((N ^ (N - ρ.dom.card) : ℕ) : ℝ) := by
            have hpow : N * N ^ (N - ρ.dom.card - 1) = N ^ (N - ρ.dom.card) := by
              rw [← pow_succ', Nat.sub_add_cancel (by omega)]
            have hpow_r : (N : ℝ) * ((N ^ (N - ρ.dom.card - 1) : ℕ) : ℝ) =
                ((N ^ (N - ρ.dom.card) : ℕ) : ℝ) := by exact_mod_cast hpow
            linarith [show (N : ℝ) * (α * ((N ^ (N - ρ.dom.card - 1) : ℕ) : ℝ)) =
              α * ((N : ℝ) * ((N ^ (N - ρ.dom.card - 1) : ℕ) : ℝ)) by ring,
              congrArg (α * ·) hpow_r]
  | @query q x next ih =>
    intro ρ hnotB hleaf
    cases hρx : ρ x with
    | some v =>
      have hv_not_B : v ∉ B := hnotB x v hρx
      have heq : ρ.extFns.filter (fun f =>
            Disjoint B ((InverterTree.query x next).revealed f) ∧ P f) =
          ρ.extFns.filter (fun f => Disjoint B ((next v).revealed f) ∧ P f) := by
        ext f
        simp only [Finset.mem_filter, InverterTree.revealed]
        constructor
        · rintro ⟨hfρ, hdis, hP⟩
          have hfx : f x = v := (Finset.mem_filter.mp hfρ).2 x v hρx
          rw [hfx] at hdis
          exact ⟨hfρ, (Finset.disjoint_insert_right.mp hdis).2, hP⟩
        · rintro ⟨hfρ, hdis, hP⟩
          have hfx : f x = v := (Finset.mem_filter.mp hfρ).2 x v hρx
          rw [hfx]
          exact ⟨hfρ, Finset.disjoint_insert_right.mpr ⟨hv_not_B, hdis⟩, hP⟩
      rw [heq]
      exact ih v ρ hnotB hleaf
    | none =>
      let S := ρ.extFns.filter (fun f =>
        Disjoint B ((InverterTree.query x next).revealed f) ∧ P f)
      have hpart : S.card = ∑ v ∈ Finset.univ \ B, (S.filter (fun f => f x = v)).card :=
        Finset.card_eq_sum_card_fiberwise (f := fun f : Fin N → Fin N => f x)
          (s := S) (t := Finset.univ \ B) (fun f hf => by
            rcases Finset.mem_filter.mp hf with ⟨_, hdis, _⟩
            rw [Finset.mem_coe, Finset.mem_sdiff]
            exact ⟨Finset.mem_univ _, fun hB =>
              Finset.disjoint_left.mp hdis hB (by simp [InverterTree.revealed])⟩)
      have hxnot : x ∉ ρ.dom := by simp [PartialFn.dom, hρx]
      have hdom_lt : ρ.dom.card < N := by
        have hsub : ρ.dom ⊂ Finset.univ :=
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h => hxnot (h ▸ Finset.mem_univ x)⟩
        simpa [Fintype.card_fin] using Finset.card_lt_card hsub
      have hterm : ∀ v ∈ Finset.univ \ B,
          ((S.filter (fun f => f x = v)).card : ℝ) ≤ α * ((N ^ (N - ρ.dom.card - 1) : ℕ) : ℝ) := by
        intro v hv
        have hvB : v ∉ B := (Finset.mem_sdiff.mp hv).2
        let ρ' := ρ.set x v
        have hsub : S.filter (fun f => f x = v) ⊆
            ρ'.extFns.filter (fun f => Disjoint B ((next v).revealed f) ∧ P f) := by
          intro f hf
          rcases Finset.mem_filter.mp hf with ⟨hfS, hfx⟩
          rcases Finset.mem_filter.mp hfS with ⟨hfρ, hdis, hP⟩
          simp only [InverterTree.revealed, hfx] at hdis
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z w hzw => ?_⟩,
            (Finset.disjoint_insert_right.mp hdis).2, hP⟩
          by_cases hzx : z = x
          · simp only [ρ', PartialFn.set, hzx, ↓reduceIte] at hzw
            rw [hzx, ← Option.some.inj hzw, hfx]
          · simp only [ρ', PartialFn.set, hzx, ↓reduceIte] at hzw
            exact (Finset.mem_filter.mp hfρ).2 z w hzw
        have hnotB' : ∀ z w, ρ' z = some w → w ∉ B := by
          intro z w hzw
          by_cases hzx : z = x
          · simp only [ρ', PartialFn.set, hzx, ↓reduceIte] at hzw
            rw [← Option.some.inj hzw]; exact hvB
          · simp only [ρ', PartialFn.set, hzx, ↓reduceIte] at hzw
            exact hnotB z w hzw
        have hleaf' : ∀ ρ'' : PartialFn N,
            (∀ z w, ρ' z = some w → ρ'' z = some w) →
            (∀ z w, ρ'' z = some w → w ∉ B) →
            ((ρ''.extFns.filter P).card : ℝ) ≤ α * ((N ^ (N - ρ''.dom.card) : ℕ) : ℝ) := by
          intro ρ'' hext'' hnotB''
          refine hleaf ρ'' (fun z w hzw => ?_) hnotB''
          have hne : z ≠ x := fun h => by rw [h, hρx] at hzw; simp at hzw
          exact hext'' z w (by simp [ρ', PartialFn.set, hne, hzw])
        have hdom_set : ρ'.dom.card = ρ.dom.card + 1 := by
          have : ρ'.dom = insert x ρ.dom := by
            ext z; simp only [ρ', PartialFn.dom, PartialFn.set, Finset.mem_filter,
              Finset.mem_univ, true_and, Finset.mem_insert]
            by_cases h : z = x <;> simp [h]
          rw [this, Finset.card_insert_of_notMem hxnot]
        have hsub_eq : N - ρ'.dom.card = N - ρ.dom.card - 1 := by omega
        calc ((S.filter (fun f => f x = v)).card : ℝ)
            ≤ ((ρ'.extFns.filter (fun f => Disjoint B ((next v).revealed f) ∧ P f)).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub
          _ ≤ α * ((N ^ (N - ρ'.dom.card) : ℕ) : ℝ) := ih v ρ' hnotB' hleaf'
          _ = α * ((N ^ (N - ρ.dom.card - 1) : ℕ) : ℝ) := by rw [hsub_eq]
      have hcard_le : ((Finset.univ \ B).card : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (show (Finset.univ \ B).card ≤ N by
          simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ \ B))
      calc (S.card : ℝ)
          = ∑ v ∈ Finset.univ \ B, ((S.filter (fun f => f x = v)).card : ℝ) := by
            rw [hpart]; push_cast; rfl
        _ ≤ ∑ _v ∈ Finset.univ \ B, α * ((N ^ (N - ρ.dom.card - 1) : ℕ) : ℝ) :=
            Finset.sum_le_sum hterm
        _ = ((Finset.univ \ B).card : ℝ) * (α * ((N ^ (N - ρ.dom.card - 1) : ℕ) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) * (α * ((N ^ (N - ρ.dom.card - 1) : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = α * ((N ^ (N - ρ.dom.card) : ℕ) : ℝ) := by
            have hpow : N * N ^ (N - ρ.dom.card - 1) = N ^ (N - ρ.dom.card) := by
              rw [← pow_succ', Nat.sub_add_cancel (by omega)]
            have hpow_r : (N : ℝ) * ((N ^ (N - ρ.dom.card - 1) : ℕ) : ℝ) =
                ((N ^ (N - ρ.dom.card) : ℕ) : ℝ) := by exact_mod_cast hpow
            linarith [show (N : ℝ) * (α * ((N ^ (N - ρ.dom.card - 1) : ℕ) : ℝ)) =
              α * ((N : ℝ) * ((N ^ (N - ρ.dom.card - 1) : ℕ) : ℝ)) by ring,
              congrArg (α * ·) hpow_r]

/-- Helper (Single-Phase Hit-and-Continue for Uniform Random Functions `f : Fin N → Fin N`):
Every fresh query hits `y₀` with exact probability `1 / N`, giving total hitting-and-continuing
bound `((T + 1) / N) * α * N ^ (N - |dom ρ|)`. -/
theorem func_tree_hit_and_continue {N : ℕ} (hN : 0 < N) (y₀ : Fin N) (B : Finset (Fin N))
    (P : (Fin N → Fin N) → Prop) [DecidablePred P] {α : ℝ} (hα : 0 ≤ α) :
    ∀ {T : ℕ} (t : InverterTree N T) (ρ : PartialFn N),
      (∀ x v, ρ x = some v → v ≠ y₀) → y₀ ∉ B → (∀ x v, ρ x = some v → v ∉ B) →
      (∀ ρ' : PartialFn N,
        (∀ x y, ρ x = some y → ρ' x = some y) →
        (∀ x v, ρ' x = some v → v ∉ B) →
        ((ρ'.extFns.filter P).card : ℝ) ≤ α * ((N ^ (N - ρ'.dom.card) : ℕ) : ℝ)) →
      ((ρ.extFns.filter (fun f =>
        y₀ ∈ t.revealed f ∧ Disjoint B (t.revealed f) ∧ P f)).card : ℝ) ≤
        (((T + 1 : ℕ) : ℝ) / (N : ℝ)) * α * ((N ^ (N - ρ.dom.card) : ℕ) : ℝ) := by
  intro T t
  induction t with
  | output x =>
    intro ρ hnoty hyB hnotB hleaf
    cases hρx : ρ x with
    | some v =>
      have hv_ne : v ≠ y₀ := hnoty x v hρx
      have hempty : ρ.extFns.filter (fun f =>
          y₀ ∈ (InverterTree.output x).revealed f ∧
          Disjoint B ((InverterTree.output x).revealed f) ∧ P f) = ∅ := by
        ext f
        simp only [Finset.mem_filter, InverterTree.revealed, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        intro hfρ hy_eq
        have hfx : f x = v := (Finset.mem_filter.mp hfρ).2 x v hρx
        exact False.elim (hv_ne (hfx.symm.trans hy_eq.symm))
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
    | none =>
      let ρ' := ρ.set x y₀
      have hsub : ρ.extFns.filter (fun f =>
          y₀ ∈ (InverterTree.output x).revealed f ∧
          Disjoint B ((InverterTree.output x).revealed f) ∧ P f) ⊆ ρ'.extFns.filter P := by
        intro f hf
        rcases Finset.mem_filter.mp hf with ⟨hfρ, hy_mem, _, hP⟩
        simp only [InverterTree.revealed, Finset.mem_singleton] at hy_mem
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z w hzw => ?_⟩, hP⟩
        by_cases hzx : z = x
        · simp only [ρ', PartialFn.set, hzx, ↓reduceIte] at hzw
          rw [hzx, ← Option.some.inj hzw, hy_mem]
        · simp only [ρ', PartialFn.set, hzx, ↓reduceIte] at hzw
          exact (Finset.mem_filter.mp hfρ).2 z w hzw
      have hxnot : x ∉ ρ.dom := by simp [PartialFn.dom, hρx]
      have hdom_lt : ρ.dom.card < N := by
        have hsub' : ρ.dom ⊂ Finset.univ :=
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h => hxnot (h ▸ Finset.mem_univ x)⟩
        simpa [Fintype.card_fin] using Finset.card_lt_card hsub'
      have hdom_set : ρ'.dom.card = ρ.dom.card + 1 := by
        have : ρ'.dom = insert x ρ.dom := by
          ext z; simp only [ρ', PartialFn.dom, PartialFn.set, Finset.mem_filter,
            Finset.mem_univ, true_and, Finset.mem_insert]
          by_cases h : z = x <;> simp [h]
        rw [this, Finset.card_insert_of_notMem hxnot]
      have hleaf' := hleaf ρ'
        (fun z w hzw => by
          have hne : z ≠ x := fun h => by rw [h, hρx] at hzw; simp at hzw
          simp [ρ', PartialFn.set, hne, hzw])
        (fun z w hzw => by
          by_cases hzx : z = x
          · simp only [ρ', PartialFn.set, hzx, ↓reduceIte] at hzw
            rw [← Option.some.inj hzw]; exact hyB
          · simp only [ρ', PartialFn.set, hzx, ↓reduceIte] at hzw
            exact hnotB z w hzw)
      have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
      have hpow : N * N ^ (N - ρ'.dom.card) = N ^ (N - ρ.dom.card) := by
        have hsub_eq : N - ρ'.dom.card + 1 = N - ρ.dom.card := by omega
        rw [← pow_succ', hsub_eq]
      have hpow_r : (N : ℝ) * ((N ^ (N - ρ'.dom.card) : ℕ) : ℝ) =
          ((N ^ (N - ρ.dom.card) : ℕ) : ℝ) := by exact_mod_cast hpow
      calc ((ρ.extFns.filter (fun f =>
            y₀ ∈ (InverterTree.output x).revealed f ∧
            Disjoint B ((InverterTree.output x).revealed f) ∧ P f)).card : ℝ)
          ≤ ((ρ'.extFns.filter P).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
        _ ≤ α * ((N ^ (N - ρ'.dom.card) : ℕ) : ℝ) := hleaf'
        _ = (((0 + 1 : ℕ) : ℝ) / (N : ℝ)) * α * ((N ^ (N - ρ.dom.card) : ℕ) : ℝ) := by
            rw [← hpow_r]; push_cast; field_simp [hNne]
  | @query q x next ih =>
    intro ρ hnoty hyB hnotB hleaf
    cases hρx : ρ x with
    | some v =>
      have hv_ne : v ≠ y₀ := hnoty x v hρx
      have hsub : ρ.extFns.filter (fun f =>
          y₀ ∈ (InverterTree.query x next).revealed f ∧
          Disjoint B ((InverterTree.query x next).revealed f) ∧ P f) ⊆
          ρ.extFns.filter (fun f =>
          y₀ ∈ (next v).revealed f ∧ Disjoint B ((next v).revealed f) ∧ P f) := by
        intro f hf
        rcases Finset.mem_filter.mp hf with ⟨hfρ, hy_mem, hdis, hP⟩
        have hfx : f x = v := (Finset.mem_filter.mp hfρ).2 x v hρx
        simp only [InverterTree.revealed, hfx, Finset.mem_insert] at hy_mem hdis
        exact Finset.mem_filter.mpr ⟨hfρ, hy_mem.resolve_left hv_ne.symm,
          (Finset.disjoint_insert_right.mp hdis).2, hP⟩
      have hih := ih v ρ hnoty hyB hnotB hleaf
      have hmono : (((q + 1 : ℕ) : ℝ) / (N : ℝ)) * α * ((N ^ (N - ρ.dom.card) : ℕ) : ℝ) ≤
          (((q + 1 + 1 : ℕ) : ℝ) / (N : ℝ)) * α * ((N ^ (N - ρ.dom.card) : ℕ) : ℝ) := by
        have h1 : ((q + 1 : ℕ) : ℝ) / (N : ℝ) ≤ ((q + 1 + 1 : ℕ) : ℝ) / (N : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ (q + 1)) (Nat.cast_nonneg N)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hα) (Nat.cast_nonneg _)
      exact (show _ ≤ _ from by exact_mod_cast Finset.card_le_card hsub).trans (hih.trans hmono)
    | none =>
      let S := ρ.extFns.filter (fun f =>
        y₀ ∈ (InverterTree.query x next).revealed f ∧
        Disjoint B ((InverterTree.query x next).revealed f) ∧ P f)
      have hpart : S.card = ∑ v : Fin N, (S.filter (fun f => f x = v)).card :=
        Finset.card_eq_sum_card_fiberwise (f := fun f : Fin N → Fin N => f x)
          (s := S) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      have hxnot : x ∉ ρ.dom := by simp [PartialFn.dom, hρx]
      have hdom_lt : ρ.dom.card < N := by
        have hsub' : ρ.dom ⊂ Finset.univ :=
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h => hxnot (h ▸ Finset.mem_univ x)⟩
        simpa [Fintype.card_fin] using Finset.card_lt_card hsub'
      have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
      have hpow : N * N ^ (N - ρ.dom.card - 1) = N ^ (N - ρ.dom.card) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hpow_r : (N : ℝ) * ((N ^ (N - ρ.dom.card - 1) : ℕ) : ℝ) =
          ((N ^ (N - ρ.dom.card) : ℕ) : ℝ) := by exact_mod_cast hpow
      rw [hpart, ← Finset.add_sum_erase _ _ (Finset.mem_univ y₀)]
      push_cast
      -- Hit branch `v = y₀`:
      have hhit : ((S.filter (fun f => f x = y₀)).card : ℝ) ≤
          α * ((N ^ (N - ρ.dom.card - 1) : ℕ) : ℝ) := by
        let ρ' := ρ.set x y₀
        have hsub : S.filter (fun f => f x = y₀) ⊆
            ρ'.extFns.filter (fun f => Disjoint B ((next y₀).revealed f) ∧ P f) := by
          intro f hf
          rcases Finset.mem_filter.mp hf with ⟨hfS, hfx⟩
          rcases Finset.mem_filter.mp hfS with ⟨hfρ, _, hdis, hP⟩
          simp only [InverterTree.revealed, hfx] at hdis
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z w hzw => ?_⟩,
            (Finset.disjoint_insert_right.mp hdis).2, hP⟩
          by_cases hzx : z = x
          · simp only [ρ', PartialFn.set, hzx, ↓reduceIte] at hzw
            rw [hzx, ← Option.some.inj hzw, hfx]
          · simp only [ρ', PartialFn.set, hzx, ↓reduceIte] at hzw
            exact (Finset.mem_filter.mp hfρ).2 z w hzw
        have hnotB' : ∀ z w, ρ' z = some w → w ∉ B := by
          intro z w hzw
          by_cases hzx : z = x
          · simp only [ρ', PartialFn.set, hzx, ↓reduceIte] at hzw
            rw [← Option.some.inj hzw]; exact hyB
          · simp only [ρ', PartialFn.set, hzx, ↓reduceIte] at hzw
            exact hnotB z w hzw
        have hleaf' : ∀ ρ'' : PartialFn N,
            (∀ z w, ρ' z = some w → ρ'' z = some w) →
            (∀ z w, ρ'' z = some w → w ∉ B) →
            ((ρ''.extFns.filter P).card : ℝ) ≤ α * ((N ^ (N - ρ''.dom.card) : ℕ) : ℝ) := by
          intro ρ'' hext'' hnotB''
          refine hleaf ρ'' (fun z w hzw => ?_) hnotB''
          have hne : z ≠ x := fun h => by rw [h, hρx] at hzw; simp at hzw
          exact hext'' z w (by simp [ρ', PartialFn.set, hne, hzw])
        have hdom_set : ρ'.dom.card = ρ.dom.card + 1 := by
          have : ρ'.dom = insert x ρ.dom := by
            ext z; simp only [ρ', PartialFn.dom, PartialFn.set, Finset.mem_filter,
              Finset.mem_univ, true_and, Finset.mem_insert]
            by_cases h : z = x <;> simp [h]
          rw [this, Finset.card_insert_of_notMem hxnot]
        have hsub_eq : N - ρ'.dom.card = N - ρ.dom.card - 1 := by omega
        calc ((S.filter (fun f => f x = y₀)).card : ℝ)
            ≤ ((ρ'.extFns.filter (fun f => Disjoint B ((next y₀).revealed f) ∧ P f)).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub
          _ ≤ α * ((N ^ (N - ρ'.dom.card) : ℕ) : ℝ) := func_tree_leaf_avg hN B P hα (next y₀) ρ' hnotB' hleaf'
          _ = α * ((N ^ (N - ρ.dom.card - 1) : ℕ) : ℝ) := by rw [hsub_eq]
      -- Miss branches `v ≠ y₀`:
      have hmiss : ∀ v ∈ Finset.univ.erase y₀,
          ((S.filter (fun f => f x = v)).card : ℝ) ≤
            (((q + 1 : ℕ) : ℝ) / (N : ℝ)) * α * ((N ^ (N - ρ.dom.card - 1) : ℕ) : ℝ) := by
        intro v hv
        have hv_ne : v ≠ y₀ := (Finset.mem_erase.mp hv).1
        by_cases hvB : v ∈ B
        · have hempty : S.filter (fun f => f x = v) = ∅ := by
            ext f
            simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hfS hfx
            have hdis := (Finset.mem_filter.mp hfS).2.2.1
            exact Finset.disjoint_left.mp hdis hvB (by simp [InverterTree.revealed, hfx])
          rw [hempty, Finset.card_empty, Nat.cast_zero]
          positivity
        · let ρ' := ρ.set x v
          have hsub : S.filter (fun f => f x = v) ⊆
              ρ'.extFns.filter (fun f =>
                y₀ ∈ (next v).revealed f ∧ Disjoint B ((next v).revealed f) ∧ P f) := by
            intro f hf
            rcases Finset.mem_filter.mp hf with ⟨hfS, hfx⟩
            rcases Finset.mem_filter.mp hfS with ⟨hfρ, hy_mem, hdis, hP⟩
            simp only [InverterTree.revealed, hfx, Finset.mem_insert] at hy_mem hdis
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z w hzw => ?_⟩,
              hy_mem.resolve_left hv_ne.symm, (Finset.disjoint_insert_right.mp hdis).2, hP⟩
            by_cases hzx : z = x
            · simp only [ρ', PartialFn.set, hzx, ↓reduceIte] at hzw
              rw [hzx, ← Option.some.inj hzw, hfx]
            · simp only [ρ', PartialFn.set, hzx, ↓reduceIte] at hzw
              exact (Finset.mem_filter.mp hfρ).2 z w hzw
          have hnoty' : ∀ z w, ρ' z = some w → w ≠ y₀ := by
            intro z w hzw
            by_cases hzx : z = x
            · simp only [ρ', PartialFn.set, hzx, ↓reduceIte] at hzw
              rw [← Option.some.inj hzw]; exact hv_ne
            · simp only [ρ', PartialFn.set, hzx, ↓reduceIte] at hzw
              exact hnoty z w hzw
          have hnotB' : ∀ z w, ρ' z = some w → w ∉ B := by
            intro z w hzw
            by_cases hzx : z = x
            · simp only [ρ', PartialFn.set, hzx, ↓reduceIte] at hzw
              rw [← Option.some.inj hzw]; exact hvB
            · simp only [ρ', PartialFn.set, hzx, ↓reduceIte] at hzw
              exact hnotB z w hzw
          have hleaf' : ∀ ρ'' : PartialFn N,
              (∀ z w, ρ' z = some w → ρ'' z = some w) →
              (∀ z w, ρ'' z = some w → w ∉ B) →
              ((ρ''.extFns.filter P).card : ℝ) ≤ α * ((N ^ (N - ρ''.dom.card) : ℕ) : ℝ) := by
            intro ρ'' hext'' hnotB''
            refine hleaf ρ'' (fun z w hzw => ?_) hnotB''
            have hne : z ≠ x := fun h => by rw [h, hρx] at hzw; simp at hzw
            exact hext'' z w (by simp [ρ', PartialFn.set, hne, hzw])
          have hdom_set : ρ'.dom.card = ρ.dom.card + 1 := by
            have : ρ'.dom = insert x ρ.dom := by
              ext z; simp only [ρ', PartialFn.dom, PartialFn.set, Finset.mem_filter,
                Finset.mem_univ, true_and, Finset.mem_insert]
              by_cases h : z = x <;> simp [h]
            rw [this, Finset.card_insert_of_notMem hxnot]
          have hsub_eq : N - ρ'.dom.card = N - ρ.dom.card - 1 := by omega
          calc ((S.filter (fun f => f x = v)).card : ℝ)
              ≤ ((ρ'.extFns.filter (fun f =>
                  y₀ ∈ (next v).revealed f ∧ Disjoint B ((next v).revealed f) ∧ P f)).card : ℝ) := by
                exact_mod_cast Finset.card_le_card hsub
            _ ≤ (((q + 1 : ℕ) : ℝ) / (N : ℝ)) * α * ((N ^ (N - ρ'.dom.card) : ℕ) : ℝ) :=
                ih v ρ' hnoty' hyB hnotB' hleaf'
            _ = (((q + 1 : ℕ) : ℝ) / (N : ℝ)) * α * ((N ^ (N - ρ.dom.card - 1) : ℕ) : ℝ) := by
                rw [hsub_eq]
      have hsum_miss : (∑ v ∈ Finset.univ.erase y₀, ((S.filter (fun f => f x = v)).card : ℝ)) ≤
          ((q + 1 : ℕ) : ℝ) * α * ((N ^ (N - ρ.dom.card - 1) : ℕ) : ℝ) := by
        have hcard_le : ((Finset.univ.erase y₀).card : ℝ) ≤ (N : ℝ) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ y₀), Finset.card_univ, Fintype.card_fin]
          exact_mod_cast Nat.sub_le N 1
        calc (∑ v ∈ Finset.univ.erase y₀, ((S.filter (fun f => f x = v)).card : ℝ))
            ≤ ∑ _v ∈ Finset.univ.erase y₀,
                (((q + 1 : ℕ) : ℝ) / (N : ℝ)) * α * ((N ^ (N - ρ.dom.card - 1) : ℕ) : ℝ) :=
              Finset.sum_le_sum hmiss
          _ = ((Finset.univ.erase y₀).card : ℝ) *
                ((((q + 1 : ℕ) : ℝ) / (N : ℝ)) * α * ((N ^ (N - ρ.dom.card - 1) : ℕ) : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (N : ℝ) *
                ((((q + 1 : ℕ) : ℝ) / (N : ℝ)) * α * ((N ^ (N - ρ.dom.card - 1) : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right hcard_le (by positivity)
          _ = ((q + 1 : ℕ) : ℝ) * α * ((N ^ (N - ρ.dom.card - 1) : ℕ) : ℝ) := by
              field_simp [hNne]
      have hadd := add_le_add hhit hsum_miss
      have hrew : α * ((N ^ (N - ρ.dom.card - 1) : ℕ) : ℝ) +
          ((q + 1 : ℕ) : ℝ) * α * ((N ^ (N - ρ.dom.card - 1) : ℕ) : ℝ) =
          (((q : ℝ) + 1 + 1) / (N : ℝ)) * α * ((N : ℝ) ^ (N - ρ.dom.card)) := by
        have hcast : ((N ^ (N - ρ.dom.card) : ℕ) : ℝ) = (N : ℝ) ^ (N - ρ.dom.card) := by push_cast; rfl
        rw [← hcast, ← hpow_r]; push_cast; field_simp [hNne]; ring
      linarith

/-- **DTT (2010) Exact `k`-Phase Sequential Hitting Bound for Random Functions:**
For any deterministic `T`-query algorithm `A`, any `N ≥ 1`, and any distinct targets
`ys : Fin k → Fin N`, the number of functions `f : Fin N → Fin N` satisfying
`IsSeqGoodTuple A f ys` is at most `((T + 1) / N) ^ k * N ^ N`. -/
theorem dtt10_func_k_phase_sequential_hit_bound {N T : ℕ} (hN : 0 < N)
    (A : Fin N → InverterTree N T) :
    ∀ (k : ℕ) (ρ : PartialFn N) (ys : Fin k → Fin N),
      Function.Injective ys →
      (∀ j : Fin k, ∀ x v, ρ x = some v → v ≠ ys j) →
      ((ρ.extFns.filter (fun f => IsSeqGoodTuple A f ys)).card : ℝ) ≤
        (((T + 1 : ℕ) : ℝ) / (N : ℝ)) ^ k * ((N ^ (N - ρ.dom.card) : ℕ) : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro ρ ys _ _
    simp only [pow_zero, one_mul]
    have hle : (ρ.extFns.filter (fun f => IsSeqGoodTuple A f ys)).card ≤ ρ.extFns.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    rw [card_extFns (N - ρ.dom.card) ρ rfl] at hle
    exact_mod_cast hle
  | succ k ih =>
    intro ρ ys hinj hnot
    let y₀ := ys 0
    let ys_tail : Fin k → Fin N := fun j => ys j.succ
    let B : Finset (Fin N) := (Finset.univ : Finset (Fin k)).image ys_tail
    have hyB : y₀ ∉ B := by
      simp only [B, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro j hj
      exact Fin.succ_ne_zero j (hinj hj)
    have hnotB : ∀ x v, ρ x = some v → v ∉ B := by
      intro x v hxv hvB
      rcases Finset.mem_image.mp hvB with ⟨j, _, rfl⟩
      exact hnot j.succ x (ys_tail j) hxv rfl
    let α : ℝ := (((T + 1 : ℕ) : ℝ) / (N : ℝ)) ^ k
    have hα_nn : 0 ≤ α := by positivity
    let P : (Fin N → Fin N) → Prop := fun f => IsSeqGoodTuple A f ys_tail
    have hleaf : ∀ ρ' : PartialFn N,
        (∀ x y, ρ x = some y → ρ' x = some y) →
        (∀ x v, ρ' x = some v → v ∉ B) →
        ((ρ'.extFns.filter P).card : ℝ) ≤ α * ((N ^ (N - ρ'.dom.card) : ℕ) : ℝ) := by
      intro ρ' _ hnotB'
      refine ih ρ' ys_tail (fun a b hab => Fin.succ_inj.mp (hinj hab)) (fun j x v hxv heq => ?_)
      exact hnotB' x v hxv (heq ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    have hsub : ρ.extFns.filter (fun f => IsSeqGoodTuple A f ys) ⊆
        ρ.extFns.filter (fun f => y₀ ∈ (A y₀).revealed f ∧ Disjoint B ((A y₀).revealed f) ∧ P f) := by
      intro f hf
      rcases Finset.mem_filter.mp hf with ⟨hfρ, hgood⟩
      refine Finset.mem_filter.mpr ⟨hfρ, (hgood 0).1, ?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
        exact (hgood j.succ).2 0 (Fin.succ_pos j)
      · intro j
        exact ⟨(hgood j.succ).1, fun i hij => (hgood j.succ).2 i.succ (Fin.succ_lt_succ_iff.mpr hij)⟩
    have hstep := func_tree_hit_and_continue hN y₀ B P hα_nn (A y₀) ρ (hnot 0) hyB hnotB hleaf
    rw [pow_succ']
    exact (show _ ≤ _ from by exact_mod_cast Finset.card_le_card hsub).trans hstep

/-- **DTT (2010) Random-Function Image-Inversion Lower Bound (`≤ 1 / k!`):**
For ANY fixed deterministic `T`-query algorithm `A`, `N ≥ 1`, and `k * (T + 1) ≤ m`, the number of
functions `f : Fin N → Fin N` on which `A` inverts at least `m` image points satisfies
`|GoodFns| * k! ≤ N ^ N`. -/
theorem dtt10_random_function_image_inversion_lb {N T m k : ℕ} (hN : 0 < N)
    (A : Fin N → InverterTree N T) (hk : k * (T + 1) ≤ m) :
    (Finset.univ.filter (fun f : Fin N → Fin N =>
      m ≤ (invertedImageSet A f).card)).card * Nat.factorial k ≤ N ^ N := by
  let GoodFns := Finset.univ.filter (fun f : Fin N → Fin N => m ≤ (invertedImageSet A f).card)
  let InjTuples := Finset.univ.filter (fun ys : Fin k → Fin N => Function.Injective ys)
  have hdouble_lb :
      GoodFns.card * (∏ i ∈ Finset.range k, (m - i * (T + 1))) ≤
        ∑ ys ∈ InjTuples,
          (Finset.univ.filter (fun f : Fin N → Fin N => IsSeqGoodTuple A f ys)).card := by
    calc GoodFns.card * (∏ i ∈ Finset.range k, (m - i * (T + 1)))
        = ∑ _f ∈ GoodFns, (∏ i ∈ Finset.range k, (m - i * (T + 1))) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ f ∈ GoodFns,
            (Finset.univ.filter (fun ys : Fin k → Fin N => IsSeqGoodTuple A f ys)).card :=
          Finset.sum_le_sum fun f hf => seqGoodTuple_count_lb A f (Finset.mem_filter.mp hf).2 k
      _ ≤ ∑ f : Fin N → Fin N,
            (Finset.univ.filter (fun ys : Fin k → Fin N => IsSeqGoodTuple A f ys)).card :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ = ∑ f : Fin N → Fin N, ∑ ys ∈ InjTuples,
            if IsSeqGoodTuple A f ys then 1 else 0 := by
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
          congr 1; ext ys
          simp only [InjTuples, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => ⟨h.injective, h⟩, fun h => h.2⟩
      _ = ∑ ys ∈ InjTuples, ∑ f : Fin N → Fin N,
            if IsSeqGoodTuple A f ys then 1 else 0 := Finset.sum_comm
      _ = ∑ ys ∈ InjTuples,
            (Finset.univ.filter (fun f : Fin N → Fin N => IsSeqGoodTuple A f ys)).card := by
          refine Finset.sum_congr rfl fun ys _ => ?_
          rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
  let ρ0 : PartialFn N := fun _ => none
  have hρ0_ext : ρ0.extFns = Finset.univ := by ext f; simp [PartialFn.extFns, ρ0]
  have hρ0_dom : ρ0.dom = ∅ := by ext x; simp [PartialFn.dom, ρ0]
  have hdouble_ub :
      (∑ ys ∈ InjTuples,
        ((Finset.univ.filter (fun f : Fin N → Fin N => IsSeqGoodTuple A f ys)).card : ℝ)) ≤
      ((N ^ k : ℕ) : ℝ) * ((((T + 1 : ℕ) : ℝ) / (N : ℝ)) ^ k * ((N ^ N : ℕ) : ℝ)) := by
    have hterm : ∀ ys ∈ InjTuples,
        ((Finset.univ.filter (fun f : Fin N → Fin N => IsSeqGoodTuple A f ys)).card : ℝ) ≤
        (((T + 1 : ℕ) : ℝ) / (N : ℝ)) ^ k * ((N ^ N : ℕ) : ℝ) := by
      intro ys hys
      have h := dtt10_func_k_phase_sequential_hit_bound hN A k ρ0 ys
        (Finset.mem_filter.mp hys).2 (fun _ _ _ h => by simp [ρ0] at h)
      simpa [hρ0_ext, hρ0_dom] using h
    have hinj_le : InjTuples.card ≤ N ^ k := by
      have : InjTuples.card ≤ (Finset.univ : Finset (Fin k → Fin N)).card :=
        Finset.card_le_univ _
      simpa [Fintype.card_fun, Fintype.card_fin] using this
    calc (∑ ys ∈ InjTuples,
            ((Finset.univ.filter (fun f : Fin N → Fin N => IsSeqGoodTuple A f ys)).card : ℝ))
        ≤ ∑ _ys ∈ InjTuples, (((T + 1 : ℕ) : ℝ) / (N : ℝ)) ^ k * ((N ^ N : ℕ) : ℝ) :=
          Finset.sum_le_sum hterm
      _ = (InjTuples.card : ℝ) * ((((T + 1 : ℕ) : ℝ) / (N : ℝ)) ^ k * ((N ^ N : ℕ) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((N ^ k : ℕ) : ℝ) * ((((T + 1 : ℕ) : ℝ) / (N : ℝ)) ^ k * ((N ^ N : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hinj_le) (by positivity)
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hcancel : ((N ^ k : ℕ) : ℝ) * ((((T + 1 : ℕ) : ℝ) / (N : ℝ)) ^ k * ((N ^ N : ℕ) : ℝ)) =
      (((T + 1) ^ k : ℕ) : ℝ) * ((N ^ N : ℕ) : ℝ) := by
    rw [div_pow]
    push_cast
    field_simp [hNne]
  have hlb_prod : Nat.factorial k * (T + 1) ^ k ≤ ∏ i ∈ Finset.range k, (m - i * (T + 1)) := by
    have hfac_eq : ∀ n : ℕ, ∏ i ∈ Finset.range n, (n - i) = Nat.factorial n := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [Finset.prod_range_succ']
        simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, ihn, Nat.factorial_succ, mul_comm]
    calc Nat.factorial k * (T + 1) ^ k
        = (∏ i ∈ Finset.range k, (k - i)) * (∏ _i ∈ Finset.range k, (T + 1)) := by
          rw [hfac_eq k, Finset.prod_const, Finset.card_range]
      _ = ∏ i ∈ Finset.range k, ((k - i) * (T + 1)) := (Finset.prod_mul_distrib).symm
      _ ≤ ∏ i ∈ Finset.range k, (m - i * (T + 1)) := by
          refine Finset.prod_le_prod fun i hi => ?_
          have hik : i < k := Finset.mem_range.mp hi
          have hki : (k - i) * (T + 1) + i * (T + 1) = k * (T + 1) := by
            calc (k - i) * (T + 1) + i * (T + 1) = ((k - i) + i) * (T + 1) := by ring
              _ = k * (T + 1) := by rw [Nat.sub_add_cancel hik.le]
          omega
  have hfinal_r :
      (GoodFns.card : ℝ) * (Nat.factorial k : ℝ) * (((T + 1) ^ k : ℕ) : ℝ) ≤
        ((N ^ N : ℕ) : ℝ) * (((T + 1) ^ k : ℕ) : ℝ) := by
    have h1 : (GoodFns.card : ℝ) * ((∏ i ∈ Finset.range k, (m - i * (T + 1)) : ℕ) : ℝ) ≤
        (((T + 1) ^ k : ℕ) : ℝ) * ((N ^ N : ℕ) : ℝ) := by
      have hlb_r : (GoodFns.card : ℝ) * ((∏ i ∈ Finset.range k, (m - i * (T + 1)) : ℕ) : ℝ) ≤
          ∑ ys ∈ InjTuples,
            ((Finset.univ.filter (fun f : Fin N → Fin N => IsSeqGoodTuple A f ys)).card : ℝ) := by
        exact_mod_cast hdouble_lb
      exact hlb_r.trans (hcancel ▸ hdouble_ub)
    have h2 : (Nat.factorial k : ℝ) * (((T + 1) ^ k : ℕ) : ℝ) ≤
        ((∏ i ∈ Finset.range k, (m - i * (T + 1)) : ℕ) : ℝ) := by exact_mod_cast hlb_prod
    have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg GoodFns.card)
    linarith
  have hpos : (0 : ℝ) < (((T + 1) ^ k : ℕ) : ℝ) := by positivity
  exact_mod_cast le_of_mul_le_mul_right hfinal_r hpos

/-- **DTT (2010) Unconditional Input-to-Image Cauchy–Schwarz Bridge:**
For EVERY function `f : Fin N → Fin N` and EVERY set of inverted images `I_img ⊆ Fin N`, the set
of inverted inputs `I_inp := {x | f x ∈ I_img}` satisfies `|I_inp| ^ 2 ≤ |I_img| * collisionSum f`.
Thus any function with bounded collision sum (`collisionSum f ≤ B * N`, e.g. a random function or
a Fiat–Naor light function) converts input-inversion rate `ε` directly into image-inversion rate
`ε² / B`. -/
theorem dtt10_input_to_image_cauchy_schwarz_bridge {N : ℕ} (f : Fin N → Fin N)
    (I_img : Finset (Fin N)) :
    ((Finset.univ.filter (fun x : Fin N => f x ∈ I_img)).card) ^ 2 ≤
      I_img.card * collisionSum f := by
  have hcard_eq : (Finset.univ.filter (fun x : Fin N => f x ∈ I_img)).card =
      ∑ y ∈ I_img, fiberWeight f y := by
    have h := Finset.card_eq_sum_card_fiberwise (f := f)
      (s := Finset.univ.filter (fun x : Fin N => f x ∈ I_img)) (t := I_img)
      (fun x hx => (Finset.mem_filter.mp hx).2)
    rw [h]
    refine Finset.sum_congr rfl fun y hy => ?_
    congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, hfx⟩ => hfx, fun hfx => ⟨hfx ▸ hy, hfx⟩⟩
  rw [hcard_eq]
  have hcs : ((∑ y ∈ I_img, (fiberWeight f y : ℝ)) ^ 2) ≤
      (I_img.card : ℝ) * ∑ y ∈ I_img, ((fiberWeight f y : ℝ) ^ 2) := by
    have h0 : 0 ≤ ∑ y₁ ∈ I_img, ∑ y₂ ∈ I_img,
        ((fiberWeight f y₁ : ℝ) - (fiberWeight f y₂ : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ y₁ ∈ I_img, ∑ y₂ ∈ I_img,
        ((fiberWeight f y₁ : ℝ) - (fiberWeight f y₂ : ℝ)) ^ 2 =
        2 * (I_img.card : ℝ) * (∑ y ∈ I_img, (fiberWeight f y : ℝ) ^ 2) -
          2 * (∑ y ∈ I_img, (fiberWeight f y : ℝ)) ^ 2 := by
      have hinner : ∀ y₁ : Fin N,
          ∑ y₂ ∈ I_img, ((fiberWeight f y₁ : ℝ) - (fiberWeight f y₂ : ℝ)) ^ 2 =
          (I_img.card : ℝ) * (fiberWeight f y₁ : ℝ) ^ 2 -
            2 * (fiberWeight f y₁ : ℝ) * (∑ y₂ ∈ I_img, (fiberWeight f y₂ : ℝ)) +
            ∑ y₂ ∈ I_img, (fiberWeight f y₂ : ℝ) ^ 2 := by
        intro y₁
        have hsq : ∀ y₂ : Fin N,
            ((fiberWeight f y₁ : ℝ) - (fiberWeight f y₂ : ℝ)) ^ 2 =
            (fiberWeight f y₁ : ℝ) ^ 2 - 2 * (fiberWeight f y₁ : ℝ) * (fiberWeight f y₂ : ℝ) +
              (fiberWeight f y₂ : ℝ) ^ 2 := fun _ => by ring
        simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.mul_sum]
      simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum]
      have hmid : ∑ y₁ ∈ I_img, 2 * (fiberWeight f y₁ : ℝ) * ∑ y₂ ∈ I_img, (fiberWeight f y₂ : ℝ) =
          2 * (∑ y ∈ I_img, (fiberWeight f y : ℝ)) ^ 2 := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
      rw [hmid]; ring
    linarith
  have hcs_nat : (∑ y ∈ I_img, fiberWeight f y) ^ 2 ≤
      I_img.card * ∑ y ∈ I_img, (fiberWeight f y) ^ 2 := by exact_mod_cast hcs
  refine hcs_nat.trans (Nat.mul_le_mul_left _ ?_)
  exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

end DTT10RandomFunctionAndPRG

end PNP.Yao90DTT10CompressionInversionLB
