/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic
import PNP.LT21HypergraphHolderReadKCore

/-!
# Lecomte–Tan (2021) Read-`k` DNF Fourier Concentration & Mansour's Conjecture

Zero-black-box Lean 4 mechanization of the main Fourier concentration theorems of:

> Victor Lecomte and Li-Yang Tan, *"Sharper bounds on the Fourier concentration of DNFs"*,
> *62nd IEEE FOCS* (2021), `https://doi.org/10.1109/FOCS52979.2021.00094` /
> `https://doi.org/10.48550/arXiv.2109.04525`.

## Main Results & Repaired Proofs

1. **Repaired Binomial-Tail Cover Bounds (`sum_choose_le_e_mul_div_pow`, `card_subsets_le_e_mul_div_pow`):**
   Replaces the false single-binomial step `numCovers(S, u) ≤ C(k d, m)` in printed `Theorems 27`
   and `30` with the true full binomial-tail bound `∑_{i=0}^{⌊m⌋} C(k u, i) ≤ (e k u / m)^m`
   (`0 < m ≤ k u`), accompanied by kernel-checked `decide` refutations (`thm27_single_choose_refutation`,
   `thm27_param_200_refutation`, `thm30_single_choose_refutation`).
2. **Corollary 24 & Geometric Tail (`cor24_twonorm_sum_le`, `geom_tail_quarter_le`):**
   Proves `∑_{d=0}^D ∑_{S ∈ S_{d, u}} f̂(S)² ≤ 2^{-u/2} · B` unconditionally for every `1 ≤ w ≤ D`
   and `100 D ≤ u` (`w_0 = 1`), and derives the master concentration engine
   `lt21_master_zeroOne_concentration`.
3. **Lemma 25, Theorem 26 & Theorem 1 (`lt21_theorem26_width_readk_dnf`, `lt21_theorem1_size_readk_dnf`):**
   Proves that every width-`w` read-`k` DNF is `ε`-concentrated on
   `(log₂(k + 2) + 1)^{928 w log₂(3/ε)}` coefficients, and every `s`-term read-`k` DNF is
   `ε`-concentrated on `(4 s / ε)^{1856 log₂(log₂(k + 2) + 1) log₂(12/ε)}` coefficients (with explicit
   `{±1}` bridges).
4. **Theorem 27 (`lt21_theorem27_uniform_width_dnf`):**
   Proves that every uniform variable-width-`w` read-`k` DNF with `k ≤ w / (4 log₂(e w))` is
   `ε`-concentrated on `2^{800 w log₂(3/ε)}` coefficients (both `{0, 1}` and `{±1}`).
5. **Theorem 30 & Theorem 2 (`lt21_theorem30_small_read_width_dnf`, `lt21_theorem2_small_read_size_dnf`,
   `lt21_theorem2_mansour_read_bound`):**
   Proves Mansour's Conjecture `(4 s / ε)^{1600 log₂(12/ε)}` for general read-`k` DNFs with
   `w ≥ 4` and `k ≤ log₂ w / (16 log₂(log₂ w))` (including the explicit biased-DNF fallback
   `Pr[f = 1] ≥ 1 - ε/4` → constant `1` and the `4 ≤ w < 8` monotonicity guard).
-/

namespace PNP.LT21ReadKDNFFourierConcTheorem

open PNP.Boppana97AverageSensitivityCore
open PNP.Boppana97DNFInfluenceBoundCore
open PNP.Rossman19CriticalityCore
open PNP.LT21DNFCoverEncodingCore
open PNP.LT21HypergraphHolderReadKCore

/-! ## Section 1: Repaired Binomial-Tail Bounds & Formal Refutations -/

/-- **Repaired Binomial-Tail Bound:**
For every `N : ℕ` and real `m` with `0 < m ≤ N`,
`∑_{i = 0}^{⌊m⌋} C(N, i) ≤ (e · N / m)^m`. -/
theorem sum_choose_le_e_mul_div_pow (N : ℕ) {m : ℝ} (hm0 : 0 < m) (hmN : m ≤ (N : ℝ)) :
    ∑ i ∈ Finset.range (Nat.floor m + 1), (Nat.choose N i : ℝ) ≤
      (Real.exp 1 * (N : ℝ) / m) ^ m := by
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le hm0 hmN
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  let p : ℝ := m / (N : ℝ)
  have hp0 : 0 < p := div_pos hm0 hNpos
  have hp1 : p ≤ 1 := (div_le_one hNpos).mpr hmN
  have hfloor_le : Nat.floor m ≤ N := Nat.floor_le_of_le hmN
  have hmul_le :
      p ^ m * ∑ i ∈ Finset.range (Nat.floor m + 1), (Nat.choose N i : ℝ) ≤
        ∑ i ∈ Finset.range (N + 1), (Nat.choose N i : ℝ) * p ^ i := by
    rw [Finset.mul_sum]
    have hstep1 :
        ∑ i ∈ Finset.range (Nat.floor m + 1), p ^ m * (Nat.choose N i : ℝ) ≤
          ∑ i ∈ Finset.range (Nat.floor m + 1), (Nat.choose N i : ℝ) * p ^ i := by
      apply Finset.sum_le_sum
      intro i hi
      have hile : i ≤ Nat.floor m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hiR : (i : ℝ) ≤ m := (Nat.cast_le.mpr hile).trans (Nat.floor_le (le_of_lt hm0))
      have hpow : p ^ m ≤ p ^ i := by
        rw [← Real.rpow_natCast p i]
        exact Real.rpow_le_rpow_of_exponent_ge hp0 hp1 hiR
      have hch : (0 : ℝ) ≤ (Nat.choose N i : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hsub : Finset.range (Nat.floor m + 1) ⊆ Finset.range (N + 1) :=
      Finset.range_mono (Nat.succ_le_succ hfloor_le)
    exact hstep1.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
  have hbinom :
      ∑ i ∈ Finset.range (N + 1), (Nat.choose N i : ℝ) * p ^ i = (1 + p) ^ N := by
    rw [add_comm 1 p, add_pow]
    apply Finset.sum_congr rfl; intro i _; ring
  have hexp_bound : (1 + p) ^ N ≤ (Real.exp 1) ^ m := by
    have h1 : (1 + p) ^ N ≤ (Real.exp p) ^ N :=
      pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp p]) N
    have h2 : (Real.exp p) ^ N = Real.exp ((N : ℝ) * p) := (Real.exp_nat_mul p N).symm
    have hNp : (N : ℝ) * p = m := by dsimp only [p]; field_simp [hNne]
    have h3 : (Real.exp 1) ^ m = Real.exp m := by
      rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
    rw [h3, ← hNp, ← h2]
    exact h1
  have hcomb :
      p ^ m * ∑ i ∈ Finset.range (Nat.floor m + 1), (Nat.choose N i : ℝ) ≤ (Real.exp 1) ^ m :=
    hmul_le.trans (hbinom ▸ hexp_bound)
  have hpm_pos : 0 < p ^ m := Real.rpow_pos_of_pos hp0 m
  have hdiv : ∑ i ∈ Finset.range (Nat.floor m + 1), (Nat.choose N i : ℝ) ≤
      (Real.exp 1) ^ m / p ^ m := by
    rw [le_div_iff₀ hpm_pos]; linarith
  have hrhs : (Real.exp 1) ^ m / p ^ m = (Real.exp 1 * (N : ℝ) / m) ^ m := by
    rw [← Real.div_rpow (le_of_lt (Real.exp_pos 1)) (le_of_lt hp0)]
    congr 1
    dsimp only [p]
    field_simp [hNne, ne_of_gt hm0]
  rwa [hrhs] at hdiv

/-- Single binomial coefficient upper bound `C(N, d) ≤ (e · N / d)^d` for `1 ≤ d ≤ N`. -/
theorem choose_le_e_mul_div_pow {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) :
    (Nat.choose N d : ℝ) ≤ (Real.exp 1 * (N : ℝ) / (d : ℝ)) ^ d := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hdNR : (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast hdN
  have htail := sum_choose_le_e_mul_div_pow N hd0 hdNR
  rw [Nat.floor_natCast, Real.rpow_natCast] at htail
  have hmem : d ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_self d)
  have hsingle : (Nat.choose N d : ℝ) ≤
      ∑ i ∈ Finset.range (d + 1), (Nat.choose N i : ℝ) :=
    Finset.single_le_sum (f := fun i => (Nat.choose N i : ℝ)) (fun _ _ => Nat.cast_nonneg _) hmem
  exact hsingle.trans htail

/-- Exact subset-count identity: `|{B ⊆ A : |B| ≤ M}| = ∑_{i=0}^M C(|A|, i)`. -/
theorem card_powerset_filter_le {α : Type*} [DecidableEq α] (A : Finset α) (M : ℕ) :
    (A.powerset.filter (fun B => B.card ≤ M)).card =
      ∑ i ∈ Finset.range (M + 1), Nat.choose A.card i := by
  have hpart : A.powerset.filter (fun B => B.card ≤ M) =
      (Finset.range (M + 1)).biUnion (fun i => A.powersetCard i) := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨hBA, hle⟩; exact ⟨B.card, Nat.lt_succ_of_le hle, hBA, rfl⟩
    · rintro ⟨i, hi, hBA, hcard⟩; exact ⟨hBA, hcard ▸ Nat.lt_succ_iff.mp hi⟩
  rw [hpart, Finset.card_biUnion]
  · apply Finset.sum_congr rfl; intro i _; exact Finset.card_powersetCard i A
  · intro i _ j _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro B h1 h2
    exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)

/-- Master subset-family cardinality bound via the repaired binomial tail:
if `|A| ≤ N`, `0 < m ≤ N`, and every `B ∈ 𝒞` satisfies `B ⊆ A` and `|B| ≤ m`, then
`|𝒞| ≤ (e · N / m)^m`. -/
theorem card_subsets_le_e_mul_div_pow {α : Type*} [DecidableEq α]
    (A : Finset α) (𝒞 : Finset (Finset α)) {N : ℕ} {m : ℝ}
    (hAN : A.card ≤ N) (hm0 : 0 < m) (hmN : m ≤ (N : ℝ))
    (h𝒞 : ∀ B ∈ 𝒞, B ⊆ A ∧ (B.card : ℝ) ≤ m) :
    (𝒞.card : ℝ) ≤ (Real.exp 1 * (N : ℝ) / m) ^ m := by
  have hsub : 𝒞 ⊆ A.powerset.filter (fun B => B.card ≤ Nat.floor m) := by
    intro B hB
    obtain ⟨hBA, hBm⟩ := h𝒞 B hB
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hBA, Nat.le_floor hBm⟩
  have hcardN : 𝒞.card ≤ ∑ i ∈ Finset.range (Nat.floor m + 1), Nat.choose N i := by
    calc
      𝒞.card ≤ (A.powerset.filter (fun B => B.card ≤ Nat.floor m)).card := Finset.card_le_card hsub
      _ = ∑ i ∈ Finset.range (Nat.floor m + 1), Nat.choose A.card i :=
            card_powerset_filter_le A (Nat.floor m)
      _ ≤ ∑ i ∈ Finset.range (Nat.floor m + 1), Nat.choose N i :=
            Finset.sum_le_sum fun i _ => Nat.choose_le_choose i hAN
  have hcardR : (𝒞.card : ℝ) ≤ ∑ i ∈ Finset.range (Nat.floor m + 1), (Nat.choose N i : ℝ) := by
    rw [← Nat.cast_sum]; exact_mod_cast hcardN
  exact hcardR.trans (sum_choose_le_e_mul_div_pow N hm0 hmN)

/-- Concrete uniform-width `w = 4`, read `k = 2` DNF on `14` variables with `4` terms:
two terms sharing `x_0` and two terms sharing `x_1`, with all remaining `12` variables distinct. -/
def thm27CounterexDNF : DNF 14 :=
  [ [⟨0, true⟩, ⟨2, true⟩, ⟨3, true⟩, ⟨4, true⟩],
    [⟨0, true⟩, ⟨5, true⟩, ⟨6, true⟩, ⟨7, true⟩],
    [⟨1, true⟩, ⟨8, true⟩, ⟨9, true⟩, ⟨10, true⟩],
    [⟨1, true⟩, ⟨11, true⟩, ⟨12, true⟩, ⟨13, true⟩] ]

/-- **Formal Kernel Refutation of Printed `Theorem 27`'s Single-Binomial Step (`w = 4, k = 2`):**
On `thm27CounterexDNF` (`w = 4`, `k = 2`, `S = {0, 1}`, `d = 2`, `u = 8`), `numCovers = 4`,
strictly exceeding `C(k d, k u / w) = C(4, 4) = 1`, while the repaired tail bound
`∑_{i=0}^4 C(k u, i) = 2517 ≥ 4` holds. -/
theorem thm27_single_choose_refutation :
    dnfHasExactVarWidth thm27CounterexDNF 4 ∧
    dnfHasRead thm27CounterexDNF 2 ∧
    numCovers thm27CounterexDNF ({0, 1} : Finset (Fin 14)) 8 = 4 ∧
    Nat.choose (2 * 2) (2 * 8 / 4) = 1 ∧
    Nat.choose (2 * 2) (2 * 8 / 4) < numCovers thm27CounterexDNF ({0, 1} : Finset (Fin 14)) 8 ∧
    numCovers thm27CounterexDNF ({0, 1} : Finset (Fin 14)) 8 ≤
      ∑ i ∈ Finset.range (2 * 8 / 4 + 1), Nat.choose (2 * 8) i := by
  have huni : dnfHasExactVarWidth thm27CounterexDNF 4 := by
    intro T hT
    simp only [thm27CounterexDNF, List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl | rfl <;> decide
  have hread : dnfHasRead thm27CounterexDNF 2 := by
    intro i; fin_cases i <;> decide
  let i0 : Fin thm27CounterexDNF.length := ⟨0, by decide⟩
  let i1 : Fin thm27CounterexDNF.length := ⟨1, by decide⟩
  let i2 : Fin thm27CounterexDNF.length := ⟨2, by decide⟩
  let i3 : Fin thm27CounterexDNF.length := ⟨3, by decide⟩
  have hcovSet : coverSet thm27CounterexDNF ({0, 1} : Finset (Fin 14)) 8 =
      ({{i0, i2}, {i0, i3}, {i1, i2}, {i1, i3}} :
        Finset (Finset (Fin thm27CounterexDNF.length))) := by
    let mkT : Bool → Bool → Bool → Bool → Finset (Fin thm27CounterexDNF.length) :=
      fun b0 b1 b2 b3 =>
        (((if b0 then ({i0} : Finset _) else ∅) ∪ (if b1 then {i1} else ∅)) ∪
          (if b2 then {i2} else ∅)) ∪ (if b3 then {i3} else ∅)
    ext 𝒯
    have h𝒯 : ∃ b0 b1 b2 b3 : Bool, 𝒯 = mkT b0 b1 b2 b3 := by
      classical
      refine ⟨decide (i0 ∈ 𝒯), decide (i1 ∈ 𝒯), decide (i2 ∈ 𝒯), decide (i3 ∈ 𝒯), ?_⟩
      ext j
      have hm : ∀ (b : Bool) (a : Fin thm27CounterexDNF.length),
          j ∈ (if b then ({a} : Finset _) else ∅) ↔ b = true ∧ j = a := fun b a => by
        cases b <;> simp
      simp only [mkT, Finset.mem_union]
      rw [hm, hm, hm, hm]
      simp only [decide_eq_true_eq]
      have hcases : j = i0 ∨ j = i1 ∨ j = i2 ∨ j = i3 := by
        rcases j with ⟨val, hlt⟩
        have hlt4 : val < 4 := hlt
        interval_cases val
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      rcases hcases with rfl | rfl | rfl | rfl <;> simp [i0, i1, i2, i3]
    rcases h𝒯 with ⟨b0, b1, b2, b3, rfl⟩
    simp only [coverSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.nonempty_iff_ne_empty]
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
  have hnum : numCovers thm27CounterexDNF ({0, 1} : Finset (Fin 14)) 8 = 4 := by
    unfold numCovers; rw [hcovSet]; decide
  refine ⟨huni, hread, hnum, by decide, ?_, ?_⟩
  · rw [hnum]; decide
  · rw [hnum]; decide

/-- **Parameter Refutation (`w = 200, k = 2, d = 2, u = 400`) & Printed `Theorem 30` (`m = 64`):**
At `w = 200, k = 2, d = 2, u = 400`, `C(k d, k u / w) = C(4, 4) = 1 < 4`; and at `m = 64 > 4 = k d`
(as arises in printed `Theorem 30`), `C(4, 64) = 0 < 4`. -/
theorem thm27_and_thm30_param_refutations :
    Nat.choose (2 * 2) (2 * 400 / 200) = 1 ∧
    Nat.choose (2 * 2) (2 * 400 / 200) < 4 ∧
    Nat.choose (2 * 2) 64 = 0 ∧
    Nat.choose (2 * 2) 64 < 4 := by
  decide

/-! ## Section 2: `Corollary 24`, Geometric Tail, and Master Concentration Engine -/

/-- Binomial monotonicity on the lower half: `C(u, d) ≤ C(u, D)` whenever `d ≤ D` and `2 D ≤ u`. -/
theorem choose_mono_le_half {u d D : ℕ} (hdD : d ≤ D) (h2D : 2 * D ≤ u) :
    Nat.choose u d ≤ Nat.choose u D := by
  induction D with
  | zero =>
      have : d = 0 := Nat.eq_zero_of_le_zero hdD
      subst this; exact le_rfl
  | succ m ih =>
      by_cases hdm : d ≤ m
      · have h1 := ih hdm (by omega)
        have hstep : Nat.choose u m ≤ Nat.choose u (m + 1) := by
          have hmul := Nat.choose_succ_right_eq u m
          have hle : m + 1 ≤ u - m := by omega
          have h2 : Nat.choose u m * (m + 1) ≤ Nat.choose u (m + 1) * (m + 1) := by
            calc
              Nat.choose u m * (m + 1) ≤ Nat.choose u m * (u - m) := Nat.mul_le_mul_left _ hle
              _ = Nat.choose u (m + 1) * (m + 1) := hmul.symm
          exact Nat.le_of_mul_le_mul_right h2 (Nat.succ_pos m)
        exact h1.trans hstep
      · have : d = m + 1 := by omega
        subst this; exact le_rfl

/-- Elementary growth bound `8 D^5 ≤ 32^D` for all `D ≥ 1`. -/
private theorem eight_mul_pow_five_le_pow32 : ∀ {D : ℕ}, 1 ≤ D →
    (8 : ℝ) * (D : ℝ) ^ 5 ≤ (32 : ℝ) ^ D := by
  intro D hD
  induction D with
  | zero => omega
  | succ m ih =>
      by_cases hm : m = 0
      · subst hm; norm_num
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
        have hih := ih hm1
        have hstep : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
          have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
          push_cast; linarith
        have hpow5 : ((m + 1 : ℕ) : ℝ) ^ 5 ≤ 32 * (m : ℝ) ^ 5 := by
          calc
            ((m + 1 : ℕ) : ℝ) ^ 5 ≤ (2 * (m : ℝ)) ^ 5 :=
              pow_le_pow_left₀ (by positivity) hstep 5
            _ = 32 * (m : ℝ) ^ 5 := by ring
        rw [pow_succ' (32 : ℝ) m]
        nlinarith

/-- Elementary growth bound `408 D^4 ≤ 2^D` for all `D ≥ 32`. -/
private theorem poly4_le_two_pow : ∀ {D : ℕ}, 32 ≤ D →
    (408 : ℝ) * (D : ℝ) ^ 4 ≤ (2 : ℝ) ^ D := by
  intro D hD
  induction D with
  | zero => omega
  | succ m ih =>
      by_cases hm : m < 32
      · have hm31 : m = 31 := by omega
        subst hm31; norm_num
      · have hm32 : 32 ≤ m := Nat.le_of_not_lt hm
        have hih := ih hm32
        have hmR : (32 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm32
        have hstep : ((m + 1 : ℕ) : ℝ) ^ 4 ≤ 2 * (m : ℝ) ^ 4 := by
          have h1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
          rw [h1]
          have hrat : (m : ℝ) + 1 ≤ (33 / 32 : ℝ) * (m : ℝ) := by linarith
          calc
            ((m : ℝ) + 1) ^ 4 ≤ ((33 / 32 : ℝ) * (m : ℝ)) ^ 4 :=
              pow_le_pow_left₀ (by positivity) hrat 4
            _ = (33 / 32 : ℝ) ^ 4 * (m : ℝ) ^ 4 := by ring
            _ ≤ 2 * (m : ℝ) ^ 4 := by
                have : (33 / 32 : ℝ) ^ 4 ≤ 2 := by norm_num
                nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ)) 4]
        rw [pow_succ' (2 : ℝ) m]
        nlinarith

/-- Numeric inequality `256 e t ≤ 2^{t / 2}` for all real `t ≥ 100`. -/
private theorem const_mul_t_le_two_rpow_half {t : ℝ} (ht : 100 ≤ t) :
    256 * Real.exp 1 * t ≤ (2 : ℝ) ^ (t / 2) := by
  have ht0 : 0 < t := by linarith
  have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have he_lt : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
  have hquarter1 : t / 6 ≤ (2 : ℝ) ^ (t / 4) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : t / 6 ≤ Real.log 2 * (t / 4) + 1 := by nlinarith
    exact h1.trans (Real.add_one_le_exp _)
  have hquarter2 : 6 * 256 * Real.exp 1 ≤ (2 : ℝ) ^ (t / 4) := by
    have h25 : (25 : ℝ) ≤ t / 4 := by linarith
    have h2_25 : (2 : ℝ) ^ (25 : ℝ) ≤ (2 : ℝ) ^ (t / 4) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) h25
    have hnum : (2 : ℝ) ^ (25 : ℝ) = (2 : ℝ) ^ (25 : ℕ) := Real.rpow_natCast 2 25
    rw [hnum] at h2_25
    have hsmall : 6 * 256 * Real.exp 1 ≤ (2 : ℝ) ^ (25 : ℕ) := by norm_num; linarith
    exact hsmall.trans h2_25
  have hsplit : (2 : ℝ) ^ (t / 4) * (2 : ℝ) ^ (t / 4) = (2 : ℝ) ^ (t / 2) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  have hmul := mul_le_mul hquarter2 hquarter1 (by positivity) (by positivity)
  rw [hsplit] at hmul
  linarith

/-- **Lecomte–Tan (2021) Corollary 24 (Unconditional for `1 ≤ w ≤ D`, `100 D ≤ u`):**
If `∀ d ≤ D, ∀ S, |S| = d → numCovers F S u ≤ B`, then
`∑_{d=0}^D ∑_{S ∈ S_{d, u}} f̂(S)² ≤ 2^{-u/2} · B` (in both `{±1}` and `{0, 1}` forms). -/
theorem cor24_twonorm_sum_le {n w D u : ℕ} (F : DNF n) (hw : F.hasVarWidth w)
    (hw1 : 1 ≤ w) (hwD : w ≤ D) (hu : 100 * D ≤ u) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ d ≤ D, ∀ S : Finset (Fin n), S.card = d → (numCovers F S u : ℝ) ≤ B) :
    (∑ d ∈ Finset.range (D + 1), ∑ S ∈ familySdu F w d u, (fourierCoeff (pm1 F.eval) S) ^ 2 ≤
      (2 : ℝ) ^ (-(u : ℝ) / 2) * B) ∧
    (∑ d ∈ Finset.range (D + 1), ∑ S ∈ familySdu F w d u, (fourierCoeff (bool01 F.eval) S) ^ 2 ≤
      (2 : ℝ) ^ (-(u : ℝ) / 2) * B) := by
  have hD1 : 1 ≤ D := hw1.trans hwD
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD1
  have hDu : D ≤ u := by omega
  have hpref :
      ((D + 1 : ℕ) : ℝ) * (((w * D + 1 : ℕ) : ℝ) ^ 2 * (Nat.choose u D : ℝ) * (2 : ℝ) ^ (3 * D)) ≤
        (2 : ℝ) ^ ((u : ℝ) / 2) := by
    have hDR : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
    have hwDR : (w : ℝ) ≤ (D : ℝ) := by exact_mod_cast hwD
    have hD1_le : ((D + 1 : ℕ) : ℝ) ≤ 2 * (D : ℝ) := by push_cast; linarith
    have hwD1_le : ((w * D + 1 : ℕ) : ℝ) ≤ 2 * (D : ℝ) ^ 2 := by
      push_cast
      have h1 : (w : ℝ) * (D : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith
      have h2 : (1 : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith
      linarith
    have hpoly : ((D + 1 : ℕ) : ℝ) * ((w * D + 1 : ℕ) : ℝ) ^ 2 ≤ (32 : ℝ) ^ D := by
      calc
        ((D + 1 : ℕ) : ℝ) * ((w * D + 1 : ℕ) : ℝ) ^ 2
            ≤ (2 * (D : ℝ)) * (2 * (D : ℝ) ^ 2) ^ 2 :=
              mul_le_mul hD1_le (pow_le_pow_left₀ (by positivity) hwD1_le 2)
                (by positivity) (by positivity)
        _ = 8 * (D : ℝ) ^ 5 := by ring
        _ ≤ (32 : ℝ) ^ D := eight_mul_pow_five_le_pow32 hD1
    have hch : (Nat.choose u D : ℝ) ≤ (Real.exp 1 * (u : ℝ) / (D : ℝ)) ^ D :=
      choose_le_e_mul_div_pow hD1 hDu
    have h23 : (2 : ℝ) ^ (3 * D) = (8 : ℝ) ^ D := by rw [pow_mul]; norm_num
    have ht100 : (100 : ℝ) ≤ (u : ℝ) / (D : ℝ) := by
      rw [le_div_iff₀ hDpos]; exact_mod_cast hu
    have hbase := const_mul_t_le_two_rpow_half ht100
    have hbase_pow : (256 * Real.exp 1 * ((u : ℝ) / (D : ℝ))) ^ D ≤ (2 : ℝ) ^ ((u : ℝ) / 2) := by
      calc
        (256 * Real.exp 1 * ((u : ℝ) / (D : ℝ))) ^ D
            ≤ ((2 : ℝ) ^ (((u : ℝ) / (D : ℝ)) / 2)) ^ D :=
              pow_le_pow_left₀ (by positivity) hbase D
        _ = (2 : ℝ) ^ ((((u : ℝ) / (D : ℝ)) / 2) * (D : ℝ)) := by
              rw [← Real.rpow_natCast _ D, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        _ = (2 : ℝ) ^ ((u : ℝ) / 2) := by
              congr 1; field_simp [ne_of_gt hDpos]
    calc
      ((D + 1 : ℕ) : ℝ) * (((w * D + 1 : ℕ) : ℝ) ^ 2 * (Nat.choose u D : ℝ) * (2 : ℝ) ^ (3 * D))
          = (((D + 1 : ℕ) : ℝ) * ((w * D + 1 : ℕ) : ℝ) ^ 2) *
              (2 : ℝ) ^ (3 * D) * (Nat.choose u D : ℝ) := by ring
      _ ≤ (32 : ℝ) ^ D * (8 : ℝ) ^ D * (Real.exp 1 * (u : ℝ) / (D : ℝ)) ^ D := by
            rw [h23]
            have h1 := mul_le_mul_of_nonneg_right hpoly (by positivity : (0 : ℝ) ≤ (8 : ℝ) ^ D)
            exact mul_le_mul h1 hch (Nat.cast_nonneg _) (by positivity)
      _ = (256 * Real.exp 1 * ((u : ℝ) / (D : ℝ))) ^ D := by
            rw [← mul_pow, ← mul_pow]; congr 1; ring
      _ ≤ (2 : ℝ) ^ ((u : ℝ) / 2) := hbase_pow
  have hpow_comb : (2 : ℝ) ^ ((u : ℝ) / 2) * (2 : ℝ)⁻¹ ^ u = (2 : ℝ) ^ (-(u : ℝ) / 2) := by
    rw [inv_pow, ← Real.rpow_natCast (2 : ℝ) u, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  have hmain : ∀ (g : (Fin n → Bool) → ℝ),
      (∀ d ≤ D, ∑ S ∈ familySdu F w d u, (fourierCoeff g S) ^ 2 ≤
        ((w * d + 1 : ℕ) : ℝ) ^ 2 * (Nat.choose u d : ℝ) * (2 : ℝ) ^ (3 * d) *
          (2 : ℝ)⁻¹ ^ u * B) →
      ∑ d ∈ Finset.range (D + 1), ∑ S ∈ familySdu F w d u, (fourierCoeff g S) ^ 2 ≤
        (2 : ℝ) ^ (-(u : ℝ) / 2) * B := by
    intro g hg
    have hterm : ∀ d ∈ Finset.range (D + 1),
        ∑ S ∈ familySdu F w d u, (fourierCoeff g S) ^ 2 ≤
          ((w * D + 1 : ℕ) : ℝ) ^ 2 * (Nat.choose u D : ℝ) * (2 : ℝ) ^ (3 * D) *
            (2 : ℝ)⁻¹ ^ u * B := by
      intro d hd
      have hdD : d ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      have h1 : ((w * d + 1 : ℕ) : ℝ) ^ 2 ≤ ((w * D + 1 : ℕ) : ℝ) ^ 2 := by
        apply pow_le_pow_left₀ (Nat.cast_nonneg _)
        exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_left w hdD) 1
      have h2 : (Nat.choose u d : ℝ) ≤ (Nat.choose u D : ℝ) := by
        exact_mod_cast choose_mono_le_half hdD (by omega)
      have h3 : (2 : ℝ) ^ (3 * d) ≤ (2 : ℝ) ^ (3 * D) :=
        pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 3 hdD)
      have hprod :
          ((w * d + 1 : ℕ) : ℝ) ^ 2 * (Nat.choose u d : ℝ) * (2 : ℝ) ^ (3 * d) ≤
            ((w * D + 1 : ℕ) : ℝ) ^ 2 * (Nat.choose u D : ℝ) * (2 : ℝ) ^ (3 * D) := by
        have h12 := mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
        exact mul_le_mul h12 h3 (by positivity) (by positivity)
      calc
        ∑ S ∈ familySdu F w d u, (fourierCoeff g S) ^ 2
            ≤ ((w * d + 1 : ℕ) : ℝ) ^ 2 * (Nat.choose u d : ℝ) * (2 : ℝ) ^ (3 * d) *
                (2 : ℝ)⁻¹ ^ u * B := hg d hdD
        _ ≤ ((w * D + 1 : ℕ) : ℝ) ^ 2 * (Nat.choose u D : ℝ) * (2 : ℝ) ^ (3 * D) *
                (2 : ℝ)⁻¹ ^ u * B := by
              have hfac : 0 ≤ (2 : ℝ)⁻¹ ^ u * B := by positivity
              nlinarith
    calc
      ∑ d ∈ Finset.range (D + 1), ∑ S ∈ familySdu F w d u, (fourierCoeff g S) ^ 2
          ≤ ∑ _d ∈ Finset.range (D + 1),
              (((w * D + 1 : ℕ) : ℝ) ^ 2 * (Nat.choose u D : ℝ) * (2 : ℝ) ^ (3 * D) *
                (2 : ℝ)⁻¹ ^ u * B) := Finset.sum_le_sum hterm
      _ = (((D + 1 : ℕ) : ℝ) *
            (((w * D + 1 : ℕ) : ℝ) ^ 2 * (Nat.choose u D : ℝ) * (2 : ℝ) ^ (3 * D))) *
            ((2 : ℝ)⁻¹ ^ u * B) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ (2 : ℝ) ^ ((u : ℝ) / 2) * ((2 : ℝ)⁻¹ ^ u * B) :=
            mul_le_mul_of_nonneg_right hpref (by positivity)
      _ = ((2 : ℝ) ^ ((u : ℝ) / 2) * (2 : ℝ)⁻¹ ^ u) * B := by ring
      _ = (2 : ℝ) ^ (-(u : ℝ) / 2) * B := by rw [hpow_comb]
  exact ⟨hmain _ (fun d hd => (lt21_lemma23_twonorm_Sdu F hw hB0 (hB d hd)).1),
    hmain _ (fun d hd => (lt21_lemma23_twonorm_Sdu F hw hB0 (hB d hd)).2)⟩

/-- Geometric tail bound `∑_{u = U + 1}^M 2^{-u / 4} ≤ 8 · 2^{-U / 4}`. -/
theorem geom_tail_quarter_le (U M : ℕ) :
    ∑ u ∈ Finset.Icc (U + 1) M, (2 : ℝ) ^ (-(u : ℝ) / 4) ≤ 8 * (2 : ℝ) ^ (-(U : ℝ) / 4) := by
  let r : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 4)
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r < 1 := by
    dsimp only [r]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hr4 : r ^ 4 = 1 / 2 := by
    dsimp only [r]
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp : -(1 : ℝ) / 4 * (4 : ℕ) = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one]; norm_num
  have h1mr : (1 / 8 : ℝ) ≤ 1 - r := by
    have hfac : (1 - r) * (1 + r + r ^ 2 + r ^ 3) = 1 / 2 := by
      have hdiff : (1 - r) * (1 + r + r ^ 2 + r ^ 3) = 1 - r ^ 4 := by ring
      rw [hdiff, hr4]; norm_num
    have hsum4 : 1 + r + r ^ 2 + r ^ 3 ≤ 4 := by
      have hr2 : r ^ 2 ≤ 1 := by nlinarith
      have hr3 : r ^ 3 ≤ 1 := by nlinarith
      linarith
    nlinarith
  have hpow_r : ∀ k : ℕ, (2 : ℝ) ^ (-(k : ℝ) / 4) = r ^ k := by
    intro k
    dsimp only [r]
    rw [← Real.rpow_natCast _ k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  simp_rw [hpow_r]
  by_cases hUM : M < U + 1
  · have hemp : Finset.Icc (U + 1) M = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity
  · have hlen : U + 1 ≤ M := Nat.le_of_not_lt hUM
    let L : ℕ := M - U
    have hIcc : Finset.Icc (U + 1) M = (Finset.range L).image (fun k => U + 1 + k) := by
      ext u
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨u - (U + 1), by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩; omega
    rw [hIcc, Finset.sum_image (fun a _ b _ hab => by omega)]
    have hfactor : ∑ k ∈ Finset.range L, r ^ (U + 1 + k) =
        r ^ (U + 1) * ∑ k ∈ Finset.range L, r ^ k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _; rw [pow_add]
    rw [hfactor]
    have hgeom : (1 - r) * ∑ k ∈ Finset.range L, r ^ k = 1 - r ^ L := by
      rw [mul_comm, geom_sum_mul_neg]
    have hsum_le : ∑ k ∈ Finset.range L, r ^ k ≤ 8 := by
      have hrL : 0 ≤ r ^ L := pow_nonneg (le_of_lt hr0) L
      nlinarith
    have hrU1 : r ^ (U + 1) ≤ r ^ U := by
      rw [pow_succ]; nlinarith [pow_nonneg (le_of_lt hr0) U]
    calc
      r ^ (U + 1) * ∑ k ∈ Finset.range L, r ^ k ≤ r ^ (U + 1) * 8 :=
        mul_le_mul_of_nonneg_left hsum_le (pow_nonneg (le_of_lt hr0) _)
      _ ≤ r ^ U * 8 := mul_le_mul_of_nonneg_right hrU1 (by norm_num)
      _ = 8 * r ^ U := by ring

/-- Lower bound `3 / 2 < Real.logb 2 3`. -/
theorem three_half_lt_logb2_three : (3 / 2 : ℝ) < Real.logb 2 3 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold Real.logb
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hlog2]
  have hpow : (2 : ℝ) ^ (3 : ℕ) < (3 : ℝ) ^ (2 : ℕ) := by norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- Helper: `D = ⌊32 w log₂(3 / ε)⌋` satisfies `48 ≤ D`, `w ≤ D`, and `log₂(3 / ε) ≤ D`
for all `1 ≤ w` and `0 < ε ≤ 1`. -/
private theorem lt21_D_bounds {w : ℕ} (hw1 : 1 ≤ w) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let D := Nat.floor (32 * (w : ℝ) * Real.logb 2 (3 / ε))
    48 ≤ D ∧ w ≤ D ∧ Real.logb 2 (3 / ε) ≤ (D : ℝ) ∧
      (D : ℝ) ≤ 32 * (w : ℝ) * Real.logb 2 (3 / ε) := by
  intro D
  have hwR : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw1
  have h3le : (3 : ℝ) ≤ 3 / ε := by rw [le_div_iff₀ hε0]; linarith
  have hlog_ge : (3 / 2 : ℝ) < Real.logb 2 (3 / ε) :=
    lt_of_lt_of_le three_half_lt_logb2_three
      (Real.logb_le_logb_of_le (by norm_num) (by norm_num) h3le)
  have h48 : (48 : ℝ) ≤ 32 * (w : ℝ) * Real.logb 2 (3 / ε) := by nlinarith
  have hD48 : 48 ≤ D := Nat.le_floor h48
  have hwD : w ≤ D := Nat.le_floor (by nlinarith)
  have hD_gt : 32 * (w : ℝ) * Real.logb 2 (3 / ε) - 1 < (D : ℝ) := by
    have := Nat.lt_floor_add_one (32 * (w : ℝ) * Real.logb 2 (3 / ε)); linarith
  have hlogD : Real.logb 2 (3 / ε) ≤ (D : ℝ) := by nlinarith
  have hDle : (D : ℝ) ≤ 32 * (w : ℝ) * Real.logb 2 (3 / ε) := Nat.floor_le (by positivity)
  exact ⟨hD48, hwD, hlogD, hDle⟩

/-- Helper: subadditivity of finite sums over unions of nonnegative real functions. -/
private theorem sum_union_le_of_nonneg {ι : Type*} [DecidableEq ι] {s t : Finset ι} {f : ι → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

/-- Helper: subadditivity of finite sums over `biUnion` of nonnegative real functions. -/
private theorem sum_biUnion_le_sum_of_nonneg {α ι : Type*} [DecidableEq ι]
    {s : Finset α} {t : α → Finset ι} {f : ι → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      exact (sum_union_le_of_nonneg hf).trans (add_le_add (le_refl _) ih)

/-- **Master Cover-Size Concentration Engine (`{0, 1}` Form):**
Given a width-`w` DNF `F` (`1 ≤ w`), `0 < ε ≤ 1`, `D = ⌊32 w log₂(3/ε)⌋`, and a threshold
`U ≥ 100 D` above which `numCovers F S u ≤ 2^{u / 4}` for every `|S| = d ≤ D`, `bool01 F.eval`
is `ε`-concentrated on a family `𝒮` of size at most
`(3 / ε) · ((D + 1)(U + 1)(w D + 1) · 2^{2 D} · (e U / D)^D)^2`. -/
theorem lt21_master_zeroOne_concentration {n w U : ℕ} (F : DNF n) (hw : F.hasVarWidth w)
    (hw1 : 1 ≤ w) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hU : 100 * Nat.floor (32 * (w : ℝ) * Real.logb 2 (3 / ε)) ≤ U)
    (hcov : ∀ u, U < u → u ≤ w * Nat.floor (32 * (w : ℝ) * Real.logb 2 (3 / ε)) →
      ∀ d ≤ Nat.floor (32 * (w : ℝ) * Real.logb 2 (3 / ε)),
      ∀ S : Finset (Fin n), S.card = d → (numCovers F S u : ℝ) ≤ (2 : ℝ) ^ ((u : ℝ) / 4)) :
    let D := Nat.floor (32 * (w : ℝ) * Real.logb 2 (3 / ε))
    let M : ℝ := ((D + 1 : ℕ) : ℝ) * ((U + 1 : ℕ) : ℝ) * ((w * D + 1 : ℕ) : ℝ) *
      (2 : ℝ) ^ (2 * D) * (Real.exp 1 * (U : ℝ) / (D : ℝ)) ^ D
    ∃ 𝒮 : Finset (Finset (Fin n)),
      (𝒮.card : ℝ) ≤ (3 / ε) * M ^ 2 ∧
      IsFourierConcentrated (bool01 F.eval) 𝒮 ε := by
  classical
  intro D M
  obtain ⟨hD48, hwD, hlogD, _⟩ := lt21_D_bounds hw1 hε0 hε1
  have hD48' : 48 ≤ D := hD48
  have hwD' : w ≤ D := hwD
  have hlogD' : Real.logb 2 (3 / ε) ≤ (D : ℝ) := hlogD
  have hU' : 100 * D ≤ U := hU
  have hD1 : 1 ≤ D := by omega
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD1
  let ℱ_low : Finset (Finset (Fin n)) :=
    (Finset.range (D + 1)).biUnion fun d =>
      (Finset.range (U + 1)).biUnion fun u => familySdu F w d u
  let ℱ_high : Finset (Finset (Fin n)) :=
    (Finset.Icc (U + 1) (w * D)).biUnion fun u =>
      (Finset.range (D + 1)).biUnion fun d => familySdu F w d u
  let ℱ_deg : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Finset (Fin n))).filter (fun S => D < S.card)
  -- Piece 1: High degree (`Fact 6`, `{0, 1}` form).
  have hdeg : ∑ S ∈ ℱ_deg, (fourierCoeff (bool01 F.eval) S) ^ 2 ≤ ε / 3 :=
    lt21_fact6_zeroOne_degree_concentration F hw hw1 hε0 hε1
  -- Piece 2: High modal cover size (`Corollary 24` + geometric tail).
  have hhigh : ∑ S ∈ ℱ_high, (fourierCoeff (bool01 F.eval) S) ^ 2 ≤ ε / 3 := by
    have hsum_split :
        ∑ S ∈ ℱ_high, (fourierCoeff (bool01 F.eval) S) ^ 2 ≤
          ∑ u ∈ Finset.Icc (U + 1) (w * D),
            ∑ d ∈ Finset.range (D + 1),
              ∑ S ∈ familySdu F w d u, (fourierCoeff (bool01 F.eval) S) ^ 2 := by
      calc
        ∑ S ∈ ℱ_high, (fourierCoeff (bool01 F.eval) S) ^ 2
            ≤ ∑ u ∈ Finset.Icc (U + 1) (w * D),
                ∑ S ∈ (Finset.range (D + 1)).biUnion (fun d => familySdu F w d u),
                  (fourierCoeff (bool01 F.eval) S) ^ 2 :=
              sum_biUnion_le_sum_of_nonneg fun _ => sq_nonneg _
        _ ≤ ∑ u ∈ Finset.Icc (U + 1) (w * D),
              ∑ d ∈ Finset.range (D + 1),
                ∑ S ∈ familySdu F w d u, (fourierCoeff (bool01 F.eval) S) ^ 2 :=
              Finset.sum_le_sum fun u _ =>
                sum_biUnion_le_sum_of_nonneg fun _ => sq_nonneg _
    have hterm_u : ∀ u ∈ Finset.Icc (U + 1) (w * D),
        ∑ d ∈ Finset.range (D + 1),
          ∑ S ∈ familySdu F w d u, (fourierCoeff (bool01 F.eval) S) ^ 2 ≤
          (2 : ℝ) ^ (-(u : ℝ) / 4) := by
      intro u hu
      have ⟨hu1, hu2⟩ := Finset.mem_Icc.mp hu
      have hcor := (cor24_twonorm_sum_le F hw hw1 hwD' (by omega)
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((u : ℝ) / 4))
        (fun d hd S hS => hcov u (by omega) hu2 d hd S hS)).2
      have hpow : (2 : ℝ) ^ (-(u : ℝ) / 2) * (2 : ℝ) ^ ((u : ℝ) / 4) =
          (2 : ℝ) ^ (-(u : ℝ) / 4) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      rwa [hpow] at hcor
    have h8 : 8 * (2 : ℝ) ^ (-(U : ℝ) / 4) ≤ ε / 3 := by
      have hUR : 100 * (D : ℝ) ≤ (U : ℝ) := by
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ).mpr hU')
      have hDR : (48 : ℝ) ≤ (D : ℝ) := by
        simpa only [Nat.cast_ofNat] using (Nat.cast_le (α := ℝ).mpr hD48')
      have hexp : 3 - (U : ℝ) / 4 ≤ -Real.logb 2 (3 / ε) := by linarith
      calc
        8 * (2 : ℝ) ^ (-(U : ℝ) / 4)
            = (2 : ℝ) ^ (3 : ℝ) * (2 : ℝ) ^ (-(U : ℝ) / 4) := by norm_num
        _ = (2 : ℝ) ^ (3 - (U : ℝ) / 4) := by
              rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
        _ ≤ (2 : ℝ) ^ (-Real.logb 2 (3 / ε)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        _ = ((2 : ℝ) ^ Real.logb 2 (3 / ε))⁻¹ := Real.rpow_neg (by norm_num) _
        _ = (3 / ε)⁻¹ := by
              rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
        _ = ε / 3 := by field_simp [ne_of_gt hε0]
    exact hsum_split.trans ((Finset.sum_le_sum hterm_u).trans
      ((geom_tail_quarter_le U (w * D)).trans h8))
  -- Piece 3: Low degree & low modal cover size (`Lemma 20` + `Fact 3`).
  have hL1 : ∑ S ∈ ℱ_low, |fourierCoeff (bool01 F.eval) S| ≤ M := by
    have hsplit :
        ∑ S ∈ ℱ_low, |fourierCoeff (bool01 F.eval) S| ≤
          ∑ d ∈ Finset.range (D + 1),
            ∑ u ∈ Finset.range (U + 1),
              ∑ S ∈ familySdu F w d u, |fourierCoeff (bool01 F.eval) S| := by
      calc
        ∑ S ∈ ℱ_low, |fourierCoeff (bool01 F.eval) S|
            ≤ ∑ d ∈ Finset.range (D + 1),
                ∑ S ∈ (Finset.range (U + 1)).biUnion (fun u => familySdu F w d u),
                  |fourierCoeff (bool01 F.eval) S| :=
              sum_biUnion_le_sum_of_nonneg fun _ => abs_nonneg _
        _ ≤ ∑ d ∈ Finset.range (D + 1),
              ∑ u ∈ Finset.range (U + 1),
                ∑ S ∈ familySdu F w d u, |fourierCoeff (bool01 F.eval) S| :=
              Finset.sum_le_sum fun d _ =>
                sum_biUnion_le_sum_of_nonneg fun _ => abs_nonneg _
    have hterm_du : ∀ d ∈ Finset.range (D + 1), ∀ u ∈ Finset.range (U + 1),
        ∑ S ∈ familySdu F w d u, |fourierCoeff (bool01 F.eval) S| ≤
          ((w * D + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * D) * (Real.exp 1 * (U : ℝ) / (D : ℝ)) ^ D := by
      intro d hd u hu
      have hdD : d ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      have huU : u ≤ U := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
      have h20 := (lt21_lemma20_onenorm_Sdu (d := d) (u := u) F hw).2
      have h1 : ((w * d + 1 : ℕ) : ℝ) ≤ ((w * D + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_left w hdD) 1
      have h2 : (Nat.choose u d : ℝ) ≤ (Real.exp 1 * (U : ℝ) / (D : ℝ)) ^ D := by
        have hch1 : Nat.choose u d ≤ Nat.choose U d := Nat.choose_le_choose d huU
        have hch2 : Nat.choose U d ≤ Nat.choose U D := choose_mono_le_half hdD (by omega)
        have hchR : (Nat.choose u d : ℝ) ≤ (Nat.choose U D : ℝ) := by
          exact_mod_cast hch1.trans hch2
        exact hchR.trans (choose_le_e_mul_div_pow hD1 (by omega))
      have h3 : (2 : ℝ) ^ (2 * d) ≤ (2 : ℝ) ^ (2 * D) :=
        pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 2 hdD)
      have h12 := mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
      have h123 := mul_le_mul h12 h3 (by positivity) (by positivity)
      calc
        ∑ S ∈ familySdu F w d u, |fourierCoeff (bool01 F.eval) S|
            ≤ ((w * d + 1 : ℕ) : ℝ) * (Nat.choose u d : ℝ) * (2 : ℝ) ^ (2 * d) := h20
        _ ≤ ((w * D + 1 : ℕ) : ℝ) * (Real.exp 1 * (U : ℝ) / (D : ℝ)) ^ D * (2 : ℝ) ^ (2 * D) := h123
        _ = ((w * D + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * D) *
              (Real.exp 1 * (U : ℝ) / (D : ℝ)) ^ D := by ring
    calc
      ∑ S ∈ ℱ_low, |fourierCoeff (bool01 F.eval) S|
          ≤ ∑ d ∈ Finset.range (D + 1),
              ∑ u ∈ Finset.range (U + 1),
                (((w * D + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * D) *
                  (Real.exp 1 * (U : ℝ) / (D : ℝ)) ^ D) :=
            hsplit.trans (Finset.sum_le_sum fun d hd =>
              Finset.sum_le_sum fun u hu => hterm_du d hd u hu)
      _ = M := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, M]; ring
  have hM0 : 0 ≤ M := by dsimp only [M]; positivity
  obtain ⟨𝒮, h𝒮_sub, h𝒮_card, h𝒮_err⟩ :=
    fact3_subset_one_norm_concentration (bool01 F.eval) ℱ_low hM0 (by linarith : 0 < ε / 3) hL1
  refine ⟨𝒮, ?_, ?_⟩
  · have heq : M ^ 2 / (ε / 3) = (3 / ε) * M ^ 2 := by field_simp [ne_of_gt hε0]
    rwa [heq] at h𝒮_card
  · unfold IsFourierConcentrated
    rw [Finset.compl_eq_univ_sdiff]
    have hcover : (Finset.univ : Finset (Finset (Fin n))) \ 𝒮 ⊆
        ℱ_deg ∪ (ℱ_high ∪ (ℱ_low \ 𝒮)) := by
      intro S hS
      have hSnot : S ∉ 𝒮 := (Finset.mem_sdiff.mp hS).2
      by_cases hgt : D < S.card
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hgt⟩)
      · apply Finset.mem_union_right
        have hdle : S.card ≤ D := Nat.le_of_not_lt hgt
        have hule : modalCoverSize F w S ≤ w * S.card := (modalCoverSize_spec F w S).1
        have hSmem : S ∈ familySdu F w S.card (modalCoverSize F w S) := by
          simp [familySdu]
        by_cases huU : modalCoverSize F w S ≤ U
        · apply Finset.mem_union_right
          refine Finset.mem_sdiff.mpr ⟨?_, hSnot⟩
          exact Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_range.mpr (Nat.lt_succ_of_le hdle),
            Finset.mem_biUnion.mpr ⟨modalCoverSize F w S,
              Finset.mem_range.mpr (Nat.lt_succ_of_le huU), hSmem⟩⟩
        · apply Finset.mem_union_left
          have huwD : modalCoverSize F w S ≤ w * D := hule.trans (Nat.mul_le_mul_left w hdle)
          exact Finset.mem_biUnion.mpr ⟨modalCoverSize F w S,
            Finset.mem_Icc.mpr ⟨by omega, huwD⟩,
            Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_range.mpr (Nat.lt_succ_of_le hdle), hSmem⟩⟩
    calc
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))) \ 𝒮, (fourierCoeff (bool01 F.eval) S) ^ 2
          ≤ ∑ S ∈ ℱ_deg ∪ (ℱ_high ∪ (ℱ_low \ 𝒮)), (fourierCoeff (bool01 F.eval) S) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => sq_nonneg _
      _ ≤ (∑ S ∈ ℱ_deg, (fourierCoeff (bool01 F.eval) S) ^ 2) +
            ∑ S ∈ ℱ_high ∪ (ℱ_low \ 𝒮), (fourierCoeff (bool01 F.eval) S) ^ 2 :=
            sum_union_le_of_nonneg fun _ => sq_nonneg _
      _ ≤ (∑ S ∈ ℱ_deg, (fourierCoeff (bool01 F.eval) S) ^ 2) +
            ((∑ S ∈ ℱ_high, (fourierCoeff (bool01 F.eval) S) ^ 2) +
              ∑ S ∈ ℱ_low \ 𝒮, (fourierCoeff (bool01 F.eval) S) ^ 2) := by
            gcongr
            exact sum_union_le_of_nonneg fun _ => sq_nonneg _
      _ ≤ ε / 3 + (ε / 3 + ε / 3) := by linarith
      _ = ε := by ring

/-- Helper: double-counting terms intersecting a subset `S` in a read-`k` DNF yields at most
`k · |S|` such terms. -/
theorem card_terms_touching_le {n k : ℕ} (F : DNF n) (hread : dnfHasRead F k)
    (S : Finset (Fin n)) :
    (Finset.univ.filter (fun j : Fin F.length => ((F.get j).vars ∩ S).Nonempty)).card ≤
      k * S.card := by
  have hsub : Finset.univ.filter (fun j : Fin F.length => ((F.get j).vars ∩ S).Nonempty) ⊆
      S.biUnion (fun v => Finset.univ.filter (fun j : Fin F.length => v ∈ (F.get j).vars)) := by
    intro j hj
    obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hj).2
    rw [Finset.mem_inter] at hv
    exact Finset.mem_biUnion.mpr ⟨v, hv.2, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hv.1⟩⟩
  calc
    (Finset.univ.filter (fun j : Fin F.length => ((F.get j).vars ∩ S).Nonempty)).card
        ≤ (S.biUnion (fun v => Finset.univ.filter (fun j : Fin F.length => v ∈ (F.get j).vars))).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ v ∈ S, (Finset.univ.filter (fun j : Fin F.length => v ∈ (F.get j).vars)).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ S, k := Finset.sum_le_sum fun v _ => hread v
    _ = S.card * k := by simp
    _ = k * S.card := Nat.mul_comm _ _

/-- Helper: double-counting variable incidences in a subset `𝒯` of terms of a read-`k` DNF
with `|⋃_{j ∈ 𝒯} T_j| = u` gives `∑_{j ∈ 𝒯} |T_j| ≤ k · u`. -/
theorem sum_vars_card_le_read_mul_union {n k : ℕ} (F : DNF n) (hread : dnfHasRead F k)
    (𝒯 : Finset (Fin F.length)) :
    ∑ j ∈ 𝒯, (F.get j).vars.card ≤ k * (𝒯.biUnion (fun j => (F.get j).vars)).card := by
  let U := 𝒯.biUnion (fun j => (F.get j).vars)
  have hswap :
      ∑ j ∈ 𝒯, (F.get j).vars.card =
        ∑ v ∈ U, (𝒯.filter (fun j => v ∈ (F.get j).vars)).card := by
    have h1 : ∀ j ∈ 𝒯, (F.get j).vars.card = ∑ v ∈ U, if v ∈ (F.get j).vars then 1 else 0 := by
      intro j hj
      rw [← Finset.card_filter]
      congr 1; ext v
      simp only [Finset.mem_filter]
      exact ⟨fun hv => ⟨Finset.mem_biUnion.mpr ⟨j, hj, hv⟩, hv⟩, fun h => h.2⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    rw [Finset.card_filter]
  rw [hswap]
  calc
    ∑ v ∈ U, (𝒯.filter (fun j => v ∈ (F.get j).vars)).card
        ≤ ∑ v ∈ U, (Finset.univ.filter (fun j : Fin F.length => v ∈ (F.get j).vars)).card :=
          Finset.sum_le_sum fun v _ => Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
    _ ≤ ∑ _v ∈ U, k := Finset.sum_le_sum fun v _ => hread v
    _ = U.card * k := by simp
    _ = k * U.card := Nat.mul_comm _ _

/-- Helper: any read-`0` DNF computes a constant Boolean function. -/
theorem dnf_eval_const_of_read_zero {n : ℕ} (F : DNF n) (hread : dnfHasRead F 0) :
    ∃ b : Bool, ∀ x : Fin n → Bool, F.eval x = b := by
  have hvar0 : ∀ T ∈ F, T.vars = ∅ := by
    intro T hT
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hT
    apply Finset.eq_empty_of_forall_notMem
    intro v hv
    have hpos : 0 < (Finset.univ.filter (fun j' : Fin F.length => v ∈ (F.get j').vars)).card :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hv⟩⟩
    have hle : (Finset.univ.filter (fun j' : Fin F.length => v ∈ (F.get j').vars)).card ≤ 0 :=
      hread v
    omega
  refine ⟨F.eval (fun _ => false), fun x => ?_⟩
  unfold DNF.eval
  clear hread
  induction F with
  | nil => rfl
  | cons T Ts ih =>
      simp only [List.any_cons]
      have hT0 : T.vars = ∅ := hvar0 T List.mem_cons_self
      rw [Term.eval_eq_of_eq_on_vars T (x := x) (y := fun _ => false)
        (fun v hv => by rw [hT0] at hv; cases hv),
        ih (fun U hU => hvar0 U (List.mem_cons_of_mem T hU))]

/-- Helper: in Regime A (`U = 100 D`), `(3 / ε) · M^2 ≤ 2^{800 w log₂(3 / ε)}`. -/
private theorem regimeA_size_bound {w : ℕ} (hw1 : 1 ≤ w) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let D := Nat.floor (32 * (w : ℝ) * Real.logb 2 (3 / ε))
    let U := 100 * D
    let M : ℝ := ((D + 1 : ℕ) : ℝ) * ((U + 1 : ℕ) : ℝ) * ((w * D + 1 : ℕ) : ℝ) *
      (2 : ℝ) ^ (2 * D) * (Real.exp 1 * (U : ℝ) / (D : ℝ)) ^ D
    (3 / ε) * M ^ 2 ≤ (2 : ℝ) ^ (800 * (w : ℝ) * Real.logb 2 (3 / ε)) := by
  intro D U M
  obtain ⟨hD48, hwD, hlogD, hDle⟩ := lt21_D_bounds hw1 hε0 hε1
  have hD48' : 48 ≤ D := hD48
  have hwD' : w ≤ D := hwD
  have hlogD' : Real.logb 2 (3 / ε) ≤ (D : ℝ) := hlogD
  have hDle' : (D : ℝ) ≤ 32 * (w : ℝ) * Real.logb 2 (3 / ε) := hDle
  have hD1 : 1 ≤ D := by omega
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD1
  have hDR : (48 : ℝ) ≤ (D : ℝ) := by
    simpa only [Nat.cast_ofNat] using (Nat.cast_le (α := ℝ).mpr hD48')
  have hwDR : (w : ℝ) ≤ (D : ℝ) := Nat.cast_le.mpr hwD'
  have hpoly : ((D + 1 : ℕ) : ℝ) * ((U + 1 : ℕ) : ℝ) * ((w * D + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ D := by
    have h1 : ((D + 1 : ℕ) : ℝ) ≤ 2 * (D : ℝ) := by push_cast; linarith
    have h2 : ((U + 1 : ℕ) : ℝ) ≤ 101 * (D : ℝ) := by
      dsimp only [U]; push_cast; linarith
    have h3 : ((w * D + 1 : ℕ) : ℝ) ≤ 2 * (D : ℝ) ^ 2 := by
      push_cast; nlinarith
    have h4 : ((D + 1 : ℕ) : ℝ) * ((U + 1 : ℕ) : ℝ) * ((w * D + 1 : ℕ) : ℝ) ≤
        408 * (D : ℝ) ^ 4 := by
      have h12 := mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
      have h123 := mul_le_mul h12 h3 (Nat.cast_nonneg _) (by positivity)
      nlinarith [pow_nonneg (le_of_lt hDpos) 4]
    exact h4.trans (poly4_le_two_pow (by omega))
  have hratio : Real.exp 1 * (U : ℝ) / (D : ℝ) ≤ (2 : ℝ) ^ (9 : ℕ) := by
    have hUcast : (U : ℝ) = 100 * (D : ℝ) := by dsimp only [U]; push_cast; ring
    rw [hUcast]
    have hsimp : Real.exp 1 * (100 * (D : ℝ)) / (D : ℝ) = 100 * Real.exp 1 := by
      field_simp [ne_of_gt hDpos]
    rw [hsimp]
    have he : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
    norm_num; linarith
  have hM_le : M ≤ (2 : ℝ) ^ (12 * D) := by
    dsimp only [M]
    have hrpow : (Real.exp 1 * (U : ℝ) / (D : ℝ)) ^ D ≤ ((2 : ℝ) ^ (9 : ℕ)) ^ D :=
      pow_le_pow_left₀ (by positivity) hratio D
    have h1 := mul_le_mul_of_nonneg_right hpoly (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * D))
    have h2 := mul_le_mul h1 hrpow (by positivity) (by positivity)
    calc
      ((D + 1 : ℕ) : ℝ) * ((U + 1 : ℕ) : ℝ) * ((w * D + 1 : ℕ) : ℝ) *
          (2 : ℝ) ^ (2 * D) * (Real.exp 1 * (U : ℝ) / (D : ℝ)) ^ D
          ≤ (2 : ℝ) ^ D * (2 : ℝ) ^ (2 * D) * ((2 : ℝ) ^ (9 : ℕ)) ^ D := h2
      _ = (2 : ℝ) ^ (12 * D) := by
            rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
  have h3e : 3 / ε ≤ (2 : ℝ) ^ D := by
    calc
      3 / ε = (2 : ℝ) ^ Real.logb 2 (3 / ε) :=
        (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
      _ ≤ (2 : ℝ) ^ (D : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlogD
      _ = (2 : ℝ) ^ D := Real.rpow_natCast 2 D
  have h25D : (3 / ε) * M ^ 2 ≤ (2 : ℝ) ^ (25 * D) := by
    have hM2 : M ^ 2 ≤ ((2 : ℝ) ^ (12 * D)) ^ 2 :=
      pow_le_pow_left₀ (by dsimp only [M]; positivity) hM_le 2
    calc
      (3 / ε) * M ^ 2 ≤ (2 : ℝ) ^ D * ((2 : ℝ) ^ (12 * D)) ^ 2 :=
        mul_le_mul h3e hM2 (sq_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (25 * D) := by rw [← pow_mul, ← pow_add]; congr 1; omega
  calc
    (3 / ε) * M ^ 2 ≤ (2 : ℝ) ^ (25 * D) := h25D
    _ = (2 : ℝ) ^ ((25 * D : ℕ) : ℝ) := (Real.rpow_natCast 2 (25 * D)).symm
    _ ≤ (2 : ℝ) ^ (800 * (w : ℝ) * Real.logb 2 (3 / ε)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          push_cast; linarith

/-! ## Section 3: `Lemma 25`, `Theorem 26`, and `Theorem 1` (General Read-`k` DNFs) -/

/-- **Lecomte–Tan (2021) Lemma 25 (Repaired Binomial-Tail Cover Bound for General Read-`k` DNFs):**
For every read-`k` DNF `F` (`1 ≤ k`) and every `S : Finset (Fin n)` of size `d` and `u : ℕ`,
`numCovers F S u ≤ (e · k)^d`. -/
theorem lt21_lemma25_numCovers_le {n k u : ℕ} (F : DNF n) (hk : 1 ≤ k)
    (hread : dnfHasRead F k) (S : Finset (Fin n)) :
    (numCovers F S u : ℝ) ≤ (Real.exp 1 * (k : ℝ)) ^ S.card := by
  by_cases hd0 : S.card = 0
  · rw [hd0, pow_zero]
    have hSemp : S = ∅ := Finset.card_eq_zero.mp hd0
    have hsub : coverSet F S u ⊆ {∅} := by
      intro 𝒯 h𝒯
      have hle : 𝒯.card ≤ 0 := hd0 ▸ (Finset.mem_filter.mp h𝒯).2.2.1
      exact Finset.mem_singleton.mpr (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle))
    have hcard : numCovers F S u ≤ 1 := by
      unfold numCovers
      exact (Finset.card_le_card hsub).trans (by simp)
    exact_mod_cast hcard
  · have hd1 : 1 ≤ S.card := Nat.pos_of_ne_zero hd0
    let A : Finset (Fin F.length) :=
      Finset.univ.filter (fun j : Fin F.length => ((F.get j).vars ∩ S).Nonempty)
    have hAcard : A.card ≤ k * S.card := card_terms_touching_le F hread S
    have hm0 : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hd1
    have hmN : (S.card : ℝ) ≤ ((k * S.card : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_left S.card hk
    have hcov_in : ∀ 𝒯 ∈ coverSet F S u, 𝒯 ⊆ A ∧ (𝒯.card : ℝ) ≤ (S.card : ℝ) := by
      intro 𝒯 h𝒯
      have hm := (Finset.mem_filter.mp h𝒯).2
      refine ⟨fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, hm.2.2.2 j hj⟩, ?_⟩
      exact_mod_cast hm.2.1
    have hbound := card_subsets_le_e_mul_div_pow A (coverSet F S u) hAcard hm0 hmN hcov_in
    have hsimp : Real.exp 1 * ((k * S.card : ℕ) : ℝ) / (S.card : ℝ) = Real.exp 1 * (k : ℝ) := by
      rw [Nat.cast_mul]; field_simp [ne_of_gt hm0]
    rw [hsimp, Real.rpow_natCast] at hbound
    exact hbound

/-- **Lecomte–Tan (2021) Theorem 26 (Width-`w` Read-`k` DNF Concentration, `{0, 1}` Form):**
Every variable-width-`w` read-`k` DNF (`1 ≤ w`, `0 < ε ≤ 1`) has its `{0, 1}` representation
`ε`-concentrated on at most `(log₂(k + 2) + 1)^{928 w log₂(3 / ε)}` Fourier coefficients. -/
theorem lt21_theorem26_width_readk_dnf {n w k : ℕ} (F : DNF n) (hw : F.hasVarWidth w)
    (hw1 : 1 ≤ w) (hread : dnfHasRead F k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    IsFourierConcentratedOn (bool01 F.eval)
      ((Real.logb 2 ((k + 2 : ℕ) : ℝ) + 1) ^ (928 * (w : ℝ) * Real.logb 2 (3 / ε))) ε := by
  let L : ℝ := Real.logb 2 ((k + 2 : ℕ) : ℝ)
  have hL1 : 1 ≤ L := by
    dsimp only [L]
    have h2le : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by push_cast; linarith
    calc
      (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 ((k + 2 : ℕ) : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2le
  by_cases hk0 : k = 0
  · subst hk0
    obtain ⟨b, hb⟩ := dnf_eval_const_of_read_zero F hread
    have hconst : bool01 F.eval = bool01 (fun _ : Fin n → Bool => b) := by
      funext x; simp [bool01, hb x]
    rw [hconst]
    have hexp_nn : 0 ≤ 928 * (w : ℝ) * Real.logb 2 (3 / ε) := by
      have h3e : (1 : ℝ) ≤ 3 / ε := by rw [one_le_div hε0]; linarith
      have : 0 ≤ Real.logb 2 (3 / ε) := Real.logb_nonneg (by norm_num) h3e
      positivity
    have hge1 : (1 : ℝ) ≤ (L + 1) ^ (928 * (w : ℝ) * Real.logb 2 (3 / ε)) :=
      Real.one_le_rpow (by linarith) hexp_nn
    exact ⟨{∅}, by rw [Finset.card_singleton, Nat.cast_one]; exact hge1,
      (const_bool_fourierConcentrated b).1.trans (le_of_lt hε0)⟩
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    let D := Nat.floor (32 * (w : ℝ) * Real.logb 2 (3 / ε))
    obtain ⟨hD48, hwD, hlogD, hDle⟩ := lt21_D_bounds hw1 hε0 hε1
    have hD48' : 48 ≤ D := hD48
    have hwD' : w ≤ D := hwD
    have hlogD' : Real.logb 2 (3 / ε) ≤ (D : ℝ) := hlogD
    have hDle' : (D : ℝ) ≤ 32 * (w : ℝ) * Real.logb 2 (3 / ε) := hDle
    have hD1 : 1 ≤ D := by omega
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD1
    let U := Nat.ceil (100 * (D : ℝ) * L)
    have hUge : 100 * D ≤ U := by
      have h1 : ((100 * D : ℕ) : ℝ) ≤ 100 * (D : ℝ) * L := by
        push_cast; nlinarith
      exact Nat.cast_le.mp (h1.trans (Nat.le_ceil _))
    have hcov : ∀ u, U < u → u ≤ w * D → ∀ d ≤ D, ∀ S : Finset (Fin n), S.card = d →
        (numCovers F S u : ℝ) ≤ (2 : ℝ) ^ ((u : ℝ) / 4) := by
      intro u hu _ d hd S hSc
      have h25 := lt21_lemma25_numCovers_le (u := u) F hk1 hread S
      rw [hSc] at h25
      have hek : Real.exp 1 * (k : ℝ) ≤ ((k + 2 : ℕ) : ℝ) ^ 2 := by
        have he : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
        have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        push_cast; nlinarith
      have hpow1 : (Real.exp 1 * (k : ℝ)) ^ d ≤ (2 : ℝ) ^ (2 * (D : ℝ) * L) := by
        calc
          (Real.exp 1 * (k : ℝ)) ^ d
              ≤ (((k + 2 : ℕ) : ℝ) ^ 2) ^ d := pow_le_pow_left₀ (by positivity) hek d
          _ = ((k + 2 : ℕ) : ℝ) ^ (2 * d) := (pow_mul _ 2 d).symm
          _ ≤ ((k + 2 : ℕ) : ℝ) ^ (2 * D) :=
                pow_le_pow_right₀ (by push_cast; linarith) (Nat.mul_le_mul_left 2 hd)
          _ = ((2 : ℝ) ^ L) ^ (2 * D) := by
                rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
          _ = (2 : ℝ) ^ (L * ((2 * D : ℕ) : ℝ)) := by
                rw [← Real.rpow_natCast _ (2 * D), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          _ = (2 : ℝ) ^ (2 * (D : ℝ) * L) := by congr 1; push_cast; ring
      have huR : 100 * (D : ℝ) * L ≤ (u : ℝ) :=
        (Nat.le_ceil (100 * (D : ℝ) * L)).trans (Nat.cast_le.mpr (le_of_lt hu))
      have hpow2 : (2 : ℝ) ^ (2 * (D : ℝ) * L) ≤ (2 : ℝ) ^ ((u : ℝ) / 4) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      exact h25.trans (hpow1.trans hpow2)
    obtain ⟨𝒮, h𝒮_card, h𝒮_on⟩ := lt21_master_zeroOne_concentration F hw hw1 hε0 hε1 hUge hcov
    refine ⟨𝒮, ?_, h𝒮_on⟩
    -- Simplify `(3 / ε) * M^2 ≤ (L + 1)^{928 w log₂(3 / ε)}`.
    have hDR : (48 : ℝ) ≤ (D : ℝ) := by
      simpa only [Nat.cast_ofNat] using (Nat.cast_le (α := ℝ).mpr hD48')
    have hwDR : (w : ℝ) ≤ (D : ℝ) := Nat.cast_le.mpr hwD'
    have hUle : (U : ℝ) ≤ 101 * (D : ℝ) * L := by
      have hceil : (U : ℝ) < 100 * (D : ℝ) * L + 1 := Nat.ceil_lt_add_one (by positivity)
      nlinarith
    have hpoly : ((D + 1 : ℕ) : ℝ) * ((U + 1 : ℕ) : ℝ) * ((w * D + 1 : ℕ) : ℝ) ≤
        (2 : ℝ) ^ D * L := by
      have h1 : ((D + 1 : ℕ) : ℝ) ≤ 2 * (D : ℝ) := by push_cast; linarith
      have h2 : ((U + 1 : ℕ) : ℝ) ≤ 102 * (D : ℝ) * L := by push_cast; nlinarith
      have h3 : ((w * D + 1 : ℕ) : ℝ) ≤ 2 * (D : ℝ) ^ 2 := by push_cast; nlinarith
      have h4 : ((D + 1 : ℕ) : ℝ) * ((U + 1 : ℕ) : ℝ) * ((w * D + 1 : ℕ) : ℝ) ≤
          (408 * (D : ℝ) ^ 4) * L := by
        have h12 := mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
        have h123 := mul_le_mul h12 h3 (Nat.cast_nonneg _) (by positivity)
        linarith
      exact h4.trans (mul_le_mul_of_nonneg_right (poly4_le_two_pow (by omega)) (by linarith))
    have hratio : Real.exp 1 * (U : ℝ) / (D : ℝ) ≤ (2 : ℝ) ^ (9 : ℕ) * L := by
      rw [div_le_iff₀ hDpos]
      have he : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
      have hmul : Real.exp 1 * (U : ℝ) ≤ 3 * (101 * (D : ℝ) * L) :=
        mul_le_mul (le_of_lt he) hUle (Nat.cast_nonneg _) (by norm_num)
      norm_num at *
      nlinarith
    have hL2 : (2 : ℝ) ≤ L + 1 := by linarith
    have hLL1 : L ≤ L + 1 := by linarith
    let M : ℝ := ((D + 1 : ℕ) : ℝ) * ((U + 1 : ℕ) : ℝ) * ((w * D + 1 : ℕ) : ℝ) *
      (2 : ℝ) ^ (2 * D) * (Real.exp 1 * (U : ℝ) / (D : ℝ)) ^ D
    have hM_le : M ≤ (L + 1) ^ (14 * D) := by
      dsimp only [M]
      have hrpow : (Real.exp 1 * (U : ℝ) / (D : ℝ)) ^ D ≤ ((2 : ℝ) ^ (9 : ℕ) * L) ^ D :=
        pow_le_pow_left₀ (by positivity) hratio D
      have h1 := mul_le_mul_of_nonneg_right hpoly (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * D))
      have h2 := mul_le_mul h1 hrpow (by positivity) (by positivity)
      have hL1_le : L ≤ (L + 1) ^ D := by
        calc
          L ≤ L + 1 := hLL1
          _ = (L + 1) ^ (1 : ℕ) := (pow_one _).symm
          _ ≤ (L + 1) ^ D := pow_le_pow_right₀ (by linarith) hD1
      calc
        ((D + 1 : ℕ) : ℝ) * ((U + 1 : ℕ) : ℝ) * ((w * D + 1 : ℕ) : ℝ) *
            (2 : ℝ) ^ (2 * D) * (Real.exp 1 * (U : ℝ) / (D : ℝ)) ^ D
            ≤ (2 : ℝ) ^ D * L * (2 : ℝ) ^ (2 * D) * ((2 : ℝ) ^ (9 : ℕ) * L) ^ D := h2
        _ = (2 : ℝ) ^ (12 * D) * (L ^ D * L) := by
              have h12 : (2 : ℝ) ^ D * (2 : ℝ) ^ (2 * D) * ((2 : ℝ) ^ (9 : ℕ)) ^ D =
                  (2 : ℝ) ^ (12 * D) := by
                rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
              rw [mul_pow]
              calc
                (2 : ℝ) ^ D * L * (2 : ℝ) ^ (2 * D) * (((2 : ℝ) ^ (9 : ℕ)) ^ D * L ^ D)
                    = ((2 : ℝ) ^ D * (2 : ℝ) ^ (2 * D) * ((2 : ℝ) ^ (9 : ℕ)) ^ D) *
                        (L ^ D * L) := by ring
                _ = (2 : ℝ) ^ (12 * D) * (L ^ D * L) := by rw [h12]
        _ ≤ (L + 1) ^ (12 * D) * ((L + 1) ^ D * (L + 1) ^ D) := by
              apply mul_le_mul (pow_le_pow_left₀ (by norm_num) hL2 (12 * D))
              · exact mul_le_mul (pow_le_pow_left₀ (by linarith) hLL1 D) hL1_le (by linarith) (by positivity)
              · positivity
              · positivity
        _ = (L + 1) ^ (14 * D) := by rw [← pow_add, ← pow_add]; congr 1; omega
    have h3e : 3 / ε ≤ (L + 1) ^ D := by
      calc
        3 / ε = (2 : ℝ) ^ Real.logb 2 (3 / ε) :=
          (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
        _ ≤ (2 : ℝ) ^ (D : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlogD'
        _ = (2 : ℝ) ^ D := Real.rpow_natCast 2 D
        _ ≤ (L + 1) ^ D := pow_le_pow_left₀ (by norm_num) hL2 D
    calc
      (𝒮.card : ℝ) ≤ (3 / ε) * M ^ 2 := h𝒮_card
      _ ≤ (L + 1) ^ D * ((L + 1) ^ (14 * D)) ^ 2 :=
            mul_le_mul h3e (pow_le_pow_left₀ (by dsimp only [M]; positivity) hM_le 2)
              (sq_nonneg _) (by positivity)
      _ = (L + 1) ^ (29 * D) := by rw [← pow_mul, ← pow_add]; congr 1; omega
      _ = (L + 1) ^ ((29 * D : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (L + 1) ^ (928 * (w : ℝ) * Real.logb 2 (3 / ε)) := by
            apply Real.rpow_le_rpow_of_exponent_le (by linarith)
            push_cast; linarith

/-- **Lecomte–Tan (2021) Theorem 26 (`{±1}` Bridge):**
Same width-`w` read-`k` DNF concentration in the `{±1}` convention via `zeroOne_to_pm1_concentratedOn`. -/
theorem lt21_theorem26_width_readk_dnf_pm1 {n w k : ℕ} (F : DNF n) (hw : F.hasVarWidth w)
    (hw1 : 1 ≤ w) (hread : dnfHasRead F k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    IsFourierConcentratedOn (pm1 F.eval)
      ((Real.logb 2 ((k + 2 : ℕ) : ℝ) + 1) ^ (928 * (w : ℝ) * Real.logb 2 (12 / ε)) + 1) ε := by
  have h := lt21_theorem26_width_readk_dnf F hw hw1 hread (ε := ε / 4) (by linarith) (by linarith)
  have hdiv : (3 : ℝ) / (ε / 4) = 12 / ε := by field_simp [ne_of_gt hε0]; ring
  rw [hdiv] at h
  exact zeroOne_to_pm1_concentratedOn h

/-- **Lecomte–Tan (2021) Theorem 1 (Size-`s` Read-`k` DNF Concentration, `{0, 1}` Form):**
Every `s`-term read-`k` DNF (`1 ≤ s`, `0 < ε ≤ 1`) has its `{0, 1}` representation
`ε`-concentrated on `(4 s / ε)^{1856 log₂(log₂(k + 2) + 1) log₂(12 / ε)}` Fourier coefficients. -/
theorem lt21_theorem1_size_readk_dnf {n s k : ℕ} (F : DNF n) (hs : 1 ≤ s) (hF : F.length ≤ s)
    (hread : dnfHasRead F k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    IsFourierConcentratedOn (bool01 F.eval)
      ((4 * (s : ℝ) / ε) ^
        (1856 * Real.logb 2 (Real.logb 2 ((k + 2 : ℕ) : ℝ) + 1) * Real.logb 2 (12 / ε))) ε := by
  have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have h4s_ge4 : (4 : ℝ) ≤ 4 * (s : ℝ) / ε := by rw [le_div_iff₀ hε0]; nlinarith
  have hlog4s_ge2 : (2 : ℝ) ≤ Real.logb 2 (4 * (s : ℝ) / ε) := by
    calc
      (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
      _ ≤ Real.logb 2 (4 * (s : ℝ) / ε) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num; exact h4s_ge4)
  let w : ℕ := max 1 (Nat.ceil (Real.logb 2 (4 * (s : ℝ) / ε)))
  have hw1 : 1 ≤ w := le_max_left _ _
  have hw_ge : Real.logb 2 ((s : ℝ) / (ε / 4)) ≤ (w : ℝ) := by
    have heq : (s : ℝ) / (ε / 4) = 4 * (s : ℝ) / ε := by field_simp [ne_of_gt hε0]
    rw [heq]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hw_le : (w : ℝ) ≤ 2 * Real.logb 2 (4 * (s : ℝ) / ε) := by
    dsimp only [w]
    have hceil : (Nat.ceil (Real.logb 2 (4 * (s : ℝ) / ε)) : ℝ) <
        Real.logb 2 (4 * (s : ℝ) / ε) + 1 := Nat.ceil_lt_add_one (by linarith)
    rcases max_cases 1 (Nat.ceil (Real.logb 2 (4 * (s : ℝ) / ε))) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; push_cast; linarith
    · rw [h]; linarith
  let Ft := dnfTruncateWidth F w
  have h5 := lt21_fact5_width_truncation (w := w) F hread
  have hdis : disagreeProb F.eval Ft.eval ≤ ε / 4 :=
    lt21_fact5_eps_approx F hs hF hread (ε := ε / 4) (by linarith) hw_ge
  obtain ⟨𝒮, hcard, hon⟩ := lt21_theorem26_width_readk_dnf Ft h5.1 hw1 h5.2.2.1
    (ε := ε / 4) (by linarith) (by linarith)
  have hdiv : (3 : ℝ) / (ε / 4) = 12 / ε := by field_simp [ne_of_gt hε0]; ring
  rw [hdiv] at hcard
  have hconc := lt21_fact4_zeroOne hdis hon
  have hε_eq : 2 * (ε / 4 + ε / 4) = ε := by ring
  rw [hε_eq] at hconc
  refine ⟨𝒮, ?_, hconc⟩
  let L : ℝ := Real.logb 2 ((k + 2 : ℕ) : ℝ)
  have hL1 : 1 ≤ L := by
    dsimp only [L]
    have h2le : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by push_cast; linarith
    calc
      (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 ((k + 2 : ℕ) : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2le
  have hlog12 : 0 ≤ Real.logb 2 (12 / ε) :=
    Real.logb_nonneg (by norm_num) (by rw [one_le_div hε0]; linarith)
  have hbase_eq :
      (L + 1) ^ (1856 * Real.logb 2 (4 * (s : ℝ) / ε) * Real.logb 2 (12 / ε)) =
        (4 * (s : ℝ) / ε) ^ (1856 * Real.logb 2 (L + 1) * Real.logb 2 (12 / ε)) := by
    have hL1_pos : 0 < L + 1 := by linarith
    have h4s_pos : 0 < 4 * (s : ℝ) / ε := by positivity
    conv_lhs => rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hL1_pos]
    conv_rhs => rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) h4s_pos]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  calc
    (𝒮.card : ℝ) ≤ (L + 1) ^ (928 * (w : ℝ) * Real.logb 2 (12 / ε)) := hcard
    _ ≤ (L + 1) ^ (1856 * Real.logb 2 (4 * (s : ℝ) / ε) * Real.logb 2 (12 / ε)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by linarith)
          nlinarith
    _ = (4 * (s : ℝ) / ε) ^ (1856 * Real.logb 2 (L + 1) * Real.logb 2 (12 / ε)) := hbase_eq

/-- **Lecomte–Tan (2021) Theorem 1 (`{±1}` Bridge):**
`{±1}` concentration of every `s`-term read-`k` DNF via `zeroOne_to_pm1_concentratedOn`. -/
theorem lt21_theorem1_size_readk_dnf_pm1 {n s k : ℕ} (F : DNF n) (hs : 1 ≤ s) (hF : F.length ≤ s)
    (hread : dnfHasRead F k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    IsFourierConcentratedOn (pm1 F.eval)
      ((16 * (s : ℝ) / ε) ^
        (1856 * Real.logb 2 (Real.logb 2 ((k + 2 : ℕ) : ℝ) + 1) * Real.logb 2 (48 / ε)) + 1) ε := by
  have h := lt21_theorem1_size_readk_dnf F hs hF hread (ε := ε / 4) (by linarith) (by linarith)
  have h16 : 4 * (s : ℝ) / (ε / 4) = 16 * (s : ℝ) / ε := by field_simp [ne_of_gt hε0]; ring
  have h48 : (12 : ℝ) / (ε / 4) = 48 / ε := by field_simp [ne_of_gt hε0]; ring
  rw [h16, h48] at h
  exact zeroOne_to_pm1_concentratedOn h

/-! ## Section 4: `Theorem 27` (Uniform-Width Read-`k` DNFs via Repaired Tail Bound) -/

/-- **Repaired `Theorem 27` Cover Count Bound:**
For a uniform variable-width-`w` read-`k` DNF (`1 ≤ w`, `1 ≤ k`, `k ≤ w / (4 log₂(e w))`),
every `S : Finset (Fin n)` and `u ≥ 1` satisfy `numCovers F S u ≤ 2^{u / 4}`. -/
theorem lt21_thm27_numCovers_le {n w k u : ℕ} (F : DNF n) (huni : dnfHasExactVarWidth F w)
    (hw1 : 1 ≤ w) (hk1 : 1 ≤ k) (hread : dnfHasRead F k) (hu1 : 1 ≤ u)
    (hk_le : (k : ℝ) ≤ (w : ℝ) / (4 * Real.logb 2 (Real.exp 1 * (w : ℝ))))
    (S : Finset (Fin n)) :
    (numCovers F S u : ℝ) ≤ (2 : ℝ) ^ ((u : ℝ) / 4) := by
  by_cases hemp : coverSet F S u = ∅
  · unfold numCovers; rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
  · obtain ⟨𝒯₀, h𝒯₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    have h𝒯₀m := (Finset.mem_filter.mp h𝒯₀).2
    have hSu : S.card ≤ u := by
      rw [← h𝒯₀m.2.2.1]; exact Finset.card_le_card h𝒯₀m.1
    let A : Finset (Fin F.length) :=
      Finset.univ.filter (fun j : Fin F.length => ((F.get j).vars ∩ S).Nonempty)
    have hAcard : A.card ≤ k * u :=
      (card_terms_touching_le F hread S).trans (Nat.mul_le_mul_left k hSu)
    let m : ℝ := (k : ℝ) * (u : ℝ) / (w : ℝ)
    have hwpos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw1
    have hwR : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw1
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hupos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu1
    have hm0 : 0 < m := by dsimp only [m]; positivity
    have hmN : m ≤ ((k * u : ℕ) : ℝ) := by
      dsimp only [m]
      rw [Nat.cast_mul, div_le_iff₀ hwpos]
      have hku_nn : (0 : ℝ) ≤ (k : ℝ) * (u : ℝ) := by positivity
      nlinarith
    have hcov_in : ∀ 𝒯 ∈ coverSet F S u, 𝒯 ⊆ A ∧ (𝒯.card : ℝ) ≤ m := by
      intro 𝒯 h𝒯
      have hm := (Finset.mem_filter.mp h𝒯).2
      refine ⟨fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, hm.2.2.2 j hj⟩, ?_⟩
      have hdc := sum_vars_card_le_read_mul_union F hread 𝒯
      rw [hm.2.2.1] at hdc
      have hsum_w : ∑ j ∈ 𝒯, (F.get j).vars.card = 𝒯.card * w := by
        have hconst : ∀ j ∈ 𝒯, (F.get j).vars.card = w := fun j _ =>
          huni (F.get j) (List.get_mem F j)
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
      rw [hsum_w] at hdc
      have hdcR : (𝒯.card : ℝ) * (w : ℝ) ≤ (k : ℝ) * (u : ℝ) := by exact_mod_cast hdc
      exact (le_div_iff₀ hwpos).mpr hdcR
    have htail := card_subsets_le_e_mul_div_pow A (coverSet F S u) hAcard hm0 hmN hcov_in
    have hsimp : Real.exp 1 * ((k * u : ℕ) : ℝ) / m = Real.exp 1 * (w : ℝ) := by
      dsimp only [m]; rw [Nat.cast_mul]; field_simp [ne_of_gt hwpos, ne_of_gt hkpos, ne_of_gt hupos]
    rw [hsimp] at htail
    have hew_gt1 : 1 < Real.exp 1 * (w : ℝ) := by
      have he : (2 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
      nlinarith
    have hlog_pos : 0 < Real.logb 2 (Real.exp 1 * (w : ℝ)) :=
      Real.logb_pos (by norm_num) hew_gt1
    have hexp_le : m * Real.logb 2 (Real.exp 1 * (w : ℝ)) ≤ (u : ℝ) / 4 := by
      have hk4 : (k : ℝ) * (4 * Real.logb 2 (Real.exp 1 * (w : ℝ))) ≤ (w : ℝ) :=
        (le_div_iff₀ (by positivity)).mp hk_le
      dsimp only [m]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hwpos (by norm_num : (0 : ℝ) < 4)]
      nlinarith
    calc
      (numCovers F S u : ℝ) ≤ (Real.exp 1 * (w : ℝ)) ^ m := htail
      _ = ((2 : ℝ) ^ Real.logb 2 (Real.exp 1 * (w : ℝ))) ^ m := by
            rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
      _ = (2 : ℝ) ^ (Real.logb 2 (Real.exp 1 * (w : ℝ)) * m) :=
            (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) _ _).symm
      _ ≤ (2 : ℝ) ^ ((u : ℝ) / 4) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- **Lecomte–Tan (2021) Theorem 27 (Uniform-Width Read-`k` DNF Concentration, `{0, 1}` Form):**
Every uniform variable-width-`w` read-`k` DNF (`1 ≤ w`, `k ≤ w / (4 log₂(e w))`, `0 < ε ≤ 1`)
has its `{0, 1}` representation `ε`-concentrated on `2^{800 w log₂(3 / ε)}` coefficients. -/
theorem lt21_theorem27_uniform_width_dnf {n w k : ℕ} (F : DNF n)
    (huni : dnfHasExactVarWidth F w) (hw1 : 1 ≤ w) (hread : dnfHasRead F k)
    (hk_le : (k : ℝ) ≤ (w : ℝ) / (4 * Real.logb 2 (Real.exp 1 * (w : ℝ))))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    IsFourierConcentratedOn (bool01 F.eval)
      ((2 : ℝ) ^ (800 * (w : ℝ) * Real.logb 2 (3 / ε))) ε := by
  by_cases hk0 : k = 0
  · subst hk0
    obtain ⟨b, hb⟩ := dnf_eval_const_of_read_zero F hread
    have hconst : bool01 F.eval = bool01 (fun _ : Fin n → Bool => b) := by
      funext x; simp [bool01, hb x]
    rw [hconst]
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (800 * (w : ℝ) * Real.logb 2 (3 / ε)) := by
      have h3e : (1 : ℝ) ≤ 3 / ε := by rw [one_le_div hε0]; linarith
      have : 0 ≤ Real.logb 2 (3 / ε) := Real.logb_nonneg (by norm_num) h3e
      exact Real.one_le_rpow (by norm_num) (by positivity)
    exact ⟨{∅}, by simpa using hge1, (const_bool_fourierConcentrated b).1.trans (le_of_lt hε0)⟩
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hw : F.hasVarWidth w := fun T hT => le_of_eq (huni T hT)
    let D := Nat.floor (32 * (w : ℝ) * Real.logb 2 (3 / ε))
    obtain ⟨hD48, _, _, _⟩ := lt21_D_bounds hw1 hε0 hε1
    obtain ⟨𝒮, hcard, hon⟩ := lt21_master_zeroOne_concentration (U := 100 * D) F hw hw1 hε0 hε1
      le_rfl (fun u hu _ _ _ S _ =>
        lt21_thm27_numCovers_le F huni hw1 hk1 hread (by omega) hk_le S)
    exact ⟨𝒮, hcard.trans (regimeA_size_bound hw1 hε0 hε1), hon⟩

/-- **Lecomte–Tan (2021) Theorem 27 (`{±1}` Bridge):**
Uniform variable-width-`w` read-`k` DNF concentration in the `{±1}` convention. -/
theorem lt21_theorem27_uniform_width_dnf_pm1 {n w k : ℕ} (F : DNF n)
    (huni : dnfHasExactVarWidth F w) (hw1 : 1 ≤ w) (hread : dnfHasRead F k)
    (hk_le : (k : ℝ) ≤ (w : ℝ) / (4 * Real.logb 2 (Real.exp 1 * (w : ℝ))))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    IsFourierConcentratedOn (pm1 F.eval)
      ((2 : ℝ) ^ (800 * (w : ℝ) * Real.logb 2 (12 / ε)) + 1) ε := by
  have h := lt21_theorem27_uniform_width_dnf F huni hw1 hread hk_le
    (ε := ε / 4) (by linarith) (by linarith)
  have hdiv : (3 : ℝ) / (ε / 4) = 12 / ε := by field_simp [ne_of_gt hε0]; ring
  rw [hdiv] at h
  exact zeroOne_to_pm1_concentratedOn h

/-! ## Section 5: `Theorem 30` & `Theorem 2` (Mansour's Conjecture for Small-Read DNFs) -/

/-- Monotonicity of `t ↦ log(t) / t` on `[e, ∞)`: if `e ≤ x ≤ y`, then `log y / y ≤ log x / x`. -/
theorem log_div_anti {x y : ℝ} (hx : Real.exp 1 ≤ x) (hxy : x ≤ y) :
    Real.log y / y ≤ Real.log x / x := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
  have hlogx : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx
  have hsub := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
  rw [Real.log_div (ne_of_gt hy0) (ne_of_gt hx0)] at hsub
  have hmul : x * (Real.log y - Real.log x) ≤ y - x := by
    have h1 := mul_le_mul_of_nonneg_left hsub (le_of_lt hx0)
    have h2 : x * (y / x - 1) = y - x := by field_simp [ne_of_gt hx0]
    linarith
  have hxy_log : y - x ≤ (y - x) * Real.log x := by nlinarith
  rw [div_le_div_iff₀ hy0 hx0]
  nlinarith

/-- Base-2 form of `log_div_anti`: if `e ≤ x ≤ y`, then `log₂ y / y ≤ log₂ x / x`. -/
theorem logb2_div_anti {x y : ℝ} (hx : Real.exp 1 ≤ x) (hxy : x ≤ y) :
    Real.logb 2 y / y ≤ Real.logb 2 x / x := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold Real.logb
  have h := log_div_anti hx hxy
  have h1 : Real.log y / Real.log 2 / y = (Real.log y / y) / Real.log 2 := by ring
  have h2 : Real.log x / Real.log 2 / x = (Real.log x / x) / Real.log 2 := by ring
  rw [h1, h2]
  exact div_le_div_of_nonneg_right h (le_of_lt hlog2)

/-- Elementary comparison `Real.log (4 / ε) < Real.logb 2 (3 / ε)` for all `0 < ε ≤ 1`. -/
theorem log_four_div_lt_logb2_three_div {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    Real.log (4 / ε) < Real.logb 2 (3 / ε) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 7 / 10 := by have := Real.log_two_lt_d9; linarith
  have hlog3_gt : 1 < Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by have := Real.exp_one_lt_d9; linarith)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [this, Real.log_pow]; push_cast; ring
  have hlog_eps_le : Real.log ε ≤ 0 := Real.log_nonpos (le_of_lt hε0) hε1
  unfold Real.logb
  rw [lt_div_iff₀ hlog2_pos, Real.log_div (by norm_num) (ne_of_gt hε0),
    Real.log_div (by norm_num) (ne_of_gt hε0), hlog4]
  nlinarith

/-- Guarded `log₂(b) / b ≤ log₂(a) / a` comparison covering BOTH `4 ≤ w < 8` (`a ∈ [2, 3)`)
and `8 ≤ w` (`a ≥ 3 > e`) whenever `3100 w ≤ Z`. -/
theorem logb2_ratio_le_of_width_ge4 {w : ℕ} (hw4 : 4 ≤ w) {Z : ℝ} (hZ : 3100 * (w : ℝ) ≤ Z) :
    Real.logb 2 (Real.logb 2 Z) / Real.logb 2 Z ≤
      Real.logb 2 (Real.logb 2 (w : ℝ)) / Real.logb 2 (w : ℝ) := by
  have he_lt3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
  have hwR : (4 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw4
  have hZpos : 0 < Z := by linarith
  by_cases hw8 : 8 ≤ w
  · have ha3 : (3 : ℝ) ≤ Real.logb 2 (w : ℝ) := by
      calc
        (3 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (3 : ℕ)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
        _ ≤ Real.logb 2 (w : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num; exact hw8)
    have hab : Real.logb 2 (w : ℝ) ≤ Real.logb 2 Z :=
      Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
    exact logb2_div_anti (le_of_lt (lt_of_lt_of_le he_lt3 ha3)) hab
  · have hw_le8 : w ≤ 8 := Nat.le_of_lt (Nat.lt_of_not_ge hw8)
    have ha_ge2 : (2 : ℝ) ≤ Real.logb 2 (w : ℝ) := by
      calc
        (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
        _ ≤ Real.logb 2 (w : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num; exact hw4)
    have ha_le3 : Real.logb 2 (w : ℝ) ≤ 3 := by
      calc
        Real.logb 2 (w : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ (3 : ℕ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by linarith) (by norm_num; exact hw_le8)
        _ = 3 := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
    have hlog_a_ge1 : (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 (w : ℝ)) := by
      calc
        (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        _ ≤ Real.logb 2 (Real.logb 2 (w : ℝ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) ha_ge2
    have hlhs_ge : (1 / 3 : ℝ) ≤ Real.logb 2 (Real.logb 2 (w : ℝ)) / Real.logb 2 (w : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) (by linarith)]
      nlinarith
    have hZ_ge : (2 : ℝ) ^ (13 : ℕ) ≤ Z := by norm_num; linarith
    have hb_ge13 : (13 : ℝ) ≤ Real.logb 2 Z := by
      calc
        (13 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (13 : ℕ)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
        _ ≤ Real.logb 2 Z := Real.logb_le_logb_of_le (by norm_num) (by positivity) hZ_ge
    have hanti := logb2_div_anti (by linarith : Real.exp 1 ≤ (13 : ℝ)) hb_ge13
    have hlog13_le4 : Real.logb 2 (13 : ℝ) ≤ 4 := by
      calc
        Real.logb 2 (13 : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
        _ = 4 := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
    have hrhs_le : Real.logb 2 (13 : ℝ) / 13 ≤ 1 / 3 := by linarith
    exact (hanti.trans hrhs_le).trans hlhs_ge

/-- **Repaired `Theorem 30` Cover Count Bound:**
For a cleaned read-`k` DNF `Fc` (`1 ≤ k`, `4 ≤ w`) with
`∑_j 2^{-|T_j|} ≤ k ln(4 / ε)`, `k ≤ log₂ w / (16 log₂(log₂ w))`, and
`u > 100 ⌊32 w log₂(3 / ε)⌋`, every `S : Finset (Fin n)` satisfies `numCovers Fc S u ≤ 2^{u / 4}`. -/
private theorem lt21_thm30_numCovers_le {n w k u : ℕ} (Fc : DNF n)
    (hw4 : 4 ≤ w) (hk1 : 1 ≤ k) (hFc_read : dnfHasRead Fc k)
    (hk_le : (k : ℝ) ≤ Real.logb 2 (w : ℝ) / (16 * Real.logb 2 (Real.logb 2 (w : ℝ))))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hsum_inv : ∑ j : Fin Fc.length, (2 : ℝ)⁻¹ ^ (Fc.get j).vars.card ≤
      (k : ℝ) * Real.log (4 / ε))
    (hu : 100 * Nat.floor (32 * (w : ℝ) * Real.logb 2 (3 / ε)) < u)
    (S : Finset (Fin n)) :
    (numCovers Fc S u : ℝ) ≤ (2 : ℝ) ^ ((u : ℝ) / 4) := by
  by_cases hemp : coverSet Fc S u = ∅
  · unfold numCovers; rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
  · obtain ⟨𝒯₀, h𝒯₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    have h𝒯₀m := (Finset.mem_filter.mp h𝒯₀).2
    have hSu : S.card ≤ u := by
      rw [← h𝒯₀m.2.2.1]; exact Finset.card_le_card h𝒯₀m.1
    let A : Finset (Fin Fc.length) :=
      Finset.univ.filter (fun j : Fin Fc.length => ((Fc.get j).vars ∩ S).Nonempty)
    have hAcard : A.card ≤ k * u :=
      (card_terms_touching_le Fc hFc_read S).trans (Nat.mul_le_mul_left k hSu)
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hwR : (4 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw4
    have hlog4e_pos : 0 < Real.log (4 / ε) :=
      Real.log_pos (by rw [one_lt_div hε0]; linarith)
    have hlog4e_lt := log_four_div_lt_logb2_three_div hε0 hε1
    have h3le : (3 : ℝ) ≤ 3 / ε := by rw [le_div_iff₀ hε0]; linarith
    have hlog3e_ge : (3 / 2 : ℝ) < Real.logb 2 (3 / ε) :=
      lt_of_lt_of_le three_half_lt_logb2_three
        (Real.logb_le_logb_of_le (by norm_num) (by norm_num) h3le)
    let D := Nat.floor (32 * (w : ℝ) * Real.logb 2 (3 / ε))
    have hD_gt : 31 * (w : ℝ) * Real.logb 2 (3 / ε) ≤ (D : ℝ) := by
      have hlt := Nat.lt_floor_add_one (32 * (w : ℝ) * Real.logb 2 (3 / ε))
      nlinarith
    have hu_ge : 3100 * (w : ℝ) * Real.logb 2 (3 / ε) ≤ (u : ℝ) := by
      have huR : 100 * (D : ℝ) ≤ (u : ℝ) := by
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ).mpr (le_of_lt hu))
      linarith
    have hupos : (0 : ℝ) < (u : ℝ) := by nlinarith
    let Fval : ℝ := (k : ℝ) * Real.log (4 / ε)
    let v : ℝ := (k : ℝ) * (u : ℝ)
    let Z : ℝ := (u : ℝ) / Real.log (4 / ε)
    have hZ_eq : v / Fval = Z := by
      dsimp only [v, Fval, Z]; field_simp [ne_of_gt hkpos, ne_of_gt hlog4e_pos]
    have hZ_ge : 3100 * (w : ℝ) ≤ Z := by
      dsimp only [Z]
      rw [le_div_iff₀ hlog4e_pos]
      have : 3100 * (w : ℝ) * Real.log (4 / ε) ≤ 3100 * (w : ℝ) * Real.logb 2 (3 / ε) :=
        mul_le_mul_of_nonneg_left (le_of_lt hlog4e_lt) (by positivity)
      exact this.trans hu_ge
    have hZ_big : (2 : ℝ) ^ (13 : ℕ) ≤ Z := by norm_num; linarith
    have hlogZ_ge13 : (13 : ℝ) ≤ Real.logb 2 Z := by
      calc
        (13 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (13 : ℕ)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
        _ ≤ Real.logb 2 Z := Real.logb_le_logb_of_le (by norm_num) (by positivity) hZ_big
    have hFval_pos : 0 < Fval := by dsimp only [Fval]; positivity
    have hFval_lt_v : Fval < v := by
      have h1 : 1 < v / Fval := by rw [hZ_eq]; linarith
      exact (one_lt_div hFval_pos).mp h1
    let m : ℝ := 4 * (k : ℝ) * (u : ℝ) / Real.logb 2 Z
    have hm0 : 0 < m := by dsimp only [m]; positivity
    have hmN : m ≤ ((k * u : ℕ) : ℝ) := by
      dsimp only [m]
      rw [Nat.cast_mul, div_le_iff₀ (by linarith)]
      have hku_nn : (0 : ℝ) ≤ (k : ℝ) * (u : ℝ) := by positivity
      nlinarith
    have hcov_in : ∀ 𝒯 ∈ coverSet Fc S u, 𝒯 ⊆ A ∧ (𝒯.card : ℝ) ≤ m := by
      intro 𝒯 h𝒯
      have hm := (Finset.mem_filter.mp h𝒯).2
      refine ⟨fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, hm.2.2.2 j hj⟩, ?_⟩
      have hsum1 : ∑ j ∈ 𝒯, ((Fc.get j).vars.card : ℝ) ≤ v := by
        have hdc := sum_vars_card_le_read_mul_union Fc hFc_read 𝒯
        rw [hm.2.2.1] at hdc
        dsimp only [v]
        rw [← Nat.cast_sum, ← Nat.cast_mul]
        exact Nat.cast_le.mpr hdc
      have hsum2 : ∑ j ∈ 𝒯, (2 : ℝ)⁻¹ ^ (Fc.get j).vars.card ≤ Fval :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ 𝒯)
          fun _ _ _ => by positivity).trans hsum_inv
      have h29 := lt21_lemma29_combinatorial 𝒯 (fun j => (Fc.get j).vars.card)
        hFval_pos hFval_lt_v hsum1 hsum2
      rw [hZ_eq] at h29
      simpa [m, v, mul_assoc] using h29
    have htail := card_subsets_le_e_mul_div_pow A (coverSet Fc S u) hAcard hm0 hmN hcov_in
    have hbase_le : Real.exp 1 * ((k * u : ℕ) : ℝ) / m ≤ Real.logb 2 Z := by
      have he_lt4 : Real.exp 1 < 4 := by have := Real.exp_one_lt_d9; linarith
      have heq : Real.exp 1 * ((k * u : ℕ) : ℝ) / m = (Real.exp 1 / 4) * Real.logb 2 Z := by
        dsimp only [m]; rw [Nat.cast_mul]
        field_simp [ne_of_gt hkpos, ne_of_gt hupos, ne_of_gt (by linarith : 0 < Real.logb 2 Z)]
      rw [heq]; nlinarith
    have hpow1 : (Real.exp 1 * ((k * u : ℕ) : ℝ) / m) ^ m ≤ (Real.logb 2 Z) ^ m :=
      Real.rpow_le_rpow (by positivity) hbase_le (le_of_lt hm0)
    have hratio := logb2_ratio_le_of_width_ge4 hw4 hZ_ge
    have ha_ge2 : (2 : ℝ) ≤ Real.logb 2 (w : ℝ) := by
      calc
        (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
        _ ≤ Real.logb 2 (w : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num; exact hw4)
    have hlog_a_pos : 0 < Real.logb 2 (Real.logb 2 (w : ℝ)) :=
      Real.logb_pos (by norm_num) (by linarith)
    have hk_mul : 4 * (k : ℝ) * (Real.logb 2 (Real.logb 2 (w : ℝ)) / Real.logb 2 (w : ℝ)) ≤
        1 / 4 := by
      have h1 : (k : ℝ) * (16 * Real.logb 2 (Real.logb 2 (w : ℝ))) ≤ Real.logb 2 (w : ℝ) :=
        (le_div_iff₀ (by positivity)).mp hk_le
      rw [← mul_div_assoc, div_le_div_iff₀ (by linarith : 0 < Real.logb 2 (w : ℝ))
        (by norm_num : (0 : ℝ) < 4)]
      linarith
    have hexp_le : Real.logb 2 (Real.logb 2 Z) * m ≤ (u : ℝ) / 4 := by
      have hrew : Real.logb 2 (Real.logb 2 Z) * m =
          (u : ℝ) * (4 * (k : ℝ) * (Real.logb 2 (Real.logb 2 Z) / Real.logb 2 Z)) := by
        dsimp only [m]; ring
      rw [hrew]
      have hstep : 4 * (k : ℝ) * (Real.logb 2 (Real.logb 2 Z) / Real.logb 2 Z) ≤ 1 / 4 :=
        (mul_le_mul_of_nonneg_left hratio (by positivity)).trans hk_mul
      nlinarith
    calc
      (numCovers Fc S u : ℝ) ≤ (Real.exp 1 * ((k * u : ℕ) : ℝ) / m) ^ m := htail
      _ ≤ (Real.logb 2 Z) ^ m := hpow1
      _ = ((2 : ℝ) ^ Real.logb 2 (Real.logb 2 Z)) ^ m := by
            rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
      _ = (2 : ℝ) ^ (Real.logb 2 (Real.logb 2 Z) * m) :=
            (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) _ _).symm
      _ ≤ (2 : ℝ) ^ ((u : ℝ) / 4) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le

/-- **Lecomte–Tan (2021) Theorem 30 (General Width-`w` Small-Read DNF Concentration, `{0, 1}` Form):**
For every variable-width-`w` read-`k` DNF with `4 ≤ w` and
`k ≤ log₂ w / (16 log₂(log₂ w))`, and every `0 < ε ≤ 1`, `bool01 F.eval` is `ε`-concentrated on
`2^{800 w log₂(3 / ε)}` Fourier coefficients (handling biased DNFs `Pr[F = 1] ≥ 1 - ε/4` via
explicit constant-`1` fallback). -/
theorem lt21_theorem30_small_read_width_dnf {n w k : ℕ} (F : DNF n) (hw : F.hasVarWidth w)
    (hw4 : 4 ≤ w) (hread : dnfHasRead F k)
    (hk_le : (k : ℝ) ≤ Real.logb 2 (w : ℝ) / (16 * Real.logb 2 (Real.logb 2 (w : ℝ))))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    IsFourierConcentratedOn (bool01 F.eval)
      ((2 : ℝ) ^ (800 * (w : ℝ) * Real.logb 2 (3 / ε))) ε := by
  have hw1 : 1 ≤ w := by omega
  have h1_le_bound : (1 : ℝ) ≤ (2 : ℝ) ^ (800 * (w : ℝ) * Real.logb 2 (3 / ε)) := by
    have h3e : (1 : ℝ) ≤ 3 / ε := by rw [one_le_div hε0]; linarith
    have : 0 ≤ Real.logb 2 (3 / ε) := Real.logb_nonneg (by norm_num) h3e
    exact Real.one_le_rpow (by norm_num) (by positivity)
  -- Drop contradictory terms without changing `F.eval`, width, or read.
  let Fc := dnfClean F
  have hFc_eval : Fc.eval = F.eval := funext (dnfClean_eval F)
  have hFc_w : Fc.hasVarWidth w := dnfClean_hasVarWidth hw
  have hFc_read : dnfHasRead Fc k := dnfClean_hasRead hread
  have hFc_nc : ∀ T ∈ Fc, T.isContradictory = false := fun _ hT => dnfClean_not_contradictory F hT
  rw [← hFc_eval]
  -- Explicit biased-DNF fallback: if `Pr[Fc = 1] ≥ 1 - ε / 4`, approximate by constant `true`.
  by_cases hbias : 1 - ε / 4 ≤ acceptProb Fc.eval
  · let g : (Fin n → Bool) → Bool := fun _ => true
    have hdis : disagreeProb Fc.eval g ≤ ε / 4 := by
      unfold acceptProb at hbias
      unfold disagreeProb
      have hcomp :
          (Finset.univ.filter (fun x : Fin n → Bool => Fc.eval x ≠ g x)).card +
            (Finset.univ.filter (fun x : Fin n → Bool => Fc.eval x = true)).card = 2 ^ n := by
        rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
        calc
          ∑ x : Fin n → Bool, ((if Fc.eval x ≠ g x then 1 else 0) +
              (if Fc.eval x = true then 1 else 0))
              = ∑ _x : Fin n → Bool, 1 := by
                apply Finset.sum_congr rfl; intro x _; dsimp only [g]; cases Fc.eval x <;> decide
          _ = 2 ^ n := by simp
      have hcompR :
          ((Finset.univ.filter (fun x : Fin n → Bool => Fc.eval x ≠ g x)).card : ℝ) +
            ((Finset.univ.filter (fun x : Fin n → Bool => Fc.eval x = true)).card : ℝ) =
            (2 : ℝ) ^ n := by exact_mod_cast hcomp
      have hpow : (2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
      have hmul := congrArg ((2 : ℝ)⁻¹ ^ n * ·) hcompR
      rw [mul_add, hpow] at hmul
      linarith
    have hconc := lt21_fact4_zeroOne hdis (const_bool_fourierConcentrated true).1
    exact ⟨{∅}, by simpa using h1_le_bound, hconc.trans (by linarith)⟩
  · -- Unbiased branch: `acceptProb Fc.eval < 1 - ε / 4 < 1`.
    have hlt_bias : acceptProb Fc.eval < 1 - ε / 4 := lt_of_not_ge hbias
    by_cases hk0 : k = 0
    · subst hk0
      obtain ⟨b, hb⟩ := dnf_eval_const_of_read_zero Fc hFc_read
      have hconst : bool01 Fc.eval = bool01 (fun _ : Fin n → Bool => b) := by
        funext x; simp [bool01, hb x]
      rw [hconst]
      exact ⟨{∅}, by simpa using h1_le_bound,
        (const_bool_fourierConcentrated b).1.trans (le_of_lt hε0)⟩
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have hst19 := lt21_fact28_st19_readk_dnf Fc hk1 hFc_read hFc_nc (by linarith)
      have hlog_le : Real.log (1 / (1 - acceptProb Fc.eval)) ≤ Real.log (4 / ε) := by
        apply Real.log_le_log (div_pos one_pos (by linarith))
        rw [div_le_div_iff₀ (by linarith) hε0]
        linarith
      have hsum_inv : ∑ j : Fin Fc.length, (2 : ℝ)⁻¹ ^ (Fc.get j).vars.card ≤
          (k : ℝ) * Real.log (4 / ε) :=
        hst19.trans (mul_le_mul_of_nonneg_left hlog_le (le_of_lt hkpos))
      let D := Nat.floor (32 * (w : ℝ) * Real.logb 2 (3 / ε))
      obtain ⟨𝒮, hcard, hon⟩ := lt21_master_zeroOne_concentration (U := 100 * D) Fc hFc_w hw1
        hε0 hε1 le_rfl (fun u hu _ _ _ S _ =>
          lt21_thm30_numCovers_le Fc hw4 hk1 hFc_read hk_le hε0 hε1 hsum_inv hu S)
      exact ⟨𝒮, hcard.trans (regimeA_size_bound hw1 hε0 hε1), hon⟩

/-- **Lecomte–Tan (2021) Theorem 30 (`{±1}` Bridge):**
Small-read width-`w` DNF concentration in the `{±1}` convention. -/
theorem lt21_theorem30_small_read_width_dnf_pm1 {n w k : ℕ} (F : DNF n) (hw : F.hasVarWidth w)
    (hw4 : 4 ≤ w) (hread : dnfHasRead F k)
    (hk_le : (k : ℝ) ≤ Real.logb 2 (w : ℝ) / (16 * Real.logb 2 (Real.logb 2 (w : ℝ))))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    IsFourierConcentratedOn (pm1 F.eval)
      ((2 : ℝ) ^ (800 * (w : ℝ) * Real.logb 2 (12 / ε)) + 1) ε := by
  have h := lt21_theorem30_small_read_width_dnf F hw hw4 hread hk_le
    (ε := ε / 4) (by linarith) (by linarith)
  have hdiv : (3 : ℝ) / (ε / 4) = 12 / ε := by field_simp [ne_of_gt hε0]; ring
  rw [hdiv] at h
  exact zeroOne_to_pm1_concentratedOn h

/-- **Lecomte–Tan (2021) Theorem 2 (Mansour's Conjecture for Small-Read DNFs, `{0, 1}` Form):**
Let `w = max 4 ⌈log₂(4 s / ε)⌉`. Every `s`-term read-`k` DNF (`1 ≤ s`, `0 < ε ≤ 1`) with
`k ≤ log₂ w / (16 log₂(log₂ w))` has its `{0, 1}` representation `ε`-concentrated on
`(4 s / ε)^{1600 log₂(12 / ε)}` Fourier coefficients. -/
theorem lt21_theorem2_small_read_size_dnf {n s k : ℕ} (F : DNF n) (hs : 1 ≤ s) (hF : F.length ≤ s)
    (hread : dnfHasRead F k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hk_le :
      let w := max 4 (Nat.ceil (Real.logb 2 (4 * (s : ℝ) / ε)))
      (k : ℝ) ≤ Real.logb 2 (w : ℝ) / (16 * Real.logb 2 (Real.logb 2 (w : ℝ)))) :
    IsFourierConcentratedOn (bool01 F.eval)
      ((4 * (s : ℝ) / ε) ^ (1600 * Real.logb 2 (12 / ε))) ε := by
  have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have h4s_ge4 : (4 : ℝ) ≤ 4 * (s : ℝ) / ε := by rw [le_div_iff₀ hε0]; nlinarith
  have hlog4s_ge2 : (2 : ℝ) ≤ Real.logb 2 (4 * (s : ℝ) / ε) := by
    calc
      (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
      _ ≤ Real.logb 2 (4 * (s : ℝ) / ε) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num; exact h4s_ge4)
  let w : ℕ := max 4 (Nat.ceil (Real.logb 2 (4 * (s : ℝ) / ε)))
  have hw4 : 4 ≤ w := le_max_left _ _
  have hw_ge : Real.logb 2 ((s : ℝ) / (ε / 4)) ≤ (w : ℝ) := by
    have heq : (s : ℝ) / (ε / 4) = 4 * (s : ℝ) / ε := by field_simp [ne_of_gt hε0]
    rw [heq]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 4 _))
  have hw_le : (w : ℝ) ≤ 2 * Real.logb 2 (4 * (s : ℝ) / ε) := by
    dsimp only [w]
    have hceil : (Nat.ceil (Real.logb 2 (4 * (s : ℝ) / ε)) : ℝ) <
        Real.logb 2 (4 * (s : ℝ) / ε) + 1 := Nat.ceil_lt_add_one (by linarith)
    rcases max_cases 4 (Nat.ceil (Real.logb 2 (4 * (s : ℝ) / ε))) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; push_cast; linarith
    · rw [h]; linarith
  let Ft := dnfTruncateWidth F w
  have h5 := lt21_fact5_width_truncation (w := w) F hread
  have hdis : disagreeProb F.eval Ft.eval ≤ ε / 4 :=
    lt21_fact5_eps_approx F hs hF hread (ε := ε / 4) (by linarith) hw_ge
  obtain ⟨𝒮, hcard, hon⟩ := lt21_theorem30_small_read_width_dnf Ft h5.1 hw4 h5.2.2.1 hk_le
    (ε := ε / 4) (by linarith) (by linarith)
  have hdiv : (3 : ℝ) / (ε / 4) = 12 / ε := by field_simp [ne_of_gt hε0]; ring
  rw [hdiv] at hcard
  have hconc := lt21_fact4_zeroOne hdis hon
  have hε_eq : 2 * (ε / 4 + ε / 4) = ε := by ring
  rw [hε_eq] at hconc
  refine ⟨𝒮, ?_, hconc⟩
  have hlog12 : 0 ≤ Real.logb 2 (12 / ε) :=
    Real.logb_nonneg (by norm_num) (by rw [one_le_div hε0]; linarith)
  have hbase_eq :
      (2 : ℝ) ^ (1600 * Real.logb 2 (4 * (s : ℝ) / ε) * Real.logb 2 (12 / ε)) =
        (4 * (s : ℝ) / ε) ^ (1600 * Real.logb 2 (12 / ε)) := by
    have h4s_pos : 0 < 4 * (s : ℝ) / ε := by positivity
    conv_rhs => rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) h4s_pos]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  calc
    (𝒮.card : ℝ) ≤ (2 : ℝ) ^ (800 * (w : ℝ) * Real.logb 2 (12 / ε)) := hcard
    _ ≤ (2 : ℝ) ^ (1600 * Real.logb 2 (4 * (s : ℝ) / ε) * Real.logb 2 (12 / ε)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          nlinarith
    _ = (4 * (s : ℝ) / ε) ^ (1600 * Real.logb 2 (12 / ε)) := hbase_eq

/-- **Lecomte–Tan (2021) Theorem 2 (Direct `log log(s/ε) / log log log(s/ε)` Hypothesis):**
Whenever `256 ≤ 4 s / ε` (`1 ≤ s`, `0 < ε ≤ 1`), every `s`-term read-`k` DNF with
`k ≤ log₂(log₂(4 s / ε)) / (16 log₂(log₂(log₂(4 s / ε))))` satisfies Mansour's Conjecture bound
`(4 s / ε)^{1600 log₂(12 / ε)}` (directly in terms of `s` and `ε`). -/
theorem lt21_theorem2_mansour_read_bound {n s k : ℕ} (F : DNF n) (hs : 1 ≤ s) (hF : F.length ≤ s)
    (hread : dnfHasRead F k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hbig : (256 : ℝ) ≤ 4 * (s : ℝ) / ε)
    (hk_le : (k : ℝ) ≤
      Real.logb 2 (Real.logb 2 (4 * (s : ℝ) / ε)) /
        (16 * Real.logb 2 (Real.logb 2 (Real.logb 2 (4 * (s : ℝ) / ε))))) :
    IsFourierConcentratedOn (bool01 F.eval)
      ((4 * (s : ℝ) / ε) ^ (1600 * Real.logb 2 (12 / ε))) ε := by
  apply lt21_theorem2_small_read_size_dnf F hs hF hread hε0 hε1
  intro w
  have hlog_ge8 : (8 : ℝ) ≤ Real.logb 2 (4 * (s : ℝ) / ε) := by
    calc
      (8 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (8 : ℕ)) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
      _ ≤ Real.logb 2 (4 * (s : ℝ) / ε) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num; exact hbig)
  have hw_ge_log : Real.logb 2 (4 * (s : ℝ) / ε) ≤ (w : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 4 _))
  let x : ℝ := Real.logb 2 (Real.logb 2 (4 * (s : ℝ) / ε))
  let y : ℝ := Real.logb 2 (w : ℝ)
  have hx3 : (3 : ℝ) ≤ x := by
    dsimp only [x]
    calc
      (3 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (3 : ℕ)) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
      _ ≤ Real.logb 2 (Real.logb 2 (4 * (s : ℝ) / ε)) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num; exact hlog_ge8)
  have hxy : x ≤ y := Real.logb_le_logb_of_le (by norm_num) (by linarith) hw_ge_log
  have he_lt3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
  have hanti := logb2_div_anti (by linarith : Real.exp 1 ≤ x) hxy
  have hlogx_pos : 0 < Real.logb 2 x := Real.logb_pos (by norm_num) (by linarith)
  have hlogy_pos : 0 < Real.logb 2 y := Real.logb_pos (by norm_num) (by linarith)
  have hinv : x / (16 * Real.logb 2 x) ≤ y / (16 * Real.logb 2 y) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := (div_le_div_iff₀ (by linarith : 0 < y) (by linarith : 0 < x)).mp hanti
    nlinarith
  exact hk_le.trans hinv

/-- **Lecomte–Tan (2021) Theorem 2 (`{±1}` Bridge):**
Mansour's Conjecture bound for small-read DNFs in the `{±1}` convention via
`zeroOne_to_pm1_concentratedOn`. -/
theorem lt21_theorem2_mansour_read_bound_pm1 {n s k : ℕ} (F : DNF n) (hs : 1 ≤ s) (hF : F.length ≤ s)
    (hread : dnfHasRead F k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hbig : (256 : ℝ) ≤ 16 * (s : ℝ) / ε)
    (hk_le : (k : ℝ) ≤
      Real.logb 2 (Real.logb 2 (16 * (s : ℝ) / ε)) /
        (16 * Real.logb 2 (Real.logb 2 (Real.logb 2 (16 * (s : ℝ) / ε))))) :
    IsFourierConcentratedOn (pm1 F.eval)
      ((16 * (s : ℝ) / ε) ^ (1600 * Real.logb 2 (48 / ε)) + 1) ε := by
  have h16 : 4 * (s : ℝ) / (ε / 4) = 16 * (s : ℝ) / ε := by field_simp [ne_of_gt hε0]; ring
  have h48 : (12 : ℝ) / (ε / 4) = 48 / ε := by field_simp [ne_of_gt hε0]; ring
  have h := lt21_theorem2_mansour_read_bound F hs hF hread
    (ε := ε / 4) (by linarith) (by linarith) (by rw [h16]; exact hbig) (by rw [h16]; exact hk_le)
  rw [h16, h48] at h
  exact zeroOne_to_pm1_concentratedOn h

end PNP.LT21ReadKDNFFourierConcTheorem
