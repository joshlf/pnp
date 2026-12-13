/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Lingas18NormCircuitTermCore
import PNP.Lingas18SemanticImplicantCore
import PNP.NearMaxCircuitAndLinearBounds

/-!
# Conjunction-Depth Lower Bounds, Corollaries 9–10 & De Morgan / `B_2` Bridges (`Lingas18`, Section 4)

Module 3 of the strictly additive, zero-black-box formalization of Andrzej Lingas,
*"Small Normalized Boolean Circuits for Semi-disjoint Bilinear Forms Require Logarithmic
Conjunction-depth"* (*CCC 2018*, `10.4230/LIPIcs.CCC.2018.26`; *ECCC TR18-108*,
`https://eccc.weizmann.ac.il/report/2018/108/`; *Theoretical Computer Science* 2020,
`10.1016/j.tcs.2020.03.005`), built with **zero direct `import Mathlib.*`** dependencies
(explicitly excluding Section 5 `Propositions 11–12` which rely on external fast algebraic
algorithms):

1. **Elementary Binomial/Rational Bound (`(1 - 1/k)^(k - 2) > 1/3`):**
   - Proves `two_pow_pred_le_factorial`, `choose_mul_factorial_le_pow`, `one_add_inv_pow_lt_three`,
     and `lingas18_one_sub_inv_pow_gt_one_third` completely discretely in `Nat`/`ℚ`.
2. **Main Trade-Off Theorems (`Theorems 7–8`, guarded `2 ≤ k`, `1 ≤ d`, `[Lingas18-E2]`):**
   - `lingas18_theorem7` (`≥ (p / k^4) * (1 - 1/k)^(k - 2)` AND-gates),
     `lingas18_theorem7_one_third`, `lingas18_theorem7_nat`.
   - `lingas18_theorem8` (`≥ (p / 2^(4d)) * (1 - 1/2^d)^(2^d - 2)` AND-gates),
     `lingas18_theorem8_one_third`, `lingas18_theorem8_nat`.
3. **Explicit Corollaries (`Corollaries 9–10`) & Superlinear Gate-Elimination Separation:**
   - `Conv_n` (`lingas18_corollary9_conv_rational`, `lingas18_corollary9_conv_exact_power`,
     `lingas18_corollary9_conv_beats_linear`): `(1/3) n^(2 - 4ε)` AND-gates at `1 ≤ d ≤ ε log_2 n`.
   - `BMM_n` (`lingas18_corollary10_bmm_rational`, `lingas18_corollary10_bmm_exact_power`,
     `lingas18_corollary10_bmm_beats_linear`): `(1/3) n^(3 - 4ε)` AND-gates at `1 ≤ d ≤ ε log_2 n`.
4. **Constructive De Morgan Normalization & `NearMaxCircuitAndLinearBounds.B2Circuit` Bridges:**
   - `deMorganToNorm`: dual-rail normalization `DeMorganCircuit → NormCircuit` (`≤ 2x` gate overhead).
   - `normToB2Slice`: exact compilation `NormCircuit → U_2 B2Circuit` (`ComputesB2Slice`, `HasB2Size`,
     `≤ 1x` ≤ `2x` gate overhead).
   - `u2B2ToNorm`: dual-rail normalization `U_2 B2Circuit → NormCircuit` (`≤ 2x` gate overhead).
-/

set_option autoImplicit false

namespace PNP.Lingas18

open PNP.NearMaxCircuitAndLinearBounds

/-! ## Section 1: Elementary Discrete Binomial Bound `(1 - 1/k)^(k - 2) > 1/3` -/

/-- For all `r ≥ 1`, `2 ^ (r - 1) ≤ r!`. -/
theorem two_pow_pred_le_factorial : ∀ {r : Nat}, 1 ≤ r → 2 ^ (r - 1) ≤ r.factorial := by
  intro r hr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  induction k with
  | zero => decide
  | succ k ih =>
      have h1 : k + 1 + 1 - 1 = (k + 1 - 1) + 1 := by omega
      rw [h1, Nat.pow_succ, Nat.factorial_succ]
      have h2 : 2 ≤ k + 1 + 1 := by omega
      calc 2 ^ (k + 1 - 1) * 2
          ≤ (k + 1).factorial * 2 := Nat.mul_le_mul_right 2 (ih (by omega))
        _ = 2 * (k + 1).factorial := Nat.mul_comm _ _
        _ ≤ (k + 1 + 1) * (k + 1).factorial := Nat.mul_le_mul_right _ h2

/-- Elementary falling-factorial upper bound: `m.choose r * r! ≤ m ^ r`. -/
theorem choose_mul_factorial_le_pow (m : Nat) : ∀ r : Nat, m.choose r * r.factorial ≤ m ^ r := by
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
      have hstep : m.choose (r + 1) * (r + 1) = m.choose r * (m - r) :=
        Nat.choose_succ_right_eq m r
      calc m.choose (r + 1) * (r + 1).factorial
          = (m.choose (r + 1) * (r + 1)) * r.factorial := by
              rw [Nat.factorial_succ]; ring
        _ = (m.choose r * (m - r)) * r.factorial := by rw [hstep]
        _ = (m.choose r * r.factorial) * (m - r) := by ring
        _ ≤ m ^ r * m := Nat.mul_le_mul ih (Nat.sub_le m r)
        _ = m ^ (r + 1) := (Nat.pow_succ m r).symm

/-- Exact geometric sum `∑ j ∈ range m, (1 / 2 : ℚ) ^ (j + 1) = 1 - (1 / 2 : ℚ) ^ m`. -/
theorem geom_sum_half_pow : ∀ m : Nat,
    ∑ j ∈ Finset.range m, ((1 / 2 : ℚ) ^ (j + 1)) = 1 - (1 / 2 : ℚ) ^ m := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring

/-- Discrete binomial expansion `(1 + x) ^ m = ∑ r ∈ range (m + 1), (m.choose r : ℚ) * x ^ r`. -/
theorem one_add_pow_rat (x : ℚ) : ∀ m : Nat,
    (1 + x) ^ m = ∑ r ∈ Finset.range (m + 1), (m.choose r : ℚ) * x ^ r := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ, ih, mul_add, mul_one, Finset.sum_mul]
      have hshift :
          (∑ r ∈ Finset.range (m + 1), (m.choose r : ℚ) * x ^ r * x) =
          ∑ r ∈ Finset.range (m + 1), (m.choose r : ℚ) * x ^ (r + 1) := by
        refine Finset.sum_congr rfl fun r _ => ?_; rw [pow_succ]; ring
      rw [hshift]
      have h1 :
          ∑ r ∈ Finset.range (m + 1), (m.choose r : ℚ) * x ^ r =
            1 + ∑ r ∈ Finset.range m, (m.choose (r + 1) : ℚ) * x ^ (r + 1) := by
        rw [Finset.sum_range_succ']
        simp [add_comm]
      have h2 :
          ∑ r ∈ Finset.range (m + 1), (m.choose r : ℚ) * x ^ (r + 1) =
            (∑ r ∈ Finset.range m, (m.choose r : ℚ) * x ^ (r + 1)) + x ^ (m + 1) := by
        rw [Finset.sum_range_succ]
        simp
      have hrhs :
          ∑ r ∈ Finset.range (m + 1 + 1), ((m + 1).choose r : ℚ) * x ^ r =
            1 + (∑ r ∈ Finset.range m, ((m + 1).choose (r + 1) : ℚ) * x ^ (r + 1)) +
              x ^ (m + 1) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, one_mul, mul_one]
        ring
      rw [h1, h2, hrhs]
      have hmid :
          (∑ r ∈ Finset.range m, (m.choose (r + 1) : ℚ) * x ^ (r + 1)) +
          (∑ r ∈ Finset.range m, (m.choose r : ℚ) * x ^ (r + 1)) =
          ∑ r ∈ Finset.range m, ((m + 1).choose (r + 1) : ℚ) * x ^ (r + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hpas : ((m + 1).choose (r + 1) : ℚ) = (m.choose r : ℚ) + (m.choose (r + 1) : ℚ) := by
          exact_mod_cast Nat.choose_succ_succ m r
        rw [hpas]; ring
      linarith

/-- For every `m ≥ 1`, `(1 + 1 / (m : ℚ)) ^ m < 3`. -/
theorem one_add_inv_pow_lt_three {m : Nat} (hm : 1 ≤ m) :
    (1 + 1 / (m : ℚ)) ^ m < 3 := by
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  rw [one_add_pow_rat]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one,
    Nat.zero_add, Nat.choose_one_right, pow_one]
  have h1term : ((k + 1 : Nat) : ℚ) * (1 / ((k + 1 : Nat) : ℚ)) = 1 := by
    field_simp
  rw [h1term]
  have htail :
      ∑ r ∈ Finset.range k, (((k + 1).choose (r + 2) : ℚ) * (1 / ((k + 1 : Nat) : ℚ)) ^ (r + 2)) ≤
      ∑ r ∈ Finset.range k, ((1 / 2 : ℚ) ^ (r + 1)) := by
    refine Finset.sum_le_sum fun r _ => ?_
    have hnat1 : (k + 1).choose (r + 2) * 2 ^ (r + 1) ≤ (k + 1) ^ (r + 2) :=
      le_trans (Nat.mul_le_mul_left _ (two_pow_pred_le_factorial (r := r + 2) (by omega)))
        (choose_mul_factorial_le_pow (k + 1) (r + 2))
    have hq1 : (((k + 1).choose (r + 2) : ℚ) * (2 : ℚ) ^ (r + 1)) ≤ ((k + 1 : Nat) : ℚ) ^ (r + 2) := by
      exact_mod_cast hnat1
    have hpow_pos : (0 : ℚ) < ((k + 1 : Nat) : ℚ) ^ (r + 2) := pow_pos hm_pos _
    have h2_pos : (0 : ℚ) < (2 : ℚ) ^ (r + 1) := by positivity
    rw [one_div, inv_pow, one_div, inv_pow]
    rw [← div_eq_mul_inv, div_le_iff₀ hpow_pos]
    calc (((k + 1).choose (r + 2) : ℚ))
        = (((k + 1).choose (r + 2) : ℚ) * (2 : ℚ) ^ (r + 1)) * ((2 : ℚ) ^ (r + 1))⁻¹ := by
            field_simp
      _ ≤ ((k + 1 : Nat) : ℚ) ^ (r + 2) * ((2 : ℚ) ^ (r + 1))⁻¹ :=
            mul_le_mul_of_nonneg_right hq1 (le_of_lt (inv_pos.mpr h2_pos))
      _ = ((2 : ℚ) ^ (r + 1))⁻¹ * ((k + 1 : Nat) : ℚ) ^ (r + 2) := mul_comm _ _
  have hgeom := geom_sum_half_pow k
  have hhalf_pos : (0 : ℚ) < (1 / 2 : ℚ) ^ k := by positivity
  linarith

/-- **Exact Rational Bound (`[Lingas18-E2]`):** For every integer `k ≥ 2`,
`(1 / 3 : ℚ) < (1 - 1 / (k : ℚ)) ^ (k - 2)`. -/
theorem lingas18_one_sub_inv_pow_gt_one_third {k : Nat} (hk : 2 ≤ k) :
    (1 / 3 : ℚ) < (1 - 1 / (k : ℚ)) ^ (k - 2) := by
  set m : Nat := k - 1
  have hm : 1 ≤ m := by omega
  have hk_eq : k = m + 1 := by omega
  have hsub : k - 2 = m - 1 := by omega
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
  have hinv_eq : (1 - 1 / (k : ℚ)) = (1 + 1 / (m : ℚ))⁻¹ := by
    have hk_cast : (k : ℚ) = (m : ℚ) + 1 := by exact_mod_cast hk_eq
    rw [hk_cast]
    field_simp
    ring
  have hge1 : (1 : ℚ) ≤ 1 + 1 / (m : ℚ) := by
    have : (0 : ℚ) ≤ 1 / (m : ℚ) := by positivity
    linarith
  have hpow_le : (1 + 1 / (m : ℚ)) ^ (m - 1) ≤ (1 + 1 / (m : ℚ)) ^ m :=
    pow_le_pow_right₀ hge1 (Nat.sub_le m 1)
  have hlt3 : (1 + 1 / (m : ℚ)) ^ (m - 1) < 3 :=
    lt_of_le_of_lt hpow_le (one_add_inv_pow_lt_three hm)
  have hpos_pow : (0 : ℚ) < (1 + 1 / (m : ℚ)) ^ (m - 1) := by positivity
  rw [hsub, hinv_eq, inv_pow, one_div]
  exact inv_strictAnti₀ hpos_pow hlt3

/-! ## Section 2: Main Trade-Off Theorems (`Theorems 7–8`, Guarded `2 ≤ k`, `1 ≤ d`) -/

/-- **Theorem 7 (Lingas '18, Section 4, guarded `2 ≤ k` per `[Lingas18-E2]`):**
Let `C` be a well-formed normalized Boolean circuit computing a semi-disjoint bilinear form `F`
with `p = F.totalPrimeImplicants` prime implicants. Suppose every output term of `C` contains at
most `k` distinct literals, with `2 ≤ k`. Then `C` has at least `(p / k^4) * (1 - 1/k)^(k - 2)`
AND-gates. -/
theorem lingas18_theorem7 {nx ny l k : Nat} {C : NormCircuit (nx + ny) l}
    (hwf : C.WellFormed) {F : BilinearForm nx ny l} (hsd : F.IsSemiDisjoint)
    (hc : C.ComputesForm F)
    (hk : ∀ o : Fin l, ∀ t ∈ C.termSet (C.outGate o), t.lits.card ≤ k)
    (hk2 : 2 ≤ k) :
    ((F.totalPrimeImplicants : ℚ) / (k : ℚ) ^ 4) * (1 - 1 / (k : ℚ)) ^ (k - 2) ≤
      (C.andGateCount : ℚ) := by
  have hk_pos_nat : 0 < k := by omega
  have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk_pos_nat
  have hβ0 : (0 : ℚ) ≤ 1 / (k : ℚ) := by positivity
  have hβ1 : 1 / (k : ℚ) ≤ 1 := by
    rw [div_le_one hk_pos]; exact_mod_cast (show 1 ≤ k by omega)
  -- Step 1: Zero-variable restriction via Lemma 3 at β = 1 / k.
  obtain ⟨Z, hZ⟩ := lingas18_lemma3_bilinear hwf hc hk hβ0 hβ1
  let C' := C.zeroVars Z
  let F' := F.zeroVars Z
  have hwf' : C'.WellFormed := C.zeroVars_wellFormed hwf Z
  have hsd' : F'.IsSemiDisjoint := F.zeroVars_isSemiDisjoint hsd Z
  have hc' : C'.ComputesForm F' := C.zeroVars_computesForm hwf hc Z
  have hk' : ∀ o : Fin l, ∀ t ∈ C'.termSet (C'.outGate o), t.lits.card ≤ k := by
    intro o t ht
    change t ∈ (C.zeroVars Z).termSet (C.outGate o) at ht
    rw [C.termSet_zeroVars hwf Z (hwf.1 o)] at ht
    obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_image.mp ht
    exact le_trans (Term.zeroVars_lits_card_le Z t₀) (hk o t₀ ht₀)
  -- Step 2: Finite 1-irreducible reduction across both AND- and OR-gates ([Lingas18-E3]).
  obtain ⟨C'', hwf'', hc'', hirr'', hand'', hk'', hsub''⟩ :=
    exists_oneIrreducible_reduction hwf' hc' hk'
  -- Step 3: Semantic Lemma 6 + walk-down counting (|S| ≤ C''.andGateCount * k^2).
  have hcnt : (singleTermOutputPairs C'' F').card ≤ C''.andGateCount * k ^ 2 :=
    lingas18_singleTermRep_card_le_andGates_mul_sq hwf'' hsd' hc'' hirr'' hk'' (by omega)
  have hcard_le : (singleTermOutputPairs C' F').card ≤ C.andGateCount * k ^ 2 :=
    calc (singleTermOutputPairs C' F').card
        ≤ (singleTermOutputPairs C'' F').card := Finset.card_le_card hsub''
      _ ≤ C''.andGateCount * k ^ 2 := hcnt
      _ ≤ C'.andGateCount * k ^ 2 := Nat.mul_le_mul_right _ hand''
      _ = C.andGateCount * k ^ 2 := by rw [C.zeroVars_andGateCount Z]
  have hcard_q : ((singleTermOutputPairs C' F').card : ℚ) ≤ (C.andGateCount : ℚ) * (k : ℚ) ^ 2 := by
    exact_mod_cast hcard_le
  have hcomb : (F.totalPrimeImplicants : ℚ) * (1 / (k : ℚ)) ^ 2 * (1 - 1 / (k : ℚ)) ^ (k - 2) ≤
      (C.andGateCount : ℚ) * (k : ℚ) ^ 2 := le_trans hZ hcard_q
  have hk2_pos : (0 : ℚ) < (k : ℚ) ^ 2 := by positivity
  have hdiv : ((F.totalPrimeImplicants : ℚ) * (1 / (k : ℚ)) ^ 2 * (1 - 1 / (k : ℚ)) ^ (k - 2)) /
      (k : ℚ) ^ 2 ≤ (C.andGateCount : ℚ) :=
    (div_le_iff₀ hk2_pos).mpr hcomb
  have hident :
      ((F.totalPrimeImplicants : ℚ) / (k : ℚ) ^ 4) * (1 - 1 / (k : ℚ)) ^ (k - 2) =
      ((F.totalPrimeImplicants : ℚ) * (1 / (k : ℚ)) ^ 2 * (1 - 1 / (k : ℚ)) ^ (k - 2)) /
        (k : ℚ) ^ 2 := by
    field_simp
  rw [hident]
  exact hdiv

/-- **Theorem 7 (`1/3`-Constant Form):** Under `2 ≤ k`,
`(p / (3 * k^4)) ≤ C.andGateCount`, with strict inequality `<` whenever `0 < p`. -/
theorem lingas18_theorem7_one_third {nx ny l k : Nat} {C : NormCircuit (nx + ny) l}
    (hwf : C.WellFormed) {F : BilinearForm nx ny l} (hsd : F.IsSemiDisjoint)
    (hc : C.ComputesForm F)
    (hk : ∀ o : Fin l, ∀ t ∈ C.termSet (C.outGate o), t.lits.card ≤ k)
    (hk2 : 2 ≤ k) :
    (F.totalPrimeImplicants : ℚ) / (3 * (k : ℚ) ^ 4) ≤ (C.andGateCount : ℚ) ∧
    (0 < F.totalPrimeImplicants →
      (F.totalPrimeImplicants : ℚ) / (3 * (k : ℚ) ^ 4) < (C.andGateCount : ℚ)) := by
  have h7 := lingas18_theorem7 hwf hsd hc hk hk2
  have h3 := lingas18_one_sub_inv_pow_gt_one_third hk2
  have hk4_pos : (0 : ℚ) < (k : ℚ) ^ 4 := by
    have : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
    positivity
  have hrew : (F.totalPrimeImplicants : ℚ) / (3 * (k : ℚ) ^ 4) =
      ((F.totalPrimeImplicants : ℚ) / (k : ℚ) ^ 4) * (1 / 3 : ℚ) := by ring
  refine ⟨?_, ?_⟩
  · rw [hrew]
    have hnn : (0 : ℚ) ≤ (F.totalPrimeImplicants : ℚ) / (k : ℚ) ^ 4 := by positivity
    exact le_trans (mul_le_mul_of_nonneg_left (le_of_lt h3) hnn) h7
  · intro hp
    rw [hrew]
    have hpos : (0 : ℚ) < (F.totalPrimeImplicants : ℚ) / (k : ℚ) ^ 4 := by
      have hpq : (0 : ℚ) < (F.totalPrimeImplicants : ℚ) := by exact_mod_cast hp
      exact div_pos hpq hk4_pos
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left h3 hpos) h7

/-- **Theorem 7 (Pure `Nat` Form):** Under `2 ≤ k`, `p ≤ 3 * k^4 * C.andGateCount`
(and strict `<` whenever `0 < p`). -/
theorem lingas18_theorem7_nat {nx ny l k : Nat} {C : NormCircuit (nx + ny) l}
    (hwf : C.WellFormed) {F : BilinearForm nx ny l} (hsd : F.IsSemiDisjoint)
    (hc : C.ComputesForm F)
    (hk : ∀ o : Fin l, ∀ t ∈ C.termSet (C.outGate o), t.lits.card ≤ k)
    (hk2 : 2 ≤ k) :
    F.totalPrimeImplicants ≤ 3 * k ^ 4 * C.andGateCount ∧
    (0 < F.totalPrimeImplicants → F.totalPrimeImplicants < 3 * k ^ 4 * C.andGateCount) := by
  obtain ⟨hle, hlt⟩ := lingas18_theorem7_one_third hwf hsd hc hk hk2
  have hden_pos : (0 : ℚ) < 3 * (k : ℚ) ^ 4 := by
    have : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
    positivity
  refine ⟨?_, ?_⟩
  · have hq : (F.totalPrimeImplicants : ℚ) ≤ (C.andGateCount : ℚ) * (3 * (k : ℚ) ^ 4) :=
      (div_le_iff₀ hden_pos).mp hle
    have hq' : (F.totalPrimeImplicants : ℚ) ≤ ((3 * k ^ 4 * C.andGateCount : Nat) : ℚ) := by
      push_cast; linarith
    exact_mod_cast hq'
  · intro hp
    have hq : (F.totalPrimeImplicants : ℚ) < (C.andGateCount : ℚ) * (3 * (k : ℚ) ^ 4) :=
      (div_lt_iff₀ hden_pos).mp (hlt hp)
    have hq' : (F.totalPrimeImplicants : ℚ) < ((3 * k ^ 4 * C.andGateCount : Nat) : ℚ) := by
      push_cast; linarith
    exact_mod_cast hq'

/-- **Theorem 8 (Lingas '18, Section 4, guarded `1 ≤ d` per `[Lingas18-E2]`):**
Let `C` be a well-formed normalized Boolean circuit of conjunction-depth at most `d` (`1 ≤ d`)
computing a semi-disjoint bilinear form `F` with `p = F.totalPrimeImplicants` prime implicants.
Then `C` has at least `(p / 2^(4d)) * (1 - 1/2^d)^(2^d - 2)` AND-gates. -/
theorem lingas18_theorem8 {nx ny l d : Nat} {C : NormCircuit (nx + ny) l}
    (hwf : C.WellFormed) {F : BilinearForm nx ny l} (hsd : F.IsSemiDisjoint)
    (hc : C.ComputesForm F) (hd : C.outConjDepth ≤ d) (hd1 : 1 ≤ d) :
    ((F.totalPrimeImplicants : ℚ) / ((2 ^ d : ℚ) ^ 4)) *
        (1 - 1 / (2 ^ d : ℚ)) ^ (2 ^ d - 2) ≤ (C.andGateCount : ℚ) := by
  have hk2 : 2 ≤ 2 ^ d := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd1
  have hk : ∀ o : Fin l, ∀ t ∈ C.termSet (C.outGate o), t.lits.card ≤ 2 ^ d :=
    fun o _ ht => lingas18_lemma4_conjDepth_lits_le hwf hd o ht
  have h := lingas18_theorem7 hwf hsd hc hk hk2
  simpa using h

/-- **Theorem 8 (`1/3`-Constant and Pure `Nat` Forms):** Under `1 ≤ d`,
`(p / (3 * 2^(4d))) ≤ C.andGateCount` (strict `<` when `0 < p`) and
`p ≤ 3 * 2^(4d) * C.andGateCount` (strict `<` when `0 < p`). -/
theorem lingas18_theorem8_one_third {nx ny l d : Nat} {C : NormCircuit (nx + ny) l}
    (hwf : C.WellFormed) {F : BilinearForm nx ny l} (hsd : F.IsSemiDisjoint)
    (hc : C.ComputesForm F) (hd : C.outConjDepth ≤ d) (hd1 : 1 ≤ d) :
    ((F.totalPrimeImplicants : ℚ) / (3 * (2 ^ d : ℚ) ^ 4) ≤ (C.andGateCount : ℚ)) ∧
    (0 < F.totalPrimeImplicants →
      (F.totalPrimeImplicants : ℚ) / (3 * (2 ^ d : ℚ) ^ 4) < (C.andGateCount : ℚ)) ∧
    F.totalPrimeImplicants ≤ 3 * 2 ^ (4 * d) * C.andGateCount ∧
    (0 < F.totalPrimeImplicants → F.totalPrimeImplicants < 3 * 2 ^ (4 * d) * C.andGateCount) := by
  have hk2 : 2 ≤ 2 ^ d := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd1
  have hk : ∀ o : Fin l, ∀ t ∈ C.termSet (C.outGate o), t.lits.card ≤ 2 ^ d :=
    fun o _ ht => lingas18_lemma4_conjDepth_lits_le hwf hd o ht
  obtain ⟨h1, h2⟩ := lingas18_theorem7_one_third hwf hsd hc hk hk2
  obtain ⟨h3, h4⟩ := lingas18_theorem7_nat hwf hsd hc hk hk2
  have hpow : (2 ^ d) ^ 4 = 2 ^ (4 * d) := by rw [← Nat.pow_mul, Nat.mul_comm]
  rw [hpow] at h3 h4
  exact ⟨by simpa using h1, fun hp => by simpa using h2 hp, h3, h4⟩

/-! ## Section 3: Corollaries 9–10 (`Conv_n`, `BMM_n`) & Superlinear Separations -/

/-- **Corollary 9 (Rational Exponent Form, `Conv_n`, Lingas '18):**
For any `n ≥ 1`, rational `ε = a / b` (`a, b ≥ 1`), and `1 ≤ d` with `2 ^ (b * d) ≤ n ^ a`
(i.e. `1 ≤ d ≤ ε log_2 n`), every well-formed normalized circuit `C` of conjunction-depth `≤ d`
computing `Conv_n` satisfies `(n : ℚ)^(2*b) < (3 * C.andGateCount)^b * n^(4*a)`, and whenever
`4 * a ≤ 2 * b`, `(n : ℚ)^(2*b - 4*a) < (3 * C.andGateCount)^b` (i.e. `C.andGateCount > (1/3) n^(2 - 4ε)`). -/
theorem lingas18_corollary9_conv_rational {n d a b : Nat} (hn : 1 ≤ n) (hd1 : 1 ≤ d)
    (hb : 1 ≤ b) (hlog : 2 ^ (b * d) ≤ n ^ a)
    {C : NormCircuit (n + n) (2 * n - 1)} (hwf : C.WellFormed)
    (hc : C.ComputesForm (convForm n)) (hd : C.outConjDepth ≤ d) :
    n ^ (2 * b) < (3 * C.andGateCount) ^ b * n ^ (4 * a) ∧
    (4 * a ≤ 2 * b → n ^ (2 * b - 4 * a) < (3 * C.andGateCount) ^ b) := by
  have h8 := (lingas18_theorem8_one_third hwf (convForm_isSemiDisjoint n) hc hd hd1).2.2.2
  rw [convForm_totalPrimeImplicants hn] at h8
  have hpos : 0 < n ^ 2 := Nat.pow_pos (by omega)
  have hstrict : n ^ 2 < 3 * 2 ^ (4 * d) * C.andGateCount := h8 hpos
  have hrearr : 3 * 2 ^ (4 * d) * C.andGateCount = (3 * C.andGateCount) * 2 ^ (4 * d) := by ring
  rw [hrearr] at hstrict
  have hpow_lt : (n ^ 2) ^ b < ((3 * C.andGateCount) * 2 ^ (4 * d)) ^ b :=
    Nat.pow_lt_pow_left hstrict (by omega)
  have hpow_le : (2 ^ (4 * d)) ^ b ≤ n ^ (4 * a) := by
    calc (2 ^ (4 * d)) ^ b
        = (2 ^ (b * d)) ^ 4 := by rw [← Nat.pow_mul, ← Nat.pow_mul]; congr 1; ring
      _ ≤ (n ^ a) ^ 4 := Nat.pow_le_pow_left hlog 4
      _ = n ^ (4 * a) := by rw [← Nat.pow_mul]; congr 1; ring
  have hmain : n ^ (2 * b) < (3 * C.andGateCount) ^ b * n ^ (4 * a) := by
    calc n ^ (2 * b)
        = (n ^ 2) ^ b := Nat.pow_mul n 2 b
      _ < ((3 * C.andGateCount) * 2 ^ (4 * d)) ^ b := hpow_lt
      _ = (3 * C.andGateCount) ^ b * (2 ^ (4 * d)) ^ b := Nat.mul_pow _ _ _
      _ ≤ (3 * C.andGateCount) ^ b * n ^ (4 * a) := Nat.mul_le_mul_left _ hpow_le
  refine ⟨hmain, fun h4a => ?_⟩
  have hsplit : n ^ (2 * b) = n ^ (2 * b - 4 * a) * n ^ (4 * a) := by
    rw [← Nat.pow_add, Nat.sub_add_cancel h4a]
  rw [hsplit] at hmain
  exact Nat.lt_of_mul_lt_mul_right hmain

/-- **Corollary 9 (Exact `(1/3) n^(2 - 4ε)` Form on `b`-th Powers):**
For `n = r ^ b` (`r ≥ 1`), `4 * a ≤ 2 * b`, and `1 ≤ d` with `2 ^ d ≤ r ^ a`,
`(1 / 3 : ℚ) * (r : ℚ) ^ (2 * b - 4 * a) < (C.andGateCount : ℚ)`. -/
theorem lingas18_corollary9_conv_exact_power {r d a b : Nat} (hr : 1 ≤ r) (hd1 : 1 ≤ d)
    (h4a : 4 * a ≤ 2 * b) (hlog : 2 ^ d ≤ r ^ a)
    {C : NormCircuit (r ^ b + r ^ b) (2 * r ^ b - 1)} (hwf : C.WellFormed)
    (hc : C.ComputesForm (convForm (r ^ b))) (hd : C.outConjDepth ≤ d) :
    (1 / 3 : ℚ) * (r : ℚ) ^ (2 * b - 4 * a) < (C.andGateCount : ℚ) := by
  have hn : 1 ≤ r ^ b := Nat.one_le_pow b r hr
  have h8 := (lingas18_theorem8_one_third hwf (convForm_isSemiDisjoint (r ^ b)) hc hd hd1).2.2.2
  rw [convForm_totalPrimeImplicants hn] at h8
  have hstrict : (r ^ b) ^ 2 < 3 * 2 ^ (4 * d) * C.andGateCount := h8 (Nat.pow_pos (by omega))
  have h24d : 2 ^ (4 * d) ≤ r ^ (4 * a) := by
    calc 2 ^ (4 * d)
        = (2 ^ d) ^ 4 := by rw [← Nat.pow_mul, Nat.mul_comm]
      _ ≤ (r ^ a) ^ 4 := Nat.pow_le_pow_left hlog 4
      _ = r ^ (4 * a) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have hlt1 : r ^ (2 * b) < 3 * C.andGateCount * r ^ (4 * a) := by
    calc r ^ (2 * b)
        = (r ^ b) ^ 2 := by rw [← Nat.pow_mul, Nat.mul_comm]
      _ < 3 * 2 ^ (4 * d) * C.andGateCount := hstrict
      _ = 3 * C.andGateCount * 2 ^ (4 * d) := by ring
      _ ≤ 3 * C.andGateCount * r ^ (4 * a) := Nat.mul_le_mul_left _ h24d
  have hsplit : r ^ (2 * b) = r ^ (2 * b - 4 * a) * r ^ (4 * a) := by
    rw [← Nat.pow_add, Nat.sub_add_cancel h4a]
  rw [hsplit] at hlt1
  have hnat : r ^ (2 * b - 4 * a) < 3 * C.andGateCount := Nat.lt_of_mul_lt_mul_right hlt1
  have hq : ((r : ℚ) ^ (2 * b - 4 * a)) < 3 * (C.andGateCount : ℚ) := by exact_mod_cast hnat
  linarith

/-- **Corollary 9 (Superlinear Separation over Any Linear Gate-Elimination Bound):**
For any rational `ε = a / b < 1 / 4` (`1 ≤ a`, `4 * a < b`) and any linear gate-elimination bound
`kStep * (2 * n) + b₀`, there is an explicit threshold `N₀` such that for all `n ≥ N₀`, every
normalized circuit of conjunction-depth `1 ≤ d ≤ (a / b) log_2 n` computing `Conv_n` strictly
exceeds `kStep * (2 * n) + b₀` AND-gates. -/
theorem lingas18_corollary9_conv_beats_linear (a b kStep b₀ : Nat) (h4a : 4 * a < b) :
    ∃ N₀ : Nat, 1 ≤ N₀ ∧ ∀ (n d : Nat), N₀ ≤ n → 1 ≤ d → 2 ^ (b * d) ≤ n ^ a →
      ∀ (C : NormCircuit (n + n) (2 * n - 1)),
        C.WellFormed → C.ComputesForm (convForm n) → C.outConjDepth ≤ d →
        kStep * (2 * n) + b₀ < C.andGateCount := by
  let M : Nat := 3 * (2 * kStep + b₀)
  refine ⟨max 1 (M ^ b), Nat.le_max_left _ _, fun n d hn hd1 hlog C hwf hc hd => ?_⟩
  have hn1 : 1 ≤ n := le_trans (Nat.le_max_left _ _) hn
  have hMb : M ^ b ≤ n := le_trans (Nat.le_max_right _ _) hn
  have hb1 : 1 ≤ b := by omega
  have hcor := (lingas18_corollary9_conv_rational hn1 hd1 hb1 hlog hwf hc hd).2 (by omega)
  have hlin : 3 * (kStep * (2 * n) + b₀) ≤ M * n := by
    have hb0 : b₀ ≤ b₀ * n := Nat.le_mul_of_pos_right b₀ (by omega)
    dsimp only [M]; nlinarith
  have hpow_le : (3 * (kStep * (2 * n) + b₀)) ^ b ≤ n ^ (2 * b - 4 * a) := by
    have hexp : b + 1 ≤ 2 * b - 4 * a := by omega
    calc (3 * (kStep * (2 * n) + b₀)) ^ b
        ≤ (M * n) ^ b := Nat.pow_le_pow_left hlin b
      _ = M ^ b * n ^ b := Nat.mul_pow M n b
      _ ≤ n * n ^ b := Nat.mul_le_mul_right _ hMb
      _ = n ^ (b + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      _ ≤ n ^ (2 * b - 4 * a) := Nat.pow_le_pow_right hn1 hexp
  have hlt_pow : (3 * (kStep * (2 * n) + b₀)) ^ b < (3 * C.andGateCount) ^ b :=
    lt_of_le_of_lt hpow_le hcor
  have hlt3 : 3 * (kStep * (2 * n) + b₀) < 3 * C.andGateCount := by
    by_contra hge
    have hle := Nat.pow_le_pow_left (Nat.le_of_not_lt hge) b
    omega
  omega

/-- **Corollary 10 (Rational Exponent Form, `BMM_n`, Lingas '18):**
For any `n ≥ 1`, rational `ε = a / b` (`b ≥ 1`), and `1 ≤ d` with `2 ^ (b * d) ≤ n ^ a`,
every well-formed normalized circuit `C` of conjunction-depth `≤ d` computing `BMM_n` satisfies
`n^(3*b) < (3 * C.andGateCount)^b * n^(4*a)`, and whenever `4 * a ≤ 3 * b`,
`n^(3*b - 4*a) < (3 * C.andGateCount)^b` (i.e. `C.andGateCount > (1/3) n^(3 - 4ε)`). -/
theorem lingas18_corollary10_bmm_rational {n d a b : Nat} (hn : 1 ≤ n) (hd1 : 1 ≤ d)
    (hb : 1 ≤ b) (hlog : 2 ^ (b * d) ≤ n ^ a)
    {C : NormCircuit (n * n + n * n) (n * n)} (hwf : C.WellFormed)
    (hc : C.ComputesForm (bmmForm n)) (hd : C.outConjDepth ≤ d) :
    n ^ (3 * b) < (3 * C.andGateCount) ^ b * n ^ (4 * a) ∧
    (4 * a ≤ 3 * b → n ^ (3 * b - 4 * a) < (3 * C.andGateCount) ^ b) := by
  have h8 := (lingas18_theorem8_one_third hwf (bmmForm_isSemiDisjoint n) hc hd hd1).2.2.2
  rw [bmmForm_totalPrimeImplicants n] at h8
  have hstrict : n ^ 3 < 3 * 2 ^ (4 * d) * C.andGateCount := h8 (Nat.pow_pos (by omega))
  have hrearr : 3 * 2 ^ (4 * d) * C.andGateCount = (3 * C.andGateCount) * 2 ^ (4 * d) := by ring
  rw [hrearr] at hstrict
  have hpow_lt : (n ^ 3) ^ b < ((3 * C.andGateCount) * 2 ^ (4 * d)) ^ b :=
    Nat.pow_lt_pow_left hstrict (by omega)
  have hpow_le : (2 ^ (4 * d)) ^ b ≤ n ^ (4 * a) := by
    calc (2 ^ (4 * d)) ^ b
        = (2 ^ (b * d)) ^ 4 := by rw [← Nat.pow_mul, ← Nat.pow_mul]; congr 1; ring
      _ ≤ (n ^ a) ^ 4 := Nat.pow_le_pow_left hlog 4
      _ = n ^ (4 * a) := by rw [← Nat.pow_mul]; congr 1; ring
  have hmain : n ^ (3 * b) < (3 * C.andGateCount) ^ b * n ^ (4 * a) := by
    calc n ^ (3 * b)
        = (n ^ 3) ^ b := Nat.pow_mul n 3 b
      _ < ((3 * C.andGateCount) * 2 ^ (4 * d)) ^ b := hpow_lt
      _ = (3 * C.andGateCount) ^ b * (2 ^ (4 * d)) ^ b := Nat.mul_pow _ _ _
      _ ≤ (3 * C.andGateCount) ^ b * n ^ (4 * a) := Nat.mul_le_mul_left _ hpow_le
  refine ⟨hmain, fun h4a => ?_⟩
  have hsplit : n ^ (3 * b) = n ^ (3 * b - 4 * a) * n ^ (4 * a) := by
    rw [← Nat.pow_add, Nat.sub_add_cancel h4a]
  rw [hsplit] at hmain
  exact Nat.lt_of_mul_lt_mul_right hmain

/-- **Corollary 10 (Exact `(1/3) n^(3 - 4ε)` Form on `b`-th Powers):**
For `n = r ^ b` (`r ≥ 1`), `4 * a ≤ 3 * b`, and `1 ≤ d` with `2 ^ d ≤ r ^ a`,
`(1 / 3 : ℚ) * (r : ℚ) ^ (3 * b - 4 * a) < (C.andGateCount : ℚ)`. -/
theorem lingas18_corollary10_bmm_exact_power {r d a b : Nat} (hr : 1 ≤ r) (hd1 : 1 ≤ d)
    (h4a : 4 * a ≤ 3 * b) (hlog : 2 ^ d ≤ r ^ a)
    {C : NormCircuit (r ^ b * r ^ b + r ^ b * r ^ b) (r ^ b * r ^ b)} (hwf : C.WellFormed)
    (hc : C.ComputesForm (bmmForm (r ^ b))) (hd : C.outConjDepth ≤ d) :
    (1 / 3 : ℚ) * (r : ℚ) ^ (3 * b - 4 * a) < (C.andGateCount : ℚ) := by
  have hn : 1 ≤ r ^ b := Nat.one_le_pow b r hr
  have h8 := (lingas18_theorem8_one_third hwf (bmmForm_isSemiDisjoint (r ^ b)) hc hd hd1).2.2.2
  rw [bmmForm_totalPrimeImplicants (r ^ b)] at h8
  have hstrict : (r ^ b) ^ 3 < 3 * 2 ^ (4 * d) * C.andGateCount := h8 (Nat.pow_pos (by omega))
  have h24d : 2 ^ (4 * d) ≤ r ^ (4 * a) := by
    calc 2 ^ (4 * d)
        = (2 ^ d) ^ 4 := by rw [← Nat.pow_mul, Nat.mul_comm]
      _ ≤ (r ^ a) ^ 4 := Nat.pow_le_pow_left hlog 4
      _ = r ^ (4 * a) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have hlt1 : r ^ (3 * b) < 3 * C.andGateCount * r ^ (4 * a) := by
    calc r ^ (3 * b)
        = (r ^ b) ^ 3 := by rw [← Nat.pow_mul, Nat.mul_comm]
      _ < 3 * 2 ^ (4 * d) * C.andGateCount := hstrict
      _ = 3 * C.andGateCount * 2 ^ (4 * d) := by ring
      _ ≤ 3 * C.andGateCount * r ^ (4 * a) := Nat.mul_le_mul_left _ h24d
  have hsplit : r ^ (3 * b) = r ^ (3 * b - 4 * a) * r ^ (4 * a) := by
    rw [← Nat.pow_add, Nat.sub_add_cancel h4a]
  rw [hsplit] at hlt1
  have hnat : r ^ (3 * b - 4 * a) < 3 * C.andGateCount := Nat.lt_of_mul_lt_mul_right hlt1
  have hq : ((r : ℚ) ^ (3 * b - 4 * a)) < 3 * (C.andGateCount : ℚ) := by exact_mod_cast hnat
  linarith

/-- **Corollary 10 (Superquadratic Separation over Linear Gate-Elimination in `2 n^2` Inputs):**
For any rational `ε = a / b < 1 / 4` (`4 * a < b`) and any linear bound `kStep * (2 * n^2) + b₀`
in the `2 n^2` input variables of `BMM_n`, there is an explicit `N₀` such that for all `n ≥ N₀`,
every normalized circuit of conjunction-depth `1 ≤ d ≤ (a / b) log_2 n` computing `BMM_n`
strictly exceeds `kStep * (2 * n^2) + b₀` AND-gates. -/
theorem lingas18_corollary10_bmm_beats_linear (a b kStep b₀ : Nat) (h4a : 4 * a < b) :
    ∃ N₀ : Nat, 1 ≤ N₀ ∧ ∀ (n d : Nat), N₀ ≤ n → 1 ≤ d → 2 ^ (b * d) ≤ n ^ a →
      ∀ (C : NormCircuit (n * n + n * n) (n * n)),
        C.WellFormed → C.ComputesForm (bmmForm n) → C.outConjDepth ≤ d →
        kStep * (2 * n ^ 2) + b₀ < C.andGateCount := by
  let M : Nat := 3 * (2 * kStep + b₀)
  refine ⟨max 1 (M ^ b), Nat.le_max_left _ _, fun n d hn hd1 hlog C hwf hc hd => ?_⟩
  have hn1 : 1 ≤ n := le_trans (Nat.le_max_left _ _) hn
  have hMb : M ^ b ≤ n := le_trans (Nat.le_max_right _ _) hn
  have hb1 : 1 ≤ b := by omega
  have hcor := (lingas18_corollary10_bmm_rational hn1 hd1 hb1 hlog hwf hc hd).2 (by omega)
  have hn2_pos : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn1
  have hlin : 3 * (kStep * (2 * n ^ 2) + b₀) ≤ M * n ^ 2 := by
    have hb0 : b₀ ≤ b₀ * n ^ 2 := Nat.le_mul_of_pos_right b₀ (by omega)
    dsimp only [M]; nlinarith
  have hpow_le : (3 * (kStep * (2 * n ^ 2) + b₀)) ^ b ≤ n ^ (3 * b - 4 * a) := by
    have hexp : 2 * b + 1 ≤ 3 * b - 4 * a := by omega
    calc (3 * (kStep * (2 * n ^ 2) + b₀)) ^ b
        ≤ (M * n ^ 2) ^ b := Nat.pow_le_pow_left hlin b
      _ = M ^ b * (n ^ 2) ^ b := Nat.mul_pow M (n ^ 2) b
      _ ≤ n * n ^ (2 * b) := by rw [← Nat.pow_mul]; exact Nat.mul_le_mul_right _ hMb
      _ = n ^ (2 * b + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      _ ≤ n ^ (3 * b - 4 * a) := Nat.pow_le_pow_right hn1 hexp
  have hlt_pow : (3 * (kStep * (2 * n ^ 2) + b₀)) ^ b < (3 * C.andGateCount) ^ b :=
    lt_of_le_of_lt hpow_le hcor
  have hlt3 : 3 * (kStep * (2 * n ^ 2) + b₀) < 3 * C.andGateCount := by
    by_contra hge
    have hle := Nat.pow_le_pow_left (Nat.le_of_not_lt hge) b
    omega
  omega

/-! ## Section 4: Constructive De Morgan Normalization & `NearMaxCircuitAndLinearBounds.B2Circuit` Bridges -/

/-- A general Boolean circuit gate over the De Morgan basis `{const, var, ¬, ∧, ∨}` (Lingas Section 2). -/
inductive DeMorganGate (n : Nat) where
  | const (b : Bool)
  | var (v : Fin n)
  | not (src : Nat)
  | and (lhs rhs : Nat)
  | or (lhs rhs : Nat)
  deriving DecidableEq, Repr

/-- Predicate identifying a non-input gate (`not`, `and`, or `or`) in a De Morgan circuit. -/
def DeMorganGate.isNonInput {n : Nat} : DeMorganGate n → Bool
  | .const _ => false
  | .var _ => false
  | .not _ => true
  | .and _ _ => true
  | .or _ _ => true

/-- General (not necessarily normalized) multi-output De Morgan Boolean circuit. -/
structure DeMorganCircuit (n l : Nat) where
  gates : List (DeMorganGate n)
  outGate : Fin l → Nat

/-- Topological well-formedness of a general De Morgan Boolean circuit. -/
def DeMorganCircuit.WellFormed {n l : Nat} (D : DeMorganCircuit n l) : Prop :=
  (∀ o : Fin l, D.outGate o < D.gates.length) ∧
  (∀ (v : Nat) (hv : v < D.gates.length),
    match D.gates[v] with
    | .not a => a < v
    | .and a b => a < v ∧ b < v
    | .or a b => a < v ∧ b < v
    | _ => True)

/-- Number of non-input gates (`¬`, `∧`, `∨`) in a general De Morgan circuit. -/
def DeMorganCircuit.nonInputSize {n l : Nat} (D : DeMorganCircuit n l) : Nat :=
  (D.gates.filter DeMorganGate.isNonInput).length

/-- Structurally recursive fuel-bounded evaluator for general De Morgan circuits. -/
def evalDMFuel {n : Nat} : Nat → List (DeMorganGate n) → (Fin n → Bool) → Nat → Bool
  | 0, _, _, _ => false
  | fuel + 1, gates, α, v =>
      match gates[v]? with
      | none => false
      | some (.const b) => b
      | some (.var x) => α x
      | some (.not a) => if a < v then !(evalDMFuel fuel gates α a) else false
      | some (.and a b) =>
          if a < v ∧ b < v then evalDMFuel fuel gates α a && evalDMFuel fuel gates α b else false
      | some (.or a b) =>
          if a < v ∧ b < v then evalDMFuel fuel gates α a || evalDMFuel fuel gates α b else false

/-- Fuel independence for `evalDMFuel`. -/
theorem evalDMFuel_eq_of_gt {n : Nat} (gates : List (DeMorganGate n)) (α : Fin n → Bool) :
    ∀ (fuel v : Nat), v < fuel → evalDMFuel fuel gates α v = evalDMFuel (v + 1) gates α v := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
      intro v hv
      cases fuel with
      | zero => omega
      | succ f =>
          by_cases hvf : v = f
          · subst hvf; rfl
          · have hlt : v < f := by omega
            simp only [evalDMFuel]
            cases gates[v]? with
            | none => rfl
            | some g =>
                cases g with
                | const b => rfl
                | var x => rfl
                | not a =>
                    by_cases ha : a < v
                    · simp only [ha, ↓reduceIte]
                      rw [ih f (Nat.lt_succ_self f) a (Nat.lt_trans ha hlt),
                        ih v (Nat.lt_trans hlt (Nat.lt_succ_self f)) a ha]
                    · simp [ha]
                | and a b =>
                    by_cases hab : a < v ∧ b < v
                    · simp only [hab, and_self, ↓reduceIte]
                      rw [ih f (Nat.lt_succ_self f) a (Nat.lt_trans hab.1 hlt),
                        ih f (Nat.lt_succ_self f) b (Nat.lt_trans hab.2 hlt),
                        ih v (Nat.lt_trans hlt (Nat.lt_succ_self f)) a hab.1,
                        ih v (Nat.lt_trans hlt (Nat.lt_succ_self f)) b hab.2]
                    · simp [hab]
                | or a b =>
                    by_cases hab : a < v ∧ b < v
                    · simp only [hab, and_self, ↓reduceIte]
                      rw [ih f (Nat.lt_succ_self f) a (Nat.lt_trans hab.1 hlt),
                        ih f (Nat.lt_succ_self f) b (Nat.lt_trans hab.2 hlt),
                        ih v (Nat.lt_trans hlt (Nat.lt_succ_self f)) a hab.1,
                        ih v (Nat.lt_trans hlt (Nat.lt_succ_self f)) b hab.2]
                    · simp [hab]

/-- Evaluate gate `v` of a general De Morgan circuit `D`. -/
def DeMorganCircuit.evalGate {n l : Nat} (D : DeMorganCircuit n l) (α : Fin n → Bool) (v : Nat) :
    Bool :=
  evalDMFuel (v + 1) D.gates α v

/-- Evaluate output `o` of a general De Morgan circuit `D`. -/
def DeMorganCircuit.evalOut {n l : Nat} (D : DeMorganCircuit n l) (o : Fin l) (α : Fin n → Bool) :
    Bool :=
  D.evalGate α (D.outGate o)

/-- Dual-rail De Morgan normalization of one gate `g` into its `(positive, negated)` normalized pair. -/
def dmGateDualRail {n : Nat} : DeMorganGate n → List (NormGate n)
  | .const b => [.const b, .const (!b)]
  | .var x => [.lit x true, .lit x false]
  | .not a => [.or (2 * a + 1) (2 * a + 1), .or (2 * a) (2 * a)]
  | .and a b => [.and (2 * a) (2 * b), .or (2 * a + 1) (2 * b + 1)]
  | .or a b => [.or (2 * a) (2 * b), .and (2 * a + 1) (2 * b + 1)]

/-- Constructive dual-rail De Morgan normalization compiling any general De Morgan circuit `D`
into a normalized Boolean circuit (`≤ 2x` non-input gate overhead, Lingas Section 1.1). -/
def deMorganToNorm {n l : Nat} (D : DeMorganCircuit n l) : NormCircuit n l :=
  { gates := D.gates.flatMap dmGateDualRail
    outGate := fun o => 2 * D.outGate o }

/-- Length of `gs.flatMap dmGateDualRail` is exactly `2 * gs.length`. -/
theorem flatMap_dmGateDualRail_length {n : Nat} (gs : List (DeMorganGate n)) :
    (gs.flatMap dmGateDualRail).length = 2 * gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
      have hlen : (dmGateDualRail g).length = 2 := by cases g <;> rfl
      simp only [List.flatMap_cons, List.length_append, hlen, ih, List.length_cons]
      omega

/-- Exact indexing into `gs.flatMap dmGateDualRail` at even (`2 * v`) and odd (`2 * v + 1`) slots. -/
theorem flatMap_dmGateDualRail_getElem? {n : Nat} (gs : List (DeMorganGate n)) :
    ∀ v : Nat,
      getElem? (gs.flatMap dmGateDualRail) (2 * v) =
        (gs[v]?).bind (fun g => getElem? (dmGateDualRail g) 0) ∧
      getElem? (gs.flatMap dmGateDualRail) (2 * v + 1) =
        (gs[v]?).bind (fun g => getElem? (dmGateDualRail g) 1) := by
  induction gs with
  | nil => intro v; simp
  | cons g gs ih =>
      intro v
      have hlen : (dmGateDualRail g).length = 2 := by cases g <;> rfl
      cases v with
      | zero =>
          simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem?_cons_zero,
            Option.bind_some]
          rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
          exact ⟨rfl, rfl⟩
      | succ v' =>
          have h2 : 2 * (v' + 1) = 2 + 2 * v' := by omega
          have h21 : 2 * (v' + 1) + 1 = 2 + (2 * v' + 1) := by omega
          simp only [List.flatMap_cons, List.getElem?_cons_succ]
          refine ⟨?_, ?_⟩
          · rw [h2, List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left]
            exact (ih v').1
          · rw [h21, List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left]
            exact (ih v').2

/-- **De Morgan Normalization Theorem (Lingas Section 1.1, `≤ 2x` gate overhead):**
For every well-formed general De Morgan circuit `D`:
1. `deMorganToNorm D` is well-formed.
2. `(deMorganToNorm D).nonInputSize = 2 * D.nonInputSize` (`≤ 2x` gate overhead).
3. For every output `o` and input `α`, `(deMorganToNorm D).evalOut o α = D.evalOut o α`. -/
theorem deMorganToNorm_spec {n l : Nat} {D : DeMorganCircuit n l} (hwf : D.WellFormed) :
    (deMorganToNorm D).WellFormed ∧
    (deMorganToNorm D).nonInputSize = 2 * D.nonInputSize ∧
    ∀ (o : Fin l) (α : Fin n → Bool), (deMorganToNorm D).evalOut o α = D.evalOut o α := by
  have hlen : (deMorganToNorm D).gates.length = 2 * D.gates.length :=
    flatMap_dmGateDualRail_length D.gates
  have hwfN : (deMorganToNorm D).WellFormed := by
    refine ⟨fun o => by
      change 2 * D.outGate o < (deMorganToNorm D).gates.length
      rw [hlen]; have := hwf.1 o; omega, fun w hw => ?_⟩
    have hv_lt : w / 2 < D.gates.length := by rw [hlen] at hw; omega
    have hdm := hwf.2 (w / 2) hv_lt
    have hidx := flatMap_dmGateDualRail_getElem? D.gates (w / 2)
    have hget_w : (deMorganToNorm D).gates[w]? = some ((deMorganToNorm D).gates[w]'hw) :=
      List.getElem?_eq_getElem hw
    by_cases heven : w % 2 = 0
    · have hw_eq : w = 2 * (w / 2) := by omega
      have h0 := hidx.1
      rw [← hw_eq, List.getElem?_eq_getElem hv_lt] at h0
      change (deMorganToNorm D).gates[w]? =
        getElem? (dmGateDualRail (D.gates[w / 2]'hv_lt)) 0 at h0
      rw [hget_w] at h0
      cases hg : D.gates[w / 2]'hv_lt with
      | const b => rw [hg] at h0; injection h0 with heq; rw [heq]; trivial
      | var x => rw [hg] at h0; injection h0 with heq; rw [heq]; trivial
      | not a => rw [hg] at h0 hdm; injection h0 with heq; rw [heq]; dsimp only; omega
      | and a b => rw [hg] at h0 hdm; injection h0 with heq; rw [heq]; dsimp only; omega
      | or a b => rw [hg] at h0 hdm; injection h0 with heq; rw [heq]; dsimp only; omega
    · have hw_eq : w = 2 * (w / 2) + 1 := by omega
      have h1 := hidx.2
      rw [← hw_eq, List.getElem?_eq_getElem hv_lt] at h1
      change (deMorganToNorm D).gates[w]? =
        getElem? (dmGateDualRail (D.gates[w / 2]'hv_lt)) 1 at h1
      rw [hget_w] at h1
      cases hg : D.gates[w / 2]'hv_lt with
      | const b => rw [hg] at h1; injection h1 with heq; rw [heq]; trivial
      | var x => rw [hg] at h1; injection h1 with heq; rw [heq]; trivial
      | not a => rw [hg] at h1 hdm; injection h1 with heq; rw [heq]; dsimp only; omega
      | and a b => rw [hg] at h1 hdm; injection h1 with heq; rw [heq]; dsimp only; omega
      | or a b => rw [hg] at h1 hdm; injection h1 with heq; rw [heq]; dsimp only; omega
  have hsize : (deMorganToNorm D).nonInputSize = 2 * D.nonInputSize := by
    unfold NormCircuit.nonInputSize DeMorganCircuit.nonInputSize deMorganToNorm
    dsimp only
    generalize D.gates = gs
    induction gs with
    | nil => rfl
    | cons g gs ih =>
        cases g <;>
          simp only [List.flatMap_cons, dmGateDualRail, List.filter_append, List.filter_cons,
            List.filter_nil, List.length_append, List.length_cons, List.length_nil,
            NormGate.isNonInput, DeMorganGate.isNonInput, ↓reduceIte, Bool.false_eq_true, ih] <;>
          omega
  have heval_dual : ∀ (α : Fin n → Bool) (v : Nat), v < D.gates.length →
      (deMorganToNorm D).evalGate α (2 * v) = D.evalGate α v ∧
      (deMorganToNorm D).evalGate α (2 * v + 1) = !(D.evalGate α v) := by
    intro α v
    induction v using Nat.strongRecOn with
    | ind v ih =>
        intro hv
        have hdm := hwf.2 v hv
        have hgetD : D.gates[v]? = some (D.gates[v]'hv) := List.getElem?_eq_getElem hv
        have hidx := flatMap_dmGateDualRail_getElem? D.gates v
        have h0 : (deMorganToNorm D).gates[2 * v]? =
            getElem? (dmGateDualRail (D.gates[v]'hv)) 0 := by
          simpa [deMorganToNorm, hgetD] using hidx.1
        have h1 : (deMorganToNorm D).gates[2 * v + 1]? =
            getElem? (dmGateDualRail (D.gates[v]'hv)) 1 := by
          simpa [deMorganToNorm, hgetD] using hidx.2
        have hD_unfold : D.evalGate α v = evalDMFuel (v + 1) D.gates α v := rfl
        cases hg : D.gates[v]'hv with
        | const b =>
            rw [hg] at h0 h1 hgetD
            rw [(deMorganToNorm D).evalGate_const h0, (deMorganToNorm D).evalGate_const h1,
              hD_unfold, evalDMFuel, hgetD]
            exact ⟨rfl, rfl⟩
        | var x =>
            rw [hg] at h0 h1 hgetD
            rw [(deMorganToNorm D).evalGate_lit h0, (deMorganToNorm D).evalGate_lit h1,
              hD_unfold, evalDMFuel, hgetD]
            exact ⟨rfl, rfl⟩
        | not a =>
            rw [hg] at h0 h1 hgetD hdm
            have iha := ih a hdm (Nat.lt_trans hdm hv)
            have hDa : D.evalGate α v = !(D.evalGate α a) := by
              rw [hD_unfold, evalDMFuel, hgetD]
              simp only [hdm, ↓reduceIte]
              rw [evalDMFuel_eq_of_gt D.gates α v a hdm]; rfl
            rw [(deMorganToNorm D).evalGate_or hwfN h0, (deMorganToNorm D).evalGate_or hwfN h1,
              iha.1, iha.2, hDa]
            cases D.evalGate α a <;> decide
        | and a b =>
            rw [hg] at h0 h1 hgetD hdm
            have iha := ih a hdm.1 (Nat.lt_trans hdm.1 hv)
            have ihb := ih b hdm.2 (Nat.lt_trans hdm.2 hv)
            have hDab : D.evalGate α v = (D.evalGate α a && D.evalGate α b) := by
              rw [hD_unfold, evalDMFuel, hgetD]
              simp only [hdm.1, hdm.2, and_self, ↓reduceIte]
              rw [evalDMFuel_eq_of_gt D.gates α v a hdm.1,
                evalDMFuel_eq_of_gt D.gates α v b hdm.2]; rfl
            rw [(deMorganToNorm D).evalGate_and hwfN h0, (deMorganToNorm D).evalGate_or hwfN h1,
              iha.1, iha.2, ihb.1, ihb.2, hDab]
            cases D.evalGate α a <;> cases D.evalGate α b <;> decide
        | or a b =>
            rw [hg] at h0 h1 hgetD hdm
            have iha := ih a hdm.1 (Nat.lt_trans hdm.1 hv)
            have ihb := ih b hdm.2 (Nat.lt_trans hdm.2 hv)
            have hDab : D.evalGate α v = (D.evalGate α a || D.evalGate α b) := by
              rw [hD_unfold, evalDMFuel, hgetD]
              simp only [hdm.1, hdm.2, and_self, ↓reduceIte]
              rw [evalDMFuel_eq_of_gt D.gates α v a hdm.1,
                evalDMFuel_eq_of_gt D.gates α v b hdm.2]; rfl
            rw [(deMorganToNorm D).evalGate_or hwfN h0, (deMorganToNorm D).evalGate_and hwfN h1,
              iha.1, iha.2, ihb.1, ihb.2, hDab]
            cases D.evalGate α a <;> cases D.evalGate α b <;> decide
  exact ⟨hwfN, hsize, fun o α => (heval_dual α (D.outGate o) (hwf.1 o)).1⟩

/-! ### Compilation from `NormCircuit` into `NearMaxCircuitAndLinearBounds.B2Circuit` (`≤ 1x` ≤ `2x`) -/

/-- Convert a binary input word `z : Word` into a Boolean vector `Fin n → Bool`. -/
def vecOfWord (n : Nat) (z : Word) : Fin n → Bool :=
  fun i => PNP.OracleCircuit.lookup z i.val

/-- Signed `U_2` AND operation `(a ⊕ na) ∧ (b ⊕ nb)`. -/
def mkU2AndOp (na nb : Bool) : B2Op :=
  let op1 := if na then B2Op.andOp.flipLeft else B2Op.andOp
  if nb then op1.flipRight else op1

/-- Signed `U_2` OR operation `(a ⊕ na) ∨ (b ⊕ nb)`. -/
def mkU2OrOp (na nb : Bool) : B2Op :=
  let op1 := if na then B2Op.orOp.flipLeft else B2Op.orOp
  if nb then op1.flipRight else op1

/-- Evaluation of `mkU2AndOp na nb`. -/
theorem mkU2AndOp_eval (na nb a b : Bool) :
    (mkU2AndOp na nb).eval a b = (xor a na && xor b nb) := by
  cases na <;> cases nb <;> cases a <;> cases b <;> decide

/-- Evaluation of `mkU2OrOp na nb`. -/
theorem mkU2OrOp_eval (na nb a b : Bool) :
    (mkU2OrOp na nb).eval a b = (xor a na || xor b nb) := by
  cases na <;> cases nb <;> cases a <;> cases b <;> decide

/-- `mkU2AndOp na nb` lies in `U_2`. -/
theorem mkU2AndOp_isU2 (na nb : Bool) : (mkU2AndOp na nb).isU2 = true := by
  cases na <;> cases nb <;> decide

/-- `mkU2OrOp na nb` lies in `U_2`. -/
theorem mkU2OrOp_isU2 (na nb : Bool) : (mkU2OrOp na nb).isU2 = true := by
  cases na <;> cases nb <;> decide

/-- Combine two `B2Out` wires by conjunction, appending at most `1` `U_2` `B2Gate`. -/
def compileB2And (varCount : Nat) (b2gs : List B2Gate) (oa ob : B2Out) : List B2Gate × B2Out :=
  match oa, ob with
  | .const false, _ => (b2gs, .const false)
  | _, .const false => (b2gs, .const false)
  | .const true, b => (b2gs, b)
  | a, .const true => (b2gs, a)
  | .wire wa na, .wire wb nb =>
      (b2gs ++ [⟨mkU2AndOp na nb, wa, wb⟩], .wire (varCount + b2gs.length) false)

/-- Combine two `B2Out` wires by disjunction, appending at most `1` `U_2` `B2Gate`. -/
def compileB2Or (varCount : Nat) (b2gs : List B2Gate) (oa ob : B2Out) : List B2Gate × B2Out :=
  match oa, ob with
  | .const true, _ => (b2gs, .const true)
  | _, .const true => (b2gs, .const true)
  | .const false, b => (b2gs, b)
  | a, .const false => (b2gs, a)
  | .wire wa na, .wire wb nb =>
      (b2gs ++ [⟨mkU2OrOp na nb, wa, wb⟩], .wire (varCount + b2gs.length) false)

/-- Single-gate compilation step from `NormGate n` into `(List B2Gate × List B2Out)`. -/
def compileNormStep {n : Nat} (st : List B2Gate × List B2Out) (g : NormGate n) :
    List B2Gate × List B2Out :=
  match g with
  | .const b => (st.1, st.2 ++ [.const b])
  | .lit x pos => (st.1, st.2 ++ [.wire x.val (!pos)])
  | .and a b =>
      let (b2', out) := compileB2And n st.1 (st.2.getD a (.const false)) (st.2.getD b (.const false))
      (b2', st.2 ++ [out])
  | .or a b =>
      let (b2', out) := compileB2Or n st.1 (st.2.getD a (.const false)) (st.2.getD b (.const false))
      (b2', st.2 ++ [out])

/-- Compile a normalized circuit's gate list into `B2Gate`s and per-gate `B2Out` handles. -/
def compileNormGates {n : Nat} (gs : List (NormGate n)) : List B2Gate × List B2Out :=
  gs.foldl compileNormStep ([], [])

/-- Constructive compilation of output `o` of normalized circuit `C` into a `U_2` `B2Circuit`
(`≤ C.nonInputSize` gates, `ComputesB2Slice`). -/
def normToB2Slice {n l : Nat} (C : NormCircuit n l) (o : Fin l) : B2Circuit :=
  let (b2gs, outs) := compileNormGates C.gates
  { varCount := n
    gates := b2gs
    out := outs.getD (C.outGate o) (.const false) }

/-- Helper: extending a valid `B2Out` wire-bound `b ≤ b'` preserves `B2Out.valid`. -/
theorem b2Out_valid_mono {o : B2Out} {b b' : Nat} (h : o.valid b = true) (hle : b ≤ b') :
    o.valid b' = true := by
  cases o with
  | const c => rfl
  | wire idx neg =>
      simp only [B2Out.valid, decide_eq_true_eq] at h ⊢
      omega

/-- Helper: appending gates to `b2gs` preserves `B2Out.eval` on any `B2Out` valid for the prefix. -/
theorem b2Out_eval_append_gates {n : Nat} {b2gs extra : List B2Gate} {z : Word} {o : B2Out}
    (hv : o.valid (n + b2gs.length) = true) :
    o.eval (evalB2Gates (b2gs ++ extra) (padInput n z)) =
      o.eval (evalB2Gates b2gs (padInput n z)) := by
  cases o with
  | const c => rfl
  | wire idx neg =>
      simp only [B2Out.valid, decide_eq_true_eq] at hv
      simp only [B2Out.eval, evalB2Gates_append]
      have hlen : (evalB2Gates b2gs (padInput n z)).length = n + b2gs.length := by
        rw [evalB2Gates_length, padInput_length]
      rw [evalB2Gates_prefix extra _ (by omega)]

/-- Invariant for `compileNormGates`: prefix well-formedness, `IsU2`, size `≤ nonInputSize`,
valid `B2Out` handles, and exact semantic agreement with `evalGateAux`. -/
theorem compileNormGates_invariant {n : Nat} (gs : List (NormGate n))
    (hwf : ∀ (v : Nat) (hv : v < gs.length),
      match gs[v] with | .and a b => a < v ∧ b < v | .or a b => a < v ∧ b < v | _ => True) :
    let res := compileNormGates gs
    res.2.length = gs.length ∧
    res.1.length ≤ (gs.filter NormGate.isNonInput).length ∧
    (∀ g ∈ res.1, g.op.isU2 = true) ∧
    (∀ (i : Nat) (hi : i < res.1.length),
      res.1[i].lhs < n + i ∧ res.1[i].rhs < n + i) ∧
    (∀ (v : Nat) (_hv : v < gs.length) (hv' : v < res.2.length),
      (res.2[v]'hv').valid (n + res.1.length) = true ∧
      ∀ z : Word,
        (res.2[v]'hv').eval (evalB2Gates res.1 (padInput n z)) =
          evalGateAux gs (vecOfWord n z) v) := by
  induction gs using List.reverseRecOn with
  | nil =>
      refine ⟨rfl, Nat.le_refl 0, fun _ h => absurd h List.not_mem_nil,
        fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ hv _ => absurd hv (Nat.not_lt_zero _)⟩
  | append_singleton xs g ih =>
      have hwf_xs : ∀ (v : Nat) (hv : v < xs.length),
          match xs[v] with | .and a b => a < v ∧ b < v | .or a b => a < v ∧ b < v | _ => True := by
        intro v hv
        have h := hwf v (by simp; omega)
        rwa [List.getElem_append_left hv] at h
      obtain ⟨houts_len, hsz, hu2, hwf_b2, heval_xs⟩ := ih hwf_xs
      have hfold : compileNormGates (xs ++ [g]) = compileNormStep (compileNormGates xs) g := by
        simp [compileNormGates, List.foldl_append]
      generalize hst : compileNormGates xs = st at houts_len hsz hu2 hwf_b2 heval_xs hfold
      rcases st with ⟨b2gs, outs⟩
      dsimp only at houts_len hsz hu2 hwf_b2 heval_xs hfold
      have hlast_wf := hwf xs.length (by simp)
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem_cons_zero] at hlast_wf
      have hstep_out : ∃ (extra : List B2Gate) (out : B2Out),
          compileNormStep (b2gs, outs) g = (b2gs ++ extra, outs ++ [out]) ∧
          extra.length ≤ (if g.isNonInput then 1 else 0) ∧
          (∀ bg ∈ extra, bg.op.isU2 = true) ∧
          (∀ (i : Nat) (hi : i < (b2gs ++ extra).length),
            (getElem (b2gs ++ extra) i hi).lhs < n + i ∧
            (getElem (b2gs ++ extra) i hi).rhs < n + i) ∧
          out.valid (n + (b2gs ++ extra).length) = true ∧
          ∀ z : Word,
            out.eval (evalB2Gates (b2gs ++ extra) (padInput n z)) =
              evalGateAux (xs ++ [g]) (vecOfWord n z) xs.length := by
        have hget_last : getElem? (xs ++ [g]) xs.length = some g := by
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
        cases g with
        | const b =>
            refine ⟨[], .const b, by simp [compileNormStep], by simp [NormGate.isNonInput],
              fun _ h => absurd h List.not_mem_nil, by simpa using hwf_b2, rfl, fun z => ?_⟩
            rw [evalGateAux_eq, hget_last]; rfl
        | «lit» x pos =>
            refine ⟨[], .wire x.val (!pos), by simp [compileNormStep], by simp [NormGate.isNonInput],
              fun _ h => absurd h List.not_mem_nil, by simpa using hwf_b2, ?_, fun z => ?_⟩
            · simp only [B2Out.valid, List.append_nil, decide_eq_true_eq]
              have := x.isLt; omega
            · rw [evalGateAux_eq, hget_last]
              simp only [List.append_nil, B2Out.eval]
              rw [evalB2Gates_prefix b2gs (padInput n z) (by rw [padInput_length]; exact x.isLt),
                lookup_padInput z x.isLt]
              unfold vecOfWord
              cases pos <;> cases PNP.OracleCircuit.lookup z x.val <;> decide
        | and a b =>
            have ha_lt : a < xs.length := hlast_wf.1
            have hb_lt : b < xs.length := hlast_wf.2
            have ha_d : outs.getD a (.const false) = outs[a]'(by omega) := by
              simp [List.getD, List.getElem?_eq_getElem (by omega : a < outs.length)]
            have hb_d : outs.getD b (.const false) = outs[b]'(by omega) := by
              simp [List.getD, List.getElem?_eq_getElem (by omega : b < outs.length)]
            obtain ⟨hva, heva⟩ := heval_xs a ha_lt (by omega)
            obtain ⟨hvb, hevb⟩ := heval_xs b hb_lt (by omega)
            have hev_last : ∀ z : Word,
                evalGateAux (xs ++ [.and a b]) (vecOfWord n z) xs.length =
                  (evalGateAux xs (vecOfWord n z) a && evalGateAux xs (vecOfWord n z) b) := by
              intro z
              rw [evalGateAux_eq, hget_last]
              simp only [ha_lt, hb_lt, and_self, ↓reduceIte]
              rw [evalGateAux_append_prefix xs [NormGate.and a b] _ a ha_lt,
                evalGateAux_append_prefix xs [NormGate.and a b] _ b hb_lt]
            cases hoa : outs[a]'(by omega) with
            | const ca =>
                cases ca with
                | false =>
                    refine ⟨[], .const false,
                      by unfold compileNormStep; dsimp only; rw [ha_d, hoa]; simp [compileB2And],
                      by simp [NormGate.isNonInput], fun _ h => absurd h List.not_mem_nil,
                      by simpa using hwf_b2, rfl, fun z => ?_⟩
                    rw [hev_last z, ← heva z, hoa]; rfl
                | true =>
                    cases hob : outs[b]'(by omega) with
                    | const cb =>
                        cases cb with
                        | false =>
                            refine ⟨[], .const false,
                              by unfold compileNormStep; dsimp only; rw [ha_d, hb_d, hoa, hob]; simp [compileB2And],
                              by simp [NormGate.isNonInput], fun _ h => absurd h List.not_mem_nil,
                              by simpa using hwf_b2, rfl, fun z => ?_⟩
                            rw [hev_last z, ← hevb z, hob]; simp [B2Out.eval]
                        | true =>
                            refine ⟨[], .const true,
                              by unfold compileNormStep; dsimp only; rw [ha_d, hb_d, hoa, hob]; simp [compileB2And],
                              by simp [NormGate.isNonInput], fun _ h => absurd h List.not_mem_nil,
                              by simpa using hwf_b2, rfl, fun z => ?_⟩
                            rw [hev_last z, ← heva z, ← hevb z, hoa, hob]; rfl
                    | wire wb nb =>
                        refine ⟨[], .wire wb nb,
                          by unfold compileNormStep; dsimp only; rw [ha_d, hb_d, hoa, hob]; simp [compileB2And],
                          by simp [NormGate.isNonInput], fun _ h => absurd h List.not_mem_nil,
                          by simpa using hwf_b2, by simpa [hob] using hvb, fun z => ?_⟩
                        rw [hev_last z, ← heva z, ← hevb z, hoa, hob]; simp [B2Out.eval]
            | wire wa na =>
                cases hob : outs[b]'(by omega) with
                | const cb =>
                    cases cb with
                    | false =>
                        refine ⟨[], .const false,
                          by unfold compileNormStep; dsimp only; rw [ha_d, hb_d, hoa, hob]; simp [compileB2And],
                          by simp [NormGate.isNonInput], fun _ h => absurd h List.not_mem_nil,
                          by simpa using hwf_b2, rfl, fun z => ?_⟩
                        rw [hev_last z, ← hevb z, hob]; simp [B2Out.eval]
                    | true =>
                        refine ⟨[], .wire wa na,
                          by unfold compileNormStep; dsimp only; rw [ha_d, hb_d, hoa, hob]; simp [compileB2And],
                          by simp [NormGate.isNonInput], fun _ h => absurd h List.not_mem_nil,
                          by simpa using hwf_b2, by simpa [hoa] using hva, fun z => ?_⟩
                        rw [hev_last z, ← heva z, ← hevb z, hoa, hob]; simp [B2Out.eval]
                | wire wb nb =>
                    have hwa : wa < n + b2gs.length := by
                      rw [hoa] at hva; simpa [B2Out.valid] using hva
                    have hwb : wb < n + b2gs.length := by
                      rw [hob] at hvb; simpa [B2Out.valid] using hvb
                    refine ⟨[⟨mkU2AndOp na nb, wa, wb⟩], .wire (n + b2gs.length) false,
                      by unfold compileNormStep; dsimp only; rw [ha_d, hb_d, hoa, hob]; rfl,
                      by simp [NormGate.isNonInput],
                      fun bg hbg => by simp at hbg; subst hbg; exact mkU2AndOp_isU2 na nb,
                      ?_, ?_, fun z => ?_⟩
                    · intro i hi
                      simp only [List.length_append, List.length_singleton] at hi
                      by_cases hlt : i < b2gs.length
                      · rw [List.getElem_append_left hlt]; exact hwf_b2 i hlt
                      · have heqi : i = b2gs.length := by omega
                        subst heqi
                        rw [List.getElem_append_right (Nat.le_refl _)]
                        simp only [Nat.sub_self, List.getElem_cons_zero]
                        exact ⟨hwa, hwb⟩
                    · simp only [B2Out.valid, List.length_append, List.length_singleton,
                        decide_eq_true_eq]
                      omega
                    · rw [hev_last z, ← heva z, ← hevb z, hoa, hob]
                      simp only [B2Out.eval, Bool.xor_false, evalB2Gates_append, evalB2Gates]
                      rw [lookup_append_singleton_eq (by rw [evalB2Gates_length, padInput_length])]
                      exact mkU2AndOp_eval na nb _ _
        | or a b =>
            have ha_lt : a < xs.length := hlast_wf.1
            have hb_lt : b < xs.length := hlast_wf.2
            have ha_d : outs.getD a (.const false) = outs[a]'(by omega) := by
              simp [List.getD, List.getElem?_eq_getElem (by omega : a < outs.length)]
            have hb_d : outs.getD b (.const false) = outs[b]'(by omega) := by
              simp [List.getD, List.getElem?_eq_getElem (by omega : b < outs.length)]
            obtain ⟨hva, heva⟩ := heval_xs a ha_lt (by omega)
            obtain ⟨hvb, hevb⟩ := heval_xs b hb_lt (by omega)
            have hev_last : ∀ z : Word,
                evalGateAux (xs ++ [.or a b]) (vecOfWord n z) xs.length =
                  (evalGateAux xs (vecOfWord n z) a || evalGateAux xs (vecOfWord n z) b) := by
              intro z
              rw [evalGateAux_eq, hget_last]
              simp only [ha_lt, hb_lt, and_self, ↓reduceIte]
              rw [evalGateAux_append_prefix xs [NormGate.or a b] _ a ha_lt,
                evalGateAux_append_prefix xs [NormGate.or a b] _ b hb_lt]
            cases hoa : outs[a]'(by omega) with
            | const ca =>
                cases ca with
                | true =>
                    refine ⟨[], .const true,
                      by unfold compileNormStep; dsimp only; rw [ha_d, hoa]; simp [compileB2Or],
                      by simp [NormGate.isNonInput], fun _ h => absurd h List.not_mem_nil,
                      by simpa using hwf_b2, rfl, fun z => ?_⟩
                    rw [hev_last z, ← heva z, hoa]; rfl
                | false =>
                    cases hob : outs[b]'(by omega) with
                    | const cb =>
                        cases cb with
                        | true =>
                            refine ⟨[], .const true,
                              by unfold compileNormStep; dsimp only; rw [ha_d, hb_d, hoa, hob]; simp [compileB2Or],
                              by simp [NormGate.isNonInput], fun _ h => absurd h List.not_mem_nil,
                              by simpa using hwf_b2, rfl, fun z => ?_⟩
                            rw [hev_last z, ← hevb z, hob]; simp [B2Out.eval]
                        | false =>
                            refine ⟨[], .const false,
                              by unfold compileNormStep; dsimp only; rw [ha_d, hb_d, hoa, hob]; simp [compileB2Or],
                              by simp [NormGate.isNonInput], fun _ h => absurd h List.not_mem_nil,
                              by simpa using hwf_b2, rfl, fun z => ?_⟩
                            rw [hev_last z, ← heva z, ← hevb z, hoa, hob]; rfl
                    | wire wb nb =>
                        refine ⟨[], .wire wb nb,
                          by unfold compileNormStep; dsimp only; rw [ha_d, hb_d, hoa, hob]; simp [compileB2Or],
                          by simp [NormGate.isNonInput], fun _ h => absurd h List.not_mem_nil,
                          by simpa using hwf_b2, by simpa [hob] using hvb, fun z => ?_⟩
                        rw [hev_last z, ← heva z, ← hevb z, hoa, hob]; simp [B2Out.eval]
            | wire wa na =>
                cases hob : outs[b]'(by omega) with
                | const cb =>
                    cases cb with
                    | true =>
                        refine ⟨[], .const true,
                          by unfold compileNormStep; dsimp only; rw [ha_d, hb_d, hoa, hob]; simp [compileB2Or],
                          by simp [NormGate.isNonInput], fun _ h => absurd h List.not_mem_nil,
                          by simpa using hwf_b2, rfl, fun z => ?_⟩
                        rw [hev_last z, ← hevb z, hob]; simp [B2Out.eval]
                    | false =>
                        refine ⟨[], .wire wa na,
                          by unfold compileNormStep; dsimp only; rw [ha_d, hb_d, hoa, hob]; simp [compileB2Or],
                          by simp [NormGate.isNonInput], fun _ h => absurd h List.not_mem_nil,
                          by simpa using hwf_b2, by simpa [hoa] using hva, fun z => ?_⟩
                        rw [hev_last z, ← heva z, ← hevb z, hoa, hob]; simp [B2Out.eval]
                | wire wb nb =>
                    have hwa : wa < n + b2gs.length := by
                      rw [hoa] at hva; simpa [B2Out.valid] using hva
                    have hwb : wb < n + b2gs.length := by
                      rw [hob] at hvb; simpa [B2Out.valid] using hvb
                    refine ⟨[⟨mkU2OrOp na nb, wa, wb⟩], .wire (n + b2gs.length) false,
                      by unfold compileNormStep; dsimp only; rw [ha_d, hb_d, hoa, hob]; rfl,
                      by simp [NormGate.isNonInput],
                      fun bg hbg => by simp at hbg; subst hbg; exact mkU2OrOp_isU2 na nb,
                      ?_, ?_, fun z => ?_⟩
                    · intro i hi
                      simp only [List.length_append, List.length_singleton] at hi
                      by_cases hlt : i < b2gs.length
                      · rw [List.getElem_append_left hlt]; exact hwf_b2 i hlt
                      · have heqi : i = b2gs.length := by omega
                        subst heqi
                        rw [List.getElem_append_right (Nat.le_refl _)]
                        simp only [Nat.sub_self, List.getElem_cons_zero]
                        exact ⟨hwa, hwb⟩
                    · simp only [B2Out.valid, List.length_append, List.length_singleton,
                        decide_eq_true_eq]
                      omega
                    · rw [hev_last z, ← heva z, ← hevb z, hoa, hob]
                      simp only [B2Out.eval, Bool.xor_false, evalB2Gates_append, evalB2Gates]
                      rw [lookup_append_singleton_eq (by rw [evalB2Gates_length, padInput_length])]
                      exact mkU2OrOp_eval na nb _ _
      obtain ⟨extra, out, hst_eq, hex_len, hex_u2, hwf_new, hout_val, hout_ev⟩ := hstep_out
      rw [hfold, hst_eq]
      dsimp only
      refine ⟨by simp [houts_len], ?_, ?_, hwf_new, ?_⟩
      · rw [List.length_append, List.filter_append, List.length_append]
        have hfilt_g : ([g].filter NormGate.isNonInput).length = if g.isNonInput then 1 else 0 := by
          cases g <;> rfl
        rw [hfilt_g]; omega
      · intro bg hbg
        rcases List.mem_append.mp hbg with h1 | h2
        · exact hu2 bg h1
        · exact hex_u2 bg h2
      · intro v hv hv'
        simp only [List.length_append, List.length_singleton] at hv
        by_cases hlt : v < xs.length
        · have hlt' : v < outs.length := by omega
          obtain ⟨hvv, hevv⟩ := heval_xs v hlt hlt'
          refine ⟨?_, fun z => ?_⟩
          · rw [List.getElem_append_left hlt']
            exact b2Out_valid_mono hvv (by rw [List.length_append]; omega)
          · rw [List.getElem_append_left hlt', b2Out_eval_append_gates hvv, hevv z,
              evalGateAux_append_prefix xs [g] (vecOfWord n z) v hlt]
        · have hveq : v = xs.length := by omega
          subst hveq
          refine ⟨?_, fun z => ?_⟩
          · rw [List.getElem_append_right (by omega)]
            have hsub : xs.length - outs.length = 0 := by omega
            simp only [hsub, List.getElem_cons_zero]
            exact hout_val
          · rw [List.getElem_append_right (by omega)]
            have hsub : xs.length - outs.length = 0 := by omega
            simp only [hsub, List.getElem_cons_zero]
            exact hout_ev z

/-- **Normalized Circuit → `NearMaxCircuitAndLinearBounds.B2Circuit` Compilation Bridge:**
Every output slice `o` of a well-formed normalized circuit `C` compiles constructively into a
well-formed `U_2` `B2Circuit` satisfying `ComputesB2Slice` and `HasB2Size` with
`size ≤ C.nonInputSize` (`≤ 2 * C.nonInputSize`). -/
theorem normToB2Slice_spec {n l : Nat} {C : NormCircuit n l} (hwf : C.WellFormed) (o : Fin l) :
    (normToB2Slice C o).WellFormed ∧
    (normToB2Slice C o).IsU2 ∧
    (normToB2Slice C o).size ≤ C.nonInputSize ∧
    ComputesB2Slice (normToB2Slice C o) (fun z => C.evalOut o (vecOfWord n z)) n ∧
    HasB2Size (fun z => C.evalOut o (vecOfWord n z)) n C.nonInputSize := by
  have hinv := compileNormGates_invariant C.gates hwf.2
  rcases hinv with ⟨houts_len, hsz, hu2, hwf_b2, hev⟩
  have ho_lt : C.outGate o < C.gates.length := hwf.1 o
  have ho_outs : C.outGate o < (compileNormGates C.gates).2.length := by omega
  have hout_eq : (normToB2Slice C o).out = (compileNormGates C.gates).2[C.outGate o]'ho_outs := by
    simp [normToB2Slice, List.getD, List.getElem?_eq_getElem ho_outs]
  obtain ⟨hout_val, hout_ev⟩ := hev (C.outGate o) ho_lt ho_outs
  have hwfB : (normToB2Slice C o).WellFormed :=
    B2Circuit.wellFormed_of_forall (by rw [hout_eq]; exact hout_val) hwf_b2
  have hcomp : ComputesB2Slice (normToB2Slice C o) (fun z => C.evalOut o (vecOfWord n z)) n := by
    refine ⟨hwfB, rfl, fun z _ => ?_⟩
    unfold B2Circuit.eval
    rw [hout_eq]
    exact hout_ev z
  exact ⟨hwfB, hu2, hsz, hcomp, ⟨normToB2Slice C o, hsz, hcomp⟩⟩

/-! ### Dual-Rail Normalization from `U_2` `B2Circuit` into `NormCircuit` (`≤ 2x` gate overhead) -/

/-- Dual-rail normalized gate pair `(posRail, negRail)` for any `U_2` `B2Op` on dual-rail inputs
`(aP, aN)` and `(bP, bN)` (`≤ 2` non-input gates per `U_2` gate). -/
def u2OpDualRail {n : Nat} (op : B2Op) (aP aN bP bN : Nat) : List (NormGate n) :=
  match op.f00, op.f01, op.f10, op.f11 with
  | false, false, false, false => [.const false, .const true]
  | true,  true,  true,  true  => [.const true, .const false]
  | false, false, true,  true  => [.or aP aP, .or aN aN]
  | true,  true,  false, false => [.or aN aN, .or aP aP]
  | false, true,  false, true  => [.or bP bP, .or bN bN]
  | true,  false, true,  false => [.or bN bN, .or bP bP]
  | false, false, false, true  => [.and aP bP, .or aN bN]
  | false, false, true,  false => [.and aP bN, .or aN bP]
  | false, true,  false, false => [.and aN bP, .or aP bN]
  | true,  false, false, false => [.and aN bN, .or aP bP]
  | false, true,  true,  true  => [.or aP bP, .and aN bN]
  | true,  false, true,  true  => [.or aP bN, .and aN bP]
  | true,  true,  false, true  => [.or aN bP, .and aP bN]
  | true,  true,  true,  false => [.or aN bN, .and aP bP]
  | _,     _,     _,     _     => [.const false, .const true]

/-- Constructive dual-rail normalization compiling any `U_2` `B2Circuit` `B` into a single-output
normalized circuit `NormCircuit B.varCount 1` with `nonInputSize ≤ 2 * B.size`. -/
def u2B2ToNorm (B : B2Circuit) : NormCircuit B.varCount 1 :=
  let litGates : List (NormGate B.varCount) :=
    (List.finRange B.varCount).flatMap fun i => [.lit i true, .lit i false]
  let bodyGates : List (NormGate B.varCount) :=
    B.gates.flatMap fun g =>
      u2OpDualRail g.op (2 * g.lhs) (2 * g.lhs + 1) (2 * g.rhs) (2 * g.rhs + 1)
  match B.out with
  | .const b =>
      { gates := litGates ++ bodyGates ++ [.const b]
        outGate := fun _ => (litGates ++ bodyGates).length }
  | .wire idx neg =>
      { gates := litGates ++ bodyGates
        outGate := fun _ => if neg then 2 * idx + 1 else 2 * idx }

/-- Length of `u2OpDualRail` is always `2`. -/
theorem u2OpDualRail_length {n : Nat} (op : B2Op) (aP aN bP bN : Nat) :
    (u2OpDualRail (n := n) op aP aN bP bN).length = 2 := by
  rcases op with ⟨f00, f01, f10, f11⟩
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> rfl

/-- Non-input gate count of `u2OpDualRail` is at most `2`. -/
theorem u2OpDualRail_nonInput_le {n : Nat} (op : B2Op) (aP aN bP bN : Nat) :
    ((u2OpDualRail (n := n) op aP aN bP bN).filter NormGate.isNonInput).length ≤ 2 :=
  (List.length_filter_le _ _).trans (le_of_eq (u2OpDualRail_length op aP aN bP bN))

/-- Helper: length of flatMap of length-2 lists. -/
theorem flatMap_len_two {α β : Type} (xs : List α) (f : α → List β)
    (hf : ∀ x, (f x).length = 2) : (xs.flatMap f).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, hf x, ih, List.length_cons]
      omega

/-- Exact indexing into flatMap of length-2 lists at `2 * v` and `2 * v + 1`. -/
theorem flatMap_len_two_getElem? {α β : Type} (xs : List α) (f : α → List β)
    (hf : ∀ x, (f x).length = 2) :
    ∀ v : Nat,
      getElem? (xs.flatMap f) (2 * v) = (xs[v]?).bind (fun x => getElem? (f x) 0) ∧
      getElem? (xs.flatMap f) (2 * v + 1) = (xs[v]?).bind (fun x => getElem? (f x) 1) := by
  induction xs with
  | nil => intro v; simp
  | cons x xs ih =>
      intro v
      cases v with
      | zero =>
          simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem?_cons_zero,
            Option.bind_some]
          rw [List.getElem?_append_left (by rw [hf x]; omega),
            List.getElem?_append_left (by rw [hf x]; omega)]
          exact ⟨rfl, rfl⟩
      | succ v' =>
          have h2 : 2 * (v' + 1) = 2 + 2 * v' := by omega
          have h21 : 2 * (v' + 1) + 1 = 2 + (2 * v' + 1) := by omega
          simp only [List.flatMap_cons, List.getElem?_cons_succ]
          refine ⟨?_, ?_⟩
          · rw [h2, List.getElem?_append_right (by rw [hf x]; omega), hf x, Nat.add_sub_cancel_left]
            exact (ih v').1
          · rw [h21, List.getElem?_append_right (by rw [hf x]; omega), hf x, Nat.add_sub_cancel_left]
            exact (ih v').2

/-- Dual-rail semantic correctness of `u2OpDualRail` for every `U_2` operation `op` (`14` ops). -/
theorem u2OpDualRail_eval {n : Nat} {op : B2Op} (hu2 : op.isU2 = true) (a b : Bool) :
    let evalPair : NormGate n → Bool := fun g =>
      match g with
      | .const c => c
      | .and x y => (if x = 0 then a else if x = 1 then !a else if x = 2 then b else !b) &&
                    (if y = 0 then a else if y = 1 then !a else if y = 2 then b else !b)
      | .or x y => (if x = 0 then a else if x = 1 then !a else if x = 2 then b else !b) ||
                   (if y = 0 then a else if y = 1 then !a else if y = 2 then b else !b)
      | _ => false
    (getElem? (u2OpDualRail (n := n) op 0 1 2 3) 0 |>.map evalPair) =
      some (op.eval a b) ∧
    (getElem? (u2OpDualRail (n := n) op 0 1 2 3) 1 |>.map evalPair) =
      some (!(op.eval a b)) := by
  rcases op with ⟨f00, f01, f10, f11⟩
  revert hu2
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> cases a <;> cases b <;>
    simp [u2OpDualRail, B2Op.isU2, B2Op.eval, B2Op.xorOp, B2Op.xnorOp]

/-- Helper: wire lookup on `evalB2Gates` at step `j < gs.length`. -/
theorem lookup_evalB2Gates_step (gs : List B2Gate) (vals : Word) (j : Nat) (hj : j < gs.length) :
    PNP.OracleCircuit.lookup (evalB2Gates gs vals) (vals.length + j) =
      gs[j].op.eval
        (PNP.OracleCircuit.lookup (evalB2Gates (gs.take j) vals) gs[j].lhs)
        (PNP.OracleCircuit.lookup (evalB2Gates (gs.take j) vals) gs[j].rhs) := by
  have hsplit : gs = gs.take j ++ [gs[j]] ++ gs.drop (j + 1) := by
    have h1 := List.take_append_drop j gs
    have h2 : gs.drop j = gs[j] :: gs.drop (j + 1) := List.drop_eq_getElem_cons hj
    rw [h2, ← List.singleton_append, ← List.append_assoc] at h1
    exact h1.symm
  conv_lhs => rw [hsplit]
  rw [evalB2Gates_append, evalB2Gates_append]
  have hlen_pre : (evalB2Gates (gs.take j) vals).length = vals.length + j := by
    rw [evalB2Gates_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)]
  rw [evalB2Gates_prefix (gs.drop (j + 1)) _ (by
    rw [evalB2Gates_length]; simp only [List.length_singleton]; omega)]
  simp only [evalB2Gates]
  rw [lookup_append_singleton_eq hlen_pre]

/-- **`U_2` `B2Circuit` → `NormCircuit` Normalization Bridge (`≤ 2x` gate overhead):**
Every well-formed `U_2` `B2Circuit` `B` compiles constructively via dual-rail De Morgan
normalization into a well-formed normalized Boolean circuit `u2B2ToNorm B` with
`nonInputSize ≤ 2 * B.size` computing the exact same Boolean function on `{0,1}^{B.varCount}`. -/
theorem u2B2ToNorm_spec {B : B2Circuit} (hwf : B.WellFormed) (hu2 : B.IsU2) :
    (u2B2ToNorm B).WellFormed ∧
    (u2B2ToNorm B).nonInputSize ≤ 2 * B.size ∧
    ∀ z : Word, z.length = B.varCount →
      (u2B2ToNorm B).evalOut ⟨0, by decide⟩ (vecOfWord B.varCount z) = B.eval z := by
  let litGates : List (NormGate B.varCount) :=
    (List.finRange B.varCount).flatMap fun i => [.lit i true, .lit i false]
  let bodyGates : List (NormGate B.varCount) :=
    B.gates.flatMap fun g =>
      u2OpDualRail g.op (2 * g.lhs) (2 * g.lhs + 1) (2 * g.rhs) (2 * g.rhs + 1)
  let baseGates : List (NormGate B.varCount) := litGates ++ bodyGates
  have hlit_len : litGates.length = 2 * B.varCount := by
    have := flatMap_len_two (List.finRange B.varCount)
      (fun i : Fin B.varCount => ([NormGate.lit i true, NormGate.lit i false])) (fun _ => rfl)
    simpa [litGates] using this
  have hbody_len : bodyGates.length = 2 * B.gates.length := by
    exact flatMap_len_two B.gates _ (fun g => u2OpDualRail_length g.op _ _ _ _)
  have hbase_len : baseGates.length = 2 * (B.varCount + B.gates.length) := by
    simp only [baseGates, List.length_append, hlit_len, hbody_len]; omega
  have hbase_wf : ∀ (w : Nat) (hw : w < baseGates.length),
      match baseGates[w] with | .and a b => a < w ∧ b < w | .or a b => a < w ∧ b < w | _ => True := by
    intro w hw
    by_cases hlt : w < litGates.length
    · rw [List.getElem_append_left hlt]
      have hidx := flatMap_len_two_getElem? (List.finRange B.varCount)
        (fun i : Fin B.varCount => ([NormGate.lit i true, NormGate.lit i false])) (fun _ => rfl) (w / 2)
      have hv_lt : w / 2 < B.varCount := by omega
      have hgw : litGates[w]? = some (litGates[w]'hlt) := List.getElem?_eq_getElem hlt
      by_cases hev : w % 2 = 0
      · have h0 := hidx.1
        rw [show 2 * (w / 2) = w by omega] at h0
        change litGates[w]? = _ at h0
        rw [hgw, List.getElem?_eq_getElem (by simpa using hv_lt)] at h0
        simp only [Option.bind_some, List.getElem?_cons_zero] at h0
        injection h0 with heq; rw [heq]; trivial
      · have h1 := hidx.2
        rw [show 2 * (w / 2) + 1 = w by omega] at h1
        change litGates[w]? = _ at h1
        rw [hgw, List.getElem?_eq_getElem (by simpa using hv_lt)] at h1
        simp only [Option.bind_some, List.getElem?_cons_succ, List.getElem?_cons_zero] at h1
        injection h1 with heq; rw [heq]; trivial
    · have hwb : w - litGates.length < bodyGates.length := by
        simp only [baseGates, List.length_append] at hw; omega
      rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
      set u := w - litGates.length
      have hj_lt : u / 2 < B.gates.length := by omega
      have hwf_j := hwf.2 ⟨u / 2, hj_lt⟩
      dsimp only at hwf_j
      have hidx := flatMap_len_two_getElem? B.gates
        (fun g => u2OpDualRail (n := B.varCount) g.op (2 * g.lhs) (2 * g.lhs + 1) (2 * g.rhs) (2 * g.rhs + 1))
        (fun g => u2OpDualRail_length g.op _ _ _ _) (u / 2)
      have hgw : bodyGates[u]? = some (bodyGates[u]'hwb) := List.getElem?_eq_getElem hwb
      have hbounds : ∀ x,
          x ∈ u2OpDualRail (n := B.varCount) B.gates[u / 2].op
              (2 * B.gates[u / 2].lhs) (2 * B.gates[u / 2].lhs + 1)
              (2 * B.gates[u / 2].rhs) (2 * B.gates[u / 2].rhs + 1) →
          match x with | .and a b => a < w ∧ b < w | .or a b => a < w ∧ b < w | _ => True := by
        intro x hx
        have h1 : 2 * B.gates[u / 2].lhs + 1 < w := by omega
        have h2 : 2 * B.gates[u / 2].rhs + 1 < w := by omega
        rcases hop : B.gates[u / 2].op with ⟨f00, f01, f10, f11⟩
        rw [hop] at hx
        cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;>
          simp only [u2OpDualRail, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
          rcases hx with rfl | rfl <;>
          first | trivial | exact ⟨by omega, by omega⟩
      by_cases hev : u % 2 = 0
      · have h0 := hidx.1
        rw [show 2 * (u / 2) = u by omega] at h0
        change bodyGates[u]? = _ at h0
        rw [hgw, List.getElem?_eq_getElem hj_lt] at h0
        simp only [Option.bind_some] at h0
        exact hbounds _ (List.mem_of_getElem? h0.symm)
      · have h1 := hidx.2
        rw [show 2 * (u / 2) + 1 = u by omega] at h1
        change bodyGates[u]? = _ at h1
        rw [hgw, List.getElem?_eq_getElem hj_lt] at h1
        simp only [Option.bind_some] at h1
        exact hbounds _ (List.mem_of_getElem? h1.symm)
  have hbase_ni : (baseGates.filter NormGate.isNonInput).length ≤ 2 * B.size := by
    unfold B2Circuit.size
    rw [show baseGates = litGates ++ bodyGates from rfl, List.filter_append, List.length_append]
    have hlit_0 : (litGates.filter NormGate.isNonInput).length = 0 := by
      rw [List.filter_eq_nil_iff.mpr]
      · rfl
      · intro g hg
        obtain ⟨i, _, hg'⟩ := List.mem_flatMap.mp hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
        rcases hg' with rfl | rfl <;> simp [NormGate.isNonInput]
    have hbody_le : (bodyGates.filter NormGate.isNonInput).length ≤ 2 * B.gates.length := by
      change ((B.gates.flatMap fun g =>
        u2OpDualRail g.op (2 * g.lhs) (2 * g.lhs + 1) (2 * g.rhs) (2 * g.rhs + 1)).filter
        NormGate.isNonInput).length ≤ 2 * B.gates.length
      generalize B.gates = gs
      induction gs with
      | nil => simp
      | cons g gs ih =>
          rw [List.flatMap_cons, List.filter_append, List.length_append, List.length_cons]
          have h1 := u2OpDualRail_nonInput_le (n := B.varCount) g.op
            (2 * g.lhs) (2 * g.lhs + 1) (2 * g.rhs) (2 * g.rhs + 1)
          omega
    omega
  have heval_base : ∀ (z : Word) (k : Nat), k < B.varCount + B.gates.length →
      evalGateAux baseGates (vecOfWord B.varCount z) (2 * k) =
        PNP.OracleCircuit.lookup (evalB2Gates B.gates (padInput B.varCount z)) k ∧
      evalGateAux baseGates (vecOfWord B.varCount z) (2 * k + 1) =
        !(PNP.OracleCircuit.lookup (evalB2Gates B.gates (padInput B.varCount z)) k) := by
    intro z k
    induction k using Nat.strongRecOn with
    | ind k ih =>
        intro hk
        by_cases hlt : k < B.varCount
        · have hidx := flatMap_len_two_getElem? (List.finRange B.varCount)
            (fun i : Fin B.varCount => ([NormGate.lit i true, NormGate.lit i false])) (fun _ => rfl) k
          have hfin : getElem? (List.finRange B.varCount) k = some ⟨k, hlt⟩ := by
            rw [List.getElem?_eq_getElem (by simpa using hlt)]; simp
          have h0 : baseGates[2 * k]? = some (.lit ⟨k, hlt⟩ true) := by
            rw [List.getElem?_append_left (by omega)]
            simpa [litGates, hfin] using hidx.1
          have h1 : baseGates[2 * k + 1]? = some (.lit ⟨k, hlt⟩ false) := by
            rw [List.getElem?_append_left (by omega)]
            simpa [litGates, hfin] using hidx.2
          rw [evalGateAux_eq, h0, evalGateAux_eq, h1]
          rw [evalB2Gates_prefix B.gates (padInput B.varCount z) (by rw [padInput_length]; exact hlt),
            lookup_padInput z hlt]
          exact ⟨rfl, rfl⟩
        · set j := k - B.varCount
          have hj_lt : j < B.gates.length := by omega
          have hk_eq : k = B.varCount + j := by omega
          have hwf_j := hwf.2 ⟨j, hj_lt⟩
          dsimp only at hwf_j
          have hlhs_lt : B.gates[j].lhs < k := by omega
          have hrhs_lt : B.gates[j].rhs < k := by omega
          have ihl := ih B.gates[j].lhs hlhs_lt (Nat.lt_trans hlhs_lt hk)
          have ihr := ih B.gates[j].rhs hrhs_lt (Nat.lt_trans hrhs_lt hk)
          have hidx := flatMap_len_two_getElem? B.gates
            (fun g => u2OpDualRail (n := B.varCount) g.op (2 * g.lhs) (2 * g.lhs + 1) (2 * g.rhs) (2 * g.rhs + 1))
            (fun g => u2OpDualRail_length g.op _ _ _ _) j
          have h0 : baseGates[2 * k]? =
              getElem? (u2OpDualRail (n := B.varCount) B.gates[j].op
                (2 * B.gates[j].lhs) (2 * B.gates[j].lhs + 1)
                (2 * B.gates[j].rhs) (2 * B.gates[j].rhs + 1)) 0 := by
            rw [List.getElem?_append_right (by omega)]
            have hsub : 2 * k - litGates.length = 2 * j := by omega
            rw [hsub]
            simpa [bodyGates, List.getElem?_eq_getElem hj_lt] using hidx.1
          have h1 : baseGates[2 * k + 1]? =
              getElem? (u2OpDualRail (n := B.varCount) B.gates[j].op
                (2 * B.gates[j].lhs) (2 * B.gates[j].lhs + 1)
                (2 * B.gates[j].rhs) (2 * B.gates[j].rhs + 1)) 1 := by
            rw [List.getElem?_append_right (by omega)]
            have hsub : 2 * k + 1 - litGates.length = 2 * j + 1 := by omega
            rw [hsub]
            simpa [bodyGates, List.getElem?_eq_getElem hj_lt] using hidx.2
          have hstep : PNP.OracleCircuit.lookup (evalB2Gates B.gates (padInput B.varCount z)) k =
              B.gates[j].op.eval
                (PNP.OracleCircuit.lookup (evalB2Gates B.gates (padInput B.varCount z)) B.gates[j].lhs)
                (PNP.OracleCircuit.lookup (evalB2Gates B.gates (padInput B.varCount z)) B.gates[j].rhs) := by
            rw [hk_eq]
            have hstep' := lookup_evalB2Gates_step B.gates (padInput B.varCount z) j hj_lt
            rw [padInput_length] at hstep'
            rw [hstep']
            have htake_eq : ∀ u < B.varCount + j,
                PNP.OracleCircuit.lookup (evalB2Gates B.gates (padInput B.varCount z)) u =
                PNP.OracleCircuit.lookup (evalB2Gates (B.gates.take j) (padInput B.varCount z)) u := by
              intro u hu
              have hsp : B.gates = B.gates.take j ++ B.gates.drop j := (List.take_append_drop j B.gates).symm
              conv_lhs => rw [hsp, evalB2Gates_append]
              rw [evalB2Gates_prefix (B.gates.drop j) _ (by
                rw [evalB2Gates_length, padInput_length, List.length_take,
                  Nat.min_eq_left (Nat.le_of_lt hj_lt)]; exact hu)]
            rw [htake_eq B.gates[j].lhs hwf_j.1, htake_eq B.gates[j].rhs hwf_j.2]
          rw [hstep]
          have hu2_j : B.gates[j].op.isU2 = true := hu2 B.gates[j] (List.getElem_mem hj_lt)
          set aV := PNP.OracleCircuit.lookup (evalB2Gates B.gates (padInput B.varCount z)) B.gates[j].lhs
          set bV := PNP.OracleCircuit.lookup (evalB2Gates B.gates (padInput B.varCount z)) B.gates[j].rhs
          have h2a0 : 2 * B.gates[j].lhs < 2 * k := by omega
          have h2a1 : 2 * B.gates[j].lhs + 1 < 2 * k := by omega
          have h2b0 : 2 * B.gates[j].rhs < 2 * k := by omega
          have h2b1 : 2 * B.gates[j].rhs + 1 < 2 * k := by omega
          have h2a0' : 2 * B.gates[j].lhs < 2 * k + 1 := by omega
          have h2a1' : 2 * B.gates[j].lhs + 1 < 2 * k + 1 := by omega
          have h2b0' : 2 * B.gates[j].rhs < 2 * k + 1 := by omega
          have h2b1' : 2 * B.gates[j].rhs + 1 < 2 * k + 1 := by omega
          rcases hop : B.gates[j].op with ⟨f00, f01, f10, f11⟩
          rw [hop] at h0 h1 hu2_j
          cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;>
            simp [B2Op.isU2, B2Op.xorOp, B2Op.xnorOp] at hu2_j <;>
            simp only [u2OpDualRail, List.getElem?_cons_zero, List.getElem?_cons_succ] at h0 h1 <;>
            rw [evalGateAux_eq, h0, evalGateAux_eq, h1] <;>
            simp only [h2a0, h2a1, h2b0, h2b1, h2a0', h2a1', h2b0', h2b1', and_self, ↓reduceIte,
              ihl.1, ihl.2, ihr.1, ihr.2] <;>
            (cases aV <;> cases bV <;> decide)
  cases hout : B.out with
  | const b =>
      have hgates : (u2B2ToNorm B).gates = baseGates ++ [.const b] := by
        simp [u2B2ToNorm, hout, baseGates, litGates, bodyGates]
      have houtg : ∀ o, (u2B2ToNorm B).outGate o = baseGates.length := by
        intro o; simp [u2B2ToNorm, hout, baseGates, litGates, bodyGates]
      refine ⟨?_, ?_, fun z _ => ?_⟩
      · refine ⟨fun o => by rw [hgates, houtg]; simp, fun w hw => ?_⟩
        have hw' : w < (baseGates ++ [NormGate.const b]).length := by
          rw [← hgates]; exact hw
        have hget : (u2B2ToNorm B).gates[w]'hw =
            getElem (baseGates ++ [NormGate.const b]) w hw' := by
          simp [hgates]
        rw [hget]
        by_cases hlt : w < baseGates.length
        · rw [List.getElem_append_left hlt]
          have hwf_w := hbase_wf w hlt
          cases hgw : baseGates[w]'hlt <;> simp only [hgw] at hwf_w ⊢ <;> exact hwf_w
        · have heq : w = baseGates.length := by
            rw [List.length_append, List.length_singleton] at hw'; omega
          subst heq
          rw [List.getElem_append_right (Nat.le_refl _)]
          simp only [Nat.sub_self, List.getElem_cons_zero]
      · unfold NormCircuit.nonInputSize
        rw [hgates, List.filter_append, List.filter_cons, List.filter_nil]
        simp only [NormGate.isNonInput, Bool.false_eq_true, ↓reduceIte, List.length_append,
          List.length_nil, Nat.add_zero]
        exact hbase_ni
      · unfold NormCircuit.evalOut NormCircuit.evalGate B2Circuit.eval
        rw [hgates, houtg, hout]
        simp only [B2Out.eval]
        rw [evalGateAux_eq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero]
  | wire idx neg =>
      have hgates : (u2B2ToNorm B).gates = baseGates := by
        simp [u2B2ToNorm, hout, baseGates, litGates, bodyGates]
      have houtg : ∀ o, (u2B2ToNorm B).outGate o = (if neg then 2 * idx + 1 else 2 * idx) := by
        intro o; simp [u2B2ToNorm, hout]
      have hidx_lt : idx < B.varCount + B.gates.length := by
        have h := hwf.1; rw [hout] at h; simpa [B2Out.valid] using h
      refine ⟨?_, ?_, fun z _ => ?_⟩
      · refine ⟨fun o => ?_, ?_⟩
        · rw [hgates, houtg, hbase_len]
          cases neg <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
        · intro w hw
          have hw' : w < baseGates.length := by rwa [← hgates]
          have hget : (u2B2ToNorm B).gates[w]'hw = baseGates[w]'hw' := by
            simp [hgates]
          rw [hget]
          have hwf_w := hbase_wf w hw'
          cases hgw : baseGates[w]'hw' <;> simp only [hgw] at hwf_w ⊢ <;> exact hwf_w
      · unfold NormCircuit.nonInputSize
        rw [hgates]
        exact hbase_ni
      · unfold NormCircuit.evalOut NormCircuit.evalGate B2Circuit.eval
        rw [hgates, houtg, hout]
        simp only [B2Out.eval]
        have hev := heval_base z idx hidx_lt
        cases neg
        · simpa using hev.1
        · simpa using hev.2

/-- **Contrast Bridge against `NearMaxCircuitAndLinearBounds.gate_elimination_potential_barrier`:**
While any local single-variable gate-elimination potential `P` over `2 n` variables (`Conv_n`)
or `2 n^2` variables (`BMM_n`) is capped at `kStep * N + b₀`, Lingas's normalized conjunction-depth
lower bound unconditionally surpasses `kStep * N + b₀` for every rational `0 < ε < 1/4` and all
`n ≥ N₀(a, b, kStep, b₀)` (with exact compilation into `NearMaxCircuitAndLinearBounds.B2Circuit`). -/
theorem lingas18_surpasses_gate_elimination_potential_barrier
    {S : Type} (P : LocalElimPotential S) (a b : Nat) (h4a : 4 * a < b) :
    ∃ N₀ : Nat, 1 ≤ N₀ ∧
      (∀ (n d : Nat), N₀ ≤ n → 1 ≤ d → 2 ^ (b * d) ≤ n ^ a →
        ∀ (s₀ : S) (_hvars : P.vars s₀ = 2 * n)
          (C : NormCircuit (n + n) (2 * n - 1)),
          C.WellFormed → C.ComputesForm (convForm n) → C.outConjDepth ≤ d →
          P.circuitSize s₀ < C.andGateCount ∧ P.potential s₀ < C.andGateCount) ∧
      (∀ (n d : Nat), N₀ ≤ n → 1 ≤ d → 2 ^ (b * d) ≤ n ^ a →
        ∀ (s₀ : S) (_hvars : P.vars s₀ = 2 * n ^ 2)
          (C : NormCircuit (n * n + n * n) (n * n)),
          C.WellFormed → C.ComputesForm (bmmForm n) → C.outConjDepth ≤ d →
          P.circuitSize s₀ < C.andGateCount ∧ P.potential s₀ < C.andGateCount) := by
  obtain ⟨N₁, hN₁, hconv⟩ := lingas18_corollary9_conv_beats_linear a b P.kStep P.b₀ h4a
  obtain ⟨N₂, hN₂, hbmm⟩ := lingas18_corollary10_bmm_beats_linear a b P.kStep P.b₀ h4a
  refine ⟨max N₁ N₂, le_trans hN₁ (Nat.le_max_left _ _), ?_, ?_⟩
  · intro n d hn hd1 hlog s₀ hvars C hwf hc hd
    have hbar := gate_elimination_potential_barrier P s₀ (le_refl _)
    have hgt := hconv n d (le_trans (Nat.le_max_left _ _) hn) hd1 hlog C hwf hc hd
    rw [hvars] at hbar
    exact ⟨lt_of_le_of_lt hbar.1 hgt, lt_of_le_of_lt hbar.2.1 hgt⟩
  · intro n d hn hd1 hlog s₀ hvars C hwf hc hd
    have hbar := gate_elimination_potential_barrier P s₀ (le_refl _)
    have hgt := hbmm n d (le_trans (Nat.le_max_right _ _) hn) hd1 hlog C hwf hc hd
    rw [hvars] at hbar
    exact ⟨lt_of_le_of_lt hbar.1 hgt, lt_of_le_of_lt hbar.2.1 hgt⟩

end PNP.Lingas18
