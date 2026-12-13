/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BN13KrawtchoukSymmetrizationCore
import PNP.BN13PolytopeFarkasCore
import PNP.BN13SmallBiasROCNFTheorem
import PNP.DETT09SmallBiasSandwichCore
import PNP.DETT09GeneralDNFFoolingTheorem
import PNP.DETT09SmallBiasDNFLowerBoundTheorem
import PNP.GMRTV12ROCNFFoolingTheorem

/-!
# Bazzi–Nahas (`2013` / *Theory of Computing Systems* `2017`) Unified Read-Once CNF Atlas

This module provides a compact, zero-`Mathlib`-import top-level atlas (`BN13SmallBiasROCNFPackage`)
for Louay Bazzi & Mohammad Nahas, *Small-Bias Sets Can Fool Read-Once CNFs* (`ECCC TR13-034`,
`0`-black-box) together with:

1. **Kernel-Checked Concrete Witnesses (`by decide`):**
   - Small `(m = 4, c = 2, d = 1)` Krawtchouk table and exact `(1, π)`-wise independent
     non-hitting weight-`3` witness (`bn13SmallWitnessDist`), with exact `bias = 1 / 9`,
     non-hitting `probEvent = 0`, and uniform acceptance `(3 / 4)^4 = 81 / 256`, alongside the
     `c = 1` equality table `K_t^{(2,1)}(1) ∈ {1, 0, -1}`.
   - Boundary and errata guards (`[BN13-E1..E3]`) separating negative boundary cases
     (`c = 7, 17, 19, 28`) from verified positive guards (`c = 8, 18, 20, 29`), and refuting the
     printed reversed clause-removal inequality at `c = 2, m = 9 → m' = 8`.
2. **Cross-Paper Bridges (`BN13` ↔ `DETT09` ↔ `GMRTV12`):**
   - Tight match between `BN13`'s `2^{-Ω(log^2 n)}` small-bias read-once CNF lower bound
     (`bn13_cor1_5`) and `DETT09`'s `cyclotomicAGHPGen` `2^{-O(log^2 n)}` small-bias PRG upper
     bound (`dett09_thm3_1_readOnce_cyclotomic_bridge`, `dett09_thm4_2_general_cnf_cyclotomicPRG`).
   - Exact LP sandwiching duality (`dett09_prop2_6_2_7_sandwich_iff`) instantiated at `BN13`'s
     Fourier `L₁` (`bn13_cor1_6`) and character-span (`bn13_cor1_8_fourier`) lower bounds.
   - Structural contrast between `DETT09` read-once/mod-3 DNF lower bounds (`tribesDNF`, `GF(4)`,
     `MOD_3`), `BN13`'s arbitrary regular read-once CNF lower bounds, and `GMRTV12`'s
     `o(log^2 n)`-seed iterative-restriction read-once CNF/DNF PRG (`gmrtv12_rocnf_prg_theorem`).
-/

namespace PNP.BN13SmallBiasROCNFAtlas

set_option autoImplicit false

open scoped BigOperators
open PNP.NisanZuckermanExtractorCore
open PNP.GMRTV12PseudorandomRestrictCore
open PNP.BN13KrawtchoukSymmetrizationCore
open PNP.BN13PolytopeFarkasCore
open PNP.BN13SmallBiasROCNFTheorem
open PNP.DETT09SmallBiasSandwichCore
open PNP.DETT09GeneralDNFFoolingTheorem
open PNP.DETT09SmallBiasDNFLowerBoundTheorem
open PNP.GMRTV12ROCNFFoolingTheorem

/-! ## Section 1: Concrete Small-Parameter & Guard Witnesses (`by decide`) -/

section ConcreteWitnesses

/-- Concrete weight distribution `γ = (0, 0, 0, 1, 0)` on `Fin 5` for the `(m = 4, c = 2, d = 1)`
non-hitting `(1, π)`-wise independent witness. -/
def bn13SmallWitnessWeightDist : QDist (Fin 5) where
  p w := if w.1 = 3 then 1 else 0
  nonneg w := by split_ifs <;> norm_num
  sum_one := by rw [Fin.sum_univ_five]; norm_num

-- Expectation under `bn13SmallWitnessWeightDist` selects the weight-3 coordinate.
private theorem expect_witnessWeight_eq (f : Fin 5 → ℚ) :
    expect bn13SmallWitnessWeightDist f = f ⟨3, by decide⟩ := by
  unfold expect bn13SmallWitnessWeightDist
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun w : Fin 5 => (if w.1 = 3 then (1 : ℚ) else 0) * f w)
    (Finset.mem_univ (⟨3, by decide⟩ : Fin 5))
  rw [← hsplit]
  have hother :
      (∑ w ∈ Finset.univ.erase (⟨3, by decide⟩ : Fin 5),
        (if w.1 = 3 then (1 : ℚ) else 0) * f w) = 0 := by
    refine Finset.sum_eq_zero fun w hw => ?_
    have hne : w.1 ≠ 3 := fun h => (Finset.mem_erase.mp hw).1 (Fin.ext h)
    simp [hne]
  rw [hother, add_zero]
  simp

/-- Lifted `π`-symmetric distribution on `8` bits for `(m = 4, c = 2, d = 1)`. -/
noncomputable def bn13SmallWitnessDist : QDist (Fin (4 * 2) → Bool) :=
  liftWeightDist (by decide : 1 ≤ 2) (canonPartition 4 2) bn13SmallWitnessWeightDist

/-- **Concrete Krawtchouk Tables (`(m = 4, c = 2)` & `c = 1` Equality):**
Verifies `K_1^{(4,2)}(3) = 0` (`1`-wise independence of weight `3`), `max_{t ≥ 1} |K_t^{(4,2)}(3)| = 1 / 9`,
and `K_2^{(2,1)}(1) = -1` (equality case `c = 1` where bias equals `1`). -/
theorem bn13_m4_c2_d1_krawtchouk_witness :
    krawtchouk 4 2 0 3 = 1 ∧
    krawtchouk 4 2 1 3 = 0 ∧
    krawtchouk 4 2 2 3 = -1 / 9 ∧
    krawtchouk 4 2 3 3 = 2 / 27 ∧
    krawtchouk 4 2 4 3 = -1 / 27 ∧
    krawtchouk 2 1 0 1 = 1 ∧
    krawtchouk 2 1 1 1 = 0 ∧
    krawtchouk 2 1 2 1 = -1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [krawtchouk, krawtchoukSum, Finset.sum_range_succ, Nat.choose]

/-- **Parameter Guards & Errata Boundary Witnesses (`by decide`):**
Checks all discrete boundaries separating `BN13`'s false regimes from valid regimes:
`c = 7` vs `c = 8` (`Lem 6.3` `200 · 2^c ≤ 2^{2c}`), `c = 19` vs `c = 20` (`m / 2^c = 200` bias base `< 1`),
`c = 28, m = 2^{40}` (`β = 0.43` bias base `> 1`), `[BN13-E1]` (`c = 2, m = 9 → m' = 8`), and
the `(m = 4, c = 2, w = 3)` fiber cardinality `C(4, 3) · (2^2 - 1)^3 = 108`. -/
theorem bn13_guards_decide_witness :
    2 ^ (2 * 7) < 200 * 2 ^ 7 ∧
    200 * 2 ^ 8 ≤ 2 ^ (2 * 8) ∧
    (2 ^ 19 - 1) ^ 2 < 8 ^ 2 * 50 * (200 * 2 ^ 19) ∧
    8 ^ 2 * 50 * (200 * 2 ^ 20) < (2 ^ 20 - 1) ^ 2 ∧
    (2 ^ 28 - 1) ^ 2 < 8 ^ 2 * 1024 * 2 ^ 40 ∧
    200 * 2 ^ 28 ≤ 2 ^ 40 ∧
    3 ^ 9 * 4 ^ 8 < 3 ^ 8 * 4 ^ 9 ∧
    Nat.choose 4 3 * (2 ^ 2 - 1) ^ 3 = 108 := by
  decide

-- Nonzero vector has positive `π`-weight (`1 ≤ piWeight π z`).
private theorem piWeight_pos_of_ne_false {m c : Nat} (π : RegPartition m c)
    {z : Fin (m * c) → Bool} (hz : z ≠ fun _ => false) :
    0 < piWeight π z := by
  have hex : ∃ i : Fin (m * c), z i = true := by
    by_contra hnone
    apply hz
    funext i
    cases hi : z i
    · rfl
    · exfalso; exact hnone ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hex
  let p := π.blockEquiv.symm i
  have hmem : p.1 ∈ Finset.univ.filter (fun j : Fin m => π.bitsEquiv z j ≠ fun _ => false) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro hfalse
    have hbit : π.bitsEquiv z p.1 p.2 = z i := by
      simp only [RegPartition.bitsEquiv, Equiv.coe_fn_mk, p, π.blockEquiv.apply_symm_apply]
    have h0 : π.bitsEquiv z p.1 p.2 = false := congrFun hfalse p.2
    rw [hbit, hi] at h0
    cases h0
  rw [piWeight_bitsEquiv]
  exact Finset.card_pos.mpr ⟨p.1, hmem⟩

-- Every `z` with `0 < piWeight π z` has nonempty `vecSupp z`.
private theorem vecSupp_ne_empty_of_piWeight_pos {m c : Nat} (π : RegPartition m c)
    {z : Fin (m * c) → Bool} (hw : 0 < piWeight π z) :
    vecSupp z ≠ ∅ := by
  intro hem
  have hz0 : z = fun _ => false := (vecSupp_eq_empty_iff z).mp hem
  have hfilt : (Finset.univ.filter (fun j : Fin m => π.bitsEquiv z j ≠ fun _ => false)) = ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_not]
    funext k
    simp only [RegPartition.bitsEquiv, Equiv.coe_fn_mk, hz0]
  rw [piWeight_bitsEquiv, hfilt, Finset.card_empty] at hw
  omega

/-- **Exact Small Non-Hitting `(1, π)`-Wise Independent Witness (`(m = 4, c = 2, d = 1)`):**
`bn13SmallWitnessDist` is `(canonPartition 4 2)`-symmetric, `(1, π)`-wise independent,
assigns probability `0` to `(canonPartition 4 2).toROCNF`, and achieves exact `bias = 1 / 9`,
while the uniform acceptance probability is `(3 / 4)^4 = 81 / 256` and `InWeightPolytope 4 2 1` holds. -/
theorem bn13_small_witness_specs :
    let π := canonPartition 4 2
    InWeightPolytope 4 2 1 bn13SmallWitnessWeightDist ∧
    IsPiSymmetric π bn13SmallWitnessDist ∧
    IsDPiWiseIndep π bn13SmallWitnessDist 1 ∧
    probEvent bn13SmallWitnessDist π.toROCNF.eval = 0 ∧
    bias bn13SmallWitnessDist = 1 / 9 ∧
    probEvent (unifDist (Fin (4 * 2) → Bool)) π.toROCNF.eval = 81 / 256 := by
  intro π
  have hspec := liftWeightDist_spec (by decide : 1 ≤ 2) π bn13SmallWitnessWeightDist
  have hSym : IsPiSymmetric π bn13SmallWitnessDist := hspec.1
  have hInd_dist : inducedWeightDist π bn13SmallWitnessDist = bn13SmallWitnessWeightDist := hspec.2
  have hbias_formula : ∀ z : Fin (4 * 2) → Bool,
      biasAt bn13SmallWitnessDist z = krawtchouk 4 2 (piWeight π z) 3 := by
    intro z
    rw [bn13_cor4_3 (by decide : 1 ≤ 2) π hSym z, hInd_dist]
    exact expect_witnessWeight_eq (fun w => krawtchouk 4 2 (piWeight π z) w.1)
  have hPoly : InWeightPolytope 4 2 1 bn13SmallWitnessWeightDist := by
    refine ⟨?_, ?_⟩
    · simp [bn13SmallWitnessWeightDist]
    · intro t ht1 htd
      have ht : t = 1 := by omega
      subst ht
      rw [expect_witnessWeight_eq (fun w => krawtchouk 4 2 1 w.1)]
      exact bn13_m4_c2_d1_krawtchouk_witness.2.1
  have hInd : IsDPiWiseIndep π bn13SmallWitnessDist 1 := by
    rw [isDPiWiseIndep_iff_biasAt_eq_zero]
    intro z hz hw
    have hpos : 0 < piWeight π z := piWeight_pos_of_ne_false π hz
    have h1 : piWeight π z = 1 := by omega
    rw [hbias_formula z, h1]
    exact bn13_m4_c2_d1_krawtchouk_witness.2.1
  have h0 : probEvent bn13SmallWitnessDist π.toROCNF.eval = 0 := by
    rw [probEvent_toROCNF_eq_inducedWeightDist_last π bn13SmallWitnessDist, hInd_dist]
    simp [bn13SmallWitnessWeightDist]
  have hbias_le : bias bn13SmallWitnessDist ≤ 1 / 9 := by
    rw [bias_le_iff_isEpsBiased _ (by norm_num)]
    intro S hS
    let z : Fin (4 * 2) → Bool := (vecSuppEquiv (4 * 2)).symm S
    have hsupp : vecSupp z = S := (vecSuppEquiv (4 * 2)).apply_symm_apply S
    have hz : z ≠ fun _ => false := by
      intro hz0
      apply hS
      have h0' : vecSupp (fun _ : Fin (4 * 2) => false) = ∅ := (vecSupp_eq_empty_iff _).mpr rfl
      rw [← hsupp, hz0, h0']
    have hpos := piWeight_pos_of_ne_false π hz
    have hle := piWeight_le π z
    have hchi : expect bn13SmallWitnessDist (chi S) = krawtchouk 4 2 (piWeight π z) 3 := by
      have h1 := hbias_formula z
      unfold biasAt at h1
      rw [hsupp] at h1
      exact h1
    rw [hchi]
    have hcases : piWeight π z = 1 ∨ piWeight π z = 2 ∨ piWeight π z = 3 ∨ piWeight π z = 4 := by
      omega
    rcases hcases with h | h | h | h
    · rw [h, bn13_m4_c2_d1_krawtchouk_witness.2.1]; norm_num
    · rw [h, bn13_m4_c2_d1_krawtchouk_witness.2.2.1]; norm_num
    · rw [h, bn13_m4_c2_d1_krawtchouk_witness.2.2.2.1]; norm_num
    · rw [h, bn13_m4_c2_d1_krawtchouk_witness.2.2.2.2.1]; norm_num
  have hbias_ge : 1 / 9 ≤ bias bn13SmallWitnessDist := by
    have hcard : 0 < (Finset.univ.filter (fun z : Fin (4 * 2) → Bool => piWeight π z = 2)).card := by
      rw [card_piWeight_eq]
      decide
    obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp hcard
    have hw2 : piWeight π z₀ = 2 := (Finset.mem_filter.mp hz₀).2
    have hne : vecSupp z₀ ≠ ∅ := vecSupp_ne_empty_of_piWeight_pos π (by omega)
    have hbd := isEpsBiased_bias bn13SmallWitnessDist (vecSupp z₀) hne
    have hval : expect bn13SmallWitnessDist (chi (vecSupp z₀)) = -1 / 9 := by
      have h1 := hbias_formula z₀
      unfold biasAt at h1
      rw [h1, hw2]
      exact bn13_m4_c2_d1_krawtchouk_witness.2.2.1
    rw [hval] at hbd
    have habs : |(-1 / 9 : ℚ)| = 1 / 9 := by norm_num
    linarith
  have hbias_eq : bias bn13SmallWitnessDist = 1 / 9 := le_antisymm hbias_le hbias_ge
  have hp_unif : probEvent (unifDist (Fin (4 * 2) → Bool)) π.toROCNF.eval = 81 / 256 := by
    rw [π.toROCNF_expect_unif]
    norm_num
  exact ⟨hPoly, hSym, hInd, h0, hbias_eq, hp_unif⟩

end ConcreteWitnesses

/-! ## Section 2: Master Verification Package (`BN13SmallBiasROCNFPackage`) -/

section MasterPackage

/-- Complete packaged statement of Bazzi–Nahas (`2013` / *Theory of Computing Systems* `2017`)
`§§1–7` + Appendix A, bundling all symmetrization, Krawtchouk, polytope, guard/errata repairs
(`[BN13-E1..E4]`), concrete witnesses, and main lower-bound/dual theorems without black-box axioms. -/
structure BN13SmallBiasROCNFPackage : Type where
  -- Exact `π`-symmetrization via `GL_n(F_2)` block permutations (`Lemma 3.1` + `[BN13-E4]`).
  lemma3_1 : type_of% @bn13_lemma3_1_symmetrization
  -- Exact Krawtchouk representation of `π`-symmetric biases (`Corollary 4.3`).
  cor4_3 : type_of% @bn13_cor4_3
  -- Small-bias bound for `(d, π)`-wise independent `π`-symmetric distributions (`Corollary 5.3`).
  cor5_3 : type_of% @bn13_cor5_3
  -- Farkas-polytope existence for `c ≥ 8`, `200 · 2^c ≤ m ≤ 2^{2c}`, `2^{c+1} ∣ m` (`Lemma 6.3`).
  lemma6_3 : type_of% @bn13_lemma6_3
  -- `[BN13-E1]` Repaired clause-removal inequality and reversed-bound refutation (`c = 2, m = 9 → 8`).
  e1_repaired : type_of% @bn13_e1_clause_removal_bounds
  -- Explicit `[BN13-E1]` counterexample refuting the printed reversed bound.
  e1_refuted : type_of% @bn13_e1_printed_reversed_bound_refuted
  -- Exact `c ≥ 18` nonemptiness guard for `Cor 7.1` at `β = 0.43`.
  c18_guard : type_of% @bn13_cor7_1_beta43_guard_iff
  -- Positive `c ≥ 20` guard for `m / 2^c = 200` bias base `< 1` (`c = 19` refuted).
  c20_guard : type_of% @bn13_m2c_200_base_lt_one_of_c20
  -- Negative `c = 28, m = 2^{40}` counterexample vs `c ≥ 29` base `< 1` guard (`β = 0.43`).
  c28_refuted : type_of% @bn13_beta43_c28_counterexample
  -- Positive `c ≥ 29` guard ensuring exponential bias decay at `β = 0.43`.
  c29_guard : type_of% @bn13_beta43_base_lt_one_of_c29
  -- `Corollary 7.1`: `2^{c+1} ∣ m` small-bias non-hitting distribution (`c ≥ 29`).
  cor7_1 : type_of% @bn13_cor7_1
  -- `Theorem 1.4`: General arbitrary `c`-regular read-once CNF lower bound (`c ≥ 29`).
  thm1_4 : type_of% @bn13_thm1_4
  -- `Corollary 1.5`: Explicit `p = n^{-Θ(1)}` family with `bias ≤ 2^{-Ω(log^2 n)}`.
  cor1_5 : type_of% @bn13_cor1_5
  -- `Corollary 1.6`: Exponential Fourier `L₁`-norm separator lower bound.
  cor1_6 : type_of% @bn13_cor1_6
  -- `Theorem 1.7`: Non-hitting `(d₀, π)`-wise independent distribution (`c ≥ 8`).
  thm1_7 : type_of% @bn13_thm1_7
  -- `Corollary 1.8` (polynomial form): separator contains monomial spanning `> d` clauses.
  cor1_8_poly : type_of% @bn13_cor1_8_poly
  -- `Corollary 1.8` (`ℚ`-Fourier form): separator contains character spanning `> d` clauses.
  cor1_8_fourier : type_of% @bn13_cor1_8_fourier
  -- Kernel-checked small `(m = 4, c = 2, d = 1)` and `c = 1` Krawtchouk witness.
  m4_c2_witness : type_of% @bn13_small_witness_specs
  -- `decide`-checked discrete boundary guards (`c = 7, 8, 19, 20, 28`).
  guards_decide : type_of% @bn13_guards_decide_witness

/-- Canonical zero-axiom instance of `BN13SmallBiasROCNFPackage`. -/
noncomputable def bn13SmallBiasROCNFAtlas : BN13SmallBiasROCNFPackage where
  lemma3_1 := @bn13_lemma3_1_symmetrization
  cor4_3 := @bn13_cor4_3
  cor5_3 := @bn13_cor5_3
  lemma6_3 := @bn13_lemma6_3
  e1_repaired := @bn13_e1_clause_removal_bounds
  e1_refuted := @bn13_e1_printed_reversed_bound_refuted
  c18_guard := @bn13_cor7_1_beta43_guard_iff
  c20_guard := @bn13_m2c_200_base_lt_one_of_c20
  c28_refuted := @bn13_beta43_c28_counterexample
  c29_guard := @bn13_beta43_base_lt_one_of_c29
  cor7_1 := @bn13_cor7_1
  thm1_4 := @bn13_thm1_4
  cor1_5 := @bn13_cor1_5
  cor1_6 := @bn13_cor1_6
  thm1_7 := @bn13_thm1_7
  cor1_8_poly := @bn13_cor1_8_poly
  cor1_8_fourier := @bn13_cor1_8_fourier
  m4_c2_witness := @bn13_small_witness_specs
  guards_decide := @bn13_guards_decide_witness

end MasterPackage

/-! ## Section 3: Cross-Paper Bridges (`BN13` ↔ `DETT09` ↔ `GMRTV12`) -/

section CrossPaperBridges

/-- **Unified Small-Bias Read-Once CNF / DNF Atlas (`BN13` ↔ `DETT09` ↔ `GMRTV12`):**
Pairs `BN13`'s `0`-black-box small-bias read-once CNF lower bounds (`bn13SmallBiasROCNFAtlas`) with:
1. `DETT09`'s LP sandwiching converse (`dett09_prop2_6_2_7_sandwich_iff`) and explicit `cyclotomicAGHPGen`
   PRG upper bounds (`dett09_thm3_1_readOnce_cyclotomic_bridge`, `dett09_thm4_2_general_cnf_cyclotomicPRG`),
   demonstrating matching `Θ(log^2 n)` small-bias seed threshold (`2^{-Θ(log^2 n)}` bias).
2. `DETT09`'s concrete `tribesDNF` (`dett09_thm5_1_readOnce_dnf_lb`), `GF(2^k)` polynomial-root
   (`dett09_thm5_4_and_cor5_7_readOnce_dnf_lb`, `dett09_thm5_4_gf4_d1_witness`), and `MOD_3`
   (`dett09_cor5_10_mod3_log_sq_tightness`) lower bounds alongside `BN13`'s extension to arbitrary
   regular read-once CNFs (`bn13_thm1_4`).
3. `GMRTV12`'s iterative-restriction PRG (`gmrtv12_rocnf_prg_theorem`, `gmrtv12_rodnf_prg_theorem`)
   which circumvents the small-bias `2^{-Ω(log^2 n)}` barrier to fool read-once CNFs with
   `o(log^2 n)` seed bits, together with the `Ω(log(1/ε))` single-clause seed lower bound
   (`single_clause_seed_lower_bound`). -/
theorem bn13_cross_paper_prg_and_lb_synthesis :
    -- (1) BN13 explicit `(m = 4, c = 2, d = 1)` non-hitting witness matches DETT09 `GF(4), d = 1` `1/9` bias:
    (bias bn13SmallWitnessDist = 1 / 9 ∧
      IsEpsBiased (dett09PolyBlockDist 2 1 (by decide)) ((1 : ℚ) / 9)) ∧
    -- (2) BN13 `p = n^{-Θ(1)}` `2^{-Ω(log^2 n)}` bias LB (Cor 1.5) & DETT09 `MOD_3` tightness:
    (∀ t : Nat, 100 ≤ t → ∃ μ : QDist (Fin ((t * 2 ^ (2 * t + 1)) * (2 * t)) → Bool),
      probEvent μ (canonPartition (t * 2 ^ (2 * t + 1)) (2 * t)).toROCNF.eval = 0 ∧
      (bias μ : ℝ) ^ 200 ≤
        (2 : ℝ) ^ 200 * ((1 / 2 : ℝ) ^ (14 * (2 * t) - 401)) ^ (t / 2)) ∧
    (∀ t : Nat, ∀ _ht : 2 ≤ t,
      ((1 : ℚ) / 4) ^ t ≤
        |probEvent (mod3NonzeroDist (t * t) (by nlinarith)) (mod3BlockDNF t t).eval -
          probEvent (unifDist (Fin (t * t) → Bool)) (mod3BlockDNF t t).eval|) ∧
    -- (3) DETT09 cyclotomic PRG upper bound for general CNFs & LP sandwiching converse:
    (∀ (n m E : Nat), 1 ≤ m → 1 ≤ E →
      let d := dett09GeneralDegree n m E
      let r := cyclotomicRank d
      ∀ F : Boppana97DNFInfluenceBoundCore.CNF n, F.length ≤ m →
        |probEvent (mapDist (cyclotomicAGHPGen r n) (unifDist (Fin (4 * 3 ^ r) → Bool))) F.eval -
            probEvent (unifDist (Fin n → Bool)) F.eval| ≤
          (1 : ℚ) / (E : ℚ)) ∧
    -- (4) GMRTV12 circumvents the small-bias `log^2` barrier for read-once CNFs/DNFs:
    (∀ (n E : Nat), 1 ≤ E → ∀ f : ROCNF n,
      |probEvent (gmrtvROCNFDist n E) f.eval -
        probEvent (unifDist (Fin n → Bool)) f.eval| ≤ (1 : ℚ) / (E : ℚ)) ∧
    -- (5) BN13 Fourier `L₁` & character-span dual consequences instantiate DETT09 sandwiching:
    (∀ {m c : Nat} (π : RegPartition m c) (f_low : (Fin (m * c) → Bool) → ℚ),
      0 < expect (unifDist (Fin (m * c) → Bool)) f_low →
      (∀ x, π.toROCNF.eval x = false → f_low x ≤ 0) →
      ∀ {μ : QDist (Fin (m * c) → Bool)} {δ : ℚ},
        probEvent μ π.toROCNF.eval = 0 → 0 < δ → bias μ ≤ δ →
        expect (unifDist (Fin (m * c) → Bool)) f_low / δ ≤ fourierL1NonEmpty f_low) := by
  refine ⟨⟨bn13_small_witness_specs.2.2.2.2.1, dett09_thm5_4_gf4_d1_witness.1⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨μ, h0, hpow⟩ := (bn13_cor1_5 ht).2.2.2.2
    exact ⟨μ, h0, hpow⟩
  · intro t ht
    exact (dett09_cor5_10_mod3_log_sq_tightness t ht).2.2.2
  · intro n m E hm1 hE d r F hlen
    exact (dett09_thm4_2_general_cnf_cyclotomicPRG n m E hm1 hE).2 F hlen
  · intro n E hE f
    exact gmrtv12_rocnf_prg_theorem n E hE f
  · intro m c π f_low hU hneg μ δ h0 hδ hbias
    exact (bn13_cor1_6 π f_low hU hneg h0 hδ hbias).1

/-- **Direct Sandwiching + Character-Span Corollary (`BN13` `Cor 1.6` & `Cor 1.8` ↔ `DETT09` `Prop 2.7`):**
If every `δ`-biased distribution fools a regular read-once CNF `π.toROCNF` (equivalently, `π.toROCNF`
admits `(f_l, f_u)` sandwiching approximators in `DETT09` `Prop 2.7`) for a distribution `μ` with
`probEvent μ π.toROCNF.eval = 0` and `bias μ ≤ δ`, then any lower sandwich `f_l` with positive
uniform expectation forces `L₁^{≠∅}(f_l) ≥ E_U[f_l] / δ`, and any `(d, π)`-wise independent
non-hitting `μ` forces `f_l` to carry nonzero Fourier weight on a character spanning `> d` clauses. -/
theorem bn13_dett09_sandwich_lower_bound_bridge {m c d : Nat} (π : RegPartition m c)
    (f_l : (Fin (m * c) → Bool) → ℚ)
    (hU : 0 < expect (unifDist (Fin (m * c) → Bool)) f_l)
    (hneg : ∀ x : Fin (m * c) → Bool, π.toROCNF.eval x = false → f_l x ≤ 0)
    {μ : QDist (Fin (m * c) → Bool)} {δ : ℚ}
    (hInd : IsDPiWiseIndep π μ d) (h0 : probEvent μ π.toROCNF.eval = 0)
    (hδ : 0 < δ) (hbias : bias μ ≤ δ) :
    expect (unifDist (Fin (m * c) → Bool)) f_l / δ ≤ fourierL1NonEmpty f_l ∧
    (∃ S : Finset (Fin (m * c)), fourierCoeff f_l S ≠ 0 ∧ d < clauseSpan π S) ∧
    (∀ f_u : (Fin (m * c) → Bool) → ℚ, ∀ ε' : ℚ,
      (∀ x, f_l x ≤ (if π.toROCNF.eval x then (1 : ℚ) else 0) ∧
        (if π.toROCNF.eval x then (1 : ℚ) else 0) ≤ f_u x) →
      expect (unifDist (Fin (m * c) → Bool))
          (fun x => (if π.toROCNF.eval x then (1 : ℚ) else 0) - f_l x) +
        δ * fourierL1NonEmpty f_l ≤ ε' →
      expect (unifDist (Fin (m * c) → Bool))
          (fun x => f_u x - (if π.toROCNF.eval x then (1 : ℚ) else 0)) +
        δ * fourierL1NonEmpty f_u ≤ ε' →
      ∀ D : QDist (Fin (m * c) → Bool),
        IsEpsBiased D δ → Fools D (fun x => if π.toROCNF.eval x then (1 : ℚ) else 0) ε') := by
  refine ⟨(bn13_cor1_6 π f_l hU hneg h0 hδ hbias).1,
    bn13_cor1_8_fourier π f_l hU hneg hInd h0,
    fun f_u ε' hsand hl hu => ?_⟩
  exact (dett09_prop2_6_2_7_sandwich_iff
    (fun x => if π.toROCNF.eval x then (1 : ℚ) else 0) hδ.le).mpr
    ⟨f_l, f_u, hsand, hl, hu⟩

/-- **`GMRTV12` Single-Clause Seed Lower Bound + `DETT09` `Thm 3.1` Read-Once Contrast:**
Collects `DETT09`'s read-once `cyclotomicAGHPGen` `O(log n + log^2 M)` seed upper bound
(`dett09_thm3_1_readOnce_cyclotomic_bridge`), `GMRTV12`'s `o(log^2 n)` iterative-restriction
seed upper bound (`gmrtv12_rocnf_prg_theorem`, `gmrtv12_rodnf_prg_theorem`), `DETT09`'s
`tribesDNF` lower bound (`dett09_thm5_1_readOnce_dnf_lb`), and `GMRTV12`'s `Ω(log(1/ε))`
single-clause seed lower bound (`single_clause_seed_lower_bound`). -/
theorem bn13_rocnf_prg_seed_landscape :
    (∀ (n M t : Nat),
      let d := Nat.clog 2 (n + 1) + (9 * t + 6) * Nat.clog 2 (M + 1) + t + 1
      let r := cyclotomicRank d
      4 * 3 ^ r ≤ max 4 (6 * d) ∧
      ∀ f : ROCNF n, f.clauses.length ≤ M →
        |probEvent (mapDist (cyclotomicAGHPGen r n) (unifDist (Fin (4 * 3 ^ r) → Bool))) f.eval -
            probEvent (unifDist (Fin n → Bool)) f.eval| ≤
          (3 : ℚ) / (2 : ℚ) ^ t) ∧
    (∀ (n E : Nat), 1 ≤ E → ∀ g : RODNF n,
      |probEvent (gmrtvROCNFDist n E) g.eval -
        probEvent (unifDist (Fin n → Bool)) g.eval| ≤ (1 : ℚ) / (E : ℚ)) ∧
    (∀ k : Nat, k % 2 = 1 →
      (1 : ℚ) / 2 ≤
        |probEvent (blockProdDist (2 ^ (2 * k)) (2 * k) (ip2ZeroDist k))
            (tribesDNF (2 ^ (2 * k)) (2 * k)).eval -
          probEvent (unifDist (Fin (2 ^ (2 * k) * (2 * k)) → Bool))
            (tribesDNF (2 ^ (2 * k)) (2 * k)).eval|) ∧
    (∀ {k s : Nat}, s < k → ∀ G : (Fin s → Bool) → (Fin k → Bool),
      ∃ f : ROCNF k,
        f.clauses.length = 1 ∧
        probEvent (mapDist G (unifDist (Fin s → Bool))) f.eval = 1 ∧
        probEvent (unifDist (Fin k → Bool)) f.eval = 1 - (1 : ℚ) / (2 : ℚ) ^ k ∧
        |probEvent (mapDist G (unifDist (Fin s → Bool))) f.eval -
          probEvent (unifDist (Fin k → Bool)) f.eval| = (1 : ℚ) / (2 : ℚ) ^ k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n M t
    exact dett09_thm3_1_readOnce_cyclotomic_bridge n M t
  · intro n E hE g
    exact gmrtv12_rodnf_prg_theorem n E hE g
  · intro k hk
    exact (dett09_thm5_1_readOnce_dnf_lb k hk).2.2.2.2.2.2.2.2
  · intro k s hs G
    convert single_clause_seed_lower_bound hs G

end CrossPaperBridges

end PNP.BN13SmallBiasROCNFAtlas
