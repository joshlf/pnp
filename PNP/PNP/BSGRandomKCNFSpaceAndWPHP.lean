/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Base
import PNP.BSGExpanderClauseSpaceLB
import PNP.RandomKCNFExpansionConcentrationCore
import PNP.ChvatalSzemerediRandomResLB
import PNP.WeakPigeonholeResArbitraryMCore
import PNP.WeakPigeonholeSubexpResAtlas

/-!
# BSG Random `k`-CNF (`k ≥ 3`) Linear Clause Space & Arbitrary-`m` `WPHP^m_n` Lower Bounds

Formalizes Theorems 4.1 and 5.1 and the weak pigeonhole matching-game lower bound of Eli Ben-Sasson
and Nicola Galesi (*Random Structures & Algorithms* **23**(1):92–109, 2003,
`doi:10.1002/rsa.10089`; *CCC* 2001, `doi:10.1109/ccc.2001.933871`):

1. **Clause–Variable Expansion Bridge & First-Moment Threshold (`Section 1`):**
   - `isBSGExpander_of_not_badVertexExp`: whenever `1 ≤ d` and `b < d * (k - 2)`, any
     `F : KCNF n k m` outside `badVertexExpKCNFs n k m r b d` satisfies
     `IsBSGExpander F.toCNF r (d + (d * (k - 2) - b)) d` (expansion `1 + p / d > 1`), yielding
     clause space `≥ ((d * (k - 2) - b) * (r / 2)) / d + 1` in `ABSRWResProof`, `ResConfigProof`,
     and `ResSpaceProof`.
   - `random_kcnf_sat_first_moment_lt_quarter`: proves unconditionally that for `1 ≤ k`,
     `(2 : ℝ) ^ k * Real.log 2 ≤ (Δ : ℝ)` (covering `Δ ≥ 2 ^ k` as well as `k = 3, Δ ≥ 6`), and
     `2 * unsatDecayBase k Δ ≤ n`, the first-moment satisfiability bound is at most `1 / 4` of
     `|KCNF n k (Δ * n)|`.
2. **Parametric `Δ^{1 / (k - 2)}` Concentration & Linear `Ω(n)` Random `k`-CNF & `3`-CNF Space
   (`Section 2`, `BSG` Theorems 4.1 & 5.1):**
   - `bsgBadExpKCNFs_card_parametric`: sharp finite first-moment union bound for **all**
     `b < d * (k - 2)` (supporting vertex expansion `1 + p / d` down to `1 + 1 / d` and radius
     scaling `Ω(n / Δ^{d / b})` with `d / b → 1 / (k - 2)`).
   - `bsg_random_kcnf_parametric_clause_space_lb` and `bsg_random_kcnf_superlinear_density_lb`:
     simultaneous unsatisfiability and `Ω(r)` clause-space lower bounds at superlinear density
     `Δ = m / n` (`k ≥ 4`, including `r = Ω(n / (Δ^{1 / (k - 2)} · log Δ))` and `(r, 2)`-expansion
     at `b = k - 3, d = 1`).
   - `bsg_goodLinearKCNF_linear_space_lb`, `bsg_random_kcnf_ge4_linear_space_lb`, and
     `bsg_random_3cnf_linear_space_lb`: over `bsgGoodLinearKCNFs n k Δ ⊆ goodRandomKCNFs n k Δ`,
     proves with probability `1 - O(1 / n)` (and explicit `≥ 1 / 2` probability threshold) that a
     random `k`-CNF (`k ≥ 4` at `Δ ≥ 2 ^ k`, and `3`-CNF at `Δ ≥ 6`) is unsatisfiable,
     vertex-expanding, and requires linear `Ω(n)` Resolution clause space, matching the
     universal `n + 1` upper bound up to a constant factor.
3. **Arbitrary-`m` `WPHP^m_n` Exact `n + 1` Clause Space vs. Buss–Pitassi Size (`Section 3`):**
   - `bsg_wphp_arbitrary_m_clause_space_lb`: via `WPHPPartialMatching m n`, proves `n + 1 ≤ clauseSpace`
     for **every** `m : Nat` (including `m = 2 ^ n`) across `wphpCNF m n` and `fwphpCNF m n` in
     `ABSRWResProof`, `ResConfigProof`, and `ResSpaceProof` (with matching `≤ n + 2` upper bound
     `bsg_wphp_arbitrary_m_clause_space_ub` whenever `n + 1 ≤ m`).
   - `bsg_wphp_space_vs_buss_pitassi_size_contrast`: contrasts `m`-invariant `Θ(n)` clause space on
     `WPHP^{2^n}_n` against Buss–Pitassi subexponential (`2 ^ (6 * bpRadius n)`) and
     polynomial-in-`m` (`≤ 25 * m ^ 2`) Resolution size upper bounds.

## References

- Eli Ben-Sasson and Nicola Galesi (2003), *Space complexity of random formulae in resolution*,
  Random Structures & Algorithms 23(1), 92–109 (`doi:10.1002/rsa.10089`).
- Samuel R. Buss and Toniann Pitassi (1998), *Resolution and the weak pigeonhole principle*,
  Computer Science Logic (CSL 1997), LNCS 1414, 149–156 (`doi:10.1007/bfb0028012`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BSGRandomKCNFSpaceAndWPHP

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BlackboardProofSpaceCore
open PNP.ResolutionBlackboardSpaceCore
open PNP.ABSRWUnifiedProofSpaceCore
open PNP.PCRShadowLocalityAndMatching
open PNP.ABSRWResolutionClauseSpaceLowerBounds
open PNP.ABSRWGenerator
open PNP.HrubesPudlakRandomCNFCPLB
open PNP.RandomKCNFExpansionConcentrationCore
open PNP.ChvatalSzemerediRandomResLB
open PNP.WeakPigeonholeComposition
open PNP.WeakPigeonholeResArbitraryM
open PNP.RegularResAndROBP
open PNP.BussPitassiSubexpResolutionUB
open PNP.WeakPigeonholeSubexpResAtlas
open PNP.BSGMatchingGameSpaceCore
open PNP.BSGExpanderClauseSpaceLB

/-! ## Section 1: `KCNF` Expansion Bridge & First-Moment Unsatisfiability Threshold -/

private def kcnfIdx {n k m : Nat} (F : KCNF n k m) (ci : Fin F.toCNF.length) : Fin m :=
  ⟨ci.val, lt_of_lt_of_eq ci.isLt F.toCNF_length⟩

private theorem kcnfIdx_inj {n k m : Nat} (F : KCNF n k m) : Function.Injective (kcnfIdx F) :=
  fun _ _ h => Fin.ext (congrArg (Fin.val : Fin m → Nat) h)

private theorem clauseVarNbr_kcnf_eq {n k m : Nat} (F : KCNF n k m) (ci : Fin F.toCNF.length) :
    clauseVarNbr F.toCNF ci = kcnfRowVars F (kcnfIdx F ci) := by
  classical
  ext v
  simp only [clauseVarNbr, mem_clauseVarFinset_iff, kcnfRowVars, Finset.mem_image,
    Finset.mem_univ, true_and]
  have hget : F.toCNF[ci] = (F (kcnfIdx F ci)).toClause := by
    have hci : ci.val < m := (kcnfIdx F ci).isLt
    let xs : List (Clause n) := (List.finRange m).map fun j => (F j).toClause
    have hlen : ci.val < xs.length := by simpa [xs] using hci
    change xs[ci.val]'hlen = (F (kcnfIdx F ci)).toClause
    simp [xs, kcnfIdx]
  rw [hget]
  constructor
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hl
    exact ⟨r, rfl⟩
  · rintro ⟨r, rfl⟩
    exact ⟨F (kcnfIdx F ci) r, List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩, rfl⟩

/-- **Vertex-Expansion Bridge for `KCNF`:**
whenever `1 ≤ d`, `b < d * (k - 2)`, and `F ∉ badVertexExpKCNFs n k m r b d`, the clause–variable
graph of `F.toCNF` satisfies `IsBSGExpander F.toCNF r (d + (d * (k - 2) - b)) d` (with expansion
ratio `1 + (d * (k - 2) - b) / d > 1`). -/
theorem isBSGExpander_of_not_badVertexExp {n k m r b d : Nat} {F : KCNF n k m}
    (hd1 : 1 ≤ d) (hb : b < d * (k - 2)) (hgood : F ∉ badVertexExpKCNFs n k m r b d) :
    IsBSGExpander F.toCNF r (d + (d * (k - 2) - b)) d := by
  classical
  have hk3 : 3 ≤ k := by
    by_contra hlt
    have hk2 : k - 2 = 0 := by omega
    rw [hk2, Nat.mul_zero] at hb
    omega
  refine ⟨hd1, fun S hS => ?_⟩
  by_cases hS0 : S.card = 0
  · rw [hS0, Nat.mul_zero]
    exact Nat.zero_le _
  · let I : Finset (Fin m) := S.image (kcnfIdx F)
    have hI_card : I.card = S.card := Finset.card_image_of_injective S (kcnfIdx_inj F)
    have hI_ne : 1 ≤ I.toList.length := by rw [Finset.length_toList, hI_card]; omega
    have hI_le : I.toList.length ≤ r := by rw [Finset.length_toList, hI_card]; exact hS
    have hve := badVertexExpKCNFs_complement_vertex_expansion hgood hd1 (Finset.nodup_toList I)
      hI_ne hI_le
    rw [Finset.length_toList, hI_card] at hve
    have hnbr_eq : (clauseSetNbr F.toCNF S).card = (neighbors (kcnfMatrix F) I.toList).length := by
      rw [neighbors_kcnfMatrix_length_eq F I.toList]
      congr 1
      ext v
      simp only [clauseSetNbr, Finset.mem_biUnion, clauseVarNbr_kcnf_eq, mem_kcnfSetVars_iff,
        kcnfRowVars, List.mem_toFinset, Finset.mem_toList, I, Finset.mem_image, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨ci, hciS, hv⟩
        exact ⟨kcnfIdx F ci, ⟨ci, hciS, rfl⟩, hv⟩
      · rintro ⟨i, ⟨ci, hciS, rfl⟩, hv⟩
        exact ⟨ci, hciS, hv⟩
    have hc_eq : d + (d * (k - 2) - b) = d * (k - 1) - b := by
      have hkm1 : d * (k - 1) = d * (k - 2) + d := by
        calc d * (k - 1) = d * ((k - 2) + 1) := by congr 1; omega
          _ = d * (k - 2) + d := by ring
      omega
    rw [hc_eq, hnbr_eq]
    omega

/-- **BSG Clause-Space Lower Bound for Good `KCNF`s:**
every `F ∉ badVertexExpKCNFs n k m r b d` (`1 ≤ d`, `b < d * (k - 2)`) admits a 1-to-1 matching
on every `≤ r`-clause subset and requires Resolution clause space
`((d * (k - 2) - b) * (r / 2)) / d + 1` in `ABSRWResProof`, `ResConfigProof`, and `ResSpaceProof`. -/
theorem bsg_kcnf_not_badVertexExp_clause_space_lb {n k m r b d : Nat} {F : KCNF n k m}
    (hd1 : 1 ≤ d) (hb : b < d * (k - 2)) (hgood : F ∉ badVertexExpKCNFs n k m r b d) :
    let p := d * (k - 2) - b
    IsBSGExpander F.toCNF r (d + p) d ∧
    (∀ S : Finset (Fin F.toCNF.length), S.card ≤ r → Nonempty (ClauseVarMatching F.toCNF S)) ∧
    (∀ π : ABSRWResProof F.toCNF, (p * (r / 2)) / d + 1 ≤ π.clauseSpace) ∧
    (∀ π : ResConfigProof F.toCNF, (p * (r / 2)) / d + 1 ≤ π.clauseSpace) ∧
    (∀ π : ResSpaceProof F.toCNF, (p * (r / 2)) / d + 1 ≤ resClauseSpace π) := by
  intro p
  have hexp : IsBSGExpander F.toCNF r (d + p) d :=
    isBSGExpander_of_not_badVertexExp hd1 hb hgood
  have hp1 : 1 ≤ p := by dsimp only [p]; omega
  have hlb := bsg_expander_clause_space_lb hp1 hd1 hexp
  exact ⟨hexp, fun _ hS => bsg_hall_matching_of_expander (by omega) hexp hS, hlb.1, hlb.2.1,
    hlb.2.2⟩

/-- Any integer density `Δ ≥ 2 ^ k` exceeds the `2 ^ k · ln 2` unsatisfiability threshold. -/
theorem unsat_threshold_of_ge_two_pow {k Δ : Nat} (hΔ : 2 ^ k ≤ Δ) :
    (2 : ℝ) ^ k * Real.log 2 ≤ (Δ : ℝ) := by
  have hlog2_lt : Real.log 2 < 1 := by
    have hexp_gt : (2 : ℝ) < Real.exp 1 := by
      have hsum : (2 : ℝ) < ∑ i ∈ Finset.range 3, (1 : ℝ) ^ i / i.factorial := by
        simp [Finset.sum_range_succ]
        norm_num
      exact lt_of_lt_of_le hsum (Real.sum_le_exp_of_nonneg (by norm_num) 3)
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp_gt
  have hpow_pos : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
  have h1 : (2 : ℝ) ^ k * Real.log 2 ≤ (2 : ℝ) ^ k * 1 :=
    mul_le_mul_of_nonneg_left hlog2_lt.le hpow_pos
  have h2 : (2 : ℝ) ^ k ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  linarith

/-- **Explicit First-Moment Unsatisfiability Bound (`random_kcnf_sat_first_moment_lt_quarter`):**
for every `1 ≤ k`, `(2 : ℝ) ^ k * Real.log 2 ≤ (Δ : ℝ)`, and `2 * unsatDecayBase k Δ ≤ n`,
the first-moment count satisfies `4 * (satKCNFs n k (Δ * n)).card ≤ Fintype.card (KCNF n k (Δ * n))`
and `4 * (2 ^ n * ((2 ^ k - 1) * n ^ k) ^ (Δ * n)) ≤ Fintype.card (KCNF n k (Δ * n))`. -/
theorem random_kcnf_sat_first_moment_lt_quarter {n k Δ : Nat} (hk : 1 ≤ k)
    (hΔ : (2 : ℝ) ^ k * Real.log 2 ≤ (Δ : ℝ)) (hn : 2 * unsatDecayBase k Δ ≤ n) :
    4 * (satKCNFs n k (Δ * n)).card ≤ Fintype.card (KCNF n k (Δ * n)) ∧
    4 * (2 ^ n * ((2 ^ k - 1) * n ^ k) ^ (Δ * n)) ≤ Fintype.card (KCNF n k (Δ * n)) := by
  have hU_pos : 0 < unsatDecayBase k Δ := by
    have h2k : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    have h1 : 1 ≤ (2 ^ k - 1) ^ Δ := Nat.one_le_pow Δ _ (by omega)
    dsimp only [unsatDecayBase]
    omega
  have hq2 : 2 ≤ n / unsatDecayBase k Δ := (Nat.le_div_iff_mul_le hU_pos).mpr (by omega)
  have h4 : 4 ≤ 2 ^ (n / unsatDecayBase k Δ) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (n / unsatDecayBase k Δ) := Nat.pow_le_pow_right (by omega) hq2
  have hdec := random_kcnf_unsat_exp_decay_above_threshold (n := n) (k := k) (Δ := Δ) hk hΔ
  have hsat_le := le_trans (Nat.mul_le_mul_right _ h4) hdec
  refine ⟨hsat_le, ?_⟩
  have hbase := unsat_base_lt_of_density_ge_pow_log2 hk hΔ
  set a : Nat := 2 * (2 ^ k - 1) ^ Δ
  set b : Nat := (2 ^ k) ^ Δ
  have ha_ge1 : 1 ≤ a := hU_pos
  have h2a_base : a ^ a + a * a ^ (a - 1) ≤ b ^ a := by
    have hbin : a ^ a + a * a ^ (a - 1) ≤ (a + 1) ^ a := by
      have hge := by
        suffices h : ∀ M : Nat, 1 ≤ M → a ^ M + M * a ^ (M - 1) ≤ (a + 1) ^ M from h a ha_ge1
        intro M hM
        induction M with
        | zero => omega
        | succ M ih =>
            cases M with
            | zero => simp [Nat.add_comm]
            | succ M' =>
                have ih' := ih (Nat.succ_pos M')
                have hexp : a ^ (M' + 2) + (M' + 2) * a ^ (M' + 1) ≤
                    (a ^ (M' + 1) + (M' + 1) * a ^ M') * (a + 1) := by
                  have hid : (a ^ (M' + 1) + (M' + 1) * a ^ M') * (a + 1) =
                      a ^ (M' + 2) + (M' + 2) * a ^ (M' + 1) + (M' + 1) * a ^ M' := by
                    rw [Nat.pow_succ _ (M' + 1), Nat.pow_succ _ M']; ring
                  omega
                exact le_trans hexp (by rw [Nat.pow_succ]; exact Nat.mul_le_mul_right _ ih')
      exact hge
    exact le_trans hbin (Nat.pow_le_pow_left hbase a)
  have h2a : 2 * a ^ a ≤ b ^ a := by
    have ha_pow : a * a ^ (a - 1) = a ^ a := by
      have hsp : a ^ a = a ^ (a - 1 + 1) := by rw [Nat.sub_add_cancel ha_ge1]
      rw [hsp, Nat.pow_succ, Nat.mul_comm]
    omega
  set q : Nat := n / a
  set r : Nat := n % a
  have hqr : a * q + r = n := Nat.div_add_mod n a
  have h2q : 2 ^ q * a ^ n ≤ b ^ n := by
    calc 2 ^ q * a ^ n = 2 ^ q * a ^ (a * q + r) := by rw [hqr]
      _ = (2 * a ^ a) ^ q * a ^ r := by rw [Nat.pow_add, Nat.pow_mul, Nat.mul_pow]; ring
      _ ≤ (b ^ a) ^ q * b ^ r := Nat.mul_le_mul (Nat.pow_le_pow_left h2a q)
          (Nat.pow_le_pow_left (by omega) r)
      _ = b ^ n := by rw [← Nat.pow_mul, ← Nat.pow_add, hqr]
  have hlhs_eq : 2 ^ n * ((2 ^ k - 1) * n ^ k) ^ (Δ * n) = a ^ n * (n ^ (k * Δ)) ^ n := by
    rw [Nat.mul_pow, Nat.pow_mul, Nat.pow_mul, Nat.pow_mul]
    have ha_pow : a ^ n = 2 ^ n * ((2 ^ k - 1) ^ Δ) ^ n := by dsimp only [a]; rw [Nat.mul_pow]
    rw [ha_pow]; ring
  have hrhs_eq : Fintype.card (KCNF n k (Δ * n)) = b ^ n * (n ^ (k * Δ)) ^ n := by
    calc Fintype.card (KCNF n k (Δ * n))
        = ((2 * n) ^ k) ^ (Δ * n) := card_kCNF n k (Δ * n)
      _ = (2 ^ k * n ^ k) ^ (Δ * n) := by rw [Nat.mul_pow]
      _ = ((2 ^ k * n ^ k) ^ Δ) ^ n := Nat.pow_mul _ Δ n
      _ = ((2 ^ k) ^ Δ * (n ^ k) ^ Δ) ^ n := by rw [Nat.mul_pow]
      _ = b ^ n * ((n ^ k) ^ Δ) ^ n := by dsimp only [b]; rw [Nat.mul_pow]
      _ = b ^ n * (n ^ (k * Δ)) ^ n := by rw [← Nat.pow_mul n k Δ]
  calc 4 * (2 ^ n * ((2 ^ k - 1) * n ^ k) ^ (Δ * n))
      ≤ 2 ^ q * (2 ^ n * ((2 ^ k - 1) * n ^ k) ^ (Δ * n)) := Nat.mul_le_mul_right _ h4
    _ = (2 ^ q * a ^ n) * (n ^ (k * Δ)) ^ n := by rw [hlhs_eq, Nat.mul_assoc]
    _ ≤ b ^ n * (n ^ (k * Δ)) ^ n := Nat.mul_le_mul_right _ h2q
    _ = Fintype.card (KCNF n k (Δ * n)) := hrhs_eq.symm

/-! ## Section 2: BSG `Δ^{1 / (k - 2)}` Parametric Concentration & Linear `Ω(n)` Random `k`-CNF Space -/

private theorem nat_sum_union_le_bsg {α : Type} [DecidableEq α] (s t : Finset α) (f : α → Nat) :
    (∑ x ∈ s ∪ t, f x) ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  omega

private theorem nat_sum_biUnion_le_bsg {α β : Type} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (g : α → Finset β) (f : β → Nat) :
    (∑ x ∈ S.biUnion g, f x) ≤ ∑ a ∈ S, ∑ x ∈ g a, f x := by
  induction S using Finset.induction with
  | empty => simp
  | @insert a S ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      exact le_trans (nat_sum_union_le_bsg (g a) (S.biUnion g) f) (Nat.add_le_add_left ih _)

private theorem geom_sum_two_pow_le_bsg {B : Nat} (f : Nat → Nat) (C : Nat)
    (hf : ∀ t : Nat, t < B → f t * 2 ^ t ≤ C) :
    (∑ t ∈ Finset.range B, f t) ≤ 2 * C := by
  have hmul : (∑ t ∈ Finset.range B, f t) * 2 ^ B ≤ 2 * C * 2 ^ B := by
    calc (∑ t ∈ Finset.range B, f t) * 2 ^ B
        = ∑ t ∈ Finset.range B, f t * 2 ^ B := by rw [Finset.sum_mul]
      _ ≤ ∑ t ∈ Finset.range B, C * 2 ^ (B - t) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have htB : t < B := Finset.mem_range.mp ht
          have hsub : B = t + (B - t) := (Nat.add_sub_of_le htB.le).symm
          calc f t * 2 ^ B = f t * 2 ^ (t + (B - t)) := by rw [← hsub]
            _ = (f t * 2 ^ t) * 2 ^ (B - t) := by rw [Nat.pow_add]; ring
            _ ≤ C * 2 ^ (B - t) := Nat.mul_le_mul_right _ (hf t htB)
      _ = C * ∑ t ∈ Finset.range B, 2 ^ (B - t) := by rw [← Finset.mul_sum]
      _ ≤ C * (2 * 2 ^ B) := by
          refine Nat.mul_le_mul_left C ?_
          clear * -
          induction B with
          | zero => simp
          | succ B ih =>
              rw [Finset.sum_range_succ']
              have hshift : ∀ t ∈ Finset.range B, 2 ^ (B + 1 - (t + 1)) = 2 ^ (B - t) := by
                intro t _; congr 1; omega
              rw [Finset.sum_congr rfl hshift, Nat.sub_zero, Nat.pow_succ]
              omega
      _ = 2 * C * 2 ^ B := by ring
  exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by omega : 0 < 2))

private theorem threshold_slack_mul_le_bsg {k b d s : Nat} (hk : 3 ≤ k) (_hd : 1 ≤ d)
    (hb : b < d * (k - 2)) :
    b * s ≤ d * ((k - 1) * s - kcnfThreshold b d k s) := by
  have hk21 : k - 2 ≤ k - 1 := by omega
  have hdk : d * (k - 2) ≤ d * (k - 1) := Nat.mul_le_mul_left d hk21
  have hbd : b ≤ d * (k - 1) := by omega
  dsimp only [kcnfThreshold]
  have h1 : d * (((d * (k - 1) - b) * s) / d) ≤ (d * (k - 1) - b) * s := Nat.mul_div_le _ d
  have hmul_sub : d * ((k - 1) * s - ((d * (k - 1) - b) * s) / d) =
      d * (k - 1) * s - d * (((d * (k - 1) - b) * s) / d) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_assoc]
  have hsub2 : d * (k - 1) * s - (d * (k - 1) - b) * s = b * s := by
    rw [← Nat.sub_mul, Nat.sub_sub_self hbd]
  omega

private theorem threshold_le_k_mul_bsg (k b d s : Nat) :
    kcnfThreshold b d k s ≤ (k - 1) * s := by
  dsimp only [kcnfThreshold]
  by_cases hd : d = 0
  · subst hd; simp
  · have hd1 : 0 < d := Nat.pos_of_ne_zero hd
    exact (Nat.div_le_iff_le_mul_add_pred hd1).mpr (by
      calc (d * (k - 1) - b) * s ≤ (d * (k - 1)) * s := Nat.mul_le_mul_right s (Nat.sub_le _ _)
        _ = d * ((k - 1) * s) := Nat.mul_assoc d (k - 1) s
        _ ≤ d * ((k - 1) * s) + (d - 1) := Nat.le_add_right _ _)

private theorem pad_subset_card_bsg {α : Type} [DecidableEq α] (U A : Finset α)
    (hA : A ⊆ U) (t : Nat) (ht1 : A.card ≤ t) (ht2 : t ≤ U.card) :
    ∃ W : Finset α, A ⊆ W ∧ W ⊆ U ∧ W.card = t := by
  classical
  have hdiff : t - A.card ≤ (U \ A).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hA]; omega
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hdiff
  refine ⟨A ∪ B, Finset.subset_union_left, Finset.union_subset hA
    (Finset.Subset.trans hBsub Finset.sdiff_subset), ?_⟩
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x hxA hxB; exact (Finset.mem_sdiff.mp (hBsub hxB)).2 hxA
  rw [Finset.card_union_of_disjoint hdisj, hBcard]
  omega

private noncomputable def bsgBadSliceKCNFs (n k m b d s : Nat) : Finset (KCNF n k m) := by
  classical
  exact (Finset.univ : Finset (KCNF n k m)).filter (fun F =>
    ∃ I : Finset (Fin m), I.card = s ∧ (kcnfSetVars F I).card ≤ kcnfThreshold b d k s)

private theorem bsgBadSliceKCNFs_card_bound {n k m Δ b d s : Nat}
    (hk : 3 ≤ k) (hn : 1 ≤ n) (hm : m ≤ Δ * n)
    (hs1 : 1 ≤ s) (hkr : k * s ≤ n) :
    (bsgBadSliceKCNFs n k m b d s).card * n ^ ((k - 1) * s - kcnfThreshold b d k s) ≤
      (expConcBase k * Δ) ^ s * s ^ ((k - 1) * s - kcnfThreshold b d k s) *
        Fintype.card (KCNF n k m) := by
  classical
  let w : Nat := kcnfThreshold b d k s
  let e : Nat := (k - 1) * s - w
  have hw_le_km1 : w ≤ (k - 1) * s := threshold_le_k_mul_bsg k b d s
  have hw_le_n : w ≤ n := by
    have : (k - 1) * s ≤ k * s := Nat.mul_le_mul_right s (by omega)
    omega
  have hsub : bsgBadSliceKCNFs n k m b d s ⊆
      ((Finset.univ : Finset (Fin m)).powersetCard s).biUnion (fun I =>
        ((Finset.univ : Finset (Fin n)).powersetCard w).biUnion (fun W =>
          (Finset.univ : Finset (KCNF n k m)).filter (fun F => kcnfSetVars F I ⊆ W))) := by
    intro F hF
    simp only [bsgBadSliceKCNFs, Finset.mem_filter, Finset.mem_univ, true_and] at hF
    rcases hF with ⟨I, hIcard, hVars⟩
    obtain ⟨W, hsubW, _, hWcard⟩ := pad_subset_card_bsg (Finset.univ : Finset (Fin n))
      (kcnfSetVars F I) (Finset.subset_univ _) w hVars (by simpa using hw_le_n)
    refine Finset.mem_biUnion.mpr ⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hIcard⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨W, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hWcard⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsubW⟩
  have hcard_union : (bsgBadSliceKCNFs n k m b d s).card * n ^ (k * s) ≤
      Nat.choose m s * Nat.choose n w * w ^ (k * s) * Fintype.card (KCNF n k m) := by
    have h1 := Finset.card_le_card hsub
    have h2 : (((Finset.univ : Finset (Fin m)).powersetCard s).biUnion (fun I =>
        ((Finset.univ : Finset (Fin n)).powersetCard w).biUnion (fun W =>
          (Finset.univ : Finset (KCNF n k m)).filter (fun F => kcnfSetVars F I ⊆ W)))).card *
          n ^ (k * s) ≤
        ∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
          ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard w,
            ((Finset.univ : Finset (KCNF n k m)).filter (fun F => kcnfSetVars F I ⊆ W)).card *
              n ^ (k * s) := by
      have hb1' : (((Finset.univ : Finset (Fin m)).powersetCard s).biUnion (fun I =>
          ((Finset.univ : Finset (Fin n)).powersetCard w).biUnion (fun W =>
            (Finset.univ : Finset (KCNF n k m)).filter (fun F => kcnfSetVars F I ⊆ W)))).card ≤
          ∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
            (((Finset.univ : Finset (Fin n)).powersetCard w).biUnion (fun W =>
              (Finset.univ : Finset (KCNF n k m)).filter (fun F => kcnfSetVars F I ⊆ W))).card :=
        Finset.card_biUnion_le
      have hb2' : ∀ I ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
          (((Finset.univ : Finset (Fin n)).powersetCard w).biUnion (fun W =>
            (Finset.univ : Finset (KCNF n k m)).filter (fun F => kcnfSetVars F I ⊆ W))).card ≤
          ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard w,
            ((Finset.univ : Finset (KCNF n k m)).filter (fun F => kcnfSetVars F I ⊆ W)).card :=
        fun I _ => Finset.card_biUnion_le
      have htot := le_trans hb1' (Finset.sum_le_sum hb2')
      have hmul := Nat.mul_le_mul_right (n ^ (k * s)) htot
      simpa only [Finset.sum_mul] using hmul
    refine le_trans (Nat.mul_le_mul_right (n ^ (k * s)) h1) (le_trans h2 ?_)
    refine le_of_eq ?_
    have hterm : ∀ I ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
        ∀ W ∈ (Finset.univ : Finset (Fin n)).powersetCard w,
          ((Finset.univ : Finset (KCNF n k m)).filter (fun F => kcnfSetVars F I ⊆ W)).card *
            n ^ (k * s) = w ^ (k * s) * Fintype.card (KCNF n k m) := by
      intro I hI W hW
      have hIc : I.card = s := (Finset.mem_powersetCard.mp hI).2
      have hWc : W.card = w := (Finset.mem_powersetCard.mp hW).2
      rw [← hIc, ← hWc]
      exact card_kcnf_setVars_subset_mul_pow I W
    calc ∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
          ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard w,
            ((Finset.univ : Finset (KCNF n k m)).filter (fun F => kcnfSetVars F I ⊆ W)).card *
              n ^ (k * s)
        = ∑ _I ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
            ∑ _W ∈ (Finset.univ : Finset (Fin n)).powersetCard w,
              w ^ (k * s) * Fintype.card (KCNF n k m) := by
          refine Finset.sum_congr rfl fun I hI => Finset.sum_congr rfl fun W hW => hterm I hI W hW
      _ = Nat.choose m s * Nat.choose n w * w ^ (k * s) * Fintype.card (KCNF n k m) := by
          simp [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]
          ring
  have hks_split : k * s = w + (s + e) := by
    dsimp only [e]
    have hmul : k * s = (k - 1) * s + s := by
      calc k * s = (k - 1 + 1) * s := by congr 1; omega
        _ = (k - 1) * s + s := by ring
    omega
  have hmul_ss :
      (bsgBadSliceKCNFs n k m b d s).card * (s ^ s * n ^ w) * n ^ (s + e) ≤
        ((3 * m) ^ s * (3 * n) ^ w * w ^ (s + e)) * Fintype.card (KCNF n k m) := by
    have hchoose1 := choose_mul_self_pow_le m s
    have hchoose2 := choose_mul_self_pow_le n w
    have hL : (bsgBadSliceKCNFs n k m b d s).card * (s ^ s * n ^ w) * n ^ (s + e) =
        ((bsgBadSliceKCNFs n k m b d s).card * n ^ (k * s)) * s ^ s := by
      rw [hks_split, Nat.pow_add]; ring
    have hR : (Nat.choose m s * Nat.choose n w * w ^ (k * s) * Fintype.card (KCNF n k m)) * s ^ s ≤
        ((3 * m) ^ s * (3 * n) ^ w * w ^ (s + e)) * Fintype.card (KCNF n k m) := by
      calc (Nat.choose m s * Nat.choose n w * w ^ (k * s) * Fintype.card (KCNF n k m)) * s ^ s
          = (Nat.choose m s * s ^ s) * (Nat.choose n w * w ^ w) * w ^ (s + e) *
              Fintype.card (KCNF n k m) := by
            rw [hks_split, Nat.pow_add]; ring
        _ ≤ (3 * m) ^ s * (3 * n) ^ w * w ^ (s + e) * Fintype.card (KCNF n k m) := by
            refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hchoose1 hchoose2))
    exact le_trans (by rw [hL]; exact Nat.mul_le_mul_right (s ^ s) hcard_union) hR
  have hw_pow : w ^ (s + e) ≤ ((k - 1) * s) ^ (s + e) := Nat.pow_le_pow_left hw_le_km1 (s + e)
  have hm_pow : (3 * m) ^ s ≤ (3 * Δ) ^ s * n ^ s := by
    calc (3 * m) ^ s ≤ (3 * (Δ * n)) ^ s := Nat.pow_le_pow_left (Nat.mul_le_mul_left 3 hm) s
      _ = (3 * Δ) ^ s * n ^ s := by rw [← Nat.mul_assoc, Nat.mul_pow]
  have hrhs2 : ((3 * m) ^ s * (3 * n) ^ w * w ^ (s + e)) * Fintype.card (KCNF n k m) ≤
      (expConcBase k * Δ) ^ s * s ^ e * Fintype.card (KCNF n k m) * (s ^ s * n ^ w) * n ^ s := by
    have hse_le_ks : s + e ≤ k * s := by
      have hkm1 : k * s = (k - 1) * s + s := by
        calc k * s = (k - 1 + 1) * s := by congr 1; omega
          _ = (k - 1) * s + s := by ring
      dsimp only [e]; omega
    have hk_pow : (k - 1) ^ (s + e) ≤ (k - 1) ^ (k * s) :=
      Nat.pow_le_pow_right (by omega) hse_le_ks
    have h3w_pow : 3 ^ w ≤ 3 ^ (k * s) := by
      refine Nat.pow_le_pow_right (by omega) ?_
      have : (k - 1) * s ≤ k * s := Nat.mul_le_mul_right s (by omega)
      omega
    calc ((3 * m) ^ s * (3 * n) ^ w * w ^ (s + e)) * Fintype.card (KCNF n k m)
        ≤ ((3 * Δ) ^ s * n ^ s * (3 ^ w * n ^ w) * ((k - 1) * s) ^ (s + e)) *
            Fintype.card (KCNF n k m) := by
          refine Nat.mul_le_mul_right _ ?_
          rw [Nat.mul_pow 3 n w]
          exact Nat.mul_le_mul (Nat.mul_le_mul hm_pow (le_refl _)) hw_pow
      _ = ((3 * Δ) ^ s * 3 ^ w * (k - 1) ^ (s + e) * s ^ e * Fintype.card (KCNF n k m)) *
            (s ^ s * n ^ w) * n ^ s := by
          rw [Nat.mul_pow (k - 1) s (s + e), Nat.pow_add s s e]; ring
      _ ≤ ((3 * Δ) ^ s * 3 ^ (k * s) * (k - 1) ^ (k * s) * s ^ e * Fintype.card (KCNF n k m)) *
            (s ^ s * n ^ w) * n ^ s := by
          refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_right _ ?_)))
          exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h3w_pow) hk_pow
      _ = (expConcBase k * Δ) ^ s * s ^ e * Fintype.card (KCNF n k m) * (s ^ s * n ^ w) * n ^ s := by
          dsimp only [expConcBase]
          have h1 : (3 * 3 ^ k * (k - 1) ^ k * Δ) ^ s =
              (3 * Δ) ^ s * 3 ^ (k * s) * (k - 1) ^ (k * s) := by
            rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_pow]
            ring
          rw [h1]
  have hpos_sn : 0 < s ^ s * n ^ w :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hpos_ns : 0 < n ^ s := Nat.pow_pos (by omega)
  have hcombined : ((bsgBadSliceKCNFs n k m b d s).card * n ^ e) * (s ^ s * n ^ w) * n ^ s ≤
      ((expConcBase k * Δ) ^ s * s ^ e * Fintype.card (KCNF n k m)) * (s ^ s * n ^ w) * n ^ s := by
    have hL : ((bsgBadSliceKCNFs n k m b d s).card * n ^ e) * (s ^ s * n ^ w) * n ^ s =
        (bsgBadSliceKCNFs n k m b d s).card * (s ^ s * n ^ w) * n ^ (s + e) := by
      rw [Nat.pow_add]; ring
    rw [hL]
    exact le_trans hmul_ss hrhs2
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right hcombined hpos_ns) hpos_sn

private theorem card_badVertexExpKCNFs_le_sum_bsg {n k m r b d : Nat} :
    (badVertexExpKCNFs n k m r b d).card ≤
      ∑ s ∈ Finset.Icc 1 r, (bsgBadSliceKCNFs n k m b d s).card := by
  classical
  have hsub : badVertexExpKCNFs n k m r b d ⊆
      (Finset.Icc 1 r).biUnion (bsgBadSliceKCNFs n k m b d) := by
    intro F hF
    simp only [badVertexExpKCNFs, Finset.mem_filter, Finset.mem_univ, true_and] at hF
    rcases hF with ⟨I, hI1, hIr, hVars⟩
    refine Finset.mem_biUnion.mpr ⟨I.card, Finset.mem_Icc.mpr ⟨hI1, hIr⟩, ?_⟩
    simp only [bsgBadSliceKCNFs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨I, rfl, hVars⟩
  exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le

/-- **BSG Parametric First-Moment Expansion Concentration (`bsgBadExpKCNFs_card_parametric`):**
for all `3 ≤ k`, `1 ≤ n`, `1 ≤ Δ`, `m ≤ Δ * n`, `1 ≤ b`, `1 ≤ d`, **`b < d * (k - 2)`**
(vertex expansion `1 + (d * (k - 2) - b) / d > 1`), `2 ≤ T`, `k * r ≤ n`, and
`T ^ b * (expConcBase k * Δ) ^ d * r ^ b ≤ n ^ b`, the fraction of `KCNF n k m` failing
`(r, kcnfThreshold b d k)`-vertex expansion is at most `(3 * d) / T`. -/
theorem bsgBadExpKCNFs_card_parametric {n k m r b d T Δ : Nat}
    (hk : 3 ≤ k) (hn : 1 ≤ n) (hΔ : 1 ≤ Δ) (hm : m ≤ Δ * n)
    (hb1 : 1 ≤ b) (hd1 : 1 ≤ d) (hb : b < d * (k - 2))
    (hT : 2 ≤ T) (hkr : k * r ≤ n)
    (hr_cond : T ^ b * (expConcBase k * Δ) ^ d * r ^ b ≤ n ^ b) :
    (badVertexExpKCNFs n k m r b d).card * T ≤ 3 * d * Fintype.card (KCNF n k m) := by
  let N0 : Nat := Fintype.card (KCNF n k m)
  have hslice_T : ∀ s ∈ Finset.Icc 1 r,
      (bsgBadSliceKCNFs n k m b d s).card * T ^ ((k - 1) * s - kcnfThreshold b d k s) ≤ N0 := by
    intro s hs
    obtain ⟨hs1, hsr⟩ := Finset.mem_Icc.mp hs
    let e : Nat := (k - 1) * s - kcnfThreshold b d k s
    have hraw := bsgBadSliceKCNFs_card_bound (n := n) (k := k) (m := m) (Δ := Δ) (b := b) (d := d)
      (s := s) hk hn hm hs1 (le_trans (Nat.mul_le_mul_left k hsr) hkr)
    change (bsgBadSliceKCNFs n k m b d s).card * n ^ e ≤
      (expConcBase k * Δ) ^ s * s ^ e * N0 at hraw
    have hbs_le : b * s ≤ d * e := threshold_slack_mul_le_bsg hk hd1 hb
    have hK_ge1 : 1 ≤ expConcBase k * Δ := by
      have h1 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
      have h2 : 1 ≤ (k - 1) ^ k := Nat.one_le_pow k (k - 1) (by omega)
      dsimp only [expConcBase]
      exact Nat.mul_pos (by nlinarith) hΔ
    have hpow_b : ((bsgBadSliceKCNFs n k m b d s).card * T ^ e) ^ b * n ^ (b * e) ≤
        N0 ^ b * n ^ (b * e) := by
      calc ((bsgBadSliceKCNFs n k m b d s).card * T ^ e) ^ b * n ^ (b * e)
          = T ^ (b * e) * ((bsgBadSliceKCNFs n k m b d s).card * n ^ e) ^ b := by
            rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]; ring
        _ ≤ T ^ (b * e) * ((expConcBase k * Δ) ^ s * s ^ e * N0) ^ b :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hraw b)
        _ = (T ^ b) ^ e * (expConcBase k * Δ) ^ (b * s) * (s ^ b) ^ e * N0 ^ b := by
            rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul,
              ← Nat.pow_mul]; ring
        _ ≤ (T ^ b) ^ e * (expConcBase k * Δ) ^ (d * e) * (r ^ b) ^ e * N0 ^ b := by
            refine Nat.mul_le_mul_right _ (Nat.mul_le_mul ?_
              (Nat.pow_le_pow_left (Nat.pow_le_pow_left hsr b) e))
            exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hK_ge1 hbs_le)
        _ = (T ^ b * (expConcBase k * Δ) ^ d * r ^ b) ^ e * N0 ^ b := by
            have h1 : (expConcBase k * Δ) ^ (d * e) = ((expConcBase k * Δ) ^ d) ^ e :=
              Nat.pow_mul (expConcBase k * Δ) d e
            rw [h1, ← Nat.mul_pow, ← Nat.mul_pow]
        _ ≤ (n ^ b) ^ e * N0 ^ b := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr_cond e)
        _ = N0 ^ b * n ^ (b * e) := by rw [← Nat.pow_mul]; ring
    have hpow_b' : ((bsgBadSliceKCNFs n k m b d s).card * T ^ e) ^ b ≤ N0 ^ b :=
      Nat.le_of_mul_le_mul_right hpow_b (Nat.pow_pos (by omega))
    by_contra hlt
    have hgt : N0 < (bsgBadSliceKCNFs n k m b d s).card * T ^ e := Nat.lt_of_not_ge hlt
    exact absurd (Nat.pow_lt_pow_left hgt (by omega)) (Nat.not_lt_of_ge hpow_b')
  have h1_lt_d : (∑ s ∈ Finset.Icc 1 (min r (d - 1)), (bsgBadSliceKCNFs n k m b d s).card) * T ≤
      d * N0 := by
    rw [Finset.sum_mul]
    calc ∑ s ∈ Finset.Icc 1 (min r (d - 1)), (bsgBadSliceKCNFs n k m b d s).card * T
        ≤ ∑ _s ∈ Finset.Icc 1 (min r (d - 1)), N0 := by
          refine Finset.sum_le_sum fun s hs => ?_
          obtain ⟨hs1, hsm⟩ := Finset.mem_Icc.mp hs
          have hse := hslice_T s (Finset.mem_Icc.mpr ⟨hs1, le_trans hsm (min_le_left _ _)⟩)
          have he1 : 1 ≤ (k - 1) * s - kcnfThreshold b d k s := by
            have hbs := threshold_slack_mul_le_bsg hk hd1 hb (s := s)
            have : 1 ≤ b * s := Nat.mul_pos hb1 hs1
            by_contra h0
            have h0' : (k - 1) * s - kcnfThreshold b d k s = 0 := by omega
            rw [h0', Nat.mul_zero] at hbs
            omega
          calc (bsgBadSliceKCNFs n k m b d s).card * T
              ≤ (bsgBadSliceKCNFs n k m b d s).card * T ^ ((k - 1) * s - kcnfThreshold b d k s) :=
                Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) T)
            _ ≤ N0 := hse
      _ = (Finset.Icc 1 (min r (d - 1))).card * N0 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ d * N0 := by refine Nat.mul_le_mul_right N0 ?_; rw [Nat.card_Icc]; omega
  let B : Nat := r / d
  let bucket : Nat → Nat := fun u =>
    ∑ s ∈ (Finset.Icc d r).filter (fun s => s / d = u + 1), (bsgBadSliceKCNFs n k m b d s).card
  have hge_d : (∑ s ∈ Finset.Icc d r, (bsgBadSliceKCNFs n k m b d s).card) * T ≤ 2 * d * N0 := by
    have hsplit_sum : (∑ s ∈ Finset.Icc d r, (bsgBadSliceKCNFs n k m b d s).card) ≤
        ∑ u ∈ Finset.range B, bucket u := by
      have hmap : Finset.Icc d r ⊆
          (Finset.range B).biUnion (fun u => (Finset.Icc d r).filter (fun s => s / d = u + 1)) := by
        intro s hs
        obtain ⟨hsd, hsr⟩ := Finset.mem_Icc.mp hs
        have hsd1 : 1 ≤ s / d := Nat.div_pos hsd hd1
        have hdiv : s / d ≤ r / d := Nat.div_le_div_right hsr
        refine Finset.mem_biUnion.mpr ⟨s / d - 1, Finset.mem_range.mpr (by dsimp only [B]; omega),
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hsd, hsr⟩, by omega⟩⟩
      exact le_trans (Finset.sum_le_sum_of_subset hmap) (nat_sum_biUnion_le_bsg _ _ _)
    have hbucket_bound : ∀ u : Nat, u < B → (bucket u * T) * 2 ^ u ≤ d * N0 := by
      intro u _
      have hterm_le : ∀ s ∈ (Finset.Icc d r).filter (fun s => s / d = u + 1),
          (bsgBadSliceKCNFs n k m b d s).card * T * 2 ^ u ≤ N0 := by
        intro s hs
        have hmem := Finset.mem_filter.mp hs
        have hsI := Finset.mem_Icc.mp hmem.1
        have hsd : s / d = u + 1 := hmem.2
        have hse := hslice_T s (Finset.mem_Icc.mpr ⟨le_trans hd1 hsI.1, hsI.2⟩)
        have he_ge_t : u + 1 ≤ (k - 1) * s - kcnfThreshold b d k s := by
          have hbs := threshold_slack_mul_le_bsg hk hd1 hb (s := s)
          have hdt : d * (u + 1) ≤ s := by rw [← hsd]; exact Nat.mul_div_le s d
          have hdt_b : d * (u + 1) ≤ d * ((k - 1) * s - kcnfThreshold b d k s) :=
            le_trans hdt (le_trans (Nat.le_mul_of_pos_left s hb1) hbs)
          exact Nat.le_of_mul_le_mul_left hdt_b hd1
        have hT_pow : T * 2 ^ u ≤ T ^ ((k - 1) * s - kcnfThreshold b d k s) := by
          calc T * 2 ^ u ≤ T * T ^ u := Nat.mul_le_mul_left T (Nat.pow_le_pow_left hT u)
            _ = T ^ (u + 1) := by rw [Nat.pow_succ]; ring
            _ ≤ T ^ ((k - 1) * s - kcnfThreshold b d k s) := Nat.pow_le_pow_right (by omega) he_ge_t
        calc (bsgBadSliceKCNFs n k m b d s).card * T * 2 ^ u
            = (bsgBadSliceKCNFs n k m b d s).card * (T * 2 ^ u) := Nat.mul_assoc _ _ _
          _ ≤ (bsgBadSliceKCNFs n k m b d s).card * T ^ ((k - 1) * s - kcnfThreshold b d k s) :=
              Nat.mul_le_mul_left _ hT_pow
          _ ≤ N0 := hse
      have hcount : ((Finset.Icc d r).filter (fun s => s / d = u + 1)).card ≤ d := by
        have hsub : (Finset.Icc d r).filter (fun s => s / d = u + 1) ⊆
            Finset.Ico (d * (u + 1)) (d * (u + 2)) := by
          intro s hs
          have hsdiv := (Finset.mem_filter.mp hs).2
          rw [Finset.mem_Ico]
          refine ⟨by rw [← hsdiv]; exact Nat.mul_div_le s d, ?_⟩
          calc s < s / d * d + d := Nat.lt_div_mul_add hd1
            _ = d * (u + 1) + d := by rw [hsdiv, Nat.mul_comm]
            _ = d * (u + 2) := by ring
        have hico : (Finset.Ico (d * (u + 1)) (d * (u + 2))).card = d := by
          rw [Nat.card_Ico]
          have hadd : d * (u + 2) = d * (u + 1) + d := by ring
          rw [hadd, Nat.add_sub_cancel_left]
        exact le_trans (Finset.card_le_card hsub) hico.le
      calc bucket u * T * 2 ^ u
          = ∑ s ∈ (Finset.Icc d r).filter (fun s => s / d = u + 1),
              (bsgBadSliceKCNFs n k m b d s).card * T * 2 ^ u := by
            dsimp only [bucket]; rw [Finset.sum_mul, Finset.sum_mul]
        _ ≤ ∑ _s ∈ (Finset.Icc d r).filter (fun s => s / d = u + 1), N0 := Finset.sum_le_sum hterm_le
        _ = ((Finset.Icc d r).filter (fun s => s / d = u + 1)).card * N0 := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ d * N0 := Nat.mul_le_mul_right N0 hcount
    have hgeom := geom_sum_two_pow_le_bsg (fun u => bucket u * T) (d * N0) hbucket_bound
    calc (∑ s ∈ Finset.Icc d r, (bsgBadSliceKCNFs n k m b d s).card) * T
        ≤ (∑ u ∈ Finset.range B, bucket u) * T := Nat.mul_le_mul_right T hsplit_sum
      _ = ∑ u ∈ Finset.range B, bucket u * T := Finset.sum_mul _ _ _
      _ ≤ 2 * (d * N0) := hgeom
      _ = 2 * d * N0 := by ring
  have hcover : Finset.Icc 1 r ⊆ Finset.Icc 1 (min r (d - 1)) ∪ Finset.Icc d r := by
    intro s hs
    obtain ⟨hs1, hsr⟩ := Finset.mem_Icc.mp hs
    by_cases hlt : s ≤ d - 1
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hs1, le_min hsr hlt⟩)
    · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, hsr⟩)
  have hsum_split : (∑ s ∈ Finset.Icc 1 r, (bsgBadSliceKCNFs n k m b d s).card) ≤
      (∑ s ∈ Finset.Icc 1 (min r (d - 1)), (bsgBadSliceKCNFs n k m b d s).card) +
        (∑ s ∈ Finset.Icc d r, (bsgBadSliceKCNFs n k m b d s).card) :=
    le_trans (Finset.sum_le_sum_of_subset hcover) (nat_sum_union_le_bsg _ _ _)
  calc (badVertexExpKCNFs n k m r b d).card * T
      ≤ (∑ s ∈ Finset.Icc 1 r, (bsgBadSliceKCNFs n k m b d s).card) * T :=
        Nat.mul_le_mul_right T card_badVertexExpKCNFs_le_sum_bsg
    _ ≤ ((∑ s ∈ Finset.Icc 1 (min r (d - 1)), (bsgBadSliceKCNFs n k m b d s).card) +
          (∑ s ∈ Finset.Icc d r, (bsgBadSliceKCNFs n k m b d s).card)) * T :=
        Nat.mul_le_mul_right T hsum_split
    _ = (∑ s ∈ Finset.Icc 1 (min r (d - 1)), (bsgBadSliceKCNFs n k m b d s).card) * T +
          (∑ s ∈ Finset.Icc d r, (bsgBadSliceKCNFs n k m b d s).card) * T := Nat.add_mul _ _ _
    _ ≤ d * N0 + 2 * d * N0 := Nat.add_le_add h1_lt_d hge_d
    _ = 3 * d * N0 := by ring

/-- Typical random `k`-CNF event parameterized by expansion radius `r` and slack `(b, d)`:
formulas that are simultaneously unsatisfiable and `(r, kcnfThreshold b d k)`-expanding. -/
noncomputable def bsgGoodParamKCNFs (n k Δ r b d : Nat) : Finset (KCNF n k (Δ * n)) := by
  classical
  exact (Finset.univ : Finset (KCNF n k (Δ * n))).filter (fun F =>
    F.toCNF.Unsatisfiable ∧ F ∉ badVertexExpKCNFs n k (Δ * n) r b d)

/-- **BSG Parametric Random `k`-CNF Clause-Space Lower Bound (`bsg_random_kcnf_parametric_clause_space_lb`,
`BSG` Theorem 4.1):**
for any `3 ≤ k`, `1 ≤ d`, `1 ≤ b` with `b < d * (k - 2)` (vertex expansion `1 + (d * (k - 2) - b) / d`),
density `(2 : ℝ) ^ k * Real.log 2 ≤ (Δ : ℝ)`, `2 ≤ T`, and expansion radius `r` satisfying
`k * r ≤ n` and `T ^ b * (expConcBase k * Δ) ^ d * r ^ b ≤ n ^ b`:
1. Every `F ∈ bsgGoodParamKCNFs n k Δ r b d` is unsatisfiable, satisfies
   `IsBSGExpander F.toCNF r (d + (d * (k - 2) - b)) d`, admits a 1-to-1 clause–variable matching on
   every `≤ r`-clause subset, and requires clause space `≥ ((d * (k - 2) - b) * (r / 2)) / d + 1`;
2. The bad complement satisfies `(satKCNFs ...).card * 2 ^ (n / unsatDecayBase k Δ) ≤ N0` and
   `(badVertexExpKCNFs ...).card * T ≤ 3 * d * N0`;
3. For `T = 12 * d` and `2 * unsatDecayBase k Δ ≤ n`, at least half (`≥ 1 / 2`) of `KCNF n k (Δ * n)`
   lies in `bsgGoodParamKCNFs n k Δ r b d`, witnessing the unconditional existence of such an `F`. -/
theorem bsg_random_kcnf_parametric_clause_space_lb {n k Δ r b d T : Nat}
    (hk : 3 ≤ k) (hn : 1 ≤ n) (hΔ : (2 : ℝ) ^ k * Real.log 2 ≤ (Δ : ℝ))
    (hb1 : 1 ≤ b) (hd1 : 1 ≤ d) (hb : b < d * (k - 2))
    (hT : 2 ≤ T) (hkr : k * r ≤ n)
    (hr_cond : T ^ b * (expConcBase k * Δ) ^ d * r ^ b ≤ n ^ b) :
    let p := d * (k - 2) - b
    (∀ F ∈ bsgGoodParamKCNFs n k Δ r b d,
      F.toCNF.Unsatisfiable ∧
      IsBSGExpander F.toCNF r (d + p) d ∧
      (∀ S : Finset (Fin F.toCNF.length), S.card ≤ r → Nonempty (ClauseVarMatching F.toCNF S)) ∧
      (∀ π : ABSRWResProof F.toCNF, (p * (r / 2)) / d + 1 ≤ π.clauseSpace) ∧
      (∀ π : ResConfigProof F.toCNF, (p * (r / 2)) / d + 1 ≤ π.clauseSpace) ∧
      (∀ π : ResSpaceProof F.toCNF, (p * (r / 2)) / d + 1 ≤ resClauseSpace π)) ∧
    (satKCNFs n k (Δ * n)).card * 2 ^ (n / unsatDecayBase k Δ) ≤ Fintype.card (KCNF n k (Δ * n)) ∧
    (badVertexExpKCNFs n k (Δ * n) r b d).card * T ≤ 3 * d * Fintype.card (KCNF n k (Δ * n)) ∧
    (12 * d ≤ T → 2 * unsatDecayBase k Δ ≤ n →
      Fintype.card (KCNF n k (Δ * n)) ≤ 2 * (bsgGoodParamKCNFs n k Δ r b d).card ∧
      (bsgGoodParamKCNFs n k Δ r b d).Nonempty) := by
  classical
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hΔ_pos_R : (0 : ℝ) < (Δ : ℝ) := lt_of_lt_of_le (mul_pos (by positivity) hlog2_pos) hΔ
  have hΔ1 : 1 ≤ Δ := by
    by_contra h0
    have hΔ0 : Δ = 0 := by omega
    subst hΔ0
    norm_num at hΔ_pos_R
  intro p
  have hsat : (satKCNFs n k (Δ * n)).card * 2 ^ (n / unsatDecayBase k Δ) ≤
      Fintype.card (KCNF n k (Δ * n)) := by
    rw [Nat.mul_comm]
    exact random_kcnf_unsat_exp_decay_above_threshold (by omega) hΔ
  have hbad := bsgBadExpKCNFs_card_parametric (n := n) (k := k) (m := Δ * n) (r := r) (b := b)
    (d := d) (T := T) (Δ := Δ) hk hn hΔ1 (le_refl _) hb1 hd1 hb hT hkr hr_cond
  refine ⟨fun F hF => ?_, hsat, hbad, fun hT12 hn2 => ?_⟩
  · simp only [bsgGoodParamKCNFs, Finset.mem_filter, Finset.mem_univ, true_and] at hF
    have hcore := bsg_kcnf_not_badVertexExp_clause_space_lb hd1 hb hF.2
    exact ⟨hF.1, hcore.1, hcore.2.1, hcore.2.2.1, hcore.2.2.2.1, hcore.2.2.2.2⟩
  · let N0 : Nat := Fintype.card (KCNF n k (Δ * n))
    have hcov : Finset.univ \ bsgGoodParamKCNFs n k Δ r b d ⊆
        satKCNFs n k (Δ * n) ∪ badVertexExpKCNFs n k (Δ * n) r b d := by
      intro F hF
      have hnot : ¬ (F.toCNF.Unsatisfiable ∧ F ∉ badVertexExpKCNFs n k (Δ * n) r b d) := by
        simpa [bsgGoodParamKCNFs] using (Finset.mem_sdiff.mp hF).2
      by_cases hsatF : F ∈ satKCNFs n k (Δ * n)
      · exact Finset.mem_union_left _ hsatF
      · refine Finset.mem_union_right _ ?_
        have hunsat : F.toCNF.Unsatisfiable := by
          intro α
          by_contra htf
          apply hsatF
          simp only [satKCNFs, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨α, Bool.eq_true_of_not_eq_false htf⟩
        by_contra hnb
        exact hnot ⟨hunsat, hnb⟩
    have hsat4 : 4 * (satKCNFs n k (Δ * n)).card ≤ N0 :=
      (random_kcnf_sat_first_moment_lt_quarter (by omega) hΔ hn2).1
    have hbad4 : 4 * (badVertexExpKCNFs n k (Δ * n) r b d).card ≤ N0 := by
      have h12 : (badVertexExpKCNFs n k (Δ * n) r b d).card * (12 * d) ≤ 3 * d * N0 :=
        le_trans (Nat.mul_le_mul_left _ hT12) hbad
      have hmul : (4 * (badVertexExpKCNFs n k (Δ * n) r b d).card) * (3 * d) ≤ N0 * (3 * d) := by
        calc (4 * (badVertexExpKCNFs n k (Δ * n) r b d).card) * (3 * d)
            = (badVertexExpKCNFs n k (Δ * n) r b d).card * (12 * d) := by ring
          _ ≤ 3 * d * N0 := h12
          _ = N0 * (3 * d) := Nat.mul_comm _ _
      exact Nat.le_of_mul_le_mul_right hmul (by omega)
    have hcomp_le : (Finset.univ \ bsgGoodParamKCNFs n k Δ r b d).card ≤
        (satKCNFs n k (Δ * n)).card + (badVertexExpKCNFs n k (Δ * n) r b d).card :=
      le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _)
    have hcomp2 : 2 * (Finset.univ \ bsgGoodParamKCNFs n k Δ r b d).card ≤ N0 := by omega
    have hsplit : (bsgGoodParamKCNFs n k Δ r b d).card +
        (Finset.univ \ bsgGoodParamKCNFs n k Δ r b d).card = N0 := by
      have hdisj : Disjoint (bsgGoodParamKCNFs n k Δ r b d)
          (Finset.univ \ bsgGoodParamKCNFs n k Δ r b d) :=
        disjoint_sdiff_self_right
      have hun : bsgGoodParamKCNFs n k Δ r b d ∪ (Finset.univ \ bsgGoodParamKCNFs n k Δ r b d) =
          Finset.univ :=
        Finset.union_sdiff_of_subset (Finset.subset_univ _)
      calc (bsgGoodParamKCNFs n k Δ r b d).card +
            (Finset.univ \ bsgGoodParamKCNFs n k Δ r b d).card
          = (bsgGoodParamKCNFs n k Δ r b d ∪
              (Finset.univ \ bsgGoodParamKCNFs n k Δ r b d)).card :=
            (Finset.card_union_of_disjoint hdisj).symm
        _ = (Finset.univ : Finset (KCNF n k (Δ * n))).card := by rw [hun]
        _ = N0 := Finset.card_univ
    have hhalf : N0 ≤ 2 * (bsgGoodParamKCNFs n k Δ r b d).card := by omega
    have hN0_pos : 0 < N0 := by
      dsimp only [N0]
      rw [card_kCNF]
      exact Nat.pow_pos (Nat.pow_pos (by omega))
    have hne : (bsgGoodParamKCNFs n k Δ r b d).Nonempty :=
      Finset.card_pos.mp (by omega)
    exact ⟨hhalf, hne⟩

/-- **Explicit Superlinear `Δ^{1 / (k - 2)} · log Δ` BSG Theorem 4.1 Instantiation
(`bsg_random_kcnf_superlinear_density_lb`):**
for any `k ≥ 4`, any density `Δ` satisfying `2 ^ k ≤ Δ`, and any root ceiling `A` with
`Δ ≤ A ^ (k - 2)` and `A ≤ Δ` (e.g. `A = ⌈Δ ^ (1 / (k - 2))⌉`), setting `d := Nat.log 2 Δ + 1`,
`b := d * (k - 2) - 1`, and `r := n / (24 * d * expConcBase k * A)`: whenever `k * r ≤ n` and
`2 * unsatDecayBase k Δ ≤ n`, at least half of all `KCNF n k (Δ * n)` are unsatisfiable,
`(r, 1 + 1 / d)`-expanding, and require Resolution clause space `≥ (r / 2) / d + 1`
(which scales as `Ω(n / (Δ ^ (1 / (k - 2)) · (log Δ)²))`, and `Ω(n)` for fixed `Δ`). -/
theorem bsg_random_kcnf_superlinear_density_lb {n k Δ A : Nat}
    (hk : 4 ≤ k) (hΔ : 2 ^ k ≤ Δ) (hΔA : Δ ≤ A ^ (k - 2)) (hAΔ : A ≤ Δ)
    (hn1 : 1 ≤ n) (hn2 : 2 * unsatDecayBase k Δ ≤ n) :
    let d := Nat.log 2 Δ + 1
    let b := d * (k - 2) - 1
    let r := n / (24 * d * expConcBase k * A)
    Fintype.card (KCNF n k (Δ * n)) ≤ 2 * (bsgGoodParamKCNFs n k Δ r b d).card ∧
    (bsgGoodParamKCNFs n k Δ r b d).Nonempty ∧
    ∀ F ∈ bsgGoodParamKCNFs n k Δ r b d,
      F.toCNF.Unsatisfiable ∧
      IsBSGExpander F.toCNF r (d + 1) d ∧
      (∀ π : ABSRWResProof F.toCNF, (r / 2) / d + 1 ≤ π.clauseSpace) ∧
      (∀ π : ResConfigProof F.toCNF, (r / 2) / d + 1 ≤ π.clauseSpace) ∧
      (∀ π : ResSpaceProof F.toCNF, (r / 2) / d + 1 ≤ resClauseSpace π) := by
  intro d b r
  have hΔ_ge16 : 16 ≤ Δ := by
    have : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  have hd1 : 1 ≤ d := by dsimp only [d]; omega
  have hb1 : 1 ≤ b := by
    have hk2 : 2 ≤ k - 2 := by omega
    have h2d : 2 ≤ d * (k - 2) := by
      calc 2 = 1 * 2 := by ring
        _ ≤ d * (k - 2) := Nat.mul_le_mul hd1 hk2
    dsimp only [b]; omega
  have hb : b < d * (k - 2) := by
    have hk2 : 2 ≤ k - 2 := by omega
    have h2d : 2 ≤ d * (k - 2) := by
      calc 2 = 1 * 2 := by ring
        _ ≤ d * (k - 2) := Nat.mul_le_mul hd1 hk2
    dsimp only [b]; omega
  have hΔ_lt_2d : Δ < 2 ^ d := by
    dsimp only [d]
    exact Nat.lt_pow_succ_log_self Nat.one_lt_two Δ
  have hA1 : 1 ≤ A := by
    by_contra h0
    have hA0 : A = 0 := by omega
    subst hA0
    have hzp : (0 : Nat) ^ (k - 2) = 0 := Nat.zero_pow (by omega)
    rw [hzp] at hΔA
    omega
  have hExpBase1 : 1 ≤ expConcBase k := by
    have h1 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
    have h2 : 1 ≤ (k - 1) ^ k := Nat.one_le_pow k (k - 1) (by omega)
    dsimp only [expConcBase]
    exact Nat.mul_pos (by omega) h2
  have hkr : k * r ≤ n := by
    have hk_le_base : k ≤ 24 * d * expConcBase k * A := by
      have hk3 : k ≤ 3 ^ k := by
        clear * - hk
        induction k, hk using Nat.le_induction with
        | base => decide
        | succ m hm ih =>
            rw [Nat.pow_succ]
            have h3m : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by omega)
            calc m + 1 ≤ 3 ^ m + 1 := Nat.add_le_add_right ih 1
              _ ≤ 3 ^ m * 3 := by linarith [h3m]
      have h2 : 1 ≤ (k - 1) ^ k := Nat.one_le_pow k (k - 1) (by omega)
      have hk_e : k ≤ expConcBase k := by
        dsimp only [expConcBase]
        calc k ≤ 3 ^ k := hk3
          _ = 1 * 3 ^ k * 1 := by ring
          _ ≤ 3 * 3 ^ k * (k - 1) ^ k := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) h2
      have h24 : 1 ≤ 24 * d := by omega
      calc k ≤ expConcBase k := hk_e
        _ = 1 * expConcBase k * 1 := by ring
        _ ≤ (24 * d) * expConcBase k * A := Nat.mul_le_mul (Nat.mul_le_mul_right _ h24) hA1
        _ = 24 * d * expConcBase k * A := by ring
    calc k * r ≤ (24 * d * expConcBase k * A) * (n / (24 * d * expConcBase k * A)) :=
          Nat.mul_le_mul_right r hk_le_base
      _ ≤ n := Nat.mul_div_le n _
  have hΔd_le : Δ ^ d ≤ A ^ b * 2 ^ d := by
    have hb_add : b + 1 = d * (k - 2) := by
      have hk2 : 2 ≤ k - 2 := by omega
      have h2d : 2 ≤ d * (k - 2) := by
        calc 2 = 1 * 2 := by ring
          _ ≤ d * (k - 2) := Nat.mul_le_mul hd1 hk2
      dsimp only [b]; omega
    calc Δ ^ d ≤ (A ^ (k - 2)) ^ d := Nat.pow_le_pow_left hΔA d
      _ = A ^ (d * (k - 2)) := by rw [← Nat.pow_mul, Nat.mul_comm]
      _ = A ^ (b + 1) := by rw [hb_add]
      _ = A ^ b * A := by rw [Nat.pow_succ]
      _ ≤ A ^ b * Δ := Nat.mul_le_mul_left _ hAΔ
      _ ≤ A ^ b * 2 ^ d := Nat.mul_le_mul_left _ hΔ_lt_2d.le
  have hd_le_b : d ≤ b := by
    have hk2 : 2 ≤ k - 2 := by omega
    dsimp only [b]
    have hmul2 : 2 * d ≤ d * (k - 2) := by
      calc 2 * d ≤ (k - 2) * d := Nat.mul_le_mul_right d hk2
        _ = d * (k - 2) := Nat.mul_comm _ _
    omega
  have hr_cond : (12 * d) ^ b * (expConcBase k * Δ) ^ d * r ^ b ≤ n ^ b := by
    have hmul_le : (2 * expConcBase k) ^ d ≤ (2 * expConcBase k) ^ b :=
      Nat.pow_le_pow_right (by omega) hd_le_b
    have hprod_le : (12 * d) * (2 * expConcBase k) * A * r ≤ n := by
      calc (12 * d) * (2 * expConcBase k) * A * r
          = (24 * d * expConcBase k * A) * (n / (24 * d * expConcBase k * A)) := by ring
        _ ≤ n := Nat.mul_div_le n _
    calc (12 * d) ^ b * (expConcBase k * Δ) ^ d * r ^ b
        = (12 * d) ^ b * (expConcBase k ^ d * Δ ^ d) * r ^ b := by
          rw [Nat.mul_pow (expConcBase k) Δ d]
      _ ≤ (12 * d) ^ b * (expConcBase k ^ d * (A ^ b * 2 ^ d)) * r ^ b :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hΔd_le))
      _ = (12 * d) ^ b * (2 * expConcBase k) ^ d * A ^ b * r ^ b := by
          rw [Nat.mul_pow 2 (expConcBase k) d]; ring
      _ ≤ (12 * d) ^ b * (2 * expConcBase k) ^ b * A ^ b * r ^ b :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmul_le))
      _ = ((12 * d) * (2 * expConcBase k) * A * r) ^ b := by
          rw [← Nat.mul_pow (12 * d) (2 * expConcBase k) b,
            ← Nat.mul_pow ((12 * d) * (2 * expConcBase k)) A b,
            ← Nat.mul_pow ((12 * d) * (2 * expConcBase k) * A) r b]
      _ ≤ n ^ b := Nat.pow_le_pow_left hprod_le b
  have hmain := bsg_random_kcnf_parametric_clause_space_lb (n := n) (k := k) (Δ := Δ) (r := r)
    (b := b) (d := d) (T := 12 * d) (by omega) hn1 (unsat_threshold_of_ge_two_pow hΔ)
    hb1 hd1 hb (by omega) hkr hr_cond
  have hp_eq : d * (k - 2) - b = 1 := by
    have hk2 : 2 ≤ k - 2 := by omega
    have h2d : 2 ≤ d * (k - 2) := by
      calc 2 = 1 * 2 := by ring
        _ ≤ d * (k - 2) := Nat.mul_le_mul hd1 hk2
    dsimp only [b]; omega
  obtain ⟨hhalf, hne⟩ := hmain.2.2.2 (le_refl _) hn2
  refine ⟨hhalf, hne, fun F hF => ?_⟩
  have hFspec := hmain.1 F hF
  rw [hp_eq, Nat.one_mul] at hFspec
  exact ⟨hFspec.1, hFspec.2.1, hFspec.2.2.2.1, hFspec.2.2.2.2.1, hFspec.2.2.2.2.2⟩

private theorem two_pow_ge_mul_succ_bsg (U q : Nat) (hU : 1 ≤ U) (hq : 64 * U ≤ q) :
    U * (q + 1) ≤ 2 ^ q := by
  have hU_le : U ≤ q := by omega
  have h64 : 64 ≤ q := le_trans (by omega) hq
  have hsq : q * (q + 1) ≤ 2 ^ q := by
    clear * - h64
    induction q, h64 using Nat.le_induction with
    | base => decide
    | succ q hq ih =>
        have hstep : (q + 1) * (q + 2) ≤ 2 * (q * (q + 1)) := by nlinarith
        calc (q + 1) * (q + 1 + 1) = (q + 1) * (q + 2) := by ring_nf
          _ ≤ 2 * (q * (q + 1)) := hstep
          _ ≤ 2 * 2 ^ q := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (q + 1) := by rw [Nat.pow_succ]; ring
  exact le_trans (Nat.mul_le_mul_right (q + 1) hU_le) hsq

/-- Explicit linear clause-space denominator constant `32 * expM0 k Δ` for BSG linear-density
random `k`-CNFs (`k ≥ 3`). -/
def bsgLinearSpaceConst (k Δ : Nat) : Nat :=
  32 * expM0 k Δ

/-- Linear-density BSG good random `k`-CNF event: unsatisfiable `KCNF n k (Δ * n)` formulas
that avoid `badVertexExpKCNFs n k (Δ * n) (expLinRadius k Δ n) 1 8` (thus satisfying both
vertex expansion `≥ 1 + (8 * (k - 2) - 1) / 8` and boundary expansion `(8 * k - 18) / 8`). -/
noncomputable def bsgGoodLinearKCNFs (n k Δ : Nat) : Finset (KCNF n k (Δ * n)) :=
  bsgGoodParamKCNFs n k Δ (expLinRadius k Δ n) 1 8

/-- Every formula in `bsgGoodLinearKCNFs n k Δ` also lies in `goodRandomKCNFs n k Δ`. -/
theorem bsgGoodLinearKCNFs_subset_goodRandomKCNFs {n k Δ : Nat} (hk : 3 ≤ k) :
    bsgGoodLinearKCNFs n k Δ ⊆ goodRandomKCNFs n k Δ := by
  intro F hF
  simp only [bsgGoodLinearKCNFs, bsgGoodParamKCNFs, Finset.mem_filter, Finset.mem_univ,
    true_and] at hF
  simp only [goodRandomKCNFs, Finset.mem_filter, Finset.mem_univ, true_and]
  have hexp := badVertexExpKCNFs_complement_fracBoundaryExpander (n := n) (k := k) (m := Δ * n)
    (r := expLinRadius k Δ n) (b := 1) (d := 8) hk (by omega) (by omega) hF.2
  have hkm : 8 * (k - 2) - 2 * 1 = 8 * k - 18 := by omega
  exact ⟨hF.1, hkm ▸ hexp⟩

/-- **Unified Linear-Density BSG Random `k`-CNF Clause-Space Lower Bound (`k ≥ 3`):**
for EVERY `k ≥ 3`, EVERY density `(2 : ℝ) ^ k * Real.log 2 ≤ (Δ : ℝ)`, and EVERY
`n ≥ randomKCNFDAGThreshold k Δ`:
1. Every `F ∈ bsgGoodLinearKCNFs n k Δ ⊆ goodRandomKCNFs n k Δ` is unsatisfiable, satisfies
   `(r, 15 / 8)`-vertex expansion (and `(r, (8 * k - 9) / 8)`-expansion), admits a 1-to-1 clause
   matching on every `≤ r`-clause subset, and requires linear clause space
   `n / bsgLinearSpaceConst k Δ + 1 ≤ clauseSpace` across `ABSRWResProof`, `ResConfigProof`, and
   `ResSpaceProof` (matching the universal `n + 1` upper bound up to a constant factor in `n`);
2. The bad complement shrinks at rate `O(1 / n)`:
   `(Finset.univ \ bsgGoodLinearKCNFs n k Δ).card * n ≤ goodRandomKCNFBadConst k Δ * |KCNF|`
   (hence probability `≥ 1 / 2` and nonemptiness once `2 * goodRandomKCNFBadConst k Δ ≤ n`). -/
theorem bsg_goodLinearKCNF_linear_space_lb {n k Δ : Nat} (hk : 3 ≤ k)
    (hΔ : (2 : ℝ) ^ k * Real.log 2 ≤ (Δ : ℝ)) (hn : randomKCNFDAGThreshold k Δ ≤ n) :
    let r := expLinRadius k Δ n
    (∀ F ∈ bsgGoodLinearKCNFs n k Δ,
      F ∈ goodRandomKCNFs n k Δ ∧
      F.toCNF.Unsatisfiable ∧
      IsBSGExpander F.toCNF r 15 8 ∧
      (∀ S : Finset (Fin F.toCNF.length), S.card ≤ r → Nonempty (ClauseVarMatching F.toCNF S)) ∧
      (∃ π : ABSRWResProof F.toCNF, π.clauseSpace ≤ n + 1) ∧
      (∀ π : ABSRWResProof F.toCNF, n / bsgLinearSpaceConst k Δ + 1 ≤ π.clauseSpace) ∧
      (∀ π : ResConfigProof F.toCNF, n / bsgLinearSpaceConst k Δ + 1 ≤ π.clauseSpace) ∧
      (∀ π : ResSpaceProof F.toCNF, n / bsgLinearSpaceConst k Δ + 1 ≤ resClauseSpace π)) ∧
    (satKCNFs n k (Δ * n)).card * 2 ^ (n / unsatDecayBase k Δ) ≤ Fintype.card (KCNF n k (Δ * n)) ∧
    (Finset.univ \ bsgGoodLinearKCNFs n k Δ).card * n ≤
      goodRandomKCNFBadConst k Δ * Fintype.card (KCNF n k (Δ * n)) ∧
    (2 * goodRandomKCNFBadConst k Δ ≤ n →
      Fintype.card (KCNF n k (Δ * n)) ≤ 2 * (bsgGoodLinearKCNFs n k Δ).card ∧
      (bsgGoodLinearKCNFs n k Δ).Nonempty) := by
  classical
  intro r
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hΔ_pos_R : (0 : ℝ) < (Δ : ℝ) := lt_of_lt_of_le (mul_pos (by positivity) hlog2_pos) hΔ
  have hΔ1 : 1 ≤ Δ := by
    by_contra h0
    have hΔ0 : Δ = 0 := by omega
    subst hΔ0
    norm_num at hΔ_pos_R
  have hM0_pos : 1 ≤ expM0 k Δ := by
    have h1 : 1 ≤ (k - 1) ^ k := Nat.one_le_pow k (k - 1) (by omega)
    have h3 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
    have hb : 1 ≤ expConcBase k * Δ := by
      dsimp only [expConcBase]; exact Nat.mul_pos (Nat.mul_pos (by omega) h1) hΔ1
    exact Nat.one_le_pow 8 _ hb
  have hn1 : 1 ≤ n := by
    have : 1 ≤ randomKCNFDAGThreshold k Δ := by
      dsimp only [randomKCNFDAGThreshold]
      exact Nat.mul_pos (Nat.mul_pos (by omega) hM0_pos) (by omega)
    omega
  have hsat : (satKCNFs n k (Δ * n)).card * 2 ^ (n / unsatDecayBase k Δ) ≤
      Fintype.card (KCNF n k (Δ * n)) := by
    rw [Nat.mul_comm]
    exact random_kcnf_unsat_exp_decay_above_threshold (by omega) hΔ
  let N0 : Nat := Fintype.card (KCNF n k (Δ * n))
  let U : Nat := unsatDecayBase k Δ
  have hU1 : 1 ≤ U := by
    have h2k : 8 ≤ 2 ^ k := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    have hpow : 1 ≤ (2 ^ k - 1) ^ Δ := Nat.one_le_pow Δ _ (by omega)
    dsimp only [U, unsatDecayBase]
    omega
  have hbad : (Finset.univ \ bsgGoodLinearKCNFs n k Δ).card * n ≤
      goodRandomKCNFBadConst k Δ * N0 := by
    have hcov : Finset.univ \ bsgGoodLinearKCNFs n k Δ ⊆
        satKCNFs n k (Δ * n) ∪ badVertexExpKCNFs n k (Δ * n) r 1 8 := by
      intro F hF
      have hnot : ¬ (F.toCNF.Unsatisfiable ∧ F ∉ badVertexExpKCNFs n k (Δ * n) r 1 8) := by
        simpa [bsgGoodLinearKCNFs, bsgGoodParamKCNFs, r] using (Finset.mem_sdiff.mp hF).2
      by_cases hsatF : F ∈ satKCNFs n k (Δ * n)
      · exact Finset.mem_union_left _ hsatF
      · refine Finset.mem_union_right _ ?_
        have hunsat : F.toCNF.Unsatisfiable := by
          intro α
          by_contra htf
          apply hsatF
          simp only [satKCNFs, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨α, Bool.eq_true_of_not_eq_false htf⟩
        by_contra hnb
        exact hnot ⟨hunsat, hnb⟩
    have hcomp_card : (Finset.univ \ bsgGoodLinearKCNFs n k Δ).card ≤
        (satKCNFs n k (Δ * n)).card + (badVertexExpKCNFs n k (Δ * n) r 1 8).card :=
      le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _)
    by_cases hn_big : n < 64 * U ^ 2
    · have hle : (Finset.univ \ bsgGoodLinearKCNFs n k Δ).card ≤ N0 := by
        have := Finset.card_le_card
          (Finset.sdiff_subset : Finset.univ \ bsgGoodLinearKCNFs n k Δ ⊆ Finset.univ)
        simpa [N0] using this
      calc (Finset.univ \ bsgGoodLinearKCNFs n k Δ).card * n
          ≤ N0 * (64 * U ^ 2) := Nat.mul_le_mul hle hn_big.le
        _ ≤ goodRandomKCNFBadConst k Δ * N0 := by
            rw [Nat.mul_comm]
            exact Nat.mul_le_mul_right N0 (le_max_right _ _)
    · have hn64 : 64 * U ^ 2 ≤ n := Nat.le_of_not_lt hn_big
      have hq64 : 64 * U ≤ n / U := by
        rw [Nat.le_div_iff_mul_le hU1]
        calc 64 * U * U = 64 * U ^ 2 := by ring
          _ ≤ n := hn64
      have hn_le_2pow : n ≤ 2 ^ (n / U) := by
        have hdiv_lt : n < U * (n / U + 1) := by
          have hrem : n % U < U := Nat.mod_lt n hU1
          have hsum : U * (n / U) + n % U = n := Nat.div_add_mod n U
          rw [Nat.mul_add, Nat.mul_one]
          omega
        exact le_trans hdiv_lt.le (two_pow_ge_mul_succ_bsg U (n / U) hU1 hq64)
      have hsat_n : (satKCNFs n k (Δ * n)).card * n ≤ N0 :=
        le_trans (Nat.mul_le_mul_left _ hn_le_2pow) hsat
      have hbad_n := badVertexExpKCNFs_card_linear_O_inv_n (n := n) (k := k) (m := Δ * n) (Δ := Δ)
        hk hn1 hΔ1 (le_refl _)
      calc (Finset.univ \ bsgGoodLinearKCNFs n k Δ).card * n
          ≤ ((satKCNFs n k (Δ * n)).card +
              (badVertexExpKCNFs n k (Δ * n) r 1 8).card) * n :=
            Nat.mul_le_mul_right n hcomp_card
        _ = (satKCNFs n k (Δ * n)).card * n +
              (badVertexExpKCNFs n k (Δ * n) r 1 8).card * n := Nat.add_mul _ _ _
        _ ≤ N0 + expBadConst k Δ * N0 := Nat.add_le_add hsat_n hbad_n
        _ = (expBadConst k Δ + 1) * N0 := by ring
        _ ≤ goodRandomKCNFBadConst k Δ * N0 :=
            Nat.mul_le_mul_right N0 (le_max_left _ _)
  refine ⟨fun F hF => ?_, hsat, hbad, fun hn2 => ?_⟩
  · have hgood_mem : F ∈ goodRandomKCNFs n k Δ :=
      bsgGoodLinearKCNFs_subset_goodRandomKCNFs hk hF
    simp only [bsgGoodLinearKCNFs, bsgGoodParamKCNFs, Finset.mem_filter, Finset.mem_univ,
      true_and] at hF
    have hp7 : 7 ≤ 8 * (k - 2) - 1 := by omega
    have hcore := bsg_kcnf_not_badVertexExp_clause_space_lb (b := 1) (d := 8) (r := r)
      (by omega) (by omega) hF.2
    have hexp15 : IsBSGExpander F.toCNF r 15 8 := by
      refine isBSGExpander_mono_coeff (cNum := 8 + (8 * (k - 2) - 1)) (cNum' := 15) (cDen := 8)
        (by omega) hcore.1
    have hr_div : r / 2 = n / (4 * expM0 k Δ) := by
      dsimp only [r, expLinRadius]
      rw [Nat.div_div_eq_div_mul]
      congr 1; ring
    have hdiv8 : n / bsgLinearSpaceConst k Δ = (r / 2) / 8 := by
      dsimp only [bsgLinearSpaceConst]
      rw [hr_div, Nat.div_div_eq_div_mul]
      congr 1; ring
    have hmul_le : r / 2 ≤ (8 * (k - 2) - 1) * (r / 2) :=
      Nat.le_mul_of_pos_left _ (by omega)
    have hlb_div : n / bsgLinearSpaceConst k Δ ≤ ((8 * (k - 2) - 1) * (r / 2)) / 8 := by
      rw [hdiv8]; exact Nat.div_le_div_right hmul_le
    let ub := absrwRes_universal_clauseSpace_ub hF.1
    refine ⟨hgood_mem, hF.1, hexp15, hcore.2.1, ⟨ub.1, ub.2⟩,
      fun π => le_trans (Nat.add_le_add_right hlb_div 1) (hcore.2.2.1 π),
      fun π => le_trans (Nat.add_le_add_right hlb_div 1) (hcore.2.2.2.1 π),
      fun π => le_trans (Nat.add_le_add_right hlb_div 1) (hcore.2.2.2.2 π)⟩
  · have hcomp2 : 2 * (Finset.univ \ bsgGoodLinearKCNFs n k Δ).card * n ≤ N0 * n := by
      calc 2 * (Finset.univ \ bsgGoodLinearKCNFs n k Δ).card * n
          = 2 * ((Finset.univ \ bsgGoodLinearKCNFs n k Δ).card * n) := by ring
        _ ≤ 2 * (goodRandomKCNFBadConst k Δ * N0) := Nat.mul_le_mul_left 2 hbad
        _ = (2 * goodRandomKCNFBadConst k Δ) * N0 := by ring
        _ ≤ n * N0 := Nat.mul_le_mul_right N0 hn2
        _ = N0 * n := Nat.mul_comm n N0
    have hcomp_le2 : 2 * (Finset.univ \ bsgGoodLinearKCNFs n k Δ).card ≤ N0 :=
      Nat.le_of_mul_le_mul_right hcomp2 hn1
    have hsplit : (bsgGoodLinearKCNFs n k Δ).card +
        (Finset.univ \ bsgGoodLinearKCNFs n k Δ).card = N0 := by
      have hdisj : Disjoint (bsgGoodLinearKCNFs n k Δ)
          (Finset.univ \ bsgGoodLinearKCNFs n k Δ) :=
        disjoint_sdiff_self_right
      have hun : bsgGoodLinearKCNFs n k Δ ∪ (Finset.univ \ bsgGoodLinearKCNFs n k Δ) =
          Finset.univ :=
        Finset.union_sdiff_of_subset (Finset.subset_univ _)
      calc (bsgGoodLinearKCNFs n k Δ).card + (Finset.univ \ bsgGoodLinearKCNFs n k Δ).card
          = (bsgGoodLinearKCNFs n k Δ ∪ (Finset.univ \ bsgGoodLinearKCNFs n k Δ)).card :=
            (Finset.card_union_of_disjoint hdisj).symm
        _ = (Finset.univ : Finset (KCNF n k (Δ * n))).card := by rw [hun]
        _ = N0 := Finset.card_univ
    have hhalf : N0 ≤ 2 * (bsgGoodLinearKCNFs n k Δ).card := by omega
    have hN0_pos : 0 < N0 := by
      dsimp only [N0]
      rw [card_kCNF]
      exact Nat.pow_pos (Nat.pow_pos (by omega))
    have hne : (bsgGoodLinearKCNFs n k Δ).Nonempty := Finset.card_pos.mp (by omega)
    exact ⟨hhalf, hne⟩

/-- **BSG Theorem 4.1 Specialization (`k ≥ 4`, `Δ ≥ 2 ^ k`, `bsg_random_kcnf_ge4_linear_space_lb`):**
for `4 ≤ k`, `2 ^ k ≤ Δ`, and `randomKCNFDAGThreshold k Δ ≤ n`, typical random `k`-CNFs in
`bsgGoodLinearKCNFs n k Δ ⊆ goodRandomKCNFs n k Δ` are unsatisfiable, satisfy integer
`(expLinRadius k Δ n, k - 2)`-vertex expansion (`IsBSGIntExpander`), require linear clause space
`max ((k - 3) * (r / 2) + 1) (n / bsgLinearSpaceConst k Δ + 1) ≤ clauseSpace` (and possess
`≤ n + 1` clause space), with bad-event decay `O(1 / n)` and probability `≥ 1 / 2` once
`2 * goodRandomKCNFBadConst k Δ ≤ n`. -/
theorem bsg_random_kcnf_ge4_linear_space_lb {n k Δ : Nat} (hk : 4 ≤ k) (hΔ : 2 ^ k ≤ Δ)
    (hn : randomKCNFDAGThreshold k Δ ≤ n) :
    let r := expLinRadius k Δ n
    (∀ F ∈ bsgGoodLinearKCNFs n k Δ,
      F ∈ goodRandomKCNFs n k Δ ∧
      F.toCNF.Unsatisfiable ∧
      IsBSGIntExpander F.toCNF r (k - 2) ∧
      (∀ S : Finset (Fin F.toCNF.length), S.card ≤ r → Nonempty (ClauseVarMatching F.toCNF S)) ∧
      (∃ π : ABSRWResProof F.toCNF, π.clauseSpace ≤ n + 1) ∧
      (∀ π : ABSRWResProof F.toCNF,
        max ((k - 3) * (r / 2) + 1) (n / bsgLinearSpaceConst k Δ + 1) ≤ π.clauseSpace) ∧
      (∀ π : ResConfigProof F.toCNF,
        max ((k - 3) * (r / 2) + 1) (n / bsgLinearSpaceConst k Δ + 1) ≤ π.clauseSpace) ∧
      (∀ π : ResSpaceProof F.toCNF,
        max ((k - 3) * (r / 2) + 1) (n / bsgLinearSpaceConst k Δ + 1) ≤ resClauseSpace π)) ∧
    (Finset.univ \ bsgGoodLinearKCNFs n k Δ).card * n ≤
      goodRandomKCNFBadConst k Δ * Fintype.card (KCNF n k (Δ * n)) ∧
    (2 * goodRandomKCNFBadConst k Δ ≤ n →
      Fintype.card (KCNF n k (Δ * n)) ≤ 2 * (bsgGoodLinearKCNFs n k Δ).card ∧
      (bsgGoodLinearKCNFs n k Δ).Nonempty) := by
  intro r
  have hthresh := unsat_threshold_of_ge_two_pow hΔ
  have hmain := bsg_goodLinearKCNF_linear_space_lb (by omega) hthresh hn
  refine ⟨fun F hF => ?_, hmain.2.2.1, hmain.2.2.2⟩
  have hm := hmain.1 F hF
  simp only [bsgGoodLinearKCNFs, bsgGoodParamKCNFs, Finset.mem_filter, Finset.mem_univ,
    true_and] at hF
  have hcore := bsg_kcnf_not_badVertexExp_clause_space_lb (b := 1) (d := 8) (r := r)
    (by omega) (by omega) hF.2
  have hint : IsBSGIntExpander F.toCNF r (k - 2) := by
    dsimp only [IsBSGIntExpander, IsBSGExpander]
    refine ⟨le_refl 1, fun S hS => ?_⟩
    rw [Nat.one_mul]
    have hexp := hcore.1.2 S hS
    have hcoeff : 8 * (k - 2) ≤ 8 + (8 * (k - 2) - 1) := by omega
    have hmul : 8 * ((k - 2) * S.card) ≤ 8 * (clauseSetNbr F.toCNF S).card := by
      calc 8 * ((k - 2) * S.card) = (8 * (k - 2)) * S.card := by ring
        _ ≤ (8 + (8 * (k - 2) - 1)) * S.card := Nat.mul_le_mul_right _ hcoeff
        _ ≤ 8 * (clauseSetNbr F.toCNF S).card := hexp
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hk3_div : (k - 3) * (r / 2) ≤ ((8 * (k - 2) - 1) * (r / 2)) / 8 := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have h8k : 8 * (k - 3) ≤ 8 * (k - 2) - 1 := by omega
    calc (k - 3) * (r / 2) * 8 = (8 * (k - 3)) * (r / 2) := by ring
      _ ≤ (8 * (k - 2) - 1) * (r / 2) := Nat.mul_le_mul_right _ h8k
  refine ⟨hm.1, hm.2.1, hint, hm.2.2.2.1, hm.2.2.2.2.1,
    fun π => max_le (le_trans (Nat.add_le_add_right hk3_div 1) (hcore.2.2.1 π)) (hm.2.2.2.2.2.1 π),
    fun π => max_le (le_trans (Nat.add_le_add_right hk3_div 1) (hcore.2.2.2.1 π))
      (hm.2.2.2.2.2.2.1 π),
    fun π => max_le (le_trans (Nat.add_le_add_right hk3_div 1) (hcore.2.2.2.2 π))
      (hm.2.2.2.2.2.2.2 π)⟩

/-- **BSG Theorem 5.1 Specialization (Linear-Density `3`-CNF, `bsg_random_3cnf_linear_space_lb`):**
for `k = 3`, EVERY linear clause density `6 ≤ Δ` (since `8 * Real.log 2 < 6`), and EVERY
`randomKCNFDAGThreshold 3 Δ ≤ n`:
1. Every `F ∈ bsgGoodLinearKCNFs n 3 Δ ⊆ goodRandomKCNFs n 3 Δ` is unsatisfiable, satisfies
   `(expLinRadius 3 Δ n, 15 / 8)`-vertex expansion, admits a 1-to-1 clause–variable matching on
   every `≤ expLinRadius 3 Δ n`-clause subset, admits `≤ n + 1` clause space, and requires linear
   `n / bsgLinearSpaceConst 3 Δ + 1 ≤ clauseSpace` across `ABSRWResProof`, `ResConfigProof`,
   and `ResSpaceProof`;
2. The bad complement decays as `O(1 / n)` and gives probability `≥ 1 / 2` once
   `2 * goodRandomKCNFBadConst 3 Δ ≤ n`. -/
theorem bsg_random_3cnf_linear_space_lb {n Δ : Nat} (hΔ : 6 ≤ Δ)
    (hn : randomKCNFDAGThreshold 3 Δ ≤ n) :
    let r := expLinRadius 3 Δ n
    (∀ F ∈ bsgGoodLinearKCNFs n 3 Δ,
      F ∈ goodRandomKCNFs n 3 Δ ∧
      F.toCNF.Unsatisfiable ∧
      IsBSGExpander F.toCNF r 15 8 ∧
      (∀ S : Finset (Fin F.toCNF.length), S.card ≤ r → Nonempty (ClauseVarMatching F.toCNF S)) ∧
      (∃ π : ABSRWResProof F.toCNF, π.clauseSpace ≤ n + 1) ∧
      (∀ π : ABSRWResProof F.toCNF, n / bsgLinearSpaceConst 3 Δ + 1 ≤ π.clauseSpace) ∧
      (∀ π : ResConfigProof F.toCNF, n / bsgLinearSpaceConst 3 Δ + 1 ≤ π.clauseSpace) ∧
      (∀ π : ResSpaceProof F.toCNF, n / bsgLinearSpaceConst 3 Δ + 1 ≤ resClauseSpace π)) ∧
    (satKCNFs n 3 (Δ * n)).card * 2 ^ (n / unsatDecayBase 3 Δ) ≤ Fintype.card (KCNF n 3 (Δ * n)) ∧
    (Finset.univ \ bsgGoodLinearKCNFs n 3 Δ).card * n ≤
      goodRandomKCNFBadConst 3 Δ * Fintype.card (KCNF n 3 (Δ * n)) ∧
    (2 * goodRandomKCNFBadConst 3 Δ ≤ n →
      Fintype.card (KCNF n 3 (Δ * n)) ≤ 2 * (bsgGoodLinearKCNFs n 3 Δ).card ∧
      (bsgGoodLinearKCNFs n 3 Δ).Nonempty) := by
  have hlog2_lt : Real.log 2 < 3 / 4 := by
    have hsum_gt : (2 : ℝ) < ∑ i ∈ Finset.range 4, (3 / 4 : ℝ) ^ i / i.factorial := by
      simp [Finset.sum_range_succ]
      norm_num
    have hexp_gt : (2 : ℝ) < Real.exp (3 / 4 : ℝ) :=
      lt_of_lt_of_le hsum_gt (Real.sum_le_exp_of_nonneg (by norm_num) 4)
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp_gt
  have hthresh : (2 : ℝ) ^ 3 * Real.log 2 ≤ (Δ : ℝ) := by
    have hΔR : (6 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    linarith
  exact bsg_goodLinearKCNF_linear_space_lb (by omega) hthresh hn

/-! ## Section 3: Arbitrary-`m` `WPHP^m_n` Exact `n + 1` Clause Space vs. Buss–Pitassi Size -/

/-- A partial pigeon-to-hole injection `Fin m → Option (Fin n)` for arbitrary pigeon count `m`. -/
structure WPHPPartialMatching (m n : Nat) where
  fn : Fin m → Option (Fin n)
  inj : ∀ {i₁ i₂ : Fin m} {j : Fin n}, fn i₁ = some j → fn i₂ = some j → i₁ = i₂

/-- Domain of matched pigeons of a `WPHPPartialMatching`. -/
def WPHPPartialMatching.dom {m n : Nat} (α : WPHPPartialMatching m n) : Finset (Fin m) :=
  Finset.univ.filter (fun i => (α.fn i).isSome)

/-- Image of occupied holes of a `WPHPPartialMatching`. -/
def WPHPPartialMatching.img {m n : Nat} (α : WPHPPartialMatching m n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => ∃ i : Fin m, α.fn i = some j)

/-- Image cardinality equals domain cardinality for any partial injection. -/
theorem WPHPPartialMatching.img_card_eq_dom_card {m n : Nat} (α : WPHPPartialMatching m n) :
    α.img.card = α.dom.card := by
  classical
  apply Finset.card_bij (fun j hj => Classical.choose (Finset.mem_filter.mp hj).2)
  · intro j hj
    have hex := (Finset.mem_filter.mp hj).2
    have hspec := Classical.choose_spec hex
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hspec]; rfl⟩
  · intro j₁ hj₁ j₂ hj₂ heq
    have h1 := Classical.choose_spec (Finset.mem_filter.mp hj₁).2
    have h2 := Classical.choose_spec (Finset.mem_filter.mp hj₂).2
    rw [heq] at h1
    exact Option.some.inj (h1.symm.trans h2)
  · intro i hi
    have hsome := (Finset.mem_filter.mp hi).2
    cases hval : α.fn i with
    | none => rw [hval] at hsome; cases hsome
    | some j =>
        have hj : j ∈ α.img := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, hval⟩⟩
        exact ⟨j, hj, α.inj (Classical.choose_spec (Finset.mem_filter.mp hj).2) hval⟩

/-- Restrict a `WPHPPartialMatching` to a subset `S : Finset (Fin m)` of pigeons. -/
def WPHPPartialMatching.restrict {m n : Nat} (α : WPHPPartialMatching m n)
    (S : Finset (Fin m)) : WPHPPartialMatching m n where
  fn i := if i ∈ S then α.fn i else none
  inj := by
    intro i₁ i₂ j h1 h2
    split_ifs at h1 h2
    exact α.inj h1 h2

/-- Extend a `WPHPPartialMatching` by assigning an unmatched pigeon `i` to an unoccupied hole `j`. -/
def WPHPPartialMatching.insertPair {m n : Nat} (α : WPHPPartialMatching m n)
    (i : Fin m) (j : Fin n) (hfree : ∀ i' : Fin m, α.fn i' ≠ some j) :
    WPHPPartialMatching m n where
  fn p := if p = i then some j else α.fn p
  inj := by
    intro i₁ i₂ j' h1 h2
    by_cases h1i : i₁ = i <;> by_cases h2i : i₂ = i
    · exact h1i.trans h2i.symm
    · simp only [h1i, ↓reduceIte] at h1
      simp only [h2i, ↓reduceIte] at h2
      obtain rfl := Option.some.inj h1
      exact absurd h2 (hfree i₂)
    · simp only [h1i, ↓reduceIte] at h1
      simp only [h2i, ↓reduceIte] at h2
      obtain rfl := Option.some.inj h2
      exact absurd h1 (hfree i₁)
    · simp only [h1i, h2i, ↓reduceIte] at h1 h2
      exact α.inj h1 h2

/-- Partial Boolean assignment on `WPHP^m_n` induced by partial matching `α`:
assigns `x_{i, j} := some true` when `α i = some j`, `some false` whenever pigeon `i` is matched
elsewhere or hole `j` is occupied by another pigeon, and leaves all free pairs `none`. -/
noncomputable def wphpMatchingPA {m n : Nat} (α : WPHPPartialMatching m n) :
    Fin (m * n) → Option Bool := by
  classical
  exact fun v =>
    if hn : 1 ≤ n then
      let i := decodeWphpPigeon hn v
      let j := decodeWphpHole hn v
      match α.fn i with
      | some j' => some (decide (j' = j))
      | none => if ∃ i' : Fin m, α.fn i' = some j then some false else none
    else none

/-- Extending a partial matching on a free `(i, j)` pair extends `wphpMatchingPA` monotonically. -/
theorem wphpMatchingPA_ext_insertPair {m n : Nat} (α : WPHPPartialMatching m n)
    (i : Fin m) (j : Fin n) (hi : α.fn i = none)
    (hfree : ∀ i' : Fin m, α.fn i' ≠ some j) :
    paExt (wphpMatchingPA α) (wphpMatchingPA (α.insertPair i j hfree)) := by
  classical
  intro v b hv
  dsimp only [wphpMatchingPA] at hv ⊢
  by_cases hn : 1 ≤ n
  · simp only [hn, ↓reduceDIte] at hv ⊢
    dsimp only [WPHPPartialMatching.insertPair]
    cases hp : α.fn (decodeWphpPigeon hn v) with
    | some j' =>
        rw [hp] at hv
        have hne : decodeWphpPigeon hn v ≠ i := fun heq => by rw [heq, hi] at hp; cases hp
        simp only [hne, ↓reduceIte, hp]
        exact hv
    | none =>
        rw [hp] at hv
        split_ifs at hv with hex
        · obtain ⟨i', hi'⟩ := hex
          have hne_h : decodeWphpHole hn v ≠ j := fun heq => hfree i' (heq ▸ hi')
          by_cases hpi : decodeWphpPigeon hn v = i
          · simp only [hpi, ↓reduceIte]
            have hneq : decide (j = decodeWphpHole hn v) = false := decide_eq_false (Ne.symm hne_h)
            rw [hneq]; exact hv
          · simp only [hpi, ↓reduceIte, hp]
            have hex' : ∃ i'' : Fin m,
                (if i'' = i then some j else α.fn i'') = some (decodeWphpHole hn v) := by
              have hi'ne : i' ≠ i := fun heq => by subst heq; rw [hi] at hi'; cases hi'
              exact ⟨i', by simp [hi'ne, hi']⟩
            simp only [hex', ↓reduceIte]
            exact hv
  · simp only [hn, ↓reduceDIte] at hv
    cases hv

/-- **BSG Arbitrary-`m` Partial-Matching Adversary for `FWPHP^m_n` (`fwphpMatchingAdversary`):**
instantiates `ABSRWClauseSpaceAdversary (fwphpCNF m n) n 1` for EVERY `m, n : Nat` (regardless
of how large `m` is, including `m = 2 ^ n`), handling totality, hole-injectivity, and
pigeon-functionality clauses. -/
noncomputable def fwphpMatchingAdversary (m n : Nat) :
    ABSRWClauseSpaceAdversary (fwphpCNF m n) n 1 where
  State := WPHPPartialMatching m n
  rank α := α.dom.card
  pa := wphpMatchingPA
  empty := ⟨fun _ => none, fun h => by cases h⟩
  rank_empty := by
    dsimp only [WPHPPartialMatching.dom]
    simp
  shrink := by
    classical
    intro α K hsat
    by_cases hn : 1 ≤ n
    · have hwit : ∀ s ∈ (K.map clauseSet).toFinset,
          ∃ p : Fin m, p ∈ α.dom ∧
            ∃ l ∈ s, wphpMatchingPA (α.restrict {p}) l.var = some l.sign := by
        intro s hs
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
        obtain ⟨l, hl, hlv⟩ := hsat c hc
        dsimp only [wphpMatchingPA] at hlv
        simp only [hn, ↓reduceDIte] at hlv
        cases hi : α.fn (decodeWphpPigeon hn l.var) with
        | some j' =>
            rw [hi] at hlv
            refine ⟨decodeWphpPigeon hn l.var,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hi]; rfl⟩,
              l, List.mem_toFinset.mpr hl, ?_⟩
            dsimp only [wphpMatchingPA, WPHPPartialMatching.restrict]
            simp only [hn, ↓reduceDIte, Finset.mem_singleton, ↓reduceIte, hi]
            exact hlv
        | none =>
            rw [hi] at hlv
            split_ifs at hlv with hex
            · obtain ⟨i', hi'⟩ := hex
              have hne : decodeWphpPigeon hn l.var ≠ i' := fun heq => by
                rw [heq, hi'] at hi; cases hi
              refine ⟨i', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hi']; rfl⟩,
                l, List.mem_toFinset.mpr hl, ?_⟩
              dsimp only [wphpMatchingPA, WPHPPartialMatching.restrict]
              have hnot : decodeWphpPigeon hn l.var ∉ ({i'} : Finset _) := by
                rw [Finset.mem_singleton]; exact hne
              have hex' : ∃ p' : Fin m,
                  (if p' ∈ ({i'} : Finset _) then α.fn p' else none) =
                    some (decodeWphpHole hn l.var) :=
                ⟨i', by simp [hi']⟩
              simp only [hn, ↓reduceDIte, hnot, ↓reduceIte, hex']
              exact hlv
      let pick : { s : Finset (Lit (m * n)) // s ∈ (K.map clauseSet).toFinset } → Fin m :=
        fun s => Classical.choose (hwit s.1 s.2)
      let S : Finset (Fin m) := Finset.univ.image pick
      let α' := α.restrict S
      refine ⟨α', ?_, ?_⟩
      · intro c hc
        have hcs : clauseSet c ∈ (K.map clauseSet).toFinset :=
          List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩)
        let s' : { s // s ∈ (K.map clauseSet).toFinset } := ⟨clauseSet c, hcs⟩
        have hspec := Classical.choose_spec (hwit s'.1 s'.2)
        obtain ⟨_, l, hl, hlv⟩ := hspec
        have hmemS : pick s' ∈ S := Finset.mem_image.mpr ⟨s', Finset.mem_univ _, rfl⟩
        have hext : paExt (wphpMatchingPA (α.restrict {pick s'})) (wphpMatchingPA α') := by
          intro v b hv
          dsimp only [wphpMatchingPA, WPHPPartialMatching.restrict, α'] at hv ⊢
          simp only [hn, ↓reduceDIte] at hv ⊢
          by_cases hpi : decodeWphpPigeon hn v ∈ ({pick s'} : Finset _)
          · simp only [hpi, ↓reduceIte] at hv
            rw [Finset.mem_singleton] at hpi
            have hpinS : decodeWphpPigeon hn v ∈ S := hpi ▸ hmemS
            simp only [hpinS, ↓reduceIte]
            cases hvp : α.fn (decodeWphpPigeon hn v) with
            | some j' => rw [hvp] at hv; exact hv
            | none =>
                rw [hvp] at hv
                split_ifs at hv with hex
                · obtain ⟨i', hi'⟩ := hex
                  by_cases hi's : i' ∈ ({pick s'} : Finset _)
                  · simp only [hi's, ↓reduceIte] at hi'
                    rw [Finset.mem_singleton] at hi's
                    have hex2 : ∃ p' : Fin m, (if p' ∈ S then α.fn p' else none) =
                        some (decodeWphpHole hn v) :=
                      ⟨i', by simp only [hi's, hmemS, ↓reduceIte]; rw [← hi's]; exact hi'⟩
                    simp only [hex2, ↓reduceIte]; exact hv
                  · simp only [hi's, ↓reduceIte] at hi'; cases hi'
          · simp only [hpi, ↓reduceIte] at hv
            split_ifs at hv with hex
            · obtain ⟨i', hi'⟩ := hex
              by_cases hi's : i' ∈ ({pick s'} : Finset _)
              · simp only [hi's, ↓reduceIte] at hi'
                rw [Finset.mem_singleton] at hi's
                by_cases hpinS : decodeWphpPigeon hn v ∈ S
                · simp only [hpinS, ↓reduceIte]
                  cases hvp : α.fn (decodeWphpPigeon hn v) with
                  | none =>
                      have hex2 : ∃ p' : Fin m, (if p' ∈ S then α.fn p' else none) =
                          some (decodeWphpHole hn v) :=
                        ⟨i', by simp only [hi's, hmemS, ↓reduceIte]; rw [← hi's]; exact hi'⟩
                      simp only [hex2, ↓reduceIte]; exact hv
                  | some j' =>
                      have hne_j : j' ≠ decodeWphpHole hn v := fun heq => by
                        subst heq
                        have hpeq := α.inj hvp hi'
                        exact hpi (Finset.mem_singleton.mpr (hpeq.trans hi's))
                      have hdec : decide (j' = decodeWphpHole hn v) = false :=
                        decide_eq_false hne_j
                      dsimp only; rw [hdec]; exact hv
                · simp only [hpinS, ↓reduceIte]
                  have hex2 : ∃ p' : Fin m, (if p' ∈ S then α.fn p' else none) =
                      some (decodeWphpHole hn v) :=
                    ⟨i', by simp only [hi's, hmemS, ↓reduceIte]; rw [← hi's]; exact hi'⟩
                  simp only [hex2, ↓reduceIte]; exact hv
              · simp only [hi's, ↓reduceIte] at hi'; cases hi'
        exact ⟨l, List.mem_toFinset.mp hl, hext l.var l.sign hlv⟩
      · have hdom_sub : α'.dom ⊆ S := by
          intro p hp
          have hs := (Finset.mem_filter.mp hp).2
          dsimp only [α', WPHPPartialMatching.restrict] at hs
          by_contra hnot
          simp [hnot] at hs
        calc α'.dom.card ≤ S.card := Finset.card_le_card hdom_sub
          _ ≤ (Finset.univ : Finset { s // s ∈ (K.map clauseSet).toFinset }).card :=
              Finset.card_image_le
          _ = (K.map clauseSet).toFinset.card := by simp
          _ = 1 * cfgResClauseSpace K := by simp [cfgResClauseSpace]
    · refine ⟨⟨fun _ => none, fun h => by cases h⟩, ?_, by simp [WPHPPartialMatching.dom]⟩
      intro c hc
      obtain ⟨l, _, hlv⟩ := hsat c hc
      simp [wphpMatchingPA, hn] at hlv
  extend := by
    classical
    intro α c hc hns hrk
    have hn : 1 ≤ n := by omega
    rcases mem_fwphpCNF_cases hc with ⟨i, rfl⟩ | ⟨i₁, i₂, j, hlt, rfl⟩ | ⟨i, j₁, j₂, hlt, rfl⟩
    · -- Totality clause `wphpTotalityClause m n i`: `i` must be unmatched (`α.fn i = none`).
      have hi : α.fn i = none := by
        cases hval : α.fn i with
        | none => rfl
        | some j =>
            exfalso
            apply hns
            refine ⟨⟨wphpVar m n i j, true⟩,
              List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, ?_⟩
            dsimp only [wphpMatchingPA]
            simp only [hn, ↓reduceDIte, decodeWphpPigeon_wphpVar, decodeWphpHole_wphpVar, hval,
              decide_true]
      have himg_lt : α.img.card < (Finset.univ : Finset (Fin n)).card := by
        rw [α.img_card_eq_dom_card, Finset.card_univ, Fintype.card_fin]; exact hrk
      obtain ⟨j, _, hjnot⟩ := Finset.exists_mem_notMem_of_card_lt_card himg_lt
      have hfree : ∀ i' : Fin m, α.fn i' ≠ some j := by
        intro i' heq
        exact hjnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i', heq⟩⟩)
      refine ⟨α.insertPair i j hfree, wphpMatchingPA_ext_insertPair α i j hi hfree, ?_⟩
      refine ⟨⟨wphpVar m n i j, true⟩, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, ?_⟩
      dsimp only [wphpMatchingPA, WPHPPartialMatching.insertPair]
      simp only [hn, ↓reduceDIte, decodeWphpPigeon_wphpVar, decodeWphpHole_wphpVar, ↓reduceIte,
        decide_true]
    · -- Hole-injectivity clause `wphpInjectivityClause m n i₁ i₂ j` (`i₁ < i₂`).
      have hne : i₁ ≠ i₂ := fun heq => by subst heq; exact Nat.lt_irrefl _ hlt
      have hi₁ : α.fn i₁ = none := by
        cases hval : α.fn i₁ with
        | none => rfl
        | some j' =>
            exfalso; apply hns
            by_cases hj : j' = j
            · subst hj
              refine ⟨⟨wphpVar m n i₂ j', false⟩, ?_, ?_⟩
              · change (⟨wphpVar m n i₂ j', false⟩ : Lit (m * n)) ∈
                    [⟨wphpVar m n i₁ j', false⟩, ⟨wphpVar m n i₂ j', false⟩]
                simp
              dsimp only [wphpMatchingPA]
              simp only [hn, ↓reduceDIte, decodeWphpPigeon_wphpVar, decodeWphpHole_wphpVar]
              cases h2 : α.fn i₂ with
              | some j'' =>
                  have hne_j : j'' ≠ j' := fun heq => by subst heq; exact hne (α.inj hval h2)
                  simp [decide_eq_false hne_j]
              | none =>
                  have hex : ∃ i', α.fn i' = some j' := ⟨i₁, hval⟩
                  simp [hex]
            · refine ⟨⟨wphpVar m n i₁ j, false⟩, ?_, ?_⟩
              · change (⟨wphpVar m n i₁ j, false⟩ : Lit (m * n)) ∈
                    [⟨wphpVar m n i₁ j, false⟩, ⟨wphpVar m n i₂ j, false⟩]
                simp
              dsimp only [wphpMatchingPA]
              simp only [hn, ↓reduceDIte, decodeWphpPigeon_wphpVar, decodeWphpHole_wphpVar, hval,
                decide_eq_false hj]
      have hfree : ∀ i' : Fin m, α.fn i' ≠ some j := by
        intro i' hi'
        apply hns
        refine ⟨⟨wphpVar m n i₁ j, false⟩, ?_, ?_⟩
        · change (⟨wphpVar m n i₁ j, false⟩ : Lit (m * n)) ∈
              [⟨wphpVar m n i₁ j, false⟩, ⟨wphpVar m n i₂ j, false⟩]
          simp
        dsimp only [wphpMatchingPA]
        simp only [hn, ↓reduceDIte, decodeWphpPigeon_wphpVar, decodeWphpHole_wphpVar, hi₁]
        have hex : ∃ p', α.fn p' = some j := ⟨i', hi'⟩
        simp [hex]
      refine ⟨α.insertPair i₁ j hfree, wphpMatchingPA_ext_insertPair α i₁ j hi₁ hfree, ?_⟩
      refine ⟨⟨wphpVar m n i₂ j, false⟩, ?_, ?_⟩
      · change (⟨wphpVar m n i₂ j, false⟩ : Lit (m * n)) ∈
            [⟨wphpVar m n i₁ j, false⟩, ⟨wphpVar m n i₂ j, false⟩]
        simp
      dsimp only [wphpMatchingPA, WPHPPartialMatching.insertPair]
      simp only [hn, ↓reduceDIte, decodeWphpPigeon_wphpVar, decodeWphpHole_wphpVar,
        Ne.symm hne, ↓reduceIte]
      cases h2 : α.fn i₂ with
      | some j'' =>
          have hne_j : j'' ≠ j := fun heq => by subst heq; exact hfree i₂ h2
          simp [decide_eq_false hne_j]
      | none =>
          have hex : ∃ p' : Fin m, (if p' = i₁ then some j else α.fn p') = some j :=
            ⟨i₁, by simp⟩
          simp only [hex, ↓reduceIte]
    · -- Functionality clause `[¬x_{i, j₁}, ¬x_{i, j₂}]` (`j₁ < j₂`):
      -- since it is unsatisfied, pigeon `i` is unmatched and hole `j₁` is unoccupied.
      have hne_j : j₁ ≠ j₂ := fun heq => by subst heq; exact Nat.lt_irrefl _ hlt
      have hi : α.fn i = none := by
        cases hval : α.fn i with
        | none => rfl
        | some j' =>
            exfalso; apply hns
            by_cases hj1 : j' = j₁
            · have hne2 : j' ≠ j₂ := by rw [hj1]; exact hne_j
              refine ⟨⟨wphpVar m n i j₂, false⟩, by simp [fwphpFunctionalityClause], ?_⟩
              dsimp only [wphpMatchingPA]
              simp only [hn, ↓reduceDIte, decodeWphpPigeon_wphpVar, decodeWphpHole_wphpVar, hval,
                decide_eq_false hne2]
            · refine ⟨⟨wphpVar m n i j₁, false⟩, by simp [fwphpFunctionalityClause], ?_⟩
              dsimp only [wphpMatchingPA]
              simp only [hn, ↓reduceDIte, decodeWphpPigeon_wphpVar, decodeWphpHole_wphpVar, hval,
                decide_eq_false hj1]
      have hfree : ∀ i' : Fin m, α.fn i' ≠ some j₁ := by
        intro i' hi'
        apply hns
        refine ⟨⟨wphpVar m n i j₁, false⟩, by simp [fwphpFunctionalityClause], ?_⟩
        dsimp only [wphpMatchingPA]
        simp only [hn, ↓reduceDIte, decodeWphpPigeon_wphpVar, decodeWphpHole_wphpVar, hi]
        have hex : ∃ p', α.fn p' = some j₁ := ⟨i', hi'⟩
        simp [hex]
      refine ⟨α.insertPair i j₁ hfree, wphpMatchingPA_ext_insertPair α i j₁ hi hfree, ?_⟩
      refine ⟨⟨wphpVar m n i j₂, false⟩, by simp [fwphpFunctionalityClause], ?_⟩
      dsimp only [wphpMatchingPA, WPHPPartialMatching.insertPair]
      simp only [hn, ↓reduceDIte, decodeWphpPigeon_wphpVar, decodeWphpHole_wphpVar, ↓reduceIte,
        decide_eq_false hne_j]

/-- **BSG Theorem on Arbitrary-`m` Weak Pigeonhole Principles (`bsg_wphp_arbitrary_m_clause_space_lb`):**
for EVERY pigeon count `m : Nat` and hole count `n : Nat` (including `m = 2 ^ n` or larger),
every refutation of `fwphpCNF m n` — and hence also every refutation of `wphpCNF m n` — requires
Resolution clause space at least **`n + 1`** across `ABSRWResProof`, `ResConfigProof`, and
`ResSpaceProof`. -/
theorem bsg_wphp_arbitrary_m_clause_space_lb (m n : Nat) :
    (∀ π : ABSRWResProof (fwphpCNF m n), n + 1 ≤ π.clauseSpace) ∧
    (∀ π : ResConfigProof (fwphpCNF m n), n + 1 ≤ π.clauseSpace) ∧
    (∀ π : ResSpaceProof (fwphpCNF m n), n + 1 ≤ resClauseSpace π) ∧
    (∀ π : ABSRWResProof (wphpCNF m n), n + 1 ≤ π.clauseSpace) ∧
    (∀ π : ResConfigProof (wphpCNF m n), n + 1 ≤ π.clauseSpace) ∧
    (∀ π : ResSpaceProof (wphpCNF m n), n + 1 ≤ resClauseSpace π) := by
  let adv := fwphpMatchingAdversary m n
  have hf_ab : ∀ π : ABSRWResProof (fwphpCNF m n), n + 1 ≤ π.clauseSpace :=
    fun π => absrw_adversary_r1_clauseSpace_lb adv π
  have hf_rc := absrw_adversary_r1_resConfig_and_resSpace_lb adv
  have hw_ab : ∀ π : ABSRWResProof (wphpCNF m n), n + 1 ≤ π.clauseSpace := by
    intro π
    let πf : ABSRWResProof (fwphpCNF m n) :=
      absrwRes_mono_cnf (fun _ hc => mem_fwphpCNF_of_mem_wphpCNF hc) π
    exact hf_ab πf
  have hw_rc : ∀ π : ResConfigProof (wphpCNF m n), n + 1 ≤ π.clauseSpace := by
    intro π
    have h := hw_ab (resConfig_to_absrwRes π)
    rw [(resConfig_to_absrwRes_preserves π).1] at h
    exact h
  have hw_rs : ∀ π : ResSpaceProof (wphpCNF m n), n + 1 ≤ resClauseSpace π := by
    intro π
    let a := resSpace_to_absrwRes π
    exact le_trans (hw_ab a.1) a.2.1
  exact ⟨hf_ab, hf_rc.1, hf_rc.2, hw_ab, hw_rc, hw_rs⟩

private theorem memBool_iff_mem_bsg {α : Type} [DecidableEq α] (x : α) (xs : List α) :
    memBool x xs = true ↔ x ∈ xs := by
  dsimp only [memBool]
  rw [List.any_eq_true]
  constructor
  · rintro ⟨y, hy, hdec⟩
    exact (of_decide_eq_true hdec) ▸ hy
  · intro hx
    exact ⟨x, hx, decide_eq_true rfl⟩

private theorem dedupLits_map_inj {α β : Type} [DecidableEq α] [DecidableEq β]
    {g : α → β} (hg : Function.Injective g) :
    ∀ xs : List α, dedupLits (xs.map g) = (dedupLits xs).map g
  | [] => rfl
  | x :: xs => by
      have hmem : memBool (g x) (xs.map g) = memBool x xs := by
        cases hx : memBool x xs with
        | true =>
            have h1 : x ∈ xs := (memBool_iff_mem_bsg x xs).mp hx
            exact (memBool_iff_mem_bsg (g x) (xs.map g)).mpr (List.mem_map_of_mem h1)
        | false =>
            have h1 : x ∉ xs := fun h => by
              have ht := (memBool_iff_mem_bsg x xs).mpr h
              rw [ht] at hx; cases hx
            cases hm : memBool (g x) (xs.map g) with
            | false => rfl
            | true =>
                obtain ⟨y, hy, hyx⟩ := List.mem_map.mp ((memBool_iff_mem_bsg _ _).mp hm)
                exact absurd (hg hyx ▸ hy) h1
      rw [List.map_cons]
      change (if memBool (g x) (xs.map g) = true then dedupLits (xs.map g)
          else g x :: dedupLits (xs.map g)) =
        (if memBool x xs = true then dedupLits xs else x :: dedupLits xs).map g
      rw [hmem]
      cases memBool x xs with
      | true => simp [dedupLits_map_inj hg xs]
      | false => simp [dedupLits_map_inj hg xs]

private theorem mapLitVar_inj {A B : Nat} {f : Fin A → Fin B} (hf : Function.Injective f) :
    Function.Injective (mapLitVar f) := by
  intro ⟨v₁, s₁⟩ ⟨v₂, s₂⟩ h
  have hv := congrArg Lit.var h
  have hs := congrArg Lit.sign h
  dsimp only [mapLitVar] at hv hs
  obtain rfl := hf hv
  subst hs
  rfl

private theorem mapClauseVar_exactResolvent {A B : Nat} {f : Fin A → Fin B}
    (hf : Function.Injective f) (cL cR : Clause A) (v : Fin A) :
    mapClauseVar f (exactResolvent cL cR v) =
      exactResolvent (mapClauseVar f cL) (mapClauseVar f cR) (f v) := by
  have hml := mapLitVar_inj hf
  dsimp only [mapClauseVar, exactResolvent]
  rw [← dedupLits_map_inj hml]
  congr 1
  rw [List.map_append]
  congr 1
  · induction cL with
    | nil => rfl
    | cons l ls ih =>
        rw [List.map_cons, List.filter_cons, List.filter_cons]
        by_cases hl : l = ⟨v, true⟩
        · subst hl
          have hfl : mapLitVar f ⟨v, true⟩ = ⟨f v, true⟩ := rfl
          simp only [hfl, decide_eq_true_eq, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
            ↓reduceIte]
          exact ih
        · have hfl : mapLitVar f l ≠ ⟨f v, true⟩ := fun h =>
            hl (hml (by simpa [mapLitVar] using h))
          simp only [hl, hfl, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons]
          exact congrArg (mapLitVar f l :: ·) ih
  · induction cR with
    | nil => rfl
    | cons l ls ih =>
        rw [List.map_cons, List.filter_cons, List.filter_cons]
        by_cases hl : l = ⟨v, false⟩
        · subst hl
          have hfl : mapLitVar f ⟨v, false⟩ = ⟨f v, false⟩ := rfl
          simp only [hfl, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact ih
        · have hfl : mapLitVar f l ≠ ⟨f v, false⟩ := fun h =>
            hl (hml (by simpa [mapLitVar] using h))
          simp only [hl, hfl, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons]
          exact congrArg (mapLitVar f l :: ·) ih

/-- Lift an `ABSRWResStep A` along a variable map `f : Fin A → Fin B`. -/
def mapABSRWStepVar {A B : Nat} (f : Fin A → Fin B) : ABSRWResStep A → ABSRWResStep B
  | .download c keep => .download (mapClauseVar f c) keep
  | .resolve v iL iR keep => .resolve (f v) iL iR keep
  | .weaken i c keep => .weaken i (mapClauseVar f c) keep
  | .erase keep => .erase keep

private theorem mapClauseVar_getD {A B : Nat} (f : Fin A → Fin B) (cfg : List (Clause A))
    (k : Nat) :
    (cfg.map (mapClauseVar f)).getD k [] = mapClauseVar f (cfg.getD k []) := by
  cases h : cfg[k]? with
  | none =>
      have hk : cfg.length ≤ k := List.getElem?_eq_none_iff.mp h
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
      have hk' : (cfg.map (mapClauseVar f)).length ≤ k := by simpa using hk
      rw [List.getElem?_eq_none hk', h]
      rfl
  | some c =>
      have hlt : k < cfg.length := by
        by_contra hge
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h
        cases h
      have hlt' : k < (cfg.map (mapClauseVar f)).length := by simpa using hlt
      rw [bbGetD_eq_getElem _ hlt' [], bbGetD_eq_getElem _ hlt []]
      simp

private theorem mapABSRWStepVar_next {A B : Nat} {f : Fin A → Fin B} (hf : Function.Injective f)
    (cfg : List (Clause A)) (s : ABSRWResStep A) :
    (mapABSRWStepVar f s).next (cfg.map (mapClauseVar f)) = (s.next cfg).map (mapClauseVar f) := by
  cases s with
  | download c keep =>
      dsimp only [mapABSRWStepVar, ABSRWResStep.next]
      rw [List.map_append, List.map_singleton, List.map_map]
      congr 1
      apply List.map_congr_left
      intro k _
      exact mapClauseVar_getD f cfg k
  | resolve v iL iR keep =>
      dsimp only [mapABSRWStepVar, ABSRWResStep.next]
      rw [List.map_append, List.map_singleton, List.map_map]
      congr 1
      · apply List.map_congr_left
        intro k _
        exact mapClauseVar_getD f cfg k
      · rw [mapClauseVar_getD, mapClauseVar_getD, mapClauseVar_exactResolvent hf]
  | weaken i c keep =>
      dsimp only [mapABSRWStepVar, ABSRWResStep.next]
      rw [List.map_append, List.map_singleton, List.map_map]
      congr 1
      apply List.map_congr_left
      intro k _
      exact mapClauseVar_getD f cfg k
  | erase keep =>
      dsimp only [mapABSRWStepVar, ABSRWResStep.next]
      rw [List.map_map]
      apply List.map_congr_left
      intro k _
      exact mapClauseVar_getD f cfg k

/-- Lift an `ABSRWResProof cnf₁` along an injective variable map `f : Fin A → Fin B` into any
`cnf₂ : CNF B` containing `mapClauseVar f c` for every `c ∈ cnf₁`, without increasing clause space. -/
def mapABSRWProofVar {A B : Nat} {cnf₁ : CNF A} {cnf₂ : CNF B} {f : Fin A → Fin B}
    (hf : Function.Injective f) (hcnf : ∀ c ∈ cnf₁, mapClauseVar f c ∈ cnf₂)
    (π : ABSRWResProof cnf₁) : ABSRWResProof cnf₂ where
  steps := π.steps.map (mapABSRWStepVar f)
  valid := by
    have aux : ∀ (ss : List (ABSRWResStep A)) (cfg : List (Clause A)),
        absrwResValid cnf₁ cfg ss →
        absrwResValid cnf₂ (cfg.map (mapClauseVar f)) (ss.map (mapABSRWStepVar f)) := by
      intro ss
      induction ss with
      | nil => intro _ _; trivial
      | cons s ss ih =>
          intro cfg ⟨hs, hss⟩
          refine ⟨?_, ?_⟩
          · cases s with
            | download c keep =>
                exact ⟨hcnf c hs.1, hs.2.1, fun k hk => by simpa using hs.2.2 k hk⟩
            | resolve v iL iR keep =>
                rcases hs with ⟨hL, hR, hmL, hmR, hnd, hk⟩
                have hL' : iL < (cfg.map (mapClauseVar f)).length := by simpa using hL
                have hR' : iR < (cfg.map (mapClauseVar f)).length := by simpa using hR
                refine ⟨hL', hR', ?_, ?_, hnd, fun k hk' => by simpa using hk k hk'⟩
                · rw [List.getElem_map]
                  exact List.mem_map.mpr ⟨⟨v, true⟩, hmL, rfl⟩
                · rw [List.getElem_map]
                  exact List.mem_map.mpr ⟨⟨v, false⟩, hmR, rfl⟩
            | weaken i c keep =>
                rcases hs with ⟨hi, hsub, hnd, hk⟩
                have hi' : i < (cfg.map (mapClauseVar f)).length := by simpa using hi
                refine ⟨hi', ?_, hnd, fun k hk' => by simpa using hk k hk'⟩
                intro l hl
                simp only [List.getElem_map, mapClauseVar] at hl
                obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
                exact List.mem_map_of_mem (hsub l₀ hl₀)
            | erase keep =>
                exact ⟨hs.1, fun k hk => by simpa using hs.2 k hk⟩
          · rw [mapABSRWStepVar_next hf]
            exact ih (s.next cfg) hss
    simpa using aux π.steps [] π.valid
  derives_nil := by
    have hrun : ∀ (ss : List (ABSRWResStep A)) (cfg : List (Clause A)),
        absrwResRun (cfg.map (mapClauseVar f)) (ss.map (mapABSRWStepVar f)) =
          (absrwResRun cfg ss).map (mapClauseVar f) := by
      intro ss
      induction ss with
      | nil => intro _; rfl
      | cons s ss ih =>
          intro cfg
          simp only [List.map_cons, absrwResRun, mapABSRWStepVar_next hf, ih]
    have h0 := hrun π.steps []
    simp only [List.map_nil] at h0
    rw [h0]
    exact List.mem_map.mpr ⟨[], π.derives_nil, rfl⟩

/-- `mapABSRWProofVar` does not increase clause space. -/
theorem mapABSRWProofVar_clauseSpace_le {A B : Nat} {cnf₁ : CNF A} {cnf₂ : CNF B} {f : Fin A → Fin B}
    (hf : Function.Injective f) (hcnf : ∀ c ∈ cnf₁, mapClauseVar f c ∈ cnf₂)
    (π : ABSRWResProof cnf₁) :
    (mapABSRWProofVar hf hcnf π).clauseSpace ≤ π.clauseSpace := by
  dsimp only [ABSRWResProof.clauseSpace, mapABSRWProofVar]
  refine absrwTraceClauseSpace_le [] (π.steps.map (mapABSRWStepVar f)) ?_
  have htrace : ∀ (ss : List (ABSRWResStep A)) (cfg : List (Clause A)) (m' : List (Clause B)),
      m' ∈ absrwResTrace (cfg.map (mapClauseVar f)) (ss.map (mapABSRWStepVar f)) →
      ∃ m ∈ absrwResTrace cfg ss, m' = m.map (mapClauseVar f) := by
    intro ss
    induction ss with
    | nil =>
        intro cfg m' hm'
        obtain rfl := List.mem_singleton.mp hm'
        exact ⟨cfg, List.mem_cons_self, rfl⟩
    | cons s ss ih =>
        intro cfg m' hm'
        simp only [List.map_cons, absrwResTrace, List.mem_cons] at hm'
        rcases hm' with rfl | hrest
        · exact ⟨cfg, List.mem_cons_self, rfl⟩
        · rw [mapABSRWStepVar_next hf] at hrest
          obtain ⟨m, hm, rfl⟩ := ih (s.next cfg) m' hrest
          exact ⟨m, List.mem_cons_of_mem _ hm, rfl⟩
  intro m' hm'
  obtain ⟨m, hm, rfl⟩ := htrace π.steps [] m' hm'
  have hcs_m : cfgResClauseSpace (m.map (mapClauseVar f)) ≤ cfgResClauseSpace m := by
    classical
    dsimp only [cfgResClauseSpace]
    have hsub : ((m.map (mapClauseVar f)).map clauseSet).toFinset ⊆
        ((m.map clauseSet).toFinset).image
          (fun s : Finset (Lit A) => s.image (mapLitVar f)) := by
      intro s hs
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
      refine Finset.mem_image.mpr ⟨clauseSet c,
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩), ?_⟩
      ext l
      simp [clauseSet, mapClauseVar]
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  exact le_trans hcs_m (cfgResClauseSpace_le_absrw_clauseSpace π hm)

/-- **Matching Arbitrary-`m` `O(n)` (`≤ n + 2`) Clause-Space Upper Bound on `WPHP^m_n` and `FWPHP^m_n`
(`bsg_wphp_arbitrary_m_clause_space_ub`):**
whenever `n + 1 ≤ m`, both `wphpCNF m n` and `fwphpCNF m n` have `ABSRWResProof` refutations with
clause space at most `n + 2` (lifting `absrw_php_clauseSpace_ub n` along `wphpEmbedVar`), tightly
matching `n + 1 ≤ clauseSpace` for every pigeon count `m` (including `m = 2 ^ n`). -/
theorem bsg_wphp_arbitrary_m_clause_space_ub {m n : Nat} (hm : n + 1 ≤ m) :
    (∃ π : ABSRWResProof (wphpCNF m n), π.clauseSpace ≤ n + 2) ∧
    (∃ π : ABSRWResProof (fwphpCNF m n), π.clauseSpace ≤ n + 2) := by
  obtain ⟨p0, hp0⟩ := absrw_php_clauseSpace_ub n
  have hcnf : ∀ c ∈ phpCNF n, mapClauseVar (wphpEmbedVar hm) c ∈ wphpCNF m n := by
    intro c hc
    rw [← wphpSurplusCNF_succ_eq_phpCNF n] at hc
    exact mapClauseVar_mem_wphpSurplusCNF hm hc
  let hinj : Function.Injective (@wphpEmbedVar (n + 1) m n hm) :=
    fun _ _ h => wphpEmbedVar_inj hm h
  exact
    ⟨⟨mapABSRWProofVar hinj hcnf p0,
      le_trans (mapABSRWProofVar_clauseSpace_le hinj hcnf p0) hp0⟩,
     ⟨absrwRes_mono_cnf (fun _ hc => mem_fwphpCNF_of_mem_wphpCNF hc)
        (mapABSRWProofVar hinj hcnf p0),
      le_trans (mapABSRWProofVar_clauseSpace_le hinj hcnf p0) hp0⟩⟩

/-- **BSG `WPHP^m_n` `Θ(n)` Clause Space vs. Buss–Pitassi Subexponential/Poly Size
(`bsg_wphp_space_vs_buss_pitassi_size_contrast`):**
combines arbitrary-`m` `[n + 1, n + 2]` Resolution clause space on `wphpCNF m n` and `fwphpCNF m n`
with the Buss–Pitassi size upper bounds from `WeakPigeonholeSubexpResAtlas`:
1. In the subexponential regime (`4 ≤ n`, `2 ^ bpRadius n ≤ m`), both `wphpCNF m n` and `fwphpCNF m n`
   have `RegularResProof` size `≤ 2 ^ (6 * bpRadius n)` while still requiring `n + 1 ≤ clauseSpace`;
2. In the exponential-pigeon regime (`1 ≤ n`, `2 ^ n ≤ m`, e.g. `m = 2 ^ n`), `wphpCNF m n` has
   `RegularResProof` size `≤ 25 * m ^ 2` (polynomial in formula size) while ALL refutations of
   `wphpCNF m n` and `fwphpCNF m n` still require exact clause space `n + 1 ≤ clauseSpace ≤ n + 2`. -/
theorem bsg_wphp_space_vs_buss_pitassi_size_contrast :
    (∀ m n : Nat,
      (∀ π : ABSRWResProof (fwphpCNF m n), n + 1 ≤ π.clauseSpace) ∧
      (∀ π : ABSRWResProof (wphpCNF m n), n + 1 ≤ π.clauseSpace) ∧
      (∀ π : ResSpaceProof (wphpCNF m n), n + 1 ≤ resClauseSpace π)) ∧
    (∀ m n : Nat, 4 ≤ n → 2 ^ bpRadius n ≤ m →
      (∃ π : RegularResProof (wphpCNF m n), π.size ≤ 2 ^ (6 * bpRadius n)) ∧
      (∃ δ : DAGResProof (wphpCNF m n), δ.size ≤ 2 ^ (6 * bpRadius n)) ∧
      (∃ πf : RegularResProof (fwphpCNF m n), πf.size ≤ 2 ^ (6 * bpRadius n)) ∧
      (∀ π : ABSRWResProof (wphpCNF m n), n + 1 ≤ π.clauseSpace) ∧
      (∀ π : ABSRWResProof (fwphpCNF m n), n + 1 ≤ π.clauseSpace)) ∧
    (∀ m n : Nat, 1 ≤ n → 2 ^ n ≤ m →
      (∃ π : RegularResProof (wphpCNF m n), π.size ≤ 25 * m ^ 2) ∧
      (∃ π : ABSRWResProof (wphpCNF m n), π.clauseSpace ≤ n + 2) ∧
      (∃ π : ABSRWResProof (fwphpCNF m n), π.clauseSpace ≤ n + 2) ∧
      (∀ π : ABSRWResProof (wphpCNF m n), n + 1 ≤ π.clauseSpace) ∧
      (∀ π : ABSRWResProof (fwphpCNF m n), n + 1 ≤ π.clauseSpace)) := by
  refine ⟨fun m n => ?_, fun m n hn hm => ?_, fun m n hn hm => ?_⟩
  · have h := bsg_wphp_arbitrary_m_clause_space_lb m n
    exact ⟨h.1, h.2.2.2.1, h.2.2.2.2.2⟩
  · have hbp := pillar2_bp_subexp_ub_and_tradeoff.1 m n hn hm
    have hlb := bsg_wphp_arbitrary_m_clause_space_lb m n
    exact ⟨hbp.1, hbp.2.1, hbp.2.2, hlb.2.2.2.1, hlb.1⟩
  · have hpoly := pillar2_bp_subexp_ub_and_tradeoff.2.2.2.2.2 m n hn hm
    have hm1 : n + 1 ≤ m := by
      have hpow : n + 1 ≤ 2 ^ n := by
        clear * - hn
        induction n, hn using Nat.le_induction with
        | base => decide
        | succ k hk ih => rw [Nat.pow_succ]; omega
      exact le_trans hpow hm
    have hub := bsg_wphp_arbitrary_m_clause_space_ub hm1
    have hlb := bsg_wphp_arbitrary_m_clause_space_lb m n
    exact ⟨hpoly, hub.1, hub.2, hlb.2.2.2.1, hlb.1⟩

end PNP.BSGRandomKCNFSpaceAndWPHP
