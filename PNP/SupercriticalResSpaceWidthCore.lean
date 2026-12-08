/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Tactic
import PNP.RecycledXORCondensationCore
import PNP.BSNOptimalNOverLogNSeparation

/-!
# Supercritical Space-Width Trade-offs for Resolution (Berkholz–Nordström, `Theorem 1.1`)

Instantiates the hardness condensation lemma (`lemma_4_1_hardness_condensation`, `Lemma 4.1`) of
Berkholz & Nordström (*ICALP '16*, `doi:10.4230/LIPIcs.ICALP.2016.57`; *SIAM J. Comput. '20*,
`doi:10.1137/16M1109072`, `arXiv:1612.07162`) with `xorGadget 2`-substituted pebbling formulas
on the linear-size pyramid-tower DAGs `ptcPebDAG m`, whose clause space is `Ω(m / log m)` while
they stay refutable in width `6` (`bsn_optimal_sep_xor2`).

1. **Padded Base Formulas:** `paddedPeb N` re-indexes the pebbling formula on `ptcPebDAG m`,
   `m = ⌊N / 410004⌋ - 1`, onto exactly `N` variables (via the singleton matching
   `matchingBipartiteGraph`), keeping width `≤ 6`, width-`6` refutability, and the clause-space
   lower bound `pebSpaceBound N = m / (2 (log₂ m + 1)) - 4` (`paddedPeb_spec`).
2. **`Theorem 1.1` (`bn16_theorem_1_1`, `bn16_theorem_1_1_supercritical`,
   `bn16_theorem_1_1_little_o`):** For every `ε > 0` there are `n₀` and `δ > 0` such that for all
   `n ≥ n₀` and `6 ≤ ℓ ≤ n^{1/2 - ε}` there is an unsatisfiable `ℓ`-CNF `H` over `n` variables,
   refutable in width `ℓ`, such that every refutation `π` of width `w ≤ ℓ log₂ n` satisfies
   `pebSpaceBound ⌊n^{δ ℓ}⌋ ≤ 2^{w+1} (π.clauseSpace + 3) + w + 4`, and consequently every
   refutation of width `w ≤ α ℓ log₂ n` (for an explicit `α > 0`, hence every `w(n) = o(ℓ(n) log n)`)
   requires supercritical clause space `(n : ℝ) ^ (c * (ℓ : ℝ)) ≤ (π.clauseSpace : ℝ)` for an
   explicit constant `c > 0`.
3. **Supercritical vs. Linear Separation (`bn16_supercritical_vs_linear_separation`):** The same
   formulas are refutable in clause space `n + 2` once width is unrestricted
   (`every_unsat_cnf_refutable_in_linear_clause_space`), so the width-restricted trade-off above
   pushes clause space far beyond the universal linear upper bound — the *supercritical* regime.

## References
- C. Berkholz & J. Nordström (2016/2020), *Supercritical Space-Width Trade-offs for Resolution*,
  *ICALP '16* (`doi:10.4230/LIPIcs.ICALP.2016.57`), *SIAM J. Comput.* 49(1)
  (`doi:10.1137/16M1109072`).
-/

set_option autoImplicit false

namespace PNP.SupercriticalResSpaceWidthCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BlackboardProofSpaceCore
open PNP.ResolutionBlackboardSpaceCore
open PNP.PTCOmegaNOverLogNPebblingLB
open PNP.BSNSubstitutionPebblingCore
open PNP.BSNOptimalNOverLogNSeparation
open PNP.RecycledXORCondensationCore

/-! ## Section 1: Padded Pebbling Base Formulas -/

/-- Pebbling-DAG index `m = ⌊N / 410004⌋ - 1`, chosen so that the `xorGadget 2`-substituted
pebbling formula on `ptcPebDAG m` uses at most `N` variables. -/
def pebIndex (N : Nat) : Nat := N / 410004 - 1

/-- The base pebbling formula on `ptcPebDAG (pebIndex N)` has at most `N` variables. -/
theorem pebVars_le {N : Nat} (hN : 410004 ≤ N) :
    2 * (ptcPebDAG (pebIndex N)).numVerts ≤ N := by
  have h1 := ptcPebDAG_numVerts_le (pebIndex N)
  have h3 : pebIndex N + 1 = N / 410004 := by unfold pebIndex; omega
  rw [h3] at h1
  omega

/-- Clause-space lower bound `m / (2 (log₂ m + 1)) - 4` (with `m = pebIndex N`) inherited from the
`Ω(m / log m)` black–white pebbling price of `ptcPebDAG m`. -/
def pebSpaceBound (N : Nat) : Nat :=
  pebIndex N / (2 * (Nat.log 2 (pebIndex N) + 1)) - 4

/-- `pebSpaceBound N` is at least `(N / 410004 - 1) / (2 (log₂ N + 1)) - 4`, i.e. `Ω(N / log N)`. -/
theorem pebSpaceBound_ge (N : Nat) :
    (N / 410004 - 1) / (2 * (Nat.log 2 N + 1)) - 4 ≤ pebSpaceBound N := by
  have hm : pebIndex N ≤ N := by unfold pebIndex; omega
  have hlog : Nat.log 2 (pebIndex N) ≤ Nat.log 2 N := Nat.log_mono_right hm
  have hdiv : pebIndex N / (2 * (Nat.log 2 N + 1)) ≤ pebIndex N / (2 * (Nat.log 2 (pebIndex N) + 1)) :=
    Nat.div_le_div_left (by omega) (by omega)
  unfold pebSpaceBound
  exact Nat.sub_le_sub_right hdiv 4

/-- Padded pebbling formula over exactly `N` variables: the `xorGadget 2`-substituted pebbling
formula on `ptcPebDAG (pebIndex N)` embedded along the singleton matching. -/
noncomputable def paddedPeb (N : Nat) (hN : 410004 ≤ N) : CNF N :=
  xorifyCNF (pebSubstCNF (ptcPebDAG (pebIndex N)) (xorGadget 2))
    (matchingBipartiteGraph (pebVars_le hN))

/-- `paddedPeb N` is an unsatisfiable `6`-CNF, refutable in width `6`, every refutation of which
has clause space at least `pebSpaceBound N`. -/
theorem paddedPeb_spec (N : Nat) (hN : 410004 ≤ N) :
    (paddedPeb N hN).Unsatisfiable ∧ cnfWidth (paddedPeb N hN) ≤ 6 ∧
    (∃ π : ResConfigProof (paddedPeb N hN), π.maxWidth ≤ 6) ∧
    ∀ π : ResConfigProof (paddedPeb N hN), pebSpaceBound N ≤ π.clauseSpace := by
  obtain ⟨hw, hunsat, ⟨π₀, -, hπ₀w⟩, hsp, -⟩ := bsn_optimal_sep_xor2 (pebIndex N)
  refine ⟨xorifyCNF_unsat _ hunsat, ?_, ?_, fun π => ?_⟩
  · exact (xorifyCNF_width_le _ (matchingBipartiteGraph_deg_le (pebVars_le hN))).trans
      (by rw [Nat.one_mul]; exact hw)
  · obtain ⟨π, hπ⟩ := matching_width_lift (pebVars_le hN) _ π₀
    exact ⟨π, hπ.trans hπ₀w⟩
  · obtain ⟨π', hπ'⟩ := xorifyCNF_of_matching_space (pebVars_le hN) _ π
    have h := hsp π'
    have h2 : pebIndex N / (2 * (Nat.log 2 (pebIndex N) + 1)) ≤ π'.clauseSpace + 4 :=
      Nat.div_le_of_le_mul (by
        rw [show 2 * (Nat.log 2 (pebIndex N) + 1) * (π'.clauseSpace + 4) =
          2 * (π'.clauseSpace + 4) * (Nat.log 2 (pebIndex N) + 1) by ring]
        exact h)
    exact (Nat.sub_le_of_le_add h2).trans hπ'

/-! ## Section 2: Supercritical Trade-off (`Theorem 1.1`) -/

/-- **Berkholz–Nordström `Theorem 1.1` (exact finite form):** For every `ε > 0` there exist
`n₀ ≥ 1` and `δ > 0` such that for all `n ≥ n₀` and `6 ≤ ℓ ≤ n^{1/2 - ε}` there is an
unsatisfiable `ℓ`-CNF `H` over `n` variables, refutable in width `ℓ`, such that every
refutation `π` of width `w ≤ ℓ log₂ n` satisfies
`pebSpaceBound ⌊n^{δ ℓ}⌋ ≤ 2^{w+1} (π.clauseSpace + 3) + w + 4`. -/
theorem bn16_theorem_1_1 (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : Nat, 1 ≤ n₀ ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ (ℓ n : Nat), n₀ ≤ n → 6 ≤ ℓ → (ℓ : ℝ) ≤ (n : ℝ) ^ ((1 / 2 : ℝ) - ε) →
      ∃ H : CNF n, H.Unsatisfiable ∧ cnfWidth H ≤ ℓ ∧
        (∃ πw : ResConfigProof H, πw.maxWidth ≤ ℓ) ∧
        ∀ π : ResConfigProof H, π.maxWidth ≤ ℓ * Nat.log 2 n →
          pebSpaceBound (Nat.floor ((n : ℝ) ^ (δ * (ℓ : ℝ)))) ≤
            2 ^ (π.maxWidth + 1) * (π.clauseSpace + 3) + π.maxWidth + 4 := by
  obtain ⟨n₀, -, δ, hδ, hmain⟩ := lemma_4_1_hardness_condensation 6 (by norm_num) ε hε
  let B : Nat := Nat.ceil ((410005 : ℝ) ^ (1 / (6 * δ)))
  refine ⟨max n₀ (max B 1), le_max_of_le_right (le_max_right _ _), δ, hδ, fun ℓ n hn hℓ hℓn => ?_⟩
  have hBn : max B 1 ≤ n := (le_max_right n₀ _).trans hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right B 1).trans hBn
  have hnB : (410005 : ℝ) ^ (1 / (6 * δ)) ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left B 1).trans hBn)
  have hℓ6 : (6 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have h1 : (410005 : ℝ) ≤ (n : ℝ) ^ (6 * δ) := by
    calc (410005 : ℝ) = ((410005 : ℝ) ^ (1 / (6 * δ))) ^ (6 * δ) := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel (by positivity), Real.rpow_one]
      _ ≤ (n : ℝ) ^ (6 * δ) := Real.rpow_le_rpow (by positivity) hnB (by positivity)
  have h2 : (n : ℝ) ^ (6 * δ) ≤ (n : ℝ) ^ (δ * (ℓ : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by nlinarith)
  have hNbig : 410004 ≤ Nat.floor ((n : ℝ) ^ (δ * (ℓ : ℝ))) :=
    (by norm_num : 410004 ≤ 410005).trans (Nat.le_floor (by exact_mod_cast h1.trans h2))
  have hP := paddedPeb_spec _ hNbig
  obtain ⟨G, -, hunsat, hw, hπw, hsp⟩ := hmain ℓ n (pebSpaceBound (Nat.floor ((n : ℝ) ^ (δ * (ℓ : ℝ)))))
    (le_of_max_le_left hn) hℓ hℓn (paddedPeb _ hNbig) hP.1 hP.2.1 hP.2.2.1 hP.2.2.2
  exact ⟨xorifyCNF (paddedPeb _ hNbig) G, hunsat, hw, hπw, hsp⟩

/-! ## Section 3: Explicit `n^{Ω(ℓ)}` Asymptotic Form & Supercritical vs. Linear Separation -/

private theorem log2_succ_le_four_rpow_quarter {M : Nat} (hM : 1 ≤ M) :
    ((Nat.log 2 M + 1 : Nat) : ℝ) ≤ 4 * (M : ℝ) ^ (1 / 4 : ℝ) := by
  set m := Nat.log 2 M
  have hq : m / 4 + 1 ≤ 2 ^ (m / 4) := Nat.lt_two_pow_self
  have hm : m + 1 ≤ 4 * 2 ^ (m / 4) := by omega
  have hpow4 : (m + 1) ^ 4 ≤ 256 * M := by
    calc (m + 1) ^ 4 ≤ (4 * 2 ^ (m / 4)) ^ 4 := Nat.pow_le_pow_left hm 4
      _ = 256 * (2 ^ (m / 4)) ^ 4 := by ring
      _ = 256 * 2 ^ (m / 4 * 4) := by rw [← pow_mul]
      _ ≤ 256 * 2 ^ m := Nat.mul_le_mul_left 256 (Nat.pow_le_pow_right (by omega) (Nat.div_mul_le_self m 4))
      _ ≤ 256 * M := Nat.mul_le_mul_left 256 (Nat.pow_log_le_self 2 (by omega))
  have hr4 : (((m + 1 : Nat) : ℝ) ^ (4 : Nat)) ≤ (4 * (M : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : Nat) := by
    have hM0 : (0 : ℝ) ≤ (M : ℝ) := by positivity
    calc (((m + 1 : Nat) : ℝ) ^ (4 : Nat))
        ≤ 256 * (M : ℝ) := by exact_mod_cast hpow4
      _ = 4 ^ (4 : Nat) * (((M : ℝ) ^ (1 / 4 : ℝ)) ^ ((4 : Nat) : ℝ)) := by
            rw [← Real.rpow_mul hM0]; norm_num
      _ = (4 * (M : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : Nat) := by
            rw [Real.rpow_natCast, mul_pow]
  by_contra hlt
  push Not at hlt
  have hstrict : (4 * (M : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : Nat) < ((m + 1 : Nat) : ℝ) ^ (4 : Nat) :=
    pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
  linarith

private theorem nat_le_pebSpaceBound_mul (N : Nat) :
    N ≤ 410004 * (2 * (Nat.log 2 N + 1)) * (pebSpaceBound N + 6) := by
  set q := N / 410004
  set K := 2 * (Nat.log 2 N + 1)
  have hK : 2 ≤ K := by dsimp [K]; omega
  have hN_le : N ≤ 410004 * (q + 1) := by dsimp [q]; omega
  have hge := pebSpaceBound_ge N
  have hdiv : q - 1 < K * ((q - 1) / K + 1) := by
    have h1 := Nat.div_add_mod (q - 1) K
    have h2 := Nat.mod_lt (q - 1) (by omega : 0 < K)
    calc q - 1 = K * ((q - 1) / K) + (q - 1) % K := h1.symm
      _ < K * ((q - 1) / K) + K := Nat.add_lt_add_left h2 _
      _ = K * ((q - 1) / K + 1) := by ring
  have hp : (q - 1) / K ≤ pebSpaceBound N + 4 := by dsimp [q, K] at hge ⊢; omega
  have hq1 : q + 1 ≤ K * (pebSpaceBound N + 6) := by
    have h1 : q - 1 ≤ K * (pebSpaceBound N + 5) :=
      (Nat.le_of_lt hdiv).trans (Nat.mul_le_mul_left K (by omega))
    have h2 : q + 1 ≤ (q - 1) + 2 := by omega
    calc q + 1 ≤ K * (pebSpaceBound N + 5) + 2 := by omega
      _ ≤ K * (pebSpaceBound N + 5) + K := by omega
      _ = K * (pebSpaceBound N + 6) := by ring
  calc N ≤ 410004 * (q + 1) := hN_le
    _ ≤ 410004 * (K * (pebSpaceBound N + 6)) := Nat.mul_le_mul_left _ hq1
    _ = 410004 * K * (pebSpaceBound N + 6) := by ring

/-- **Berkholz–Nordström `Theorem 1.1` (explicit supercritical `n^{Ω(ℓ)}` form):**
For every `ε > 0`, there exist `n₀ ≥ 1`, `c > 0`, and `α > 0` such that for all `n ≥ n₀` and
`6 ≤ ℓ ≤ n^{1/2 - ε}`, there is an unsatisfiable `ℓ`-CNF `H` over `n` variables that is refutable
in width `ℓ` (and in linear clause space `n + 2` without width restriction), yet every refutation
`π` of width `(π.maxWidth : ℝ) ≤ α * (ℓ : ℝ) * (Nat.log 2 n : ℝ)` requires supercritical clause
space `(n : ℝ) ^ (c * (ℓ : ℝ)) ≤ (π.clauseSpace : ℝ)`. -/
theorem bn16_theorem_1_1_supercritical (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : Nat, 1 ≤ n₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ α : ℝ, 0 < α ∧
    ∀ (ℓ n : Nat), n₀ ≤ n → 6 ≤ ℓ → (ℓ : ℝ) ≤ (n : ℝ) ^ ((1 / 2 : ℝ) - ε) →
      ∃ H : CNF n, H.Unsatisfiable ∧ cnfWidth H ≤ ℓ ∧
        (∃ πs : ResConfigProof H, πs.clauseSpace ≤ n + 2) ∧
        (∃ πw : ResConfigProof H, πw.maxWidth ≤ ℓ) ∧
        ∀ π : ResConfigProof H,
          (π.maxWidth : ℝ) ≤ α * (ℓ : ℝ) * (Nat.log 2 n : ℝ) →
          (n : ℝ) ^ (c * (ℓ : ℝ)) ≤ (π.clauseSpace : ℝ) := by
  obtain ⟨n₀, hn₀, δ, hδ, hmain⟩ := bn16_theorem_1_1 ε hε
  let c : ℝ := δ / 4
  let α : ℝ := min (δ / 4) 1
  have hc : 0 < c := by positivity
  have hα : 0 < α := lt_min hc (by norm_num)
  let B : Nat := Nat.ceil ((183681792 : ℝ) ^ (1 / (6 * c)))
  refine ⟨max n₀ (max B 2), le_max_of_le_right (le_trans (by norm_num) (le_max_right _ _)),
    c, hc, α, hα, fun ℓ n hn hℓ hℓn => ?_⟩
  have hBn : max B 2 ≤ n := (le_max_right n₀ _).trans hn
  have hn2 : 2 ≤ n := (le_max_right B 2).trans hBn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hnB : (183681792 : ℝ) ^ (1 / (6 * c)) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left B 2).trans hBn)
  have hℓ6 : (6 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hncℓ : (183681792 : ℝ) ≤ (n : ℝ) ^ (c * (ℓ : ℝ)) := by
    calc (183681792 : ℝ) = ((183681792 : ℝ) ^ (1 / (6 * c))) ^ (6 * c) := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel (by positivity), Real.rpow_one]
      _ ≤ (n : ℝ) ^ (6 * c) := Real.rpow_le_rpow (by positivity) hnB (by positivity)
      _ ≤ (n : ℝ) ^ (c * (ℓ : ℝ)) := Real.rpow_le_rpow_of_exponent_le hn1 (by nlinarith)
  obtain ⟨H, hunsat, hw, hπw, hsp⟩ := hmain ℓ n (le_of_max_le_left hn) hℓ hℓn
  let πs := every_unsat_cnf_refutable_in_linear_clause_space hunsat
  refine ⟨H, hunsat, hw, ⟨πs.1, πs.2⟩, hπw, fun π hπw_bd => ?_⟩
  have hα_le1 : α ≤ 1 := min_le_right _ _
  have hα_lec : α ≤ c := min_le_left _ _
  have hπw_nat : π.maxWidth ≤ ℓ * Nat.log 2 n := by
    have h1 : (π.maxWidth : ℝ) ≤ (ℓ : ℝ) * (Nat.log 2 n : ℝ) :=
      hπw_bd.trans (by nlinarith [show (0 : ℝ) ≤ (ℓ : ℝ) * (Nat.log 2 n : ℝ) by positivity])
    exact_mod_cast h1
  have hfin := hsp π hπw_nat
  set X : ℝ := (n : ℝ) ^ (c * (ℓ : ℝ))
  have hX_ge : (183681792 : ℝ) ≤ X := hncℓ
  have hX_pos : 0 < X := by linarith
  have hndℓ : (n : ℝ) ^ (δ * (ℓ : ℝ)) = X ^ (4 : Nat) := by
    have h4 : δ * (ℓ : ℝ) = c * (ℓ : ℝ) * ((4 : Nat) : ℝ) := by dsimp [c]; ring
    rw [h4, Real.rpow_mul (by positivity), Real.rpow_natCast]
  set N : Nat := Nat.floor ((n : ℝ) ^ (δ * (ℓ : ℝ)))
  have hN_ge1 : 1 ≤ N := Nat.le_floor (by rw [hndℓ]; exact_mod_cast one_le_pow₀ (by linarith : (1 : ℝ) ≤ X))
  have hN_le : (N : ℝ) ≤ X ^ (4 : Nat) := by
    rw [← hndℓ]; exact Nat.floor_le (by positivity)
  have hN_ge_half : X ^ (4 : Nat) / 2 ≤ (N : ℝ) := by
    have hlt : X ^ (4 : Nat) < (N : ℝ) + 1 := by
      rw [← hndℓ]; exact Nat.lt_floor_add_one _
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
    linarith
  have hlogN : ((Nat.log 2 N + 1 : Nat) : ℝ) ≤ 4 * X := by
    calc ((Nat.log 2 N + 1 : Nat) : ℝ)
        ≤ 4 * (N : ℝ) ^ (1 / 4 : ℝ) := log2_succ_le_four_rpow_quarter hN_ge1
      _ ≤ 4 * (X ^ (4 : Nat)) ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hN_le (by norm_num)) (by norm_num)
      _ = 4 * X := by
            rw [← Real.rpow_natCast X 4, ← Real.rpow_mul (by positivity)]; norm_num
  have hpeb_lb : X ^ (4 : Nat) / 2 ≤ 410004 * (2 * (4 * X)) * ((pebSpaceBound N : ℝ) + 6) := by
    have hnat : (N : ℝ) ≤ 410004 * (2 * ((Nat.log 2 N + 1 : Nat) : ℝ)) * ((pebSpaceBound N : ℝ) + 6) := by
      exact_mod_cast nat_le_pebSpaceBound_mul N
    have hmul : 410004 * (2 * ((Nat.log 2 N + 1 : Nat) : ℝ)) * ((pebSpaceBound N : ℝ) + 6) ≤
        410004 * (2 * (4 * X)) * ((pebSpaceBound N : ℝ) + 6) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogN (by norm_num)) (by norm_num))
        (by positivity)
    exact hN_ge_half.trans (hnat.trans hmul)
  have h2w : ((2 ^ (π.maxWidth + 1) : Nat) : ℝ) ≤ 2 * X := by
    have hlog2 : ((2 ^ Nat.log 2 n : Nat) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hπw_c : (π.maxWidth : ℝ) ≤ c * (ℓ : ℝ) * (Nat.log 2 n : ℝ) :=
      hπw_bd.trans (by nlinarith [show (0 : ℝ) ≤ (ℓ : ℝ) * (Nat.log 2 n : ℝ) by positivity])
    have hpow : (2 : ℝ) ^ (π.maxWidth : ℝ) ≤ X := by
      calc (2 : ℝ) ^ (π.maxWidth : ℝ)
          ≤ (2 : ℝ) ^ ((Nat.log 2 n : ℝ) * (c * (ℓ : ℝ))) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = ((2 : ℝ) ^ (Nat.log 2 n : ℝ)) ^ (c * (ℓ : ℝ)) := by
              rw [Real.rpow_mul (by norm_num)]
        _ ≤ (n : ℝ) ^ (c * (ℓ : ℝ)) := by
              rw [Real.rpow_natCast]
              exact Real.rpow_le_rpow (by positivity) (by simpa using hlog2) (by positivity)
    calc ((2 ^ (π.maxWidth + 1) : Nat) : ℝ)
        = 2 * ((2 : ℝ) ^ (π.maxWidth : ℝ)) := by
            rw [Real.rpow_natCast]; push_cast; rw [pow_succ]; ring
      _ ≤ 2 * X := by linarith
  have hw_le_2w : π.maxWidth + 10 ≤ 2 ^ (π.maxWidth + 1) * 10 := by
    have hlt : π.maxWidth + 1 < 2 ^ (π.maxWidth + 1) := Nat.lt_two_pow_self
    omega
  have hpeb_ub : (pebSpaceBound N : ℝ) + 6 ≤ 2 * X * ((π.clauseSpace : ℝ) + 13) := by
    have hnat : pebSpaceBound N + 6 ≤ 2 ^ (π.maxWidth + 1) * (π.clauseSpace + 13) := by
      have : pebSpaceBound N + 6 ≤ 2 ^ (π.maxWidth + 1) * (π.clauseSpace + 3) + (π.maxWidth + 10) := by
        omega
      calc pebSpaceBound N + 6
          ≤ 2 ^ (π.maxWidth + 1) * (π.clauseSpace + 3) + 2 ^ (π.maxWidth + 1) * 10 := by omega
        _ = 2 ^ (π.maxWidth + 1) * (π.clauseSpace + 13) := by ring
    have hr : (pebSpaceBound N : ℝ) + 6 ≤ ((2 ^ (π.maxWidth + 1) : Nat) : ℝ) * ((π.clauseSpace : ℝ) + 13) := by
      exact_mod_cast hnat
    exact hr.trans (mul_le_mul_of_nonneg_right h2w (by positivity))
  have hcomb : X ^ (4 : Nat) / 2 ≤ 410004 * (2 * (4 * X)) * (2 * X * ((π.clauseSpace : ℝ) + 13)) :=
    hpeb_lb.trans (mul_le_mul_of_nonneg_left hpeb_ub (by positivity))
  have hX2 : 0 < X ^ (2 : Nat) := by positivity
  have hsimp : X ^ (2 : Nat) ≤ 13120128 * ((π.clauseSpace : ℝ) + 13) := by
    nlinarith [show X ^ (4 : Nat) = X ^ (2 : Nat) * X ^ (2 : Nat) by ring]
  have h14 : 13120128 * (14 * X) ≤ X ^ (2 : Nat) := by
    have hmul : 183681792 * X ≤ X * X := mul_le_mul_of_nonneg_right hX_ge (by positivity)
    linarith [show 13120128 * (14 * X) = 183681792 * X by ring, show X ^ (2 : Nat) = X * X by ring]
  linarith

/-- **Berkholz–Nordström `Theorem 1.1` (`o(ℓ(n) log n)` sequence form):**
For any `ε > 0`, any width schedule `ℓ : Nat → Nat` with `6 ≤ ℓ n ≤ n^{1/2 - ε}` eventually, and
any sub-threshold width bound `w : Nat → Nat` with `w(n) = o(ℓ(n) log₂ n)`, there exist `N₀` and
`c > 0` such that for all `n ≥ N₀`, there is an unsatisfiable `ℓ n`-CNF `H` over `n` variables
refutable in width `ℓ n` (and in linear clause space `n + 2` without width restriction), yet every
refutation of width `≤ w n` requires supercritical clause space `(n : ℝ) ^ (c * (ℓ n : ℝ))`. -/
theorem bn16_theorem_1_1_little_o (ε : ℝ) (hε : 0 < ε) (ℓ w : Nat → Nat)
    (hℓ_bound : ∃ n_init : Nat, ∀ n ≥ n_init,
      6 ≤ ℓ n ∧ (ℓ n : ℝ) ≤ (n : ℝ) ^ ((1 / 2 : ℝ) - ε))
    (hw_little_o : ∀ α : ℝ, 0 < α →
      ∃ n_w : Nat, ∀ n ≥ n_w, (w n : ℝ) ≤ α * (ℓ n : ℝ) * (Nat.log 2 n : ℝ)) :
    ∃ N₀ : Nat, ∃ c : ℝ, 0 < c ∧
    ∀ n ≥ N₀,
      ∃ H : CNF n, H.Unsatisfiable ∧ cnfWidth H ≤ ℓ n ∧
        (∃ πs : ResConfigProof H, πs.clauseSpace ≤ n + 2) ∧
        (∃ πw : ResConfigProof H, πw.maxWidth ≤ ℓ n) ∧
        ∀ π : ResConfigProof H, π.maxWidth ≤ w n →
          (n : ℝ) ^ (c * (ℓ n : ℝ)) ≤ (π.clauseSpace : ℝ) := by
  obtain ⟨n₀, -, c, hc, α, hα, hmain⟩ := bn16_theorem_1_1_supercritical ε hε
  obtain ⟨n_init, hℓ⟩ := hℓ_bound
  obtain ⟨n_w, hw⟩ := hw_little_o α hα
  refine ⟨max n₀ (max n_init n_w), c, hc, fun n hn => ?_⟩
  have hℓn := hℓ n ((le_max_left n_init n_w).trans ((le_max_right n₀ _).trans hn))
  have hwn := hw n ((le_max_right n_init n_w).trans ((le_max_right n₀ _).trans hn))
  obtain ⟨H, hunsat, hcnfW, hπs, hπw, hsp⟩ :=
    hmain (ℓ n) n ((le_max_left n₀ _).trans hn) hℓn.1 hℓn.2
  exact ⟨H, hunsat, hcnfW, hπs, hπw, fun π hπw_le =>
    hsp π ((by exact_mod_cast hπw_le : (π.maxWidth : ℝ) ≤ (w n : ℝ)).trans hwn)⟩

/-- **Supercritical vs. Linear Separation:** the `Theorem 1.1` formulas `H` over `n` variables are
refutable in clause space `n + 2` once width is unrestricted
(`every_unsat_cnf_refutable_in_linear_clause_space`) and refutable in width `ℓ`, yet every
refutation of width `w ≤ ℓ log₂ n` obeys the supercritical trade-off
`pebSpaceBound ⌊n^{δ ℓ}⌋ ≤ 2^{w+1} (π.clauseSpace + 3) + w + 4`. -/
theorem bn16_supercritical_vs_linear_separation (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : Nat, 1 ≤ n₀ ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ (ℓ n : Nat), n₀ ≤ n → 6 ≤ ℓ → (ℓ : ℝ) ≤ (n : ℝ) ^ ((1 / 2 : ℝ) - ε) →
      ∃ H : CNF n, H.Unsatisfiable ∧ cnfWidth H ≤ ℓ ∧
        (∃ πs : ResConfigProof H, πs.clauseSpace ≤ n + 2) ∧
        (∃ πw : ResConfigProof H, πw.maxWidth ≤ ℓ) ∧
        ∀ π : ResConfigProof H, π.maxWidth ≤ ℓ * Nat.log 2 n →
          pebSpaceBound (Nat.floor ((n : ℝ) ^ (δ * (ℓ : ℝ)))) ≤
            2 ^ (π.maxWidth + 1) * (π.clauseSpace + 3) + π.maxWidth + 4 := by
  obtain ⟨n₀, hn₀, δ, hδ, hmain⟩ := bn16_theorem_1_1 ε hε
  refine ⟨n₀, hn₀, δ, hδ, fun ℓ n hn hℓ hℓn => ?_⟩
  obtain ⟨H, hunsat, hw, hπw, hsp⟩ := hmain ℓ n hn hℓ hℓn
  let πs := every_unsat_cnf_refutable_in_linear_clause_space hunsat
  exact ⟨H, hunsat, hw, ⟨πs.1, πs.2⟩, hπw, hsp⟩

end PNP.SupercriticalResSpaceWidthCore
