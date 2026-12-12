/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.CommunicationComplexityClassesCore
import PNP.CHHS23PointLineCRTProtocolCore
import PNP.CHHS23Gamma2AndEqOracleSeparationTheorem
import PNP.HadamardSchurGamma2ApproxDegCore
import PNP.Tomon25BlockyDegeneracyCore
import PNP.Tomon25SpectralGamma2LBCore

/-!
# Optimal `Theorem 1.5` (`PLZp` / `PL`) and `CHHS23` `Ω(2^{n/6})` Separation Upgrade

This module formalizes Section 1.2 (`Theorem 1.5`) of István Tomon, *"Factorization norms and
Zarankiewicz problems"*, `arXiv:2502.18429v2` (`https://doi.org/10.48550/arXiv.2502.18429`),
and uses it to upgrade the `CHHS23` factorization-norm separations (`n^{1/8}` / `2^{n/32}` /
`2^{n/24}`) directly to the tight `Ω(2^{n/6})` (and `Ω(2^{n/4})` for `IIP_t`) exponent bounds:

1. **Point–Line `C₄`-Freeness, Exact Degeneracy, & `[TOMON25-E3]` Repair (`Section 1`):**
   - Proves `plPred_isFourCycleFree` (unconditionally for all `q, p`) and
     `plZpPred_isFourCycleFree` (for prime `p` and `q ≤ p`), paired with the finite composite
     counterexample `tomon25_plZp_composite_not_c4free` (`PLZp(4, 6)` has a `C₄`).
   - Proves `plZpPred_dgc_eq` (`dgc (PLZp(q, p)) = q`) and the exact `[TOMON25-E3]` peeling bound
     `plPred_dgc_le_min_sqrt` (`dgc (PL(q, p)) ≤ min q (Nat.sqrt p)`), together with
     `plPred_boolNNZ_eq_sum`, `plPred_boolNNZ_ge_half` (`2 q² ≤ p`), and the exact witness
     `tomon25_e3_p10_11_witness` showing `P(10, 11)` has only `127 < 275 = q² p / 4` one-entries
     and `dgc ≤ 3 < 10`.
   - Proves **`Theorem 1.5`**: `γ₂(PLZp(q, p)) = Θ(√q)` (`p` prime, `1 ≤ q ≤ p`) and
     `γ₂(PL(q, p)) = Θ(min (√q, p^{1/4}))` (`1 ≤ q`, `2 ≤ p`) using `q₀ = min q (Nat.sqrt (p / 2))`.
2. **Direct `CHHS23` Optimal `Ω(2^{n/6})` Upgrade (`Section 2`):**
   - Upgrades `CHHS23Gamma2AndEqOracleSeparationTheorem.theorem3Family` (`#L1712`) from
     `γ₂(theorem3Family.fn n)^32 > 2^n` to **`γ₂(theorem3Family.fn n)^6 > 2^n / 2^{114}`**
     for all `n ≥ 133` (`theorem3_gamma2Norm_pow6_gt`), while preserving
     `theorem3_in_corpcc : InCoRPcc theorem3Family` (`O(log n)`).
   - Tightens `Corollary 6` (`γ̃₂^{1/3} ≤ O(n^{12})` vs. `γ₂ = Ω(2^{n/6})`), **`Corollaries 7–8`**
     (`UP^{eq} ≥ (n - 114)/12` and `D^{eq} ≥ (n - 114)/10`), and **`Corollary 10`** (`IIP_t(2^n)`
     for `t ≥ 3, n ≥ 4` upgraded to **`γ₂^4 > 2^n / 2^{79}`** and `γ₂^6 > 2^n / 2^{119}` via
     `q = Nat.sqrt (p / 2)` inside `PL(q, p) ↪ IIP_3 ↪ IIP_t`).

## References

- István Tomon (2025), *Factorization norms and Zarankiewicz problems*, `arXiv:2502.18429v2`,
  `https://doi.org/10.48550/arXiv.2502.18429`.
- Tsun-Ming Cheung, Hamed Hatami, Kaave Hosseini, and Morgan Shirley (2023), *Separation of the
  Factorization Norm and Randomized Communication Complexity*, *38th CCC*, LIPIcs 264:1:1–1:16,
  `https://doi.org/10.4230/LIPIcs.CCC.2023.1`.
-/

set_option autoImplicit false

namespace PNP.Tomon25CHHS23OptimalUpgradeTheorem

open scoped BigOperators
open PNP.CommunicationComplexityClassesCore (HasCoRPCost InCoRPcc InBPPcc hasCoRP_to_hasBPP)
open PNP.CHHS23PointLineCRTProtocolCore (PLIdx plCoord one_le_plCoord plCoord_le
  plCoord_injective plPred plZpPred boolMat plPred_eq_true_iff plZpPred_eq_true_iff iipPred
  plToIIP3Alice plToIIP3Bob pl_embed_iip3 iip3ToIIP iip3_embed_iip_ge3 crtPrimeBits
  HasDeqCost HasUPeqCost hasDeqCost_to_hasUPeqCost finBoolToNat finBoolToNat_lt padBoolFn)
open PNP.CHHS23Gamma2AndEqOracleSeparationTheorem (gamma2Norm_nonneg gamma2Norm_submatrix_le
  gamma2Norm_hasUPeqCost_le hasBPPCost_approxGamma2Norm_le theorem3Family
  theorem3_hasCoRPCost theorem3_in_corpcc corollary10_iip_ge3_separation)
open PNP.HadamardSchurGamma2ApproxDegCore (gamma2Norm)
open PNP.Tomon25BlockyDegeneracyCore (boolRowDeg boolColDeg boolNNZ avgDeg subRowDeg subColDeg
  IsFourCycleFree isFourCycleFree_submatrix IsDegenerate dgc dgc_le_of_isDegenerate
  boolNNZ_eq_sum_rowDeg claim2_1_gamma2_le_two_sqrt_dgc)
open PNP.Tomon25SpectralGamma2LBCore (lemma3_2_c4free_avgDeg_gamma2_lb
  thm1_4_c4free_gamma2_theta_sqrt_dgc)

/-! ## Section 1: Point–Line `C₄`-Freeness, `[TOMON25-E3]`, & `Theorem 1.5` -/

section PointLineAndTheorem15

/-- Integer point–line incidence matrix `PL(q, p)` (`plPred q p`) is `C₄`-free for all `q, p`. -/
theorem plPred_isFourCycleFree (q p : ℕ) : IsFourCycleFree (plPred q p) := by
  intro a₁ a₂ b₁ b₂ ha hb ⟨h11, h12, h21, h22⟩
  rw [plPred_eq_true_iff] at h11 h12 h21 h22
  have h11z : (plCoord a₁.1 : ℤ) * (plCoord b₁.1 : ℤ) + (a₁.2.val : ℤ) = (b₁.2.val : ℤ) := by
    exact_mod_cast h11
  have h12z : (plCoord a₁.1 : ℤ) * (plCoord b₂.1 : ℤ) + (a₁.2.val : ℤ) = (b₂.2.val : ℤ) := by
    exact_mod_cast h12
  have h21z : (plCoord a₂.1 : ℤ) * (plCoord b₁.1 : ℤ) + (a₂.2.val : ℤ) = (b₁.2.val : ℤ) := by
    exact_mod_cast h21
  have h22z : (plCoord a₂.1 : ℤ) * (plCoord b₂.1 : ℤ) + (a₂.2.val : ℤ) = (b₂.2.val : ℤ) := by
    exact_mod_cast h22
  have hmul : ((plCoord a₁.1 : ℤ) - (plCoord a₂.1 : ℤ)) *
      ((plCoord b₁.1 : ℤ) - (plCoord b₂.1 : ℤ)) = 0 := by
    linarith [show ((plCoord a₁.1 : ℤ) - (plCoord a₂.1 : ℤ)) *
        ((plCoord b₁.1 : ℤ) - (plCoord b₂.1 : ℤ)) =
        ((plCoord a₁.1 : ℤ) * (plCoord b₁.1 : ℤ) + (a₁.2.val : ℤ) -
          ((plCoord a₁.1 : ℤ) * (plCoord b₂.1 : ℤ) + (a₁.2.val : ℤ))) -
        ((plCoord a₂.1 : ℤ) * (plCoord b₁.1 : ℤ) + (a₂.2.val : ℤ) -
          ((plCoord a₂.1 : ℤ) * (plCoord b₂.1 : ℤ) + (a₂.2.val : ℤ))) by ring]
  rcases mul_eq_zero.mp hmul with hx | hy
  · have hx_eq : plCoord a₁.1 = plCoord a₂.1 := by omega
    have ha1 : a₁.1 = a₂.1 := plCoord_injective q hx_eq
    have ha2 : a₁.2 = a₂.2 := Fin.ext (by rw [ha1] at h11; omega)
    exact ha (Prod.ext ha1 ha2)
  · have hy_eq : plCoord b₁.1 = plCoord b₂.1 := by omega
    have hb1 : b₁.1 = b₂.1 := plCoord_injective q hy_eq
    have hb2 : b₁.2 = b₂.2 := Fin.ext (by rw [hb1] at h11; omega)
    exact hb (Prod.ext hb1 hb2)

/- Equality `(u : ZMod p) = (v : ZMod p)` implies `u = v` whenever `1 ≤ u, v ≤ p`. -/
private theorem eq_of_zmod_eq_of_one_le_le {p u v : ℕ} (hp : 0 < p) (hu1 : 1 ≤ u) (hup : u ≤ p)
    (hv1 : 1 ≤ v) (hvp : v ≤ p) (hmod : (u : ZMod p) = (v : ZMod p)) : u = v := by
  have hm : u % p = v % p := by
    have := (ZMod.natCast_eq_natCast_iff u v p).mp hmod
    simpa [Nat.ModEq] using this
  rcases lt_or_eq_of_le hup with hu_lt | rfl
  · rcases lt_or_eq_of_le hvp with hv_lt | rfl
    · rwa [Nat.mod_eq_of_lt hu_lt, Nat.mod_eq_of_lt hv_lt] at hm
    · rw [Nat.mod_eq_of_lt hu_lt, Nat.mod_self] at hm
      omega
  · rcases lt_or_eq_of_le hvp with hv_lt | rfl
    · rw [Nat.mod_self, Nat.mod_eq_of_lt hv_lt] at hm
      omega
    · rfl

/-- Modular point–line incidence matrix `PLZp(q, p)` (`plZpPred q p`) is `C₄`-free whenever `p`
is prime and `q ≤ p`. -/
theorem plZpPred_isFourCycleFree {q p : ℕ} (hp : p.Prime) (hqp : q ≤ p) :
    IsFourCycleFree (plZpPred q p) := by
  have : Fact p.Prime := ⟨hp⟩
  intro a₁ a₂ b₁ b₂ ha hb ⟨h11, h12, h21, h22⟩
  rw [plZpPred_eq_true_iff] at h11 h12 h21 h22
  have hz : ∀ (a b : PLIdx q p),
      (plCoord a.1 * plCoord b.1 + a.2.val) % p = b.2.val →
      ((plCoord a.1 : ZMod p) * (plCoord b.1 : ZMod p) + (a.2.val : ZMod p) =
        (b.2.val : ZMod p)) := by
    intro a b hmod
    have := (ZMod.natCast_eq_natCast_iff (plCoord a.1 * plCoord b.1 + a.2.val) b.2.val p).mpr
      (by simpa only [Nat.ModEq, Nat.mod_eq_of_lt b.2.isLt] using hmod)
    simpa only [Nat.cast_add, Nat.cast_mul] using this
  have h11z := hz a₁ b₁ h11
  have h12z := hz a₁ b₂ h12
  have h21z := hz a₂ b₁ h21
  have h22z := hz a₂ b₂ h22
  have hmul : ((plCoord a₁.1 : ZMod p) - (plCoord a₂.1 : ZMod p)) *
      ((plCoord b₁.1 : ZMod p) - (plCoord b₂.1 : ZMod p)) = 0 := by
    calc ((plCoord a₁.1 : ZMod p) - (plCoord a₂.1 : ZMod p)) *
          ((plCoord b₁.1 : ZMod p) - (plCoord b₂.1 : ZMod p))
        = ((plCoord a₁.1 : ZMod p) * (plCoord b₁.1 : ZMod p) + (a₁.2.val : ZMod p) -
            ((plCoord a₁.1 : ZMod p) * (plCoord b₂.1 : ZMod p) + (a₁.2.val : ZMod p))) -
          ((plCoord a₂.1 : ZMod p) * (plCoord b₁.1 : ZMod p) + (a₂.2.val : ZMod p) -
            ((plCoord a₂.1 : ZMod p) * (plCoord b₂.1 : ZMod p) + (a₂.2.val : ZMod p))) := by
            ring
      _ = ((b₁.2.val : ZMod p) - (b₂.2.val : ZMod p)) -
            ((b₁.2.val : ZMod p) - (b₂.2.val : ZMod p)) := by rw [h11z, h12z, h21z, h22z]
      _ = 0 := sub_self _
  rcases mul_eq_zero.mp hmul with hx | hy
  · have hxz : (plCoord a₁.1 : ZMod p) = (plCoord a₂.1 : ZMod p) := sub_eq_zero.mp hx
    have hx_eq : plCoord a₁.1 = plCoord a₂.1 :=
      eq_of_zmod_eq_of_one_le_le hp.pos (one_le_plCoord a₁.1) ((plCoord_le a₁.1).trans hqp)
        (one_le_plCoord a₂.1) ((plCoord_le a₂.1).trans hqp) hxz
    have ha1 : a₁.1 = a₂.1 := plCoord_injective q hx_eq
    have h2z : (a₁.2.val : ZMod p) = (a₂.2.val : ZMod p) := by
      rw [ha1] at h11z
      calc (a₁.2.val : ZMod p) = (b₁.2.val : ZMod p) -
              (plCoord a₂.1 : ZMod p) * (plCoord b₁.1 : ZMod p) := eq_sub_of_add_eq' h11z
        _ = (a₂.2.val : ZMod p) := (eq_sub_of_add_eq' h21z).symm
    have hmod2 : a₁.2.val % p = a₂.2.val % p := (ZMod.natCast_eq_natCast_iff _ _ p).mp h2z
    rw [Nat.mod_eq_of_lt a₁.2.isLt, Nat.mod_eq_of_lt a₂.2.isLt] at hmod2
    exact ha (Prod.ext ha1 (Fin.ext hmod2))
  · have hyz : (plCoord b₁.1 : ZMod p) = (plCoord b₂.1 : ZMod p) := sub_eq_zero.mp hy
    have hy_eq : plCoord b₁.1 = plCoord b₂.1 :=
      eq_of_zmod_eq_of_one_le_le hp.pos (one_le_plCoord b₁.1) ((plCoord_le b₁.1).trans hqp)
        (one_le_plCoord b₂.1) ((plCoord_le b₂.1).trans hqp) hyz
    have hb1 : b₁.1 = b₂.1 := plCoord_injective q hy_eq
    have h2z : (b₁.2.val : ZMod p) = (b₂.2.val : ZMod p) := by
      rw [← h11z, ← h12z, hb1]
    have hmod2 : b₁.2.val % p = b₂.2.val % p := (ZMod.natCast_eq_natCast_iff _ _ p).mp h2z
    rw [Nat.mod_eq_of_lt b₁.2.isLt, Nat.mod_eq_of_lt b₂.2.isLt] at hmod2
    exact hb (Prod.ext hb1 (Fin.ext hmod2))

/-- **Composite Modulus Negative Control (`PLZp(4, 6)`):**
Primality `p.Prime` is sharp for `plZpPred_isFourCycleFree`: when `p = 6` and `q = 4`, rows
`(1, 2), (3, 0)` and columns `(0, 4), (3, 4)` form a `2 × 2` all-ones submatrix (`x = 2, 4`
intersect `y = 1, 4` at `y' = 4 mod 6`). -/
theorem tomon25_plZp_composite_not_c4free : ¬ IsFourCycleFree (plZpPred 4 6) := by
  intro hc4
  exact hc4 (⟨1, by decide⟩, ⟨2, by decide⟩) (⟨3, by decide⟩, ⟨0, by decide⟩)
    (⟨0, by decide⟩, ⟨4, by decide⟩) (⟨3, by decide⟩, ⟨4, by decide⟩)
    (by decide) (by decide) (by decide)

/-- Every row of `PLZp(q, p)` has degree exactly `q` whenever `1 ≤ p`. -/
theorem plZpPred_rowDeg {q p : ℕ} (hp : 1 ≤ p) (a : PLIdx q p) :
    boolRowDeg (plZpPred q p) a = q := by
  dsimp only [boolRowDeg]
  refine (Finset.card_bij (fun b _ => b.1) (fun _ _ => Finset.mem_univ _)
    (fun b₁ hb₁ b₂ hb₂ heq => ?_) (fun y _ => ?_)).trans (Finset.card_fin q)
  · have h1 := (plZpPred_eq_true_iff q p a b₁).mp (Finset.mem_filter.mp hb₁).2
    have h2 := (plZpPred_eq_true_iff q p a b₂).mp (Finset.mem_filter.mp hb₂).2
    rw [heq] at h1
    exact Prod.ext heq (Fin.ext (h1.symm.trans h2))
  · let y' : Fin p := ⟨(plCoord a.1 * plCoord y + a.2.val) % p, Nat.mod_lt _ hp⟩
    refine ⟨(y, y'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rw [plZpPred_eq_true_iff]

/-- Every column of `PLZp(q, p)` has degree exactly `q` whenever `1 ≤ p`. -/
theorem plZpPred_colDeg {q p : ℕ} (hp : 1 ≤ p) (b : PLIdx q p) :
    boolColDeg (plZpPred q p) b = q := by
  dsimp only [boolColDeg]
  refine (Finset.card_bij (fun a _ => a.1) (fun _ _ => Finset.mem_univ _)
    (fun a₁ ha₁ a₂ ha₂ heq => ?_) (fun x _ => ?_)).trans (Finset.card_fin q)
  · have h1 := (plZpPred_eq_true_iff q p a₁ b).mp (Finset.mem_filter.mp ha₁).2
    have h2 := (plZpPred_eq_true_iff q p a₂ b).mp (Finset.mem_filter.mp ha₂).2
    rw [heq] at h1
    have hmod : (plCoord a₂.1 * plCoord b.1 + a₁.2.val) % p =
        (plCoord a₂.1 * plCoord b.1 + a₂.2.val) % p := h1.trans h2.symm
    have heq_sub : a₁.2.val % p = a₂.2.val % p := by
      have hm : Nat.ModEq p (plCoord a₂.1 * plCoord b.1 + a₁.2.val)
          (plCoord a₂.1 * plCoord b.1 + a₂.2.val) := hmod
      exact Nat.ModEq.add_left_cancel' (plCoord a₂.1 * plCoord b.1) hm
    rw [Nat.mod_eq_of_lt a₁.2.isLt, Nat.mod_eq_of_lt a₂.2.isLt] at heq_sub
    exact Prod.ext heq (Fin.ext heq_sub)
  · let r := (plCoord x * plCoord b.1) % p
    have hr_lt : r < p := Nat.mod_lt _ hp
    let x' : Fin p := ⟨(b.2.val + p - r) % p, Nat.mod_lt _ hp⟩
    refine ⟨(x, x'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rw [plZpPred_eq_true_iff]
    have hx' : x'.val = (b.2.val + (p - r)) % p := by
      dsimp only [x']; congr 1; omega
    calc (plCoord x * plCoord b.1 + x'.val) % p
        = (r + (b.2.val + (p - r)) % p % p) % p := by rw [hx', Nat.add_mod]
      _ = (r % p + (b.2.val + (p - r)) % p) % p := by
          rw [Nat.mod_mod, Nat.mod_eq_of_lt hr_lt]
      _ = (r + (b.2.val + (p - r))) % p := (Nat.add_mod r (b.2.val + (p - r)) p).symm
      _ = (b.2.val + p) % p := by congr 1; omega
      _ = b.2.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt b.2.isLt]

/-- Exact degeneracy of `PLZp(q, p)`: `dgc (plZpPred q p) = q` for all `p ≥ 1`, `q ≥ 1`. -/
theorem plZpPred_dgc_eq {q p : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    dgc (plZpPred q p) = q := by
  have hle : dgc (plZpPred q p) ≤ q := by
    refine dgc_le_of_isDegenerate fun A B ⟨a, ha⟩ _ => Or.inl ⟨a, ha, ?_⟩
    exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ B))).trans
      (plZpPred_rowDeg hp a).le
  have hge : q ≤ dgc (plZpPred q p) := by
    have := (Tomon25BlockyDegeneracyCore.isDegenerate_dgc (plZpPred q p))
      Finset.univ Finset.univ
      ⟨(⟨0, hq⟩, ⟨0, hp⟩), Finset.mem_univ _⟩
      ⟨(⟨0, hq⟩, ⟨0, hp⟩), Finset.mem_univ _⟩
    rcases this with ⟨a, _, ha⟩ | ⟨b, _, hb⟩
    · have heq : subRowDeg (plZpPred q p) Finset.univ a = boolRowDeg (plZpPred q p) a := rfl
      rw [heq, plZpPred_rowDeg hp a] at ha
      exact ha
    · have heq : subColDeg (plZpPred q p) Finset.univ b = boolColDeg (plZpPred q p) b := rfl
      rw [heq, plZpPred_colDeg hp b] at hb
      exact hb
  omega

/-- Every row of `PL(q, p)` has degree at most `q`. -/
theorem plPred_rowDeg_le (q p : ℕ) (a : PLIdx q p) :
    boolRowDeg (plPred q p) a ≤ q := by
  dsimp only [boolRowDeg]
  refine (Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
    (fun b₁ hb₁ b₂ hb₂ heq => ?_)).trans (by simp)
  rw [Finset.mem_coe, Finset.mem_filter] at hb₁ hb₂
  have h1 := (plPred_eq_true_iff q p a b₁).mp hb₁.2
  have h2 := (plPred_eq_true_iff q p a b₂).mp hb₂.2
  rw [heq] at h1
  exact Prod.ext heq (Fin.ext (h1.symm.trans h2))

/-- **`[TOMON25-E3]` Degeneracy Peeling Bound:**
For all `q, p : ℕ`, `dgc (plPred q p) ≤ min q (Nat.sqrt p)` (every submatrix either has a row
with `x > √p`, forcing all neighbors to satisfy `y ≤ √p`, or all rows have `x ≤ √p`, forcing
every column to have degree `≤ √p`). -/
theorem plPred_dgc_le_min_sqrt (q p : ℕ) :
    dgc (plPred q p) ≤ min q (Nat.sqrt p) := by
  refine le_min ?_ ?_
  · refine dgc_le_of_isDegenerate fun A B ⟨a, ha⟩ _ => Or.inl ⟨a, ha, ?_⟩
    exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ B))).trans
      (plPred_rowDeg_le q p a)
  · refine dgc_le_of_isDegenerate fun A B hA hB => ?_
    let s := Nat.sqrt p
    by_cases hbig : ∃ a ∈ A, s + 1 ≤ plCoord a.1
    · obtain ⟨a, ha, hax⟩ := hbig
      refine Or.inl ⟨a, ha, ?_⟩
      dsimp only [subRowDeg]
      have hsub : (B.filter fun b => plPred q p a b = true) ⊆
          Finset.univ.filter fun b : PLIdx q p =>
            plCoord b.1 ≤ s ∧ b.2.val = plCoord a.1 * plCoord b.1 + a.2.val := by
        intro b hb
        rw [Finset.mem_filter] at hb
        have heq := (plPred_eq_true_iff q p a b).mp hb.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, ?_, heq.symm⟩
        by_contra hgt
        have hby : s + 1 ≤ plCoord b.1 := by omega
        have hsq : p < (s + 1) * (s + 1) := by
          have := Nat.lt_succ_sqrt p
          simpa only [s, sq] using this
        have hltp : b.2.val < p := b.2.isLt
        have hmul : (s + 1) * (s + 1) ≤ plCoord a.1 * plCoord b.1 := Nat.mul_le_mul hax hby
        omega
      let img := (B.filter fun b => plPred q p a b = true).image (fun b : PLIdx q p => plCoord b.1)
      have himg_eq : img.card = (B.filter fun b => plPred q p a b = true).card := by
        refine Finset.card_image_of_injOn fun b₁ hb₁ b₂ hb₂ heq => ?_
        have hb1' := hsub hb₁
        have hb2' := hsub hb₂
        rw [Finset.mem_filter] at hb1' hb2'
        have h1 : b₁.1 = b₂.1 := plCoord_injective q heq
        have h2 : b₁.2 = b₂.2 := Fin.ext (by rw [hb1'.2.2, hb2'.2.2, heq])
        exact Prod.ext h1 h2
      have himg_sub : img ⊆ (Finset.Icc 1 s) := by
        intro c hc
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hc
        have hb' := hsub hb
        rw [Finset.mem_filter] at hb'
        exact Finset.mem_Icc.mpr ⟨one_le_plCoord b.1, hb'.2.1⟩
      rw [← himg_eq]
      exact (Finset.card_le_card himg_sub).trans (by simp [s])
    · push Not at hbig
      obtain ⟨b, hb⟩ := hB
      refine Or.inr ⟨b, hb, ?_⟩
      dsimp only [subColDeg]
      have hsub : (A.filter fun a => plPred q p a b = true) ⊆
          Finset.univ.filter fun a : PLIdx q p =>
            plCoord a.1 ≤ s ∧ plCoord a.1 * plCoord b.1 + a.2.val = b.2.val := by
        intro a ha
        rw [Finset.mem_filter] at ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, Nat.lt_succ_iff.mp (hbig a ha.1),
          (plPred_eq_true_iff q p a b).mp ha.2⟩
      let img := (A.filter fun a => plPred q p a b = true).image (fun a : PLIdx q p => plCoord a.1)
      have himg_eq : img.card = (A.filter fun a => plPred q p a b = true).card := by
        refine Finset.card_image_of_injOn fun a₁ ha₁ a₂ ha₂ heq => ?_
        have ha1' := hsub ha₁
        have ha2' := hsub ha₂
        rw [Finset.mem_filter] at ha1' ha2'
        have h1 : a₁.1 = a₂.1 := plCoord_injective q heq
        have h2 : a₁.2 = a₂.2 := Fin.ext (by
          have ha1e := ha1'.2.2
          have ha2e := ha2'.2.2
          rw [heq] at ha1e
          omega)
        exact Prod.ext h1 h2
      have himg_sub : img ⊆ (Finset.Icc 1 s) := by
        intro c hc
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
        have ha' := hsub ha
        rw [Finset.mem_filter] at ha'
        exact Finset.mem_Icc.mpr ⟨one_le_plCoord a.1, ha'.2.1⟩
      rw [← himg_eq]
      exact (Finset.card_le_card himg_sub).trans (by simp [s])

/-- Closed-form edge count of `PL(q, p)`:
`boolNNZ (plPred q p) = ∑ x ∈ range q, ∑ y ∈ range q, (p - (x + 1) * (y + 1))`. -/
theorem plPred_boolNNZ_eq_sum (q p : ℕ) :
    boolNNZ (plPred q p) =
      ∑ x ∈ Finset.range q, ∑ y ∈ Finset.range q, (p - (x + 1) * (y + 1)) := by
  have h1 : boolNNZ (plPred q p) =
      ∑ x : Fin q, ∑ y : Fin q, (p - plCoord x * plCoord y) := by
    rw [boolNNZ_eq_sum_rowDeg]
    have hrow : ∀ a : PLIdx q p, boolRowDeg (plPred q p) a =
        ∑ y : Fin q, if plCoord a.1 * plCoord y + a.2.val < p then 1 else 0 := by
      intro a
      dsimp only [boolRowDeg]
      have hcard_eq : (Finset.univ.filter fun b : PLIdx q p => plPred q p a b = true).card =
          (Finset.univ.filter fun y : Fin q => plCoord a.1 * plCoord y + a.2.val < p).card := by
        refine Finset.card_bij (fun b _ => b.1) (fun b hb => ?_) (fun b₁ hb₁ b₂ hb₂ heq => ?_)
          (fun y hy => ?_)
        · rw [Finset.mem_filter] at hb ⊢
          have hbe := (plPred_eq_true_iff q p a b).mp hb.2
          exact ⟨Finset.mem_univ _, hbe.symm ▸ b.2.isLt⟩
        · rw [Finset.mem_filter] at hb₁ hb₂
          have h1 := (plPred_eq_true_iff q p a b₁).mp hb₁.2
          have h2 := (plPred_eq_true_iff q p a b₂).mp hb₂.2
          rw [heq] at h1
          exact Prod.ext heq (Fin.ext (h1.symm.trans h2))
        · have hy' := (Finset.mem_filter.mp hy).2
          refine ⟨(y, ⟨plCoord a.1 * plCoord y + a.2.val, hy'⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (plPred_eq_true_iff _ _ _ _).mpr rfl⟩, rfl⟩
      rw [hcard_eq]
      exact Finset.card_filter (fun y : Fin q => plCoord a.1 * plCoord y + a.2.val < p)
        Finset.univ
    simp_rw [hrow, Fintype.sum_prod_type]
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    set c := plCoord x * plCoord y
    have hcard_x' : (∑ x' : Fin p, if c + x'.val < p then (1 : ℕ) else 0) = p - c := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      refine (Finset.card_bij (fun (x' : Fin p) _ => x'.val)
        (fun x' hx' => Finset.mem_range.mpr (by
          have := (Finset.mem_filter.mp hx').2
          omega))
        (fun _ _ _ _ h => Fin.ext h)
        (fun k hk => by
          have hk_lt : k < p - c := Finset.mem_range.mp hk
          have hk_p : k < p := by omega
          have hk_sum : c + k < p := by omega
          exact ⟨⟨k, hk_p⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_sum⟩, rfl⟩)).trans
        (Finset.card_range (p - c))
    exact hcard_x'
  rw [h1, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  rfl

/-- **`[TOMON25-E3]` Exact Density Bound (`2 q² ≤ p`):**
Whenever `2 * q ^ 2 ≤ p`, `q ^ 2 * p ≤ 2 * boolNNZ (plPred q p)` (hence average degree `≥ q / 2`). -/
theorem plPred_boolNNZ_ge_half {q p : ℕ} (hq2p : 2 * q ^ 2 ≤ p) :
    q ^ 2 * p ≤ 2 * boolNNZ (plPred q p) := by
  rw [plPred_boolNNZ_eq_sum, Finset.mul_sum]
  have hterm : ∀ x ∈ Finset.range q, ∀ y ∈ Finset.range q,
      p ≤ 2 * (p - (x + 1) * (y + 1)) := by
    intro x hx y hy
    have hx_le : x + 1 ≤ q := Finset.mem_range.mp hx
    have hy_le : y + 1 ≤ q := Finset.mem_range.mp hy
    have hmul : (x + 1) * (y + 1) ≤ q ^ 2 := by
      calc (x + 1) * (y + 1) ≤ q * q := Nat.mul_le_mul hx_le hy_le
        _ = q ^ 2 := by ring
    omega
  calc q ^ 2 * p = ∑ _x ∈ Finset.range q, ∑ _y ∈ Finset.range q, p := by
        simp [Finset.sum_const, Finset.card_range]; ring
    _ ≤ ∑ x ∈ Finset.range q, ∑ y ∈ Finset.range q, 2 * (p - (x + 1) * (y + 1)) :=
        Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hterm x hx y hy
    _ = ∑ x ∈ Finset.range q, 2 * ∑ y ∈ Finset.range q, (p - (x + 1) * (y + 1)) := by
        refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm

/-- **`[TOMON25-E3]` Concrete Witness `P(10, 11)`:**
Demonstrates why Tomon's claim `nnz(P(q, p)) ≥ q² p / 4` (for `q ≤ √p`) fails even at `q = 10, p = 11`:
`boolNNZ (plPred 10 11) = 127 < 275 = 10² * 11 / 4`, and `dgc (plPred 10 11) ≤ 3 < 10`. -/
theorem tomon25_e3_p10_11_witness :
    boolNNZ (plPred 10 11) = 127 ∧
    boolNNZ (plPred 10 11) < 10 ^ 2 * 11 / 4 ∧
    dgc (plPred 10 11) ≤ 3 := by
  have h127 : boolNNZ (plPred 10 11) = 127 := by
    rw [plPred_boolNNZ_eq_sum]
    decide
  have hlt : boolNNZ (plPred 10 11) < 10 ^ 2 * 11 / 4 := by omega
  have hdgc : dgc (plPred 10 11) ≤ 3 := by
    have h := plPred_dgc_le_min_sqrt 10 11
    have hs : Nat.sqrt 11 = 3 := by
      have hs1 : 3 ≤ Nat.sqrt 11 := Nat.le_sqrt.mpr (by decide)
      have hs2 : Nat.sqrt 11 < 4 := Nat.sqrt_lt'.mpr (by decide)
      omega
    omega
  exact ⟨h127, hlt, hdgc⟩

/-- Lower bound `γ₂(PL(q, p)) ≥ √q / 500000` whenever `1 ≤ q` and `2 * q ^ 2 ≤ p`. -/
theorem plPred_gamma2Norm_half_lb {q p : ℕ} (hq1 : 1 ≤ q) (hq2p : 2 * q ^ 2 ≤ p) :
    Real.sqrt q / 500000 ≤ gamma2Norm (boolMat (plPred q p)) := by
  have hp1 : 1 ≤ p := by nlinarith
  have : Nonempty (PLIdx q p) := ⟨(⟨0, hq1⟩, ⟨0, hp1⟩)⟩
  have havg : (q : ℝ) / 2 ≤ avgDeg (plPred q p) := by
    dsimp only [avgDeg]
    have hcard : (Fintype.card (PLIdx q p) : ℝ) = (q : ℝ) * (p : ℝ) := by
      simp [PLIdx, Fintype.card_prod]
    rw [hcard]
    have hqp_pos : (0 : ℝ) < (q : ℝ) * (p : ℝ) := by positivity
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have hnnz : (q : ℝ) ^ 2 * (p : ℝ) ≤ 2 * (boolNNZ (plPred q p) : ℝ) := by
      exact_mod_cast plPred_boolNNZ_ge_half hq2p
    nlinarith
  have hlb := lemma3_2_c4free_avgDeg_gamma2_lb (plPred_isFourCycleFree q p)
    (by positivity : (0 : ℝ) < (q : ℝ) / 2) havg
  have hcmp : Real.sqrt q / 500000 ≤ Real.sqrt ((q : ℝ) / 2) / 350000 := by
    have h1 : Real.sqrt ((q : ℝ) * 350000 ^ 2) ≤ Real.sqrt (((q : ℝ) / 2) * 500000 ^ 2) := by
      refine Real.sqrt_le_sqrt ?_
      have hq_nn : (0 : ℝ) ≤ q := Nat.cast_nonneg q
      linarith
    have h2 : Real.sqrt q * 350000 ≤ Real.sqrt ((q : ℝ) / 2) * 500000 := by
      simpa only [Real.sqrt_mul (Nat.cast_nonneg q),
        Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (q : ℝ) / 2),
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 350000),
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 500000)] using h1
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    exact h2
  exact hcmp.trans hlb

/-- **Theorem 1.5 (Part 1: `γ₂(PLZp(q, p)) = Θ(√q)` for prime `p`, `1 ≤ q ≤ p`):** -/
theorem thm1_5_plZp_optimal_gamma2 {q p : ℕ} (hp : p.Prime) (hq : 1 ≤ q) (hqp : q ≤ p) :
    Real.sqrt q / 350000 ≤ gamma2Norm (boolMat (plZpPred q p)) ∧
      gamma2Norm (boolMat (plZpPred q p)) ≤ 2 * Real.sqrt q := by
  have h14 := thm1_4_c4free_gamma2_theta_sqrt_dgc (plZpPred_isFourCycleFree hp hqp)
  rwa [plZpPred_dgc_eq hp.pos hq] at h14

/-- **Theorem 1.5 (Part 2, `[TOMON25-E3]` Repaired: `γ₂(PL(q, p)) = Θ(min (√q, p^{1/4}))`):**
Uses `q₀ = min q (Nat.sqrt (p / 2))` and the peeling upper bound `plPred_dgc_le_min_sqrt` for all
`1 ≤ q` and `2 ≤ p`. -/
theorem thm1_5_pl_optimal_gamma2 {q p : ℕ} (hq : 1 ≤ q) (hp : 2 ≤ p) :
    min (Real.sqrt q) (Real.sqrt (Real.sqrt p)) / 1000000 ≤ gamma2Norm (boolMat (plPred q p)) ∧
      gamma2Norm (boolMat (plPred q p)) ≤ 2 * min (Real.sqrt q) (Real.sqrt (Real.sqrt p)) := by
  constructor
  · let q₀ := min q (Nat.sqrt (p / 2))
    have hq0_le_q : q₀ ≤ q := min_le_left _ _
    have hsqrt_pos : 1 ≤ Nat.sqrt (p / 2) := by
      have : 1 ≤ p / 2 := by omega
      exact (Nat.le_sqrt.mpr (by omega))
    have hq0_ge1 : 1 ≤ q₀ := le_min hq hsqrt_pos
    have hq0_2 : 2 * q₀ ^ 2 ≤ p := by
      have hsq : q₀ ^ 2 ≤ Nat.sqrt (p / 2) ^ 2 := Nat.pow_le_pow_left (min_le_right _ _) 2
      have hsq2 : Nat.sqrt (p / 2) ^ 2 ≤ p / 2 := by
        simpa [sq] using Nat.sqrt_le (p / 2)
      omega
    let emb : PLIdx q₀ p → PLIdx q p := fun a => (Fin.castLE hq0_le_q a.1, a.2)
    have hsubmat : (boolMat (plPred q p)).submatrix emb emb = boolMat (plPred q₀ p) := by
      ext a b; rfl
    have hsub_le : gamma2Norm (boolMat (plPred q₀ p)) ≤ gamma2Norm (boolMat (plPred q p)) := by
      rw [← hsubmat]
      exact gamma2Norm_submatrix_le _ emb emb
    have hlb0 := plPred_gamma2Norm_half_lb hq0_ge1 hq0_2
    have hcmp : min (Real.sqrt q) (Real.sqrt (Real.sqrt p)) / 2 ≤ Real.sqrt q₀ := by
      by_cases hle : q ≤ Nat.sqrt (p / 2)
      · have hq0_eq : q₀ = q := min_eq_left hle
        rw [hq0_eq]
        have hm : min (Real.sqrt q) (Real.sqrt (Real.sqrt p)) ≤ Real.sqrt q := min_le_left _ _
        linarith [Real.sqrt_nonneg q]
      · push Not at hle
        have hq0_eq : q₀ = Nat.sqrt (p / 2) := min_eq_right hle.le
        have hlt_p2 : p / 2 < (q₀ + 1) ^ 2 := by
          rw [hq0_eq]; simpa [sq] using Nat.lt_succ_sqrt (p / 2)
        have hp_lt_nat : p < 2 * (q₀ + 1) ^ 2 := by omega
        have hp_lt_q0 : (p : ℝ) ≤ 8 * (q₀ : ℝ) ^ 2 := by
          have hq1_le : q₀ + 1 ≤ 2 * q₀ := by omega
          have hp_lt_nat2 : p ≤ 8 * q₀ ^ 2 := by
            have := Nat.pow_le_pow_left hq1_le 2
            nlinarith
          exact_mod_cast hp_lt_nat2
        have hp4_le : (Real.sqrt (Real.sqrt p) / 2) ^ 4 ≤ (Real.sqrt q₀) ^ 4 := by
          have h1 : (Real.sqrt (Real.sqrt p) / 2) ^ 4 = (p : ℝ) / 16 := by
            have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
            have hs1 : Real.sqrt (Real.sqrt p) ^ 2 = Real.sqrt p :=
              Real.sq_sqrt (Real.sqrt_nonneg _)
            calc (Real.sqrt (Real.sqrt p) / 2) ^ 4
                = ((Real.sqrt (Real.sqrt p) ^ 2) ^ 2) / 16 := by ring
              _ = (Real.sqrt p) ^ 2 / 16 := by rw [hs1]
              _ = (p : ℝ) / 16 := by rw [Real.sq_sqrt hp0]
          have h2 : (Real.sqrt q₀) ^ 4 = (q₀ : ℝ) ^ 2 := by
            calc (Real.sqrt q₀) ^ 4 = (Real.sqrt q₀ ^ 2) ^ 2 := by ring
              _ = (q₀ : ℝ) ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]
          rw [h1, h2]
          linarith
        have hpow_le : Real.sqrt (Real.sqrt p) / 2 ≤ Real.sqrt q₀ := by
          by_contra hgt
          push Not at hgt
          have hp4 := pow_lt_pow_left₀ hgt (Real.sqrt_nonneg _) (by decide : 4 ≠ 0)
          linarith
        have hm : min (Real.sqrt q) (Real.sqrt (Real.sqrt p)) / 2 ≤
            Real.sqrt (Real.sqrt p) / 2 := by
          have := min_le_right (Real.sqrt q) (Real.sqrt (Real.sqrt p))
          linarith
        exact hm.trans hpow_le
    calc min (Real.sqrt q) (Real.sqrt (Real.sqrt p)) / 1000000
        = (min (Real.sqrt q) (Real.sqrt (Real.sqrt p)) / 2) / 500000 := by ring
      _ ≤ Real.sqrt q₀ / 500000 := div_le_div_of_nonneg_right hcmp (by norm_num)
      _ ≤ gamma2Norm (boolMat (plPred q₀ p)) := hlb0
      _ ≤ gamma2Norm (boolMat (plPred q p)) := hsub_le
  · have hup := claim2_1_gamma2_le_two_sqrt_dgc (plPred q p)
    have hdgc := plPred_dgc_le_min_sqrt q p
    have hdgc_q : Real.sqrt (dgc (plPred q p) : ℝ) ≤ Real.sqrt q :=
      Real.sqrt_le_sqrt (by exact_mod_cast (hdgc.trans (min_le_left _ _)))
    have hdgc_p : Real.sqrt (dgc (plPred q p) : ℝ) ≤ Real.sqrt (Real.sqrt p) := by
      have hsq : (dgc (plPred q p) : ℝ) ≤ Real.sqrt p := by
        have h1 : dgc (plPred q p) ≤ Nat.sqrt p := hdgc.trans (min_le_right _ _)
        have h2 : (dgc (plPred q p) : ℝ) ≤ (Nat.sqrt p : ℝ) := by exact_mod_cast h1
        have h3 : (Nat.sqrt p : ℝ) ≤ Real.sqrt p := by
          refine Real.le_sqrt_of_sq_le ?_
          exact_mod_cast (by simpa [sq] using Nat.sqrt_le p : Nat.sqrt p ^ 2 ≤ p)
        exact h2.trans h3
      exact Real.sqrt_le_sqrt hsq
    have hm : Real.sqrt (dgc (plPred q p) : ℝ) ≤ min (Real.sqrt q) (Real.sqrt (Real.sqrt p)) :=
      le_min hdgc_q hdgc_p
    linarith

end PointLineAndTheorem15

/-! ## Section 2: Direct `CHHS23` Optimal `Ω(2^{n/6})` Separation Upgrade -/

section CHHS23OptimalUpgrade

/- Private structural mirrors of `CHHS23Gamma2AndEqOracleSeparationTheorem`'s `theorem3Family`
internal parameters, enabling kernel-defeq unfolding of `theorem3Family.fn n` by `rfl`. -/
private noncomputable def myThm3Prime (n : ℕ) : ℕ :=
  if _hn : 133 ≤ n then
    let k := (2 * n - 1) / 3
    Nat.find (Nat.exists_prime_lt_and_le_two_mul (2 ^ (k - 1)) (Nat.two_pow_pos _).ne')
  else 2

private theorem myThm3Prime_spec {n : ℕ} (hn : 133 ≤ n) :
    let p := myThm3Prime n
    let k := (2 * n - 1) / 3
    p.Prime ∧ 2 ^ (k - 1) < p ∧ p ≤ 2 ^ k := by
  dsimp only [myThm3Prime]
  rw [dite_eq_left_of_eq_true (eq_true hn)]
  set k := (2 * n - 1) / 3
  have hk_pos : 1 ≤ k := by omega
  have hs := Nat.find_spec (Nat.exists_prime_lt_and_le_two_mul (2 ^ (k - 1)) (Nat.two_pow_pos _).ne')
  refine ⟨hs.1, hs.2.1, ?_⟩
  calc Nat.find _ ≤ 2 * 2 ^ (k - 1) := hs.2.2
    _ = 2 ^ k := by
      conv_rhs => rw [show k = k - 1 + 1 by omega, pow_succ]
      ring

private noncomputable def myThm3Q (n : ℕ) : ℕ :=
  Nat.sqrt (myThm3Prime n)

private theorem myThm3_q_bounds {n : ℕ} (hn : 133 ≤ n) :
    1 ≤ myThm3Q n ∧ myThm3Q n ^ 2 ≤ myThm3Prime n ∧
      myThm3Q n * myThm3Prime n ≤ 2 ^ n ∧
      2 ^ (2 * n) < 100 * myThm3Q n ^ 6 := by
  obtain ⟨_, hp_lo, hp_hi⟩ := myThm3Prime_spec hn
  set k := (2 * n - 1) / 3
  set p := myThm3Prime n
  set q := myThm3Q n
  have hq2 : q ^ 2 ≤ p := by dsimp only [q, myThm3Q]; simpa [sq] using Nat.sqrt_le p
  have hq_succ : p < (q + 1) ^ 2 := by dsimp only [q, myThm3Q]; simpa [sq] using Nat.lt_succ_sqrt p
  have hk_ge : 88 ≤ k := by omega
  have hp_ge_287 : 2 ^ 87 < p := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) hp_lo
  have hq_ge_15 : 15 ≤ q := by
    by_contra hlt
    have h14 : q + 1 ≤ 15 := by omega
    have hsq : (q + 1) ^ 2 ≤ 225 := by nlinarith
    have h2 : 225 ≤ 2 ^ 87 := by decide
    omega
  have hq1 : 1 ≤ q := by omega
  have hqp_le : q * p ≤ 2 ^ n := by
    have hsq : (q * p) ^ 2 < (2 ^ n) ^ 2 := by
      have h3k : 3 * k ≤ 2 * n - 1 := by omega
      calc (q * p) ^ 2 = q ^ 2 * p ^ 2 := by ring
        _ ≤ p * p ^ 2 := Nat.mul_le_mul_right _ hq2
        _ = p ^ 3 := by ring
        _ ≤ (2 ^ k) ^ 3 := Nat.pow_le_pow_left hp_hi 3
        _ = 2 ^ (3 * k) := by rw [← pow_mul]; ring_nf
        _ ≤ 2 ^ (2 * n - 1) := Nat.pow_le_pow_right (by decide) h3k
        _ < 2 ^ (2 * n) := Nat.pow_lt_pow_right (by decide) (by omega)
        _ = (2 ^ n) ^ 2 := by rw [← pow_mul]; ring_nf
    by_contra hgt
    have h2n : 2 ^ n ≤ q * p := by omega
    have h2n_sq : (2 ^ n) ^ 2 ≤ (q * p) ^ 2 := Nat.pow_le_pow_left h2n 2
    omega
  have h15q : 15 * (q + 1) ≤ 16 * q := by omega
  have h1 : 225 * 2 ^ (k - 1) < 256 * q ^ 2 := by
    calc 225 * 2 ^ (k - 1) < 225 * p := Nat.mul_lt_mul_of_pos_left hp_lo (by decide)
      _ < 225 * (q + 1) ^ 2 := Nat.mul_lt_mul_of_pos_left hq_succ (by decide)
      _ = (15 * (q + 1)) ^ 2 := by ring
      _ ≤ (16 * q) ^ 2 := Nat.pow_le_pow_left h15q 2
      _ = 256 * q ^ 2 := by ring
  have hcubed : 225 ^ 3 * 2 ^ (3 * (k - 1)) < 2 ^ 24 * q ^ 6 := by
    have h3 := Nat.pow_lt_pow_left h1 (by decide : 3 ≠ 0)
    calc 225 ^ 3 * 2 ^ (3 * (k - 1))
        = (225 * 2 ^ (k - 1)) ^ 3 := by rw [mul_pow, ← pow_mul]; ring_nf
      _ < (256 * q ^ 2) ^ 3 := h3
      _ = 2 ^ 24 * q ^ 6 := by ring
  have hexp : 2 * n - 6 ≤ 3 * (k - 1) := by omega
  have h2n_pow : 2 ^ (2 * n) = 2 ^ 6 * 2 ^ (2 * n - 6) := by
    rw [← pow_add]; congr 1; omega
  have hbig : 225 ^ 3 * 2 ^ (2 * n) < (100 * 225 ^ 3) * q ^ 6 := by
    calc 225 ^ 3 * 2 ^ (2 * n)
        = 2 ^ 6 * (225 ^ 3 * 2 ^ (2 * n - 6)) := by rw [h2n_pow]; ring
      _ ≤ 2 ^ 6 * (225 ^ 3 * 2 ^ (3 * (k - 1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hexp))
      _ < 2 ^ 6 * (2 ^ 24 * q ^ 6) := Nat.mul_lt_mul_of_pos_left hcubed (by decide)
      _ = 2 ^ 30 * q ^ 6 := by rw [← mul_assoc, ← pow_add]
      _ ≤ (100 * 225 ^ 3) * q ^ 6 := Nat.mul_le_mul_right _ (by decide)
  have hq6_lt : 2 ^ (2 * n) < 100 * q ^ 6 := by
    have hpos : 0 < 225 ^ 3 := by decide
    have := Nat.lt_of_mul_lt_mul_left (show 225 ^ 3 * 2 ^ (2 * n) < 225 ^ 3 * (100 * q ^ 6) by
      simpa only [mul_assoc, mul_left_comm] using hbig)
    exact this
  exact ⟨hq1, hq2, hqp_le, hq6_lt⟩

private def myPlIdxEquiv (q p : ℕ) : Fin (q * p) ≃ PLIdx q p :=
  finProdFinEquiv.symm

private def myNatToFinBool : ∀ {n : ℕ}, ℕ → Fin n → Bool
  | 0, _, i => Fin.elim0 i
  | n + 1, k, i =>
      if hi : i.val < n then myNatToFinBool (k % 2 ^ n) ⟨i.val, hi⟩
      else decide (2 ^ n ≤ k)

private theorem myFinBoolToNat_natToFinBool :
    ∀ {n k : ℕ}, k < 2 ^ n → finBoolToNat (myNatToFinBool (n := n) k) = k
  | 0, k, hk => by
      have hk0 : k = 0 := by omega
      subst hk0; rfl
  | n + 1, k, hk => by
      dsimp only [finBoolToNat]
      have hhead : (fun i : Fin n => myNatToFinBool (n := n + 1) k i.castSucc) =
          myNatToFinBool (n := n) (k % 2 ^ n) := by
        funext i
        dsimp only [myNatToFinBool]
        simp [i.isLt]
      have htail : myNatToFinBool (n := n + 1) k (Fin.last n) = decide (2 ^ n ≤ k) := by
        dsimp only [myNatToFinBool]
        simp
      rw [hhead, htail, myFinBoolToNat_natToFinBool (Nat.mod_lt k (Nat.two_pow_pos n))]
      by_cases hk2 : 2 ^ n ≤ k
      · simp only [hk2, decide_true, ↓reduceIte]
        have hmod : k % 2 ^ n = k - 2 ^ n := by
          have hk_lt : k - 2 ^ n < 2 ^ n := by
            have : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
            omega
          have hsub : k = 2 ^ n * 1 + (k - 2 ^ n) := by omega
          conv_lhs => rw [hsub, Nat.mul_add_mod]
          exact Nat.mod_eq_of_lt hk_lt
        omega
      · simp only [hk2, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
        exact Nat.mod_eq_of_lt (by omega)

private noncomputable def myTheorem3Pred (n : ℕ) : (Fin n → Bool) → (Fin n → Bool) → Bool :=
  if _hn : 133 ≤ n then
    padBoolFn (n := n) (myPlIdxEquiv (myThm3Q n) (myThm3Prime n))
      (plZpPred (myThm3Q n) (myThm3Prime n))
  else if _hn2 : 1 ≤ n then
    padBoolFn (n := n) (myPlIdxEquiv 1 2) (plZpPred 1 2)
  else fun _ _ => false

private theorem theorem3Family_fn_eq (n : ℕ) :
    theorem3Family.fn n = myTheorem3Pred n := rfl

/-- **Optimal `CHHS23 Theorem 3` Separation Upgrade (`γ₂(M_n) = Ω(2^{n/6})`):**
Upgrades `CHHS23Gamma2AndEqOracleSeparationTheorem.theorem3_gamma2Norm_pow32_gt` (`#L1724`)
from `γ₂(theorem3Family.fn n)^32 > 2^n` to the sharp Tomon25 bound
`gamma2Norm (boolMat (theorem3Family.fn n)) ^ 6 > (2 : ℝ) ^ n / (2 : ℝ) ^ 114` for all
`n ≥ 133`, while retaining `theorem3_in_corpcc : InCoRPcc theorem3Family` (`O(log n)`). -/
theorem theorem3_gamma2Norm_pow6_gt {n : ℕ} (hn : 133 ≤ n) :
    gamma2Norm (boolMat (theorem3Family.fn n)) ^ 6 > (2 : ℝ) ^ n / (2 : ℝ) ^ 114 := by
  have ⟨hq1, hq2, hqp_le, hq6_gt⟩ := myThm3_q_bounds hn
  have ⟨hp, _, _⟩ := myThm3Prime_spec hn
  have hqp : myThm3Q n ≤ myThm3Prime n := le_trans (by nlinarith) hq2
  have hplzp_lb := (thm1_5_plZp_optimal_gamma2 hp hq1 hqp).1
  let f : PLIdx (myThm3Q n) (myThm3Prime n) → (Fin n → Bool) := fun a =>
    myNatToFinBool (n := n) ((myPlIdxEquiv (myThm3Q n) (myThm3Prime n)).symm a).val
  have hsubmat : (boolMat (myTheorem3Pred n)).submatrix f f =
      boolMat (plZpPred (myThm3Q n) (myThm3Prime n)) := by
    ext a b
    dsimp only [Matrix.submatrix_apply, boolMat, myTheorem3Pred]
    rw [dite_eq_left_of_eq_true (eq_true hn)]
    dsimp only [padBoolFn, f]
    have ha_lt : ((myPlIdxEquiv (myThm3Q n) (myThm3Prime n)).symm a).val <
        myThm3Q n * myThm3Prime n :=
      ((myPlIdxEquiv (myThm3Q n) (myThm3Prime n)).symm a).isLt
    have hb_lt : ((myPlIdxEquiv (myThm3Q n) (myThm3Prime n)).symm b).val <
        myThm3Q n * myThm3Prime n :=
      ((myPlIdxEquiv (myThm3Q n) (myThm3Prime n)).symm b).isLt
    have ha_2n : ((myPlIdxEquiv (myThm3Q n) (myThm3Prime n)).symm a).val < 2 ^ n :=
      lt_of_lt_of_le ha_lt hqp_le
    have hb_2n : ((myPlIdxEquiv (myThm3Q n) (myThm3Prime n)).symm b).val < 2 ^ n :=
      lt_of_lt_of_le hb_lt hqp_le
    simp only [myFinBoolToNat_natToFinBool ha_2n, myFinBoolToNat_natToFinBool hb_2n,
      ha_lt, hb_lt, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply]
  have hgam_le : gamma2Norm (boolMat (plZpPred (myThm3Q n) (myThm3Prime n))) ≤
      gamma2Norm (boolMat (theorem3Family.fn n)) := by
    rw [theorem3Family_fn_eq n, ← hsubmat]
    exact gamma2Norm_submatrix_le _ f f
  have hgam_pow6 : (Real.sqrt (myThm3Q n : ℝ) / 350000) ^ 6 ≤
      gamma2Norm (boolMat (theorem3Family.fn n)) ^ 6 :=
    pow_le_pow_left₀ (by positivity) (hplzp_lb.trans hgam_le) 6
  have hpow6_eq : (Real.sqrt (myThm3Q n : ℝ) / 350000) ^ 6 =
      (myThm3Q n : ℝ) ^ 3 / 350000 ^ 6 := by
    rw [div_pow]
    congr 1
    calc Real.sqrt (myThm3Q n : ℝ) ^ 6
        = (Real.sqrt (myThm3Q n : ℝ) ^ 2) ^ 3 := by ring
      _ = (myThm3Q n : ℝ) ^ 3 := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]
  have hq3_gt : (2 : ℝ) ^ n < 10 * (myThm3Q n : ℝ) ^ 3 := by
    have h2n_sq : ((2 : ℝ) ^ n) ^ 2 < (10 * (myThm3Q n : ℝ) ^ 3) ^ 2 := by
      have hreal : (2 : ℝ) ^ (2 * n) < 100 * (myThm3Q n : ℝ) ^ 6 := by exact_mod_cast hq6_gt
      calc ((2 : ℝ) ^ n) ^ 2 = (2 : ℝ) ^ (2 * n) := by rw [← pow_mul]; ring_nf
        _ < 100 * (myThm3Q n : ℝ) ^ 6 := hreal
        _ = (10 * (myThm3Q n : ℝ) ^ 3) ^ 2 := by ring
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ n by positivity,
      show (0 : ℝ) ≤ 10 * (myThm3Q n : ℝ) ^ 3 by positivity]
  have hconst_lt : (2 : ℝ) ^ n / (2 : ℝ) ^ 114 < (myThm3Q n : ℝ) ^ 3 / 350000 ^ 6 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hnum : (10 : ℝ) * 350000 ^ 6 ≤ (2 : ℝ) ^ 114 := by norm_num
    nlinarith [hq3_gt, show (0 : ℝ) ≤ (myThm3Q n : ℝ) ^ 3 by positivity]
  rw [hpow6_eq] at hgam_pow6
  exact lt_of_lt_of_le hconst_lt hgam_pow6

/-- **Optimal `Corollary 6` (`γ̃₂^{1/3}(M_n) ≤ poly(n)` vs. `γ₂(M_n) = Ω(2^{n/6})`):** -/
theorem corollary6_approxGamma2_poly_vs_gamma2_exp_optimal (n : ℕ) :
    (∃ B : Matrix (Fin n → Bool) (Fin n → Bool) ℝ,
      (∀ x y, |B x y - boolMat (theorem3Family.fn n) x y| ≤ (1 : ℝ) / 3) ∧
      gamma2Norm B ≤ (2 : ℝ) ^ 60 * ((n : ℝ) + 2) ^ 12) ∧
    (133 ≤ n → gamma2Norm (boolMat (theorem3Family.fn n)) ^ 6 > (2 : ℝ) ^ n / (2 : ℝ) ^ 114) := by
  refine ⟨?_, fun hn => theorem3_gamma2Norm_pow6_gt hn⟩
  obtain ⟨B, herr, hB⟩ := hasBPPCost_approxGamma2Norm_le (hasCoRP_to_hasBPP (theorem3_hasCoRPCost n))
  refine ⟨B, herr, hB.trans ?_⟩
  have hlog : (2 : ℕ) ^ (12 * Nat.log 2 (n + 2) + 60) ≤ 2 ^ 60 * (n + 2) ^ 12 := by
    calc 2 ^ (12 * Nat.log 2 (n + 2) + 60)
        = 2 ^ 60 * (2 ^ Nat.log 2 (n + 2)) ^ 12 := by rw [pow_add, mul_comm 12 _, pow_mul]; ring
      _ ≤ 2 ^ 60 * (n + 2) ^ 12 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) 12)
  exact_mod_cast hlog

/-- **Optimal `Corollaries 7–8` (`UP^{eq}(M_n) ≥ (n - 114)/12`):**
Upgrades `corollaries7_8_upeq_linear_lb` (`n < 64 * (m + d)`) to `n < 12 * (m + d) + 114`. -/
theorem corollaries7_8_upeq_linear_lb_optimal {n m d : ℕ} (hn : 133 ≤ n)
    (hup : HasUPeqCost (theorem3Family.fn n) m d) :
    n < 12 * (m + d) + 114 := by
  have hgamma := gamma2Norm_hasUPeqCost_le hup
  have h6 := theorem3_gamma2Norm_pow6_gt hn
  have h2m3d : (2 : ℝ) ^ m * (3 : ℝ) ^ d ≤ (4 : ℝ) ^ (m + d) := by
    have h24 : (2 : ℝ) ^ m ≤ (4 : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
    have h34 : (3 : ℝ) ^ d ≤ (4 : ℝ) ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
    calc (2 : ℝ) ^ m * (3 : ℝ) ^ d ≤ (4 : ℝ) ^ m * (4 : ℝ) ^ d :=
          mul_le_mul h24 h34 (by positivity) (by positivity)
      _ = (4 : ℝ) ^ (m + d) := (pow_add _ _ _).symm
  have hpow6 : gamma2Norm (boolMat (theorem3Family.fn n)) ^ 6 ≤ (2 : ℝ) ^ (12 * (m + d)) := by
    have hle4 : gamma2Norm (boolMat (theorem3Family.fn n)) ≤ (4 : ℝ) ^ (m + d) := hgamma.trans h2m3d
    have h6' := pow_le_pow_left₀ (gamma2Norm_nonneg _) hle4 6
    calc gamma2Norm (boolMat (theorem3Family.fn n)) ^ 6
        ≤ ((4 : ℝ) ^ (m + d)) ^ 6 := h6'
      _ = (2 : ℝ) ^ (12 * (m + d)) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_mul]
          congr 1; ring
  have h2n_lt : (2 : ℝ) ^ n < (2 : ℝ) ^ (12 * (m + d) + 114) := by
    rw [gt_iff_lt, div_lt_iff₀ (by positivity)] at h6
    have h1 := lt_of_lt_of_le h6 (mul_le_mul_of_nonneg_right hpow6 (by positivity))
    calc (2 : ℝ) ^ n < (2 : ℝ) ^ (12 * (m + d)) * (2 : ℝ) ^ 114 := h1
      _ = (2 : ℝ) ^ (12 * (m + d) + 114) := (pow_add _ _ _).symm
  have h2nat : 2 ^ n < 2 ^ (12 * (m + d) + 114) := by exact_mod_cast h2n_lt
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2nat

/-- **Optimal `CLV '19` / `D^{eq}` Upgrade (`D^{eq}(M_n) ≥ (n - 114)/10`):**
Upgrades `corollary_clv19_deq_linear_lb` (`n < 64 * d`) to `n < 10 * d + 114`. -/
theorem corollary_clv19_deq_linear_lb_optimal {n d : ℕ} (hn : 133 ≤ n)
    (hdeq : HasDeqCost (theorem3Family.fn n) d) :
    n < 10 * d + 114 := by
  have hgamma : gamma2Norm (boolMat (theorem3Family.fn n)) ≤ (3 : ℝ) ^ d := by
    simpa using gamma2Norm_hasUPeqCost_le (hasDeqCost_to_hasUPeqCost hdeq)
  have h6 := theorem3_gamma2Norm_pow6_gt hn
  have hpow6 : gamma2Norm (boolMat (theorem3Family.fn n)) ^ 6 ≤ (2 : ℝ) ^ (10 * d) := by
    have h6' := pow_le_pow_left₀ (gamma2Norm_nonneg _) hgamma 6
    calc gamma2Norm (boolMat (theorem3Family.fn n)) ^ 6
        ≤ ((3 : ℝ) ^ d) ^ 6 := h6'
      _ = ((3 : ℝ) ^ 6) ^ d := by rw [← pow_mul, mul_comm d 6, pow_mul]
      _ ≤ ((2 : ℝ) ^ 10) ^ d := pow_le_pow_left₀ (by positivity) (by norm_num) d
      _ = (2 : ℝ) ^ (10 * d) := by rw [← pow_mul]
  have h2n_lt : (2 : ℝ) ^ n < (2 : ℝ) ^ (10 * d + 114) := by
    rw [gt_iff_lt, div_lt_iff₀ (by positivity)] at h6
    have h1 := lt_of_lt_of_le h6 (mul_le_mul_of_nonneg_right hpow6 (by positivity))
    calc (2 : ℝ) ^ n < (2 : ℝ) ^ (10 * d) * (2 : ℝ) ^ 114 := h1
      _ = (2 : ℝ) ^ (10 * d + 114) := (pow_add _ _ _).symm
  have h2nat : 2 ^ n < 2 ^ (10 * d + 114) := by exact_mod_cast h2n_lt
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2nat

/-- **Optimal `Corollary 10` (`IIP_t(2^n)` for `t ≥ 3` Upgraded to `Ω(2^{n/4})`):**
By combining `PL(q, p) ↪ IIP_3(2^n) ↪ IIP_t(2^n)` with `Theorem 1.5` (`q = Nat.sqrt (p / 2)`,
eliminating the `q^3 ≤ p` cube-root bottleneck of `CHHS23`), `IIP_t(2^n)` satisfies
`gamma2Norm (boolMat (iipPred t (2 ^ n))) ^ 4 > 2 ^ n / 2 ^ 79` (and `^ 6 > 2 ^ n / 2 ^ 119`)
for all `t ≥ 3` and `n ≥ 4`, exponentially separating `γ₂` from `R^{10}(IIP_t) = O(t log n)`. -/
theorem corollary10_iip_ge3_separation_optimal {t n : ℕ} (ht : 3 ≤ t) (hn : 4 ≤ n) :
    gamma2Norm (boolMat (iipPred t (2 ^ n))) ^ 4 > (2 : ℝ) ^ n / (2 : ℝ) ^ 79 ∧
    gamma2Norm (boolMat (iipPred t (2 ^ n))) ^ 6 > (2 : ℝ) ^ n / (2 : ℝ) ^ 119 ∧
    HasCoRPCost (iipPred t (2 ^ n))
      ((t + 1) * crtPrimeBits (Nat.log 2 (t * (2 ^ n) ^ 2 + 1) + 1) + 1) := by
  have hcor10 := corollary10_iip_ge3_separation ht hn
  obtain ⟨p, hp, hp_lo, hp_le⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (2 ^ (n - 1)) (Nat.two_pow_pos _).ne'
  have hp_hi : p ≤ 2 ^ n := by
    calc p ≤ 2 * 2 ^ (n - 1) := hp_le
      _ = 2 ^ n := by
        conv_rhs => rw [show n = n - 1 + 1 by omega, pow_succ]
        ring
  let q : ℕ := Nat.sqrt (p / 2)
  have hp_gt8 : 8 < p := by
    have h8 : 2 ^ 3 ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hq2 : 2 ≤ q := by
    dsimp only [q]
    have : 4 ≤ p / 2 := by omega
    exact Nat.le_sqrt.mpr (by omega)
  have hq1 : 1 ≤ q := by omega
  have hq2p : 2 * q ^ 2 ≤ p := by
    have hsq : q ^ 2 ≤ p / 2 := by dsimp only [q]; simpa [sq] using Nat.sqrt_le (p / 2)
    omega
  have hq_succ : p / 2 < (q + 1) ^ 2 := by
    dsimp only [q]; simpa [sq] using Nat.lt_succ_sqrt (p / 2)
  have hq_2n : q ≤ 2 ^ n := by
    have : q ≤ q ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) q
    omega
  let embA := iip3ToIIP ht ∘ plToIIP3Alice hq_2n hp_hi
  let embB := iip3ToIIP ht ∘ plToIIP3Bob hq_2n hp_hi
  have hsubmat : (boolMat (iipPred t (2 ^ n))).submatrix embA embB = boolMat (plPred q p) := by
    ext a b
    dsimp only [Matrix.submatrix_apply, boolMat, embA, embB, Function.comp_apply]
    rw [iip3_embed_iip_ge3 ht, pl_embed_iip3 hq_2n hp_hi]
  have hpl_le : gamma2Norm (boolMat (plPred q p)) ≤ gamma2Norm (boolMat (iipPred t (2 ^ n))) := by
    rw [← hsubmat]
    exact gamma2Norm_submatrix_le _ embA embB
  have hpl_lb := plPred_gamma2Norm_half_lb hq1 hq2p
  have hgam_lb : Real.sqrt q / 500000 ≤ gamma2Norm (boolMat (iipPred t (2 ^ n))) :=
    hpl_lb.trans hpl_le
  have h2n_lt : 2 ^ n < 9 * q ^ 2 := by
    have h3q : 2 * (q + 1) ≤ 3 * q := by omega
    calc 2 ^ n = 2 ^ (n - 1 + 1) := by congr 1; omega
      _ = 2 * 2 ^ (n - 1) := pow_succ' 2 (n - 1)
      _ < 2 * p := Nat.mul_lt_mul_of_pos_left hp_lo (by decide)
      _ ≤ 4 * (p / 2 + 1) := by omega
      _ ≤ 4 * (q + 1) ^ 2 := by omega
      _ = (2 * (q + 1)) ^ 2 := by ring
      _ ≤ (3 * q) ^ 2 := Nat.pow_le_pow_left h3q 2
      _ = 9 * q ^ 2 := by ring
  have h4 : gamma2Norm (boolMat (iipPred t (2 ^ n))) ^ 4 > (2 : ℝ) ^ n / (2 : ℝ) ^ 79 := by
    have hpow4 := pow_le_pow_left₀ (by positivity) hgam_lb 4
    have h4_eq : (Real.sqrt q / 500000) ^ 4 = (q : ℝ) ^ 2 / 500000 ^ 4 := by
      rw [div_pow]
      congr 1
      calc Real.sqrt q ^ 4 = (Real.sqrt q ^ 2) ^ 2 := by ring
        _ = (q : ℝ) ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    have hconst : (2 : ℝ) ^ n / (2 : ℝ) ^ 79 < (q : ℝ) ^ 2 / 500000 ^ 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have h2n_r : (2 : ℝ) ^ n < 9 * (q : ℝ) ^ 2 := by exact_mod_cast h2n_lt
      have hnum : (9 : ℝ) * 500000 ^ 4 ≤ (2 : ℝ) ^ 79 := by norm_num
      nlinarith [h2n_r, show (0 : ℝ) ≤ (q : ℝ) ^ 2 by positivity]
    rw [h4_eq] at hpow4
    exact lt_of_lt_of_le hconst hpow4
  have h6 : gamma2Norm (boolMat (iipPred t (2 ^ n))) ^ 6 > (2 : ℝ) ^ n / (2 : ℝ) ^ 119 := by
    have hpow6 := pow_le_pow_left₀ (by positivity) hgam_lb 6
    have h6_eq : (Real.sqrt q / 500000) ^ 6 = (q : ℝ) ^ 3 / 500000 ^ 6 := by
      rw [div_pow]
      congr 1
      calc Real.sqrt q ^ 6 = (Real.sqrt q ^ 2) ^ 3 := by ring
        _ = (q : ℝ) ^ 3 := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    have hq2_q3 : (q : ℝ) ^ 2 ≤ (q : ℝ) ^ 3 := by
      have hq_ge1 : (1 : ℝ) ≤ q := by exact_mod_cast hq1
      nlinarith [show (0 : ℝ) ≤ (q : ℝ) ^ 2 by positivity]
    have hconst : (2 : ℝ) ^ n / (2 : ℝ) ^ 119 < (q : ℝ) ^ 3 / 500000 ^ 6 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have h2n_r : (2 : ℝ) ^ n < 9 * (q : ℝ) ^ 2 := by exact_mod_cast h2n_lt
      have h2n_r3 : (2 : ℝ) ^ n < 9 * (q : ℝ) ^ 3 := lt_of_lt_of_le h2n_r (by linarith)
      have hnum : (9 : ℝ) * 500000 ^ 6 ≤ (2 : ℝ) ^ 119 := by norm_num
      nlinarith [h2n_r3, show (0 : ℝ) ≤ (q : ℝ) ^ 3 by positivity]
    rw [h6_eq] at hpow6
    exact lt_of_lt_of_le hconst hpow6
  exact ⟨h4, h6, hcor10.2⟩

end CHHS23OptimalUpgrade

end PNP.Tomon25CHHS23OptimalUpgradeTheorem
