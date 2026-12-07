/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KLSSSupportTruncationCore
import PNP.KumarSarafHomogDepth4IMMLowerBound
import Mathlib.NumberTheory.Bertrand
import Mathlib.Algebra.Polynomial.Div

/-!
# Unrestricted Homogeneous Depth-4 `N^{Ω(√d)}` Lower Bound for Nisan–Wigderson Polynomials

This module proves the unconditional `N^{Ω(√d)}` lower bound of Neeraj Kayal, Nutan Limaye,
Chandan Saha, and Srikanth Srinivasan (*An Exponential Lower Bound for Homogeneous Depth Four
Arithmetic Formulas*, *FOCS* 2014, `doi:10.1109/FOCS.2014.15`; *SIAM J. Comput.*
**46**(1):307–335, 2017, `doi:10.1137/151002423`; preceded by *STOC* 2014,
`doi:10.1145/2591796.2591823`) against **unrestricted** homogeneous depth-4 (`ΣΠΣΠ`) circuits
computing the Nisan–Wigderson design polynomial `NW_{d, q, e}` over **every** field `[Field F]`.
There is **no** restriction on bottom degree, bottom support, or product fan-in, directly closing
the unrestricted homogeneous `ΣΠΣΠ` gap noted in `PNP.FLMSShiftedPDIMMLowerBound`
(`doi:10.1137/140990280`) and the `NW_{d,q,e}` gap in `PNP.KumarSarafHomogDepth4IMMLowerBound`.

Non-overlapping neighbor formalizations are acknowledged:
- `https://github.com/google-deepmind/formal-papers` (`ShiftedPartial/KayalLowerBound.lean`,
  bottom-degree-bounded `ΣΠΣΠ^{[t]}` only), and
- `https://github.com/facebookresearch/atlas-lean` (`ShiftedPartialDerivatives.lean`,
  definitions and subadditivity only).

## Proof Architecture

1. **Parameters & Bertrand Prime (Section 1):** For `τ ≥ 5`, set `k = 8 τ = √d`, `d = 64 τ²`,
   `e = 16 τ² = d / 4`, `base = 32 d`, `b = base^{2 k - 2}`, and obtain prime `q` with
   `base^{8 k} < q ≤ 2 · base^{8 k}` via `Nat.exists_prime_lt_and_le_two_mul`.
2. **Inclusion Identity & Polynomial Agreement Counting (Section 2):** Proves
   `b ^ I.card = ∑ S ∈ I.powerset, (b - 1) ^ S.card` and bounds the number of `c₂ : Fin e → ZMod q`
   agreeing with `c₁` on `I ⊆ Fin d` (`I.card ≤ e`) by `q ^ (e - I.card)` using polynomial root
   factorization `Multiset.prod_X_sub_C_dvd_iff_le_roots`.
3. **Second Moment, Isolation, & Simultaneous Averaging (Section 3):** Computes the first and
   second moments of surviving `NW` monomials under `ω : NWVar d q → Fin b`, bounds Chebyshev
   deviation and colliding pairs sharing prefix `{0, …, k - 1}`, and extracts a single `ω`
   simultaneously killing all heavy circuit monomials (`supp ≥ τ + 1`) and leaving at least
   `M = (8 d)^{d / 2}` prefix-isolated surviving `NW` monomials (`exists_good_zeroKeep`).
4. **Trail Derivatives & Subsampled Cauchy–Schwarz (Section 4):** Shows that `ldv` by the `k`
   prefix variables isolates each single trail monomial (`ldv_prefixList_nwZeroOut`), with
   pairwise trail symmetric difference `≥ d / 2`, yielding `M · C(a, ℓ) ≤ 2 · PSPD_{k, ℓ}(g)` via
   `finset_biUnion_card_cauchy_schwarz`.
5. **Unrestricted `N^{Ω(√d)}` Lower Bound & Chasm Barrier (Section 5):** Combines
   `pspdDim_zeroOut_le` with binomial estimates to prove `N ^ (Nat.sqrt d / 40) ≤ Φ.size`
   (`klss_nw_unrestricted_homog_depth4_lb`), explicitly preserving the `N^{Ω(√d)}` depth-4 chasm
   barrier (`VP ≠ VNP` remains open).
-/

namespace PNP.KLSSUnrestrictedHomogDepth4LB

open scoped BigOperators
open MvPolynomial PNP.ProjectedShiftedPartialDerivsCore PNP.KumarSarafSupportRestrictionCore
open PNP.KLSSSupportTruncationCore PNP.KumarSarafHomogDepth4IMMLowerBound

/-! ## Section 1: KLSS Parameter Suite and Prime Selection -/

/-- For every `τ ≥ 1`, sets `k = 8 τ`, `d = 64 τ²`, `e = 16 τ²`, `base = 32 d`, `b = base^{2k-2}`,
and proves existence of a prime `q ∈ (base^{8k}, 2 · base^{8k}]`. -/
theorem exists_klss_prime (τ : ℕ) :
    ∃ q : ℕ, Nat.Prime q ∧
      (32 * (64 * τ ^ 2)) ^ (8 * (8 * τ)) < q ∧
      q ≤ 2 * (32 * (64 * τ ^ 2)) ^ (8 * (8 * τ)) := by
  set base := 32 * (64 * τ ^ 2)
  set M := base ^ (8 * (8 * τ))
  rcases Nat.eq_zero_or_pos τ with rfl | hτ
  · refine ⟨2, Nat.prime_two, by norm_num [M, base], by norm_num [M, base]⟩
  · have hM : M ≠ 0 := pow_ne_zero _ (by positivity)
    exact Nat.exists_prime_lt_and_le_two_mul M hM

/-- Packaged KLSS parameters `(k, d, e, base, b, q)` for `τ ≥ 6`. -/
structure KLSSParams (τ : ℕ) where
  -- Threshold parameter `τ ≥ 6`.
  htau : 6 ≤ τ
  -- Chosen prime field size `q` for `NW_{d, q, e}`.
  q : ℕ
  -- Primality of `q`.
  hq : Nat.Prime q
  -- Lower bound `base^{8 k} < q`.
  hq_gt : (32 * (64 * τ ^ 2)) ^ (8 * (8 * τ)) < q
  -- Upper bound `q ≤ 2 · base^{8 k}`.
  hq_le : q ≤ 2 * (32 * (64 * τ ^ 2)) ^ (8 * (8 * τ))

/-- Construct canonical `KLSSParams τ` for any `τ ≥ 6`. -/
noncomputable def mkKLSSParams {τ : ℕ} (htau : 6 ≤ τ) : KLSSParams τ :=
  let ex := exists_klss_prime τ
  ⟨htau, Classical.choose ex, (Classical.choose_spec ex).1,
    (Classical.choose_spec ex).2.1, (Classical.choose_spec ex).2.2⟩

namespace KLSSParams

/-- Derivative order `k = 8 τ` (equals `Nat.sqrt d`). -/
def k {τ : ℕ} (_P : KLSSParams τ) : ℕ := 8 * τ

/-- Degree `d = 64 τ²`. -/
def d {τ : ℕ} (_P : KLSSParams τ) : ℕ := 64 * τ ^ 2

/-- Design overlap parameter `e = 16 τ² = d / 4`. -/
def e {τ : ℕ} (_P : KLSSParams τ) : ℕ := 16 * τ ^ 2

/-- Base scale `base = 32 d`. -/
def base {τ : ℕ} (P : KLSSParams τ) : ℕ := 32 * P.d

/-- Zeroing alphabet size `b = base^{2 k - 2}`. -/
def b {τ : ℕ} (P : KLSSParams τ) : ℕ := P.base ^ (2 * P.k - 2)

/-- `NeZero P.q` instance derived from `P.hq`. -/
instance instNeZeroQ {τ : ℕ} (P : KLSSParams τ) : NeZero P.q := ⟨P.hq.ne_zero⟩

/-- `Nat.sqrt P.d = P.k`. -/
theorem sqrt_d {τ : ℕ} (P : KLSSParams τ) : Nat.sqrt P.d = P.k := by
  rw [d, k, show 64 * τ ^ 2 = (8 * τ) ^ 2 by ring]
  exact Nat.sqrt_eq' (8 * τ)

/-- `P.d ≤ P.q`. -/
theorem d_le_q {τ : ℕ} (P : KLSSParams τ) : P.d ≤ P.q := by
  have hτ : 6 ≤ τ := P.htau
  have h1 : P.d ≤ P.base := by rw [base]; omega
  have hexp : 1 ≤ 8 * P.k := by rw [k]; omega
  have h2 : P.base ≤ P.base ^ (8 * P.k) := Nat.le_self_pow (by omega) _
  exact h1.trans (h2.trans P.hq_gt.le)

/-- `P.e ≤ P.d`. -/
theorem e_le_d {τ : ℕ} (P : KLSSParams τ) : P.e ≤ P.d := by
  rw [e, d]
  nlinarith

/-- `P.k < P.e`. -/
theorem k_lt_e {τ : ℕ} (P : KLSSParams τ) : P.k < P.e := by
  have hτ := P.htau
  rw [k, e]
  nlinarith

/-- `P.k ≤ P.d`. -/
theorem k_le_d {τ : ℕ} (P : KLSSParams τ) : P.k ≤ P.d := by
  have := P.k_lt_e
  have := P.e_le_d
  omega

/-- `P.b ^ P.d · ...`: `2 ≤ P.b`. -/
theorem two_le_b {τ : ℕ} (P : KLSSParams τ) : 2 ≤ P.b := by
  have hτ := P.htau
  have hb0 : 2 ≤ P.base := by rw [base, d]; nlinarith
  have hk0 : 1 ≤ 2 * P.k - 2 := by rw [k]; omega
  exact hb0.trans (Nat.le_self_pow (by omega) _)

/-- `1 ≤ P.b`. -/
theorem one_le_b {τ : ℕ} (P : KLSSParams τ) : 1 ≤ P.b := by
  have := P.two_le_b; omega

/-- Key moment scale bound: `32 · P.d · P.b ≤ P.q`. -/
theorem mul_d_b_le_q {τ : ℕ} (P : KLSSParams τ) : 32 * P.d * P.b ≤ P.q := by
  have hτ := P.htau
  have hbase_pos : 1 ≤ P.base := by rw [base, d]; nlinarith
  have hexp : 2 * P.k - 1 ≤ 8 * P.k := by rw [k]; omega
  have hpow : P.base ^ (2 * P.k - 1) ≤ P.base ^ (8 * P.k) :=
    Nat.pow_le_pow_right hbase_pos hexp
  have h1 : 32 * P.d * P.b = P.base ^ (2 * P.k - 1) := by
    rw [← base, b]
    have h2k : 2 * P.k - 1 = (2 * P.k - 2) + 1 := by rw [k]; omega
    rw [h2k, pow_succ']
  rw [h1]
  exact hpow.trans P.hq_gt.le

/-- Key first-moment lower bound: `P.b ^ P.d · P.base ^ (2 · P.d) ≤ P.q ^ P.e`. -/
theorem b_pow_d_mul_base_le_q_pow_e {τ : ℕ} (P : KLSSParams τ) :
    P.b ^ P.d * P.base ^ (2 * P.d) ≤ P.q ^ P.e := by
  have hpow_eq : P.b ^ P.d * P.base ^ (2 * P.d) = P.base ^ (2 * P.k * P.d) := by
    rw [b, ← pow_mul, ← pow_add]
    have h1 : (2 * P.k - 2) * P.d + 2 * P.d = 2 * P.k * P.d := by
      have hk : 2 ≤ 2 * P.k := by rw [k]; have := P.htau; omega
      zify [hk]
      ring
    rw [h1]
  have h8ke : 2 * P.k * P.d = 8 * P.k * P.e := by
    rw [d, e]
    ring
  rw [hpow_eq, h8ke, pow_mul]
  exact Nat.pow_le_pow_left P.hq_gt.le P.e

/-- In particular `32 · P.b ^ P.d ≤ P.q ^ P.e`. -/
theorem thirtytwo_b_pow_d_le_q_pow_e {τ : ℕ} (P : KLSSParams τ) :
    32 * P.b ^ P.d ≤ P.q ^ P.e := by
  have hτ := P.htau
  have h32 : 32 ≤ P.base ^ (2 * P.d) := by
    have hbase : 32 ≤ P.base := by rw [base, d]; nlinarith
    have hd : 1 ≤ 2 * P.d := by rw [d]; nlinarith
    exact hbase.trans (Nat.le_self_pow (by omega) _)
  calc 32 * P.b ^ P.d = P.b ^ P.d * 32 := Nat.mul_comm _ _
    _ ≤ P.b ^ P.d * P.base ^ (2 * P.d) := Nat.mul_le_mul_left _ h32
    _ ≤ P.q ^ P.e := P.b_pow_d_mul_base_le_q_pow_e

/-- Collision control bound: `64 · P.q ^ P.e · P.b ^ P.k ≤ P.b ^ P.d · P.q ^ P.k`. -/
theorem collision_scale_le {τ : ℕ} (P : KLSSParams τ) :
    64 * P.q ^ P.e * P.b ^ P.k ≤ P.b ^ P.d * P.q ^ P.k := by
  have hτ := P.htau
  set M := P.base ^ (8 * P.k)
  have hqM1 : M ≤ P.q := P.hq_gt.le
  have hqM2 : P.q ≤ 2 * M := P.hq_le
  have hbase_le : 2 ≤ P.base := by rw [base, d]; nlinarith
  have h2_le_base : 2 ^ P.e * 64 ≤ P.base ^ (4 * P.d) := by
    have h2 : 2 ^ (P.e + 6) ≤ P.base ^ (P.e + 6) := Nat.pow_le_pow_left hbase_le _
    have hexp : P.e + 6 ≤ 4 * P.d := by rw [e, d]; nlinarith
    have hp : P.base ^ (P.e + 6) ≤ P.base ^ (4 * P.d) :=
      Nat.pow_le_pow_right (by omega) hexp
    calc 2 ^ P.e * 64 = 2 ^ (P.e + 6) := by rw [pow_add]; norm_num
      _ ≤ P.base ^ (4 * P.d) := h2.trans hp
  have hb_d : P.b ^ P.d = P.base ^ ((2 * P.k - 2) * P.d) := by rw [b, ← pow_mul]
  have hb_k : P.b ^ P.k = P.base ^ ((2 * P.k - 2) * P.k) := by rw [b, ← pow_mul]
  have hM_e : M ^ P.e = P.base ^ (8 * P.k * P.e) := by rw [← pow_mul]
  have hM_k : M ^ P.k = P.base ^ (8 * P.k * P.k) := by rw [← pow_mul]
  have hexp_lhs_le : 4 * P.d + 8 * P.k * P.e + (2 * P.k - 2) * P.k ≤
      (2 * P.k - 2) * P.d + 8 * P.k * P.k := by
    have hk2 : 2 ≤ 2 * P.k := by rw [k]; omega
    have hkd : (P.k : ℤ) ^ 2 = P.d := by rw [k, d]; push_cast; ring
    have hke : 8 * (P.k : ℤ) * P.e = 2 * P.k * P.d := by rw [d, e]; push_cast; ring
    zify [hk2]
    rw [hke, ← hkd]
    nlinarith [show (6 : ℤ) ≤ τ from by exact_mod_cast hτ,
      show (P.k : ℤ) = 8 * τ from by rw [k]; rfl,
      show (P.d : ℤ) = 64 * τ ^ 2 from by rw [d]; rfl]
  calc 64 * P.q ^ P.e * P.b ^ P.k
      ≤ 64 * (2 * M) ^ P.e * P.b ^ P.k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hqM2 _))
    _ = (2 ^ P.e * 64) * M ^ P.e * P.b ^ P.k := by rw [mul_pow]; ring
    _ ≤ P.base ^ (4 * P.d) * P.base ^ (8 * P.k * P.e) * P.base ^ ((2 * P.k - 2) * P.k) := by
        rw [← hM_e, ← hb_k]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2_le_base)
    _ = P.base ^ (4 * P.d + 8 * P.k * P.e + (2 * P.k - 2) * P.k) := by
        rw [← pow_add, ← pow_add]
    _ ≤ P.base ^ ((2 * P.k - 2) * P.d + 8 * P.k * P.k) :=
        Nat.pow_le_pow_right (by omega) hexp_lhs_le
    _ = P.b ^ P.d * M ^ P.k := by rw [pow_add, hb_d, hM_k]
    _ ≤ P.b ^ P.d * P.q ^ P.k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hqM1 _)

/-- Subsampling cardinality `M = (8 · P.d)^{P.d / 2}` satisfies `4 · M · P.b ^ P.d ≤ P.q ^ P.e`. -/
theorem subsample_le_expected {τ : ℕ} (P : KLSSParams τ) :
    4 * (8 * P.d) ^ (P.d / 2) * P.b ^ P.d ≤ P.q ^ P.e := by
  have hτ := P.htau
  have h8d : 8 * P.d ≤ P.base := by rw [base]; omega
  have hd2 : P.d / 2 + 1 ≤ 2 * P.d := by
    have hd_eq : P.d = 64 * τ ^ 2 := rfl
    have h4t : 1 ≤ τ ^ 2 := by nlinarith
    rw [hd_eq]
    omega
  have h4 : 4 ≤ P.base := by rw [base, d]; nlinarith
  calc 4 * (8 * P.d) ^ (P.d / 2) * P.b ^ P.d
      ≤ P.base * P.base ^ (P.d / 2) * P.b ^ P.d :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul h4 (Nat.pow_le_pow_left h8d _))
    _ = P.base ^ (P.d / 2 + 1) * P.b ^ P.d := by rw [← pow_succ']
    _ ≤ P.base ^ (2 * P.d) * P.b ^ P.d :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hd2)
    _ = P.b ^ P.d * P.base ^ (2 * P.d) := Nat.mul_comm _ _
    _ ≤ P.q ^ P.e := P.b_pow_d_mul_base_le_q_pow_e

end KLSSParams

/-! ## Section 2: Subset Inclusion Identity and Polynomial Agreement Counting -/

section DesignCounting

/-- **Subset expansion of `b ^ #I`:** `b ^ I.card = ∑ S ∈ I.powerset, (b - 1) ^ S.card`. -/
theorem pow_card_eq_sum_powerset {α : Type*} [DecidableEq α] (b : ℕ) (hb : 1 ≤ b)
    (I : Finset α) :
    b ^ I.card = ∑ S ∈ I.powerset, (b - 1) ^ S.card := by
  have h1 : ∀ x ∈ I, (1 : ℕ) + (b - 1) = b := fun _ _ => by omega
  calc b ^ I.card = ∏ _x ∈ I, b := by simp
    _ = ∏ x ∈ I, (1 + (b - 1)) := Finset.prod_congr rfl fun x hx => (h1 x hx).symm
    _ = ∑ S ∈ I.powerset, ∏ _x ∈ S, (b - 1) := by
        simpa [add_comm] using (Finset.prod_one_add (f := fun _ : α => b - 1) I)
    _ = ∑ S ∈ I.powerset, (b - 1) ^ S.card := by simp

/-- Geometric sum over `Finset.Ico 1 m`: if `16 · f s · 2 ^ s ≤ Q` for every `s ∈ Ico 1 m`,
then `(∑ s ∈ Finset.Ico 1 m, f s) · 16 ≤ Q`. -/
theorem sum_ico_one_mul_sixteen_le {f : ℕ → ℕ} {Q : ℕ} (m : ℕ)
    (hf : ∀ s ∈ Finset.Ico 1 m, 16 * f s * 2 ^ s ≤ Q) :
    (∑ s ∈ Finset.Ico 1 m, f s) * 16 ≤ Q := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hstep : ∀ k : ℕ, k + 1 ≤ m →
        16 * 2 ^ k * (∑ s ∈ Finset.Ico 1 (k + 1), f s) ≤ (2 ^ k - 1) * Q := by
      intro k hk
      induction k with
      | zero => simp
      | succ k' ih =>
          have ih' := ih (by omega)
          have hk' : k' + 1 ∈ Finset.Ico 1 m := Finset.mem_Ico.mpr ⟨by omega, hk⟩
          have hfk := hf (k' + 1) hk'
          have hico : Finset.Ico 1 (k' + 1 + 1) = insert (k' + 1) (Finset.Ico 1 (k' + 1)) := by
            ext x
            simp only [Finset.mem_Ico, Finset.mem_insert]
            omega
          rw [hico, Finset.sum_insert (by simp), mul_add]
          have h2k : 1 ≤ 2 ^ k' := Nat.one_le_pow _ _ (by omega)
          calc 16 * 2 ^ (k' + 1) * f (k' + 1) + 16 * 2 ^ (k' + 1) * ∑ s ∈ Finset.Ico 1 (k' + 1), f s
              = 16 * f (k' + 1) * 2 ^ (k' + 1) +
                  2 * (16 * 2 ^ k' * ∑ s ∈ Finset.Ico 1 (k' + 1), f s) := by
                rw [pow_succ']; ring
            _ ≤ Q + 2 * ((2 ^ k' - 1) * Q) := Nat.add_le_add hfk (Nat.mul_le_mul_left 2 ih')
            _ = (2 ^ (k' + 1) - 1) * Q := by
                zify [h2k, show 1 ≤ 2 ^ (k' + 1) from Nat.one_le_pow _ _ (by omega)]
                rw [pow_succ']
                ring
    have hfin := hstep (m - 1) (by omega)
    rw [show m - 1 + 1 = m by omega] at hfin
    have hpow : 0 < 2 ^ (m - 1) := Nat.pow_pos (by omega)
    refine Nat.le_of_mul_le_mul_left ?_ hpow
    calc 2 ^ (m - 1) * ((∑ s ∈ Finset.Ico 1 m, f s) * 16)
        = 16 * 2 ^ (m - 1) * (∑ s ∈ Finset.Ico 1 m, f s) := by ring
      _ ≤ (2 ^ (m - 1) - 1) * Q := hfin
      _ ≤ 2 ^ (m - 1) * Q := Nat.mul_le_mul_right Q (Nat.sub_le _ _)

/-- Helper: `16 · 2 ^ s ≤ 32 ^ s` for every `s ≥ 1`. -/
theorem sixteen_mul_two_pow_le_thirtytwo_pow {s : ℕ} (hs : 1 ≤ s) :
    16 * 2 ^ s ≤ 32 ^ s := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  rw [pow_succ', pow_succ']
  have hle : 2 ^ t ≤ 32 ^ t := Nat.pow_le_pow_left (by omega) t
  calc 16 * (2 * 2 ^ t) = 32 * 2 ^ t := by ring
    _ ≤ 32 * 32 ^ t := Nat.mul_le_mul_left _ hle

/-- Sum over `Finset.range m`: if `f s * 32 ^ s ≤ Q` for every `s < m`, then
`(∑ s ∈ Finset.range m, f s) ≤ 2 · Q`. -/
theorem sum_range_le_two_mul {f : ℕ → ℕ} {Q : ℕ} (m : ℕ)
    (hf : ∀ s ∈ Finset.range m, f s * 32 ^ s ≤ Q) :
    ∑ s ∈ Finset.range m, f s ≤ 2 * Q := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hm, show (0 + 1 : ℕ) = 1 by rfl]
    have h0 : f 0 ≤ Q := by simpa using hf 0 (Finset.mem_range.mpr hm)
    have htail : (∑ s ∈ Finset.Ico 1 m, f s) * 16 ≤ Q := by
      refine sum_ico_one_mul_sixteen_le m fun s hs => ?_
      have hsr : s ∈ Finset.range m := Finset.mem_range.mpr (Finset.mem_Ico.mp hs).2
      have h16 := sixteen_mul_two_pow_le_thirtytwo_pow (Finset.mem_Ico.mp hs).1
      calc 16 * f s * 2 ^ s = f s * (16 * 2 ^ s) := by ring
        _ ≤ f s * 32 ^ s := Nat.mul_le_mul_left _ h16
        _ ≤ Q := hf s hsr
    omega

/-- Helper: if `c₁, c₂ : Fin e → ZMod q` agree at every evaluation point in `I ⊆ Fin d`, with
`hq : Nat.Prime q`, `hdq : d ≤ q`, then `nwPolynomial c₂ - nwPolynomial c₁` is divisible by
`∏ i ∈ I, (Polynomial.X - Polynomial.C (i : ZMod q))`. -/
theorem prod_X_sub_C_dvd_sub {d q e : ℕ} (hq : Nat.Prime q) (hdq : d ≤ q)
    (I : Finset (Fin d)) {c₁ c₂ : Fin e → ZMod q}
    (hagree : ∀ i ∈ I, nwEval c₂ (i : ZMod q) = nwEval c₁ (i : ZMod q)) :
    (∏ i ∈ I, (Polynomial.X - Polynomial.C (i : ZMod q))) ∣
      (nwPolynomial c₂ - nwPolynomial c₁) := by
  have : Fact q.Prime := ⟨hq⟩
  set P := nwPolynomial c₂ - nwPolynomial c₁
  by_cases hP : P = 0
  · simp [hP]
  · set R := I.image fun i : Fin d => (i : ZMod q)
    have hprod_eq : (∏ i ∈ I, (Polynomial.X - Polynomial.C (i : ZMod q))) =
        (R.val.map fun a => Polynomial.X - Polynomial.C a).prod := by
      have himg : R.prod (fun a => Polynomial.X - Polynomial.C a) =
          ∏ i ∈ I, (Polynomial.X - Polynomial.C (i : ZMod q)) :=
        Finset.prod_image fun i _ j _ hij => natCast_fin_injective hdq hij
      rw [← himg]
      rfl
    rw [hprod_eq, Multiset.prod_X_sub_C_dvd_iff_le_roots hP, Multiset.le_iff_count]
    intro a
    by_cases ha : a ∈ R
    · have hc : R.val.count a = 1 := Multiset.count_eq_one_of_mem R.nodup ha
      rw [hc]
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      have hroot : (i : ZMod q) ∈ P.roots := by
        rw [Polynomial.mem_roots hP]
        simp only [P, Polynomial.IsRoot, Polynomial.eval_sub, nwPolynomial_eval]
        exact sub_eq_zero.mpr (hagree i hi)
      exact Multiset.one_le_count_iff_mem.mpr hroot
    · have hc : R.val.count a = 0 := Multiset.count_eq_zero.mpr ha
      rw [hc]
      exact Nat.zero_le _

/-- Degree of `∏ i ∈ I, (X - C (f i))` over any `[CommRing R] [IsDomain R]`. -/
theorem natDegree_finset_prod_X_sub_C {R α : Type*} [CommRing R] [IsDomain R] [DecidableEq α]
    (f : α → R) (I : Finset α) :
    (∏ i ∈ I, (Polynomial.X - Polynomial.C (f i))).natDegree = I.card := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I' hi ih =>
      have hM1 : Polynomial.Monic (Polynomial.X - Polynomial.C (f i)) := Polynomial.monic_X_sub_C _
      have hM2 : Polynomial.Monic (∏ j ∈ I', (Polynomial.X - Polynomial.C (f j))) :=
        Polynomial.monic_prod_X_sub_C f I'
      rw [Finset.prod_insert hi, hM1.natDegree_mul hM2, Polynomial.natDegree_X_sub_C, ih,
        Finset.card_insert_of_notMem hi]
      omega

/-- **Agreement fiber count:** for prime `q ≥ d`, fixed `c₁ : Fin e → ZMod q`, and `I ⊆ Fin d`
with `I.card ≤ e`, the number of `c₂ : Fin e → ZMod q` agreeing with `c₁` on every `i ∈ I` is
at most `q ^ (e - I.card)`. -/
theorem card_agreeOn_le {d q e : ℕ} (hq : Nat.Prime q) (hdq : d ≤ q)
    (I : Finset (Fin d)) (hIe : I.card ≤ e) (c₁ : Fin e → ZMod q) :
    have : NeZero q := ⟨hq.ne_zero⟩
    (Finset.univ.filter fun c₂ : Fin e → ZMod q =>
      ∀ i ∈ I, nwEval c₂ (i : ZMod q) = nwEval c₁ (i : ZMod q)).card ≤ q ^ (e - I.card) := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have : Fact q.Prime := ⟨hq⟩
  set S := Finset.univ.filter fun c₂ : Fin e → ZMod q =>
    ∀ i ∈ I, nwEval c₂ (i : ZMod q) = nwEval c₁ (i : ZMod q)
  set D := ∏ i ∈ I, (Polynomial.X - Polynomial.C (i : ZMod q))
  have hD_monic : D.Monic := Polynomial.monic_prod_X_sub_C (fun i : Fin d => (i : ZMod q)) I
  have hD_deg : D.natDegree = I.card :=
    natDegree_finset_prod_X_sub_C (fun i : Fin d => (i : ZMod q)) I
  have hquot : ∀ c₂ ∈ S, ∃ g : Fin (e - I.card) → ZMod q,
      nwPolynomial c₂ - nwPolynomial c₁ = D * nwPolynomial g := by
    intro c₂ hc₂
    obtain ⟨Q, hQ⟩ := prod_X_sub_C_dvd_sub hq hdq I (Finset.mem_filter.mp hc₂).2
    by_cases hQ0 : Q = 0
    · refine ⟨fun _ => 0, ?_⟩
      rw [hQ, hQ0, mul_zero]
      simp [nwPolynomial]
    · by_cases he0 : e = 0
      · exfalso
        subst he0
        have h0 : nwPolynomial c₂ - nwPolynomial c₁ = 0 := by simp [nwPolynomial]
        rw [h0] at hQ
        exact mul_ne_zero hD_monic.ne_zero hQ0 hQ.symm
      · have hPdeg : (nwPolynomial c₂ - nwPolynomial c₁).natDegree ≤ e - 1 :=
          (Polynomial.natDegree_sub_le _ _).trans
            (max_le (nwPolynomial_natDegree_le c₂) (nwPolynomial_natDegree_le c₁))
        have hQdeg : I.card + Q.natDegree ≤ e - 1 := by
          have hmul_deg := hD_monic.natDegree_mul' hQ0
          rw [hD_deg, ← hQ] at hmul_deg
          omega
        have hQlt : Q.natDegree < e - I.card := by omega
        have hQeq : Q = nwPolynomial (fun j : Fin (e - I.card) => Q.coeff j) := by
          ext k
          rw [coeff_nwPolynomial]
          split_ifs with hk
          · rfl
          · have hlt_k : Q.natDegree < k := by omega
            exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt_k
        exact ⟨fun j => Q.coeff j, by rw [hQ, ← hQeq]⟩
  have hle : S.card ≤ Fintype.card (Fin (e - I.card) → ZMod q) := by
    classical
    choose g hg using hquot
    rw [← Fintype.card_coe S]
    refine Fintype.card_le_of_injective (fun x => g x.1 x.2) ?_
    intro x y heq
    dsimp only at heq
    have hsub : nwPolynomial x.1 - nwPolynomial c₁ = nwPolynomial y.1 - nwPolynomial c₁ := by
      rw [hg x.1 x.2, hg y.1 y.2, heq]
    have hxy : nwPolynomial x.1 = nwPolynomial y.1 := by linear_combination hsub
    exact Subtype.ext (nwPolynomial_injective q e hxy)
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card] at hle
  exact hle

end DesignCounting

/-! ## Section 3: First/Second Moment, Isolation, and Simultaneous Averaging -/

section MomentAveraging

/-- Indicator event that `nwSet d q e c` survives `zeroKeep hb ω`. -/
def nwSurvive {d q e b : ℕ} (hb : 1 ≤ b) (ω : NWVar d q → Fin b)
    (c : Fin e → ZMod q) : Prop :=
  ∀ v ∈ nwSet d q e c, zeroKeep hb ω v

instance instDecidablePredNwSurvive {d q e b : ℕ} (hb : 1 ≤ b) (ω : NWVar d q → Fin b) :
    DecidablePred (nwSurvive (d := d) (q := q) (e := e) hb ω) :=
  fun _ => by unfold nwSurvive zeroKeep; infer_instance

/-- Set of surviving `NW` polynomials under `ω`. -/
def nwSurvivors {d q b : ℕ} (e : ℕ) [NeZero q] (hb : 1 ≤ b) (ω : NWVar d q → Fin b) :
    Finset (Fin e → ZMod q) :=
  Finset.univ.filter fun c => nwSurvive hb ω c

/-- `ω` preserves `nwSet d q e c` iff `ω ∈ zeroKeepSurvivors b hb (nwSet d q e c)`. -/
theorem nwSurvive_iff_mem_survivors {d q e b : ℕ} [NeZero q] (hb : 1 ≤ b)
    (ω : NWVar d q → Fin b) (c : Fin e → ZMod q) :
    nwSurvive hb ω c ↔ ω ∈ zeroKeepSurvivors b hb (nwSet d q e c) := by
  simp [nwSurvive, zeroKeep, zeroKeepSurvivors]

/-- **First moment of surviving `NW` monomials:**
`∑ ω, #(nwSurvivors e hb ω) = q^e · b^{N - d}`. -/
theorem sum_nwSurvivors_card {d q b : ℕ} (e : ℕ) (_hq : Nat.Prime q) [NeZero q] (hb : 1 ≤ b) :
    ∑ ω : NWVar d q → Fin b, (nwSurvivors e hb ω).card =
      q ^ e * b ^ (Fintype.card (NWVar d q) - d) := by
  classical
  have hswap : ∑ ω : NWVar d q → Fin b, (nwSurvivors e hb ω).card =
      ∑ c : Fin e → ZMod q, (zeroKeepSurvivors b hb (nwSet d q e c)).card := by
    simp_rw [nwSurvivors, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [zeroKeepSurvivors, Finset.card_filter]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hc : nwSurvive hb ω c
    · rw [ite_eq_left hc]
      exact (ite_eq_left fun v hv => hc v hv).symm
    · rw [ite_eq_right hc]
      exact (ite_eq_right fun h => hc fun v hv => h v hv).symm
  rw [hswap]
  have hterm : ∀ c : Fin e → ZMod q,
      (zeroKeepSurvivors b hb (nwSet d q e c)).card = b ^ (Fintype.card (NWVar d q) - d) := by
    intro c
    rw [card_zeroKeepSurvivors hb, card_nwSet]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, smul_eq_mul]

/-- Intersection of two `nwSet`s equals the `nwSet` image of their agreement indices in `Fin d`. -/
theorem nwSet_inter_eq_image {d q e : ℕ} (c₁ c₂ : Fin e → ZMod q) :
    nwSet d q e c₁ ∩ nwSet d q e c₂ =
      (Finset.univ.filter fun i : Fin d => nwEval c₂ (i : ZMod q) = nwEval c₁ (i : ZMod q)).image
        (fun i : Fin d => (i, nwEval c₁ (i : ZMod q))) := by
  ext v
  simp only [Finset.mem_inter, nwSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨⟨i, rfl⟩, ⟨j, hj⟩⟩
    obtain ⟨hji, hval⟩ := Prod.mk.inj hj
    rw [hji] at hval
    exact ⟨i, hval, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, rfl⟩, ⟨i, by simp [hi]⟩⟩

/-- **Fixed-`c₁` second-moment kernel bound:**
`(∑ c₂, b ^ #(nwSet c₁ ∩ nwSet c₂)) · 16 ≤ 16 · b ^ d + 17 · q ^ e`. -/
theorem sum_b_pow_inter_le {d q e b : ℕ} (hq : Nat.Prime q) (hdq : d ≤ q) (hed : e ≤ d)
    (hb : 1 ≤ b) (h32 : 32 * d * b ≤ q) (c₁ : Fin e → ZMod q) :
    have : NeZero q := ⟨hq.ne_zero⟩
    (∑ c₂ : Fin e → ZMod q, b ^ (nwSet d q e c₁ ∩ nwSet d q e c₂).card) * 16 ≤
      16 * b ^ d + 17 * q ^ e := by
  have : NeZero q := ⟨hq.ne_zero⟩
  set I₁₂ : (Fin e → ZMod q) → Finset (Fin d) := fun c₂ =>
    Finset.univ.filter fun i : Fin d => nwEval c₂ (i : ZMod q) = nwEval c₁ (i : ZMod q)
  have hcard_inter : ∀ c₂, (nwSet d q e c₁ ∩ nwSet d q e c₂).card = (I₁₂ c₂).card := by
    intro c₂
    rw [nwSet_inter_eq_image, Finset.card_image_of_injective _ fun i j h => (Prod.mk.inj h).1]
  simp_rw [hcard_inter]
  have hsplit : (∑ c₂ : Fin e → ZMod q, b ^ (I₁₂ c₂).card) =
      b ^ (I₁₂ c₁).card + ∑ c₂ ∈ Finset.univ.erase c₁, b ^ (I₁₂ c₂).card :=
    (Finset.add_sum_erase Finset.univ (fun c₂ => b ^ (I₁₂ c₂).card) (Finset.mem_univ c₁)).symm
  have hc1_card : (I₁₂ c₁).card = d := by
    have : I₁₂ c₁ = Finset.univ := by ext i; simp [I₁₂]
    rw [this, Finset.card_univ, Fintype.card_fin]
  have hneq_lt_e : ∀ c₂ ∈ Finset.univ.erase c₁, (I₁₂ c₂).card ≤ e - 1 := by
    intro c₂ hc₂
    rw [← hcard_inter c₂]
    exact nwSet_inter_card_le hq hdq (Finset.ne_of_mem_erase hc₂).symm
  have hexp : ∀ c₂, b ^ (I₁₂ c₂).card = ∑ S ∈ (I₁₂ c₂).powerset, (b - 1) ^ S.card :=
    fun c₂ => pow_card_eq_sum_powerset b hb (I₁₂ c₂)
  have hoff : (∑ c₂ ∈ Finset.univ.erase c₁, b ^ (I₁₂ c₂).card) ≤
      ∑ S ∈ (Finset.univ : Finset (Fin d)).powerset.filter (fun S => S.card < e),
        (b - 1) ^ S.card *
          (Finset.univ.filter fun c₂ : Fin e → ZMod q =>
            ∀ i ∈ S, nwEval c₂ (i : ZMod q) = nwEval c₁ (i : ZMod q)).card := by
    have hstep1 : (∑ c₂ ∈ Finset.univ.erase c₁, b ^ (I₁₂ c₂).card) =
        ∑ c₂ ∈ Finset.univ.erase c₁,
          ∑ S ∈ (Finset.univ : Finset (Fin d)).powerset.filter (fun S => S.card < e),
            if S ⊆ I₁₂ c₂ then (b - 1) ^ S.card else 0 := by
      refine Finset.sum_congr rfl fun c₂ hc₂ => ?_
      rw [hexp c₂, ← Finset.sum_filter]
      refine Finset.sum_subset ?_ ?_
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
        · have hSc := Finset.card_le_card (Finset.mem_powerset.mp hS)
          have hlt := hneq_lt_e c₂ hc₂
          rcases Nat.eq_zero_or_pos e with rfl | he
          · exfalso
            exact (Finset.ne_of_mem_erase hc₂) (Subsingleton.elim c₂ c₁)
          · omega
        · exact Finset.mem_powerset.mp hS
      · intro S hSf hns
        have hS := Finset.mem_filter.mp hSf
        exact absurd (Finset.mem_powerset.mpr hS.2) hns
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_le_sum fun S _ => ?_
    rw [← Finset.sum_filter]
    have hsub : ((Finset.univ.erase c₁).filter fun c₂ => S ⊆ I₁₂ c₂) ⊆
        Finset.univ.filter fun c₂ : Fin e → ZMod q =>
          ∀ i ∈ S, nwEval c₂ (i : ZMod q) = nwEval c₁ (i : ZMod q) := by
      intro c₂ hc₂
      have hc₂' := (Finset.mem_filter.mp hc₂).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
      exact (Finset.mem_filter.mp (hc₂' hi)).2
    calc ∑ _c₂ ∈ (Finset.univ.erase c₁).filter (fun c₂ => S ⊆ I₁₂ c₂), (b - 1) ^ S.card
        = ((Finset.univ.erase c₁).filter fun c₂ => S ⊆ I₁₂ c₂).card * (b - 1) ^ S.card := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = (b - 1) ^ S.card *
            ((Finset.univ.erase c₁).filter fun c₂ => S ⊆ I₁₂ c₂).card := Nat.mul_comm _ _
      _ ≤ (b - 1) ^ S.card *
            (Finset.univ.filter fun c₂ : Fin e → ZMod q =>
              ∀ i ∈ S, nwEval c₂ (i : ZMod q) = nwEval c₁ (i : ZMod q)).card :=
          Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
  have hfiber : (∑ S ∈ (Finset.univ : Finset (Fin d)).powerset.filter (fun S => S.card < e),
      (b - 1) ^ S.card * q ^ (e - S.card)) =
      ∑ s ∈ Finset.range e, d.choose s * (b - 1) ^ s * q ^ (e - s) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
      (fun S hS => Finset.mem_range.mpr (Finset.mem_filter.mp hS).2)]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hse : s < e := Finset.mem_range.mp hs
    have heq_set : ((Finset.univ : Finset (Fin d)).powerset.filter (fun S => S.card < e)).filter
        (fun S => S.card = s) = (Finset.univ : Finset (Fin d)).powersetCard s := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
        Finset.mem_powersetCard]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hse, h⟩⟩
    rw [heq_set]
    calc ∑ S ∈ (Finset.univ : Finset (Fin d)).powersetCard s, (b - 1) ^ S.card * q ^ (e - S.card)
        = ∑ _S ∈ (Finset.univ : Finset (Fin d)).powersetCard s, (b - 1) ^ s * q ^ (e - s) := by
          refine Finset.sum_congr rfl fun S hS => ?_
          rw [(Finset.mem_powersetCard.mp hS).2]
      _ = d.choose s * (b - 1) ^ s * q ^ (e - s) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_assoc]
  have hrange : (∑ S ∈ (Finset.univ : Finset (Fin d)).powerset.filter (fun S => S.card < e),
      (b - 1) ^ S.card *
        (Finset.univ.filter fun c₂ : Fin e → ZMod q =>
          ∀ i ∈ S, nwEval c₂ (i : ZMod q) = nwEval c₁ (i : ZMod q)).card) ≤
      ∑ s ∈ Finset.range e, d.choose s * (b - 1) ^ s * q ^ (e - s) := by
    rw [← hfiber]
    refine Finset.sum_le_sum fun S hS => ?_
    have hlt : S.card < e := (Finset.mem_filter.mp hS).2
    exact Nat.mul_le_mul_left _ (card_agreeOn_le hq hdq S hlt.le c₁)
  have hrange_bound : (∑ s ∈ Finset.range e, d.choose s * (b - 1) ^ s * q ^ (e - s)) * 16 ≤
      17 * q ^ e := by
    rcases Nat.eq_zero_or_pos e with rfl | he
    · simp
    · rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot he, show (0 + 1 : ℕ) = 1 by rfl]
      have hs0 : d.choose 0 * (b - 1) ^ 0 * q ^ (e - 0) = q ^ e := by simp
      rw [hs0, add_mul]
      have htail : (∑ s ∈ Finset.Ico 1 e, d.choose s * (b - 1) ^ s * q ^ (e - s)) * 16 ≤ q ^ e := by
        refine sum_ico_one_mul_sixteen_le e fun s hs => ?_
        have hse := (Finset.mem_Ico.mp hs).2
        have hchoose : d.choose s ≤ d ^ s := Nat.choose_le_pow d s
        have hb1 : (b - 1) ^ s ≤ b ^ s := Nat.pow_le_pow_left (Nat.sub_le _ _) _
        have h16 := sixteen_mul_two_pow_le_thirtytwo_pow (Finset.mem_Ico.mp hs).1
        calc 16 * (d.choose s * (b - 1) ^ s * q ^ (e - s)) * 2 ^ s
            = d.choose s * (b - 1) ^ s * q ^ (e - s) * (16 * 2 ^ s) := by ring
          _ ≤ d ^ s * b ^ s * q ^ (e - s) * 32 ^ s :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul hchoose hb1)) h16
          _ = (32 * d * b) ^ s * q ^ (e - s) := by rw [mul_pow, mul_pow]; ring
          _ ≤ q ^ s * q ^ (e - s) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h32 s)
          _ = q ^ e := by rw [← pow_add, Nat.add_sub_cancel' hse.le]
      omega
  calc (∑ c₂ : Fin e → ZMod q, b ^ (I₁₂ c₂).card) * 16
      = (b ^ d + ∑ c₂ ∈ Finset.univ.erase c₁, b ^ (I₁₂ c₂).card) * 16 := by
          rw [hsplit, hc1_card]
    _ = 16 * b ^ d + (∑ c₂ ∈ Finset.univ.erase c₁, b ^ (I₁₂ c₂).card) * 16 := by ring
    _ ≤ 16 * b ^ d +
          (∑ s ∈ Finset.range e, d.choose s * (b - 1) ^ s * q ^ (e - s)) * 16 :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (hoff.trans hrange)) _
    _ ≤ 16 * b ^ d + 17 * q ^ e := Nat.add_le_add_left hrange_bound _

private theorem ite_survive_and_eq {d q e b : ℕ} (hb : 1 ≤ b) (ω : NWVar d q → Fin b)
    (c₁ c₂ : Fin e → ZMod q)
    [d1 : Decidable (nwSurvive hb ω c₁ ∧ nwSurvive hb ω c₂)]
    [d2 : Decidable (∀ v ∈ nwSet d q e c₁ ∪ nwSet d q e c₂, ω v = ⟨0, hb⟩)] :
    @ite ℕ (nwSurvive hb ω c₁ ∧ nwSurvive hb ω c₂) d1 1 0 =
      @ite ℕ (∀ v ∈ nwSet d q e c₁ ∪ nwSet d q e c₂, ω v = ⟨0, hb⟩) d2 1 0 := by
  by_cases h1 : nwSurvive hb ω c₁ ∧ nwSurvive hb ω c₂ <;>
    by_cases h2 : ∀ v ∈ nwSet d q e c₁ ∪ nwSet d q e c₂, ω v = ⟨0, hb⟩
  · rw [ite_eq_left h1, ite_eq_left h2]
  · exfalso
    exact h2 fun v hv =>
      (Finset.mem_union.mp hv).elim (fun hv1 => h1.1 v hv1) (fun hv2 => h1.2 v hv2)
  · exfalso
    exact h1 ⟨fun v hv => h2 v (Finset.mem_union_left _ hv),
      fun v hv => h2 v (Finset.mem_union_right _ hv)⟩
  · rw [ite_eq_right h1, ite_eq_right h2]

/-- **Chebyshev survival bound:** strictly at most `(3/8) · b ^ N` choices of `ω` leave fewer
than `q ^ e / (2 b ^ d)` surviving `NW` monomials (in `ℕ`: `8 · #Bad ≤ 3 · b ^ N`). -/
theorem card_low_nwSurvivors_mul_eight_le {τ : ℕ} (P : KLSSParams τ) :
    8 * (Finset.univ.filter fun ω : NWVar P.d P.q → Fin P.b =>
      2 * P.b ^ P.d * (nwSurvivors P.e P.one_le_b ω).card < P.q ^ P.e).card ≤
        3 * P.b ^ Fintype.card (NWVar P.d P.q) := by
  set N := Fintype.card (NWVar P.d P.q) with hNdef
  set bd := P.b ^ P.d with hbd
  set qe := P.q ^ P.e
  set Bad := Finset.univ.filter fun ω : NWVar P.d P.q → Fin P.b =>
    2 * bd * (nwSurvivors P.e P.one_le_b ω).card < qe
  have hdN : 2 * P.d ≤ N := by
    rw [hNdef, card_NWVar]
    have hdq := P.d_le_q
    have hτ := P.htau
    have h2 : 2 ≤ P.q := le_trans (by rw [KLSSParams.d]; nlinarith) hdq
    rw [Nat.mul_comm 2 P.d]
    exact Nat.mul_le_mul_left P.d h2
  have hdN1 : P.d ≤ N := by omega
  have hsum_sq : ∑ ω : NWVar P.d P.q → Fin P.b, ((nwSurvivors P.e P.one_le_b ω).card) ^ 2 =
      P.b ^ (N - 2 * P.d) * ∑ c₁ : Fin P.e → ZMod P.q, ∑ c₂ : Fin P.e → ZMod P.q,
        P.b ^ (nwSet P.d P.q P.e c₁ ∩ nwSet P.d P.q P.e c₂).card := by
    have h1 : ∀ ω : NWVar P.d P.q → Fin P.b,
        ((nwSurvivors P.e P.one_le_b ω).card) ^ 2 =
        ∑ c₁ : Fin P.e → ZMod P.q, ∑ c₂ : Fin P.e → ZMod P.q,
          if nwSurvive P.one_le_b ω c₁ ∧ nwSurvive P.one_le_b ω c₂ then 1 else 0 := by
      intro ω
      rw [sq, nwSurvivors, Finset.card_filter, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => ?_
      by_cases hc1 : nwSurvive P.one_le_b ω c₁ <;> by_cases hc2 : nwSurvive P.one_le_b ω c₂ <;>
        simp [hc1, hc2]
    simp_rw [h1]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (NWVar P.d P.q → Fin P.b)))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c₂ _ => ?_
    have hunion : (nwSet P.d P.q P.e c₁ ∪ nwSet P.d P.q P.e c₂).card +
        (nwSet P.d P.q P.e c₁ ∩ nwSet P.d P.q P.e c₂).card = 2 * P.d := by
      rw [Finset.card_union_add_card_inter, card_nwSet, card_nwSet]
      ring
    have hcount : ∑ ω : NWVar P.d P.q → Fin P.b,
        (if nwSurvive P.one_le_b ω c₁ ∧ nwSurvive P.one_le_b ω c₂ then 1 else 0) =
        (zeroKeepSurvivors P.b P.one_le_b (nwSet P.d P.q P.e c₁ ∪ nwSet P.d P.q P.e c₂)).card := by
      rw [zeroKeepSurvivors, Finset.card_filter]
      refine Finset.sum_congr rfl fun ω _ => ?_
      exact ite_survive_and_eq P.one_le_b ω c₁ c₂
    rw [hcount, card_zeroKeepSurvivors P.one_le_b]
    have hexp : N - (nwSet P.d P.q P.e c₁ ∪ nwSet P.d P.q P.e c₂).card =
        (N - 2 * P.d) + (nwSet P.d P.q P.e c₁ ∩ nwSet P.d P.q P.e c₂).card := by omega
    rw [hexp, pow_add]
  have hsum_sq_bound : 16 * (∑ ω : NWVar P.d P.q → Fin P.b, ((nwSurvivors P.e P.one_le_b ω).card) ^ 2) *
      bd ^ 2 ≤ 16 * qe * bd * P.b ^ N + 17 * qe ^ 2 * P.b ^ N := by
    have hinner : (∑ c₁ : Fin P.e → ZMod P.q, ∑ c₂ : Fin P.e → ZMod P.q,
        P.b ^ (nwSet P.d P.q P.e c₁ ∩ nwSet P.d P.q P.e c₂).card) * 16 ≤
        qe * (16 * bd + 17 * qe) := by
      rw [Finset.sum_mul]
      calc ∑ c₁, (∑ c₂, P.b ^ (nwSet P.d P.q P.e c₁ ∩ nwSet P.d P.q P.e c₂).card) * 16
          ≤ ∑ _c₁ : Fin P.e → ZMod P.q, (16 * bd + 17 * qe) :=
            Finset.sum_le_sum fun c₁ _ =>
              sum_b_pow_inter_le P.hq P.d_le_q P.e_le_d P.one_le_b P.mul_d_b_le_q c₁
        _ = qe * (16 * bd + 17 * qe) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              ZMod.card, smul_eq_mul]
    have hbN2d : P.b ^ (N - 2 * P.d) * bd ^ 2 = P.b ^ N := by
      rw [hbd, ← pow_mul, show P.d * 2 = 2 * P.d by ring, ← pow_add, Nat.sub_add_cancel hdN]
    calc 16 * (∑ ω, ((nwSurvivors P.e P.one_le_b ω).card) ^ 2) * bd ^ 2
        = P.b ^ (N - 2 * P.d) * bd ^ 2 * ((∑ c₁, ∑ c₂,
            P.b ^ (nwSet P.d P.q P.e c₁ ∩ nwSet P.d P.q P.e c₂).card) * 16) := by
          rw [hsum_sq]; ring
      _ ≤ P.b ^ N * (qe * (16 * bd + 17 * qe)) := by
          rw [hbN2d]; exact Nat.mul_le_mul_left _ hinner
      _ = 16 * qe * bd * P.b ^ N + 17 * qe ^ 2 * P.b ^ N := by ring
  have h1st : bd * ∑ ω : NWVar P.d P.q → Fin P.b, (nwSurvivors P.e P.one_le_b ω).card =
      qe * P.b ^ N := by
    rw [sum_nwSurvivors_card P.e P.hq P.one_le_b]
    calc bd * (qe * P.b ^ (N - P.d)) = qe * (P.b ^ P.d * P.b ^ (N - P.d)) := by ring
      _ = qe * P.b ^ N := by rw [← pow_add, Nat.add_sub_cancel' hdN1]
  have hvarZ : 32 * ∑ ω : NWVar P.d P.q → Fin P.b,
        ((bd : ℤ) * (nwSurvivors P.e P.one_le_b ω).card - qe) ^ 2 ≤ 3 * (qe : ℤ) ^ 2 * P.b ^ N := by
    have hsumZ : ∑ ω : NWVar P.d P.q → Fin P.b,
        ((bd : ℤ) * (nwSurvivors P.e P.one_le_b ω).card - qe) ^ 2 =
        (bd : ℤ) ^ 2 * ∑ ω : NWVar P.d P.q → Fin P.b, ((nwSurvivors P.e P.one_le_b ω).card : ℤ) ^ 2 -
          2 * qe * (bd : ℤ) * ∑ ω : NWVar P.d P.q → Fin P.b, ((nwSurvivors P.e P.one_le_b ω).card : ℤ) +
          (P.b ^ N : ℤ) * qe ^ 2 := by
      have hexp_sq : ∀ ω : NWVar P.d P.q → Fin P.b,
          ((bd : ℤ) * (nwSurvivors P.e P.one_le_b ω).card - qe) ^ 2 =
          (bd : ℤ) ^ 2 * ((nwSurvivors P.e P.one_le_b ω).card : ℤ) ^ 2 -
            (2 * qe * (bd : ℤ)) * ((nwSurvivors P.e P.one_le_b ω).card : ℤ) +
            (qe : ℤ) ^ 2 := fun _ => by ring
      simp_rw [hexp_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcardN : (Fintype.card (NWVar P.d P.q → Fin P.b) : ℤ) = (P.b ^ N : ℤ) := by
        rw [Fintype.card_fun, Fintype.card_fin]
        push_cast
        rfl
      rw [hcardN]
    have h1stZ : (bd : ℤ) * ∑ ω : NWVar P.d P.q → Fin P.b,
        ((nwSurvivors P.e P.one_le_b ω).card : ℤ) = qe * P.b ^ N := by exact_mod_cast h1st
    have hsqZ : (16 : ℤ) * (∑ ω : NWVar P.d P.q → Fin P.b,
          ((nwSurvivors P.e P.one_le_b ω).card : ℤ) ^ 2) * bd ^ 2 ≤
        16 * qe * bd * P.b ^ N + 17 * qe ^ 2 * P.b ^ N := by exact_mod_cast hsum_sq_bound
    have h32bd : (32 : ℤ) * bd ≤ qe := by exact_mod_cast P.thirtytwo_b_pow_d_le_q_pow_e
    have hbn_nonneg : (0 : ℤ) ≤ P.b ^ N := by positivity
    have hqe_nonneg : (0 : ℤ) ≤ qe := by positivity
    calc 32 * ∑ ω, ((bd : ℤ) * (nwSurvivors P.e P.one_le_b ω).card - qe) ^ 2
        = 2 * (16 * (∑ ω, ((nwSurvivors P.e P.one_le_b ω).card : ℤ) ^ 2) * bd ^ 2) -
            64 * qe * ((bd : ℤ) * ∑ ω, ((nwSurvivors P.e P.one_le_b ω).card : ℤ)) +
            32 * (P.b ^ N : ℤ) * qe ^ 2 := by
          rw [hsumZ]
          ring
      _ ≤ 2 * (16 * qe * bd * P.b ^ N + 17 * qe ^ 2 * P.b ^ N) -
            64 * qe * (qe * P.b ^ N) + 32 * (P.b ^ N : ℤ) * qe ^ 2 := by
          rw [h1stZ]
          linarith
      _ = (32 * bd) * qe * P.b ^ N + 2 * (P.b ^ N : ℤ) * qe ^ 2 := by ring
      _ ≤ qe * qe * P.b ^ N + 2 * (P.b ^ N : ℤ) * qe ^ 2 := by
          have := mul_le_mul_of_nonneg_right h32bd (mul_nonneg hqe_nonneg hbn_nonneg)
          linarith
      _ = 3 * (qe : ℤ) ^ 2 * P.b ^ N := by ring
  have hbad_term : ∀ ω ∈ Bad,
      (qe : ℤ) ^ 2 ≤ 4 * ((bd : ℤ) * (nwSurvivors P.e P.one_le_b ω).card - qe) ^ 2 := by
    intro ω hω
    have hlt : 2 * bd * (nwSurvivors P.e P.one_le_b ω).card < qe := (Finset.mem_filter.mp hω).2
    have hltZ : (2 * bd : ℤ) * (nwSurvivors P.e P.one_le_b ω).card ≤ qe := by exact_mod_cast hlt.le
    have hdiff : (qe : ℤ) ≤ 2 * ((qe : ℤ) - bd * (nwSurvivors P.e P.one_le_b ω).card) := by linarith
    have hsq := sq_le_sq' (by linarith [show (0 : ℤ) ≤ qe from by positivity]) hdiff
    calc (qe : ℤ) ^ 2 ≤ (2 * ((qe : ℤ) - bd * (nwSurvivors P.e P.one_le_b ω).card)) ^ 2 := hsq
      _ = 4 * ((bd : ℤ) * (nwSurvivors P.e P.one_le_b ω).card - qe) ^ 2 := by ring
  have hcheb : (Bad.card : ℤ) * qe ^ 2 ≤
      4 * ∑ ω : NWVar P.d P.q → Fin P.b,
        ((bd : ℤ) * (nwSurvivors P.e P.one_le_b ω).card - qe) ^ 2 := by
    calc (Bad.card : ℤ) * qe ^ 2
        = ∑ _ω ∈ Bad, (qe : ℤ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ω ∈ Bad, 4 * ((bd : ℤ) * (nwSurvivors P.e P.one_le_b ω).card - qe) ^ 2 :=
          Finset.sum_le_sum hbad_term
      _ ≤ ∑ ω : NWVar P.d P.q → Fin P.b,
            4 * ((bd : ℤ) * (nwSurvivors P.e P.one_le_b ω).card - qe) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
      _ = 4 * ∑ ω, ((bd : ℤ) * (nwSurvivors P.e P.one_le_b ω).card - qe) ^ 2 := by
          rw [← Finset.mul_sum]
  have hfinZ : (8 * Bad.card : ℤ) * qe ^ 2 ≤ (3 * P.b ^ N : ℤ) * qe ^ 2 := by
    calc (8 * Bad.card : ℤ) * qe ^ 2 = 8 * ((Bad.card : ℤ) * qe ^ 2) := by ring
      _ ≤ 32 * ∑ ω, ((bd : ℤ) * (nwSurvivors P.e P.one_le_b ω).card - qe) ^ 2 := by linarith
      _ ≤ 3 * (qe : ℤ) ^ 2 * P.b ^ N := hvarZ
      _ = (3 * P.b ^ N : ℤ) * qe ^ 2 := by ring
  have hqe_pos : (0 : ℤ) < qe ^ 2 := by
    have : 0 < P.q := P.hq.pos
    have : 0 < qe := Nat.pow_pos this
    exact_mod_cast Nat.pow_pos this
  exact_mod_cast Int.le_of_mul_le_mul_right hfinZ hqe_pos

/-- Predicate that `c₁ ≠ c₂` agree on the `k`-element prefix `{0, …, k - 1}` of `Fin d`. -/
def nwAgreePrefix {d q e : ℕ} (k : ℕ) (hk : k ≤ d) (c₁ c₂ : Fin e → ZMod q) : Prop :=
  c₁ ≠ c₂ ∧ ∀ i : Fin k, nwEval c₁ ((i.castLE hk : Fin d) : ZMod q) =
    nwEval c₂ ((i.castLE hk : Fin d) : ZMod q)

instance instDecidablePredNwAgreePrefix {d q e : ℕ} (k : ℕ) (hk : k ≤ d)
    (c₁ c₂ : Fin e → ZMod q) : Decidable (nwAgreePrefix k hk c₁ c₂) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Number of colliding surviving `NW` pairs agreeing on the `k`-prefix under `ω`. -/
def nwCollPairs {d q b : ℕ} (e : ℕ) [NeZero q] (hb : 1 ≤ b) (k : ℕ) (hk : k ≤ d)
    (ω : NWVar d q → Fin b) : ℕ :=
  ((Finset.univ : Finset ((Fin e → ZMod q) × (Fin e → ZMod q))).filter fun p =>
    nwAgreePrefix k hk p.1 p.2 ∧ nwSurvive hb ω p.1 ∧ nwSurvive hb ω p.2).card

/-- **Colliding-pair expectation & Markov bound:** at most `b ^ N / 8` choices of `ω` have
`4 · b ^ d · nwCollPairs ≥ q ^ e`. -/
theorem card_coll_nwSurvivors_mul_eight_le {τ : ℕ} (P : KLSSParams τ) :
    8 * (Finset.univ.filter fun ω : NWVar P.d P.q → Fin P.b =>
      P.q ^ P.e ≤ 4 * P.b ^ P.d * nwCollPairs P.e P.one_le_b P.k P.k_le_d ω).card ≤
        P.b ^ Fintype.card (NWVar P.d P.q) := by
  have hkd : P.k ≤ P.d := P.k_le_d
  set N := Fintype.card (NWVar P.d P.q) with hNdef
  set bd := P.b ^ P.d
  set qe := P.q ^ P.e
  have hdN : 2 * P.d ≤ N := by
    rw [hNdef, card_NWVar]
    have h2 : 2 ≤ P.q := le_trans (by rw [KLSSParams.d]; nlinarith [P.htau]) P.d_le_q
    rw [Nat.mul_comm 2 P.d]
    exact Nat.mul_le_mul_left P.d h2
  set KFin : Finset (Fin P.d) := Finset.univ.image fun i : Fin P.k => i.castLE hkd
  have hKcard : KFin.card = P.k := by
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hkd),
      Finset.card_univ, Fintype.card_fin]
  have hsum_coll : ∑ ω : NWVar P.d P.q → Fin P.b, nwCollPairs P.e P.one_le_b P.k hkd ω =
      P.b ^ (N - 2 * P.d) *
        ∑ c₁ : Fin P.e → ZMod P.q,
          ∑ c₂ ∈ Finset.univ.filter (fun c₂ => nwAgreePrefix P.k hkd c₁ c₂),
            P.b ^ (nwSet P.d P.q P.e c₁ ∩ nwSet P.d P.q P.e c₂).card := by
    have h1 : ∀ ω, nwCollPairs P.e P.one_le_b P.k hkd ω =
        ∑ c₁ : Fin P.e → ZMod P.q,
          ∑ c₂ ∈ Finset.univ.filter (fun c₂ => nwAgreePrefix P.k hkd c₁ c₂),
            if nwSurvive P.one_le_b ω c₁ ∧ nwSurvive P.one_le_b ω c₂ then 1 else 0 := by
      intro ω
      rw [nwCollPairs, Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c₁ _ => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun c₂ _ => ?_
      by_cases h1 : nwAgreePrefix P.k hkd c₁ c₂ <;>
        by_cases h2 : nwSurvive P.one_le_b ω c₁ <;>
        by_cases h3 : nwSurvive P.one_le_b ω c₂ <;> simp [h1, h2, h3]
    simp_rw [h1]
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c₂ _ => ?_
    have hunion : (nwSet P.d P.q P.e c₁ ∪ nwSet P.d P.q P.e c₂).card +
        (nwSet P.d P.q P.e c₁ ∩ nwSet P.d P.q P.e c₂).card = 2 * P.d := by
      rw [Finset.card_union_add_card_inter, card_nwSet, card_nwSet]
      ring
    have hcount : ∑ ω : NWVar P.d P.q → Fin P.b,
        (if nwSurvive P.one_le_b ω c₁ ∧ nwSurvive P.one_le_b ω c₂ then 1 else 0) =
        (zeroKeepSurvivors P.b P.one_le_b (nwSet P.d P.q P.e c₁ ∪ nwSet P.d P.q P.e c₂)).card := by
      rw [zeroKeepSurvivors, Finset.card_filter]
      refine Finset.sum_congr rfl fun ω _ => ?_
      exact ite_survive_and_eq P.one_le_b ω c₁ c₂
    rw [hcount, card_zeroKeepSurvivors P.one_le_b]
    have hexp : N - (nwSet P.d P.q P.e c₁ ∪ nwSet P.d P.q P.e c₂).card =
        (N - 2 * P.d) + (nwSet P.d P.q P.e c₁ ∩ nwSet P.d P.q P.e c₂).card := by omega
    rw [hexp, pow_add]
  have hinner_coll : ∀ c₁ : Fin P.e → ZMod P.q,
      ∑ c₂ ∈ Finset.univ.filter (fun c₂ => nwAgreePrefix P.k hkd c₁ c₂),
        P.b ^ (nwSet P.d P.q P.e c₁ ∩ nwSet P.d P.q P.e c₂).card ≤
      2 * P.b ^ P.k * P.q ^ (P.e - P.k) := by
    intro c₁
    set I₁₂ : (Fin P.e → ZMod P.q) → Finset (Fin P.d) := fun c₂ =>
      Finset.univ.filter fun i : Fin P.d => nwEval c₂ (i : ZMod P.q) = nwEval c₁ (i : ZMod P.q)
    have hcard_inter : ∀ c₂, (nwSet P.d P.q P.e c₁ ∩ nwSet P.d P.q P.e c₂).card = (I₁₂ c₂).card := by
      intro c₂
      rw [nwSet_inter_eq_image, Finset.card_image_of_injective _ fun i j h => (Prod.mk.inj h).1]
    have hsub_K : ∀ c₂, nwAgreePrefix P.k hkd c₁ c₂ → KFin ⊆ I₁₂ c₂ := by
      intro c₂ hc₂ i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hc₂.2 j).symm⟩
    have hstep1 : ∑ c₂ ∈ Finset.univ.filter (fun c₂ => nwAgreePrefix P.k hkd c₁ c₂),
          P.b ^ (nwSet P.d P.q P.e c₁ ∩ nwSet P.d P.q P.e c₂).card =
        P.b ^ P.k * ∑ c₂ ∈ Finset.univ.filter (fun c₂ => nwAgreePrefix P.k hkd c₁ c₂),
          P.b ^ ((I₁₂ c₂) \ KFin).card := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c₂ hc₂ => ?_
      rw [hcard_inter c₂]
      have hsK := hsub_K c₂ (Finset.mem_filter.mp hc₂).2
      have hsplit : (I₁₂ c₂).card = P.k + ((I₁₂ c₂) \ KFin).card := by
        rw [← hKcard, add_comm, Finset.card_sdiff_add_card_eq_card hsK]
      rw [hsplit, pow_add]
    rw [hstep1, show 2 * P.b ^ P.k * P.q ^ (P.e - P.k) =
      P.b ^ P.k * (2 * P.q ^ (P.e - P.k)) by ring]
    refine Nat.mul_le_mul_left _ ?_
    have hlt_ek : ∀ c₂, nwAgreePrefix P.k hkd c₁ c₂ → ((I₁₂ c₂) \ KFin).card < P.e - P.k := by
      intro c₂ hc₂
      have hsK := hsub_K c₂ hc₂
      have hinter : (I₁₂ c₂).card ≤ P.e - 1 := by
        rw [← hcard_inter c₂]
        exact nwSet_inter_card_le P.hq P.d_le_q hc₂.1
      have hcard_sdiff : ((I₁₂ c₂) \ KFin).card + P.k = (I₁₂ c₂).card := by
        rw [← hKcard, Finset.card_sdiff_add_card_eq_card hsK]
      have hke := P.k_lt_e
      omega
    have hoff : ∑ c₂ ∈ Finset.univ.filter (fun c₂ => nwAgreePrefix P.k hkd c₁ c₂),
          P.b ^ ((I₁₂ c₂) \ KFin).card ≤
        ∑ S ∈ (Finset.univ \ KFin).powerset.filter (fun S => S.card < P.e - P.k),
          (P.b - 1) ^ S.card *
            (Finset.univ.filter fun c₂ : Fin P.e → ZMod P.q =>
              ∀ i ∈ KFin ∪ S, nwEval c₂ (i : ZMod P.q) = nwEval c₁ (i : ZMod P.q)).card := by
      have hsum_eq : ∑ c₂ ∈ Finset.univ.filter (fun c₂ => nwAgreePrefix P.k hkd c₁ c₂),
            P.b ^ ((I₁₂ c₂) \ KFin).card =
          ∑ c₂ ∈ Finset.univ.filter (fun c₂ => nwAgreePrefix P.k hkd c₁ c₂),
            ∑ S ∈ (Finset.univ \ KFin).powerset.filter (fun S => S.card < P.e - P.k),
              if S ⊆ (I₁₂ c₂) \ KFin then (P.b - 1) ^ S.card else 0 := by
        refine Finset.sum_congr rfl fun c₂ hc₂ => ?_
        rw [pow_card_eq_sum_powerset P.b P.one_le_b, ← Finset.sum_filter]
        refine Finset.sum_subset ?_ ?_
        · intro S hS
          simp only [Finset.mem_filter, Finset.mem_powerset]
          have hsub := Finset.mem_powerset.mp hS
          refine ⟨⟨Finset.subset_sdiff.mpr ⟨Finset.subset_univ _,
            Finset.disjoint_of_subset_left hsub Finset.sdiff_disjoint⟩,
            (Finset.card_le_card hsub).trans_lt (hlt_ek c₂ (Finset.mem_filter.mp hc₂).2)⟩, hsub⟩
        · intro S hSf hns
          exact absurd (Finset.mem_powerset.mpr (Finset.mem_filter.mp hSf).2) hns
      rw [hsum_eq, Finset.sum_comm]
      refine Finset.sum_le_sum fun S hS => ?_
      rw [← Finset.sum_filter]
      have hsub : ((Finset.univ.filter (fun c₂ => nwAgreePrefix P.k hkd c₁ c₂)).filter
          (fun c₂ => S ⊆ (I₁₂ c₂) \ KFin)) ⊆
          Finset.univ.filter fun c₂ : Fin P.e → ZMod P.q =>
            ∀ i ∈ KFin ∪ S, nwEval c₂ (i : ZMod P.q) = nwEval c₁ (i : ZMod P.q) := by
        intro c₂ hc₂
        obtain ⟨hc2p, hc2s⟩ := Finset.mem_filter.mp hc₂
        have hsK := hsub_K c₂ (Finset.mem_filter.mp hc2p).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
        rcases Finset.mem_union.mp hi with hiK | hiS
        · exact (Finset.mem_filter.mp (hsK hiK)).2
        · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hc2s hiS)).1).2
      calc ∑ _c₂ ∈ (Finset.univ.filter (fun c₂ => nwAgreePrefix P.k hkd c₁ c₂)).filter
              (fun c₂ => S ⊆ (I₁₂ c₂) \ KFin), (P.b - 1) ^ S.card
          = (P.b - 1) ^ S.card * ((Finset.univ.filter (fun c₂ => nwAgreePrefix P.k hkd c₁ c₂)).filter
              (fun c₂ => S ⊆ (I₁₂ c₂) \ KFin)).card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ (P.b - 1) ^ S.card * (Finset.univ.filter fun c₂ : Fin P.e → ZMod P.q =>
              ∀ i ∈ KFin ∪ S, nwEval c₂ (i : ZMod P.q) = nwEval c₁ (i : ZMod P.q)).card :=
            Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
    have hdisj : ∀ S ∈ (Finset.univ \ KFin).powerset.filter (fun S => S.card < P.e - P.k),
        Disjoint KFin S ∧ S.card < P.e - P.k := by
      intro S hS
      have h1 := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
      exact ⟨Finset.disjoint_of_subset_right h1 Finset.sdiff_disjoint.symm,
        (Finset.mem_filter.mp hS).2⟩
    have hagree_S : ∑ S ∈ (Finset.univ \ KFin).powerset.filter (fun S => S.card < P.e - P.k),
          (P.b - 1) ^ S.card *
            (Finset.univ.filter fun c₂ : Fin P.e → ZMod P.q =>
              ∀ i ∈ KFin ∪ S, nwEval c₂ (i : ZMod P.q) = nwEval c₁ (i : ZMod P.q)).card ≤
        ∑ S ∈ (Finset.univ \ KFin).powerset.filter (fun S => S.card < P.e - P.k),
          (P.b - 1) ^ S.card * P.q ^ (P.e - P.k - S.card) := by
      refine Finset.sum_le_sum fun S hS => ?_
      obtain ⟨hdKS, hSlt⟩ := hdisj S hS
      have hcardU : (KFin ∪ S).card = P.k + S.card := by
        rw [Finset.card_union_of_disjoint hdKS, hKcard]
      have hle_e : (KFin ∪ S).card ≤ P.e := by omega
      have hle := card_agreeOn_le P.hq P.d_le_q (KFin ∪ S) hle_e c₁
      rw [hcardU, show P.e - (P.k + S.card) = P.e - P.k - S.card by omega] at hle
      exact Nat.mul_le_mul_left _ hle
    have hfiber : ∑ S ∈ (Finset.univ \ KFin).powerset.filter (fun S => S.card < P.e - P.k),
          (P.b - 1) ^ S.card * P.q ^ (P.e - P.k - S.card) =
        ∑ s ∈ Finset.range (P.e - P.k), (P.d - P.k).choose s * (P.b - 1) ^ s * P.q ^ (P.e - P.k - s) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
        (fun S hS => Finset.mem_range.mpr (Finset.mem_filter.mp hS).2)]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hse : s < P.e - P.k := Finset.mem_range.mp hs
      have heq_set : ((Finset.univ \ KFin).powerset.filter (fun S => S.card < P.e - P.k)).filter
          (fun S => S.card = s) = (Finset.univ \ KFin).powersetCard s := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hse⟩, h.2⟩⟩
      rw [heq_set]
      calc ∑ S ∈ (Finset.univ \ KFin).powersetCard s, (P.b - 1) ^ S.card * P.q ^ (P.e - P.k - S.card)
          = ∑ _S ∈ (Finset.univ \ KFin).powersetCard s, (P.b - 1) ^ s * P.q ^ (P.e - P.k - s) := by
            refine Finset.sum_congr rfl fun S hS => ?_
            rw [(Finset.mem_powersetCard.mp hS).2]
        _ = (P.d - P.k).choose s * (P.b - 1) ^ s * P.q ^ (P.e - P.k - s) := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ_sdiff,
              Fintype.card_fin, hKcard, smul_eq_mul, mul_assoc]
    have hgeom : ∑ s ∈ Finset.range (P.e - P.k),
          (P.d - P.k).choose s * (P.b - 1) ^ s * P.q ^ (P.e - P.k - s) ≤
        2 * P.q ^ (P.e - P.k) := by
      refine sum_range_le_two_mul (P.e - P.k) fun s hs => ?_
      have hse := Finset.mem_range.mp hs
      have hchoose : (P.d - P.k).choose s ≤ P.d ^ s :=
        (Nat.choose_le_choose s (Nat.sub_le _ _)).trans (Nat.choose_le_pow P.d s)
      have hb1 : (P.b - 1) ^ s ≤ P.b ^ s := Nat.pow_le_pow_left (Nat.sub_le _ _) _
      calc (P.d - P.k).choose s * (P.b - 1) ^ s * P.q ^ (P.e - P.k - s) * 32 ^ s
          ≤ P.d ^ s * P.b ^ s * P.q ^ (P.e - P.k - s) * 32 ^ s :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hchoose hb1))
        _ = (32 * P.d * P.b) ^ s * P.q ^ (P.e - P.k - s) := by rw [mul_pow, mul_pow]; ring
        _ ≤ P.q ^ s * P.q ^ (P.e - P.k - s) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left P.mul_d_b_le_q s)
        _ = P.q ^ (P.e - P.k) := by rw [← pow_add, Nat.add_sub_cancel' hse.le]
    exact hoff.trans (hagree_S.trans (hfiber ▸ hgeom))
  have hsum_bound : 32 * bd * ∑ ω : NWVar P.d P.q → Fin P.b, nwCollPairs P.e P.one_le_b P.k hkd ω ≤
      qe * P.b ^ N := by
    have hle_tot : ∑ ω : NWVar P.d P.q → Fin P.b, nwCollPairs P.e P.one_le_b P.k hkd ω ≤
        P.b ^ (N - 2 * P.d) * (qe * (2 * P.b ^ P.k * P.q ^ (P.e - P.k))) := by
      rw [hsum_coll]
      refine Nat.mul_le_mul_left _ ?_
      calc ∑ c₁ : Fin P.e → ZMod P.q, _
          ≤ ∑ _c₁ : Fin P.e → ZMod P.q, (2 * P.b ^ P.k * P.q ^ (P.e - P.k)) :=
            Finset.sum_le_sum fun c₁ _ => hinner_coll c₁
        _ = qe * (2 * P.b ^ P.k * P.q ^ (P.e - P.k)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              ZMod.card, smul_eq_mul]
    have hscale := P.collision_scale_le
    have hq_exp : P.q ^ (P.e - P.k) * P.q ^ P.k = qe := by
      rw [← pow_add, Nat.sub_add_cancel P.k_lt_e.le]
    have hb_exp : P.b ^ (N - 2 * P.d) * bd * bd = P.b ^ N := by
      dsimp only [bd]
      rw [← pow_add, ← pow_add, show N - 2 * P.d + P.d + P.d = N by omega]
    have hqpos : 0 < P.q ^ P.k := Nat.pow_pos P.hq.pos
    refine Nat.le_of_mul_le_mul_right ?_ hqpos
    calc 32 * bd * (∑ ω, nwCollPairs P.e P.one_le_b P.k hkd ω) * P.q ^ P.k
        ≤ 32 * bd * (P.b ^ (N - 2 * P.d) * (qe * (2 * P.b ^ P.k * P.q ^ (P.e - P.k)))) *
            P.q ^ P.k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle_tot)
      _ = (P.b ^ (N - 2 * P.d) * bd) * (64 * qe * P.b ^ P.k) * (P.q ^ (P.e - P.k) * P.q ^ P.k) := by
          ring
      _ ≤ (P.b ^ (N - 2 * P.d) * bd) * (bd * P.q ^ P.k) * qe := by
          rw [hq_exp]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hscale)
      _ = qe * (P.b ^ (N - 2 * P.d) * bd * bd) * P.q ^ P.k := by ring
      _ = qe * P.b ^ N * P.q ^ P.k := by rw [hb_exp]
  set BadC := Finset.univ.filter fun ω : NWVar P.d P.q → Fin P.b =>
    qe ≤ 4 * bd * nwCollPairs P.e P.one_le_b P.k hkd ω
  have hmarkov : BadC.card * qe ≤
      4 * bd * ∑ ω : NWVar P.d P.q → Fin P.b, nwCollPairs P.e P.one_le_b P.k hkd ω := by
    calc BadC.card * qe = ∑ _ω ∈ BadC, qe := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ ω ∈ BadC, 4 * bd * nwCollPairs P.e P.one_le_b P.k hkd ω :=
          Finset.sum_le_sum fun ω hω => (Finset.mem_filter.mp hω).2
      _ ≤ ∑ ω : NWVar P.d P.q → Fin P.b, 4 * bd * nwCollPairs P.e P.one_le_b P.k hkd ω :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = 4 * bd * ∑ ω, nwCollPairs P.e P.one_le_b P.k hkd ω := by rw [← Finset.mul_sum]
  have hqepos : 0 < qe := Nat.pow_pos P.hq.pos
  refine Nat.le_of_mul_le_mul_right ?_ hqepos
  calc 8 * BadC.card * qe = 8 * (BadC.card * qe) := by ring
    _ ≤ 32 * bd * ∑ ω, nwCollPairs P.e P.one_le_b P.k hkd ω := by linarith
    _ ≤ P.b ^ N * qe := by rw [mul_comm qe (P.b ^ N)] at hsum_bound; exact hsum_bound

/-- **Simultaneous existence of a good zeroing assignment `ω`:** if `Φ` has fewer than
`b^{τ+1} / 4` bottom monomials of support `≥ τ + 1`, then there exists `ω : NWVar d q → Fin b`
that simultaneously:
1. annihilates every bottom monomial of `Φ` with support `≥ τ + 1`,
2. leaves at least `q^e / (2 b^d)` surviving `NW` monomials, and
3. has fewer than `q^e / (4 b^d)` colliding pairs sharing the `k`-prefix. -/
theorem exists_good_zeroKeep {τ : ℕ} (P : KLSSParams τ)
    (bad : Finset (NWVar P.d P.q →₀ ℕ))
    (hbad : ∀ μ ∈ bad, τ + 1 ≤ μ.support.card)
    (hbad_card : 4 * bad.card < P.b ^ (τ + 1)) :
    ∃ ω : NWVar P.d P.q → Fin P.b,
      (∀ μ ∈ bad, ∃ v ∈ μ.support, ¬ zeroKeep P.one_le_b ω v) ∧
      P.q ^ P.e ≤ 2 * P.b ^ P.d * (nwSurvivors P.e P.one_le_b ω).card ∧
      4 * P.b ^ P.d * nwCollPairs P.e P.one_le_b P.k P.k_le_d ω < P.q ^ P.e := by
  have hkd : P.k ≤ P.d := P.k_le_d
  set N := Fintype.card (NWVar P.d P.q) with hNdef
  set B1 := bad.biUnion fun μ => zeroKeepSurvivors P.b P.one_le_b μ.support
  set B2 := Finset.univ.filter fun ω : NWVar P.d P.q → Fin P.b =>
    2 * P.b ^ P.d * (nwSurvivors P.e P.one_le_b ω).card < P.q ^ P.e
  set B3 := Finset.univ.filter fun ω : NWVar P.d P.q → Fin P.b =>
    P.q ^ P.e ≤ 4 * P.b ^ P.d * nwCollPairs P.e P.one_le_b P.k hkd ω
  have hB1 : 4 * B1.card < P.b ^ N := by
    have hbt : 0 < P.b ^ (τ + 1) := Nat.pow_pos P.one_le_b
    refine Nat.lt_of_mul_lt_mul_right (a := P.b ^ (τ + 1)) ?_
    calc 4 * B1.card * P.b ^ (τ + 1)
        ≤ 4 * ((∑ μ ∈ bad, (zeroKeepSurvivors P.b P.one_le_b μ.support).card) * P.b ^ (τ + 1)) := by
          rw [mul_assoc]
          exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ Finset.card_biUnion_le)
      _ = 4 * ∑ μ ∈ bad, (zeroKeepSurvivors P.b P.one_le_b μ.support).card * P.b ^ (τ + 1) := by
          rw [Finset.sum_mul]
      _ ≤ 4 * ∑ _μ ∈ bad, P.b ^ N :=
          Nat.mul_le_mul_left 4 (Finset.sum_le_sum fun μ hμ =>
            card_zeroKeepSurvivors_mul_le P.one_le_b μ (hbad μ hμ))
      _ = (4 * bad.card) * P.b ^ N := by rw [Finset.sum_const, smul_eq_mul]; ring
      _ < P.b ^ (τ + 1) * P.b ^ N := Nat.mul_lt_mul_of_pos_right hbad_card (Nat.pow_pos P.one_le_b)
      _ = P.b ^ N * P.b ^ (τ + 1) := Nat.mul_comm _ _
  have hB2 : 8 * B2.card ≤ 3 * P.b ^ N := by
    rw [hNdef]
    exact card_low_nwSurvivors_mul_eight_le P
  have hB3 : 8 * B3.card ≤ P.b ^ N := by
    rw [hNdef]
    exact card_coll_nwSurvivors_mul_eight_le P
  have hunion : (B1 ∪ (B2 ∪ B3)).card < Fintype.card (NWVar P.d P.q → Fin P.b) := by
    rw [Fintype.card_fun, Fintype.card_fin, ← hNdef]
    have h8 : 8 * (B1 ∪ (B2 ∪ B3)).card < 8 * P.b ^ N := by
      calc 8 * (B1 ∪ (B2 ∪ B3)).card
          ≤ 8 * (B1.card + (B2.card + B3.card)) :=
            Nat.mul_le_mul_left 8 ((Finset.card_union_le _ _).trans
              (Nat.add_le_add_left (Finset.card_union_le _ _) _))
        _ = 2 * (4 * B1.card) + 8 * B2.card + 8 * B3.card := by ring
        _ < 2 * P.b ^ N + 3 * P.b ^ N + P.b ^ N := by omega
        _ = 6 * P.b ^ N := by ring
        _ ≤ 8 * P.b ^ N := by omega
    omega
  obtain ⟨ω, -, hω⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (t := Finset.univ) (s := B1 ∪ (B2 ∪ B3)) (by rw [Finset.card_univ]; exact hunion)
  have hnot1 : ω ∉ B1 := fun h => hω (Finset.mem_union_left _ h)
  have hnot2 : ω ∉ B2 := fun h => hω (Finset.mem_union_right _ (Finset.mem_union_left _ h))
  have hnot3 : ω ∉ B3 := fun h => hω (Finset.mem_union_right _ (Finset.mem_union_right _ h))
  refine ⟨ω, ?_, ?_, ?_⟩
  · intro μ hμ
    have hns : ω ∉ zeroKeepSurvivors P.b P.one_le_b μ.support :=
      fun h => hnot1 (Finset.mem_biUnion.mpr ⟨μ, hμ, h⟩)
    rw [zeroKeepSurvivors, Finset.mem_filter] at hns
    simp only [Finset.mem_univ, true_and, not_forall] at hns
    obtain ⟨v, hv, hne⟩ := hns
    exact ⟨v, hv, fun hk => hne hk⟩
  · simp only [B2, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot2
    exact hnot2
  · simp only [B3, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot3
    exact hnot3

end MomentAveraging

/-! ## Section 4: Isolated Trail Derivatives and Subsampled Cauchy–Schwarz -/

section TrailLowerBound

/-- Prefix variable list of `c : Fin e → ZMod q` on indices `Fin k`. -/
def prefixList (d q e k : ℕ) (hk : k ≤ d) (c : Fin e → ZMod q) : List (NWVar d q) :=
  List.ofFn fun i : Fin k => (i.castLE hk, nwEval c ((i.castLE hk : Fin d) : ZMod q))

/-- Prefix set of `c` on `Fin k`. -/
def prefixSet (d q e k : ℕ) (hk : k ≤ d) (c : Fin e → ZMod q) : Finset (NWVar d q) :=
  Finset.univ.image fun i : Fin k => (i.castLE hk, nwEval c ((i.castLE hk : Fin d) : ZMod q))

/-- Trail variable set of `c` on coordinates `i ≥ k` inside `Fin d`. -/
def nwTrail (d q e k : ℕ) (c : Fin e → ZMod q) : Finset (NWVar d q) :=
  (Finset.univ.filter fun i : Fin d => k ≤ i.1).image
    fun i : Fin d => (i, nwEval c (i : ZMod q))

/-- `nwSet` partitions disjointly into `prefixSet` and `nwTrail`. -/
theorem nwSet_eq_prefixSet_union_nwTrail (d q e k : ℕ) (hk : k ≤ d) (c : Fin e → ZMod q) :
    nwSet d q e c = prefixSet d q e k hk c ∪ nwTrail d q e k c ∧
    Disjoint (prefixSet d q e k hk c) (nwTrail d q e k c) := by
  refine ⟨?_, ?_⟩
  · ext ⟨i, y⟩
    simp only [nwSet, prefixSet, nwTrail, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      Finset.mem_filter, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨j, rfl, rfl⟩
      by_cases hj : j.1 < k
      · exact Or.inl ⟨⟨j.1, hj⟩, rfl, rfl⟩
      · exact Or.inr ⟨j, by omega, rfl, rfl⟩
    · rintro (⟨j, rfl, rfl⟩ | ⟨j, _, rfl, rfl⟩)
      · exact ⟨j.castLE hk, rfl, rfl⟩
      · exact ⟨j, rfl, rfl⟩
  · rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp hv1
    obtain ⟨j2, hj2, heq⟩ := Finset.mem_image.mp hv2
    have h1 := (Prod.mk.inj heq).1
    have hj1lt : (j1.castLE hk : Fin d).1 < k := j1.2
    have hj2ge : k ≤ j2.1 := (Finset.mem_filter.mp hj2).2
    omega

/-- Cardinality of `nwTrail d q e k c` is `d - k`. -/
theorem card_nwTrail (d q e k : ℕ) (_hk : k ≤ d) (c : Fin e → ZMod q) :
    (nwTrail d q e k c).card = d - k := by
  rw [nwTrail, Finset.card_image_of_injective _ fun i j h => (Prod.mk.inj h).1]
  have hsub : (Finset.univ.filter fun i : Fin d => k ≤ i.1) =
      (Finset.Ico k d).attach.image (fun x => ⟨x.1, (Finset.mem_Ico.mp x.2).2⟩) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, Finset.mem_Ico, Fin.ext_iff]
    constructor
    · intro hi
      exact ⟨i.1, ⟨hi, i.2⟩, rfl⟩
    · rintro ⟨x, ⟨hx1, _⟩, rfl⟩
      exact hx1
  rw [hsub, Finset.card_image_of_injective]
  · rw [Finset.card_attach, Nat.card_Ico]
  · intro x y h
    exact Subtype.ext (Fin.ext_iff.mp h)

/-- Distinct `c₁ ≠ c₂` have trail symmetric difference at least `d - k - (e - 1)`. -/
theorem card_nwTrail_sdiff_ge {d q e k : ℕ} (hq : Nat.Prime q) (hdq : d ≤ q) (hk : k ≤ d)
    {c₁ c₂ : Fin e → ZMod q} (hne : c₁ ≠ c₂) :
    d - k - (e - 1) ≤ (nwTrail d q e k c₂ \ nwTrail d q e k c₁).card := by
  have hsub : nwTrail d q e k c₁ ∩ nwTrail d q e k c₂ ⊆ nwSet d q e c₁ ∩ nwSet d q e c₂ :=
    Finset.inter_subset_inter
      (fun v hv => (nwSet_eq_prefixSet_union_nwTrail d q e k hk c₁).1 ▸ Finset.mem_union_right _ hv)
      (fun v hv => (nwSet_eq_prefixSet_union_nwTrail d q e k hk c₂).1 ▸ Finset.mem_union_right _ hv)
  have hinter : (nwTrail d q e k c₁ ∩ nwTrail d q e k c₂).card ≤ e - 1 :=
    (Finset.card_le_card hsub).trans (nwSet_inter_card_le hq hdq hne)
  have hsdiff : (nwTrail d q e k c₂ \ nwTrail d q e k c₁).card +
      (nwTrail d q e k c₁ ∩ nwTrail d q e k c₂).card = d - k := by
    rw [Finset.inter_comm, Finset.card_sdiff_add_card_inter, card_nwTrail d q e k hk]
  omega

/-- Zeroed `NW` polynomial restricts cleanly to the sum over `nwSurvivors`. -/
theorem nwPoly_zeroOut_eq (F : Type) [Field F] {d q e b : ℕ} [NeZero q]
    (hb : 1 ≤ b) (ω : NWVar d q → Fin b) :
    zeroOutVar F (zeroKeep hb ω) (nwPoly F d q e) =
      ∑ c ∈ nwSurvivors e hb ω, mlMono F (nwSet d q e c) := by
  unfold nwPoly
  rw [map_sum, nwSurvivors, Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hs : nwSurvive hb ω c
  · simp only [hs, ↓reduceIte]
    rw [mlMono, zeroOutVar_monomial_of_forall]
    intro v hv
    rw [support_setExp] at hv
    exact hs v hv
  · simp only [hs, ↓reduceIte]
    rw [mlMono, zeroOutVar_monomial_of_exists]
    simp only [nwSurvive, not_forall] at hs
    obtain ⟨v, hv, hnk⟩ := hs
    exact ⟨v, by rwa [support_setExp], hnk⟩

/-- `prefixList` is duplicate-free. -/
theorem prefixList_nodup {d q e k : ℕ} (hk : k ≤ d) (c : Fin e → ZMod q) :
    (prefixList d q e k hk c).Nodup := by
  rw [prefixList, List.nodup_ofFn]
  intro i j hij
  exact Fin.castLE_injective hk (Prod.mk.inj hij).1

/-- Removing `prefixList` from `nwSet` leaves `nwTrail`. -/
theorem nwSet_sdiff_prefixList (d q e k : ℕ) (hk : k ≤ d) (c : Fin e → ZMod q) :
    nwSet d q e c \ (prefixList d q e k hk c).toFinset = nwTrail d q e k c := by
  have hpref : (prefixList d q e k hk c).toFinset = prefixSet d q e k hk c := by
    ext v
    simp only [prefixList, prefixSet, List.mem_toFinset, List.mem_ofFn', Set.mem_range,
      Finset.mem_image, Finset.mem_univ, true_and]
  rw [hpref]
  have hpart := nwSet_eq_prefixSet_union_nwTrail d q e k hk c
  rw [hpart.1, Finset.union_sdiff_cancel_left hpart.2]

/-- Membership of `prefixList c` in `nwSet c'` holds iff `c` and `c'` agree on `Fin k`. -/
theorem prefixList_mem_nwSet_iff {d q e k : ℕ} (hk : k ≤ d) (c c' : Fin e → ZMod q) :
    (∀ v ∈ prefixList d q e k hk c, v ∈ nwSet d q e c') ↔
      ∀ i : Fin k, nwEval c' ((i.castLE hk : Fin d) : ZMod q) =
        nwEval c ((i.castLE hk : Fin d) : ZMod q) := by
  constructor
  · intro hall i
    have hmem : (i.castLE hk, nwEval c ((i.castLE hk : Fin d) : ZMod q)) ∈
        prefixList d q e k hk c := by
      rw [prefixList, List.mem_ofFn']
      exact ⟨i, rfl⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hall _ hmem)
    obtain ⟨hji, hval⟩ := Prod.mk.inj hj
    rw [hji] at hval
    exact hval
  · intro hagree v hv
    rw [prefixList, List.mem_ofFn'] at hv
    obtain ⟨i, rfl⟩ := hv
    exact Finset.mem_image.mpr ⟨i.castLE hk, Finset.mem_univ _, Prod.ext rfl (hagree i)⟩

/-- **Isolated trail derivative:** for any surviving `c` that has NO colliding `c' ≠ c`
in `nwSurvivors` agreeing with `c` on `Fin k`, differentiating `zeroOutVar F (zeroKeep hb ω) (nwPoly F d q e)`
along `prefixList c` yields the single trail monomial `mlMono F (nwTrail d q e k c)`. -/
theorem ldv_prefixList_nwZeroOut (F : Type) [Field F] {d q e k b : ℕ} [NeZero q]
    (hk : k ≤ d) (hb : 1 ≤ b) (ω : NWVar d q → Fin b) (c : Fin e → ZMod q)
    (hc_surv : nwSurvive hb ω c)
    (hc_iso : ∀ c' : Fin e → ZMod q, nwSurvive hb ω c' → ¬ nwAgreePrefix k hk c c') :
    ldv F (prefixList d q e k hk c) (zeroOutVar F (zeroKeep hb ω) (nwPoly F d q e)) =
      mlMono F (nwTrail d q e k c) := by
  rw [nwPoly_zeroOut_eq F hb ω, ldv_finset_sum]
  simp_rw [ldv_mlMono]
  have hmem_surv : c ∈ nwSurvivors e hb ω := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_surv⟩
  rw [Finset.sum_eq_single c]
  · split_ifs with hcond
    · rw [nwSet_sdiff_prefixList]
    · exact absurd ⟨prefixList_nodup hk c, (prefixList_mem_nwSet_iff hk c c).mpr fun _ => rfl⟩ hcond
  · intro c' hc' hne
    split_ifs with hcond
    · exfalso
      have hc's : nwSurvive hb ω c' := (Finset.mem_filter.mp hc').2
      apply hc_iso c' hc's
      refine ⟨hne.symm, fun i => ?_⟩
      exact ((prefixList_mem_nwSet_iff hk c c').mp hcond.2 i).symm
    · rfl
  · intro hns
    exact absurd hmem_surv hns

/-- The isolated survivors of `ω`: surviving `c` having no colliding partner `c' ≠ c` in
`nwSurvivors e hb ω` agreeing on `Fin k`. -/
def nwIsolated {d q b : ℕ} (e : ℕ) [NeZero q] (hb : 1 ≤ b) (k : ℕ) (hk : k ≤ d)
    (ω : NWVar d q → Fin b) : Finset (Fin e → ZMod q) :=
  (nwSurvivors e hb ω).filter fun c =>
    ∀ c' : Fin e → ZMod q, nwSurvive hb ω c' → ¬ nwAgreePrefix k hk c c'

/-- Every surviving `c` not in `nwIsolated` contributes at least one colliding pair to `nwCollPairs`. -/
theorem card_nwIsolated_ge {d q b : ℕ} (e : ℕ) [NeZero q] (hb : 1 ≤ b) (k : ℕ) (hk : k ≤ d)
    (ω : NWVar d q → Fin b) :
    (nwSurvivors e hb ω).card ≤ (nwIsolated e hb k hk ω).card + nwCollPairs e hb k hk ω := by
  classical
  set nonIso := (nwSurvivors e hb ω).filter (fun c =>
    ∃ c' : Fin e → ZMod q, nwSurvive hb ω c' ∧ nwAgreePrefix k hk c c') with hnonIso
  have hsplit : (nwSurvivors e hb ω).card = (nwIsolated e hb k hk ω).card + nonIso.card := by
    rw [nwIsolated, hnonIso]
    have hdisj : Disjoint
        ((nwSurvivors e hb ω).filter fun c =>
          ∀ c', nwSurvive hb ω c' → ¬ nwAgreePrefix k hk c c')
        ((nwSurvivors e hb ω).filter fun c =>
          ∃ c', nwSurvive hb ω c' ∧ nwAgreePrefix k hk c c') := by
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      obtain ⟨c', hcs, hca⟩ := (Finset.mem_filter.mp hc2).2
      exact (Finset.mem_filter.mp hc1).2 c' hcs hca
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext c
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hc
      by_cases h : ∀ c', nwSurvive hb ω c' → ¬ nwAgreePrefix k hk c c'
      · exact Or.inl ⟨hc, h⟩
      · push Not at h
        exact Or.inr ⟨hc, h⟩
    · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
  have hmap : nonIso.card ≤ nwCollPairs e hb k hk ω := by
    have hex : ∀ c ∈ nonIso, ∃ c' : Fin e → ZMod q,
        nwAgreePrefix k hk c c' ∧ nwSurvive hb ω c ∧ nwSurvive hb ω c' := by
      intro c hc
      obtain ⟨hc1, c', hcs, hca⟩ := Finset.mem_filter.mp hc
      exact ⟨c', hca, (Finset.mem_filter.mp hc1).2, hcs⟩
    choose partner hp using hex
    rw [← Fintype.card_coe nonIso, nwCollPairs, ← Fintype.card_coe]
    refine Fintype.card_le_of_injective
      (fun x : nonIso => ⟨(x.1, partner x.1 x.2),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp x.1 x.2⟩⟩)
      (fun x y hxy => Subtype.ext (Prod.mk.inj (congrArg Subtype.val hxy)).1)
  omega

/-- Every shadow monomial of an isolated trail lies in `pspdSpace`. -/
theorem mlMono_mem_pspdSpace_of_mem_nwShadow (F : Type) [Field F] {d q e k b ℓ : ℕ}
    [NeZero q] (hk : k ≤ d) (hb : 1 ≤ b) (ω : NWVar d q → Fin b)
    (c : Fin e → ZMod q) (hc_surv : nwSurvive hb ω c)
    (hc_iso : ∀ c' : Fin e → ZMod q, nwSurvive hb ω c' → ¬ nwAgreePrefix k hk c c')
    {W : Finset (NWVar d q)} (hW : W ∈ shadow (nwTrail d q e k c) ℓ) :
    mlMono F W ∈ pspdSpace F k ℓ (zeroOutVar F (zeroKeep hb ω) (nwPoly F d q e)) := by
  obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hW
  have hU' := Finset.mem_powersetCard.mp hU
  have hdis : Disjoint U (nwTrail d q e k c) :=
    Finset.disjoint_of_subset_left hU'.1 Finset.sdiff_disjoint
  have hlen : (prefixList d q e k hk c).length = k := by simp [prefixList]
  have h := mlProj_mul_ldv_mem_pspdSpace F
    (fun i : Fin k => (prefixList d q e k hk c).get ⟨i.1, by rw [hlen]; exact i.2⟩)
    hU'.2 (zeroOutVar F (zeroKeep hb ω) (nwPoly F d q e))
  have hofFn : List.ofFn (fun i : Fin k =>
      (prefixList d q e k hk c).get ⟨i.1, by rw [hlen]; exact i.2⟩) = prefixList d q e k hk c := by
    dsimp only [prefixList]
    simp
  rw [hofFn, ldv_prefixList_nwZeroOut F hk hb ω c hc_surv hc_iso,
    mlMono_mul_of_disjoint F hdis, mlProj_mlMono] at h
  exact h

/-- **Subsampled Cauchy–Schwarz `PSPD` lower bound:** if `T ⊆ nwIsolated` has cardinality
`M = (8 d)^{d / 2}` and `a = N - (d - k)` with `8 d ℓ ≤ a`, then
`M · C(a, ℓ) ≤ 2 · PSPD_{k, ℓ}(zeroOutVar F (zeroKeep hb ω) (nwPoly F d q e))`. -/
theorem nw_zeroOut_pspdDim_lb (F : Type) [Field F] {τ : ℕ} (P : KLSSParams τ)
    (ω : NWVar P.d P.q → Fin P.b)
    (T : Finset (Fin P.e → ZMod P.q))
    (hT_iso : ∀ c ∈ T, nwSurvive P.one_le_b ω c ∧
      ∀ c' : Fin P.e → ZMod P.q, nwSurvive P.one_le_b ω c' →
        ¬ nwAgreePrefix P.k P.k_le_d c c')
    (hT_card : T.card = (8 * P.d) ^ (P.d / 2))
    (ℓ : ℕ)
    (hℓ_le_a : ℓ ≤ Fintype.card (NWVar P.d P.q) - (P.d - P.k))
    (h8dℓ : 8 * P.d * ℓ ≤ Fintype.card (NWVar P.d P.q) - (P.d - P.k)) :
    (8 * P.d) ^ (P.d / 2) *
        (Fintype.card (NWVar P.d P.q) - (P.d - P.k)).choose ℓ ≤
      2 * pspdDim F P.k ℓ
        (zeroOutVar F (zeroKeep P.one_le_b ω) (nwPoly F P.d P.q P.e)) := by
  have hkd : P.k ≤ P.d := P.k_le_d
  set N := Fintype.card (NWVar P.d P.q) with hNdef
  set a := N - (P.d - P.k) with ha_def
  set M := (8 * P.d) ^ (P.d / 2) with hMdef
  set A : (Fin P.e → ZMod P.q) → Finset (Finset (NWVar P.d P.q)) :=
    fun c => shadow (nwTrail P.d P.q P.e P.k c) ℓ
  have hcardA : ∀ c, (A c).card = a.choose ℓ := by
    intro c
    simp only [A, card_shadow, card_nwTrail P.d P.q P.e P.k hkd, ha_def, hNdef]
  set S := M * a.choose ℓ with hSdef
  have hsum : ∑ c ∈ T, (A c).card = S := by
    simp_rw [hcardA, Finset.sum_const, hT_card, smul_eq_mul, hSdef]
  set U := (T.biUnion A).card
  have hUle : U ≤ pspdDim F P.k ℓ
      (zeroOutVar F (zeroKeep P.one_le_b ω) (nwPoly F P.d P.q P.e)) := by
    refine card_le_pspdDim_of_mlMono_mem F P.k ℓ _ _ fun W hW => ?_
    obtain ⟨c, hcT, hcW⟩ := Finset.mem_biUnion.mp hW
    obtain ⟨hcs, hci⟩ := hT_iso c hcT
    exact mlMono_mem_pspdSpace_of_mem_nwShadow F hkd P.one_le_b ω c hcs hci hcW
  have hCS_base := PNP.KayalShiftedPDDetPermLB.finset_biUnion_card_cauchy_schwarz
    (fun c : T => A c.1)
  have hS_sub : (∑ c : T, (A c.1).card) = S := by
    have := Finset.sum_attach T (fun c => (A c).card)
    rw [← Finset.univ_eq_attach] at this
    rw [this, hsum]
  have hU_sub : (Finset.univ.biUnion fun c : T => A c.1).card = U := by
    congr 1
    ext W
    simp [Finset.mem_biUnion]
  set R := ∑ c₁ ∈ T, ∑ c₂ ∈ T, (A c₁ ∩ A c₂).card with hRdef
  have hR_sub : (∑ c₁ : T, ∑ c₂ : T, (A c₁.1 ∩ A c₂.1).card) = R := by
    have h1 := Finset.sum_attach T (fun c₁ => ∑ c₂ : T, (A c₁ ∩ A c₂.1).card)
    rw [← Finset.univ_eq_attach] at h1
    rw [h1, hRdef]
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    have h2 := Finset.sum_attach T (fun c₂ => (A c₁ ∩ A c₂).card)
    rw [← Finset.univ_eq_attach] at h2
    exact h2
  change (∑ σ : T, ((A σ.1).card : ℚ)) ^ 2 ≤
    ((Finset.univ.biUnion fun σ : T => A σ.1).card : ℚ) *
      ∑ σ : T, ∑ τ_1 : T, ((A σ.1 ∩ A τ_1.1).card : ℚ) at hCS_base
  norm_cast at hCS_base
  rw [hS_sub, hU_sub, hR_sub] at hCS_base
  have hCS : S ^ 2 ≤ U * R := hCS_base
  have hdiff_ge : P.d / 2 ≤ P.d - P.k - (P.e - 1) := by
    have hτ := P.htau
    set t2 := τ ^ 2
    have hτ2 : 36 ≤ t2 := by dsimp only [t2]; nlinarith
    have htle : τ ≤ t2 := by dsimp only [t2]; nlinarith
    have heq_d : P.d = 64 * t2 := rfl
    have heq_k : P.k = 8 * τ := rfl
    have heq_e : P.e = 16 * t2 := rfl
    have hd2 : P.d / 2 = 32 * t2 := by rw [heq_d]; omega
    rw [hd2, heq_d, heq_k, heq_e]
    omega
  have ha_pos_top : 0 < a := by
    have hN : N = P.d * P.q := card_NWVar P.d P.q
    have hd1 : 1 ≤ P.d := by rw [KLSSParams.d]; nlinarith [P.htau]
    have h2 : 2 ≤ P.q := le_trans (by rw [KLSSParams.d]; nlinarith [P.htau]) P.d_le_q
    rw [ha_def, hN]
    have hmul : 2 * P.d ≤ P.d * P.q := by rw [Nat.mul_comm 2 P.d]; exact Nat.mul_le_mul_left P.d h2
    omega
  have hM_inter : ∀ c₁ c₂ : Fin P.e → ZMod P.q, c₁ ≠ c₂ →
      (A c₁ ∩ A c₂).card * M ≤ a.choose ℓ := by
    intro c₁ c₂ hne
    have hsdiff := hdiff_ge.trans (card_nwTrail_sdiff_ge P.hq P.d_le_q hkd hne)
    have hlen1 : ℓ ≤ N - (nwTrail P.d P.q P.e P.k c₁).card := by
      rwa [card_nwTrail P.d P.q P.e P.k hkd]
    have hsh := card_shadow_inter_mul_le (nwTrail P.d P.q P.e P.k c₁)
      (nwTrail P.d P.q P.e P.k c₂) ℓ hlen1
    rw [card_nwTrail P.d P.q P.e P.k hkd, ← ha_def] at hsh
    set r := (nwTrail P.d P.q P.e P.k c₂ \ nwTrail P.d P.q P.e P.k c₁).card with hrdef
    have hpow_le : M * ℓ ^ r ≤ a ^ r := by
      have h8r : M * ℓ ^ (P.d / 2) ≤ a ^ (P.d / 2) := by
        rw [hMdef, ← mul_pow]
        exact Nat.pow_le_pow_left h8dℓ _
      have hℓa : ℓ ^ (r - P.d / 2) ≤ a ^ (r - P.d / 2) := Nat.pow_le_pow_left hℓ_le_a _
      calc M * ℓ ^ r = M * (ℓ ^ (P.d / 2) * ℓ ^ (r - P.d / 2)) := by
            rw [← pow_add, Nat.add_sub_cancel' hsdiff]
        _ = (M * ℓ ^ (P.d / 2)) * ℓ ^ (r - P.d / 2) := by ring
        _ ≤ a ^ (P.d / 2) * a ^ (r - P.d / 2) := Nat.mul_le_mul h8r hℓa
        _ = a ^ r := by rw [← pow_add, Nat.add_sub_cancel' hsdiff]
    have har_pos : 0 < a ^ r := Nat.pow_pos ha_pos_top
    refine Nat.le_of_mul_le_mul_right ?_ har_pos
    calc (A c₁ ∩ A c₂).card * M * a ^ r = ((A c₁ ∩ A c₂).card * a ^ r) * M := by ring
      _ ≤ (a.choose ℓ * ℓ ^ r) * M := Nat.mul_le_mul_right M hsh
      _ = a.choose ℓ * (M * ℓ ^ r) := by ring
      _ ≤ a.choose ℓ * a ^ r := Nat.mul_le_mul_left _ hpow_le
  have hrow : ∀ c₁ ∈ T, (∑ c₂ ∈ T, (A c₁ ∩ A c₂).card) ≤ 2 * a.choose ℓ := by
    intro c₁ hc₁
    have hsplit : ∑ c₂ ∈ T, (A c₁ ∩ A c₂).card =
        (A c₁).card + ∑ c₂ ∈ T.erase c₁, (A c₁ ∩ A c₂).card := by
      have h := (Finset.add_sum_erase T (fun c₂ => (A c₁ ∩ A c₂).card) hc₁).symm
      rwa [Finset.inter_self] at h
    have hMpos : 0 < M := by
      have hd1 : 0 < 8 * P.d := by
        have hτ := P.htau
        rw [KLSSParams.d]
        nlinarith only [hτ]
      dsimp only [M]
      exact Nat.pow_pos hd1
    have hoff : (∑ c₂ ∈ T.erase c₁, (A c₁ ∩ A c₂).card) * M ≤ T.card * a.choose ℓ := by
      rw [Finset.sum_mul]
      calc ∑ c₂ ∈ T.erase c₁, (A c₁ ∩ A c₂).card * M
          ≤ ∑ _c₂ ∈ T.erase c₁, a.choose ℓ :=
            Finset.sum_le_sum fun c₂ hc₂ => hM_inter c₁ c₂ (Finset.ne_of_mem_erase hc₂).symm
        _ = (T.erase c₁).card * a.choose ℓ := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ T.card * a.choose ℓ := Nat.mul_le_mul_right _ Finset.card_erase_le
    have hoff' : (∑ c₂ ∈ T.erase c₁, (A c₁ ∩ A c₂).card) ≤ a.choose ℓ := by
      rw [hT_card, mul_comm M (a.choose ℓ)] at hoff
      exact Nat.le_of_mul_le_mul_right hoff hMpos
    rw [hsplit, hcardA]
    omega
  have hR_le : R ≤ 2 * S := by
    calc R = ∑ c₁ ∈ T, ∑ c₂ ∈ T, (A c₁ ∩ A c₂).card := rfl
      _ ≤ ∑ _c₁ ∈ T, 2 * a.choose ℓ := Finset.sum_le_sum hrow
      _ = 2 * (T.card * a.choose ℓ) := by rw [Finset.sum_const, smul_eq_mul]; ring
      _ = 2 * S := by rw [hT_card]
  rcases Nat.eq_zero_or_pos S with hS0 | hSpos
  · rw [hS0]
    exact Nat.zero_le _
  · have hmul : S * S ≤ S * (2 * U) := by
      calc S * S = S ^ 2 := by ring
        _ ≤ U * R := hCS
        _ ≤ U * (2 * S) := Nat.mul_le_mul_left U hR_le
        _ = S * (2 * U) := by ring
    exact (Nat.le_of_mul_le_mul_left hmul hSpos).trans (Nat.mul_le_mul_left 2 hUle)

end TrailLowerBound

/-! ## Section 5: Unrestricted Homogeneous Depth-4 `N^{Ω(√d)}` Lower Bound -/

section MainTheorem

private theorem nat_succ_le_two_pow : ∀ k : ℕ, k + 1 ≤ 2 ^ k
  | 0 => by simp
  | k + 1 => by
      have := nat_succ_le_two_pow k
      rw [pow_succ']
      omega

private theorem klss_nSmall_le {τ : ℕ} (P : KLSSParams τ) : nSmall P.d P.k ≤ P.base ^ P.k := by
  have hterm : ∀ j ∈ Finset.range (P.k + 1), P.d.choose j ≤ P.d ^ P.k := by
    intro j hj
    have hjk : j ≤ P.k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hdpos : 1 ≤ P.d := by rw [KLSSParams.d]; nlinarith [P.htau]
    exact (Nat.choose_le_pow P.d j).trans (Nat.pow_le_pow_right hdpos hjk)
  have hsum : nSmall P.d P.k ≤ (P.k + 1) * P.d ^ P.k := by
    rw [nSmall]
    calc ∑ r ∈ Finset.range (P.k + 1), P.d.choose r
        ≤ ∑ _r ∈ Finset.range (P.k + 1), P.d ^ P.k := Finset.sum_le_sum hterm
      _ = (P.k + 1) * P.d ^ P.k := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hk_pow : P.k + 1 ≤ 32 ^ P.k :=
    (nat_succ_le_two_pow P.k).trans (Nat.pow_le_pow_left (by omega) _)
  calc nSmall P.d P.k ≤ (P.k + 1) * P.d ^ P.k := hsum
    _ ≤ 32 ^ P.k * P.d ^ P.k := Nat.mul_le_mul_right _ hk_pow
    _ = P.base ^ P.k := by rw [← mul_pow, KLSSParams.base]

private theorem klss_four_le_base_pow {τ : ℕ} (P : KLSSParams τ) :
    4 ^ (P.d / 2) ≤ P.base ^ (4 * τ ^ 2) := by
  have hd_even : P.d = 2 * (P.d / 2) := by rw [KLSSParams.d]; omega
  have h4pow : 4 ^ (P.d / 2) = 2 ^ P.d := by
    calc 4 ^ (P.d / 2) = (2 ^ 2) ^ (P.d / 2) := by norm_num
      _ = 2 ^ (2 * (P.d / 2)) := by rw [← pow_mul]
      _ = 2 ^ P.d := by rw [← hd_even]
  rw [h4pow]
  have hτ := P.htau
  have hτ2 : 36 ≤ τ ^ 2 := by nlinarith
  have h2_16 : 2 ^ 16 ≤ P.base := by
    rw [KLSSParams.base, KLSSParams.d]
    have hmul : 65536 ≤ 32 * (64 * τ ^ 2) := by omega
    exact hmul
  calc 2 ^ P.d = (2 ^ 16) ^ (4 * τ ^ 2) := by
        rw [← pow_mul, KLSSParams.d]
        ring_nf
    _ ≤ P.base ^ (4 * τ ^ 2) := Nat.pow_le_pow_left h2_16 _

/-- **Arithmetic cancellation core:** if `4 · Φ.size < b^{τ+1}`, then comparing the subsampled
`PSPD` lower bound against `pspdDim_zeroOut_le` yields a contradiction for all `τ ≥ 6`. -/
private theorem klss_size_contradiction {τ : ℕ} (P : KLSSParams τ) {sz : ℕ}
    (hsize : 4 * sz < P.b ^ (τ + 1))
    (hM_le : (8 * P.d) ^ (P.d / 2) ≤
      4 * sz * nSmall P.d P.k * (P.k * τ + 1) * P.base ^ (P.k * τ)) : False := by
  have hbase_gt1 : 1 < P.base := by rw [KLSSParams.base, KLSSParams.d]; nlinarith [P.htau]
  have hbase_pos : 1 ≤ P.base := hbase_gt1.le
  have hnsmall : nSmall P.d P.k ≤ P.base ^ P.k := klss_nSmall_le P
  have hkt1 : P.k * τ + 1 ≤ P.base := by
    rw [KLSSParams.k, KLSSParams.base, KLSSParams.d]
    nlinarith [P.htau]
  have h4_le_base : 4 ^ (P.d / 2) ≤ P.base ^ (4 * τ ^ 2) := klss_four_le_base_pow P
  have h4M_eq : (8 * P.d) ^ (P.d / 2) * 4 ^ (P.d / 2) = P.base ^ (P.d / 2) := by
    rw [← mul_pow, KLSSParams.base, show 8 * P.d * 4 = 32 * P.d by ring]
  have hpos2 : 0 < P.base ^ P.k := Nat.pow_pos hbase_pos
  have hpos3 : 0 < P.base := hbase_pos
  have hpos4 : 0 < P.base ^ (P.k * τ) := Nat.pow_pos hbase_pos
  have hpos5 : 0 < P.base ^ (4 * τ ^ 2) := Nat.pow_pos hbase_pos
  have hpow1 : 4 * sz * nSmall P.d P.k * (P.k * τ + 1) * P.base ^ (P.k * τ) * 4 ^ (P.d / 2) ≤
      4 * sz * P.base ^ P.k * P.base * P.base ^ (P.k * τ) * P.base ^ (4 * τ ^ 2) :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ hnsmall) hkt1)) h4_le_base
  have hpow2 : 4 * sz * P.base ^ P.k * P.base * P.base ^ (P.k * τ) * P.base ^ (4 * τ ^ 2) <
      P.b ^ (τ + 1) * P.base ^ P.k * P.base * P.base ^ (P.k * τ) * P.base ^ (4 * τ ^ 2) :=
    Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hsize hpos2) hpos3) hpos4) hpos5
  have hpow3 : P.b ^ (τ + 1) * P.base ^ P.k * P.base * P.base ^ (P.k * τ) * P.base ^ (4 * τ ^ 2) =
      P.base ^ ((2 * P.k - 2) * (τ + 1) + P.k + 1 + P.k * τ + 4 * τ ^ 2) := by
    rw [KLSSParams.b, ← pow_mul, ← pow_add]
    nth_rw 2 [← pow_one P.base]
    rw [← pow_add, ← pow_add, ← pow_add]
  have hpow_total : P.base ^ (P.d / 2) <
      P.base ^ ((2 * P.k - 2) * (τ + 1) + P.k + 1 + P.k * τ + 4 * τ ^ 2) := by
    calc P.base ^ (P.d / 2) = (8 * P.d) ^ (P.d / 2) * 4 ^ (P.d / 2) := h4M_eq.symm
      _ ≤ (4 * sz * nSmall P.d P.k * (P.k * τ + 1) * P.base ^ (P.k * τ)) * 4 ^ (P.d / 2) :=
          Nat.mul_le_mul_right _ hM_le
      _ ≤ _ := hpow1
      _ < _ := hpow2
      _ = _ := hpow3
  have hexp_lt : P.d / 2 < (2 * P.k - 2) * (τ + 1) + P.k + 1 + P.k * τ + 4 * τ ^ 2 :=
    (Nat.pow_lt_pow_iff_right hbase_gt1).mp hpow_total
  have hτ := P.htau
  have hk2 : 2 ≤ 2 * P.k := by rw [KLSSParams.k]; omega
  have hk2' : 2 ≤ 2 * (8 * τ) := by rw [KLSSParams.k] at hk2; exact hk2
  rw [KLSSParams.d, show 64 * τ ^ 2 / 2 = 32 * τ ^ 2 by omega, KLSSParams.k] at hexp_lt
  zify [hk2'] at hexp_lt
  nlinarith [show (6 : ℤ) ≤ τ from by exact_mod_cast hτ]

/-- Core contradiction for `KLSS '14/'17`: no homogeneous depth-4 circuit `Φ` of size
`< P.b^{τ+1} / 4` can compute `nwPoly F P.d P.q P.e`. -/
theorem klss_contradiction_of_size_lt (F : Type) [Field F] {τ : ℕ} (P : KLSSParams τ)
    (Φ : D4Circuit F (NWVar P.d P.q)) (hΦ : Φ.IsHomog P.d)
    (heval : Φ.eval = nwPoly F P.d P.q P.e)
    (hsize : 4 * Φ.size < P.b ^ (τ + 1)) : False := by
  have : NeZero P.q := ⟨P.hq.ne_zero⟩
  have hkd : P.k ≤ P.d := by have := P.k_lt_e; have := P.e_le_d; omega
  set N := Fintype.card (NWVar P.d P.q)
  set bad := Φ.bottomMonos.filter fun μ => τ + 1 ≤ μ.support.card
  have hbad_card : 4 * bad.card < P.b ^ (τ + 1) := by
    calc 4 * bad.card ≤ 4 * Φ.bottomMonos.card := Nat.mul_le_mul_left 4 (Finset.card_filter_le _ _)
      _ ≤ 4 * Φ.size := Nat.mul_le_mul_left 4 (Nat.le_add_left _ _)
      _ < P.b ^ (τ + 1) := hsize
  obtain ⟨ω, hω_kill, hω_surv, hω_coll⟩ := exists_good_zeroKeep P bad
    (fun μ hμ => (Finset.mem_filter.mp hμ).2) hbad_card
  have hM_le_iso : (8 * P.d) ^ (P.d / 2) ≤ (nwIsolated P.e P.one_le_b P.k hkd ω).card := by
    have h1 := card_nwIsolated_ge P.e P.one_le_b P.k hkd ω
    have h4M : 4 * P.b ^ P.d * (8 * P.d) ^ (P.d / 2) ≤ P.q ^ P.e := by
      rw [mul_assoc, mul_comm (P.b ^ P.d) ((8 * P.d) ^ (P.d / 2)), ← mul_assoc]
      exact P.subsample_le_expected
    have hbd_pos : 0 < P.b ^ P.d := Nat.pow_pos P.one_le_b
    have h2x : 4 * P.b ^ P.d * nwCollPairs P.e P.one_le_b P.k hkd ω =
        2 * (2 * P.b ^ P.d * nwCollPairs P.e P.one_le_b P.k hkd ω) := by ring
    have h2i : 4 * P.b ^ P.d * (nwIsolated P.e P.one_le_b P.k hkd ω).card =
        2 * (2 * P.b ^ P.d * (nwIsolated P.e P.one_le_b P.k hkd ω).card) := by ring
    have hmul2 : 2 * P.b ^ P.d * (nwSurvivors P.e P.one_le_b ω).card ≤
        2 * P.b ^ P.d * (nwIsolated P.e P.one_le_b P.k hkd ω).card +
          2 * P.b ^ P.d * nwCollPairs P.e P.one_le_b P.k hkd ω := by
      calc 2 * P.b ^ P.d * (nwSurvivors P.e P.one_le_b ω).card
          ≤ 2 * P.b ^ P.d * ((nwIsolated P.e P.one_le_b P.k hkd ω).card +
              nwCollPairs P.e P.one_le_b P.k hkd ω) := Nat.mul_le_mul_left _ h1
        _ = _ := by ring
    have hmul : 4 * P.b ^ P.d * (8 * P.d) ^ (P.d / 2) ≤
        4 * P.b ^ P.d * (nwIsolated P.e P.one_le_b P.k hkd ω).card := by omega
    exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (by omega) hbd_pos)
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hM_le_iso
  set a := N - (P.d - P.k) with ha_def
  set ℓ := a / (8 * P.d)
  have h8d_pos : 0 < 8 * P.d := by rw [KLSSParams.d]; nlinarith [P.htau]
  have ha_ge : P.base * P.d / 2 ≤ a := by
    have hN : N = P.d * P.q := card_NWVar P.d P.q
    have hq_ge : P.base ≤ P.q := by
      have h1 : P.base ≤ P.base ^ (8 * P.k) :=
        Nat.le_self_pow (by rw [KLSSParams.k]; have := P.htau; omega) _
      exact h1.trans P.hq_gt.le
    rw [ha_def, hN]
    have hdp : P.d * P.base ≤ P.d * P.q := Nat.mul_le_mul_left P.d hq_ge
    have hbase32 : P.base = 32 * P.d := rfl
    have hdp_comm : P.base * P.d ≤ P.d * P.q := by rw [Nat.mul_comm P.base P.d]; exact hdp
    have hd_pos : 1 ≤ P.d := by rw [KLSSParams.d]; nlinarith [P.htau]
    have hbase_ge32 : 32 ≤ P.base := by rw [hbase32]; omega
    have h2 : 2 * P.d ≤ P.base * P.d := by nlinarith
    omega
  have ha_ge_16d : 16 * P.d ≤ a := by
    have hτ := P.htau
    have hd1 : 1 ≤ P.d := by rw [KLSSParams.d]; nlinarith
    have h1 : 32 * P.d ^ 2 ≤ P.base * P.d := by rw [KLSSParams.base]; nlinarith
    have h2 : 16 * P.d ≤ 32 * P.d ^ 2 / 2 := by
      rw [show 32 * P.d ^ 2 = 2 * (16 * P.d * P.d) by ring, Nat.mul_div_right _ (by omega)]
      exact Nat.le_mul_of_pos_right _ hd1
    have h3 : 32 * P.d ^ 2 / 2 ≤ P.base * P.d / 2 := Nat.div_le_div_right h1
    omega
  have hℓ_pos : 1 ≤ ℓ := Nat.div_pos (by omega) h8d_pos
  have h8dℓ : 8 * P.d * ℓ ≤ a := by
    rw [Nat.mul_comm (8 * P.d) ℓ]
    exact Nat.div_mul_le_self a (8 * P.d)
  have hℓ_le_a : ℓ ≤ a := by nlinarith
  have ha_le_16dℓ : a ≤ 16 * P.d * ℓ := by
    have hlt := Nat.lt_mul_div_succ a h8d_pos
    rw [show a / (8 * P.d) = ℓ from rfl] at hlt
    have h1 : 8 * P.d ≤ 8 * P.d * ℓ := Nat.le_mul_of_pos_right _ hℓ_pos
    nlinarith
  have hN_le_2a : N ≤ 2 * a := by
    have hdp : P.d - P.k ≤ a := by omega
    omega
  have hN_le_base_ℓ : N ≤ P.base * ℓ := by
    rw [KLSSParams.base]
    nlinarith
  have h2dkℓ : 2 * (P.d - P.k) * ℓ ≤ a := by
    calc 2 * (P.d - P.k) * ℓ ≤ 2 * P.d * ℓ := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 8 * P.d * ℓ := by nlinarith
      _ ≤ a := h8dℓ
  have hLB := nw_zeroOut_pspdDim_lb F P ω T (fun c hc => by
    have hm := Finset.mem_filter.mp (hTsub hc)
    exact ⟨(Finset.mem_filter.mp hm.1).2, hm.2⟩) hTcard ℓ hℓ_le_a h8dℓ
  have hUB := pspdDim_zeroOut_le Φ hΦ (zeroKeep P.one_le_b ω) (fun μ hμ hsup =>
    hω_kill μ (Finset.mem_filter.mpr ⟨hμ, hsup⟩)) P.k ℓ
  rw [heval] at hUB
  have hgates : Φ.numGates ≤ Φ.size := Nat.le_add_right _ _
  have hcomb : (8 * P.d) ^ (P.d / 2) * a.choose ℓ ≤
      2 * Φ.size * (nSmall P.d P.k * nShift N ℓ (P.k * τ)) := by
    calc (8 * P.d) ^ (P.d / 2) * a.choose ℓ
        ≤ 2 * pspdDim F P.k ℓ (zeroOutVar F (zeroKeep P.one_le_b ω) (nwPoly F P.d P.q P.e)) :=
          hLB
      _ ≤ 2 * (Φ.numGates * (nSmall P.d P.k * nShift N ℓ (P.k * τ))) :=
          Nat.mul_le_mul_left 2 hUB
      _ ≤ 2 * (Φ.size * (nSmall P.d P.k * nShift N ℓ (P.k * τ))) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hgates)
      _ = 2 * Φ.size * (nSmall P.d P.k * nShift N ℓ (P.k * τ)) := by ring
  set A := a.choose ℓ with hAdef
  set Q := (a - ℓ) ^ (P.d - P.k)
  set L := ℓ ^ (P.k * τ) with hLdef
  have hApos : 0 < A := by dsimp only [A]; exact Nat.choose_pos hℓ_le_a
  have hℓ_lt_a : ℓ < a := by
    have hd1 : 1 ≤ P.d := by
      have hτ := P.htau
      rw [KLSSParams.d]
      nlinarith only [hτ]
    nlinarith only [hd1, h8dℓ, hℓ_pos]
  have hQpos : 0 < Q := Nat.pow_pos (by omega)
  have hLpos : 0 < L := Nat.pow_pos hℓ_pos
  have hSft : nShift N ℓ (P.k * τ) * L ≤ (P.k * τ + 1) * (N.choose ℓ * N ^ (P.k * τ)) :=
    nShift_mul_pow_le N ℓ (P.k * τ) (hℓ_le_a.trans (by omega))
  have hCN : N.choose ℓ * Q ≤ A * a ^ (P.d - P.k) := by
    have hNa : N = a + (P.d - P.k) := by omega
    have h := choose_add_mul_sub_pow_le a ℓ hℓ_le_a (P.d - P.k)
    rwa [← hNa] at h
  have hbern : a ^ (P.d - P.k) ≤ 2 * Q :=
    pow_le_two_mul_sub_pow a ℓ (P.d - P.k) h2dkℓ
  have hNL : N ^ (P.k * τ) ≤ P.base ^ (P.k * τ) * L := by
    rw [hLdef, ← mul_pow]
    exact Nat.pow_le_pow_left hN_le_base_ℓ _
  have hchain : (8 * P.d) ^ (P.d / 2) * L * (A * Q) ≤
      (4 * Φ.size * nSmall P.d P.k * (P.k * τ + 1) * P.base ^ (P.k * τ) * L) * (A * Q) := by
    calc (8 * P.d) ^ (P.d / 2) * L * (A * Q)
        = ((8 * P.d) ^ (P.d / 2) * A) * L * Q := by ring
      _ ≤ (2 * Φ.size * (nSmall P.d P.k * nShift N ℓ (P.k * τ))) * L * Q :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcomb)
      _ = 2 * Φ.size * nSmall P.d P.k * (nShift N ℓ (P.k * τ) * L) * Q := by ring
      _ ≤ 2 * Φ.size * nSmall P.d P.k * ((P.k * τ + 1) * (N.choose ℓ * N ^ (P.k * τ))) * Q :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hSft)
      _ = 2 * Φ.size * nSmall P.d P.k * (P.k * τ + 1) * N ^ (P.k * τ) * (N.choose ℓ * Q) := by
          ring
      _ ≤ 2 * Φ.size * nSmall P.d P.k * (P.k * τ + 1) * N ^ (P.k * τ) * (A * a ^ (P.d - P.k)) :=
          Nat.mul_le_mul_left _ hCN
      _ ≤ 2 * Φ.size * nSmall P.d P.k * (P.k * τ + 1) * N ^ (P.k * τ) * (A * (2 * Q)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hbern)
      _ = 4 * Φ.size * nSmall P.d P.k * (P.k * τ + 1) * N ^ (P.k * τ) * (A * Q) := by ring
      _ ≤ 4 * Φ.size * nSmall P.d P.k * (P.k * τ + 1) * (P.base ^ (P.k * τ) * L) * (A * Q) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hNL)
      _ = (4 * Φ.size * nSmall P.d P.k * (P.k * τ + 1) * P.base ^ (P.k * τ) * L) * (A * Q) := by
          ring
  have hM_le : (8 * P.d) ^ (P.d / 2) ≤
      4 * Φ.size * nSmall P.d P.k * (P.k * τ + 1) * P.base ^ (P.k * τ) := by
    have h1 := Nat.le_of_mul_le_mul_right hchain (Nat.mul_pos hApos hQpos)
    exact Nat.le_of_mul_le_mul_right h1 hLpos
  exact klss_size_contradiction P hsize hM_le

/-- **Unrestricted homogeneous depth-4 `b^{τ+1}/4` lower bound for `NW_{d, q, e}`:**
over **every** `[Field F]`, every homogeneous `D4Circuit F (NWVar P.d P.q)` computing `nwPoly F P.d P.q P.e`
(with NO bottom-degree, bottom-support, or fan-in restriction) satisfies `P.b ^ (τ + 1) ≤ 4 · Φ.size`. -/
theorem klss_nw_b_pow_lb (F : Type) [Field F] {τ : ℕ} (P : KLSSParams τ)
    (Φ : D4Circuit F (NWVar P.d P.q)) (hΦ : Φ.IsHomog P.d)
    (heval : Φ.eval = nwPoly F P.d P.q P.e) :
    P.b ^ (τ + 1) ≤ 4 * Φ.size := by
  by_contra hlt
  push Not at hlt
  exact klss_contradiction_of_size_lt F P Φ hΦ heval hlt

/-- **Unconditional `KLSS '14/'17` `N^{Ω(√d)}` lower bound on `D4Circuit`:**
for every `τ ≥ 6`, `N = Fintype.card (NWVar P.d P.q) = P.d · P.q`, and every unrestricted
homogeneous depth-4 circuit `Φ` (of ANY degree `d'`, with NO bottom-degree, bottom-support, or
fan-in bound) computing `nwPoly F P.d P.q P.e`,
`N ^ (Nat.sqrt P.d / 40) ≤ Φ.size`. -/
theorem klss_nw_unrestricted_homog_depth4_lb (F : Type) [Field F] {τ : ℕ} (P : KLSSParams τ)
    (Φ : D4Circuit F (NWVar P.d P.q)) {d' : ℕ} (hΦ : Φ.IsHomog d')
    (heval : Φ.eval = nwPoly F P.d P.q P.e) :
    (Fintype.card (NWVar P.d P.q)) ^ (Nat.sqrt P.d / 40) ≤ Φ.size := by
  have hd_eq : d' = P.d := by
    have h1 := D4Circuit.eval_isHomogeneous F Φ hΦ
    rw [heval] at h1
    exact h1.inj_right (nwPoly_isHomogeneous F P.d P.q P.e)
      (nwPoly_ne_zero F P.hq P.d_le_q P.e_le_d)
  subst hd_eq
  have hmain := klss_nw_b_pow_lb F P Φ hΦ heval
  have hN_le : Fintype.card (NWVar P.d P.q) ≤ P.base ^ (8 * P.k + 2) := by
    rw [card_NWVar]
    have h2d : 2 * P.d ≤ P.base ^ 2 := by
      rw [KLSSParams.base]
      nlinarith [show 1 ≤ P.d from by rw [KLSSParams.d]; nlinarith [P.htau]]
    calc P.d * P.q ≤ P.d * (2 * P.base ^ (8 * P.k)) := Nat.mul_le_mul_left _ P.hq_le
      _ = (2 * P.d) * P.base ^ (8 * P.k) := by ring
      _ ≤ P.base ^ 2 * P.base ^ (8 * P.k) := Nat.mul_le_mul_right _ h2d
      _ = P.base ^ (8 * P.k + 2) := by rw [← pow_add]; ring
  have hsqrt : Nat.sqrt P.d / 40 = P.k / 40 := by rw [P.sqrt_d]
  rw [hsqrt]
  have hbase_pos : 1 ≤ P.base := by rw [KLSSParams.base, KLSSParams.d]; nlinarith [P.htau]
  have h4N_le_b : 4 * (Fintype.card (NWVar P.d P.q)) ^ (P.k / 40) ≤ P.b ^ (τ + 1) := by
    have h4_le : 4 ≤ P.base := by rw [KLSSParams.base, KLSSParams.d]; nlinarith [P.htau]
    have hNpow : (Fintype.card (NWVar P.d P.q)) ^ (P.k / 40) ≤
        P.base ^ ((8 * P.k + 2) * (P.k / 40)) := by
      calc (Fintype.card (NWVar P.d P.q)) ^ (P.k / 40)
          ≤ (P.base ^ (8 * P.k + 2)) ^ (P.k / 40) := Nat.pow_le_pow_left hN_le _
        _ = P.base ^ ((8 * P.k + 2) * (P.k / 40)) := by rw [← pow_mul]
    have hexp : 1 + (8 * P.k + 2) * (P.k / 40) ≤ (2 * P.k - 2) * (τ + 1) := by
      have hτ := P.htau
      set qk := P.k / 40
      have hdiv : 40 * qk ≤ P.k := Nat.mul_div_le P.k 40
      have hk2 : 2 ≤ 2 * P.k := by rw [KLSSParams.k]; omega
      zify [hk2] at hdiv ⊢
      rw [show (P.k : ℤ) = 8 * τ from by rw [KLSSParams.k]; rfl] at hdiv ⊢
      have hq_pos : (0 : ℤ) ≤ qk := Nat.cast_nonneg _
      have h40_le : 40 * ((8 * (τ : ℤ) + 2) * (qk : ℤ)) ≤ (8 * (τ : ℤ) + 2) * (8 * (τ : ℤ)) := by
        nlinarith
      nlinarith [show (6 : ℤ) ≤ τ from by exact_mod_cast hτ]
    calc 4 * (Fintype.card (NWVar P.d P.q)) ^ (P.k / 40)
        ≤ P.base * P.base ^ ((8 * P.k + 2) * (P.k / 40)) := Nat.mul_le_mul h4_le hNpow
      _ = P.base ^ (1 + (8 * P.k + 2) * (P.k / 40)) := by rw [pow_add, pow_one]
      _ ≤ P.base ^ ((2 * P.k - 2) * (τ + 1)) := Nat.pow_le_pow_right hbase_pos hexp
      _ = P.b ^ (τ + 1) := by rw [KLSSParams.b, ← pow_mul]
  have hle4 : 4 * (Fintype.card (NWVar P.d P.q)) ^ (P.k / 40) ≤ 4 * Φ.size :=
    h4N_le_b.trans hmain
  omega

/-- **`SigmaPiSigmaPi` lift of the unrestricted homogeneous depth-4 lower bound** (via
`D4Circuit.ofSigmaPiSigmaPi`, over a `Fin N` variable reindexing equivalence): any unrestricted
homogeneous `SigmaPiSigmaPi F (P.d * P.q)` circuit `C` computing `nwPoly` (transported along
`Fintype.equivFin (NWVar P.d P.q)`) has size at least `((P.d * P.q) ^ (Nat.sqrt P.d / 40))`
bound on `(D4Circuit.ofSigmaPiSigmaPi C).size`. -/
theorem klss_nw_unrestricted_spsp_lb (F : Type) [Field F] {τ : ℕ} (P : KLSSParams τ)
    (eVar : Fin (P.d * P.q) ≃ NWVar P.d P.q)
    (C : PNP.ShiftedPartialDerivativesCore.SigmaPiSigmaPi F (P.d * P.q))
    {d' : ℕ} (hC : C.IsHomogeneous d')
    (heval : MvPolynomial.rename eVar C.eval = nwPoly F P.d P.q P.e) :
    (P.d * P.q) ^ (Nat.sqrt P.d / 40) ≤ (D4Circuit.ofSigmaPiSigmaPi C).size := by
  set C0 := D4Circuit.ofSigmaPiSigmaPi C
  set φ : MvPolynomial (Fin (P.d * P.q)) F →ₐ[F] MvPolynomial (NWVar P.d P.q) F :=
    MvPolynomial.rename eVar
  set Φ := C0.mapAlg φ
  have hΦ_hom : Φ.IsHomog d' := by
    intro G hG
    obtain ⟨G₀, hG₀, hGeq⟩ := D4Circuit.mem_mapAlg_gates hG
    have h0 : G₀.eval.IsHomogeneous d' := D4Circuit.ofSigmaPiSigmaPi_isHomog C hC G₀ hG₀
    rw [hGeq, HGate.eval]
    have hev : MvPolynomial.C (G₀.coeff) * (G₀.factors.map (φ : _ →ₐ[F] _)).prod = φ G₀.eval := by
      rw [HGate.eval, map_mul, map_list_prod]
      congr 1
      exact (φ.commutes G₀.coeff).symm
    rw [hev, MvPolynomial.as_sum G₀.eval, map_sum]
    refine MvPolynomial.IsHomogeneous.sum G₀.eval.support
      (fun μ => MvPolynomial.rename eVar (MvPolynomial.monomial μ (G₀.eval.coeff μ))) d'
      fun μ hμ => ?_
    rw [MvPolynomial.rename_monomial]
    apply MvPolynomial.isHomogeneous_monomial
    have hdeg_eq : (Finsupp.mapDomain (⇑eVar) μ).degree = μ.degree := by
      rw [Finsupp.degree_apply, Finsupp.degree_apply]
      calc ∑ i ∈ (Finsupp.mapDomain (⇑eVar) μ).support, (Finsupp.mapDomain (⇑eVar) μ) i
          = ∑ i : NWVar P.d P.q, (Finsupp.mapDomain (⇑eVar) μ) i :=
            Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
              Finsupp.notMem_support_iff.mp hi
        _ = ∑ j : Fin (P.d * P.q), (Finsupp.mapDomain (⇑eVar) μ) (eVar j) :=
            (eVar.sum_comp _).symm
        _ = ∑ j : Fin (P.d * P.q), μ j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finsupp.mapDomain_apply]
            change (∑ a ∈ μ.support, (Finsupp.single (eVar a) (μ a)) (eVar j)) = μ j
            simp only [Finsupp.single_apply, eVar.injective.eq_iff]
            rw [Finset.sum_ite_eq']
            split_ifs with hj
            · rfl
            · exact (Finsupp.notMem_support_iff.mp hj).symm
        _ = ∑ j ∈ μ.support, μ j :=
            (Finset.sum_subset (Finset.subset_univ _) fun j _ hj =>
              Finsupp.notMem_support_iff.mp hj).symm
    rw [hdeg_eq, Finsupp.degree_eq_weight_one]
    exact h0 (MvPolynomial.mem_support_iff.mp hμ)
  have heval' : Φ.eval = nwPoly F P.d P.q P.e := by
    rw [D4Circuit.mapAlg_eval, D4Circuit.ofSigmaPiSigmaPi_eval]
    exact heval
  have hlb := klss_nw_unrestricted_homog_depth4_lb F P Φ hΦ_hom heval'
  rw [card_NWVar] at hlb
  have hbm : Φ.bottomMonos.card ≤ C0.bottomMonos.card := by
    refine le_trans (Finset.card_le_card (t := C0.bottomMonos.image (Finsupp.mapDomain eVar)) ?_)
      Finset.card_image_le
    intro μ hμ
    rw [D4Circuit.mem_bottomMonos] at hμ
    obtain ⟨G, hG, Q, hQ, hμQ⟩ := hμ
    obtain ⟨G₀, hG₀, hGeq⟩ := D4Circuit.mem_mapAlg_gates hG
    rw [hGeq] at hQ
    obtain ⟨Q₀, hQ₀, rfl⟩ := List.mem_map.mp hQ
    change μ ∈ (MvPolynomial.rename (⇑eVar) Q₀).support at hμQ
    rw [MvPolynomial.support_rename_of_injective eVar.injective] at hμQ
    obtain ⟨μ₀, hμ₀, rfl⟩ := Finset.mem_image.mp hμQ
    exact Finset.mem_image_of_mem _ ((D4Circuit.mem_bottomMonos C0 μ₀).2 ⟨G₀, hG₀, Q₀, hQ₀, hμ₀⟩)
  have hsize : Φ.size ≤ C0.size := by
    rw [D4Circuit.size, D4Circuit.size, D4Circuit.mapAlg_numGates]
    exact Nat.add_le_add_left hbm _
  exact hlb.trans hsize

/-- **Depth-4 Chasm Barrier Statement (`N^{Ω(√d)}` vs. `N^{ω(√d)}`, `VP ≠ VNP` explicitly OPEN):**
Packages the constructive witness of `KLSS '14/'17`: for every `τ ≥ 6`, there is a prime
`q = 2^{O(√d log d)}` and explicit polynomial `nwPoly F P.d P.q P.e` on `N = P.d · P.q` variables
whose unrestricted homogeneous depth-4 circuit complexity is at least `N ^ (Nat.sqrt P.d / 40)`
with NO bottom-degree or fan-in restriction, strictly matching the `N^{O(√d)}` depth-4 chasm
threshold while leaving `N^{ω(√d)}` separation and `VP ≠ VNP` explicitly open. -/
theorem klss_preserves_depth4_chasm_barrier (F : Type) [Field F] (τ : ℕ) (hτ : 6 ≤ τ) :
    ∃ (P : KLSSParams τ),
      Nat.Prime P.q ∧ P.d = 64 * τ ^ 2 ∧ P.e = 16 * τ ^ 2 ∧
      (nwPoly F P.d P.q P.e).IsHomogeneous P.d ∧
      nwPoly F P.d P.q P.e ≠ 0 ∧
      (∀ (Φ : D4Circuit F (NWVar P.d P.q)) {d' : ℕ}, Φ.IsHomog d' →
        Φ.eval = nwPoly F P.d P.q P.e →
        (Fintype.card (NWVar P.d P.q)) ^ (Nat.sqrt P.d / 40) ≤ Φ.size) := by
  refine ⟨mkKLSSParams hτ, ?_⟩
  set P := mkKLSSParams hτ
  exact ⟨P.hq, rfl, rfl, nwPoly_isHomogeneous F P.d P.q P.e,
    nwPoly_ne_zero F P.hq P.d_le_q P.e_le_d,
    fun Φ {d'} hΦ heval => klss_nw_unrestricted_homog_depth4_lb F P Φ hΦ heval⟩

end MainTheorem

end PNP.KLSSUnrestrictedHomogDepth4LB

