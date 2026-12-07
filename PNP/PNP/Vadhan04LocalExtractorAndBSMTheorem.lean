/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import PNP.NisanZuckermanExtractorCore
import PNP.NisanZuckermanBlockSourcePRG
import PNP.Vadhan04AveragingSamplerCore
import PNP.Vadhan04SampleThenExtractCore

/-!
# Locally Computable Extractors, BSM Security, & Locality Lower Bounds (`Vadhan04LocalExtractorAndBSMTheorem`)

This module assembles the flagship theorems of Salil P. Vadhan (*Constructing Locally Computable
Extractors and Cryptosystems in the Bounded-Storage Model*, *J. Cryptology* 17(1):43–77, 2004,
`doi:10.1007/s00145-003-0237-x`; preliminary version: *CRYPTO 2003*, pp. 61–77,
`doi:10.1007/978-3-540-45146-4_4`):

1. **Sample-Then-Extract `q`-Local Strong Extractors (`Section 1`):**
   - `vadhan04_sample_then_extract`: composes any distinct-coordinate averaging sampler `Samp`
     with the concrete `2`-universal Toeplitz Leftover Hash Lemma extractor `toeplitzHash`
     (`PNP.NisanZuckermanExtractorCore`), yielding a `q`-locally computable strong extractor.
   - Explicit concrete instantiations with the pairwise-independent Chebyshev sampler
     (`vadhan04_chebyshev_toeplitz_local_ext`) and the `2r`-wise polynomial moment sampler
     (`vadhan04_kwise_toeplitz_local_ext`).
2. **Bounded-Storage Model (BSM) Information-Theoretic Encryption Security (`Section 2`):**
   - `BSMAdversary n ν`, `bsmEncrypt`, `bsmDecrypt`, decryption correctness
     (`bsmDecrypt_encrypt_inv`), honest `q`-locality (`bsmEncrypt_q_local`), and adversary joint
     view `bsmView` (including the secret key `K`, establishing everlasting security).
   - `bsmView_tvDist_ideal_le`, `vadhan04_bsm_one_time_pad_security`, and
     `vadhan04_bsm_sample_then_extract_security`: unconditional statistical secrecy against ANY
     computationally unbounded eavesdropper storing `ν` bits of the public `n`-bit broadcast `X`,
     while honest encryption and decryption read only `q ≪ n` bits of `X`.
3. **Unconditional Locality Lower Bounds (`Section 3`):**
   - `bitFixingDist` (`HasMinEntropy` via injective embedding) and exact average intersection
     identity `avg_inter_card_powersetCard` over uniform `k`-subsets of `Fin n`.
   - `vadhan04_strong_locality_lower_bound_gen` and `vadhan04_locality_lower_bound`: every
     `q`-local strong `(k, ε)`-extractor outputting `m` bits satisfies
     `(1 - 2 * ε) * m * n ≤ q * k`, i.e., `q ≥ (1 - 2 * ε) * m / δ` where `δ = k / n`.
   - `vadhan04_weak_locality_lower_bound`: every `q`-local weak `(k, ε)`-extractor with seed
     space `|σ| ≤ 2 ^ d` (`d < m`) satisfies `(1 - 2 * ε) * (m - d) * n ≤ 2 * q * k`.
4. **Concrete Verified Witness (`Section 4`):**
   - `vadhan04_concrete_bsm_witness`: explicit instantiation with prime `p = 65537`, locality
     `q = 65537 < n = 4295098369`, output length `m = 32 ≥ 1`, BSM storage `ν = 400000000`,
     and unconditionally verified BSM one-time-pad secrecy error `< 1 / 4`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.Vadhan04LocalExtractorAndBSMTheorem

open scoped BigOperators
open PNP.NisanZuckermanExtractorCore
open PNP.NisanZuckermanBlockSourcePRG
open PNP.Vadhan04AveragingSamplerCore
open PNP.Vadhan04SampleThenExtractCore

/-! ## Section 1: Sample-Then-Extract `q`-Local Strong Extractors -/

section SampleThenExtract

/-- Concrete `q`-locally computable extractor obtained by composing a sampler
`Samp : σ₁ → Fin q → Fin n` with the Toeplitz `2`-universal hash family `toeplitzHash`. -/
def toeplitzLocalExt {n q m : Nat} {σ₁ : Type} (Samp : σ₁ → Fin q → Fin n) :
    LocalExtCore n (σ₁ × ((Fin (m + q) → Bool) × (Fin m → Bool))) m q :=
  composeLocalExt Samp (toeplitzHash (m := m) (n := q))

/-- `toeplitzHash` is a strong `(k, 1 / 2 ^ (tLhl + 1))`-extractor whenever `m + 2 * tLhl ≤ k`. -/
theorem toeplitzHash_isStrongExtractor {q m k tLhl : Nat} (hmk : m + 2 * tLhl ≤ k) :
    IsStrongExtractor (toeplitzHash (m := m) (n := q)) k ((1 : ℚ) / (2 : ℚ) ^ (tLhl + 1)) := by
  intro D hmin
  have hcard : Fintype.card (Fin m → Bool) ≤ 2 ^ m := by
    simp [Fintype.card_pi, Fintype.card_bool]
  exact twoUniversal_lhl_minEntropy (toeplitzHash (m := m) (n := q))
    (toeplitzHash_isTwoUniversal m q) D hmin hcard hmk

/-- **Vadhan's Sample-Then-Extract Theorem (`vadhan04_sample_then_extract`):**
composing any distinct-coordinate `(μ, θ, γ)`-averaging sampler `Samp : σ₁ → Fin q → Fin n` with
`toeplitzHash` yields a `q`-locally computable strong
`(kMin, 2 * (n * ρ ^ L + γ) + 1 / 2 ^ (tLhl + 1))`-extractor reading ONLY `q` bits of the `n`-bit
source. -/
theorem vadhan04_sample_then_extract {n q m kMin kOut tLhl a b L : Nat} {σ₁ : Type}
    [Fintype σ₁] [Nonempty σ₁] [DecidableEq σ₁]
    {ρ θ γ : ℚ}
    (hn : 1 ≤ n) (hq : 1 ≤ q) (hL : 1 ≤ L) (hkOutPos : 1 ≤ kOut)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ha : (1 : ℚ) / 2 ≤ ρ ^ a) (hb : ρ ^ b ≤ 1 / 2)
    (hηhalf : ρ ^ L ≤ 1 / 2) (hγ0 : 0 ≤ γ)
    (Samp : σ₁ → Fin q → Fin n)
    (hDist : IsDistinctSampler Samp)
    (hSamp : IsAvgSamplerAbove Samp (((a * kMin : ℚ) - (n : ℚ)) / ((n : ℚ) * (L : ℚ))) θ γ)
    (hkOut : (b * kOut : ℚ) ≤
      (((a * kMin : ℚ) - (n : ℚ)) / (n : ℚ) - θ * (L : ℚ)) * (q : ℚ))
    (hmk : m + 2 * tLhl ≤ kOut - 1) :
    IsStrongExtractor (toeplitzLocalExt (m := m) Samp).eval kMin
      (2 * ((n : ℚ) * ρ ^ L + γ) + (1 : ℚ) / (2 : ℚ) ^ (tLhl + 1)) :=
  vadhan04_compose_sampler_strong_ext hn hq hL hkOutPos hρ0 hρ1 ha hb hηhalf hγ0
    (by positivity) Samp hDist hSamp (toeplitzHash (m := m) (n := q))
    (toeplitzHash_isStrongExtractor hmk) hkOut

/-- Explicit pairwise-Chebyshev + Toeplitz `q`-local strong extractor on `Fin (q * p) → Bool`. -/
theorem vadhan04_chebyshev_toeplitz_local_ext {q p m kMin kOut tLhl a b L : Nat} [Fact p.Prime]
    {ρ θ : ℚ}
    (hq : 1 ≤ q) (hqp : q ≤ p) (hL : 1 ≤ L) (hkOutPos : 1 ≤ kOut)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ha : (1 : ℚ) / 2 ≤ ρ ^ a) (hb : ρ ^ b ≤ 1 / 2)
    (hηhalf : ρ ^ L ≤ 1 / 2) (hθ : 0 < θ)
    (hkOut : (b * kOut : ℚ) ≤
      (((a * kMin : ℚ) - ((q * p : Nat) : ℚ)) / ((q * p : Nat) : ℚ) - θ * (L : ℚ)) * (q : ℚ))
    (hmk : m + 2 * tLhl ≤ kOut - 1) :
    let hp : 0 < p := (Fact.out : p.Prime).pos
    IsStrongExtractor (toeplitzLocalExt (m := m) (poly2WiseSampler (t := q) (p := p) hp)).eval kMin
      (2 * (((q * p : Nat) : ℚ) * ρ ^ L + 1 / (4 * (q : ℚ) * θ ^ 2)) +
        (1 : ℚ) / (2 : ℚ) ^ (tLhl + 1)) := by
  intro hp
  have hn : 1 ≤ q * p := Nat.mul_pos hq hp
  have hSamp := (poly2WiseSampler_isAvgSampler (t := q) (p := p) hq hqp hθ).toIsAvgSamplerAbove
    (((a * kMin : ℚ) - ((q * p : Nat) : ℚ)) / (((q * p : Nat) : ℚ) * (L : ℚ)))
  exact vadhan04_sample_then_extract hn hq hL hkOutPos hρ0 hρ1 ha hb hηhalf
    (by positivity) (poly2WiseSampler (t := q) (p := p) hp)
    (poly2WiseSampler_distinct hp) hSamp hkOut hmk

/-- Explicit `2r`-wise polynomial-moment + Toeplitz `q`-local strong extractor on
`Fin (q * p) → Bool`. -/
theorem vadhan04_kwise_toeplitz_local_ext {q p r m kMin kOut tLhl a b L : Nat} [Fact p.Prime]
    {ρ θ : ℚ}
    (hr : 1 ≤ r) (hq : 1 ≤ q) (hqp : q ≤ p) (hL : 1 ≤ L) (hkOutPos : 1 ≤ kOut)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ha : (1 : ℚ) / 2 ≤ ρ ^ a) (hb : ρ ^ b ≤ 1 / 2)
    (hηhalf : ρ ^ L ≤ 1 / 2) (hθ : 0 < θ)
    (hkOut : (b * kOut : ℚ) ≤
      (((a * kMin : ℚ) - ((q * p : Nat) : ℚ)) / ((q * p : Nat) : ℚ) - θ * (L : ℚ)) * (q : ℚ))
    (hmk : m + 2 * tLhl ≤ kOut - 1) :
    let hp : 0 < p := (Fact.out : p.Prime).pos
    IsStrongExtractor
      (toeplitzLocalExt (m := m) (polyKWiseSampler (t := q) (p := p) (r := r) hp)).eval kMin
      (2 * (((q * p : Nat) : ℚ) * ρ ^ L + ((r : ℚ) ^ 2 / ((q : ℚ) * θ ^ 2)) ^ r) +
        (1 : ℚ) / (2 : ℚ) ^ (tLhl + 1)) := by
  intro hp
  have hn : 1 ≤ q * p := Nat.mul_pos hq hp
  have hSamp := (polyKWiseSampler_isAvgSampler (t := q) (p := p) (r := r) hr hq hqp hθ).toIsAvgSamplerAbove
    (((a * kMin : ℚ) - ((q * p : Nat) : ℚ)) / (((q * p : Nat) : ℚ) * (L : ℚ)))
  exact vadhan04_sample_then_extract hn hq hL hkOutPos hρ0 hρ1 ha hb hηhalf
    (by positivity) (polyKWiseSampler (t := q) (p := p) (r := r) hp)
    (polyKWiseSampler_distinct hp) hSamp hkOut hmk

end SampleThenExtract

/-! ## Section 2: Bounded-Storage Model (BSM) Information-Theoretic Encryption Security -/

section BSMSecurity

/-- Bitwise XOR of two `m`-bit vectors. -/
def xorVec {m : Nat} (a b : Fin m → Bool) : Fin m → Bool :=
  fun i => xor (a i) (b i)

/-- Bitwise XOR with a fixed mask `M` is an involution: `xorVec M (xorVec M y) = y`. -/
theorem xorVec_involutive {m : Nat} (M y : Fin m → Bool) :
    xorVec M (xorVec M y) = y := by
  funext i
  dsimp only [xorVec]
  cases M i <;> cases y i <;> rfl

/-- Bitwise XOR with `M` is a bijection on `Fin m → Bool`. -/
theorem xorVec_bijective {m : Nat} (M : Fin m → Bool) :
    Function.Bijective (xorVec M) :=
  Function.Involutive.bijective (xorVec_involutive M)

/-- A computationally unbounded Bounded-Storage Model (BSM) eavesdropper who observes an `n`-bit
public random broadcast `X` and records an arbitrary `ν`-bit summary `store X : Fin ν → Bool`. -/
structure BSMAdversary (n ν : Nat) where
  -- Arbitrary storage function compressing the `n`-bit public broadcast to `ν` bits.
  store : (Fin n → Bool) → (Fin ν → Bool)

/-- BSM one-time-pad encryption `M ⊕ Ext(K, X)` using a `q`-locally computable extractor `Ext`. -/
def bsmEncrypt {n m q : Nat} {σ : Type} (Ext : LocalExtCore n σ m q)
    (X : Fin n → Bool) (K : σ) (M : Fin m → Bool) : Fin m → Bool :=
  xorVec M (Ext.eval K X)

/-- BSM one-time-pad decryption `C ⊕ Ext(K, X)`. -/
def bsmDecrypt {n m q : Nat} {σ : Type} (Ext : LocalExtCore n σ m q)
    (X : Fin n → Bool) (K : σ) (C : Fin m → Bool) : Fin m → Bool :=
  xorVec (Ext.eval K X) C

/-- Correctness of BSM decryption: `bsmDecrypt Ext X K (bsmEncrypt Ext X K M) = M`. -/
theorem bsmDecrypt_encrypt_inv {n m q : Nat} {σ : Type} (Ext : LocalExtCore n σ m q)
    (X : Fin n → Bool) (K : σ) (M : Fin m → Bool) :
    bsmDecrypt Ext X K (bsmEncrypt Ext X K M) = M := by
  funext i
  dsimp only [bsmDecrypt, bsmEncrypt, xorVec]
  cases M i <;> cases Ext.eval K X i <;> rfl

/-- Honest `q`-locality of BSM encryption: encrypting `M` under key `K` reads ONLY the `q` bits of
the broadcast `X` at positions `Ext.locs K`. -/
theorem bsmEncrypt_q_local {n m q : Nat} {σ : Type} (Ext : LocalExtCore n σ m q)
    (K : σ) (M : Fin m → Bool) {X₁ X₂ : Fin n → Bool}
    (h : ∀ j : Fin q, X₁ (Ext.locs K j) = X₂ (Ext.locs K j)) :
    bsmEncrypt Ext X₁ K M = bsmEncrypt Ext X₂ K M := by
  unfold bsmEncrypt
  rw [Ext.eval_eq_of_proj_eq K h]

/-- Joint adversary view `(adv.store X, K, M ⊕ Ext(K, X))` for uniform broadcast `X ~ U_n` and
independent uniform secret key `K ~ U_σ`. Including `K` in the view models everlasting security
(secrecy even if the key `K` is revealed after the broadcast disappears). -/
def bsmView {n ν m q : Nat} {σ : Type} [Fintype σ] [Nonempty σ] [DecidableEq σ]
    (Ext : LocalExtCore n σ m q) (adv : BSMAdversary n ν) (M : Fin m → Bool) :
    Dist ((Fin ν → Bool) × (σ × (Fin m → Bool))) :=
  mapDist (fun xk : (Fin n → Bool) × σ => (adv.store xk.1, (xk.2, bsmEncrypt Ext xk.1 xk.2 M)))
    (prodDist (unifDist (Fin n → Bool)) (unifDist σ))

/-- Message-independent ideal BSM view `(adv.store X, K, U_m)`. -/
def bsmIdealView (σ : Type) [Fintype σ] [Nonempty σ] {n ν m : Nat}
    (adv : BSMAdversary n ν) : Dist ((Fin ν → Bool) × (σ × (Fin m → Bool))) :=
  prodDist (mapDist adv.store (unifDist (Fin n → Bool))) (unifDist (σ × (Fin m → Bool)))

/-- **Real-to-Ideal BSM Indistinguishability Lemma:**
for any strong `(n - ν - s, ε)`-extractor `Ext` (`ν + s ≤ n`, `0 ≤ ε`), any unbounded BSM
adversary `adv : BSMAdversary n ν`, and any message `M : Fin m → Bool`, the joint view
`(adv.store X, K, M ⊕ Ext(K, X))` is `(ε + 1 / 2 ^ s)`-close to the message-independent ideal view
`(adv.store X, K, U_m)`. -/
theorem bsmView_tvDist_ideal_le {n ν m q s : Nat} {σ : Type}
    [Fintype σ] [Nonempty σ] [DecidableEq σ]
    (Ext : LocalExtCore n σ m q) (adv : BSMAdversary n ν) {ε : ℚ}
    (hνs : ν + s ≤ n) (hε : 0 ≤ ε)
    (hExt : IsStrongExtractor Ext.eval (n - ν - s) ε)
    (M : Fin m → Bool) :
    tvDist (bsmView Ext adv M) (bsmIdealView σ adv) ≤ ε + (1 : ℚ) / (2 : ℚ) ^ s := by
  let X := unifDist (Fin n → Bool)
  let J : Dist ((Fin n → Bool) × (Fin ν → Bool)) := bindDist X (fun x => diracDist (adv.store x))
  have hfst : marginalFst J = X := marginalFst_bindDist X _
  have hsnd : marginalSnd J = mapDist adv.store X := by
    ext v
    rw [marginalSnd_apply]
    dsimp only [J, bindDist, diracDist, mapDist]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : adv.store x = v
    · simp [h]
    · simp [h, Ne.symm h]
  have hminX : HasMinEntropy (marginalFst J) n := by
    rw [hfst]
    intro x
    simp only [X, unifDist_apply, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    push_cast
    rw [one_div]
  have hcard_nu : Fintype.card (Fin ν → Bool) ≤ 2 ^ ν := by
    simp [Fintype.card_pi, Fintype.card_bool]
  have hcond := minEntropy_conditioning_bounded_side J hminX hcard_nu hνs
  let δ : ℚ := (1 : ℚ) / (2 : ℚ) ^ s
  let good : (Fin ν → Bool) → Bool :=
    fun v => decide (δ / (Fintype.card (Fin ν → Bool) : ℚ) ≤ (marginalSnd J).p v)
  let φ : σ × (Fin m → Bool) → σ × (Fin m → Bool) := fun ky => (ky.1, xorVec M ky.2)
  have hφ_bij : Function.Bijective φ := by
    constructor
    · rintro ⟨k₁, y₁⟩ ⟨k₂, y₂⟩ heq
      have hk : k₁ = k₂ := congrArg Prod.fst heq
      have hy : xorVec M y₁ = xorVec M y₂ := congrArg Prod.snd heq
      exact Prod.ext hk ((xorVec_bijective M).1 hy)
    · rintro ⟨k, c⟩
      exact ⟨(k, xorVec M c), Prod.ext rfl (xorVec_involutive M c)⟩
  let Kreal : (Fin ν → Bool) → Dist (σ × (Fin m → Bool)) := fun v =>
    if hv : 0 < (marginalSnd J).p v then
      mapDist φ (lhlJointDist Ext.eval (condSndFiber J v hv))
    else unifDist (σ × (Fin m → Bool))
  have hreal_eq : bsmView Ext adv M = bindDist (marginalSnd J) Kreal := by
    ext ⟨v, k, c⟩
    change (mapDist (fun xk : (Fin n → Bool) × σ =>
        (adv.store xk.1, (xk.2, bsmEncrypt Ext xk.1 xk.2 M)))
      (prodDist X (unifDist σ))).p (v, k, c) =
      (marginalSnd J).p v * (Kreal v).p (k, c)
    dsimp only [Kreal]
    by_cases hv : 0 < (marginalSnd J).p v
    · simp only [hv, ↓reduceDIte]
      have hne : (marginalSnd J).p v ≠ 0 := ne_of_gt hv
      have hφ_c : φ (k, xorVec M c) = (k, c) := Prod.ext rfl (xorVec_involutive M c)
      have hφ_apply : (mapDist φ (lhlJointDist Ext.eval (condSndFiber J v hv))).p (k, c) =
          (lhlJointDist Ext.eval (condSndFiber J v hv)).p (k, xorVec M c) := by
        dsimp only [mapDist]
        have hrw : ∀ ky : σ × (Fin m → Bool),
            (if φ ky = (k, c) then (lhlJointDist Ext.eval (condSndFiber J v hv)).p ky else 0) =
            if ky = (k, xorVec M c) then (lhlJointDist Ext.eval (condSndFiber J v hv)).p ky else 0 := by
          intro ky
          have hiff : φ ky = (k, c) ↔ ky = (k, xorVec M c) := by
            constructor
            · intro h
              exact hφ_bij.1 (h.trans hφ_c.symm)
            · intro h
              rw [h]
              exact hφ_c
          simp only [hiff]
        simp_rw [hrw, Finset.sum_ite_eq']
        simp
      rw [hφ_apply, lhlJointDist_apply]
      dsimp only [mapDist, prodDist]
      rw [Fintype.sum_prod_type]
      have hinner_lhs : ∀ x : Fin n → Bool,
          (∑ k' : σ, if (adv.store x, k', bsmEncrypt Ext x k' M) = (v, k, c)
            then X.p x * (unifDist σ).p k' else 0) =
          if adv.store x = v ∧ Ext.eval k x = xorVec M c then X.p x * (Fintype.card σ : ℚ)⁻¹ else 0 := by
        intro x
        have hstep : ∀ k' : σ,
            (if (adv.store x, k', bsmEncrypt Ext x k' M) = (v, k, c)
              then X.p x * (unifDist σ).p k' else 0) =
            if k' = k then
              (if adv.store x = v ∧ Ext.eval k x = xorVec M c
                then X.p x * (Fintype.card σ : ℚ)⁻¹ else 0)
            else 0 := by
          intro k'
          by_cases hk : k' = k
          · subst hk
            simp only [↓reduceIte, unifDist_apply, Prod.mk.injEq, true_and]
            have hxor : bsmEncrypt Ext x k' M = c ↔ Ext.eval k' x = xorVec M c := by
              unfold bsmEncrypt
              constructor
              · intro h
                rw [← h, xorVec_involutive]
              · intro h
                rw [h, xorVec_involutive]
            by_cases hs : adv.store x = v <;> by_cases he : Ext.eval k' x = xorVec M c
            · simp [hs, hxor.mpr he, he]
            · simp [hs, mt hxor.mp he, he]
            · simp [hs, he]
            · simp [hs, he]
          · simp [hk]
        simp_rw [hstep, Finset.sum_ite_eq']
        simp
      simp_rw [hinner_lhs]
      have hJ_val : ∀ x : Fin n → Bool,
          (condSndFiber J v hv).p x = if adv.store x = v then X.p x / (marginalSnd J).p v else 0 := by
        intro x
        dsimp only [condSndFiber, J, bindDist, diracDist]
        by_cases h : adv.store x = v
        · simp [h]
        · simp [h, Ne.symm h]
      simp_rw [hJ_val]
      rw [← mul_assoc, mul_comm ((marginalSnd J).p v) _, mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hs : adv.store x = v <;> by_cases he : Ext.eval k x = xorVec M c
      · simp only [hs, he, and_self, ↓reduceIte]
        field_simp [hne]
      · simp [hs, he]
      · simp [hs, he]
      · simp [hs, he]
    · simp only [hv, ↓reduceDIte]
      have hm0 : (marginalSnd J).p v = 0 :=
        le_antisymm (not_lt.mp hv) ((marginalSnd J).nonneg v)
      rw [hm0, zero_mul]
      dsimp only [mapDist, prodDist]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun k' _ => ?_
      by_cases hcond : (adv.store x, k', bsmEncrypt Ext x k' M) = (v, k, c)
      · have hsv : adv.store x = v := congrArg Prod.fst hcond
        have hX0 : X.p x = 0 := by
          have hle : X.p x ≤ (marginalSnd J).p v := by
            rw [hsnd]
            dsimp only [mapDist]
            have hmem := Finset.single_le_sum
              (f := fun y => if adv.store y = v then X.p y else 0)
              (fun y _ => by split_ifs; exact X.nonneg y; exact le_rfl)
              (Finset.mem_univ x)
            simpa [hsv] using hmem
          linarith [X.nonneg x]
        simp [hcond, hX0]
      · simp [hcond]
  have hideal_eq : bsmIdealView σ adv =
      bindDist (marginalSnd J) (fun _ => unifDist (σ × (Fin m → Bool))) := by
    unfold bsmIdealView
    rw [← hsnd]
    rfl
  rw [hreal_eq, hideal_eq, tvDist_bindDist_right]
  calc
    ∑ v : Fin ν → Bool, (marginalSnd J).p v * tvDist (Kreal v) (unifDist (σ × (Fin m → Bool)))
        ≤ ∑ v : Fin ν → Bool,
            ((if good v = true then (marginalSnd J).p v * ε else 0) +
              (if (!good v) = true then (marginalSnd J).p v else 0)) := by
          refine Finset.sum_le_sum fun v _ => ?_
          by_cases hg : good v = true
          · simp only [hg, ↓reduceIte, Bool.not_true, Bool.false_eq_true, add_zero]
            have hle_v : δ / (Fintype.card (Fin ν → Bool) : ℚ) ≤ (marginalSnd J).p v :=
              of_decide_eq_true hg
            have hpos_v : 0 < (marginalSnd J).p v := by
              have hδpos : 0 < δ := by dsimp only [δ]; positivity
              have hcard_pos : (0 : ℚ) < (Fintype.card (Fin ν → Bool) : ℚ) :=
                Nat.cast_pos.mpr Fintype.card_pos
              exact lt_of_lt_of_le (div_pos hδpos hcard_pos) hle_v
            have hmin_v : HasMinEntropy (condSndFiber J v hpos_v) (n - ν - s) := hcond.2 v hg
            have htv_v : tvDist (Kreal v) (unifDist (σ × (Fin m → Bool))) ≤ ε := by
              dsimp only [Kreal]
              simp only [hpos_v, ↓reduceDIte]
              rw [← mapDist_unif_of_bijective φ hφ_bij]
              exact le_trans (tvDist_mapDist_le φ _ _) (hExt _ hmin_v)
            exact mul_le_mul_of_nonneg_left htv_v (le_of_lt hpos_v)
          · have hgf : good v = false := Bool.eq_false_iff.mpr hg
            simp only [hgf, Bool.false_eq_true, ↓reduceIte, Bool.not_false, zero_add]
            have hle1 : tvDist (Kreal v) (unifDist (σ × (Fin m → Bool))) ≤ 1 := tvDist_le_one _ _
            calc
              (marginalSnd J).p v * tvDist (Kreal v) (unifDist (σ × (Fin m → Bool)))
                  ≤ (marginalSnd J).p v * 1 :=
                    mul_le_mul_of_nonneg_left hle1 ((marginalSnd J).nonneg v)
              _ = (marginalSnd J).p v := mul_one _
    _ = (∑ v : Fin ν → Bool, if good v = true then (marginalSnd J).p v * ε else 0) +
          probEvent (marginalSnd J) (fun v => !good v) := by
          rw [Finset.sum_add_distrib]
          rfl
    _ ≤ (∑ v : Fin ν → Bool, (marginalSnd J).p v * ε) + δ := by
          refine add_le_add (Finset.sum_le_sum fun v _ => ?_) hcond.1
          split_ifs
          · exact le_rfl
          · exact mul_nonneg ((marginalSnd J).nonneg v) hε
    _ = ε + (1 : ℚ) / (2 : ℚ) ^ s := by
          rw [← Finset.sum_mul, (marginalSnd J).sum_one, one_mul]

/-- **Bounded-Storage Model (BSM) Information-Theoretic Encryption Security
(`vadhan04_bsm_one_time_pad_security`):**
encrypting any two messages `M₀, M₁ : Fin m → Bool` via `M ⊕ Ext(K, X)` using a `q`-locally
computable strong `(n - ν - s, ε)`-extractor achieves unconditional statistical secrecy
`tvDist (bsmView Ext adv M₀) (bsmView Ext adv M₁) ≤ 2 * (ε + 1 / 2 ^ s)` against ANY
computationally unbounded BSM eavesdropper storing `ν` bits of `X` (even when `K` is revealed
afterward). -/
theorem vadhan04_bsm_one_time_pad_security {n ν m q s : Nat} {σ : Type}
    [Fintype σ] [Nonempty σ] [DecidableEq σ]
    (Ext : LocalExtCore n σ m q) (adv : BSMAdversary n ν) {ε : ℚ}
    (hνs : ν + s ≤ n) (hε : 0 ≤ ε)
    (hExt : IsStrongExtractor Ext.eval (n - ν - s) ε)
    (M₀ M₁ : Fin m → Bool) :
    tvDist (bsmView Ext adv M₀) (bsmView Ext adv M₁) ≤ 2 * (ε + (1 : ℚ) / (2 : ℚ) ^ s) := by
  have h0 := bsmView_tvDist_ideal_le Ext adv hνs hε hExt M₀
  have h1 := bsmView_tvDist_ideal_le Ext adv hνs hε hExt M₁
  have htri := tvDist_triangle (bsmView Ext adv M₀) (bsmIdealView σ adv) (bsmView Ext adv M₁)
  rw [tvDist_symm (bsmIdealView σ adv)] at htri
  linarith

/-- Clean `≤ 2 * εTot` corollary of `vadhan04_bsm_one_time_pad_security`. -/
theorem vadhan04_bsm_one_time_pad_security_le {n ν m q s : Nat} {σ : Type}
    [Fintype σ] [Nonempty σ] [DecidableEq σ]
    (Ext : LocalExtCore n σ m q) (adv : BSMAdversary n ν) {ε εTot : ℚ}
    (hνs : ν + s ≤ n) (hε : 0 ≤ ε) (hTot : ε + (1 : ℚ) / (2 : ℚ) ^ s ≤ εTot)
    (hExt : IsStrongExtractor Ext.eval (n - ν - s) ε)
    (M₀ M₁ : Fin m → Bool) :
    tvDist (bsmView Ext adv M₀) (bsmView Ext adv M₁) ≤ 2 * εTot :=
  le_trans (vadhan04_bsm_one_time_pad_security Ext adv hνs hε hExt M₀ M₁) (by linarith)

/-- **End-to-End BSM Encryption Security via Sample-Then-Extract:**
combines `vadhan04_sample_then_extract` and `vadhan04_bsm_one_time_pad_security` into a single
unconditional theorem: honest parties read ONLY `q` bits of `X`, while any unbounded BSM adversary
storing `ν` bits of `X` cannot distinguish encryptions of `M₀` and `M₁` beyond error
`2 * (2 * (n * ρ ^ L + γ) + 1 / 2 ^ (tLhl + 1) + 1 / 2 ^ s)`. -/
theorem vadhan04_bsm_sample_then_extract_security {n ν q m kOut tLhl s a b L : Nat} {σ₁ : Type}
    [Fintype σ₁] [Nonempty σ₁] [DecidableEq σ₁]
    {ρ θ γ : ℚ}
    (hn : 1 ≤ n) (hq : 1 ≤ q) (hL : 1 ≤ L) (hkOutPos : 1 ≤ kOut) (hνs : ν + s ≤ n)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ha : (1 : ℚ) / 2 ≤ ρ ^ a) (hb : ρ ^ b ≤ 1 / 2)
    (hηhalf : ρ ^ L ≤ 1 / 2) (hγ0 : 0 ≤ γ)
    (Samp : σ₁ → Fin q → Fin n)
    (hDist : IsDistinctSampler Samp)
    (hSamp : IsAvgSamplerAbove Samp
      ((((a * (n - ν - s) : Nat) : ℚ) - (n : ℚ)) / ((n : ℚ) * (L : ℚ))) θ γ)
    (hkOut : (b * kOut : ℚ) ≤
      ((((a * (n - ν - s) : Nat) : ℚ) - (n : ℚ)) / (n : ℚ) - θ * (L : ℚ)) * (q : ℚ))
    (hmk : m + 2 * tLhl ≤ kOut - 1)
    (adv : BSMAdversary n ν) (M₀ M₁ : Fin m → Bool) :
    tvDist (bsmView (toeplitzLocalExt (m := m) Samp) adv M₀)
      (bsmView (toeplitzLocalExt (m := m) Samp) adv M₁) ≤
      2 * (2 * ((n : ℚ) * ρ ^ L + γ) + (1 : ℚ) / (2 : ℚ) ^ (tLhl + 1) +
        (1 : ℚ) / (2 : ℚ) ^ s) := by
  have hcast : ((a * (n - ν - s) : Nat) : ℚ) = (a : ℚ) * ((n - ν - s : Nat) : ℚ) := by push_cast; rfl
  rw [hcast] at hSamp hkOut
  have hExt := vadhan04_sample_then_extract (kMin := n - ν - s) hn hq hL hkOutPos hρ0 hρ1 ha hb
    hηhalf hγ0 Samp hDist hSamp hkOut hmk
  have hε0 : 0 ≤ 2 * ((n : ℚ) * ρ ^ L + γ) + (1 : ℚ) / (2 : ℚ) ^ (tLhl + 1) := by
    have hη0 : 0 ≤ ρ ^ L := pow_nonneg (le_of_lt hρ0) L
    positivity
  exact vadhan04_bsm_one_time_pad_security (toeplitzLocalExt (m := m) Samp) adv hνs hε0 hExt M₀ M₁

end BSMSecurity

/-! ## Section 3: Unconditional Locality Lower Bounds -/

section LocalityLowerBound

/-- Bit-fixing embedding: fills coordinates in `T : Finset (Fin n)` with bits `u : T → Bool` and
fixes all coordinates outside `T` to `false`. -/
def bitFixingMap {n : Nat} (T : Finset (Fin n)) (u : T → Bool) : Fin n → Bool :=
  fun i => if h : i ∈ T then u ⟨i, h⟩ else false

/-- `bitFixingMap T` is injective. -/
theorem bitFixingMap_injective {n : Nat} (T : Finset (Fin n)) :
    Function.Injective (bitFixingMap T) := by
  intro u₁ u₂ heq
  funext ⟨i, hi⟩
  have h := congrFun heq i
  simpa [bitFixingMap, hi] using h

/-- Uniform bit-fixing source supported on the `2 ^ T.card` strings fixed to `false` outside `T`. -/
def bitFixingDist {n : Nat} (T : Finset (Fin n)) : Dist (Fin n → Bool) :=
  mapDist (bitFixingMap T) (unifDist (T → Bool))

/-- `bitFixingDist T` has exact min-entropy `T.card`. -/
theorem bitFixingDist_hasMinEntropy {n : Nat} (T : Finset (Fin n)) :
    HasMinEntropy (bitFixingDist T) T.card := by
  intro x
  dsimp only [bitFixingDist, mapDist]
  have hcard : (Fintype.card (T → Bool) : ℚ) = (2 : ℚ) ^ T.card := by
    simp [Fintype.card_pi, Fintype.card_bool]
  by_cases hex : ∃ u : T → Bool, bitFixingMap T u = x
  · obtain ⟨u₀, hu₀⟩ := hex
    have hrw : ∀ u : T → Bool,
        (if bitFixingMap T u = x then (unifDist (T → Bool)).p u else 0) =
        if u = u₀ then ((2 : ℚ) ^ T.card)⁻¹ else 0 := fun u => by
      by_cases hu : u = u₀
      · subst hu
        simp [hu₀, unifDist_apply, hcard]
      · have hne : bitFixingMap T u ≠ x := fun h => hu (bitFixingMap_injective T (h.trans hu₀.symm))
        simp [hu, hne]
    simp_rw [hrw, Finset.sum_ite_eq']
    simp [one_div]
  · have hzero : ∀ u : T → Bool,
        (if bitFixingMap T u = x then (unifDist (T → Bool)).p u else 0) = 0 := fun u => by
      have hne : bitFixingMap T u ≠ x := fun h => hex ⟨u, h⟩
      simp [hne]
    simp_rw [hzero, Finset.sum_const_zero]
    positivity

/-- Any distribution `P : Dist (Fin m → Bool)` supported on a `Finset` `Img` has distance at least
`1 - Img.card / 2 ^ m` from `unifDist (Fin m → Bool)`. -/
theorem tvDist_unif_ge_of_support {m : Nat} (P : Dist (Fin m → Bool))
    (Img : Finset (Fin m → Bool)) (hsupp : ∀ y, 0 < P.p y → y ∈ Img) :
    1 - (Img.card : ℚ) / (2 : ℚ) ^ m ≤ tvDist P (unifDist (Fin m → Bool)) := by
  let E : (Fin m → Bool) → Bool := fun y => decide (y ∈ Img)
  have hP1 : probEvent P E = 1 := by
    unfold probEvent E
    rw [← P.sum_one]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ Img
    · simp [hy]
    · have hp0 : P.p y = 0 := by
        by_contra hne
        exact hy (hsupp y (lt_of_le_of_ne (P.nonneg y) (Ne.symm hne)))
      simp [hy, hp0]
  have hU : probEvent (unifDist (Fin m → Bool)) E = (Img.card : ℚ) / (2 : ℚ) ^ m := by
    unfold probEvent E
    have hcard : (Fintype.card (Fin m → Bool) : ℚ) = (2 : ℚ) ^ m := by
      simp [Fintype.card_pi, Fintype.card_bool]
    have hrw : (∑ y : Fin m → Bool, if decide (y ∈ Img) = true then
        (unifDist (Fin m → Bool)).p y else 0) =
        ∑ _y ∈ Img, ((2 : ℚ) ^ m)⁻¹ := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun y _ => by simp [unifDist_apply, hcard]
      ext y; simp
    rw [hrw, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have habs := abs_probEvent_sub_le_tvDist P (unifDist (Fin m → Bool)) E
  have hle := (abs_le.mp habs).2
  rw [hP1, hU] at hle
  exact hle

/-- Image cardinality of a `q`-local map on `bitFixingMap T` is bounded by `2 ^ (Q ∩ T).card`,
where `Q = Finset.univ.image locs`. -/
theorem card_image_local_bitFixing_le {n q m : Nat} (locs : Fin q → Fin n)
    (evalLoc : (Fin q → Bool) → (Fin m → Bool)) (T : Finset (Fin n)) :
    let Q : Finset (Fin n) := Finset.univ.image locs
    (Finset.univ.image (fun u : T → Bool => evalLoc (projBits locs (bitFixingMap T u)))).card ≤
      2 ^ (Q ∩ T).card := by
  intro Q
  let g : ((Q ∩ T : Finset (Fin n)) → Bool) → (Fin m → Bool) := fun v =>
    evalLoc (fun j =>
      if h : locs j ∈ T then v ⟨locs j, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem locs (Finset.mem_univ j), h⟩⟩
      else false)
  have hsub : Finset.univ.image (fun u : T → Bool => evalLoc (projBits locs (bitFixingMap T u))) ⊆
      Finset.univ.image g := by
    intro y hy
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨fun i => u ⟨i.1, (Finset.mem_inter.mp i.2).2⟩, Finset.mem_univ _, ?_⟩
    dsimp only [g, projBits, bitFixingMap]
    rfl
  calc
    (Finset.univ.image (fun u : T → Bool => evalLoc (projBits locs (bitFixingMap T u)))).card
        ≤ (Finset.univ.image g).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset ((Q ∩ T : Finset (Fin n)) → Bool)).card := Finset.card_image_le
    _ = 2 ^ (Q ∩ T).card := by
          rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
            Fintype.card_bool, Fintype.card_coe]

/-- Pointwise `tvDist` lower bound on `bitFixingDist T` for any `q`-local evaluation:
`1 - 2 ^ (Q ∩ T).card / 2 ^ m ≤ tvDist (mapDist (E.eval s) (bitFixingDist T)) U_m`. -/
theorem tvDist_local_bitFixing_ge {n m q : Nat} {σ : Type} (E : LocalExtCore n σ m q)
    (s : σ) (T : Finset (Fin n)) :
    let Q : Finset (Fin n) := Finset.univ.image (E.locs s)
    1 - (2 : ℚ) ^ (Q ∩ T).card / (2 : ℚ) ^ m ≤
      tvDist (mapDist (E.eval s) (bitFixingDist T)) (unifDist (Fin m → Bool)) := by
  intro Q
  let Img : Finset (Fin m → Bool) :=
    Finset.univ.image (fun u : T → Bool => E.evalLocal s (projBits (E.locs s) (bitFixingMap T u)))
  have hcomp : mapDist (E.eval s) (bitFixingDist T) =
      mapDist (fun u : T → Bool => E.evalLocal s (projBits (E.locs s) (bitFixingMap T u)))
        (unifDist (T → Bool)) := by
    unfold bitFixingDist LocalExtCore.eval
    rw [mapDist_comp]
  have hsupp : ∀ y, 0 < (mapDist (E.eval s) (bitFixingDist T)).p y → y ∈ Img := by
    intro y hy
    rw [hcomp] at hy
    dsimp only [mapDist] at hy
    by_contra hnin
    have hzero : (∑ u : T → Bool,
        if E.evalLocal s (projBits (E.locs s) (bitFixingMap T u)) = y
        then (unifDist (T → Bool)).p u else 0) = 0 := by
      refine Finset.sum_eq_zero fun u _ => ?_
      have hne : E.evalLocal s (projBits (E.locs s) (bitFixingMap T u)) ≠ y := fun h =>
        hnin (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, h⟩)
      simp [hne]
    linarith
  have htv := tvDist_unif_ge_of_support (mapDist (E.eval s) (bitFixingDist T)) Img hsupp
  have hcard : (Img.card : ℚ) ≤ (2 : ℚ) ^ (Q ∩ T).card := by
    exact_mod_cast card_image_local_bitFixing_le (E.locs s) (E.evalLocal s) T
  have hdiv : (Img.card : ℚ) / (2 : ℚ) ^ m ≤ (2 : ℚ) ^ (Q ∩ T).card / (2 : ℚ) ^ m :=
    div_le_div_of_nonneg_right hcard (by positivity)
  linarith

/-- Exact combinatorial identity: over all `k`-element subsets `T ⊆ Fin n`, the sum of
`(Q ∩ T).card` satisfies `n * ∑ T ∈ powersetCard k univ, (Q ∩ T).card = Q.card * k * choose n k`. -/
theorem sum_inter_card_powersetCard {n k : Nat} (hk : k ≤ n) (Q : Finset (Fin n)) :
    n * ∑ T ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), (Q ∩ T).card =
      Q.card * k * Nat.choose n k := by
  by_cases hk0 : k = 0
  · subst hk0
    have hzero : ∀ T ∈ Finset.powersetCard 0 (Finset.univ : Finset (Fin n)), (Q ∩ T).card = 0 := by
      intro T hT
      have hT0 : T = ∅ := Finset.card_eq_zero.mp (Finset.mem_powersetCard.mp hT).2
      simp [hT0]
    simp [Finset.sum_eq_zero hzero]
  · have hkpos : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hnpos : 1 ≤ n := le_trans hkpos hk
    have hcount_i : ∀ i : Fin n,
        ((Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter (fun T => i ∈ T)).card =
          Nat.choose (n - 1) (k - 1) := by
      intro i
      have hcard_target : (Finset.powersetCard (k - 1) (Finset.univ.erase i)).card =
          Nat.choose (n - 1) (k - 1) := by
        rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin]
      rw [← hcard_target]
      refine Finset.card_bij (fun T _ => T.erase i) ?_ ?_ ?_
      · intro T hT
        obtain ⟨hTp, hiT⟩ := Finset.mem_filter.mp hT
        have hTcard := (Finset.mem_powersetCard.mp hTp).2
        refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
        · intro x hx
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
        · rw [Finset.card_erase_of_mem hiT, hTcard]
      · intro T₁ hT₁ T₂ hT₂ heq
        have hi₁ : i ∈ T₁ := (Finset.mem_filter.mp hT₁).2
        have hi₂ : i ∈ T₂ := (Finset.mem_filter.mp hT₂).2
        rw [← Finset.insert_erase hi₁, ← Finset.insert_erase hi₂, heq]
      · intro S hS
        obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hS
        have hni : i ∉ S := fun hi => (Finset.mem_erase.mp (hSsub hi)).1 rfl
        refine ⟨insert i S, ?_, Finset.erase_insert hni⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
          Finset.mem_insert_self i S⟩
        rw [Finset.card_insert_of_notMem hni, hScard]
        exact Nat.sub_add_cancel hkpos
    have hswap :
        (∑ T ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), (Q ∩ T).card) =
          Q.card * Nat.choose (n - 1) (k - 1) := by
      have hterm : ∀ T : Finset (Fin n), (Q ∩ T).card = ∑ i ∈ Q, if i ∈ T then 1 else 0 := fun T => by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        congr 1
      simp_rw [hterm]
      rw [Finset.sum_comm]
      have hinner : ∀ i ∈ Q,
          (∑ T ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), if i ∈ T then 1 else 0) =
            Nat.choose (n - 1) (k - 1) := fun i _ => by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        exact hcount_i i
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
    rw [hswap]
    have hchoose_id : n * Nat.choose (n - 1) (k - 1) = k * Nat.choose n k := by
      obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      simpa [Nat.mul_comm] using Nat.add_one_mul_choose_eq n' k'
    calc
      n * (Q.card * Nat.choose (n - 1) (k - 1))
          = Q.card * (n * Nat.choose (n - 1) (k - 1)) := by ring
      _ = Q.card * (k * Nat.choose n k) := by rw [hchoose_id]
      _ = Q.card * k * Nat.choose n k := by ring

/-- **General Unconditional Strong-Extractor Locality Lower Bound:**
for any `q`-locally computable strong `(k, ε)`-extractor `E : LocalExtCore n σ m q` with `1 ≤ n`,
`k ≤ n`, and any integer threshold `1 ≤ c ≤ m`:
`((1 - 1 / 2 ^ c) - ε) * (m - c + 1) * n ≤ (1 - 1 / 2 ^ c) * q * k`. -/
theorem vadhan04_strong_locality_lower_bound_gen {n m q k c : Nat} {σ : Type}
    [Fintype σ] [Nonempty σ] [DecidableEq σ]
    (E : LocalExtCore n σ m q) {ε : ℚ}
    (hn : 1 ≤ n) (hk : k ≤ n) (hcm : c ≤ m)
    (hExt : IsStrongExtractor E.eval k ε) :
    (((1 : ℚ) - (1 : ℚ) / (2 : ℚ) ^ c) - ε) * ((m - c + 1 : Nat) : ℚ) * (n : ℚ) ≤
      ((1 : ℚ) - (1 : ℚ) / (2 : ℚ) ^ c) * (q : ℚ) * (k : ℚ) := by
  let P := Finset.powersetCard k (Finset.univ : Finset (Fin n))
  let α : ℚ := 1 - (1 : ℚ) / (2 : ℚ) ^ c
  let M : Nat := m - c + 1
  have hMpos : (0 : ℚ) < (M : ℚ) := by
    have : 1 ≤ M := by omega
    exact_mod_cast this
  have hα0 : 0 ≤ α := by
    dsimp only [α]
    have hpow : (1 : ℚ) ≤ (2 : ℚ) ^ c := one_le_pow₀ (by norm_num)
    have hdiv : (1 : ℚ) / (2 : ℚ) ^ c ≤ 1 := (div_le_one (by positivity)).mpr hpow
    linarith
  have hPcard_pos : 0 < P.card := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos hk
  have hPcard_qpos : (0 : ℚ) < (P.card : ℚ) := Nat.cast_pos.mpr hPcard_pos
  have hpoint : ∀ (s : σ) (T : Finset (Fin n)),
      α - α * (((Finset.univ.image (E.locs s) ∩ T).card : ℚ) / (M : ℚ)) ≤
        tvDist (mapDist (E.eval s) (bitFixingDist T)) (unifDist (Fin m → Bool)) := by
    intro s T
    let r : Nat := (Finset.univ.image (E.locs s) ∩ T).card
    by_cases hlt : r < M
    · have hle : r + c ≤ m := by omega
      have htv := tvDist_local_bitFixing_ge E s T
      have hpow : (2 : ℚ) ^ r / (2 : ℚ) ^ m ≤ (1 : ℚ) / (2 : ℚ) ^ c := by
        have h2 : (2 : ℚ) ^ (r + c) ≤ (2 : ℚ) ^ m :=
          pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hle
        rw [pow_add] at h2
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      have hnn : 0 ≤ α * ((r : ℚ) / (M : ℚ)) := mul_nonneg hα0 (div_nonneg (Nat.cast_nonneg r) (le_of_lt hMpos))
      linarith
    · have hge : M ≤ r := Nat.le_of_not_lt hlt
      have hge_q : (1 : ℚ) ≤ (r : ℚ) / (M : ℚ) := (one_le_div hMpos).mpr (by exact_mod_cast hge)
      have hnonpos : α - α * ((r : ℚ) / (M : ℚ)) ≤ 0 := by nlinarith
      exact le_trans hnonpos (tvDist_nonneg _ _)
  have hperT : ∀ T ∈ P,
      α - (α / (M : ℚ)) * expect (unifDist σ)
          (fun s => ((Finset.univ.image (E.locs s) ∩ T).card : ℚ)) ≤ ε := by
    intro T hT
    have hTcard : T.card = k := (Finset.mem_powersetCard.mp hT).2
    have hmin : HasMinEntropy (bitFixingDist T) k := by
      simpa [hTcard] using bitFixingDist_hasMinEntropy T
    have hext := hExt (bitFixingDist T) hmin
    rw [lhlJointDist_tvDist_unif_eq_expect] at hext
    have havg : α - (α / (M : ℚ)) * expect (unifDist σ)
          (fun s => ((Finset.univ.image (E.locs s) ∩ T).card : ℚ)) ≤
        expect (unifDist σ) (fun s =>
          tvDist (mapDist (E.eval s) (bitFixingDist T)) (unifDist (Fin m → Bool))) := by
      have hlin : α - (α / (M : ℚ)) * expect (unifDist σ)
            (fun s => ((Finset.univ.image (E.locs s) ∩ T).card : ℚ)) =
          expect (unifDist σ) (fun s =>
            α - α * (((Finset.univ.image (E.locs s) ∩ T).card : ℚ) / (M : ℚ))) := by
        unfold expect
        have h1 : α = ∑ s : σ, (unifDist σ).p s * α := by
          rw [← Finset.sum_mul, (unifDist σ).sum_one, one_mul]
        nth_rw 1 [h1]
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ => by ring
      rw [hlin]
      unfold expect
      refine Finset.sum_le_sum fun s _ =>
        mul_le_mul_of_nonneg_left (hpoint s T) ((unifDist σ).nonneg s)
    exact le_trans havg hext
  have hsumP :
      (P.card : ℚ) * α - (α / (M : ℚ)) *
          expect (unifDist σ) (fun s => ∑ T ∈ P, ((Finset.univ.image (E.locs s) ∩ T).card : ℚ)) ≤
        (P.card : ℚ) * ε := by
    have h1 := Finset.sum_le_sum hperT
    have hlhs : (∑ T ∈ P, (α - (α / (M : ℚ)) * expect (unifDist σ)
          (fun s => ((Finset.univ.image (E.locs s) ∩ T).card : ℚ)))) =
        (P.card : ℚ) * α - (α / (M : ℚ)) *
          expect (unifDist σ) (fun s => ∑ T ∈ P, ((Finset.univ.image (E.locs s) ∩ T).card : ℚ)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      congr 2
      unfold expect
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
    have hrhs : (∑ _T ∈ P, ε) = (P.card : ℚ) * ε := by simp [Finset.sum_const, nsmul_eq_mul]
    linarith
  have hQbound : ∀ s : σ,
      (n : ℚ) * (∑ T ∈ P, ((Finset.univ.image (E.locs s) ∩ T).card : ℚ)) ≤
        (q : ℚ) * (k : ℚ) * (P.card : ℚ) := by
    intro s
    have hnat := sum_inter_card_powersetCard hk (Finset.univ.image (E.locs s))
    have hqcard : (Finset.univ.image (E.locs s)).card ≤ q := by
      calc
        (Finset.univ.image (E.locs s)).card ≤ (Finset.univ : Finset (Fin q)).card :=
          Finset.card_image_le
        _ = q := by simp
    have hPeq : P.card = Nat.choose n k := by
      simp [P, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hnat_le : n * ∑ T ∈ P, (Finset.univ.image (E.locs s) ∩ T).card ≤ q * k * P.card := by
      rw [hPeq, hnat]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hqcard)
    exact_mod_cast hnat_le
  have hexp_bound :
      (n : ℚ) * expect (unifDist σ) (fun s => ∑ T ∈ P, ((Finset.univ.image (E.locs s) ∩ T).card : ℚ)) ≤
        (q : ℚ) * (k : ℚ) * (P.card : ℚ) := by
    unfold expect
    rw [Finset.mul_sum]
    calc
      ∑ s : σ, (n : ℚ) * ((unifDist σ).p s * ∑ T ∈ P, ((Finset.univ.image (E.locs s) ∩ T).card : ℚ))
          = ∑ s : σ, (unifDist σ).p s * ((n : ℚ) * ∑ T ∈ P, ((Finset.univ.image (E.locs s) ∩ T).card : ℚ)) := by
            refine Finset.sum_congr rfl fun s _ => by ring
      _ ≤ ∑ s : σ, (unifDist σ).p s * ((q : ℚ) * (k : ℚ) * (P.card : ℚ)) :=
            Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hQbound s) ((unifDist σ).nonneg s)
      _ = (q : ℚ) * (k : ℚ) * (P.card : ℚ) := by
            rw [← Finset.sum_mul, (unifDist σ).sum_one, one_mul]
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have hmul_Mn : (P.card : ℚ) * ((α - ε) * (M : ℚ) * (n : ℚ)) ≤
      (P.card : ℚ) * (α * (q : ℚ) * (k : ℚ)) := by
    have h1 : (P.card : ℚ) * (α - ε) ≤
        (α / (M : ℚ)) * expect (unifDist σ) (fun s => ∑ T ∈ P, ((Finset.univ.image (E.locs s) ∩ T).card : ℚ)) := by
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (le_of_lt hMpos) (le_of_lt hn_pos))
    have hMne : (M : ℚ) ≠ 0 := ne_of_gt hMpos
    have hsimp : (α / (M : ℚ)) *
          expect (unifDist σ) (fun s => ∑ T ∈ P, ((Finset.univ.image (E.locs s) ∩ T).card : ℚ)) *
          ((M : ℚ) * (n : ℚ)) =
        α * ((n : ℚ) * expect (unifDist σ) (fun s => ∑ T ∈ P, ((Finset.univ.image (E.locs s) ∩ T).card : ℚ))) := by
      field_simp [hMne]
    rw [hsimp] at h2
    have h3 : α * ((n : ℚ) * expect (unifDist σ) (fun s => ∑ T ∈ P, ((Finset.univ.image (E.locs s) ∩ T).card : ℚ))) ≤
        α * ((q : ℚ) * (k : ℚ) * (P.card : ℚ)) := mul_le_mul_of_nonneg_left hexp_bound hα0
    linarith
  exact le_of_mul_le_mul_left hmul_Mn hPcard_qpos

/-- **Vadhan's Unconditional Locality Lower Bound (`vadhan04_locality_lower_bound`, Theorem 8.1):**
every `q`-locally computable strong `(k, ε)`-extractor outputting `m ≥ 1` bits from an `n`-bit
source (`k ≤ n`) satisfies `(1 - 2 * ε) * m * n ≤ q * k` — equivalently,
`q ≥ (1 - 2 * ε) * m / δ` where `δ = k / n` is the min-entropy rate. -/
theorem vadhan04_locality_lower_bound {n m q k : Nat} {σ : Type}
    [Fintype σ] [Nonempty σ] [DecidableEq σ]
    (E : LocalExtCore n σ m q) {ε : ℚ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hk : k ≤ n)
    (hExt : IsStrongExtractor E.eval k ε) :
    (1 - 2 * ε) * (m : ℚ) * (n : ℚ) ≤ (q : ℚ) * (k : ℚ) := by
  have h := vadhan04_strong_locality_lower_bound_gen E hn hk (c := 1) hm hExt
  have hm1 : m - 1 + 1 = m := by omega
  rw [hm1] at h
  norm_num at h
  linarith

/-- **Weak-Extractor Unconditional Locality Lower Bound (`vadhan04_weak_locality_lower_bound`):**
every `q`-locally computable (not necessarily strong) `(k, ε)`-extractor with seed space
`|σ| ≤ 2 ^ d` and output length `m > d` satisfies `(1 - 2 * ε) * (m - d) * n ≤ 2 * q * k`. -/
theorem vadhan04_weak_locality_lower_bound {n m q k d : Nat} {σ : Type}
    [Fintype σ] [Nonempty σ] [DecidableEq σ]
    (E : LocalExtCore n σ m q) {ε : ℚ}
    (hn : 1 ≤ n) (hk : k ≤ n) (hdm : d < m) (hσ : Fintype.card σ ≤ 2 ^ d)
    (hExt : IsExtractor E.eval k ε) :
    (1 - 2 * ε) * ((m - d : Nat) : ℚ) * (n : ℚ) ≤ 2 * (q : ℚ) * (k : ℚ) := by
  let P := Finset.powersetCard k (Finset.univ : Finset (Fin n))
  let M : Nat := m - d
  have hMpos : (0 : ℚ) < (M : ℚ) := by
    have : 1 ≤ M := by omega
    exact_mod_cast this
  have hPcard_pos : 0 < P.card := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos hk
  have hPcard_qpos : (0 : ℚ) < (P.card : ℚ) := Nat.cast_pos.mpr hPcard_pos
  have hperT : ∀ T ∈ P,
      (1 : ℚ) / 2 - (1 / (M : ℚ)) * expect (unifDist σ)
          (fun s => ((Finset.univ.image (E.locs s) ∩ T).card : ℚ)) ≤ ε := by
    intro T hT
    have hTcard : T.card = k := (Finset.mem_powersetCard.mp hT).2
    have hmin : HasMinEntropy (bitFixingDist T) k := by
      simpa [hTcard] using bitFixingDist_hasMinEntropy T
    have hext := hExt (bitFixingDist T) hmin
    let goodS : Finset σ :=
      Finset.univ.filter (fun s => (Finset.univ.image (E.locs s) ∩ T).card < M)
    let ImgS : σ → Finset (Fin m → Bool) := fun s =>
      Finset.univ.image (fun u : T → Bool => E.evalLocal s (projBits (E.locs s) (bitFixingMap T u)))
    let S_T : Finset (Fin m → Bool) := goodS.biUnion ImgS
    have hS_card : S_T.card ≤ 2 ^ (m - 1) := by
      calc
        S_T.card ≤ ∑ s ∈ goodS, (ImgS s).card := Finset.card_biUnion_le
        _ ≤ ∑ _s ∈ goodS, 2 ^ (M - 1) := by
              refine Finset.sum_le_sum fun s hs => ?_
              have hlt : (Finset.univ.image (E.locs s) ∩ T).card < M :=
                (Finset.mem_filter.mp hs).2
              have hle : (Finset.univ.image (E.locs s) ∩ T).card ≤ M - 1 := by omega
              exact le_trans (card_image_local_bitFixing_le (E.locs s) (E.evalLocal s) T)
                (Nat.pow_le_pow_right (by omega) hle)
        _ = goodS.card * 2 ^ (M - 1) := by simp [Finset.sum_const, smul_eq_mul]
        _ ≤ Fintype.card σ * 2 ^ (M - 1) :=
              Nat.mul_le_mul_right _ (by simpa using Finset.card_le_univ goodS)
        _ ≤ 2 ^ d * 2 ^ (M - 1) := Nat.mul_le_mul_right _ hσ
        _ = 2 ^ (d + (M - 1)) := (Nat.pow_add 2 d (M - 1)).symm
        _ = 2 ^ (m - 1) := by congr 1; omega
    let ev : (Fin m → Bool) → Bool := fun y => decide (y ∈ S_T)
    have hU_ev : probEvent (unifDist (Fin m → Bool)) ev ≤ 1 / 2 := by
      unfold probEvent ev
      have hcard : (Fintype.card (Fin m → Bool) : ℚ) = (2 : ℚ) ^ m := by
        simp [Fintype.card_pi, Fintype.card_bool]
      have hrw : (∑ y : Fin m → Bool, if decide (y ∈ S_T) = true then
          (unifDist (Fin m → Bool)).p y else 0) = (S_T.card : ℚ) / (2 : ℚ) ^ m := by
        rw [← Finset.sum_filter]
        have hfilt : Finset.univ.filter (fun y => decide (y ∈ S_T) = true) = S_T := by ext y; simp
        rw [hfilt]
        simp_rw [unifDist_apply]
        rw [Finset.sum_const, nsmul_eq_mul, hcard, div_eq_mul_inv]
      rw [hrw]
      have hcast : (S_T.card : ℚ) ≤ (2 : ℚ) ^ (m - 1) := by exact_mod_cast hS_card
      have hm1 : m = (m - 1) + 1 := by omega
      calc
        (S_T.card : ℚ) / (2 : ℚ) ^ m ≤ (2 : ℚ) ^ (m - 1) / (2 : ℚ) ^ m :=
          div_le_div_of_nonneg_right hcast (by positivity)
        _ = 1 / 2 := by
          nth_rw 2 [hm1]
          rw [pow_succ]
          have hne : (2 : ℚ) ^ (m - 1) ≠ 0 := by positivity
          field_simp [hne]
    have hOut_ev : probEvent (unifDist σ) (fun s => decide (s ∈ goodS)) ≤
        probEvent (extOutDist E.eval (bitFixingDist T)) ev := by
      unfold extOutDist
      rw [probEvent_mapDist]
      unfold probEvent prodDist
      rw [Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun s _ => ?_
      by_cases hs : s ∈ goodS
      · simp only [decide_eq_true hs, ↓reduceIte]
        have hinner : ∀ x : Fin n → Bool,
            0 < (bitFixingDist T).p x → ev (E.eval s x) = true := by
          intro x hx
          dsimp only [bitFixingDist, mapDist] at hx
          have hex : ∃ u : T → Bool, bitFixingMap T u = x := by
            by_contra hno
            have h0 : (∑ u : T → Bool,
                if bitFixingMap T u = x then (unifDist (T → Bool)).p u else 0) = 0 := by
              refine Finset.sum_eq_zero fun u _ => ?_
              have hne : bitFixingMap T u ≠ x := fun h => hno ⟨u, h⟩
              simp [hne]
            linarith
          obtain ⟨u, rfl⟩ := hex
          refine decide_eq_true (Finset.mem_biUnion.mpr ⟨s, hs, ?_⟩)
          exact Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩
        have hsum1 : (∑ x : Fin n → Bool,
            if ev (E.eval s x) = true then (unifDist σ).p s * (bitFixingDist T).p x else 0) =
            (unifDist σ).p s := by
          have hstep : ∀ x : Fin n → Bool,
              (if ev (E.eval s x) = true then (unifDist σ).p s * (bitFixingDist T).p x else 0) =
              (unifDist σ).p s * (bitFixingDist T).p x := fun x => by
            by_cases hx0 : (bitFixingDist T).p x = 0
            · simp [hx0]
            · have hxpos : 0 < (bitFixingDist T).p x :=
                lt_of_le_of_ne ((bitFixingDist T).nonneg x) (Ne.symm hx0)
              simp [hinner x hxpos]
          simp_rw [hstep, ← Finset.mul_sum, (bitFixingDist T).sum_one, mul_one]
        exact le_of_eq hsum1.symm
      · simp only [decide_eq_false hs, Bool.false_eq_true, ↓reduceIte]
        refine Finset.sum_nonneg fun x _ => ?_
        split_ifs
        · exact mul_nonneg ((unifDist σ).nonneg s) ((bitFixingDist T).nonneg x)
        · exact le_rfl
    have hmarkov_s :
        (M : ℚ) * probEvent (unifDist σ) (fun s => !decide (s ∈ goodS)) ≤
          expect (unifDist σ) (fun s => ((Finset.univ.image (E.locs s) ∩ T).card : ℚ)) := by
      have hmk := markov_probEvent (unifDist σ)
        (fun s => ((Finset.univ.image (E.locs s) ∩ T).card : ℚ))
        (fun _ => Nat.cast_nonneg _) (c := (M : ℚ))
      refine le_trans ?_ hmk
      refine mul_le_mul_of_nonneg_left (probEvent_mono (unifDist σ) fun s hs => ?_) (le_of_lt hMpos)
      have hnot : s ∉ goodS := by
        intro hmem
        simp [hmem] at hs
      have hge : M ≤ (Finset.univ.image (E.locs s) ∩ T).card := by
        by_contra hlt
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ s, Nat.lt_of_not_ge hlt⟩)
      exact decide_eq_true (by exact_mod_cast hge)
    have hcomp_s := probEvent_compl (unifDist σ) (fun s => decide (s ∈ goodS))
    have hbad_div : probEvent (unifDist σ) (fun s => !decide (s ∈ goodS)) ≤
        (1 / (M : ℚ)) * expect (unifDist σ) (fun s => ((Finset.univ.image (E.locs s) ∩ T).card : ℚ)) := by
      have hdiv := (le_div_iff₀' hMpos).mpr hmarkov_s
      rwa [one_div, inv_mul_eq_div]
    have habs := abs_probEvent_sub_le_tvDist (extOutDist E.eval (bitFixingDist T))
      (unifDist (Fin m → Bool)) ev
    have htv_ge := (abs_le.mp habs).2
    linarith
  have hsumP :
      (P.card : ℚ) * ((1 : ℚ) / 2) - (1 / (M : ℚ)) *
          expect (unifDist σ) (fun s => ∑ T ∈ P, ((Finset.univ.image (E.locs s) ∩ T).card : ℚ)) ≤
        (P.card : ℚ) * ε := by
    have h1 := Finset.sum_le_sum hperT
    have hlhs : (∑ T ∈ P, ((1 : ℚ) / 2 - (1 / (M : ℚ)) * expect (unifDist σ)
          (fun s => ((Finset.univ.image (E.locs s) ∩ T).card : ℚ)))) =
        (P.card : ℚ) * ((1 : ℚ) / 2) - (1 / (M : ℚ)) *
          expect (unifDist σ) (fun s => ∑ T ∈ P, ((Finset.univ.image (E.locs s) ∩ T).card : ℚ)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      congr 2
      unfold expect
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
    have hrhs : (∑ _T ∈ P, ε) = (P.card : ℚ) * ε := by simp [Finset.sum_const, nsmul_eq_mul]
    linarith
  have hQbound : ∀ s : σ,
      (n : ℚ) * (∑ T ∈ P, ((Finset.univ.image (E.locs s) ∩ T).card : ℚ)) ≤
        (q : ℚ) * (k : ℚ) * (P.card : ℚ) := by
    intro s
    have hnat := sum_inter_card_powersetCard hk (Finset.univ.image (E.locs s))
    have hqcard : (Finset.univ.image (E.locs s)).card ≤ q := by
      calc
        (Finset.univ.image (E.locs s)).card ≤ (Finset.univ : Finset (Fin q)).card :=
          Finset.card_image_le
        _ = q := by simp
    have hPeq : P.card = Nat.choose n k := by
      simp [P, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hnat_le : n * ∑ T ∈ P, (Finset.univ.image (E.locs s) ∩ T).card ≤ q * k * P.card := by
      rw [hPeq, hnat]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hqcard)
    exact_mod_cast hnat_le
  have hexp_bound :
      (n : ℚ) * expect (unifDist σ) (fun s => ∑ T ∈ P, ((Finset.univ.image (E.locs s) ∩ T).card : ℚ)) ≤
        (q : ℚ) * (k : ℚ) * (P.card : ℚ) := by
    unfold expect
    rw [Finset.mul_sum]
    calc
      ∑ s : σ, (n : ℚ) * ((unifDist σ).p s * ∑ T ∈ P, ((Finset.univ.image (E.locs s) ∩ T).card : ℚ))
          = ∑ s : σ, (unifDist σ).p s * ((n : ℚ) * ∑ T ∈ P, ((Finset.univ.image (E.locs s) ∩ T).card : ℚ)) := by
            refine Finset.sum_congr rfl fun s _ => by ring
      _ ≤ ∑ s : σ, (unifDist σ).p s * ((q : ℚ) * (k : ℚ) * (P.card : ℚ)) :=
            Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hQbound s) ((unifDist σ).nonneg s)
      _ = (q : ℚ) * (k : ℚ) * (P.card : ℚ) := by
            rw [← Finset.sum_mul, (unifDist σ).sum_one, one_mul]
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have hmul_Mn : (P.card : ℚ) * ((1 - 2 * ε) * (M : ℚ) * (n : ℚ)) ≤
      (P.card : ℚ) * (2 * (q : ℚ) * (k : ℚ)) := by
    have h1 : (P.card : ℚ) * (1 - 2 * ε) ≤
        2 * ((1 / (M : ℚ)) * expect (unifDist σ)
          (fun s => ∑ T ∈ P, ((Finset.univ.image (E.locs s) ∩ T).card : ℚ))) := by
      linarith [hsumP]
    have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (le_of_lt hMpos) (le_of_lt hn_pos))
    have hMne : (M : ℚ) ≠ 0 := ne_of_gt hMpos
    have hsimp : 2 * ((1 / (M : ℚ)) *
          expect (unifDist σ) (fun s => ∑ T ∈ P, ((Finset.univ.image (E.locs s) ∩ T).card : ℚ))) *
          ((M : ℚ) * (n : ℚ)) =
        2 * ((n : ℚ) * expect (unifDist σ) (fun s => ∑ T ∈ P, ((Finset.univ.image (E.locs s) ∩ T).card : ℚ))) := by
      field_simp [hMne]
    rw [hsimp] at h2
    have h2' : (P.card : ℚ) * ((1 - 2 * ε) * (M : ℚ) * (n : ℚ)) =
        (P.card : ℚ) * (1 - 2 * ε) * ((M : ℚ) * (n : ℚ)) := by ring
    rw [h2']
    linarith [h2, hexp_bound]
  exact le_of_mul_le_mul_left hmul_Mn hPcard_qpos

end LocalityLowerBound

/-! ## Section 4: Concrete Verified Witness -/

section ConcreteWitness

/-- Primality of the Fermat prime `65537 = 2 ^ 16 + 1`. -/
theorem prime_65537 : Nat.Prime 65537 := by norm_num

/-- **Concrete Verified BSM & Local-Extractor Witness (`vadhan04_concrete_bsm_witness`):**
instantiates `vadhan04_chebyshev_toeplitz_local_ext` and `vadhan04_bsm_one_time_pad_security` with:
- broadcast length `n = 65537 * 65537 = 4295098369`,
- locality `q = 65537 < n` (reading `< 0.002%` of the broadcast),
- message / output length `m = 32 ≥ 1`,
- BSM adversary storage `ν = 400000000` bits,
- unconditionally verified BSM one-time-pad secrecy error `< 1 / 4`. -/
theorem vadhan04_concrete_bsm_witness :
    let p : Nat := 65537
    let q : Nat := 65537
    let n : Nat := q * p
    let m : Nat := 32
    let ν : Nat := 400000000
    let hp : 0 < p := by decide
    let Ext := toeplitzLocalExt (m := m) (poly2WiseSampler (t := q) (p := p) hp)
    q < n ∧ 1 ≤ m ∧
    ∃ ε : ℚ, ε < 1 / 4 ∧
      ∀ (adv : BSMAdversary n ν) (M₀ M₁ : Fin m → Bool),
        tvDist (bsmView Ext adv M₀) (bsmView Ext adv M₁) ≤ ε := by
  have : Fact (Nat.Prime 65537) := ⟨prime_65537⟩
  dsimp only
  refine ⟨by norm_num, by norm_num, ?_⟩
  let ρ : ℚ := 15 / 16
  let L : Nat := 462
  let θ : ℚ := 5 / 462
  let kOut : Nat := 100
  let tLhl : Nat := 10
  let s : Nat := 10
  let εExt : ℚ :=
    2 * (((65537 * 65537 : Nat) : ℚ) * ρ ^ L + 1 / (4 * (65537 : ℚ) * θ ^ 2)) +
      (1 : ℚ) / (2 : ℚ) ^ (tLhl + 1)
  refine ⟨2 * (εExt + (1 : ℚ) / (2 : ℚ) ^ s), ?_, ?_⟩
  · have hρ462 : ρ ^ L ≤ (1 : ℚ) / (2 : ℚ) ^ 42 := by
      have h11 : ρ ^ 11 ≤ 1 / 2 := rho15_16_bounds.1
      have hpow : (ρ ^ 11) ^ 42 ≤ ((1 : ℚ) / 2) ^ 42 := pow_le_pow_left₀ (by positivity) h11 42
      have hL_eq : ρ ^ L = (ρ ^ 11) ^ 42 := by rw [← pow_mul]
      rw [hL_eq]
      simpa [one_div, inv_pow] using hpow
    have hterm1 : (((65537 * 65537 : Nat) : ℚ) * ρ ^ L) ≤ (1 : ℚ) / 1000 := by
      calc
        (((65537 * 65537 : Nat) : ℚ) * ρ ^ L)
            ≤ ((65537 * 65537 : Nat) : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ 42) :=
              mul_le_mul_of_nonneg_left hρ462 (by positivity)
        _ ≤ 1 / 1000 := by norm_num
    have hterm2 : (1 : ℚ) / (4 * (65537 : ℚ) * θ ^ 2) ≤ (1 : ℚ) / 30 := by
      dsimp only [θ]
      norm_num
    have hterm3 : (1 : ℚ) / (2 : ℚ) ^ (tLhl + 1) ≤ (1 : ℚ) / 1000 := by
      dsimp only [tLhl]
      norm_num
    have hterm4 : (1 : ℚ) / (2 : ℚ) ^ s ≤ (1 : ℚ) / 1000 := by
      dsimp only [s]
      norm_num
    have h12 : (((65537 * 65537 : Nat) : ℚ) * ρ ^ L) + 1 / (4 * (65537 : ℚ) * θ ^ 2) ≤
        1 / 1000 + 1 / 30 := add_le_add hterm1 hterm2
    have hεExt_le : εExt ≤ 2 * (1 / 1000 + 1 / 30) + 1 / 1000 :=
      add_le_add (mul_le_mul_of_nonneg_left h12 (by norm_num)) hterm3
    have htot : 2 * (εExt + (1 : ℚ) / (2 : ℚ) ^ s) ≤
        2 * ((2 * (1 / 1000 + 1 / 30) + 1 / 1000) + 1 / 1000) :=
      mul_le_mul_of_nonneg_left (add_le_add hεExt_le hterm4) (by norm_num)
    exact lt_of_le_of_lt htot (by norm_num)
  · intro adv M₀ M₁
    have hηhalf : ρ ^ L ≤ 1 / 2 := by
      have h11 : ρ ^ 11 ≤ 1 / 2 := rho15_16_bounds.1
      have hle : ρ ^ L ≤ ρ ^ 11 :=
        pow_le_pow_of_le_one (by dsimp [ρ]; norm_num) (by dsimp [ρ]; norm_num) (by decide : 11 ≤ L)
      exact le_trans hle h11
    have hExt := vadhan04_chebyshev_toeplitz_local_ext
      (q := 65537) (p := 65537) (m := 32)
      (kMin := 65537 * 65537 - 400000000 - s) (kOut := kOut) (tLhl := tLhl)
      (a := 10) (b := 11) (L := L) (ρ := ρ) (θ := θ)
      (by omega) le_rfl (by omega) (by omega)
      (by dsimp [ρ]; norm_num) (by dsimp [ρ]; norm_num)
      rho15_16_bounds.2 rho15_16_bounds.1 hηhalf
      (by dsimp [θ]; norm_num)
      (by dsimp only [kOut, L, θ, s]; norm_num)
      (by dsimp only [kOut, tLhl]; omega)
    have hεExt0 : 0 ≤ εExt := by
      dsimp only [εExt, ρ, θ, L, tLhl]
      positivity
    exact vadhan04_bsm_one_time_pad_security
      (toeplitzLocalExt (m := 32) (poly2WiseSampler (t := 65537) (p := 65537) (by decide)))
      adv (by dsimp [s]; omega) hεExt0 hExt M₀ M₁

end ConcreteWitness

end PNP.Vadhan04LocalExtractorAndBSMTheorem
