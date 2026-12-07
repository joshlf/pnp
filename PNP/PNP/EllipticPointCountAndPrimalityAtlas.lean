/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Schoof85DivisionPolyFrobeniusCore
import PNP.ECPPGoldwasserKilianDownrunCore
import PNP.AdlemanHuang92Genus2WeilRPTheorem
import PNP.Pratt75LucasPrimalityCore
import PNP.Pratt75SuccinctPrimeTreeCore
import PNP.Pratt75PrimesInNPTheorem
import PNP.SuccinctPrimeCertPratt75Atlas
import PNP.BonetPitassiRazSmallPrimes
import PNP.KabanetsImpagliazzoPITLowerBound
import PNP.PrimeVsCompositeACC0BarrierAtlas
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Elliptic Point Counting and Group-Order Primality Certificates

This atlas packages three modules on elliptic and hyperelliptic methods in primality testing and
connects them to live modules of the repository:

1. `PNP.Schoof85DivisionPolyFrobeniusCore` — Schoof (1985), `doi:10.1090/s0025-5718-1985-0777280-6`:
   the `ℓ = 2` branch of trace computation, division-polynomial degrees with the `ℓ ≠ p` guard,
   Hasse-window CRT reconstruction, and the Frobenius identity on rational points.
2. `PNP.ECPPGoldwasserKilianDownrunCore` — Goldwasser–Kilian (1986/1999),
   `doi:10.1145/12130.12162`, `doi:10.1145/320211.320213`, and Atkin–Morain (1993),
   `doi:10.1090/s0025-5718-1993-1199989-x`: checked affine arithmetic over `ℤ/N`, unconditional and
   Hasse-form soundness, the kernel-checked downrun `2003 → 251 → 47 → 17`, and the mandatory
   `N = 85` guard-sharpness witness.
3. `PNP.AdlemanHuang92Genus2WeilRPTheorem` — Adleman–Huang (1987/1992), `doi:10.1145/28395.28445`,
   `doi:10.1007/bfb0090185`: the Weil interval from the Riemann hypothesis for curves, genus-2
   Jacobian orders from point counts, group-order certificate soundness in any genus, one-sided
   randomized deciders, and the smooth genus-2 witness `y² = x⁵ + 2` over `𝔽₁₁` with `#J = 271`.

## Bridges

- **Bridge 1 (Pratt 1975, `PNP.Pratt75*`, `PNP.SuccinctPrimeCertPratt75Atlas`)**: `2003` is
  certified both by the ECPP downrun (group order `#E = 2008 = 8 · 251`, no factorization of
  `N - 1` needed) and by a Pratt tree (which factors `N - 1 = 2002 = 2 · 7 · 11 · 13`); the
  genus-2 Jacobian order `271` reached by the Adleman–Huang upward step `11 ↦ 271` is itself
  Pratt-certified; and both certificate systems reject the Carmichael number `561`, which passes
  every Fermat test.
- **Bridge 2 (`PNP.BonetPitassiRazSmallPrimes`, `PNP.KabanetsImpagliazzoPITLowerBound`)**: the
  choice-free small-prime supply of Bonet–Pitassi–Raz furnishes Schoof moduli, `O(log p)` primes of
  size `O(log² p)` whose residues determine the trace uniquely in the Hasse window; this
  deterministic, structured identity check is set beside the Kabanets–Impagliazzo theorem that
  derandomizing general polynomial identity testing yields circuit lower bounds.
- **Bridge 3 (`PNP.PrimeVsCompositeACC0BarrierAtlas`)**: prime moduli make `ZMod p` a field, which
  the elliptic group law needs; composite moduli have zero divisors (`2 · 3 = 0` in `ZMod 6`,
  `5 · 17 = 0` in `ZMod 85`), and this is exactly how the `N = 85` sharpness witness evades the
  naive projective test.
- **Capstone (`PNP.GrandBarrierSynthesis`)**: a Peano-free synthesis theorem, and a single
  capstone that is the only declaration assuming
  `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.

## Honest Scope Notes

- **No overclaims about circuit classes or bounded arithmetic.** Nothing here bears on
  `PRIMES ∉ AC⁰[p]`-type lower bounds, on separations of complexity classes, or on the
  bounded-arithmetic results of Jalali–Ježil (2026), `doi:10.1017/fms.2026.10194`; these are
  recorded as context only.
- **Interfaces.** The Hasse and Weil bounds, polynomial-time Jacobian point counting, and prime
  density in Weil intervals are explicit hypotheses in the underlying modules, never axioms.
- **Prior art.** Agrawal–Kayal–Saxena (`PRIMES ∈ P`) is mechanized in
  `https://github.com/cslib-community/cslib-frontier` (`AKS/*`) and is not duplicated.
- **Imports.** This module has no direct `Mathlib` imports.
-/

namespace PNP.EllipticPrimalityAtlas

open PNP.Schoof85 PNP.ECPP PNP.AdlemanHuang92 PNP.Pratt75

/-! ## Section 1: Bridge 1 — Group-Order Certificates versus Pratt Certificates -/

/-- A Pratt certificate for `2003`, with witness `5` and the factorization
`2002 = 2 · 7 · 11 · 13`. -/
def cert2003 : PrattCert :=
  .certNode 2003 5 [(.certTwo, 1), (cert7, 1), (cert11, 1), (cert13, 1)]

/-- A Pratt certificate for `271`, with witness `6` and the factorization `270 = 2 · 3³ · 5`. -/
def cert271 : PrattCert :=
  .certNode 271 6 [(.certTwo, 1), (cert3, 3), (cert5, 1)]

/-- Both Pratt certificates are accepted (checked through the structurally recursive evaluator). -/
theorem cert2003_cert271_verified :
    verifyPrattCert cert2003 = true ∧ verifyPrattCert cert271 = true :=
  ⟨verifyPrattCert_of_fuel 5 cert2003 (by decide), verifyPrattCert_of_fuel 5 cert271 (by decide)⟩

/-- The Pratt certificate system: a tree is accepted for `n` iff it targets `n` and verifies. -/
def prattCertificateSystem : CertificateSystem Nat.Prime PrattCert where
  verify n c := decide (c.target = n) && verifyPrattCert c
  sound n c h := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨ht, hv⟩ := h
    rw [← ht]
    exact verifyPrattCert_sound c hv

/-- **Bridge 1 (`bridge_group_order_vs_pratt`).** `2003` is certified both by the ECPP downrun and
by a Pratt tree: the Pratt tree factors `N - 1 = 2002`, while the ECPP step uses the group order
`#E = 8 · 251 = 2008 ≠ 2002`. The genus-2 Jacobian order `271` produced by the Adleman–Huang upward
step from `p = 11` is Pratt-certified. Both certificate systems reject every certificate for the
Carmichael number `561`, even though `561` passes every Fermat test. -/
theorem bridge_group_order_vs_pratt :
    (verifyChain chain2003 2003 = true ∧ ecppCertificateSystem.verify 2003 chain2003 = true ∧
      verifyPrattCert cert2003 = true ∧ prattCertificateSystem.verify 2003 cert2003 = true ∧
      certFactorProd [(.certTwo, 1), (cert7, 1), (cert11, 1), (cert13, 1)] = 2003 - 1 ∧
      8 * 251 = 2008 ∧ 8 * 251 ≠ 2003 - 1 ∧ Nat.Prime 2003) ∧
    (jacobianOrder 11 21 123 = 271 ∧ verifyPrattCert cert271 = true ∧ Nat.Prime 271 ∧
      11 ^ 2 < 271 + 2 * 11 * 11) ∧
    ((∀ cs : List ECPPCert, ecppCertificateSystem.verify 561 cs = false) ∧
      (∀ c : PrattCert, prattCertificateSystem.verify 561 c = false) ∧
      (∀ a : ℕ, Nat.Coprime a 561 → a ^ 560 ≡ 1 [MOD 561]) ∧ ¬ Nat.Prime 561) := by
  have hv := cert2003_cert271_verified
  have hsys : ecppCertificateSystem.verify 2003 chain2003 = true := by
    simp only [ecppCertificateSystem]
    exact chain2003_verified
  refine ⟨⟨chain2003_verified, hsys, hv.1, ?_, by decide +kernel, by norm_num, by norm_num,
      prime_2003_via_ecpp⟩,
    ⟨genus2_counts_11.2.2.1, hv.2, verifyPrattCert_sound cert271 hv.2, by norm_num⟩,
    ⟨carmichael_561_no_ecpp_chain, fun c => ?_, carmichael_561_passes_all_fermat_tests,
      carmichael_561_composite⟩⟩
  · simp only [prattCertificateSystem, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨rfl, hv.1⟩
  · cases h : prattCertificateSystem.verify 561 c with
    | false => rfl
    | true => exact absurd (prattCertificateSystem.sound 561 c h) carmichael_561_composite

/-! ## Section 2: Bridge 2 — Small-Prime Supply for Schoof's CRT and the PIT Contrast -/

open PNP.BonetPitassiRazSmallPrimes in
/-- The trial-division primality predicate of `BonetPitassiRazSmallPrimes` agrees with
`Nat.Prime`. -/
theorem bprIsPrime_iff (p : ℕ) : IsPrime p ↔ Nat.Prime p := by
  rw [Nat.prime_def_le_sqrt]
  unfold IsPrime
  constructor
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm hle hdvd => h m hm (Nat.le_sqrt.mp hle) (Nat.mod_eq_zero_of_dvd hdvd)⟩
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun d hd hdd hmod => h d hd (Nat.le_sqrt.mpr hdd) (Nat.dvd_of_mod_eq_zero hmod)⟩

open PNP.BonetPitassiRazSmallPrimes in
/-- `prodList` is the list product. -/
theorem bprProdList_eq_prod : ∀ L : List ℕ, prodList L = L.prod
  | [] => rfl
  | a :: as => by
    simp only [prodList, List.prod_cons, bprProdList_eq_prod as]

open PNP.BonetPitassiRazSmallPrimes in
/-- **Bridge 2a (`bpr_small_primes_furnish_schoof_moduli`).** The choice-free small-prime list
`smallPrimes (log₄ p + 3)` of Bonet–Pitassi–Raz consists of at most `log₄ p + 3` primes, each at
most `2 (log₄ p + 4)(log₄ p + 8) = O(log² p)`, and their residues determine every trace candidate
in the Hasse window `t² ≤ 4p` uniquely. -/
theorem bpr_small_primes_furnish_schoof_moduli (p : ℕ) :
    (∀ ℓ ∈ smallPrimes (Nat.log 4 p + 3),
      Nat.Prime ℓ ∧ ℓ ≤ 2 * (Nat.log 4 p + 4) * (Nat.log 4 p + 8)) ∧
    (smallPrimes (Nat.log 4 p + 3)).length ≤ Nat.log 4 p + 3 ∧
    ∀ t t' : ℤ, t ^ 2 ≤ 4 * p → t' ^ 2 ≤ 4 * p →
      (∀ ℓ ∈ smallPrimes (Nat.log 4 p + 3), t ≡ t' [ZMOD ℓ]) → t = t' := by
  obtain ⟨hprime, hsorted, hbound, hprod, _, hlen⟩ := smallPrimes_spec (Nat.log 4 p + 3)
  set L := smallPrimes (Nat.log 4 p + 3) with hL
  have hnodup : L.Nodup := hsorted.imp (fun h => Nat.ne_of_lt h)
  refine ⟨fun ℓ hℓ => ⟨(bprIsPrime_iff ℓ).mp (hprime ℓ hℓ), ?_⟩, hlen, ?_⟩
  · have := hbound ℓ hℓ
    unfold smallPrimesBound at this
    linarith
  · intro t t' ht ht' hcong
    have hS : ((L.toFinset : Finset ℕ) : Set ℕ).Pairwise Nat.Coprime := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, List.mem_toFinset] at ha hb
      exact (Nat.coprime_primes ((bprIsPrime_iff a).mp (hprime a ha))
        ((bprIsPrime_iff b).mp (hprime b hb))).mpr hab
    have hprodeq : ∏ ℓ ∈ L.toFinset, ℓ = prodList L := by
      rw [List.prod_toFinset _ hnodup, List.map_id', bprProdList_eq_prod]
    have hM : 16 * p < (∏ ℓ ∈ L.toFinset, ℓ) ^ 2 := by
      rw [hprodeq]
      have hlog : p < 4 ^ (Nat.log 4 p + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
      have h4 : (2 ^ (Nat.log 4 p + 3)) ^ 2 = 16 * 4 ^ (Nat.log 4 p + 1) := by
        rw [← pow_mul, show (Nat.log 4 p + 3) * 2 = 2 * (Nat.log 4 p + 1) + 4 by ring, pow_add,
          pow_mul]
        norm_num
        ring
      calc 16 * p < 16 * 4 ^ (Nat.log 4 p + 1) := by omega
        _ = (2 ^ (Nat.log 4 p + 3)) ^ 2 := h4.symm
        _ ≤ (prodList L) ^ 2 := Nat.pow_le_pow_left hprod 2
    exact hasse_window_crt_unique hS hM ht ht' fun ℓ hℓ =>
      hcong ℓ (List.mem_toFinset.mp hℓ)

/-- **Bridge 2b (`bridge_schoof_crt_vs_kabanets_impagliazzo`).** Schoof's trace recovery is a
deterministic, structured identity check (unique CRT reconstruction in the Hasse window, with an
`O(log p)` modulus supply), whereas derandomizing *general* polynomial identity testing for integer
circuits would, by Kabanets–Impagliazzo, refute `NEXP ⊆ P/poly` or place the permanent outside
bit-bounded `VP`. -/
theorem bridge_schoof_crt_vs_kabanets_impagliazzo :
    (∀ p : ℕ, ∃ S : Finset ℕ, (∀ ℓ ∈ S, ℓ.Prime ∧ ℓ ≠ p) ∧ S.card ≤ Nat.log 4 p + 4 ∧
      ∀ t t' : ℤ, t ^ 2 ≤ 4 * p → t' ^ 2 ≤ 4 * p → (∀ ℓ ∈ S, t ≡ t' [ZMOD ℓ]) → t = t') ∧
    (PNP.ClockedAlternationCore.InBM_P PNP.SchwartzZippelPIT.circuitPITLang →
      ¬ PNP.KabanetsImpagliazzoPITLowerBound.NEXPSubsetPPoly ∨
        ¬ PNP.SchwartzZippelPIT.InBitBoundedVP (PNP.IdealProofSystem.permanentFamily ℤ)) := by
  refine ⟨fun p => ?_, PNP.KabanetsImpagliazzoPITLowerBound.kabanets_impagliazzo_pit_or⟩
  obtain ⟨S, hS, hcard, hM⟩ := exists_schoof_prime_set p
  refine ⟨S, hS, hcard, fun t t' ht ht' hc => hasse_window_crt_unique ?_ hM ht ht' hc⟩
  intro a ha b hb hab
  exact (Nat.coprime_primes (hS a ha).1 (hS b hb).1).mpr hab

/-! ## Section 3: Bridge 3 — Prime Fields versus Composite Moduli -/

/-- **Bridge 3 (`bridge_prime_fields_vs_composite_moduli`).** The zero divisors of composite moduli
recorded in `PrimeVsCompositeACC0BarrierAtlas` (`2 · 3 = 0` in `ZMod 6`) have the elliptic analogue
`5 · 17 = 0` in `ZMod 85`, which is exactly what lets the `N = 85` data pass the naive projective
test (`5 ∣ Z(k · P)`); over prime fields, Schoof's `ℓ = 2` test is exact. -/
theorem bridge_prime_fields_vs_composite_moduli :
    ((2 : ZMod 6) ≠ 0 ∧ (3 : ZMod 6) ≠ 0 ∧ (2 : ZMod 6) * 3 = 0) ∧
    ((5 : ZMod 85) ≠ 0 ∧ (17 : ZMod 85) ≠ 0 ∧ (5 : ZMod 85) * 17 = 0) ∧
    (¬ Nat.Prime 85 ∧ (projSmul 85 1 (6, 15, 1) 4).2.2 % 85 ≠ 0 ∧
      (projSmul 85 1 (projSmul 85 1 (6, 15, 1) 4) 17).2.2 % 85 = 0 ∧
      Nat.gcd (projSmul 85 1 (6, 15, 1) 4).2.2 85 = 5) ∧
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ A B : ZMod p, shortDisc A B ≠ 0 →
      (Even (frobTrace A B) ↔ ∃ x : ZMod p, cubicRHS A B x = 0)) := by
  have h6 := PNP.PrimeVsCompositeACC0BarrierAtlas.prime_vs_composite_acc0_barrier_atlas
  have h85 := projective_guard_sharpness_85
  exact ⟨h6.2.2.2.2.2.1.1, by decide,
    ⟨h85.1, h85.2.2.2.2.2.2.2.1, h85.2.2.2.2.2.2.2.2.1, h85.2.2.2.2.2.2.2.2.2.1⟩,
    fun p _ hp A B hd => schoof_ell_two_parity_zmod hp A B hd⟩

/-! ## Section 4: Peano-Free Synthesis -/

/-- **Peano-free synthesis (`elliptic_point_count_and_primality_synthesis`).** Unites the three
modules and Bridges 1–3 without any consistency assumption: Schoof's `ℓ = 2` branch, `ℓ ≠ p`
degree criterion, and CRT uniqueness; unconditional Goldwasser–Kilian soundness and the `2003`
downrun; the genus-2 Weil interval and group-order soundness; the Pratt comparison; and the
Bonet–Pitassi–Raz modulus supply. -/
theorem elliptic_point_count_and_primality_synthesis :
    -- Schoof (1985):
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ A B : ZMod p, shortDisc A B ≠ 0 →
      (Even (frobTrace A B) ↔ ∃ x : ZMod p, cubicRHS A B x = 0)) ∧
    (∀ (p ℓ : ℕ) [Fact p.Prime], ℓ.Prime → ℓ ≠ 2 → ∀ W : WeierstrassCurve (ZMod p),
      ((W.preΨ' ℓ).natDegree = (ℓ ^ 2 - 1) / 2 ↔ ℓ ≠ p)) ∧
    -- Goldwasser–Kilian:
    (∀ c : ECPPCert, verifyECPPStep c = true → c.q.Prime → c.N.Prime) ∧
    verifyChain chain2003 2003 = true ∧
    -- Adleman–Huang:
    (∀ (p : ℝ) (α : Fin 2 → ℂ), (∀ i, ‖α i‖ = Real.sqrt p) →
      (Real.sqrt p - 1) ^ 4 ≤ weilJacobianValue α ∧
        weilJacobianValue α ≤ (Real.sqrt p + 1) ^ 4) ∧
    (jacobianOrder 11 21 123 = 271 ∧ Nat.Prime 271) ∧
    -- Bridges:
    (verifyPrattCert cert2003 = true ∧ (∀ cs : List ECPPCert, verifyChain cs 561 = false)) ∧
    (∀ p : ℕ, ∀ t t' : ℤ, t ^ 2 ≤ 4 * p → t' ^ 2 ≤ 4 * p →
      (∀ ℓ ∈ PNP.BonetPitassiRazSmallPrimes.smallPrimes (Nat.log 4 p + 3), t ≡ t' [ZMOD ℓ]) →
        t = t') := by
  have hm1 := schoof85_division_poly_frobenius_master
  have hm2 := ecpp_goldwasser_kilian_master
  have hm3 := adleman_huang92_genus2_master
  exact ⟨hm1.1, hm1.2.2.2.1, hm2.1, hm2.2.2.2.1, hm3.1,
    ⟨genus2_counts_11.2.2.1, prime_271⟩,
    ⟨cert2003_cert271_verified.1, carmichael_561_no_ecpp_chain⟩,
    fun p => (bpr_small_primes_furnish_schoof_moduli p).2.2⟩

/-! ## Section 5: Peano-Isolated Grand-Barrier Capstone -/

/-- **Capstone (`elliptic_primality_grand_barrier_capstone`).** The only declaration of this module
assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. It combines the Peano-free
synthesis (summarized by unconditional Goldwasser–Kilian soundness and the genus-agnostic
group-order certificate theorem) with two results of `GrandBarrierSynthesis`: the active-variable
SAT equivalence and the `Peano`-unprovability of the wordwise oracle identity. -/
theorem elliptic_primality_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ c : ECPPCert, verifyECPPStep c = true → c.q.Prime → c.N.Prime) ∧
    (∀ (N q g : ℕ), 1 < N → q.Prime →
      (∀ r : ℕ, r.Prime → r ∣ N → ∃ (G : Type) (_ : AddCommGroup G) (_ : Finite G),
        (Nat.card G : ℝ) ≤ (Real.sqrt r + 1) ^ (2 * g) ∧ ∃ x : G, x ≠ 0 ∧ q • x = 0) →
      (Real.sqrt (Real.sqrt N) + 1) ^ (2 * g) < q → N.Prime) ∧
    (∀ {n : ℕ} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
    (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar) := by
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hfb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨ecpp_goldwasser_kilian_master.1, adleman_huang92_genus2_master.2.2.2.1, hcf.1,
    hfb.1.1.2.2.2.2.2.2⟩

end PNP.EllipticPrimalityAtlas
