/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.QuadraticResiduesAndCipollaCore
import PNP.JerabekModSqrtToFactoringReduction
import PNP.JerabekAPC1FactoringAndSqrtWitness
import PNP.APC1WitnessingAndPPLS
import PNP.BoundedDepthAutomatabilityBarrierAtlas

/-!
# Factoring, Modular Square Roots, `APC₁` Witnessing, and Cryptographic Proof-Complexity Atlas

This capstone atlas synthesizes our complete formalization of integer factoring (`FACT`), modular
square roots (`MODSQRT`), Jeřábek's `APC₁` / `dWPHP` witnessing reductions, and cryptographic
proof-complexity barriers, uniting:

- `PNP.QuadraticResiduesAndCipollaCore` (Cipolla 1903; Lehmer 1969),
- `PNP.JerabekModSqrtToFactoringReduction` (Rabin 1979; Jeřábek, *J. Comput. Syst. Sci.*
  82(2):380–394, 2016),
- `PNP.JerabekAPC1FactoringAndSqrtWitness` (Jeřábek 2007, 2016; BDGMP 2004; Cook–Thapen 2006),
- `PNP.APC1WitnessingAndPPLS` (`APC₁` `dWPHP` query-tree witnessing & `T¹₂ + WPHP ↔ PPLS`), and
- `PNP.BoundedDepthAutomatabilityBarrierAtlas` (BDGMP `AC⁰`-Frege / `TC⁰`-Frege & BPR / EF
  automatability and feasible-interpolation barriers).

## Architecture (Four Pillars + Grand Atlas)

1. **Pillar 1 — Constructive Quadratic Extensions, Cipolla, Hensel Lifting, & CRT
   (`quadratic_residues_cipolla_hensel_crt_pillar`):**
   - Repeated squaring in `QuadExt p a` in `≤ 2 * (Nat.log2 e + 1)` multiplications and odd-prime
     Frobenius `(t + ω)^p = (t, a^((p - 1)/2))`;
   - Exact residue/non-residue counts `(p - 1) / 2`, Euler's criterion, exact Cipolla seed count
     `(p - 1) / 2` (density `≥ 1/3` for 1 seed and `≥ 1/2` for 2 seeds), and Cipolla's theorem;
   - Quadratic-convergence odd-prime Hensel lifting (`O(log k)` steps), dyadic Hensel lifting
     modulo `2^k`, and constructive CRT root assembly.
2. **Pillar 2 — Rabin–Jeřábek Two-Way `ZPP` Equivalence (`rabin_jerabek_zpp_equivalence_pillar`):**
   - `FACT → MODSQRT` via multi-prime Cipolla + Hensel + CRT (`≥ 1/2` batch density, `≤ 2⁻ᵗ`
     `t`-fold failure);
   - `MODSQRT → FACT` via `≥ 4` distinct square roots, Rabin's `≥ 1/2` splitting density over
     `(ZMod n)ˣ`, and deterministic `O(log² n)`-probe perfect-power detection.
3. **Pillar 3 — Jeřábek's `APC₁` Witnessing & `T¹₂ + WPHP ↔ PPLS` Bridge
   (`jerabek_apc1_witnessing_bridge_pillar`):**
   - `APC₁` `dWPHP` witnessing of `≥ 1/2`-dense predicates applied directly to 2-seed Cipolla
     non-residue search and Rabin factor splitting;
   - Relative to any `DWPHPSelector`, equivalence between totality of `MODSQRT`, nontrivial
     divisor extraction, and full prime-power factorization of odd integers;
   - Published `APC₁` `dWPHP` query-tree witnessing, `T¹₂ + WPHP ↔ PPLS`, and deterministic
     `dWPHP` query lower bounds (`PNP.APC1WitnessingAndPPLS.apc1_witnessing_and_ppls_synthesis`).
4. **Pillar 4 — Blum–Rabin Cryptographic Proof-Complexity & `PV₁` Replacement Barriers
   (`cryptographic_proof_complexity_barriers_pillar`):**
   - Unique QR square roots modulo Blum integers, BDGMP distinct-root factoring, direct
     instantiation of `CookThapenPVReplacementBarrier.HardFactoringInterface` yielding
     `blum_rabin_bb_kpt_factors_modulus`, and the constant-depth `AC⁰`-Frege / `TC⁰`-Frege /
     `NC¹`-Frege / `DAGFrege` / `EF` cryptographic non-interpolation and non-automatability cliff
     (`PNP.BoundedDepthAutomatabilityBarrierAtlas`).
-/

namespace PNP.FactoringAndModularRootsAtlas

open PNP.QuadraticResiduesAndCipollaCore
open PNP.JerabekModSqrtToFactoringReduction
open PNP.JerabekAPC1FactoringAndSqrtWitness
open PNP.APC1ApproxCounting
open PNP.APC1RandomizedComplexity
open PNP.APC1WitnessingCore
open PNP.APC1WitnessingAndPPLS
open PNP.BDGMPDiffieHellmanAC0FregeProofs
open PNP.CookThapenPVReplacementBarrier
open PNP.BoundedDepthAutomatabilityBarrierAtlas
open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.KPTStudentTeacherAndT12PLS
open PNP.TFNPBoundedArithLattice
open PNP.WeakPigeonholeTFNPSubclasses
open PNP.BoundedDepthFregeAndInterpolation (AdmitsPolyFeasibleInterpolation CNFProofSystem)
open PNP.ParisWilkieAC0FregeIndependence (ac0PKFregeSystem)
open PNP.FregeTreeAndLogDepth (dagFregeCNFSystem treeFregeCNFSystem logDepthFregeCNFSystem)
open PNP.BonetPitassiRazFregeBarrier (DiffieHellmanBitHardness)
open PNP.WeakAutomatabilityAndReflectionCore (WeaklyAutomatable SizeSimulates)
open PNP.TC0Frege (tc0PKFregeSystem)
open PNP.BDGMPAC0FregeNonInterpAndNonAutom (DiffieHellmanBitSubexpHard CircuitAutomatable)

/-! ## Pillar 1: Constructive Quadratic Extensions, Cipolla, Hensel Lifting, and CRT -/

/-- **Pillar 1 (`quadratic_residues_cipolla_hensel_crt_pillar`):**
Unites constructive `QuadExt` arithmetic & Frobenius, exact quadratic residue/non-residue
counting, Euler's criterion, Cipolla's theorem & seed densities, odd/dyadic Hensel lifting, and
CRT assembly from `PNP.QuadraticResiduesAndCipollaCore`. -/
theorem quadratic_residues_cipolla_hensel_crt_pillar :
    (∀ {p : Nat} {a : ZMod p} (z : QuadExt p a) (e : Nat),
      QuadExt.quadPow z e = z ^ e ∧ QuadExt.quadPowOps e ≤ 2 * (Nat.log2 e + 1)) ∧
    (∀ {p : Nat} [Fact p.Prime], p ≠ 2 →
      (quadResidues p).card = (p - 1) / 2 ∧
      (quadNonResidues p).card = (p - 1) / 2 ∧
      ∀ {c : ZMod p}, c ≠ 0 →
        ((c ^ ((p - 1) / 2) = 1 ↔ IsSquare c) ∧ (c ^ ((p - 1) / 2) = -1 ↔ ¬ IsSquare c))) ∧
    (∀ {p : Nat} [Fact p.Prime], p ≠ 2 →
      ∀ {c : ZMod p}, c ≠ 0 → IsSquare c →
        (cipollaGoodSeeds p c).card = (p - 1) / 2 ∧
        p ≤ 3 * (cipollaGoodSeeds p c).card ∧
        p * p ≤ 2 * (cipollaGoodSeedPairs p c).card ∧
        ∀ t : ZMod p, t ^ 2 - c ∈ quadNonResidues p →
          (QuadExt.quadPow (⟨t, 1⟩ : QuadExt p (t ^ 2 - c)) ((p + 1) / 2)).im = 0 ∧
          (cipollaSqrt p c t) ^ 2 = c) ∧
    (∀ {p k c r₀ : Nat}, p.Prime → p ≠ 2 → ¬ p ∣ c → r₀ ^ 2 ≡ c [MOD p] →
      (henselLiftOdd p k c r₀) ^ 2 ≡ c [MOD p ^ k] ∧ henselLiftOdd p k c r₀ < p ^ k) ∧
    (∀ {c k : Nat}, c ≡ 1 [MOD 8] → 1 ≤ k →
      (henselLiftTwo c k) ^ 2 ≡ c [MOD 2 ^ k] ∧
      henselLiftTwo c k % 2 = 1 ∧ henselLiftTwo c k < 2 ^ k) ∧
    (∀ {c : Nat} (pairs : List (Nat × Nat)),
      PairwiseCoprimeMods pairs → (∀ q ∈ pairs, q.2 ^ 2 ≡ c [MOD q.1]) →
      (crtAssemble pairs) ^ 2 ≡ c [MOD crtModProd pairs] ∧
      ∀ q ∈ pairs, crtAssemble pairs ≡ q.2 [MOD q.1]) := by
  refine ⟨fun z e => ⟨QuadExt.quadPow_eq_pow z e, QuadExt.quadPowOps_le e⟩,
    fun {_} _ hp2 => ⟨card_quadResidues_zmod_prime hp2, card_quadNonResidues_zmod_prime hp2,
      fun hc => euler_criterion_zmod_prime hp2 hc⟩,
    fun {_} _ hp2 {_} hc hsq => ⟨card_cipolla_good_seeds hp2 hc hsq,
      cipolla_single_seed_density_ge_third hp2 hc hsq,
      cipolla_two_seed_density_ge_half hp2 hc hsq,
      fun _ hnr => cipolla_sqrt_correct hp2 hsq hnr⟩,
    fun hp hp2 hnd hmod => hensel_lift_mod_prime_pow hp hp2 hnd hmod,
    fun hc8 hk => hensel_lift_mod_two_pow hc8 _ hk,
    fun pairs hpw hroots => crt_sqrt_from_factorization pairs hpw hroots⟩

/-! ## Pillar 2: Rabin–Jeřábek Two-Way `ZPP` Equivalence (`FACT ↔ MODSQRT`) -/

/-- **Pillar 2 (`rabin_jerabek_zpp_equivalence_pillar`):**
Packages the full two-way randomized zero-error (`ZPP`) reduction between integer factoring and
modular square roots modulo odd integers, including exact `≥ 1/2` single-round densities,
`≤ 2⁻ᵗ` amplified failure bounds, `≥ 4` distinct unit square roots, and deterministic
polynomial-time perfect-power detection. -/
theorem rabin_jerabek_zpp_equivalence_pillar :
    (∀ {n c : Nat} (F : OddFactorization n),
      Nat.Coprime c n → (∃ s : Nat, s ^ 2 ≡ c [MOD n]) →
      ZeroErrorAlg (modSqrtFromFactorizationAlg F c) (fun r => r ^ 2 ≡ c [MOD n] ∧ r < n) ∧
      Fintype.card (FactorSeedSpace F) ≤
        2 * (successSeeds (modSqrtFromFactorizationAlg F c)).card ∧
      ∀ t : Nat,
        ZeroErrorAlg (amplifySearch t (modSqrtFromFactorizationAlg F c))
          (fun r => r ^ 2 ≡ c [MOD n] ∧ r < n) ∧
        2 ^ t * (failSeeds (amplifySearch t (modSqrtFromFactorizationAlg F c))).card ≤
          Fintype.card (Fin t → FactorSeedSpace F)) ∧
    (∀ {n : Nat} [NeZero n], 2 ≤ n → Odd n → ¬ n.Prime →
      ∀ (f : ZMod n → ZMod n),
      (∀ x : (ZMod n)ˣ, (f ((x : ZMod n) ^ 2)) ^ 2 = (x : ZMod n) ^ 2) →
      ZeroErrorAlg (factoringAlgOfModSqrt n f) (fun d => 1 < d ∧ d < n ∧ d ∣ n) ∧
      Fintype.card (ZMod n)ˣ ≤ 2 * (successSeeds (factoringAlgOfModSqrt n f)).card ∧
      ∀ t : Nat,
        ZeroErrorAlg (amplifySearch t (factoringAlgOfModSqrt n f))
          (fun d => 1 < d ∧ d < n ∧ d ∣ n) ∧
        2 ^ t * (failSeeds (amplifySearch t (factoringAlgOfModSqrt n f))).card ≤
          Fintype.card (Fin t → (ZMod n)ˣ)) ∧
    (∀ {n a b : Nat} [NeZero n], Odd n → n = a * b → Nat.Coprime a b → 1 < a → 1 < b →
      ∀ x : (ZMod n)ˣ,
        4 ≤ (Finset.univ.filter fun w : (ZMod n)ˣ =>
          (w : ZMod n) ^ 2 = (x : ZMod n) ^ 2).card) ∧
    ((∀ n a e, detectPerfectPower n = some (a, e) →
        1 < a ∧ a < n ∧ a ∣ n ∧ 2 ≤ e ∧ a ^ e = n) ∧
      (∀ p e, p.Prime → 2 ≤ e → detectPerfectPower (p ^ e) = some (p, e)) ∧
      (∀ n, detectPerfectPowerProbes n ≤ (Nat.log2 n + 1) ^ 2)) :=
  factoring_zpp_equiv_modSqrt

/-! ## Pillar 3: Jeřábek's `APC₁` Witnessing & `T¹₂ + WPHP ↔ PPLS` Bridge -/

/-- **Pillar 3 (`jerabek_apc1_witnessing_bridge_pillar`):**
Unites the `APC₁` `dWPHP` witnessing theorems for Cipolla non-residue search and Rabin factor
splitting, the `DWPHPSelector`-relative `MODSQRT ↔ FACT` totality equivalence, and our published
`APC₁` `dWPHP` oracle-tree witnessing and `T¹₂ + WPHP ↔ PPLS` characterization from
`PNP.APC1WitnessingAndPPLS`. -/
theorem jerabek_apc1_witnessing_bridge_pillar :
    (∀ {p : Nat} [Fact p.Prime], p ≠ 2 → ∀ {c : ZMod p}, c ≠ 0 → IsSquare c →
      let P := cipollaPairPred p c
      let a := (badFinList P).length
      ProbGe P 1 2 ∧ 2 * a ≤ p * p ∧
      (∀ y (hy : DWPHPWitness (badSeedMap P) a (p * p) y),
        let t := cipollaPairExtractSeed p c ⟨y, hy.1⟩
        t ^ 2 - c ∈ quadNonResidues p ∧ (cipollaSqrt p c t) ^ 2 = c)) ∧
    (∀ {n a b : Nat} [NeZero n], Odd n → n = a * b → Nat.Coprime a b → 1 < a → 1 < b →
      ∀ (f : ZMod n → ZMod n),
      (∀ x : (ZMod n)ˣ, (f ((x : ZMod n) ^ 2)) ^ 2 = (x : ZMod n) ^ 2) →
      ∀ (e : (ZMod n)ˣ ≃ Fin (Fintype.card (ZMod n)ˣ)),
      let M := Fintype.card (ZMod n)ˣ
      let P : Fin M → Bool := fun k => zeroErrorBool (rabinSplitStep n f) (e.symm k)
      let aBad := (badFinList P).length
      ProbGe P 1 2 ∧ 2 * aBad ≤ M ∧
      (∀ y (hy : DWPHPWitness (badSeedMap P) aBad M y),
        ∃ d, rabinSplitStep n f (e.symm ⟨y, hy.1⟩) = some d ∧ 1 < d ∧ d < n ∧ d ∣ n)) ∧
    (DWPHPSelector →
      (Nonempty TotalModSqrtWitness ↔ Nonempty TotalOddDivisorWitness) ∧
      (Nonempty TotalModSqrtWitness ↔ Nonempty TotalOddFactorWitness) ∧
      (Nonempty TotalOddDivisorWitness ↔ Nonempty TotalOddFactorWitness)) ∧
    ((∀ {ctx : Nat} (R : PV1SearchProblem ctx) (π : APC1WitnessProof [] [R.toSigma1b] []),
        ∃ T : DWPHPQueryTree ctx, T.maxQueries ≤ π.dwphpDepth ∧
          ∀ (ρ : Fin ctx → Nat) (y : Nat), T.RelEval ρ y → R.IsSolution ρ y) ∧
     (∀ {ctx : Nat} (R : PV1SearchProblem ctx),
        (Nonempty (T12PlusWPHPProof true [] [R.toSigma1b]) ↔
          ∃ P : PV1PPLSInstance 1, Nonempty (BoundedTuringReduces R P.toSearchProblem))) ∧
     (∀ (d a b : Nat), d < a → 0 < b → ∀ (T : DetQueryTree d),
        let y₀ := T.eval (fun _ => 0)
        b ≤ y₀ ∨ ∃ (x₀ : Nat) (fAdv : Nat → Nat),
          x₀ < a ∧ fAdv x₀ = y₀ ∧ T.eval fAdv = y₀ ∧ ¬ DWPHPWitness fAdv a b (T.eval fAdv))) := by
  have hPPLS := apc1_witnessing_and_ppls_synthesis
  refine ⟨fun {_} _ hp2 {_} hc hsq => ?_, fun hodd hab hcop ha hb f hf e => ?_,
    fun S => apc1_modSqrt_iff_factoring_witness S,
    ⟨hPPLS.2.1, hPPLS.2.2.1, hPPLS.2.2.2⟩⟩
  · have h := apc1_witnesses_cipolla_nonresidue hp2 hc hsq
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · have h := apc1_witnesses_rabin_factor_split hodd hab hcop ha hb f hf e
    exact ⟨h.1, h.2.1, h.2.2.1⟩

/-! ## Pillar 4: Blum–Rabin Cryptographic Proof-Complexity & `PV₁` Replacement Barriers -/

/-- **Pillar 4 (`cryptographic_proof_complexity_barriers_pillar`):**
Connects Blum-integer modular square roots (`blum_qr_unique_qr_sqrt`,
`blum_distinct_sqrt_factors_N`) directly to Cook–Thapen's `PV₁` replacement barrier
(`blum_rabin_bb_kpt_factors_modulus`, `hardFactoring_bb_kpt_factors_modulus`) and to the BDGMP /
BPR / EF cryptographic non-interpolation and non-automatability cliff
(`PNP.BoundedDepthAutomatabilityBarrierAtlas`). -/
theorem cryptographic_proof_complexity_barriers_pillar :
    (∀ {N p q : Nat} (hBlum : IsBlumInteger N p q) (hcop : Nat.Coprime p q) (y : ZMod N),
      IsSquare y →
      (blumQRSqrt hBlum.2.2.2.2.2 hcop y) ^ 2 = y ∧
      IsSquare (blumQRSqrt hBlum.2.2.2.2.2 hcop y) ∧
      ∀ r : ZMod N, r ^ 2 = y → IsSquare r → r = blumQRSqrt hBlum.2.2.2.2.2 hcop y) ∧
    (∀ {N p q x y : Nat}, IsBlumInteger N p q →
      x ^ 2 % N = y ^ 2 % N → x % N ≠ y % N → (x + y) % N ≠ 0 →
      1 < Nat.gcd (x + y) N ∧ Nat.gcd (x + y) N < N ∧ Nat.gcd (x + y) N ∣ N) ∧
    (∀ (P : BlumRabinParamFamily) {n K : Nat},
      BijectionBBKPTStudent P.toRSRBijection.toOneWayBijection n K →
      ∃ d : Nat, 1 < d ∧ d < P.modN n ∧ d ∣ P.modN n) ∧
    (∀ (H : HardFactoringInterface) {n K : Nat},
      BijectionBBKPTStudent H.bijection.toOneWayBijection n K →
      ∃ d : Nat, 1 < d ∧ d < H.modN n ∧ d ∣ H.modN n) ∧
    (∀ q : Nat, 1 ≤ q →
      ∃ d₀ : Nat, 1 ≤ d₀ ∧
        (DiffieHellmanBitSubexpHard q →
          ∀ d : Nat, d₀ ≤ d →
            ¬ AdmitsPolyFeasibleInterpolation (ac0PKFregeSystem d) ∧
            ¬ WeaklyAutomatable (ac0PKFregeSystem d) ∧
            ¬ CircuitAutomatable (ac0PKFregeSystem d) ∧
            ¬ AdmitsPolyFeasibleInterpolation (tc0PKFregeSystem d) ∧
            ¬ WeaklyAutomatable (tc0PKFregeSystem d) ∧
            ¬ CircuitAutomatable (tc0PKFregeSystem d) ∧
            ∀ Q : CNFProofSystem, SizeSimulates Q (ac0PKFregeSystem d) →
              ¬ WeaklyAutomatable Q ∧ ¬ CircuitAutomatable Q)) ∧
    (DiffieHellmanBitHardness →
      ¬ AdmitsPolyFeasibleInterpolation dagFregeCNFSystem ∧
      ¬ AdmitsPolyFeasibleInterpolation treeFregeCNFSystem ∧
      ∃ C₁ C₂ : Nat,
        ¬ AdmitsPolyFeasibleInterpolation (logDepthFregeCNFSystem C₁ C₂)) := by
  have hAtlas := bounded_depth_automatability_barrier_grand_atlas
  exact ⟨fun hBlum hcop y hy => blum_qr_unique_qr_sqrt hBlum hcop y hy,
    fun hBlum hsq hne hsum => blum_distinct_sqrt_factors_N hBlum hsq hne hsum,
    fun P {_ _} S => blum_rabin_bb_kpt_factors_modulus P S,
    fun H {_ _} S => hardFactoring_bb_kpt_factors_modulus H S,
    hAtlas.2.2.1.2,
    hAtlas.2.2.2.2.1⟩

/-! ## Grand Unified Capstone Atlas -/

/-- **Grand Factoring, Modular Square Roots, `APC₁`, and Cryptographic Barriers Atlas
(`factoring_and_modular_roots_grand_atlas`):**
Master unification of all four pillars:
1. Constructive `QuadExt` repeated squaring, exact residue/non-residue counting, Euler's
   criterion, Cipolla's theorem & seed densities, odd/dyadic Hensel lifting, and CRT root
   assembly (`quadratic_residues_cipolla_hensel_crt_pillar`);
2. Rabin–Jeřábek two-way `ZPP` equivalence `FACT ↔ MODSQRT` with `≥ 1/2` densities, `≤ 2⁻ᵗ`
   amplification, `≥ 4` distinct square roots, and polynomial-time perfect-power detection
   (`rabin_jerabek_zpp_equivalence_pillar`);
3. Jeřábek's `APC₁` `dWPHP` witnessing of Cipolla non-residues and Rabin factor splits,
   `DWPHPSelector`-relative `MODSQRT ↔ FACT` totality equivalence, and `APC₁` query-tree
   witnessing / `T¹₂ + WPHP ↔ PPLS` (`jerabek_apc1_witnessing_bridge_pillar`);
4. Blum–Rabin `BDGMP` distinct-root factoring, Cook–Thapen `HardFactoringInterface` / `PV₁`
   replacement barrier, and the `AC⁰`-Frege / `TC⁰`-Frege / `NC¹`-Frege / Frege cryptographic
   non-interpolation and non-automatability cliff
   (`cryptographic_proof_complexity_barriers_pillar`). -/
theorem factoring_and_modular_roots_grand_atlas :
    (type_of% quadratic_residues_cipolla_hensel_crt_pillar) ∧
    (type_of% rabin_jerabek_zpp_equivalence_pillar) ∧
    (type_of% jerabek_apc1_witnessing_bridge_pillar) ∧
    (type_of% cryptographic_proof_complexity_barriers_pillar) :=
  ⟨quadratic_residues_cipolla_hensel_crt_pillar,
   rabin_jerabek_zpp_equivalence_pillar,
   jerabek_apc1_witnessing_bridge_pillar,
   cryptographic_proof_complexity_barriers_pillar⟩

end PNP.FactoringAndModularRootsAtlas
