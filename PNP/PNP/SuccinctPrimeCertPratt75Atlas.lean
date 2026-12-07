/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Pratt75LucasPrimalityCore
import PNP.Pratt75SuccinctPrimeTreeCore
import PNP.Pratt75PrimesInNPTheorem
import PNP.OptimalProofSystems
import PNP.ConstructiveKarpLipton
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis
import PNP.SchwartzZippelAndPITCore
import PNP.NisanZuckermanExtractorCore

/-!
# Atlas: Succinct Primality Certificates and `PRIMES ∈ NP ∩ coNP` (Pratt 1975)

This atlas packages the four-module Lean 4 formalization of Vaughan R. Pratt,
*"Every Prime Has a Succinct Certificate"*, *SIAM Journal on Computing* 4(3):214–220 (1975),
`doi:10.1137/0204018`, and connects it to six live modules in the repository.

## Architecture

1. `PNP.Pratt75LucasPrimalityCore`:
   - Computable binary repeated-squaring modular exponentiation (`modPowMod`) with exact
     correctness (`modPowMod_eq`) and explicit modular-multiplication bound
     `modPowMults e ≤ 2 * (Nat.log 2 e + 1)`.
   - Unconditional Lucas converse of Fermat's Little Theorem (`pratt75_lucas_sound`,
     `pratt75_lucas_complete`, `pratt75_lucas_primality_criterion`) via cyclic unit groups
     `(ZMod p)ˣ` and Euler's totient characterization `φ(p) = p - 1 ↔ Nat.Prime p`.
   - Factorization-list reduction (`pratt75_lucas_sound_of_factorList`) and Pocklington's
     partial-factorization criterion (`pratt75_pocklington_core`).
2. `PNP.Pratt75SuccinctPrimeTreeCore`:
   - Inductive Pratt primality certificate trees (`PrattCert`) and computable recursive
     verifier (`verifyPrattCert`).
   - Exact soundness (`verifyPrattCert_sound`) and completeness with Pratt's sharp
     logarithmic bounds (`exists_succinct_prattCert_of_prime`): `nodeCount ≤ 2 log₂ p`,
     `expSum ≤ 2 log₂ p`, `multCount ≤ 4 log₂ p` (Pratt 1975 Lemma 2), serialized bit-length
     `bitLen ≤ 18 · (log₂ p + 1)²`, verification multiplications
     `verifMults ≤ 14 · (log₂ p + 1)²`, and bit-operations `verifBitOps ≤ 14 · (log₂ p + 2)⁴`.
3. `PNP.Pratt75PrimesInNPTheorem`:
   - Prefix-free binary bitstring codec (`encodePrattCert` / `decodePrattCert`) with exact
     round-trip and `≤ 54 · (log₂ p + 1)²`-bit encodings (`verifyPrattWord_complete`).
   - Flagship complexity theorems: `pratt75_primes_in_np` (`PRIMES ∈ NP`),
     `pratt75_composites_in_np` (`COMPOSITES ∈ NP`), `pratt75_primes_in_np_inter_conp`
     (`PRIMES ∈ NP ∩ coNP`), and `pratt75_np_complete_primes_implies_np_eq_conp` (if `PRIMES`
     were `NP`-complete, then `NP = coNP`).
   - Pocklington partial-factorization verifier (`pratt75_pocklington_partial_cert`), 11
     kernel-verified concrete prime trees (including Fermat prime `65537 = 2¹⁶ + 1` in just
     2 nodes), and the Carmichael-number sharpness counterexample (`561 = 3 · 11 · 17`),
     proving that Fermat's test alone is unsound while Pratt's prime-divisor checks reject
     every candidate certificate for `561`.
4. `PNP.SuccinctPrimeCertPratt75Atlas` (this module):
   - Direct algebraic bridges showing that any verified `PrattCert` unconditionally unlocks
     prime-field Polynomial Identity Testing (`PNP.SchwartzZippelAndPITCore`) and exact
     `k`-wise independent polynomial hashing (`PNP.NisanZuckermanExtractorCore`) over
     `ZMod c.target`, instantiated concretely for the 2-node certificate `cert65537`.
   - Complexity-landscape bridges to `PNP.OptimalProofSystems`, `PNP.ConstructiveKarpLipton`,
     `PNP.SelfReduciblePSPACE`, and `PNP.GrandBarrierSynthesis`.
   - Bundled atlas structure `SuccinctPrimeCertPratt75Atlas` and unconditional proof
     `succinct_prime_cert_pratt75_atlas`.

## Honest Scope Notes

- **Historical Context (`PRIMES ∈ NP ∩ coNP` vs. `PRIMES ∈ P`):** Pratt (1975) established
  `PRIMES ∈ NP` and `PRIMES ∈ NP ∩ coNP` — making primality the landmark natural problem in
  `NP ∩ coNP` for nearly three decades before Agrawal, Kayal, and Saxena (*PRIMES is in P*,
  *Annals of Mathematics* 160(2):781–793, 2004) placed `PRIMES ∈ P` (mechanized separately in
  `cslib-frontier`'s `AKS.lean`).
- **Verification Cost Model vs. Single-Tape Turing Machine Compilation:** `SuccinctVerifier`
  and `verifBitOps` track exact deterministic modular-multiplication and schoolbook
  bit-operation counts (`O((log₂ p)²)` modular multiplications and `O((log₂ p)⁴)` bit-ops)
  together with a computable binary-word codec (`encodePrattCert` / `decodePrattCert`), rather
  than compiling arithmetic circuits down to a single-tape `BinaryMachine.Program` as used in
  `PNP.SATCertificate.InP` / `PNP.OptimalProofSystems.InP`.
- **Standard Foundations:** Every theorem in this four-module development is proved outright
  using only Lean's standard three axioms (`propext`, `Classical.choice`, `Quot.sound`),
  without proof holes or extra axioms.
-/

namespace PNP.Pratt75

/-! ## Section 1: Direct Prime-Field Bridges to `SchwartzZippelAndPITCore` & `NisanZuckermanExtractorCore` -/

/-- **Certified Prime-Field PIT Bridge (`prattCert_enables_zmod_pit`):**
Any Pratt certificate `c` accepted by `verifyPrattCert` directly certifies that `ZMod c.target`
is a prime field, unlocking the exact Schwartz–Zippel zero-polynomial characterization over
`zmodGrid c.target` (`PNP.SchwartzZippelPIT.algCircuit_isZeroPoly_iff_zmodGrid`). -/
theorem prattCert_enables_zmod_pit (c : PrattCert) (hc : verifyPrattCert c = true)
    {n : ℕ} (C : PNP.IdealProofSystem.AlgCircuit (ZMod c.target) n)
    (hdeg : C.formalDegree < c.target) :
    have : NeZero c.target := ⟨(verifyPrattCert_sound c hc).ne_zero⟩
    C.IsZeroPoly ↔
      ∀ a ∈ PNP.SchwartzZippelPIT.gridPoints n (PNP.SchwartzZippelPIT.zmodGrid c.target),
        C.eval a = 0 :=
  PNP.SchwartzZippelPIT.algCircuit_isZeroPoly_iff_zmodGrid (verifyPrattCert_sound c hc) C hdeg

/-- Concrete prime-field PIT instantiation using the 2-node Fermat-prime certificate
`cert65537`: every algebraic circuit over `ZMod 65537` of formal degree `< 65537` is the zero
polynomial iff it vanishes on the full `ZMod 65537` grid. -/
theorem pit_zmod_65537_certified {n : ℕ}
    (C : PNP.IdealProofSystem.AlgCircuit (ZMod 65537) n) (hdeg : C.formalDegree < 65537) :
    C.IsZeroPoly ↔
      ∀ a ∈ PNP.SchwartzZippelPIT.gridPoints n (PNP.SchwartzZippelPIT.zmodGrid 65537),
        C.eval a = 0 :=
  prattCert_enables_zmod_pit cert65537
    concrete_prattCerts_verified.2.2.2.2.2.2.2.2.2.2.1 C hdeg

/-- **Certified Prime-Field `k`-Wise Independence Bridge (`prattCert_enables_kwise_poly_hash`):**
Any verified Pratt certificate `c` supplies `Fact c.target.Prime`, directly unlocking exact
`k`-wise uniform polynomial hashing over `ZMod c.target` from
`PNP.NisanZuckermanExtractorCore.kWisePolyHash_uniform_on_tuples`. -/
theorem prattCert_enables_kwise_poly_hash (c : PrattCert) (hc : verifyPrattCert c = true)
    {k s : ℕ} (hs : s ≤ k)
    (u : Fin s → ZMod c.target) (hu : Function.Injective u) :
    have : NeZero c.target := ⟨(verifyPrattCert_sound c hc).ne_zero⟩
    PNP.NisanZuckermanExtractorCore.mapDist
      (fun a : Fin k → ZMod c.target =>
        fun i : Fin s => PNP.NisanZuckermanExtractorCore.polyEvalZMod a (u i))
      (PNP.NisanZuckermanExtractorCore.unifDist (Fin k → ZMod c.target)) =
      PNP.NisanZuckermanExtractorCore.unifDist (Fin s → ZMod c.target) := by
  have hp : Nat.Prime c.target := verifyPrattCert_sound c hc
  have : Fact c.target.Prime := ⟨hp⟩
  exact PNP.NisanZuckermanExtractorCore.kWisePolyHash_uniform_on_tuples hs u hu

/-- Concrete `k`-wise independent polynomial hash instantiation over `ZMod 65537`, certified
directly from the 2-node certificate `cert65537`. -/
theorem kwise_poly_hash_65537_certified {k s : ℕ} (hs : s ≤ k)
    (u : Fin s → ZMod 65537) (hu : Function.Injective u) :
    PNP.NisanZuckermanExtractorCore.mapDist
      (fun a : Fin k → ZMod 65537 =>
        fun i : Fin s => PNP.NisanZuckermanExtractorCore.polyEvalZMod a (u i))
      (PNP.NisanZuckermanExtractorCore.unifDist (Fin k → ZMod 65537)) =
      PNP.NisanZuckermanExtractorCore.unifDist (Fin s → ZMod 65537) :=
  prattCert_enables_kwise_poly_hash cert65537
    concrete_prattCerts_verified.2.2.2.2.2.2.2.2.2.2.1 hs u hu

/-! ## Section 2: Bundled Atlas Theorem and Multi-Module Complexity Bridges -/

/-- Bundled statement of the Pratt (1975) succinct primality formalization together with its
bridges to six live repository modules (`OptimalProofSystems`, `ConstructiveKarpLipton`,
`SelfReduciblePSPACE`, `GrandBarrierSynthesis`, `SchwartzZippelAndPITCore`, and
`NisanZuckermanExtractorCore`). -/
structure SuccinctPrimeCertPratt75Atlas : Prop where
  -- (M1) Binary repeated-squaring correctness and `≤ 2 (⌊log₂ e⌋ + 1)` multiplication bound.
  modpow_correct_and_fast :
    ∀ a e m : ℕ, modPowMod a e m = a ^ e % m ∧ modPowMults e ≤ 2 * (Nat.log 2 e + 1)
  -- (M1) Unconditional Lucas primality criterion for all `p ≥ 2`.
  lucas_criterion :
    ∀ p : ℕ, 2 ≤ p → (Nat.Prime p ↔ ∃ a : ℕ, IsLucasWitness p a)
  -- (M2) Soundness of the computable Pratt certificate verifier.
  pratt_verifier_sound :
    ∀ c : PrattCert, verifyPrattCert c = true → Nat.Prime c.target
  -- (M2) Completeness with Pratt's `≤ 2 log₂ p` nodes, `≤ 4 log₂ p` mults, `O(log² p)` bits,
  -- `O(log² p)` verification multiplications, and `O(log⁴ p)` verification bit-ops.
  pratt_succinct_complete :
    ∀ p : ℕ, Nat.Prime p →
      ∃ c : PrattCert,
        c.target = p ∧
        verifyPrattCert c = true ∧
        nodeCount c ≤ 2 * Nat.log 2 p ∧
        multCount c ≤ 4 * Nat.log 2 p ∧
        bitLen c ≤ 18 * (Nat.log 2 p + 1) ^ 2 ∧
        verifMults c ≤ 14 * (Nat.log 2 p + 1) ^ 2 ∧
        verifBitOps c ≤ 14 * (Nat.log 2 p + 2) ^ 4
  -- (M3) Prefix-free binary-word certificate verifier soundness and quadratic length bound.
  binary_word_codec :
    (∀ n w, verifyPrattWord n w = true → Nat.Prime n) ∧
    (∀ p, Nat.Prime p → ∃ w : List Bool,
      verifyPrattWord p w = true ∧ w.length ≤ 54 * (Nat.log 2 p + 1) ^ 2)
  -- (M3) Flagship Pratt (1975) theorem: `PRIMES ∈ NP ∩ coNP` and `NP`-completeness collapse.
  primes_in_np_inter_conp :
    InSuccinctNPInterCoNP Nat.Prime ∧
    ((∀ L : ℕ → Prop, InSuccinctNP L → Nonempty (PolyManyOneReduction L Nat.Prime)) →
      ∀ L : ℕ → Prop, InSuccinctNP L ↔ InSuccinctCoNP L)
  -- (M3) Pocklington partial-factorization soundness and concrete `p = 211` certification.
  pocklington_partial :
    (∀ pc : PocklingtonCert, verifyPocklingtonCert pc = true → Nat.Prime pc.target) ∧
    Nat.Prime 211
  -- (M3) Concrete Fermat-prime `65537` witness (2 tree nodes) & Carmichael-`561` sharpness.
  concrete_and_carmichael_sharpness :
    (verifyPrattCert cert65537 = true ∧ nodeCount cert65537 = 2 ∧ Nat.Prime 65537) ∧
    (¬ Nat.Prime 561 ∧
      (∀ a : ℕ, Nat.Coprime a 561 → a ^ 560 ≡ 1 [MOD 561]) ∧
      (∀ a : ℕ, Nat.Coprime a 561 → a ^ ((561 - 1) / 7) ≡ 1 [MOD 561]) ∧
      (∀ c : PrattCert, c.target = 561 → verifyPrattCert c = false))
  -- (Bridge 1: `PNP.OptimalProofSystems`) Complement symmetry of `InP` and certified
  -- universal proof-system soundness for `coSatWord`.
  bridge_optimal_proof_systems :
    (PNP.SATCertificate.InP PNP.OptimalProofSystems.coSatWord ↔
      PNP.SATCertificate.InP PNP.SATCertificate.satWord) ∧
    (∀ x pf' : List Bool,
      PNP.OptimalProofSystems.certifiedUniversalAccepts x pf' = true →
      PNP.OptimalProofSystems.coSatWord x = true)
  -- (Bridge 2: `PNP.ConstructiveKarpLipton`) Non-uniform diagonal lower bound and
  -- constructive Karp–Lipton `Π₂ ↔ Σ₂` collapse under `SAT ∈ P/poly`.
  bridge_karp_lipton :
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    (PNP.ConstructiveKarpLipton.InPPoly PNP.SATCertificate.satWord →
      ∃ c k : ℕ, ∀ (n₁ n₂ : ℕ) (φ : PNP.FiniteSearch.Formula (n₁ + n₂)),
        PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
          ∃ Cs : List PNP.OracleCircuit.Circuit,
            Cs.length = (PNP.SATCertificate.encodeFormula φ).length + 1 ∧
            (∀ (m : ℕ) (hm : m < Cs.length),
              (PNP.OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
            ∀ (u : List Bool) (hu : u.length = n₁),
              (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
                (fun i => PNP.OracleCircuit.lookup
                  (PNP.ConstructiveKarpLipton.circuitSelfReduce Cs
                    (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true)
  -- (Bridge 3: `PNP.SelfReduciblePSPACE`) Local Bellman QBF verification vs. uniform
  -- QBF-collapsing oracle impossibility beyond `NP ∩ coNP`.
  bridge_pspace :
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
      (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    (¬ ∃ e : ℕ, ∀ A : List Bool → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : ℕ, ∀ x : List Bool, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x))
  -- (Bridge 4: `PNP.GrandBarrierSynthesis`) Unconditional constructive separations
  -- panorama alongside the neutral `¬ InP satWord` equivalence.
  bridge_grand_barrier :
    (∀ {n : ℕ} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
    ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
      (¬ PNP.SATCertificate.satExists.Evalb (M := ℕ) ![]))
  -- (Bridge 5: `PNP.SchwartzZippelAndPITCore`) Certified prime-field PIT via Pratt certs.
  bridge_schwartz_zippel_pit :
    ∀ (c : PrattCert) (hc : verifyPrattCert c = true) (n : ℕ)
      (C : PNP.IdealProofSystem.AlgCircuit (ZMod c.target) n),
      C.formalDegree < c.target →
      have : NeZero c.target := ⟨(verifyPrattCert_sound c hc).ne_zero⟩
      C.IsZeroPoly ↔
        ∀ a ∈ PNP.SchwartzZippelPIT.gridPoints n (PNP.SchwartzZippelPIT.zmodGrid c.target),
          C.eval a = 0
  -- (Bridge 6: `PNP.NisanZuckermanExtractorCore`) Certified `k`-wise polynomial hashing
  -- over `ZMod c.target` unlocked directly by any verified Pratt certificate.
  bridge_nisan_zuckerman_extractor :
    ∀ (c : PrattCert) (hc : verifyPrattCert c = true) (k s : ℕ),
      s ≤ k →
      ∀ (u : Fin s → ZMod c.target), Function.Injective u →
      have : NeZero c.target := ⟨(verifyPrattCert_sound c hc).ne_zero⟩
      PNP.NisanZuckermanExtractorCore.mapDist
        (fun a : Fin k → ZMod c.target =>
          fun i : Fin s => PNP.NisanZuckermanExtractorCore.polyEvalZMod a (u i))
        (PNP.NisanZuckermanExtractorCore.unifDist (Fin k → ZMod c.target)) =
        PNP.NisanZuckermanExtractorCore.unifDist (Fin s → ZMod c.target)

/-- **The Pratt (1975) Atlas Theorem (`succinct_prime_cert_pratt75_atlas`):**
All fourteen fields of `SuccinctPrimeCertPratt75Atlas` hold outright in standard Lean 4. -/
theorem succinct_prime_cert_pratt75_atlas : SuccinctPrimeCertPratt75Atlas where
  modpow_correct_and_fast a e m := ⟨modPowMod_eq a e m, modPowMults_le e⟩
  lucas_criterion _ hp := pratt75_lucas_primality_criterion hp
  pratt_verifier_sound c h := verifyPrattCert_sound c h
  pratt_succinct_complete _ hp := by
    obtain ⟨c, ht, hv, hn, _, hm, hb, hvm, hvb⟩ := exists_succinct_prattCert_of_prime hp
    exact ⟨c, ht, hv, hn, hm, hb, hvm, hvb⟩
  binary_word_codec := ⟨verifyPrattWord_sound, fun _ hp => verifyPrattWord_complete hp⟩
  primes_in_np_inter_conp :=
    ⟨pratt75_primes_in_np_inter_conp, pratt75_np_complete_primes_implies_np_eq_conp⟩
  pocklington_partial := ⟨pratt75_pocklington_partial_cert, prime_211_via_pocklingtonCert⟩
  concrete_and_carmichael_sharpness :=
    ⟨⟨concrete_prattCerts_verified.2.2.2.2.2.2.2.2.2.2.1,
      concrete_prattCerts_verified.2.2.2.2.2.2.2.2.2.2.2.1,
      prime_65537_via_prattCert⟩,
     ⟨carmichael_561_composite,
      carmichael_561_passes_all_fermat_tests,
      carmichael_561_fails_lucas_q7,
      carmichael_561_no_prattCert⟩⟩
  bridge_optimal_proof_systems :=
    ⟨PNP.OptimalProofSystems.inP_coSatWord_iff_inP_satWord,
     PNP.OptimalProofSystems.certified_enumerator_sound⟩
  bridge_karp_lipton :=
    ⟨PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly,
     PNP.ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2⟩
  bridge_pspace :=
    ⟨PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
     PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩
  bridge_grand_barrier :=
    ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1,
     PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1⟩
  bridge_schwartz_zippel_pit c hc _ C hdeg := prattCert_enables_zmod_pit c hc C hdeg
  bridge_nisan_zuckerman_extractor c hc _ _ hs u hu :=
    prattCert_enables_kwise_poly_hash c hc hs u hu

end PNP.Pratt75
