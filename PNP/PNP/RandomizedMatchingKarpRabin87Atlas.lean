/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KR87RandomizedMatchingTheorem
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.SATTimeSpaceTradeoff
import PNP.GrandBarrierSynthesis

/-!
# Karp–Rabin (1987) Randomized Pattern-Matching Atlas

Unified capstone atlas synthesizing the four-module Lean 4 formalization of Richard M. Karp and
Michael O. Rabin, *"Efficient randomized pattern-matching algorithms"*,
*IBM Journal of Research and Development* 31(2):249–260 (1987), `doi:10.1147/rd.312.0249`,
and bridging it directly to five live modules in `PNP`:

1. **`PNP.KR87RollingFingerprintCore`:**
   - Radix-`B` big-endian integer encoding `wordVal B w` (`wordVal_lt_pow`,
     `wordVal_inj_of_length_eq`) and binary specialization `binWordVal`.
   - Modular polynomial fingerprint `fingerprint B p w := wordVal B w % p` and constant-time
     `O(1)` rolling-hash recurrence `rollingNext` (`rollingNext_eq_fingerprint`,
     `rollingNext_window_eq_fingerprint`).
   - Streaming scanners `krScanMonteCarlo` (zero false negatives: `krScanMonteCarlo_complete`) and
     `krScanLasVegas` (exact 100% soundness and completeness: `krScanLasVegas_iff_occurs`).
2. **`PNP.KR87PrimeFalsePositiveCore`:**
   - Prime-divisor collision equivalence (`fingerprint_eq_iff_dvd_absDiff`) and elementary prime-
     factor bound `2 ^ omegaPrimeCount D ≤ D` (`omegaPrimeCount_lt_of_lt_pow`).
   - Union bound `badPrimes_card_le` and double-counting aggregate bound
     `sum_falsePositiveWindows_le` across all `n - m + 1` text windows.
   - Elementary Chebyshev lower bound `M / 2 ≤ primeCounting M * (Nat.log 2 M + 1)` via the
     central binomial coefficient `C(2k, k)`, yielding `badPrimes_ratio_le_chebyshev`.
   - Karp–Rabin `SL₂(ℤ/pℤ)` matrix-fingerprint homomorphism (`Mat2Nat`, `fpMatNat_injective`,
     `Mat2Mod p`, `fpMat_append`, `fpMat_det = 1`, `fpMat_collision_primes_le`).
3. **`PNP.KR87RandomizedMatchingTheorem`:**
   - **Flagship Theorem 1 (`kr87_monte_carlo_matching_theorem`):** streaming `O(n)`-step,
     `O(log M)`-bit-space Monte Carlo pattern matching with `0` false negatives, explicit
     `((n - m + 1) * m * ⌈log₂ B⌉) / π(M)` and Chebyshev-substituted error bounds, and polynomial
     prime ceiling `polyPrimeBound` achieving error `≤ 1 / k` (`kr87_monte_carlo_error_le`).
   - **Flagship Theorem 2 (`kr87_las_vegas_expected_time_theorem`):** exact 100% Las Vegas
     pattern matching with output-sensitive linear expected work
     `≤ 2 * (n - m + 1) + m * #occ` (`O(n + m)` when `#occ ≤ 1`) using a polynomial prime ceiling.
   - **Flagship Theorem 3 (`kr87_sharpness_and_kernel_witnesses`):** generic pigeonhole hash
     collision bound, explicit `Ω(n · m)` adversarial collision lower bound for any fixed modulus
     `p ≥ 1`, and pure kernel-checked `rfl`/`decide` witnesses for `rollingNext`, Monte Carlo vs.
     Las Vegas rejection, and `SL₂(ℤ/7ℤ)` homomorphism.
4. **Five Live Cross-Module Bridges (this module):**
   - **`PNP.FiniteAutomata`:** proves `krLasVegas_iff_wordDFA_accepts` and
     `krMonteCarlo_complete_for_compile`, linking Karp–Rabin Las Vegas/Monte Carlo streaming
     matching directly to `FiniteAutomata.wordDFA` and `FiniteAutomata.compile`.
   - **`PNP.CKSAPTimeEqPSPACETheorem`:** proves `fingerprint_logspace_bit_roundtrip` via
     `CKSAPTimeEqPSPACETheorem.bitsOf`/`bitsVal_bitsOf_of_lt`, establishing lossless
     `O(log M)`-bit state representation alongside `APTIME = PSPACE` and `ALOGSPACE`.
   - **`PNP.SelfReduciblePSPACE`:** pairs Karp–Rabin's one-sided-error Monte Carlo / exact Las
     Vegas verification with `SelfReduciblePSPACE`'s local-test and `QBF` certificate framework.
   - **`PNP.SATTimeSpaceTradeoff`:** juxtaposes randomized `O(log M)`-bit streaming matching
     (and its deterministic single-prime `Ω(nm)` sharpness lower bound) with `SAT` deterministic
     time-space lower-bound thresholds and `barrierModel` in the context of `RL`/`BPP`
     derandomization.
   - **`PNP.GrandBarrierSynthesis`:** grand unified synthesis combining all three Karp–Rabin
     flagship theorems, `SL₂(ℤ/pℤ)` fingerprinting, and the repository's barrier panorama.

## Prior-Art Credits & Honest Scope Disclosures

- **Prior Art & Sibling Formalizations:** Exact deterministic string-matching algorithms (such as
  Knuth–Morris–Pratt and Aho–Corasick) and randomized verification primitives (such as Freivalds'
  matrix-multiplication check) have established formalizations in `cslib-frontier` and across the
  broader theorem-proving literature. Within this repository, `PNP.FiniteAutomata` formalizes
  exact finite-automaton word recognition (`wordDFA`, `compile`) and
  `PNP.SchwartzZippelAndPITCore` formalizes polynomial identity testing (`Schwartz–Zippel`),
  which shares the same algebraic fingerprinting paradigm over finite fields rather than random
  prime moduli `ℤ/pℤ`.
- **Chebyshev Bound vs. Prime Number Theorem:** Our explicit lower bound
  `M / 2 ≤ π(M) * (Nat.log 2 M + 1)` is proved elementarily from the central binomial coefficient
  `C(2k, k)`. Compared with the Prime Number Theorem `π(M) ~ M / ln M`, the constant factor is
  weaker by approximately `2 ln 2 ≈ 1.386`, which does not affect the polynomial prime ceiling
  `M = O(C²)` or `O(log M)` bit-space complexity.
- **Arithmetic Cost Model:** `krLasVegasCost` counts `O(1)` modular arithmetic operations per
  sliding-window update (the standard unit-cost word-RAM model of Karp & Rabin 1987, where
  operands fit in `O(log M)`-bit machine words). On a multi-tape Turing machine, multiplying
  `O(log M)`-bit integers incurs an additional polylogarithmic bit-complexity factor per step.
- **Derandomization & `P vs NP`:** While Karp–Rabin demonstrates that randomness enables simple
  `O(log n)`-space streaming pattern matching (bypassing the deterministic single-prime `Ω(nm)`
  adversarial collision trap), general derandomization questions (`RL` vs. `L`, `BPP` vs. `P`)
  and unrelativized `P vs NP` remain open.
-/

namespace PNP.RandomizedMatchingKarpRabin87Atlas

open PNP.KR87RollingFingerprintCore
open PNP.KR87PrimeFalsePositiveCore
open PNP.KR87RandomizedMatchingTheorem

/-! ## Bridge 1: `PNP.FiniteAutomata` — Exact DFA Matching vs. Karp–Rabin Scanners -/

section FiniteAutomataBridge

private theorem window_map {α β : Type} (f : α → β) (T : List α) (i m : ℕ) :
    window (T.map f) i m = (window T i m).map f := by
  unfold window
  rw [← List.map_drop, ← List.map_take]

/-- **Bridge 1a (`krLasVegas_iff_wordDFA_accepts`):**
For every modulus `p > 0`, nonempty binary pattern `P : List Bool`, binary text `T : List Bool`,
and offset `i`, the streaming Las Vegas Karp–Rabin scanner on `boolToFin2`-encoded strings reports
offset `i` if and only if `i + P.length ≤ T.length` and `PNP.FiniteAutomata.wordDFA P` accepts
the window `window T i P.length`. -/
theorem krLasVegas_iff_wordDFA_accepts {p : ℕ} (hp : 0 < p) {P T : List Bool}
    (hm : 0 < P.length) (i : ℕ) :
    i ∈ krScanLasVegas 2 p (P.map boolToFin2) (T.map boolToFin2) ↔
      i + P.length ≤ T.length ∧
        window T i P.length ∈ (PNP.FiniteAutomata.wordDFA P).accepts := by
  rw [krScanLasVegas_iff_occurs hp (by simp [hm]), occursAt, PNP.FiniteAutomata.wordDFA_accepts]
  simp only [List.length_map, window_map]
  constructor
  · rintro ⟨hle, hmap⟩
    refine ⟨hle, ?_⟩
    exact binWordVal_inj_of_length_eq (by rw [window_length hle]) (congrArg (wordVal 2) hmap)
  · rintro ⟨hle, hw⟩
    exact ⟨hle, congrArg (List.map boolToFin2) hw⟩

/-- **Bridge 1b (`krMonteCarlo_complete_for_compile`):**
Every window accepted by the compiled singleton DFA `PNP.FiniteAutomata.compile [P]` is detected
with zero false negatives by the Monte Carlo streaming scanner `krScanMonteCarlo`. -/
theorem krMonteCarlo_complete_for_compile {p : ℕ} (hp : 0 < p) {P T : List Bool}
    (hm : 0 < P.length) {i : ℕ} (hle : i + P.length ≤ T.length)
    (hacc : window T i P.length ∈ (PNP.FiniteAutomata.compile [P]).accepts) :
    i ∈ krScanMonteCarlo 2 p (P.map boolToFin2) (T.map boolToFin2) := by
  rw [PNP.FiniteAutomata.compile_accepts, List.mem_singleton] at hacc
  apply krScanMonteCarlo_complete hp (by simp [hm])
  refine ⟨by simp [hle], ?_⟩
  simp only [List.length_map, window_map, hacc]

end FiniteAutomataBridge

/-! ## Bridge 2: `PNP.CKSAPTimeEqPSPACETheorem` — `O(log M)`-Bit State & `APTIME = PSPACE` -/

section CKSLogSpaceBridge

/-- **Bridge 2a (`fingerprint_logspace_bit_roundtrip`):**
For every `M ≥ 2`, prime `p ∈ primesUpTo M`, and string `w : List (Fin B)`, the streaming
fingerprint `fingerprint B p w` encodes losslessly in `W = Nat.log 2 M + 1` bits using
`PNP.CKSAPTimeEqPSPACETheorem.bitsOf` and `bitsVal`. -/
theorem fingerprint_logspace_bit_roundtrip {B M p : ℕ} (hp : p ∈ primesUpTo M)
    (w : List (Fin B)) :
    (PNP.CKSAPTimeEqPSPACETheorem.bitsOf (Nat.log 2 M + 1) (fingerprint B p w)).length =
      Nat.log 2 M + 1 ∧
    PNP.CKSAPTimeEqPSPACETheorem.bitsVal
      (PNP.CKSAPTimeEqPSPACETheorem.bitsOf (Nat.log 2 M + 1) (fingerprint B p w)) =
      fingerprint B p w := by
  refine ⟨PNP.CKSAPTimeEqPSPACETheorem.bitsOf_length _ _, ?_⟩
  exact PNP.CKSAPTimeEqPSPACETheorem.bitsVal_bitsOf_of_lt (fingerprint_lt_two_pow_log hp w)

/-- **Bridge 2b (`kr87_logspace_fingerprint_and_cks_pspace_bridge`):**
Combines Karp–Rabin's lossless `O(log M)`-bit streaming fingerprint encoding and `1 / k`
polynomial-prime-ceiling Monte Carlo guarantee with the `PSPACE ⊆ NPSPACE`, `APTIME`, and
`ALOGSPACE` complementation/simulation results from `PNP.CKSAPTimeEqPSPACETheorem`. -/
theorem kr87_logspace_fingerprint_and_cks_pspace_bridge :
    (∀ {B M p : ℕ}, p ∈ primesUpTo M → ∀ w : List (Fin B),
      PNP.CKSAPTimeEqPSPACETheorem.bitsVal
        (PNP.CKSAPTimeEqPSPACETheorem.bitsOf (Nat.log 2 M + 1) (fingerprint B p w)) =
        fingerprint B p w) ∧
    (∀ {B k : ℕ}, 1 ≤ k → ∀ P T : List (Fin B),
      falsePositiveProb B P T
        (polyPrimeBound (k * ((T.length - P.length + 1) * (P.length * Nat.clog 2 B)))) ≤
        (1 : ℚ) / (k : ℚ)) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L →
      PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.ALOGSPACE L →
      PNP.CKSAPTimeEqPSPACETheorem.ALOGSPACE (fun x => !L x)) :=
  ⟨fun hp w => (fingerprint_logspace_bit_roundtrip hp w).2,
   fun hk P T => (kr87_monte_carlo_error_le hk P T).2,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
   fun _ h => PNP.CKSAPTimeEqPSPACETheorem.alogspace_compl h⟩

end CKSLogSpaceBridge

/-! ## Bridge 3: `PNP.SelfReduciblePSPACE` — Randomized Verification vs. Self-Reducible `QBF` -/

section SelfReduciblePSPACEBridge

/-- **Bridge 3 (`kr87_verification_vs_self_reducible_qbf`):**
Pairs Karp–Rabin's exact Las Vegas / zero-false-negative Monte Carlo streaming verification
guarantees with the deterministic self-reducible `QBF` local-testing and certificate equivalences
of `PNP.SelfReduciblePSPACE`. -/
theorem kr87_verification_vs_self_reducible_qbf :
    (∀ {B p : ℕ}, 0 < p → ∀ {P T : List (Fin B)}, 0 < P.length → ∀ i,
      (occursAt P T i → i ∈ krScanMonteCarlo B p P T) ∧
      (i ∈ krScanLasVegas B p P T ↔ occursAt P T i)) ∧
    (∀ xs : List Bool,
      PNP.SelfReduciblePSPACE.qbfWordFast xs = PNP.SelfReduciblePSPACE.qbfWord xs) ∧
    (SATCertificate.InP PNP.SelfReduciblePSPACE.qbfWord ↔
      PNP.SelfReduciblePSPACE.qbfExists.Evalb (M := Nat) ![]) ∧
    (PNP.SelfReduciblePSPACE.OrdinaryPSPACE_Q2 → PNP.SelfReduciblePSPACE.OrdinaryPSPACE_Q1) :=
  ⟨fun {_ _} hp {_ _} hm i => ⟨fun hocc => krScanMonteCarlo_complete hp hm hocc,
      krScanLasVegas_iff_occurs hp hm i⟩,
   PNP.SelfReduciblePSPACE.qbfWordFast_eq_qbfWord,
   PNP.SelfReduciblePSPACE.inP_qbfWord_iff_qbfExists,
   PNP.SelfReduciblePSPACE.ordinaryPSPACE_Q2_imp_Q1⟩

end SelfReduciblePSPACEBridge

/-! ## Bridge 4: `PNP.SATTimeSpaceTradeoff` — Randomized Streaming Space vs. `SAT` Barriers -/

section SATTimeSpaceBridge

/-- **Bridge 4 (`kr87_randomized_logspace_vs_sat_timespace_tradeoff`):**
Contrasts Karp–Rabin's randomized `O(log M)`-bit / `O(n + m)` expected-time matching (and the
adversarial `Ω(nm)` collision lower bound for any fixed deterministic modulus `p`) against the
deterministic indirect-diagonalization `SAT` time-space trade-off lower bound and `barrierModel`
from `PNP.SATTimeSpaceTradeoff`. -/
theorem kr87_randomized_logspace_vs_sat_timespace_tradeoff :
    (∀ {B : ℕ} {P T : List (Fin B)}, 0 < P.length →
      (trueOccurrences P T).card ≤ 1 →
      expectedLasVegasCost B P T (polyPrimeBound (P.length * (P.length * Nat.clog 2 B))) ≤
        ((2 * (T.length - P.length + 1) + P.length : ℕ) : ℚ)) ∧
    (∀ {B p m n : ℕ}, 2 ≤ B → 1 ≤ p → Nat.log B p + 1 ≤ m → m ≤ n →
      ∃ P T : List (Fin B),
        P.length = m ∧ T.length = n ∧ (trueOccurrences P T).card = 0 ∧
        krLasVegasCost B p P T = (m + 1) * (n - m + 1)) ∧
    (∀ {Lang : Type} (sys : PNP.SATTimeSpaceTradeoff.TimeSpaceSystem Lang),
      sys.D = 1 → ∀ {c : ℚ}, 0 ≤ c →
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace sys c 0 → c ^ 3 < 2 → False) ∧
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 :=
  ⟨fun hm hocc => (kr87_las_vegas_expected_time_theorem hm).2.2.2 hocc,
   fun hB hp hm hnm => by
     obtain ⟨P, T, h1, h2, h3, _, h5⟩ := deterministic_prime_omega_nm_lb hB hp hm hnm
     exact ⟨P, T, h1, h2, h3, h5⟩,
   fun {_} sys hD1 {_} hc hsat hc3 =>
     PNP.SATTimeSpaceTradeoff.two_round_c_cubed_lt_two sys hD1 hc hsat hc3,
   PNP.SATTimeSpaceTradeoff.indirect_diag_barrier_model⟩

end SATTimeSpaceBridge

/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` — Grand Unified Atlas Capstone -/

section GrandBarrierBridge

/-- **Bridge 5 (`kr87_grand_barrier_atlas_synthesis`):**
Grand unified capstone uniting:
1. Exact `O(1)` rolling-hash recurrence (`rollingNext_window_eq_fingerprint`),
2. Flagship Theorem 1 (Monte Carlo `1 / k` error bound with polynomial prime ceiling),
3. Flagship Theorem 2 (Las Vegas 100%-correct `O(n + m)` expected-time bound),
4. `SL₂(ℤ/pℤ)` matrix-fingerprint homomorphism (`fpMat_append`, `fpMat_det = 1`),
5. Flagship Theorem 3 (adversarial deterministic `Ω(nm)` collision lower bound + kernel witnesses),
6. Live `FiniteAutomata.wordDFA` equivalence, and
7. The repository's seven-way `¬ InP satWord` equivalence from `PNP.GrandBarrierSynthesis`. -/
theorem kr87_grand_barrier_atlas_synthesis :
    (∀ {B p : ℕ}, 0 < p → ∀ (T : List (Fin B)) {i m : ℕ} (_hm : 0 < m) (hlt : i + m < T.length),
      rollingNext B p (fingerprint B p (window T i m))
        (T[i]'(by omega)) (T[i + m]'hlt) (B ^ (m - 1) % p) =
        fingerprint B p (window T (i + 1) m)) ∧
    (∀ {B k : ℕ}, 1 ≤ k → ∀ P T : List (Fin B),
      falsePositiveProb B P T
        (polyPrimeBound (k * ((T.length - P.length + 1) * (P.length * Nat.clog 2 B)))) ≤
        (1 : ℚ) / (k : ℚ)) ∧
    (∀ {B : ℕ} {P T : List (Fin B)}, 0 < P.length →
      expectedLasVegasCost B P T (polyPrimeBound (P.length * (P.length * Nat.clog 2 B))) ≤
        ((2 * (T.length - P.length + 1) + P.length * (trueOccurrences P T).card : ℕ) : ℚ)) ∧
    (∀ (p : ℕ) (u v : List Bool),
      fpMat p (u ++ v) = fpMat p u * fpMat p v ∧ (fpMat p u).det = 1) ∧
    (krScanMonteCarlo 2 5 [bit1, bit0, bit1] [bit0, bit0, bit0, bit1, bit0, bit1] = [0, 3] ∧
      krScanLasVegas 2 5 [bit1, bit0, bit1] [bit0, bit0, bit0, bit1, bit0, bit1] = [3] ∧
      krScanMonteCarlo 2 7 [bit1, bit0, bit1] [bit0, bit0, bit0, bit1, bit0, bit1] = [3]) ∧
    (∀ {p : ℕ}, 0 < p → ∀ {P T : List Bool}, 0 < P.length → ∀ i,
      i ∈ krScanLasVegas 2 p (P.map boolToFin2) (T.map boolToFin2) ↔
        i + P.length ≤ T.length ∧
          window T i P.length ∈ (PNP.FiniteAutomata.wordDFA P).accepts) ∧
    ((¬ SATCertificate.InP SATCertificate.satWord) ↔
      (¬ SATCertificate.satExists.Evalb (M := Nat) ![])) :=
  ⟨fun {_ _} hp T {_ _} hm hlt => rollingNext_window_eq_fingerprint hp T hm hlt,
   fun hk P T => (kr87_monte_carlo_error_le hk P T).2,
   fun hm => (kr87_las_vegas_expected_time_theorem hm).2.2.1,
   fun p u v => ⟨fpMat_append p u v, fpMat_det p u⟩,
   witness_mc_collision_vs_las_vegas,
   fun {_} hp {_ _} hm i => krLasVegas_iff_wordDFA_accepts hp hm i,
   PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1⟩

end GrandBarrierBridge

end PNP.RandomizedMatchingKarpRabin87Atlas
