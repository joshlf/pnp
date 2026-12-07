/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AMDerandomizationKvM02Atlas
import PNP.FL93IPToAlternatingSimCore
import PNP.FL93InteractiveAlternationTheorem
import PNP.FL93PublicCoinInteractiveCore
import PNP.GrandBarrierSynthesis
import PNP.SATTimeSpaceTradeoff
import PNP.SelfReduciblePSPACE
import PNP.SymmetricAlternationKannan

/-!
# Fortnow–Lund (1993) Interactive Proofs and Alternating Time–Space Atlas

This atlas unifies the 4-module mechanization of Lance Fortnow and Carsten Lund,
*Interactive proof systems and alternating time—space complexity*
(*Theoretical Computer Science* 113(1):55–73, 1993, `doi:10.1016/0304-3975(93)90210-k`;
preliminary version: *STACS 1991*), together with cross-module bridges to published modules in
this repository covering `PSPACE` downward self-reducibility, symmetric alternation (`S_2^p`),
alternating time–space trade-offs, `AM` derandomization, and the complexity barrier landscape.

## 4-Module Architecture

1. **`PNP.FL93PublicCoinInteractiveCore`**:
   Concrete finite-round public-coin interactive proof protocols (`PublicCoinVerifier`,
   `PublicCoinIPFamily`, `InPublicCoinIP`, `InPublicCoinIP_Perfect`, `InPublicCoinIP_Standard`),
   exact Bellman value optimality (`accProb_le_optProverProb`, `exists_optimal_prover`,
   `optProverProb_eq_one_iff`), exact sequential and parallel soundness amplification
   (`inPublicCoinIP_perfect_seqAmplify`, `inPublicCoinIP_perfect_parAmplify`), bounded-space
   alternating machines and `(m, B)` hypergrid machines (`AltTimeSpaceMachine`, `AltGridMachine`,
   `InATISP`, `InATIME`, `InASPACE`), and classical special cases (`NP`, `coNP`, `AM`, `BPP`).
2. **`PNP.FL93IPToAlternatingSimCore`**:
   - **Direction 1 (`IP → ATISP`):** Concrete binary-branching rational-threshold alternating
     simulator `ipSimMachine` (`fl93_ip_to_alternating_exact`, `fl93_ip_to_alternating_sim`).
   - **Direction 2 (`ATISP → IP`):** Finite-field Lagrange low-degree extensions over `ZMod p`,
     univariate Schwartz–Zippel, Shamir–Fortnow–Lund degree-preserving line linearization
     (`ldeLinePoly`, degree `≤ m * (B - 1)` uniformly across all depths `T`), abstract sum-check
     tower completeness and soundness (`sumCheckPred_completeness`, `sumCheckPred_soundness`),
     the unified `(m, B)` verifier `fl93ArithVerifier` (`fl93ArithVerifier_completeness` `= 1`,
     `fl93ArithVerifier_soundness` `≤ 5 * T * m * (B - 1) / p`,
     `fl93ArithVerifier_soundness_le_third` `≤ 1 / 3`), and Bertrand-postulate prime selection
     (`exists_fl93_prime`).
3. **`PNP.FL93InteractiveAlternationTheorem`**:
   - `fl93_nc_in_ip_poly_logspace`: `NC^k ⊆ IP(poly(n), O(log n))` in `3 * c * (logLen n) ^ k`
     public-coin rounds with completeness `= 1` and soundness `≤ 1 / 3` (via `m = 1, B = W(n)`),
     plus the Boolean-hypercube variant `fl93_nc_hypercube_in_ip` (`O(T · S)` rounds).
   - `fl93_atisp_subseteq_ip` & `fl93_atisp_space_linear_bound`: simultaneous block-radix
     `ATISP(T, S) ⊆ IP(poly(T, S), O(S + log T))` (when `S ≤ T + 2`), and the `PSPACE = AP`
     specialization `fl93_pspace_in_ip`.
   - `fl93_ip_subseteq_atisp` & `fl93_ip_upper_bound`: converse alternating time–space simulation
     and deterministic Bellman upper bound (`(M * C) ^ r ≤ 2 ^ (r * (bM + bC))`).
   - Concrete witness (`fl93_concrete_qbf_ip_witness` over `ZMod 61`, `10` rounds, `= 1` vs
     `≤ 20 / 61 < 1 / 3`) and sharpness separations (`fl93_threshold_sharpness`,
     `fl93_small_prime_identity_cheating_prover`, `fl93_sumcheck_small_prime_soundness_failure`,
     `fl93_degree_blowup_without_linearization`).
4. **`PNP.InteractiveAlternationFL93Atlas`** (this module):
   Aggregates the four Fortnow–Lund pillars and five cross-module bridges to
   `PNP.SelfReduciblePSPACE`, `PNP.SymmetricAlternationKannan`, `PNP.SATTimeSpaceTradeoff`,
   `PNP.AMDerandomizationKvM02Atlas`, and `PNP.GrandBarrierSynthesis`.

## Honest Scope

- **Structured register/circuit-verifier models:** `PublicCoinVerifier` / `PublicCoinIPFamily`
  and `AltTimeSpaceMachine` / `AltGridMachine` model interactive verifiers and alternating
  time–space computations via explicit finite configuration/message/coin spaces and resource
  bounds (`timeBound`, `spaceBound`, `rounds`), rather than raw single-tape `BinaryMachine`
  compilations.
- **Wiring low-degree extensions and budget accounting:** `wiringAnd` and `wiringOr` are defined
  via global low-degree extension sums over the `(m, B)` grid, while `fl93VerifierTime` and
  `fl93VerifierSpace` account for the uniform local-evaluation protocol budgets (round count,
  univariate polynomial degrees, and field-element storage).
- **Exact degree and prime-field bounds proved:** Each sum-check step uses degree `≤ 2 * (B - 1)`,
  each Shamir–Fortnow–Lund line-linearization step uses degree `≤ m * (B - 1)` (independent of
  circuit depth `T`), and `exists_fl93_prime` selects a prime
  `p > max B (15 * T * m * (B - 1))` with `p ≤ 2 * max 2 (max B (15 * T * m * (B - 1)))`,
  yielding exact completeness `= 1` and Schwartz–Zippel soundness
  `≤ 5 * T * m * (B - 1) / p < 1 / 3`.
- **Out of scope:** Fortnow–Lund's full `DTIME(T)`-vs.-`IP(log T)` low-space Turing-machine
  clock-overhead compilation and Condon's private-coin logarithmic-space `IP = PSPACE` variants
  are outside the scope of this mechanization.
-/

namespace PNP.InteractiveAlternationFL93Atlas

open PNP.FL93PublicCoinInteractiveCore
open PNP.FL93IPToAlternatingSimCore
open PNP.FL93InteractiveAlternationTheorem

/-! ## Section 1: The Four Fortnow–Lund (1993) Pillars -/

/-- **Pillar 1 (`fl93_models_and_amplification_pillar`):**
Bellman optimality for finite-round public-coin interactive proofs, exact sequential and parallel
soundness amplification under perfect completeness, and the baseline inclusions of `NP`, `coNP`,
`AM`, and `BPP` into `PublicCoinIP` and `ATISP`. -/
theorem fl93_models_and_amplification_pillar :
    (∀ V : PublicCoinVerifier,
      ∃ P : ProverStrategy V.rounds V.msgCard V.coinCard, accProb V P = optProverProb V) ∧
    (∀ V : PublicCoinVerifier,
      optProverProb V = 1 ↔
        ∃ P : ProverStrategy V.rounds V.msgCard V.coinCard,
          ∀ coins, V.decideTranscript (strategyMsgs P coins) coins = true) ∧
    (∀ {L : BoolLang} {T S R : Nat → Nat} {s : ℚ} (k : Nat),
      InPublicCoinIP L T S R 1 s →
        InPublicCoinIP L (fun n => k * T n) S (fun n => k * R n) 1 (s ^ k)) ∧
    (∀ {L : BoolLang} {T S R : Nat → Nat} {s : ℚ} (k : Nat),
      InPublicCoinIP L T S R 1 s →
        InPublicCoinIP L (fun n => k * T n) (fun n => k * S n) R 1 (s ^ k)) ∧
    (∀ {L : BoolLang} {wLen : Nat → Nat} (T S : Nat → Nat),
      InNP L wLen → InPublicCoinIP L T S (fun _ => 1) 1 0) ∧
    (∀ {L : BoolLang} {rLen wLen : Nat → Nat} (T S : Nat → Nat),
      InAM L rLen wLen → InPublicCoinIP_Standard L T S (fun _ => 2)) ∧
    (∀ {L : BoolLang} {rLen : Nat → Nat} (T S : Nat → Nat),
      InBPP L rLen → InPublicCoinIP_Standard L T S (fun _ => 1)) ∧
    (∀ {L : BoolLang} {wLen : Nat → Nat},
      InNP L wLen → InATISP L wLen (fun n => wLen n + Nat.clog 2 (wLen n + 1))) ∧
    (∀ {L : BoolLang} {wLen : Nat → Nat},
      InCoNP L wLen → InATISP L wLen (fun n => wLen n + Nat.clog 2 (wLen n + 1))) :=
  ⟨exists_optimal_prover,
   optProverProb_eq_one_iff,
   fun k h => inPublicCoinIP_perfect_seqAmplify h k,
   fun k h => inPublicCoinIP_perfect_parAmplify h k,
   fun T S h => np_subseteq_ip T S h,
   fun T S h => am_subseteq_ip T S h,
   fun T S h => bpp_subseteq_ip T S h,
   fun h => np_subseteq_atisp h,
   fun h => conp_subseteq_atisp h⟩

/-- **Pillar 2 (`fl93_bidirectional_simulation_pillar`):**
Exact bidirectional simulation primitives: rational-threshold alternating simulation of public-coin
interactive proofs (`fl93_ip_to_alternating_exact`, `fl93_ip_to_alternating_sim`) and
low-degree arithmetization with Shamir–Fortnow–Lund line linearization over prime fields
(`fl93ArithVerifier_completeness`, `fl93ArithVerifier_soundness_le_third`, `exists_fl93_prime`). -/
theorem fl93_bidirectional_simulation_pillar :
    (∀ (V : PublicCoinVerifier) (K : Nat) (hK : K ≤ V.coinCard ^ V.rounds),
      (ipSimMachine V K hK).accepts = true ↔
        (K : ℚ) / (V.coinCard : ℚ) ^ V.rounds ≤ optProverProb V) ∧
    (∀ {L : BoolLang} {T S R : Nat → Nat} {c s : ℚ}
        (P : PublicCoinIPFamily T S R), P.Decides L c s → s < c → c ≤ 1 →
        ∀ (T_alt S_alt : Nat → Nat),
          (∀ n x, simTimeBound (P.verifier n x) ≤ T_alt n) →
          (∀ n x, simSpaceBound (P.verifier n x) ≤ S_alt n) →
          InATISP L T_alt S_alt) ∧
    (∀ {m B p : Nat} [Fact (Nat.Prime p)],
      0 < B → B ≤ p → ∀ G : AltGridMachine m B, G.accepts = true →
        optProverProb (fl93ArithVerifier G p) = 1) ∧
    (∀ {m B p : Nat} [Fact (Nat.Prime p)],
      0 < B → B ≤ p → ∀ G : AltGridMachine m B,
        15 * G.timeBound * m * (B - 1) < p → G.accepts = false →
        optProverProb (fl93ArithVerifier G p) ≤ 1 / 3) ∧
    (∀ T m B : Nat,
      ∃ p : Nat, Nat.Prime p ∧
        B ≤ p ∧
        15 * T * m * (B - 1) < p ∧
        p ≤ 2 * max 2 (max B (15 * T * m * (B - 1)))) :=
  ⟨fl93_ip_to_alternating_exact,
   fun P hDec hsc hc1 T_alt S_alt hT hS => fl93_ip_to_alternating_sim P hDec hsc hc1 T_alt S_alt hT hS,
   fun hB hBp G hacc => fl93ArithVerifier_completeness hB hBp G hacc,
   fun hB hBp G hpB hrej => fl93ArithVerifier_soundness_le_third hB hBp G hpB hrej,
   exists_fl93_prime⟩

/-- **Pillar 3 (`fl93_flagship_inclusions_pillar`):**
The flagship Fortnow–Lund (1993) inclusions: `NC ⊆ IP(poly, log)` (and its hypercube variant),
simultaneous `ATISP(T, S) ⊆ IP(poly(T, S), O(S + log T))`, `PSPACE = AP ⊆ IP(poly, poly)`,
and the converse alternating and deterministic Bellman upper bounds. -/
theorem fl93_flagship_inclusions_pillar :
    (∀ {L : BoolLang} {k c : Nat},
      InATISP L (fun n => c * (logLen n) ^ k) (fun n => c * Nat.clog 2 (n + 2)) →
        InNC L k (2 * c + 1)) ∧
    (∀ {L : BoolLang} {k c : Nat}, InNC L k c →
      ∃ (T_ip S_ip R_ip : Nat → Nat) (C_t d_t C_s : Nat),
        InPublicCoinIP_Perfect L T_ip S_ip R_ip ∧
        (∀ n, T_ip n ≤ C_t * (n + 2) ^ d_t) ∧
        (∀ n, S_ip n ≤ C_s * logLen n) ∧
        (∀ n, R_ip n ≤ 3 * c * (logLen n) ^ k)) ∧
    (∀ {L : BoolLang} {T S : Nat → Nat}, InATISP L T S →
      ∃ p : Nat → Nat,
        let b : Nat → Nat := fun n => fl93BlockBits (T n)
        let B : Nat → Nat := fun n => 2 ^ b n
        let m : Nat → Nat := fun n => fl93BlockDim (T n) (S n)
        (∀ n, Nat.Prime (p n) ∧
          p n ≤ 2 * max 2 (max (B n) (15 * T n * m n * (B n - 1)))) ∧
        InPublicCoinIP_Perfect L
          (fun n => fl93VerifierTime (T n) (m n) (B n) (p n))
          (fun n => fl93VerifierSpace (T n) (m n) (p n))
          (fun n => T n * (2 * m n + 1))) ∧
    (∀ {T S p : Nat}, S ≤ T + 2 →
      p ≤ 2 * max 2 (max (2 ^ fl93BlockBits T)
        (15 * T * fl93BlockDim T S * (2 ^ fl93BlockBits T - 1))) →
      fl93VerifierSpace T (fl93BlockDim T S) p ≤ 100 * (S + Nat.clog 2 (T + 2) + 1)) ∧
    (∀ {L : BoolLang} {C k : Nat},
      InATISP L (fun n => C * (n + 2) ^ k) (fun n => C * (n + 2) ^ k) →
      ∃ (T_ip S_ip R_ip : Nat → Nat) (C_t d_t C_s d_s C_r d_r : Nat),
        InPublicCoinIP_Perfect L T_ip S_ip R_ip ∧
        (∀ n, T_ip n ≤ C_t * (n + 2) ^ d_t) ∧
        (∀ n, S_ip n ≤ C_s * (n + 2) ^ d_s) ∧
        (∀ n, R_ip n ≤ C_r * (n + 2) ^ d_r)) ∧
    (∀ {L : BoolLang} {T S R bM bC : Nat → Nat} {c s : ℚ}
        (P : PublicCoinIPFamily T S R), P.Decides L c s → s < c → c ≤ 1 →
        (∀ n x, msgBits (P.verifier n x).msgCard ≤ bM n) →
        (∀ n x, coinBits (P.verifier n x).coinCard ≤ bC n) →
        InATISP L
          (fun n => R n * (bM n + bC n * (R n * bC n + 2)))
          (fun n =>
            (R n + 1) + R n * bM n + R n * bC n + (R n * bC n + 1) + 3 +
            (max (bM n) (R n * bC n + 1) + 1) + max (bM n) (R n * bC n + 1) +
            (bC n + 1) + bC n)) ∧
    (∀ {L : BoolLang} {T S R bM bC : Nat → Nat} {c s : ℚ}
        (P : PublicCoinIPFamily T S R), P.Decides L c s → s < c → c ≤ 1 →
        (∀ n x, msgBits (P.verifier n x).msgCard ≤ bM n) →
        (∀ n x, coinBits (P.verifier n x).coinCard ≤ bC n) →
        (∀ n x, bellmanDecide (P.verifier n x) c = true ↔ L n x) ∧
        (∀ n x,
          bellmanEvalNodes (P.verifier n x).msgCard (P.verifier n x).coinCard
            (P.verifier n x).rounds ≤ 2 ^ (R n * (bM n + bC n)))) :=
  ⟨atisp_polylog_log_subseteq_nc,
   fl93_nc_in_ip_poly_logspace,
   fl93_atisp_subseteq_ip,
   fl93_atisp_space_linear_bound,
   fl93_pspace_in_ip,
   fl93_ip_subseteq_atisp,
   fl93_ip_upper_bound⟩

/-- **Pillar 4 (`fl93_witness_and_sharpness_pillar`):**
Concrete non-vacuous `ZMod 61` witness (`10` rounds, completeness `= 1`, soundness `≤ 20 / 61`),
soundness-threshold sharpness (`c ≤ s`), Frobenius small-prime cheating prover (`p ≤ d` ⇒
probability `1`), `ZMod 2` sum-check soundness failure (`1 / 2 > 1 / 3`), and exponential
degree blowup (`2 ^ k`) without Fortnow–Lund linearization. -/
theorem fl93_witness_and_sharpness_pillar :
    (letI : Fact (Nat.Prime 61) := ⟨prime_61⟩;
      (fl93ArithVerifier (concreteAltCircuit true) 61).rounds = 10 ∧
      optProverProb (fl93ArithVerifier (concreteAltCircuit true) 61) = 1 ∧
      optProverProb (fl93ArithVerifier (concreteAltCircuit false) 61) ≤ (20 / 61 : ℚ) ∧
      ((20 / 61 : ℚ) < 1 / 3)) ∧
    (∀ {c s : ℚ}, 0 ≤ c → c ≤ 1 → c ≤ s → ∀ L : BoolLang,
      InPublicCoinIP L (fun _ => 1) (fun _ => 1) (fun _ => 1) c s) ∧
    (∀ {p d : Nat} [Fact (Nat.Prime p)], p ≤ d →
      let frobPoly : Polynomial (ZMod p) := Polynomial.X ^ p - Polynomial.X
      let zeroTestV : PublicCoinVerifier :=
        { rounds := 1
          msgCard := p ^ (d + 1)
          coinCard := p
          msgCard_pos := Nat.pow_pos (Fact.out : Nat.Prime p).pos
          coinCard_pos := (Fact.out : Nat.Prime p).pos
          timeBound := d + 1
          spaceBound := Nat.clog 2 p + 1
          decideTranscript := fun ms cs =>
            let g := decodePoly p d (ms 0)
            decide (g ≠ 0 ∧ g.eval (coinToZMod (cs 0)) = 0) }
      frobPoly ≠ 0 ∧
      frobPoly.natDegree ≤ d ∧
      (∀ α : ZMod p, frobPoly.eval α = 0) ∧
      (∃ P : ProverStrategy zeroTestV.rounds zeroTestV.msgCard zeroTestV.coinCard,
        accProb zeroTestV P = 1) ∧
      optProverProb zeroTestV = 1) ∧
    (letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩;
      let scV : PublicCoinVerifier :=
        { rounds := 1
          msgCard := 2 ^ 3
          coinCard := 2
          msgCard_pos := by decide
          coinCard_pos := by decide
          timeBound := 4
          spaceBound := 4
          decideTranscript :=
            sumCheckPred 2 2 2 2 1 0
              (fun _ c _ _ => decide (c = 0))
              (1 : ZMod 2) }
      ∃ P : ProverStrategy scV.rounds scV.msgCard scV.coinCard,
        (1 / 3 : ℚ) < accProb scV P ∧ accProb scV P = 1 / 2 ∧ (1 / 2 : ℚ) ≤ optProverProb scV) ∧
    (∀ (p : Nat) [Fact (Nat.Prime p)],
      (∀ k : Nat, (unlinearizedPoly (ZMod p) k).natDegree = 2 ^ k) ∧
      (∃ k : Nat, k = Nat.clog 2 p ∧ p ≤ (unlinearizedPoly (ZMod p) k).natDegree)) :=
  ⟨fl93_concrete_qbf_ip_witness,
   fl93_threshold_sharpness,
   fl93_small_prime_identity_cheating_prover,
   fl93_sumcheck_small_prime_soundness_failure,
   fl93_degree_blowup_without_linearization⟩

/-! ## Section 2: Cross-Module Bridges -/

/-- **Bridge 1 (`fl93_bridge_self_reducible_pspace`):**
Pairs Fortnow–Lund's interactive verification of `PSPACE = AP` (`fl93_pspace_in_ip`) with the
`SelfReduciblePSPACE` downward-self-reducibility closure oracle `bstarQBF` and the unconditional
refutation of uniform `QBF`-collapsing oracle solvers (`no_uniform_qbf_collapsing_solver`):
arithmetizing polynomial-time alternation yields interactive proofs for `PSPACE`, while
relativized `TQBF^A` resists uniform black-box collapse across collapsing oracles. -/
theorem fl93_bridge_self_reducible_pspace :
    (∀ {L : BoolLang} {C k : Nat},
      InATISP L (fun n => C * (n + 2) ^ k) (fun n => C * (n + 2) ^ k) →
      ∃ (T_ip S_ip R_ip : Nat → Nat) (C_t d_t C_s d_s C_r d_r : Nat),
        InPublicCoinIP_Perfect L T_ip S_ip R_ip ∧
        (∀ n, T_ip n ≤ C_t * (n + 2) ^ d_t) ∧
        (∀ n, S_ip n ≤ C_s * (n + 2) ^ d_s) ∧
        (∀ n, R_ip n ≤ C_r * (n + 2) ^ d_r)) ∧
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle
      PNP.SelfReduciblePSPACE.bstarQBF ∧
    (¬ ∃ e : Nat, ∀ A : PNP.OracleCircuit.Word → Bool,
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : PNP.OracleCircuit.Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) =
          some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) :=
  ⟨fl93_pspace_in_ip,
   PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩

/-- **Bridge 2 (`fl93_bridge_symmetric_alternation_kannan`):**
Contrasts general unbounded-round alternating time–space (`ATISP(T, S) ⊆ IP` via
`fl93_atisp_subseteq_ip`) with two-round symmetric alternation `S_2^p`
(`PNP.SymmetricAlternationKannan`): `S_2^p ⊆ Σ₂^p ∩ Π₂^p` already contains languages outside
every fixed polynomial circuit size `SIZE(c * (n + 1) ^ k)` (`s2p_kannan_circuit_lower_bound`). -/
theorem fl93_bridge_symmetric_alternation_kannan :
    (∀ {L : BoolLang} {T S : Nat → Nat}, InATISP L T S →
      ∃ p : Nat → Nat,
        let b : Nat → Nat := fun n => fl93BlockBits (T n)
        let B : Nat → Nat := fun n => 2 ^ b n
        let m : Nat → Nat := fun n => fl93BlockDim (T n) (S n)
        (∀ n, Nat.Prime (p n) ∧
          p n ≤ 2 * max 2 (max (B n) (15 * T n * m n * (B n - 1)))) ∧
        InPublicCoinIP_Perfect L
          (fun n => fl93VerifierTime (T n) (m n) (B n) (p n))
          (fun n => fl93VerifierSpace (T n) (m n) (p n))
          (fun n => T n * (2 * m n + 1))) ∧
    (∀ {L : PNP.SymmetricAlternationKannan.Word → Bool},
      PNP.SymmetricAlternationKannan.InPolyS2P L →
        PNP.KannanTheorem.InPolySigma2 L ∧ PNP.SymmetricAlternationKannan.InPolyPi2 L) ∧
    (∀ c k : Nat,
      ∃ L : PNP.SymmetricAlternationKannan.Word → Bool,
        PNP.SymmetricAlternationKannan.InPolyS2P L ∧
        ∀ N₀ : Nat, ∃ n : Nat, N₀ ≤ n ∧
          ¬PNP.ConstructiveKarpLipton.HasCircuitOfBitSize L n (c * (n + 1) ^ k)) :=
  ⟨fl93_atisp_subseteq_ip,
   fun h => PNP.SymmetricAlternationKannan.inPolyS2P_subset_sigma2_inter_pi2 h,
   PNP.SymmetricAlternationKannan.s2p_kannan_circuit_lower_bound⟩

/-- **Bridge 3 (`fl93_bridge_sat_time_space_tradeoff`):**
Connects Fortnow–Lund's simultaneous alternating time–space embedding (`fl93_atisp_subseteq_ip`
and `fl93_atisp_space_linear_bound`) with `PNP.SATTimeSpaceTradeoff`'s alternating
indirect-diagonalization time–space lower bounds (`one_round_indirect_diag_contradiction`) and
finite-round ceiling barrier (`indirect_diag_ceiling_barrier`). -/
theorem fl93_bridge_sat_time_space_tradeoff :
    (∀ {T S p : Nat}, S ≤ T + 2 →
      p ≤ 2 * max 2 (max (2 ^ fl93BlockBits T)
        (15 * T * fl93BlockDim T S * (2 ^ fl93BlockBits T - 1))) →
      fl93VerifierSpace T (fl93BlockDim T S) p ≤ 100 * (S + Nat.clog 2 (T + 2) + 1)) ∧
    (∀ {Lang : Type} (sys : PNP.SATTimeSpaceTradeoff.TimeSpaceSystem Lang) {c ε : ℚ},
      0 ≤ c → 0 ≤ ε → PNP.SATTimeSpaceTradeoff.SATInDTIMESpace sys c ε →
      sys.D ^ 2 * c * (c + ε) < 2 → False) ∧
    (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
      (∀ r : Nat, a₀ ≤ PNP.SATTimeSpaceTradeoff.iterOneRoundExp D c ε a₀ r) ∧
      (∀ r : Nat, a₀ ≤ PNP.SATTimeSpaceTradeoff.iterTwoRoundExp D c ε a₀ r) ∧
      ¬ (D ^ 2 * c * (c + ε) < 2) ∧
      ¬ (D ^ 3 * c ^ 2 * (c + ε) < 2) ∧
      ¬ (c ^ 2 < c + 1)) :=
  ⟨fl93_atisp_space_linear_bound,
   PNP.SATTimeSpaceTradeoff.one_round_indirect_diag_contradiction,
   PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier⟩

/-- **Bridge 4 (`fl93_bridge_am_derandomization_kvm02`):**
Connects constant-round public-coin interactive proofs (`am_subseteq_ip` in `FL93PublicCoinInteractiveCore`
and `fl93_ip_upper_bound` in `FL93InteractiveAlternationTheorem`) with
`PNP.AMDerandomizationKvM02Atlas`: unconditional identity-seed enumeration for `AM`
(`trivial_generator_seed_np`) and the non-uniform simulation `AM/poly ⊆ NP/poly`
(`kvm_published_companions`). -/
theorem fl93_bridge_am_derandomization_kvm02 :
    (∀ {L : BoolLang} {rLen wLen : Nat → Nat} (T S : Nat → Nat),
      InAM L rLen wLen → InPublicCoinIP_Standard L T S (fun _ => 2)) ∧
    (∀ (n M k : Nat) (P : PNP.KvMAMDerandomizationAndGNICollapse.AMProtocol n M k)
        (L : (Fin n → Bool) → Prop),
      P.Decides L → ∀ x, L x ↔ PNP.KvMAMDerandomizationAndGNICollapse.SeedNP P id x) ∧
    (∀ L : PNP.OracleCircuit.Word → Bool,
      PNP.BogdanovTrevisanAMDerandCore.InCoreAMPoly L →
        PNP.BogdanovTrevisanAMDerandCore.InNPPoly L) :=
  ⟨fun T S h => am_subseteq_ip T S h,
   fun _ _ _ P _ hP x => PNP.AMDerandomizationKvM02Atlas.trivial_generator_seed_np P hP x,
   PNP.AMDerandomizationKvM02Atlas.kvm_published_companions.2⟩

/-- **Bridge 5 (`fl93_bridge_grand_barrier_synthesis`):**
Situates Fortnow–Lund's low-space interactive verification of `NC` (`fl93_nc_in_ip_poly_logspace`)
and exponential degree-blowup necessity (`fl93_degree_blowup_without_linearization`) alongside the
`GrandBarrierSynthesis` choice-free constructive circuit lower bounds
(`unconditional_constructive_separations_choice_free`). -/
theorem fl93_bridge_grand_barrier_synthesis :
    (∀ {L : BoolLang} {k c : Nat}, InNC L k c →
      ∃ (T_ip S_ip R_ip : Nat → Nat) (C_t d_t C_s : Nat),
        InPublicCoinIP_Perfect L T_ip S_ip R_ip ∧
        (∀ n, T_ip n ≤ C_t * (n + 2) ^ d_t) ∧
        (∀ n, S_ip n ≤ C_s * logLen n) ∧
        (∀ n, R_ip n ≤ 3 * c * (logLen n) ^ k)) ∧
    (∀ (p : Nat) [Fact (Nat.Prime p)],
      (∀ k : Nat, (unlinearizedPoly (ZMod p) k).natDegree = 2 ^ k) ∧
      (∃ k : Nat, k = Nat.clog 2 p ∧ p ≤ (unlinearizedPoly (ZMod p) k).natDegree)) ∧
    (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (∀ c k : Nat,
        PNP.KannanTheorem.InPolySigma3 (PNP.KannanTheorem.kannanHardLang c k) ∧
        ∀ n ≥ 2 ^ (c + k + 5),
          ¬PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
            (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k))) :=
  ⟨fl93_nc_in_ip_poly_logspace,
   fl93_degree_blowup_without_linearization,
   ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.2.1⟩⟩

/-! ## Section 3: Master Atlas -/

/-- **Fortnow–Lund (1993) Master Atlas (`fl93_interactive_alternation_atlas`):**
Single-entry summary uniting `NC ⊆ IP(poly, log)`, simultaneous
`ATISP(T, S) ⊆ IP(poly(T, S), O(S + log T))`, `PSPACE ⊆ IP`, the converse `IP → ATISP`
simulation, the concrete `ZMod 61` witness, the small-prime & degree-blowup sharpness bounds,
and all five cross-module bridges. -/
theorem fl93_interactive_alternation_atlas :
    (∀ {L : BoolLang} {k c : Nat}, InNC L k c →
      ∃ (T_ip S_ip R_ip : Nat → Nat) (C_t d_t C_s : Nat),
        InPublicCoinIP_Perfect L T_ip S_ip R_ip ∧
        (∀ n, T_ip n ≤ C_t * (n + 2) ^ d_t) ∧
        (∀ n, S_ip n ≤ C_s * logLen n) ∧
        (∀ n, R_ip n ≤ 3 * c * (logLen n) ^ k)) ∧
    (∀ {T S p : Nat}, S ≤ T + 2 →
      p ≤ 2 * max 2 (max (2 ^ fl93BlockBits T)
        (15 * T * fl93BlockDim T S * (2 ^ fl93BlockBits T - 1))) →
      fl93VerifierSpace T (fl93BlockDim T S) p ≤ 100 * (S + Nat.clog 2 (T + 2) + 1)) ∧
    (∀ {L : BoolLang} {T S R bM bC : Nat → Nat} {c s : ℚ}
        (P : PublicCoinIPFamily T S R), P.Decides L c s → s < c → c ≤ 1 →
        (∀ n x, msgBits (P.verifier n x).msgCard ≤ bM n) →
        (∀ n x, coinBits (P.verifier n x).coinCard ≤ bC n) →
        InATISP L
          (fun n => R n * (bM n + bC n * (R n * bC n + 2)))
          (fun n =>
            (R n + 1) + R n * bM n + R n * bC n + (R n * bC n + 1) + 3 +
            (max (bM n) (R n * bC n + 1) + 1) + max (bM n) (R n * bC n + 1) +
            (bC n + 1) + bC n)) ∧
    (letI : Fact (Nat.Prime 61) := ⟨prime_61⟩;
      (fl93ArithVerifier (concreteAltCircuit true) 61).rounds = 10 ∧
      optProverProb (fl93ArithVerifier (concreteAltCircuit true) 61) = 1 ∧
      optProverProb (fl93ArithVerifier (concreteAltCircuit false) 61) ≤ (20 / 61 : ℚ) ∧
      ((20 / 61 : ℚ) < 1 / 3)) ∧
    (∀ (p : Nat) [Fact (Nat.Prime p)],
      (∀ k : Nat, (unlinearizedPoly (ZMod p) k).natDegree = 2 ^ k) ∧
      (∃ k : Nat, k = Nat.clog 2 p ∧ p ≤ (unlinearizedPoly (ZMod p) k).natDegree)) ∧
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle
      PNP.SelfReduciblePSPACE.bstarQBF ∧
    (∀ c k : Nat,
      ∃ L : PNP.SymmetricAlternationKannan.Word → Bool,
        PNP.SymmetricAlternationKannan.InPolyS2P L ∧
        ∀ N₀ : Nat, ∃ n : Nat, N₀ ≤ n ∧
          ¬PNP.ConstructiveKarpLipton.HasCircuitOfBitSize L n (c * (n + 1) ^ k)) ∧
    (∀ L : PNP.OracleCircuit.Word → Bool,
      PNP.BogdanovTrevisanAMDerandCore.InCoreAMPoly L →
        PNP.BogdanovTrevisanAMDerandCore.InNPPoly L) :=
  ⟨fl93_nc_in_ip_poly_logspace,
   fl93_atisp_space_linear_bound,
   fl93_ip_subseteq_atisp,
   fl93_concrete_qbf_ip_witness,
   fl93_degree_blowup_without_linearization,
   fl93_bridge_self_reducible_pspace.2.1,
   fl93_bridge_symmetric_alternation_kannan.2.2,
   fl93_bridge_am_derandomization_kvm02.2.2⟩

end PNP.InteractiveAlternationFL93Atlas
