/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.QuantumPinskerSDPEntropyCore
import PNP.LRSSDPExtendedFormulationLB
import PNP.RW17SlacknessAndLaurentZetaCore
import PNP.ExpanderSoSLowerBounds
import PNP.ODonnellSoSBitComplexity
import PNP.KnapsackCPVsSoSIncomparability
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Convex `SDP-EF`, `Lasserre`, Quantum-Information `SoS`, & Barrier Compatibility Atlas

This capstone atlas connects all three core modules of the SDP extended-formulation and
quantum-information Sum-of-Squares development (`PNP.QuantumPinskerSDPEntropyCore`,
`PNP.LRSSDPExtendedFormulationLB`, `PNP.RW17SlacknessAndLaurentZetaCore`) with five live
proof-complexity and complexity-barrier bridges (`PNP.ExpanderSoSLowerBounds`,
`PNP.ODonnellSoSBitComplexity`, `PNP.KnapsackCPVsSoSIncomparability`, `PNP.NaturalProofsBarrier`,
and `PNP.GrandBarrierSynthesis`):

1. **Structural Sharpness Separation 1 - Convex `SDP-EF` / `SoS` / `SA` vs. `GF(2)` Linear Algebra
   (`Res(xor)`) & Cutting Planes (`sharpness_convex_sdpef_sos_vs_gf2_and_cp`):**
   - Defines an executable `O(m * n)` `GF(2)` dual-certificate verifier `verifyF2DualCert` and
     proves soundness and completeness (`verifyF2DualCert_sound`,
     `f2_inconsistent_has_verified_dual_cert`): every inconsistent `F_2` linear system has a
     short polynomial-time-checkable Gaussian-elimination parity refutation.
   - Contrasts this directly against `ExpanderSoSLowerBounds` (`expander_sos_exp_monomial_size_lb`,
     `expander_sa_exp_size_lb`) and `LRSSDPExtendedFormulationLB`
     (`expander_blocks_lowDeg_polyPSDFactorization`, `lrs15_expander_sdp_ef_lb`,
     `kothari_lin_near_linear_sdp_ef_lb`): the exact same explicit expander `F_2` system requires
     `2^(n / 20000000)` `SoS` monomial size and `SA` size, blocks every degree-`<= (n/604 - 18)/2`
     polynomial PSD lift, and under LRS15 / Kothari-Lin (`ECCC TR26-355`, `arXiv:2612.02300`)
     forces `exp(Omega(sqrt(n)))` / `exp(Omega~(n))` SDP extended-formulation size.
   - Integrates `KnapsackCPVsSoSIncomparability` (`CP` vs `SoS` mutual polynomial incomparability
     and `CP/CG` vs `LS_+` round incomparability).

2. **Structural Sharpness Separation 2 - `RW17` Strict Interior Slackness vs. Unguarded Boundary
   O'Donnell `2^{-2^n}` Blowup (`sharpness_rw17_interior_slackness_vs_odonnell_boundary`):**
   - Bridges `ODonnellSoSBitComplexity` (`odonnell_has_deg2_sos_proof`,
     `odonnell_sos_exponential_bit_complexity`) with `RW17SlacknessAndLaurentZetaCore`
     (`odonnell_boundary_pinch`, `rw17_vs_odonnell_bit_complexity_sharpness`,
     `rw17_dyadic_quantize_preserves_psd_and_poly_bits`).

3. **Structural Sharpness Separation 3 - `Lasserre_1` Rank-1 PSD Strict Power over `SA_1`,
   `SDP-EF` Strict Power over `LP-EF`, & Quantum Pinsker Compression
   (`sharpness_lasserre1_sdpef_and_quantum_pinsker`):**
   - Combines Laurent's (`doi:10.1287/moor.28.3.470.16391`) exact Boolean-lattice Mobius/Zeta
     congruence (`M_n(y) = Z * diag(M * y) * Z^T`) and concrete `K_4` separation
     (`Lasserre_1 <= 1 < 4/3 <= SA_1`) with the `4 x 4` slack-matrix separation
     (`psd_rank = 2 < 4 <= nn_rank`), the `COR_n <-> CUT_{n+1}` covariance isomorphism, and
     classical/quantum Pinsker and Holevo dimension compression bounds.

4. **Barrier & Non-Collapse Compatibility (`sdp_lasserre_information_sos_barrier_atlas` &
   `decide_atlas_nonvacuity_witnesses`):**
   - Packages explicit `decide`-verified non-vacuity witnesses across all four fronts and connects
     to `NaturalProofsBarrier` and `GrandBarrierSynthesis`, maintaining strict scope honesty:
     every lower bound here targets convex/semidefinite relaxations (`SDP-EF`, `Lasserre`, `SoS`,
     `SA`, `LS_+`, `CP`) and neither claims nor implies `P != NP` or `EF`/`Frege` separations.

## Literature & Prior-Art Attribution

- James R. Lee, Prasad Raghavendra, and David Steurer (2015), *STOC '15*, `arXiv:1411.6317`.
- Pravesh K. Kothari, Raghu Meka, and Prasad Raghavendra (2017), *STOC '17*,
  `doi:10.1145/3055399.3055438`, `arXiv:1610.02704`.
- Pravesh K. Kothari and Lin (`ECCC TR26-355`, `arXiv:2612.02300`).
- Prasad Raghavendra and Benjamin Weitz (2017), *ICALP '17*, `arXiv:1702.05139`.
- Monique Laurent (2003), *Math. Oper. Res.* 28(3):470-496 (`doi:10.1287/moor.28.3.470.16391`).
- Prior Lean 4 work credited: https://github.com/cslib-community/cslib-frontier
  (`QuantumPinsker.lean`, `ExtendedFormulation.lean` [LP-only]) and `raresbuhai/sos-lean`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SDPLasserreAndInformationSoSAtlas

open PNP.QuantumPinskerSDPEntropyCore
open PNP.LRSSDPExtendedFormulationLB
open PNP.RW17SlacknessAndLaurentZetaCore
open PNP.ExpanderSoSLowerBounds
open PNP.ODonnellSoSBitComplexity
open PNP.KnapsackCPVsSoSIncomparability
open PNP.NaturalProofsBarrier
open PNP.GrandBarrierSynthesis
open PNP.SheraliAdamsCore
open PNP.SumOfSquaresCoreAndDuality
open PNP.ExtendedFregeTFNPWitnessing (F2Matrix f2Dot f2MatVec)
open PNP.ABSRWGenerator (explicitExpanderMat f2_inconsistent_has_dual_cert)
open PNP.AC02FregeWRPBarrier (f2LinearSystemCNF f2LinearSystem_unsat_of_dual_cert)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Section 1: Executable `GF(2)` Dual Verifier & Convex `SDP-EF`/`SoS` vs. `GF(2)`/`CP` Sharpness -/

/-- Executable `O(m * n)` `GF(2)` linear-algebra dual verifier (`Res(xor)` / Gaussian elimination
refutation check): verifies `u^T * M = 0` over `F_2` and `u^T * b = true`. -/
def verifyF2DualCert {m n : Nat} (M : F2Matrix m n) (b : Fin m -> Bool)
    (u : Fin m -> Bool) : Bool :=
  (List.finRange n).all (fun j => !(f2Dot u (fun i => M i j))) && f2Dot u b

/-- Soundness of `verifyF2DualCert`: any dual vector accepted by `verifyF2DualCert M b u`
certifies that `f2LinearSystemCNF M b` is unsatisfiable. -/
theorem verifyF2DualCert_sound {m n : Nat} (M : F2Matrix m n) (b : Fin m -> Bool)
    (u : Fin m -> Bool) (h : verifyF2DualCert M b u = true) :
    (f2LinearSystemCNF M b).Unsatisfiable := by
  unfold verifyF2DualCert at h
  rw [Bool.and_eq_true] at h
  have hker : forall j : Fin n, f2Dot u (fun i => M i j) = false := by
    intro j
    have hj := (List.all_eq_true.mp h.1) j (List.mem_finRange j)
    simpa using hj
  exact f2LinearSystem_unsat_of_dual_cert M b u hker h.2

/-- Completeness of `verifyF2DualCert`: every inconsistent `F_2` linear system `M * x = b` admits
a `GF(2)` dual witness `u` accepted by `verifyF2DualCert M b u`. -/
theorem f2_inconsistent_has_verified_dual_cert {m n : Nat} (M : F2Matrix m n)
    (b : Fin m -> Bool) (hunsat : forall x : Fin n -> Bool, Not (f2MatVec M x = b)) :
    Exists (fun u : Fin m -> Bool => verifyF2DualCert M b u = true) := by
  obtain ⟨u, hker, hrhs⟩ := f2_inconsistent_has_dual_cert M b hunsat
  refine ⟨u, ?_⟩
  unfold verifyF2DualCert
  rw [Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr (fun j _ => by simp [hker j]), hrhs⟩

/-- **Structural Sharpness Separation 1 (`sharpness_convex_sdpef_sos_vs_gf2_and_cp`):**
1. **Convex `SoS` / `SA` / `SDP-EF` vs. `GF(2)` Linear Algebra (`Res(xor)`):**
   Every inconsistent `F_2` system `explicitExpanderMat n * x = b` admits a short linear-algebra
   dual certificate accepted by `verifyF2DualCert`, yet unconditionally requires `2^(n / 20000000)`
   `SoS` monomial size and `SA` size, blocks every degree-`<= (n / 604 - 18) / 2` polynomial PSD
   refutation lift, and under LRS15 / Kothari-Lin (`ECCC TR26-355`, `arXiv:2612.02300`) forces
   `exp(Omega(sqrt(n)))` / `exp(Omega~(n))` SDP extended-formulation size.
2. **Cutting Planes (`CP`) vs. `SoS` / `LS_+` Mutual Incomparability:**
   Unconditional `PolyPIncomparable polyCPSystem polySoSSystem` and `CP/CG` vs `LS_+` round
   incomparability (`knapsack_cp_vs_sos_incomparability_synthesis`). -/
theorem sharpness_convex_sdpef_sos_vs_gf2_and_cp :
    (forall {m n : Nat} (M : F2Matrix m n) (b : Fin m -> Bool),
      (forall x : Fin n -> Bool, Not (f2MatVec M x = b)) ->
      Exists (fun u : Fin m -> Bool =>
        verifyF2DualCert M b u = true /\ (f2LinearSystemCNF M b).Unsatisfiable)) /\
    (Exists (fun C : Nat => 1 <= C /\
      forall (n : Nat), C <= n -> forall (b : Fin (2 * n) -> Bool),
        (forall x : Fin n -> Bool, Not (f2MatVec (explicitExpanderMat n) x = b)) ->
        (f2LinearSystemCNF (explicitExpanderMat n) b).Unsatisfiable /\
        (forall pi : SoSProof (f2LinearSystemCNF (explicitExpanderMat n) b),
          2 ^ (n / C) <= pi.monomialSize /\ 2 ^ (n / C) <= pi.size))) /\
    (Exists (fun C : Nat => 1 <= C /\
      forall (n : Nat), C <= n -> forall (b : Fin (2 * n) -> Bool),
        (forall x : Fin n -> Bool, Not (f2MatVec (explicitExpanderMat n) x = b)) ->
        (f2LinearSystemCNF (explicitExpanderMat n) b).Unsatisfiable /\
        (forall pi : SAProof (f2LinearSystemCNF (explicitExpanderMat n) b),
          2 ^ (n / C) <= pi.termCount /\ 2 ^ (n / C) <= pi.size))) /\
    (forall {n r : Nat}, 12080 <= n -> forall (T : LRS15CompressionTransfer (n / 604 - 18) r),
      Real.exp (Real.sqrt (((n / 604 - 18 : Nat) : Real) / T.C)) <= (r : Real)) /\
    (forall {n r p : Nat}, 12080 <= n -> forall (KL : KothariLinTightening n (n / 604 - 18) r p),
      Real.exp ((((n / 604 - 18 : Nat) : Real)) / (KL.C * (Real.log (n : Real)) ^ p)) <= (r : Real)) /\
    PolyPIncomparable polyCPSystem polySoSSystem := by
  refine ⟨?_, ?_, ?_, ?_, ?_, polyCP_incomparable_polySoS⟩
  · intro m n M b hunsat
    obtain ⟨u, hu⟩ := f2_inconsistent_has_verified_dual_cert M b hunsat
    exact ⟨u, hu, verifyF2DualCert_sound M b u hu⟩
  · obtain ⟨C, hC, hbody⟩ := expander_sos_exp_monomial_size_lb
    exact ⟨C, hC, fun n hn b hu => hbody n hn b hu⟩
  · obtain ⟨C, hC, hbody⟩ := expander_sa_exp_size_lb
    exact ⟨C, hC, fun n hn b hu => hbody n hn b hu⟩
  · intro n r hn T
    exact lrs15_expander_sdp_ef_lb hn T
  · intro n r p hn KL
    exact kothari_lin_near_linear_sdp_ef_lb hn KL

/-! ## Section 2: `RW17` Strict Interior Slackness vs. Unguarded Boundary O'Donnell Blowup -/

/-- **Structural Sharpness Separation 2 (`sharpness_rw17_interior_slackness_vs_odonnell_boundary`):**
Connects `ODonnellSoSBitComplexity` and `RW17SlacknessAndLaurentZetaCore`:
1. At boundary slack `delta = 0`, O'Donnell's system has doubly-exponentially tiny violation
   `-1 / 2^(2^n)` at `odonnellPoint n`, admits an exact degree-`2` `RealSoSRefutation`, yet forces
   `>= 2^(n - 1)` binary bits in every canonical `BinaryRatTerm` encoding of `sqTarget ++ sqBoth`.
2. Under strict interior slack `delta = 1 / 2^(2 * k)`, the exact same equality system
   `odonnellEqs n` admits a degree-`2` `PerturbedOdonnellSoSRefutation` of `<= 2 * k + 20` binary
   bits (independent of `n`).
3. Every `eta`-strictly interior PSD rational Gram matrix `G : QMat m` (`|G i j| <= B`) quantizes
   to `(eta / 2)`-strict PSD dyadic rationals of precision `2^s >= 2 * m / eta` with entry
   bit-length `<= 2 * Nat.log2 (B * 2^s + 1) + s + 15`. -/
theorem sharpness_rw17_interior_slackness_vs_odonnell_boundary :
    (forall n : Nat,
      MvPolynomial.eval (odonnellPoint n) (odonnellTargetIneq n) =
        -(1 / ((2 ^ (2 ^ n) : Nat) : Rat))) /\
    (forall {n : Nat}, 1 <= n -> forall k : Nat,
      (Exists (fun P : RealSoSRefutation n => P.certConst = -1 /\ P.degree <= 2) /\
        (forall (P : RealSoSRefutation n) (enc : List (List (BinaryRatTerm n))),
          P.certConst <= -(1 / 2 : Rat) ->
          enc.map decodeBinaryRatTerms = P.sqTarget ++ P.sqBoth ->
          2 ^ (n - 1) <= 2 * binaryPolyListBitLen enc + 1)) /\
      (let delta : Rat := 1 / ((2 ^ (2 * k) : Nat) : Rat)
       Exists (fun P : PerturbedOdonnellSoSRefutation n delta =>
        P.certConst = -1 /\ P.degree <= 2 /\
        Exists (fun enc : List (List (BinaryRatTerm n)) =>
          enc.map decodeBinaryRatTerms = P.sqTarget ++ P.sqBoth /\
          binaryPolyListBitLen enc <= 2 * k + 20)))) /\
    (forall {m : Nat}, 0 < m -> forall {G : QMat m} {eta : Rat},
      IsStrictInteriorPSD G eta ->
      forall B s : Nat, (forall i j, |G i j| <= (B : Rat)) ->
        2 * (m : Rat) <= eta * ((2 ^ s : Nat) : Rat) ->
        IsStrictInteriorPSD (dyadicQuantizeMat s G) (eta / 2)) := by
  refine ⟨fun n => (odonnell_boundary_pinch n).2.2,
    fun hn k => rw17_vs_odonnell_bit_complexity_sharpness hn k,
    fun {_m} hm {_G} {_eta} hG B s hB hs =>
      (rw17_dyadic_quantize_preserves_psd_and_poly_bits hm hG B s hB hs).1⟩

/-! ## Section 3: `Lasserre_1` over `SA_1`, `SDP-EF` over `LP-EF`, & Quantum Pinsker Compression -/

/-- **Structural Sharpness Separation 3 (`sharpness_lasserre1_sdpef_and_quantum_pinsker`):**
Unites:
1. Monique Laurent's (`doi:10.1287/moor.28.3.470.16391`) exact Boolean-lattice Mobius/Zeta
   diagonalization (`laurent_full_moment_psd_iff_nonneg_weights`) and strict `K_4` separation
   (`Lasserre_1 <= 1 < 4/3 <= SA_1`);
2. Strict convex `SDP-EF` over `LP-EF` separation (`psd_rank(sepMat4) = 2 < 4 <= nn_rank(sepMat4)`)
   and exact `COR_n <-> CUT_{n+1}` covariance identity;
3. Classical sharp Pinsker (`(1/2) * ||p - q||_1^2 <= D_KL(p || q)`), non-commuting Hilbert-Schmidt
   Quantum Pinsker (`(1/2) * ||rho - sigma||_F^2 <= D(rho || sigma)`), and the `log d` Holevo
   dimension cap (`cqExpectedDiv_maxMixed_le_log_dim`). -/
theorem sharpness_lasserre1_sdpef_and_quantum_pinsker :
    ((forall {y : K4Moment}, IsLasserre1FeasibleK4 y -> Finset.univ.sum y.y1 <= 1) /\
      IsSA1FeasibleK4 k4SA1Witness /\
      Finset.univ.sum k4SA1Witness.y1 = 4 / 3 /\
      Not (IsLasserre1FeasibleK4 k4SA1Witness)) /\
    (Nonempty (PSDFactorization sepMat4 2) /\
      (forall k : Nat, k <= 3 -> Not (Nonempty (NonnegFactorization sepMat4 k)))) /\
    (forall {m : Nat} {p q : ProbDist m}, AbsCont p q ->
      (1 / 2 : Real) * (l1Dist p q) ^ 2 <= klDiv p q) /\
    (forall {d : Nat} {rho sigma : SpectralState d}, QuantumAbsCont rho sigma ->
      (1 / 2 : Real) * matFrobSq (matSub rho.toMatrix sigma.toMatrix) <=
        quantumRelEntropy rho sigma) /\
    (forall {m d : Nat} (hd : 0 < d) (E : CQEnsemble m d),
      cqExpectedDiv E (maxMixedState d hd) <= Real.log (d : Real)) :=
  ⟨⟨fun hL => laurent_k4_lasserre1_le_one hL,
    laurent_k4_sa1_witness_four_thirds.1,
    laurent_k4_sa1_witness_four_thirds.2.1,
    laurent_k4_sa1_witness_four_thirds.2.2.2⟩,
   sepMat4_psd_rank_two_vs_nn_rank_ge_four,
   fun hac => classical_pinsker_ineq hac,
   fun hqac => quantum_pinsker_frobenius hqac,
   fun hd E => cqExpectedDiv_maxMixed_le_log_dim hd E⟩

/-! ## Section 4: Concrete `decide` Non-Vacuity Witnesses & Barrier Compatibility Capstone -/

/-- Concrete inconsistent `3 x 2` `F_2` parity matrix (`x_0 = 0`, `x_1 = 0`, `x_0 + x_1 = 1`). -/
def concreteUnsatF2Mat : F2Matrix 3 2
  | ⟨0, _⟩, ⟨0, _⟩ => true
  | ⟨0, _⟩, ⟨1, _⟩ => false
  | ⟨1, _⟩, ⟨0, _⟩ => false
  | ⟨1, _⟩, ⟨1, _⟩ => true
  | ⟨2, _⟩, ⟨0, _⟩ => true
  | ⟨2, _⟩, ⟨1, _⟩ => true

/-- Concrete inconsistent RHS `(false, false, true)` for `concreteUnsatF2Mat`. -/
def concreteUnsatF2Rhs : Fin 3 -> Bool
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => false
  | ⟨2, _⟩ => true

/-- Concrete `GF(2)` dual witness `u = (true, true, true)` summing all three rows to `0 = 1`. -/
def concreteUnsatF2Dual : Fin 3 -> Bool := fun _ => true

/-- Executable `decide`-verified non-vacuity witness spanning all four fronts of this atlas:
1. `GF(2)` dual certificate verifier accepts `concreteUnsatF2Dual` on `concreteUnsatF2Mat`;
2. Cleared-denominator `K_4` `SA_1` vs `Lasserre_1` witness (`-1 < 0`);
3. `4 x 4` `sepMat4Int` diagonal-zero / off-diagonal-`>= 1` witness (`psd_rank = 2 < 4 <= nn_rank`);
4. Cleared-denominator `2 x 2` qubit density matrix `intDensityA4` and Boolean-lattice `Z * M = I`. -/
theorem decide_atlas_nonvacuity_witnesses :
    verifyF2DualCert concreteUnsatF2Mat concreteUnsatF2Rhs concreteUnsatF2Dual = true /\
    (forall i j : Fin 4, (i = j -> sepMat4Int i j = 0) /\ (Not (i = j) -> 1 <= sepMat4Int i j)) /\
    (let v : Fin 5 -> Int := fun a => if a.val = 0 then 1 else -1
     Finset.univ.sum (fun a : Fin 5 => Finset.univ.sum (fun b : Fin 5 =>
       v a * k4LasserreMat3Int a b * v b)) = -1) /\
    (intDensityA4 0 0 * intDensityA4 1 1 - intDensityA4 0 1 * intDensityA4 1 0 = 2) /\
    (forall I J : Fin 4,
      Finset.univ.sum (fun K : Fin 4 =>
        boolZetaMaskInt I.val K.val * boolMobiusMask2Int K.val J.val) =
        if I = J then 1 else 0) := by
  decide

/-- **Master Capstone (`sdp_lasserre_information_sos_barrier_atlas`):**
Jointly packages all three structural sharpness theorems of this batch alongside the Razborov-Rudich
Natural-Proofs barrier (`PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`),
anti-large usefulness evasion (`PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large`),
and the repository's four-barrier synthesis (`PNP.GrandBarrierSynthesis`), demonstrating complete
compatibility with all known complexity barriers.

**Scope boundary:** All unconditional lower bounds packaged here apply strictly to restricted
convex, algebraic, and semi-algebraic proof/relaxation families (`SDP-EF`, `Lasserre`, `SoS`, `SA`,
`LS_+`, `CP`); unrelativized `P vs NP`, `SATCertificate.InP SATCertificate.satWord`, and general
`EF`/`Frege` lower bounds remain open. -/
theorem sdp_lasserre_information_sos_barrier_atlas [Entailment.Consistent Peano] :
    -- (1) Convex SDP-EF / SoS / SA vs GF(2) linear algebra and Cutting Planes:
    (verifyF2DualCert concreteUnsatF2Mat concreteUnsatF2Rhs concreteUnsatF2Dual = true /\
      (f2LinearSystemCNF concreteUnsatF2Mat concreteUnsatF2Rhs).Unsatisfiable /\
      PolyPIncomparable polyCPSystem polySoSSystem) /\
    -- (2) RW17 interior slackness vs O'Donnell boundary 2^{-2^n} blowup:
    (forall {n : Nat}, 1 <= n -> forall k : Nat,
      (forall (P : RealSoSRefutation n) (enc : List (List (BinaryRatTerm n))),
        P.certConst <= -(1 / 2 : Rat) ->
        enc.map decodeBinaryRatTerms = P.sqTarget ++ P.sqBoth ->
        2 ^ (n - 1) <= 2 * binaryPolyListBitLen enc + 1) /\
      (let delta : Rat := 1 / ((2 ^ (2 * k) : Nat) : Rat)
       Exists (fun P : PerturbedOdonnellSoSRefutation n delta =>
        P.certConst = -1 /\ P.degree <= 2 /\
        Exists (fun enc : List (List (BinaryRatTerm n)) =>
          enc.map decodeBinaryRatTerms = P.sqTarget ++ P.sqBoth /\
          binaryPolyListBitLen enc <= 2 * k + 20)))) /\
    -- (3) Laurent Lasserre_1 vs SA_1, SDP-EF vs LP-EF, and Quantum Pinsker compression:
    ((forall {y : K4Moment}, IsLasserre1FeasibleK4 y -> Finset.univ.sum y.y1 <= 1) /\
      IsSA1FeasibleK4 k4SA1Witness /\ Not (IsLasserre1FeasibleK4 k4SA1Witness) /\
      Nonempty (PSDFactorization sepMat4 2) /\
      (forall k : Nat, k <= 3 -> Not (Nonempty (NonnegFactorization sepMat4 k))) /\
      (forall {d : Nat} {rho sigma : SpectralState d}, QuantumAbsCont rho sigma ->
        (1 / 2 : Real) * matFrobSq (matSub rho.toMatrix sigma.toMatrix) <=
          quantumRelEntropy rho sigma)) /\
    -- (4) Compatibility with Natural Proofs Barrier & Grand Barrier Synthesis:
    ((forall {S invDenom : Nat -> Nat} (F : PRFEnsemble S),
        PRFSecure F invDenom ->
        forall P : TruthTableProperty,
          Not (ConstructiveProperty P /\ LargeDensity P invDenom /\ UsefulAgainstBitSize P S)) /\
      ((Not (SATCertificate.InP SATCertificate.satWord)) <->
        (Not (SATCertificate.satExists.Evalb (M := Nat) ![]))) /\
      (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) :=
  ⟨⟨decide_atlas_nonvacuity_witnesses.1,
    verifyF2DualCert_sound concreteUnsatF2Mat concreteUnsatF2Rhs concreteUnsatF2Dual
      decide_atlas_nonvacuity_witnesses.1,
    polyCP_incomparable_polySoS⟩,
   fun hn k => ⟨(rw17_vs_odonnell_bit_complexity_sharpness hn k).1.2,
     (rw17_vs_odonnell_bit_complexity_sharpness hn k).2⟩,
   ⟨fun hL => laurent_k4_lasserre1_le_one hL,
    laurent_k4_sa1_witness_four_thirds.1,
    laurent_k4_sa1_witness_four_thirds.2.2.2,
    sepMat4_psd_rank_two_vs_nn_rank_ge_four.1,
    sepMat4_psd_rank_two_vs_nn_rank_ge_four.2,
    fun hqac => quantum_pinsker_frobenius hqac⟩,
   ⟨razborov_rudich_natural_proofs_barrier,
    seven_way_not_inP_satWord_equivalence.1,
    four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.2.2⟩⟩

end PNP.SDPLasserreAndInformationSoSAtlas
