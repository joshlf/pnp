/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BCW98QuantumVsClassicalDisjSepTheorem
import PNP.DeterministicQueryLiftingCore
import PNP.GPWQueryToCommLiftingTheorem
import PNP.SherstovDiscrepancyAndCommLB
import PNP.PatternMatrixMethodSherstovAtlas

/-!
# Atlas: Quantum vs. Classical Communication (Buhrman–Cleve–Wigderson 1998)

This atlas packages the four-module formalization of Harry Buhrman, Richard Cleve, and Avi
Wigderson, *Quantum vs. classical communication and computation*, Proceedings of the 30th ACM
Symposium on Theory of Computing (STOC '98), pp. 63–68, `doi:10.1145/276698.276713`, verified in
Lean 4 against the standard axioms (`propext`, `Classical.choice`, `Quot.sound`) only.

## Architecture

1. `PNP.BCW98QuantumQueryToCommSimCore` (**BCW query-to-communication compiler**): real
   orthogonal state model, quantum query algorithms with phase oracles, weighted superpositions
   and OR composition of algorithms, two-party quantum protocols with a travelling channel
   register, and the compiler `bcw_query_to_comm_simulation`: a `T`-query algorithm for `f`
   becomes a `2T`-message protocol for `f ∘ g^N` with `2T(⌈log₂ N⌉ + 1)` qubits and exactly the
   same acceptance probability, for every gadget `g : Bool → Bool → Bool`.
2. `PNP.BCW98GroverDisjointnessProtocolCore` (**Grover search with unknown count and the
   disjointness upper bound**): exact Grover rotation (`grover_search_exact_angle`), known-count
   search (`grover_known_count`), the averaging identity, the exponential schedule
   (`bbht_search`, `O(√N)` queries, one-sided error `1/3`), and the protocol
   `bcw_quantum_disjointness_ub` for `DISJ_N` with `O(√N log N)` qubits.
3. `PNP.BCW98QuantumVsClassicalDisjSepTheorem` (**separations and contrast**): the quadratic
   separation on disjointness against Razborov's classical bound
   (`bcw_quadratic_disj_separation`), an exact `O(log N)`-qubit protocol for the
   Deutsch–Jozsa promise problem (`bcw_exact_dj_protocol`), Kremer's decomposition
   (`kremer_accept_decomp`), and the linear quantum lower bound for inner product
   (`ip_quantum_lb`: `n ≤ 4q + 8`).
4. `PNP.QuantumCommSimulationBCW98Atlas` (this module): the package
   `QuantumCommSimulationBCW98Package`, bridges to published communication-complexity modules
   (`bcw98_published_bridges`), and concrete instances.

## Honest scope notes

- **Real amplitudes.** All quantum statements live in the real orthogonal model; the standard
  simulation of complex amplitudes by real ones (one extra qubit) is not formalized.
- **Time-dependent query location.** Query algorithms may choose which basis states carry a query
  index at each step; in the fixed-register model this corresponds to input-independent SWAPs.
- **Deutsch–Jozsa.** Only the exact quantum upper bound is proved; the deterministic `Ω(N)` lower
  bound needs the Frankl–Rödl theorem, which is not formalized here.
- **Constants.** Disjointness: `T² ≤ 256 N` queries, error `1/3` (one-sided for intersection).
  Inner product: `n ≤ 4q + 8` for error `1/3` and `n ≥ 3`. The classical disjointness bound is the
  published `r ≤ 120c + 6` for `n = 192r - 1`.
- **Not covered.** The `k`-threshold intersection variant and exact quantum separations beyond
  Deutsch–Jozsa are not formalized.
-/

namespace PNP.QuantumCommSimulationBCW98Atlas

open PNP.BCW98QuantumQueryToCommSimCore
open PNP.BCW98GroverDisjointnessProtocolCore
open PNP.BCW98QuantumVsClassicalDisjSepTheorem

/-- Master bundle of the Buhrman–Cleve–Wigderson (1998) development: the query-to-communication
compiler, exact and unknown-count Grover search, the disjointness protocol, the quadratic
separation, the exact Deutsch–Jozsa protocol, Kremer's decomposition, and the inner-product lower
bound. -/
structure QuantumCommSimulationBCW98Package : Prop where
  -- Pillar 1: phase factorization of every Boolean gadget.
  gadget_factor : type_of% @sgn_gadget_factor
  -- Pillar 1: clean-uncomputation identity of one BCW round trip.
  clean_round : type_of% @bcw_round_identity.{0}
  -- Pillar 1: the BCW query-to-communication compiler.
  bcw_compiler : type_of% @bcw_query_to_comm_simulation.{0}
  -- Pillar 1: weighted superpositions average acceptance probabilities.
  mix_prob : type_of% @QQueryAlg.mixW_acceptProb.{0}
  -- Pillar 2: exact Grover rotation by `2θ` per iteration.
  grover_angle : type_of% @grover_search_exact_angle
  -- Pillar 2: exact acceptance probability `sin²((2j+1)θ)` of Grover's algorithm.
  grover_prob : type_of% @groverAlg_acceptProb
  -- Pillar 2: known-count search succeeds with probability at least `1/2`.
  grover_known : type_of% @grover_known_count
  -- Pillar 2: averaging identity for random iteration counts.
  avg_identity : type_of% @grover_avg_identity
  -- Pillar 2: unknown-count search with one-sided error `1/3`.
  bbht : type_of% @bbht_search
  -- Pillar 2: the search uses `O(√N)` queries.
  bbht_queries : type_of% @bbht_queries_sq_le
  -- Pillar 2: one-sided quantum protocol for set intersection.
  intersection_ub : type_of% @bcw_quantum_intersection_ub
  -- Pillar 2: `O(√N log N)`-qubit quantum protocol for disjointness.
  disjointness_ub : type_of% @bcw_quantum_disjointness_ub
  -- Pillar 3: quadratic quantum vs. randomized separation on disjointness.
  quadratic_sep : type_of% @bcw_quadratic_disj_separation
  -- Pillar 3: squared quantum cost of the disjointness protocol.
  disj_cost_sq : type_of% @bcw_disj_quantum_cost_sq
  -- Pillar 3: exact Deutsch–Jozsa query algorithm.
  dj_query : type_of% @djAlg_exact
  -- Pillar 3: exact `O(log N)`-qubit Deutsch–Jozsa protocol.
  dj_protocol : type_of% @bcw_exact_dj_protocol
  -- Pillar 3: Kremer decomposition of acceptance probabilities.
  kremer : type_of% @kremer_accept_decomp
  -- Pillar 3: Lindsey's lemma for real vectors.
  lindsey : type_of% @lindsey_real
  -- Pillar 3: inner product needs linear quantum communication.
  ip_lb : type_of% @ip_quantum_lb
  -- Pillar 3: inner product lower bound directly on the published `ipFn`.
  ip_lb_ipFn : type_of% @ip_quantum_lb_ipFn

/-- **Grand atlas theorem**: every component of the package is proved. -/
theorem quantum_comm_simulation_bcw98_grand_atlas : QuantumCommSimulationBCW98Package where
  gadget_factor := @sgn_gadget_factor
  clean_round := @bcw_round_identity
  bcw_compiler := @bcw_query_to_comm_simulation
  mix_prob := @QQueryAlg.mixW_acceptProb
  grover_angle := @grover_search_exact_angle
  grover_prob := @groverAlg_acceptProb
  grover_known := @grover_known_count
  avg_identity := @grover_avg_identity
  bbht := @bbht_search
  bbht_queries := @bbht_queries_sq_le
  intersection_ub := @bcw_quantum_intersection_ub
  disjointness_ub := @bcw_quantum_disjointness_ub
  quadratic_sep := @bcw_quadratic_disj_separation
  disj_cost_sq := @bcw_disj_quantum_cost_sq
  dj_query := @djAlg_exact
  dj_protocol := @bcw_exact_dj_protocol
  kremer := @kremer_accept_decomp
  lindsey := @lindsey_real
  ip_lb := @ip_quantum_lb
  ip_lb_ipFn := @ip_quantum_lb_ipFn

/-- **Published bridges.** The classical counterparts used or contrasted here: the deterministic
query-to-communication simulation along the indexing gadget and the partition bound
(`PNP.DeterministicQueryLiftingCore`), the Göös–Pitassi–Watson deterministic lifting theorem
(`PNP.GPWQueryToCommLiftingTheorem`), Sherstov's generalized discrepancy method and pattern matrix
atlas, and the randomized lower bounds for disjointness and inner product
(`PNP.GPWQueryToCommClassLiftingCore`). -/
theorem bcw98_published_bridges :
    type_of% @PNP.DeterministicQueryLiftingCore.gpw_trivial_cc_upper_bound_fn ∧
    type_of% @PNP.DeterministicQueryLiftingCore.log2_rectPartition_le_ccCost ∧
    type_of% @PNP.GPWQueryToCommLiftingTheorem.gpw_lifting_bool_fn ∧
    type_of% @PNP.SherstovDiscrepancyAndCommLB.randComm_generalized_discrepancy_lb ∧
    PNP.PatternMatrixMethodSherstovAtlas.PatternMatrixMethodSherstovAtlasPackage ∧
    type_of% @PNP.GPWQueryToCommClassLiftingCore.disj_bpp_lb ∧
    type_of% @PNP.GPWQueryToCommClassLiftingCore.ip_bpp_lb :=
  ⟨@PNP.DeterministicQueryLiftingCore.gpw_trivial_cc_upper_bound_fn,
    @PNP.DeterministicQueryLiftingCore.log2_rectPartition_le_ccCost,
    @PNP.GPWQueryToCommLiftingTheorem.gpw_lifting_bool_fn,
    @PNP.SherstovDiscrepancyAndCommLB.randComm_generalized_discrepancy_lb,
    PNP.PatternMatrixMethodSherstovAtlas.pattern_matrix_method_sherstov_grand_atlas,
    @PNP.GPWQueryToCommClassLiftingCore.disj_bpp_lb,
    @PNP.GPWQueryToCommClassLiftingCore.ip_bpp_lb⟩

/-! ## Concrete instances -/

/-- Exact Deutsch–Jozsa protocol on `1024`-bit inputs with `22` qubits of communication. -/
theorem dj_exact_protocol_1024 :
    ∃ P : QCommProtocol (Fin 1024 → Bool) (Fin 1024 → Bool) (Fin 1024) (BCWChan 1024) Unit,
      P.ComputesPartialExact djCommFn ∧ P.totalQubits = 22 := by
  obtain ⟨P, hP, -, hq⟩ := bcw_exact_dj_protocol (N := 1024) (by norm_num)
  refine ⟨P, hP, ?_⟩
  rw [hq, show (1024 : Nat) = 2 ^ 10 by norm_num, Nat.clog_pow 2 10 (by norm_num)]

/-- Inner product on `64`-bit inputs: every quantum protocol with error `1/3` communicates at least
`14` qubits. -/
theorem ip_quantum_lb_64 {A C B : Type} [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
    [Fintype B] [DecidableEq B] (P : QCommProtocol (Fin 64 → Bool) (Fin 64 → Bool) A C B)
    (hP : P.ComputesWithError (ipBool 64) (1 / 3)) : 14 ≤ P.totalQubits := by
  have := ip_quantum_lb (by norm_num) P hP
  omega

/-- Disjointness on `191 = 192 · 1 - 1` bits: the quantum protocol exists, while every randomized
protocol with error `1/3` and cost `c` satisfies `1 ≤ 120c + 6`. -/
theorem disj_separation_instance_191 :
    (∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S)
      (P : QCommProtocol (Fin 191 → Bool) (Fin 191 → Bool) S (BCWChan 191) Unit) (T : Nat),
      P.ComputesWithError (PNP.GPWQueryToCommClassLiftingCore.disjFn 191) (1 / 3) ∧
      P.totalQubits = 2 * T * (Nat.clog 2 191 + 1) ∧ T ^ 2 ≤ 256 * 191) :=
  (bcw_quadratic_disj_separation 1 le_rfl).1

end PNP.QuantumCommSimulationBCW98Atlas
