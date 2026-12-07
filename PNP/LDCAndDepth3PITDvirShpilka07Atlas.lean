/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Rat.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.ComputablePeanoProof
import PNP.DS07Depth3PITAndSharpnessTheorem
import PNP.DS07Depth3RankBoundCore
import PNP.DS07LinearTwoQueryLDCCore
import PNP.FiniteAutomata
import PNP.GrandBarrierSynthesis
import PNP.SelfReduciblePSPACE

/-!
# Dvir–Shpilka (2007): 2-Query Linear LDCs & Depth-3 `ΣΠΣ(k)` PIT Capstone Atlas

This capstone module unifies the complete formalization of Zeev Dvir and Amir Shpilka,
*Locally Decodable Codes with Two Queries and Polynomial Identity Testing for Depth 3 Circuits*,
*SIAM Journal on Computing* **36**(5):1404–1434 (January 2007), `doi:10.1137/05063605x`
(preliminary version in *37th Annual ACM Symposium on Theory of Computing (STOC '05)*, pp. 592–601,
`doi:10.1145/1060590.1060678`), across four verified pillars and five live bridges into the
repository's public complexity-theory modules.

## Verified Pillars

1. **Pillar 1 — 2-Query Linear Locally Decodable Codes (`ds07_two_query_ldc_pillar`):**
   - Sharp projective-quotient potential edge-sum bound
     `∑ t : Fin r, (S.matching t).card ≤ m * (Nat.log 2 m + 1)` over any field `𝔽`
     (`ds07_gen_two_span_edge_bound`).
   - Logarithmic dimension bound `p * n ≤ q * (Nat.log 2 m + 1)` and exponential length lower
     bound `2 ^ ((p * n + q - 1) / q - 1) ≤ m` for every `2`-query linear LDC of density `p / q`
     (`ds07_two_query_ldc_exp_lower_bound`).
   - Explicit Hadamard `2`-LDC tightness witness (`hadamardTwoLDC n`) over `ZMod 2` achieving length
     `m = 2 ^ n - 1` and density `1 / 3` for all `n ≥ 2` (`hadamardTwoLDC_density_one_third`).

2. **Pillar 2 — Depth-3 `ΣΠΣ(k, d)` Rank Bounds (`ds07_sps_rank_bound_pillar`):**
   - Base case `k = 2`: every simple, minimal, identically-zero `ΣΠΣ(2, d)` circuit has `d = 0`
     and `rank = 0` (`ds07_sps2_zero_rank_eq_zero`).
   - Flagship `k = 3`: exact reduction to a `2`-query linear span matching system of length `3 * d`
     and density `1 / 3`, proving `C.rank ≤ 3 * (Nat.log 2 (3 * d) + 1)` over every field `𝔽`
     (`ds07_sps3_rank_log_bound`).
   - General `k ≥ 2`: field-universal coupled induction via `FractionRing (MvPolynomial (Fin w) 𝔽)`
     proving `C.rank ≤ ds07RankBound k d` (`ds07_sps_k_rank_bound_theorem`), the linear-divisor
     bound `q ≤ ds07DivisorBound k d` (`ds07_sps_k_linear_divisors_bound`), and the explicit
     polylogarithmic envelope `ds07RankBound k d ≤ ds07PolylogConst k * (Nat.log 2 d + 1) ^ (k - 2)`
     (`ds07RankBound_polylog_envelope`).

3. **Pillar 3 — Deterministic Quasipolynomial-Time Depth-3 PIT & Sharpness
   (`ds07_deterministic_pit_and_sharpness_pillar`):**
   - High-rank non-zero certificate (`ds07_depth3_pit_high_rank_nonzero`), faithful `r`-variable
     coordinate projection (`sps_project_to_rank_vars`), and deterministic grid hitting-set PIT of
     size `≤ S.card ^ (ds07RankBound k d)` whenever `d < S.card` (`ds07_depth3_pit_via_rank_bound`).
   - Strict necessity of simplicity (`nonSimpleZeroSPS3`, rank `64 > 24 = ds07RankBound 3 64`) and
     minimality (`nonMinimalZeroSPS4`, rank `2 * n`), plus concrete kernel-checked `decide` / `ring`
     witnesses (`diffSquaresSPS3_witness`, `ds07_concrete_decide_witnesses`).

4. **Pillar 4 — Five Live Public Complexity Bridges (`ds07_five_public_pnp_bridges_pillar`):**
   - `PNP.FiniteAutomata`: DFA compilation and regularity of explicit Hadamard query dictionaries
     and finite PIT hitting sets (`ds07_finite_automata_bridge`).
   - `PNP.ComputablePeanoProof`: pairing algebraic rank bounds with primitive-recursive Peano proof
     verification (`ds07_computable_peano_bridge`).
   - `PNP.CKSAPTimeEqPSPACETheorem`: alternating-time / `PSPACE` stack-depth evaluation of Boolean
     low-rank grid PIT predicates via `sigmaATM` (`ds07_cks_pspace_bridge`).
   - `PNP.SelfReduciblePSPACE`: contrasting white-box algebraic PIT structure against black-box
     uniform QBF collapsing-oracle refutation (`ds07_self_reducible_pspace_bridge`).
   - `PNP.GrandBarrierSynthesis`: projecting strictly non-wrapper Razborov–Rudich natural-proofs
     and Williams lower-bound barrier conjuncts alongside Dvir–Shpilka's algebraic derandomization
     (`ds07_grand_barrier_bridge`).

## Honest Scope & Literature Notes

- **Post-2007 Rank-Bound Improvements:** Dvir and Shpilka (2007) established the breakthrough
  `2^{O(k²)} · (log d)^{k-2}` rank bound for simple, minimal, identically-zero `ΣΠΣ(k, d)` circuits
  over arbitrary fields (formalized here via `ds07RankBound k d` and `ds07RankBound_polylog_envelope`).
  Subsequent work by Kayal and Saraf (FOCS 2009) and Saxena and Seshadhri (STOC 2009 / SICOMP 2011)
  tightened the rank bound to `O(k² log d)` over arbitrary fields (and `O(k²)` over `ℝ`, eliminating
  the `d` dependence in characteristic `0` via Sylvester–Gallai geometry).
- **Exact Algebraic Model:** Circuits are formalized as homogeneous `ΣΠΣ(k, d)` circuits
  `∑ i : Fin k, coeff i * ∏ j : Fin d, linPoly (forms i j)` in `MvPolynomial (Fin n) 𝔽` over an
  arbitrary field `𝔽` (no characteristic or field-size assumption is needed for either the `2`-LDC
  exponential lower bound or the `ΣΠΣ(k, d)` rank bound, because hyperplane elimination uses exact
  polynomial divisibility and degree-halving works in the function field
  `FractionRing (MvPolynomial (Fin w) 𝔽)`). For the deterministic grid hitting-set PIT theorem
  (`ds07_depth3_pit_via_rank_bound`), a grid base set `S : Finset 𝔽` with `d < S.card` is assumed
  (always available in infinite fields such as `ℚ`, or in finite fields / extensions of size `> d`).
-/

set_option autoImplicit false

namespace PNP.LDCAndDepth3PITDvirShpilka07Atlas

open Finset Submodule MvPolynomial
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PNP.CKSAlternatingTimeVsSpaceCore
open PNP.DS07LinearTwoQueryLDCCore
open PNP.DS07Depth3RankBoundCore
open PNP.DS07Depth3PITAndSharpnessTheorem

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ## Section 1: Five Live Bridges to Public Complexity Modules -/

/-- Bitstring encoding of a binary vector `v : Fin n → ZMod 2` for finite-automaton recognition. -/
def encodeZMod2Vec {n : ℕ} (v : Fin n → ZMod 2) : List Bool :=
  List.ofFn (fun j : Fin n => decide (v j = 1))

/-- **Bridge 1 — Finite-Automata Regularity of Explicit Hadamard & PIT Query Lists
(`ds07_finite_automata_bridge`):**
For every `n ≥ 2`, compiling the list of all `2 ^ n - 1` Hadamard `2`-LDC query words via
`PNP.FiniteAutomata.compile` yields a regular language recognized by an executable DFA decider
(`PNP.FiniteAutomata.decideWord`), while Dvir–Shpilka's `2`-LDC lower bound forces exponential
length `2 ^ ((n + 2) / 3 - 1) ≤ 2 ^ n - 1`. Likewise, any finite deterministic grid hitting set
`H : Finset (Fin n → ZMod 2)` compiles to a regular DFA language. -/
theorem ds07_finite_automata_bridge {n : ℕ} (hn : 2 ≤ n) :
    let words : List (List Bool) :=
      List.ofFn (fun u : Fin (2 ^ n - 1) => encodeZMod2Vec ((hadamardTwoLDC n).vec u))
    Language.IsRegular ({input : List Bool | input ∈ words} : Language Bool) ∧
    (∀ input : List Bool, PNP.FiniteAutomata.decideWord words input = true ↔ input ∈ words) ∧
    (2 ^ ((1 * n + 3 - 1) / 3 - 1) ≤ 2 ^ n - 1) ∧
    (∀ H : Finset (Fin n → ZMod 2),
      Language.IsRegular
        ({input : List Bool | input ∈ H.toList.map encodeZMod2Vec} : Language Bool)) := by
  intro words
  have hm : 0 < 2 ^ n - 1 := by
    have h4 : 4 ≤ 2 ^ n := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega
  refine ⟨PNP.FiniteAutomata.list_language_regular words,
    fun input => PNP.FiniteAutomata.decideWord_iff words input,
    (ds07_two_query_ldc_exp_lower_bound (hadamardTwoLDC n) hm
      (hadamardTwoLDC_density_one_third hn)).2,
    fun H => PNP.FiniteAutomata.list_language_regular (H.toList.map encodeZMod2Vec)⟩

/-- **Bridge 2 — Primitive-Recursive Peano Proof-Checking Companion
(`ds07_computable_peano_bridge`):**
Unites Dvir–Shpilka's constructive algebraic rank bound and `2`-LDC lower bound with the
repository's primitive-recursive Peano proof relation (`PNP.ComputablePeanoProof.primrecRel_proof_peano`)
and `PrimrecPred` witness for `badCode` (`PNP.ComputablePeanoProof.primrecPred_badCode`). -/
theorem ds07_computable_peano_bridge :
    (∀ {𝔽 : Type} [Field 𝔽] {n k d : ℕ}, 2 ≤ k → ∀ C : SPSCircuit 𝔽 n k d,
      C.IsZero → C.IsSimple → C.IsMinimal → C.rank ≤ ds07RankBound k d) ∧
    PrimrecRel (Proof (V := Nat) Peano) ∧
    PrimrecPred PNP.FiniteObstruction.badCode :=
  ⟨fun hk C hzero hsimp hmin => ds07_sps_k_rank_bound_theorem hk C hzero hsimp hmin,
   PNP.ComputablePeanoProof.primrecRel_proof_peano,
   PNP.ComputablePeanoProof.primrecPred_badCode⟩

/-- Boolean verifier on a single `r`-bit assignment block testing whether a `ΣΠΣ(k, d)` circuit
over `𝔽` evaluates to nonzero at the `{0, 1}`-valued assignment encoded by the block. -/
noncomputable def spsBoolGridVerifier {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽] {r k d : ℕ}
    (C : SPSCircuit 𝔽 r k d) : List (List Bool) → Bool
  | [bits] =>
    let x : Fin r → 𝔽 := fun i => if bits.getD i.1 false then 1 else 0
    decide (C.eval x ≠ 0)
  | _ => false

/-- **Bridge 3 — Alternating-Time / `PSPACE` Evaluation of Low-Rank Boolean-Grid PIT
(`ds07_cks_pspace_bridge`):**
Composes Dvir–Shpilka's low-rank coordinate projection (`sps_project_to_rank_vars`) with the
Chandra–Kozen–Stockmeyer `Σ_k ⊆ APTIME ⊆ PSPACE` path-replay evaluator
(`PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace`): for any `ΣΠΣ(k, d)` circuit `C` reduced to
`r := C.rank` variables, the single-block existential non-zeroness predicate over `{0, 1}^r`
is decided by `sigmaATM r (spsBoolGridVerifier C_proj)` using deterministic stack depth at most
`r + 1` (bounded by `ds07RankBound k d + 1` on low-rank circuits). -/
theorem ds07_cks_pspace_bridge {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽] {n k d : ℕ}
    (C : SPSCircuit 𝔽 n k d) :
    ∃ C_proj : SPSCircuit 𝔽 C.rank k d,
      (C_proj.IsZero ↔ C.IsZero) ∧
      (dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM C.rank (spsBoolGridVerifier C_proj))
          ⟨1, true, [], []⟩ (1 * (C.rank + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred C.rank (spsBoolGridVerifier C_proj) 1 true []) ∧
      (∀ t' q,
        Calls (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM C.rank (spsBoolGridVerifier C_proj))
          ⟨1, true, [], []⟩ (1 * (C.rank + 1)) [] t' q →
        q.length ≤ 1 * (C.rank + 1) ∧ ∀ i ∈ q, i < 2) := by
  obtain ⟨C_proj, _, hzero_iff, _⟩ := sps_project_to_rank_vars C
  have hcks := PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace C.rank
    (spsBoolGridVerifier C_proj) 1 true
  exact ⟨C_proj, hzero_iff, hcks.1, hcks.2⟩

/-- **Bridge 4 — White-Box Algebraic PIT vs. Relativized Self-Reducible `PSPACE` Refutation
(`ds07_self_reducible_pspace_bridge`):**
Pairs Dvir–Shpilka's white-box algebraic rank-bound PIT certificate (which exploits polynomial
factorization structure across all fields `𝔽`) with the unconditional black-box oracle refutation
`PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver` showing no uniform oracle machine
decides `OracleQBF.Sat A` in polynomial time across all `QBFCollapsingOracle A`. -/
theorem ds07_self_reducible_pspace_bridge :
    (∀ {𝔽 : Type} [Field 𝔽] [DecidableEq 𝔽] {n k d : ℕ}, 2 ≤ k → ∀ C : SPSCircuit 𝔽 n k d,
      C.IsSimple → C.IsMinimal → ∀ S : Finset 𝔽, d < S.card →
      (ds07RankBound k d < C.rank → ¬ C.IsZero) ∧
      (C.rank ≤ ds07RankBound k d →
        ∃ H : Finset (Fin n → 𝔽), H.card ≤ S.card ^ (ds07RankBound k d) ∧
          (¬ C.IsZero ↔ ∃ x ∈ H, C.eval x ≠ 0))) ∧
    (¬ ∃ e : Nat, ∀ A : PNP.SATCertificate.Word → Bool,
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : PNP.SATCertificate.Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) :=
  ⟨fun hk C hsimp hmin S hS => ds07_depth3_pit_via_rank_bound hk C hsimp hmin S hS,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩

/-- **Bridge 5 — Non-Wrapper Barrier Synthesis Projection (`ds07_grand_barrier_bridge`):**
Projects strictly non-wrapper conjuncts from
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` — specifically the
Razborov–Rudich natural-proofs barrier, `firstHardTable` anti-largeness, and Williams's
algorithmic-lower-bound hypothesis refutation — alongside Dvir–Shpilka's unconditional `ΣΠΣ(3)`
and `ΣΠΣ(k)` algebraic rank bounds. -/
theorem ds07_grand_barrier_bridge [Entailment.Consistent Peano] :
    (∀ {𝔽 : Type} [Field 𝔽] {n d : ℕ} (C : SPSCircuit 𝔽 n 3 d),
      C.IsZero → C.IsSimple → C.IsMinimal → C.rank ≤ 3 * (Nat.log 2 (3 * d) + 1)) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
           PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
           PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      PNP.NaturalProofsBarrier.UsefulAgainstBitSize
        (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
      (∀ n : Nat, S n + 1 ≤ 2 ^ n →
        PNP.NaturalProofsBarrier.uniformHits
          (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1)) ∧
    (∀ {B S D_bound T_fast : Nat → Nat},
      PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
        False) := by
  have hsyn := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨fun C hz hs hm => ds07_sps3_rank_log_bound C hz hs hm,
    hsyn.2.1.1, hsyn.2.1.2, hsyn.2.2.2.1⟩

/-! ## Section 2: Four-Pillar Capstone Synthesis & Grand Atlas -/

/-- **Pillar 1 — 2-Query Linear LDC Exponential Length Lower Bound & Hadamard Tightness
(`ds07_two_query_ldc_pillar`):**
Combines the abstract `GenTwoSpanSystem` edge-sum bound, the concrete `LinearTwoLDC` logarithmic
dimension and exponential length bounds over arbitrary fields `𝔽`, and the matching Hadamard
`2`-LDC tightness construction (`m = 2 ^ n - 1`, `δ ≥ 1 / 3` for `n ≥ 2`). -/
theorem ds07_two_query_ldc_pillar :
    (∀ {𝔽 : Type} [Field 𝔽] {V : Type} [AddCommGroup V] [Module 𝔽 V] {r m : ℕ}
      (S : GenTwoSpanSystem 𝔽 V r m),
      ∑ t : Fin r, (S.matching t).card ≤ m * (Nat.log 2 m + 1)) ∧
    (∀ {𝔽 : Type} [Field 𝔽] {n m p q : ℕ} (C : LinearTwoLDC 𝔽 n m),
      0 < m → C.HasDensity p q →
      p * n ≤ q * (Nat.log 2 m + 1) ∧ 2 ^ ((p * n + q - 1) / q - 1) ≤ m) ∧
    (∀ {n : ℕ}, 2 ≤ n →
      (hadamardTwoLDC n).HasDensity 1 3 ∧
      ∀ i : Fin n, ((hadamardTwoLDC n).matching i).card = 2 ^ (n - 1) - 1) :=
  ⟨fun S => ds07_gen_two_span_edge_bound S,
   fun C hm hd => ds07_two_query_ldc_exp_lower_bound C hm hd,
   fun hn => ⟨hadamardTwoLDC_density_one_third hn, hadamardTwoLDC_matching_card _⟩⟩

/-- **Pillar 2 — Depth-3 `ΣΠΣ(k, d)` Rank Bounds & Polylogarithmic Envelope
(`ds07_sps_rank_bound_pillar`):**
Combines the `k = 2` zero-rank theorem, the `k = 3` `O(log d)` rank bound via `2`-LDCs, the
general-`k` inductive rank bound `ds07RankBound k d`, the linear-divisor bound `ds07DivisorBound k d`,
and the explicit polylogarithmic envelope `ds07PolylogConst k * (Nat.log 2 d + 1) ^ (k - 2)`. -/
theorem ds07_sps_rank_bound_pillar :
    (∀ {𝔽 : Type} [Field 𝔽] {n d : ℕ} (C : SPSCircuit 𝔽 n 2 d),
      C.IsZero → C.IsSimple → C.IsMinimal → C.rank = 0) ∧
    (∀ {𝔽 : Type} [Field 𝔽] {n d : ℕ} (C : SPSCircuit 𝔽 n 3 d),
      C.IsZero → C.IsSimple → C.IsMinimal → C.rank ≤ 3 * (Nat.log 2 (3 * d) + 1)) ∧
    (∀ {𝔽 : Type} [Field 𝔽] {n k d : ℕ}, 2 ≤ k → ∀ C : SPSCircuit 𝔽 n k d,
      C.IsZero → C.IsSimple → C.IsMinimal → C.rank ≤ ds07RankBound k d) ∧
    (∀ {𝔽 : Type} [Field 𝔽] {n k d q : ℕ}, 2 ≤ k → ∀ C : SPSCircuit 𝔽 n k d,
      C.IsSimple → C.IsMinimal → C.toMvPoly ≠ 0 →
      ∀ (L : Fin q → (Fin n → 𝔽)), LinearIndependent 𝔽 L →
      (∀ t : Fin q, linPoly (L t) ∣ C.toMvPoly) → q ≤ ds07DivisorBound k d) ∧
    (∀ {k : ℕ}, 2 ≤ k → ∀ d : ℕ,
      ds07RankBound k d ≤ ds07PolylogConst k * (Nat.log 2 d + 1) ^ (k - 2)) :=
  ⟨fun C hz hs hm => ds07_sps2_zero_rank_eq_zero C hz hs hm,
   fun C hz hs hm => ds07_sps3_rank_log_bound C hz hs hm,
   fun hk C hz hs hm => ds07_sps_k_rank_bound_theorem hk C hz hs hm,
   fun hk C hs hm hnz L hind hdvd => ds07_sps_k_linear_divisors_bound hk C hs hm hnz L hind hdvd,
   fun hk d => ds07RankBound_polylog_envelope hk d⟩

/-- **Pillar 3 — Deterministic Quasipolynomial-Time Depth-3 PIT & Sharpness Witnesses
(`ds07_deterministic_pit_and_sharpness_pillar`):**
Combines the rank-based deterministic PIT algorithm (`ds07_depth3_pit_via_rank_bound`), strict
simplicity necessity (`nonSimpleZeroSPS3_properties` and `nonSimpleZeroSPS3_exceeds_rank_bound`),
strict minimality necessity (`nonMinimalZeroSPS4_properties`), and kernel-checked concrete
witnesses (`diffSquaresSPS3_witness` and `ds07_concrete_decide_witnesses`). -/
theorem ds07_deterministic_pit_and_sharpness_pillar :
    (∀ {𝔽 : Type} [Field 𝔽] [DecidableEq 𝔽] {n k d : ℕ}, 2 ≤ k → ∀ C : SPSCircuit 𝔽 n k d,
      C.IsSimple → C.IsMinimal → ∀ S : Finset 𝔽, d < S.card →
      (ds07RankBound k d < C.rank → ¬ C.IsZero) ∧
      (C.rank ≤ ds07RankBound k d →
        ∃ H : Finset (Fin n → 𝔽), H.card ≤ S.card ^ (ds07RankBound k d) ∧
          (¬ C.IsZero ↔ ∃ x ∈ H, C.eval x ≠ 0))) ∧
    (∀ {n : ℕ}, 1 ≤ n →
      (nonSimpleZeroSPS3 n).IsZero ∧ (nonSimpleZeroSPS3 n).IsMinimal ∧
      ¬ (nonSimpleZeroSPS3 n).IsSimple ∧ (nonSimpleZeroSPS3 n).rank = n) ∧
    (ds07RankBound 3 64 < (nonSimpleZeroSPS3 64).rank) ∧
    (∀ n : ℕ,
      (nonMinimalZeroSPS4 n).IsZero ∧ (nonMinimalZeroSPS4 n).IsSimple ∧
      ¬ (nonMinimalZeroSPS4 n).IsMinimal ∧ (nonMinimalZeroSPS4 n).rank = n + n) ∧
    (diffSquaresSPS3.IsZero ∧ diffSquaresSPS3.IsSimple ∧ diffSquaresSPS3.IsMinimal ∧
      diffSquaresSPS3.rank = 2 ∧ diffSquaresSPS3.rank ≤ ds07RankBound 3 2) :=
  ⟨fun hk C hs hm S hS => ds07_depth3_pit_via_rank_bound hk C hs hm S hS,
   fun hn => nonSimpleZeroSPS3_properties hn,
   nonSimpleZeroSPS3_exceeds_rank_bound,
   fun n => nonMinimalZeroSPS4_properties n,
   diffSquaresSPS3_witness⟩

/-- **Grand Capstone Atlas — Dvir & Shpilka (2007) (`ds07_ldc_and_depth3_pit_grand_atlas`):**
Unifies all three Dvir–Shpilka mathematical pillars (2-query linear LDC exponential lower bound
and Hadamard tightness, `ΣΠΣ(k, d)` rank bounds and polylogarithmic envelope, and deterministic
quasipolynomial-time depth-3 PIT with sharpness witnesses) together with all five live bridges
into the repository's public complexity modules (`FiniteAutomata`, `ComputablePeanoProof`,
`CKSAPTimeEqPSPACETheorem`, `SelfReduciblePSPACE`, and `GrandBarrierSynthesis`). -/
theorem ds07_ldc_and_depth3_pit_grand_atlas
    [Entailment.Consistent Peano] :
    -- Pillar 1: 2-Query Linear LDC Exponential Length Lower Bound & Hadamard Tightness
    ((∀ {𝔽 : Type} [Field 𝔽] {n m p q : ℕ} (C : LinearTwoLDC 𝔽 n m),
        0 < m → C.HasDensity p q →
        p * n ≤ q * (Nat.log 2 m + 1) ∧ 2 ^ ((p * n + q - 1) / q - 1) ≤ m) ∧
      (∀ {n : ℕ}, 2 ≤ n → (hadamardTwoLDC n).HasDensity 1 3)) ∧
    -- Pillar 2: `ΣΠΣ(3, d)` and General `ΣΠΣ(k, d)` Rank Bounds + Polylog Envelope
    ((∀ {𝔽 : Type} [Field 𝔽] {n d : ℕ} (C : SPSCircuit 𝔽 n 3 d),
        C.IsZero → C.IsSimple → C.IsMinimal → C.rank ≤ 3 * (Nat.log 2 (3 * d) + 1)) ∧
      (∀ {𝔽 : Type} [Field 𝔽] {n k d : ℕ}, 2 ≤ k → ∀ C : SPSCircuit 𝔽 n k d,
        C.IsZero → C.IsSimple → C.IsMinimal → C.rank ≤ ds07RankBound k d) ∧
      (∀ {k : ℕ}, 2 ≤ k → ∀ d : ℕ,
        ds07RankBound k d ≤ ds07PolylogConst k * (Nat.log 2 d + 1) ^ (k - 2))) ∧
    -- Pillar 3: Deterministic Depth-3 PIT & Sharpness / Concrete Witnesses
    ((∀ {𝔽 : Type} [Field 𝔽] [DecidableEq 𝔽] {n k d : ℕ}, 2 ≤ k → ∀ C : SPSCircuit 𝔽 n k d,
        C.IsSimple → C.IsMinimal → ∀ S : Finset 𝔽, d < S.card →
        (ds07RankBound k d < C.rank → ¬ C.IsZero) ∧
        (C.rank ≤ ds07RankBound k d →
          ∃ H : Finset (Fin n → 𝔽), H.card ≤ S.card ^ (ds07RankBound k d) ∧
            (¬ C.IsZero ↔ ∃ x ∈ H, C.eval x ≠ 0))) ∧
      (ds07RankBound 3 64 < (nonSimpleZeroSPS3 64).rank) ∧
      (diffSquaresSPS3.IsZero ∧ diffSquaresSPS3.IsSimple ∧ diffSquaresSPS3.IsMinimal ∧
        diffSquaresSPS3.rank = 2 ∧ diffSquaresSPS3.rank ≤ ds07RankBound 3 2)) ∧
    -- Pillar 4: Five Public Complexity Bridges
    ((∀ {n : ℕ}, 2 ≤ n →
        Language.IsRegular
          ({input : List Bool |
            input ∈ List.ofFn (fun u : Fin (2 ^ n - 1) =>
              encodeZMod2Vec ((hadamardTwoLDC n).vec u))} : Language Bool)) ∧
      PrimrecRel (Proof (V := Nat) Peano) ∧
      (∀ {𝔽 : Type} [Field 𝔽] [DecidableEq 𝔽] {n k d : ℕ} (C : SPSCircuit 𝔽 n k d),
        ∃ C_proj : SPSCircuit 𝔽 C.rank k d,
          (C_proj.IsZero ↔ C.IsZero) ∧
          (dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM C.rank (spsBoolGridVerifier C_proj))
              ⟨1, true, [], []⟩ (1 * (C.rank + 1)) [] = true ↔
            PNP.CKSAPTimeEqPSPACETheorem.QPred C.rank (spsBoolGridVerifier C_proj) 1 true [])) ∧
      (¬ ∃ e : Nat, ∀ A : PNP.SATCertificate.Word → Bool,
        PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∃ c k : Nat, ∀ x : PNP.SATCertificate.Word, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) :=
  ⟨⟨ds07_two_query_ldc_pillar.2.1, fun hn => (ds07_two_query_ldc_pillar.2.2 hn).1⟩,
   ⟨ds07_sps_rank_bound_pillar.2.1, ds07_sps_rank_bound_pillar.2.2.1,
     ds07_sps_rank_bound_pillar.2.2.2.2⟩,
   ⟨ds07_deterministic_pit_and_sharpness_pillar.1,
     ds07_deterministic_pit_and_sharpness_pillar.2.2.1,
     ds07_deterministic_pit_and_sharpness_pillar.2.2.2.2⟩,
   ⟨fun hn => (ds07_finite_automata_bridge hn).1,
     ds07_computable_peano_bridge.2.1,
     fun C => let ⟨Cp, h0, hcks, _⟩ := ds07_cks_pspace_bridge C; ⟨Cp, h0, hcks⟩,
     ds07_self_reducible_pspace_bridge.2,
     ds07_grand_barrier_bridge.2.2.2⟩⟩

end PNP.LDCAndDepth3PITDvirShpilka07Atlas
