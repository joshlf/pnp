/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Fortnow87PZKInCoAMAndCollapseTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Fortnow (1987) Perfect Zero-Knowledge Atlas: Five Bridges and Grand Synthesis

This module connects the formalization of Lance Fortnow, *"The complexity of perfect
zero-knowledge"*, *Proceedings of the 19th Annual ACM Symposium on Theory of Computing (STOC '87)*,
pp. 204–209 (1987), `doi:10.1145/28395.28418`, to five existing modules of this library and
collects the flagship theorems in one statement.

## Underlying modules

1. `PNP.Fortnow87PZKSimulatorCore`: finite-coin `k`-round interactive proofs with exact rational
   acceptance probabilities, Perfect Zero-Knowledge simulators (`InPZK_k_params`, `InPZK`),
   concrete `AM` / `co-AM` / `Σ_k^P` / `Π_k^P` classes over certified `CorePolyTimeFn` verifiers,
   and Carter–Wegman affine hashing with exact second-moment bounds.
2. `PNP.Fortnow87EntropyCollisionBoundCore`: the simulator-derived prover `simProver`, its exact
   agreement with the honest prover on YES-instances, the soundness-forced divergence on
   NO-instances, the public-coin collision-count gap, and the general entropy-difference identity.
3. `PNP.Fortnow87PZKInCoAMAndCollapseTheorem`: the Goldwasser–Sipser set lower-bound protocol,
   `PZK ⊆ AM ∩ co-AM` for 1-round public-coin protocols, Lautemann's `co-AM ⊆ Σ_2^P`, the
   Boppana–Håstad–Zachos collapse, and sharpness witnesses.

## Bridges

1. **`PNP.FiniteAutomata` (Section 1).** For every 1-round simulator and input, the simulator coin
   words yielding accepting verifier-consistent views compile to an explicit `DFA` (`accCoinDFA`);
   its executable run counts exactly `|accSet|`, the quantity driving the abort/reject sampling
   test of the `co-AM` protocol (`fortnow87_finite_automata_bridge`).
2. **`PNP.ComputablePeanoProof` (Section 2).** The bounded Peano proof language
   `peanoProofBoundedLang φ` is in `PClass`, hence has a (trivial) 1-round public-coin Perfect
   Zero-Knowledge proof and lies in `AM ∩ co-AM ∩ Σ_2^P ∩ Π_2^P` through the flagship theorems
   (`fortnow87_peano_proof_bridge`).
3. **`PNP.CKSAPTimeEqPSPACETheorem` (Section 3).** Every language with a 1-round public-coin
   Perfect Zero-Knowledge proof compiles, through `co-AM ⊆ Σ_2^P`, to the two-block alternating
   machine `sigmaATM` and its space-bounded path-replay evaluator (`fortnow87_cks_sigmaATM_bridge`).
4. **`PNP.SelfReduciblePSPACE` (Section 4).** The quantified Boolean formula language `qbfWord`
   passes the local self-reduction tests, and if it had a 1-round public-coin Perfect
   Zero-Knowledge proof it would lie in `AM ∩ co-AM ∩ Σ_2^P ∩ Π_2^P`
   (`fortnow87_self_reducible_qbf_bridge`).
5. **`PNP.GrandBarrierSynthesis` (Section 5).** `fortnow87_grand_barrier_atlas_synthesis` unites the
   flagship theorems with unconditional separations and barrier results of the library.

## Scope Notes

- **Protocol model.** Verifiers, provers, and simulators are finite-coin objects: a
  `RoundVerifier k` has polynomially many coins and certified `CorePolyTimeFn` message and decision
  functions, a `RoundProver` is an arbitrary family of exact rational transition probabilities,
  and a `PZKSimulator` is a certified polynomial-time function of the input and a coin tape whose
  output is either an abort or a full verifier view `(coins, messages, replies)`. Zero-knowledge is
  *honest-verifier* and *perfect*: conditioned on not aborting (abort probability `≤ 1/2`), the
  simulated view distribution equals the real one as exact rationals on every YES-instance. The
  number of rounds `k` is a constant of the protocol, not a function of the input length.
- **What `PZK ⊆ co-AM` covers.** The membership theorem `fortnow87_pzk_subset_coAM_publicCoin` is
  proved for 1-round (2-message) *public-coin* protocols (`InPublicCoinPZK`: the verifier's message
  is its coin tape, completeness `≥ 2/3`, soundness error `≤ 2^(-13)`). Soundness is not amplified
  inside this class, so the small soundness error is a hypothesis. For general `k`-round
  private-coin protocols with soundness error `≤ 2^(-36)` only the entropy-difference dichotomy
  `fortnow87_pzk_entropy_difference_gap` is proved; turning it into an `AM` protocol requires set
  *upper*-bound protocols and the Goldwasser–Sipser private-to-public coin transformation, which
  are not mechanized. Accordingly the collapse theorem `fortnow87_np_in_pzk_implies_ph_collapse`
  assumes 1-round public-coin proofs for `NP`; its `NP ⊆ co-AM → PH = Σ_2^P` core
  (`fortnow87_np_in_coAM_implies_ph_collapse`) is unconditional.
- **Machine model.** Polynomial time is `CorePolyTimeFn`, which is proved equivalent to clocked
  binary-machine polynomial time (`pClass_iff_inBM_P`). The polynomial hierarchy levels use
  exact-length witnesses bounded by syntactic polynomials `PolyExpr`.
- **Open problems.** No unrelativized separation is claimed; whether `NP ⊆ PZK` and whether the
  quantified Boolean formula language has zero-knowledge proofs of the above restricted form
  appear only as hypotheses.
-/

set_option autoImplicit false

namespace PNP.PerfectZeroKnowledgeFortnow87Atlas

open PNP.HeytingRefutationLattice (pairWord pairWord_length)
open PNP.HeytingFPBinaryBridge (CorePolyTimeFn core_id core_const)
open PNP.OgiwaraWatanabePeqNPTheorem (unaryWord unaryWord_length unaryLeW unaryLeW_eq core_unaryLeW)
open PNP.Fortnow87PZKSimulatorCore
open PNP.Fortnow87EntropyCollisionBoundCore
open PNP.Fortnow87PZKInCoAMAndCollapseTheorem

/-! ## Section 1: Bridge to `PNP.FiniteAutomata` -/

/-- The list of all `s`-bit coin words, enumerated through `wordOfFin`. -/
def coinWords (s : Nat) : List Word :=
  (List.finRange (2 ^ s)).map (wordOfFin s)

/-- A word belongs to `coinWords s` exactly when it has length `s`. -/
theorem mem_coinWords (s : Nat) (w : Word) : w ∈ coinWords s ↔ w.length = s := by
  simp only [coinWords, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact wordOfFin_length s i
  · intro h
    exact ⟨finOfWord s w h, wordOfFin_finOfWord s w h⟩

/-- The simulator coin words on input `x` whose raw output is a verifier-consistent accepting view. -/
def accCoinWords {V : RoundVerifier 1} (S : PZKSimulator V) (x : Word) : List Word :=
  (coinWords (S.simCoinLen.eval x.length)).filter (fun ρW => accWord V x (S.simRaw x ρW))

/-- The explicit product-union `DFA` recognizing the accepting simulator coin words on input `x`,
compiled by `PNP.FiniteAutomata.compile`. -/
def accCoinDFA {V : RoundVerifier 1} (S : PZKSimulator V) (x : Word) :
    DFA Bool (PNP.FiniteAutomata.ListState (accCoinWords S x)) :=
  PNP.FiniteAutomata.compile (accCoinWords S x)

/-- Membership in `accCoinWords` is exactly being the coin word of an element of `accSet`. -/
theorem mem_accCoinWords {V : RoundVerifier 1} (S : PZKSimulator V) (x w : Word) :
    w ∈ accCoinWords S x ↔ ∃ ρ ∈ accSet S x, w = wordOfFin (S.simCoinLen.eval x.length) ρ := by
  simp only [accCoinWords, List.mem_filter, mem_coinWords]
  constructor
  · rintro ⟨hlen, hacc⟩
    refine ⟨finOfWord _ w hlen, ?_, (wordOfFin_finOfWord _ w hlen).symm⟩
    rw [← accWord_simRaw, wordOfFin_finOfWord]
    exact hacc
  · rintro ⟨ρ, hρ, rfl⟩
    exact ⟨wordOfFin_length _ ρ, (accWord_simRaw S x ρ).mpr hρ⟩

/-- The accepting-coin automaton accepts exactly the coin words of `accSet S x`. -/
theorem accCoinDFA_accepts_iff {V : RoundVerifier 1} (S : PZKSimulator V) (x w : Word) :
    w ∈ (accCoinDFA S x).accepts ↔
      ∃ ρ ∈ accSet S x, w = wordOfFin (S.simCoinLen.eval x.length) ρ := by
  unfold accCoinDFA
  rw [PNP.FiniteAutomata.compile_accepts]
  exact mem_accCoinWords S x w

/-- The executable run of the compiled automaton accepts exactly `|accSet S x|` coin indices. -/
theorem card_decideWord_accCoinWords {V : RoundVerifier 1} (S : PZKSimulator V) (x : Word) :
    (Finset.univ.filter (fun ρ : Fin (2 ^ S.simCoinLen.eval x.length) =>
      PNP.FiniteAutomata.decideWord (accCoinWords S x)
        (wordOfFin (S.simCoinLen.eval x.length) ρ) = true)).card = (accSet S x).card := by
  congr 1
  ext ρ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, PNP.FiniteAutomata.decideWord_iff,
    mem_accCoinWords]
  constructor
  · rintro ⟨ρ', hρ', heq⟩
    rw [wordOfFin_injective _ heq]
    exact hρ'
  · intro hρ
    exact ⟨ρ, hρ, rfl⟩

/-- **Bridge 1 Summary (`PNP.FiniteAutomata`).** For every 1-round simulator `S` and input `x`:
the compiled automaton `accCoinDFA S x` accepts exactly the coin words of `accSet S x`; the
accepting-coin language is regular; the executable automaton run counts exactly `|accSet S x|`;
and whenever `S` matches an honest prover `P` on `x`, that count is at least an `acceptProb P x`
fraction of the non-aborting coins (the completeness half of the abort/reject sampling test). -/
theorem fortnow87_finite_automata_bridge {V : RoundVerifier 1} (S : PZKSimulator V) (x : Word) :
    (∀ w : Word, w ∈ (accCoinDFA S x).accepts ↔
      ∃ ρ ∈ accSet S x, w = wordOfFin (S.simCoinLen.eval x.length) ρ) ∧
    Language.IsRegular ({w : Word | w ∈ accCoinWords S x} : Language Bool) ∧
    (Finset.univ.filter (fun ρ : Fin (2 ^ S.simCoinLen.eval x.length) =>
      PNP.FiniteAutomata.decideWord (accCoinWords S x)
        (wordOfFin (S.simCoinLen.eval x.length) ρ) = true)).card = (accSet S x).card ∧
    (∀ P : RoundProver V, (1 : ℚ) / 2 ≤ nonAbortFrac S x →
      (∀ r aVec bVec, simCondProb S x r aVec bVec = realProb P x r aVec bVec) →
      ((nonAbortSet S x).card : ℚ) * acceptProb P x ≤
        ((Finset.univ.filter (fun ρ : Fin (2 ^ S.simCoinLen.eval x.length) =>
          PNP.FiniteAutomata.decideWord (accCoinWords S x)
            (wordOfFin (S.simCoinLen.eval x.length) ρ) = true)).card : ℚ)) := by
  refine ⟨accCoinDFA_accepts_iff S x, PNP.FiniteAutomata.list_language_regular (accCoinWords S x),
    card_decideWord_accCoinWords S x, fun P hNA hMatch => ?_⟩
  rw [card_decideWord_accCoinWords]
  exact card_accSet_ge_on_yes hNA hMatch

/-- **Kernel-checked accepting-coin automaton run.** For the concrete 3-coin simulator
`demoSimulator` on the YES-input `[true]`, the compiled automaton accepts the coin word `000`
(a non-aborting accepting run) and rejects the coin word `100` (an aborting run). -/
theorem witness_accCoinDFA :
    PNP.FiniteAutomata.decideWord (accCoinWords demoSimulator [true]) [false, false, false] = true ∧
      PNP.FiniteAutomata.decideWord (accCoinWords demoSimulator [true]) [true, false, false] =
        false := by
  decide

/-! ## Section 2: Bridge to `PNP.ComputablePeanoProof` -/

/-- Length-bounded Peano proof language for the sentence code `φ`: accepts `w` when some Peano
proof code `d ≤ |w|` is accepted by `ComputablePeanoProof.checkProofPeanoNat d φ`. -/
def peanoProofBoundedLang (φ : Nat) : Lang :=
  fun w => (List.range (w.length + 1)).any fun d =>
    PNP.ComputablePeanoProof.checkProofPeanoNat d φ

/-- Membership in `peanoProofBoundedLang φ` holds exactly when a Peano proof of `φ` with code at
most `|w|` exists. -/
theorem peanoProofBoundedLang_iff (φ : Nat) (w : Word) :
    peanoProofBoundedLang φ w = true ↔
      ∃ d ≤ w.length,
        FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano d φ := by
  simp only [peanoProofBoundedLang, List.any_eq_true, List.mem_range, Nat.lt_succ_iff,
    PNP.ComputablePeanoProof.checkProofPeanoNat_iff]

/-- Every bounded Peano proof language is in `PClass`: if `φ` is provable with least proof code
`d₁`, the language is `{w | d₁ ≤ |w|}`; otherwise it is empty. The case distinction is classical. -/
theorem peanoProofBoundedLang_pClass (φ : Nat) : PClass (peanoProofBoundedLang φ) := by
  classical
  by_cases hprov : ∃ d₀ : Nat,
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano d₀ φ
  · have hcore : CorePolyTimeFn (fun w : Word => [unaryLeW (unaryWord (Nat.find hprov)) w]) :=
      core_unaryLeW (core_const _) core_id
    refine hcore.of_eq fun w => ?_
    rw [unaryLeW_eq, unaryWord_length]
    congr 1
    apply Bool.eq_iff_iff.mpr
    rw [peanoProofBoundedLang_iff, decide_eq_true_eq]
    exact ⟨fun h => ⟨Nat.find hprov, h, Nat.find_spec hprov⟩,
      fun ⟨d, hd, hpf⟩ => (Nat.find_min' hprov hpf).trans hd⟩
  · refine (core_const [false]).of_eq fun w => ?_
    congr 1
    symm
    rw [Bool.eq_false_iff]
    intro h
    obtain ⟨d, _, hd⟩ := (peanoProofBoundedLang_iff φ w).mp h
    exact hprov ⟨d, hd⟩

/-- **Bridge 2 Summary (`PNP.ComputablePeanoProof`).** Every bounded Peano proof language is
characterized by bounded provability, lies in `PClass`, therefore has a 1-round public-coin Perfect
Zero-Knowledge proof and lies in `AM ∩ co-AM ∩ Σ_2^P ∩ Π_2^P` by the flagship theorems, and the
underlying proof predicate is primitive recursive
(`ComputablePeanoProof.primrecPred_proof_peano`). -/
theorem fortnow87_peano_proof_bridge :
    (∀ (φ : Nat) (w : Word),
      peanoProofBoundedLang φ w = true ↔
        ∃ d ≤ w.length,
          FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano d φ) ∧
    (∀ φ : Nat,
      PClass (peanoProofBoundedLang φ) ∧ InPublicCoinPZK (peanoProofBoundedLang φ) ∧
      InAM (peanoProofBoundedLang φ) ∧ InCoAM (peanoProofBoundedLang φ) ∧
      InSigma2 (peanoProofBoundedLang φ) ∧ InPi2 (peanoProofBoundedLang φ)) ∧
    PrimrecPred (fun p : Nat × Nat =>
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano p.1 p.2) :=
  ⟨peanoProofBoundedLang_iff,
   fun φ =>
     let hP := peanoProofBoundedLang_pClass φ
     let hZ := pClass_subset_inPublicCoinPZK hP
     let hAC := fortnow87_pzk_subset_am_inter_coAM_publicCoin hZ
     let hSP := fortnow87_pzk_subset_sigma2_inter_pi2_publicCoin hZ
     ⟨hP, hZ, hAC.1, hAC.2, hSP.1, hSP.2⟩,
   PNP.ComputablePeanoProof.primrecPred_proof_peano⟩

/-! ## Section 3: Bridge to `PNP.CKSAPTimeEqPSPACETheorem` -/

/-- Two-block verifier translating a `Σ_2^P` matrix `A` at input `x`, with exact witness lengths
`m₁` and `m₂`, into the `List (List Bool) → Bool` interface of `CKSAPTimeEqPSPACETheorem.QPred` and
`sigmaATM`: each fixed-width block is truncated to its witness length. -/
def sigma2BlockVerifier (A : Lang) (x : Word) (m₁ m₂ : Nat) : List (List Bool) → Bool
  | [blockY, blockZ] => A (pairWord (pairWord x (blockY.take m₁)) (blockZ.take m₂))
  | _ => false

/-- The `∃ w ∀ u` condition of a `Σ_2^P` matrix over exact-length words is exactly the two-block
quantifier predicate `QPred` of the fixed-width verifier. -/
theorem sigma2_iff_cks_QPred (A : Lang) (x : Word) (m₁ m₂ : Nat) :
    (∃ w : Word, w.length = m₁ ∧
      ∀ u : Word, u.length = m₂ → A (pairWord (pairWord x w) u) = true) ↔
      PNP.CKSAPTimeEqPSPACETheorem.QPred (max m₁ m₂) (sigma2BlockVerifier A x m₁ m₂)
        2 true [] := by
  simp only [PNP.CKSAPTimeEqPSPACETheorem.QPred, List.nil_append, List.cons_append,
    sigma2BlockVerifier]
  constructor
  · rintro ⟨w, hw, hall⟩
    refine ⟨w ++ List.replicate (max m₁ m₂ - m₁) false, ?_, fun bZ hbZ => ?_⟩
    · rw [List.length_append, List.length_replicate, hw]; omega
    · rw [List.take_left' hw]
      refine hall _ ?_
      rw [List.length_take, hbZ]; omega
  · rintro ⟨bY, hbY, hall⟩
    refine ⟨bY.take m₁, ?_, fun u hu => ?_⟩
    · rw [List.length_take, hbY]; omega
    · have h := hall (u ++ List.replicate (max m₁ m₂ - m₂) false) (by
        rw [List.length_append, List.length_replicate, hu]; omega)
      rwa [List.take_left' hu] at h

/-- Normal form of a concrete `Σ_2^P` language: one polynomial-length existential witness followed
by one polynomial-length universal witness and a `PClass` matrix. -/
theorem inSigma2_normal_form {L : Lang} (hL : InSigma2 L) :
    ∃ (m m' : PolyExpr) (A : Lang), PClass A ∧ ∀ x : Word,
      L x = true ↔ ∃ w : Word, w.length = m.eval x.length ∧
        ∀ u : Word, u.length = m'.eval (2 * x.length + m.eval x.length + 1) →
          A (pairWord (pairWord x w) u) = true := by
  obtain ⟨m, B, ⟨m', A, hA, hB⟩, hLB⟩ := hL
  refine ⟨m, m', A, hA, fun x => ?_⟩
  rw [hLB x]
  constructor
  · rintro ⟨w, hw, hBw⟩
    refine ⟨w, hw, fun u hu => (hB _).mp hBw u ?_⟩
    rw [pairWord_length, hw]; exact hu
  · rintro ⟨w, hw, hall⟩
    refine ⟨w, hw, (hB _).mpr fun u hu => hall u ?_⟩
    rw [pairWord_length, hw] at hu; exact hu

/-- **Bridge 3 Summary (`PNP.CKSAPTimeEqPSPACETheorem`).** Every language with a 1-round
public-coin Perfect Zero-Knowledge proof compiles pointwise, through `PZK ⊆ co-AM ⊆ Σ_2^P`, to the
alternating machine `sigmaATM` with two quantifier blocks of width `W = max m₁ m₂` at depth
`2 * (W + 1)`, and to the path-replay evaluator `dfsEval` whose stack depth is bounded by
`2 * (W + 1)`. -/
theorem fortnow87_cks_sigmaATM_bridge {L : Lang} (hL : InPublicCoinPZK L) :
    ∃ (m m' : PolyExpr) (A : Lang), PClass A ∧ ∀ x : Word,
      let m₁ := m.eval x.length
      let m₂ := m'.eval (2 * x.length + m₁ + 1)
      let M := PNP.CKSAPTimeEqPSPACETheorem.sigmaATM (max m₁ m₂) (sigma2BlockVerifier A x m₁ m₂)
      (L x = true ↔ M.eval (2 * (max m₁ m₂ + 1)) ⟨2, true, [], []⟩ = true) ∧
      (L x = true ↔
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval M ⟨2, true, [], []⟩ (2 * (max m₁ m₂ + 1)) [] =
          true) ∧
      (∀ t' q,
        PNP.CKSAlternatingTimeVsSpaceCore.Calls M ⟨2, true, [], []⟩ (2 * (max m₁ m₂ + 1)) [] t' q →
          q.length ≤ 2 * (max m₁ m₂ + 1) ∧ ∀ i ∈ q, i < 2) := by
  obtain ⟨m, m', A, hA, hnf⟩ :=
    inSigma2_normal_form (fortnow87_pzk_subset_sigma2_inter_pi2_publicCoin hL).1
  refine ⟨m, m', A, hA, fun x => ?_⟩
  intro m₁ m₂ M
  have hQ : L x = true ↔
      PNP.CKSAPTimeEqPSPACETheorem.QPred (max m₁ m₂) (sigma2BlockVerifier A x m₁ m₂) 2 true [] :=
    (hnf x).trans (sigma2_iff_cks_QPred A x m₁ m₂)
  have hATM := PNP.CKSAPTimeEqPSPACETheorem.sigmaATM_eval (max m₁ m₂)
    (sigma2BlockVerifier A x m₁ m₂) 2 true []
  have hDS := PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace (max m₁ m₂)
    (sigma2BlockVerifier A x m₁ m₂) 2 true
  exact ⟨hQ.trans hATM.symm, hQ.trans hDS.1.symm, hDS.2⟩

/-! ## Section 4: Bridge to `PNP.SelfReduciblePSPACE` -/

/-- **Bridge 4 Summary (`PNP.SelfReduciblePSPACE`).** (1) A language passes all local
self-reduction tests for quantified Boolean formulas exactly when it agrees with `evalQBF` on
every encoded instance; (2) the language `qbfWord` itself passes all of them; (3) restriction of
the leading variable strictly shortens the encoding; and (4) if `qbfWord` had a 1-round
public-coin Perfect Zero-Knowledge proof, Fortnow's theorem and its `AM` companion would place it
in `AM ∩ co-AM ∩ Σ_2^P ∩ Π_2^P`. -/
theorem fortnow87_self_reducible_qbf_bridge :
    (∀ A : Lang,
      (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        PNP.SelfReduciblePSPACE.qbfLocalTest
          (fun qs' f' => some (A (PNP.SelfReduciblePSPACE.encodeQBF qs' f'))) qs f = true) ↔
      (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        A (PNP.SelfReduciblePSPACE.encodeQBF qs f) = PNP.SelfReduciblePSPACE.evalQBF qs f)) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.SelfReduciblePSPACE.qbfLocalTest
        (fun qs' f' => some (PNP.SelfReduciblePSPACE.qbfWord
          (PNP.SelfReduciblePSPACE.encodeQBF qs' f'))) qs f = true) ∧
    (∀ (q : Bool) (qs : List Bool) (f : PNP.FiniteSearch.Formula (q :: qs).length) (b : Bool),
      (PNP.SelfReduciblePSPACE.encodeQBF qs (f.restrict b)).length <
        (PNP.SelfReduciblePSPACE.encodeQBF (q :: qs) f).length) ∧
    (InPublicCoinPZK PNP.SelfReduciblePSPACE.qbfWord →
      InAM PNP.SelfReduciblePSPACE.qbfWord ∧ InCoAM PNP.SelfReduciblePSPACE.qbfWord ∧
      InSigma2 PNP.SelfReduciblePSPACE.qbfWord ∧ InPi2 PNP.SelfReduciblePSPACE.qbfWord) := by
  have hiff : ∀ A : Lang,
      (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        PNP.SelfReduciblePSPACE.qbfLocalTest
          (fun qs' f' => some (A (PNP.SelfReduciblePSPACE.encodeQBF qs' f'))) qs f = true) ↔
      (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        A (PNP.SelfReduciblePSPACE.encodeQBF qs f) = PNP.SelfReduciblePSPACE.evalQBF qs f) := by
    intro A
    rw [PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct]
    exact ⟨fun h qs f => Option.some.inj (h qs f), fun h qs f => congrArg some (h qs f)⟩
  exact ⟨hiff,
    (hiff PNP.SelfReduciblePSPACE.qbfWord).mpr
      (fun qs f => PNP.SelfReduciblePSPACE.qbfWord_encode_eq_evalQBF qs f),
    fun q qs f b => PNP.SelfReduciblePSPACE.encodeQBF_restrict_length_lt q qs f b,
    fun hZ =>
      let hAC := fortnow87_pzk_subset_am_inter_coAM_publicCoin hZ
      let hSP := fortnow87_pzk_subset_sigma2_inter_pi2_publicCoin hZ
      ⟨hAC.1, hAC.2, hSP.1, hSP.2⟩⟩

/-! ## Section 5: Bridge to `PNP.GrandBarrierSynthesis` and Grand Atlas Synthesis -/

/-- **Grand Fortnow (1987) × Complexity-Barrier Atlas Synthesis.** Collects the flagship theorems
of this formalization — the simulator-derived prover on YES-instances, the collision and
entropy-difference gaps, the Goldwasser–Sipser set lower-bound protocol, `PZK ⊆ AM ∩ co-AM` for
1-round public-coin protocols, `co-AM ⊆ Σ_2^P`, the `PH` collapse, and the sharpness results —
together with unconditional separations and barrier theorems of `PNP.GrandBarrierSynthesis`. -/
theorem fortnow87_grand_barrier_atlas_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Simulator-derived prover: exact acceptance probability on matching YES-instances:
    (∀ {k : Nat} {V : RoundVerifier k} {P : RoundProver V} {S : PZKSimulator V} {x : Word},
      (1 : ℚ) / 2 ≤ nonAbortFrac S x →
      (∀ r aVec bVec, simCondProb S x r aVec bVec = realProb P x r aVec bVec) →
      acceptProb (simProver S) x = acceptProb P x) ∧
    -- (2) Carter–Wegman set-size gap and the Goldwasser–Sipser lower-bound protocol:
    ((∀ {m ℓ : Nat} (T : Finset (Fin m → Bool)) (y : Fin ℓ → Bool),
        (2 ^ ℓ ≤ T.card → (1 : ℚ) / 2 ≤ affineHashHitProb T y) ∧
        (4 * T.card ≤ 2 ^ ℓ → affineHashHitProb T y ≤ (1 : ℚ) / 4)) ∧
      (∀ (n ℓ : PolyExpr) {T : Lang}, PClass T →
        ∃ (r m : PolyExpr) (V : Lang), PClass V ∧ ∀ (x : Word) (cnt : Nat),
          (Finset.univ.filter (fun i : Fin (2 ^ n.eval x.length) =>
            T (pairWord x (wordOfFin (n.eval x.length) i)) = true)).card = cnt →
          let R : Word → Word → Bool := fun u c =>
            decide (∃ i : Fin (2 ^ m.eval u.length),
              V (pairWord (pairWord u c) (wordOfFin (m.eval u.length) i)) = true)
          (cnt : ℚ) / ((2 ^ ℓ.eval x.length : ℚ) + (cnt : ℚ)) ≤
            acceptFrac R x (r.eval x.length) ∧
          acceptFrac R x (r.eval x.length) ≤ (cnt : ℚ) / (2 ^ ℓ.eval x.length : ℚ))) ∧
    -- (3) Flagship 1: 1-round public-coin `PZK ⊆ AM ∩ co-AM ⊆ Σ_2^P ∩ Π_2^P`, and the general
    -- `k`-round entropy-difference dichotomy:
    ((∀ L : Lang, InPublicCoinPZK L → InAM L ∧ InCoAM L ∧ InSigma2 L ∧ InPi2 L) ∧
      (∀ {k : Nat} {c : ℚ} {L : Lang}, InPZK_k_params k c ((1 : ℚ) / 2 ^ 36) L →
        ∃ (V : RoundVerifier k) (S : PZKSimulator V), ∀ x : Word,
          (L x = true → shannonEntropy (samplerX S x) = shannonEntropy (samplerY S x)) ∧
          (L x = false → consistentFrac S x < (1 : ℚ) / 4 ∨ (1 : ℚ) / 8 < badConsistentFrac S x ∨
            (4 : ℝ) ≤ shannonEntropy (samplerX S x) - shannonEntropy (samplerY S x)))) ∧
    -- (4) Flagship 2: `co-AM ⊆ Σ_2^P`, `AM ⊆ Π_2^P`, and the `PH` collapse:
    ((∀ L : Lang, InCoAM L → InSigma2 L) ∧
      (∀ L : Lang, InAM L → InPi2 L) ∧
      ((∀ L : Lang, InNP L → InCoAM L) →
        (∀ L : Lang, InPH L ↔ InSigma2 L) ∧ (∀ L : Lang, InSigma2 L ↔ InPi2 L)) ∧
      ((∀ L : Lang, InNP L → InPublicCoinPZK L) →
        (∀ L : Lang, InPH L ↔ InSigma2 L) ∧ (∀ L : Lang, InSigma2 L ↔ InPi2 L))) ∧
    -- (5) Flagship 3: sharpness (soundness necessity, non-vacuity) and kernel-checked witnesses:
    ((∀ L : Lang, InPublicCoinPZK_params 1 1 L) ∧
      (∀ L : Lang, PClass L → InPublicCoinPZK L) ∧
      (simCollisionSet demoSimulator [true]).card = 4 ∧
      (simCollisionSet demoSimulator [false]).card = 16) ∧
    -- (6) Bridges: regular accepting-coin languages, bounded Peano proofs, and `qbfWord`:
    ((∀ {V : RoundVerifier 1} (S : PZKSimulator V) (x : Word),
        Language.IsRegular ({w : Word | w ∈ accCoinWords S x} : Language Bool)) ∧
      (∀ φ : Nat, InPublicCoinPZK (peanoProofBoundedLang φ) ∧ InCoAM (peanoProofBoundedLang φ)) ∧
      (InPublicCoinPZK PNP.SelfReduciblePSPACE.qbfWord →
        InSigma2 PNP.SelfReduciblePSPACE.qbfWord ∧ InPi2 PNP.SelfReduciblePSPACE.qbfWord)) ∧
    -- (7) `GrandBarrierSynthesis`: unconditional separation, relativization, natural proofs:
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
        ¬ PNP.OracleCounterexample.RelativizedQ1 ∧
        ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
        ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
        ¬ PNP.OracleCounterexample.RelativizedQ4) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))) := by
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have h4b := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  have hdemo := demo_pzk_concrete_decide_witness
  exact ⟨fun hNA hMatch => simProver_acceptProb_eq_on_yes hNA hMatch,
    ⟨fun T y => affineHash_set_size_gap T y, fun n ℓ _ hT => set_lower_bound_am n ℓ hT⟩,
    ⟨fun _ hZ =>
        let hAC := fortnow87_pzk_subset_am_inter_coAM_publicCoin hZ
        let hSP := fortnow87_pzk_subset_sigma2_inter_pi2_publicCoin hZ
        ⟨hAC.1, hAC.2, hSP.1, hSP.2⟩,
      fun hL => fortnow87_pzk_entropy_difference_gap hL⟩,
    ⟨fun _ h => fortnow87_coAM_subset_sigma2 h,
      fun _ h => fortnow87_am_subset_pi2 h,
      fortnow87_np_in_coAM_implies_ph_collapse,
      fortnow87_np_in_pzk_implies_ph_collapse⟩,
    ⟨fun L => (soundness_one_pzk_trivial_sharpness L).1,
      fun _ hP => pClass_subset_inPublicCoinPZK hP,
      hdemo.2.2.2.2.2.1, hdemo.2.2.2.2.2.2.1⟩,
    ⟨fun S x => PNP.FiniteAutomata.list_language_regular (accCoinWords S x),
      fun φ => ⟨(fortnow87_peano_proof_bridge.2.1 φ).2.1, (fortnow87_peano_proof_bridge.2.1 φ).2.2.2.1⟩,
      fun hZ => fortnow87_pzk_subset_sigma2_inter_pi2_publicCoin hZ⟩,
    ⟨hcf.2.1,
      ⟨h4b.1.1.1, h4b.1.1.2.1, h4b.1.1.2.2.1, h4b.1.1.2.2.2.1, h4b.1.1.2.2.2.2.1⟩,
      h4b.2.1.1⟩⟩

end PNP.PerfectZeroKnowledgeFortnow87Atlas
