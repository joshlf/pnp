/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ShengEllen21SyncMPCore
import PNP.ShengEllen21BinaryExtTheorem
import PNP.ShengEllen21BadAlgoTheorem
import PNP.ShengEllen21AdversaryCore
import PNP.ShengEllen21AdversaryTheorem

/-!
# Synchronous Message-Passing Extension-Based Proof Barrier Atlas (Sheng & Ellen 2021)

Unified zero-Mathlib executive theorem registry for the complete formalization of
Yilun Sheng and Faith Ellen, *"Extension-Based Proofs for Synchronous Message Passing"*,
*35th International Symposium on Distributed Computing (DISC 2021)*, LIPIcs Vol. 209,
Article No. 36, pp. 36:1–36:17, `doi:10.4230/LIPIcs.DISC.2021.36`.

## Module Architecture

1. **`PNP.ShengEllen21SyncMPCore`:**
   Synchronous crash-prone full-information model (`OneRoundSched`, `SyncConfig`, `stepConfig`,
   `runSched`, `ValidSched`, `QOnlySched`), general algorithm compilation (`SyncAlgo.toFullInfoAlgo`),
   `FloodMin` (`Lemmas 1–2`, `floodMin_solves_kSetAgreement` for `n ≤ k * (t + 1)`, and
   `floodMin_sharpness_ce` at `n = k * (t + 1) + 1`), schedule primitives (`α`, `β`, `β(< m)`,
   `γ*`), and the `(t + 1)`-phase extension-based game (`ExtProver`, `ExtResponder`, `ProverLoses`).
   (Conceptual contrast: asynchronous binary consensus impossibility in `PNP.FLP85AsyncConsensusCore`
   admits a single-crash valency argument, whereas synchronous binary consensus requires `t + 1` rounds
   and still admits a positive extension-based proof.)
2. **`PNP.ShengEllen21BinaryExtTheorem` (`Section 4`):**
   Positive extension-based prover `binaryConsensusProver` for `k = 1` binary consensus
   (`binaryConsensusProver_valid`, `binaryConsensusProver_wins`, `no_tRound_binaryConsensusAlgo`
   for `t ≥ 1`, `n ≥ t + 2`), together with `twoRound_nonCrashing_divergence` proving necessity of
   the immediate round-`(r + 1)` crash of the omitted process.
3. **`PNP.ShengEllen21BadAlgoTheorem` (`Section 5` & `Appendix A`):**
   Family of `(k + 1)` bad algorithms `B(m*)` (`badAlgo`), strict separation between received
   messages and seen values, `badAlgo_validity`, **Observations 4–6**, **Lemma 7**, and repaired
   Appendix A counterexamples (`badAlgo_violates_kAgreement` for `k ≥ 2`, `t ≥ 2`,
   `n = k * (t + 1) + 1`).
4. **`PNP.ShengEllen21AdversaryCore` (`Section 5` Phases `0 .. t - 1`):**
   Adaptive adversary `adversaryA`, deterministic minimal-adopter selectors (`pickMinAdopter`,
   `pickMinAdopterNe`), `2k + 1` active-process bound (`activeSet_card_eq_two_k_add_one`), and
   **Observations 8–11** and **Lemmas 12–13**.
5. **`PNP.ShengEllen21AdversaryTheorem` (`Section 5` Phase `t`, Consistency & `Theorem 3`):**
   **Lemma 14** (repaired modulo `k + 1`), **Observation 15**, **Lemma 16** (`k`-agreement in `C_t`),
   **Lemmas 17–18** (transcript consistency with `B(m*)` using `2k - 1 ≥ k + 1` for `k ≥ 2`), and
   **Main Theorem 3** (`shengEllen21_theorem3`).
-/

set_option autoImplicit false

namespace PNP.ShengEllen21SyncMPAtlas

open PNP.ShengEllen21SyncMPCore
open PNP.ShengEllen21BinaryExtTheorem
open PNP.ShengEllen21BadAlgoTheorem
open PNP.ShengEllen21AdversaryCore
open PNP.ShengEllen21AdversaryTheorem

/-! ## Section 1: Unified Theorem Registry (`ShengEllen21SyncMPPackage`) -/

/-- Complete formal package bundling all positive `FloodMin` bounds, the `k = 1` extension-based
binary consensus lower bound, `Algorithm B(m*)` properties and Appendix A violations, all adversary
invariants across Phases `0 .. t`, and **Theorem 3** (extension-based proof barrier for
synchronous `k`-set agreement). -/
structure ShengEllen21SyncMPPackage : Prop where
  -- `FloodMin` correctness (`n ≤ k * (t + 1)`) and exact sharpness counterexample (`n = k * (t + 1) + 1`).
  floodMin_tight :
    (∀ (n t k : ℕ), 1 ≤ k → n ≤ k * (t + 1) →
      SolvesKSetAgreement (f := k) (Val := Fin (k + 1)) k (floodMinAlgo n t k)) ∧
    (∀ (t k : ℕ) (_hk : 1 ≤ k),
      let n := k * (t + 1) + 1
      (floodMinCeSched t k).length = t ∧
      ValidSched (initSyncCfg (floodMinCeInit t k)) k (floodMinCeSched t k) ∧
      (outputSet (floodMinAlgo n t k)
        (runSched (initSyncCfg (floodMinCeInit t k)) (floodMinCeSched t k))).card = k + 1)
  -- `Section 4` positive extension-based lower bound for `k = 1` binary consensus (`t ≥ 1`, `n ≥ t + 2`)
  -- and two-round non-crashing divergence witness.
  binary_consensus_ext_positive :
    (∀ {n : ℕ}, 4 ≤ n → ∀ (x : InitCfg n (Fin 2)) {a ℓ q : Fin n},
      a ≠ ℓ → a ≠ q → ℓ ≠ q →
      ∃ z : Fin n, z ≠ a ∧ z ≠ ℓ ∧ z ≠ q ∧
        let C := initSyncCfg x
        let T := (Finset.univ.erase ℓ).erase z
        let β := mkOneCrash C a T
        let β' := mkOneCrash C a (insert ℓ T)
        stepConfig C β q = stepConfig C β' q ∧
        stepConfig (stepConfig C β) (schedFailFree (stepConfig C β)) q ≠
        stepConfig (stepConfig C β') (schedFailFree (stepConfig C β')) q) ∧
    (∀ {n t : ℕ} (ht : 1 ≤ t) (_hnt : t + 2 ≤ n),
      (binaryConsensusProver n t).Valid 1 ∧
      (∀ R : ExtResponder n t 1 (Fin 2), ¬ ProverLoses ht 1 R (binaryConsensusProver n t))) ∧
    (∀ {n t : ℕ} (_ht : 1 ≤ t) (_hnt : t + 2 ≤ n) (Alg : FullInfoAlgo n t (Fin 2)),
      (∀ (x : InitCfg n (Fin 2)) (σ : List (OneRoundSched n)),
        σ.length = t → ValidSched (initSyncCfg x) 1 σ →
        KSetTaskSpec 1 Alg x (runSched (initSyncCfg x) σ)) → False)
  -- `Algorithm B(m*)`: validity, `Observations 4–6`, `Lemma 7`, and `Appendix A` `k`-agreement violations.
  badAlgo_suite :
    (∀ (n t k : ℕ) (mStar : Fin (k + 1)) (x : InitCfg n (Fin (k + 1)))
        (σs : List (OneRoundSched n)),
      SatisfiesValidity (badAlgo n t k mStar) x (runSched (initSyncCfg x) σs)) ∧
    (∀ {n t k : ℕ} (mStar : Fin (k + 1)) {C : SyncConfig n (Fin (k + 1))} {σ : OneRoundSched n}
        {i : Fin n} {si vi' : FullView n (Fin (k + 1))},
      C i = some si → stepConfig C σ i = some vi' →
      (seenValuesSet si i (buildRecv C σ i)).card ≤ k →
      (badAlgo n t k mStar).decide i vi' = si.adopt) ∧
    (∀ {n t k : ℕ} (mStar : Fin (k + 1)) {C : SyncConfig n (Fin (k + 1))} {σ : OneRoundSched n}
        {i : Fin n} {si vi' : FullView n (Fin (k + 1))},
      C i = some si → stepConfig C σ i = some vi' →
      2 ≤ seenCountOf si i (buildRecv C σ i) si.adopt →
      (badAlgo n t k mStar).decide i vi' = si.adopt) ∧
    (∀ {n t k : ℕ} (mStar : Fin (k + 1)) {C : SyncConfig n (Fin (k + 1))} {σ : OneRoundSched n}
        {i : Fin n} {si vi' : FullView n (Fin (k + 1))} {m : Fin (k + 1)},
      C i = some si → stepConfig C σ i = some vi' →
      seenCountOf si i (buildRecv C σ i) m = 0 →
      (badAlgo n t k mStar).decide i vi' ≠ m) ∧
    (∀ {n t k : ℕ} (mStar : Fin (k + 1)) {C : SyncConfig n (Fin (k + 1))} {σ : OneRoundSched n}
        {i : Fin n} {si vi' : FullView n (Fin (k + 1))} {m : Fin (k + 1)},
      C i = some si → stepConfig C σ i = some vi' →
      seenCountOf si i (buildRecv C σ i) m ≤ 1 →
      (∀ m' : Fin (k + 1), m' ≠ m → 1 ≤ seenCountOf si i (buildRecv C σ i) m') →
      k + 1 ≤ recvMsgCount i (buildRecv C σ i) →
      (badAlgo n t k mStar).decide i vi' ≠ m) ∧
    (∀ {t k : ℕ} (_hk : 2 ≤ k) (ht : 2 ≤ t) (mStar : Fin (k + 1)),
      let n := k * (t + 1) + 1
      let x := floodMinCeInit t k
      let σs := badAlgoCeSched t k ht mStar
      σs.length = t ∧
      ValidSched (initSyncCfg x) k σs ∧
      ¬ SatisfiesKAgreement k (badAlgo n t k mStar) (runSched (initSyncCfg x) σs))
  -- **Main Theorem 3 (`Section 5`):** Every valid prover loses against `adversaryA` for `k ≥ 2`, `t ≥ 2`,
  -- and `n = k * (t + 1) + 1`, plus Phase `t` `Lemma 14`, `Observation 15`, and `Lemma 16`.
  extension_barrier_theorem3 :
    (∀ {t k : ℕ} (_ht : 2 ≤ t) (_hk : 2 ≤ k)
        (x : InitCfg (k * (t + 1) + 1) (Fin (k + 1)))
        {pref : List (OneRoundSched (k * (t + 1) + 1))},
      pref.length = t - 1 → ValidSched (initSyncCfg x) k pref →
      ∀ (σt : OneRoundSched (k * (t + 1) + 1)),
        let C := runSched (initSyncCfg x) pref
        SatisfiesKAgreement k (badAlgo (k * (t + 1) + 1) t k (pickMinAdopter C))
          (stepConfig C σt)) ∧
    (∀ {t k : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t)
        (P : ExtProver (k * (t + 1) + 1) t (Fin (k + 1))),
      P.Valid k → ProverLoses (by omega : 1 ≤ t) k (adversaryA ht hk) P)

/-- Master constructive atlas witness for `ShengEllen21SyncMPPackage`. -/
theorem shengEllen21_syncMP_atlas : ShengEllen21SyncMPPackage where
  floodMin_tight := ⟨floodMin_solves_kSetAgreement, floodMin_sharpness_ce⟩
  binary_consensus_ext_positive :=
    ⟨@twoRound_nonCrashing_divergence,
      fun ht hnt => ⟨binaryConsensusProver_valid ht hnt, fun R => binaryConsensusProver_wins ht hnt R⟩,
      fun ht hnt Alg hSolves => no_tRound_binaryConsensusAlgo ht hnt Alg hSolves⟩
  badAlgo_suite :=
    ⟨badAlgo_validity, @badAlgo_obs4, @badAlgo_obs5, @badAlgo_obs6, @badAlgo_lemma7,
      @badAlgo_violates_kAgreement⟩
  extension_barrier_theorem3 :=
    ⟨fun ht hk x _ hLen hVal σt => adversaryA_lemma16 ht hk x hLen hVal σt,
      fun hk ht P hP => shengEllen21_theorem3 hk ht P hP⟩

/-! ## Section 2: Sharp `k = 1` vs. `k ≥ 2` Dichotomy Summary -/

/-- Exact separation between extension-based provability at `k = 1` (binary consensus) and
extension-based impossibility at `k ≥ 2` (`k`-set agreement) for `t ≥ 2` and `n = k * (t + 1) + 1`. -/
theorem shengEllen21_k1_vs_k2_dichotomy {t k : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t) :
    (∀ R : ExtResponder (t + 2) t 1 (Fin 2),
      ¬ ProverLoses (by omega : 1 ≤ t) 1 R (binaryConsensusProver (t + 2) t)) ∧
    (∀ P : ExtProver (k * (t + 1) + 1) t (Fin (k + 1)),
      P.Valid k → ProverLoses (by omega : 1 ≤ t) k (adversaryA ht hk) P) :=
  ⟨fun R => binaryConsensusProver_wins (by omega : 1 ≤ t) (le_refl (t + 2)) R,
    fun P hP => shengEllen21_theorem3 hk ht P hP⟩

end PNP.ShengEllen21SyncMPAtlas
