/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ChenWei16RegisterModelCore
import PNP.IRT22AnonElectionModelCore
import PNP.EGWZ19SignalDetectionCore
import PNP.AspnesHT18AbortableLockCore
import PNP.HelmiHPW11TimestampModelCore
import PNP.HelmiHPW11CoveringLowerBounds
import PNP.HelmiHPW11OneShotAlgorithmsTheorem

/-!
# HelmiHPW11 Timestamp Space Complexity Atlas (`0` Direct Mathlib Imports)

Unifies the four-module pure-`ℕ` formalization of Maryam Helmi, Lisa Higham, Eduardo Pacheco,
and Philipp Woelfel, *The Space Complexity of Long-lived and One-Shot Timestamp Implementations*
(*PODC 2011*, `doi:10.1145/1993806.1993826`; *Journal of the ACM* 2014, `doi:10.1145/2559904`;
`arXiv:1103.5794v2`) across:

1. **Concrete Executable Witnesses and Published-Proof-Gap Repairs:**
   - Tight and coarse one-shot vs. long-lived space separation boundary witnesses
     (`n ∈ {156, 157, 158, 161, 162}`),
   - Sharpness of the one-shot triangle inequality at `n = 2` and universal weak-inequality
     repair for the Section 4 register-drop induction,
   - Non-atomic Algorithm 2 partner-index typo refutation, `3`-writer counterexample, and
     Algorithm 4 Line-11-omission happens-before counterexample,
   - Repaired `Claim 6.13` strengthened bound `|I| ≤ 2 * M - Φ_max` (refuting the published
     `|I| ≤ 2 * M` proof step at `M = 1, 4`), concrete `M = 10` Line-15 witness for the
     `I_4` charging split (`myrnd_b = 1 ≠ 2 = x`), and `ϕ = 1` vacuous for-loop witness for
     `Claim 6.9`.
2. **Universal Tight & Coarse One-Shot vs. Long-Lived Space Separation (`n ≥ 158` & `n ≥ 162`):**
   Every long-lived timestamp implementation requires strictly more registers than Algorithm 4's
   wait-free one-shot upper bound `⌈2√n⌉` for all `n ≥ 158` (via `⌈⌊n/2⌋ / 3⌉`) and all `n ≥ 162`
   (via `⌊n / 6⌋`).
3. **Master `HelmiHPW11TimestampSpacePackage` and Atlas Theorem:**
   Combines `Theorem 1.1` (`Ω(n)` long-lived lower bound), `Theorem 1.2` (`Ω(√n)` one-shot lower
   bound), `Lemma 5.1` (`⌈n/2⌉`-register non-atomic Algorithm 2), and `Theorem 1.3` (`⌈2√M⌉`-register
   wait-free Algorithms 3 & 4 with inline ABA-free double-collect `scan`).
4. **Cross-Paper Anchor Bridge (`0` Direct Mathlib Imports):**
   Bridges `ChenWei16RegisterModelCore`, `IRT22AnonElectionModelCore`, `EGWZ19SignalDetectionCore`,
   and `AspnesHT18AbortableLockCore` directly into the timestamp model and upper/lower bounds.
-/

set_option autoImplicit false

namespace PNP.HelmiHPW11TimestampSpaceAtlas

open PNP.ChenWei16RegisterModelCore
open PNP.IRT22AnonElectionModelCore
open PNP.EGWZ19SignalDetectionCore
open PNP.AspnesHT18AbortableLockCore
open PNP.HelmiHPW11TimestampModelCore
open PNP.HelmiHPW11TimestampModelCore.TimestampSys
open PNP.HelmiHPW11CoveringLowerBounds
open PNP.HelmiHPW11OneShotAlgorithmsTheorem

/-! ## Section 1: Concrete Executable Witnesses and Published-Gap Repairs -/

/-- Unified executable witness bundle certifying every boundary threshold, sharpness point,
negative control, and repaired published-proof gap across Sections 4, 5, and 6 of HelmiHPW11. -/
theorem helmiHPW11_errata_and_boundary_witnesses :
    -- Exact separation boundary values at `n ∈ {156, 157, 158, 161, 162}`.
    ((ceilTwoSqrt 156 = 25 ∧ 156 / 6 = 26 ∧ ceilDiv (156 / 2) 3 = 26) ∧
     (ceilTwoSqrt 157 = 26 ∧ 157 / 6 = 26 ∧ ceilDiv (157 / 2) 3 = 26) ∧
     (ceilTwoSqrt 158 = 26 ∧ 158 / 6 = 26 ∧ ceilDiv (158 / 2) 3 = 27) ∧
     (ceilTwoSqrt 161 = 26 ∧ 161 / 6 = 26 ∧ ceilDiv (161 / 2) 3 = 27) ∧
     (ceilTwoSqrt 162 = 26 ∧ 162 / 6 = 27 ∧ ceilDiv (162 / 2) 3 = 27)) ∧
    -- Section 4 `n ≥ 3` sharpness at `n = 2` (`tri (√4) = 1 = 2 - 1`).
    (Nat.sqrt (2 * 2) = 2 ∧ tri (Nat.sqrt (2 * 2)) = 2 - 1) ∧
    -- Algorithm 2 published comment typo refutation (`⌈3/2⌉ = 2 ≠ 1`).
    (ceilDiv 1 2 = 1 ∧ ceilDiv 2 2 = 1 ∧ ceilDiv 3 2 = 2) ∧
    -- Published `|I| ≤ 2 * M` gap refutation at `M = 1, 4` and strengthened `2 * M - Φ` repair.
    ((tri 2 + 1 ≤ 2 * 1 ∧ ceilTwoSqrt 1 < 2 + 1) ∧
     (tri 4 + 1 ≤ 2 * 4 ∧ ceilTwoSqrt 4 < 4 + 1) ∧
     (∀ M Φ : Nat, 1 ≤ M → tri Φ + 1 ≤ 2 * M - Φ → Φ + 1 ≤ ceilTwoSqrt M)) ∧
    -- Concrete `M = 10` Line-15 witness in `Claim 6.13` (`I_4`, `b = 3`, `myrnd_b = 1 ≠ 2 = x`).
    (alg4PhaseAt alg4Line15WitnessSched 48 = 3 ∧ alg4IsInvWrite alg4Line15WitnessSched 48 = false ∧
     alg4PhaseAt alg4Line15WitnessSched 57 = 4 ∧ alg4IsInvWrite alg4Line15WitnessSched 57 = true) ∧
    -- Concrete `ϕ = 1` vacuous for-loop witness for `Claim 6.9`.
    (alg4PhaseStart ([0, 0, 0, 1, 1, 1] : List (Fin 2)) 1 = some 1 ∧
     alg4PhaseStart ([0, 0, 0, 1, 1, 1] : List (Fin 2)) 2 = some 5 ∧
     alg4IsInvWrite ([0, 0, 0, 1, 1, 1] : List (Fin 2)) 2 = true) ∧
    -- Negative controls: 3-writer Algorithm 2 failure and Algorithm 4 Line-11 omission failure.
    (simpleCompare 2 2 = false ∧ alg3Compare (3, 2) (3, 1) = false) := by
  have hsep := separation_threshold_boundary_witnesses
  have htri := tri_sqrt_two_mul_sharp_at_two
  have htypo := alg2_comment_partner_typo_refuted
  have hgap := claim613_published_2M_gap_and_repair
  have hl15 := claim613_I4_line15_concrete_witness
  have hphi1 := claim69_phi1_vacuous_forloop_witness
  have h3w := alg2_three_writer_counterexample
  have hnol11 := alg4_without_line11_violates_happens_before
  exact ⟨hsep, htri, ⟨htypo.1, htypo.2.1, htypo.2.2.1⟩, ⟨hgap.1, hgap.2.1, hgap.2.2.1⟩,
    ⟨hl15.2.1, hl15.2.2.1, hl15.2.2.2.2.2.2.2.1, hl15.2.2.2.2.2.2.2.2⟩,
    ⟨hphi1.1, hphi1.2.1, hphi1.2.2.2.1⟩,
    ⟨h3w.2.2.2.2.2.2.2, hnol11.2.2.2.2⟩⟩

/-! ## Section 2: Universal One-Shot vs. Long-Lived Space Separation Theorems -/

/-- **Tight Strict Separation (`n ≥ 158`):** For every `n ≥ 158`, every solo-terminating long-lived
timestamp implementation on `n` processes requires strictly more registers than Algorithm 4's
wait-free one-shot upper bound `ceilTwoSqrt n` (using the exact `ceilDiv (n / 2) 3` lower bound
from `Theorem 1.1`), and every Algorithm 4 execution has `allocateOnUseSpace ≤ ceilTwoSqrt n < m_LL`. -/
theorem helmiHPW11_strict_space_separation_tight {n m_LL : Nat} {V S TS Choice : Type}
    (hn : 158 ≤ n) (impl : LongLivedTimestampImpl n m_LL V S TS Choice) :
    ceilTwoSqrt n < ceilDiv (n / 2) 3 ∧
    ceilDiv (n / 2) 3 ≤ m_LL ∧
    ceilTwoSqrt n < m_LL ∧
    (∀ sched : List (Fin n),
      allocateOnUseSpace (alg4SharedSteps (by omega) (alg4InitCfg n) sched) ≤ ceilTwoSqrt n) := by
  have hlt : ceilTwoSqrt n < ceilDiv (n / 2) 3 := ceilTwoSqrt_lt_ceilDiv_half_three hn
  have hlb := theorem_1_1_long_lived_lower_bound impl
  refine ⟨hlt, hlb.1, Nat.lt_of_lt_of_le hlt hlb.1, fun sched => ?_⟩
  exact (lemma_6_5_alg4_space_bound (by omega : 1 ≤ n) sched).2.2

/-- **Coarse Strict Separation (`n ≥ 162`):** For every `n ≥ 162`, every solo-terminating long-lived
timestamp implementation on `n` processes requires strictly more registers than Algorithm 4's
wait-free one-shot upper bound `ceilTwoSqrt n` even under the coarse `n / 6` lower bound from
`Theorem 1.1`. -/
theorem helmiHPW11_strict_space_separation_coarse {n m_LL : Nat} {V S TS Choice : Type}
    (hn : 162 ≤ n) (impl : LongLivedTimestampImpl n m_LL V S TS Choice) :
    ceilTwoSqrt n < n / 6 ∧
    n / 6 ≤ m_LL ∧
    ceilTwoSqrt n < m_LL ∧
    (∀ sched : List (Fin n),
      allocateOnUseSpace (alg4SharedSteps (by omega) (alg4InitCfg n) sched) ≤ ceilTwoSqrt n) := by
  have hlt : ceilTwoSqrt n < n / 6 := ceilTwoSqrt_lt_div_six hn
  have hlb := theorem_1_1_long_lived_lower_bound impl
  refine ⟨hlt, hlb.2.1, Nat.lt_of_lt_of_le hlt hlb.2.1, fun sched => ?_⟩
  exact (lemma_6_5_alg4_space_bound (by omega : 1 ≤ n) sched).2.2

/-! ## Section 3: Master Verification Package and Atlas Theorem -/

/-- Complete pure-`ℕ` formal verification package unifying `Theorem 1.1`, `Theorem 1.2`,
`Lemma 5.1`, `Theorem 1.3`, the strict one-shot vs. long-lived space separations (`n ≥ 158` and
`n ≥ 162`), and the repaired Section 4–6 proofs for `n ≥ 3` processes and `M ≥ 1` invocations. -/
structure HelmiHPW11TimestampSpacePackage (n M : Nat) where
  -- Process-count threshold `n ≥ 3` (sharp for `Theorem 1.2`).
  hn3 : 3 ≤ n
  -- Invocation-count threshold `M ≥ 1` (for `Theorem 1.3`).
  hM1 : 1 ≤ M
  -- `Theorem 1.1`: every long-lived timestamp implementation requires `⌈⌊n/2⌋ / 3⌉` (`≥ ⌊n/6⌋`) registers.
  long_lived_lower_bound :
    ∀ {m : Nat} {V S TS Choice : Type},
      LongLivedTimestampImpl n m V S TS Choice →
      ceilDiv (n / 2) 3 ≤ m ∧ n / 6 ≤ m ∧ n ≤ 6 * m + 5
  -- `Theorem 1.2`: every one-shot timestamp implementation requires `⌊√(2n)⌋ - ⌊log₂ n⌋ - 1` registers.
  one_shot_lower_bound :
    ∀ {m : Nat} {V S TS Choice : Type},
      OneShotTimestampImpl n m V S TS Choice →
      Nat.sqrt (2 * n) - Nat.log 2 n - 1 ≤ m
  -- `Lemma 5.1`: non-atomic Algorithm 2 uses `≤ ⌈n/2⌉` registers, is wait-free, and satisfies happens-before.
  alg2_half_space_upper_bound :
    (∀ (cfg : Alg2Cfg n) (sched : List (Fin n)),
      allocateOnUseSpace (alg2SharedSteps cfg sched) ≤ ceilDiv n 2) ∧
    (∀ {cfg : Alg2Cfg n}, Alg2Inv cfg → ∀ p : Fin n, (∀ ts, cfg.proc p ≠ .done ts) →
      alg2RemSteps p ((alg2Step cfg p).1.proc p) < alg2RemSteps p (cfg.proc p)) ∧
    (∀ (sched₁ sched₂ : List (Fin n)) (p q : Fin n) (ts_p ts_q : Nat),
      (alg2ExecTracked (alg2InitTracked n) sched₁).base.proc p = .done ts_p →
      (alg2ExecTracked (alg2InitTracked n) sched₁).base.proc q = .notStarted →
      (alg2ExecTracked (alg2InitTracked n) (sched₁ ++ sched₂)).base.proc q = .done ts_q →
      ts_p < ts_q ∧ simpleCompare ts_p ts_q = true ∧ simpleCompare ts_q ts_p = false)
  -- `Theorem 1.3` & repaired `Claim 6.13` / `Lemma 6.5` / `Lemma 6.14`: wait-free `⌈2√M⌉`-register upper bound.
  alg4_optimal_one_shot_upper_bound :
    (ceilTwoSqrt M ≤ 2 * ceilSqrt M) ∧
    (∀ (sched₁ sched₂ : List (Fin M)) (p q : Fin M) (ts_p ts_q : Nat × Nat),
      ((alg4CfgAt (sched₁ ++ sched₂) sched₁.length).proc p).pc = .done ts_p →
      ((alg4CfgAt (sched₁ ++ sched₂) sched₁.length).proc q).pc = .whileRead 1 →
      ((alg4CfgAt (sched₁ ++ sched₂) (sched₁.length + sched₂.length)).proc q).pc = .done ts_q →
      alg3Compare ts_p ts_q = true ∧ alg3Compare ts_q ts_p = false) ∧
    (∀ sched : List (Fin M),
      (Finset.univ.filter (fun w : Fin sched.length => alg4IsInvWrite sched w.1 = true)).card ≤
        2 * M - alg4MaxPhase sched ∧
      (∀ t k, ceilTwoSqrt M ≤ k → (alg4CfgAt sched t).mem k = none) ∧
      allocateOnUseSpace (alg4SharedSteps hM1 (alg4InitCfg M) sched) ≤ ceilTwoSqrt M ∧
      IsABAFree (fun _ : Fin (ceilTwoSqrt M) => (none : Option (Alg4RegVal M)))
        (alg4WriteHistory hM1 sched) ∧
      totalWrites (alg4WriteHistory hM1 sched) ≤ M * (ceilTwoSqrt M - 1))
  -- Universal strict separation thresholds (`n ≥ 158` tight, `n ≥ 162` coarse).
  strict_space_separation :
    (158 ≤ n → ceilTwoSqrt n < ceilDiv (n / 2) 3) ∧
    (162 ≤ n → ceilTwoSqrt n < n / 6)
  -- Section 4 weak-inequality repair across all valid `(m, j, ℓ, ν)`.
  section4_weak_inequality_repair :
    ∀ m j ℓ ν : Nat, ℓ ≤ m → 1 ≤ ν → j + ν < ℓ →
      ((m - (j + 1) - 1) + 1 = m - (j + 1) ∨ m ≤ j + 1) ∧
      (tri (ℓ - j - 1) - tri (ℓ - j - 1 - ν)) + 1 ≤ tri (m - j) - tri (m - j - ν)

/-- **Master `HelmiHPW11` Atlas Theorem:** For every `n ≥ 3` and `M ≥ 1`, constructs a complete
`HelmiHPW11TimestampSpacePackage n M` combining all lower bounds, wait-free upper bounds, repaired
charging/inductive invariants, and strict one-shot vs. long-lived space separations. -/
theorem helmiHPW11_timestamp_space_atlas {n M : Nat} (hn3 : 3 ≤ n) (hM1 : 1 ≤ M) :
    Nonempty (HelmiHPW11TimestampSpacePackage n M) := by
  have h13 := theorem_1_3_one_shot_upper_bound hM1
  refine ⟨{
    hn3 := hn3
    hM1 := hM1
    long_lived_lower_bound := fun impl => theorem_1_1_long_lived_lower_bound impl
    one_shot_lower_bound := fun impl => theorem_1_2_one_shot_lower_bound hn3 impl
    alg2_half_space_upper_bound :=
      ⟨fun cfg sched => alg2_allocateOnUseSpace_le cfg sched,
       fun hinv p hnd => alg2_wait_free_step hinv p hnd,
       fun s₁ s₂ p q tp tq h1 h2 h3 => lemma_5_1_alg2_happens_before s₁ s₂ p q tp tq h1 h2 h3⟩
    alg4_optimal_one_shot_upper_bound :=
      ⟨h13.1, h13.2.1, fun sched =>
        let hs := h13.2.2 sched
        ⟨claim_6_13_alg4 sched, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩⟩
    strict_space_separation :=
      ⟨fun h => ceilTwoSqrt_lt_ceilDiv_half_three h,
       fun h => ceilTwoSqrt_lt_div_six h⟩
    section4_weak_inequality_repair := fun m j ℓ ν hℓ hν hj =>
      section4_strict_ineq_refuted m j ℓ ν hℓ hν hj
  }⟩

/-! ## Section 4: Cross-Paper Anchor Bridge (`0` Direct Mathlib Imports) -/

/-- **Cross-Paper Anchor Bridge Theorem:** Connects `HelmiHPW11` cleanly with all four existing
shared-memory anchors (`ChenWei16RegisterModelCore`, `IRT22AnonElectionModelCore`,
`EGWZ19SignalDetectionCore`, and `AspnesHT18AbortableLockCore`) under `0` direct Mathlib imports:
1. `ChenWei16`: `alg3Compare` agrees identically with `LinPt.lt`, `ExecInterval.precedes` implies
   strict timestamp-step precedence, and `n / 6 ≤ ceilDiv (n / 2) 3`.
2. `IRT22`: atomic read/write register transitions match `applyRW` on `RWOp`.
3. `EGWZ19`: `exists_last_mem_split` supplies last-occurrence schedule decomposition.
4. `AspnesHT18`: `allocateOnUpdateSpace ≤ allocateOnUseSpace` holds uniformly over `TimestampSys`,
   Algorithm 2 (`≤ ceilDiv n 2`), and Algorithm 4 (`≤ ceilTwoSqrt M`). -/
theorem helmiHPW11_cross_paper_anchor_bridge {n m M : Nat} {V S TS Choice α : Type}
    [DecidableEq α] (hM : 1 ≤ M)
    (t₁ t₂ : Nat × Nat)
    {iv₁ iv₂ : ExecInterval} {u₁ u₂ : Nat}
    (h1 : iv₁.contains u₁) (h2 : iv₂.contains u₂) (hprec : iv₁.precedes iv₂)
    (cur val : V)
    {x : α} {l : List α} (hx : x ∈ l)
    (sys : TimestampSys n m V S TS Choice) (σ : ResolvedSched n Choice)
    (sched2 : List (Fin n)) (sched4 : List (Fin M)) :
    -- `ChenWei16` bridges: `LinPt.lt`, `ExecInterval`, and `ceilDiv`.
    (alg3Compare t₁ t₂ = true ↔ LinPt.lt t₁ t₂) ∧
    u₁ < u₂ ∧
    n / 6 ≤ ceilDiv (n / 2) 3 ∧
    -- `IRT22` bridge: atomic read/write transition semantics (`RWOp`, `applyRW`).
    (applyRW cur (.read : RWOp V) = (cur, .readVal cur) ∧
     applyRW cur (.write val : RWOp V) = (val, .writeAck)) ∧
    -- `EGWZ19` bridge: last-occurrence decomposition.
    (∃ l₁ l₂ : List α, l = l₁ ++ [x] ++ l₂ ∧ x ∉ l₂) ∧
    -- `AspnesHT18` bridge: allocate-on-update / allocate-on-use space bounds.
    (allocateOnUpdateSpace (traceToSharedSteps (sys.trace sys.initConfig σ)) ≤
        allocateOnUseSpace (traceToSharedSteps (sys.trace sys.initConfig σ)) ∧
      allocateOnUseSpace (traceToSharedSteps (sys.trace sys.initConfig σ)) ≤ m ∧
      allocateOnUseSpace (alg2SharedSteps (alg2InitCfg n) sched2) ≤ ceilDiv n 2 ∧
      allocateOnUseSpace (alg4SharedSteps hM (alg4InitCfg M) sched4) ≤ ceilTwoSqrt M) := by
  exact ⟨alg3Compare_eq_true_iff_linPt_lt t₁ t₂,
    ExecInterval.lt_of_precedes h1 h2 hprec,
    div_six_le_ceilDiv_half_three n,
    ⟨rfl, rfl⟩,
    exists_last_mem_split hx,
    ⟨allocateOnUpdateSpace_le_allocateOnUseSpace _,
     allocateOnUseSpace_trace_le sys sys.initConfig σ,
     alg2_allocateOnUseSpace_le (alg2InitCfg n) sched2,
     (lemma_6_5_alg4_space_bound hM sched4).2.2⟩⟩

end PNP.HelmiHPW11TimestampSpaceAtlas
