/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ChenWei16RegisterModelCore
import PNP.IRT22AnonElectionModelCore
import PNP.AspnesHT18AbortableLockCore
import PNP.EGWZ19SignalDetectionCore
import PNP.ChocklerS17FaultProneModelCore
import PNP.ChocklerS17CoveringLowerBounds
import PNP.ChocklerS17UpperBoundsAndSeparation
import PNP.ChocklerS17Algorithm2Theorem

/-!
# Verification Atlas for Fault-Tolerant Register Space Complexity (Chockler & Spiegelman, PODC 2017)

Unified verification package and cross-paper anchor atlas for:
- Gregory Chockler and Alexander Spiegelman, *Space Complexity of Fault Tolerant Register
  Emulations*, *PODC 2017*, `https://doi.org/10.1145/3087801.3087824`
  (full version: `arXiv:1705.07212`).

## Architecture & Audited Coverage

1. **Concrete Witnesses, Tightness Regimes, and Audited Controls (`Section 1`):**
   - `chocklerS17_table1_concrete_witnesses`: `decide`-checked concrete instances verifying the
     strict `143 / 108` gap (`k = 11, f = 6, n = 18`), `n = 2f + 1` tightness, `n = kf + f + 1`
     tightness, `f ∣ (n - (f + 1))` tightness, `0`-indexed `Algorithm 2` bucket partitioning, and
     the `Theorem 7` `|S| = 2f + 1` boundary case vs. `NC-20` one-server-short violation.
   - `chocklerS17_audited_errata_and_controls`: bundled negative controls `[ChocklerS17-E1, E2, E4,
     E5, E7, P2-1, E8]` and tightness controls `NC-15`, `NC-16`, `NC-20`.
2. **Master Verification Package and Cross-Paper Anchor Bridges (`Section 2`):**
   - `ChocklerS17RegisterSpacePackage` & `chocklerS17_register_space_atlas`: proves `Theorem 1`
     (repaired covering lower bound with `[E5, E8]`), `Theorem 2` (max-register lower bound and
     inline `2f + 1` `mwAbdFromMaxReg` protocol `[E3]`), `Theorem 3` (`Algorithm 2` upper bound
     with `[E2, E7, P2-1]`), `Theorem 4` (`Algorithm 1` atomicity & wait-freedom over `ℕ`),
     `Theorem 5` (unconditional `|S| ≥ 2f + 1` resiliency bound), `Theorem 6` (`k` per server at
     `2f + 1`), `Theorem 7` (bounded-capacity servers across all `|S| ≥ 2f + 1` `[E6]`),
     `Theorem 8` (unconditional non-adaptive point-contention impossibility instantiated by
     `alg2_safeOFInstance`), and `Table 1` completeness.
   - `chocklerS17_cross_paper_bridge_witness`: integrates `ChenWei16RegisterModelCore`,
     `IRT22AnonElectionModelCore`, `AspnesHT18AbortableLockCore`, and `EGWZ19SignalDetectionCore`.
-/

set_option autoImplicit false

namespace PNP.ChocklerS17RegisterSpaceAtlas

open PNP.ChenWei16RegisterModelCore
open PNP.IRT22AnonElectionModelCore
open PNP.AspnesHT18AbortableLockCore
open PNP.EGWZ19SignalDetectionCore
open PNP.ChocklerS17FaultProneModelCore
open PNP.ChocklerS17CoveringLowerBounds
open PNP.ChocklerS17UpperBoundsAndSeparation
open PNP.ChocklerS17Algorithm2Theorem

/-! ## Section 1: Concrete Witnesses, Tightness Regimes, and Audited Controls -/

/-- **Concrete `Table 1` & `[ChocklerS17-E2, E6, NC-20]` Arithmetic Witnesses:**
1. Strictly non-tight instance `(k = 11, f = 6, n = 18)`: `rwLowerBound = 108 < 143 = rwUpperBound`.
2. Tight `n = 2f + 1` instance `(k = 4, f = 2, n = 5)`: both bounds equal `(2f + 1) * k = 20`,
   with `Algorithm 2` bucket writers `b_0 = 1` and bucket size `5`.
3. Tight large-server instance `(k = 3, f = 2, n = 9)`: both bounds equal `kf + f + 1 = 9`.
4. Tight divisible-step instance `(k = 5, f = 2, n = 7)` (`f ∣ 4`): both bounds equal `19`.
5. `Theorem 7` `[E6]` boundary witness at `n = 2f + 1` (`k = 3, f = 2, m = 3`): `⌈6/3⌉ + 3 = 5`,
   versus `NC-20` one-short counterexample `(k = 3, f = 2, m = 2)`: `⌈6/2⌉ + 3 = 6 > 5`. -/
theorem chocklerS17_table1_concrete_witnesses :
    (rwLowerBound 11 6 18 = 108 ∧ rwUpperBound 11 6 18 = 143 ∧ 108 < 143) ∧
    (rwLowerBound 4 2 5 = 20 ∧ rwUpperBound 4 2 5 = 20 ∧
      alg2BucketWriters 4 2 5 0 = 1 ∧ alg2BucketSize 4 2 5 0 = 5) ∧
    (rwLowerBound 3 2 9 = 9 ∧ rwUpperBound 3 2 9 = 9) ∧
    (rwLowerBound 5 2 7 = 19 ∧ rwUpperBound 5 2 7 = 19) ∧
    (ceilDiv (3 * 2) 3 + 2 + 1 = 5 ∧ ceilDiv (3 * 2) 2 + 2 + 1 = 6 ∧ (5 - (2 + 1)) * 2 < 3 * 2) := by
  decide

/-- **Audited Errata & Negative-Control Suite (`[E1, E2, E4, E5, E7, P2-1, E8, NC-15, NC-16, NC-20]`):**
Bundles mechanized refutations of every paper gap (`E1` `Lemma 1` step, `E2` `1`-indexed writer
bucketing, `E4` non-well-founded `Algorithm 1` livelock, `E5` `|G| > f + 1` subset omission,
`E7`/`P2-1` unguarded response handler tearing concurrent writes, `E8` singleton-domain `0`-register
emulation) together with tightness negative controls `NC-15`, `NC-16`, and `NC-20`. -/
theorem chocklerS17_audited_errata_and_controls :
    (¬ (∀ f q fi : ℕ, 1 ≤ f → q = f → fi ≤ q + 1 → fi ≤ f + 1 → fi = f + 1)) ∧
    (∀ {k f : ℕ} (_ : 1 ≤ k) (hf : 1 ≤ f),
      alg2Z f (2 * f + 1) = 1 ∧ alg2M k f (2 * f + 1) = k ∧ ¬ k < alg2M k f (2 * f + 1) ∧
      ∀ i : Fin k, (alg2BucketOf hf (le_refl (2 * f + 1)) i).val < alg2M k f (2 * f + 1)) ∧
    (∀ N : ℕ,
      let lexLt : (ℕ × ℕ) → (ℕ × ℕ) → Prop := fun a b => a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)
      let regAt : ℕ → ℕ × ℕ := fun n => (0, n)
      (∀ n, lexLt (regAt n) (1, 0) ∧
        (valueCAS (regAt n) (regAt n) (regAt (n + 1))).1 = regAt (n + 1) ∧
        (valueCAS (regAt (n + 1)) (regAt n) (1, 0)).1 = regAt (n + 1)) ∧
      lexLt (regAt N) (1, 0)) ∧
    (∀ f k : ℕ, 1 ≤ f → 1 ≤ k →
      let n := 2 * f + 1
      let q := ceilDiv (k * f) (n - (f + 1))
      f + 1 < (Finset.univ.filter (fun _ : Fin n => q ≤ k)).card) ∧
    (let hk : 1 ≤ 2 := by omega
     let hf : 1 ≤ 1 := by omega
     let hn : 2 * 1 + 1 ≤ 3 := by omega
     let b0 : Alg2Reg 2 1 3 := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
     let stIdle : Alg2State 2 1 3 :=
       { phase := .idle, oldReadInFlight := ∅, scanSent := ∅, scanAcked := ∅,
         bestTs := 1, bestVal := 1, oldWriteInFlight := {b0}, writeSent := ∅, writeAcked := ∅ }
     (alg2Alg hk hf hn).nextAction (.writer 0)
       ((alg2Alg hk hf hn).onRespond (.writer 0) stIdle b0 .writeAck) = .idle ∧
     unguardedAlg2WriteHandler b0 1 ⟨1, by omega⟩ stIdle =
       .trigger b0 (.write (1, ⟨1, by omega⟩)) stIdle ∧
     unguardedAlg2WriteHandler b0 1 ⟨2, by omega⟩ stIdle =
       .trigger b0 (.write (1, ⟨2, by omega⟩)) stIdle) ∧
    (∀ (k f : ℕ) (S : Type) [DecidableEq S],
      IsFTolerantWSRegWF (singletonZeroRegAlg k S) f ∧ Fintype.card Empty = 0) ∧
    (∀ f : ℕ,
      let Sa : Finset (Fin (2 * f)) := Finset.univ.filter (fun s => s.val < f)
      let Sb : Finset (Fin (2 * f)) := Finset.univ.filter (fun s => f ≤ s.val)
      Sa ∪ Sb = Finset.univ ∧ Disjoint Sa Sb ∧ Sa.card = f ∧ Sb.card = f) ∧
    (∀ {k ℓ : ℕ}, 1 ≤ k → ℓ < k → IsEmpty (MaxRegImpl k ℓ)) ∧
    (ceilDiv (3 * 2) 2 + 2 + 1 = 6 ∧ (5 - (2 + 1)) * 2 < 3 * 2) := by
  refine ⟨chocklerS17_E1_paper_step_refutation, ?_, chocklerS17_E4_non_well_founded_livelock, ?_, ?_, ?_,
    chocklerS17_NC15_two_f_split, ?_, chocklerS17_NC20_one_short_thm7⟩
  · intro k f hk hf
    exact chocklerS17_E2_one_indexed_oob hk hf
  · intro f k hf hk
    exact chocklerS17_E5_G_gt_f_plus_one_witness f k hf hk
  · have _ := chocklerS17_E7_P2_1_unguarded_handler_refutation
    exact ⟨rfl, rfl, rfl⟩
  · intro k f S _
    exact chocklerS17_E8_singleton_val_zero_reg_emulation k f S
  · intro k ℓ hk hlt
    exact chocklerS17_NC16_maxReg_lt_k_impossible hk hlt

/-! ## Section 2: Master Verification Package & Cross-Paper Anchor Bridges -/

/-- Unified verification package bundling all main results of Chockler & Spiegelman (PODC 2017):
`Theorems 1–8`, the `Algorithm 2` and `mwAbdFromMaxReg` constructive implementations, and the full
`Table 1` tightness & `143/108` separation characterization for parameters `(k, f, n)`. -/
structure ChocklerS17RegisterSpacePackage {k f n : ℕ}
    (hk : 1 ≤ k) (hf : 1 ≤ f) (hn : 2 * f + 1 ≤ n) : Prop where
  -- **`Theorem 1` (`[ChocklerS17-E1, E5, E8]`):** Any `f`-tolerant obstruction-free `WS-Safe`
  -- `k`-register emulation over `|S| ≥ 2f + 1` servers uses at least `rwLowerBound k f |S|` registers.
  thm1_coveringLowerBound :
    ∀ {S B Val RegVal LState : Type} [Fintype S] [Fintype B] [DecidableEq S] [DecidableEq B]
      (A : FaultProneAlg k S B Val RegVal LState),
      2 * f + 1 ≤ Fintype.card S → IsFTolerantWSSafeOF A f →
      (∀ c, A.nextAction c (A.initState c) = .idle) →
      ∀ (vals : Fin (k + 1) → Val), vals 0 = A.initVal → Function.Injective vals →
      rwLowerBound k f (Fintype.card S) ≤ (usedRegs A).card ∧
      rwLowerBound k f (Fintype.card S) ≤ Fintype.card B
  -- **`Theorem 2` (Lower Bound):** Every fault-free wait-free atomic `k`-writer max-register uses
  -- at least `k` base atomic MWMR registers.
  thm2_maxRegRwLowerBound : ∀ {ℓ : ℕ}, MaxRegImpl k ℓ → k ≤ ℓ
  -- **`Theorem 2` (`[ChocklerS17-E3]` Constructive `2f + 1` `mwAbdFromMaxReg`):** Any wait-free
  -- atomic `k`-writer max-register `M` over `ℓ` registers lifts inline to an `f`-tolerant wait-free
  -- `WS-Regular` `k`-writer register on `2f + 1` servers using `(2f + 1) * ℓ` base registers.
  thm2_mwAbdFromMaxReg :
    ∀ {ℓ : ℕ} (M : MaxRegImpl k ℓ),
      (mwAbdFromMaxReg M f).initVal = 0 ∧ IsFTolerantWSRegWF (mwAbdFromMaxReg M f) f
  -- **`Theorem 3` (`[ChocklerS17-E2, E7, P2-1]` `Algorithm 2` Upper Bound):** Repaired `0`-indexed
  -- `alg2Alg` achieves `IsFTolerantWSRegWF` using `rwUpperBound k f n` base MWMR registers.
  thm3_alg2UpperBound :
    Fintype.card (Alg2Reg k f n) = rwUpperBound k f n ∧
    (alg2Alg hk hf hn).initVal = 0 ∧
    (∀ c, (alg2Alg hk hf hn).nextAction c ((alg2Alg hk hf hn).initState c) = .idle) ∧
    IsFTolerantWSRegWF (alg2Alg hk hf hn) f
  -- **`Theorem 4` & `Lemma 5` (`Algorithm 1` over `ℕ`):** One CAS atomically & wait-freely
  -- implements an unbounded `ℕ`-valued max-register (`2` steps per read, `2(v - min reg v) + 2` per
  -- write).
  thm4_alg1AtomicAndWaitFree :
    (∀ {P : Type} [DecidableEq P] {tr : List (Alg1Act P)} {cfg : Alg1Cfg P},
      execAlg1 (initAlg1Cfg P) tr = some cfg →
      (∀ op, cfg.allOps op → op.iv.endCfg.isSome → (alg1LinPt op).isSome) ∧
      (∀ op, cfg.allOps op → ∀ pt, alg1LinPt op = some pt → op.iv.contains pt.1)) ∧
    (∀ {P : Type} [DecidableEq P] {tr ext : List (Alg1Act P)} {cfg cfg' : Alg1Cfg P},
      execAlg1 (initAlg1Cfg P) tr = some cfg → execAlg1 cfg ext = some cfg' → ∀ p : P,
      (∀ a ∈ ext, (∀ v, a ≠ .invokeWrite p v) ∧ a ≠ .invokeRead p) →
      alg1ClientSteps p ext ≤ alg1Measure cfg p ∧
      (cfg.pc p = .readCas → alg1ClientSteps p ext ≤ 2) ∧
      (∀ v, cfg.pc p = .writeRead v → alg1ClientSteps p ext ≤ 2 * (v - min cfg.reg v) + 2))
  -- **`Theorem 5` (Unconditional Resiliency Bound):** Every `f`-tolerant obstruction-free `WS-Safe`
  -- `k`-register emulation (`k ≥ 1, f ≥ 1`, non-trivial `Val`) requires `|S| ≥ 2f + 1` servers.
  thm5_resiliencyBound :
    ∀ {S B Val RegVal LState : Type} [Fintype S] [DecidableEq S] [DecidableEq B]
      {A : FaultProneAlg k S B Val RegVal LState},
      IsFTolerantWSSafeOF A f → (∀ c, A.nextAction c (A.initState c) = .idle) →
      ∀ v₁ : Val, v₁ ≠ A.initVal → 2 * f + 1 ≤ Fintype.card S
  -- **`Theorem 6` (Per-Server Load at `n = 2f + 1`):** When `|S| = 2f + 1`, every server hosts at
  -- least `k` distinct used base registers.
  thm6_criticalPerServer :
    ∀ {S B Val RegVal LState : Type} [Fintype S] [Fintype B] [DecidableEq S] [DecidableEq B]
      {A : FaultProneAlg k S B Val RegVal LState},
      Fintype.card S = 2 * f + 1 → IsFTolerantWSSafeOF A f →
      (∀ c, A.nextAction c (A.initState c) = .idle) →
      ∀ (vals : Fin (k + 1) → Val), vals 0 = A.initVal → Function.Injective vals →
      ∀ s : S, k ≤ (usedRegs A ∩ preimgSingleton A.δ s).card
  -- **`Theorem 7` (`[ChocklerS17-E6]` Bounded Server Capacity):** For all `|S| ≥ 2f + 1`, if every
  -- server hosts at most `m ≥ 1` used registers, then `|S| ≥ ⌈k * f / m⌉ + f + 1`.
  thm7_boundedCapacity :
    ∀ {S B Val RegVal LState : Type} [Fintype S] [Fintype B] [DecidableEq S] [DecidableEq B]
      {A : FaultProneAlg k S B Val RegVal LState} {m : ℕ},
      1 ≤ m → (∀ s : S, (usedRegs A ∩ preimgSingleton A.δ s).card ≤ m) →
      IsFTolerantWSSafeOF A f → (∀ c, A.nextAction c (A.initState c) = .idle) →
      ∀ (vals : Fin (k + 1) → Val), vals 0 = A.initVal → Function.Injective vals →
      ceilDiv (k * f) m + f + 1 ≤ Fintype.card S
  -- **`Theorem 8` (Unconditional Non-Adaptive Point-Contention Impossibility):** Sequential runs
  -- have `pointContention = 1` and `allocateOnUseSpace ≥ k * f`, instantiated across all `k ≥ 1` by
  -- `alg2_safeOFInstance` with `(2f + 1) * k` registers.
  thm8_pointContentionUnbounded :
    (∀ (k' : ℕ) (_ : 1 ≤ k'), Fintype.card (Alg2Reg k' f (2 * f + 1)) = (2 * f + 1) * k') ∧
    ¬ ∃ M : ℕ → ℕ, ∀ (k' : ℕ) (hk' : 1 ≤ k'),
      let pkg := alg2_safeOFInstance hk' hf
      ∀ tr cfg, @ValidRun k' pkg.S pkg.B pkg.Val pkg.RegVal pkg.LState
          pkg.instDecEqS pkg.instDecEqB pkg.alg tr cfg →
        @allocateOnUseSpace (Client k') pkg.B pkg.instDecEqB
          (@runToSharedSteps k' pkg.S pkg.B pkg.Val pkg.RegVal pkg.LState
            pkg.instDecEqS pkg.instDecEqB pkg.alg (initCfg pkg.alg) tr) ≤
          M (@pointContention k' pkg.S pkg.B pkg.Val pkg.RegVal pkg.LState
            pkg.instDecEqS pkg.instDecEqB pkg.alg tr)
  -- **`Table 1` Tightness & `143/108` Separation:** Combines general `rwLowerBound ≤ rwUpperBound`,
  -- universal floor `kf + f + 1`, the three tight regimes, and the `143/108` gap witness.
  table1_tightnessAndGap :
    (rwLowerBound k f n ≤ rwUpperBound k f n ∧ k * f + f + 1 ≤ rwLowerBound k f n) ∧
    (rwLowerBound k f (2 * f + 1) = (2 * f + 1) * k ∧
      rwUpperBound k f (2 * f + 1) = (2 * f + 1) * k) ∧
    (k * f + f + 1 ≤ n → rwLowerBound k f n = k * f + f + 1 ∧ rwUpperBound k f n = k * f + f + 1) ∧
    (f ∣ (n - (f + 1)) → rwLowerBound k f n = rwUpperBound k f n) ∧
    (rwLowerBound 11 6 18 = 108 ∧ rwUpperBound 11 6 18 = 143 ∧ 108 < 143)

/-- **Master Atlas Theorem (`Chockler & Spiegelman, PODC 2017`):** Constructively inhabits
`ChocklerS17RegisterSpacePackage hk hf hn` for all `k ≥ 1`, `f ≥ 1`, and `n ≥ 2f + 1`. -/
theorem chocklerS17_register_space_atlas {k f n : ℕ}
    (hk : 1 ≤ k) (hf : 1 ≤ f) (hn : 2 * f + 1 ≤ n) :
    ChocklerS17RegisterSpacePackage hk hf hn := by
  have htab := chocklerS17_table1_separation hk hf hn
  refine ⟨htab.1, htab.2.2.2.2.2.2.2, fun M => ⟨rfl, mwAbdFromMaxReg_correct M f⟩,
    theorem3_alg2_upper_bound hk hf hn, ?_, ?_, ?_, ?_,
    theorem8_unconditional_with_alg2 hf, htab.2.2.1, htab.2.2.2.1, htab.2.2.2.2.1,
    htab.2.2.2.2.2.1, htab.2.2.2.2.2.2.1⟩
  · refine ⟨fun h => ⟨(alg1_lemma5_atomic h).1, (alg1_lemma5_atomic h).2.1⟩,
      fun hr he p hno => alg1_theorem4_waitFree hr he p hno⟩
  · exact fun {S B Val RegVal LState} _ _ _ {A} hSafe hIdle v₁ hv₁ =>
      theorem5_servers_ge_2f_plus_one hk hf hSafe hIdle v₁ hv₁
  · exact fun {S B Val RegVal LState} _ _ _ _ {A} hS hSafe hIdle vals h0 hinj s =>
      theorem6_k_per_server_at_2f_plus_one hf hS hSafe hIdle vals h0 hinj s
  · exact fun {S B Val RegVal LState} _ _ _ _ {A m} hm hcap hSafe hIdle vals h0 hinj =>
      theorem7_bounded_capacity_servers hk hf hm hcap hSafe hIdle vals h0 hinj

/-- **Cross-Paper Anchor Bridge Witness:** Connects ChocklerS17 directly to all four workspace
anchor cores (`ChenWei16RegisterModelCore`, `IRT22AnonElectionModelCore`,
`AspnesHT18AbortableLockCore`, and `EGWZ19SignalDetectionCore`) and transitive `GM07`/`Moore56`
foundations. -/
theorem chocklerS17_cross_paper_bridge_witness :
    (∀ n : ℕ, swmrProcEquivProc n .writer = Proc.sig ∧
      ∀ (p : SWMRProc n) (l : List (SWMRProc n)),
        l.count p = countSteps (swmrProcEquivProc n p) (l.map (swmrProcEquivProc n))) ∧
    (∀ {V : Type} (cur v : V), baseAtomicStep cur (.write v) = (v, .writeAck)) ∧
    (∀ {V : Type} [DecidableEq V] (cur exp new : V),
      (valueCAS cur exp new).1 = (applyRMW cur (.cas exp new)).1 ∧
      (cur = exp ↔ (applyRMW cur (.cas exp new)).2 = .casRes true)) ∧
    (∀ {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S] [DecidableEq B]
      {A : FaultProneAlg k S B Val RegVal LState} {tr cfg},
      ValidRun A tr cfg → covRegs cfg ⊆ updatedObjs (runToSharedSteps A (initCfg A) tr)) ∧
    (∀ {n m : ℕ} {S V : Type} (A : AnonRWAlgo m S V)
      (perms : MemPerms n m) (cfg : SysCfg n m S V) (w : List (Fin n)),
      allocateOnUpdateSpace (rwExecToSharedSteps A perms cfg w) ≤
        allocateOnUseSpace (rwExecToSharedSteps A perms cfg w) ∧
      allocateOnUseSpace (rwExecToSharedSteps A perms cfg w) ≤ m) ∧
    (∀ (m : ℕ) (V : Type) (v₀ : V) (mem : Fin m → V),
      (anonScanTree m V v₀).HasDepthLe m ∧ (anonScanTree m V v₀).eval mem = mem) ∧
    (∀ {D V : Type} [Fintype D] [Fintype V] (enc : D → V),
      Function.Injective enc → Fintype.card D ≤ Fintype.card V) ∧
    (∀ {n Γ : ℕ} (cfg : LockCfg n Γ) (tr : List (Fin n × Bool)),
      (lockTraceMoore n Γ).run cfg tr = (runLockList cfg tr).1) :=
  ⟨fun _ => ⟨rfl, fun p l => count_swmrProc_eq_countSteps p l⟩,
   baseAtomicStep_write, valueCAS_bridge_applyRMW,
   fun h => covRegs_subset_updatedObjs h, rwExecToSharedSteps_space_le,
   fun m V v₀ mem => ⟨anonScanTree_hasDepthLe m V v₀, anonScanTree_eval m V v₀ mem⟩,
   fun enc hinj => SignalDetectionSys.card_le_bb_via_succinctDS enc hinj, lockTraceMoore_run_eq⟩

end PNP.ChocklerS17RegisterSpaceAtlas
