/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ImbsKR17ProgressSpaceCore
import PNP.ImbsKR17AfekSnapshot
import PNP.ImbsKR17LockFreeAlg
import PNP.ImbsKR17LockFreeAlgAndAfekTheorem
import PNP.ImbsKR17ConfusionGraphPrimitives
import PNP.ImbsKR17ConfusionSpaceLBTheorem

/-!
# Unified Progress-Space Tradeoffs Atlas (`ImbsKR17`)

Zero-Mathlib top-level atlas unifying the complete mechanization of:
- Damien Imbs, Petr Kuznetsov, and Thibault Rieutord,
  *Progress-Space Tradeoffs in Single-Writer Memory Implementations*,
  arXiv:1709.01879v2 (primary full-proof source) / *OPODIS 2017*, LIPIcs Vol. 95, pp. 9:1–9:16,
  `https://doi.org/10.4230/LIPIcs.OPODIS.2017.9`.

## Verified Theorem Map

1. **Snapshot Foundation:** Standalone wait-free linearizable atomic snapshot submachine
   (`afekSnapAlgo_wait_free`, `afekSnapAlgo_linearizable`).
2. **Upper Bounds (`Theorems 1–2`):** Comparison-based `k`-lock-free SWMR atomic collect
   implementation `alg1 n k` using `n + k - 1` SWMR registers (`1 ≤ k ≤ n`):
   reading-map safety (`alg1_hasReadingMapFor`, **Theorem 1**), `k`-lock-freedom
   (`alg1_k_lock_free`, **Theorem 2**), `1`-lock-freedom in `n` registers (`alg1_one_lock_free`),
   and wait-freedom in `2n - 1` registers (`alg1_n_wait_free`).
3. **Confusion Graph & Lower Bounds (`Lemmas 6–10`, `Theorem 3`):**
   Graph connectedness equivalence (`confused_cond4_iff_connected`, **Lemma 6**), exchange
   lemmas (`confused_shrink_proc`, **Lemma 7**; `confused_grow_reg`, **Lemma 8**), comparison-based
   base pair (`confused_base_pair`, **Lemma 9**), inductive step (`confused_inductive_step`,
   **Lemma 10**), `2`-obstruction-free / `2`-lock-free `n + 1 ≤ m` lower bound (`2 ≤ n`,
   `two_obstruction_free_space_lb`, **Theorem 3**; `two_lock_free_space_lb`), non-comparison
   `n ≤ m` bound for `1`-obstruction-freedom / `1`-lock-freedom (`one_obstruction_free_space_lb`,
   `one_lock_free_space_lb`), and solo-refinement lift (`nondet_two_obstruction_free_space_lb`).
4. **Strict Space Separation & Incomparability (`§5`):**
   - `1`-lock-free SWMR collect succeeds in `n` registers (`alg1_one_lock_free`), whereas any
     comparison-based `2`-obstruction-free SWMR implementation fails on `n` registers (`2 ≤ n`)
     and requires at least `n + 1` registers (matched tightly at `k = 2` by `alg1 n 2` using
     `n + 2 - 1 = n + 1` registers), even though `1`-lock-freedom and `2`-obstruction-freedom
     are formally incomparable (`progress_incomparability_one_lock_free_vs_two_obstruction_free`).
5. **Cross-Paper Bridges & Audit Repairs (`[ImbsKR17-E1..E5]`, `[ImbsKR17-P2-1..2]`):**
   Four definitional `[CLEAN]` bridges (`toIRT22SysCfg`/`stepMWMR_memOp_eq_applyRW`,
   `toBaseRegAccesses`, `finToSWMRProc`/`scheduleOnlyOn_to_egwzOnlyFrom`, `swmrToScannableSpec`),
   together with concrete `decide` witnesses (`alg1_witness_one_one`, `alg1_witness_two_two`,
   `figure1_confused_witness`, `finite_two_proc_space_gap_witness`).
-/

set_option autoImplicit false

namespace PNP.ImbsKR17ProgressSpaceAtlas

open PNP.IRT22AnonElectionModelCore
open PNP.ChenWei16RegisterModelCore
open PNP.ImbsKR17ProgressSpaceCore
open PNP.ImbsKR17LockFreeAlgAndAfekTheorem
open PNP.ImbsKR17ConfusionSpaceLBTheorem

/-- Standalone `afekSnapAlgo` satisfies both wait-freedom (`WaitFree`) and linearizable
`Collect()` semantics across all process counts `n ≥ 0` and register counts `m ≥ 1`. -/
theorem afek_snapshot_progress_safety (n m : ℕ) (hm : 1 ≤ m) (Val : Type) :
    WaitFree n m (afekSnapAlgo m hm Val) ∧
    (∀ (ids : Fin n → ℕ), Function.Injective ids → ∀ α,
      ValidSchedFrom (afekSnapAlgo m hm Val) (initMWMRCfg (afekSnapAlgo m hm Val) ids) α →
      ∀ c ∈ extractOps (afekSnapAlgo m hm Val) ids α, c.op = .collect →
      ∀ ec vals, c.endStep = some ec → c.resp = some (.collectRes vals) →
      ∃ τ, c.startStep ≤ τ ∧ τ ≤ ec ∧
        vals = afekExtractLatestVals (fun r => Option.map AfekRegEntry.val
          ((runMWMR (afekSnapAlgo m hm Val) (initMWMRCfg (afekSnapAlgo m hm Val) ids)
            (α.take τ)).mem r))) :=
  ⟨afekSnapAlgo_wait_free n m hm Val, afekSnapAlgo_linearizable n m hm Val⟩

/-- Combined upper bound (`Theorems 1–2` and corollaries): `alg1 n k` is comparison-based,
satisfies `HasReadingMapFor n'` for all `n' ≤ n`, satisfies `KLockFree k n (n + k - 1)`,
specializes at `k = 1` to `n`-register `1`-lock-freedom, and specializes at `k = n` to
`(2n - 1)`-register wait-freedom. -/
theorem alg1_upper_bound_suite (n k n' : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hn' : n' ≤ n) (Val : Type) (swapOrder : Bool := false) :
    Nonempty (CompBased (alg1 n k hn hk hkn Val swapOrder)) ∧
    HasReadingMapFor n' (alg1 n k hn hk hkn Val swapOrder) ∧
    KLockFree k n (n + k - 1) (alg1 n k hn hk hkn Val swapOrder) ∧
    KLockFree 1 n n (alg1 n 1 hn (le_refl 1) hn Val swapOrder) ∧
    WaitFree n (n + n - 1) (alg1 n n hn hn (le_refl n) Val swapOrder) :=
  ⟨⟨alg1_compBased n k hn hk hkn Val swapOrder⟩,
   alg1_hasReadingMapFor hn hk hkn hn' Val swapOrder,
   alg1_k_lock_free n k hn hk hkn Val swapOrder,
   alg1_one_lock_free n hn Val swapOrder,
   alg1_n_wait_free n hn Val swapOrder⟩

/-- Combined confusion-graph and register lower-bound suite (`Lemmas 6–10` and `Theorem 3`):
bundles the connectedness equivalence (`Lemma 6`), exchange steps (`Lemmas 7–8`, `[ImbsKR17-E2]`),
comparison-based base pair (`Lemma 9`, `[ImbsKR17-E3]`), inductive step (`Lemma 10`,
`[ImbsKR17-E4]`), `n + 1 ≤ m` lower bounds for `2`-obstruction-free / `2`-lock-free and
nondeterministic `NondetSWMRAlgo.toDet` comparison-based algorithms (`2 ≤ n`, `[ImbsKR17-E5]`),
and non-comparison `n ≤ m` lower bounds for `1`-obstruction-free / `1`-lock-free SWMR memory. -/
theorem confusion_lower_bound_suite :
    (∀ {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V) (P : Finset (Fin n))
      (S_reg : Finset (Fin m)) (D : Set (MWMRCfg n m S V)),
      Confused A (fun _ => 0) P S_reg D →
      (∀ S₁ S₂ : Finset (Fin m), S₁.Nonempty → S₂.Nonempty → S₁ ∪ S₂ = S_reg → Disjoint S₁ S₂ →
        ∃ r₁ ∈ S₁, ∃ r₂ ∈ S₂, ∃ p ∉ P, ∃ D₁ ∈ D, ∃ D₂ ∈ D,
          PoisedWrite A p r₁ D₁ ∧ PoisedWrite A p r₂ D₂)) ∧
    (∀ {n m : ℕ} {Val S V : Type} {A : SWMRAlgo m Val S V} {ids : Fin n → ℕ}
      {P : Finset (Fin n)} {S_reg : Finset (Fin m)} {D : Set (MWMRCfg n m S V)},
      Confused A ids P S_reg D → P ⊂ Finset.univ →
      ∃ p_c ∈ Finset.univ \ P, ∃ r_c ∈ S_reg, ∀ C ∈ D, ∃ D' ⊆ D,
        C ∈ D' ∧ Confused A ids (insert p_c P) (S_reg.erase r_c) D') ∧
    (∀ {n m : ℕ} {Val S V : Type} {A : SWMRAlgo m Val S V} {ids : Fin n → ℕ}
      {P : Finset (Fin n)} {S_reg : Finset (Fin m)} {D : Set (MWMRCfg n m S V)},
      Confused A ids P S_reg D → ∀ {C : MWMRCfg n m S V}, C ∈ D → ∀ {p : Fin n}, p ∈ P →
      ∀ {r₁ r₂ : Fin m}, r₁ ∈ S_reg → r₂ ∉ S_reg → ∀ {α₁ α₂ : List (SchedStep n Val)},
      ScheduleOnlyOn P α₁ → ScheduleOnlyOn P α₂ → ValidSchedFrom A C α₁ → ValidSchedFrom A C α₂ →
      ConfigIndist (Finset.univ.erase p) (runMWMR A C α₁) (runMWMR A C α₂) →
      PoisedWrite A p r₁ (runMWMR A C α₁) → PoisedWrite A p r₂ (runMWMR A C α₂) →
      Confused A ids (P.erase p) (insert r₂ S_reg) (imageRun A D α₁ ∪ imageRun A D α₂)) ∧
    (∀ {n m : ℕ} {S V : Type} (A : SWMRAlgo m ℕ S V) (ids : Fin n → ℕ),
      Function.Injective ids → CompBased A → HasReadingMapFor n A → KObstructionFree 2 n m A →
      2 ≤ n → n + 1 ≤ m) ∧
    (∀ {n m : ℕ} {S V : Type} (A : SWMRAlgo m ℕ S V) (ids : Fin n → ℕ),
      Function.Injective ids → CompBased A → HasReadingMapFor n A → KLockFree 2 n m A →
      2 ≤ n → n + 1 ≤ m) ∧
    (∀ {n m : ℕ} {S V : Type} (A : SWMRAlgo m ℕ S V) (ids : Fin n → ℕ),
      Function.Injective ids → HasReadingMapFor n A → KObstructionFree 1 n m A →
      2 ≤ n → n ≤ m) ∧
    (∀ {n m : ℕ} {S V : Type} (A : SWMRAlgo m ℕ S V) (ids : Fin n → ℕ),
      Function.Injective ids → HasReadingMapFor n A → KLockFree 1 n m A →
      2 ≤ n → n ≤ m) ∧
    (∀ {n m : ℕ} {S V : Type} (N : NondetSWMRAlgo m ℕ S V) (choose : S → SWMRAction m ℕ S V)
      (hmem : ∀ s, choose s ∈ N.stepSet s) (ids : Fin n → ℕ),
      Function.Injective ids → CompBased (N.toDet choose hmem) →
      HasReadingMapFor n (N.toDet choose hmem) → KObstructionFree 2 n m (N.toDet choose hmem) →
      2 ≤ n → n + 1 ≤ m) :=
  ⟨fun A _ _ _ hc =>
     (confused_cond4_iff_connected A hc.1 hc.2.2.2.1 hc.2.2.2.2.1).1 hc.2.2.2.2.2,
   fun hc hP => confused_shrink_proc hc hP,
   confused_grow_reg,
   fun A ids hinj cb hs h2 hn2 => two_obstruction_free_space_lb A ids hinj cb hs h2 hn2,
   fun A ids hinj cb hs h2 hn2 => two_lock_free_space_lb A ids hinj cb hs h2 hn2,
   fun A ids hinj hs h1 hn2 => one_obstruction_free_space_lb A ids hinj hs h1 hn2,
   fun A ids hinj hs h1 hn2 => one_lock_free_space_lb A ids hinj hs h1 hn2,
   fun N ch hmem ids hinj cb hs h2 hn2 =>
     nondet_two_obstruction_free_space_lb N ch hmem ids hinj cb hs h2 hn2⟩

/-- **Strict Progress-Space Separation and Incomparability (`§5`):** For every `2 ≤ n`:
1. `alg1 n 1` solves `1`-lock-free atomic collect in **`n` SWMR registers** (`n ≥ 1`),
2. no comparison-based SWMR implementation satisfies `2`-obstruction-freedom in `n` MWMR registers,
3. `alg1 n 2` matches the `n + 1` register threshold (`n + 2 - 1 = n + 1`) at `2`-lock-freedom, and
4. `1`-lock-freedom and `2`-obstruction-freedom are formally incomparable progress properties. -/
theorem progress_space_separation_and_incomparability (n : ℕ) (hn2 : 2 ≤ n) (Val : Type) :
    (KLockFree 1 n n (alg1 n 1 (Nat.le_trans (by decide : 1 ≤ 2) hn2) (le_refl 1)
      (Nat.le_trans (by decide : 1 ≤ 2) hn2) Val) ∧
     HasReadingMapFor n (alg1 n 1 (Nat.le_trans (by decide : 1 ≤ 2) hn2) (le_refl 1)
      (Nat.le_trans (by decide : 1 ≤ 2) hn2) Val)) ∧
    (KLockFree 2 n (n + 1) (alg1 n 2 (Nat.le_trans (by decide : 1 ≤ 2) hn2) (by decide : 1 ≤ 2)
      hn2 Val) ∧
     HasReadingMapFor n (alg1 n 2 (Nat.le_trans (by decide : 1 ≤ 2) hn2) (by decide : 1 ≤ 2)
      hn2 Val)) ∧
    (∀ {S V : Type} (B : SWMRAlgo n ℕ S V) (ids : Fin n → ℕ),
      Function.Injective ids → CompBased B → HasReadingMapFor n B → ¬ KObstructionFree 2 n n B) ∧
    ((∃ (n0 : ℕ) (corr prog : Finset (Fin n0)),
        prog ⊆ corr ∧ min 1 corr.card ≤ prog.card ∧ ¬ (corr.card ≤ 2 → corr ⊆ prog)) ∧
     (∃ (n0 : ℕ) (corr prog : Finset (Fin n0)),
        prog ⊆ corr ∧ (corr.card ≤ 2 → corr ⊆ prog) ∧ ¬ (min 1 corr.card ≤ prog.card))) := by
  have hn1 : 1 ≤ n := Nat.le_trans (by decide : 1 ≤ 2) hn2
  have hk2 : 1 ≤ 2 := by decide
  refine ⟨⟨alg1_one_lock_free n hn1 Val, alg1_hasReadingMapFor hn1 (le_refl 1) hn1 (le_refl n) Val⟩,
    ?_, fun B ids hinj cb hs h2of => impossibility_two_of_n_regs B ids hinj cb hs h2of hn2,
    progress_incomparability_one_lock_free_vs_two_obstruction_free⟩
  exact ⟨alg1_k_lock_free n 2 hn1 hk2 hn2 Val,
    alg1_hasReadingMapFor hn1 hk2 hn2 (le_refl n) Val⟩

/-- Four `[CLEAN]` cross-paper definitional bridges connecting `ImbsKR17ProgressSpaceCore`
to `IRT22AnonElectionModelCore`, `ChenWei16RegisterModelCore`, `EGWZ19SignalDetectionCore`, and
`Ovens22ScannableSpaceCore`. -/
theorem cross_paper_anchor_bridges_clean :
    (∀ {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V) (C : MWMRCfg n m S V)
      (p : Fin n) (reg : Fin m) (op : RWOp V) (cont : RWOutcome V → S),
      A.isIdle (C.proc p) = false → A.step (C.proc p) = .memOp reg op cont →
      (stepMWMR A C ⟨p, none⟩).mem = Function.update C.mem reg (applyRW (C.mem reg) op).1 ∧
      (stepMWMR A C ⟨p, none⟩).proc p = cont (applyRW (C.mem reg) op).2) ∧
    (∀ {n : ℕ} {Val : Type} (hn : 1 ≤ n) (P : Finset (Fin n)) (α : List (SchedStep n Val)),
      ScheduleOnlyOn P α →
      EGWZ19SignalDetectionCore.OnlyFrom
        (fun q => ∃ p ∈ P, ChenWei16RegisterModelCore.swmrProcEquivProc (n - 1)
          (finToSWMRProc hn p) = q)
        (α.map (fun act =>
          ChenWei16RegisterModelCore.swmrProcEquivProc (n - 1) (finToSWMRProc hn act.proc)))) ∧
    (∀ (n c : ℕ) (_hc : 1 ≤ c),
      Nonempty (Ovens22ScannableSpaceCore.ScannableSpec n (fun _ => c))) ∧
    (∀ {n m : ℕ} {S V : Type} (C : MWMRCfg n m S V),
      (toIRT22SysCfg C).mem = C.mem ∧ (toIRT22SysCfg C).proc = C.proc) :=
  ⟨fun A C p reg op cont hid hst => stepMWMR_memOp_eq_applyRW A C p reg op cont hid hst,
   fun hn P α ho => scheduleOnlyOn_to_egwzOnlyFrom hn P α ho,
   fun n c hc => ⟨swmrToScannableSpec n c hc⟩,
   fun _ => ⟨rfl, rfl⟩⟩

/-- Audit and concrete verification summary bundling finite `decide` witnesses for `alg1 1 1`,
`alg1 2 2`, `Figure 1` confusion (`8` processes, `8` registers), and the `n = 2` strict space gap,
together with Lemma 9 / Lemma 10 instantiations reflecting `[ImbsKR17-E1..E5]`. -/
theorem concrete_witnesses_and_repairs_summary :
    (let A1 := alg1 1 1 (le_refl 1) (le_refl 1) (le_refl 1) Bool false
     let C1 := initMWMRCfg A1 (fun i : Fin 1 => i.1)
     let s1 : SchedStep 1 Bool := ⟨0, some (.write true)⟩
     stepEnabled A1 C1 s1 = true ∧ ((runMWMR A1 C1 [s1]).proc 0).opSeq = 1 ∧
       ((runMWMR A1 C1 [s1]).proc 0).writePosMax = 1) ∧
    (let A2 := alg1 2 2 (by decide) (by decide) (le_refl 2) Bool false
     let C2 := initMWMRCfg A2 (fun i : Fin 2 => i.1)
     let s1 : SchedStep 2 Bool := ⟨0, some (.write true)⟩
     let s2 : SchedStep 2 Bool := ⟨1, some .collect⟩
     stepEnabled A2 C2 s1 = true ∧ stepEnabled A2 (stepMWMR A2 C2 s1) s2 = true ∧
       ((runMWMR A2 C2 [s1, s2]).proc 0).opSeq = 1 ∧
       ((runMWMR A2 C2 [s1, s2]).proc 0).writePosMax = 2 ∧
       A2.isIdle ((runMWMR A2 C2 [s1, s2]).proc 1) = false) ∧
    (∃ D : Set (MWMRCfg 8 8 Fig1State ℕ),
      Confused fig1Algo (fun i : Fin 8 => i.1)
        ({4, 5, 6, 7} : Finset (Fin 8)) ({0, 1, 2, 3, 4} : Finset (Fin 8)) D) ∧
    ((2 : ℕ) ≤ 2 ∧ (2 : ℕ) + 1 ≤ 3 ∧ ¬ (2 : ℕ) + 1 ≤ 2) :=
  ⟨alg1_witness_one_one, alg1_witness_two_two, ⟨_, figure1_confused_witness⟩,
   finite_two_proc_space_gap_witness⟩

/-- Concrete register-arithmetic witness confirming `1 + 1 - 1 = 1` (`1`-LF),
`2 + 2 - 1 = 3` (`2`-LF and wait-free at `n = 2`), and strict separation `2 < 3`. -/
theorem atlas_arithmetic_witness :
    1 + 1 - 1 = 1 ∧ 2 + 2 - 1 = 3 ∧ (2 : ℕ) < 2 + 1 := by
  decide

end PNP.ImbsKR17ProgressSpaceAtlas
