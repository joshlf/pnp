/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.HelmiHW16RenamingModelCore
import PNP.HelmiHW16RenamingLowerBoundsCore
import PNP.HelmiHW16OneShotLowerBoundCore
import PNP.HelmiHW16ObsFreeUpperCore
import PNP.HelmiHW16WaitFreeUpperCore

/-!
# Space Bounds for Adaptive Renaming: Unified Theorem Atlas and Errata Witnesses

This capstone module assembles the complete, zero-Mathlib formalization of:
- Maryam Helmi, Lisa Higham, and Philipp Woelfel,
  *"Space Bounds for Adaptive Renaming"*,
  *DISC 2014* (`doi:10.1007/978-3-662-45174-8_21`), full version `arXiv:1603.04067v6`.

## Contents

1. **Unified Theorem Atlas (`Section 1`):**
   - `HelmiHW16Atlas` and `helmiHW16_atlas` bundle all formalized lower bounds, upper bounds,
     sharpness witnesses, and errata witnesses across the shared-memory MWMR model:
     - Long-lived lower bounds (`Theorem 3.3`, `Corollary 3.1`, and `c = n - 1` sharpness).
     - One-shot lower bounds (`Lemma 4.6`, `Theorem 4.7`, `Corollary 4.1`, and `n = 1` sharpness).
     - Obstruction-free unbounded-MWMR upper bounds (atomic solo write bound, `Theorem 6.7`,
       `Corollary 6.1`, and tight `b = n + 1` instantiation).
     - Wait-free bounded-MWMR upper bounds (`Lemma 5.11` / `O(b^4 log b)` write bound,
       `O(b^10 log^2 b)` step bound, `Theorem 5.1`, and `Corollary 5.1` using
       `ceil(sqrt(n)) + 1` bounded registers).
     - All three machine-checked published-paper errata witnesses.
2. **Matching Bounds and Space-Complexity Separations (`Section 2`):**
   - `obsFree_oneShot_lower_bound`, `waitFree_oneShot_tight_register_lb`, and
     `longLived_tight_register_lb`: progress-hierarchy specializations showing that deterministic
     obstruction-free and step-bounded wait-free algorithms inherit all solo-terminating lower
     bounds.
   - `tight_oneShot_register_sandwich`: tight one-shot renaming is sandwiched within one register
     (`n <= m` lower bound for all non-deterministic solo-terminating algorithms vs. `n + 1`
     unbounded MWMR registers constructively via `obsFreeMWMRAlg`, for all `n >= 2`).
   - `longLived_vs_oneShot_additive_comparison`: unified comparison of the long-lived (`n - c`)
     and one-shot (`floor(2(n - c) / (c + 2))`) additive lower bounds, with equality at `c = 0`
     and strict separation for every `c >= 1`.
   - `waitFree_quadratic_vs_tight_separation`: for all `n >= 4`, `ceil(sqrt(n)) + 1 < n` strictly
     separates the `O(sqrt(n))` bounded-register wait-free quadratic renaming algorithm
     (`Corollary 5.1`) from the `n`-register lower bound for tight one-shot renaming
     (`Corollary 4.1`).
   - `f_adaptive_obsFree_vs_longLived_window`: pairs `Corollary 6.1`'s `cor61Threshold n f + 1`
     unbounded-MWMR upper bound with `Theorem 3.3`'s `d + 1` long-lived lower bound whenever
     `f d <= n - 1`.
   - `boundary_sharpness_witnesses`: unified boundary sharpness for `c + 2 <= n` (`Corollary 3.1`)
     and `2 <= n` (`Theorem 4.7` / `Corollary 4.1`).
3. **Machine-Checked Published-Paper Errata and Repaired Contrasts (`Section 3`):**
   - `HelmiHW16ErrataWitnesses` and `helmiHW16_three_errata_witnesses` package all three
     counterexamples to claims in the published full version:
     1. Non-deterministic Algorithm 5 Line 19 infinite solo livelock (`b = 4, n = 3`).
     2. Seven solo writes exceeding `b = 4` under deterministic max-index tie-breaking in
        Algorithm 4/5 (`b = 4, n = 3`), refuting the paper's `<= b` solo-write claim in the proof
        of Theorem 6.7.
     3. Published Algorithm 2 Line 8 omission of `\cup S` violating renaming uniqueness on
        `b = 3, n = 2` via a 30-step reachable execution where both processes own name `1`.
   - `helmiHW16_errata_and_repairs_contrast`: pairs each broken published witness at its exact
     `(n, b)` parameters with the corresponding verified repaired algorithm theorem.
-/

set_option autoImplicit false

namespace PNP.HelmiHW16AdaptiveRenamingAtlas

open PNP.HelmiHW16RenamingModelCore
open PNP.HelmiHW16RenamingLowerBoundsCore
open PNP.HelmiHW16OneShotLowerBoundCore
open PNP.HelmiHW16ObsFreeAtomicCore
open PNP.HelmiHW16ObsFreeUpperCore
open PNP.HelmiHW16WaitFreeAtomicCore
open PNP.HelmiHW16WaitFreeUpperCore

/-! ## Section 1: Unified Theorem Atlas -/

/-- Master theorem bundle covering all adaptive renaming lower bounds, obstruction-free and
wait-free MWMR upper bounds, boundary sharpness witnesses, and published-paper errata witnesses
from Helmi, Higham, and Woelfel. -/
structure HelmiHW16Atlas : Prop where
  -- Theorem 3.3: Long-lived `b`-bounded `f`-adaptive renaming requires `d + 1` registers when
  -- `1 <= d <= n`, `d <= b`, `f` is non-decreasing, and `f d <= n - 1`.
  thm3_3_longLived_lb : forall {n m b d : Nat} {State Val Choice : Type}
      (A : SharedMemAlg n m State Val Choice) {f : Nat -> Nat},
    IsRenamingSpec A b f ->
    IsSoloTerminatingGetName A ->
    IsSoloTerminatingRelName A ->
    (forall x y, x <= y -> f x <= f y) ->
    1 <= d -> d <= n -> d <= b -> f d <= n - 1 ->
    d + 1 <= m
  -- Corollary 3.1: Long-lived `(n - c)`-bounded `(k + c)`-adaptive renaming requires `n - c`
  -- registers for all `c + 2 <= n`.
  cor3_1_longLived_additive : forall {n m c : Nat} {State Val Choice : Type}
      (A : SharedMemAlg n m State Val Choice),
    IsRenamingSpec A (n - c) (fun k => k + c) ->
    IsSoloTerminatingGetName A ->
    IsSoloTerminatingRelName A ->
    c + 2 <= n ->
    n - c <= m
  -- Sharpness of Corollary 3.1 at `c = n - 1`: `0`-register deterministic long-lived solution.
  cor3_1_sharpness : forall (n : Nat), 1 <= n ->
    let A := trivialZeroRegAlg n true
    IsLongLived A /\
    IsRenamingSpec A (n - (n - 1)) (fun k => k + (n - 1)) /\
    IsObstructionFreeGetName A /\
    IsSoloTerminatingGetName A /\
    IsSoloTerminatingRelName A /\
    (0 : Nat) < n - (n - 1)
  -- Lemma 4.6 (quiet-configuration form): cover lower bound for one-shot `(k + c)`-adaptive
  -- renaming from any reachable quiet configuration with at least `2 * c + 2` startable processes.
  lem4_6_quiet_lb : forall {n m c : Nat} {State Val Choice : Type}
      (A : SharedMemAlg n m State Val Choice),
    IsOneShot A ->
    IsRenamingSpec A n (fun k => k + c) ->
    IsSoloTerminatingGetName A ->
    forall {D : Config n m State Val},
      Reachable A D -> IsQuiet A D ->
      2 * c + 2 <= (startableProcs A D).length ->
      (2 * ((startableProcs A D).length - c)) / (c + 2) <= m
  -- Theorem 4.7: One-shot `(k + c)`-adaptive solo-terminating renaming requires at least
  -- `(2 * (n - c)) / (c + 2)` shared registers for all `n >= 2` and `c : Nat`.
  thm4_7_oneShot_lb : forall {n m c : Nat} {State Val Choice : Type}
      (A : SharedMemAlg n m State Val Choice),
    IsOneShot A ->
    IsRenamingSpec A n (fun k => k + c) ->
    IsSoloTerminatingGetName A ->
    2 <= n ->
    (2 * (n - c)) / (c + 2) <= m
  -- Corollary 4.1: Tight (`k`-adaptive) one-shot solo-terminating renaming requires at least `n`
  -- shared registers for all `n >= 2`.
  cor4_1_oneShot_tight : forall {n m : Nat} {State Val Choice : Type}
      (A : SharedMemAlg n m State Val Choice),
    IsOneShot A ->
    IsRenamingSpec A n (fun k => k) ->
    IsSoloTerminatingGetName A ->
    2 <= n ->
    n <= m
  -- Sharpness of Theorem 4.7 and Corollary 4.1 at `n = 1, c = 0`: `0`-register tight solution.
  thm4_7_sharpness_n1 :
    let A := trivialZeroRegAlg 1 false
    IsOneShot A /\
    IsRenamingSpec A 1 (fun k => k) /\
    IsObstructionFreeGetName A /\
    IsSoloTerminatingGetName A /\
    (0 : Nat) < (2 * (1 - 0)) / (0 + 2)
  -- Atomic-scan solo termination bound for repaired Algorithms 4 and 5: at most
  -- `b * (b + 1) / 2 + 1` writes (`2 * (b * (b + 1) / 2 + 1) + 1` steps) from any configuration.
  atom_obsFree_solo_bound : forall {n b : Nat} (hb : 2 <= b) (C : AtomConfig n b) (p : Fin n),
    Exists fun steps => Exists fun ret =>
      steps <= 2 * (b * (b + 1) / 2 + 1) + 1 /\
      (atomExec (pos_of_ge2 hb) C (List.replicate steps p)).proc p = AtomProcState.done ret
  -- Theorem 6.7 (unbounded MWMR rescope): deterministic one-shot obstruction-free `(b - 1)`-bounded
  -- `k`-adaptive renaming over `b >= 2` unbounded MWMR registers (`<= n + b - 1` when `k >= b`).
  thm6_7_obsFree_ub : forall (n b : Nat) (hb : 2 <= b),
    let A := obsFreeMWMRAlg n b (pos_of_ge2 hb)
    IsOneShot A /\
    IsObstructionFreeGetName A /\
    IsRenamingSpec A (b - 1) (fun k => k) /\
    IsRenamingSpec A n (fun k => if k <= b - 1 then k else n + b - 1)
  -- Corollary 6.1: general `f`-adaptive one-shot obstruction-free renaming using at most
  -- `cor61Threshold n f + 1` unbounded MWMR registers.
  cor6_1_obsFree_f_adaptive : forall (n : Nat) (f : Nat -> Nat),
    1 <= n ->
    (forall a b, a <= b -> f a <= f b) ->
    (forall k, 1 <= k -> k <= n -> k <= f k) ->
    f 1 <= n - 1 ->
    let d' := cor61Threshold n f
    let b := if 2 * n <= f n then d' else n + 1
    2 <= b /\ b <= d' + 1 /\
    Exists fun hb : 0 < b =>
      let A := obsFreeMWMRAlg n b hb
      IsOneShot A /\ IsObstructionFreeGetName A /\ IsRenamingSpec A n f
  -- Tight renaming special case of Corollary 6.1: `b = n + 1` unbounded MWMR registers for `n >= 2`.
  cor6_1_tight_n_plus_1 : forall (n : Nat) (hn : 2 <= n),
    cor61Threshold n (fun k => k) = n /\
    let A := obsFreeMWMRAlg n (n + 1) (by omega)
    IsOneShot A /\ IsObstructionFreeGetName A /\ IsRenamingSpec A n (fun k => k)
  -- Lemma 5.11: every process performs at most `totalWriteBound b` writes in atomic-scan
  -- Algorithm 1 (`2 <= b`).
  lem5_11_atom_write_bound : forall {n b : Nat} (hb : 2 <= b) (trace : List (Fin n)) (p : Fin n),
    wfWriteCount (by omega : 0 < b) trace p trace.length <= totalWriteBound b
  -- Pure-`Nat` harmonic write bound: `totalWriteBound b <= 2 * b^4 * (Nat.log2 b + 1)` (`2 <= b`).
  totalWriteBound_log2 : forall (b : Nat), 2 <= b ->
    totalWriteBound b <= 2 * b ^ 4 * (Nat.log2 b + 1)
  -- Pure-`Nat` wait-free step bound: `wfTotalStepBound b <= 31 * b^10 * (Nat.log2 b + 1)^2`.
  wf_step_bound_polylog : forall (b : Nat), 2 <= b ->
    wfTotalStepBound b <= 31 * b ^ 10 * (Nat.log2 b + 1) ^ 2
  -- Theorem 5.1: deterministic step-bounded wait-free one-shot `(b - 1)`-bounded
  -- `(k * (k + 1) / 2)`-adaptive renaming over `b >= 2` bounded MWMR registers.
  thm5_1_waitFree_ub : forall (n b : Nat) (hb : 2 <= b),
    let hb0 : 0 < b := by omega
    let A := wfMWMRAlg n b hb0
    IsOneShot A /\
    IsStepBoundedWaitFree A (wfTotalStepBound b) /\
    IsRenamingSpec A (b - 1) (fun k => k * (k + 1) / 2) /\
    IsRenamingSpec A n (fun k => if k <= b - 1 then k * (k + 1) / 2 else n + b * (b - 1) / 2) /\
    (forall C r, Reachable A C ->
      (C.reg r).seq <= totalWriteBound b /\
      (C.reg r).set.card < b /\
      forall x, (C.reg r).set.mem x -> x < n)
  -- Corollary 5.1: wait-free one-shot `(3 * k^2) / 2`-adaptive renaming over `ceilSqrt n + 1`
  -- bounded MWMR registers for every `n >= 1`.
  cor5_1_waitFree_quadratic : forall (n : Nat), 1 <= n ->
    let b := ceilSqrt n + 1
    let hb : 0 < b := Nat.succ_pos _
    let A := wfMWMRAlg n b hb
    IsOneShot A /\
    IsStepBoundedWaitFree A (wfTotalStepBound b) /\
    IsRenamingSpec A n (fun k => 3 * k * k / 2) /\
    (forall C r, Reachable A C ->
      (C.reg r).seq <= totalWriteBound b /\
      (C.reg r).set.card < b /\
      forall x, (C.reg r).set.mem x -> x < n)
  -- Erratum 1: published non-deterministic Algorithm 5 Line 19 admits an infinite solo livelock
  -- on `b = 4` registers and `n = 3` processes.
  erratum_alg5_line19_livelock :
    let hb4 : 0 < 4 := by decide
    let q : Fin 3 := Fin.mk 0 (by decide)
    let w : Fin 3 := Fin.mk 1 (by decide)
    let p : Fin 3 := Fin.mk 2 (by decide)
    let Cloop := pubAtomExec hb4 (atomInitCfg 3 4) livelockPrefix
    Cloop.reg (Fin.mk 1 (by decide)) = RegVal.mk NamingSet.empty (some w) 1 /\
    Cloop.reg (Fin.mk 2 (by decide)) =
      RegVal.mk (NamingSet.mk (updateFn (fun _ => none) q (some 1))) (some w) 2 /\
    pubAtomExec hb4 Cloop livelockCycle = Cloop /\
    forall k : Nat,
      let sched := (repeatList livelockCycle (k + 1)).take k
      (forall st, Membership.mem sched st -> st.proc = p) /\
      sched.length = k /\
      forall ret : Nat, Not ((pubAtomExec hb4 Cloop sched).proc p = AtomProcState.done ret)
  -- Erratum 2: deterministic max-index Algorithm 4/5 performs `7 > 4 = b` solo writes before
  -- terminating from a reachable `b = 4, n = 3` configuration, refuting the paper's `<= b` claim.
  erratum_thm6_7_seven_writes :
    let hb4 : 0 < 4 := by decide
    let p : Fin 3 := Fin.mk 2 (by decide)
    let Cpre := atomExec hb4 (atomInitCfg 3 4) sevenWritePrefix
    let fullTrace := sevenWritePrefix ++ List.replicate 15 p
    (forall s : Nat, s <= 13 ->
      forall ret : Nat,
        Not ((atomExec hb4 Cpre (List.replicate s p)).proc p = AtomProcState.done ret)) /\
    (atomExec hb4 Cpre (List.replicate 15 p)).proc p = AtomProcState.done 2 /\
    atomWriteCount hb4 fullTrace fullTrace.length -
      atomWriteCount hb4 fullTrace sevenWritePrefix.length = 7 /\
    4 < 7
  -- Erratum 3: published Algorithm 2 Line 8 (omitting `\cup S`) assigns duplicate name `1` to
  -- both distinct processes on `b = 3, n = 2`, refuting `IsRenamingSpec` for every `(b', f)`.
  erratum_alg2_line8_dup_name :
    let hb3 : 0 < 3 := by decide
    let A := pubWFMWMRAlg 2 3 hb3
    let p0 : Fin 2 := Fin.mk 0 (by decide)
    let p1 : Fin 2 := Fin.mk 1 (by decide)
    let Cend := exec A (initCfg A) dupNameSched
    Reachable A Cend /\
    Not (p0 = p1) /\
    OwnsName A Cend p0 1 /\
    OwnsName A Cend p1 1 /\
    forall (b' : Nat) (f : Nat -> Nat), Not (IsRenamingSpec A b' f)

/-- Instantiated theorem atlas bundling every positive lower bound, upper bound, sharpness result,
and published-paper erratum witness for Helmi-Higham-Woelfel adaptive renaming. -/
theorem helmiHW16_atlas : HelmiHW16Atlas where
  thm3_3_longLived_lb := @theorem_3_3_longLived_lower_bound
  cor3_1_longLived_additive := @corollary_3_1_longLived_additive
  cor3_1_sharpness := corollary_3_1_sharpness_ce
  lem4_6_quiet_lb := @lemma_4_6_quiet
  thm4_7_oneShot_lb := @theorem_4_7_oneShot_lower_bound
  cor4_1_oneShot_tight := @corollary_4_1_oneShot_tight
  thm4_7_sharpness_n1 := theorem_4_7_sharpness_ce_n1
  atom_obsFree_solo_bound := @atom_solo_termination_writes
  thm6_7_obsFree_ub := theorem_6_7_obsFree_unbounded_mwmr
  cor6_1_obsFree_f_adaptive := corollary_6_1_obsFree_f_adaptive
  cor6_1_tight_n_plus_1 := corollary_6_1_tight_needs_n_plus_1
  lem5_11_atom_write_bound := @lemma_5_11_all_writes
  totalWriteBound_log2 := totalWriteBound_le_log2
  wf_step_bound_polylog := wfTotalStepBound_le_polylog
  thm5_1_waitFree_ub := theorem_5_1_waitFree_bounded_mwmr
  cor5_1_waitFree_quadratic := corollary_5_1_waitFree_quadratic
  erratum_alg5_line19_livelock := erratum_alg5_line19_livelock_ce
  erratum_thm6_7_seven_writes := erratum_thm6_7_seven_writes_ce
  erratum_alg2_line8_dup_name := erratum_alg2_line8_dup_name_ce

/-! ## Section 2: Matching Bounds and Space-Complexity Separations -/

/-- Every deterministic obstruction-free one-shot `(k + c)`-adaptive renaming algorithm (`n >= 2`)
requires at least `(2 * (n - c)) / (c + 2)` shared registers. -/
theorem obsFree_oneShot_lower_bound {n m c : Nat} {State Val : Type}
    (A : SharedMemAlg n m State Val Unit)
    (hos : IsOneShot A)
    (hspec : IsRenamingSpec A n (fun k => k + c))
    (hof : IsObstructionFreeGetName A)
    (hn : 2 <= n) :
    (2 * (n - c)) / (c + 2) <= m :=
  theorem_4_7_oneShot_lower_bound A hos hspec (obsFree_imp_soloTerminating A hof) hn

/-- Every deterministic step-bounded wait-free one-shot tight (`k`-adaptive) renaming algorithm
(`n >= 2`) requires at least `n` shared registers. -/
theorem waitFree_oneShot_tight_register_lb {n m B : Nat} {State Val : Type}
    (A : SharedMemAlg n m State Val Unit)
    (hos : IsOneShot A)
    (hspec : IsRenamingSpec A n (fun k => k))
    (hwf : IsStepBoundedWaitFree A B)
    (hn : 2 <= n) :
    n <= m :=
  corollary_4_1_oneShot_tight A hos hspec
    (obsFree_imp_soloTerminating A (stepBoundedWaitFree_imp_obsFree A B hwf)) hn

/-- Specialization of Corollary 3.1 to tight (`k`-adaptive) long-lived renaming (`c = 0`): for
every `n >= 2`, every solo-terminating long-lived `n`-bounded `k`-adaptive renaming algorithm
requires at least `n` shared registers. -/
theorem longLived_tight_register_lb {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice)
    (hspec : IsRenamingSpec A n (fun k => k))
    (hget : IsSoloTerminatingGetName A)
    (hrel : IsSoloTerminatingRelName A)
    (hn : 2 <= n) :
    n <= m := by
  have hspec0 : IsRenamingSpec A (n - 0) (fun k => k + 0) := by
    simpa [Nat.sub_zero, Nat.add_zero] using hspec
  have hlb := corollary_3_1_longLived_additive (c := 0) A hspec0 hget hrel (by omega)
  omega

/-- Tight one-shot renaming register sandwich (`n <= m <= n + 1`): for every `n >= 2`,
(1) every non-deterministic solo-terminating one-shot tight renaming algorithm requires at least
`n` registers, while (2) `obsFreeMWMRAlg n (n + 1)` constructively implements deterministic
one-shot obstruction-free (hence solo-terminating) tight renaming in `n + 1` unbounded MWMR
registers, pinning the optimal register count within a gap of `1`. -/
theorem tight_oneShot_register_sandwich (n : Nat) (hn : 2 <= n) :
    (forall {m : Nat} {State Val Choice : Type} (A : SharedMemAlg n m State Val Choice),
      IsOneShot A -> IsRenamingSpec A n (fun k => k) -> IsSoloTerminatingGetName A -> n <= m) /\
    (let A := obsFreeMWMRAlg n (n + 1) (by omega)
     IsOneShot A /\
     IsObstructionFreeGetName A /\
     IsSoloTerminatingGetName A /\
     IsRenamingSpec A n (fun k => k)) /\
    (n + 1) - n = 1 := by
  have hub := (corollary_6_1_tight_needs_n_plus_1 n hn).2
  refine And.intro (fun A hos hspec hsolo => corollary_4_1_oneShot_tight A hos hspec hsolo hn)
    (And.intro ?_ (by omega))
  exact And.intro hub.1 (And.intro hub.2.1
    (And.intro (obsFree_imp_soloTerminating _ hub.2.1) hub.2.2))

/-- Unified comparison of the long-lived (`n - c`) and one-shot (`(2 * (n - c)) / (c + 2)`)
additive lower bounds for `c + 2 <= n`:
- Both bounds hold for their respective algorithm classes.
- The one-shot bound never exceeds the long-lived bound: `(2 * (n - c)) / (c + 2) <= n - c`.
- At `c = 0` (tight renaming), both bounds coincide at `n`.
- For every additive slack `c >= 1`, the long-lived bound is strictly larger:
  `(2 * (n - c)) / (c + 2) < n - c`. -/
theorem longLived_vs_oneShot_additive_comparison (n c : Nat) (hcn : c + 2 <= n) :
    (forall {m : Nat} {State Val Choice : Type} (A : SharedMemAlg n m State Val Choice),
      IsRenamingSpec A (n - c) (fun k => k + c) ->
      IsSoloTerminatingGetName A -> IsSoloTerminatingRelName A -> n - c <= m) /\
    (forall {m : Nat} {State Val Choice : Type} (A : SharedMemAlg n m State Val Choice),
      IsOneShot A -> IsRenamingSpec A n (fun k => k + c) ->
      IsSoloTerminatingGetName A -> (2 * (n - c)) / (c + 2) <= m) /\
    (2 * (n - c)) / (c + 2) <= n - c /\
    (c = 0 -> (2 * (n - c)) / (c + 2) = n - c) /\
    (1 <= c -> (2 * (n - c)) / (c + 2) < n - c) := by
  refine And.intro
    (fun A hspec hget hrel => corollary_3_1_longLived_additive A hspec hget hrel hcn)
    (And.intro
      (fun A hos hspec hsolo => theorem_4_7_oneShot_lower_bound A hos hspec hsolo (by omega))
      (And.intro ?_ (And.intro ?_ ?_)))
  . have hpos : 0 < c + 2 := by omega
    have hmul : 2 * (n - c) <= (c + 2) * (n - c) :=
      Nat.mul_le_mul_right (n - c) (by omega)
    exact (Nat.div_le_iff_le_mul_add_pred hpos).mpr (by omega)
  . intro hc0
    subst hc0
    omega
  . intro hc1
    have hpos : 0 < c + 2 := by omega
    have hmul : 2 * (n - c) < (n - c) * (c + 2) := by
      have hlt : 2 < c + 2 := by omega
      have hnp : 0 < n - c := by omega
      have hstrict := Nat.mul_lt_mul_of_pos_left hlt hnp
      rw [Nat.mul_comm 2 (n - c)]
      exact hstrict
    exact (Nat.div_lt_iff_lt_mul hpos).mpr hmul

/-- Helper: for every `n >= 4`, `ceilSqrt n + 1 < n` (strictly sublinear register count). -/
theorem ceilSqrt_succ_lt_self (n : Nat) (hn : 4 <= n) : ceilSqrt n + 1 < n := by
  have hsq : n <= (n - 2) * (n - 2) := by
    have hmul : (n - 2) * (n - 2) = (n - 4) * (n - 1) + n := by
      have h1 : n - 2 = (n - 4) + 2 := by omega
      have h2 : n - 1 = (n - 4) + 3 := by omega
      rw [h1, h2]
      have hl : ((n - 4) + 2) * ((n - 4) + 2) =
          (n - 4) * (n - 4) + 4 * (n - 4) + 4 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        omega
      have hr : (n - 4) * ((n - 4) + 3) + n =
          (n - 4) * (n - 4) + 3 * (n - 4) + n := by
        rw [Nat.mul_add, Nat.mul_comm (n - 4) 3]
      rw [hl, hr]
      omega
    omega
  unfold ceilSqrt
  by_cases heq : Nat.sqrt n * Nat.sqrt n = n
  . simp only [heq, ite_true]
    have hle : Nat.sqrt n <= n - 2 := by
      by_cases hgt : n - 2 < Nat.sqrt n
      . exfalso
        have hstep : (n - 2 + 1) * (n - 2 + 1) <= Nat.sqrt n * Nat.sqrt n :=
          Nat.mul_le_mul hgt hgt
        have hgt_sq : (n - 2) * (n - 2) < (n - 2 + 1) * (n - 2 + 1) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
          omega
        omega
      . omega
    omega
  . simp only [heq, ite_false]
    have hlt : Nat.sqrt n < n - 2 := by
      by_cases hge : n - 2 <= Nat.sqrt n
      . exfalso
        have hmul_le : (n - 2) * (n - 2) <= Nat.sqrt n * Nat.sqrt n :=
          Nat.mul_le_mul hge hge
        have hsqrt_le : Nat.sqrt n * Nat.sqrt n <= n := Nat.sqrt_le n
        have hforce : Nat.sqrt n * Nat.sqrt n = n := by omega
        exact heq hforce
      . omega
    omega

/-- Strict space separation between quadratic wait-free renaming and tight one-shot renaming:
for every `n >= 4`, letting `b = ceilSqrt n + 1`:
1. `b < n`, so `b` bounded registers are strictly fewer than the `n`-register barrier.
2. No non-deterministic solo-terminating algorithm with `b` registers can solve tight (`k`-adaptive)
   one-shot renaming.
3. Constructively, `wfMWMRAlg n b` solves deterministic step-bounded wait-free one-shot
   `(3 * k^2) / 2`-adaptive renaming over `b` bounded MWMR registers with explicit polylogarithmic
   step bound `wfTotalStepBound b <= 31 * b^10 * (Nat.log2 b + 1)^2` and bounded register sequence
   numbers `<= 2 * b^4 * (Nat.log2 b + 1)`. -/
theorem waitFree_quadratic_vs_tight_separation (n : Nat) (hn : 4 <= n) :
    let b := ceilSqrt n + 1
    let hb : 0 < b := Nat.succ_pos _
    let A := wfMWMRAlg n b hb
    b < n /\
    (forall {State Val Choice : Type} (B : SharedMemAlg n b State Val Choice),
      IsOneShot B -> IsRenamingSpec B n (fun k => k) -> Not (IsSoloTerminatingGetName B)) /\
    IsOneShot A /\
    IsStepBoundedWaitFree A (wfTotalStepBound b) /\
    IsObstructionFreeGetName A /\
    IsSoloTerminatingGetName A /\
    IsRenamingSpec A n (fun k => 3 * k * k / 2) /\
    wfTotalStepBound b <= 31 * b ^ 10 * (Nat.log2 b + 1) ^ 2 /\
    (forall C r, Reachable A C ->
      (C.reg r).seq <= 2 * b ^ 4 * (Nat.log2 b + 1) /\
      (C.reg r).set.card < b /\
      forall x, (C.reg r).set.mem x -> x < n) := by
  intro b hb A
  have hlt : b < n := ceilSqrt_succ_lt_self n hn
  have hcs := ceilSqrt_spec n (by omega)
  have hb2 : 2 <= b := by dsimp only [b]; omega
  have hcor := corollary_5_1_waitFree_quadratic n (by omega)
  have hof : IsObstructionFreeGetName A := stepBoundedWaitFree_imp_obsFree A _ hcor.2.1
  have hsolo : IsSoloTerminatingGetName A := obsFree_imp_soloTerminating A hof
  have hpoly := wfTotalStepBound_le_polylog b hb2
  have hlog := totalWriteBound_le_log2 b hb2
  refine And.intro hlt (And.intro ?_ (And.intro hcor.1 (And.intro hcor.2.1
    (And.intro hof (And.intro hsolo (And.intro hcor.2.2.1 (And.intro hpoly ?_)))))))
  . intro State Val Choice B hos hspec hBsolo
    have hlb := corollary_4_1_oneShot_tight B hos hspec hBsolo (by omega)
    omega
  . intro C r hC
    have hreg := hcor.2.2.2 C r hC
    exact And.intro (Nat.le_trans hreg.1 hlog) hreg.2

/-- Unified `f`-adaptive window comparing obstruction-free upper bounds (`Corollary 6.1`) with
long-lived lower bounds (`Theorem 3.3`): for any `n >= 2` and non-decreasing `f` with
`k <= f k` (`1 <= k <= n`) and `f 1 <= n - 1`:
1. One-shot obstruction-free `n`-bounded `f`-adaptive renaming is constructively solved in
   `b <= cor61Threshold n f + 1` unbounded MWMR registers.
2. Every long-lived solo-terminating `d`-bounded `f`-adaptive renaming algorithm requires at least
   `d + 1` registers for any `1 <= d <= n` with `f d <= n - 1`.
3. Every such `d` lies strictly below the upper-bound threshold `cor61Threshold n f` whenever
   `2 * n <= f n`. -/
theorem f_adaptive_obsFree_vs_longLived_window (n : Nat) (f : Nat -> Nat)
    (hn : 2 <= n)
    (hmono : forall a b, a <= b -> f a <= f b)
    (hge : forall k, 1 <= k -> k <= n -> k <= f k)
    (hf1 : f 1 <= n - 1) :
    let d' := cor61Threshold n f
    let b := if 2 * n <= f n then d' else n + 1
    (2 <= b /\ b <= d' + 1 /\
      Exists fun hb : 0 < b =>
        let A := obsFreeMWMRAlg n b hb
        IsOneShot A /\ IsObstructionFreeGetName A /\ IsRenamingSpec A n f) /\
    (forall (d : Nat), 1 <= d -> d <= n -> f d <= n - 1 ->
      (forall {m : Nat} {State Val Choice : Type} (A : SharedMemAlg n m State Val Choice),
        IsRenamingSpec A d f ->
        IsSoloTerminatingGetName A -> IsSoloTerminatingRelName A -> d + 1 <= m) /\
      (2 * n <= f n -> d < d')) := by
  intro d' b
  have hub := corollary_6_1_obsFree_f_adaptive n f (by omega) hmono hge hf1
  have hth := cor61Threshold_spec n f (by omega)
  refine And.intro hub ?_
  intro d hd1 hdn hfd
  refine And.intro ?_ ?_
  . intro m State Val Choice A hspec hget hrel
    exact theorem_3_3_longLived_lower_bound A hspec hget hrel hmono hd1 hdn (Nat.le_refl d) hfd
  . intro hfn
    have hfd' : 2 * n <= f d' := hth.2.2.2.1 hfn
    by_cases hle : d' <= d
    . have hm := hmono d' d hle
      omega
    . omega

/-- Unified boundary sharpness witnesses for both lower-bound corollaries:
- At `c = n - 1` (`b = 1`, `n >= 1`), `trivialZeroRegAlg n true` solves long-lived renaming in
  `0 < 1` registers (`c + 2 <= n` in Corollary 3.1 is sharp).
- At `n = 1, c = 0`, `trivialZeroRegAlg 1 false` solves one-shot tight renaming in `0 < 1`
  registers (`2 <= n` in Theorem 4.7 and Corollary 4.1 is sharp). -/
theorem boundary_sharpness_witnesses :
    (forall n : Nat, 1 <= n ->
      let A := trivialZeroRegAlg n true
      IsLongLived A /\
      IsRenamingSpec A (n - (n - 1)) (fun k => k + (n - 1)) /\
      IsObstructionFreeGetName A /\
      IsSoloTerminatingGetName A /\
      IsSoloTerminatingRelName A /\
      (0 : Nat) < n - (n - 1)) /\
    (let A := trivialZeroRegAlg 1 false
     IsOneShot A /\
     IsRenamingSpec A 1 (fun k => k) /\
     IsObstructionFreeGetName A /\
     IsSoloTerminatingGetName A /\
     (0 : Nat) < (2 * (1 - 0)) / (0 + 2)) :=
  And.intro corollary_3_1_sharpness_ce theorem_4_7_sharpness_ce_n1

/-! ## Section 3: Machine-Checked Published-Paper Errata and Repaired Contrasts -/

/-- Bundle of all three machine-checked counterexamples to claims in the published full version of
Helmi, Higham, and Woelfel (`arXiv:1603.04067v6`). -/
structure HelmiHW16ErrataWitnesses : Prop where
  -- Erratum 1 (Algorithm 5 Line 19): non-deterministic tie-breaking admits a reachable infinite
  -- solo livelock on `b = 4` registers and `n = 3` processes.
  alg5_line19_livelock :
    let hb4 : 0 < 4 := by decide
    let q : Fin 3 := Fin.mk 0 (by decide)
    let w : Fin 3 := Fin.mk 1 (by decide)
    let p : Fin 3 := Fin.mk 2 (by decide)
    let Cloop := pubAtomExec hb4 (atomInitCfg 3 4) livelockPrefix
    Cloop.reg (Fin.mk 1 (by decide)) = RegVal.mk NamingSet.empty (some w) 1 /\
    Cloop.reg (Fin.mk 2 (by decide)) =
      RegVal.mk (NamingSet.mk (updateFn (fun _ => none) q (some 1))) (some w) 2 /\
    pubAtomExec hb4 Cloop livelockCycle = Cloop /\
    forall k : Nat,
      let sched := (repeatList livelockCycle (k + 1)).take k
      (forall st, Membership.mem sched st -> st.proc = p) /\
      sched.length = k /\
      forall ret : Nat, Not ((pubAtomExec hb4 Cloop sched).proc p = AtomProcState.done ret)
  -- Erratum 2 (Theorem 6.7 proof): even with deterministic maximum-index tie-breaking on
  -- `b = 4, n = 3`, a solo process performs `7 > 4 = b` writes before terminating.
  thm6_7_seven_writes :
    let hb4 : 0 < 4 := by decide
    let p : Fin 3 := Fin.mk 2 (by decide)
    let Cpre := atomExec hb4 (atomInitCfg 3 4) sevenWritePrefix
    let fullTrace := sevenWritePrefix ++ List.replicate 15 p
    (forall s : Nat, s <= 13 ->
      forall ret : Nat,
        Not ((atomExec hb4 Cpre (List.replicate s p)).proc p = AtomProcState.done ret)) /\
    (atomExec hb4 Cpre (List.replicate 15 p)).proc p = AtomProcState.done 2 /\
    atomWriteCount hb4 fullTrace fullTrace.length -
      atomWriteCount hb4 fullTrace sevenWritePrefix.length = 7 /\
    4 < 7
  -- Erratum 3 (Algorithm 2 Line 8): omitting `\cup S` causes duplicate name `1` for both distinct
  -- processes on `b = 3, n = 2`, refuting `IsRenamingSpec` for every `(b', f)`.
  alg2_line8_dup_name :
    let hb3 : 0 < 3 := by decide
    let A := pubWFMWMRAlg 2 3 hb3
    let p0 : Fin 2 := Fin.mk 0 (by decide)
    let p1 : Fin 2 := Fin.mk 1 (by decide)
    let Cend := exec A (initCfg A) dupNameSched
    Reachable A Cend /\
    Not (p0 = p1) /\
    OwnsName A Cend p0 1 /\
    OwnsName A Cend p1 1 /\
    forall (b' : Nat) (f : Nat -> Nat), Not (IsRenamingSpec A b' f)

/-- Unified theorem certifying all three machine-checked errata witnesses for the published
algorithms of Helmi, Higham, and Woelfel. -/
theorem helmiHW16_three_errata_witnesses : HelmiHW16ErrataWitnesses where
  alg5_line19_livelock := erratum_alg5_line19_livelock_ce
  thm6_7_seven_writes := erratum_thm6_7_seven_writes_ce
  alg2_line8_dup_name := erratum_alg2_line8_dup_name_ce

/-- Direct contrast pairing all three broken published behaviors at their exact witness parameters
(`(n, b) = (3, 4)` for Algorithms 4/5 and `(n, b) = (2, 3)` for Algorithm 2) with the verified
repaired algorithms at those same parameters:
1. Published Algorithm 5 Line 19 livelocks on `(3, 4)`, whereas deterministic max-index
   `obsFreeMWMRAlg 3 4` is obstruction-free and solves `3`-bounded tight renaming.
2. Deterministic max-index Algorithm 4/5 performs `7 > 4` solo writes from `sevenWritePrefix` on
   `(3, 4)`, yet always terminates within `2 * (4 * 5 / 2 + 1) + 1 = 23` atomic solo steps
   (`11` solo writes).
3. Published Algorithm 2 Line 8 produces duplicate name `1` on `(2, 3)` (failing `IsRenamingSpec`
   for all `b', f`), whereas repaired `wfMWMRAlg 2 3` is wait-free and satisfies `IsRenamingSpec`
   with bounded register space. -/
theorem helmiHW16_errata_and_repairs_contrast :
    HelmiHW16ErrataWitnesses /\
    (let hb4 : 2 <= 4 := by decide
     let Aobs := obsFreeMWMRAlg 3 4 (pos_of_ge2 hb4)
     IsOneShot Aobs /\
     IsObstructionFreeGetName Aobs /\
     IsRenamingSpec Aobs 3 (fun k => k) /\
     (forall (C : AtomConfig 3 4) (p : Fin 3),
       Exists fun steps => Exists fun ret =>
         steps <= 23 /\
         (atomExec (pos_of_ge2 hb4) C (List.replicate steps p)).proc p =
           AtomProcState.done ret)) /\
    (let hb3 : 0 < 3 := by decide
     let Awf := wfMWMRAlg 2 3 hb3
     IsOneShot Awf /\
     IsStepBoundedWaitFree Awf (wfTotalStepBound 3) /\
     IsRenamingSpec Awf 2 (fun k => k * (k + 1) / 2)) := by
  have hobs := theorem_6_7_obsFree_unbounded_mwmr 3 4 (by decide)
  have hwf := theorem_5_1_waitFree_bounded_mwmr 2 3 (by decide)
  refine And.intro helmiHW16_three_errata_witnesses (And.intro ?_ ?_)
  . refine And.intro hobs.1 (And.intro hobs.2.1 (And.intro hobs.2.2.1 ?_))
    intro C p
    cases atom_solo_termination_writes (by decide : 2 <= 4) C p with
    | intro steps hsteps =>
      cases hsteps with
      | intro ret hret =>
        exact Exists.intro steps (Exists.intro ret (And.intro (by omega) hret.2))
  . exact And.intro hwf.1 (And.intro hwf.2.1 hwf.2.2.1)

end PNP.HelmiHW16AdaptiveRenamingAtlas
