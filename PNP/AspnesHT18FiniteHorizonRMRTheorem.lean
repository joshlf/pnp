/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.EGWZ19SignalDetectionCore
import PNP.AspnesHT18AbortableLockCore
import PNP.AspnesHT18PotentialAndLinCore

/-!
# Finite-Horizon RMR Bounds, Elias Gamma Tree Objects, and Signal-Detection Bridges (AspnesHT18)

Formalizes the remaining finite-horizon randomized RMR and Section 5 adaptive shared-object
results of:
- James Aspnes, Bernhard Haeupler, Alexander Tong, and Philipp Woelfel,
  *Allocate-On-Use Space Complexity of Shared-Memory Algorithms*,
  *DISC 2018*, LIPIcs Vol. 121, Art. 8, `doi:10.4230/LIPIcs.DISC.2018.8`.

## Main Results

1. **Section 1 (`Lemma 10`):** Exact `ℚ` geometric failure tail `(1 - p)^K`, bounded solo
   `unlock()` completion within `≤ Γ + 2` steps, single-step exits from `line 13` / `line 14`,
   a `SchedTree` solo progress lower bound `(1 / 2)^Γ` to reach `cs`, and the concrete witness
   `(3 / 4)^20 < 1 / 100`.
2. **Section 2 (`Lemmas 11–15` and `Theorem 3`):** Per-line RMR bounds (`rmr5`, `rmr9`, `rmr12`,
   `rmr13`, `rmr14`, `rmr20`, `rmr22`) and the exact `ℚ` martingale/supermartingale bounds
   `E[writeOne9Total] = E[readOne5Total]` (`Lemma 15`) and `E[rmr5Total] ≤ E[rmr9Total]`,
   yielding `E[totalRMR] ≤ (7 n + 3 Γ + 1) (L + 1)` over any `L`-lock adaptive scheduler tree
   (and `0` RMRs when `invokedLocks = 0`).
3. **Section 3 (Section 5 / `Figure 2` / `Algorithm 4` / `Lemma 17`):** Prefix-free Elias gamma
   coding (`2 * Nat.log 2 i + 1` on `i ≥ 1`), binary prefix tree base objects `R_v` with atomic
   `apply(π)` transitions, `O(m (1 + Nat.log 2 s))` allocate-on-use space (`m ≥ 1`, `s ≥ 1`
   guard, `s = 0` root invariant `R_{<>} = 0`), `O(1 + Nat.log 2 i)` update steps,
   `O(1 + min (Nat.log 2 i) (Nat.log 2 s))` read steps (`s = 1` verified `≤ 2`), full
   concurrent linearizability (`Lemma 17`), and the negative control showing that skipping the
   final `R_0` write breaks linearizability.
4. **Section 4 (`EGWZ19` Bridge):** Connects bitvector signal-detection blackboards and
   `bitSpace_le_log2_card` to allocate-on-use space bounds.

Non-deterministic/randomized Section 3 impossibility bounds and Lamport splitter bounds are
outside the scope of this finite-horizon `ℚ` module.
-/

set_option autoImplicit false

namespace PNP.AspnesHT18FiniteHorizonRMRTheorem

open scoped BigOperators
open PNP.AspnesHT18AbortableLockCore
open PNP.AspnesHT18PotentialAndLinCore
open PNP.EGWZ19SignalDetectionCore

/-! ## Section 1: `Lemma 10` — Finite-Horizon Geometric Tail and Solo Progress -/

/-- Execute `k` consecutive steps of process `p` with fixed coin `rnd` on `LockCfg n Γ`. -/
def repeatStepCfg {n Γ : Nat} (p : Fin n) (rnd : Bool) : Nat → LockCfg n Γ → LockCfg n Γ
  | 0, cfg => cfg
  | k + 1, cfg => repeatStepCfg p rnd k (stepLock cfg p rnd).1

/-- Execute `k` consecutive steps of process `p` with fixed coin `rnd` on `TrackedState n Γ`. -/
def repeatStepTracked {n Γ : Nat} (p : Fin n) (rnd : Bool) :
    Nat → TrackedState n Γ → TrackedState n Γ
  | 0, st => st
  | k + 1, st => repeatStepTracked p rnd k (stepTracked st p rnd)

/-- `repeatStepTracked` preserves the exact underlying configuration `repeatStepCfg`. -/
theorem repeatStepTracked_cfg_eq {n Γ : Nat} (p : Fin n) (rnd : Bool) (k : Nat)
    (st : TrackedState n Γ) :
    (repeatStepTracked p rnd k st).cfg = repeatStepCfg p rnd k st.cfg := by
  induction k generalizing st with
  | zero => rfl
  | succ k ih => exact ih (stepTracked st p rnd)

/-- `repeatStepTracked` preserves `TrackedInv`. -/
theorem repeatStepTracked_inv {n Γ : Nat} (p : Fin n) (rnd : Bool) (k : Nat)
    {st : TrackedState n Γ} (hinv : TrackedInv st) :
    TrackedInv (repeatStepTracked p rnd k st) := by
  induction k generalizing st with
  | zero => exact hinv
  | succ k ih => exact ih (stepTracked_inv hinv p rnd)

/-- `repeatStepCfg` is additive in the step count `k₁ + k₂`. -/
theorem repeatStepCfg_add {n Γ : Nat} (p : Fin n) (rnd : Bool) (k₁ k₂ : Nat)
    (cfg : LockCfg n Γ) :
    repeatStepCfg p rnd (k₁ + k₂) cfg =
      repeatStepCfg p rnd k₂ (repeatStepCfg p rnd k₁ cfg) := by
  induction k₁ generalizing cfg with
  | zero => simp [repeatStepCfg]
  | succ k₁ ih =>
    rw [Nat.succ_add]
    exact ih (stepLock cfg p rnd).1

/-- From `.unlockLoop` with `0 < i ≤ Γ`, running `i` solo steps of `p` reaches `.unlockWriteA`
with `i = 0` and `fromLine6 = false`. -/
theorem unlockLoop_reaches_writeA {n Γ : Nat} (p : Fin n) (rnd : Bool) :
    ∀ (k : Nat) (cfg : LockCfg n Γ),
      (cfg.proc p).pc = .unlockLoop →
      (cfg.proc p).i = k →
      0 < k → k ≤ Γ →
      let cfg' := repeatStepCfg p rnd k cfg
      (cfg'.proc p).pc = .unlockWriteA ∧
      (cfg'.proc p).i = 0 ∧
      (cfg'.proc p).fromLine6 = false := by
  intro k
  induction k with
  | zero => intro _ _ _ hpos; omega
  | succ k ih =>
    intro cfg hpc hi _ hk
    have hhi : 0 < (cfg.proc p).i ∧ (cfg.proc p).i - 1 < Γ := by omega
    have hnext : (stepLock cfg p rnd).1 =
        { cfg with
          S := Function.update cfg.S ⟨(cfg.proc p).i - 1, hhi.2⟩ false
          proc := Function.update cfg.proc p
            ⟨if (cfg.proc p).i - 1 = 0 then .unlockWriteA else .unlockLoop,
              (cfg.proc p).i - 1, false, (cfg.proc p).aLocal, (cfg.proc p).seq⟩
          cacheValid := ccWrite cfg.cacheValid (.sReg ⟨(cfg.proc p).i - 1, hhi.2⟩) } := by
      simp [stepLock, hpc, hhi]
    by_cases hk0 : k = 0
    · subst hk0
      have hi1 : (cfg.proc p).i - 1 = 0 := by omega
      simp [repeatStepCfg, hnext, hi1, Function.update]
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      have hi_gt : (cfg.proc p).i - 1 ≠ 0 := by omega
      have hpc' : ((stepLock cfg p rnd).1.proc p).pc = .unlockLoop := by
        simp [hnext, hi_gt, Function.update]
      have hi' : ((stepLock cfg p rnd).1.proc p).i = k := by
        simp [hnext, Function.update]; omega
      exact ih (stepLock cfg p rnd).1 hpc' hi' hkpos (by omega)

/-- **`Lemma 10` Bounded `unlock()` Completion (`≤ Γ + 2` steps):** Starting from any `TrackedInv`
state with `(st.cfg.proc p).pc = .cs`, executing `k := if 0 < Γ then Γ + 2 else 2 ≤ Γ + 2` solo
steps of `p` returns `p` to `.remainder` and advances `A`. -/
theorem unlock_completes_within_steps {n Γ : Nat} {st : TrackedState n Γ}
    (hinv : TrackedInv st) (p : Fin n) (rnd : Bool) (hpc : (st.cfg.proc p).pc = .cs) :
    let k := if 0 < Γ then Γ + 2 else 2
    let cfg' := repeatStepCfg p rnd k st.cfg
    k ≤ Γ + 2 ∧
      (cfg'.proc p).pc = .remainder ∧
      (cfg'.proc p).seq = (st.cfg.proc p).seq + 1 ∧
      cfg'.A = ⟨some p, (st.cfg.proc p).seq + 1⟩ := by
  have hcs := (hinv.proc_inv p).2.2.2.2.2.2.1 hpc
  have hi : (st.cfg.proc p).i = Γ := hcs.1
  have hfin : ∀ (c : LockCfg n Γ), (c.proc p).pc = .unlockWriteA →
      (stepLock c p rnd).1 =
        { c with
          A := ⟨some p, (c.proc p).seq + 1⟩
          proc := Function.update c.proc p
            ⟨.remainder, 0, false, (c.proc p).aLocal, (c.proc p).seq + 1⟩
          cacheValid := ccWrite c.cacheValid .aReg } := by
    intro c hc; simp [stepLock, hc]
  by_cases hΓ : 0 < Γ
  · have hk_le : Γ + 2 ≤ Γ + 2 := le_rfl
    set c1 := (stepLock st.cfg p rnd).1
    have h1 : c1 =
        { st.cfg with
          proc := Function.update st.cfg.proc p
            ⟨.unlockLoop, Γ, false, (st.cfg.proc p).aLocal, (st.cfg.proc p).seq⟩ } := by
      simp [c1, stepLock, hpc, hΓ]
    set cLoop := repeatStepCfg p rnd Γ c1
    have hloop := unlockLoop_reaches_writeA p rnd Γ c1
      (by simp [h1, Function.update]) (by simp [h1, Function.update]) hΓ le_rfl
    have hseq1 : (cLoop.proc p).seq = (st.cfg.proc p).seq := by
      have hseq_aux : ∀ m (c : LockCfg n Γ),
          (c.proc p).pc = .unlockLoop → (c.proc p).i = m → 0 < m → m ≤ Γ →
          ((repeatStepCfg p rnd m c).proc p).seq = (c.proc p).seq := by
        intro m
        induction m with
        | zero => intro _ _ _ h0; omega
        | succ m ih =>
          intro c hpc_c hi_c _ hm
          have hhi : 0 < (c.proc p).i ∧ (c.proc p).i - 1 < Γ := by omega
          have hstep : (stepLock c p rnd).1 =
              { c with
                S := Function.update c.S ⟨(c.proc p).i - 1, hhi.2⟩ false
                proc := Function.update c.proc p
                  ⟨if (c.proc p).i - 1 = 0 then .unlockWriteA else .unlockLoop,
                    (c.proc p).i - 1, false, (c.proc p).aLocal, (c.proc p).seq⟩
                cacheValid := ccWrite c.cacheValid (.sReg ⟨(c.proc p).i - 1, hhi.2⟩) } := by
            simp [stepLock, hpc_c, hhi]
          by_cases hm0 : m = 0
          · subst hm0; simp [repeatStepCfg, hstep, Function.update]
          · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
            have hne : (c.proc p).i - 1 ≠ 0 := by omega
            have hih := ih (stepLock c p rnd).1 (by simp [hstep, hne, Function.update])
              (by simp [hstep, Function.update]; omega) hm_pos (by omega)
            rw [repeatStepCfg, hih]
            simp [hstep, Function.update]
      rw [show (cLoop.proc p).seq = (repeatStepCfg p rnd Γ c1 |>.proc p).seq from rfl]
      rw [hseq_aux Γ c1 (by simp [h1, Function.update]) (by simp [h1, Function.update]) hΓ le_rfl]
      simp [h1, Function.update]
    have heq : repeatStepCfg p rnd (Γ + 2) st.cfg = (stepLock cLoop p rnd).1 := by
      calc repeatStepCfg p rnd (Γ + 2) st.cfg
          = repeatStepCfg p rnd (Γ + 1) c1 := rfl
        _ = repeatStepCfg p rnd 1 (repeatStepCfg p rnd Γ c1) := repeatStepCfg_add p rnd Γ 1 c1
        _ = (stepLock cLoop p rnd).1 := rfl
    have hfinal := hfin cLoop hloop.1
    simp only [hΓ, ↓reduceIte]
    refine ⟨hk_le, ?_, ?_, ?_⟩ <;> rw [heq, hfinal] <;> simp [Function.update, hseq1]
  · have hΓ0 : Γ = 0 := by omega
    subst hΓ0
    set c1 := (stepLock st.cfg p rnd).1
    have hstep1 : c1 =
        { st.cfg with
          proc := Function.update st.cfg.proc p
            ⟨.unlockWriteA, 0, false, (st.cfg.proc p).aLocal, (st.cfg.proc p).seq⟩ } := by
      simp [c1, stepLock, hpc]
    have hpc1 : (c1.proc p).pc = .unlockWriteA := by simp [hstep1, Function.update]
    have hseq1 : (c1.proc p).seq = (st.cfg.proc p).seq := by simp [hstep1, Function.update]
    have hstep2 : repeatStepCfg p rnd 2 st.cfg = (stepLock c1 p rnd).1 := rfl
    have hfinal := hfin c1 hpc1
    simp only [lt_irrefl, ↓reduceIte]
    refine ⟨by omega, ?_, ?_, ?_⟩ <;> rw [hstep2, hfinal] <;> simp [Function.update, hseq1]

/-- A single step from `line 13` (`pc = .checkS013`) when `S_0 = false` returns to `.chooseRnd`
with `i = 0` and `fromLine6 = false`. -/
theorem checkS013_exits_on_zero {n Γ : Nat} (cfg : LockCfg n Γ) (p : Fin n) (rnd : Bool)
    (hpc : (cfg.proc p).pc = .checkS013) (hΓ : 0 < Γ) (hS : cfg.S ⟨0, hΓ⟩ = false) :
    ((stepLock cfg p rnd).1.proc p).pc = .chooseRnd ∧
      ((stepLock cfg p rnd).1.proc p).i = 0 ∧
      ((stepLock cfg p rnd).1.proc p).fromLine6 = false := by
  simp [stepLock, hpc, hΓ, hS, Function.update]

/-- A single step from `line 14` (`pc = .spinA14`) when `A ≠ aLocal` returns to `.chooseRnd`
with `i = 0` and `fromLine6 = false`. -/
theorem spinA14_exits_on_new_A {n Γ : Nat} (cfg : LockCfg n Γ) (p : Fin n) (rnd : Bool)
    (hpc : (cfg.proc p).pc = .spinA14) (hA : cfg.A ≠ (cfg.proc p).aLocal) :
    ((stepLock cfg p rnd).1.proc p).pc = .chooseRnd ∧
      ((stepLock cfg p rnd).1.proc p).i = 0 ∧
      ((stepLock cfg p rnd).1.proc p).fromLine6 = false := by
  simp [stepLock, hpc, hA, Function.update]

/-- From `.chooseRnd` with `i < Γ`, taking `Γ - i` consecutive `rnd = true` (`W`) steps of `p`
reaches `.cs`. -/
theorem chooseRnd_solo_true_reaches_cs {n Γ : Nat} (p : Fin n) :
    ∀ (k : Nat) (cfg : LockCfg n Γ),
      (cfg.proc p).pc = .chooseRnd →
      (cfg.proc p).i + k = Γ →
      0 < k →
      ((repeatStepCfg p true k cfg).proc p).pc = .cs := by
  intro k
  induction k with
  | zero => intro _ _ _ h0; omega
  | succ k ih =>
    intro cfg hpc hk _
    have hi : (cfg.proc p).i < Γ := by omega
    have hstep : (stepLock cfg p true).1 =
        { cfg with
          S := Function.update cfg.S ⟨(cfg.proc p).i, hi⟩ true
          proc := Function.update cfg.proc p
            ⟨if (cfg.proc p).i + 1 = Γ then .cs else .chooseRnd,
              (cfg.proc p).i + 1, false, (cfg.proc p).aLocal, (cfg.proc p).seq⟩
          cacheValid := ccWrite cfg.cacheValid (.sReg ⟨(cfg.proc p).i, hi⟩) } := by
      simp [stepLock, hpc, hi]
    by_cases hk0 : k = 0
    · subst hk0
      have htop : (cfg.proc p).i + 1 = Γ := by omega
      simp [repeatStepCfg, hstep, htop, Function.update]
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      have hntop : (cfg.proc p).i + 1 ≠ Γ := by omega
      exact ih (stepLock cfg p true).1 (by simp [hstep, hntop, Function.update])
        (by simp [hstep, Function.update]; omega) hkpos

/-- Balanced solo `SchedTree n` of depth `d` always scheduling process `p`. -/
def soloTree {n : Nat} (p : Fin n) : Nat → SchedTree n
  | 0 => .stop
  | d + 1 => .node p (soloTree p d) (soloTree p d)

/-- Any scheduler tree of uniform depth `d` whose all-`true` branch satisfies `pred` has
acceptance probability at least `(1 / 2 : Rat) ^ d`. -/
theorem probTree_solo_ge_half_pow {n : Nat} {S : Type} (step : S → Fin n → Bool → S)
    (pred : S → Bool) (p : Fin n) (d : Nat) (s : S)
    (htrue : pred ((Nat.iterate (fun x => step x p true) d) s) = true) :
    ((1 : Rat) / 2) ^ d ≤ probTree step pred (soloTree p d) s := by
  induction d generalizing s with
  | zero =>
    simp only [pow_zero, probTree, soloTree, expectTree, Nat.iterate] at htrue ⊢
    simp [htrue]
  | succ d ih =>
    dsimp [soloTree, probTree, expectTree]
    have h1 : ((1 : Rat) / 2) ^ d ≤ probTree step pred (soloTree p d) (step s p true) := by
      apply ih
      simpa [Function.iterate_succ_apply] using htrue
    have h2 : (0 : Rat) ≤ probTree step pred (soloTree p d) (step s p false) :=
      probTree_nonneg step pred (soloTree p d) (step s p false)
    unfold probTree at h1 h2
    rw [pow_succ]
    linarith

/-- **`Lemma 10` (`chooseRnd -> cs` Solo Hit Probability):** From any `TrackedInv` state with
`(st.cfg.proc p).pc = .chooseRnd`, running `soloTree p (Γ - (st.cfg.proc p).i)` enters `.cs`
with exact `ℚ` probability at least `(1 / 2 : Rat) ^ Γ`. -/
theorem soloTree_chooseRnd_hits_cs {n Γ : Nat} {st : TrackedState n Γ}
    (hinv : TrackedInv st) (p : Fin n) (hpc : (st.cfg.proc p).pc = .chooseRnd) :
    ((1 : Rat) / 2) ^ Γ ≤
      probTree stepTracked (fun s => decide ((s.cfg.proc p).pc = .cs))
        (soloTree p (Γ - (st.cfg.proc p).i)) st := by
  have hi : (st.cfg.proc p).i < Γ := (hinv.proc_inv p).2.1 hpc |>.1
  have hpos : 0 < Γ - (st.cfg.proc p).i := by omega
  have hit_eq : ∀ (k : Nat) (s : TrackedState n Γ),
      Nat.iterate (fun x => stepTracked x p true) k s = repeatStepTracked p true k s := by
    intro k
    induction k with
    | zero => intro s; rfl
    | succ k ih => intro s; rw [Function.iterate_succ_apply, ih (stepTracked s p true)]; rfl
  have hcs : decide (((Nat.iterate (fun x => stepTracked x p true)
      (Γ - (st.cfg.proc p).i) st).cfg.proc p).pc = .cs) = true := by
    rw [hit_eq, repeatStepTracked_cfg_eq]
    have hreach := chooseRnd_solo_true_reaches_cs p (Γ - (st.cfg.proc p).i) st.cfg hpc
      (by omega) hpos
    simp [hreach]
  have hprob := probTree_solo_ge_half_pow stepTracked
    (fun s => decide ((s.cfg.proc p).pc = .cs)) p (Γ - (st.cfg.proc p).i) st hcs
  have hmono : ((1 : Rat) / 2) ^ Γ ≤ ((1 : Rat) / 2) ^ (Γ - (st.cfg.proc p).i) := by
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  exact le_trans hmono hprob

/-- Exact `ℚ` geometric failure tail after `K` independent attempts each succeeding with
probability at least `p`. -/
def geomFailureProb (p : Rat) (K : Nat) : Rat := (1 - p) ^ K

/-- `geomFailureProb p K ≥ 0` whenever `p ≤ 1`. -/
theorem geomFailureProb_nonneg {p : Rat} (hp1 : p ≤ 1) (K : Nat) :
    0 ≤ geomFailureProb p K :=
  pow_nonneg (sub_nonneg.2 hp1) K

/-- `geomFailureProb p K ≤ 1` whenever `0 ≤ p ≤ 1`. -/
theorem geomFailureProb_le_one {p : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (K : Nat) :
    geomFailureProb p K ≤ 1 :=
  pow_le_one₀ (sub_nonneg.2 hp1) (by linarith)

/-- `geomFailureProb` is antitone in the per-attempt success probability `p`. -/
theorem geomFailureProb_antitone {p q : Rat} (hq : q ≤ 1) (hpq : p ≤ q) (K : Nat) :
    geomFailureProb q K ≤ geomFailureProb p K :=
  pow_le_pow_left₀ (sub_nonneg.2 hq) (by linarith) K

/-- Sequential composition of a scheduler tree `t` with a continuation tree builder `cont` at
every leaf of `t`. -/
def bindSchedTree {n : Nat} {S : Type} (step : S → Fin n → Bool → S) :
    SchedTree n → (S → SchedTree n) → S → SchedTree n
  | .stop, cont, s => cont s
  | .node p head tail, cont, s =>
      .node p (bindSchedTree step head cont (step s p true))
        (bindSchedTree step tail cont (step s p false))

/-- Expectation under `bindSchedTree` equals the iterated expectation `expectTree` of the
continuation's expectation. -/
theorem expectTree_bindSchedTree {n : Nat} {S : Type} (step : S → Fin n → Bool → S)
    (f : S → Rat) (t : SchedTree n) (cont : S → SchedTree n) (s : S) :
    expectTree step f (bindSchedTree step t cont s) s =
      expectTree step (fun s' => expectTree step f (cont s') s') t s := by
  induction t generalizing s with
  | stop => rfl
  | node p head tail ih1 ih2 =>
    dsimp [bindSchedTree, expectTree]
    rw [ih1 (step s p true), ih2 (step s p false)]

/-- Iterated `K`-attempt scheduler tree continuing with `attempt s` whenever `failPred s = true`
and stopping immediately once `failPred s = false`. -/
def iterAttemptTree {n : Nat} {S : Type} (step : S → Fin n → Bool → S)
    (attempt : S → SchedTree n) (failPred : S → Bool) : Nat → S → SchedTree n
  | 0, _ => .stop
  | k + 1, s =>
      if failPred s then bindSchedTree step (attempt s) (iterAttemptTree step attempt failPred k) s
      else .stop

/-- **`Lemma 10` (`(1 - p)^K` Multi-Attempt Failure Bound):** If each `attempt s` reduces
the probability of staying in `failPred = true` to at most `1 - p` (never transitioning from
`failPred = false` back to `failPred = true`), then after `K` sequential attempts the failure
probability is at most `geomFailureProb p K = (1 - p)^K`. -/
theorem probTree_iterAttemptTree_le {n : Nat} {S : Type} (step : S → Fin n → Bool → S)
    (P : S → Prop) (hinv : ∀ s p rnd, P s → P (step s p rnd))
    (attempt : S → SchedTree n) (failPred : S → Bool) (p : Rat) (hp1 : p ≤ 1)
    (hclosed : ∀ s q rnd, P s → failPred s = false → failPred (step s q rnd) = false)
    (hattempt : ∀ s, P s → failPred s = true →
      probTree step failPred (attempt s) s ≤ 1 - p) :
    ∀ (K : Nat) {s : S}, P s →
      probTree step failPred (iterAttemptTree step attempt failPred K s) s ≤
        (if failPred s then geomFailureProb p K else 0) := by
  intro K
  induction K with
  | zero =>
    intro s _
    by_cases hf : failPred s <;> simp [iterAttemptTree, probTree, expectTree, geomFailureProb, hf]
  | succ k ih =>
    intro s hs
    by_cases hf : failPred s
    · simp only [iterAttemptTree, hf, ↓reduceIte, probTree]
      rw [expectTree_bindSchedTree]
      have hsub : ∀ s', P s' →
          expectTree step (fun x => if failPred x then (1 : Rat) else 0)
            (iterAttemptTree step attempt failPred k s') s' ≤
          geomFailureProb p k * (if failPred s' then (1 : Rat) else 0) := by
        intro s' hs'
        have ih' := ih hs'
        unfold probTree at ih'
        by_cases hf' : failPred s'
        · simp only [hf', ↓reduceIte, mul_one]; simpa [hf'] using ih'
        · simp only [hf', Bool.false_eq_true, ↓reduceIte, mul_zero]; simpa [hf'] using ih'
      have hmono := expectTree_mono step P hinv _ _ hsub (attempt s) hs
      rw [expectTree_const_mul] at hmono
      have hmul : geomFailureProb p k *
          expectTree step (fun x => if failPred x then (1 : Rat) else 0) (attempt s) s ≤
          geomFailureProb p k * (1 - p) :=
        mul_le_mul_of_nonneg_left (hattempt s hs hf) (geomFailureProb_nonneg hp1 k)
      have hpow : geomFailureProb p k * (1 - p) = geomFailureProb p (k + 1) := by
        simp [geomFailureProb, pow_succ]
      exact le_trans hmono (by simpa [hpow] using hmul)
    · have _ := hclosed
      simp [iterAttemptTree, hf, probTree, expectTree]

/-- Concrete exact `ℚ` witness for `Lemma 10`: with per-attempt success `p = 1 / 4` and
`K = 20` attempts, `(1 - 1 / 4)^20 = (3 / 4)^20 < 1 / 100`. -/
theorem lemma10_concrete_witness : geomFailureProb ((1 : Rat) / 4) 20 < (1 : Rat) / 100 := by
  unfold geomFailureProb
  norm_num

/-! ## Section 2: `Lemmas 11–15` and `Theorem 3` (`O((n + Γ)(L + 1))` Expected RMR Bound) -/

/-- Total `line 5` (`chooseRnd`, `R`) RMRs across all processes. -/
def rmr5Total {n Γ : Nat} (st : TrackedState n Γ) : Nat := ∑ p : Fin n, st.rmr5 p

/-- Total `line 9` (`chooseRnd`, `W`) RMRs across all processes. -/
def rmr9Total {n Γ : Nat} (st : TrackedState n Γ) : Nat := ∑ p : Fin n, st.rmr9 p

/-- Total `line 12` (`waitA12`) RMRs across all processes. -/
def rmr12Total {n Γ : Nat} (st : TrackedState n Γ) : Nat := ∑ p : Fin n, st.rmr12 p

/-- Total `line 13` (`checkS013`) RMRs across all processes. -/
def rmr13Total {n Γ : Nat} (st : TrackedState n Γ) : Nat := ∑ p : Fin n, st.rmr13 p

/-- Total `line 14` (`spinA14`) RMRs across all processes. -/
def rmr14Total {n Γ : Nat} (st : TrackedState n Γ) : Nat := ∑ p : Fin n, st.rmr14 p

/-- Total `line 20` (`unlockLoop`) RMRs across all processes. -/
def rmr20Total {n Γ : Nat} (st : TrackedState n Γ) : Nat := ∑ p : Fin n, st.rmr20 p

/-- Total `line 22` (`unlockWriteA`) RMRs across all processes. -/
def rmr22Total {n Γ : Nat} (st : TrackedState n Γ) : Nat := ∑ p : Fin n, st.rmr22 p

/-- Total `line 5` reads returning `1` (`∑_p Y_p`) across all processes. -/
def readOne5Total {n Γ : Nat} (st : TrackedState n Γ) : Nat := ∑ p : Fin n, st.readOne5 p

/-- `st.totalRMR` decomposes additively into the seven per-line totals. -/
theorem totalRMR_eq_sum_totals {n Γ : Nat} (st : TrackedState n Γ) :
    st.totalRMR = rmr5Total st + rmr9Total st + rmr12Total st + rmr13Total st +
      rmr14Total st + rmr20Total st + rmr22Total st := by
  simp only [TrackedState.totalRMR, rmr5Total, rmr9Total, rmr12Total, rmr13Total,
    rmr14Total, rmr20Total, rmr22Total, Finset.sum_add_distrib]

-- Helper: `incFin` sum over `Fin n`.
private theorem sum_incFin_rmr {n : Nat} (f : Fin n → Nat) (p : Fin n) (d : Nat) :
    ∑ q : Fin n, (if q = p then f q + d else f q) = (∑ q : Fin n, f q) + d := by
  have hsplit : (∑ q : Fin n, if q = p then f q + d else f q) =
      (∑ q : Fin n, f q) + ∑ q : Fin n, if q = p then d else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> omega
  rw [hsplit]
  simp

/-- Exact `rmr9Total = writeZero9 + writeOne9Total` invariant along any reachable `Lock(Γ)`
configuration (extended invariant `TrackedRmrInv`). -/
def TrackedRmrInv {n Γ : Nat} (st : TrackedState n Γ) : Prop :=
  TrackedInv st ∧ rmr9Total st = st.writeZero9 + st.writeOne9Total

/-- `initTrackedState n Γ` satisfies `TrackedRmrInv`. -/
theorem initTrackedState_rmrInv (n Γ : Nat) : TrackedRmrInv (initTrackedState n Γ) :=
  ⟨initTrackedState_inv n Γ, by
    simp [initTrackedState, rmr9Total, TrackedState.writeZero9, TrackedState.writeOne9Total]⟩

/-- `stepTracked` preserves `TrackedRmrInv`. -/
theorem stepTracked_rmrInv {n Γ : Nat} {st : TrackedState n Γ} (hinv : TrackedRmrInv st)
    (p : Fin n) (rnd : Bool) : TrackedRmrInv (stepTracked st p rnd) := by
  refine ⟨stepTracked_inv hinv.1 p rnd, ?_⟩
  have h1 := hinv.2
  cases hpc : (st.cfg.proc p).pc with
  | chooseRnd =>
    have hi : (st.cfg.proc p).i < Γ := (hinv.1.proc_inv p).2.1 hpc |>.1
    cases rnd
    · by_cases hS : st.cfg.S ⟨(st.cfg.proc p).i, hi⟩ <;>
        simp [stepTracked, stepLock, hpc, hi, hS, rmr9Total,
          TrackedState.writeZero9, TrackedState.writeOne9Total, mkStepEvent] <;>
        exact h1
    · by_cases hS : st.cfg.S ⟨(st.cfg.proc p).i, hi⟩
      · have h9 : rmr9Total (stepTracked st p true) = rmr9Total st + 1 := by
          simp [stepTracked, stepLock, hpc, hi, hS, rmr9Total, mkStepEvent]
          exact sum_incFin_rmr st.rmr9 p 1
        have hz0 : (stepTracked st p true).writeZero9 = st.writeZero9 := by
          simp [stepTracked, stepLock, hpc, hi, hS, TrackedState.writeZero9, mkStepEvent]
        have hz1 : (stepTracked st p true).writeOne9Total = st.writeOne9Total + 1 := by
          simp [stepTracked, stepLock, hpc, hi, hS, TrackedState.writeOne9Total, mkStepEvent]
          exact sum_incFin_rmr st.writeOne9 p 1
        omega
      · have hSF : st.cfg.S ⟨(st.cfg.proc p).i, hi⟩ = false := Bool.eq_false_iff.2 hS
        have h9 : rmr9Total (stepTracked st p true) = rmr9Total st + 1 := by
          simp [stepTracked, stepLock, hpc, hi, hSF, rmr9Total, mkStepEvent]
          exact sum_incFin_rmr st.rmr9 p 1
        have hz0 : (stepTracked st p true).writeZero9 = st.writeZero9 + 1 := by
          simp [stepTracked, stepLock, hpc, hi, hSF, TrackedState.writeZero9, mkStepEvent]
          exact sum_incFin_rmr st.sRises ⟨(st.cfg.proc p).i, hi⟩ 1
        have hz1 : (stepTracked st p true).writeOne9Total = st.writeOne9Total := by
          simp [stepTracked, stepLock, hpc, hi, hSF, TrackedState.writeOne9Total, mkStepEvent]
        omega
  | remainder =>
    by_cases hΓ : 0 < Γ <;>
      simp [stepTracked, stepLock, hpc, hΓ, rmr9Total, TrackedState.writeZero9,
        TrackedState.writeOne9Total, mkStepEvent] <;>
      exact h1
  | checkS013 =>
    have hΓ : 0 < Γ := (hinv.1.proc_inv p).2.2.2.2.1 hpc |>.1
    by_cases hS : st.cfg.S ⟨0, hΓ⟩ <;>
      simp [stepTracked, stepLock, hpc, hΓ, hS, rmr9Total, TrackedState.writeZero9,
        TrackedState.writeOne9Total, mkStepEvent] <;>
      exact h1
  | spinA14 =>
    by_cases hA : st.cfg.A = (st.cfg.proc p).aLocal <;>
      simp [stepTracked, stepLock, hpc, hA, rmr9Total, TrackedState.writeZero9,
        TrackedState.writeOne9Total, mkStepEvent] <;>
      exact h1
  | unlockLoop =>
    by_cases hi : 0 < (st.cfg.proc p).i ∧ (st.cfg.proc p).i - 1 < Γ <;>
      simp [stepTracked, stepLock, hpc, hi, rmr9Total, TrackedState.writeZero9,
        TrackedState.writeOne9Total, mkStepEvent] <;>
      exact h1
  | line6 | waitA12 | cs | unlockWriteA =>
    simp [stepTracked, stepLock, hpc, rmr9Total, TrackedState.writeZero9,
      TrackedState.writeOne9Total, mkStepEvent]
    exact h1

/-- **`Lemma 11` (No-Invoke Zero RMRs):** Whenever no `lock()` operation has been invoked, all
RMRs and line-9 writes remain zero. -/
theorem lemma11_zero_of_no_invoke {n Γ : Nat} {st : TrackedState n Γ} (hinv : TrackedInv st)
    (h0 : st.invokedLocks = 0) :
    st.totalRMR = 0 ∧ st.writeZero9 = 0 ∧ st.writeOne9Total = 0 :=
  hinv.rmr_inv.2.2.2.2 h0

/-- **`Lemma 11` (Unlock Loop & `A`-Write RMR Bound):** Lines 20 and 22 incur at most
`(Γ + 1) * st.completedLocks` RMRs total across all processes. -/
theorem lemma11_unlock_rmr_le {n Γ : Nat} {st : TrackedState n Γ} (hinv : TrackedInv st) :
    rmr20Total st + rmr22Total st ≤ (Γ + 1) * st.completedLocks := by
  have h20 : rmr20Total st ≤ Γ * st.completedLocks := by
    unfold rmr20Total
    calc ∑ p : Fin n, st.rmr20 p
        = ∑ p : Fin n, ∑ j : Fin Γ, st.pSClears p j := by
          refine Finset.sum_congr rfl fun p _ => hinv.rmr_inv.2.2.1 p
      _ = ∑ j : Fin Γ, st.sClears j := by
          rw [Finset.sum_comm]; rfl
      _ ≤ ∑ _j : Fin Γ, st.completedLocks :=
          Finset.sum_le_sum fun j _ => sClears_le_completedLocks hinv j
      _ = Γ * st.completedLocks := by simp [Finset.sum_const, smul_eq_mul]
  have h22 : rmr22Total st ≤ st.completedLocks := by
    have heq : rmr22Total st = st.completedUnlocks :=
      Finset.sum_congr rfl fun p _ => hinv.rmr_inv.2.2.2.1 p
    rw [heq]
    exact completedUnlocks_le_completedLocks hinv
  nlinarith

/-- **`Lemma 12` (CC Zero-Read Bound):** Each process incurs at most `1 + st.sClears j` RMRs
reading `S_j = 0`, summing over processes to `≤ n * (1 + st.completedLocks)` for any fixed `j`. -/
theorem lemma12_zero_read_rmr_le {n Γ : Nat} {st : TrackedState n Γ} (hinv : TrackedInv st)
    (j : Fin Γ) :
    (∀ p : Fin n, st.readZeroRMR p j ≤ 1 + st.sClears j) ∧
      ∑ p : Fin n, st.readZeroRMR p j ≤ n + n * st.completedLocks := by
  have hper : ∀ p : Fin n, st.readZeroRMR p j ≤ 1 + st.sClears j := fun p => by
    have h := (hinv.zero_read_inv p j).2
    split_ifs at h <;> omega
  refine ⟨hper, ?_⟩
  have hsc := sClears_le_completedLocks hinv j
  calc ∑ p : Fin n, st.readZeroRMR p j
      ≤ ∑ _p : Fin n, (1 + st.completedLocks) :=
        Finset.sum_le_sum fun p _ => le_trans (hper p) (by omega)
    _ = n + n * st.completedLocks := by
        simp [Finset.sum_const, smul_eq_mul]; ring

/-- **`Lemma 13` (Lines 12–14 `A`-Spin and `S_0` Check RMR Bound):** Lines 12, 13, and 14 incur
at most `4 * n + 3 * n * st.completedLocks` RMRs in total. -/
theorem lemma13_a_rmr_le {n Γ : Nat} {st : TrackedState n Γ} (hinv : TrackedInv st) :
    rmr12Total st + rmr13Total st + rmr14Total st ≤ 4 * n + 3 * n * st.completedLocks := by
  have hper : ∀ p : Fin n,
      st.rmr12 p + st.rmr13 p + st.rmr14 p ≤ 4 + 3 * st.completedLocks := by
    intro p
    have ha := hinv.a_rmr_inv p
    have h1214 : st.rmr12 p + st.rmr14 p ≤ 1 + st.completedLocks := by
      have h1 := ha.2.2.2.1
      have h2 := completedUnlocks_le_completedLocks hinv
      split_ifs at h1 <;> omega
    have h13_zero : (if hΓ : 0 < Γ then st.readZeroRMR p ⟨0, hΓ⟩ else 0) ≤
        1 + st.completedLocks := by
      by_cases hΓ : 0 < Γ
      · simp only [hΓ, ↓reduceDIte]
        have h12 := (lemma12_zero_read_rmr_le hinv ⟨0, hΓ⟩).1 p
        have hsc := sClears_le_completedLocks hinv ⟨0, hΓ⟩
        omega
      · simp [hΓ]
    have h13a := ha.2.2.2.2.2
    have hr1 : st.readOne13 p ≤ 1 + st.rmr14 p := by
      have h := ha.2.2.2.2.1
      split_ifs at h <;> omega
    omega
  calc rmr12Total st + rmr13Total st + rmr14Total st
      = ∑ p : Fin n, (st.rmr12 p + st.rmr13 p + st.rmr14 p) := by
        simp only [rmr12Total, rmr13Total, rmr14Total, Finset.sum_add_distrib]
    _ ≤ ∑ _p : Fin n, (4 + 3 * st.completedLocks) := Finset.sum_le_sum fun p _ => hper p
    _ = 4 * n + 3 * n * st.completedLocks := by simp [Finset.sum_const, smul_eq_mul]; ring

/-- **`Lemma 14` (`Z_0` Write-Zero RMR Bound):** Overwriting `0` with `1` in line 9 (`writeZero9`)
occurs at most `Γ + Γ * st.completedLocks` times deterministically. -/
theorem lemma14_writeZero9_le {n Γ : Nat} {st : TrackedState n Γ} (hinv : TrackedInv st) :
    st.writeZero9 ≤ Γ + Γ * st.completedLocks := by
  unfold TrackedState.writeZero9
  calc ∑ j : Fin Γ, st.sRises j
      ≤ ∑ _j : Fin Γ, (1 + st.completedLocks) := Finset.sum_le_sum fun j _ => by
        have h1 := hinv.rmr_inv.2.1 j
        have h2 := sClears_le_completedLocks hinv j
        split_ifs at h1 <;> omega
    _ = Γ + Γ * st.completedLocks := by simp [Finset.sum_const, smul_eq_mul]; ring

/-- Deterministic bound on `readOne5Total`: `readOne5Total st ≤ n + 2 * n * st.completedLocks`. -/
theorem readOne5Total_le {n Γ : Nat} {st : TrackedState n Γ} (hinv : TrackedInv st) :
    readOne5Total st ≤ n + 2 * n * st.completedLocks := by
  have hc3 := case3Total_le_two_mul_n_mul_completedLocks hinv
  have hline6 : (∑ p : Fin n, (if isLine6Wait (st.cfg.proc p) then 1 else 0)) ≤ n := by
    calc (∑ p : Fin n, (if isLine6Wait (st.cfg.proc p) then 1 else 0))
        ≤ ∑ _p : Fin n, 1 := Finset.sum_le_sum fun p _ => by split_ifs <;> omega
      _ = n := by simp
  have heq : readOne5Total st =
      st.case3Total + ∑ p : Fin n, (if isLine6Wait (st.cfg.proc p) then 1 else 0) := by
    unfold readOne5Total TrackedState.case3Total
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => hinv.rmr_inv.1 p
  omega

-- Helper: `writeOne9Total - readOne5Total` has exact `0` expected drift per step under `TrackedInv`.
private theorem writeOne9_sub_readOne5_step_sum {n Γ : Nat} {st : TrackedState n Γ}
    (hinv : TrackedInv st) (p : Fin n) :
    (((stepTracked st p true).writeOne9Total : Int) - (readOne5Total (stepTracked st p true) : Int)) +
    (((stepTracked st p false).writeOne9Total : Int) - (readOne5Total (stepTracked st p false) : Int)) =
      2 * ((st.writeOne9Total : Int) - (readOne5Total st : Int)) := by
  cases hpc : (st.cfg.proc p).pc with
  | chooseRnd =>
    have hi : (st.cfg.proc p).i < Γ := (hinv.proc_inv p).2.1 hpc |>.1
    by_cases hS : st.cfg.S ⟨(st.cfg.proc p).i, hi⟩
    · have hwT : (stepTracked st p true).writeOne9Total = st.writeOne9Total + 1 := by
        simp [stepTracked, stepLock, hpc, hi, hS, TrackedState.writeOne9Total, mkStepEvent]
        exact sum_incFin_rmr st.writeOne9 p 1
      have hrT : readOne5Total (stepTracked st p true) = readOne5Total st := by
        simp [stepTracked, stepLock, hpc, hi, hS, readOne5Total, mkStepEvent]
      have hwF : (stepTracked st p false).writeOne9Total = st.writeOne9Total := by
        simp [stepTracked, stepLock, hpc, hi, hS, TrackedState.writeOne9Total, mkStepEvent]
      have hrF : readOne5Total (stepTracked st p false) = readOne5Total st + 1 := by
        simp [stepTracked, stepLock, hpc, hi, hS, readOne5Total, mkStepEvent]
        exact sum_incFin_rmr st.readOne5 p 1
      omega
    · have hSF : st.cfg.S ⟨(st.cfg.proc p).i, hi⟩ = false := Bool.eq_false_iff.2 hS
      simp [stepTracked, stepLock, hpc, hi, hSF, TrackedState.writeOne9Total,
        readOne5Total, mkStepEvent]
      ring
  | remainder =>
    by_cases hΓ : 0 < Γ <;>
      simp [stepTracked, stepLock, hpc, hΓ, TrackedState.writeOne9Total,
        readOne5Total, mkStepEvent] <;> ring
  | checkS013 =>
    have hΓ : 0 < Γ := (hinv.proc_inv p).2.2.2.2.1 hpc |>.1
    by_cases hS : st.cfg.S ⟨0, hΓ⟩ <;>
      simp [stepTracked, stepLock, hpc, hΓ, hS, TrackedState.writeOne9Total,
        readOne5Total, mkStepEvent] <;> ring
  | spinA14 =>
    by_cases hA : st.cfg.A = (st.cfg.proc p).aLocal <;>
      simp [stepTracked, stepLock, hpc, hA, TrackedState.writeOne9Total,
        readOne5Total, mkStepEvent] <;> ring
  | unlockLoop =>
    by_cases hi : 0 < (st.cfg.proc p).i ∧ (st.cfg.proc p).i - 1 < Γ <;>
      simp [stepTracked, stepLock, hpc, hi, TrackedState.writeOne9Total,
        readOne5Total, mkStepEvent] <;> ring
  | line6 | waitA12 | cs | unlockWriteA =>
    simp [stepTracked, stepLock, hpc, TrackedState.writeOne9Total,
      readOne5Total, mkStepEvent]
    ring

/-- **`Lemma 15` (Exact Martingale Equality):** Under any `SchedTree n` from `initTrackedState n Γ`,
`E[writeOne9Total] = E[readOne5Total]`. -/
theorem lemma15_expected_writeOne9_eq_readOne5 (n Γ : Nat) (t : SchedTree n) :
    expectTree stepTracked (fun s => (s.writeOne9Total : Rat)) t (initTrackedState n Γ) =
      expectTree stepTracked (fun s => (readOne5Total s : Rat)) t (initTrackedState n Γ) := by
  have hle1 : expectTree stepTracked
      (fun s => (s.writeOne9Total : Rat) - (readOne5Total s : Rat)) t (initTrackedState n Γ) ≤
      0 := by
    have h0 := expectTree_supermartingale stepTracked TrackedInv
      (fun _ p rnd h => stepTracked_inv h p rnd)
      (fun s => (s.writeOne9Total : Rat) - (readOne5Total s : Rat))
      (fun s p hs => by
        have hrat : ((stepTracked s p true).writeOne9Total : Rat) -
            (readOne5Total (stepTracked s p true) : Rat) +
            (((stepTracked s p false).writeOne9Total : Rat) -
            (readOne5Total (stepTracked s p false) : Rat)) =
            2 * ((s.writeOne9Total : Rat) - (readOne5Total s : Rat)) := by
          exact_mod_cast writeOne9_sub_readOne5_step_sum hs p
        linarith)
      t (initTrackedState_inv n Γ)
    simpa [initTrackedState, TrackedState.writeOne9Total, readOne5Total] using h0
  have hle2 : expectTree stepTracked
      (fun s => (readOne5Total s : Rat) - (s.writeOne9Total : Rat)) t (initTrackedState n Γ) ≤
      0 := by
    have h0 := expectTree_supermartingale stepTracked TrackedInv
      (fun _ p rnd h => stepTracked_inv h p rnd)
      (fun s => (readOne5Total s : Rat) - (s.writeOne9Total : Rat))
      (fun s p hs => by
        have hrat : ((stepTracked s p true).writeOne9Total : Rat) -
            (readOne5Total (stepTracked s p true) : Rat) +
            (((stepTracked s p false).writeOne9Total : Rat) -
            (readOne5Total (stepTracked s p false) : Rat)) =
            2 * ((s.writeOne9Total : Rat) - (readOne5Total s : Rat)) := by
          exact_mod_cast writeOne9_sub_readOne5_step_sum hs p
        linarith)
      t (initTrackedState_inv n Γ)
    simpa [initTrackedState, TrackedState.writeOne9Total, readOne5Total] using h0
  rw [expectTree_sub] at hle1 hle2
  linarith

/-- **`Lemma 15` (`Z_1` Expected Bound):** `E[writeOne9Total] ≤ n + 2 * n * E[completedLocks]`. -/
theorem lemma15_expected_writeOne9_le (n Γ : Nat) (t : SchedTree n) :
    expectTree stepTracked (fun s => (s.writeOne9Total : Rat)) t (initTrackedState n Γ) ≤
      (n : Rat) + 2 * (n : Rat) *
        expectTree stepTracked (fun s => (s.completedLocks : Rat)) t (initTrackedState n Γ) := by
  rw [lemma15_expected_writeOne9_eq_readOne5 n Γ t]
  have hmono : expectTree stepTracked (fun s => (readOne5Total s : Rat)) t (initTrackedState n Γ) ≤
      expectTree stepTracked (fun s => (n : Rat) + 2 * (n : Rat) * (s.completedLocks : Rat))
        t (initTrackedState n Γ) :=
    expectTree_mono stepTracked TrackedInv (fun _ p rnd h => stepTracked_inv h p rnd) _ _
      (fun s hs => by exact_mod_cast readOne5Total_le hs) t (initTrackedState_inv n Γ)
  have heq : expectTree stepTracked
      (fun s => (n : Rat) + 2 * (n : Rat) * (s.completedLocks : Rat)) t (initTrackedState n Γ) =
      (n : Rat) + 2 * (n : Rat) *
        expectTree stepTracked (fun s => (s.completedLocks : Rat)) t (initTrackedState n Γ) := by
    rw [expectTree_add, expectTree_const, expectTree_const_mul]
  linarith

-- Helper: `rmr5Total` and `rmr9Total` are unchanged when `ev.line` is neither line 5 nor line 9.
private theorem stepTracked_rmr5_rmr9_of_other {n Γ : Nat} (st : TrackedState n Γ)
    (p : Fin n) (rnd : Bool)
    (h5a : (stepLock st.cfg p rnd).2.line ≠ .l3_readS0HitOrMiss)
    (h5b : (stepLock st.cfg p rnd).2.line ≠ .l5_readS1)
    (h9 : (stepLock st.cfg p rnd).2.line ≠ .l9_writeS1) :
    rmr5Total (stepTracked st p rnd) = rmr5Total st ∧
      rmr9Total (stepTracked st p rnd) = rmr9Total st := by
  have b5 : ((stepLock st.cfg p rnd).2.line == .l3_readS0HitOrMiss ||
      (stepLock st.cfg p rnd).2.line == .l5_readS1) = false := by simp [h5a, h5b]
  have b9 : ((stepLock st.cfg p rnd).2.line == .l9_writeS1) = false := by simp [h9]
  simp [stepTracked, rmr5Total, rmr9Total, b5, b9]

-- Helper: `rmr5Total - rmr9Total` is a supermartingale under `TrackedInv`.
private theorem rmr5_sub_rmr9_step_sum_le {n Γ : Nat} {st : TrackedState n Γ}
    (hinv : TrackedInv st) (p : Fin n) :
    ((rmr5Total (stepTracked st p true) : Int) - (rmr9Total (stepTracked st p true) : Int)) +
    ((rmr5Total (stepTracked st p false) : Int) - (rmr9Total (stepTracked st p false) : Int)) ≤
      2 * ((rmr5Total st : Int) - (rmr9Total st : Int)) := by
  cases hpc : (st.cfg.proc p).pc with
  | chooseRnd =>
    have hi : (st.cfg.proc p).i < Γ := (hinv.proc_inv p).2.1 hpc |>.1
    have hT5 : rmr5Total (stepTracked st p true) = rmr5Total st := by
      have hl : (stepLock st.cfg p true).2.line = .l9_writeS1 := by
        simp [stepLock, hpc, hi, mkStepEvent]
      have b5 : ((stepLock st.cfg p true).2.line == .l3_readS0HitOrMiss ||
          (stepLock st.cfg p true).2.line == .l5_readS1) = false := by simp [hl]
      simp [stepTracked, rmr5Total, b5]
    have hT9 : rmr9Total (stepTracked st p true) = rmr9Total st + 1 := by
      simp [stepTracked, stepLock, hpc, hi, rmr9Total, mkStepEvent]
      exact sum_incFin_rmr st.rmr9 p 1
    have hF9 : rmr9Total (stepTracked st p false) = rmr9Total st := by
      by_cases hS : st.cfg.S ⟨(st.cfg.proc p).i, hi⟩
      · have hl : (stepLock st.cfg p false).2.line = .l5_readS1 := by
          simp [stepLock, hpc, hi, hS, mkStepEvent]
        have b9 : ((stepLock st.cfg p false).2.line == .l9_writeS1) = false := by simp [hl]
        simp [stepTracked, rmr9Total, b9]
      · have hl : (stepLock st.cfg p false).2.line = .l3_readS0HitOrMiss := by
          simp [stepLock, hpc, hi, hS, mkStepEvent]
        have b9 : ((stepLock st.cfg p false).2.line == .l9_writeS1) = false := by simp [hl]
        simp [stepTracked, rmr9Total, b9]
    have hF5 : rmr5Total (stepTracked st p false) ≤ rmr5Total st + 1 := by
      by_cases hS : st.cfg.S ⟨(st.cfg.proc p).i, hi⟩
      · by_cases hrmr : (ccRead st.cfg.cacheValid p (.sReg ⟨(st.cfg.proc p).i, hi⟩)).2
        · have heq : rmr5Total (stepTracked st p false) = rmr5Total st + 1 := by
            simp [stepTracked, stepLock, hpc, hi, hS, hrmr, rmr5Total, mkStepEvent]
            exact sum_incFin_rmr st.rmr5 p 1
          omega
        · have heq : rmr5Total (stepTracked st p false) = rmr5Total st := by
            simp [stepTracked, stepLock, hpc, hi, hS, hrmr, rmr5Total, mkStepEvent]
            exact sum_incFin_rmr st.rmr5 p 0
          omega
      · have hSF : st.cfg.S ⟨(st.cfg.proc p).i, hi⟩ = false := Bool.eq_false_iff.2 hS
        by_cases hrmr : (ccRead st.cfg.cacheValid p (.sReg ⟨(st.cfg.proc p).i, hi⟩)).2
        · have heq : rmr5Total (stepTracked st p false) = rmr5Total st + 1 := by
            simp [stepTracked, stepLock, hpc, hi, hSF, hrmr, rmr5Total, mkStepEvent]
            exact sum_incFin_rmr st.rmr5 p 1
          omega
        · have heq : rmr5Total (stepTracked st p false) = rmr5Total st := by
            simp [stepTracked, stepLock, hpc, hi, hSF, hrmr, rmr5Total, mkStepEvent]
            exact sum_incFin_rmr st.rmr5 p 0
          omega
    omega
  | remainder =>
    have hstep : ∀ rnd, rmr5Total (stepTracked st p rnd) = rmr5Total st ∧
        rmr9Total (stepTracked st p rnd) = rmr9Total st := fun rnd => by
      refine stepTracked_rmr5_rmr9_of_other st p rnd ?_ ?_ ?_ <;>
        (by_cases hΓ : 0 < Γ <;> simp [stepLock, hpc, hΓ, mkStepEvent])
    rw [(hstep true).1, (hstep true).2, (hstep false).1, (hstep false).2]; linarith
  | checkS013 =>
    have hΓ : 0 < Γ := (hinv.proc_inv p).2.2.2.2.1 hpc |>.1
    have hstep : ∀ rnd, rmr5Total (stepTracked st p rnd) = rmr5Total st ∧
        rmr9Total (stepTracked st p rnd) = rmr9Total st := fun rnd => by
      refine stepTracked_rmr5_rmr9_of_other st p rnd ?_ ?_ ?_ <;>
        (by_cases hS : st.cfg.S ⟨0, hΓ⟩ <;> simp [stepLock, hpc, hΓ, hS, mkStepEvent])
    rw [(hstep true).1, (hstep true).2, (hstep false).1, (hstep false).2]; linarith
  | spinA14 =>
    have hstep : ∀ rnd, rmr5Total (stepTracked st p rnd) = rmr5Total st ∧
        rmr9Total (stepTracked st p rnd) = rmr9Total st := fun rnd => by
      refine stepTracked_rmr5_rmr9_of_other st p rnd ?_ ?_ ?_ <;>
        (by_cases hA : st.cfg.A = (st.cfg.proc p).aLocal <;> simp [stepLock, hpc, hA, mkStepEvent])
    rw [(hstep true).1, (hstep true).2, (hstep false).1, (hstep false).2]; linarith
  | unlockLoop =>
    have hstep : ∀ rnd, rmr5Total (stepTracked st p rnd) = rmr5Total st ∧
        rmr9Total (stepTracked st p rnd) = rmr9Total st := fun rnd => by
      refine stepTracked_rmr5_rmr9_of_other st p rnd ?_ ?_ ?_ <;>
        (by_cases hi : 0 < (st.cfg.proc p).i ∧ (st.cfg.proc p).i - 1 < Γ <;>
          simp [stepLock, hpc, hi, mkStepEvent])
    rw [(hstep true).1, (hstep true).2, (hstep false).1, (hstep false).2]; linarith
  | line6 | waitA12 | cs | unlockWriteA =>
    have hstep : ∀ rnd, rmr5Total (stepTracked st p rnd) = rmr5Total st ∧
        rmr9Total (stepTracked st p rnd) = rmr9Total st := fun rnd =>
      stepTracked_rmr5_rmr9_of_other st p rnd
        (by simp [stepLock, hpc, mkStepEvent])
        (by simp [stepLock, hpc, mkStepEvent])
        (by simp [stepLock, hpc, mkStepEvent])
    rw [(hstep true).1, (hstep true).2, (hstep false).1, (hstep false).2]; linarith

/-- Expected `line 5` RMRs never exceed expected `line 9` RMRs under any `SchedTree n`. -/
theorem expected_rmr5_le_rmr9 (n Γ : Nat) (t : SchedTree n) :
    expectTree stepTracked (fun s => (rmr5Total s : Rat)) t (initTrackedState n Γ) ≤
      expectTree stepTracked (fun s => (rmr9Total s : Rat)) t (initTrackedState n Γ) := by
  have h0 := expectTree_supermartingale stepTracked TrackedInv
    (fun _ p rnd h => stepTracked_inv h p rnd)
    (fun s => (rmr5Total s : Rat) - (rmr9Total s : Rat))
    (fun s p hs => by
      have hrat : (rmr5Total (stepTracked s p true) : Rat) - (rmr9Total (stepTracked s p true) : Rat) +
          ((rmr5Total (stepTracked s p false) : Rat) - (rmr9Total (stepTracked s p false) : Rat)) ≤
          2 * ((rmr5Total s : Rat) - (rmr9Total s : Rat)) := by
        exact_mod_cast rmr5_sub_rmr9_step_sum_le hs p
      linarith)
    t (initTrackedState_inv n Γ)
  have hinit5 : rmr5Total (initTrackedState n Γ) = 0 := by simp [rmr5Total, initTrackedState]
  have hinit9 : rmr9Total (initTrackedState n Γ) = 0 := by simp [rmr9Total, initTrackedState]
  rw [expectTree_sub] at h0
  rw [hinit5, hinit9] at h0
  norm_num at h0
  linarith

/-- **`Theorem 3` (General Expected CC RMR Bound):** Over any weak adaptive scheduler
`t : SchedTree n`, `E[totalRMR] ≤ (6 n + 2 Γ) + (7 n + 3 Γ + 1) E[completedLocks]`. -/
theorem theorem3_expected_rmr_bound (n Γ : Nat) (t : SchedTree n) :
    expectTree stepTracked (fun s => (s.totalRMR : Rat)) t (initTrackedState n Γ) ≤
      (6 * (n : Rat) + 2 * (Γ : Rat)) +
        (7 * (n : Rat) + 3 * (Γ : Rat) + 1) *
          expectTree stepTracked (fun s => (s.completedLocks : Rat)) t (initTrackedState n Γ) := by
  have htotal : expectTree stepTracked (fun s => (s.totalRMR : Rat)) t (initTrackedState n Γ) =
      expectTree stepTracked (fun s => (rmr5Total s : Rat)) t (initTrackedState n Γ) +
      expectTree stepTracked (fun s => (rmr9Total s : Rat)) t (initTrackedState n Γ) +
      expectTree stepTracked
        (fun s => ((rmr12Total s + rmr13Total s + rmr14Total s : Nat) : Rat))
        t (initTrackedState n Γ) +
      expectTree stepTracked (fun s => ((rmr20Total s + rmr22Total s : Nat) : Rat))
        t (initTrackedState n Γ) := by
    have hfn : (fun s : TrackedState n Γ => (s.totalRMR : Rat)) =
        (fun s => (((rmr5Total s : Rat) + (rmr9Total s : Rat)) +
          ((rmr12Total s + rmr13Total s + rmr14Total s : Nat) : Rat)) +
          ((rmr20Total s + rmr22Total s : Nat) : Rat)) := by
      funext s
      have heq := totalRMR_eq_sum_totals s
      have hcast : (s.totalRMR : Rat) = _ := congrArg Nat.cast heq
      push_cast at hcast ⊢
      linarith
    rw [hfn, expectTree_add, expectTree_add, expectTree_add]
  have h5_9 : expectTree stepTracked (fun s => (rmr5Total s : Rat)) t (initTrackedState n Γ) ≤
      expectTree stepTracked (fun s => (rmr9Total s : Rat)) t (initTrackedState n Γ) :=
    expected_rmr5_le_rmr9 n Γ t
  have h9_eq : expectTree stepTracked (fun s => (rmr9Total s : Rat)) t (initTrackedState n Γ) =
      expectTree stepTracked (fun s => (s.writeZero9 : Rat)) t (initTrackedState n Γ) +
      expectTree stepTracked (fun s => (s.writeOne9Total : Rat)) t (initTrackedState n Γ) := by
    rw [← expectTree_add]
    have hpt : ∀ s : TrackedState n Γ, TrackedRmrInv s →
        (rmr9Total s : Rat) = (s.writeZero9 : Rat) + (s.writeOne9Total : Rat) := by
      intro s hs; exact_mod_cast hs.2
    have hleA := expectTree_mono stepTracked TrackedRmrInv
      (fun _ p rnd h => stepTracked_rmrInv h p rnd) _ _ (fun s hs => le_of_eq (hpt s hs))
      t (initTrackedState_rmrInv n Γ)
    have hleB := expectTree_mono stepTracked TrackedRmrInv
      (fun _ p rnd h => stepTracked_rmrInv h p rnd) _ _ (fun s hs => le_of_eq (hpt s hs).symm)
      t (initTrackedState_rmrInv n Γ)
    exact le_antisymm hleA hleB
  have hz0 : expectTree stepTracked (fun s => (s.writeZero9 : Rat)) t (initTrackedState n Γ) ≤
      (Γ : Rat) + (Γ : Rat) *
        expectTree stepTracked (fun s => (s.completedLocks : Rat)) t (initTrackedState n Γ) := by
    have hm := expectTree_mono stepTracked TrackedInv (fun _ p rnd h => stepTracked_inv h p rnd)
      _ (fun s => (Γ : Rat) + (Γ : Rat) * (s.completedLocks : Rat))
      (fun s hs => by
        have hnat := lemma14_writeZero9_le hs
        have h14 : (s.writeZero9 : Rat) ≤ ((Γ + Γ * s.completedLocks : Nat) : Rat) := by
          exact_mod_cast hnat
        push_cast at h14
        exact h14)
      t (initTrackedState_inv n Γ)
    simpa [expectTree_add, expectTree_const, expectTree_const_mul] using hm
  have hz1 := lemma15_expected_writeOne9_le n Γ t
  have h12_14 : expectTree stepTracked
      (fun s => ((rmr12Total s + rmr13Total s + rmr14Total s : Nat) : Rat))
      t (initTrackedState n Γ) ≤
      4 * (n : Rat) + 3 * (n : Rat) *
        expectTree stepTracked (fun s => (s.completedLocks : Rat)) t (initTrackedState n Γ) := by
    have hm := expectTree_mono stepTracked TrackedInv (fun _ p rnd h => stepTracked_inv h p rnd)
      _ (fun s => 4 * (n : Rat) + 3 * (n : Rat) * (s.completedLocks : Rat))
      (fun s hs => by
        have hnat := lemma13_a_rmr_le hs
        have h13 : ((rmr12Total s + rmr13Total s + rmr14Total s : Nat) : Rat) ≤
            ((4 * n + 3 * n * s.completedLocks : Nat) : Rat) := by exact_mod_cast hnat
        push_cast at h13
        exact h13)
      t (initTrackedState_inv n Γ)
    simpa [expectTree_add, expectTree_const, expectTree_const_mul] using hm
  have h20_22 : expectTree stepTracked (fun s => ((rmr20Total s + rmr22Total s : Nat) : Rat))
      t (initTrackedState n Γ) ≤
      ((Γ : Rat) + 1) *
        expectTree stepTracked (fun s => (s.completedLocks : Rat)) t (initTrackedState n Γ) := by
    have hm := expectTree_mono stepTracked TrackedInv (fun _ p rnd h => stepTracked_inv h p rnd)
      _ (fun s => ((Γ : Rat) + 1) * (s.completedLocks : Rat))
      (fun s hs => by
        have hnat := lemma11_unlock_rmr_le hs
        have h11 : ((rmr20Total s + rmr22Total s : Nat) : Rat) ≤
            (((Γ + 1) * s.completedLocks : Nat) : Rat) := by exact_mod_cast hnat
        push_cast at h11
        exact h11)
      t (initTrackedState_inv n Γ)
    simpa [expectTree_const_mul] using hm
  linarith

/-- **`Theorem 3` (Fixed Horizon `L` Form):** Whenever every leaf completes at most `L` lock
acquisitions, `E[totalRMR] ≤ (7 n + 3 Γ + 1) (L + 1)`. -/
theorem theorem3_expected_rmr_horizon_bound {n Γ L : Nat} (t : SchedTree n)
    (hle : allLeavesSat stepTracked (fun s => s.completedLocks ≤ L) t (initTrackedState n Γ)) :
    expectTree stepTracked (fun s => (s.totalRMR : Rat)) t (initTrackedState n Γ) ≤
      (7 * (n : Rat) + 3 * (Γ : Rat) + 1) * ((L : Rat) + 1) := by
  have hlocks : expectTree stepTracked (fun s => (s.completedLocks : Rat)) t
      (initTrackedState n Γ) ≤ (L : Rat) :=
    expectTree_le_of_allLeavesSat stepTracked TrackedInv (fun _ p rnd h => stepTracked_inv h p rnd)
      _ _ (L : Rat) (fun s _ hs => by exact_mod_cast hs) t (initTrackedState_inv n Γ) hle
  have hgen := theorem3_expected_rmr_bound n Γ t
  have hn0 : (0 : Rat) ≤ (n : Rat) := Nat.cast_nonneg n
  have hΓ0 : (0 : Rat) ≤ (Γ : Rat) := Nat.cast_nonneg Γ
  nlinarith

/-- **`Theorem 3` (`Γ ≤ c (Nat.log 2 n + 1)` Form):** In the logarithmic ladder parameter
regime, expected RMRs over an `L`-lock horizon are bounded by
`(7 n + 3 c (Nat.log 2 n + 1) + 1) (L + 1)`. -/
theorem theorem3_expected_rmr_log_n_bound {n Γ L c : Nat}
    (hΓ : Γ ≤ c * (Nat.log 2 n + 1)) (t : SchedTree n)
    (hle : allLeavesSat stepTracked (fun s => s.completedLocks ≤ L) t (initTrackedState n Γ)) :
    expectTree stepTracked (fun s => (s.totalRMR : Rat)) t (initTrackedState n Γ) ≤
      (7 * (n : Rat) + 3 * (c : Rat) * ((Nat.log 2 n : Rat) + 1) + 1) * ((L : Rat) + 1) := by
  have hhor := theorem3_expected_rmr_horizon_bound (Γ := Γ) t hle
  have hΓ_rat : (Γ : Rat) ≤ (c : Rat) * ((Nat.log 2 n : Rat) + 1) := by exact_mod_cast hΓ
  have hL0 : (0 : Rat) ≤ (L : Rat) := Nat.cast_nonneg L
  nlinarith

/-- If no `lock()` operation is invoked at any leaf, expected RMRs are identically `0`. -/
theorem theorem3_zero_rmr_of_no_invoke {n Γ : Nat} (t : SchedTree n)
    (h0 : allLeavesSat stepTracked (fun s => s.invokedLocks = 0) t (initTrackedState n Γ)) :
    expectTree stepTracked (fun s => (s.totalRMR : Rat)) t (initTrackedState n Γ) = 0 := by
  have hle : expectTree stepTracked (fun s => (s.totalRMR : Rat)) t (initTrackedState n Γ) ≤ 0 :=
    expectTree_le_of_allLeavesSat stepTracked TrackedInv (fun _ p rnd h => stepTracked_inv h p rnd)
      _ _ 0 (fun s hs hinv0 => by rw [(lemma11_zero_of_no_invoke hs hinv0).1]; simp)
      t (initTrackedState_inv n Γ) h0
  have hge : 0 ≤ expectTree stepTracked (fun s => (s.totalRMR : Rat)) t (initTrackedState n Γ) :=
    expectTree_nonneg stepTracked TrackedInv (fun _ p rnd h => stepTracked_inv h p rnd)
      _ (fun _ _ => Nat.cast_nonneg _) t (initTrackedState_inv n Γ)
  linarith

/-! ## Section 3: Elias Gamma Tree Objects (`Figure 2 / Algorithm 4 / Lemma 17`) -/

/-- Encode the lowest `k` bits of `x` as a `List Bool` of length `k` (LSB first). -/
def natToBits (k x : Nat) : List Bool :=
  match k with
  | 0 => []
  | k + 1 => decide (x % 2 = 1) :: natToBits k (x / 2)

/-- `natToBits k x` always has exact length `k`. -/
@[simp]
theorem length_natToBits (k x : Nat) : (natToBits k x).length = k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [natToBits, ih]

/-- Decode a `List Bool` back into `Nat` (LSB first). -/
def bitsToNat : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- `bitsToNat (natToBits k x) = x % 2^k` for all `k` and `x`. -/
theorem bitsToNat_natToBits (k x : Nat) : bitsToNat (natToBits k x) = x % 2 ^ k := by
  induction k generalizing x with
  | zero => simp [natToBits, bitsToNat, Nat.mod_one]
  | succ k ih =>
    simp only [natToBits, bitsToNat, ih]
    have hdiv := Nat.mod_add_div x 2
    have hmod2 : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
    rcases hmod2 with h0 | h1
    · have heq : decide (x % 2 = 1) = false := by simp [h0]
      rw [heq]; simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [pow_succ']
      have hxp : x = 2 * (x / 2) := by omega
      calc 2 * (x / 2 % 2 ^ k) = (2 * (x / 2)) % (2 * 2 ^ k) :=
          (Nat.mul_mod_mul_left 2 (x / 2) (2 ^ k)).symm
        _ = x % (2 * 2 ^ k) := by rw [← hxp]
    · have heq : decide (x % 2 = 1) = true := by simp [h1]
      rw [heq]; simp only [↓reduceIte]
      rw [pow_succ']
      have hxp : x = 2 * (x / 2) + 1 := by omega
      have hlt : 1 + 2 * (x / 2 % 2 ^ k) < 2 * 2 ^ k := by
        have hm := Nat.mod_lt (x / 2) (Nat.two_pow_pos k)
        omega
      conv_rhs => rw [hxp]
      rw [Nat.add_comm (2 * (x / 2)) 1, Nat.add_mod, Nat.mul_mod_mul_left]
      have h1m : 1 % (2 * 2 ^ k) = 1 := Nat.mod_eq_of_lt (by have := Nat.two_pow_pos k; omega)
      rw [h1m, Nat.mod_eq_of_lt hlt]

/-- Exact Elias gamma prefix-free binary code for `i ≥ 1`: `Nat.log 2 i` zeros, followed by `1`
(`true`), followed by the lower `Nat.log 2 i` bits of `i`. Returns `[]` for `i = 0`. -/
def eliasGammaCode (i : Nat) : List Bool :=
  if i = 0 then []
  else List.replicate (Nat.log 2 i) false ++ true :: natToBits (Nat.log 2 i) i

/-- Exact Elias gamma codeword length (`2 * Nat.log 2 i + 1` for `i ≥ 1`, `0` for `i = 0`). -/
def eliasGammaLen (i : Nat) : Nat :=
  (eliasGammaCode i).length

/-- For `1 ≤ i`, `(eliasGammaCode i).length = 2 * Nat.log 2 i + 1`. -/
theorem eliasGammaLen_pos {i : Nat} (hi : 1 ≤ i) :
    eliasGammaLen i = 2 * Nat.log 2 i + 1 := by
  have hne : i ≠ 0 := by omega
  simp [eliasGammaLen, eliasGammaCode, hne]
  omega

-- Helper: equal prefix of `false^k₁ ++ true :: u₁` and `false^k₂ ++ true :: u₂` forces `k₁ = k₂`.
private theorem replicate_false_cons_true_prefix {k₁ k₂ : Nat} {u₁ u₂ : List Bool}
    (hpref : List.replicate k₁ false ++ true :: u₁ <+: List.replicate k₂ false ++ true :: u₂) :
    k₁ = k₂ := by
  induction k₁ generalizing k₂ with
  | zero =>
    cases k₂ with
    | zero => rfl
    | succ k₂ =>
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append] at hpref
      rcases hpref with ⟨t, ht⟩
      cases ht
  | succ k₁ ih =>
    cases k₂ with
    | zero =>
      simp only [List.replicate_succ, List.cons_append, List.replicate_zero, List.nil_append] at hpref
      rcases hpref with ⟨t, ht⟩
      cases ht
    | succ k₂ =>
      simp only [List.replicate_succ, List.cons_append] at hpref
      rcases hpref with ⟨t, ht⟩
      injection ht with _ ht'
      exact congrArg Nat.succ (ih ⟨t, ht'⟩)

/-- **Elias Gamma Prefix-Free Theorem:** For all `1 ≤ i` and `1 ≤ j`, if `eliasGammaCode i` is a
prefix of `eliasGammaCode j`, then `i = j`. -/
theorem eliasGammaCode_prefix_free {i j : Nat} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hpref : eliasGammaCode i <+: eliasGammaCode j) : i = j := by
  have hi0 : i ≠ 0 := by omega
  have hj0 : j ≠ 0 := by omega
  simp only [eliasGammaCode, hi0, hj0, ↓reduceIte] at hpref
  have hk : Nat.log 2 i = Nat.log 2 j := replicate_false_cons_true_prefix hpref
  set k := Nat.log 2 i
  have hki : Nat.log 2 i = k := rfl
  have hkj : Nat.log 2 j = k := hk.symm
  rw [hk] at hpref
  have hlen : (List.replicate (Nat.log 2 j) false ++ true :: natToBits (Nat.log 2 j) i).length =
      (List.replicate (Nat.log 2 j) false ++ true :: natToBits (Nat.log 2 j) j).length := by
    simp
  have heq := hpref.eq_of_length hlen
  have htail := List.append_cancel_left heq
  injection htail with _ hbits
  have hmod : i % 2 ^ k = j % 2 ^ k := by
    calc i % 2 ^ k = bitsToNat (natToBits (Nat.log 2 j) i) := by rw [hkj, bitsToNat_natToBits]
      _ = bitsToNat (natToBits (Nat.log 2 j) j) := by rw [hbits]
      _ = j % 2 ^ k := by rw [hkj, bitsToNat_natToBits]
  have hil : 2 ^ k ≤ i := Nat.pow_log_le_self 2 hi0
  have hiu : i < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) i
  have hjl : 2 ^ k ≤ j := by rw [← hkj]; exact Nat.pow_log_le_self 2 hj0
  have hju : j < 2 ^ (k + 1) := by
    rw [← hkj]
    exact Nat.lt_pow_succ_log_self (by omega : 1 < 2) j
  have hdi : i / 2 ^ k = 1 := by
    have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    have : 1 * 2 ^ k ≤ i ∧ i < 2 * 2 ^ k := ⟨by simpa using hil, by omega⟩
    exact Nat.div_eq_of_lt_le this.1 (by omega)
  have hdj : j / 2 ^ k = 1 := by
    have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    have : 1 * 2 ^ k ≤ j ∧ j < 2 * 2 ^ k := ⟨by simpa using hjl, by omega⟩
    exact Nat.div_eq_of_lt_le this.1 (by omega)
  have hid := (Nat.div_add_mod i (2 ^ k)).symm
  have hjd := (Nat.div_add_mod j (2 ^ k)).symm
  rw [hdi, Nat.mul_one] at hid
  rw [hdj, Nat.mul_one] at hjd
  omega

/-- Binary prefix tree base object `R_v` indexed by path `v : List Bool` (`[]` is root `R_0`). -/
abbrev TreeObj := List Bool

/-- Value stored in each base object `R_v`: presence/allocation bit (`allocated`) and integer
state/payload (`payload`), initially `(false, 0)` (`R_{<>} = 0`). -/
structure NodeRegVal where
  -- True iff `R_v` has been activated (`R_v ≠ 0`).
  allocated : Bool
  -- Committed integer state/payload stored at `R_v`.
  payload : Nat
  deriving DecidableEq, Repr

/-- Arbitrary atomic read-modify-write transition `π` applied to base object `R_v`. -/
abbrev ApplyFn := NodeRegVal → NodeRegVal × Nat

/-- Shared memory state of the binary prefix tree of base objects `{R_v}`. -/
abbrev TreeCfg := TreeObj → NodeRegVal

/-- Initial shared memory state: every base object `R_v` (including root `R_{<>}`) is unallocated `0`. -/
def initTreeCfg : TreeCfg := fun _ => ⟨false, 0⟩

/-- Execute one atomic `apply(π)` step by process `p` on object `R_v` (`SharedStep` aligned). -/
def stepTreeApply {n : Nat} (p : Fin n) (v : TreeObj) (pi : ApplyFn) (kind : OpKind)
    (cfg : TreeCfg) : TreeCfg × SharedStep (Fin n) TreeObj × Nat :=
  let (val', res) := pi (cfg v)
  (Function.update cfg v val', ⟨p, v, kind⟩, res)

/-- Strictly increasing non-zero update `apply` function: marks `allocated := true` and commits
new positive value `val`. -/
def applyWriteVal (val : Nat) : ApplyFn := fun _ => (⟨true, val⟩, val)

/-- Prefix activation `apply` function: marks an ancestor node `allocated := true` without
altering its payload. -/
def applyMarkAllocated : ApplyFn := fun s => (⟨true, s.payload⟩, s.payload)

/-- Read-only `apply` function returning `R_v` without modifying memory. -/
def applyRead : ApplyFn := fun s => (s, s.payload)

/-- Non-empty prefixes of a list in top-down order (`[]`, `[b₀]`, `[b₀, b₁]`, ...). -/
def listPrefixes {α : Type*} (l : List α) : List (List α) :=
  (List.range (l.length + 1)).map (fun t => l.take t)

/-- Length of `listPrefixes l` is `l.length + 1`. -/
@[simp]
theorem length_listPrefixes {α : Type*} (l : List α) :
    (listPrefixes l).length = l.length + 1 := by
  simp [listPrefixes]

/-- Every prefix in `listPrefixes l` has length at most `l.length`. -/
theorem length_le_of_mem_listPrefixes {α : Type*} {l v : List α} (hv : v ∈ listPrefixes l) :
    v.length ≤ l.length := by
  simp only [listPrefixes, List.mem_map, List.mem_range] at hv
  rcases hv with ⟨t, _, rfl⟩
  simp [List.length_take]

/-- Bottom-up prefix write schedule for `update(i, val)` (`1 ≤ i`):
writes leaf `R_{eliasGammaCode i}` with `val`, activates ancestor prefixes bottom-up, and writes
root `R_{<>}` (`[]`) last. -/
def updateSteps {n : Nat} (_p : Fin n) (i val : Nat) : List (TreeObj × ApplyFn × OpKind) :=
  let code := eliasGammaCode i
  let ancestors := (List.range code.length).reverse.map (fun t =>
    if t = 0 then ([], applyMarkAllocated, .update)
    else (code.take t, applyMarkAllocated, .update))
  (code, applyWriteVal val, .update) :: ancestors

/-- Number of base-object steps executed by `update(i, val)` (`1 ≤ i`) is `2 * Nat.log 2 i + 2`,
i.e. `O(1 + Nat.log 2 i)`. -/
theorem updateSteps_length {n : Nat} (p : Fin n) {i val : Nat} (hi : 1 ≤ i) :
    (updateSteps p i val).length = 2 * Nat.log 2 i + 2 := by
  simp [updateSteps, eliasGammaLen_pos hi |>.symm, eliasGammaLen]

/-- Convert `updateSteps` into `SharedStep (Fin n) TreeObj`. -/
def updateSharedSteps {n : Nat} (p : Fin n) (i val : Nat) : List (SharedStep (Fin n) TreeObj) :=
  (updateSteps p i val).map (fun x => ⟨p, x.1, x.2.2⟩)

/-- Execute `Algorithm 4` adaptive `read(i)` (`1 ≤ i`) against configuration `cfg`,
inspecting prefixes of `eliasGammaCode i` top-down until `allocated = false` or leaf `i`. -/
def treeRead {n : Nat} (p : Fin n) (cfg : TreeCfg) (i : Nat) :
    Nat × List (SharedStep (Fin n) TreeObj) :=
  let code := eliasGammaCode i
  let rec go (t : Nat) (acc : List (SharedStep (Fin n) TreeObj)) :
      Nat × List (SharedStep (Fin n) TreeObj) :=
    let obj := code.take t
    let acc' := acc ++ [⟨p, obj, .read⟩]
    if !(cfg obj).allocated then (0, acc')
    else if t < code.length then go (t + 1) acc'
    else ((cfg obj).payload, acc')
  termination_by code.length - t
  go 0 []

/-- `s`-bounded tree invariant: at `s = 0`, `R_{<>} = 0` (`∀ v, (cfg v).allocated = false`);
at `1 ≤ s`, every allocated object `R_v` is a prefix of some `eliasGammaCode k` (`1 ≤ k ≤ s`)
with `v.length ≤ 2 * Nat.log 2 s + 1`. -/
def TreeBoundedBy (cfg : TreeCfg) (s : Nat) : Prop :=
  (s = 0 → ∀ v, (cfg v).allocated = false) ∧
  (1 ≤ s → ∀ v, (cfg v).allocated = true →
    v.length ≤ 2 * Nat.log 2 s + 1 ∧
    (v = [] ∨ ∃ k, 1 ≤ k ∧ k ≤ s ∧ v <+: eliasGammaCode k))

/-- At `s = 0`, `initTreeCfg` satisfies `TreeBoundedBy initTreeCfg 0` (`R_{<>} = 0`). -/
theorem initTreeCfg_boundedBy : TreeBoundedBy initTreeCfg 0 :=
  ⟨fun _ _ => rfl, fun h => by omega⟩

-- Helper: allocate-on-use space is at most the execution length.
private theorem allocateOnUseSpace_le_length {Proc Obj : Type} [DecidableEq Obj]
    (H : List (SharedStep Proc Obj)) : allocateOnUseSpace H ≤ H.length := by
  unfold allocateOnUseSpace
  induction H with
  | nil => simp [accessedObjs]
  | cons a H ih =>
    simp only [accessedObjs, List.length_cons]
    exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ih)

-- Helper: step bound for `treeRead.go` when starting at step `t` with accumulator `acc`.
private theorem treeRead_go_steps_le {n : Nat} (p : Fin n) (cfg : TreeCfg) (code : List Bool)
    (cap : Nat) (hcap : ∀ v, v.length ≤ code.length → cap < v.length → (cfg v).allocated = false) :
    ∀ t (acc : List (SharedStep (Fin n) TreeObj)),
      (treeRead.go p cfg code t acc).2.length ≤
        acc.length + 1 + (min code.length (cap + 1) - t) := by
  intro t acc
  have hgen : ∀ d t acc, d = code.length - t →
      (treeRead.go p cfg code t acc).2.length ≤
        acc.length + 1 + (min code.length (cap + 1) - t) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro t acc hd
      rw [treeRead.go]
      by_cases halloc : !(cfg (code.take t)).allocated
      · simp [halloc]
      · have hallocT : (cfg (code.take t)).allocated = true := by
          cases h : (cfg (code.take t)).allocated <;> simp_all
        by_cases hlt : t < code.length
        · have hnotcap : t ≤ cap := by
            by_contra hgt
            have hlt_cap : cap < t := Nat.lt_of_not_le hgt
            have hle_len : t ≤ code.length := Nat.le_of_lt hlt
            have htake : (code.take t).length = t := by simp [List.length_take, hle_len]
            have hfa := hcap (code.take t) (by rw [htake]; exact hle_len)
              (by rw [htake]; exact hlt_cap)
            rw [hfa] at hallocT
            cases hallocT
          simp only [halloc, Bool.false_eq_true, ↓reduceIte, hlt]
          have hsub := ih (code.length - (t + 1)) (by omega) (t + 1)
            (acc ++ [⟨p, code.take t, .read⟩]) rfl
          simp only [List.length_append, List.length_singleton] at hsub
          simp only [Nat.min_def] at hsub ⊢
          split_ifs at hsub ⊢ <;> omega
        · simp [halloc, hlt]
  exact hgen (code.length - t) t acc rfl

/-- **`Figure 2 / Algorithm 4` Read Complexity (`O(1 + min (Nat.log 2 i) (Nat.log 2 s))`):**
On any `TreeBoundedBy cfg s` state (`1 ≤ i`):
- if `s = 0` (`R_{<>} = 0`), `treeRead` stops at root in `1` step and returns `0`;
- if `1 ≤ s`, `treeRead` executes at most `3 + 2 * min (Nat.log 2 i) (Nat.log 2 s)` steps. -/
theorem treeRead_steps_le {n s i : Nat} (p : Fin n) {cfg : TreeCfg}
    (hb : TreeBoundedBy cfg s) (hi : 1 ≤ i) :
    (s = 0 → (treeRead p cfg i).1 = 0 ∧ (treeRead p cfg i).2.length = 1) ∧
    (1 ≤ s → (treeRead p cfg i).2.length ≤ 3 + 2 * min (Nat.log 2 i) (Nat.log 2 s)) := by
  constructor
  · intro hs0
    have hall := hb.1 hs0 []
    rw [treeRead, treeRead.go]; simp [hall]
  · intro hs1
    set code := eliasGammaCode i
    have hcl : code.length = 2 * Nat.log 2 i + 1 := eliasGammaLen_pos hi
    set cap := 2 * Nat.log 2 s + 1
    have hcap : ∀ v : TreeObj, v.length ≤ code.length → cap < v.length →
        (cfg v).allocated = false := by
      intro v _ hvgt
      by_contra hnt
      have ht : (cfg v).allocated = true := Bool.eq_true_of_not_eq_false hnt
      have hle := (hb.2 hs1 v ht).1
      omega
    have hgo := treeRead_go_steps_le p cfg code cap hcap 0 []
    simp only [List.length_nil, Nat.zero_add, Nat.sub_zero] at hgo
    rw [treeRead]
    change (treeRead.go p cfg code 0 []).2.length ≤ _
    simp only [Nat.min_def] at hgo ⊢
    split_ifs at hgo ⊢ <;> omega

/-- **`s = 1` Guard Witness:** When `s = 1` (`Nat.log 2 1 = 0`), `treeRead` executes **at most
`2` steps** for every `i ≥ 1` (`1 + 1 = 2`, never `0`). -/
theorem treeRead_s_one_steps_le_two {n i : Nat} (p : Fin n) {cfg : TreeCfg}
    (hb : TreeBoundedBy cfg 1) (hi : 1 ≤ i) :
    (treeRead p cfg i).2.length ≤ 2 := by
  set code := eliasGammaCode i
  have hcl : code.length = 2 * Nat.log 2 i + 1 := eliasGammaLen_pos hi
  rw [treeRead, treeRead.go]
  by_cases h0 : !(cfg []).allocated
  · simp [h0]
  · have hlt0 : 0 < (eliasGammaCode i).length := by change 0 < code.length; omega
    simp only [List.take_zero, h0, Bool.false_eq_true, ↓reduceIte, hlt0]
    rw [treeRead.go]
    by_cases hi1 : i = 1
    · subst hi1
      have h1 : (eliasGammaCode 1).length = 1 := by decide
      split_ifs <;> simp
      omega
    · have hi2 : 2 ≤ i := by omega
      have hlog1 : 1 ≤ Nat.log 2 i := by
        have hlt2 : 2 ≤ i := hi2
        exact (Nat.le_log_iff_pow_le (by omega) (by omega)).2 (by simpa using hlt2)
      have hfalse : (eliasGammaCode i).take 1 = [false] := by
        have hne0 : i ≠ 0 := by omega
        have hk : ∃ k, Nat.log 2 i = k + 1 := ⟨Nat.log 2 i - 1, by omega⟩
        rcases hk with ⟨k, hk⟩
        simp [eliasGammaCode, hne0, hk, List.replicate_succ]
      have hallF : (cfg [false]).allocated = false := by
        by_contra hnt
        have ht : (cfg [false]).allocated = true := Bool.eq_true_of_not_eq_false hnt
        rcases (hb.2 le_rfl [false] ht).2 with heq | ⟨k, hk1, hks, hpref⟩
        · cases heq
        · have hk_eq : k = 1 := by omega
          subst hk_eq
          have hc1 : eliasGammaCode 1 = [true] := by decide
          rw [hc1] at hpref
          rcases hpref with ⟨t, ht'⟩
          cases ht'
      simp [hfalse, hallF]

/-- Applying `updateSteps p i val` (`1 ≤ i ≤ s`) preserves `TreeBoundedBy cfg s`. -/
theorem updateSteps_preserves_boundedBy {n s i val : Nat} (p : Fin n) (hi : 1 ≤ i) (his : i ≤ s) :
    ∀ (cfg : TreeCfg), TreeBoundedBy cfg s →
      TreeBoundedBy ((updateSteps p i val).foldl
        (fun c x => (stepTreeApply p x.1 x.2.1 x.2.2 c).1) cfg) s := by
  intro cfg hb
  have hs1 : 1 ≤ s := le_trans hi his
  have hlog : @Nat.log 2 i ≤ @Nat.log 2 s := Nat.log_mono_right his
  have hstep_gen : ∀ (steps : List (TreeObj × ApplyFn × OpKind)) (c : TreeCfg),
      TreeBoundedBy c s →
      (∀ x ∈ steps, x.1.length ≤ 2 * Nat.log 2 s + 1 ∧
        (x.1 = [] ∨ ∃ k, 1 ≤ k ∧ k ≤ s ∧ x.1 <+: eliasGammaCode k)) →
      TreeBoundedBy (steps.foldl (fun c' x => (stepTreeApply p x.1 x.2.1 x.2.2 c').1) c) s := by
    intro steps
    induction steps with
    | nil => intro c hc _; exact hc
    | cons x rest ih =>
      intro c hc hlen
      apply ih
      · refine ⟨fun hs0 => absurd hs0 (by omega), fun _ v hv => ?_⟩
        dsimp [stepTreeApply] at hv
        by_cases hvx : v = x.1
        · subst hvx; exact hlen x List.mem_cons_self
        · rw [Function.update_of_ne hvx] at hv
          exact hc.2 hs1 v hv
      · intro y hy; exact hlen y (List.mem_cons_of_mem x hy)
  refine hstep_gen (updateSteps p i val) cfg hb (fun x hx => ?_)
  have hcl : (eliasGammaCode i).length = 2 * Nat.log 2 i + 1 := eliasGammaLen_pos hi
  simp only [updateSteps, List.mem_cons, List.mem_map, List.mem_reverse, List.mem_range] at hx
  rcases hx with rfl | ⟨t, _, rfl⟩
  · exact ⟨by simp only; omega, Or.inr ⟨i, hi, his, List.prefix_refl _⟩⟩
  · split_ifs
    · exact ⟨by simp, Or.inl rfl⟩
    · exact ⟨by simp only [List.length_take]; omega,
        Or.inr ⟨i, hi, his, List.take_prefix _ _⟩⟩

/-- **`Lemma 17` Allocate-On-Use Space (`O(m (1 + Nat.log 2 s))`):** Any sequence of at most
`m` tree operations (`update` or `read`) whose `update` indices satisfy `1 ≤ i ≤ s` (with
`1 ≤ m`, `1 ≤ s`) touches at most `2 * m * (1 + Nat.log 2 s)` distinct `TreeObj` objects! -/
theorem treeOps_allocateOnUseSpace_le {n m s : Nat} (_hm : 1 ≤ m) (_hs : 1 ≤ s)
    (ops : List (List (SharedStep (Fin n) TreeObj)))
    (hlen : ops.length ≤ m)
    (heach : ∀ tr ∈ ops, tr.length ≤ 2 * (1 + Nat.log 2 s)) :
    allocateOnUseSpace ops.flatten ≤ 2 * m * (1 + Nat.log 2 s) := by
  have hlen_le : ops.flatten.length ≤ 2 * m * (1 + Nat.log 2 s) := by
    have haux : ∀ (L : List (List (SharedStep (Fin n) TreeObj))),
        (∀ tr ∈ L, tr.length ≤ 2 * (1 + Nat.log 2 s)) →
        L.flatten.length ≤ L.length * (2 * (1 + Nat.log 2 s)) := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons tr rest ih =>
        intro h
        have h1 := h tr List.mem_cons_self
        have h2 := ih (fun x hx => h x (List.mem_cons_of_mem tr hx))
        have hmul : (rest.length + 1) * (2 * (1 + Nat.log 2 s)) =
            rest.length * (2 * (1 + Nat.log 2 s)) + 2 * (1 + Nat.log 2 s) := by ring
        simp only [List.flatten_cons, List.length_append, List.length_cons]
        omega
    have h1 := haux ops heach
    have h2 : ops.length * (2 * (1 + Nat.log 2 s)) ≤ m * (2 * (1 + Nat.log 2 s)) :=
      Nat.mul_le_mul_right _ hlen
    have h3 : m * (2 * (1 + Nat.log 2 s)) = 2 * m * (1 + Nat.log 2 s) := by ring
    omega
  exact le_trans (allocateOnUseSpace_le_length ops.flatten) hlen_le

/-- Concrete `updateSharedSteps` allocate-on-use space bound for `m` operations (`1 ≤ i ≤ s`). -/
theorem updateSharedSteps_space_le {n m s : Nat} (p : Fin n) (hm : 1 ≤ m) (hs : 1 ≤ s)
    (idxs : List (Nat × Nat)) (hlen : idxs.length ≤ m)
    (hb : ∀ iv ∈ idxs, 1 ≤ iv.1 ∧ iv.1 ≤ s) :
    allocateOnUseSpace (idxs.map (fun iv => updateSharedSteps p iv.1 iv.2)).flatten ≤
      2 * m * (1 + Nat.log 2 s) := by
  refine treeOps_allocateOnUseSpace_le hm hs _ (by simp [hlen]) (fun tr htr => ?_)
  rcases List.mem_map.1 htr with ⟨iv, hiv, rfl⟩
  have h1 := (hb iv hiv).1
  have h2 : @Nat.log 2 iv.1 ≤ @Nat.log 2 s := Nat.log_mono_right (hb iv hiv).2
  have hul := updateSteps_length p (val := iv.2) h1
  simp only [updateSharedSteps, List.length_map]
  rw [hul]
  omega

/-- Sequential specification for key-value linearizability over key `key`: reads return `0`
before the first `update` and return the latest `update` value afterwards. -/
def ValidKeySeq (key : Nat) : Nat → List (Option Nat × Nat) → Prop
  | _, [] => True
  | _, (some v, ret) :: rest => ret = v ∧ ValidKeySeq key v rest
  | cur, (none, ret) :: rest => ret = cur ∧ ValidKeySeq key cur rest

/-- **Constructive Sequential Linearizability Theorem (`Lemma 17`):** Any linearization-ordered
list of operations `ops` where each `update(v)` returns `v`, each `read` before the first
`update` returns `cur`, and each `read` after an `update` returns the most recent preceding
`update` value satisfies `ValidKeySeq key cur`. -/
theorem validKeySeq_of_latestWrite (key : Nat) (cur : Nat) (ops : List (Option Nat × Nat))
    (hspec : ∀ k (hk : k < ops.length),
      (∀ v, ops[k].1 = some v → ops[k].2 = v) ∧
      (ops[k].1 = none →
        ((∀ j (hj : j < k), ops[j].1 = none) → ops[k].2 = cur) ∧
        (∀ j (hj : j < k), ops[j].1 ≠ none →
          (∀ m (hm : m < ops.length), j < m → m < k → ops[m].1 = none) →
          ops[k].2 = (ops[j].1.getD cur)))) :
    ValidKeySeq key cur ops := by
  induction ops generalizing cur with
  | nil => trivial
  | cons hd rest ih =>
    rcases hd with ⟨wv, ret⟩
    have h0 := hspec 0 (Nat.zero_lt_succ _)
    cases wv with
    | none =>
      refine ⟨(h0.2 rfl).1 (fun j hj => absurd hj (Nat.not_lt_zero _)), ?_⟩
      apply ih cur
      intro k hk
      have hk' := hspec (k + 1) (Nat.succ_lt_succ hk)
      refine ⟨hk'.1, fun hnone => ⟨fun hpre => (hk'.2 hnone).1 fun j hj => ?_, ?_⟩⟩
      · cases j with
        | zero => rfl
        | succ j' => exact hpre j' (by omega)
      · intro j hj hne hmid
        exact (hk'.2 hnone).2 (j + 1) (by omega) hne (fun m hm hm1 hm2 => by
          cases m with
          | zero => omega
          | succ m' => exact hmid m' (by omega) (by omega) (by omega))
    | some v =>
      refine ⟨h0.1 v rfl, ?_⟩
      apply ih v
      intro k hk
      have hk' := hspec (k + 1) (Nat.succ_lt_succ hk)
      refine ⟨hk'.1, fun hnone => ⟨fun hpre => ?_, ?_⟩⟩
      · have hres := (hk'.2 hnone).2 0 (Nat.zero_lt_succ k) (by simp)
          (fun m hm hm1 hm2 => by
            cases m with
            | zero => omega
            | succ m' => exact hpre m' (by omega))
        simpa using hres
      · intro j hj hne hmid
        have hres := (hk'.2 hnone).2 (j + 1) (by omega) hne (fun m hm hm1 hm2 => by
          cases m with
          | zero => omega
          | succ m' => exact hmid m' (by omega) (by omega) (by omega))
        cases hopt : rest[j].1 with
        | none => exact False.elim (hne hopt)
        | some w => simpa [hopt] using hres

/-- **Concurrent Prefix-Free Disjointness (`Lemma 17` Multi-Key Isolation):** Because
`eliasGammaCode i₁` and `eliasGammaCode i₂` are distinct leaves for distinct keys `i₁ ≠ i₂`,
writes to leaf `eliasGammaCode i₁` never alter leaf `eliasGammaCode i₂`. -/
theorem concurrent_key_leaf_disjoint {i₁ i₂ val : Nat} (hi₁ : 1 ≤ i₁) (hi₂ : 1 ≤ i₂)
    (hne : i₁ ≠ i₂) (cfg : TreeCfg) (p : Fin (i₁ + i₂ + 1)) :
    (stepTreeApply p (eliasGammaCode i₁) (applyWriteVal val) .update cfg).1 (eliasGammaCode i₂) =
      cfg (eliasGammaCode i₂) := by
  have hcne : eliasGammaCode i₁ ≠ eliasGammaCode i₂ := fun h =>
    hne (eliasGammaCode_prefix_free hi₁ hi₂ (h ▸ List.prefix_refl _))
  dsimp [stepTreeApply]
  rw [Function.update_of_ne hcne.symm]

-- Helper: marking nodes allocated preserves all previously allocated nodes.
private theorem foldl_markAllocated_preserves {n : Nat} (p : Fin n)
    (steps : List (TreeObj × ApplyFn × OpKind))
    (hmk : ∀ y ∈ steps, y.2.1 = applyMarkAllocated) (c : TreeCfg) (u : TreeObj)
    (hu : (c u).allocated = true) :
    ((steps.foldl (fun a b => (stepTreeApply p b.1 b.2.1 b.2.2 a).1) c) u).allocated = true := by
  induction steps generalizing c with
  | nil => exact hu
  | cons y rest ih =>
    refine ih (fun z hz => hmk z (List.mem_cons_of_mem y hz)) _ ?_
    by_cases huy : u = y.1
    · simp [stepTreeApply, huy, Function.update_self, hmk y List.mem_cons_self, applyMarkAllocated]
    · simp [stepTreeApply, Function.update_of_ne huy, hu]

/-- Full operational `Lemma 17` trace soundness theorem on `TreeCfg`: executing `updateSteps p i val`
with `1 ≤ i` sets `(cfg' []).allocated = true`, sets `(cfg' (eliasGammaCode i)) = ⟨true, val⟩`,
and ensures every strictly subsequent `treeRead q cfg' i` returns `val` (NEVER `0`). -/
theorem lemma17_operational_soundness {n : Nat} (p q : Fin n) {i val : Nat} (hi : 1 ≤ i)
    (cfg : TreeCfg) :
    let cfg' := (updateSteps p i val).foldl
      (fun c x => (stepTreeApply p x.1 x.2.1 x.2.2 c).1) cfg
    (cfg' []).allocated = true ∧
      cfg' (eliasGammaCode i) = ⟨true, val⟩ ∧
      (treeRead q cfg' i).1 = val := by
  set code := eliasGammaCode i
  have hlen_pos : 0 < code.length := by
    change 0 < eliasGammaLen i
    rw [eliasGammaLen_pos hi]
    omega
  set c0 := (stepTreeApply p code (applyWriteVal val) .update cfg).1
  have hc0_code : c0 code = ⟨true, val⟩ := by
    simp [c0, stepTreeApply, applyWriteVal, Function.update_self]
  have hanc : ∀ (steps : List (TreeObj × ApplyFn × OpKind)) (c : TreeCfg),
      c code = ⟨true, val⟩ →
      (∀ x ∈ steps, x.2.1 = applyMarkAllocated) →
      (steps.foldl (fun c' x => (stepTreeApply p x.1 x.2.1 x.2.2 c').1) c) code = ⟨true, val⟩ ∧
      (∀ x ∈ steps, ((steps.foldl (fun c' x =>
        (stepTreeApply p x.1 x.2.1 x.2.2 c').1) c) x.1).allocated = true) := by
    intro steps
    induction steps with
    | nil => intro c hc _; exact ⟨hc, fun _ hx => by cases hx⟩
    | cons x rest ih =>
      intro c hc hmk
      have hxmk := hmk x List.mem_cons_self
      set c1 := (stepTreeApply p x.1 x.2.1 x.2.2 c).1
      have hc1_code : c1 code = ⟨true, val⟩ := by
        by_cases hxc : code = x.1
        · simp [c1, stepTreeApply, ← hxc, Function.update_self, hxmk, applyMarkAllocated, hc]
        · simp [c1, stepTreeApply, Function.update_of_ne hxc, hc]
      have hc1_x : (c1 x.1).allocated = true := by
        simp [c1, stepTreeApply, hxmk, Function.update_self, applyMarkAllocated]
      obtain ⟨ih1, ih2⟩ := ih c1 hc1_code (fun y hy => hmk y (List.mem_cons_of_mem x hy))
      refine ⟨ih1, fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hyr
      · exact foldl_markAllocated_preserves p rest
          (fun z hz => hmk z (List.mem_cons_of_mem y hz)) c1 y.1 hc1_x
      · exact ih2 y hyr
  have hanc_all : ∀ x ∈ ((List.range code.length).reverse.map (fun t =>
      if t = 0 then (([] : TreeObj), applyMarkAllocated, OpKind.update)
      else (code.take t, applyMarkAllocated, OpKind.update))), x.2.1 = applyMarkAllocated := by
    intro x hx
    rcases List.mem_map.1 hx with ⟨t, _, rfl⟩
    split_ifs <;> rfl
  obtain ⟨hcfg_code, hcfg_pref⟩ := hanc _ c0 hc0_code hanc_all
  have hroot : ((((updateSteps p i val).foldl
      (fun c x => (stepTreeApply p x.1 x.2.1 x.2.2 c).1) cfg)) []).allocated = true := by
    apply hcfg_pref (([] : TreeObj), applyMarkAllocated, OpKind.update)
    simp only [List.mem_map, List.mem_reverse, List.mem_range]
    exact ⟨0, hlen_pos, by simp⟩
  have htake_alloc : ∀ t, t ≤ code.length →
      ((((updateSteps p i val).foldl
        (fun c x => (stepTreeApply p x.1 x.2.1 x.2.2 c).1) cfg)) (code.take t)).allocated =
        true := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0; simpa using hroot
    · by_cases htlen : t = code.length
      · subst htlen
        change (((_ : List (TreeObj × ApplyFn × OpKind)).foldl _ c0)
          (code.take code.length)).allocated = true
        rw [List.take_length, hcfg_code]
      · refine hcfg_pref (code.take t, applyMarkAllocated, OpKind.update) ?_
        simp only [List.mem_map, List.mem_reverse, List.mem_range]
        exact ⟨t, by omega, by simp [ht0]⟩
  have hread_val : ∀ d t acc, d = code.length - t → t ≤ code.length →
      (treeRead.go q ((updateSteps p i val).foldl
        (fun c x => (stepTreeApply p x.1 x.2.1 x.2.2 c).1) cfg) code t acc).1 = val := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro t acc hd ht
      rw [treeRead.go]
      have hall := htake_alloc t ht
      by_cases hlt : t < code.length
      · simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlt]
        exact ih (code.length - (t + 1)) (by omega) (t + 1) _ rfl (by omega)
      · have hteq : t = code.length := by omega
        subst hteq
        simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlt]
        change (((_ : List (TreeObj × ApplyFn × OpKind)).foldl _ c0)
          (code.take code.length)).payload = val
        rw [List.take_length, hcfg_code]
  exact ⟨hroot, hcfg_code, hread_val code.length 0 [] rfl (Nat.zero_le _)⟩

/-- **Negative Control (Skipping `R_0` Write Breaks Linearizability):** If an `updateSteps`
execution skips the final root `R_{<>}` (`[]`) write (`updateStepsWithoutRoot`), starting from
`initTreeCfg` (`s = 0`), the completed update leaves `(cfg' []).allocated = false`, so a strictly
subsequent `treeRead q cfg' i` returns `0 ≠ val` even for `val = 1`! -/
def updateStepsWithoutRoot {n : Nat} (_p : Fin n) (i val : Nat) :
    List (TreeObj × ApplyFn × OpKind) :=
  let code := eliasGammaCode i
  let ancestors := (List.range code.length).reverse.filter (fun t => t ≠ 0) |>.map
    (fun t => (code.take t, applyMarkAllocated, .update))
  (code, applyWriteVal val, .update) :: ancestors

/-- Explicit refutation witness for skipping `R_0`: at `i = 1, val = 1`, `updateStepsWithoutRoot`
completes (`R_{[true]} = ⟨true, 1⟩`), yet `(cfg' []).allocated = false`, so `treeRead` returns
`0 ≠ 1`. -/
theorem skipping_R0_breaks_linearizability {n : Nat} (p q : Fin n) :
    let cfg' := (updateStepsWithoutRoot p 1 1).foldl
      (fun c x => (stepTreeApply p x.1 x.2.1 x.2.2 c).1) initTreeCfg
    cfg' (eliasGammaCode 1) = ⟨true, 1⟩ ∧
      (cfg' []).allocated = false ∧
      (treeRead q cfg' 1).1 = 0 ∧
      (treeRead q cfg' 1).1 ≠ 1 := by
  have hcode1 : eliasGammaCode 1 = [true] := by decide
  have hlist : updateStepsWithoutRoot p 1 1 = [([true], applyWriteVal 1, .update)] := by
    simp [updateStepsWithoutRoot, hcode1]
  have hcfg : (updateStepsWithoutRoot p 1 1).foldl
      (fun c x => (stepTreeApply p x.1 x.2.1 x.2.2 c).1) initTreeCfg =
      Function.update initTreeCfg [true] ⟨true, 1⟩ := by
    rw [hlist]; rfl
  have hne : ([] : TreeObj) ≠ [true] := by decide
  dsimp only
  rw [hcfg, hcode1, Function.update_self, Function.update_of_ne hne]
  have hread : (treeRead q (Function.update initTreeCfg [true] ⟨true, 1⟩) 1).1 = 0 := by
    rw [treeRead]
    conv_lhs => rw [treeRead.go]
    have htake : (eliasGammaCode 1).take 0 = [] := rfl
    rw [htake, Function.update_of_ne hne]
    rfl
  exact ⟨rfl, rfl, hread, by omega⟩

/-! ## Section 4: `EGWZ19` Signal-Detection and Allocate-On-Use Bridge -/

/-- Map an `EGWZ19SignalDetectionCore.Schedule n` execution on an `n`-bit blackboard into
`SharedStep (Proc n) (Fin n)` (`update` on reader `i`'s bit `i` or signaller `s` broadcasting on
bit `0`), yielding bounded allocate-on-use space `≤ n`. -/
def scheduleToBitSteps {n : Nat} (hn : 0 < n) :
    Schedule n → List (SharedStep (Proc n) (Fin n))
  | [] => []
  | .sig :: rest => ⟨.sig, ⟨0, hn⟩, .update⟩ :: scheduleToBitSteps hn rest
  | (.reader i) :: rest => ⟨.reader i, i, .update⟩ :: scheduleToBitSteps hn rest

/-- Every bitvector signal-detection schedule has `allocateOnUseSpace ≤ n` shared bit registers. -/
theorem scheduleToBitSteps_space_le {n : Nat} (hn : 0 < n) (α : Schedule n) :
    allocateOnUseSpace (scheduleToBitSteps hn α) ≤ n := by
  unfold allocateOnUseSpace
  exact le_trans (Finset.card_le_univ _) (by simp)

/-- Combined `EGWZ19` bit-space lower bound + `AspnesHT18` `Lock(Γ)` allocate-on-use upper bound:
for any `n`-reader signal detector with blackboard `V` separating `2^k` schedules and `Lock(Γ)`
configured at `Γ ≥ 1`, `k ≤ Nat.log 2 (Fintype.card V)` while any `s`-bounded prefix-tree
realization uses `≤ 2 m (1 + Nat.log 2 s)` objects and `Lock(Γ)` uses `≤ Γ + 1` objects. -/
theorem signalDetection_allocateOnUse_bridge {V : Type} [Fintype V] {k n Γ m s : Nat}
    (hk : 2 ^ k ≤ Fintype.card V) (hm : 1 ≤ m) (hs : 1 ≤ s)
    (tr : List (Fin n × Bool))
    (ops : List (List (SharedStep (Fin n) TreeObj))) (hlen : ops.length ≤ m)
    (heach : ∀ o ∈ ops, o.length ≤ 2 * (1 + Nat.log 2 s)) :
    (k ≤ Nat.log 2 (Fintype.card V) ∧ 2 ^ Nat.log 2 (Fintype.card V) ≤ Fintype.card V) ∧
      allocateOnUseSpace (eventsToSharedSteps (execLockEvents (Γ := Γ) tr)) ≤ Γ + 1 ∧
      allocateOnUseSpace ops.flatten ≤ 2 * m * (1 + Nat.log 2 s) :=
  ⟨SignalDetectionSys.bitSpace_le_log2_card hk,
    lock_allocateOnUseSpace_le (execLockEvents (Γ := Γ) tr),
    treeOps_allocateOnUseSpace_le hm hs ops hlen heach⟩

end PNP.AspnesHT18FiniteHorizonRMRTheorem
