/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.HelmiHPW11TimestampModelCore

/-!
# Wait-Free One-Shot Timestamp Algorithms (`⌈n/2⌉` & `⌈2√M⌉` Registers) (Helmi–Higham–Pacheco–Woelfel, 2011/2014)

Complete pure-`ℕ` operational formalization of Sections 5 and 6 of:
- Maryam Helmi, Lisa Higham, Eduardo Pacheco, and Philipp Woelfel,
  *The Space Complexity of Long-lived and One-Shot Timestamp Implementations*,
  PODC 2011 (`doi:10.1145/1993806.1993826`), *Journal of the ACM* 2014
  (`doi:10.1145/2559904`), full manuscript `arXiv:1103.5794v2`.

## Contents

1. **Algorithms 1 & 2 — Non-Atomic `⌈n/2⌉`-Register 2-Writer One-Shot Timestamps (`Lemma 5.1`):**
   - Exact partner assignment (`2i - 1` and `2i` in 1-based indexing, `2i` and `2i + 1` in 0-based
     indexing; explicit refutation of the published comment typo `2i` and `2i + 1` at `p = 1`).
   - Full non-atomic read-then-write operational state machine (`Alg2Cfg`, `alg2Step`), proving
     register monotonicity across every interleaving, happens-before correctness, wait-freedom
     (`≤ ⌈n/2⌉ + 2` steps/process), and `allocateOnUseSpace ≤ ⌈n/2⌉`.
   - Concrete executable `3`-writer counterexample (`n = 4`, `{0, 1, 2}` sharing `R[0]`) witnessing
     both a register decrease (`2 → 1`) and a happens-before timestamp violation (`2` followed by `2`).
2. **Algorithms 3 & 4 — Optimal Wait-Free `⌈2√M⌉`-Register Timestamp Implementation (`Theorem 1.3`):**
   - Exact lexicographic `compare` (`alg3Compare`, bridged to `ChenWei16RegisterModelCore.LinPt.lt`)
     and complete operational state machine (`Alg4Cfg`, `alg4Step`) covering Lines 1–16 verbatim.
   - `Claim 6.1(a)–(d)` (including ABA-free uniqueness of `(lastId, reg)` bridging to Module 1's
     inline double-collect `scan`), `Claim 6.3`, and `Lemma 6.4` (happens-before correctness).
   - Phase decomposition, `Claims 6.6–6.12` (including the repaired `Claim 6.9` `ϕ = 1` vacuous
     for-loop base case), and the **repaired `Claim 6.13`**:
     - strengthened invalidation bound `|I| ≤ 2 * M - Φ_max` closing the published `|I| ≤ 2M`
       proof gap in `Lemma 6.5` (explicitly refuted at `M = 1` and `M = 4`),
     - explicit Line-8/15 vs. Line-11 branch split in `I_4` (closing the published `myrnd_b = x`
       gap, explicitly refuted by a concrete reachable `Alg4` trace where `f(w)` is a Line-15 write
       with `myrnd_b = 1 ≠ 2 = x`).
   - `Lemma 6.5` (`∀ t, R[⌈2√M⌉] = ⊥` and `allocateOnUseSpace ≤ ⌈2√M⌉`), `Lemma 6.14`
     (wait-freedom via ABA-free double-collect `scan` in `≤ M * (⌈2√M⌉ - 1) + 2` collects),
     `Theorem 1.3`, and a concrete execution showing omitting Line 11 violates happens-before
     (`(3, 2)` followed by `(3, 1)`).
-/

set_option autoImplicit false

namespace PNP.HelmiHPW11OneShotAlgorithmsTheorem

open PNP.ChenWei16RegisterModelCore
open PNP.AspnesHT18AbortableLockCore
open PNP.HelmiHPW11TimestampModelCore

/-! ## Section 1: Algorithms 1 & 2 (`Lemma 5.1`, Non-Atomic Soundness & 3-Writer Counterexample) -/

/-- **Algorithm 1 (`simple-compare`):** Compares two natural-number timestamps via strict `<`. -/
def simpleCompare (t₁ t₂ : ℕ) : Bool :=
  decide (t₁ < t₂)

/-- Partner register index `p.1 / 2 : Fin (ceilDiv n 2)` for process `p : Fin n` (0-based,
matching 1-based `⌈(p + 1) / 2⌉` where register `i` is shared by processes `2i - 1` and `2i`). -/
def alg2PartnerReg {n : ℕ} (p : Fin n) : Fin (ceilDiv n 2) :=
  ⟨p.1 / 2, by
    have hlt := p.2
    have hmul : n ≤ 2 * ceilDiv n 2 := le_mul_ceilDiv n (by decide)
    omega⟩

/-- At most `2` processes share any register `i : Fin (ceilDiv n 2)` in Algorithm 2. -/
theorem alg2_partner_count_le_two {n : ℕ} (i : Fin (ceilDiv n 2)) :
    (Finset.univ.filter (fun p : Fin n => alg2PartnerReg p = i)).card ≤ 2 := by
  let S := Finset.univ.filter (fun p : Fin n => alg2PartnerReg p = i)
  have hsub : S.image Fin.val ⊆ {2 * i.1, 2 * i.1 + 1} := fun x hx => by
    rcases Finset.mem_image.1 hx with ⟨p, hp, rfl⟩
    have hdiv : p.1 / 2 = i.1 := congrArg Fin.val (Finset.mem_filter.1 hp).2
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have := Finset.card_le_card hsub; rw [Finset.card_image_of_injective S Fin.val_injective] at this
  have : ({2 * i.1, 2 * i.1 + 1} : Finset ℕ).card ≤ 2 := Finset.card_le_two
  change S.card ≤ 2; omega

/-- Refutation of Algorithm 2's published comment typo (`2i` and `2i + 1` in 1-based indexing):
for `i = 1`, `⌈1 / 2⌉ = 1` and `⌈2 / 2⌉ = 1`, whereas `⌈3 / 2⌉ = 2 ≠ 1`. -/
theorem alg2_comment_partner_typo_refuted :
    ceilDiv 1 2 = 1 ∧ ceilDiv 2 2 = 1 ∧ ceilDiv 3 2 = 2 ∧
    (∀ p i : ℕ, 1 ≤ p → 1 ≤ i → (ceilDiv p 2 = i ↔ p = 2 * i - 1 ∨ p = 2 * i)) := by
  refine ⟨by decide, by decide, by decide, fun p i hp hi => by unfold ceilDiv; omega⟩

/-- Local program state of one process in non-atomic Algorithm 2:
- `notStarted`: idle before calling `simple-getTS()`,
- `loop i sum`: about to process index `i` (if `i = p / 2`, reads `tmp := R[i]`, else reads `R[i]`
  into `sum`),
- `writeInc i tmp sum`: has atomically read `tmp := R[i]` and is poised to atomically write
  `R[i] := tmp + 1`,
- `readAfterInc i sum`: has written `R[i]` and is poised to atomically read `R[i]` into `sum`,
- `done ts`: completed `simple-getTS()` returning `ts`. -/
inductive Alg2ProcState where
  | notStarted
  | loop (i sum : ℕ)
  | writeInc (i tmp sum : ℕ)
  | readAfterInc (i sum : ℕ)
  | done (ts : ℕ)
  deriving DecidableEq, Repr

/-- Whether process `p` has already executed its non-atomic write to `R[p / 2]`. -/
def Alg2ProcState.hasWritten {n : ℕ} (p : Fin n) : Alg2ProcState → Bool
  | .notStarted => false
  | .loop i _ => decide (p.1 / 2 < i)
  | .writeInc _ _ _ => false
  | .readAfterInc _ _ => true
  | .done _ => true

/-- Global configuration of non-atomic Algorithm 2 over `m = ceilDiv n 2` shared registers. -/
structure Alg2Cfg (n : ℕ) where
  -- Current natural-number value of each shared register `R[0 .. ceilDiv n 2 - 1]`.
  mem : Fin (ceilDiv n 2) → ℕ
  -- Current local state of each process `p : Fin n`.
  proc : Fin n → Alg2ProcState

/-- Initial configuration of Algorithm 2: all registers `0`, all processes `.notStarted`. -/
def alg2InitCfg (n : ℕ) : Alg2Cfg n where
  mem := fun _ => 0
  proc := fun _ => .notStarted

/-- Number of processes sharing register `i` that have already executed their write to `R[i]`. -/
def alg2WrittenCount {n : ℕ} (cfg : Alg2Cfg n) (i : Fin (ceilDiv n 2)) : ℕ :=
  (Finset.univ.filter (fun p : Fin n => alg2PartnerReg p = i ∧ (cfg.proc p).hasWritten p)).card

/-- Single atomic step of process `p` in non-atomic Algorithm 2, returning the updated
configuration and optional `SharedStep` access record. -/
def alg2Step {n : ℕ} (cfg : Alg2Cfg n) (p : Fin n) :
    Alg2Cfg n × Option (SharedStep (Fin n) (Fin (ceilDiv n 2))) :=
  match cfg.proc p with
  | .notStarted =>
      ({ cfg with proc := fun q => if q = p then (if ceilDiv n 2 = 0 then .done 0 else .loop 0 0) else cfg.proc q },
       none)
  | .loop i sum =>
      if hi : i < ceilDiv n 2 then
        let reg : Fin (ceilDiv n 2) := ⟨i, hi⟩
        let v := cfg.mem reg
        if i = p.1 / 2 then
          ({ cfg with proc := fun q => if q = p then .writeInc i v sum else cfg.proc q },
           some { proc := p, obj := reg, kind := .read })
        else
          let nextSt := if i + 1 < ceilDiv n 2 then Alg2ProcState.loop (i + 1) (sum + v) else .done (sum + v)
          ({ cfg with proc := fun q => if q = p then nextSt else cfg.proc q },
           some { proc := p, obj := reg, kind := .read })
      else ({ cfg with proc := fun q => if q = p then .done sum else cfg.proc q }, none)
  | .writeInc i tmp sum =>
      if hi : i < ceilDiv n 2 then
        let reg : Fin (ceilDiv n 2) := ⟨i, hi⟩
        ({ mem := fun r => if r = reg then tmp + 1 else cfg.mem r
           proc := fun q => if q = p then .readAfterInc i sum else cfg.proc q },
         some { proc := p, obj := reg, kind := .update })
      else (cfg, none)
  | .readAfterInc i sum =>
      if hi : i < ceilDiv n 2 then
        let reg : Fin (ceilDiv n 2) := ⟨i, hi⟩
        let nextSt := if i + 1 < ceilDiv n 2 then Alg2ProcState.loop (i + 1) (sum + cfg.mem reg)
          else .done (sum + cfg.mem reg)
        ({ cfg with proc := fun q => if q = p then nextSt else cfg.proc q },
         some { proc := p, obj := reg, kind := .read })
      else (cfg, none)
  | .done _ => (cfg, none)

/-- Execute a finite asynchronous schedule `sched : List (Fin n)` of Algorithm 2 from `cfg`. -/
def alg2Exec {n : ℕ} (cfg : Alg2Cfg n) : List (Fin n) → Alg2Cfg n
  | [] => cfg
  | p :: ps => alg2Exec (alg2Step cfg p).1 ps

/-- Collect all `SharedStep` memory accesses performed during Algorithm 2 schedule `sched`. -/
def alg2SharedSteps {n : ℕ} (cfg : Alg2Cfg n) :
    List (Fin n) → List (SharedStep (Fin n) (Fin (ceilDiv n 2)))
  | [] => []
  | p :: ps =>
      let res := alg2Step cfg p
      match res.2 with
      | none => alg2SharedSteps res.1 ps
      | some s => s :: alg2SharedSteps res.1 ps

/-- **Algorithm 2 Space Bound:** Every execution of Algorithm 2 has allocate-on-use space at most
`⌈n / 2⌉` registers. -/
theorem alg2_allocateOnUseSpace_le {n : ℕ} (cfg : Alg2Cfg n) (sched : List (Fin n)) :
    allocateOnUseSpace (alg2SharedSteps cfg sched) ≤ ceilDiv n 2 := by
  have h := allocateOnUseSpace_le_fintype_card (alg2SharedSteps cfg sched)
  simpa [Fintype.card_fin] using h

/-- Inductive safety invariant for non-atomic 2-writer Algorithm 2. -/
structure Alg2Inv {n : ℕ} (cfg : Alg2Cfg n) : Prop where
  -- Each register's value never exceeds the number of writers that have already written to it.
  mem_le_written : ∀ i : Fin (ceilDiv n 2), cfg.mem i ≤ alg2WrittenCount cfg i
  -- Each register is positive iff at least one writer has written to it.
  written_pos_iff : ∀ i : Fin (ceilDiv n 2), 1 ≤ alg2WrittenCount cfg i ↔ 1 ≤ cfg.mem i
  -- Well-formedness of local PCs and `tmp` values.
  pc_ok : ∀ p : Fin n,
    match cfg.proc p with
    | .notStarted => True
    | .loop i _ => i < ceilDiv n 2
    | .writeInc i tmp _ => i = p.1 / 2 ∧ tmp ≤ cfg.mem (alg2PartnerReg p)
    | .readAfterInc i _ => i = p.1 / 2
    | .done _ => True

/-- The initial configuration of Algorithm 2 satisfies `Alg2Inv`. -/
theorem alg2InitCfg_inv (n : ℕ) : Alg2Inv (alg2InitCfg n) where
  mem_le_written := fun _ => Nat.zero_le _
  written_pos_iff := fun i => by
    have h0 : alg2WrittenCount (alg2InitCfg n) i = 0 := by
      simp [alg2WrittenCount, alg2InitCfg, Alg2ProcState.hasWritten]
    rw [h0]; simp [alg2InitCfg]
  pc_ok := fun _ => trivial

-- Helper: changing `proc` without changing any `hasWritten` flag preserves `alg2WrittenCount`.
private theorem alg2WrittenCount_eq_of_same {n : ℕ} (cfg : Alg2Cfg n) (proc' : Fin n → Alg2ProcState)
    (h : ∀ q, (proc' q).hasWritten q = (cfg.proc q).hasWritten q) (j : Fin (ceilDiv n 2)) :
    alg2WrittenCount (Alg2Cfg.mk cfg.mem proc') j = alg2WrittenCount cfg j := by
  unfold alg2WrittenCount; congr 1; ext q; simp only [Finset.mem_filter, h q]

/-- **Key Non-Atomic Monotonicity & Invariant Preservation Lemma (`[HelmiHPW11-E5]`):**
Every atomic step of Algorithm 2 preserves `Alg2Inv` AND never decreases any register value
(even though `R[i] := R[i] + 1` is split into separate read and write steps!). -/
theorem alg2Step_inv_and_mono {n : ℕ} {cfg : Alg2Cfg n} (hinv : Alg2Inv cfg) (p : Fin n) :
    Alg2Inv (alg2Step cfg p).1 ∧ ∀ i : Fin (ceilDiv n 2), cfg.mem i ≤ (alg2Step cfg p).1.mem i := by
  have hpc := hinv.pc_ok p
  have hlift_same : ∀ (st' : Alg2ProcState),
      st'.hasWritten p = (cfg.proc p).hasWritten p →
      (match st' with
        | .notStarted => True
        | .loop i _ => i < ceilDiv n 2
        | .writeInc i tmp _ => i = p.1 / 2 ∧ tmp ≤ cfg.mem (alg2PartnerReg p)
        | .readAfterInc i _ => i = p.1 / 2
        | .done _ => True) →
      Alg2Inv (Alg2Cfg.mk cfg.mem (fun q => if q = p then st' else cfg.proc q)) := by
    intro st' hhw hok
    have hw := alg2WrittenCount_eq_of_same cfg (fun q => if q = p then st' else cfg.proc q)
      (fun q => by by_cases hqp : q = p <;> simp [hqp, hhw])
    refine ⟨fun j => by rw [hw j]; exact hinv.mem_le_written j,
      fun j => by rw [hw j]; exact hinv.written_pos_iff j, fun q => ?_⟩
    by_cases hqp : q = p
    · subst hqp; simp only [↓reduceIte]; exact hok
    · simp only [hqp, ↓reduceIte]; exact hinv.pc_ok q
  cases hp : cfg.proc p with
  | notStarted =>
      unfold alg2Step; rw [hp]
      by_cases hm0 : ceilDiv n 2 = 0
      · simp only [hm0, ↓reduceIte]
        have h0 : ∀ i : Fin (ceilDiv n 2), False := fun i => by have := i.2; omega
        exact ⟨⟨fun i => False.elim (h0 i), fun i => False.elim (h0 i),
          fun q => by by_cases hqp : q = p <;> simp [hqp, hinv.pc_ok q]⟩, fun _ => le_rfl⟩
      · simp only [hm0, ↓reduceIte]
        exact ⟨hlift_same (.loop 0 0) (by simp [hp, Alg2ProcState.hasWritten]) (by omega), fun _ => le_rfl⟩
  | loop i sum =>
      rw [hp] at hpc; unfold alg2Step; rw [hp]; simp only [hpc, ↓reduceDIte]
      by_cases hip : i = p.1 / 2
      · subst hip; simp only [↓reduceIte]
        exact ⟨hlift_same _ (by simp [hp, Alg2ProcState.hasWritten]) ⟨rfl, le_rfl⟩, fun _ => le_rfl⟩
      · simp only [hip, ↓reduceIte]
        refine ⟨hlift_same _ ?_ ?_, fun _ => le_rfl⟩
        · by_cases hnext : i + 1 < ceilDiv n 2
          · simp only [hp, hnext, ↓reduceIte, Alg2ProcState.hasWritten]; exact decide_eq_decide.2 (by omega)
          · have hlt : p.1 / 2 < i := by
              have h2 := (alg2PartnerReg p).2; dsimp only [alg2PartnerReg] at h2; omega
            simp [hp, hnext, Alg2ProcState.hasWritten, hlt]
        · by_cases hnext : i + 1 < ceilDiv n 2 <;> simp [hnext]
  | writeInc i tmp sum =>
      rw [hp] at hpc; rcases hpc with ⟨hip, htmp_le⟩
      have hi : i < ceilDiv n 2 := by rw [hip]; exact (alg2PartnerReg p).2
      have hreg_eq : (⟨i, hi⟩ : Fin (ceilDiv n 2)) = alg2PartnerReg p := Fin.ext hip
      unfold alg2Step; rw [hp]; simp only [hi, ↓reduceDIte]
      set reg : Fin (ceilDiv n 2) := ⟨i, hi⟩
      let S_w := Finset.univ.filter (fun q : Fin n => alg2PartnerReg q = reg ∧ (cfg.proc q).hasWritten q)
      let S_all := Finset.univ.filter (fun q : Fin n => alg2PartnerReg q = reg)
      have hp_not_w : p ∉ S_w := by intro h; rw [Finset.mem_filter] at h; simp [hp, Alg2ProcState.hasWritten] at h
      have hsub_er : S_w ⊆ S_all.erase p := fun q hq => by
        rw [Finset.mem_erase, Finset.mem_filter]; rw [Finset.mem_filter] at hq
        exact ⟨fun heq => hp_not_w (heq ▸ Finset.mem_filter.2 hq), Finset.mem_univ q, hq.2.1⟩
      have hle2 : S_all.card ≤ 2 := alg2_partner_count_le_two reg
      have hw_le1 : alg2WrittenCount cfg reg ≤ 1 := by
        have hc1 := Finset.card_le_card hsub_er
        rw [Finset.card_erase_of_mem (by simp [S_all, hreg_eq])] at hc1; change S_w.card ≤ 1; omega
      have hmem_le1 : cfg.mem reg ≤ 1 := le_trans (hinv.mem_le_written reg) hw_le1
      let cfg' : Alg2Cfg n :=
        { mem := fun r => if r = reg then tmp + 1 else cfg.mem r
          proc := fun q => if q = p then .readAfterInc i sum else cfg.proc q }
      have hw_reg : alg2WrittenCount cfg' reg = alg2WrittenCount cfg reg + 1 := by
        have hset : Finset.univ.filter (fun q : Fin n =>
            alg2PartnerReg q = reg ∧ (cfg'.proc q).hasWritten q) = insert p S_w := by
          ext q; rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter]
          by_cases hqp : q = p <;> simp [cfg', hqp, hreg_eq, Alg2ProcState.hasWritten]
        change (Finset.univ.filter _).card = S_w.card + 1; rw [hset, Finset.card_insert_of_notMem hp_not_w]
      have hw_ne : ∀ j, j ≠ reg → alg2WrittenCount cfg' j = alg2WrittenCount cfg j := fun j hj => by
        unfold alg2WrittenCount; congr 1; ext q; rw [Finset.mem_filter, Finset.mem_filter]
        by_cases hqp : q = p
        · subst hqp; simp [cfg', show alg2PartnerReg q ≠ j by rw [← hreg_eq]; exact hj.symm]
        · simp [cfg', hqp]
      have hmono : ∀ j, cfg.mem j ≤ cfg'.mem j := fun j => by
        by_cases hj : j = reg <;> simp only [cfg', hj, ↓reduceIte] <;> omega
      refine ⟨⟨fun j => ?_, fun j => ?_, fun q => ?_⟩, hmono⟩
      · by_cases hj : j = reg
        · subst hj; simp only [cfg', ↓reduceIte, hw_reg]; rw [← hreg_eq] at htmp_le
          have := hinv.mem_le_written reg; omega
        · simp only [cfg', hj, ↓reduceIte, hw_ne j hj]; exact hinv.mem_le_written j
      · by_cases hj : j = reg
        · subst hj; simp only [cfg', ↓reduceIte, hw_reg]; omega
        · simp only [cfg', hj, ↓reduceIte, hw_ne j hj]; exact hinv.written_pos_iff j
      · by_cases hqp : q = p
        · subst hqp; simp only [↓reduceIte]; exact hip
        · simp only [hqp, ↓reduceIte]; have hq := hinv.pc_ok q
          cases hstq : cfg.proc q with
          | notStarted | done _ => trivial
          | loop _ _ | readAfterInc _ _ => simpa [hstq] using hq
          | writeInc _ _ _ => rw [hstq] at hq; exact ⟨hq.1, le_trans hq.2 (hmono _)⟩
  | readAfterInc i sum =>
      rw [hp] at hpc; have hi : i < ceilDiv n 2 := by rw [hpc]; exact (alg2PartnerReg p).2
      unfold alg2Step; rw [hp]; simp only [hi, ↓reduceDIte]
      refine ⟨hlift_same _ ?_ (by split_ifs with hnext <;> simp [hnext]), fun _ => le_rfl⟩
      by_cases hnext : i + 1 < ceilDiv n 2
      · simp only [hp, hnext, ↓reduceIte, Alg2ProcState.hasWritten]; exact decide_eq_true (by omega)
      · simp [hp, hnext, Alg2ProcState.hasWritten]
  | done _ => unfold alg2Step; rw [hp]; exact ⟨hinv, fun _ => le_rfl⟩

/-- Monotonicity of `alg2Exec` over any finite schedule starting from a valid configuration. -/
theorem alg2Exec_inv_and_mono {n : ℕ} {cfg : Alg2Cfg n} (hinv : Alg2Inv cfg)
    (sched : List (Fin n)) :
    Alg2Inv (alg2Exec cfg sched) ∧ ∀ i : Fin (ceilDiv n 2), cfg.mem i ≤ (alg2Exec cfg sched).mem i := by
  induction sched generalizing cfg with
  | nil => exact ⟨hinv, fun _ => le_rfl⟩
  | cons p ps ih =>
      obtain ⟨h1, hm1⟩ := alg2Step_inv_and_mono hinv p
      obtain ⟨h2, hm2⟩ := ih h1
      exact ⟨h2, fun i => le_trans (hm1 i) (hm2 i)⟩

/-- Progress measure for Algorithm 2 wait-freedom: remaining steps for process `p` to complete
`simple-getTS()` (always at most `ceilDiv n 2 + 3`). -/
def alg2RemSteps {n : ℕ} (p : Fin n) : Alg2ProcState → ℕ
  | .notStarted => ceilDiv n 2 + 3
  | .loop i _ => (ceilDiv n 2 - i) + (if i ≤ p.1 / 2 then 2 else 0)
  | .writeInc i _ _ => (ceilDiv n 2 - i) + 1
  | .readAfterInc i _ => ceilDiv n 2 - i
  | .done _ => 0

/-- **Algorithm 2 Wait-Freedom (`Lemma 5.1`):** Whenever process `p` has not yet returned,
executing one step of `p` strictly decreases `alg2RemSteps p` (from at most `ceilDiv n 2 + 3`),
so `simple-getTS()` always terminates in at most `ceilDiv n 2 + 3` own steps. -/
theorem alg2_wait_free_step {n : ℕ} {cfg : Alg2Cfg n} (hinv : Alg2Inv cfg) (p : Fin n)
    (hnd : ∀ ts, cfg.proc p ≠ .done ts) :
    alg2RemSteps p ((alg2Step cfg p).1.proc p) < alg2RemSteps p (cfg.proc p) := by
  have hpc := hinv.pc_ok p
  cases hp : cfg.proc p with
  | notStarted =>
      unfold alg2Step; rw [hp]
      by_cases hm0 : ceilDiv n 2 = 0
      · simp [hm0, alg2RemSteps]
      · simp only [hm0, ↓reduceIte, alg2RemSteps, Nat.sub_zero]; split_ifs <;> omega
  | loop i sum =>
      rw [hp] at hpc; unfold alg2Step; rw [hp]; simp only [hpc, ↓reduceDIte]
      by_cases hip : i = p.1 / 2
      · simp [hip, alg2RemSteps]
      · simp only [hip, ↓reduceIte]; split_ifs <;> simp only [alg2RemSteps] <;> (try split_ifs) <;> omega
  | writeInc i tmp sum =>
      rw [hp] at hpc; have hi : i < ceilDiv n 2 := by rw [hpc.1]; exact (alg2PartnerReg p).2
      unfold alg2Step; rw [hp]; simp [hi, alg2RemSteps]
  | readAfterInc i sum =>
      rw [hp] at hpc; have hi : i < ceilDiv n 2 := by rw [hpc]; exact (alg2PartnerReg p).2
      unfold alg2Step; rw [hp]; simp only [hi, ↓reduceDIte]
      split_ifs <;> simp only [alg2RemSteps] <;> (try split_ifs) <;> omega
  | done ts => exact False.elim (hnd ts hp)

/-- Extended configuration tracking, for every process `p`, the vector of register values it
observed during its reads (so `sum` equals the exact sum of observed values). -/
structure Alg2TrackedCfg (n : ℕ) where
  -- Underlying Algorithm 2 configuration.
  base : Alg2Cfg n
  -- Observed register values recorded by each process `p` when reading `R[i]` into `sum`.
  obs : Fin n → Fin (ceilDiv n 2) → ℕ

/-- Initial tracked configuration for Algorithm 2. -/
def alg2InitTracked (n : ℕ) : Alg2TrackedCfg n where
  base := alg2InitCfg n
  obs := fun _ _ => 0

/-- Step function for tracked Algorithm 2 recording each value added to `sum`. -/
def alg2StepTracked {n : ℕ} (tcfg : Alg2TrackedCfg n) (p : Fin n) : Alg2TrackedCfg n :=
  let nextBase := (alg2Step tcfg.base p).1
  let nextObs :=
    match tcfg.base.proc p with
    | .loop i _ =>
        if hi : i < ceilDiv n 2 then
          if i = p.1 / 2 then tcfg.obs
          else fun q r => if q = p ∧ r = ⟨i, hi⟩ then tcfg.base.mem ⟨i, hi⟩ else tcfg.obs q r
        else tcfg.obs
    | .readAfterInc i _ =>
        if hi : i < ceilDiv n 2 then
          fun q r => if q = p ∧ r = ⟨i, hi⟩ then tcfg.base.mem ⟨i, hi⟩ else tcfg.obs q r
        else tcfg.obs
    | _ => tcfg.obs
  { base := nextBase, obs := nextObs }

/-- Execute a finite tracked schedule of Algorithm 2. -/
def alg2ExecTracked {n : ℕ} (tcfg : Alg2TrackedCfg n) : List (Fin n) → Alg2TrackedCfg n
  | [] => tcfg
  | p :: ps => alg2ExecTracked (alg2StepTracked tcfg p) ps

/-- Tracked invariant: every completed process's returned timestamp equals `∑ i, obs p i`, and
every `obs p i` recorded so far is `≤ base.mem i`. -/
structure Alg2TrackedInv {n : ℕ} (tcfg : Alg2TrackedCfg n) : Prop where
  baseInv : Alg2Inv tcfg.base
  obs_le_mem : ∀ p i, tcfg.obs p i ≤ tcfg.base.mem i
  sum_eq : ∀ p : Fin n,
    match tcfg.base.proc p with
    | .notStarted => ∀ i, tcfg.obs p i = 0
    | .loop k sum =>
        sum = ∑ i ∈ Finset.univ.filter (fun r : Fin (ceilDiv n 2) => r.1 < k), tcfg.obs p i
    | .writeInc k _ sum =>
        sum = ∑ i ∈ Finset.univ.filter (fun r : Fin (ceilDiv n 2) => r.1 < k), tcfg.obs p i
    | .readAfterInc k sum =>
        sum = ∑ i ∈ Finset.univ.filter (fun r : Fin (ceilDiv n 2) => r.1 < k), tcfg.obs p i
    | .done ts => ts = ∑ i : Fin (ceilDiv n 2), tcfg.obs p i

-- Helper: adding register `⟨i, hi⟩` to `{r | r.1 < i}` gives `{r | r.1 < i + 1}`.
private theorem filter_lt_succ_eq_insert {m i : ℕ} (hi : i < m) :
    Finset.univ.filter (fun r : Fin m => r.1 < i + 1) =
      insert ⟨i, hi⟩ (Finset.univ.filter (fun r : Fin m => r.1 < i)) := by
  ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega

-- Helper: stepping `p` leaves `proc q` and `obs q` unchanged for `q ≠ p`.
private theorem alg2StepTracked_of_ne {n : ℕ} (tcfg : Alg2TrackedCfg n) {p q : Fin n} (hqp : q ≠ p) :
    (alg2StepTracked tcfg p).base.proc q = tcfg.base.proc q ∧
    (alg2StepTracked tcfg p).obs q = tcfg.obs q := by
  refine ⟨?_, ?_⟩
  · unfold alg2StepTracked alg2Step; cases tcfg.base.proc p <;> simp; all_goals split_ifs <;> simp [hqp]
  · funext r; unfold alg2StepTracked
    cases tcfg.base.proc p with
    | notStarted | writeInc _ _ _ | done _ => rfl
    | loop _ _ | readAfterInc _ _ => simp only; split_ifs <;> simp [hqp]

-- Helper: recording `obs q ⟨i, hi⟩ := v` updates the prefix sum by `+ v`.
private theorem alg2_sum_record_step {m i : ℕ} (hi : i < m) (f : Fin m → ℕ) (v sum : ℕ)
    (hsum : sum = ∑ r ∈ Finset.univ.filter (fun r : Fin m => r.1 < i), f r) :
    (i + 1 < m → sum + v = ∑ r ∈ Finset.univ.filter (fun r : Fin m => r.1 < i + 1),
        (if r = ⟨i, hi⟩ then v else f r)) ∧
    (¬ i + 1 < m → sum + v = ∑ r : Fin m, (if r = ⟨i, hi⟩ then v else f r)) := by
  have hnot_in : (⟨i, hi⟩ : Fin m) ∉ Finset.univ.filter (fun r : Fin m => r.1 < i) := by simp
  have hupd : ∑ r ∈ Finset.univ.filter (fun r : Fin m => r.1 < i), (if r = ⟨i, hi⟩ then v else f r) =
      ∑ r ∈ Finset.univ.filter (fun r : Fin m => r.1 < i), f r := by
    apply Finset.sum_congr rfl; intro r hr; simp [show r ≠ ⟨i, hi⟩ from fun h => hnot_in (h ▸ hr)]
  refine ⟨fun _ => ?_, fun hge => ?_⟩
  · rw [filter_lt_succ_eq_insert hi, Finset.sum_insert hnot_in]; simp [hupd, hsum, Nat.add_comm]
  · have huniv : Finset.univ = Finset.univ.filter (fun r : Fin m => r.1 < i + 1) := by
      ext r; simp only [Finset.mem_univ, Finset.mem_filter, true_and, true_iff]; omega
    rw [huniv, filter_lt_succ_eq_insert hi, Finset.sum_insert hnot_in]; simp [hupd, hsum, Nat.add_comm]

/-- Tracked Algorithm 2 preserves `Alg2TrackedInv`. -/
theorem alg2StepTracked_inv {n : ℕ} {tcfg : Alg2TrackedCfg n} (hinv : Alg2TrackedInv tcfg)
    (p : Fin n) : Alg2TrackedInv (alg2StepTracked tcfg p) := by
  obtain ⟨hbase', hmono⟩ := alg2Step_inv_and_mono hinv.baseInv p
  have hpc := hinv.baseInv.pc_ok p; have hsum_p := hinv.sum_eq p
  have hobs_upd : ∀ {i : ℕ} (hi : i < ceilDiv n 2) (q : Fin n) (r : Fin (ceilDiv n 2)),
      (if q = p ∧ r = ⟨i, hi⟩ then tcfg.base.mem ⟨i, hi⟩ else tcfg.obs q r) ≤ (alg2Step tcfg.base p).1.mem r := by
    intro i hi q r; by_cases hqr : q = p ∧ r = ⟨i, hi⟩
    · rw [hqr.2]; simp only [hqr.1, and_self, ↓reduceIte]; exact hmono _
    · simp only [hqr, ↓reduceIte]; exact le_trans (hinv.obs_le_mem q r) (hmono r)
  refine ⟨hbase', ?_, ?_⟩
  · intro q r; unfold alg2StepTracked; dsimp only
    cases hp : tcfg.base.proc p with
    | notStarted | writeInc _ _ _ | done _ => exact le_trans (hinv.obs_le_mem q r) (hmono r)
    | loop i _ =>
        by_cases hi : i < ceilDiv n 2
        · by_cases hip : i = p.1 / 2
          · simp only [hip, ↓reduceIte, dite_eq_ite, ite_self]; exact le_trans (hinv.obs_le_mem q r) (hmono r)
          · simp only [hi, hip, ↓reduceDIte, ↓reduceIte]; exact hobs_upd hi q r
        · simp only [hi, ↓reduceDIte]; exact le_trans (hinv.obs_le_mem q r) (hmono r)
    | readAfterInc i _ =>
        by_cases hi : i < ceilDiv n 2
        · simp only [hi, ↓reduceDIte]; exact hobs_upd hi q r
        · simp only [hi, ↓reduceDIte]; exact le_trans (hinv.obs_le_mem q r) (hmono r)
  · intro q
    by_cases hqp : q = p
    · subst hqp
      cases hp : tcfg.base.proc q with
      | notStarted =>
          unfold alg2StepTracked alg2Step; simp only [hp]
          by_cases hm0 : ceilDiv n 2 = 0
          · simp only [hm0, ↓reduceIte]
            have h0 : Finset.univ = (∅ : Finset (Fin (ceilDiv n 2))) := by ext r; have := r.2; omega
            simp [h0]
          · simp [hm0]
      | loop i sum =>
          simp only [hp] at hpc hsum_p; unfold alg2StepTracked alg2Step; simp only [hp, hpc, ↓reduceDIte]
          by_cases hip : i = q.1 / 2
          · simp only [hip, ↓reduceIte]; rw [← hip]; exact hsum_p
          · simp only [hip, ↓reduceIte]
            have hrec := alg2_sum_record_step hpc (tcfg.obs q) (tcfg.base.mem ⟨i, hpc⟩) sum hsum_p
            by_cases hnext : i + 1 < ceilDiv n 2 <;> simp only [hnext, ↓reduceIte, true_and]
            · exact hrec.1 hnext
            · exact hrec.2 hnext
      | writeInc i tmp sum =>
          simp only [hp] at hpc hsum_p; have hi : i < ceilDiv n 2 := by rw [hpc.1]; exact (alg2PartnerReg q).2
          unfold alg2StepTracked alg2Step; simp only [hp, hi, ↓reduceDIte, ↓reduceIte]; exact hsum_p
      | readAfterInc i sum =>
          simp only [hp] at hpc hsum_p; have hi : i < ceilDiv n 2 := by rw [hpc]; exact (alg2PartnerReg q).2
          unfold alg2StepTracked alg2Step; simp only [hp, hi, ↓reduceDIte]
          have hrec := alg2_sum_record_step hi (tcfg.obs q) (tcfg.base.mem ⟨i, hi⟩) sum hsum_p
          by_cases hnext : i + 1 < ceilDiv n 2 <;> simp only [hnext, ↓reduceIte, true_and]
          · exact hrec.1 hnext
          · exact hrec.2 hnext
      | done ts => simp only [hp] at hsum_p; unfold alg2StepTracked alg2Step; simp only [hp]; exact hsum_p
    · obtain ⟨hproc_eq, hobs_eq⟩ := alg2StepTracked_of_ne tcfg hqp
      rw [hproc_eq]; have hsq := hinv.sum_eq q
      cases hqst : tcfg.base.proc q with
      | notStarted => rw [hqst] at hsq; intro i; rw [hobs_eq]; exact hsq i
      | loop _ _ | writeInc _ _ _ | readAfterInc _ _ | done _ => rw [hqst] at hsq; simp [hobs_eq, hsq]

/-- **Lemma 5.1 (Non-Atomic Algorithm 2 Happens-Before Correctness):**
In ANY asynchronous execution `sched₁ ++ sched₂` of non-atomic Algorithm 2, if `p` has already
completed `simple-getTS()` returning `ts_p` at the end of `sched₁` while `q` has NOT YET STARTED
(`proc q = .notStarted`), and `q` subsequently completes returning `ts_q` at the end of
`sched₁ ++ sched₂`, then `ts_p < ts_q` (so `simpleCompare ts_p ts_q = true` and
`simpleCompare ts_q ts_p = false`). -/
theorem lemma_5_1_alg2_happens_before {n : ℕ} (sched₁ sched₂ : List (Fin n))
    (p q : Fin n) (ts_p ts_q : ℕ)
    (hp_done : (alg2ExecTracked (alg2InitTracked n) sched₁).base.proc p = .done ts_p)
    (hq_notStarted : (alg2ExecTracked (alg2InitTracked n) sched₁).base.proc q = .notStarted)
    (hq_done : (alg2ExecTracked (alg2InitTracked n) (sched₁ ++ sched₂)).base.proc q = .done ts_q) :
    ts_p < ts_q ∧ simpleCompare ts_p ts_q = true ∧ simpleCompare ts_q ts_p = false := by
  have hinv_exec : ∀ (tcfg : Alg2TrackedCfg n) (s : List (Fin n)),
      Alg2TrackedInv tcfg → Alg2TrackedInv (alg2ExecTracked tcfg s) := fun tcfg s h => by
    induction s generalizing tcfg with | nil => exact h | cons x xs ih => exact ih _ (alg2StepTracked_inv h x)
  have hexec_app : ∀ (tcfg : Alg2TrackedCfg n) (s₁ s₂ : List (Fin n)),
      alg2ExecTracked tcfg (s₁ ++ s₂) = alg2ExecTracked (alg2ExecTracked tcfg s₁) s₂ := fun tcfg s₁ s₂ => by
    induction s₁ generalizing tcfg with | nil => rfl | cons x xs ih => exact ih _
  set mid := alg2ExecTracked (alg2InitTracked n) sched₁
  have hmid_inv : Alg2TrackedInv mid :=
    hinv_exec _ sched₁ ⟨alg2InitCfg_inv n, fun _ _ => Nat.zero_le _, fun _ _ => rfl⟩
  set fin := alg2ExecTracked mid sched₂
  rw [show alg2ExecTracked (alg2InitTracked n) (sched₁ ++ sched₂) = fin from hexec_app _ sched₁ sched₂] at hq_done
  have hfin_inv : Alg2TrackedInv fin := hinv_exec mid sched₂ hmid_inv
  let QInv (tcfg : Alg2TrackedCfg n) : Prop :=
    Alg2TrackedInv tcfg ∧ (∀ i, mid.base.mem i ≤ tcfg.base.mem i) ∧
    (match tcfg.base.proc q with
     | .notStarted => True
     | .loop k _ => ∀ i : Fin (ceilDiv n 2), i.1 < k →
         mid.base.mem i ≤ tcfg.obs q i ∧ (i = alg2PartnerReg q → mid.base.mem i < tcfg.obs q i)
     | .writeInc k tmp _ =>
         (∀ i : Fin (ceilDiv n 2), i.1 < k → mid.base.mem i ≤ tcfg.obs q i) ∧
         mid.base.mem (alg2PartnerReg q) ≤ tmp
     | .readAfterInc k _ =>
         (∀ i : Fin (ceilDiv n 2), i.1 < k → mid.base.mem i ≤ tcfg.obs q i) ∧
         mid.base.mem (alg2PartnerReg q) < tcfg.base.mem (alg2PartnerReg q)
     | .done _ => ∀ i : Fin (ceilDiv n 2),
         mid.base.mem i ≤ tcfg.obs q i ∧ (i = alg2PartnerReg q → mid.base.mem i < tcfg.obs q i))
  have hstepQ : ∀ (tcfg : Alg2TrackedCfg n) (x : Fin n), QInv tcfg → QInv (alg2StepTracked tcfg x) := by
    intro tcfg x ⟨hI, hM, hQ⟩
    have hI' := alg2StepTracked_inv hI x; have hmono := (alg2Step_inv_and_mono hI.baseInv x).2
    refine ⟨hI', fun i => le_trans (hM i) (hmono i), ?_⟩
    by_cases hxq : x = q
    · subst hxq; have hpc := hI.baseInv.pc_ok x
      have hupd : ∀ {k : ℕ} (hk : k < ceilDiv n 2)
          (hprev : ∀ i : Fin (ceilDiv n 2), i.1 < k →
            mid.base.mem i ≤ tcfg.obs x i ∧ (i = alg2PartnerReg x → mid.base.mem i < tcfg.obs x i))
          (hnow : mid.base.mem ⟨k, hk⟩ ≤ tcfg.base.mem ⟨k, hk⟩ ∧
            (⟨k, hk⟩ = alg2PartnerReg x → mid.base.mem ⟨k, hk⟩ < tcfg.base.mem ⟨k, hk⟩)),
          ∀ i : Fin (ceilDiv n 2), i.1 < k + 1 →
            mid.base.mem i ≤ (if i = ⟨k, hk⟩ then tcfg.base.mem ⟨k, hk⟩ else tcfg.obs x i) ∧
            (i = alg2PartnerReg x →
              mid.base.mem i < (if i = ⟨k, hk⟩ then tcfg.base.mem ⟨k, hk⟩ else tcfg.obs x i)) := by
        intro k hk hprev hnow i hi
        by_cases hik : i = ⟨k, hk⟩
        · subst hik; simp only [↓reduceIte]; exact hnow
        · simp only [hik, ↓reduceIte]
          exact hprev i (by have : i.1 ≠ k := fun h => hik (Fin.ext h); omega)
      cases hx : tcfg.base.proc x with
      | notStarted =>
          unfold alg2StepTracked alg2Step; simp only [hx]
          by_cases hm0 : ceilDiv n 2 = 0 <;> simp only [hm0, ↓reduceIte]
          · intro i; have := i.2; omega
          · intro i hi; omega
      | loop k sum =>
          simp only [hx] at hpc hQ; unfold alg2StepTracked alg2Step; simp only [hx, hpc, ↓reduceDIte]
          by_cases hkx : k = x.1 / 2
          · simp only [hkx, ↓reduceIte]; exact ⟨fun i hi => (hQ i (by omega)).1, hM (alg2PartnerReg x)⟩
          · simp only [hkx, ↓reduceIte]
            have hall := hupd hpc hQ ⟨hM _, fun h => False.elim (hkx (congrArg Fin.val h))⟩
            by_cases hnext : k + 1 < ceilDiv n 2 <;> simp only [hnext, ↓reduceIte, true_and]
            · exact hall
            · exact fun i => hall i (by have := i.2; omega)
      | writeInc k tmp sum =>
          rw [hx] at hpc hQ; have hk : k < ceilDiv n 2 := by rw [hpc.1]; exact (alg2PartnerReg x).2
          unfold alg2StepTracked alg2Step; simp only [hx, hk, ↓reduceDIte, ↓reduceIte]
          refine ⟨hQ.1, ?_⟩; rw [show (⟨k, hk⟩ : Fin (ceilDiv n 2)) = alg2PartnerReg x from Fin.ext hpc.1]
          simp only [↓reduceIte]; omega
      | readAfterInc k sum =>
          rw [hx] at hpc hQ; have hk : k < ceilDiv n 2 := by rw [hpc]; exact (alg2PartnerReg x).2
          have hreg : (⟨k, hk⟩ : Fin (ceilDiv n 2)) = alg2PartnerReg x := Fin.ext hpc
          unfold alg2StepTracked alg2Step; simp only [hx, hk, ↓reduceDIte]
          have hall := hupd hk (fun i hi => ⟨hQ.1 i hi, fun heq => by
              have hval := congrArg Fin.val heq; dsimp only [alg2PartnerReg] at hval; omega⟩)
            (by rw [hreg]; exact ⟨le_of_lt hQ.2, fun _ => hQ.2⟩)
          by_cases hnext : k + 1 < ceilDiv n 2 <;> simp only [hnext, ↓reduceIte, true_and]
          · exact hall
          · exact fun i => hall i (by have := i.2; omega)
      | done _ => rw [hx] at hQ; unfold alg2StepTracked alg2Step; simp only [hx]; exact hQ
    · obtain ⟨hproc_eq, hobs_eq⟩ := alg2StepTracked_of_ne tcfg (Ne.symm hxq)
      rw [hproc_eq]; cases hqst : tcfg.base.proc q with
      | notStarted => trivial
      | loop _ _ | writeInc _ _ _ | done _ => rw [hqst] at hQ; simpa [hobs_eq] using hQ
      | readAfterInc _ _ =>
          rw [hqst] at hQ; exact ⟨by simpa [hobs_eq] using hQ.1, lt_of_lt_of_le hQ.2 (hmono _)⟩
  have hQloop : ∀ (t0 : Alg2TrackedCfg n) (s : List (Fin n)), QInv t0 → QInv (alg2ExecTracked t0 s) := fun t0 s h => by
    induction s generalizing t0 with | nil => exact h | cons x xs ih => exact ih _ (hstepQ t0 x h)
  have hQfin : QInv fin := hQloop mid sched₂ ⟨hmid_inv, fun _ => le_rfl, by simp [hq_notStarted]⟩
  have hfin_q := hQfin.2.2; rw [hq_done] at hfin_q
  have hts_p := hmid_inv.sum_eq p; rw [hp_done] at hts_p
  have hts_q := hfin_inv.sum_eq q; rw [hq_done] at hts_q
  have hlt : ts_p < ts_q := by
    rw [hts_p, hts_q]
    exact Finset.sum_lt_sum (fun i _ => le_trans (hmid_inv.obs_le_mem p i) (hfin_q i).1)
      ⟨alg2PartnerReg q, Finset.mem_univ _,
        lt_of_le_of_lt (hmid_inv.obs_le_mem p (alg2PartnerReg q)) ((hfin_q (alg2PartnerReg q)).2 rfl)⟩
  exact ⟨hlt, by simp [simpleCompare, hlt], by simp [simpleCompare]; omega⟩

/-- **3-Writer Non-Atomic Counterexample (`[HelmiHPW11-E5]`):**
When `3` processes `{0, 1, 2}` share register `R[0]` and process `3` uses `R[1]` under the same
non-atomic read-then-write increment `tmp := R[i]; R[i] := tmp + 1`, a concrete 18-step schedule
causes `R[0]` to strictly drop from `2` to `1` AND causes process `3` (starting strictly after
process `2` finishes with timestamp `2`) to also return timestamp `2`, violating happens-before! -/
def alg2ThreeWriterStep (regOf : Fin 4 → Fin 2)
    (cfg : (Fin 2 → ℕ) × (Fin 4 → Alg2ProcState)) (p : Fin 4) :
    (Fin 2 → ℕ) × (Fin 4 → Alg2ProcState) :=
  let (mem, proc) := cfg
  match proc p with
  | .notStarted => (mem, fun q => if q = p then .loop 0 0 else proc q)
  | .loop i sum =>
      if hi : i < 2 then
        let r : Fin 2 := ⟨i, hi⟩
        let nxt := if r = regOf p then .writeInc i (mem r) sum
          else if i + 1 < 2 then .loop (i + 1) (sum + mem r) else .done (sum + mem r)
        (mem, fun q => if q = p then nxt else proc q)
      else (mem, fun q => if q = p then .done sum else proc q)
  | .writeInc i tmp sum =>
      if hi : i < 2 then
        (fun j => if j = ⟨i, hi⟩ then tmp + 1 else mem j,
         fun q => if q = p then .readAfterInc i sum else proc q)
      else cfg
  | .readAfterInc i sum =>
      if hi : i < 2 then
        let nxt := if i + 1 < 2 then .loop (i + 1) (sum + mem ⟨i, hi⟩) else .done (sum + mem ⟨i, hi⟩)
        (mem, fun q => if q = p then nxt else proc q)
      else cfg
  | .done _ => cfg

/-- Execute a finite schedule under `alg2ThreeWriterStep`. -/
def alg2ThreeWriterExec (regOf : Fin 4 → Fin 2)
    (cfg : (Fin 2 → ℕ) × (Fin 4 → Alg2ProcState)) :
    List (Fin 4) → (Fin 2 → ℕ) × (Fin 4 → Alg2ProcState)
  | [] => cfg
  | p :: ps => alg2ThreeWriterExec regOf (alg2ThreeWriterStep regOf cfg p) ps

/-- Kernel-checked 3-writer counterexample: `R[0]` drops `2 → 1` and `p₂ → p₃` yields
`ts(p₂) = 2 = ts(p₃)` (`simpleCompare 2 2 = false`). -/
theorem alg2_three_writer_counterexample :
    let regOf : Fin 4 → Fin 2 := fun p => if p.1 < 3 then 0 else 1
    let init : (Fin 2 → ℕ) × (Fin 4 → Alg2ProcState) := (fun _ => 0, fun _ => .notStarted)
    -- `p₀` reads `R[0]=0` and pauses; `p₁, p₂` complete (`1`, `2`); `p₀` writes stale `1`; `p₃` completes (`2`).
    let schedPre : List (Fin 4) := [0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2]
    let schedPost : List (Fin 4) := [0, 3, 3, 3, 3, 3]
    let mid := alg2ThreeWriterExec regOf init schedPre
    let afterDrop := alg2ThreeWriterStep regOf mid 0
    let fin := alg2ThreeWriterExec regOf init (schedPre ++ schedPost)
    mid.1 0 = 2 ∧ mid.2 2 = .done 2 ∧ mid.2 3 = .notStarted ∧ afterDrop.1 0 = 1 ∧
      afterDrop.1 0 < mid.1 0 ∧ fin.2 2 = .done 2 ∧ fin.2 3 = .done 2 ∧
      simpleCompare 2 2 = false := by
  decide

/-! ## Section 2: Algorithms 3 & 4 (`Section 6`: Optimal Wait-Free `⌈2√M⌉`-Register Timestamps) -/

/-- **Algorithm 3 (`compare`):** Lexicographic comparison of timestamp pairs `(rnd, turn) : ℕ × ℕ`,
coinciding with `ChenWei16RegisterModelCore.LinPt.lt`. -/
def alg3Compare (t₁ t₂ : ℕ × ℕ) : Bool :=
  decide (t₁.1 < t₂.1 ∨ (t₁.1 = t₂.1 ∧ t₁.2 < t₂.2))

/-- Exact equivalence between `alg3Compare` and `ChenWei16RegisterModelCore.LinPt.lt`. -/
theorem alg3Compare_eq_true_iff_linPt_lt (t₁ t₂ : ℕ × ℕ) :
    alg3Compare t₁ t₂ = true ↔ LinPt.lt t₁ t₂ := by
  simp [alg3Compare, LinPt.lt]

/-- Value stored in a non-`⊥` shared register `R[k]` of Algorithm 4: a sequence `seq` of
invocation IDs (with `lastId` as its last entry) and a positive round number `rnd`. -/
structure Alg4RegVal (M : ℕ) where
  -- Sequence of invocation IDs (`seq[j - 1]?` gives 1-based `seq[j]`).
  seq : List (Fin M)
  -- Last element `last(seq)` (always the ID of the writing invocation).
  lastId : Fin M
  -- Positive round number (`myrnd` at Line 8/11, `myrnd + 1` at Line 15).
  rnd : ℕ
  deriving DecidableEq, Repr

/-- Program counter of one `getTS(id)` invocation in Algorithm 4 (Lines 1–16). -/
inductive Alg4PC where
  -- Lines 1–4: reading `R[j]` (`j ≥ 1`) in the while-loop.
  | whileRead (j : ℕ)
  -- Line 6: checking `R[myrnd + 1] == ⊥` at iteration `j` (`1 ≤ j < myrnd`).
  | forCheckNext (j : ℕ)
  -- Line 7: checking `r[myrnd].seq[j] == last(R[j].seq)`.
  | forCheckSeq (j : ℕ)
  -- Lines 8–9: writing `R[j] := ⟨[id], myrnd⟩` and returning `(myrnd, j)`.
  | forWrite8 (j : ℕ)
  -- Line 10: checking `R[j].rnd < myrnd`.
  | forCheckRnd (j : ℕ)
  -- Line 11: writing `R[j] := ⟨[id], myrnd⟩`.
  | forWrite11 (j : ℕ)
  -- Line 13: executing linearizable `scan(R[1..m])`.
  | scan
  -- Lines 14–16: if `r[myrnd + 1] == ⊥`, write `R[myrnd + 1]` at Line 15, then return `(myrnd + 1, 0)`.
  | afterScan
  -- Completed `getTS(id)` returning timestamp `ts`.
  | done (ts : ℕ × ℕ)
  deriving DecidableEq, Repr

/-- Local state of one invocation `id : Fin M` in Algorithm 4. -/
structure Alg4ProcState (M : ℕ) where
  -- Current program counter.
  pc : Alg4PC
  -- Local variable `myrnd` (fixed upon exiting the while-loop at Line 4).
  myrnd : ℕ
  -- Local register view `r[1..m]` populated by the while-loop (Line 2) and `scan` (Line 13).
  localR : ℕ → Option (Alg4RegVal M)

/-- Global configuration of Algorithm 4 with 1-based register array `mem : ℕ → Option (Alg4RegVal M)`
(slot `0` unused and always `none`). -/
structure Alg4Cfg (M : ℕ) where
  -- Shared registers `R[1], R[2], ...` initialized to `⊥` (`none`).
  mem : ℕ → Option (Alg4RegVal M)
  -- Local state of each invocation `id : Fin M`.
  proc : Fin M → Alg4ProcState M

/-- Initial configuration of Algorithm 4 (`R[k] = ⊥`, every invocation at `whileRead 1`). -/
def alg4InitCfg (M : ℕ) : Alg4Cfg M where
  mem := fun _ => none
  proc := fun _ => { pc := .whileRead 1, myrnd := 0, localR := fun _ => none }

/-- Write-line classification for Algorithm 4 write steps. -/
inductive Alg4WriteLine where
  | line8
  | line11
  | line15
  deriving DecidableEq, Repr

/-- Recorded step event emitted by one atomic step of Algorithm 4. -/
inductive Alg4StepKind (M : ℕ) where
  | whileRead (j : ℕ) (val : Option (Alg4RegVal M))
  | forCheckNext (j : ℕ) (val : Option (Alg4RegVal M))
  | forCheckSeq (j : ℕ) (val : Option (Alg4RegVal M)) (matched : Bool)
  | write (line : Alg4WriteLine) (j : ℕ) (val : Alg4RegVal M)
  | forCheckRnd (j : ℕ) (val : Option (Alg4RegVal M))
  | scan (snap : ℕ → Option (Alg4RegVal M))
  | retNoWrite (ts : ℕ × ℕ)
  | noop

/-- Full recorded trace event for one step of Algorithm 4. -/
structure Alg4Event (M : ℕ) where
  -- Invocation executing the step.
  proc : Fin M
  -- Invocation's `myrnd` value when taking this step.
  myrnd : ℕ
  -- Step kind and observed/written values.
  kind : Alg4StepKind M
  -- Shared memory snapshot immediately BEFORE this step.
  memBefore : ℕ → Option (Alg4RegVal M)
  -- Shared memory snapshot immediately AFTER this step.
  memAfter : ℕ → Option (Alg4RegVal M)

/-- Helper computing the `seq` list written at Line 15:
`[last(r[1].seq), ..., last(r[myrnd].seq), id]` (fallback `id` if any entry is `none`,
which is proved unreachable by Claim 6.1(d)). -/
def alg4BuildSeq {M : ℕ} (localR : ℕ → Option (Alg4RegVal M)) (myrnd : ℕ) (id : Fin M) :
    List (Fin M) :=
  (List.range' 1 myrnd).map (fun j => match localR j with | some v => v.lastId | none => id) ++ [id]

/-- Advance PC from end of iteration `j` of `for j = 1 .. myrnd - 1`. -/
def alg4NextFor (myrnd j : ℕ) : Alg4PC :=
  if j + 1 < myrnd then .forCheckNext (j + 1) else .scan

/-- Single atomic step of invocation `p : Fin M` in Algorithm 4 (Lines 1–16 verbatim). -/
def alg4Step {M : ℕ} (cfg : Alg4Cfg M) (p : Fin M) : Alg4Cfg M × Alg4Event M :=
  let st := cfg.proc p
  match st.pc with
  | .whileRead j =>
      match cfg.mem j with
      | some rv =>
          let st' : Alg4ProcState M :=
            { pc := .whileRead (j + 1), myrnd := st.myrnd, localR := fun k => if k = j then some rv else st.localR k }
          ({ cfg with proc := fun q => if q = p then st' else cfg.proc q },
           ⟨p, st.myrnd, .whileRead j (some rv), cfg.mem, cfg.mem⟩)
      | none =>
          let r0 := j - 1
          let st' : Alg4ProcState M := { st with pc := if 2 ≤ r0 then .forCheckNext 1 else .scan, myrnd := r0 }
          ({ cfg with proc := fun q => if q = p then st' else cfg.proc q },
           ⟨p, r0, .whileRead j none, cfg.mem, cfg.mem⟩)
  | .forCheckNext j =>
      let v := cfg.mem (st.myrnd + 1)
      let st' := { st with pc := match v with | none => .forCheckSeq j | some _ => .done (st.myrnd + 1, 0) }
      ({ cfg with proc := fun q => if q = p then st' else cfg.proc q },
       ⟨p, st.myrnd, .forCheckNext j v, cfg.mem, cfg.mem⟩)
  | .forCheckSeq j =>
      let v := cfg.mem j
      let expected : Option (Fin M) := match st.localR st.myrnd with | some rv => rv.seq[j - 1]? | none => none
      let matched := decide (expected = v.map Alg4RegVal.lastId ∧ expected.isSome)
      let st' := { st with pc := if matched then .forWrite8 j else .forCheckRnd j }
      ({ cfg with proc := fun q => if q = p then st' else cfg.proc q },
       ⟨p, st.myrnd, .forCheckSeq j v matched, cfg.mem, cfg.mem⟩)
  | .forWrite8 j =>
      let rv : Alg4RegVal M := ⟨[p], p, st.myrnd⟩
      let mem' : ℕ → Option (Alg4RegVal M) := fun k => if k = j then some rv else cfg.mem k
      ({ mem := mem', proc := fun q => if q = p then { st with pc := .done (st.myrnd, j) } else cfg.proc q },
       ⟨p, st.myrnd, .write .line8 j rv, cfg.mem, mem'⟩)
  | .forCheckRnd j =>
      let v := cfg.mem j
      let needWrite := match v with | some rv => decide (rv.rnd < st.myrnd) | none => false
      let st' := { st with pc := if needWrite then .forWrite11 j else alg4NextFor st.myrnd j }
      ({ cfg with proc := fun q => if q = p then st' else cfg.proc q },
       ⟨p, st.myrnd, .forCheckRnd j v, cfg.mem, cfg.mem⟩)
  | .forWrite11 j =>
      let rv : Alg4RegVal M := ⟨[p], p, st.myrnd⟩
      let mem' : ℕ → Option (Alg4RegVal M) := fun k => if k = j then some rv else cfg.mem k
      ({ mem := mem', proc := fun q => if q = p then { st with pc := alg4NextFor st.myrnd j } else cfg.proc q },
       ⟨p, st.myrnd, .write .line11 j rv, cfg.mem, mem'⟩)
  | .scan =>
      ({ cfg with proc := fun q => if q = p then { st with pc := .afterScan, localR := cfg.mem } else cfg.proc q },
       ⟨p, st.myrnd, .scan cfg.mem, cfg.mem, cfg.mem⟩)
  | .afterScan =>
      match st.localR (st.myrnd + 1) with
      | none =>
          let rv : Alg4RegVal M := ⟨alg4BuildSeq st.localR st.myrnd p, p, st.myrnd + 1⟩
          let mem' : ℕ → Option (Alg4RegVal M) := fun k => if k = st.myrnd + 1 then some rv else cfg.mem k
          ({ mem := mem', proc := fun q => if q = p then { st with pc := .done (st.myrnd + 1, 0) } else cfg.proc q },
           ⟨p, st.myrnd, .write .line15 (st.myrnd + 1) rv, cfg.mem, mem'⟩)
      | some _ =>
          ({ cfg with proc := fun q => if q = p then { st with pc := .done (st.myrnd + 1, 0) } else cfg.proc q },
           ⟨p, st.myrnd, .retNoWrite (st.myrnd + 1, 0), cfg.mem, cfg.mem⟩)
  | .done _ => (cfg, ⟨p, st.myrnd, .noop, cfg.mem, cfg.mem⟩)

/-- Execute a finite asynchronous schedule `sched : List (Fin M)` of Algorithm 4 from `cfg`,
returning the final configuration and step-by-step event trace. -/
def alg4Run {M : ℕ} (cfg : Alg4Cfg M) : List (Fin M) → Alg4Cfg M × List (Alg4Event M)
  | [] => (cfg, [])
  | p :: ps =>
      let (cfg₁, ev) := alg4Step cfg p
      let (cfg₂, evs) := alg4Run cfg₁ ps
      (cfg₂, ev :: evs)

/-- Configuration immediately after executing the first `t` steps of `sched`. -/
def alg4CfgAt {M : ℕ} (sched : List (Fin M)) (t : ℕ) : Alg4Cfg M :=
  (alg4Run (alg4InitCfg M) (sched.take t)).1

/-- Recorded trace of `sched` starting from `alg4InitCfg M`. -/
def alg4Trace {M : ℕ} (sched : List (Fin M)) : List (Alg4Event M) :=
  (alg4Run (alg4InitCfg M) sched).2

/-- Trace length equals schedule length. -/
@[simp]
theorem alg4Run_length {M : ℕ} (cfg : Alg4Cfg M) (sched : List (Fin M)) :
    (alg4Run cfg sched).2.length = sched.length := by
  induction sched generalizing cfg with
  | nil => rfl
  | cons p ps ih => simp [alg4Run, ih]

/-- Length of `alg4Trace sched` equals `sched.length`. -/
@[simp]
theorem alg4Trace_length {M : ℕ} (sched : List (Fin M)) :
    (alg4Trace sched).length = sched.length :=
  alg4Run_length (alg4InitCfg M) sched

/-- `alg4Run` distributes over schedule append. -/
theorem alg4Run_append {M : ℕ} (cfg : Alg4Cfg M) (s₁ s₂ : List (Fin M)) :
    alg4Run cfg (s₁ ++ s₂) =
      ((alg4Run (alg4Run cfg s₁).1 s₂).1, (alg4Run cfg s₁).2 ++ (alg4Run (alg4Run cfg s₁).1 s₂).2) := by
  induction s₁ generalizing cfg with
  | nil => rfl
  | cons p ps ih =>
      simp only [List.cons_append, alg4Run, ih]

/-- Step-index characterization: event `t` equals `(alg4Step (alg4CfgAt sched t) (sched[t])).2`. -/
theorem alg4Trace_getElem {M : ℕ} (sched : List (Fin M)) (t : ℕ) (ht : t < sched.length) :
    (alg4Trace sched)[t]'(by simpa [alg4Trace, alg4Run_length] using ht) =
      (alg4Step (alg4CfgAt sched t) (sched[t]'ht)).2 := by
  have hsplit : sched = sched.take t ++ [sched[t]'ht] ++ sched.drop (t + 1) := by
    conv_lhs => rw [← List.take_append_drop t sched, List.drop_eq_getElem_cons ht]
    simp
  have htr : alg4Trace sched = (alg4Run (alg4InitCfg M) (sched.take t)).2 ++
      [(alg4Step (alg4CfgAt sched t) (sched[t]'ht)).2] ++
      (alg4Run (alg4Step (alg4CfgAt sched t) (sched[t]'ht)).1 (sched.drop (t + 1))).2 := by
    unfold alg4Trace alg4CfgAt; conv_lhs => rw [hsplit]
    rw [alg4Run_append, alg4Run_append]; simp [alg4Run]
  have hlen : (alg4Run (alg4InitCfg M) (sched.take t)).2.length = t := by
    rw [alg4Run_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt ht)]
  have hget := congrArg (fun l => l[t]?) htr
  rw [List.getElem?_eq_getElem (by simpa [alg4Trace, alg4Run_length] using ht),
      List.getElem?_append_left (by simp [hlen]), List.getElem?_append_right (by omega),
      hlen, Nat.sub_self] at hget
  simpa using hget

/-- `alg4CfgAt sched (t + 1) = (alg4Step (alg4CfgAt sched t) (sched[t])).1`. -/
theorem alg4CfgAt_succ {M : ℕ} (sched : List (Fin M)) (t : ℕ) (ht : t < sched.length) :
    alg4CfgAt sched (t + 1) = (alg4Step (alg4CfgAt sched t) (sched[t]'ht)).1 := by
  unfold alg4CfgAt
  rw [List.take_succ_eq_append_getElem ht, alg4Run_append]
  simp [alg4Run]

/-- `alg4CfgAt sched (t + 1) = alg4CfgAt sched t` once `sched.length ≤ t`. -/
theorem alg4CfgAt_succ_of_ge {M : ℕ} (sched : List (Fin M)) {t : ℕ} (ht : sched.length ≤ t) :
    alg4CfgAt sched (t + 1) = alg4CfgAt sched t := by
  have htake : sched.take (t + 1) = sched.take t := by
    rw [List.take_of_length_le (by omega), List.take_of_length_le ht]
  simp [alg4CfgAt, htake]

/-- Whether an `Alg4Event` is a write step, returning `(line, reg, val)`. -/
def Alg4Event.writeInfo {M : ℕ} (ev : Alg4Event M) :
    Option (Alg4WriteLine × ℕ × Alg4RegVal M) :=
  match ev.kind with
  | .write line j rv => some (line, j, rv)
  | _ => none

/-- Whether an `Alg4Event` is a `scan` step (Line 13). -/
def Alg4Event.isScan {M : ℕ} (ev : Alg4Event M) : Bool :=
  match ev.kind with
  | .scan _ => true
  | _ => false

/-- Step-index continuity: `(alg4Trace sched)[t].memBefore = (alg4CfgAt sched t).mem` and
`memAfter = (alg4CfgAt sched (t + 1)).mem`. -/
theorem alg4Trace_memBefore_after {M : ℕ} (sched : List (Fin M)) (t : ℕ) (ht : t < sched.length) :
    ((alg4Trace sched)[t]'(by simpa [alg4Trace, alg4Run_length] using ht)).memBefore =
      (alg4CfgAt sched t).mem ∧
    ((alg4Trace sched)[t]'(by simpa [alg4Trace, alg4Run_length] using ht)).memAfter =
      (alg4CfgAt sched (t + 1)).mem := by
  rw [alg4Trace_getElem sched t ht, alg4CfgAt_succ sched t ht]
  unfold alg4Step
  cases (alg4CfgAt sched t).proc (sched[t]'ht) with
  | mk pc myrnd localR =>
      cases pc <;> simp only [and_self]
      · cases (alg4CfgAt sched t).mem _ <;> exact ⟨rfl, rfl⟩
      · cases localR (myrnd + 1) <;> exact ⟨rfl, rfl⟩

/-- **Claim 6.1(a), (c), (d) Inductive Configuration Invariant:**
Packages all structural invariants of `Alg4Cfg M` proved by single-step induction:
- `mem_zero_none`: `R[0] = ⊥`,
- `prefix_nonnone`: `R[k] ≠ ⊥ → ∀ 1 ≤ k' ≤ k, R[k'] ≠ ⊥` (`Claim 6.1(d)`),
- `done_mem_nonnone`: returned `(rnd, turn)` has `1 ≤ rnd ∧ R[rnd] ≠ ⊥` (`Claim 6.1(c)`),
- `pc_bounds`: exact loop bounds and `R[1..myrnd] ≠ ⊥` after Line 4. -/
structure Alg4Inv {M : ℕ} (cfg : Alg4Cfg M) : Prop where
  mem_zero : cfg.mem 0 = none
  prefix_nonnone : ∀ k, (cfg.mem k).isSome → ∀ k', 1 ≤ k' → k' ≤ k → (cfg.mem k').isSome
  val_rnd_ge : ∀ k rv, cfg.mem k = some rv → 1 ≤ k ∧ k ≤ rv.rnd
  pc_ok : ∀ p : Fin M,
    let st := cfg.proc p
    match st.pc with
    | .whileRead j => 1 ≤ j ∧ ∀ k, 1 ≤ k → k < j → (cfg.mem k).isSome ∧ (st.localR k).isSome
    | .forCheckNext j | .forCheckSeq j | .forWrite8 j | .forCheckRnd j | .forWrite11 j =>
        1 ≤ j ∧ j < st.myrnd ∧ 2 ≤ st.myrnd ∧
        (∀ k, 1 ≤ k → k ≤ st.myrnd → (cfg.mem k).isSome) ∧
        (st.localR st.myrnd).isSome
    | .scan =>
        (∀ k, 1 ≤ k → k ≤ st.myrnd → (cfg.mem k).isSome)
    | .afterScan =>
        (∀ k, 1 ≤ k → k ≤ st.myrnd → (cfg.mem k).isSome) ∧
        (∀ k, (st.localR k).isSome → (cfg.mem k).isSome)
    | .done ts =>
        1 ≤ ts.1 ∧ (cfg.mem ts.1).isSome ∧
        ((ts.1 = st.myrnd ∧ 1 ≤ ts.2 ∧ ts.2 < st.myrnd) ∨ (ts.1 = st.myrnd + 1 ∧ ts.2 = 0))

/-- Initial configuration satisfies `Alg4Inv`. -/
theorem alg4InitCfg_inv (M : ℕ) : Alg4Inv (alg4InitCfg M) where
  mem_zero := rfl
  prefix_nonnone := fun _ h => by simp [alg4InitCfg] at h
  val_rnd_ge := fun _ _ h => by simp [alg4InitCfg] at h
  pc_ok := fun _ => ⟨le_rfl, fun _ h1 h2 => by omega⟩

/-- **Claim 6.1(a), (c), (d):** Every atomic step of Algorithm 4 preserves `Alg4Inv` and never
resets a non-`⊥` register back to `⊥`. -/
theorem alg4Step_inv_and_nonnone_mono {M : ℕ} {cfg : Alg4Cfg M} (hinv : Alg4Inv cfg) (p : Fin M) :
    Alg4Inv (alg4Step cfg p).1 ∧
    ∀ k, (cfg.mem k).isSome → ((alg4Step cfg p).1.mem k).isSome := by
  have hpc := hinv.pc_ok p
  let PcOk (mem : ℕ → Option (Alg4RegVal M)) (st : Alg4ProcState M) : Prop :=
    match st.pc with
    | .whileRead j => 1 ≤ j ∧ ∀ k, 1 ≤ k → k < j → (mem k).isSome ∧ (st.localR k).isSome
    | .forCheckNext j | .forCheckSeq j | .forWrite8 j | .forCheckRnd j | .forWrite11 j =>
        1 ≤ j ∧ j < st.myrnd ∧ 2 ≤ st.myrnd ∧
        (∀ k, 1 ≤ k → k ≤ st.myrnd → (mem k).isSome) ∧ (st.localR st.myrnd).isSome
    | .scan => (∀ k, 1 ≤ k → k ≤ st.myrnd → (mem k).isSome)
    | .afterScan => (∀ k, 1 ≤ k → k ≤ st.myrnd → (mem k).isSome) ∧ (∀ k, (st.localR k).isSome → (mem k).isSome)
    | .done ts => 1 ≤ ts.1 ∧ (mem ts.1).isSome ∧
        ((ts.1 = st.myrnd ∧ 1 ≤ ts.2 ∧ ts.2 < st.myrnd) ∨ (ts.1 = st.myrnd + 1 ∧ ts.2 = 0))
  have hlift_other : ∀ mem' (hmono : ∀ k, (cfg.mem k).isSome → (mem' k).isSome) q, PcOk mem' (cfg.proc q) := by
    intro mem' hmono q; have hq := hinv.pc_ok q
    cases hstq : (cfg.proc q).pc with
    | whileRead _ =>
        simp only [PcOk, hstq] at hq ⊢; exact ⟨hq.1, fun k h1 h2 => ⟨hmono k (hq.2 k h1 h2).1, (hq.2 k h1 h2).2⟩⟩
    | forCheckNext _ | forCheckSeq _ | forWrite8 _ | forCheckRnd _ | forWrite11 _ =>
        simp only [PcOk, hstq] at hq ⊢
        exact ⟨hq.1, hq.2.1, hq.2.2.1, fun k h1 h2 => hmono k (hq.2.2.2.1 k h1 h2), hq.2.2.2.2⟩
    | scan => simp only [PcOk, hstq] at hq ⊢; exact fun k h1 h2 => hmono k (hq k h1 h2)
    | afterScan =>
        simp only [PcOk, hstq] at hq ⊢; exact ⟨fun k h1 h2 => hmono k (hq.1 k h1 h2), fun k hk => hmono k (hq.2 k hk)⟩
    | done _ => simp only [PcOk, hstq] at hq ⊢; exact ⟨hq.1, hmono _ hq.2.1, hq.2.2⟩
  have hsame : ∀ st', PcOk cfg.mem st' →
      Alg4Inv { cfg with proc := fun q => if q = p then st' else cfg.proc q } ∧
      ∀ k, (cfg.mem k).isSome → (cfg.mem k).isSome := fun st' hok =>
    ⟨⟨hinv.mem_zero, hinv.prefix_nonnone, hinv.val_rnd_ge, fun q => by
      by_cases hqp : q = p
      · subst hqp; simp only [↓reduceIte]; exact hok
      · simp only [hqp, ↓reduceIte]; exact hlift_other cfg.mem (fun _ h => h) q⟩, fun _ h => h⟩
  have hwrite : ∀ (j : ℕ) (rv : Alg4RegVal M) (st' : Alg4ProcState M),
      1 ≤ j → j ≤ rv.rnd → (∀ k, 1 ≤ k → k < j → (cfg.mem k).isSome) →
      let mem' := fun k => if k = j then some rv else cfg.mem k
      PcOk mem' st' →
      Alg4Inv { mem := mem', proc := fun q => if q = p then st' else cfg.proc q } ∧
      ∀ k, (cfg.mem k).isSome → (mem' k).isSome := fun j rv st' hj1 hjr hpre hok => by
    have hmono : ∀ k, (cfg.mem k).isSome → (if k = j then some rv else cfg.mem k).isSome :=
      fun k hk => by by_cases hkj : k = j <;> simp [hkj, hk]
    refine ⟨⟨by simp [show (0 : ℕ) ≠ j by omega, hinv.mem_zero], ?_, ?_, fun q => ?_⟩, hmono⟩
    · intro k hk k' hk'1 hk'k; by_cases hkj : k = j
      · subst hkj; by_cases hk'j : k' = k
        · subst hk'j; simp
        · exact hmono k' (hpre k' hk'1 (by omega))
      · simp only [hkj, ↓reduceIte] at hk; exact hmono k' (hinv.prefix_nonnone k hk k' hk'1 hk'k)
    · intro k rv' hEq; by_cases hkj : k = j
      · subst hkj; simp only [↓reduceIte, Option.some.injEq] at hEq; subst hEq; exact ⟨hj1, hjr⟩
      · simp only [hkj, ↓reduceIte] at hEq; exact hinv.val_rnd_ge k rv' hEq
    · by_cases hqp : q = p
      · subst hqp; simp only [↓reduceIte]; exact hok
      · simp only [hqp, ↓reduceIte]; exact hlift_other _ hmono q
  unfold alg4Step; dsimp only
  cases hst : (cfg.proc p).pc with
  | whileRead j =>
      simp only [hst] at hpc ⊢
      cases hv : cfg.mem j with
      | some rv =>
          refine hsame _ ⟨by omega, fun k hk1 hkj => ?_⟩
          by_cases hkj' : k = j
          · subst hkj'; simp [hv]
          · have := hpc.2 k hk1 (by omega); simp [hkj', this.1, this.2]
      | none =>
          refine hsame _ ?_; dsimp only [PcOk]
          by_cases h2 : 2 ≤ j - 1
          · simp only [h2, ↓reduceIte]
            exact ⟨le_rfl, by omega, trivial, fun k h1 h2' => (hpc.2 k h1 (by omega)).1,
              (hpc.2 (j - 1) (by omega) (by omega)).2⟩
          · simp only [h2, ↓reduceIte]; exact fun k h1 h2' => (hpc.2 k h1 (by omega)).1
  | forCheckNext j =>
      simp only [hst] at hpc ⊢
      cases hv : cfg.mem ((cfg.proc p).myrnd + 1) with
      | none => exact hsame _ hpc
      | some rv => exact hsame _ ⟨by omega, by simp [hv], Or.inr ⟨rfl, rfl⟩⟩
  | forCheckSeq j =>
      simp only [hst] at hpc ⊢; exact hsame _ (by dsimp only [PcOk]; split_ifs <;> exact hpc)
  | forWrite8 j =>
      simp only [hst] at hpc ⊢
      refine hwrite j _ _ hpc.1 (le_of_lt hpc.2.1) (fun k h1 h2 => hpc.2.2.2.1 k h1 (by omega)) ?_
      exact ⟨by omega, by by_cases h : (cfg.proc p).myrnd = j <;> simp [h, hpc.2.2.2.1 _ (by omega) le_rfl],
        Or.inl ⟨rfl, hpc.1, hpc.2.1⟩⟩
  | forCheckRnd j =>
      simp only [hst] at hpc ⊢; refine hsame _ ?_; dsimp only [PcOk, alg4NextFor]
      split_ifs with h1 h2
      · exact hpc
      · exact ⟨by omega, h2, hpc.2.2.1, hpc.2.2.2.1, hpc.2.2.2.2⟩
      · exact hpc.2.2.2.1
  | forWrite11 j =>
      simp only [hst] at hpc ⊢
      refine hwrite j _ _ hpc.1 (le_of_lt hpc.2.1) (fun k h1 h2 => hpc.2.2.2.1 k h1 (by omega)) ?_
      have hmo : ∀ k, (cfg.mem k).isSome → (if k = j then some (Alg4RegVal.mk [p] p (cfg.proc p).myrnd)
          else cfg.mem k).isSome := fun k hk => by by_cases h : k = j <;> simp [h, hk]
      dsimp only [PcOk, alg4NextFor]; split_ifs with h2
      · exact ⟨by omega, h2, hpc.2.2.1, fun k h1 hk => hmo k (hpc.2.2.2.1 k h1 hk), hpc.2.2.2.2⟩
      · exact fun k h1 hk => hmo k (hpc.2.2.2.1 k h1 hk)
  | scan => simp only [hst] at hpc ⊢; exact hsame _ ⟨hpc, fun _ h => h⟩
  | afterScan =>
      simp only [hst] at hpc ⊢
      cases hv : (cfg.proc p).localR ((cfg.proc p).myrnd + 1) with
      | none =>
          exact hwrite ((cfg.proc p).myrnd + 1) _ _ (by omega) le_rfl
            (fun k h1 h2 => hpc.1 k h1 (by omega)) ⟨by omega, by simp, Or.inr ⟨rfl, rfl⟩⟩
      | some rv => exact hsame _ ⟨by omega, hpc.2 _ (by simp [hv]), Or.inr ⟨rfl, rfl⟩⟩
  | done _ => exact ⟨hinv, fun _ h => h⟩

/-- Every reachable configuration `alg4CfgAt sched t` satisfies `Alg4Inv`, and `isSome` on any
register is monotone across all `t₁ ≤ t₂` (`Claim 6.1(a), (c), (d)`). -/
theorem claim_6_1_acd {M : ℕ} (sched : List (Fin M)) :
    (∀ t, Alg4Inv (alg4CfgAt sched t)) ∧
    (∀ t₁ t₂ k, t₁ ≤ t₂ → ((alg4CfgAt sched t₁).mem k).isSome →
      ((alg4CfgAt sched t₂).mem k).isSome) := by
  have h1 : ∀ t, Alg4Inv (alg4CfgAt sched t) := fun t => by
    induction t with
    | zero => exact alg4InitCfg_inv M
    | succ t ih =>
        by_cases ht : t < sched.length
        · rw [alg4CfgAt_succ sched t ht]; exact (alg4Step_inv_and_nonnone_mono ih _).1
        · rw [alg4CfgAt_succ_of_ge sched (by omega)]; exact ih
  refine ⟨h1, fun t₁ t₂ k hle hk => ?_⟩
  induction hle with
  | refl => exact hk
  | @step t₂ _ ih =>
      by_cases ht : t₂ < sched.length
      · rw [alg4CfgAt_succ sched t₂ ht]; exact (alg4Step_inv_and_nonnone_mono (h1 t₂) _).2 k ih
      · rw [alg4CfgAt_succ_of_ge sched (by omega)]; exact ih

/-- Current register cursor for PC-monotonicity (0 during whileRead, `j` during for-loop,
`myrnd + 1` at `scan`/`afterScan`, `myrnd + 2` at `done`). -/
def Alg4ProcState.writeProgress {M : ℕ} (st : Alg4ProcState M) : ℕ × ℕ :=
  match st.pc with
  | .whileRead j => (0, j)
  | .forCheckNext j => (j, 0)
  | .forCheckSeq j => (j, 1)
  | .forWrite8 j => (j, 2)
  | .forCheckRnd j => (j, 3)
  | .forWrite11 j => (j, 4)
  | .scan => (st.myrnd + 1, 0)
  | .afterScan => (st.myrnd + 1, 1)
  | .done _ => (st.myrnd + 2, 0)

/-- Stepping process `p` never modifies another process `q ≠ p`'s local state in Algorithm 4. -/
theorem alg4Step_proc_of_ne {M : ℕ} (cfg : Alg4Cfg M) {p q : Fin M} (hqp : q ≠ p) :
    (alg4Step cfg p).1.proc q = cfg.proc q := by
  unfold alg4Step
  cases cfg.proc p with
  | mk pc myrnd localR =>
      cases pc with
      | whileRead j => cases hv : cfg.mem j <;> simp [hv, hqp]
      | afterScan => cases hlr : localR (myrnd + 1) <;> simp [hlr, hqp]
      | _ => simp [hqp]

/-- Every trace event at index `t < sched.length` records `ev.proc = sched[t]`. -/
theorem alg4Trace_proc_eq {M : ℕ} (sched : List (Fin M)) (t : ℕ) (ht : t < sched.length) :
    ((alg4Trace sched)[t]'(by simpa [alg4Trace, alg4Run_length] using ht)).proc = sched[t]'ht := by
  rw [alg4Trace_getElem sched t ht]; unfold alg4Step
  cases (alg4CfgAt sched t).proc (sched[t]'ht) with
  | mk pc myrnd localR =>
      cases pc with
      | whileRead j => cases hv : (alg4CfgAt sched t).mem j <;> simp [hv]
      | afterScan => cases hlr : localR (myrnd + 1) <;> simp [hlr]
      | _ => rfl

/-- Exact characterization of `alg4Step`'s `isScan` flag. -/
theorem alg4Step_isScan_iff {M : ℕ} (cfg : Alg4Cfg M) (p : Fin M) :
    (alg4Step cfg p).2.isScan = true ↔ (cfg.proc p).pc = .scan := by
  unfold alg4Step
  cases cfg.proc p with
  | mk pc myrnd localR =>
      cases pc with
      | scan => simp [Alg4Event.isScan]
      | whileRead j => cases hv : cfg.mem j <;> simp [hv, Alg4Event.isScan]
      | afterScan => cases hlr : localR (myrnd + 1) <;> simp [hlr, Alg4Event.isScan]
      | _ => simp [Alg4Event.isScan]

/-- Exact characterization of `alg4Trace[s].isScan = true`: the executing process is at `.scan`
with `myrnd` equal to the event's `myrnd`. -/
theorem alg4Trace_isScan_pc {M : ℕ} (sched : List (Fin M)) {s : ℕ} (hs : s < sched.length)
    (hsc : ((alg4Trace sched)[s]'(by rw [alg4Trace_length]; exact hs)).isScan = true) :
    ((alg4CfgAt sched s).proc (sched[s]'hs)).pc = .scan ∧
    ((alg4CfgAt sched s).proc (sched[s]'hs)).myrnd =
      ((alg4Trace sched)[s]'(by rw [alg4Trace_length]; exact hs)).myrnd := by
  rw [alg4Trace_getElem sched s hs] at hsc ⊢
  have hpc := (alg4Step_isScan_iff (alg4CfgAt sched s) (sched[s]'hs)).1 hsc
  refine ⟨hpc, ?_⟩
  unfold alg4Step; cases hst : (alg4CfgAt sched s).proc (sched[s]'hs) with
  | mk pc myrnd localR => rw [hst] at hpc; subst hpc; rfl

/-- If step `alg4Step cfg p` does not write register `k`, then `mem k` is unchanged. -/
theorem alg4Step_mem_of_not_write {M : ℕ} (cfg : Alg4Cfg M) (p : Fin M) (k : ℕ)
    (hno : ∀ line rv, (alg4Step cfg p).2.writeInfo ≠ some (line, k, rv)) :
    (alg4Step cfg p).1.mem k = cfg.mem k := by
  unfold alg4Step at hno ⊢
  cases hst : cfg.proc p with
  | mk pc myrnd localR =>
      simp only [hst] at hno ⊢
      cases pc with
      | whileRead j => cases hv : cfg.mem j <;> simp [hv]
      | forWrite8 j =>
          have hne : k ≠ j := fun h => by subst h; exact hno .line8 ⟨[p], p, myrnd⟩ (by simp [Alg4Event.writeInfo])
          simp [hne]
      | forWrite11 j =>
          have hne : k ≠ j := fun h => by subst h; exact hno .line11 ⟨[p], p, myrnd⟩ (by simp [Alg4Event.writeInfo])
          simp [hne]
      | afterScan =>
          cases hlr : localR (myrnd + 1) with
          | none =>
              have hne : k ≠ myrnd + 1 := fun h => by
                subst h
                exact hno .line15 ⟨alg4BuildSeq localR myrnd p, p, myrnd + 1⟩ (by simp [hlr, Alg4Event.writeInfo])
              simp [hne]
          | some _ => rfl
      | _ => rfl

/-- Exact characterization of every write event produced by `alg4Step cfg p`. -/
theorem alg4Step_writeInfo_cases {M : ℕ} (cfg : Alg4Cfg M) (p : Fin M)
    {line : Alg4WriteLine} {k : ℕ} {rv : Alg4RegVal M}
    (hwi : (alg4Step cfg p).2.writeInfo = some (line, k, rv)) :
    (alg4Step cfg p).1.mem k = some rv ∧
    ((line = .line8 ∧ (cfg.proc p).pc = .forWrite8 k ∧ rv = ⟨[p], p, (cfg.proc p).myrnd⟩) ∨
     (line = .line11 ∧ (cfg.proc p).pc = .forWrite11 k ∧ rv = ⟨[p], p, (cfg.proc p).myrnd⟩) ∨
     (line = .line15 ∧ (cfg.proc p).pc = .afterScan ∧
       (cfg.proc p).localR ((cfg.proc p).myrnd + 1) = none ∧
       k = (cfg.proc p).myrnd + 1 ∧
       rv = ⟨alg4BuildSeq (cfg.proc p).localR (cfg.proc p).myrnd p, p, (cfg.proc p).myrnd + 1⟩)) := by
  unfold alg4Step at hwi ⊢
  cases hst : cfg.proc p with
  | mk pc myrnd localR =>
      simp only [hst] at hwi ⊢
      cases pc with
      | whileRead j => cases hv : cfg.mem j <;> simp [hv, Alg4Event.writeInfo] at hwi
      | forWrite8 j =>
          simp only [Alg4Event.writeInfo, Option.some.injEq, Prod.mk.injEq] at hwi
          rcases hwi with ⟨rfl, rfl, rfl⟩; exact ⟨by simp, Or.inl ⟨rfl, rfl, rfl⟩⟩
      | forWrite11 j =>
          simp only [Alg4Event.writeInfo, Option.some.injEq, Prod.mk.injEq] at hwi
          rcases hwi with ⟨rfl, rfl, rfl⟩; exact ⟨by simp, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
      | afterScan =>
          cases hlr : localR (myrnd + 1) with
          | none =>
              simp only [hlr, Alg4Event.writeInfo, Option.some.injEq, Prod.mk.injEq] at hwi
              rcases hwi with ⟨rfl, rfl, rfl⟩; exact ⟨by simp, Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩)⟩
          | some _ => simp [hlr, Alg4Event.writeInfo] at hwi
      | _ => simp [Alg4Event.writeInfo] at hwi

/-- Lexicographic order on `writeProgress` strictly increases on every write step (so any two
writes by the same invocation `p` target strictly increasing register indices!). -/
theorem alg4Step_writeProgress_mono {M : ℕ} {cfg : Alg4Cfg M} (hinv : Alg4Inv cfg) (p : Fin M) :
    let st := cfg.proc p
    let st' := (alg4Step cfg p).1.proc p
    (st.pc ≠ .whileRead (match st.pc with | .whileRead j => j | _ => 0) → st'.myrnd = st.myrnd) ∧
    (∀ line j rv, (alg4Step cfg p).2.writeInfo = some (line, j, rv) →
      rv.lastId = p ∧ j < st'.writeProgress.1) ∧
    (st.writeProgress.1 ≤ st'.writeProgress.1) := by
  have hpc := hinv.pc_ok p; dsimp only; unfold alg4Step
  cases hst : cfg.proc p with
  | mk pc myrnd localR =>
      simp only [hst] at hpc ⊢; cases pc with
      | whileRead j => cases hv : cfg.mem j with
          | some _ => simp [hv, Alg4Event.writeInfo, Alg4ProcState.writeProgress]
          | none =>
              simp only [hv, ↓reduceIte, Alg4Event.writeInfo, Alg4ProcState.writeProgress]
              exact ⟨fun h => False.elim (h rfl), (fun _ _ _ h => by cases h), by split_ifs <;> simp⟩
      | forCheckNext j => cases hv : cfg.mem (myrnd + 1) with
          | none => simp [Alg4Event.writeInfo, Alg4ProcState.writeProgress]
          | some _ =>
              simp only [↓reduceIte, Alg4Event.writeInfo, Alg4ProcState.writeProgress]
              exact ⟨fun _ => trivial, (fun _ _ _ h => by cases h), by omega⟩
      | forCheckSeq j =>
          simp only [↓reduceIte, Alg4Event.writeInfo, Alg4ProcState.writeProgress]
          exact ⟨fun _ => trivial, (fun _ _ _ h => by cases h), by split_ifs <;> exact le_rfl⟩
      | forWrite8 j =>
          simp only [↓reduceIte, Alg4Event.writeInfo, Alg4ProcState.writeProgress]
          refine ⟨fun _ => trivial, fun _ _ _ hEq => ?_, by omega⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, by omega⟩
      | forCheckRnd j =>
          simp only [↓reduceIte, Alg4Event.writeInfo, alg4NextFor, Alg4ProcState.writeProgress]
          exact ⟨fun _ => trivial, (fun _ _ _ h => by cases h), by split_ifs <;> dsimp only <;> omega⟩
      | forWrite11 j =>
          simp only [↓reduceIte, Alg4Event.writeInfo, alg4NextFor, Alg4ProcState.writeProgress]
          refine ⟨fun _ => trivial, fun _ _ _ hEq => ?_, by split_ifs <;> dsimp only <;> omega⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl, rfl⟩
          exact ⟨rfl, by split_ifs <;> dsimp only <;> omega⟩
      | scan => simp [Alg4Event.writeInfo, Alg4ProcState.writeProgress]
      | afterScan => cases hlr : localR (myrnd + 1) with
          | none =>
              simp only [↓reduceIte, Alg4Event.writeInfo, Alg4ProcState.writeProgress]
              refine ⟨fun _ => trivial, fun _ _ _ hEq => ?_, by omega⟩
              simp only [Option.some.injEq, Prod.mk.injEq] at hEq
              rcases hEq with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, by omega⟩
          | some _ =>
              simp only [↓reduceIte, Alg4Event.writeInfo, Alg4ProcState.writeProgress]
              exact ⟨fun _ => trivial, (fun _ _ _ h => by cases h), by omega⟩
      | done _ => simp [hst, Alg4Event.writeInfo, Alg4ProcState.writeProgress]

-- Monotonicity of `writeProgress.1` along any schedule interval `a ≤ b`.
private theorem alg4_writeProgress_mono {M : ℕ} (sched : List (Fin M)) (p : Fin M)
    {a b : ℕ} (hab : a ≤ b) :
    ((alg4CfgAt sched a).proc p).writeProgress.1 ≤ ((alg4CfgAt sched b).proc p).writeProgress.1 := by
  induction hab with
  | refl => exact le_rfl
  | @step k _ ih =>
      by_cases hk : k < sched.length
      · rw [alg4CfgAt_succ sched k hk]
        by_cases hpk : p = sched[k]'hk
        · subst hpk; exact le_trans ih (alg4Step_writeProgress_mono ((claim_6_1_acd sched).1 k) _).2.2
        · rw [alg4Step_proc_of_ne _ hpk]; exact ih
      · rw [alg4CfgAt_succ_of_ge sched (by omega)]; exact ih

/-- **Claim 6.1(b) (Unique `lastId` per Register Write -> ABA-Freedom):**
In any execution of Algorithm 4, any two distinct writes `t₁ < t₂` to the same register `R[j]`
write strictly distinct `lastId` values (and therefore distinct `Alg4RegVal` values), establishing
exact ABA-freedom for inline double-collect `scan`! -/
theorem claim_6_1_b_unique_lastId {M : ℕ} (sched : List (Fin M))
    {t₁ t₂ : ℕ} (ht₁ : t₁ < sched.length) (ht₂ : t₂ < sched.length) (hlt : t₁ < t₂)
    {l₁ l₂ : Alg4WriteLine} {j : ℕ} {rv₁ rv₂ : Alg4RegVal M}
    (hw₁ : ((alg4Trace sched)[t₁]'(by simpa [alg4Trace, alg4Run_length] using ht₁)).writeInfo =
      some (l₁, j, rv₁))
    (hw₂ : ((alg4Trace sched)[t₂]'(by simpa [alg4Trace, alg4Run_length] using ht₂)).writeInfo =
      some (l₂, j, rv₂)) :
    rv₁.lastId ≠ rv₂.lastId := by
  have hinv := (claim_6_1_acd sched).1
  rw [alg4Trace_getElem sched t₁ ht₁] at hw₁; rw [alg4Trace_getElem sched t₂ ht₂] at hw₂
  obtain ⟨hid1, hlt1⟩ := (alg4Step_writeProgress_mono (hinv t₁) (sched[t₁]'ht₁)).2.1 l₁ j rv₁ hw₁
  obtain ⟨hid2, _⟩ := (alg4Step_writeProgress_mono (hinv t₂) (sched[t₂]'ht₂)).2.1 l₂ j rv₂ hw₂
  intro heq
  have hp_eq : sched[t₁]'ht₁ = sched[t₂]'ht₂ := by rw [← hid1, ← hid2, heq]
  have hle_t2 := alg4_writeProgress_mono sched (sched[t₁]'ht₁) (show t₁ + 1 ≤ t₂ by omega)
  rw [alg4CfgAt_succ sched t₁ ht₁] at hle_t2
  have hwp_t2 : ((alg4CfgAt sched t₂).proc (sched[t₂]'ht₂)).writeProgress.1 = j := by
    rcases (alg4Step_writeInfo_cases (alg4CfgAt sched t₂) (sched[t₂]'ht₂) hw₂).2 with
      ⟨_, hpc2, _⟩ | ⟨_, hpc2, _⟩ | ⟨_, hpc2, _, hk, _⟩
    · simp [Alg4ProcState.writeProgress, hpc2]
    · simp [Alg4ProcState.writeProgress, hpc2]
    · simp [Alg4ProcState.writeProgress, hpc2, hk]
  rw [hp_eq, hwp_t2] at hle_t2; rw [hp_eq] at hlt1; omega

/-- **Publish-Gap Refutation (`[HelmiHPW11-E1]`):**
The paper's published bound `|I| ≤ 2 * M` yields `tri Φ_w + 1 ≤ 2 * M`, which FAILS to imply
`Φ_w + 1 ≤ ceilTwoSqrt M` at `M = 1` (`Φ_w = 2`: `2 ≤ 2`, yet `3 > 2`) and at `M = 4`
(`Φ_w = 4`: `7 ≤ 8`, yet `5 > 4`). By contrast, our strengthened Claim 6.13 bound
`|I| ≤ 2 * M - Φ_w` gives `Φ_w ^ 2 + Φ_w + 2 ≤ 4 * M`, which implies `Φ_w + 1 ≤ ceilTwoSqrt M`
for EVERY `M ≥ 1`! -/
theorem claim613_published_2M_gap_and_repair :
    (tri 2 + 1 ≤ 2 * 1 ∧ ceilTwoSqrt 1 < 2 + 1) ∧
    (tri 4 + 1 ≤ 2 * 4 ∧ ceilTwoSqrt 4 < 4 + 1) ∧
    (∀ M Φ : ℕ, 1 ≤ M → tri Φ + 1 ≤ 2 * M - Φ → Φ + 1 ≤ ceilTwoSqrt M) ∧
    (∀ M Φ : ℕ, 1 ≤ M → 1 ≤ Φ → tri Φ ≤ 2 * M - Φ → Φ ≤ ceilTwoSqrt M) := by
  have hc1 : ceilTwoSqrt 1 = 2 := ceilTwoSqrt_eq_of_bounds (by decide) (by decide) (by decide)
  have hc4 : ceilTwoSqrt 4 = 4 := ceilTwoSqrt_eq_of_bounds (by decide) (by decide) (by decide)
  refine ⟨⟨by decide, by rw [hc1]; decide⟩, ⟨by decide, by rw [hc4]; decide⟩, ?_, ?_⟩
  · intro M Φ hM hle; have := two_mul_tri Φ
    have hmul : Φ * (Φ - 1) + 2 * Φ + 2 ≤ 4 * M := by omega
    exact succ_le_ceilTwoSqrt_of_sq_lt hM (by
      cases Φ with | zero => omega | succ k => simp only [Nat.add_sub_cancel] at hmul; nlinarith)
  · intro M Φ hM hΦ hle; have h2t := two_mul_tri Φ
    have hΦ_le : Φ ≤ 2 * M := by
      rcases eq_or_lt_of_le hΦ with rfl | h2
      · omega
      · have htri : 1 ≤ tri Φ := by
          cases Φ with | zero => omega | succ k => cases k with
          | zero => omega
          | succ k' =>
              have hsub : k' + 1 + 1 - 1 = k' + 1 := by omega
              rw [hsub] at h2t; have : 2 ≤ (k' + 1 + 1) * (k' + 1) := by nlinarith
              omega
        omega
    have hmul : Φ * (Φ - 1) + 2 * Φ ≤ 4 * M := by omega
    have hsucc : (Φ - 1) + 1 ≤ ceilTwoSqrt M := succ_le_ceilTwoSqrt_of_sq_lt hM (by
      cases Φ with | zero => omega | succ k => simp only [Nat.add_sub_cancel] at hmul ⊢; nlinarith)
    omega

/-- **Abstract Charging Engine for Repaired `Claim 6.13` (`|I| ≤ 2 * M - Φ_max`):**
Given a finite execution of length `T` over `M` invocations (`proc : Fin T → Fin M`), an
invalidation-write predicate `I`, a write predicate `W` (with `I ⊆ W`), a subset of `Φ_max`
phase-starters `Starters ⊆ Fin M` whose invalidation writes (if any) coincide with their last
write, and an injection `f : I → A ∪ BC` (where `A` = per-process first invalidation write and
`BC` = per-process last write), we conclude `I.card ≤ 2 * M - Starters.card`! -/
theorem claim_6_13_strengthened_charging {M T : ℕ}
    (proc : Fin T → Fin M) (I _W A BC : Finset (Fin T)) (Starters : Finset (Fin M))
    (hA_one : ∀ p : Fin M, (A.filter (fun t => proc t = p)).card ≤ 1)
    (hBC_one : ∀ p : Fin M, (BC.filter (fun t => proc t = p)).card ≤ 1)
    (hStart_sub : ∀ p ∈ Starters, A.filter (fun t => proc t = p) ⊆ BC.filter (fun t => proc t = p))
    (f : Fin T → Fin T) (hf_maps : ∀ t ∈ I, f t ∈ A ∪ BC) (hf_inj : Set.InjOn f I) :
    I.card ≤ 2 * M - Starters.card := by
  have hI_le : I.card ≤ (A ∪ BC).card :=
    (Finset.card_image_of_injOn hf_inj).symm ▸ Finset.card_le_card (Finset.image_subset_iff.2 hf_maps)
  have hpart : (A ∪ BC).card = ∑ p : Fin M, ((A ∪ BC).filter (fun t => proc t = p)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext t; simp
    · intro p₁ _ p₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro t h1 h2; simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
  have hper_proc : ∀ p : Fin M, ((A ∪ BC).filter (fun t => proc t = p)).card ≤
      if p ∈ Starters then 1 else 2 := fun p => by
    have hfilt : (A ∪ BC).filter (fun t => proc t = p) =
        A.filter (fun t => proc t = p) ∪ BC.filter (fun t => proc t = p) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_union]; tauto
    rw [hfilt]; by_cases hp : p ∈ Starters
    · simp only [hp, ↓reduceIte]; rw [Finset.union_eq_right.2 (hStart_sub p hp)]; exact hBC_one p
    · simp only [hp, ↓reduceIte]; exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add (hA_one p) (hBC_one p))
  have hsum_le : (A ∪ BC).card ≤ ∑ p : Fin M, (if p ∈ Starters then 1 else 2) :=
    hpart ▸ Finset.sum_le_sum fun p _ => hper_proc p
  have hsplit : ∑ p : Fin M, (if p ∈ Starters then 1 else 2) + Starters.card = 2 * M := by
    have h1 : ∑ p : Fin M, ((if p ∈ Starters then 1 else 2) + (if p ∈ Starters then 1 else 0)) =
        ∑ _p : Fin M, 2 := Finset.sum_congr rfl fun p _ => by by_cases hp : p ∈ Starters <;> simp [hp]
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter] at h1
    simpa [Nat.mul_comm] using h1
  omega

/-- Concrete helper: phase number `phaseOf` of step `t` in an Algorithm 4 execution trace,
defined as the number of distinct phases `ϕ ≥ 1` whose earliest `scan` with `myrnd = ϕ - 1`
occurred at some step `s ≤ t`. -/
def alg4PhaseStart {M : ℕ} (sched : List (Fin M)) (ϕ : ℕ) : Option ℕ :=
  if ϕ = 0 then some 0
  else
    let tr := alg4Trace sched
    (List.range tr.length).find? fun t => match tr[t]? with
      | some ev => ev.isScan && decide (ev.myrnd = ϕ - 1) | none => false

/-- Maximum phase index started in `sched` (the largest `ϕ ≤ sched.length` with
`alg4PhaseStart sched ϕ ≠ none`). -/
def alg4MaxPhase {M : ℕ} (sched : List (Fin M)) : ℕ :=
  ((List.range (sched.length + 1)).filter (fun ϕ => (alg4PhaseStart sched ϕ).isSome)).foldl max 0

/-- Phase index active at step `t` of `sched`: the largest `ϕ ≤ sched.length` whose
`alg4PhaseStart sched ϕ = some s` with `s ≤ t`. -/
def alg4PhaseAt {M : ℕ} (sched : List (Fin M)) (t : ℕ) : ℕ :=
  ((List.range (sched.length + 1)).filter fun ϕ => match alg4PhaseStart sched ϕ with
    | some s => decide (s ≤ t) | none => false).foldl max 0

/-- Predicate identifying invalidation writes in `sched`: step `t < sched.length` is a write to
register `j`, and no earlier step `s < t` in the same phase `alg4PhaseAt sched s = alg4PhaseAt sched t`
wrote to `j`. -/
def alg4IsInvWrite {M : ℕ} (sched : List (Fin M)) (t : ℕ) : Bool :=
  match (alg4Trace sched)[t]? with
  | some ev => match ev.writeInfo with
      | some (_, j, _) =>
          let ϕ := alg4PhaseAt sched t
          (List.range t).all fun s => if alg4PhaseAt sched s = ϕ then
            match (alg4Trace sched)[s]? with
            | some ev' => match ev'.writeInfo with | some (_, j', _) => decide (j' ≠ j) | none => true
            | none => true
          else true
      | none => false
  | none => false

/-- **Concrete Machine-Checked Witness for `[HelmiHPW11-E2]` (`Claim 6.13` `I_4` Line-15 Branch):**
An explicit reachable execution of Algorithm 4 (`M = 10` invocations) where invocation `p = 9`
(`myrnd_p = 3`) executes an invalidation write `w ∈ I_4` to `R[2]` at Line 11 during the
invisible part of phase `4`, and the preceding Line-10 read `o` reads value `x = 2` written by
invocation `b = 3` (`myrnd_b = 1`) at **Line 15** — directly refuting the paper's p. 21 claim
`"Since myrnd_b = x < myrnd_p"` (`1 ≠ 2`) while verifying our repaired Line-15 branch! -/
def alg4Line15WitnessSched : List (Fin 10) :=
  -- `0,1,4,8` (`myrnd=0`) scan; `0` writes `R[1]`; `2,3,7` (`myrnd=1`) scan; `2` writes `R[2]`; `1` writes `R[1]`.
  [0, 0, 1, 1, 4, 4, 8, 8, 0, 2, 2, 2, 3, 3, 3, 7, 7, 7, 2, 1,
   -- `5` (`myrnd=2`) starts phase 3, writes `R[3]`; `6, 9` (`myrnd=3`) exit while; `4, 7` invalidate `R[1], R[2]`.
   5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 9, 9, 9, 9, 4, 7,
   -- `6` writes `R[1],R[2]` (rnd=3) L11; `8` writes `R[1]`; `3` (`b`, `myrnd=1`) writes `R[2]` (`rnd=2`, Line 15!).
   6, 6, 6, 6, 6, 6, 6, 6, 8, 3,
   -- `6` scans (starts invisible phase 4, `R[4]=⊥`); `9` (`p`, `myrnd=3`) executes `u` (53), `o` (56), `w ∈ I_4` (57).
   6, 9, 9, 9, 9, 9, 9, 9, 9]

/-- Kernel-verified receipt for `[HelmiHPW11-E2]`: in `alg4Line15WitnessSched`, step 48 is `b = 3`'s
Line-15 write to `R[2]` with `myrnd_b = 1` and written `rnd = 2 ≠ myrnd_b` (not an invalidation write),
step 53 is `p = 9`'s first invalidation write `u` to `R[1]` in phase 4, step 56 is `p = 9`'s Line-10
read `o` observing `R[2].rnd = 2` written by `b = 3`, and step 57 is `p = 9`'s Line-11 invalidation
write `w ∈ I_4` to `R[2]` during the invisible part of phase 4 (`R[4] = ⊥`)! -/
theorem claim613_I4_line15_concrete_witness :
    let tr := alg4Trace alg4Line15WitnessSched
    (match tr[48]? with
     | some ev => ev.proc == 3 && ev.myrnd == 1 &&
         (match ev.writeInfo with | some (.line15, 2, rv) => rv.rnd == 2 && rv.lastId == 3 | _ => false)
     | none => false) = true ∧
    alg4PhaseAt alg4Line15WitnessSched 48 = 3 ∧ alg4IsInvWrite alg4Line15WitnessSched 48 = false ∧
    alg4PhaseAt alg4Line15WitnessSched 53 = 4 ∧ alg4IsInvWrite alg4Line15WitnessSched 53 = true ∧
    (match tr[56]? with
     | some ev => ev.proc == 9 && ev.myrnd == 3 &&
         (match ev.kind with | .forCheckRnd 2 (some rv) => rv.rnd == 2 && rv.lastId == 3 | _ => false)
     | none => false) = true ∧
    (match tr[57]? with
     | some ev => ev.proc == 9 && ev.myrnd == 3 && (ev.memBefore 4).isNone &&
         (match ev.writeInfo with | some (.line11, 2, _) => true | _ => false)
     | none => false) = true ∧
    alg4PhaseAt alg4Line15WitnessSched 57 = 4 ∧ alg4IsInvWrite alg4Line15WitnessSched 57 = true := by
  decide

/-- **Concrete Machine-Checked Witness for `[HelmiHPW11-E3]` (`Claim 6.9` `ϕ = 1` Base Case):**
In a 2-invocation execution `[0, 0, 0, 1, 1, 1]`, phase `1` completes at step `5` when `p = 1`
(`myrnd = 1`) executes `scan` with **zero** for-loop iterations (`for j = 1 .. 0` empty, zero
Line-7 failures), yet `R[1]` was written during phase `1` at step `2`! -/
theorem claim69_phi1_vacuous_forloop_witness :
    let sched : List (Fin 2) := [0, 0, 0, 1, 1, 1]
    let tr := alg4Trace sched
    alg4PhaseStart sched 1 = some 1 ∧ alg4PhaseStart sched 2 = some 5 ∧
    alg4PhaseAt sched 2 = 1 ∧ alg4IsInvWrite sched 2 = true ∧
    (match tr[2]? with
     | some ev => ev.proc == 0 && (match ev.writeInfo with | some (.line15, 1, _) => true | _ => false)
     | none => false) = true ∧
    (match tr[5]? with
     | some ev => ev.proc == 1 && ev.myrnd == 1 && ev.isScan | none => false) = true ∧
    (tr.filter (fun ev => ev.proc == 1 &&
      match ev.kind with | .forCheckSeq _ _ _ => true | _ => false)).length = 0 := by
  decide

/-- **Concrete Machine-Checked Witness for `[HelmiHPW11-E5]` (Omitting Line 11 Breaks Happens-Before):**
Variant of `alg4Step` identical to Algorithm 4 EXCEPT Line 10/11 overwriting is omitted (failing
Line 7 jumps directly to `alg4NextFor`). On an explicit 8-invocation execution, invocation `6`
returns `(3, 2)` strictly BEFORE invocation `7` starts and returns `(3, 1)` (`alg3Compare (3, 2)
(3, 1) = false`)! -/
def alg4NoLine11Step {M : ℕ} (cfg : Alg4Cfg M) (p : Fin M) : Alg4Cfg M :=
  let st := cfg.proc p
  match st.pc with
  | .forCheckSeq j =>
      let expected : Option (Fin M) := match st.localR st.myrnd with | some rv => rv.seq[j - 1]? | none => none
      let matched := decide (expected = (cfg.mem j).map Alg4RegVal.lastId ∧ expected.isSome)
      let nextPC := if matched then Alg4PC.forWrite8 j else alg4NextFor st.myrnd j
      { cfg with proc := fun q => if q = p then { st with pc := nextPC } else cfg.proc q }
  | _ => (alg4Step cfg p).1

/-- Execute a finite schedule of the Line-11-omitted Algorithm 4 variant. -/
def alg4NoLine11Exec {M : ℕ} (cfg : Alg4Cfg M) : List (Fin M) → Alg4Cfg M
  | [] => cfg
  | p :: ps => alg4NoLine11Exec (alg4NoLine11Step cfg p) ps

/-- Kernel-verified refutation: omitting Line 11 lets `getTS(6)` complete with `(3, 2)` strictly
before `getTS(7)` starts and completes with `(3, 1)` (`alg3Compare (3, 2) (3, 1) = false`). -/
theorem alg4_without_line11_violates_happens_before :
    let schedPre : List (Fin 8) :=
      [0, 0, 1, 1, 0, 2, 2, 2, 2, 3, 3, 3, 3, 3, 1, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 3, 5, 4,
       6, 6, 6, 6, 6, 6, 6, 6, 6]
    let schedPost : List (Fin 8) := [5, 7, 7, 7, 7, 7, 7, 7]
    let mid := alg4NoLine11Exec (alg4InitCfg 8) schedPre
    let fin := alg4NoLine11Exec (alg4InitCfg 8) (schedPre ++ schedPost)
    (mid.proc 6).pc = .done (3, 2) ∧ (mid.proc 7).pc = .whileRead 1 ∧
    (fin.proc 6).pc = .done (3, 2) ∧ (fin.proc 7).pc = .done (3, 1) ∧
    alg3Compare (3, 2) (3, 1) = false := by
  decide

/-! ## Section 3: Formal Proofs of `Claim 6.3`, `Lemma 6.4`, `Claims 6.6–6.13`, `Lemma 6.5`,
`Lemma 6.14`, and `Theorem 1.3` -/

/-- Full per-step execution invariant for `alg4Trace sched` proving:
1. every non-`⊥` value in `R[k]` came from an earlier write step `w < t`,
2. every Line-15 write to `R[k]` (`k = myrnd + 1`) came from an earlier `scan` step `s < w` with
   `myrnd = k - 1`, where `memBefore s k = none` and `seq[j - 1]? = (memBefore s j).map lastId`
   for all `1 ≤ j < k`,
3. `myrnd` is immutable after exiting `whileRead`. -/
structure Alg4TraceProps {M : ℕ} (sched : List (Fin M)) : Prop where
  -- Every register `R[k] = some rv` at time `t` was written at some step `w < t` by `rv.lastId`.
  val_origin : ∀ t k rv, (alg4CfgAt sched t).mem k = some rv →
    ∃ (w : ℕ) (hw : w < sched.length) (line : Alg4WriteLine),
      w < t ∧
      ((alg4Trace sched)[w]'(by simpa [alg4Trace, alg4Run_length] using hw)).writeInfo =
        some (line, k, rv) ∧
      (∀ s (hs : s < sched.length), w < s → s < t →
        ∀ l' rv', ((alg4Trace sched)[s]'(by simpa [alg4Trace, alg4Run_length] using hs)).writeInfo ≠
          some (l', k, rv'))
  -- Every `localR k = some rv` held by `p` at time `t` was observed in `mem` at some earlier `s < t`.
  localR_origin : ∀ t p k rv, ((alg4CfgAt sched t).proc p).localR k = some rv →
    ∃ s < t, (alg4CfgAt sched s).mem k = some rv
  -- Every Line-15 write at step `w` to `R[k]` was preceded by a `scan` of the same process `p`
  -- at some `s < w` with `myrnd = k - 1`, `mem s k = none`, and `rv.seq[j - 1]? = (mem s j).map lastId`
  -- for every `1 ≤ j < k`.
  line15_scan : ∀ (w : ℕ) (hw : w < sched.length) (k : ℕ) (rv : Alg4RegVal M),
    ((alg4Trace sched)[w]'(by simpa [alg4Trace, alg4Run_length] using hw)).writeInfo =
      some (.line15, k, rv) →
    ∃ (s : ℕ) (hs : s < sched.length),
      s < w ∧
      ((alg4Trace sched)[s]'(by simpa [alg4Trace, alg4Run_length] using hs)).proc = rv.lastId ∧
      ((alg4Trace sched)[s]'(by simpa [alg4Trace, alg4Run_length] using hs)).isScan = true ∧
      ((alg4Trace sched)[s]'(by simpa [alg4Trace, alg4Run_length] using hs)).myrnd = k - 1 ∧
      (alg4CfgAt sched s).mem k = none ∧
      (∀ j, 1 ≤ j → j < k → rv.seq[j - 1]? = ((alg4CfgAt sched s).mem j).map Alg4RegVal.lastId)

/-- Helper: `alg4BuildSeq` matches `(localR j).map lastId` at index `j - 1` whenever `1 ≤ j ≤ myrnd`
and `(localR j).isSome`. -/
theorem alg4BuildSeq_getElem? {M : ℕ} (localR : ℕ → Option (Alg4RegVal M)) (myrnd : ℕ)
    (id : Fin M) {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ myrnd) (hsome : (localR j).isSome) :
    (alg4BuildSeq localR myrnd id)[j - 1]? = (localR j).map Alg4RegVal.lastId := by
  unfold alg4BuildSeq
  have hlen : ((List.range' 1 myrnd).map
      (fun j => match localR j with | some v => v.lastId | none => id)).length = myrnd := by
    simp
  rw [List.getElem?_append_left (by omega), List.getElem?_map, List.getElem?_range' (by omega)]
  have hj_eq : 1 + 1 * (j - 1) = j := by omega
  rw [hj_eq]
  cases hv : localR j with
  | none => simp [hv] at hsome
  | some rv => simp [hv]

/-- Prove `Alg4TraceProps` for every schedule `sched : List (Fin M)`. -/
theorem alg4TraceProps_holds {M : ℕ} (sched : List (Fin M)) : Alg4TraceProps sched := by
  have hinv := (claim_6_1_acd sched).1
  have hval_origin : ∀ t k rv, (alg4CfgAt sched t).mem k = some rv →
      ∃ (w : ℕ) (hw : w < sched.length) (line : Alg4WriteLine), w < t ∧
        ((alg4Trace sched)[w]'(by simpa [alg4Trace, alg4Run_length] using hw)).writeInfo = some (line, k, rv) ∧
        (∀ s (hs : s < sched.length), w < s → s < t → ∀ l' rv',
          ((alg4Trace sched)[s]'(by simpa [alg4Trace, alg4Run_length] using hs)).writeInfo ≠ some (l', k, rv')) := by
    intro t; induction t with
    | zero => intro k rv h; simp [alg4CfgAt, alg4Run, alg4InitCfg] at h
    | succ t ih =>
        intro k rv h; by_cases ht : t < sched.length
        · have hmem_eq := alg4CfgAt_succ sched t ht; have hev_eq := alg4Trace_getElem sched t ht
          by_cases hwt : ∃ line rv',
              ((alg4Trace sched)[t]'(by simpa [alg4Trace, alg4Run_length] using ht)).writeInfo = some (line, k, rv')
          · obtain ⟨line, rv', hwi⟩ := hwt
            have hrv_eq : rv' = rv := by
              rw [hev_eq] at hwi; rw [hmem_eq] at h
              rw [(alg4Step_writeInfo_cases (alg4CfgAt sched t) (sched[t]'ht) hwi).1] at h; exact Option.some.inj h
            subst hrv_eq; exact ⟨t, ht, line, Nat.lt_succ_self t, hwi, fun s _ _ _ => by omega⟩
          · have hsame : (alg4CfgAt sched (t + 1)).mem k = (alg4CfgAt sched t).mem k :=
              hmem_eq ▸ alg4Step_mem_of_not_write _ _ k fun l' rv' heq => hwt ⟨l', rv', by rw [hev_eq]; exact heq⟩
            obtain ⟨w, hw, line, _, hwi, hlast⟩ := ih k rv (hsame ▸ h)
            refine ⟨w, hw, line, by omega, hwi, fun s hs hs1 hs2 l' rv' hEq => ?_⟩
            by_cases hst : s = t
            · subst hst; exact hwt ⟨l', rv', hEq⟩
            · exact hlast s hs hs1 (by omega) l' rv' hEq
        · obtain ⟨w, hw, line, _, hwi, hlast⟩ := ih k rv (by rwa [alg4CfgAt_succ_of_ge sched (by omega)] at h)
          exact ⟨w, hw, line, by omega, hwi, fun s hs hs1 hs2 => hlast s hs hs1 (by omega)⟩
  have hlocalR_origin : ∀ t p k rv, ((alg4CfgAt sched t).proc p).localR k = some rv →
      ∃ s < t, (alg4CfgAt sched s).mem k = some rv := by
    intro t; induction t with
    | zero => intro p k rv h; simp [alg4CfgAt, alg4Run, alg4InitCfg] at h
    | succ t ih =>
        intro p k rv h
        have hlift : ∀ {q}, ((alg4CfgAt sched t).proc q).localR k = some rv →
            ∃ s < t + 1, (alg4CfgAt sched s).mem k = some rv := fun hq => by
          obtain ⟨s, _, hs⟩ := ih _ k rv hq; exact ⟨s, by omega, hs⟩
        by_cases ht : t < sched.length
        · rw [alg4CfgAt_succ sched t ht] at h
          by_cases hqp : p = sched[t]'ht
          · subst hqp; unfold alg4Step at h
            cases hst : (alg4CfgAt sched t).proc (sched[t]'ht) with
            | mk pc myrnd localR =>
                simp only [hst] at h; cases pc with
                | whileRead j =>
                    cases hv : (alg4CfgAt sched t).mem j with
                    | some rv' =>
                        simp only [hv, ↓reduceIte] at h
                        by_cases hkj : k = j
                        · subst hkj; simp only [↓reduceIte, Option.some.injEq] at h; subst h; exact ⟨t, by omega, hv⟩
                        · simp only [hkj, ↓reduceIte] at h; exact hlift (by rw [hst]; exact h)
                    | none => simp only [hv, ↓reduceIte] at h; exact hlift (by rw [hst]; exact h)
                | scan => simp only [↓reduceIte] at h; exact ⟨t, Nat.lt_succ_self t, h⟩
                | afterScan =>
                    cases hlr : localR (myrnd + 1) <;> simp only [hlr, ↓reduceIte] at h <;>
                      exact hlift (by rw [hst]; exact h)
                | done _ => exact hlift h
                | _ => simp only [↓reduceIte] at h; exact hlift (by rw [hst]; exact h)
          · rw [alg4Step_proc_of_ne _ hqp] at h; exact hlift h
        · rw [alg4CfgAt_succ_of_ge sched (by omega)] at h; exact hlift h
  have hafterScan_origin : ∀ t p, ((alg4CfgAt sched t).proc p).pc = .afterScan →
      ∃ (s : ℕ) (hs : s < sched.length), s < t ∧
        ((alg4Trace sched)[s]'(by simpa [alg4Trace, alg4Run_length] using hs)).proc = p ∧
        ((alg4Trace sched)[s]'(by simpa [alg4Trace, alg4Run_length] using hs)).isScan = true ∧
        ((alg4Trace sched)[s]'(by simpa [alg4Trace, alg4Run_length] using hs)).myrnd =
          ((alg4CfgAt sched t).proc p).myrnd ∧
        ((alg4CfgAt sched t).proc p).localR = (alg4CfgAt sched s).mem := by
    intro t; induction t with
    | zero => intro p h; simp [alg4CfgAt, alg4Run, alg4InitCfg] at h
    | succ t ih =>
        intro p h; by_cases ht : t < sched.length
        · rw [alg4CfgAt_succ sched t ht] at h
          by_cases hqp : p = sched[t]'ht
          · subst hqp; unfold alg4Step at h
            cases hst : (alg4CfgAt sched t).proc (sched[t]'ht) with
            | mk pc myrnd localR =>
                simp only [hst] at h; cases pc with
                | scan =>
                    refine ⟨t, ht, Nat.lt_succ_self t, alg4Trace_proc_eq sched t ht, ?_, ?_, ?_⟩
                    · rw [alg4Trace_getElem sched t ht]; unfold alg4Step; simp [hst, Alg4Event.isScan]
                    · rw [alg4Trace_getElem sched t ht, alg4CfgAt_succ sched t ht]; unfold alg4Step; simp [hst]
                    · rw [alg4CfgAt_succ sched t ht]; unfold alg4Step; simp [hst]
                | whileRead j => cases hv : (alg4CfgAt sched t).mem j with
                    | some _ => simp [hv] at h | none => simp only [hv, ↓reduceIte] at h; split_ifs at h
                | forCheckNext _ => cases hv : (alg4CfgAt sched t).mem (myrnd + 1) <;> simp [hv] at h
                | forCheckSeq _ => simp only [↓reduceIte] at h; split_ifs at h
                | forCheckRnd _ | forWrite11 _ => simp only [↓reduceIte, alg4NextFor] at h; split_ifs at h
                | afterScan => cases hlr : localR (myrnd + 1) <;> simp [hlr] at h
                | forWrite8 _ => simp at h
                | done _ => simp [hst] at h
          · rw [alg4Step_proc_of_ne _ hqp] at h; obtain ⟨s, hs, _, hp, hsc, hmy, hlr⟩ := ih p h
            rw [alg4CfgAt_succ sched t ht, alg4Step_proc_of_ne _ hqp]; exact ⟨s, hs, by omega, hp, hsc, hmy, hlr⟩
        · rw [alg4CfgAt_succ_of_ge sched (by omega)] at h ⊢
          obtain ⟨s, hs, _, hp, hsc, hmy, hlr⟩ := ih p h; exact ⟨s, hs, by omega, hp, hsc, hmy, hlr⟩
  refine ⟨hval_origin, hlocalR_origin, fun w hw k rv hwi => ?_⟩
  rw [alg4Trace_getElem sched w hw] at hwi
  rcases (alg4Step_writeInfo_cases (alg4CfgAt sched w) (sched[w]'hw) hwi).2 with
    ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, hpc, hlr, hk, hrv⟩
  · cases h1
  · cases h1
  · subst hrv; subst hk
    obtain ⟨s, hs, hsw, hsp, hsc, hsmy, hslr⟩ := hafterScan_origin w (sched[w]'hw) hpc
    have hp_eq : sched[s]'hs = sched[w]'hw := by rw [← alg4Trace_proc_eq sched s hs]; exact hsp
    have hsc_pc := alg4Trace_isScan_pc sched hs hsc
    rw [hp_eq] at hsc_pc
    have hmy_s : ((alg4CfgAt sched s).proc (sched[w]'hw)).myrnd =
        ((alg4CfgAt sched w).proc (sched[w]'hw)).myrnd := hsc_pc.2.trans hsmy
    refine ⟨s, hs, hsw, hsp, hsc, by simpa using hsmy, by rw [← hslr]; exact hlr, fun j hj1 hjk => ?_⟩
    have hpc_s := (hinv s).pc_ok (sched[w]'hw); dsimp only at hpc_s
    rw [hsc_pc.1, hmy_s] at hpc_s; rw [hslr]
    exact alg4BuildSeq_getElem? (alg4CfgAt sched s).mem _ _ hj1 (by omega) (hpc_s j hj1 (by omega))

/-- **Claim 6.6(a) (First Write to `R[i]` While `R[i + 1] = ⊥` Is at Line 15):**
If step `w` writes to `R[i]` while `R[i + 1] = ⊥`, then `w` is a Line-15 write (so `myrnd = i - 1`). -/
theorem claim_6_6_a {M : ℕ} (sched : List (Fin M)) {w : ℕ} (hw : w < sched.length)
    {line : Alg4WriteLine} {i : ℕ} {rv : Alg4RegVal M}
    (hwi : ((alg4Trace sched)[w]'(by simpa [alg4Trace, alg4Run_length] using hw)).writeInfo =
      some (line, i, rv))
    (hnext_none : (alg4CfgAt sched w).mem (i + 1) = none) :
    line = .line15 ∧ ((alg4CfgAt sched w).proc (sched[w]'hw)).myrnd + 1 = i := by
  have hpc := ((claim_6_1_acd sched).1 w).pc_ok (sched[w]'hw); dsimp only at hpc
  rw [alg4Trace_getElem sched w hw] at hwi
  rcases (alg4Step_writeInfo_cases (alg4CfgAt sched w) (sched[w]'hw) hwi).2 with
    ⟨_, hst, _⟩ | ⟨_, hst, _⟩ | ⟨hl, _, _, hk, _⟩
  · rw [hst] at hpc; have hs := hpc.2.2.2.1 (i + 1) (by omega) (by omega); rw [hnext_none] at hs; simp at hs
  · rw [hst] at hpc; have hs := hpc.2.2.2.1 (i + 1) (by omega) (by omega); rw [hnext_none] at hs; simp at hs
  · exact ⟨hl, hk.symm⟩

/-- Helper: whenever process `q` is at `.forCheckSeq j` at time `t`, there was an earlier step
`t₆ < t` where `R[myrnd_q + 1] = none` and `q`'s `localR` was identical to its `localR` at `t`. -/
theorem alg4_forCheckSeq_has_checkNext {M : ℕ} (sched : List (Fin M)) (t : ℕ) (q : Fin M) (j : ℕ)
    (hpc : ((alg4CfgAt sched t).proc q).pc = .forCheckSeq j) :
    ∃ t₆ < t,
      (alg4CfgAt sched t₆).mem (((alg4CfgAt sched t).proc q).myrnd + 1) = none ∧
      ((alg4CfgAt sched t₆).proc q).localR = ((alg4CfgAt sched t).proc q).localR := by
  induction t with
  | zero => simp [alg4CfgAt, alg4Run, alg4InitCfg] at hpc
  | succ t ih =>
      by_cases ht : t < sched.length
      · rw [alg4CfgAt_succ sched t ht] at hpc
        by_cases hqq : q = sched[t]'ht
        · subst hqq; unfold alg4Step at hpc
          cases hst : (alg4CfgAt sched t).proc (sched[t]'ht) with
          | mk pc myrnd localR =>
              simp only [hst] at hpc; cases pc with
              | forCheckNext _ => cases hv : (alg4CfgAt sched t).mem (myrnd + 1) with
                  | none =>
                      refine ⟨t, Nat.lt_succ_self t, ?_, ?_⟩ <;>
                        (rw [alg4CfgAt_succ sched t ht]; unfold alg4Step; simp [hst, hv])
                  | some _ => simp [hv] at hpc
              | whileRead k => cases hv : (alg4CfgAt sched t).mem k with
                  | some _ => simp [hv] at hpc | none => simp only [hv, ↓reduceIte] at hpc; split_ifs at hpc
              | forCheckSeq _ => simp only [↓reduceIte] at hpc; split_ifs at hpc
              | forCheckRnd _ | forWrite11 _ => simp only [↓reduceIte, alg4NextFor] at hpc; split_ifs at hpc
              | afterScan => cases hlr : localR (myrnd + 1) <;> simp [hlr] at hpc
              | forWrite8 _ | scan => simp at hpc
              | done _ => simp [hst] at hpc
        · rw [alg4Step_proc_of_ne _ hqq] at hpc; obtain ⟨t₆, _, hnone, hlr⟩ := ih hpc
          rw [alg4CfgAt_succ sched t ht, alg4Step_proc_of_ne _ hqq]; exact ⟨t₆, by omega, hnone, hlr⟩
      · rw [alg4CfgAt_succ_of_ge sched (by omega)] at hpc ⊢
        obtain ⟨t₆, _, hnone, hlr⟩ := ih hpc; exact ⟨t₆, by omega, hnone, hlr⟩

-- Helper: whenever `q` is at `.forCheckSeq j` at step `t₇`, its `localR myrnd = some rv_my` came from
-- a Line-15 write `w_my < t₇` preceded by a `scan` `s < w_my` with `mem s myrnd = none` and exact `seq`!
private theorem alg4_forCheckSeq_myrnd_line15_scan {M : ℕ} (sched : List (Fin M)) {t₇ j : ℕ}
    (ht₇ : t₇ < sched.length) (hpc₇ : ((alg4CfgAt sched t₇).proc (sched[t₇]'ht₇)).pc = .forCheckSeq j) :
    let q := sched[t₇]'ht₇; let r := ((alg4CfgAt sched t₇).proc q).myrnd
    ∃ (rv_my : Alg4RegVal M) (w_my : ℕ) (hw_my : w_my < sched.length) (s : ℕ) (hs : s < sched.length),
      ((alg4CfgAt sched t₇).proc q).localR r = some rv_my ∧ s < w_my ∧ w_my < t₇ ∧
      ((alg4Trace sched)[w_my]'(by rw [alg4Trace_length]; exact hw_my)).writeInfo = some (.line15, r, rv_my) ∧
      ((alg4Trace sched)[s]'(by rw [alg4Trace_length]; exact hs)).isScan = true ∧
      ((alg4Trace sched)[s]'(by rw [alg4Trace_length]; exact hs)).myrnd = r - 1 ∧
      (alg4CfgAt sched s).mem r = none ∧
      (∀ k, 1 ≤ k → k < r → rv_my.seq[k - 1]? = ((alg4CfgAt sched s).mem k).map Alg4RegVal.lastId) := by
  let q := sched[t₇]'ht₇; let r := ((alg4CfgAt sched t₇).proc q).myrnd
  have hinv := (claim_6_1_acd sched).1; have hmono := (claim_6_1_acd sched).2; have hprops := alg4TraceProps_holds sched
  have hq_ok := (hinv t₇).pc_ok q; dsimp only at hq_ok; rw [hpc₇] at hq_ok
  obtain ⟨t₆, ht₆_lt, hnext_none, hlr_eq⟩ := alg4_forCheckSeq_has_checkNext sched t₇ q j hpc₇
  cases hlr_r : ((alg4CfgAt sched t₇).proc q).localR r with
  | none => have := hq_ok.2.2.2.2; rw [hlr_r] at this; simp at this
  | some rv_my =>
      obtain ⟨t_read, ht_read_lt, hmem_read⟩ := hprops.localR_origin t₆ q r rv_my (by rw [hlr_eq]; exact hlr_r)
      obtain ⟨w_my, hw_my, l_my, hw_my_lt, hwi_my, _⟩ := hprops.val_origin t_read r rv_my hmem_read
      have hnext_at_wmy : (alg4CfgAt sched w_my).mem (r + 1) = none := by
        cases h : (alg4CfgAt sched w_my).mem (r + 1) with
        | none => rfl
        | some _ => have hs := hmono w_my t₆ (r + 1) (by omega) (by simp [h]); rw [hnext_none] at hs; simp at hs
      have hl15 : l_my = .line15 := (claim_6_6_a sched hw_my hwi_my hnext_at_wmy).1; subst hl15
      obtain ⟨s, hs, hsw, _, hsc_s, hsmy_s, hmem_s_r, hseq_s⟩ := hprops.line15_scan w_my hw_my r rv_my hwi_my
      exact ⟨rv_my, w_my, hw_my, s, hs, hlr_r, hsw, by omega, hwi_my, hsc_s, hsmy_s, hmem_s_r, hseq_s⟩

/-- **Claim 6.3 (HelmiHPW11 Section 6):** If step `w < t₇` writes `rv_w` to `R[j]` with
`rv_w.rnd ≥ myrnd_q`, and invocation `q` reaches Line 7 (`forCheckSeq j`) at step `t₇`, then `q`'s
Line-7 check MUST FAIL (`matched = false`)! (Equivalently, if `q` begins iteration `j` after `w`,
`q` fails iteration `j` at Line 6 or Line 7.) -/
theorem claim_6_3 {M : ℕ} (sched : List (Fin M)) {w t₇ : ℕ}
    (hw : w < sched.length) (ht₇ : t₇ < sched.length) (hwlt : w < t₇)
    {line_w : Alg4WriteLine} {j : ℕ} {rv_w : Alg4RegVal M}
    (hwi : ((alg4Trace sched)[w]'(by simpa [alg4Trace, alg4Run_length] using hw)).writeInfo =
      some (line_w, j, rv_w))
    (hpc₇ : ((alg4CfgAt sched t₇).proc (sched[t₇]'ht₇)).pc = .forCheckSeq j)
    (hrnd_ge : ((alg4CfgAt sched t₇).proc (sched[t₇]'ht₇)).myrnd ≤ rv_w.rnd) :
    match ((alg4Trace sched)[t₇]'(by simpa [alg4Trace, alg4Run_length] using ht₇)).kind with
    | .forCheckSeq _ _ matched => matched = false
    | _ => False := by
  have hinv := (claim_6_1_acd sched).1; have hmono := (claim_6_1_acd sched).2; have hprops := alg4TraceProps_holds sched
  have hq_ok := (hinv t₇).pc_ok (sched[t₇]'ht₇); dsimp only at hq_ok; rw [hpc₇] at hq_ok
  obtain ⟨rv_my, _, _, s, hs, hlr_r, _, _, _, _, _, hmem_s_r, hseq_s⟩ :=
    alg4_forCheckSeq_myrnd_line15_scan sched ht₇ hpc₇
  rw [alg4Trace_getElem sched t₇ ht₇]; unfold alg4Step; simp only [hpc₇, hlr_r, decide_eq_false_iff_not, not_and]
  intro hmatch hsome_exp
  let r := ((alg4CfgAt sched t₇).proc (sched[t₇]'ht₇)).myrnd
  have hmem_w_r : ((alg4CfgAt sched w).mem r).isSome := by
    have hwi' := hwi; rw [alg4Trace_getElem sched w hw] at hwi'
    have hpc_w := (hinv w).pc_ok (sched[w]'hw); dsimp only at hpc_w
    rcases (alg4Step_writeInfo_cases (alg4CfgAt sched w) (sched[w]'hw) hwi').2 with
      ⟨_, hst, hrv⟩ | ⟨_, hst, hrv⟩ | ⟨_, _, _, _, hrv⟩
    · subst hrv; rw [hst] at hpc_w; exact hpc_w.2.2.2.1 r (by omega) hrnd_ge
    · subst hrv; rw [hst] at hpc_w; exact hpc_w.2.2.2.1 r (by omega) hrnd_ge
    · subst hrv; have := hq_ok.2.1; dsimp only [r] at this hrnd_ge; omega
  have hs_lt_w : s < w := by
    by_contra hge; have hs' := hmono w s r (by omega) hmem_w_r; rw [hmem_s_r] at hs'; simp at hs'
  rw [hseq_s j hq_ok.1 hq_ok.2.1] at hmatch hsome_exp
  cases hms : (alg4CfgAt sched s).mem j with
  | none => simp [hms] at hsome_exp
  | some rv_s =>
      cases hm7 : (alg4CfgAt sched t₇).mem j with
      | none => simp [hms, hm7] at hmatch
      | some rv_7 =>
          simp only [hms, hm7, Option.map_some, Option.some.injEq] at hmatch
          obtain ⟨w_s, hw_s, _, _, hwi_s, _⟩ := hprops.val_origin s j rv_s hms
          obtain ⟨w_7, hw_7, _, _, hwi_7, hlast_7⟩ := hprops.val_origin t₇ j rv_7 hm7
          have hw_le_w7 : w ≤ w_7 := by by_contra hlt; exact hlast_7 w hw (by omega) hwlt line_w rv_w hwi
          exact claim_6_1_b_unique_lastId sched hw_s hw_7 (by omega) hwi_s hwi_7 hmatch

/-- Unified inductive invariant tracking that before reaching iteration `k` (or `.scan` or
`.done (r, turn)` with `1 ≤ turn < r`), for every `1 ≤ j < bound` there has already been a write
`w < t` to `R[j]` with written `rnd ≥ r`. Used in BOTH `Lemma 6.4` and `Claim 6.13`! -/
theorem alg4_has_written_up_to {M : ℕ} (sched : List (Fin M)) (p : Fin M) (t : ℕ) :
    let st := (alg4CfgAt sched t).proc p
    let bound := match st.pc with
      | .whileRead _ => 0
      | .forCheckNext k | .forCheckSeq k | .forWrite8 k | .forCheckRnd k | .forWrite11 k => k
      | .scan | .afterScan => st.myrnd
      | .done ts => if ts.1 = st.myrnd ∧ 1 ≤ ts.2 then ts.2 + 1 else 0
    ∀ j, 1 ≤ j → j < bound →
      ∃ (w : ℕ) (hw : w < sched.length) (line : Alg4WriteLine) (rv : Alg4RegVal M),
        w < t ∧
        ((alg4Trace sched)[w]'(by rw [alg4Trace_length]; exact hw)).writeInfo = some (line, j, rv) ∧
        st.myrnd ≤ rv.rnd := by
  have hinv := (claim_6_1_acd sched).1; have hprops := alg4TraceProps_holds sched
  induction t with
  | zero => dsimp only; intro j _ hjb; simp [alg4CfgAt, alg4Run, alg4InitCfg] at hjb
  | succ t ih =>
      dsimp only; intro j hj1 hjb
      have hfwd : ∀ (b' : ℕ), b' = (match ((alg4CfgAt sched t).proc p).pc with
          | .whileRead _ => 0 | .forCheckNext k | .forCheckSeq k | .forWrite8 k | .forCheckRnd k | .forWrite11 k => k
          | .scan | .afterScan => ((alg4CfgAt sched t).proc p).myrnd
          | .done ts => if ts.1 = ((alg4CfgAt sched t).proc p).myrnd ∧ 1 ≤ ts.2 then ts.2 + 1 else 0) →
          j < b' → ∃ (w : ℕ) (hw : w < sched.length) (l : Alg4WriteLine) (rv : Alg4RegVal M),
            w < t + 1 ∧ ((alg4Trace sched)[w]'(by rw [alg4Trace_length]; exact hw)).writeInfo = some (l, j, rv) ∧
            ((alg4CfgAt sched t).proc p).myrnd ≤ rv.rnd := fun b' heq hlt => by
        obtain ⟨w, hw, l, rv, _, hwi, hr⟩ := ih j hj1 (heq ▸ hlt); exact ⟨w, hw, l, rv, by omega, hwi, hr⟩
      by_cases ht : t < sched.length
      · by_cases hpp : p = sched[t]'ht
        · subst hpp
          have hpc_ok := (hinv t).pc_ok (sched[t]'ht); dsimp only at hpc_ok hjb ⊢
          rw [alg4CfgAt_succ sched t ht] at hjb ⊢
          cases hst : (alg4CfgAt sched t).proc (sched[t]'ht) with
          | mk pc myrnd localR =>
              unfold alg4Step at hjb ⊢; simp only [hst] at hpc_ok hjb hfwd ⊢
              cases pc with
              | whileRead k => cases hv : (alg4CfgAt sched t).mem k with
                  | some _ => simp [hv] at hjb
                  | none => simp only [hv, ↓reduceIte] at hjb ⊢; split_ifs at hjb <;> dsimp only at hjb <;> omega
              | forCheckNext k => cases hv : (alg4CfgAt sched t).mem (myrnd + 1) with
                  | none => simp only [hv, ↓reduceIte] at hjb ⊢; exact hfwd k rfl hjb
                  | some _ => simp [hv] at hjb
              | forCheckSeq k =>
                  simp only [↓reduceIte] at hjb ⊢
                  exact hfwd k rfl (by split_ifs at hjb <;> exact hjb)
              | forWrite8 k =>
                  simp only [↓reduceIte] at hjb ⊢
                  rcases lt_or_eq_of_le (by simp [hpc_ok.1] at hjb; omega : j ≤ k) with hlt | rfl
                  · exact hfwd k rfl hlt
                  · refine ⟨t, ht, .line8, ⟨[sched[t]'ht], sched[t]'ht, myrnd⟩, Nat.lt_succ_self t, ?_, le_rfl⟩
                    rw [alg4Trace_getElem sched t ht]; unfold alg4Step; simp [hst, Alg4Event.writeInfo]
              | forCheckRnd k =>
                  simp only [↓reduceIte, alg4NextFor] at hjb ⊢
                  cases hv : (alg4CfgAt sched t).mem k with
                  | none => have hs := hpc_ok.2.2.2.1 k hpc_ok.1 (le_of_lt hpc_ok.2.1); rw [hv] at hs; simp at hs
                  | some rv =>
                      by_cases hrlt : rv.rnd < myrnd
                      · simp only [hv, hrlt, decide_true, ↓reduceIte] at hjb; exact hfwd k rfl hjb
                      · simp only [hv, hrlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hjb
                        have hle : j ≤ k := by split_ifs at hjb <;> dsimp only at hjb <;> omega
                        rcases lt_or_eq_of_le hle with hlt | rfl
                        · exact hfwd k rfl hlt
                        · obtain ⟨w, hw, l, _, hwi, _⟩ := hprops.val_origin t j rv hv
                          exact ⟨w, hw, l, rv, by omega, hwi, by omega⟩
              | forWrite11 k =>
                  simp only [↓reduceIte, alg4NextFor] at hjb ⊢
                  have hle : j ≤ k := by split_ifs at hjb <;> dsimp only at hjb <;> omega
                  rcases lt_or_eq_of_le hle with hlt | rfl
                  · exact hfwd k rfl hlt
                  · refine ⟨t, ht, .line11, ⟨[sched[t]'ht], sched[t]'ht, myrnd⟩, Nat.lt_succ_self t, ?_, le_rfl⟩
                    rw [alg4Trace_getElem sched t ht]; unfold alg4Step; simp [hst, Alg4Event.writeInfo]
              | scan => simp only [↓reduceIte] at hjb ⊢; exact hfwd myrnd rfl hjb
              | afterScan => cases hlr : localR (myrnd + 1) <;> simp [hlr] at hjb
              | done _ => dsimp only at hjb ⊢; simp only [hst] at hjb ⊢; exact hfwd _ rfl hjb
        · rw [alg4CfgAt_succ sched t ht, alg4Step_proc_of_ne _ hpp] at hjb ⊢; exact hfwd _ rfl hjb
      · rw [alg4CfgAt_succ_of_ge sched (by omega)] at hjb ⊢; exact hfwd _ rfl hjb

/-- Helper: if process `q` reaches `.forWrite8 j` or `.done (myrnd, j)` (`1 ≤ j`) at time `t`,
then `q` previously passed `.forCheckSeq j` (`matched = true`) at some step `t₇ < t` with the
same `myrnd`! -/
theorem alg4_line8_has_matched_checkSeq {M : ℕ} (sched : List (Fin M)) (q : Fin M) (r j : ℕ)
    (hj1 : 1 ≤ j) (t : ℕ)
    (hreach : (((alg4CfgAt sched t).proc q).pc = .forWrite8 j ∨
        ((alg4CfgAt sched t).proc q).pc = .done (r, j)) ∧
      ((alg4CfgAt sched t).proc q).myrnd = r) :
    ∃ (t₇ : ℕ) (ht₇ : t₇ < sched.length),
      t₇ < t ∧ sched[t₇]'ht₇ = q ∧ ((alg4CfgAt sched t₇).proc q).pc = .forCheckSeq j ∧
      ((alg4CfgAt sched t₇).proc q).myrnd = r ∧
      match ((alg4Trace sched)[t₇]'(by rw [alg4Trace_length]; exact ht₇)).kind with
      | .forCheckSeq _ _ matched => matched = true | _ => False := by
  induction t with
  | zero => rcases hreach.1 with h | h <;> simp [alg4CfgAt, alg4Run, alg4InitCfg] at h
  | succ t ih =>
      have hfwd : ((((alg4CfgAt sched t).proc q).pc = .forWrite8 j ∨
            ((alg4CfgAt sched t).proc q).pc = .done (r, j)) ∧ ((alg4CfgAt sched t).proc q).myrnd = r) →
          ∃ (t₇ : ℕ) (ht₇ : t₇ < sched.length), t₇ < t + 1 ∧ sched[t₇]'ht₇ = q ∧
            ((alg4CfgAt sched t₇).proc q).pc = .forCheckSeq j ∧ ((alg4CfgAt sched t₇).proc q).myrnd = r ∧
            match ((alg4Trace sched)[t₇]'(by rw [alg4Trace_length]; exact ht₇)).kind with
            | .forCheckSeq _ _ matched => matched = true | _ => False := fun h => by
        obtain ⟨t₇, ht₇, _, hq7, hpc7, hmy7, hm7⟩ := ih h; exact ⟨t₇, ht₇, by omega, hq7, hpc7, hmy7, hm7⟩
      by_cases ht : t < sched.length
      · by_cases hqq : q = sched[t]'ht
        · subst hqq; rw [alg4CfgAt_succ sched t ht] at hreach
          rcases hreach with ⟨h1, hmy⟩; unfold alg4Step at h1 hmy
          cases hst : (alg4CfgAt sched t).proc (sched[t]'ht) with
          | mk pc myrnd localR =>
              simp only [hst] at h1 hmy; cases pc with
              | forCheckSeq k =>
                  simp only [↓reduceIte] at h1 hmy
                  by_cases hm : decide ((match localR myrnd with
                      | some rv => rv.seq[k - 1]? | none => none) =
                      ((alg4CfgAt sched t).mem k).map Alg4RegVal.lastId ∧
                      (match localR myrnd with | some rv => rv.seq[k - 1]? | none => none).isSome) = true
                  · simp only [hm, ↓reduceIte, Alg4PC.forWrite8.injEq, reduceCtorEq, or_false] at h1; subst h1
                    refine ⟨t, ht, Nat.lt_succ_self t, rfl, by simp [hst], by simp [hst, hmy], ?_⟩
                    rw [alg4Trace_getElem sched t ht]; unfold alg4Step; simp [hst, hm]
                  · simp only [hm, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, or_self] at h1
              | forWrite8 k =>
                  simp only [↓reduceIte, reduceCtorEq, Alg4PC.done.injEq, Prod.mk.injEq, false_or] at h1 hmy
                  rcases h1 with ⟨_, rfl⟩; exact hfwd ⟨Or.inl (by simp [hst]), by simp [hst, hmy]⟩
              | done _ => exact hfwd ⟨h1, hmy⟩
              | whileRead k => cases hv : (alg4CfgAt sched t).mem k with
                  | some _ => simp [hv] at h1 | none => simp only [hv, ↓reduceIte] at h1; split_ifs at h1 <;> simp at h1
              | forCheckNext _ => cases hv : (alg4CfgAt sched t).mem (myrnd + 1) with
                  | none => simp [hv] at h1 | some _ => simp [hv] at h1; omega
              | forCheckRnd _ | forWrite11 _ =>
                  simp only [↓reduceIte, alg4NextFor] at h1; split_ifs at h1 <;> simp at h1
              | scan => simp at h1
              | afterScan => cases hlr : localR (myrnd + 1) <;> simp [hlr] at h1 <;> omega
        · rw [alg4CfgAt_succ sched t ht, alg4Step_proc_of_ne _ hqq] at hreach; exact hfwd hreach
      · rw [alg4CfgAt_succ_of_ge sched (by omega)] at hreach; exact hfwd hreach

/-- **Lemma 6.4 (Happens-Before Correctness of Algorithms 3 & 4):**
For every execution `sched₁ ++ sched₂` of Algorithm 4 (with any number of invocations `M`), if
invocation `p` has already completed returning `(rnd_p, turn_p)` at the end of `sched₁` while
invocation `q` has NOT YET STARTED (`pc = .whileRead 1`), and `q` subsequently completes
returning `(rnd_q, turn_q)` at the end of `sched₁ ++ sched₂`, then
`alg3Compare (rnd_p, turn_p) (rnd_q, turn_q) = true` and
`alg3Compare (rnd_q, turn_q) (rnd_p, turn_p) = false`! -/
theorem lemma_6_4_alg4_happens_before {M : ℕ} (sched₁ sched₂ : List (Fin M))
    (p q : Fin M) (ts_p ts_q : ℕ × ℕ)
    (hp_done : ((alg4CfgAt (sched₁ ++ sched₂) sched₁.length).proc p).pc = .done ts_p)
    (hq_idle : ((alg4CfgAt (sched₁ ++ sched₂) sched₁.length).proc q).pc = .whileRead 1)
    (hq_done : ((alg4CfgAt (sched₁ ++ sched₂) (sched₁.length + sched₂.length)).proc q).pc = .done ts_q) :
    alg3Compare ts_p ts_q = true ∧ alg3Compare ts_q ts_p = false := by
  let sched := sched₁ ++ sched₂; let t₀ := sched₁.length; let t₁ := sched₁.length + sched₂.length
  change ((alg4CfgAt sched t₀).proc p).pc = .done ts_p at hp_done
  change ((alg4CfgAt sched t₀).proc q).pc = .whileRead 1 at hq_idle
  change ((alg4CfgAt sched t₁).proc q).pc = .done ts_q at hq_done
  have hinv := (claim_6_1_acd sched).1; have hmono := (claim_6_1_acd sched).2
  have hp_pc := (hinv t₀).pc_ok p; dsimp only at hp_pc; rw [hp_done] at hp_pc
  have hR_nonnone : ∀ t, t₀ ≤ t → ∀ k, 1 ≤ k → k ≤ ts_p.1 → ((alg4CfgAt sched t).mem k).isSome :=
    fun t ht k hk1 hkp => hmono t₀ t k ht ((hinv t₀).prefix_nonnone ts_p.1 hp_pc.2.1 k hk1 hkp)
  have hq_myrnd_ge : ts_p.1 ≤ ((alg4CfgAt sched t₁).proc q).myrnd := by
    have haux : ∀ t, t₀ ≤ t →
        (∃ j, ((alg4CfgAt sched t).proc q).pc = .whileRead j) ∨ ts_p.1 ≤ ((alg4CfgAt sched t).proc q).myrnd := by
      intro t ht; induction ht with
      | refl => exact Or.inl ⟨1, hq_idle⟩
      | @step t hle ih =>
          by_cases hlt : t < sched.length
          · rw [alg4CfgAt_succ sched t hlt]; by_cases hqq : q = sched[t]'hlt
            · subst hqq; cases hpcq : ((alg4CfgAt sched t).proc (sched[t]'hlt)).pc with
              | whileRead j =>
                  unfold alg4Step; simp only [hpcq]; cases hv : (alg4CfgAt sched t).mem j with
                  | some _ => exact Or.inl ⟨j + 1, by simp⟩
                  | none =>
                      right; have hj1 : 1 ≤ j := by
                        have := (hinv t).pc_ok (sched[t]'hlt); simp only [hpcq] at this; exact this.1
                      have hj_gt : ts_p.1 < j := by
                        by_contra hle'; have hs := hR_nonnone t hle j hj1 (by omega); rw [hv] at hs; simp at hs
                      simp only [↓reduceIte]; omega
              | _ =>
                  rcases ih with ⟨j, hj⟩ | hge
                  · rw [hpcq] at hj; cases hj
                  · right; rw [(alg4Step_writeProgress_mono (hinv t) (sched[t]'hlt)).1
                      (by rw [hpcq]; intro h; cases h)]; exact hge
            · rw [alg4Step_proc_of_ne _ hqq]; exact ih
          · rw [alg4CfgAt_succ_of_ge sched (by omega)]; exact ih
    rcases haux t₁ (by omega) with ⟨j, hj⟩ | hge
    · rw [hq_done] at hj; cases hj
    · exact hge
  have hq_pc := (hinv t₁).pc_ok q; dsimp only at hq_pc; rw [hq_done] at hq_pc
  suffices hlt : LinPt.lt ts_p ts_q by
    refine ⟨(alg3Compare_eq_true_iff_linPt_lt ts_p ts_q).2 hlt, ?_⟩
    by_contra hnot; have htrue : alg3Compare ts_q ts_p = true := by cases h : alg3Compare ts_q ts_p <;> simp_all
    exact LinPt.not_lt_self ts_p (LinPt.lt_trans hlt ((alg3Compare_eq_true_iff_linPt_lt ts_q ts_p).1 htrue))
  rcases hq_pc.2.2 with ⟨hq_rnd, hq_t1, _⟩ | ⟨hq_rnd, _⟩
  · by_cases hgt : ts_p.1 < ts_q.1
    · exact Or.inl hgt
    · have heq_rnd : ts_p.1 = ts_q.1 := by omega
      rcases hp_pc.2.2 with ⟨hp_rnd, hp_t1, _⟩ | ⟨_, _⟩
      · right; refine ⟨heq_rnd, ?_⟩; by_contra hle_turn
        obtain ⟨w, hw, _, rv_w, hw_lt_t0, hwi_w, hrnd_w⟩ := alg4_has_written_up_to sched p t₀ ts_q.2 hq_t1
          (by rw [hp_done]; simp only [hp_rnd, hp_t1, and_self, ↓reduceIte]; omega)
        obtain ⟨t₇, ht₇, _, hq7, hpc7, hmy7, hm7⟩ :=
          alg4_line8_has_matched_checkSeq sched q ts_q.1 ts_q.2 hq_t1 t₁ ⟨Or.inr hq_done, hq_rnd.symm⟩
        have ht0_le_t7 : t₀ ≤ t₇ := by
          by_contra hlt7; have hle_wp := alg4_writeProgress_mono sched q (show t₇ ≤ t₀ by omega)
          simp only [Alg4ProcState.writeProgress, hpc7, hq_idle] at hle_wp; omega
        have hfalse := claim_6_3 sched hw ht₇ (by omega) hwi_w (by rw [hq7]; exact hpc7) (by rw [hq7, hmy7]; omega)
        cases hk : ((alg4Trace sched)[t₇]'(by simpa [alg4Trace, alg4Run_length] using ht₇)).kind <;>
          simp [hk] at hm7 hfalse
        rw [hm7] at hfalse; cases hfalse
      · exact Or.inr ⟨heq_rnd, by omega⟩
  · exact Or.inl (by omega)

/-! ### Phase Structure, `Claims 6.6–6.13`, `Lemma 6.5`, `Lemma 6.14`, and `Theorem 1.3` -/

/-- Exact specification of `alg4PhaseStart sched ϕ` for `ϕ ≥ 1`: it returns the unique earliest
step index `s < sched.length` where a `scan` event occurs with `myrnd = ϕ - 1`. -/
theorem alg4PhaseStart_eq_some_iff {M : ℕ} (sched : List (Fin M)) {ϕ s : ℕ} (hϕ : 1 ≤ ϕ) :
    alg4PhaseStart sched ϕ = some s ↔
      ∃ (hs : s < sched.length),
        ((alg4Trace sched)[s]'(by rw [alg4Trace_length]; exact hs)).isScan = true ∧
        ((alg4Trace sched)[s]'(by rw [alg4Trace_length]; exact hs)).myrnd = ϕ - 1 ∧
        ∀ t (ht : t < sched.length), t < s →
          ¬ (((alg4Trace sched)[t]'(by rw [alg4Trace_length]; exact ht)).isScan = true ∧
             ((alg4Trace sched)[t]'(by rw [alg4Trace_length]; exact ht)).myrnd = ϕ - 1) := by
  have hne : ϕ ≠ 0 := by omega
  unfold alg4PhaseStart; simp only [hne, ↓reduceIte]
  let P : ℕ → Bool := fun t => match (alg4Trace sched)[t]? with
    | some ev => ev.isScan && decide (ev.myrnd = ϕ - 1) | none => false
  have hP_iff : ∀ t, P t = true ↔ ∃ (ht : t < sched.length),
      ((alg4Trace sched)[t]'(by rw [alg4Trace_length]; exact ht)).isScan = true ∧
      ((alg4Trace sched)[t]'(by rw [alg4Trace_length]; exact ht)).myrnd = ϕ - 1 := fun t => by
    by_cases ht : t < sched.length
    · simp only [P, List.getElem?_eq_getElem (by rw [alg4Trace_length]; exact ht), Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun h => ⟨ht, h⟩, fun ⟨_, h⟩ => h⟩
    · have hnone : (alg4Trace sched)[t]? = none := List.getElem?_eq_none (by rw [alg4Trace_length]; omega)
      simp only [P, hnone, Bool.false_eq_true, false_iff]; rintro ⟨h, _⟩; exact ht h
  change (List.range (alg4Trace sched).length).find? P = some s ↔ _
  rw [List.find?_eq_some_iff_append]
  constructor
  · rintro ⟨hPs, l₁, l₂, heq, hnone⟩
    obtain ⟨hs, hsc, hmy⟩ := (hP_iff s).1 hPs
    refine ⟨hs, hsc, hmy, fun t ht hts ⟨htsc, htmy⟩ => ?_⟩
    have hmem : t ∈ l₁ := by
      have hr : t ∈ l₁ ++ s :: l₂ := heq ▸ List.mem_range.2 (by rw [alg4Trace_length]; exact ht)
      rcases List.mem_append.1 hr with h1 | h2
      · exact h1
      · rcases List.mem_cons.1 h2 with rfl | h2'
        · omega
        · obtain ⟨k, hk, hka⟩ := List.getElem_of_mem h2'
          have hlen : l₁.length + 1 + k < (alg4Trace sched).length := by
            have := congrArg List.length heq; simp at this; rw [alg4Trace_length]; omega
          have h1 := congrArg (fun l => l[l₁.length]?) heq
          have h2 := congrArg (fun l => l[l₁.length + 1 + k]?) heq
          rw [List.getElem?_range (by omega), List.getElem?_append_right le_rfl, Nat.sub_self] at h1
          rw [List.getElem?_range hlen, List.getElem?_append_right (by omega),
            show l₁.length + 1 + k - l₁.length = k + 1 by omega] at h2
          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_eq_getElem hk, hka,
            Option.some.injEq] at h1 h2; omega
    have := hnone t hmem; rw [(hP_iff t).2 ⟨ht, htsc, htmy⟩] at this; cases this
  · rintro ⟨hs, hsc, hmy, hmin⟩
    have hslen : s < (alg4Trace sched).length := by rw [alg4Trace_length]; exact hs
    refine ⟨(hP_iff s).2 ⟨hs, hsc, hmy⟩, List.range s,
      (List.range ((alg4Trace sched).length - s - 1)).map (· + (s + 1)), ?_, fun t ht => ?_⟩
    · apply List.ext_getElem
      · simp; omega
      · intro k hk1 hk2; rw [List.getElem_range]
        by_cases hks : k < s
        · rw [List.getElem_append_left (by simp; omega), List.getElem_range]
        · rw [List.getElem_append_right (by simp; omega)]; simp only [List.length_range]
          rcases eq_or_lt_of_le (by omega : s ≤ k) with rfl | hgt
          · simp
          · set d := k - s - 1; have hsub : k - s = d + 1 := by omega
            simp only [hsub, List.getElem_cons_succ, List.getElem_map, List.getElem_range]; omega
    · cases hPt : P t with
      | false => rfl
      | true => obtain ⟨htl, h1, h2⟩ := (hP_iff t).1 hPt; exact False.elim (hmin t htl (List.mem_range.1 ht) ⟨h1, h2⟩)

/-- Existence of a `scan` with `myrnd = ϕ - 1` at step `s` implies `alg4PhaseStart sched ϕ = some s₀`
for some `s₀ ≤ s`. -/
theorem alg4PhaseStart_of_scan {M : ℕ} (sched : List (Fin M)) {ϕ s : ℕ} (hϕ : 1 ≤ ϕ)
    (hs : s < sched.length)
    (hsc : ((alg4Trace sched)[s]'(by rw [alg4Trace_length]; exact hs)).isScan = true)
    (hmy : ((alg4Trace sched)[s]'(by rw [alg4Trace_length]; exact hs)).myrnd = ϕ - 1) :
    ∃ s₀ ≤ s, alg4PhaseStart sched ϕ = some s₀ := by
  induction s using Nat.strong_induction_on with
  | h k ih =>
      by_cases hex : ∃ t < k, ∃ (ht : t < sched.length),
          ((alg4Trace sched)[t]'(by rw [alg4Trace_length]; exact ht)).isScan = true ∧
          ((alg4Trace sched)[t]'(by rw [alg4Trace_length]; exact ht)).myrnd = ϕ - 1
      · obtain ⟨t, htk, ht, ht1, ht2⟩ := hex
        obtain ⟨s₀, hs₀, hps⟩ := ih t htk ht ht1 ht2; exact ⟨s₀, by omega, hps⟩
      · push Not at hex
        exact ⟨k, le_rfl, (alg4PhaseStart_eq_some_iff sched hϕ).2
          ⟨hs, hsc, hmy, fun t ht htk ⟨a, b⟩ => hex t htk ht a b⟩⟩

-- Helper: `foldl max` over `l` is `≥` every element and equals `init` or some member of `l`.
private theorem foldl_max_ge_and_mem (l : List ℕ) (init : ℕ) :
    (init ≤ l.foldl max init) ∧ (∀ x ∈ l, x ≤ l.foldl max init) ∧
    (l.foldl max init = init ∨ l.foldl max init ∈ l) := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
      simp only [List.foldl_cons]; obtain ⟨h1, h2, h3⟩ := ih (max init a)
      refine ⟨le_trans (le_max_left _ _) h1, fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.1 hx with rfl | hxt
        · exact le_trans (le_max_right _ _) h1
        · exact h2 x hxt
      · rcases h3 with heq | hmem
        · rcases max_choice init a with hm | hm
          · left; rw [heq, hm]
          · right; rw [heq, hm]; exact List.mem_cons_self
        · right; exact List.mem_cons_of_mem a hmem

/-- Every step where `R[k] ≠ ⊥` (`1 ≤ k`) is preceded by a `scan` with `myrnd = k - 1`! -/
theorem alg4_nonnone_has_prior_scan {M : ℕ} (sched : List (Fin M)) {t k : ℕ} (hk : 1 ≤ k)
    (hsome : ((alg4CfgAt sched t).mem k).isSome) :
    ∃ (s : ℕ) (hs : s < sched.length), s < t ∧
      ((alg4Trace sched)[s]'(by rw [alg4Trace_length]; exact hs)).isScan = true ∧
      ((alg4Trace sched)[s]'(by rw [alg4Trace_length]; exact hs)).myrnd = k - 1 := by
  have hinv := (claim_6_1_acd sched).1; have hprops := alg4TraceProps_holds sched
  have hfirst : ∀ m, ((alg4CfgAt sched m).mem k).isSome →
      ∃ (w : ℕ) (hw : w < sched.length) (l : Alg4WriteLine) (rv : Alg4RegVal M), w < m ∧
        ((alg4Trace sched)[w]'(by rw [alg4Trace_length]; exact hw)).writeInfo = some (l, k, rv) ∧
        (alg4CfgAt sched w).mem k = none := fun m => by
    induction m using Nat.strong_induction_on with
    | h m ih =>
        intro hm; cases hmk : (alg4CfgAt sched m).mem k with
        | none => simp [hmk] at hm
        | some rv =>
            obtain ⟨w, hw, l, hwm, hwi, _⟩ := hprops.val_origin m k rv hmk
            cases hwk : (alg4CfgAt sched w).mem k with
            | none => exact ⟨w, hw, l, rv, hwm, hwi, hwk⟩
            | some _ =>
                obtain ⟨w', hw', l', rv'', _, hwi', hnone'⟩ := ih w hwm (by simp [hwk])
                exact ⟨w', hw', l', rv'', by omega, hwi', hnone'⟩
  obtain ⟨w, hw, l, rv, hwt, hwi, hnone_k⟩ := hfirst t hsome
  have hnone_k1 : (alg4CfgAt sched w).mem (k + 1) = none := by
    cases h : (alg4CfgAt sched w).mem (k + 1) with
    | none => rfl
    | some _ => have hs := (hinv w).prefix_nonnone (k + 1) (by simp [h]) k hk (by omega); rw [hnone_k] at hs; simp at hs
  have hl15 := (claim_6_6_a sched hw hwi hnone_k1).1; subst hl15
  obtain ⟨s, hs, _, _, hsc, hsmy, _, _⟩ := hprops.line15_scan w hw k rv hwi
  exact ⟨s, hs, by omega, hsc, hsmy⟩

/-- Strict monotonicity of phase start indices: if phase `ϕ + 1` starts at `s₂` (`ϕ ≥ 1`), then
phase `ϕ` started strictly earlier at some `s₁ < s₂`! -/
theorem alg4PhaseStart_strict_mono {M : ℕ} (sched : List (Fin M)) {ϕ s₂ : ℕ} (hϕ : 1 ≤ ϕ)
    (h2 : alg4PhaseStart sched (ϕ + 1) = some s₂) :
    ∃ s₁ < s₂, alg4PhaseStart sched ϕ = some s₁ := by
  obtain ⟨hs₂, hsc₂, hmy₂, _⟩ := (alg4PhaseStart_eq_some_iff sched (by omega : 1 ≤ ϕ + 1)).1 h2
  have hscan_pc := alg4Trace_isScan_pc sched hs₂ hsc₂
  have hpc := ((claim_6_1_acd sched).1 s₂).pc_ok (sched[s₂]'hs₂); dsimp only at hpc
  rw [hscan_pc.1, hscan_pc.2, hmy₂] at hpc
  obtain ⟨s, hs, _, hsc, hmy⟩ := alg4_nonnone_has_prior_scan sched hϕ (hpc ϕ hϕ le_rfl)
  obtain ⟨s₁, _, hps₁⟩ := alg4PhaseStart_of_scan sched hϕ hs hsc hmy
  exact ⟨s₁, by omega, hps₁⟩

/-- Every started phase `ϕ` satisfies `ϕ ≤ sched.length` and `alg4PhaseStart` is monotone on
`0 .. alg4MaxPhase sched`. -/
theorem alg4PhaseStart_le_length {M : ℕ} (sched : List (Fin M)) {ϕ s : ℕ}
    (h : alg4PhaseStart sched ϕ = some s) : ϕ ≤ sched.length := by
  have hs_ge : ∀ m t, alg4PhaseStart sched m = some t → (m ≤ t + 1 ∧ t < sched.length) ∨ m = 0 := fun m => by
    induction m with
    | zero => intro _ _; exact Or.inr rfl
    | succ m' ih =>
        intro t ht; left; obtain ⟨htl, _⟩ := (alg4PhaseStart_eq_some_iff sched (by omega)).1 ht
        by_cases hm0 : m' = 0
        · subst hm0; exact ⟨by omega, htl⟩
        · obtain ⟨t₁, _, ht1⟩ := alg4PhaseStart_strict_mono sched (by omega) ht
          rcases ih t₁ ht1 with ⟨_, _⟩ | _ <;> [exact ⟨by omega, htl⟩; omega]
  rcases hs_ge ϕ s h with ⟨_, _⟩ | h0 <;> omega

/-- Exact characterization of `alg4PhaseAt sched t`:
- `ϕ ≤ alg4PhaseAt sched t ↔ ∃ s ≤ t, alg4PhaseStart sched ϕ = some s`,
- `alg4PhaseAt sched t ≤ alg4MaxPhase sched`. -/
theorem alg4PhaseAt_le_iff {M : ℕ} (sched : List (Fin M)) (t ϕ : ℕ) :
    (ϕ ≤ alg4PhaseAt sched t ↔ ∃ s ≤ t, alg4PhaseStart sched ϕ = some s) ∧
    (alg4PhaseAt sched t ≤ alg4MaxPhase sched) := by
  have hmono_start : ∀ a b s, a ≤ b → alg4PhaseStart sched b = some s →
      ∃ s' ≤ s, alg4PhaseStart sched a = some s' := fun a b => by
    induction b with
    | zero => intro s hab hs; rcases Nat.eq_zero_of_le_zero hab with rfl; exact ⟨s, le_rfl, hs⟩
    | succ b ih =>
        intro s hab hs; rcases eq_or_lt_of_le hab with rfl | hlt
        · exact ⟨s, le_rfl, hs⟩
        · by_cases hb0 : b = 0
          · subst hb0; have ha0 : a = 0 := by omega
            rw [ha0]; exact ⟨0, Nat.zero_le _, rfl⟩
          · obtain ⟨s₁, _, hs1⟩ := alg4PhaseStart_strict_mono sched (by omega) hs
            obtain ⟨s', _, hs'⟩ := ih s₁ (by omega) hs1; exact ⟨s', by omega, hs'⟩
  have hfold := foldl_max_ge_and_mem ((List.range (sched.length + 1)).filter (fun ψ =>
    match alg4PhaseStart sched ψ with | some s => decide (s ≤ t) | none => false)) 0
  have hfoldM := foldl_max_ge_and_mem
    ((List.range (sched.length + 1)).filter (fun ψ => (alg4PhaseStart sched ψ).isSome)) 0
  refine ⟨⟨fun hle => ?_, fun ⟨s, hst, hps⟩ => ?_⟩, ?_⟩
  · rcases hfold.2.2 with h0 | hmem
    · have : ϕ = 0 := by unfold alg4PhaseAt at hle; rw [h0] at hle; omega
      subst this; exact ⟨0, Nat.zero_le _, rfl⟩
    · cases hps : alg4PhaseStart sched (alg4PhaseAt sched t) with
      | none => unfold alg4PhaseAt at hps; rw [List.mem_filter] at hmem; simp [hps] at hmem
      | some s =>
          unfold alg4PhaseAt at hps; rw [List.mem_filter] at hmem; simp only [hps, decide_eq_true_eq] at hmem
          obtain ⟨s', _, hs'⟩ := hmono_start ϕ (alg4PhaseAt sched t) s hle hps; exact ⟨s', by omega, hs'⟩
  · have hϕ_le := alg4PhaseStart_le_length sched hps
    exact hfold.2.1 ϕ (List.mem_filter.2 ⟨List.mem_range.2 (by omega), by simp [hps, hst]⟩)
  · rcases hfold.2.2 with h0 | hmem
    · unfold alg4PhaseAt; rw [h0]; exact Nat.zero_le _
    · rw [List.mem_filter] at hmem
      exact hfoldM.2.1 _ (List.mem_filter.2 ⟨hmem.1, by
        cases hps : alg4PhaseStart sched (alg4PhaseAt sched t) with
        | none => unfold alg4PhaseAt at hps; simp [hps] at hmem
        | some _ => rfl⟩)

/-- Monotonicity of `alg4PhaseAt sched t` in step index `t`. -/
theorem alg4PhaseAt_mono {M : ℕ} (sched : List (Fin M)) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    alg4PhaseAt sched t₁ ≤ alg4PhaseAt sched t₂ := by
  obtain ⟨s, _, hps⟩ := (alg4PhaseAt_le_iff sched t₁ (alg4PhaseAt sched t₁)).1.1 le_rfl
  exact (alg4PhaseAt_le_iff sched t₂ (alg4PhaseAt sched t₁)).1.2 ⟨s, by omega, hps⟩

/-- Exact characterization of `alg4MaxPhase sched`: phase `ϕ` starts in `sched` iff `ϕ ≤ alg4MaxPhase sched`. -/
theorem alg4PhaseStart_isSome_iff {M : ℕ} (sched : List (Fin M)) (ϕ : ℕ) :
    (alg4PhaseStart sched ϕ).isSome ↔ ϕ ≤ alg4MaxPhase sched := by
  have hfoldM := foldl_max_ge_and_mem
    ((List.range (sched.length + 1)).filter (fun ψ => (alg4PhaseStart sched ψ).isSome)) 0
  refine ⟨fun his => ?_, fun hle => ?_⟩
  · cases hps : alg4PhaseStart sched ϕ with
    | none => simp [hps] at his
    | some _ =>
        have := alg4PhaseStart_le_length sched hps
        exact hfoldM.2.1 ϕ (List.mem_filter.2 ⟨List.mem_range.2 (by omega), by simp [hps]⟩)
  · rcases hfoldM.2.2 with h0 | hmem
    · have : ϕ = 0 := by unfold alg4MaxPhase at hle; rw [h0] at hle; omega
      subst this; rfl
    · rw [List.mem_filter] at hmem
      cases hps : alg4PhaseStart sched (alg4MaxPhase sched) with
      | none => unfold alg4MaxPhase at hps; simp [hps] at hmem
      | some s =>
          have hle_s := (alg4PhaseAt_le_iff sched s (alg4MaxPhase sched)).1.2 ⟨s, le_rfl, hps⟩
          obtain ⟨_, _, hps'⟩ := (alg4PhaseAt_le_iff sched s ϕ).1.1 (le_trans hle hle_s); simp [hps']

/-- **Claim 6.6(b) & (c) (Phase Lower Bounds for Line 15 and Post-`whileRead` Steps):**
- (b) A Line-15 write at step `w` occurs in phase `≥ myrnd + 1`.
- (c) Any step `t` after exiting `whileRead` occurs in phase `≥ myrnd`. -/
theorem claim_6_6_bc {M : ℕ} (sched : List (Fin M)) :
    (∀ (w : ℕ) (hw : w < sched.length) (k : ℕ) (rv : Alg4RegVal M),
      ((alg4Trace sched)[w]'(by rw [alg4Trace_length]; exact hw)).writeInfo = some (.line15, k, rv) →
      ((alg4CfgAt sched w).proc (sched[w]'hw)).myrnd + 1 ≤ alg4PhaseAt sched w) ∧
    (∀ (t : ℕ) (p : Fin M),
      ((alg4CfgAt sched t).proc p).pc ≠ .whileRead (match ((alg4CfgAt sched t).proc p).pc with
        | .whileRead j => j | _ => 0) →
      ((alg4CfgAt sched t).proc p).myrnd ≤ alg4PhaseAt sched t) := by
  have hinv := (claim_6_1_acd sched).1; have hprops := alg4TraceProps_holds sched
  refine ⟨fun w hw k rv hwi => ?_, fun t p hne => ?_⟩
  · have hwi' := hwi; rw [alg4Trace_getElem sched w hw] at hwi'
    rcases (alg4Step_writeInfo_cases (alg4CfgAt sched w) (sched[w]'hw) hwi').2 with
      ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, _, hk, _⟩
    · cases h1
    · cases h1
    · obtain ⟨s, hs, _, _, hsc, hsmy, _, _⟩ := hprops.line15_scan w hw k rv hwi
      obtain ⟨s₀, _, hps⟩ := alg4PhaseStart_of_scan sched (by omega : 1 ≤ k) hs hsc hsmy
      have := (alg4PhaseAt_le_iff sched w k).1.2 ⟨s₀, by omega, hps⟩; omega
  · let r := ((alg4CfgAt sched t).proc p).myrnd
    by_cases hr0 : r = 0
    · change r ≤ _; omega
    · have hRr : ((alg4CfgAt sched t).mem r).isSome := by
        have hpc := (hinv t).pc_ok p; dsimp only at hpc
        cases hst : ((alg4CfgAt sched t).proc p).pc with
        | whileRead _ => exact False.elim (hne (by simp [hst]))
        | forCheckNext _ | forCheckSeq _ | forWrite8 _ | forCheckRnd _ | forWrite11 _ =>
            rw [hst] at hpc; exact hpc.2.2.2.1 r (by omega) le_rfl
        | scan => rw [hst] at hpc; exact hpc r (by omega) le_rfl
        | afterScan => rw [hst] at hpc; exact hpc.1 r (by omega) le_rfl
        | done ts =>
            rw [hst] at hpc
            rcases hpc.2.2 with ⟨h1, _⟩ | ⟨h1, _⟩
            · dsimp only [r]; rw [← h1]; exact hpc.2.1
            · exact (hinv t).prefix_nonnone ts.1 hpc.2.1 r (by omega) (by omega)
      obtain ⟨s, hs, _, hsc, hsmy⟩ := alg4_nonnone_has_prior_scan sched (by omega : 1 ≤ r) hRr
      obtain ⟨s₀, _, hps⟩ := alg4PhaseStart_of_scan sched (by omega : 1 ≤ r) hs hsc hsmy
      exact (alg4PhaseAt_le_iff sched t r).1.2 ⟨s₀, by omega, hps⟩

/-- **Claim 6.8 (Only Registers `R[1..ϕ]` Written During Phase `ϕ`):**
Every write to `R[j]` at step `w` satisfies `1 ≤ j ≤ alg4PhaseAt sched w`. -/
theorem claim_6_8 {M : ℕ} (sched : List (Fin M)) {w : ℕ} (hw : w < sched.length)
    {line : Alg4WriteLine} {j : ℕ} {rv : Alg4RegVal M}
    (hwi : ((alg4Trace sched)[w]'(by rw [alg4Trace_length]; exact hw)).writeInfo = some (line, j, rv)) :
    1 ≤ j ∧ j ≤ alg4PhaseAt sched w := by
  have hpc := ((claim_6_1_acd sched).1 w).pc_ok (sched[w]'hw); dsimp only at hpc
  have hwi' := hwi; rw [alg4Trace_getElem sched w hw] at hwi'
  rcases (alg4Step_writeInfo_cases (alg4CfgAt sched w) (sched[w]'hw) hwi').2 with
    ⟨_, hst, _⟩ | ⟨_, hst, _⟩ | ⟨hl, _, _, hk, _⟩
  · rw [hst] at hpc
    have := (claim_6_6_bc sched).2 w (sched[w]'hw) (by rw [hst]; intro h; cases h); exact ⟨hpc.1, by omega⟩
  · rw [hst] at hpc
    have := (claim_6_6_bc sched).2 w (sched[w]'hw) (by rw [hst]; intro h; cases h); exact ⟨hpc.1, by omega⟩
  · subst hl; have := (claim_6_6_bc sched).1 w hw j rv hwi; exact ⟨by omega, by omega⟩

/-- **Claim 6.7 (Line-7 Failure Implies Prior Writes in Phase `myrnd` to `R[i]` and `R[myrnd]`):**
If step `t₇` executes `forCheckSeq i` with `matched = false` during phase `r = myrnd`, then
there exist writes `w_r < t₇` to `R[r]` and `w_i < t₇` to `R[i]`, both occurring during phase `r`. -/
theorem claim_6_7 {M : ℕ} (sched : List (Fin M)) {t₇ i : ℕ} (ht₇ : t₇ < sched.length)
    (hpc₇ : ((alg4CfgAt sched t₇).proc (sched[t₇]'ht₇)).pc = .forCheckSeq i)
    (hfail : match ((alg4Trace sched)[t₇]'(by rw [alg4Trace_length]; exact ht₇)).kind with
      | .forCheckSeq _ _ matched => matched = false | _ => False)
    (hph : alg4PhaseAt sched t₇ = ((alg4CfgAt sched t₇).proc (sched[t₇]'ht₇)).myrnd) :
    let r := ((alg4CfgAt sched t₇).proc (sched[t₇]'ht₇)).myrnd
    (∃ (w_r : ℕ) (hwr : w_r < sched.length) (lr : Alg4WriteLine) (rvr : Alg4RegVal M),
      w_r < t₇ ∧ alg4PhaseAt sched w_r = r ∧
      ((alg4Trace sched)[w_r]'(by rw [alg4Trace_length]; exact hwr)).writeInfo = some (lr, r, rvr)) ∧
    (∃ (w_i : ℕ) (hwi : w_i < sched.length) (li : Alg4WriteLine) (rvi : Alg4RegVal M),
      w_i < t₇ ∧ alg4PhaseAt sched w_i = r ∧
      ((alg4Trace sched)[w_i]'(by rw [alg4Trace_length]; exact hwi)).writeInfo = some (li, i, rvi)) := by
  let q := sched[t₇]'ht₇; let r := ((alg4CfgAt sched t₇).proc q).myrnd
  have hinv := (claim_6_1_acd sched).1
  have hq_ok := (hinv t₇).pc_ok q; dsimp only at hq_ok; rw [hpc₇] at hq_ok
  obtain ⟨rv_my, w_my, hw_my, s, hs, hlr_r, _, hw_my_lt, hwi_my, hsc_s, hsmy_s, _, hseq_s⟩ :=
    alg4_forCheckSeq_myrnd_line15_scan sched ht₇ hpc₇
  have hph_wmy : alg4PhaseAt sched w_my = r := by
    have := (claim_6_8 sched hw_my hwi_my).2; have := alg4PhaseAt_mono sched (le_of_lt hw_my_lt)
    dsimp only [q, r] at hph ⊢; omega
  obtain ⟨s₀, _, hps_r⟩ := alg4PhaseStart_of_scan sched (by omega : 1 ≤ r) hs hsc_s hsmy_s
  have hmem_ne : (alg4CfgAt sched s).mem i ≠ (alg4CfgAt sched t₇).mem i := by
    intro heq; have hexp := hseq_s i hq_ok.1 hq_ok.2.1
    have hms_some : ((alg4CfgAt sched s).mem i).isSome := by
      have hscan_pc := alg4Trace_isScan_pc sched hs hsc_s
      have hpc_s := (hinv s).pc_ok (sched[s]'hs); dsimp only at hpc_s
      rw [hscan_pc.1, hscan_pc.2, hsmy_s] at hpc_s; exact hpc_s i hq_ok.1 (by dsimp only [q, r] at hq_ok ⊢; omega)
    rw [alg4Trace_getElem sched t₇ ht₇] at hfail; unfold alg4Step at hfail
    cases hm7 : (alg4CfgAt sched t₇).mem i with
    | none => rw [heq, hm7] at hms_some; simp at hms_some
    | some _ => simp only [hpc₇, hlr_r, hexp, heq, hm7] at hfail; simp at hfail
  have hex_wi : ∃ (w_i : ℕ) (hwi : w_i < sched.length) (li : Alg4WriteLine) (rvi : Alg4RegVal M),
      s ≤ w_i ∧ w_i < t₇ ∧
      ((alg4Trace sched)[w_i]'(by rw [alg4Trace_length]; exact hwi)).writeInfo = some (li, i, rvi) := by
    by_contra hnone; push Not at hnone
    have hsame : ∀ k, s ≤ k → k ≤ t₇ → (alg4CfgAt sched k).mem i = (alg4CfgAt sched s).mem i := fun k hsk hkt => by
      induction hsk with
      | refl => rfl
      | @step k hsk ih =>
          have hk_lt : k < sched.length := by omega
          rw [alg4CfgAt_succ sched k hk_lt, alg4Step_mem_of_not_write _ _ i, ih (by omega)]
          intro l' rv' heq'
          exact hnone k hk_lt l' rv' hsk (by omega) (by rw [alg4Trace_getElem sched k hk_lt]; exact heq')
    exact hmem_ne (hsame t₇ (by omega) le_rfl).symm
  obtain ⟨w_i, hwi_lt, li, rvi, _, hwit7, hwi_eq⟩ := hex_wi
  have hph_wi : alg4PhaseAt sched w_i = r := by
    have h1 := (alg4PhaseAt_le_iff sched w_i r).1.2 ⟨s₀, by omega, hps_r⟩
    have h2 := alg4PhaseAt_mono sched (le_of_lt hwit7); dsimp only [q, r] at hph h1 h2 ⊢; omega
  exact ⟨⟨w_my, hw_my, .line15, rv_my, hw_my_lt, hph_wmy, hwi_my⟩, ⟨w_i, hwi_lt, li, rvi, hwit7, hph_wi, hwi_eq⟩⟩

/-- Helper tracking that if `p` reaches iteration `k` (or `.scan`) with `myrnd = r`, then for every
`1 ≤ i < bound` (where `bound = k` during for-loop and `bound = r` at `.scan`), `p` previously
failed `.forCheckSeq i` (`matched = false`) at some `t₇ < t` with `myrnd = r`! -/
theorem alg4_for_failed_prior_checkSeq {M : ℕ} (sched : List (Fin M)) (p : Fin M) (t : ℕ) :
    let st := (alg4CfgAt sched t).proc p
    let bound := match st.pc with
      | .whileRead _ | .done _ => 0
      | .forCheckNext k | .forCheckSeq k | .forWrite8 k => k
      | .forCheckRnd k | .forWrite11 k => k + 1
      | .scan | .afterScan => st.myrnd
    ∀ i, 1 ≤ i → i < bound →
      ∃ (t₇ : ℕ) (ht₇ : t₇ < sched.length), t₇ < t ∧ sched[t₇]'ht₇ = p ∧
        ((alg4CfgAt sched t₇).proc p).pc = .forCheckSeq i ∧
        ((alg4CfgAt sched t₇).proc p).myrnd = st.myrnd ∧
        match ((alg4Trace sched)[t₇]'(by rw [alg4Trace_length]; exact ht₇)).kind with
        | .forCheckSeq _ _ matched => matched = false | _ => False := by
  induction t with
  | zero => dsimp only; intro i _ h; simp [alg4CfgAt, alg4Run, alg4InitCfg] at h
  | succ t ih =>
      dsimp only; intro i hi1 hib
      have hfwd : ∀ (b' : ℕ), b' = (match ((alg4CfgAt sched t).proc p).pc with
          | .whileRead _ | .done _ => 0 | .forCheckNext k | .forCheckSeq k | .forWrite8 k => k
          | .forCheckRnd k | .forWrite11 k => k + 1 | .scan | .afterScan => ((alg4CfgAt sched t).proc p).myrnd) →
          i < b' → ∃ (t₇ : ℕ) (ht₇ : t₇ < sched.length), t₇ < t + 1 ∧ sched[t₇]'ht₇ = p ∧
            ((alg4CfgAt sched t₇).proc p).pc = .forCheckSeq i ∧
            ((alg4CfgAt sched t₇).proc p).myrnd = ((alg4CfgAt sched t).proc p).myrnd ∧
            match ((alg4Trace sched)[t₇]'(by rw [alg4Trace_length]; exact ht₇)).kind with
            | .forCheckSeq _ _ matched => matched = false | _ => False := fun b' heq hlt => by
        obtain ⟨t₇, ht₇, _, hq7, hpc7, hmy7, hf7⟩ := ih i hi1 (heq ▸ hlt)
        exact ⟨t₇, ht₇, by omega, hq7, hpc7, hmy7, hf7⟩
      by_cases ht : t < sched.length
      · by_cases hpp : p = sched[t]'ht
        · subst hpp; rw [alg4CfgAt_succ sched t ht] at hib ⊢
          cases hst : (alg4CfgAt sched t).proc (sched[t]'ht) with
          | mk pc myrnd localR =>
              unfold alg4Step at hib ⊢; simp only [hst] at hib hfwd ⊢
              cases pc with
              | whileRead k => cases hv : (alg4CfgAt sched t).mem k with
                  | some _ => simp [hv] at hib
                  | none => simp only [hv, ↓reduceIte] at hib; split_ifs at hib <;> dsimp only at hib <;> omega
              | forCheckNext k => cases hv : (alg4CfgAt sched t).mem (myrnd + 1) with
                  | none => simp only [hv, ↓reduceIte] at hib ⊢; exact hfwd k rfl hib
                  | some _ => simp [hv] at hib
              | forCheckSeq k =>
                  simp only [↓reduceIte] at hib ⊢
                  by_cases hm : decide ((match localR myrnd with
                      | some rv => rv.seq[k - 1]? | none => none) =
                      ((alg4CfgAt sched t).mem k).map Alg4RegVal.lastId ∧
                      (match localR myrnd with | some rv => rv.seq[k - 1]? | none => none).isSome) = true
                  · simp only [hm, ↓reduceIte] at hib; exact hfwd k rfl hib
                  · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hib
                    rcases lt_or_eq_of_le (by omega : i ≤ k) with hlt | rfl
                    · exact hfwd k rfl hlt
                    · refine ⟨t, ht, Nat.lt_succ_self t, rfl, by simp [hst], by simp [hst], ?_⟩
                      rw [alg4Trace_getElem sched t ht]; unfold alg4Step; simp [hst, hm]
              | forCheckRnd k | forWrite11 k =>
                  simp only [↓reduceIte, alg4NextFor] at hib ⊢
                  have hlt : i < k + 1 := by
                    have hpc_ok := ((claim_6_1_acd sched).1 t).pc_ok (sched[t]'ht)
                    dsimp only at hpc_ok; rw [hst] at hpc_ok; split_ifs at hib <;> dsimp only at hib <;> omega
                  exact hfwd (k + 1) rfl hlt
              | scan => simp only [↓reduceIte] at hib ⊢; exact hfwd myrnd rfl hib
              | afterScan => cases hlr : localR (myrnd + 1) <;> simp [hlr] at hib
              | forWrite8 _ => simp at hib
              | done _ => simp [hst] at hib
        · rw [alg4CfgAt_succ sched t ht, alg4Step_proc_of_ne _ hpp] at hib ⊢; exact hfwd _ rfl hib
      · rw [alg4CfgAt_succ_of_ge sched (by omega)] at hib ⊢; exact hfwd _ rfl hib

/-- **Claim 6.9 (Repaired for `[HelmiHPW11-E3]` `ϕ = 1` Base Case):**
In every completed phase `1 ≤ ϕ < alg4MaxPhase sched`, EVERY register `R[i]` (`1 ≤ i ≤ ϕ`) is
written at least once during phase `ϕ`! (Handles `i = ϕ`—including the `ϕ = 1` vacuous for-loop
case—directly via `Claim 6.8` + `Alg4Inv.pc_ok`, and `1 ≤ i < ϕ` via `Claim 6.7`.) -/
theorem claim_6_9 {M : ℕ} (sched : List (Fin M)) {ϕ i : ℕ}
    (hϕ1 : 1 ≤ ϕ) (hϕ_lt : ϕ < alg4MaxPhase sched) (hi1 : 1 ≤ i) (hiϕ : i ≤ ϕ) :
    ∃ (w : ℕ) (hw : w < sched.length) (l : Alg4WriteLine) (rv : Alg4RegVal M),
      alg4PhaseAt sched w = ϕ ∧
      ((alg4Trace sched)[w]'(by rw [alg4Trace_length]; exact hw)).writeInfo = some (l, i, rv) := by
  have hnext_some := (alg4PhaseStart_isSome_iff sched (ϕ + 1)).2 (by omega)
  cases hs2 : alg4PhaseStart sched (ϕ + 1) with
  | none => simp [hs2] at hnext_some
  | some s₂ =>
      obtain ⟨hs₂_lt, hsc₂, hmy₂, _⟩ := (alg4PhaseStart_eq_some_iff sched (by omega : 1 ≤ ϕ + 1)).1 hs2
      have hscan_pc := alg4Trace_isScan_pc sched hs₂_lt hsc₂
      have hmy₂' : ((alg4CfgAt sched s₂).proc (sched[s₂]'hs₂_lt)).myrnd = ϕ := by rw [hscan_pc.2, hmy₂]; omega
      have hph_lt : ∀ t, t < s₂ → alg4PhaseAt sched t ≤ ϕ := fun t ht => by
        by_contra hgt; obtain ⟨_, _, hps'⟩ := (alg4PhaseAt_le_iff sched t (ϕ + 1)).1.1 (by omega)
        rw [hs2] at hps'; cases hps'; omega
      rcases eq_or_lt_of_le hiϕ with rfl | hi_lt
      · have hpc_s := ((claim_6_1_acd sched).1 s₂).pc_ok (sched[s₂]'hs₂_lt)
        dsimp only at hpc_s; rw [hscan_pc.1, hmy₂'] at hpc_s
        cases hmem : (alg4CfgAt sched s₂).mem i with
        | none => have := hpc_s i hi1 le_rfl; rw [hmem] at this; simp at this
        | some rv =>
            obtain ⟨w, hw, l, hws2, hwi, _⟩ := (alg4TraceProps_holds sched).val_origin s₂ i rv hmem
            have := (claim_6_8 sched hw hwi).2; have := hph_lt w hws2; exact ⟨w, hw, l, rv, by omega, hwi⟩
      · obtain ⟨t₇, ht₇, ht₇_lt, hq₇, hpc₇, hmy₇, hfail₇⟩ :=
          alg4_for_failed_prior_checkSeq sched (sched[s₂]'hs₂_lt) s₂ i hi1 (by rw [hscan_pc.1, hmy₂']; exact hi_lt)
        rw [hmy₂'] at hmy₇
        have hph7 : alg4PhaseAt sched t₇ = ((alg4CfgAt sched t₇).proc (sched[t₇]'ht₇)).myrnd := by
          have hge := (claim_6_6_bc sched).2 t₇ (sched[t₇]'ht₇) (by rw [hq₇, hpc₇]; intro h; cases h)
          have hle := hph_lt t₇ ht₇_lt; rw [hq₇, hmy₇] at hge ⊢; omega
        obtain ⟨_, w_i, hwi_lt, li, rvi, _, hph_wi, hwi_eq⟩ :=
          claim_6_7 sched ht₇ (by rw [hq₇]; exact hpc₇) hfail₇ hph7
        rw [hq₇, hmy₇] at hph_wi; exact ⟨w_i, hwi_lt, li, rvi, hph_wi, hwi_eq⟩

/-- **Claim 6.10 (Lower Bound on Total Invalidation Writes):**
In any execution `sched` with `Φ = alg4MaxPhase sched`:
1. At least `tri Φ` invalidation writes occur in completed phases `1 .. Φ - 1`.
2. If `1 ≤ Φ` and `R[Φ]` is written in `sched`, then at least `tri Φ + 1` invalidation writes occur. -/
theorem claim_6_10 {M : ℕ} (sched : List (Fin M)) :
    let I := Finset.univ.filter (fun w : Fin sched.length => alg4IsInvWrite sched w.1 = true)
    tri (alg4MaxPhase sched) ≤ I.card ∧
    (1 ≤ alg4MaxPhase sched → ((alg4CfgAt sched sched.length).mem (alg4MaxPhase sched)).isSome →
      tri (alg4MaxPhase sched) + 1 ≤ I.card) := by
  let Φ := alg4MaxPhase sched
  let I := Finset.univ.filter (fun w : Fin sched.length => alg4IsInvWrite sched w.1 = true)
  have hex_inv : ∀ ϕ i (w : ℕ) (hw : w < sched.length) (l : Alg4WriteLine) (rv : Alg4RegVal M),
      alg4PhaseAt sched w = ϕ →
      ((alg4Trace sched)[w]'(by rw [alg4Trace_length]; exact hw)).writeInfo = some (l, i, rv) →
      ∃ w₀ : Fin sched.length, w₀ ∈ I ∧ alg4PhaseAt sched w₀.1 = ϕ ∧
        ∃ l' rv', ((alg4Trace sched)[w₀.1]'(by rw [alg4Trace_length]; exact w₀.2)).writeInfo = some (l', i, rv') := by
    intro ϕ i w
    induction w using Nat.strong_induction_on with
    | h k ih =>
        intro hk lk rvk hphk hwik
        by_cases hex : ∃ (s : ℕ) (hsk : s < k), alg4PhaseAt sched s = ϕ ∧
            ∃ ls rvs, ((alg4Trace sched)[s]'(by rw [alg4Trace_length]; omega)).writeInfo = some (ls, i, rvs)
        · obtain ⟨s, hsk, hphs, ls, rvs, hwis⟩ := hex; exact ih s hsk (by omega) ls rvs hphs hwis
        · refine ⟨⟨k, hk⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hphk, lk, rvk, hwik⟩
          unfold alg4IsInvWrite; rw [List.getElem?_eq_getElem (by rw [alg4Trace_length]; exact hk)]
          dsimp only; rw [hwik]; simp only [List.all_eq_true, List.mem_range]; intro s hsk
          by_cases hphs : alg4PhaseAt sched s = alg4PhaseAt sched k
          · simp only [hphs, ↓reduceIte]; rw [List.getElem?_eq_getElem (by rw [alg4Trace_length]; omega)]; dsimp only
            cases hws : ((alg4Trace sched)[s]'(by rw [alg4Trace_length]; omega)).writeInfo with
            | none => rfl
            | some t =>
                rcases t with ⟨ls, js, rvs⟩; simp only [decide_eq_true_eq]
                intro heq; subst heq; exact hex ⟨s, hsk, by omega, ls, rvs, hws⟩
          · simp [hphs]
  let Pairs : Finset (ℕ × ℕ) := (Finset.Ico 1 Φ).biUnion (fun ϕ => (Finset.Icc 1 ϕ).image (fun i => (ϕ, i)))
  have hPairs_card : Pairs.card = tri Φ := by
    have hdisj : (Finset.Ico 1 Φ : Set ℕ).PairwiseDisjoint (fun ϕ => (Finset.Icc 1 ϕ).image (fun i => (ϕ, i))) := by
      intro a _ b _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.1 hx1 with ⟨_, _, rfl⟩; rcases Finset.mem_image.1 hx2 with ⟨_, _, hEq⟩
      exact hne (congrArg Prod.fst hEq).symm
    rw [Finset.card_biUnion hdisj]
    have hsum : ∑ ϕ ∈ Finset.Ico 1 Φ, ((Finset.Icc 1 ϕ).image (fun i => (ϕ, i))).card = ∑ ϕ ∈ Finset.Ico 1 Φ, ϕ :=
      Finset.sum_congr rfl fun ϕ _ => by
        rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h), Nat.card_Icc]; omega
    rw [hsum]; clear hdisj hsum Pairs
    induction Φ with
    | zero => simp [tri]
    | succ k ih =>
        cases k with
        | zero => simp [tri]
        | succ k' =>
            have hins : Finset.Ico 1 (k' + 2) = insert (k' + 1) (Finset.Ico 1 (k' + 1)) := by
              ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hins, Finset.sum_insert (by simp), ih, tri_succ (k' + 1), Nat.add_comm]
  have hpick : ∀ p ∈ Pairs, ∃ w₀ : Fin sched.length, w₀ ∈ I ∧ alg4PhaseAt sched w₀.1 = p.1 ∧
      ∃ l rv, ((alg4Trace sched)[w₀.1]'(by rw [alg4Trace_length]; exact w₀.2)).writeInfo = some (l, p.2, rv) := by
    intro p hp; rcases Finset.mem_biUnion.1 hp with ⟨ϕ, hϕ, hp'⟩; rcases Finset.mem_image.1 hp' with ⟨i, hi, rfl⟩
    rw [Finset.mem_Ico] at hϕ; rw [Finset.mem_Icc] at hi
    obtain ⟨w, hw, l, rv, hph, hwi⟩ := claim_6_9 sched hϕ.1 hϕ.2 hi.1 hi.2
    exact hex_inv ϕ i w hw l rv hph hwi
  classical
  let I_low := I.filter (fun w => alg4PhaseAt sched w.1 < Φ)
  have hI_low_ge : tri Φ ≤ I_low.card := by
    by_cases hΦ2 : Φ ≤ 1
    · have : tri Φ = 0 := by
        cases hΦeq : Φ with | zero => rfl | succ k => rw [hΦeq] at hΦ2; cases k with | zero => rfl | succ _ => omega
      omega
    · have hlen_pos : 0 < sched.length := by
        have his := (alg4PhaseStart_isSome_iff sched 1).2 (by omega)
        cases hps : alg4PhaseStart sched 1 with
        | none => simp [hps] at his
        | some s => obtain ⟨hs, _⟩ := (alg4PhaseStart_eq_some_iff sched le_rfl).1 hps; omega
      let g : ℕ × ℕ → Fin sched.length := fun p => if h : p ∈ Pairs then (hpick p h).choose else ⟨0, hlen_pos⟩
      have hg_mem : ∀ p ∈ Pairs, g p ∈ I_low := fun p hp => by
        have hspec := (hpick p hp).choose_spec
        have hp1 : p.1 < Φ := by
          rcases Finset.mem_biUnion.1 hp with ⟨ϕ, hϕ, hp'⟩; rcases Finset.mem_image.1 hp' with ⟨_, _, rfl⟩
          exact (Finset.mem_Ico.1 hϕ).2
        simp only [g, hp, ↓reduceDIte, I_low, Finset.mem_filter]; exact ⟨hspec.1, by omega⟩
      have hg_inj : Set.InjOn g Pairs := fun p₁ hp₁ p₂ hp₂ heq => by
        have h1 : p₁ ∈ Pairs := hp₁; have h2 : p₂ ∈ Pairs := hp₂
        have hs1 := (hpick p₁ h1).choose_spec; have hs2 := (hpick p₂ h2).choose_spec
        simp only [g, h1, h2, ↓reduceDIte] at heq; rw [heq] at hs1
        obtain ⟨_, _, hw1⟩ := hs1.2.2; obtain ⟨_, _, hw2⟩ := hs2.2.2; rw [hw1] at hw2
        exact Prod.ext (hs1.2.1.symm.trans hs2.2.1) (Prod.mk.inj (Prod.mk.inj (Option.some.inj hw2)).2).1
      rw [← hPairs_card, ← Finset.card_image_of_injOn hg_inj]
      exact Finset.card_le_card (Finset.image_subset_iff.2 hg_mem)
  refine ⟨le_trans hI_low_ge (Finset.card_le_card (Finset.filter_subset _ _)), fun hΦ1 hRΦ => ?_⟩
  cases hmem : (alg4CfgAt sched sched.length).mem Φ with
  | none => rw [hmem] at hRΦ; simp at hRΦ
  | some rv =>
      obtain ⟨w, hw, l, _, hwi, _⟩ := (alg4TraceProps_holds sched).val_origin sched.length Φ rv hmem
      have hphw : alg4PhaseAt sched w = Φ := by
        have := (claim_6_8 sched hw hwi).2; have := (alg4PhaseAt_le_iff sched w 0).2; dsimp only [Φ] at *; omega
      obtain ⟨w₀, hw₀I, hph0, _⟩ := hex_inv Φ Φ w hw l rv hphw hwi
      have hcard := Finset.card_le_card
        (Finset.insert_subset hw₀I (Finset.filter_subset (fun w => alg4PhaseAt sched w.1 < Φ) I))
      rw [Finset.card_insert_of_notMem (fun h => by rw [Finset.mem_filter] at h; omega)] at hcard
      dsimp only [I_low, Φ, I] at hI_low_ge hcard ⊢; omega

/-- Helper extracting both preceding Line-7 failure AND Line-10 read `rv.rnd < myrnd` for any
process at `.forWrite11 j`! -/
theorem alg4_forWrite11_predecessors {M : ℕ} (sched : List (Fin M)) (p : Fin M) (j t : ℕ)
    (hpc : ((alg4CfgAt sched t).proc p).pc = .forWrite11 j) :
    (∃ (t₇ : ℕ) (ht₇ : t₇ < sched.length), t₇ < t ∧ sched[t₇]'ht₇ = p ∧
      ((alg4CfgAt sched t₇).proc p).pc = .forCheckSeq j ∧
      ((alg4CfgAt sched t₇).proc p).myrnd = ((alg4CfgAt sched t).proc p).myrnd ∧
      match ((alg4Trace sched)[t₇]'(by rw [alg4Trace_length]; exact ht₇)).kind with
      | .forCheckSeq _ _ matched => matched = false | _ => False) ∧
    (∃ (o : ℕ) (ho : o < sched.length) (rv : Alg4RegVal M), o < t ∧ sched[o]'ho = p ∧
      ((alg4CfgAt sched o).proc p).pc = .forCheckRnd j ∧ (alg4CfgAt sched o).mem j = some rv ∧
      rv.rnd < ((alg4CfgAt sched t).proc p).myrnd) := by
  have h1 := alg4_for_failed_prior_checkSeq sched p t j
    (by have hok := ((claim_6_1_acd sched).1 t).pc_ok p; dsimp only at hok; rw [hpc] at hok; exact hok.1)
    (by rw [hpc]; exact Nat.lt_succ_self j)
  refine ⟨h1, ?_⟩; clear h1
  induction t with
  | zero => simp [alg4CfgAt, alg4Run, alg4InitCfg] at hpc
  | succ t ih =>
      have hfwd : ((alg4CfgAt sched t).proc p).pc = .forWrite11 j →
          ∃ (o : ℕ) (ho : o < sched.length) (rv : Alg4RegVal M), o < t + 1 ∧ sched[o]'ho = p ∧
            ((alg4CfgAt sched o).proc p).pc = .forCheckRnd j ∧ (alg4CfgAt sched o).mem j = some rv ∧
            rv.rnd < ((alg4CfgAt sched t).proc p).myrnd := fun h => by
        obtain ⟨o, ho, rv, _, hpo, hpco, hmo, hlt⟩ := ih h; exact ⟨o, ho, rv, by omega, hpo, hpco, hmo, hlt⟩
      by_cases ht : t < sched.length
      · by_cases hpp : p = sched[t]'ht
        · subst hpp; rw [alg4CfgAt_succ sched t ht] at hpc ⊢
          cases hst : (alg4CfgAt sched t).proc (sched[t]'ht) with
          | mk pc myrnd localR =>
              unfold alg4Step at hpc ⊢; simp only [hst] at hpc ⊢; cases pc with
              | forCheckRnd k =>
                  simp only [↓reduceIte, alg4NextFor] at hpc ⊢; cases hv : (alg4CfgAt sched t).mem k with
                  | none => simp only [hv, Bool.false_eq_true, ↓reduceIte] at hpc; split_ifs at hpc
                  | some rv =>
                      by_cases hrlt : rv.rnd < myrnd
                      · simp only [hv, hrlt, decide_true, ↓reduceIte, Alg4PC.forWrite11.injEq] at hpc; subst hpc
                        exact ⟨t, ht, rv, Nat.lt_succ_self t, rfl, by simp [hst], hv, by simp [hrlt]⟩
                      · simp only [hv, hrlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc; split_ifs at hpc
              | whileRead k => cases hv : (alg4CfgAt sched t).mem k with
                  | some _ => simp [hv] at hpc | none => simp only [hv, ↓reduceIte] at hpc; split_ifs at hpc
              | forCheckNext _ => cases hv : (alg4CfgAt sched t).mem (myrnd + 1) <;> simp [hv] at hpc
              | forCheckSeq _ => simp only [↓reduceIte] at hpc; split_ifs at hpc
              | forWrite11 _ => simp only [↓reduceIte, alg4NextFor] at hpc; split_ifs at hpc
              | afterScan => cases hlr : localR (myrnd + 1) <;> simp [hlr] at hpc
              | forWrite8 _ | scan => simp at hpc
              | done _ => simp [hst] at hpc
        · rw [alg4CfgAt_succ sched t ht, alg4Step_proc_of_ne _ hpp] at hpc ⊢; exact hfwd hpc
      · rw [alg4CfgAt_succ_of_ge sched (by omega)] at hpc ⊢; exact hfwd hpc

/-- **Claim 6.11 (Line-11 Write in Phase `myrnd` Is Not an Invalidation Write):**
If step `w` executes a Line-11 write during phase `myrnd`, then `alg4IsInvWrite sched w = false`. -/
theorem claim_6_11 {M : ℕ} (sched : List (Fin M)) {w j : ℕ} (hw : w < sched.length)
    {rv : Alg4RegVal M}
    (hwi : ((alg4Trace sched)[w]'(by rw [alg4Trace_length]; exact hw)).writeInfo = some (.line11, j, rv))
    (hph : alg4PhaseAt sched w = ((alg4CfgAt sched w).proc (sched[w]'hw)).myrnd) :
    alg4IsInvWrite sched w = false := by
  have hwi' := hwi; rw [alg4Trace_getElem sched w hw] at hwi'
  rcases (alg4Step_writeInfo_cases (alg4CfgAt sched w) (sched[w]'hw) hwi').2 with
    ⟨h1, _⟩ | ⟨_, hpc_w, _⟩ | ⟨h1, _⟩
  · cases h1
  · obtain ⟨⟨t₇, ht₇, ht₇w, hq₇, hpc₇, hmy₇, hf₇⟩, _⟩ :=
      alg4_forWrite11_predecessors sched (sched[w]'hw) j w hpc_w
    have hph7 : alg4PhaseAt sched t₇ = ((alg4CfgAt sched t₇).proc (sched[t₇]'ht₇)).myrnd := by
      have hge := (claim_6_6_bc sched).2 t₇ (sched[t₇]'ht₇) (by rw [hq₇, hpc₇]; intro h; cases h)
      have hle := alg4PhaseAt_mono sched (show t₇ ≤ w by omega); rw [hq₇, hmy₇] at hge ⊢; omega
    obtain ⟨_, w_i, hwi_lt, li, rvi, _, hph_wi, hwi_eq⟩ :=
      claim_6_7 sched ht₇ (by rw [hq₇]; exact hpc₇) hf₇ hph7
    rw [hq₇, hmy₇] at hph_wi
    unfold alg4IsInvWrite; rw [List.getElem?_eq_getElem (by rw [alg4Trace_length]; exact hw)]
    dsimp only; rw [hwi]; simp only [List.all_eq_false, List.mem_range]; refine ⟨w_i, by omega, ?_⟩
    simp only [show alg4PhaseAt sched w_i = alg4PhaseAt sched w by omega, ↓reduceIte]
    rw [List.getElem?_eq_getElem (by rw [alg4Trace_length]; exact hwi_lt)]; dsimp only; rw [hwi_eq]; simp
  · cases h1

/-- **Claim 6.12 (Last-Write Property):**
Any write `w` by invocation `p` at Line 8, at Line 15, or at Line 11 while `R[myrnd_p + 1] ≠ ⊥`,
is `p`'s LAST write in the entire execution `sched`! -/
theorem claim_6_12 {M : ℕ} (sched : List (Fin M)) {w : ℕ} (hw : w < sched.length)
    {line : Alg4WriteLine} {j : ℕ} {rv : Alg4RegVal M}
    (hwi : ((alg4Trace sched)[w]'(by rw [alg4Trace_length]; exact hw)).writeInfo = some (line, j, rv))
    (hcond : line = .line8 ∨ line = .line15 ∨
      (line = .line11 ∧ ((alg4CfgAt sched w).mem (((alg4CfgAt sched w).proc (sched[w]'hw)).myrnd + 1)).isSome)) :
    ∀ (w' : ℕ) (hw' : w' < sched.length), w < w' → sched[w']'hw' = sched[w]'hw →
      ((alg4Trace sched)[w']'(by rw [alg4Trace_length]; exact hw')).writeInfo = none := by
  set p := sched[w]'hw; let r := ((alg4CfgAt sched w).proc p).myrnd
  have hno_write : ∀ t, w + 1 ≤ t →
      let st := (alg4CfgAt sched t).proc p
      (∃ ts, st.pc = .done ts) ∨ (st.myrnd = r ∧ ((alg4CfgAt sched t).mem (r + 1)).isSome ∧
        ((∃ k, st.pc = .forCheckNext k) ∨ st.pc = .scan ∨
         (st.pc = .afterScan ∧ (st.localR (r + 1)).isSome))) := by
    intro t hle; induction hle with
    | refl =>
        dsimp only; rw [alg4CfgAt_succ sched w hw]
        have hwi' := hwi; rw [alg4Trace_getElem sched w hw] at hwi'
        rcases (alg4Step_writeInfo_cases (alg4CfgAt sched w) p hwi').2 with
          ⟨_, hpc, _⟩ | ⟨hl, hpc, _⟩ | ⟨_, hpc, hlr, _, _⟩
        · left; refine ⟨(r, j), ?_⟩; unfold alg4Step
          cases hst : (alg4CfgAt sched w).proc p with
          | mk _ _ _ => simp only [hst] at hpc ⊢; subst hpc; simp [p, r, hst]
        · subst hl; rcases hcond with h | h | ⟨_, hsome⟩
          · cases h
          · cases h
          · right
            have hsome' := (alg4Step_inv_and_nonnone_mono ((claim_6_1_acd sched).1 w) p).2 (r + 1) hsome
            unfold alg4Step at hsome' ⊢; cases hst : (alg4CfgAt sched w).proc p with
            | mk _ _ _ =>
                simp only [hst] at hpc hsome' ⊢; subst hpc
                refine ⟨by simp [p, r, hst], by simpa [p, r, hst] using hsome', ?_⟩
                simp only [p, ↓reduceIte, alg4NextFor]
                split_ifs <;> [exact Or.inl ⟨j + 1, rfl⟩; exact Or.inr (Or.inl rfl)]
        · left; refine ⟨(r + 1, 0), ?_⟩; unfold alg4Step
          cases hst : (alg4CfgAt sched w).proc p with
          | mk _ _ _ => simp only [hst] at hpc hlr ⊢; subst hpc; simp [p, hlr, r, hst]
    | @step t _ ih =>
        dsimp only at ih ⊢; by_cases ht : t < sched.length
        · rw [alg4CfgAt_succ sched t ht]
          by_cases hpp : p = sched[t]'ht
          · rw [← hpp]; rcases ih with ⟨ts, hdone⟩ | ⟨hmy, hmem, hpc⟩
            · left; refine ⟨ts, ?_⟩; unfold alg4Step
              cases hst : (alg4CfgAt sched t).proc p with
              | mk _ _ _ => simp only [hst] at hdone ⊢; subst hdone; simp [hst]
            · rcases hpc with ⟨k, hk⟩ | hsc | ⟨has, hlr⟩
              · left; refine ⟨(r + 1, 0), ?_⟩; unfold alg4Step
                cases hst : (alg4CfgAt sched t).proc p with | mk _ _ _ =>
                  simp only [hst] at hk hmy ⊢; subst hk; subst hmy
                  cases hv : (alg4CfgAt sched t).mem (r + 1) with
                  | none => rw [hv] at hmem; simp at hmem | some _ => simp
              · right; unfold alg4Step
                cases hst : (alg4CfgAt sched t).proc p with | mk _ _ _ =>
                  simp only [hst] at hsc hmy ⊢; subst hsc; subst hmy
                  simp only [↓reduceIte]; exact ⟨trivial, hmem, Or.inr (Or.inr ⟨trivial, hmem⟩)⟩
              · left; refine ⟨(r + 1, 0), ?_⟩; unfold alg4Step
                cases hst : (alg4CfgAt sched t).proc p with | mk _ _ localR =>
                  simp only [hst] at has hlr hmy ⊢; subst has; subst hmy
                  cases hv : localR (r + 1) with | none => rw [hv] at hlr; simp at hlr | some _ => simp
          · rw [alg4Step_proc_of_ne _ hpp]; rcases ih with hdone | ⟨hmy, hmem, hpc⟩
            · exact Or.inl hdone
            · exact Or.inr ⟨hmy, (alg4Step_inv_and_nonnone_mono ((claim_6_1_acd sched).1 t) _).2 _ hmem, hpc⟩
        · rw [alg4CfgAt_succ_of_ge sched (by omega)]; exact ih
  intro w' hw' hww' hp'; have hst := hno_write w' (by omega); dsimp only at hst
  rw [alg4Trace_getElem sched w' hw', hp']
  cases hwi' : (alg4Step (alg4CfgAt sched w') p).2.writeInfo with
  | none => rfl
  | some t =>
      rcases t with ⟨l', k', rv'⟩
      rcases (alg4Step_writeInfo_cases (alg4CfgAt sched w') p hwi').2 with
        ⟨_, hpc', _⟩ | ⟨_, hpc', _⟩ | ⟨_, hpc', hlr', _, _⟩
      · rcases hst with ⟨_, h⟩ | ⟨_, _, ⟨_, h⟩ | h | ⟨h, _⟩⟩ <;> rw [hpc'] at h <;> cases h
      · rcases hst with ⟨_, h⟩ | ⟨_, _, ⟨_, h⟩ | h | ⟨h, _⟩⟩ <;> rw [hpc'] at h <;> cases h
      · rcases hst with ⟨_, h⟩ | ⟨hmy', _, ⟨_, h⟩ | h | ⟨_, hsome⟩⟩
        · rw [hpc'] at h; cases h
        · rw [hpc'] at h; cases h
        · rw [hpc'] at h; cases h
        · rw [hmy'] at hlr'; rw [hlr'] at hsome; simp at hsome

-- Once invocation `p` exits `whileRead`, it never returns to `whileRead` and its `myrnd` is frozen.
private theorem alg4_myrnd_const {M : ℕ} (sched : List (Fin M)) (p : Fin M) {a b : ℕ} (hab : a ≤ b)
    (hne : ∀ j, ((alg4CfgAt sched a).proc p).pc ≠ .whileRead j) :
    (∀ j, ((alg4CfgAt sched b).proc p).pc ≠ .whileRead j) ∧
    ((alg4CfgAt sched b).proc p).myrnd = ((alg4CfgAt sched a).proc p).myrnd := by
  induction hab with
  | refl => exact ⟨hne, rfl⟩
  | @step k _ ih =>
      by_cases hk : k < sched.length
      · rw [alg4CfgAt_succ sched k hk]
        by_cases hpk : p = sched[k]'hk
        · subst hpk
          have hmy := (alg4Step_writeProgress_mono ((claim_6_1_acd sched).1 k) (sched[k]'hk)).1 (ih.1 _)
          refine ⟨fun j hj => ?_, hmy.trans ih.2⟩; unfold alg4Step at hj
          cases hst : (alg4CfgAt sched k).proc (sched[k]'hk) with
          | mk pc myrnd localR =>
              simp only [hst] at hj; cases pc with
              | whileRead r => exact ih.1 r (by simp [hst])
              | forCheckNext _ => cases hv : (alg4CfgAt sched k).mem (myrnd + 1) <;> simp [hv] at hj
              | forCheckSeq _ => simp only [↓reduceIte] at hj; split_ifs at hj
              | forCheckRnd _ | forWrite11 _ => simp only [↓reduceIte, alg4NextFor] at hj; split_ifs at hj
              | afterScan => cases hlr : localR (myrnd + 1) <;> simp [hlr] at hj
              | forWrite8 _ | scan => simp at hj
              | done _ => simp [hst] at hj
        · rw [alg4Step_proc_of_ne _ hpk]; exact ih
      · rw [alg4CfgAt_succ_of_ge sched (by omega)]; exact ih

-- Once `p` reaches `.done ts`, it remains at `.done ts` forever.
private theorem alg4_done_stays {M : ℕ} (sched : List (Fin M)) (p : Fin M) {a b : ℕ} (hab : a ≤ b)
    {ts : ℕ × ℕ} (hd : ((alg4CfgAt sched a).proc p).pc = .done ts) :
    ((alg4CfgAt sched b).proc p).pc = .done ts := by
  induction hab with
  | refl => exact hd
  | @step k _ ih =>
      by_cases hk : k < sched.length
      · rw [alg4CfgAt_succ sched k hk]
        by_cases hpk : p = sched[k]'hk
        · subst hpk; unfold alg4Step
          cases hst : (alg4CfgAt sched k).proc (sched[k]'hk) with
          | mk _ _ _ => rw [hst] at ih; subst ih; simp [hst]
        · rw [alg4Step_proc_of_ne _ hpk]; exact ih
      · rw [alg4CfgAt_succ_of_ge sched (by omega)]; exact ih

-- After `p` executes `.scan` at step `s`, `p` stays in `.afterScan` or `.done _` forever.
private theorem alg4_after_scan_state {M : ℕ} (sched : List (Fin M)) {s : ℕ} (hs : s < sched.length)
    (hsc : ((alg4Trace sched)[s]'(by rw [alg4Trace_length]; exact hs)).isScan = true) :
    ∀ t, s + 1 ≤ t →
      ((alg4CfgAt sched t).proc (sched[s]'hs)).pc = .afterScan ∨
      ∃ ts, ((alg4CfgAt sched t).proc (sched[s]'hs)).pc = .done ts := by
  set p := sched[s]'hs; have hpc_s := (alg4Trace_isScan_pc sched hs hsc).1
  intro t hle; induction hle with
  | refl =>
      left; rw [alg4CfgAt_succ sched s hs]; unfold alg4Step
      cases hst : (alg4CfgAt sched s).proc p with
      | mk _ _ _ => dsimp only [p] at hst; rw [hst] at hpc_s; dsimp only at hpc_s; subst hpc_s; simp [p]
  | @step k _ ih =>
      by_cases hk : k < sched.length
      · rw [alg4CfgAt_succ sched k hk]
        by_cases hpk : p = sched[k]'hk
        · rw [← hpk]; unfold alg4Step; cases hst : (alg4CfgAt sched k).proc p with
          | mk _ myrnd localR =>
              rcases ih with has | ⟨ts, hd⟩
              · rw [hst] at has; subst has; right
                cases hlr : localR (myrnd + 1) <;> exact ⟨(myrnd + 1, 0), by simp [hlr]⟩
              · rw [hst] at hd; subst hd; right; exact ⟨ts, by simp [hst]⟩
        · rw [alg4Step_proc_of_ne _ hpk]; exact ih
      · rw [alg4CfgAt_succ_of_ge sched (by omega)]; exact ih

-- Strict monotonicity of `alg4PhaseStart` for any `1 ≤ a < b`.
private theorem alg4PhaseStart_strict_mono_lt {M : ℕ} (sched : List (Fin M)) {a b sa sb : ℕ}
    (ha : 1 ≤ a) (hlt : a < b)
    (hsa : alg4PhaseStart sched a = some sa) (hsb : alg4PhaseStart sched b = some sb) : sa < sb := by
  induction b generalizing sb with
  | zero => omega
  | succ k ih =>
      obtain ⟨s₁, hs1_lt, hs1⟩ := alg4PhaseStart_strict_mono sched (by omega : 1 ≤ k) hsb
      rcases eq_or_lt_of_le (by omega : a ≤ k) with rfl | hlt'
      · rw [hsa] at hs1; cases hs1; exact hs1_lt
      · exact lt_trans (ih hlt' hs1) hs1_lt

/-- Helper: `alg4CfgAt sched t = alg4CfgAt sched sched.length` whenever `sched.length ≤ t`. -/
theorem alg4CfgAt_eq_of_ge {M : ℕ} (sched : List (Fin M)) {t : ℕ} (ht : sched.length ≤ t) :
    alg4CfgAt sched t = alg4CfgAt sched sched.length := by
  unfold alg4CfgAt; rw [List.take_of_length_le ht, List.take_length]

/-- **Repaired Claim 6.13 (`[HelmiHPW11-E1]` & `[HelmiHPW11-E2]`):**
In ANY execution `sched : List (Fin M)` of Algorithm 4, the total number of invalidation writes
satisfies the strengthened bound `|I| ≤ 2 * M - alg4MaxPhase sched` (closing the published
`|I| ≤ 2 * M` gap in Lemma 6.5 AND splitting the `I_4` charging proof cleanly across Line 8/15
vs. Line 11). -/
theorem claim_6_13_alg4 {M : ℕ} (sched : List (Fin M)) :
    (Finset.univ.filter (fun w : Fin sched.length => alg4IsInvWrite sched w.1 = true)).card ≤
      2 * M - alg4MaxPhase sched := by
  classical
  have hinv := (claim_6_1_acd sched).1; have hmono := (claim_6_1_acd sched).2
  have hprops := alg4TraceProps_holds sched
  let proc : Fin sched.length → Fin M := fun t => sched[t.1]'t.2
  let W : Finset (Fin sched.length) :=
    Finset.univ.filter (fun t => ((alg4Trace sched)[t.1]'(by rw [alg4Trace_length]; exact t.2)).writeInfo.isSome)
  let I : Finset (Fin sched.length) := Finset.univ.filter (fun t => alg4IsInvWrite sched t.1 = true)
  have hI_mem_W : ∀ w ∈ I, w ∈ W := fun w hw => by
    rw [Finset.mem_filter] at hw ⊢; refine ⟨Finset.mem_univ _, ?_⟩
    have h1 := hw.2; unfold alg4IsInvWrite at h1
    rw [List.getElem?_eq_getElem (by rw [alg4Trace_length]; exact w.2)] at h1
    cases hwi : ((alg4Trace sched)[w.1]'(by rw [alg4Trace_length]; exact w.2)).writeInfo <;> simp [hwi] at h1 ⊢
  have hInv_no_earlier : ∀ w ∈ I, ∀ {lw i rvw},
      ((alg4Trace sched)[w.1]'(by rw [alg4Trace_length]; exact w.2)).writeInfo = some (lw, i, rvw) →
      ∀ (u : ℕ) (hu : u < sched.length) {lu rvu}, u < w.1 →
      ((alg4Trace sched)[u]'(by rw [alg4Trace_length]; exact hu)).writeInfo = some (lu, i, rvu) →
      alg4PhaseAt sched u ≠ alg4PhaseAt sched w.1 := by
    intro w hw lw i rvw hwi u hu lu rvu huw hwu hpheq
    have h1 := (Finset.mem_filter.1 hw).2; unfold alg4IsInvWrite at h1
    rw [List.getElem?_eq_getElem (by rw [alg4Trace_length]; exact w.2)] at h1
    dsimp only at h1; rw [hwi] at h1; simp only [List.all_eq_true, List.mem_range] at h1
    have h2 := h1 u huw; simp only [hpheq, ↓reduceIte] at h2
    rw [List.getElem?_eq_getElem (by rw [alg4Trace_length]; exact hu)] at h2
    dsimp only at h2; rw [hwu] at h2; simp at h2
  let A : Finset (Fin sched.length) := I.filter (fun w => ∀ u ∈ I, proc u = proc w → w.1 ≤ u.1)
  let BC : Finset (Fin sched.length) := W.filter (fun w => ∀ w' ∈ W, proc w' = proc w → w'.1 ≤ w.1)
  have hA_one : ∀ p : Fin M, (A.filter (fun t => proc t = p)).card ≤ 1 := fun p =>
    Finset.card_le_one.2 fun x hx y hy => by
      simp only [A, Finset.mem_filter] at hx hy
      exact Fin.ext (le_antisymm (hx.1.2 y hy.1.1 (hy.2.trans hx.2.symm)) (hy.1.2 x hx.1.1 (hx.2.trans hy.2.symm)))
  have hBC_one : ∀ p : Fin M, (BC.filter (fun t => proc t = p)).card ≤ 1 := fun p =>
    Finset.card_le_one.2 fun x hx y hy => by
      simp only [BC, Finset.mem_filter] at hx hy
      exact Fin.ext (le_antisymm (hy.1.2 x hx.1.1 (hx.2.trans hy.2.symm)) (hx.1.2 y hy.1.1 (hy.2.trans hx.2.symm)))
  have hstart : ∀ ϕ ∈ Finset.Icc 1 (alg4MaxPhase sched),
      ∃ (s : ℕ) (hs : s < sched.length), alg4PhaseStart sched ϕ = some s ∧
        ((alg4Trace sched)[s]'(by rw [alg4Trace_length]; exact hs)).isScan = true ∧
        ((alg4Trace sched)[s]'(by rw [alg4Trace_length]; exact hs)).myrnd = ϕ - 1 := by
    intro ϕ hϕ; rw [Finset.mem_Icc] at hϕ; have his := (alg4PhaseStart_isSome_iff sched ϕ).2 hϕ.2
    cases hps : alg4PhaseStart sched ϕ with
    | none => simp [hps] at his
    | some s => obtain ⟨hs, hsc, hmy, _⟩ := (alg4PhaseStart_eq_some_iff sched hϕ.1).1 hps; exact ⟨s, hs, rfl, hsc, hmy⟩
  let starterOf : {ϕ // ϕ ∈ Finset.Icc 1 (alg4MaxPhase sched)} → Fin M :=
    fun x => sched[(hstart x.1 x.2).choose]'(hstart x.1 x.2).choose_spec.choose
  let Starters : Finset (Fin M) := (Finset.Icc 1 (alg4MaxPhase sched)).attach.image starterOf
  have hStarters_card : Starters.card = alg4MaxPhase sched := by
    have hcontra : ∀ x y : {ϕ // ϕ ∈ Finset.Icc 1 (alg4MaxPhase sched)},
        x.1 < y.1 → starterOf x = starterOf y → False := by
      intro x y hlt heq
      have hspec := fun z : {ϕ // ϕ ∈ Finset.Icc 1 (alg4MaxPhase sched)} => (hstart z.1 z.2).choose_spec.choose_spec
      have hslt := alg4PhaseStart_strict_mono_lt sched (Finset.mem_Icc.1 x.2).1 hlt (hspec x).1 (hspec y).1
      have hst := alg4_after_scan_state sched (hstart x.1 x.2).choose_spec.choose
        (hspec x).2.1 (hstart y.1 y.2).choose (by omega)
      have hsc_y := (alg4Trace_isScan_pc sched (hstart y.1 y.2).choose_spec.choose (hspec y).2.1).1
      have hpeq : sched[(hstart x.1 x.2).choose]'(hstart x.1 x.2).choose_spec.choose =
          sched[(hstart y.1 y.2).choose]'(hstart y.1 y.2).choose_spec.choose := heq
      rw [hpeq] at hst; rcases hst with h | ⟨_, h⟩ <;> rw [hsc_y] at h <;> cases h
    have hinj : Function.Injective starterOf := fun x y heq => by
      by_contra hne; rcases lt_or_gt_of_ne (fun h => hne (Subtype.ext h)) with hlt | hgt
      · exact hcontra x y hlt heq
      · exact hcontra y x hgt heq.symm
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, Nat.card_Icc]; omega
  have hStart_sub : ∀ p ∈ Starters, A.filter (fun t => proc t = p) ⊆ BC.filter (fun t => proc t = p) := by
    intro p hp w hw; rcases Finset.mem_image.1 hp with ⟨x, _, rfl⟩
    simp only [A, BC, Finset.mem_filter] at hw ⊢; rcases hw with ⟨⟨hwI, _⟩, hpw⟩
    have hwW := hI_mem_W w hwI; refine ⟨⟨hwW, ?_⟩, hpw⟩
    set s := (hstart x.1 x.2).choose; have hs := (hstart x.1 x.2).choose_spec.choose
    obtain ⟨hps, hsc_s, hmy_s⟩ := (hstart x.1 x.2).choose_spec.choose_spec
    have hscan_pc := alg4Trace_isScan_pc sched hs hsc_s
    cases hwi : ((alg4Trace sched)[w.1]'(by rw [alg4Trace_length]; exact w.2)).writeInfo with
    | none => rw [Finset.mem_filter] at hwW; rw [hwi] at hwW; simp at hwW
    | some t =>
        rcases t with ⟨lw, jw, rvw⟩; have hwi' := hwi; rw [alg4Trace_getElem sched w.1 w.2] at hwi'
        rcases lt_trichotomy w.1 s with hlt | heq | hgt
        · have hdone_contra : ∀ ts, ((alg4CfgAt sched (w.1 + 1)).proc (sched[w.1]'w.2)).pc = .done ts → False := by
            intro ts hd1
            have hds := alg4_done_stays sched (sched[w.1]'w.2) (by omega : w.1 + 1 ≤ s) hd1
            rw [show sched[w.1]'w.2 = sched[s]'hs from hpw, hscan_pc.1] at hds; cases hds
          rcases (alg4Step_writeInfo_cases (alg4CfgAt sched w.1) (sched[w.1]'w.2) hwi').2 with
            ⟨_, hpcw, _⟩ | ⟨hlw, hpcw, _⟩ | ⟨_, hpcw, hlrw, _, _⟩
          · refine False.elim (hdone_contra (((alg4CfgAt sched w.1).proc (sched[w.1]'w.2)).myrnd, jw) ?_)
            rw [alg4CfgAt_succ sched w.1 w.2]; unfold alg4Step
            cases hst : (alg4CfgAt sched w.1).proc (sched[w.1]'w.2) with
            | mk _ _ _ => simp only [hst] at hpcw ⊢; subst hpcw; simp
          · subst hlw
            have hmy_eq := (alg4_myrnd_const sched (sched[w.1]'w.2) (le_of_lt hlt)
              (by intro k h; rw [hpcw] at h; cases h)).2
            have hge := (claim_6_6_bc sched).2 w.1 (sched[w.1]'w.2) (by rw [hpcw]; intro h; cases h)
            have hph_lt : alg4PhaseAt sched w.1 < x.1 := by
              by_contra hnot; obtain ⟨_, _, hps'⟩ := (alg4PhaseAt_le_iff sched w.1 x.1).1.1 (by omega)
              rw [hps] at hps'; cases hps'; omega
            have hmy_w : ((alg4CfgAt sched w.1).proc (sched[w.1]'w.2)).myrnd = x.1 - 1 := by
              rw [← hmy_eq, show sched[w.1]'w.2 = sched[s]'hs from hpw, hscan_pc.2, hmy_s]
            have hfalse := claim_6_11 sched w.2 hwi (by omega)
            rw [Finset.mem_filter] at hwI; rw [hwI.2] at hfalse; cases hfalse
          · refine False.elim (hdone_contra (((alg4CfgAt sched w.1).proc (sched[w.1]'w.2)).myrnd + 1, 0) ?_)
            rw [alg4CfgAt_succ sched w.1 w.2]; unfold alg4Step
            cases hst : (alg4CfgAt sched w.1).proc (sched[w.1]'w.2) with
            | mk _ _ _ => simp only [hst] at hpcw hlrw ⊢; subst hpcw; simp [hlrw]
        · have hpc_eq : ((alg4CfgAt sched w.1).proc (sched[w.1]'w.2)).pc = .scan := by simp only [heq]; exact hscan_pc.1
          rcases (alg4Step_writeInfo_cases (alg4CfgAt sched w.1) (sched[w.1]'w.2) hwi').2 with
            ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> rw [hpc_eq] at h <;> cases h
        · have hst := alg4_after_scan_state sched hs hsc_s w.1 (by omega)
          have hlw15 : lw = .line15 := by
            rcases (alg4Step_writeInfo_cases (alg4CfgAt sched w.1) (sched[w.1]'w.2) hwi').2 with
              ⟨_, hpcw, _⟩ | ⟨_, hpcw, _⟩ | ⟨hlw, _⟩
            · rw [show sched[w.1]'w.2 = sched[s]'hs from hpw] at hpcw
              rcases hst with h | ⟨_, h⟩ <;> rw [hpcw] at h <;> cases h
            · rw [show sched[w.1]'w.2 = sched[s]'hs from hpw] at hpcw
              rcases hst with h | ⟨_, h⟩ <;> rw [hpcw] at h <;> cases h
            · exact hlw
          intro w' hw' hpw'; by_contra hgt'
          have hnone := claim_6_12 sched w.2 hwi (Or.inr (Or.inl hlw15)) w'.1 w'.2 (by omega) hpw'
          rw [Finset.mem_filter] at hw'; rw [hnone] at hw'; simp at hw'
  -- Helper: any write `v` with a strictly later write `v' > v` by the same process is Line 11 with `R[myrnd+1]=⊥`.
  have hnot_last_line11 : ∀ (v v' : Fin sched.length) {lv jv rvv},
      ((alg4Trace sched)[v.1]'(by rw [alg4Trace_length]; exact v.2)).writeInfo = some (lv, jv, rvv) →
      v' ∈ W → proc v' = proc v → v.1 < v'.1 →
      lv = .line11 ∧ (alg4CfgAt sched v.1).mem (((alg4CfgAt sched v.1).proc (sched[v.1]'v.2)).myrnd + 1) = none := by
    intro v v' lv jv rvv hwv hv'W hpv' hlt'
    have hnc : ¬ (lv = .line8 ∨ lv = .line15 ∨ (lv = .line11 ∧
        ((alg4CfgAt sched v.1).mem (((alg4CfgAt sched v.1).proc (sched[v.1]'v.2)).myrnd + 1)).isSome)) := fun hc => by
      have hnone := claim_6_12 sched v.2 hwv hc v'.1 v'.2 hlt' hpv'
      rw [Finset.mem_filter] at hv'W; rw [hnone] at hv'W; simp at hv'W
    cases lv with
    | line8 => exact False.elim (hnc (Or.inl rfl))
    | line15 => exact False.elim (hnc (Or.inr (Or.inl rfl)))
    | line11 =>
        refine ⟨rfl, ?_⟩
        cases hmem : (alg4CfgAt sched v.1).mem (((alg4CfgAt sched v.1).proc (sched[v.1]'v.2)).myrnd + 1) with
        | none => rfl | some _ => exact False.elim (hnc (Or.inr (Or.inr ⟨rfl, by simp [hmem]⟩)))
  have hph_inv_line11 : ∀ v ∈ I, ∀ {jv rvv},
      ((alg4Trace sched)[v.1]'(by rw [alg4Trace_length]; exact v.2)).writeInfo = some (.line11, jv, rvv) →
      (alg4CfgAt sched v.1).mem (((alg4CfgAt sched v.1).proc (sched[v.1]'v.2)).myrnd + 1) = none →
      alg4PhaseAt sched v.1 = ((alg4CfgAt sched v.1).proc (sched[v.1]'v.2)).myrnd + 1 := by
    intro v hv jv rvv hwi hnone; have hwi' := hwi; rw [alg4Trace_getElem sched v.1 v.2] at hwi'
    rcases (alg4Step_writeInfo_cases (alg4CfgAt sched v.1) (sched[v.1]'v.2) hwi').2 with
      ⟨h, _⟩ | ⟨_, hpcv, _⟩ | ⟨h, _⟩ <;> try cases h
    have hge := (claim_6_6_bc sched).2 v.1 (sched[v.1]'v.2) (by rw [hpcv]; intro h; cases h)
    have hne : alg4PhaseAt sched v.1 ≠ ((alg4CfgAt sched v.1).proc (sched[v.1]'v.2)).myrnd := fun heq => by
      have hf := claim_6_11 sched v.2 hwi heq; rw [Finset.mem_filter] at hv; rw [hv.2] at hf; cases hf
    have hlt : alg4PhaseAt sched v.1 < ((alg4CfgAt sched v.1).proc (sched[v.1]'v.2)).myrnd + 2 := by
      by_contra hnot
      obtain ⟨s₂, hs₂_le, hps₂⟩ := (alg4PhaseAt_le_iff sched v.1
        (((alg4CfgAt sched v.1).proc (sched[v.1]'v.2)).myrnd + 2)).1.1 (by omega)
      obtain ⟨hs₂_lt, hsc₂, hmy₂, _⟩ := (alg4PhaseStart_eq_some_iff sched (by omega)).1 hps₂
      have hsc_pc := alg4Trace_isScan_pc sched hs₂_lt hsc₂
      have hpc2 := (hinv s₂).pc_ok (sched[s₂]'hs₂_lt); dsimp only at hpc2; rw [hsc_pc.1, hsc_pc.2, hmy₂] at hpc2
      have hsome := hmono s₂ v.1 (((alg4CfgAt sched v.1).proc (sched[v.1]'v.2)).myrnd + 1) hs₂_le
        (hpc2 _ (by omega) (by omega)); rw [hnone] at hsome; simp at hsome
    omega
  -- **Key `I_4` Charging Lemma (`[HelmiHPW11-E2]` Line-8/15 vs. Line-11 repair):**
  have hI4 : ∀ w ∈ I, w ∉ A ∪ BC →
      ∃ wb : Fin sched.length, wb ∈ BC ∧ wb ∉ I ∧ alg4PhaseAt sched w.1 = alg4PhaseAt sched wb.1 + 1 ∧
        ∃ (lw lb : Alg4WriteLine) (i : ℕ) (rvw rvb : Alg4RegVal M),
          ((alg4Trace sched)[w.1]'(by rw [alg4Trace_length]; exact w.2)).writeInfo = some (lw, i, rvw) ∧
          ((alg4Trace sched)[wb.1]'(by rw [alg4Trace_length]; exact wb.2)).writeInfo = some (lb, i, rvb) := by
    intro w hwI hnotAB; have hwW := hI_mem_W w hwI
    have hnotA : w ∉ A := fun h => hnotAB (Finset.mem_union_left _ h)
    have hnotBC : w ∉ BC := fun h => hnotAB (Finset.mem_union_right _ h)
    cases hwi : ((alg4Trace sched)[w.1]'(by rw [alg4Trace_length]; exact w.2)).writeInfo with
    | none => rw [Finset.mem_filter] at hwW; rw [hwi] at hwW; simp at hwW
    | some tw =>
        rcases tw with ⟨lw, i, rvw⟩
        simp only [BC, Finset.mem_filter, hwW, true_and, not_forall, not_le] at hnotBC
        rcases hnotBC with ⟨w', hw'W, hpw', hlt'⟩
        rcases hnot_last_line11 w w' hwi hw'W hpw' hlt' with ⟨rfl, hnext_none_w⟩
        have hwi' := hwi; rw [alg4Trace_getElem sched w.1 w.2] at hwi'
        have hpc_w : ((alg4CfgAt sched w.1).proc (sched[w.1]'w.2)).pc = .forWrite11 i := by
          rcases (alg4Step_writeInfo_cases (alg4CfgAt sched w.1) (sched[w.1]'w.2) hwi').2 with
            ⟨h, _⟩ | ⟨_, hpc, _⟩ | ⟨h, _⟩ <;> [cases h; exact hpc; cases h]
        have hpc_ok_w := (hinv w.1).pc_ok (sched[w.1]'w.2); dsimp only at hpc_ok_w; rw [hpc_w] at hpc_ok_w
        set p := sched[w.1]'w.2; set r := ((alg4CfgAt sched w.1).proc p).myrnd
        have hph_w : alg4PhaseAt sched w.1 = r + 1 := hph_inv_line11 w hwI hwi hnext_none_w
        simp only [A, Finset.mem_filter, hwI, true_and, not_forall, not_le] at hnotA
        rcases hnotA with ⟨u, huI, hpu, huw⟩; have huW := hI_mem_W u huI
        cases hwu : ((alg4Trace sched)[u.1]'(by rw [alg4Trace_length]; exact u.2)).writeInfo with
        | none => rw [Finset.mem_filter] at huW; rw [hwu] at huW; simp at huW
        | some tu =>
            rcases tu with ⟨lu, ju, rvu⟩
            rcases hnot_last_line11 u w hwu hwW hpu.symm huw with ⟨rfl, hnext_none_u⟩
            have hwu' := hwu; rw [alg4Trace_getElem sched u.1 u.2] at hwu'
            have hpc_u : ((alg4CfgAt sched u.1).proc p).pc = .forWrite11 ju := by
              rcases (alg4Step_writeInfo_cases (alg4CfgAt sched u.1) (sched[u.1]'u.2) hwu').2 with
                ⟨h, _⟩ | ⟨_, hpc, _⟩ | ⟨h, _⟩
              · cases h
              · rw [show sched[u.1]'u.2 = p from hpu] at hpc; exact hpc
              · cases h
            have hmy_u : ((alg4CfgAt sched u.1).proc p).myrnd = r :=
              ((alg4_myrnd_const sched p (le_of_lt huw) (by intro k h; rw [hpc_u] at h; cases h)).2).symm
            have hph_u : alg4PhaseAt sched u.1 = r + 1 := by
              have h := hph_inv_line11 u huI hwu hnext_none_u
              rw [show sched[u.1]'u.2 = p from hpu, hmy_u] at h; exact h
            obtain ⟨s, hs_le_u, hps⟩ := (alg4PhaseAt_le_iff sched u.1 (r + 1)).1.1 (by omega)
            obtain ⟨hs_lt, hsc_s, hmy_s, _⟩ := (alg4PhaseStart_eq_some_iff sched (by omega : 1 ≤ r + 1)).1 hps
            have hju_lt_i : ju < i := by
              have hstep_u := ((alg4Step_writeProgress_mono (hinv u.1) (sched[u.1]'u.2)).2.1 .line11 ju rvu hwu').2
              have hmono_uw := alg4_writeProgress_mono sched p (show u.1 + 1 ≤ w.1 by omega)
              rw [alg4CfgAt_succ sched u.1 u.2, show sched[u.1]'u.2 = p from hpu] at hmono_uw
              rw [show sched[u.1]'u.2 = p from hpu] at hstep_u
              have hwp_w : ((alg4CfgAt sched w.1).proc p).writeProgress.1 = i := by
                simp [Alg4ProcState.writeProgress, hpc_w]
              rw [hwp_w] at hmono_uw; omega
            obtain ⟨_, o, ho, rv_o, how, hpo, hpco, hmo, hro_lt⟩ :=
              alg4_forWrite11_predecessors sched p i w.1 hpc_w
            have hu_lt_o : u.1 < o := by
              by_contra hle_ou; have hm := alg4_writeProgress_mono sched p (show o ≤ u.1 by omega)
              simp only [Alg4ProcState.writeProgress, hpco, hpc_u] at hm; omega
            obtain ⟨wb, hwb_lt, lb, hwb_o, hwi_b, hlast_b⟩ := hprops.val_origin o i rv_o hmo
            have hscan_pc := alg4Trace_isScan_pc sched hs_lt hsc_s
            have hmy_s' : ((alg4CfgAt sched s).proc (sched[s]'hs_lt)).myrnd = r := by rw [hscan_pc.2, hmy_s]; omega
            obtain ⟨w_hi, hwhi_lt, l_hi, rv_hi, hwhi_s, hwi_hi, hrhi_ge⟩ :=
              alg4_has_written_up_to sched (sched[s]'hs_lt) s i hpc_ok_w.1
                (by rw [hscan_pc.1, hmy_s']; exact hpc_ok_w.2.1)
            rw [hmy_s'] at hrhi_ge
            have hwhi_lt_wb : w_hi < wb := by
              have hne_wb : w_hi ≠ wb := fun heq => by
                subst heq; rw [hwi_b] at hwi_hi
                have := (Prod.mk.inj (Prod.mk.inj (Option.some.inj hwi_hi)).2).2; subst this; omega
              by_contra hge; exact hlast_b w_hi hwhi_lt (by omega) (by omega) l_hi rv_hi hwi_hi
            have hwhi_props : r ≤ alg4PhaseAt sched w_hi ∧ ((alg4CfgAt sched w_hi).mem r).isSome := by
              have hwi_hi' := hwi_hi; rw [alg4Trace_getElem sched w_hi hwhi_lt] at hwi_hi'
              have hpc_hi := (hinv w_hi).pc_ok (sched[w_hi]'hwhi_lt); dsimp only at hpc_hi
              have hfor : ∀ (hpc' : ((alg4CfgAt sched w_hi).proc (sched[w_hi]'hwhi_lt)).pc = .forWrite8 i ∨
                  ((alg4CfgAt sched w_hi).proc (sched[w_hi]'hwhi_lt)).pc = .forWrite11 i),
                  rv_hi = ⟨[sched[w_hi]'hwhi_lt], sched[w_hi]'hwhi_lt,
                    ((alg4CfgAt sched w_hi).proc (sched[w_hi]'hwhi_lt)).myrnd⟩ →
                  r ≤ alg4PhaseAt sched w_hi ∧ ((alg4CfgAt sched w_hi).mem r).isSome := fun hpc' hrvh => by
                rw [hrvh] at hrhi_ge; dsimp only at hrhi_ge
                rcases hpc' with hpch | hpch <;>
                  (rw [hpch] at hpc_hi
                   have := (claim_6_6_bc sched).2 w_hi (sched[w_hi]'hwhi_lt) (by rw [hpch]; intro h; cases h)
                   exact ⟨by omega, hpc_hi.2.2.2.1 r (by omega) hrhi_ge⟩)
              rcases (alg4Step_writeInfo_cases (alg4CfgAt sched w_hi) (sched[w_hi]'hwhi_lt) hwi_hi').2 with
                ⟨_, hpch, hrvh⟩ | ⟨_, hpch, hrvh⟩ | ⟨_, _, _, hk, hrvh⟩
              · exact hfor (Or.inl hpch) hrvh
              · exact hfor (Or.inr hpch) hrvh
              · subst hrvh; dsimp only at hrhi_ge; have := hpc_ok_w.2.1; omega
            have hph_wb : alg4PhaseAt sched wb = r := by
              have hge := le_trans hwhi_props.1 (alg4PhaseAt_mono sched (le_of_lt hwhi_lt_wb))
              have hle := alg4PhaseAt_mono sched (show wb ≤ w.1 by omega)
              have hne := hInv_no_earlier w hwI hwi wb hwb_lt (by omega) hwi_b; omega
            have hwb_notI : (⟨wb, hwb_lt⟩ : Fin sched.length) ∉ I := fun hmem =>
              hInv_no_earlier ⟨wb, hwb_lt⟩ hmem hwi_b w_hi hwhi_lt hwhi_lt_wb hwi_hi
                (show alg4PhaseAt sched w_hi = alg4PhaseAt sched wb by
                  have := alg4PhaseAt_mono sched (le_of_lt hwhi_lt_wb); omega)
            have hwb_BC : (⟨wb, hwb_lt⟩ : Fin sched.length) ∈ BC := by
              have hcond_b : lb = .line8 ∨ lb = .line15 ∨ (lb = .line11 ∧ ((alg4CfgAt sched wb).mem
                    (((alg4CfgAt sched wb).proc (sched[wb]'hwb_lt)).myrnd + 1)).isSome) := by
                cases lb with
                | line8 => exact Or.inl rfl | line15 => exact Or.inr (Or.inl rfl)
                | line11 =>
                    right; right; refine ⟨rfl, ?_⟩
                    have hwi_b' := hwi_b; rw [alg4Trace_getElem sched wb hwb_lt] at hwi_b'
                    have hmy_b : ((alg4CfgAt sched wb).proc (sched[wb]'hwb_lt)).myrnd = rv_o.rnd := by
                      rcases (alg4Step_writeInfo_cases (alg4CfgAt sched wb) (sched[wb]'hwb_lt) hwi_b').2 with
                        ⟨h, _⟩ | ⟨_, _, hrv⟩ | ⟨h, _⟩ <;> [cases h; rw [hrv]; cases h]
                    exact (hinv wb).prefix_nonnone r (hmono w_hi wb r (le_of_lt hwhi_lt_wb) hwhi_props.2)
                      _ (by omega) (by omega)
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [hwi_b]⟩, fun w' hw' hpw' => ?_⟩
              by_contra hgt'; dsimp only at hgt'
              have hnone := claim_6_12 sched hwb_lt hwi_b hcond_b w'.1 w'.2 (by omega) hpw'
              rw [Finset.mem_filter] at hw'; rw [hnone] at hw'; simp at hw'
            exact ⟨⟨wb, hwb_lt⟩, hwb_BC, hwb_notI, by dsimp only; omega, .line11, lb, i, rvw, rv_o, rfl, hwi_b⟩
  let f : Fin sched.length → Fin sched.length := fun w =>
    if h : w ∈ I ∧ w ∉ A ∪ BC then (hI4 w h.1 h.2).choose else w
  have hf_maps : ∀ w ∈ I, f w ∈ A ∪ BC := fun w hwI => by
    by_cases hAB : w ∈ A ∪ BC
    · simp only [f, hwI, hAB, not_true_eq_false, and_false, ↓reduceDIte]
    · simp only [f, hwI, hAB, not_false_eq_true, and_self, ↓reduceDIte]
      exact Finset.mem_union_right A (hI4 w hwI hAB).choose_spec.1
  have hf_inj : Set.InjOn f I := fun w₁ hw₁ w₂ hw₂ heq => by
    have h1 : w₁ ∈ I := hw₁; have h2 : w₂ ∈ I := hw₂
    by_cases hAB1 : w₁ ∈ A ∪ BC <;> by_cases hAB2 : w₂ ∈ A ∪ BC
    · simp only [f, h1, h2, hAB1, hAB2, not_true_eq_false, and_false, ↓reduceDIte] at heq; exact heq
    · simp only [f, h1, h2, hAB1, hAB2, not_true_eq_false, not_false_eq_true, and_false, and_self, ↓reduceDIte] at heq
      exact False.elim ((hI4 w₂ h2 hAB2).choose_spec.2.1 (heq ▸ h1))
    · simp only [f, h1, h2, hAB1, hAB2, not_true_eq_false, not_false_eq_true, and_false, and_self, ↓reduceDIte] at heq
      exact False.elim ((hI4 w₁ h1 hAB1).choose_spec.2.1 (heq.symm ▸ h2))
    · simp only [f, h1, h2, hAB1, hAB2, not_false_eq_true, and_self, ↓reduceDIte] at heq
      have hs1 := (hI4 w₁ h1 hAB1).choose_spec; have hs2 := (hI4 w₂ h2 hAB2).choose_spec; rw [heq] at hs1
      obtain ⟨_, _, i1, _, _, hw1_eq, hb1_eq⟩ := hs1.2.2.2; obtain ⟨_, _, i2, _, _, hw2_eq, hb2_eq⟩ := hs2.2.2.2
      rw [hb1_eq] at hb2_eq
      have hi_eq : i1 = i2 := (Prod.mk.inj (Prod.mk.inj (Option.some.inj hb2_eq)).2).1; subst hi_eq
      have hph_eq : alg4PhaseAt sched w₁.1 = alg4PhaseAt sched w₂.1 := by omega
      rcases lt_trichotomy w₁.1 w₂.1 with hlt | heqw | hgt
      · exact False.elim (hInv_no_earlier w₂ h2 hw2_eq w₁.1 w₁.2 hlt hw1_eq hph_eq)
      · exact Fin.ext heqw
      · exact False.elim (hInv_no_earlier w₁ h1 hw1_eq w₂.1 w₂.2 hgt hw2_eq hph_eq.symm)
  have hres := claim_6_13_strengthened_charging proc I W A BC Starters hA_one hBC_one hStart_sub f hf_maps hf_inj
  rw [hStarters_card] at hres; exact hres

/-- Step-level projection of an `Alg4` schedule to `SharedStep (Fin M) (Fin (ceilTwoSqrt M))`
accesses over the `ceilTwoSqrt M` registers `R[1..ceilTwoSqrt M]`. -/
def alg4StepSharedSteps {M : ℕ} (hM : 1 ≤ M) (cfg : Alg4Cfg M) (p : Fin M) :
    List (SharedStep (Fin M) (Fin (ceilTwoSqrt M))) :=
  let m := ceilTwoSqrt M
  have hm : 0 < m := by have := two_le_ceilTwoSqrt hM; omega
  let toReg (j : ℕ) : Fin m := ⟨min (j - 1) (m - 1), by omega⟩
  match (cfg.proc p).pc with
  | .whileRead j | .forCheckSeq j | .forCheckRnd j => [{ proc := p, obj := toReg j, kind := .read }]
  | .forCheckNext _ => [{ proc := p, obj := toReg ((cfg.proc p).myrnd + 1), kind := .read }]
  | .forWrite8 j | .forWrite11 j => [{ proc := p, obj := toReg j, kind := .update }]
  | .scan => (List.finRange m).map (fun r => { proc := p, obj := r, kind := .read })
  | .afterScan =>
      match (cfg.proc p).localR ((cfg.proc p).myrnd + 1) with
      | none => [{ proc := p, obj := toReg ((cfg.proc p).myrnd + 1), kind := .update }]
      | some _ => []
  | .done _ => []

/-- Collect all `SharedStep` memory accesses across an Algorithm 4 schedule `sched`. -/
def alg4SharedSteps {M : ℕ} (hM : 1 ≤ M) (cfg : Alg4Cfg M) :
    List (Fin M) → List (SharedStep (Fin M) (Fin (ceilTwoSqrt M)))
  | [] => []
  | p :: ps => alg4StepSharedSteps hM cfg p ++ alg4SharedSteps hM (alg4Step cfg p).1 ps

/-- **Lemma 6.5 (Space Complexity of Algorithm 4 — Repaired via `[HelmiHPW11-E1]`):**
For every `M ≥ 1` and every asynchronous execution `sched : List (Fin M)` of Algorithm 4:
1. For every step `t` and every `k ≥ ceilTwoSqrt M`, `R[k] = ⊥` (register `R[ceilTwoSqrt M]` is
   NEVER written, serving as the sentinel!),
2. Every accessed register index lies strictly within `1 .. ceilTwoSqrt M`,
3. `allocateOnUseSpace (alg4SharedSteps hM (alg4InitCfg M) sched) ≤ ceilTwoSqrt M`. -/
theorem lemma_6_5_alg4_space_bound {M : ℕ} (hM : 1 ≤ M) (sched : List (Fin M)) :
    (∀ t k, ceilTwoSqrt M ≤ k → (alg4CfgAt sched t).mem k = none) ∧
    (∀ t (p : Fin M),
      match ((alg4CfgAt sched t).proc p).pc with
      | .whileRead j => 1 ≤ j ∧ j ≤ ceilTwoSqrt M
      | .forCheckNext j | .forCheckSeq j | .forWrite8 j | .forCheckRnd j | .forWrite11 j =>
          1 ≤ j ∧ j < ceilTwoSqrt M ∧ ((alg4CfgAt sched t).proc p).myrnd + 1 ≤ ceilTwoSqrt M
      | .scan | .afterScan => ((alg4CfgAt sched t).proc p).myrnd + 1 ≤ ceilTwoSqrt M
      | .done _ => True) ∧
    allocateOnUseSpace (alg4SharedSteps hM (alg4InitCfg M) sched) ≤ ceilTwoSqrt M := by
  have hm2 := two_le_ceilTwoSqrt hM
  have h1 : ∀ t k, ceilTwoSqrt M ≤ k → (alg4CfgAt sched t).mem k = none := fun t k hk => by
    by_contra hne
    have hsome_t : ((alg4CfgAt sched t).mem k).isSome := by
      cases hm : (alg4CfgAt sched t).mem k with | none => exact False.elim (hne hm) | some _ => rfl
    have hsome_end : ((alg4CfgAt sched sched.length).mem k).isSome := by
      by_cases htl : t ≤ sched.length
      · exact (claim_6_1_acd sched).2 t sched.length k htl hsome_t
      · rw [alg4CfgAt_eq_of_ge sched (by omega)] at hsome_t; exact hsome_t
    cases hmk : (alg4CfgAt sched sched.length).mem k with
    | none => rw [hmk] at hsome_end; simp at hsome_end
    | some rv =>
        obtain ⟨w, hw, l, _, hwi, _⟩ := (alg4TraceProps_holds sched).val_origin sched.length k rv hmk
        have hk_le_Φ : k ≤ alg4MaxPhase sched := le_trans (claim_6_8 sched hw hwi).2 (alg4PhaseAt_le_iff sched w 0).2
        have h610 := claim_6_10 sched; have h613 := claim_6_13_alg4 sched
        rcases eq_or_lt_of_le hk_le_Φ with rfl | hk_lt
        · have := claim613_published_2M_gap_and_repair.2.2.1 M (alg4MaxPhase sched) hM
            (le_trans (h610.2 (by omega) hsome_end) h613); omega
        · have := claim613_published_2M_gap_and_repair.2.2.2 M (alg4MaxPhase sched) hM (by omega)
            (le_trans h610.1 h613); omega
  refine ⟨h1, fun t p => ?_, by
    simpa [Fintype.card_fin] using allocateOnUseSpace_le_fintype_card (alg4SharedSteps hM (alg4InitCfg M) sched)⟩
  have hpc := ((claim_6_1_acd sched).1 t).pc_ok p; dsimp only at hpc
  cases hst : ((alg4CfgAt sched t).proc p).pc with
  | whileRead j =>
      rw [hst] at hpc; refine ⟨hpc.1, ?_⟩; by_contra hgt
      have hs := hpc.2 (ceilTwoSqrt M) (by omega) (by omega); rw [h1 t (ceilTwoSqrt M) le_rfl] at hs; simp at hs
  | forCheckNext _ | forCheckSeq _ | forWrite8 _ | forCheckRnd _ | forWrite11 _ =>
      rw [hst] at hpc
      have hmy_lt : ((alg4CfgAt sched t).proc p).myrnd < ceilTwoSqrt M := by
        by_contra hge; have hs := hpc.2.2.2.1 (ceilTwoSqrt M) (by omega) (by omega)
        rw [h1 t (ceilTwoSqrt M) le_rfl] at hs; simp at hs
      exact ⟨hpc.1, by omega, by omega⟩
  | scan =>
      rw [hst] at hpc; by_contra hgt
      have hs := hpc (ceilTwoSqrt M) (by omega) (by omega); rw [h1 t (ceilTwoSqrt M) le_rfl] at hs; simp at hs
  | afterScan =>
      rw [hst] at hpc; by_contra hgt
      have hs := hpc.1 (ceilTwoSqrt M) (by omega) (by omega); rw [h1 t (ceilTwoSqrt M) le_rfl] at hs; simp at hs
  | done _ => trivial

/-- Pure-`ℕ` wait-freedom step rank for an Algorithm 4 invocation (initially `6 * m`, strictly
decreasing on every non-done step, reaching `0` at `.done`). -/
def alg4StepRank {M : ℕ} (m : ℕ) (st : Alg4ProcState M) : ℕ :=
  match st.pc with
  | .whileRead j => 5 * m + (m + 1 - j)
  | .forCheckNext j => 5 * (m - j) + 5
  | .forCheckSeq j => 5 * (m - j) + 4
  | .forWrite8 j => 5 * (m - j) + 3
  | .forCheckRnd j => 5 * (m - j) + 2
  | .forWrite11 j => 5 * (m - j) + 1
  | .scan => 2
  | .afterScan => 1
  | .done _ => 0

/-- Projection of `alg4Trace sched` to Module 1's `WriteHistory (ceilTwoSqrt M) (Option (Alg4RegVal M))`
for inline `0`-BB ABA-free double-collect `scan`. -/
def alg4WriteHistory {M : ℕ} (_hM : 1 ≤ M) (sched : List (Fin M)) :
    WriteHistory (ceilTwoSqrt M) (Option (Alg4RegVal M)) :=
  (alg4Trace sched).map fun ev =>
    match ev.writeInfo with
    | some (_, j, rv) =>
        if h : 1 ≤ j ∧ j ≤ ceilTwoSqrt M then some (⟨j - 1, by omega⟩, some rv) else none
    | none => none

/-- **Lemma 6.14 (Wait-Freedom of Algorithm 4 with Inline `0`-BB Double-Collect `scan`):**
For every `M ≥ 1` and every schedule `sched : List (Fin M)`:
1. Every invocation starts at rank `6 * ceilTwoSqrt M` and strictly decreases `alg4StepRank` on
   every non-`done` step (terminating in `≤ 6 * ceilTwoSqrt M` non-scan own steps),
2. `alg4WriteHistory hM sched` is **ABA-free** (`IsABAFree (fun _ => none)`), matches
   `(alg4CfgAt sched t).mem (r.1 + 1)` at every step `t`, and contains at most
   `M * (ceilTwoSqrt M - 1)` total writes,
3. Consequently, Module 1's inline double-collect `scan` is **linearizable** and **wait-free**
   (succeeding within `M * (ceilTwoSqrt M - 1) + 2` collects). -/
theorem lemma_6_14_alg4_wait_free {M : ℕ} (hM : 1 ≤ M) (sched : List (Fin M)) :
    (∀ p : Fin M, alg4StepRank (ceilTwoSqrt M) ((alg4InitCfg M).proc p) = 6 * ceilTwoSqrt M) ∧
    (∀ (t : ℕ) (ht : t < sched.length),
      (∀ ts, ((alg4CfgAt sched t).proc (sched[t]'ht)).pc ≠ .done ts) →
      alg4StepRank (ceilTwoSqrt M) ((alg4CfgAt sched (t + 1)).proc (sched[t]'ht)) <
        alg4StepRank (ceilTwoSqrt M) ((alg4CfgAt sched t).proc (sched[t]'ht))) ∧
    IsABAFree (fun _ : Fin (ceilTwoSqrt M) => (none : Option (Alg4RegVal M))) (alg4WriteHistory hM sched) ∧
    (∀ t (r : Fin (ceilTwoSqrt M)),
      memAfter (fun _ => none) (alg4WriteHistory hM sched) t r = (alg4CfgAt sched t).mem (r.1 + 1)) ∧
    totalWrites (alg4WriteHistory hM sched) ≤ M * (ceilTwoSqrt M - 1) ∧
    (∀ (c₁ c₂ : Collect (ceilTwoSqrt M)), c₁.endIdx ≤ c₂.startIdx →
      c₁.view (fun _ => none) (alg4WriteHistory hM sched) =
        c₂.view (fun _ => none) (alg4WriteHistory hM sched) →
      ∀ tStar, c₁.endIdx ≤ tStar → tStar ≤ c₂.startIdx →
        (fun r : Fin (ceilTwoSqrt M) => (alg4CfgAt sched tStar).mem (r.1 + 1)) =
          c₁.view (fun _ => none) (alg4WriteHistory hM sched)) ∧
    (∀ cs : Fin (M * (ceilTwoSqrt M - 1) + 2) → Collect (ceilTwoSqrt M),
      (∀ k : Fin (M * (ceilTwoSqrt M - 1) + 1), (cs k.castSucc).endIdx ≤ (cs k.succ).startIdx) →
      ∃ k : Fin (M * (ceilTwoSqrt M - 1) + 1),
        (cs k.castSucc).view (fun _ => none) (alg4WriteHistory hM sched) =
          (cs k.succ).view (fun _ => none) (alg4WriteHistory hM sched)) := by
  have hm2 := two_le_ceilTwoSqrt hM; have hsp := lemma_6_5_alg4_space_bound hM sched
  have hinit : ∀ p : Fin M, alg4StepRank (ceilTwoSqrt M) ((alg4InitCfg M).proc p) = 6 * ceilTwoSqrt M :=
    fun _ => by simp [alg4StepRank, alg4InitCfg]; omega
  have hrank : ∀ (t : ℕ) (ht : t < sched.length),
      (∀ ts, ((alg4CfgAt sched t).proc (sched[t]'ht)).pc ≠ .done ts) →
      alg4StepRank (ceilTwoSqrt M) ((alg4CfgAt sched (t + 1)).proc (sched[t]'ht)) <
        alg4StepRank (ceilTwoSqrt M) ((alg4CfgAt sched t).proc (sched[t]'ht)) := fun t ht hnd => by
    have hbd := hsp.2.1 t (sched[t]'ht)
    have hpc_ok := ((claim_6_1_acd sched).1 t).pc_ok (sched[t]'ht); dsimp only at hpc_ok
    rw [alg4CfgAt_succ sched t ht]; unfold alg4Step
    cases hst : (alg4CfgAt sched t).proc (sched[t]'ht) with
    | mk pc myrnd localR =>
        simp only [hst] at hbd hpc_ok hnd ⊢
        cases pc with
        | whileRead j =>
            cases hv : (alg4CfgAt sched t).mem j with
            | some _ =>
                have hj_lt : j < ceilTwoSqrt M := by
                  by_contra hge; have := hsp.1 t j (by omega); rw [hv] at this; cases this
                simp only [hv, ↓reduceIte, alg4StepRank]; omega
            | none => simp only [hv, ↓reduceIte]; split_ifs <;> simp only [alg4StepRank] <;> omega
        | forCheckNext _ => cases hv : (alg4CfgAt sched t).mem (myrnd + 1) <;> simp [alg4StepRank]
        | forCheckSeq _ => simp only [↓reduceIte]; split_ifs <;> simp only [alg4StepRank] <;> omega
        | forWrite8 _ | scan => simp [alg4StepRank]
        | forCheckRnd _ | forWrite11 _ => simp only [alg4NextFor]; split_ifs <;> simp only [alg4StepRank] <;> omega
        | afterScan => cases hlr : localR (myrnd + 1) <;> simp [alg4StepRank]
        | done ts => exact False.elim (hnd ts rfl)
  have hlenH : (alg4WriteHistory hM sched).length = sched.length := by simp [alg4WriteHistory]
  have hgetH : ∀ (t : ℕ) (ht : t < (alg4WriteHistory hM sched).length), (alg4WriteHistory hM sched)[t]'ht =
      match ((alg4Trace sched)[t]'(by rw [alg4Trace_length]; omega)).writeInfo with
      | some (_, j, rv) => if h : 1 ≤ j ∧ j ≤ ceilTwoSqrt M then some (⟨j - 1, by omega⟩, some rv) else none
      | none => none := fun _ _ => by simp [alg4WriteHistory]
  have hwrite_bounds : ∀ (t : ℕ) (ht : t < sched.length) {l j rv},
      ((alg4Trace sched)[t]'(by rw [alg4Trace_length]; exact ht)).writeInfo = some (l, j, rv) →
      1 ≤ j ∧ j < ceilTwoSqrt M := fun t ht l j rv hwi => by
    refine ⟨(claim_6_8 sched ht hwi).1, ?_⟩; by_contra hge
    have hwi' := hwi; rw [alg4Trace_getElem sched t ht] at hwi'
    have hmem := (alg4Step_writeInfo_cases (alg4CfgAt sched t) (sched[t]'ht) hwi').1
    rw [← alg4CfgAt_succ sched t ht, hsp.1 (t + 1) j (by omega)] at hmem; cases hmem
  have haba : IsABAFree (fun _ : Fin (ceilTwoSqrt M) => (none : Option (Alg4RegVal M)))
      (alg4WriteHistory hM sched) := by
    refine ⟨fun t ht r v hEq => ?_, fun t₁ t₂ ht₁ ht₂ r v₁ v₂ hlt h1 h2 => ?_⟩
    · rw [hgetH t ht] at hEq
      cases hwi : ((alg4Trace sched)[t]'(by rw [alg4Trace_length]; omega)).writeInfo with
      | none => simp [hwi] at hEq
      | some x =>
          rcases x with ⟨_, _, _⟩; simp only [hwi] at hEq; split_ifs at hEq
          simp only [Option.some.injEq, Prod.mk.injEq] at hEq; rw [← hEq.2]; exact Option.some_ne_none _
    · rw [hgetH t₁ ht₁] at h1; rw [hgetH t₂ ht₂] at h2
      cases hwi1 : ((alg4Trace sched)[t₁]'(by rw [alg4Trace_length]; omega)).writeInfo with
      | none => simp [hwi1] at h1
      | some x1 => cases hwi2 : ((alg4Trace sched)[t₂]'(by rw [alg4Trace_length]; omega)).writeInfo with
        | none => simp [hwi2] at h2
        | some x2 =>
            rcases x1 with ⟨_, j1, _⟩; rcases x2 with ⟨_, j2, _⟩; simp only [hwi1] at h1; simp only [hwi2] at h2
            split_ifs at h1; split_ifs at h2; simp only [Option.some.injEq, Prod.mk.injEq] at h1 h2
            have hj_eq : j1 = j2 := by
              have h1' := congrArg Fin.val h1.1; have h2' := congrArg Fin.val h2.1; dsimp only at h1' h2'; omega
            subst hj_eq; intro heq; rw [← h1.2, ← h2.2] at heq
            exact claim_6_1_b_unique_lastId sched (by omega) (by omega) hlt hwi1 hwi2
              (congrArg Alg4RegVal.lastId (Option.some.inj heq))
  have hmem_eq : ∀ t (r : Fin (ceilTwoSqrt M)),
      memAfter (fun _ => none) (alg4WriteHistory hM sched) t r = (alg4CfgAt sched t).mem (r.1 + 1) := fun t => by
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
        intro r; by_cases ht : t < sched.length
        · have htH : t < (alg4WriteHistory hM sched).length := by omega
          simp only [memAfter, List.getElem?_eq_getElem htH, hgetH t htH]
          cases hwi : ((alg4Trace sched)[t]'(by rw [alg4Trace_length]; exact ht)).writeInfo with
          | none =>
              rw [ih r, alg4CfgAt_succ sched t ht, alg4Step_mem_of_not_write]
              intro _ _ hEq; rw [← alg4Trace_getElem sched t ht, hwi] at hEq; cases hEq
          | some x =>
              rcases x with ⟨l, j, rv⟩; have hjb := hwrite_bounds t ht hwi
              dsimp only; split_ifs with hcond
              swap; · exact False.elim (hcond ⟨hjb.1, le_of_lt hjb.2⟩)
              dsimp only
              have hwi' := hwi; rw [alg4Trace_getElem sched t ht] at hwi'
              by_cases hrj : r = ⟨j - 1, by omega⟩
              · subst hrj; simp only [↓reduceIte]
                rw [show j - 1 + 1 = j by omega, alg4CfgAt_succ sched t ht, (alg4Step_writeInfo_cases _ _ hwi').1]
              · simp only [hrj, ↓reduceIte, ih r]; rw [alg4CfgAt_succ sched t ht, alg4Step_mem_of_not_write]
                intro _ _ hEq; rw [← alg4Trace_getElem sched t ht, hwi] at hEq
                exact (fun heq => hrj (Fin.ext (by dsimp only; omega)))
                  (Prod.mk.inj (Prod.mk.inj (Option.some.inj hEq)).2).1.symm
        · simp only [memAfter, List.getElem?_eq_none (show (alg4WriteHistory hM sched).length ≤ t by omega), ih r]
          rw [alg4CfgAt_succ_of_ge sched (by omega)]
  have htw : totalWrites (alg4WriteHistory hM sched) ≤ M * (ceilTwoSqrt M - 1) := by
    let H := alg4WriteHistory hM sched; have hHlen : H.length = sched.length := hlenH
    let S := Finset.univ.filter (fun idx : Fin H.length => (H[idx.1]'idx.2).isSome)
    have hcard_eq : ∀ (l : List (Option (Fin (ceilTwoSqrt M) × Option (Alg4RegVal M)))),
        totalWrites l = (Finset.univ.filter (fun idx : Fin l.length => (l[idx.1]'idx.2).isSome)).card := fun l => by
      induction l with
      | nil => simp [totalWrites]
      | cons a l ih =>
          rw [Finset.card_filter]
          change totalWrites (a :: l) = ∑ i : Fin (l.length + 1), if ((a :: l)[i.1]'i.2).isSome then 1 else 0
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ, ← Finset.card_filter]
          rw [← ih]; unfold totalWrites; cases a <;> simp [Nat.add_comm]
    rw [hcard_eq H]
    have hmap : ∀ idx ∈ S, ∃ pr : Fin M × Fin (ceilTwoSqrt M - 1), ∃ l rv,
        ((alg4Trace sched)[idx.1]'(by rw [alg4Trace_length]; omega)).writeInfo = some (l, pr.2.1 + 1, rv) ∧
        rv.lastId = pr.1 := fun idx hidx => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hidx; rw [hgetH idx.1 idx.2] at hidx
      cases hwi : ((alg4Trace sched)[idx.1]'(by rw [alg4Trace_length]; omega)).writeInfo with
      | none => simp [hwi] at hidx
      | some x =>
          rcases x with ⟨l, j, rv⟩; have hjb := hwrite_bounds idx.1 (by omega) hwi
          exact ⟨(rv.lastId, ⟨j - 1, by omega⟩), l, rv, by simp [show j - 1 + 1 = j by omega], rfl⟩
    classical
    let g : Fin H.length → Fin M × Fin (ceilTwoSqrt M - 1) := fun idx =>
      if h : idx ∈ S then (hmap idx h).choose else (⟨0, hM⟩, ⟨0, by omega⟩)
    have hinj : Set.InjOn g S := fun i₁ hi₁ i₂ hi₂ heq => by
      have h1 : i₁ ∈ S := hi₁; have h2 : i₂ ∈ S := hi₂; simp only [g, h1, h2, ↓reduceDIte] at heq
      obtain ⟨_, _, hwi1, hid1⟩ := (hmap i₁ h1).choose_spec; obtain ⟨_, _, hwi2, hid2⟩ := (hmap i₂ h2).choose_spec
      rw [heq] at hwi1 hid1
      rcases lt_trichotomy i₁.1 i₂.1 with hlt | hEq | hgt
      · exact False.elim (claim_6_1_b_unique_lastId sched (by omega) (by omega) hlt hwi1 hwi2 (hid1.trans hid2.symm))
      · exact Fin.ext hEq
      · exact False.elim (claim_6_1_b_unique_lastId sched (by omega) (by omega) hgt hwi2 hwi1 (hid2.trans hid1.symm))
    calc S.card = (S.image g).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin M × Fin (ceilTwoSqrt M - 1))).card := Finset.card_le_univ _
      _ = M * (ceilTwoSqrt M - 1) := by simp [Fintype.card_prod]
  refine ⟨hinit, hrank, haba, hmem_eq, htw, fun c₁ c₂ hseq heq tStar ht1 ht2 => ?_,
    fun cs hseq => doubleCollect_terminates (fun _ => none) (alg4WriteHistory hM sched) htw cs hseq⟩
  have hlin := doubleCollect_linearizable (fun _ => none) (alg4WriteHistory hM sched) haba c₁ c₂ hseq heq tStar ht1 ht2
  funext r; rw [← hmem_eq tStar r]; exact congrFun hlin r

/-- **Theorem 1.3 (Helmi–Higham–Pacheco–Woelfel, PODC 2011 / JACM 2014 — Optimal One-Shot Upper Bound):**
For every `M ≥ 1`, Algorithms 3 & 4 implement a wait-free timestamp object for up to `M` `getTS`
invocations using at most `ceilTwoSqrt M` (`≤ 2 * ceilSqrt M`) atomic MWMR registers, satisfying:
1. Exact happens-before ordering (`Lemma 6.4`),
2. Strict space bound `allocateOnUseSpace ≤ ceilTwoSqrt M ≤ 2 * ceilSqrt M` with sentinel
   `R[ceilTwoSqrt M] = ⊥` (`Lemma 6.5`),
3. Wait-freedom with `≤ 6 * ceilTwoSqrt M` non-scan own steps per invocation and inline `0`-BB
   ABA-free double-collect `scan` completing in `≤ M * (ceilTwoSqrt M - 1) + 2` collects (`Lemma 6.14`). -/
theorem theorem_1_3_one_shot_upper_bound {M : ℕ} (hM : 1 ≤ M) :
    (ceilTwoSqrt M ≤ 2 * ceilSqrt M) ∧
    (∀ (sched₁ sched₂ : List (Fin M)) (p q : Fin M) (ts_p ts_q : ℕ × ℕ),
      ((alg4CfgAt (sched₁ ++ sched₂) sched₁.length).proc p).pc = .done ts_p →
      ((alg4CfgAt (sched₁ ++ sched₂) sched₁.length).proc q).pc = .whileRead 1 →
      ((alg4CfgAt (sched₁ ++ sched₂) (sched₁.length + sched₂.length)).proc q).pc = .done ts_q →
      alg3Compare ts_p ts_q = true ∧ alg3Compare ts_q ts_p = false) ∧
    (∀ sched : List (Fin M),
      (∀ t k, ceilTwoSqrt M ≤ k → (alg4CfgAt sched t).mem k = none) ∧
      allocateOnUseSpace (alg4SharedSteps hM (alg4InitCfg M) sched) ≤ ceilTwoSqrt M ∧
      IsABAFree (fun _ : Fin (ceilTwoSqrt M) => (none : Option (Alg4RegVal M)))
        (alg4WriteHistory hM sched) ∧
      totalWrites (alg4WriteHistory hM sched) ≤ M * (ceilTwoSqrt M - 1)) := by
  refine ⟨ceilTwoSqrt_le_two_mul_ceilSqrt M,
    fun s₁ s₂ p q tp tq hp hq1 hq2 => lemma_6_4_alg4_happens_before s₁ s₂ p q tp tq hp hq1 hq2,
    fun sched => ?_⟩
  have h65 := lemma_6_5_alg4_space_bound hM sched
  have h614 := lemma_6_14_alg4_wait_free hM sched
  exact ⟨h65.1, h65.2.2, h614.2.2.1, h614.2.2.2.2.1⟩

end PNP.HelmiHPW11OneShotAlgorithmsTheorem
