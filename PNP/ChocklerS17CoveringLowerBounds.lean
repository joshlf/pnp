/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.ChenWei16RegisterModelCore
import PNP.IRT22AnonElectionModelCore
import PNP.AspnesHT18AbortableLockCore
import PNP.ChocklerS17FaultProneModelCore

/-!
# Covering Space Lower Bounds for Fault-Tolerant Register Emulations (Chockler & Spiegelman, 2017)

Complete mechanization of the covering lower-bound engine and space-complexity theorems from
Section 3.2 and Appendix C of:
- Gregory Chockler and Alexander Spiegelman, *Space Complexity of Fault Tolerant Register
  Emulations*, *PODC 2017*, `https://doi.org/10.1145/3087801.3087824`
  (full version: `arXiv:1705.07212`).

## Main Results and Audited Repairs

1. **`Claim 1` & `Lemma 3` (`claim1_Q_union_M_le_f`, `lemma3_write_terminates`):**
   - Stability of `M_i` bounds `|Q_i ∪ M_i| ≤ f`; crashing `Q_i(t₀) ∪ M_i(t₀)` at `t₀` and
     replaying the solo obstruction-free extension terminates `W_i` under `Ad_i`.
2. **`Lemma 4` & `Corollary 2` (`lemma4_writes_gt_2f_servers`, `corollary2_Q_card_eq_f`):**
   - Any complete `W_i` writing `v_i ≠ v_{i-1}` under `Ad_i` triggers low-level writes on newly
     written base registers across strictly more than `2f` distinct servers, forcing `|Q_i(t_r)| = f`.
3. **Repaired `Lemma 1 (extended)` (`lemma1_drain_gI_empty`, `lemma1_extended`):**
   - Unconditional repair of the paper's `p. 8` induction-step bug (`|Q_i(t_r)| = f` and
     `|F_i| - |Q_i| ≤ 1` do not force `|F_i(t_r)| = f + 1`): proves `G_i(t') = ∅` for all
     `t' ≥ t_r` in both cases (`|F_i(t')| ≤ f` and `|F_i(t')| = f + 1`), draining
     `δ(Cov_i) ∩ F = ∅` unconditionally and establishing clauses `(a)–(e)` plus `pointContention = 1`
     under explicit `|Vals| ≥ k + 1` (`Function.Injective vals`).
4. **Repaired `Theorem 1` (`theorem1_rw_space_lower_bound`):**
   - Proves `(usedRegs A).card ≥ k * f + ⌈k * f / (|S| - (f + 1))⌉ * (f + 1)` using a subset
     `F' ⊆ G` of exact size `f + 1` (handling `|G| > f + 1`).
5. **Appendix C `Theorems 5–8`:**
   - `Theorem 5` (`theorem5_servers_ge_2f_plus_one`): `|S| ≥ 2f + 1` unconditionally.
   - `Theorem 6` (`theorem6_k_per_server_at_2f_plus_one`): at `|S| = 2f + 1`, every server hosts
     at least `k` used registers.
   - `Theorem 7` (`theorem7_bounded_capacity_servers`): holds for all `|S| ≥ 2f + 1` (improving
     the paper's `|S| > 2f + 1` side condition), proving `|S| ≥ ⌈k * f / m⌉ + f + 1`.
   - `Theorem 8` (`theorem8_non_adaptive_point_contention`): sequential run with point contention
     `1` and allocate-on-use space `≥ k * f`, refuting point-contention adaptive resource complexity.
6. **Negative Controls / Errata Refutations:**
   - Refutation of `Lemma 1`'s published `|F_i(t_r)| = f + 1` deduction, `|G| > f + 1` witness,
     singleton-domain `0`-register emulation, `n = 2f` partition witness, and `1`-short `Theorem 7`
     witness.
-/

set_option autoImplicit false

namespace PNP.ChocklerS17CoveringLowerBounds

open PNP.ChenWei16RegisterModelCore
open PNP.IRT22AnonElectionModelCore
open PNP.AspnesHT18AbortableLockCore
open PNP.ChocklerS17FaultProneModelCore

/-! ## Section 1: `Claim 1`, `HLLog` Helpers, and `Lemma 3` -/

/-- The read/write register space lower bound formula from `Theorem 1`:
`k * f + ⌈k * f / (n - (f + 1))⌉ * (f + 1)`. -/
def rwLowerBound (k f n : ℕ) : ℕ :=
  k * f + ceilDiv (k * f) (n - (f + 1)) * (f + 1)

/-- Helper: `stepHLLog` never modifies `writes` on non-write actions. -/
theorem stepHLLog_writes_of_nonWrite {k : ℕ} {S B Val RegVal LState : Type}
    (A : FaultProneAlg k S B Val RegVal LState) (cfg : Cfg A) (log : HLLog k Val)
    {a : StepAct k S Val}
    (h1 : ∀ i v, a ≠ .invokeWrite i v) (h2 : ∀ i, a ≠ .returnWrite i) :
    (stepHLLog A cfg log a).writes = log.writes := by
  cases a with
  | invokeWrite i v => exact False.elim (h1 i v rfl)
  | returnWrite i => exact False.elim (h2 i rfl)
  | invokeRead _ => rfl
  | trigger _ => rfl
  | linOp _ => rfl
  | respond _ => rfl
  | returnRead c =>
    simp only [stepHLLog]
    cases A.nextAction c (cfg.clientState c) <;> rfl
  | crashServer _ => rfl
  | crashClient _ => rfl

/-- Helper: `stepHLLog` never modifies `reads` on non-read actions. -/
theorem stepHLLog_reads_of_nonRead {k : ℕ} {S B Val RegVal LState : Type}
    (A : FaultProneAlg k S B Val RegVal LState) (cfg : Cfg A) (log : HLLog k Val)
    {a : StepAct k S Val}
    (h1 : ∀ c, a ≠ .invokeRead c) (h2 : ∀ c, a ≠ .returnRead c) :
    (stepHLLog A cfg log a).reads = log.reads := by
  cases a with
  | invokeRead c => exact False.elim (h1 c rfl)
  | returnRead c => exact False.elim (h2 c rfl)
  | invokeWrite _ _ => rfl
  | trigger _ => rfl
  | linOp _ => rfl
  | respond _ => rfl
  | returnWrite _ => rfl
  | crashServer _ => rfl
  | crashClient _ => rfl

/-- Helper: `stepHLLog` increments `stepIdx` by exactly `1`. -/
theorem stepHLLog_stepIdx {k : ℕ} {S B Val RegVal LState : Type}
    (A : FaultProneAlg k S B Val RegVal LState) (cfg : Cfg A) (log : HLLog k Val)
    (a : StepAct k S Val) :
    (stepHLLog A cfg log a).stepIdx = log.stepIdx + 1 := by
  cases a with
  | returnRead c =>
    simp only [stepHLLog]
    cases A.nextAction c (cfg.clientState c) <;> rfl
  | _ => rfl

/-- Helper: `extractHLLogAux` advances `stepIdx` by `tr.length` on valid traces. -/
theorem extractHLLogAux_stepIdx {k : ℕ} {S B Val RegVal LState : Type}
    [DecidableEq S] [DecidableEq B] (A : FaultProneAlg k S B Val RegVal LState)
    (cfg cfg' : Cfg A) (log : HLLog k Val) (tr : List (StepAct k S Val))
    (hex : execTrace A cfg tr = some cfg') :
    (extractHLLogAux A cfg log tr).stepIdx = log.stepIdx + tr.length := by
  induction tr generalizing cfg log with
  | nil => simp [extractHLLogAux]
  | cons a rest ih =>
    simp only [execTrace] at hex
    cases h : stepCfg A cfg a with
    | none => simp [h] at hex
    | some mid =>
      simp only [h] at hex
      simp only [extractHLLogAux, h, List.length_cons]
      rw [ih mid (stepHLLog A cfg log a) hex, stepHLLog_stepIdx]
      omega

/-- Helper: a trace with no `invokeWrite`/`returnWrite` leaves `writes` unchanged in `HLLog`. -/
theorem extractHLLogAux_writes_of_noWrite {k : ℕ} {S B Val RegVal LState : Type}
    [DecidableEq S] [DecidableEq B] (A : FaultProneAlg k S B Val RegVal LState)
    (cfg cfg' : Cfg A) (log : HLLog k Val) (tr : List (StepAct k S Val))
    (hex : execTrace A cfg tr = some cfg')
    (hnoW : ∀ a ∈ tr, (∀ i v, a ≠ .invokeWrite i v) ∧ (∀ i, a ≠ .returnWrite i)) :
    (extractHLLogAux A cfg log tr).writes = log.writes := by
  induction tr generalizing cfg log with
  | nil => rfl
  | cons a rest ih =>
    simp only [execTrace] at hex
    cases h : stepCfg A cfg a with
    | none => simp [h] at hex
    | some mid =>
      simp only [h] at hex
      simp only [extractHLLogAux, h]
      have ha := hnoW a List.mem_cons_self
      rw [ih mid _ hex (fun b hb => hnoW b (List.mem_cons_of_mem a hb)),
        stepHLLog_writes_of_nonWrite A cfg log ha.1 ha.2]

/-- Helper: a trace with no `invokeRead`/`returnRead` leaves `reads` unchanged in `HLLog`. -/
theorem extractHLLogAux_reads_of_noRead {k : ℕ} {S B Val RegVal LState : Type}
    [DecidableEq S] [DecidableEq B] (A : FaultProneAlg k S B Val RegVal LState)
    (cfg cfg' : Cfg A) (log : HLLog k Val) (tr : List (StepAct k S Val))
    (hex : execTrace A cfg tr = some cfg')
    (hnoR : ∀ a ∈ tr, (∀ c, a ≠ .invokeRead c) ∧ (∀ c, a ≠ .returnRead c)) :
    (extractHLLogAux A cfg log tr).reads = log.reads := by
  induction tr generalizing cfg log with
  | nil => rfl
  | cons a rest ih =>
    simp only [execTrace] at hex
    cases h : stepCfg A cfg a with
    | none => simp [h] at hex
    | some mid =>
      simp only [h] at hex
      simp only [extractHLLogAux, h]
      have ha := hnoR a List.mem_cons_self
      rw [ih mid _ hex (fun b hb => hnoR b (List.mem_cons_of_mem a hb)),
        stepHLLog_reads_of_nonRead A cfg log ha.1 ha.2]

/-- Helper: a trace with no high-level actions leaves `writes`, `reads`, and `maxContention`
unchanged when `activeCount log ≤ log.maxContention`. -/
theorem extractHLLogAux_unchanged_of_noHL {k : ℕ} {S B Val RegVal LState : Type}
    [DecidableEq S] [DecidableEq B] (A : FaultProneAlg k S B Val RegVal LState)
    (cfg cfg' : Cfg A) (log : HLLog k Val) (tr : List (StepAct k S Val))
    (hex : execTrace A cfg tr = some cfg')
    (hnoHL : ∀ a ∈ tr, (∀ i v, a ≠ .invokeWrite i v) ∧ (∀ i, a ≠ .returnWrite i) ∧
      (∀ c, a ≠ .invokeRead c) ∧ (∀ c, a ≠ .returnRead c))
    (hact : activeCount log ≤ log.maxContention) :
    (extractHLLogAux A cfg log tr).writes = log.writes ∧
    (extractHLLogAux A cfg log tr).reads = log.reads ∧
    (extractHLLogAux A cfg log tr).maxContention = log.maxContention := by
  induction tr generalizing cfg log with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons a rest ih =>
    simp only [execTrace] at hex
    cases h : stepCfg A cfg a with
    | none => simp [h] at hex
    | some mid =>
      simp only [h] at hex
      simp only [extractHLLogAux, h]
      have ha := hnoHL a List.mem_cons_self
      have hw : (stepHLLog A cfg log a).writes = log.writes :=
        stepHLLog_writes_of_nonWrite A cfg log ha.1 ha.2.1
      have hr : (stepHLLog A cfg log a).reads = log.reads :=
        stepHLLog_reads_of_nonRead A cfg log ha.2.2.1 ha.2.2.2
      have hmc : (stepHLLog A cfg log a).maxContention = log.maxContention := by
        have hstepEq : stepHLLog A cfg log a =
            { log with
              stepIdx := log.stepIdx + 1
              maxContention := max log.maxContention (activeCount log) } := by
          cases a with
          | invokeWrite i v => exact False.elim (ha.1 i v rfl)
          | returnWrite i => exact False.elim (ha.2.1 i rfl)
          | invokeRead c => exact False.elim (ha.2.2.1 c rfl)
          | returnRead c => exact False.elim (ha.2.2.2 c rfl)
          | _ => rfl
        rw [hstepEq]
        simp [Nat.max_eq_left hact]
      have hact' : activeCount (stepHLLog A cfg log a) ≤ (stepHLLog A cfg log a).maxContention := by
        simp only [activeCount, hw, hr, hmc]
        exact hact
      obtain ⟨h1, h2, h3⟩ := ih mid (stepHLLog A cfg log a) hex
        (fun b hb => hnoHL b (List.mem_cons_of_mem a hb)) hact'
      exact ⟨h1.trans hw, h2.trans hr, h3.trans hmc⟩

/-- Action-level predicate stating `a` is not a high-level invoke/return step. -/
private abbrev NoHLAct {k : ℕ} {S Val : Type} (a : StepAct k S Val) : Prop :=
  (∀ i v, a ≠ .invokeWrite i v) ∧ (∀ i, a ≠ .returnWrite i) ∧
  (∀ c, a ≠ .invokeRead c) ∧ (∀ c, a ≠ .returnRead c)

private theorem noHLAct_trigger {k : ℕ} {S Val : Type} (c : Client k) :
    NoHLAct (S := S) (Val := Val) (.trigger c) := by
  simp [NoHLAct]

private theorem noHLAct_linOp {k : ℕ} {S Val : Type} (id : OpId k) :
    NoHLAct (S := S) (Val := Val) (.linOp id) := by
  simp [NoHLAct]

private theorem noHLAct_respond {k : ℕ} {S Val : Type} (id : OpId k) :
    NoHLAct (S := S) (Val := Val) (.respond id) := by
  simp [NoHLAct]

private theorem noHLAct_crashServer {k : ℕ} {S Val : Type} (s : S) :
    NoHLAct (k := k) (Val := Val) (.crashServer s) := by
  simp [NoHLAct]

private theorem noHLAct_crashClient {k : ℕ} {S Val : Type} (c : Client k) :
    NoHLAct (S := S) (Val := Val) (.crashClient c) := by
  simp [NoHLAct]

private theorem noWrite_reader_solo {k : ℕ} {S Val : Type} (r : ℕ)
    (bs : List (SoloBlock k S Val (.reader r))) :
    ∀ a ∈ StepAct.invokeRead (k := k) (S := S) (Val := Val) (.reader r) ::
        soloBlocksToTrace bs,
      (∀ j w, a ≠ .invokeWrite j w) ∧ (∀ j, a ≠ .returnWrite j) := by
  intro a ha
  rcases List.mem_cons.1 ha with rfl | ha'
  · simp
  · simp only [soloBlocksToTrace, List.mem_flatten, List.mem_map] at ha'
    obtain ⟨_, ⟨blk, _, rfl⟩, hmem⟩ := ha'
    cases blk with
    | trigger =>
      simp only [SoloBlock.toActs, List.mem_singleton] at hmem; subst hmem
      exact ⟨(noHLAct_trigger _).1, (noHLAct_trigger _).2.1⟩
    | returnWrite _ hc => cases hc
    | returnRead =>
      simp only [SoloBlock.toActs, List.mem_singleton] at hmem; subst hmem
      simp
    | completeOp _ =>
      simp only [SoloBlock.toActs, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact ⟨(noHLAct_linOp _).1, (noHLAct_linOp _).2.1⟩
      · exact ⟨(noHLAct_respond _).1, (noHLAct_respond _).2.1⟩

private theorem soloBlocks_crashedServers_eq {k : ℕ} {S B Val RegVal LState : Type}
    [DecidableEq S] [DecidableEq B] {A : FaultProneAlg k S B Val RegVal LState}
    {c : Client k} {bs : List (SoloBlock k S Val c)} {c1 c2 : Cfg A}
    (hx : execTrace A c1 (soloBlocksToTrace bs) = some c2) :
    c2.crashedServers = c1.crashedServers := by
  induction bs generalizing c1 with
  | nil => simp [soloBlocksToTrace, execTrace] at hx; subst hx; rfl
  | cons blk rs ihr =>
    simp only [soloBlocksToTrace, List.map_cons, List.flatten_cons] at hx
    rw [execTrace_append] at hx
    cases h1 : execTrace A c1 blk.toActs with
    | none => simp [h1] at hx
    | some cM =>
      simp only [h1] at hx
      refine (ihr hx).trans ?_
      cases blk with
      | trigger =>
        simp only [SoloBlock.toActs, execTrace] at h1
        cases hs : stepCfg A c1 (.trigger c) with
        | none => simp [hs] at h1
        | some c' =>
          simp only [hs, Option.some.injEq] at h1; subst h1
          simp only [stepCfg] at hs; split_ifs at hs
          cases hna : A.nextAction c (c1.clientState c) <;> simp [hna] at hs
          cases hs; rfl
      | returnWrite i hc =>
        simp only [SoloBlock.toActs, execTrace] at h1
        cases hs : stepCfg A c1 (.returnWrite i) with
        | none => simp [hs] at h1
        | some c' =>
          simp only [hs, Option.some.injEq] at h1; subst h1
          simp only [stepCfg] at hs; split_ifs at hs
          cases hop : c1.activeOp (.writer i) with
          | none => simp [hop] at hs
          | some ao =>
            cases ao <;>
              cases hna : A.nextAction (.writer i) (c1.clientState (.writer i)) <;>
              simp [hop, hna] at hs
            cases hs; rfl
      | returnRead =>
        simp only [SoloBlock.toActs, execTrace] at h1
        cases hs : stepCfg A c1 (.returnRead c) with
        | none => simp [hs] at h1
        | some c' =>
          simp only [hs, Option.some.injEq] at h1; subst h1
          simp only [stepCfg] at hs; split_ifs at hs
          cases hop : c1.activeOp c with
          | none => simp [hop] at hs
          | some ao =>
            cases ao <;> cases hna : A.nextAction c (c1.clientState c) <;> simp [hop, hna] at hs
            cases hs; rfl
      | completeOp seq =>
        simp only [SoloBlock.toActs, execTrace] at h1
        cases hs1 : stepCfg A c1 (.linOp (c, seq)) with
        | none => simp [hs1] at h1
        | some cM1 =>
          simp only [hs1] at h1
          cases hs2 : stepCfg A cM1 (.respond (c, seq)) with
          | none => simp [hs2] at h1
          | some c' =>
            simp only [hs2, Option.some.injEq] at h1; subst h1
            have h1e : cM1.crashedServers = c1.crashedServers := by
              simp only [stepCfg] at hs1
              cases hf : c1.pending.find? (fun p => decide (p.id = (c, seq))) with
              | none => simp [hf] at hs1
              | some _ => simp only [hf] at hs1; split_ifs at hs1; cases hs1; rfl
            have h2e : c'.crashedServers = cM1.crashedServers := by
              simp only [stepCfg] at hs2
              cases hf : cM1.pending.find? (fun p => decide (p.id = (c, seq))) with
              | none => simp [hf] at hs2
              | some q =>
                simp only [hf] at hs2
                cases ho : q.linOutcome with
                | none => simp [ho] at hs2
                | some _ => simp only [ho] at hs2; split_ifs at hs2; cases hs2; rfl
            exact h2e.trans h1e

private theorem adExec_tr_sub_covI_union_rr {k : ℕ} {S B Val RegVal LState : Type}
    [DecidableEq S] [DecidableEq B] {A : FaultProneAlg k S B Val RegVal LState}
    {F : Finset S} {f : ℕ} {C₀ : Finset (Client k)} {ci : Fin k} {cfg₀ : Cfg A}
    {st : AdState A}
    (hbase : AdBaseInv F f C₀ ci cfg₀)
    (hexec : AdExec F f C₀ (covRegs cfg₀) ci (initAdState cfg₀) st) :
    st.tr \ covRegs cfg₀ ⊆ covI (covRegs cfg₀) st ∪ st.rr := by
  induction hexec with
  | refl => simp [initAdState]
  | @tail stM stN h1M hst ih =>
    have hinvM := (lemma2_exec hbase (adInv_init hbase) h1M).1
    cases hst with
    | invokeWrite _ _ h =>
      simp only [stepCfg] at h; split_ifs at h
      cases hna : A.nextAction (.writer ci) (stM.cfg.clientState (.writer ci)) <;> simp [hna] at h
      cases h; exact ih
    | returnWrite _ h =>
      simp only [stepCfg] at h; split_ifs at h
      cases hop : stM.cfg.activeOp (.writer ci) with
      | none => simp [hop] at h
      | some ao =>
        cases ao <;>
          cases hna : A.nextAction (.writer ci) (stM.cfg.clientState (.writer ci)) <;>
          simp [hop, hna] at h
        cases h; exact ih
    | triggerRead b0 stL c' hna h =>
      simpa [covI, covRegs_triggerRead hna h] using ih
    | triggerWrite b0 w stL c' hna h =>
      have hceq := covRegs_triggerWrite hna h
      intro x hx
      rw [Finset.mem_sdiff, Finset.mem_insert] at hx
      rw [Finset.mem_union]
      rcases hx.1 with rfl | hxold
      · left; exact Finset.mem_sdiff.2 ⟨by rw [hceq]; exact Finset.mem_insert_self _ _, hx.2⟩
      · rcases Finset.mem_union.1 (ih (Finset.mem_sdiff.2 ⟨hxold, hx.2⟩)) with hc | hr
        · left; rw [covI, Finset.mem_sdiff] at hc ⊢
          exact ⟨by rw [hceq]; exact Finset.mem_insert_of_mem hc.1, hc.2⟩
        · exact Or.inr hr
    | respondRead p c' hp hread _ hex =>
      have heq := execTrace_pair_eq hinvM.hwf hp (hinvM.hunlin p hp) hex
      have hceq : covRegs c' = covRegs stM.cfg := by
        rw [heq]; ext x
        simp only [mem_covRegs_iff, mem_erasePending_iff hinvM.hwf.1]
        constructor
        · rintro ⟨q, ⟨hq, _⟩, rfl, hqw⟩; exact ⟨q, hq, rfl, hqw⟩
        · rintro ⟨q, hq, rfl, hqw⟩
          refine ⟨q, ⟨hq, ?_⟩, rfl, hqw⟩
          intro hid
          have hqp : q = p := by
            have hf1 := find?_pending_eq_some_of_mem hinvM.hwf.1 hq
            have hf2 := find?_pending_eq_some_of_mem hinvM.hwf.1 hp
            rw [hid] at hf1; rw [hf1] at hf2; exact Option.some.inj hf2
          subst hqp; simp [hread, isWriteOp] at hqw
      simpa [covI, hceq] using ih
    | respondWrite p w c' hp _ _ hex =>
      have heq := execTrace_pair_eq hinvM.hwf hp (hinvM.hunlin p hp) hex
      intro x hx
      rw [Finset.mem_union]
      rcases Finset.mem_union.1 (ih hx) with hc | hr
      · by_cases hxp : x = p.reg
        · subst hxp; right; simp [(Finset.mem_sdiff.1 hx).2]
        · left; rw [covI, Finset.mem_sdiff] at hc ⊢
          refine ⟨?_, hc.2⟩
          rw [heq, mem_covRegs_iff]
          obtain ⟨q, hq, rfl, hqw⟩ := (mem_covRegs_iff stM.cfg x).1 hc.1
          refine ⟨q, (mem_erasePending_iff hinvM.hwf.1 q).2 ⟨hq, ?_⟩, rfl, hqw⟩
          intro hid
          have hqp : q = p := by
            have hf1 := find?_pending_eq_some_of_mem hinvM.hwf.1 hq
            have hf2 := find?_pending_eq_some_of_mem hinvM.hwf.1 hp
            rw [hid] at hf1; rw [hf1] at hf2; exact Option.some.inj hf2
          subst hqp; exact hxp rfl
      · right
        split_ifs
        · exact hr
        · exact Finset.mem_insert_of_mem hr

/-- Composing a `ValidRun` with an `execTrace` extension yields a `ValidRun`. -/
private theorem validRun_append {k : ℕ} {S B Val RegVal LState : Type}
    [DecidableEq S] [DecidableEq B] {A : FaultProneAlg k S B Val RegVal LState}
    {tr₁ tr₂ : List (StepAct k S Val)} {cfg₁ cfg₂ : Cfg A}
    (h1 : ValidRun A tr₁ cfg₁) (h2 : execTrace A cfg₁ tr₂ = some cfg₂) :
    ValidRun A (tr₁ ++ tr₂) cfg₂ := by
  unfold ValidRun at h1 ⊢
  simp only [execTrace_append, h1, h2]

/-- Replay a `SoloBlock` read execution across `ClientIndist c` without requiring equal initial
step indices, showing both runs produce a complete read of `c` returning the exact same value
`v` and starting at `log₁.stepIdx + 1` and `log₂.stepIdx + 1` respectively. -/
theorem replay_soloRead_same_val {k : ℕ} {S B Val RegVal LState : Type}
    [DecidableEq S] [DecidableEq B] {A : FaultProneAlg k S B Val RegVal LState}
    {c : Client k} {cfg₁ cfg₂ cfg₁' cfg₂' : Cfg A}
    (bs : List (SoloBlock k S Val c))
    (hind : ClientIndist c cfg₁ cfg₂)
    (log₁ log₂ : HLLog k Val)
    (hreads1 : ∀ r ∈ log₁.reads, r.client = c → r.iv.endCfg.isSome)
    (hreads2 : ∀ r ∈ log₂.reads, r.client = c → r.iv.endCfg.isSome)
    (hex₁ : execTrace A cfg₁ (StepAct.invokeRead c :: soloBlocksToTrace bs) = some cfg₁')
    (hex₂ : execTrace A cfg₂ (StepAct.invokeRead c :: soloBlocksToTrace bs) = some cfg₂')
    (hret₁ : cfg₁'.activeOp c = none) :
    ∃ (r₁ r₂ : HLReadOp k Val) (v : Val) (e₁ e₂ : ℕ),
      r₁ ∈ (extractHLLogAux A cfg₁ log₁ (StepAct.invokeRead c :: soloBlocksToTrace bs)).reads ∧
      r₂ ∈ (extractHLLogAux A cfg₂ log₂ (StepAct.invokeRead c :: soloBlocksToTrace bs)).reads ∧
      r₁.retVal = some v ∧ r₂.retVal = some v ∧
      r₁.iv.startCfg = log₁.stepIdx + 1 ∧ r₂.iv.startCfg = log₂.stepIdx + 1 ∧
      r₁.iv.endCfg = some e₁ ∧ r₂.iv.endCfg = some e₂ := by
  have hgen : ∀ (bs' : List (SoloBlock k S Val c))
      (c1 c2 c1' c2' : Cfg A) (l1 l2 : HLLog k Val) (tS1 tS2 : ℕ),
      ClientIndist c c1 c2 →
      tS1 ≤ l1.stepIdx → tS2 ≤ l2.stepIdx →
      c1.activeOp c = some .read →
      (∃ pre1, l1.reads = pre1 ++ [⟨c, none, ⟨tS1, none, fun _ h => by cases h⟩⟩] ∧
        ∀ r ∈ pre1, r.client = c → r.iv.endCfg.isSome) →
      (∃ pre2, l2.reads = pre2 ++ [⟨c, none, ⟨tS2, none, fun _ h => by cases h⟩⟩] ∧
        ∀ r ∈ pre2, r.client = c → r.iv.endCfg.isSome) →
      execTrace A c1 (soloBlocksToTrace bs') = some c1' →
      execTrace A c2 (soloBlocksToTrace bs') = some c2' →
      c1'.activeOp c = none →
      ∃ (r₁ r₂ : HLReadOp k Val) (v : Val) (e₁ e₂ : ℕ),
        r₁ ∈ (extractHLLogAux A c1 l1 (soloBlocksToTrace bs')).reads ∧
        r₂ ∈ (extractHLLogAux A c2 l2 (soloBlocksToTrace bs')).reads ∧
        r₁.retVal = some v ∧ r₂.retVal = some v ∧
        r₁.iv.startCfg = tS1 ∧ r₂.iv.startCfg = tS2 ∧
        r₁.iv.endCfg = some e₁ ∧ r₂.iv.endCfg = some e₂ := by
    intro bs'
    induction bs' with
    | nil =>
      intro c1 _ c1' _ _ _ _ _ _ _ _ hact _ _ hx1 _ hnone
      simp only [soloBlocksToTrace, List.map_nil, List.flatten_nil, execTrace,
        Option.some.injEq] at hx1
      subst hx1; rw [hact] at hnone; cases hnone
    | cons blk rest ih =>
      intro c1 c2 c1' c2' l1 l2 tS1 tS2 hind' htle1 htle2 hact hp1 hp2 hx1 hx2 hnone
      have hfinish : ∀ (pre : List (HLReadOp k Val)) (v : Val) (tS t : ℕ) (ht : tS ≤ t),
          (∀ r ∈ pre, r.client = c → r.iv.endCfg.isSome) →
          finishLastRead c v t
            (pre ++ [⟨c, none, ⟨tS, none, fun _ h => by cases h⟩⟩]) =
          pre ++ [⟨c, some v, ⟨tS, some t, fun e he => by cases he; exact ht⟩⟩] := by
        intro pre v tS t ht hall
        induction pre with
        | nil => simp [finishLastRead, ht]
        | cons x xs ihp =>
          simp only [List.cons_append, finishLastRead]
          have hnot : ¬ (x.client = c ∧ x.iv.endCfg.isNone = true ∧ x.iv.startCfg ≤ t) := by
            rintro ⟨hc, hne, _⟩
            have hsome := hall x List.mem_cons_self hc
            cases hEnd : x.iv.endCfg <;> simp [hEnd] at hne hsome
          simp only [hnot, ↓reduceDIte]
          congr 1
          exact ihp (fun r hr => hall r (List.mem_cons_of_mem x hr))
      have hreads_mono : ∀ (ca : Cfg A) (la : HLLog k Val) (tr : List (StepAct k S Val))
          (r : HLReadOp k Val),
          r ∈ la.reads → r.iv.endCfg.isSome →
          r ∈ (extractHLLogAux A ca la tr).reads := by
        intro ca la tr r hr hsome
        induction tr generalizing ca la with
        | nil => exact hr
        | cons a rs ihr =>
          simp only [extractHLLogAux]
          cases hs : stepCfg A ca a with
          | none => exact hr
          | some ca' =>
            apply ihr ca' (stepHLLog A ca la a)
            cases a with
            | invokeRead c' => simp [stepHLLog, hr]
            | returnRead c' =>
              simp only [stepHLLog]
              cases A.nextAction c' (ca.clientState c') with
              | returnRead v _ =>
                have hflr : ∀ (ls : List (HLReadOp k Val)) (v0 : Val) (t0 : ℕ),
                    r ∈ ls → r.iv.endCfg.isSome → r ∈ finishLastRead c' v0 t0 ls := by
                  intro ls v0 t0 hmem hsm
                  induction ls with
                  | nil => cases hmem
                  | cons y ys ihls =>
                    simp only [finishLastRead]
                    rcases List.mem_cons.1 hmem with rfl | hmem'
                    · split_ifs with hcnd
                      · cases hE : r.iv.endCfg <;> simp [hE] at hsm hcnd
                      · exact List.mem_cons_self
                    · split_ifs
                      · exact List.mem_cons_of_mem _ hmem'
                      · exact List.mem_cons_of_mem _ (ihls hmem')
                exact hflr la.reads v (la.stepIdx + 1) hr hsome
              | _ => exact hr
            | _ => exact hr
      cases blk with
      | returnRead =>
        simp only [soloBlocksToTrace, List.map_cons, List.flatten_cons, SoloBlock.toActs,
          List.singleton_append, execTrace] at hx1 hx2
        cases hst1 : stepCfg A c1 (.returnRead c) with
        | none => simp [hst1] at hx1
        | some m1 =>
          cases hst2 : stepCfg A c2 (.returnRead c) with
          | none => simp [hst2] at hx2
          | some m2 =>
            simp only [hst1] at hx1; simp only [hst2] at hx2
            have hst1' := hst1
            simp only [stepCfg] at hst1'
            split_ifs at hst1'
            cases hna : A.nextAction c (c1.clientState c) <;> simp [hact, hna] at hst1'
            rename_i v st'
            have hna2 : A.nextAction c (c2.clientState c) = .returnRead v st' := by
              rw [← hind'.state_eq]; exact hna
            obtain ⟨pre1, hpre1, hall1⟩ := hp1
            obtain ⟨pre2, hpre2, hall2⟩ := hp2
            let rDone1 : HLReadOp k Val :=
              ⟨c, some v, ⟨tS1, some (l1.stepIdx + 1), fun e he => by cases he; omega⟩⟩
            let rDone2 : HLReadOp k Val :=
              ⟨c, some v, ⟨tS2, some (l2.stepIdx + 1), fun e he => by cases he; omega⟩⟩
            have hr1_in : rDone1 ∈ (stepHLLog A c1 l1 (.returnRead c)).reads := by
              simp only [stepHLLog, hna, hpre1]
              rw [hfinish pre1 v tS1 (l1.stepIdx + 1) (by omega) hall1]
              exact List.mem_append_right _ List.mem_cons_self
            have hr2_in : rDone2 ∈ (stepHLLog A c2 l2 (.returnRead c)).reads := by
              simp only [stepHLLog, hna2, hpre2]
              rw [hfinish pre2 v tS2 (l2.stepIdx + 1) (by omega) hall2]
              exact List.mem_append_right _ List.mem_cons_self
            refine ⟨rDone1, rDone2, v, l1.stepIdx + 1, l2.stepIdx + 1, ?_, ?_,
              rfl, rfl, rfl, rfl, rfl, rfl⟩
            · simp only [soloBlocksToTrace, List.map_cons, List.flatten_cons, SoloBlock.toActs,
                List.singleton_append, extractHLLogAux, hst1]
              exact hreads_mono m1 _ _ rDone1 hr1_in rfl
            · simp only [soloBlocksToTrace, List.map_cons, List.flatten_cons, SoloBlock.toActs,
                List.singleton_append, extractHLLogAux, hst2]
              exact hreads_mono m2 _ _ rDone2 hr2_in rfl
      | returnWrite i hc =>
        cases hc
        simp only [soloBlocksToTrace, List.map_cons, List.flatten_cons, SoloBlock.toActs,
          List.singleton_append, execTrace] at hx1
        cases hst1 : stepCfg A c1 (.returnWrite i) with
        | none => simp [hst1] at hx1
        | some m1 =>
          simp only [stepCfg] at hst1
          split_ifs at hst1
          simp [hact] at hst1
      | trigger =>
        simp only [soloBlocksToTrace, List.map_cons, List.flatten_cons, SoloBlock.toActs,
          List.singleton_append] at hx1 hx2 ⊢
        simp only [execTrace] at hx1 hx2
        cases hst1 : stepCfg A c1 (.trigger c) with
        | none => simp [hst1] at hx1
        | some m1 =>
          cases hst2 : stepCfg A c2 (.trigger c) with
          | none => simp [hst2] at hx2
          | some m2 =>
            simp only [hst1] at hx1; simp only [hst2] at hx2
            have hex1 : execTrace A c1 (SoloBlock.trigger (k := k) (S := S) (Val := Val)
                (c := c)).toActs = some m1 := by simp [SoloBlock.toActs, execTrace, hst1]
            obtain ⟨m2', hm2', hmind⟩ := replay_soloBlock hind' hex1
            have hm2eq : m2 = m2' := by
              simp only [SoloBlock.toActs, execTrace, hst2, Option.some.injEq] at hm2'; exact hm2'
            subst hm2eq
            have hact' : m1.activeOp c = some .read := by
              simp only [stepCfg] at hst1; split_ifs at hst1
              cases hna : A.nextAction c (c1.clientState c) <;> simp [hna] at hst1
              cases hst1; exact hact
            simp only [extractHLLogAux, hst1, hst2]
            exact ih m1 m2 c1' c2' (stepHLLog A c1 l1 (.trigger c))
              (stepHLLog A c2 l2 (.trigger c)) tS1 tS2 hmind
              (by simp [stepHLLog]; omega) (by simp [stepHLLog]; omega) hact'
              hp1 hp2 hx1 hx2 hnone
      | completeOp seq =>
        simp only [soloBlocksToTrace, List.map_cons, List.flatten_cons, SoloBlock.toActs,
          List.cons_append, List.nil_append] at hx1 hx2 ⊢
        simp only [execTrace] at hx1 hx2
        cases hlin1 : stepCfg A c1 (.linOp (c, seq)) with
        | none => simp [hlin1] at hx1
        | some mid1 =>
          simp only [hlin1] at hx1
          cases hres1 : stepCfg A mid1 (.respond (c, seq)) with
          | none => simp [hres1] at hx1
          | some m1 =>
            simp only [hres1] at hx1
            cases hlin2 : stepCfg A c2 (.linOp (c, seq)) with
            | none => simp [hlin2] at hx2
            | some mid2 =>
              simp only [hlin2] at hx2
              cases hres2 : stepCfg A mid2 (.respond (c, seq)) with
              | none => simp [hres2] at hx2
              | some m2 =>
                simp only [hres2] at hx2
                have hex1 : execTrace A c1 (SoloBlock.completeOp (k := k) (S := S) (Val := Val)
                    (c := c) seq).toActs = some m1 := by
                  simp [SoloBlock.toActs, execTrace, hlin1, hres1]
                obtain ⟨m2', hm2', hmind⟩ := replay_soloBlock hind' hex1
                have hm2eq : m2 = m2' := by
                  simp only [SoloBlock.toActs, execTrace, hlin2, hres2, Option.some.injEq] at hm2'
                  exact hm2'
                subst hm2eq
                have hact' : m1.activeOp c = some .read := by
                  have ha1 : mid1.activeOp c = some .read := by
                    simp only [stepCfg] at hlin1
                    cases hf : c1.pending.find? (fun p => decide (p.id = (c, seq))) with
                    | none => simp [hf] at hlin1
                    | some _ => simp only [hf] at hlin1; split_ifs at hlin1; cases hlin1; exact hact
                  simp only [stepCfg] at hres1
                  cases hf : mid1.pending.find? (fun p => decide (p.id = (c, seq))) with
                  | none => simp [hf] at hres1
                  | some q =>
                    simp only [hf] at hres1
                    cases ho : q.linOutcome with
                    | none => simp [ho] at hres1
                    | some _ => simp only [ho] at hres1; split_ifs at hres1; cases hres1; exact ha1
                simp only [extractHLLogAux, hlin1, hres1, hlin2, hres2]
                exact ih m1 m2 c1' c2'
                  (stepHLLog A mid1 (stepHLLog A c1 l1 (.linOp (c, seq))) (.respond (c, seq)))
                  (stepHLLog A mid2 (stepHLLog A c2 l2 (.linOp (c, seq))) (.respond (c, seq)))
                  tS1 tS2 hmind (by simp [stepHLLog]; omega) (by simp [stepHLLog]; omega)
                  hact' hp1 hp2 hx1 hx2 hnone
  simp only [execTrace] at hex₁ hex₂
  cases hinv1 : stepCfg A cfg₁ (.invokeRead c) with
  | none => simp [hinv1] at hex₁
  | some c1 =>
    cases hinv2 : stepCfg A cfg₂ (.invokeRead c) with
    | none => simp [hinv2] at hex₂
    | some c2 =>
      simp only [hinv1] at hex₁; simp only [hinv2] at hex₂
      obtain ⟨c2', hc2', hind'⟩ := replay_invokeRead hind hinv1
      have hc2eq : c2 = c2' := by rw [hinv2] at hc2'; exact Option.some.inj hc2'
      subst hc2eq
      have hact1 : c1.activeOp c = some .read := by
        simp only [stepCfg] at hinv1; split_ifs at hinv1
        cases hna : A.nextAction c (cfg₁.clientState c) <;> simp [hna] at hinv1
        cases hinv1; simp [Function.update_self]
      simp only [extractHLLogAux, hinv1, hinv2]
      exact hgen bs c1 c2 cfg₁' cfg₂'
        (stepHLLog A cfg₁ log₁ (.invokeRead c)) (stepHLLog A cfg₂ log₂ (.invokeRead c))
        (log₁.stepIdx + 1) (log₂.stepIdx + 1) hind' (by simp [stepHLLog]) (by simp [stepHLLog])
        hact1 ⟨log₁.reads, by simp [stepHLLog], hreads1⟩
        ⟨log₂.reads, by simp [stepHLLog], hreads2⟩ hex₁ hex₂ hret₁

/-- **Claim 1 (Section 3.2):** If `M_i` is stable after an `AdInv` state `st`, then
`|Q_i(t) ∪ M_i(t)| ≤ f`. -/
theorem claim1_Q_union_M_le_f {k : ℕ} {S B Val RegVal LState : Type}
    [DecidableEq S] [DecidableEq B] {A : FaultProneAlg k S B Val RegVal LState}
    {F : Finset S} {f : ℕ} {C₀ : Finset (Client k)} {ci : Fin k} {cfg₀ : Cfg A}
    {st : AdState A}
    (hbase : AdBaseInv F f C₀ ci cfg₀) (hinv : AdInv F f C₀ ci cfg₀ st)
    (hstab : IsStableAfter F f C₀ (covRegs cfg₀) ci st) :
    (st.Q ∪ mI F (covRegs cfg₀) st).card ≤ f := by
  by_cases hmEmpty : mI F (covRegs cfg₀) st = ∅
  · rw [hmEmpty, Finset.union_empty]
    exact hinv.h2_5
  · obtain ⟨s, hsM⟩ := Finset.nonempty_iff_ne_empty.2 hmEmpty
    have hFeq : (fI F st).card = st.Q.card + 1 := by
      by_contra hne
      have hFleQ : (fI F st).card ≤ st.Q.card := by
        have := hinv.h2_4
        omega
      have hgEmpty : gI F (covRegs cfg₀) st = ∅ := by
        simp [gI, Nat.not_lt.2 hFleQ]
      have hsImg : s ∈ img A.δ (covI (covRegs cfg₀) st) := (Finset.mem_inter.1 hsM).1
      have hsF : s ∈ F \ fI F st := (Finset.mem_inter.1 hsM).2
      obtain ⟨b, hbCovI, rfl⟩ := mem_img_iff.1 hsImg
      rw [covI, Finset.mem_sdiff] at hbCovI
      obtain ⟨p, hp, rfl, hpWr⟩ := (mem_covRegs_iff st.cfg b).1 hbCovI.1
      cases hop : p.op with
      | read => simp [hop, isWriteOp] at hpWr
      | write v =>
        have hpNotC0 : p.id.1 ∉ C₀ := by
          rcases hinv.hnew_write p hp hpWr with hp0 | ⟨hci, _⟩
          · exact False.elim (hbCovI.2 ((mem_covRegs_iff cfg₀ p.reg).2 ⟨p, hp0, rfl, hpWr⟩))
          · rw [hci]; exact hbase.hci_not_mem
        have hpNotQ : A.δ p.reg ∉ st.Q := fun hQ =>
          (Finset.mem_sdiff.1 (hinv.h2_1 hQ)).2 (Finset.mem_sdiff.1 hsF).1
        have hnotBlk : ¬ BlockedWrite F C₀ (covRegs cfg₀) st p := by
          rintro ⟨_, h1 | h2⟩
          · exact hpNotC0 h1
          · rw [hgEmpty, Finset.union_empty] at h2
            exact hpNotQ h2
        have hsNotCr : A.δ p.reg ∉ st.cfg.crashedServers := by
          rw [hinv.hnoServerCrash]; exact Finset.notMem_empty _
        have hcNotCr : p.id.1 ∉ st.cfg.crashedClients := by
          rw [hinv.hnoClientCrash]; exact Finset.notMem_empty _
        let cfg' : Cfg A :=
          { st.cfg with
            mem := Function.update st.cfg.mem p.reg v
            clientState := Function.update st.cfg.clientState p.id.1
              (A.onRespond p.id.1 (st.cfg.clientState p.id.1) p.reg .writeAck)
            pending := erasePending p.id st.cfg.pending }
        have hex : execTrace A st.cfg [.linOp p.id, .respond p.id] = some cfg' := by
          simpa [cfg', erasePending_setPendingLin_self] using
            execTrace_flush_one_write hinv.hwf hp hop (hinv.hunlin p hp) hsNotCr hcNotCr
        let st' : AdState A :=
          { cfg := cfg'
            tr := st.tr
            rr := if p.reg ∈ covRegs cfg₀ then st.rr else insert p.reg st.rr
            Q := nextQ F f (covRegs cfg₀) st.Q cfg'
            ext := st.ext ++ [.linOp p.id, .respond p.id] }
        have hstep : AdStep F f C₀ (covRegs cfg₀) ci st st' :=
          AdStep.respondWrite st p v cfg' hp hop hnotBlk hex
        have hMeq := (hstab st' (AdExec.single hstep)).2.2
        have hsinF' : A.δ p.reg ∈ fI F st' := by
          have hpNot0 : p.reg ∉ covRegs cfg₀ := hbCovI.2
          have hpF : A.δ p.reg ∈ F := (Finset.mem_sdiff.1 hsF).1
          simp [st', fI, hpNot0, img_insert, hpF]
        have hsNotM' : A.δ p.reg ∉ mI F (covRegs cfg₀) st' := by
          intro hm'
          exact (Finset.mem_sdiff.1 (Finset.mem_inter.1 hm').2).2 hsinF'
        rw [hMeq] at hsNotM'
        exact hsNotM' hsM
    have hFsub : fI F st ⊆ F := Finset.inter_subset_left
    have hFadd := Finset.card_sdiff_add_card_eq_card hFsub
    have hMle : (mI F (covRegs cfg₀) st).card ≤ (F \ fI F st).card :=
      Finset.card_le_card Finset.inter_subset_right
    have hunion := Finset.card_union_le st.Q (mI F (covRegs cfg₀) st)
    have hFcard := hbase.hFcard
    omega

/-- Helper: every `AdStep` only changes `clientState`, `activeOp`, `nextSeq`, and `pending`
for client `.writer ci`, leaving all other clients untouched. -/
theorem adStep_preserves_other_clients {k : ℕ} {S B Val RegVal LState : Type}
    [DecidableEq S] [DecidableEq B] {A : FaultProneAlg k S B Val RegVal LState}
    {F : Finset S} {f : ℕ} {C₀ : Finset (Client k)} {ci : Fin k} {cfg₀ : Cfg A}
    {st st' : AdState A}
    (hbase : AdBaseInv F f C₀ ci cfg₀) (hinv : AdInv F f C₀ ci cfg₀ st)
    (hstep : AdStep F f C₀ (covRegs cfg₀) ci st st') :
    (∀ c, c ≠ .writer ci →
      st'.cfg.clientState c = st.cfg.clientState c ∧
      st'.cfg.activeOp c = st.cfg.activeOp c ∧
      st'.cfg.nextSeq c = st.cfg.nextSeq c) ∧
    (∀ p ∈ st'.cfg.pending, p.id.1 ≠ .writer ci → p ∈ st.cfg.pending) := by
  cases hstep with
  | invokeWrite v cfg' hst =>
    simp only [stepCfg] at hst; split_ifs at hst
    cases hna : A.nextAction (.writer ci) (st.cfg.clientState (.writer ci)) <;> simp [hna] at hst
    cases hst
    exact ⟨fun c hc => ⟨Function.update_of_ne hc _ _, Function.update_of_ne hc _ _, rfl⟩,
      fun _ hp _ => hp⟩
  | returnWrite cfg' hst =>
    simp only [stepCfg] at hst; split_ifs at hst
    cases hop : st.cfg.activeOp (.writer ci) with
    | none => simp [hop] at hst
    | some ao =>
      cases ao <;>
        cases hna : A.nextAction (.writer ci) (st.cfg.clientState (.writer ci)) <;>
        simp [hop, hna] at hst
      cases hst
      exact ⟨fun c hc => ⟨Function.update_of_ne hc _ _, Function.update_of_ne hc _ _, rfl⟩,
        fun _ hp _ => hp⟩
  | triggerRead b stL cfg' hna hst =>
    simp only [stepCfg] at hst; split_ifs at hst
    simp only [hna, Option.some.injEq] at hst
    cases hst
    refine ⟨fun c hc => ⟨Function.update_of_ne hc _ _, rfl, Function.update_of_ne hc _ _⟩, ?_⟩
    intro q hq hne
    rcases List.mem_append.1 hq with hq | hq
    · exact hq
    · simp only [List.mem_singleton] at hq; subst hq; exact False.elim (hne rfl)
  | triggerWrite b v stL cfg' hna hst =>
    simp only [stepCfg] at hst; split_ifs at hst
    simp only [hna, Option.some.injEq] at hst
    cases hst
    refine ⟨fun c hc => ⟨Function.update_of_ne hc _ _, rfl, Function.update_of_ne hc _ _⟩, ?_⟩
    intro q hq hne
    rcases List.mem_append.1 hq with hq | hq
    · exact hq
    · simp only [List.mem_singleton] at hq; subst hq; exact False.elim (hne rfl)
  | respondRead p cfg' hp _ hci hex =>
    have heq := execTrace_pair_eq hinv.hwf hp (hinv.hunlin p hp) hex
    rw [heq]
    refine ⟨fun c hc => ⟨by rw [hci]; exact Function.update_of_ne hc _ _, rfl, rfl⟩, ?_⟩
    intro q hq _
    exact ((mem_erasePending_iff hinv.hwf.1 q).1 hq).1
  | respondWrite p v cfg' hp hwr hnotblk hex =>
    have heq := execTrace_pair_eq hinv.hwf hp (hinv.hunlin p hp) hex
    have hpWrite : isWriteOp p.op = true := by simp [hwr, isWriteOp]
    have hpNotC0 : p.id.1 ∉ C₀ := fun hc => hnotblk ⟨hpWrite, Or.inl hc⟩
    have hci : p.id.1 = .writer ci := by
      rcases hinv.hnew_write p hp hpWrite with hp0 | ⟨hci, _⟩
      · exact False.elim (hpNotC0 (hbase.hpendingC0 p hp0 hpWrite))
      · exact hci
    rw [heq]
    refine ⟨fun c hc => ⟨by rw [hci]; exact Function.update_of_ne hc _ _, rfl, rfl⟩, ?_⟩
    intro q hq _
    exact ((mem_erasePending_iff hinv.hwf.1 q).1 hq).1

/-- Helper: multi-step `AdExec` preserves all clients other than `.writer ci`. -/
theorem adExec_preserves_other_clients {k : ℕ} {S B Val RegVal LState : Type}
    [DecidableEq S] [DecidableEq B] {A : FaultProneAlg k S B Val RegVal LState}
    {F : Finset S} {f : ℕ} {C₀ : Finset (Client k)} {ci : Fin k} {cfg₀ : Cfg A}
    {st₁ st₂ : AdState A}
    (hbase : AdBaseInv F f C₀ ci cfg₀) (hinv₁ : AdInv F f C₀ ci cfg₀ st₁)
    (hex : AdExec F f C₀ (covRegs cfg₀) ci st₁ st₂) :
    (∀ c, c ≠ .writer ci →
      st₂.cfg.clientState c = st₁.cfg.clientState c ∧
      st₂.cfg.activeOp c = st₁.cfg.activeOp c ∧
      st₂.cfg.nextSeq c = st₁.cfg.nextSeq c) ∧
    (∀ p ∈ st₂.cfg.pending, p.id.1 ≠ .writer ci → p ∈ st₁.cfg.pending) := by
  induction hex with
  | refl => exact ⟨fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ hp _ => hp⟩
  | @tail stMid stEnd h1M hstep ih =>
    have hinvM := (lemma2_exec hbase hinv₁ h1M).1
    have hst := adStep_preserves_other_clients hbase hinvM hstep
    exact ⟨fun c hc => ⟨(hst.1 c hc).1.trans (ih.1 c hc).1,
      (hst.1 c hc).2.1.trans (ih.1 c hc).2.1,
      (hst.1 c hc).2.2.trans (ih.1 c hc).2.2⟩,
      fun p hp hne => ih.2 p (hst.2 p hp hne) hne⟩

/-- Helper: a single `AdStep` on `AdState` where `.writer ci` has no further `invokeWrite`
never invokes another write, and `returnWrite` returns `ci`'s active write cleanly. We package
a clean write-execution witness for `Lemma 3` with exact `HLLog` control. -/
structure SingleWriteAdRun {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S] [DecidableEq B]
    {A : FaultProneAlg k S B Val RegVal LState} (F : Finset S) (f : ℕ) (C₀ : Finset (Client k))
    (ci : Fin k) (v : Val) (cfg₀ : Cfg A) (st : AdState A) : Prop where
  -- Reachable from `initAdState cfg₀` via `AdExec`.
  hexecAd : AdExec F f C₀ (covRegs cfg₀) ci (initAdState cfg₀) st
  -- `W_i` has completed at the end of `st`.
  hdone : st.cfg.activeOp (.writer ci) = none
  -- Exact trace shape: `[invokeWrite ci v] ++ mid ++ [returnWrite ci]`, with zero HL actions in `mid`.
  hshape : ∃ mid : List (StepAct k S Val),
    st.ext = [.invokeWrite ci v] ++ mid ++ [.returnWrite ci] ∧
    ∀ a ∈ mid, (∀ j w, a ≠ .invokeWrite j w) ∧ (∀ j, a ≠ .returnWrite j) ∧
      (∀ c, a ≠ .invokeRead c) ∧ (∀ c, a ≠ .returnRead c)

/-- **Lemma 3 (Section 3.2):** Starting from `cfg₀` (valid run `tr₀`, all clients idle, `ci ∉ C₀`
ready to invoke `write(v)`), under `f`-tolerant obstruction freedom there exists a finite
`Ad_i`-extension `st` in which `W_i = write(v)` by `ci` returns cleanly as a single write. -/
theorem lemma3_write_terminates {k : ℕ} {S B Val RegVal LState : Type}
    [DecidableEq S] [DecidableEq B] {A : FaultProneAlg k S B Val RegVal LState}
    {F : Finset S} {f : ℕ} {C₀ : Finset (Client k)} {ci : Fin k} {v : Val}
    {tr₀ : List (StepAct k S Val)} {cfg₀ : Cfg A}
    (hOF : IsObstructionFree A f)
    (hpre : ValidRun A tr₀ cfg₀)
    (hbase : AdBaseInv F f C₀ ci cfg₀)
    (hallIdle : ∀ c, cfg₀.activeOp c = none)
    (hready : A.nextAction (.writer ci) (cfg₀.clientState (.writer ci)) = .idle)
    (hpendingC0 : ∀ p ∈ cfg₀.pending, p.id.1 ∈ C₀) :
    ∃ st : AdState A, SingleWriteAdRun F f C₀ ci v cfg₀ st := by
  -- Step 1: Invoke `W_i(v)` by `ci`.
  have hnc0 : Client.writer ci ∉ cfg₀.crashedClients := by
    rw [hbase.hnoClientCrash]; exact Finset.notMem_empty _
  have hinvStep : stepCfg A cfg₀ (.invokeWrite ci v) =
      some { cfg₀ with
        clientState := Function.update cfg₀.clientState (.writer ci)
          (A.onInvokeWrite ci (cfg₀.clientState (.writer ci)) v)
        activeOp := Function.update cfg₀.activeOp (.writer ci) (some (.write v)) } := by
    simp [stepCfg, hnc0, hallIdle, hready]
  let st1 : AdState A :=
    { initAdState cfg₀ with
      cfg := { cfg₀ with
        clientState := Function.update cfg₀.clientState (.writer ci)
          (A.onInvokeWrite ci (cfg₀.clientState (.writer ci)) v)
        activeOp := Function.update cfg₀.activeOp (.writer ci) (some (.write v)) }
      ext := [.invokeWrite ci v] }
  have hstep1 : AdStep F f C₀ (covRegs cfg₀) ci (initAdState cfg₀) st1 :=
    AdStep.invokeWrite (initAdState cfg₀) v _ hinvStep
  have hinv0 := adInv_init hbase
  have hinv1 := (lemma2_step hbase hinv0 hstep1 rfl).1
  -- Restrict stabilization strictly to non-invoke/non-return `AdStep`s while `W_i` is active,
  -- or stop as soon as `returnWrite ci` is enabled!
  -- Define `MidStep` = any `AdStep` without `invokeWrite` or `returnWrite`.
  have hmidAd : ∀ stCur, AdInv F f C₀ ci cfg₀ stCur →
      (∃ mid, stCur.ext = [.invokeWrite ci v] ++ mid ∧
        ∀ a ∈ mid, (∀ j w, a ≠ .invokeWrite j w) ∧ (∀ j, a ≠ .returnWrite j) ∧
          (∀ c, a ≠ .invokeRead c) ∧ (∀ c, a ≠ .returnRead c)) →
      stCur.cfg.activeOp (.writer ci) = some (.write v) →
      (∀ c, c ≠ .writer ci → stCur.cfg.activeOp c = none) →
      (∀ p ∈ stCur.cfg.pending, p.id.1 ≠ .writer ci → p.id.1 ∈ C₀) →
      -- Either `stCur` can extend via `AdStep`s without `invokeWrite`/`returnWrite` to a state
      -- where `Q, F, M` are stable under `MidStep`, OR we just observe: in `AdStep`, while
      -- `activeOp (.writer ci) = some (.write v)`, `invokeWrite` is DISABLED!
      -- Wait: check if ANY `AdExec` from `st1` can take `returnWrite`! If an `AdExec` from `st1`
      -- takes `returnWrite`, the FIRST `returnWrite` already gives us a `SingleWriteAdRun`!
      True := fun _ _ _ _ _ _ => trivial
  -- First check whether SOME `AdExec` from `st1` without `invokeWrite` already completes `W_i`!
  -- Actually, prove by induction on ANY `AdExec` from `st1` to `stStar` (from `Corollary 1`):
  -- either some prefix hits `returnWrite ci` (done immediately!), OR no step in `st1 -> stStar`
  -- is `returnWrite ci` (nor `invokeWrite`, since `activeOp = some (.write v)` disables it!).
  obtain ⟨stStar, hexStar, hstabStar⟩ := corollary1_stable_exists hbase hinv1
  -- Analyze `hexStar`: either some step returns `W_i`, or `stStar` still has `W_i` active with
  -- clean mid-only `stStar.ext`.
  have hsplit : ∀ {stE : AdState A}, AdExec F f C₀ (covRegs cfg₀) ci st1 stE →
      (∃ stDone, SingleWriteAdRun F f C₀ ci v cfg₀ stDone) ∨
      (stE.cfg.activeOp (.writer ci) = some (.write v) ∧
        ∃ mid, stE.ext = [.invokeWrite ci v] ++ mid ∧
          ∀ a ∈ mid, (∀ j w, a ≠ .invokeWrite j w) ∧ (∀ j, a ≠ .returnWrite j) ∧
            (∀ c, a ≠ .invokeRead c) ∧ (∀ c, a ≠ .returnRead c)) := by
    intro stE hexE
    induction hexE with
    | refl =>
      right
      refine ⟨by simp [st1, Function.update_self], [], by simp [st1], by simp⟩
    | @tail stM stN h1M hstep ih =>
      rcases ih with hdone | ⟨hactM, midM, hextM, hnoHLM⟩
      · exact Or.inl hdone
      · cases hstep with
        | invokeWrite v' cfg' hst =>
          simp [stepCfg, hactM] at hst
        | returnWrite cfg' hst =>
          left
          have hactNone : cfg'.activeOp (.writer ci) = none := by
            simp only [stepCfg] at hst; split_ifs at hst
            cases hop : stM.cfg.activeOp (.writer ci) with
            | none => simp [hop] at hst
            | some ao =>
              cases ao <;>
                cases hna : A.nextAction (.writer ci) (stM.cfg.clientState (.writer ci)) <;>
                simp [hop, hna] at hst
              cases hst; simp [Function.update_self]
          refine ⟨{ stM with cfg := cfg', ext := stM.ext ++ [.returnWrite ci] }, ?_⟩
          exact {
            hexecAd := AdExec.tail (AdExec.trans (AdExec.single hstep1) h1M)
              (AdStep.returnWrite stM cfg' hst)
            hdone := hactNone
            hshape := ⟨midM, by simp [hextM], hnoHLM⟩
          }
        | triggerRead b stL cfg' hna hst =>
          right
          have hact' : cfg'.activeOp (.writer ci) = some (.write v) := by
            simp only [stepCfg] at hst; split_ifs at hst; simp only [hna, Option.some.injEq] at hst
            cases hst; exact hactM
          refine ⟨hact', midM ++ [.trigger (.writer ci)], by simp [hextM], ?_⟩
          intro a ha
          rcases List.mem_append.1 ha with ha | ha
          · exact hnoHLM a ha
          · simp only [List.mem_singleton] at ha; subst ha
            exact noHLAct_trigger _
        | triggerWrite b w stL cfg' hna hst =>
          right
          have hact' : cfg'.activeOp (.writer ci) = some (.write v) := by
            simp only [stepCfg] at hst; split_ifs at hst; simp only [hna, Option.some.injEq] at hst
            cases hst; exact hactM
          refine ⟨hact', midM ++ [.trigger (.writer ci)], by simp [hextM], ?_⟩
          intro a ha
          rcases List.mem_append.1 ha with ha | ha
          · exact hnoHLM a ha
          · simp only [List.mem_singleton] at ha; subst ha
            exact noHLAct_trigger _
        | respondRead p cfg' hp _ _ hex =>
          right
          have hinvM := (lemma2_exec hbase hinv1 h1M).1
          have heq := execTrace_pair_eq hinvM.hwf hp (hinvM.hunlin p hp) hex
          refine ⟨by rw [heq]; exact hactM, midM ++ [.linOp p.id, .respond p.id], by simp [hextM], ?_⟩
          intro a ha
          rcases List.mem_append.1 ha with ha | ha
          · exact hnoHLM a ha
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl
            · exact noHLAct_linOp _
            · exact noHLAct_respond _
        | respondWrite p w cfg' hp _ _ hex =>
          right
          have hinvM := (lemma2_exec hbase hinv1 h1M).1
          have heq := execTrace_pair_eq hinvM.hwf hp (hinvM.hunlin p hp) hex
          refine ⟨by rw [heq]; exact hactM, midM ++ [.linOp p.id, .respond p.id], by simp [hextM], ?_⟩
          intro a ha
          rcases List.mem_append.1 ha with ha | ha
          · exact hnoHLM a ha
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl
            · exact noHLAct_linOp _
            · exact noHLAct_respond _
  rcases hsplit hexStar with hdone | ⟨hactStar, midStar, hextStar, hnoHLStar⟩
  · exact hdone
  -- Step 2: `stStar` is stable and still has `W_i` active! Crash `Q_i ∪ M_i` (`≤ f`) and `C₀`.
  have hinvStar := (lemma2_exec hbase hinv1 hexStar).1
  have hQMle : (stStar.Q ∪ mI F (covRegs cfg₀) stStar).card ≤ f :=
    claim1_Q_union_M_le_f hbase hinvStar hstabStar
  let crashS := stStar.Q ∪ mI F (covRegs cfg₀) stStar
  let crashActs : List (StepAct k S Val) :=
    crashServersActs crashS.toList ++ crashClientsActs C₀.toList
  let cfgCrash : Cfg A :=
    { stStar.cfg with crashedServers := crashS, crashedClients := C₀ }
  have hcrashExec : execTrace A stStar.cfg crashActs = some cfgCrash := by
    simp only [crashActs, execTrace_append, execTrace_crashServersActs, execTrace_crashClientsActs]
    congr 1
    simp [cfgCrash, hinvStar.hnoServerCrash, hinvStar.hnoClientCrash]
  have hvalidCrash : ValidRun A (tr₀ ++ stStar.ext ++ crashActs) cfgCrash :=
    validRun_append (validRun_append hpre hinvStar.hexec) hcrashExec
  have hoth := adExec_preserves_other_clients hbase hinv0
    (AdExec.trans (AdExec.single hstep1) hexStar)
  have hOF_res := hOF (tr₀ ++ stStar.ext ++ crashActs) cfgCrash (.writer ci)
    hvalidCrash hQMle hinvStar.hunlin hbase.hci_not_mem (by simp [cfgCrash, hactStar])
    (fun c' hc' _ => by
      show stStar.cfg.activeOp c' = none
      rw [(hoth.1 c' hc').2.1]
      exact hallIdle c')
    (fun p hp hne hnotCr => by
      exfalso
      exact hnotCr (hpendingC0 p (hoth.2 p hp hne)))
  obtain ⟨bs, cfgEnd, hbsExec, hbsDone⟩ := hOF_res
  -- Step 3: Replay `bs` block-by-block onto `stStar` as `AdStep`s, stopping at the first return!
  have hreplay : ∀ (bs' : List (SoloBlock k S Val (.writer ci)))
      (stC : AdState A) (cfgC : Cfg A) (midC : List (StepAct k S Val)),
      AdExec F f C₀ (covRegs cfg₀) ci stStar stC →
      cfgC = { stC.cfg with crashedServers := crashS, crashedClients := C₀ } →
      stC.cfg.activeOp (.writer ci) = some (.write v) →
      stC.ext = [.invokeWrite ci v] ++ midC →
      (∀ a ∈ midC, (∀ j w, a ≠ .invokeWrite j w) ∧ (∀ j, a ≠ .returnWrite j) ∧
        (∀ c, a ≠ .invokeRead c) ∧ (∀ c, a ≠ .returnRead c)) →
      execTrace A cfgC (soloBlocksToTrace bs') = some cfgEnd →
      ∃ stDone, SingleWriteAdRun F f C₀ ci v cfg₀ stDone := by
    intro bs'
    induction bs' with
    | nil =>
      intro stC cfgC _ _ hcfgEq hactC _ _ hx
      simp only [soloBlocksToTrace, List.map_nil, List.flatten_nil, execTrace,
        Option.some.injEq] at hx
      subst hx
      rw [hcfgEq] at hbsDone
      simp [hactC] at hbsDone
    | cons blk rest ih =>
      intro stC cfgC midC hAdC hcfgEq hactC hextC hnoHLC hx
      have hinvC := (lemma2_exec hbase hinvStar hAdC).1
      have hstabC := hstabStar stC hAdC
      have hncC : Client.writer ci ∉ stC.cfg.crashedClients := by
        rw [hinvC.hnoClientCrash]; exact Finset.notMem_empty _
      cases blk with
      | trigger =>
        simp only [soloBlocksToTrace, List.map_cons, List.flatten_cons, SoloBlock.toActs,
          List.singleton_append, execTrace] at hx
        cases hstC : stepCfg A cfgC (.trigger (.writer ci)) with
        | none => simp [hstC] at hx
        | some cfgN =>
          simp only [hstC] at hx
          rw [hcfgEq] at hstC
          simp only [stepCfg] at hstC
          split_ifs at hstC
          cases hna : A.nextAction (.writer ci) (stC.cfg.clientState (.writer ci)) with
          | trigger b op stL =>
            simp only [hna, Option.some.injEq] at hstC
            have hstAd : stepCfg A stC.cfg (.trigger (.writer ci)) =
                some { stC.cfg with
                  clientState := Function.update stC.cfg.clientState (.writer ci) stL
                  nextSeq := Function.update stC.cfg.nextSeq (.writer ci)
                    (stC.cfg.nextSeq (.writer ci) + 1)
                  pending := stC.cfg.pending ++ [⟨(.writer ci, stC.cfg.nextSeq (.writer ci)),
                    b, op, none⟩] } := by
              simp [stepCfg, hncC, hna]
            cases op with
            | read =>
              have hstepA : AdStep F f C₀ (covRegs cfg₀) ci stC _ :=
                AdStep.triggerRead stC b stL _ hna hstAd
              exact ih _ cfgN (midC ++ [.trigger (.writer ci)])
                (AdExec.tail hAdC hstepA) (by rw [← hstC]) hactC (by simp [hextC])
                (fun a ha => by
                  rcases List.mem_append.1 ha with ha | ha
                  · exact hnoHLC a ha
                  · simp only [List.mem_singleton] at ha; subst ha
                    exact noHLAct_trigger _) hx
            | write w =>
              have hstepA : AdStep F f C₀ (covRegs cfg₀) ci stC _ :=
                AdStep.triggerWrite stC b w stL _ hna hstAd
              exact ih _ cfgN (midC ++ [.trigger (.writer ci)])
                (AdExec.tail hAdC hstepA) (by rw [← hstC]) hactC (by simp [hextC])
                (fun a ha => by
                  rcases List.mem_append.1 ha with ha | ha
                  · exact hnoHLC a ha
                  · simp only [List.mem_singleton] at ha; subst ha
                    exact noHLAct_trigger _) hx
          | _ => simp [hna] at hstC
      | returnWrite j hj =>
        have hjeq : ci = j := by cases hj; rfl
        subst hjeq
        simp only [soloBlocksToTrace, List.map_cons, List.flatten_cons, SoloBlock.toActs,
          List.singleton_append, execTrace] at hx
        cases hstC : stepCfg A cfgC (.returnWrite ci) with
        | none => simp [hstC] at hx
        | some cfgN =>
          rw [hcfgEq] at hstC
          simp only [stepCfg] at hstC
          split_ifs at hstC
          cases hna : A.nextAction (.writer ci) (stC.cfg.clientState (.writer ci)) with
          | returnWrite stL =>
            simp only [hactC, hna, Option.some.injEq] at hstC
            have hstAd : stepCfg A stC.cfg (.returnWrite ci) =
                some { stC.cfg with
                  clientState := Function.update stC.cfg.clientState (.writer ci) stL
                  activeOp := Function.update stC.cfg.activeOp (.writer ci) none } := by
              simp [stepCfg, hncC, hactC, hna]
            refine ⟨{ stC with
              cfg := { stC.cfg with
                clientState := Function.update stC.cfg.clientState (.writer ci) stL
                activeOp := Function.update stC.cfg.activeOp (.writer ci) none }
              ext := stC.ext ++ [.returnWrite ci] }, ?_⟩
            exact {
              hexecAd := AdExec.tail (AdExec.trans (AdExec.trans (AdExec.single hstep1) hexStar) hAdC)
                (AdStep.returnWrite stC _ hstAd)
              hdone := by simp [Function.update_self]
              hshape := ⟨midC, by simp [hextC], hnoHLC⟩
            }
          | _ => simp [hactC, hna] at hstC
      | returnRead =>
        simp only [soloBlocksToTrace, List.map_cons, List.flatten_cons, SoloBlock.toActs,
          List.singleton_append, execTrace] at hx
        cases hstC : stepCfg A cfgC (.returnRead (.writer ci)) with
        | none => simp [hstC] at hx
        | some _ =>
          rw [hcfgEq] at hstC
          simp only [stepCfg] at hstC
          split_ifs at hstC
          simp [hactC] at hstC
      | completeOp seq =>
        simp only [soloBlocksToTrace, List.map_cons, List.flatten_cons, SoloBlock.toActs,
          List.cons_append, List.nil_append, execTrace] at hx
        cases hlinC : stepCfg A cfgC (.linOp (.writer ci, seq)) with
        | none => simp [hlinC] at hx
        | some midCfg =>
          simp only [hlinC] at hx
          cases hresC : stepCfg A midCfg (.respond (.writer ci, seq)) with
          | none => simp [hresC] at hx
          | some cfgN =>
            simp only [hresC] at hx
            have hlinC' := hlinC
            rw [hcfgEq] at hlinC'
            simp only [stepCfg] at hlinC'
            cases hfind : stC.cfg.pending.find? (fun p => decide (p.id = (.writer ci, seq))) with
            | none => simp [hfind] at hlinC'
            | some p =>
              simp only [hfind] at hlinC'
              split_ifs at hlinC' with hcond
              have hpMem : p ∈ stC.cfg.pending := List.mem_of_find?_eq_some hfind
              have hpid : p.id = (.writer ci, seq) := by
                have := List.find?_some hfind; simpa using this
              have hpNotCrashS : A.δ p.reg ∉ crashS := hcond.2
              have hwfC' : PendingWellFormed cfgC := by rw [hcfgEq]; exact hinvC.hwf
              have hpMemC : p ∈ cfgC.pending := by rw [hcfgEq]; exact hpMem
              have hpairC : execTrace A cfgC [.linOp p.id, .respond p.id] = some cfgN := by
                rw [hpid]; simp [execTrace, hlinC, hresC]
              have hcfgNEq := execTrace_pair_eq hwfC' hpMemC (hinvC.hunlin p hpMem) hpairC
              have hsNotCrAd : A.δ p.reg ∉ stC.cfg.crashedServers := by
                rw [hinvC.hnoServerCrash]; exact Finset.notMem_empty _
              have hcNotCrAd : p.id.1 ∉ stC.cfg.crashedClients := by
                rw [hinvC.hnoClientCrash]; exact Finset.notMem_empty _
              have hfindAd := find?_pending_eq_some_of_mem hinvC.hwf.1 hpMem
              have hnodupMid : ((setPendingLin p.id (baseAtomicStep (stC.cfg.mem p.reg) p.op).2
                  stC.cfg.pending).map PendingOp.id).Nodup := by
                rw [map_id_setPendingLin]; exact hinvC.hwf.1
              have hmemMid : { p with linOutcome := some (baseAtomicStep (stC.cfg.mem p.reg) p.op).2 }
                  ∈ setPendingLin p.id (baseAtomicStep (stC.cfg.mem p.reg) p.op).2 stC.cfg.pending :=
                (mem_setPendingLin_iff hinvC.hwf.1 _).2 (Or.inr ⟨p, hpMem, rfl, rfl⟩)
              have hfindMid := find?_pending_eq_some_of_mem hnodupMid hmemMid
              dsimp only at hfindMid
              have hpairAd : execTrace A stC.cfg [.linOp p.id, .respond p.id] =
                  some { stC.cfg with
                    mem := Function.update stC.cfg.mem p.reg
                      (baseAtomicStep (stC.cfg.mem p.reg) p.op).1
                    clientState := Function.update stC.cfg.clientState p.id.1
                      (A.onRespond p.id.1 (stC.cfg.clientState p.id.1) p.reg
                        (baseAtomicStep (stC.cfg.mem p.reg) p.op).2)
                    pending := erasePending p.id stC.cfg.pending } := by
                have h1 : stepCfg A stC.cfg (.linOp p.id) =
                    some { stC.cfg with
                      mem := Function.update stC.cfg.mem p.reg
                        (baseAtomicStep (stC.cfg.mem p.reg) p.op).1
                      pending := setPendingLin p.id (baseAtomicStep (stC.cfg.mem p.reg) p.op).2
                        stC.cfg.pending } := by
                  simp [stepCfg, hfindAd, hinvC.hunlin p hpMem, hsNotCrAd]
                have h2 : stepCfg A
                    { stC.cfg with
                      mem := Function.update stC.cfg.mem p.reg
                        (baseAtomicStep (stC.cfg.mem p.reg) p.op).1
                      pending := setPendingLin p.id (baseAtomicStep (stC.cfg.mem p.reg) p.op).2
                        stC.cfg.pending } (.respond p.id) =
                    some { stC.cfg with
                      mem := Function.update stC.cfg.mem p.reg
                        (baseAtomicStep (stC.cfg.mem p.reg) p.op).1
                      clientState := Function.update stC.cfg.clientState p.id.1
                        (A.onRespond p.id.1 (stC.cfg.clientState p.id.1) p.reg
                          (baseAtomicStep (stC.cfg.mem p.reg) p.op).2)
                      pending := erasePending p.id stC.cfg.pending } := by
                  simp [stepCfg, hfindMid, hsNotCrAd, hcNotCrAd, erasePending_setPendingLin_self]
                simp [execTrace, h1, h2]
              have hcfgNEq2 : cfgN =
                  { ({ stC.cfg with
                      mem := Function.update stC.cfg.mem p.reg
                        (baseAtomicStep (stC.cfg.mem p.reg) p.op).1
                      clientState := Function.update stC.cfg.clientState p.id.1
                        (A.onRespond p.id.1 (stC.cfg.clientState p.id.1) p.reg
                          (baseAtomicStep (stC.cfg.mem p.reg) p.op).2)
                      pending := erasePending p.id stC.cfg.pending } : Cfg A) with
                    crashedServers := crashS, crashedClients := C₀ } := by
                rw [hcfgNEq, hcfgEq]
              have hnoHLN : ∀ a ∈ midC ++ [.linOp p.id, .respond p.id],
                  (∀ j w, a ≠ .invokeWrite j w) ∧ (∀ j, a ≠ .returnWrite j) ∧
                  (∀ c, a ≠ .invokeRead c) ∧ (∀ c, a ≠ .returnRead c) := by
                intro a ha
                rcases List.mem_append.1 ha with ha | ha
                · exact hnoHLC a ha
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
                  rcases ha with rfl | rfl
                  · exact noHLAct_linOp _
                  · exact noHLAct_respond _
              cases hop : p.op with
              | read =>
                have hstepA : AdStep F f C₀ (covRegs cfg₀) ci stC _ :=
                  AdStep.respondRead stC p _ hpMem hop (by rw [hpid]) hpairAd
                exact ih _ cfgN (midC ++ [.linOp p.id, .respond p.id])
                  (AdExec.tail hAdC hstepA) hcfgNEq2 hactC (by simp [hextC]) hnoHLN hx
              | write w =>
                have hnotBlk : ¬ BlockedWrite F C₀ (covRegs cfg₀) stC p := by
                  rintro ⟨_, h1 | h2⟩
                  · rw [hpid] at h1; exact hbase.hci_not_mem h1
                  · apply hpNotCrashS
                    rw [Finset.mem_union] at h2 ⊢
                    rcases h2 with hQ | hG
                    · exact Or.inl (hstabC.1 ▸ hQ)
                    · right
                      have hgSub : gI F (covRegs cfg₀) stC ⊆ mI F (covRegs cfg₀) stC := by
                        dsimp only [gI]; split_ifs
                        · exact Finset.Subset.rfl
                        · exact Finset.empty_subset _
                      exact hstabC.2.2 ▸ hgSub hG
                have hstepA : AdStep F f C₀ (covRegs cfg₀) ci stC _ :=
                  AdStep.respondWrite stC p w _ hpMem hop hnotBlk hpairAd
                exact ih _ cfgN (midC ++ [.linOp p.id, .respond p.id])
                  (AdExec.tail hAdC hstepA) hcfgNEq2 hactC (by simp [hextC]) hnoHLN hx
  exact hreplay bs stStar cfgCrash midStar (AdExec.refl stStar) rfl hactStar hextStar hnoHLStar
    hbsExec

/-! ## Section 2: `Lemma 4` and `Corollary 2` -/

/-- Helper: executing `[invokeWrite ci v] ++ mid ++ [returnWrite ci]` on `(cfg₀, log₀)` where
`log₀` has only complete writes produces `writes = log₀.writes ++ [wNew]` with `wNew` complete
and strictly following all writes in `log₀.writes`, `reads = log₀.reads`, and
`maxContention = max log₀.maxContention 1`. -/
theorem extractHLLogAux_singleWrite {k : ℕ} {S B Val RegVal LState : Type}
    [DecidableEq S] [DecidableEq B] (A : FaultProneAlg k S B Val RegVal LState)
    (cfg₀ cfg₁ : Cfg A) (log₀ : HLLog k Val) (ci : Fin k) (v : Val)
    (mid : List (StepAct k S Val))
    (hex : execTrace A cfg₀ ([.invokeWrite ci v] ++ mid ++ [.returnWrite ci]) = some cfg₁)
    (hnoHL : ∀ a ∈ mid, (∀ j w, a ≠ .invokeWrite j w) ∧ (∀ j, a ≠ .returnWrite j) ∧
      (∀ c, a ≠ .invokeRead c) ∧ (∀ c, a ≠ .returnRead c))
    (hcompW : ∀ w ∈ log₀.writes, ∃ e, w.iv.endCfg = some e ∧ e ≤ log₀.stepIdx)
    (hcompR : ∀ r ∈ log₀.reads, r.iv.endCfg.isSome) :
    let log₁ := extractHLLogAux A cfg₀ log₀ ([.invokeWrite ci v] ++ mid ++ [.returnWrite ci])
    (∃ wNew : HLWriteOp k Val,
      wNew.writer = ci ∧ wNew.val = v ∧
      wNew.iv.startCfg = log₀.stepIdx + 1 ∧
      wNew.iv.endCfg = some (log₀.stepIdx + 1 + mid.length + 1) ∧
      log₁.writes = log₀.writes ++ [wNew]) ∧
    log₁.reads = log₀.reads ∧
    log₁.stepIdx = log₀.stepIdx + 1 + mid.length + 1 ∧
    log₁.maxContention = max log₀.maxContention 1 := by
  have hw0 : (log₀.writes.filter (fun w => w.iv.endCfg.isNone)).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro w hw; obtain ⟨e, he, _⟩ := hcompW w hw; simp [he]
  have hr0 : (log₀.reads.filter (fun r => r.iv.endCfg.isNone)).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro r hr; have hs := hcompR r hr; cases hE : r.iv.endCfg <;> simp [hE] at hs ⊢
  have hact0 : activeCount log₀ = 0 := by unfold activeCount; omega
  rw [execTrace_append, execTrace_append] at hex
  cases hinv : execTrace A cfg₀ [.invokeWrite ci v] with
  | none => simp [hinv] at hex
  | some cfgA =>
    simp only [hinv] at hex
    cases hmid : execTrace A cfgA mid with
    | none => simp [hmid] at hex
    | some cfgB =>
      simp only [hmid] at hex
      have hlogSplit :
          extractHLLogAux A cfg₀ log₀ ([.invokeWrite ci v] ++ mid ++ [.returnWrite ci]) =
          extractHLLogAux A cfgB (extractHLLogAux A cfgA
            (extractHLLogAux A cfg₀ log₀ [.invokeWrite ci v]) mid) [.returnWrite ci] := by
        rw [List.append_assoc,
          extractHLLogAux_append A cfg₀ cfgA log₀ [StepAct.invokeWrite ci v]
            (mid ++ [StepAct.returnWrite ci]) hinv,
          extractHLLogAux_append A cfgA cfgB _ mid [StepAct.returnWrite ci] hmid]
      have hstInv : stepCfg A cfg₀ (.invokeWrite ci v) = some cfgA := by
        simp only [execTrace] at hinv
        cases hs : stepCfg A cfg₀ (.invokeWrite ci v) with
        | none => simp [hs] at hinv
        | some c' => simp only [hs, Option.some.injEq] at hinv; subst hinv; rfl
      have hstRet : stepCfg A cfgB (.returnWrite ci) = some cfg₁ := by
        simp only [execTrace] at hex
        cases hs : stepCfg A cfgB (.returnWrite ci) with
        | none => simp [hs] at hex
        | some c' => simp only [hs, Option.some.injEq] at hex; subst hex; rfl
      let wOpen : HLWriteOp k Val := ⟨ci, v, ⟨log₀.stepIdx + 1, none, fun _ h => by cases h⟩⟩
      let logA := extractHLLogAux A cfg₀ log₀ [.invokeWrite ci v]
      have hactA : activeCount
          { stepIdx := log₀.stepIdx + 1
            writes := log₀.writes ++ [wOpen]
            reads := log₀.reads
            maxContention := log₀.maxContention } = 1 := by
        unfold activeCount; simp [List.filter_append, hw0, hr0, wOpen]
      have hlogA_eq : logA =
          { stepIdx := log₀.stepIdx + 1
            writes := log₀.writes ++ [wOpen]
            reads := log₀.reads
            maxContention := max log₀.maxContention 1 } := by
        simp only [logA, extractHLLogAux, hstInv, stepHLLog]
        rw [hactA]
      let logB := extractHLLogAux A cfgA logA mid
      have hactA_le : activeCount logA ≤ logA.maxContention := by
        rw [hlogA_eq]
        have h1 : activeCount
            { stepIdx := log₀.stepIdx + 1
              writes := log₀.writes ++ [wOpen]
              reads := log₀.reads
              maxContention := max log₀.maxContention 1 } = 1 := hactA
        rw [h1]
        exact le_max_right _ _
      obtain ⟨hBW, hBR, hBM⟩ := extractHLLogAux_unchanged_of_noHL A cfgA cfgB logA mid hmid hnoHL
        hactA_le
      have hBstep : logB.stepIdx = log₀.stepIdx + 1 + mid.length := by
        dsimp only [logB]
        rw [extractHLLogAux_stepIdx A cfgA cfgB logA mid hmid, hlogA_eq]
      have hfinW : ∀ (pre : List (HLWriteOp k Val)) (t : ℕ) (ht : log₀.stepIdx + 1 ≤ t),
          (∀ w ∈ pre, ∃ e, w.iv.endCfg = some e ∧ e ≤ log₀.stepIdx) →
          finishLastWrite ci t (pre ++ [wOpen]) =
            pre ++ [⟨ci, v, ⟨log₀.stepIdx + 1, some t, fun e he => by cases he; exact ht⟩⟩] := by
        intro pre t ht hpre
        induction pre with
        | nil => simp [finishLastWrite, wOpen, ht]
        | cons x xs ihp =>
          simp only [List.cons_append, finishLastWrite]
          have hnot : ¬ (x.writer = ci ∧ x.iv.endCfg.isNone = true ∧ x.iv.startCfg ≤ t) := by
            rintro ⟨_, hne, _⟩
            obtain ⟨e, he, _⟩ := hpre x List.mem_cons_self
            simp [he] at hne
          simp only [hnot, ↓reduceDIte]
          congr 1
          exact ihp (fun w hw => hpre w (List.mem_cons_of_mem x hw))
      have hBW' : logB.writes = log₀.writes ++ [wOpen] := by
        have h1 : logB.writes = logA.writes := hBW
        rw [h1, hlogA_eq]
      have hBR' : logB.reads = log₀.reads := by
        have h1 : logB.reads = logA.reads := hBR
        rw [h1, hlogA_eq]
      have hBM' : logB.maxContention = max log₀.maxContention 1 := by
        have h1 : logB.maxContention = logA.maxContention := hBM
        rw [h1, hlogA_eq]
      rw [hlogSplit]
      change let log₁ := extractHLLogAux A cfgB logB [.returnWrite ci]; _
      have hretLog : extractHLLogAux A cfgB logB [.returnWrite ci] =
          stepHLLog A cfgB logB (.returnWrite ci) := by
        simp [extractHLLogAux, hstRet]
      dsimp only
      rw [hretLog]
      simp only [stepHLLog, hBW', hBR', hBM', hBstep]
      let tEnd := log₀.stepIdx + 1 + mid.length + 1
      let wNew : HLWriteOp k Val :=
        ⟨ci, v, ⟨log₀.stepIdx + 1, some tEnd, fun e he => by cases he; omega⟩⟩
      have hfw : finishLastWrite ci tEnd (log₀.writes ++ [wOpen]) = log₀.writes ++ [wNew] :=
        hfinW log₀.writes tEnd (by omega) hcompW
      have hactEnd : activeCount
          { stepIdx := tEnd
            writes := finishLastWrite ci tEnd (log₀.writes ++ [wOpen])
            reads := log₀.reads
            maxContention := max log₀.maxContention 1 } = 0 := by
        rw [hfw]; unfold activeCount; simp [List.filter_append, hw0, hr0, wNew]
      refine ⟨⟨wNew, rfl, rfl, rfl, rfl, hfw⟩, trivial, trivial, ?_⟩
      change max (max log₀.maxContention 1) (activeCount
          { stepIdx := tEnd
            writes := finishLastWrite ci tEnd (log₀.writes ++ [wOpen])
            reads := log₀.reads
            maxContention := max log₀.maxContention 1 }) = max log₀.maxContention 1
      rw [hactEnd]
      omega

/-- **Lemma 4 (Section 3.2 & Appendix C, with explicit `v ≠ prevVal` `[ChocklerS17-E8]`):**
In any `Ad_i`-run `st` where `ci ∉ C₀` completes a high-level write `W_i(v)` with `v ≠ prevVal`
(where `prevVal` is `A.initVal` if `tr₀` had no writes, or the last write's value in `tr₀`),
the newly written base registers `Tr_i(t_r) \ Cov(t_{i-1})` span strictly more than `2f` servers.
-/
theorem lemma4_writes_gt_2f_servers {k : ℕ} {S B Val RegVal LState : Type}
    [DecidableEq S] [DecidableEq B] {A : FaultProneAlg k S B Val RegVal LState}
    {F : Finset S} {f : ℕ} {C₀ : Finset (Client k)} {ci : Fin k} {v prevVal : Val}
    {tr₀ : List (StepAct k S Val)} {cfg₀ : Cfg A} {st : AdState A}
    (hSafe : IsFTolerantWSSafeOF A f)
    (hpre : ValidRun A tr₀ cfg₀)
    (hbase : AdBaseInv F f C₀ ci cfg₀)
    (hsw : SingleWriteAdRun F f C₀ ci v cfg₀ st)
    (hallIdle : ∀ c, cfg₀.activeOp c = none)
    (hpendingC0 : ∀ p ∈ cfg₀.pending, p.id.1 ∈ C₀)
    (hreader0 : cfg₀.clientState (.reader 0) = A.initState (.reader 0) ∧
      cfg₀.nextSeq (.reader 0) = 0 ∧
      A.nextAction (.reader 0) (A.initState (.reader 0)) = .idle ∧
      Client.reader 0 ∉ C₀)
    (hlog0_ws : IsWriteSequentialLog (extractHLLog A tr₀).writes)
    (hlog0_reads : (extractHLLog A tr₀).reads = [])
    (hlog0_comp : ∀ w ∈ (extractHLLog A tr₀).writes,
      ∃ e, w.iv.endCfg = some e ∧ e ≤ (extractHLLog A tr₀).stepIdx)
    (hprevVal : ((extractHLLog A tr₀).writes = [] ∧ prevVal = A.initVal) ∨
      (∃ (hpos : 0 < (extractHLLog A tr₀).writes.length),
        prevVal = ((extractHLLog A tr₀).writes[(extractHLLog A tr₀).writes.length - 1]'(by omega)).val))
    (hneVal : v ≠ prevVal) :
    2 * f < (img A.δ (st.tr \ covRegs cfg₀)).card := by
  have hinv := (lemma2_exec hbase (adInv_init hbase) hsw.hexecAd).1
  let cov₀ := covRegs cfg₀
  let X := img A.δ (st.tr \ cov₀)
  by_contra hnot
  have hXle : X.card ≤ 2 * f := Nat.le_of_not_lt hnot
  let S₁ := fI F st
  let S₂ := st.Q
  let S₃ := X ∩ (F \ S₁)
  let S₄ := X \ (S₁ ∪ S₂ ∪ S₃)
  have hS1subX : S₁ ⊆ X := by
    intro s hs
    obtain ⟨b, hb, rfl⟩ := mem_img_iff.1 (Finset.mem_inter.1 hs).2
    exact mem_img_iff.2 ⟨b, hinv.hrr_sub hb, rfl⟩
  have hS2subX : S₂ ⊆ X := by
    intro s hs
    have hcovSub := (adInv_cov_facts hinv).2
    have hs1 := (Finset.mem_sdiff.1 (hinv.h2_1 hs)).1
    exact img_mono A.δ hcovSub hs1
  have hS3subX : S₃ ⊆ X := Finset.inter_subset_left
  have hS12_disj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    exact (Finset.mem_sdiff.1 (hinv.h2_1 hs2)).2 (Finset.mem_inter.1 hs1).1
  have hS13_disj : Disjoint S₁ S₃ := by
    rw [Finset.disjoint_left]
    intro s hs1 hs3
    exact (Finset.mem_sdiff.1 (Finset.mem_inter.1 hs3).2).2 hs1
  have hS23_disj : Disjoint S₂ S₃ := by
    rw [Finset.disjoint_left]
    intro s hs2 hs3
    exact (Finset.mem_sdiff.1 (hinv.h2_1 hs2)).2 (Finset.mem_sdiff.1 (Finset.mem_inter.1 hs3).2).1
  have hS14_disj : Disjoint S₁ S₄ := by
    rw [Finset.disjoint_left]
    intro s hs1 hs4
    exact (Finset.mem_sdiff.1 hs4).2 (Finset.mem_union_left _ (Finset.mem_union_left _ hs1))
  -- Step 1: Prove `|S₁ ∪ S₄| ≤ f`.
  have hS14le : (S₁ ∪ S₄).card ≤ f := by
    have hS1le : S₁.card ≤ f := by
      have h1 : S₁.card ≤ f + 1 := hinv.h2_6
      by_contra hgt
      have hS1eq : S₁.card = f + 1 := by omega
      have h24 : S₁.card ≤ S₂.card + 1 := hinv.h2_4
      have hS2ge : f ≤ S₂.card := by omega
      have hsub : S₁ ∪ S₂ ⊆ X := Finset.union_subset hS1subX hS2subX
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hS12_disj] at hcard
      omega
    by_cases hS2eq : S₂.card = f
    · have hsub : S₁ ∪ S₂ ∪ S₄ ⊆ X :=
        Finset.union_subset (Finset.union_subset hS1subX hS2subX) Finset.sdiff_subset
      have hdisj2 : Disjoint (S₁ ∪ S₂) S₄ := by
        rw [Finset.disjoint_left]
        intro s hs12 hs4
        exact (Finset.mem_sdiff.1 hs4).2 (Finset.mem_union_left _ hs12)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hS12_disj] at hcard
      rw [Finset.card_union_of_disjoint hS14_disj]
      omega
    · have hS2lt : S₂.card < f := by have : S₂.card ≤ f := hinv.h2_5; omega
      have hcandLt : (img A.δ (covI cov₀ st) \ F).card < f := by
        by_contra hge
        have : f ≤ S₂.card := hinv.h2_9 (Nat.le_of_not_lt hge)
        omega
      have hQeq := hinv.hQ_eq_of_le (le_of_lt hcandLt)
      have hrrEmpty := hinv.h2_10 hcandLt
      have hS4empty : S₄ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro s hs4
        rw [Finset.mem_sdiff] at hs4
        obtain ⟨hsX, hsNot⟩ := hs4
        by_cases hsF : s ∈ F
        · apply hsNot
          by_cases hs1 : s ∈ S₁
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hs1)
          · exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hsX, Finset.mem_sdiff.2 ⟨hsF, hs1⟩⟩)
        · -- `s ∈ X \ F`: pick `b ∈ st.tr \ cov₀` with `A.δ b = s`.
          obtain ⟨b, hb, rfl⟩ := mem_img_iff.1 hsX
          rw [Finset.mem_sdiff] at hb
          -- Either `b` is still covered (`b ∈ covI`), putting `A.δ b ∈ S₂`, OR `b` responded
          -- (`b ∈ st.rr`), contradicting `img A.δ st.rr \ F = ∅`!
          have hbMemOr : b ∈ covI cov₀ st ∨ b ∈ st.rr :=
            Finset.mem_union.1 (adExec_tr_sub_covI_union_rr hbase hsw.hexecAd (Finset.mem_sdiff.2 hb))
          rcases hbMemOr with hbCov | hbRr
          · apply hsNot
            have hS2m : A.δ b ∈ S₂ := by
              show A.δ b ∈ st.Q
              rw [hQeq]
              exact Finset.mem_sdiff.2 ⟨mem_img_iff.2 ⟨b, hbCov, rfl⟩, hsF⟩
            exact Finset.mem_union_left _ (Finset.mem_union_right _ hS2m)
          · have hmem : A.δ b ∈ img A.δ st.rr \ F :=
              Finset.mem_sdiff.2 ⟨mem_img_iff.2 ⟨b, hbRr, rfl⟩, hsF⟩
            rw [hrrEmpty] at hmem
            exact Finset.notMem_empty _ hmem
      rw [hS4empty, Finset.union_empty]
      exact hS1le
  -- Step 2: Build `r'` (from `cfg₀`) and `r''` (from `st.cfg`) crashing `S₁ ∪ S₄`, flushing
  -- covering writes in `cov₀` on non-crashed servers, then crashing `C₀` (and `ci` in `r''`).
  let crashS := S₁ ∪ S₄
  let covWrites0 : List (PendingOp k B RegVal) :=
    cfg₀.pending.filter (fun p => isWriteOp p.op && decide (A.δ p.reg ∉ crashS))
  have hcovW_sub0 : ∀ p ∈ covWrites0, p ∈ cfg₀.pending :=
    fun p hp => (List.mem_filter.1 hp).1
  have hcovW_nodup : (covWrites0.map PendingOp.id).Nodup :=
    List.Nodup.sublist (List.Sublist.map _ (List.filter_sublist)) hbase.hwf.1
  have hcovW_wr : ∀ p ∈ covWrites0, ∃ w, p.op = .write w := by
    intro p hp
    have hcond := (List.mem_filter.1 hp).2
    cases hop : p.op with
    | read => simp [hop, isWriteOp] at hcond
    | write w => exact ⟨w, rfl⟩
  have hcovW_notCrS : ∀ p ∈ covWrites0, A.δ p.reg ∉ crashS := by
    intro p hp
    have hcond := (List.mem_filter.1 hp).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    exact hcond.2
  have hcovW_inSt : ∀ p ∈ covWrites0, p ∈ st.cfg.pending := by
    intro p hp
    obtain ⟨w, hw⟩ := hcovW_wr p hp
    exact hinv.hcov0_pending p (hcovW_sub0 p hp) (by simp [hw, isWriteOp])
  -- Construct `r'` from `cfg₀`.
  let cfg1Cr : Cfg A := { cfg₀ with crashedServers := crashS }
  have hex1Cr : execTrace A cfg₀ (crashServersActs crashS.toList) = some cfg1Cr := by
    rw [execTrace_crashServersActs]
    congr 1; simp [cfg1Cr, hbase.hnoServerCrash]
  have hwf1Cr : PendingWellFormed cfg1Cr := hbase.hwf
  obtain ⟨cfg1Fl, hex1Fl, h1cs, h1cc, h1ao, h1ns, h1st, h1pend, h1memUn, h1memHit, hfoldIndep⟩ :=
    execTrace_flushOpsActs_writes covWrites0 hwf1Cr hcovW_sub0 hcovW_nodup hcovW_wr
      (fun p hp => hbase.hunlin p (hcovW_sub0 p hp)) hcovW_notCrS
      (fun p _ => by simp [cfg1Cr, hbase.hnoClientCrash])
  let cfg1Fin : Cfg A := { cfg1Fl with crashedClients := C₀ }
  have hex1Fin : execTrace A cfg1Fl (crashClientsActs C₀.toList) = some cfg1Fin := by
    rw [execTrace_crashClientsActs]
    congr 1; simp [cfg1Fin, h1cc, cfg1Cr, hbase.hnoClientCrash]
  let tr1 : List (StepAct k S Val) :=
    tr₀ ++ crashServersActs crashS.toList ++ flushOpsActs covWrites0 ++ crashClientsActs C₀.toList
  have hvalid1 : ValidRun A tr1 cfg1Fin :=
    validRun_append (validRun_append (validRun_append hpre hex1Cr) hex1Fl) hex1Fin
  -- Construct `r''` from `st.cfg`.
  let cfg2Cr : Cfg A := { st.cfg with crashedServers := crashS }
  have hex2Cr : execTrace A st.cfg (crashServersActs crashS.toList) = some cfg2Cr := by
    rw [execTrace_crashServersActs]
    congr 1; simp [cfg2Cr, hinv.hnoServerCrash]
  have hwf2Cr : PendingWellFormed cfg2Cr := hinv.hwf
  obtain ⟨cfg2Fl, hex2Fl, h2cs, h2cc, h2ao, h2ns, h2st, h2pend, h2memUn, h2memHit, _⟩ :=
    execTrace_flushOpsActs_writes covWrites0 hwf2Cr hcovW_inSt hcovW_nodup hcovW_wr
      (fun p hp => hinv.hunlin p (hcovW_inSt p hp)) hcovW_notCrS
      (fun p _ => by simp [cfg2Cr, hinv.hnoClientCrash])
  let C1 := insert (Client.writer ci) C₀
  let cfg2Fin : Cfg A := { cfg2Fl with crashedClients := C1 }
  have hex2Fin : execTrace A cfg2Fl (crashClientsActs C1.toList) = some cfg2Fin := by
    rw [execTrace_crashClientsActs]
    congr 1; simp [cfg2Fin, h2cc, cfg2Cr, hinv.hnoClientCrash]
  let tr2 : List (StepAct k S Val) :=
    tr₀ ++ st.ext ++ crashServersActs crashS.toList ++ flushOpsActs covWrites0 ++
      crashClientsActs C1.toList
  have hvalid2 : ValidRun A tr2 cfg2Fin :=
    validRun_append (validRun_append (validRun_append (validRun_append hpre hinv.hexec)
      hex2Cr) hex2Fl) hex2Fin
  -- Step 3: Prove `ClientIndist (.reader 0) cfg1Fin cfg2Fin`.
  have hoth := adExec_preserves_other_clients hbase (adInv_init hbase) hsw.hexecAd
  have hrdNeCi : Client.reader 0 ≠ Client.writer ci := by intro h; cases h
  have hrdNotInCovW : ∀ p ∈ covWrites0, p.id.1 ≠ .reader 0 := by
    intro p hp heq
    have hpc0 := hpendingC0 p (hcovW_sub0 p hp)
    rw [heq] at hpc0
    exact hreader0.2.2.2 hpc0
  have hind : ClientIndist (.reader 0) cfg1Fin cfg2Fin := {
    crashedServers_eq := by simp [cfg1Fin, cfg2Fin, h1cs, h2cs, cfg1Cr, cfg2Cr]
    mem_eq := fun b hbNotCr => by
      simp only [cfg1Fin, cfg2Fin, h1cs, cfg1Cr] at hbNotCr ⊢
      by_cases hb0 : b ∈ cov₀
      · obtain ⟨p, hp0, rfl, hpWr⟩ := (mem_covRegs_iff cfg₀ b).1 hb0
        have hpInCovW : p ∈ covWrites0 := List.mem_filter.2 ⟨hp0, by simp [hpWr, hbNotCr]⟩
        rw [h1memHit p.reg ⟨p, hpInCovW, rfl⟩, h2memHit p.reg ⟨p, hpInCovW, rfl⟩]
        exact hfoldIndep cfg1Cr.mem cfg2Cr.mem p.reg ⟨p, hpInCovW, rfl⟩
      · have hnotHit : ∀ p ∈ covWrites0, p.reg ≠ b := by
          intro p hp hpb
          obtain ⟨w, hw⟩ := hcovW_wr p hp
          exact hb0 ((mem_covRegs_iff cfg₀ b).2 ⟨p, hcovW_sub0 p hp, hpb, by simp [hw, isWriteOp]⟩)
        rw [h1memUn b hnotHit, h2memUn b hnotHit]
        change cfg₀.mem b = st.cfg.mem b
        have hbNotRr : b ∉ st.rr := by
          intro hbRr
          have hbX : A.δ b ∈ X := mem_img_iff.2 ⟨b, hinv.hrr_sub hbRr, rfl⟩
          have hbNotS1 : A.δ b ∉ S₁ := fun h => hbNotCr (Finset.mem_union_left _ h)
          have hbNotS4 : A.δ b ∉ S₄ := fun h => hbNotCr (Finset.mem_union_right _ h)
          have hbS23 : A.δ b ∈ S₂ ∪ S₃ := by
            by_contra hnot23
            apply hbNotS4
            rw [Finset.mem_sdiff]
            refine ⟨hbX, ?_⟩
            intro hu
            rw [Finset.mem_union, Finset.mem_union] at hu
            rcases hu with (h1 | h2) | h3
            · exact hbNotS1 h1
            · exact hnot23 (Finset.mem_union_left _ h2)
            · exact hnot23 (Finset.mem_union_right _ h3)
          rcases Finset.mem_union.1 hbS23 with hS2 | hS3
          · exact Finset.disjoint_left.1 hinv.h2_11 (Finset.mem_union_left _ hS2)
              (mem_img_iff.2 ⟨b, hbRr, rfl⟩)
          · have hF := (Finset.mem_sdiff.1 (Finset.mem_inter.1 hS3).2).1
            have hNotF1 := (Finset.mem_sdiff.1 (Finset.mem_inter.1 hS3).2).2
            exact hNotF1 (Finset.mem_inter.2 ⟨hF, mem_img_iff.2 ⟨b, hbRr, rfl⟩⟩)
        exact (hinv.hmem_eq b hb0 hbNotRr).symm
    crashedClient_iff := by
      simp [cfg1Fin, cfg2Fin, C1, hreader0.2.2.2, hrdNeCi]
    state_eq := by
      simp only [cfg1Fin, cfg2Fin]
      rw [h1st (.reader 0) hrdNotInCovW, h2st (.reader 0) hrdNotInCovW]
      exact (hoth.1 (.reader 0) hrdNeCi).1.symm
    activeOp_eq := by
      simp only [cfg1Fin, cfg2Fin, h1ao, h2ao, cfg1Cr, cfg2Cr]
      exact (hoth.1 (.reader 0) hrdNeCi).2.1.symm
    nextSeq_eq := by
      simp only [cfg1Fin, cfg2Fin, h1ns, h2ns, cfg1Cr, cfg2Cr]
      exact (hoth.1 (.reader 0) hrdNeCi).2.2.symm
    pending_eq := by
      have h1nil : cfg1Fin.pending.filter (fun p => decide (p.id.1 = .reader 0)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp heq
        simp only [decide_eq_true_eq] at heq
        have hp0 := (h1pend p).1 hp
        have hpc0 := hpendingC0 p hp0.1
        rw [heq] at hpc0
        exact hreader0.2.2.2 hpc0
      have h2nil : cfg2Fin.pending.filter (fun p => decide (p.id.1 = .reader 0)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp heq
        simp only [decide_eq_true_eq] at heq
        have hpSt : p ∈ st.cfg.pending := ((h2pend p).1 hp).1
        have hp0 := hoth.2 p hpSt (by rw [heq]; exact hrdNeCi)
        have hpc0 := hpendingC0 p hp0
        rw [heq] at hpc0
        exact hreader0.2.2.2 hpc0
      rw [h1nil, h2nil]
  }
  -- Step 4: Invoke `read()` by `.reader 0` in `r'`, terminate via `ObstructionFree`, and replay on `r''`.
  have hinvRd1 : stepCfg A cfg1Fin (.invokeRead (.reader 0)) =
      some { cfg1Fin with
        clientState := Function.update cfg1Fin.clientState (.reader 0)
          (A.onInvokeRead (.reader 0) (cfg1Fin.clientState (.reader 0)))
        activeOp := Function.update cfg1Fin.activeOp (.reader 0) (some .read) } := by
    have hnc : Client.reader 0 ∉ cfg1Fin.crashedClients := hreader0.2.2.2
    have ha0 : cfg1Fin.activeOp (.reader 0) = none := by
      simp [cfg1Fin, h1ao, cfg1Cr, hallIdle]
    have hstEq : cfg1Fin.clientState (.reader 0) = A.initState (.reader 0) := by
      simp only [cfg1Fin]; rw [h1st (.reader 0) hrdNotInCovW]; exact hreader0.1
    simp [stepCfg, hnc, ha0, hstEq, hreader0.2.2.1]
  let cfg1Rd : Cfg A :=
    { cfg1Fin with
      clientState := Function.update cfg1Fin.clientState (.reader 0)
        (A.onInvokeRead (.reader 0) (cfg1Fin.clientState (.reader 0)))
      activeOp := Function.update cfg1Fin.activeOp (.reader 0) (some .read) }
  have hvalid1Rd : ValidRun A (tr1 ++ [.invokeRead (.reader 0)]) cfg1Rd := by
    unfold ValidRun; rw [execTrace_append, hvalid1]; simp [execTrace, hinvRd1, cfg1Rd]
  have hunlin1Rd : PendingOpsUnlin cfg1Rd := fun p hp =>
    hbase.hunlin p ((h1pend p).1 hp).1
  obtain ⟨bs, cfg1End, hbsExec1, hbsDone1⟩ :=
    hSafe.obstructionFree (tr1 ++ [.invokeRead (.reader 0)]) cfg1Rd (.reader 0)
      hvalid1Rd (by simp only [cfg1Rd, cfg1Fin, h1cs, cfg1Cr]; exact hS14le) hunlin1Rd
      hreader0.2.2.2 (by simp [cfg1Rd, Function.update_self])
      (fun c' hc' _ => by
        show Function.update cfg1Fin.activeOp (.reader 0) (some .read) c' = none
        rw [Function.update_of_ne hc']
        simp [cfg1Fin, h1ao, cfg1Cr, hallIdle])
      (fun p hp _ hnotCr => by
        exfalso
        exact hnotCr (hpendingC0 p ((h1pend p).1 hp).1))
  have hexFull1 : execTrace A cfg1Fin (StepAct.invokeRead (.reader 0) :: soloBlocksToTrace bs) =
      some cfg1End := by
    simp only [execTrace, hinvRd1]; exact hbsExec1
  obtain ⟨cfg2Rd, hinvRd2, hindRd⟩ := replay_invokeRead hind hinvRd1
  obtain ⟨cfg2End, hbsExec2, hindEnd⟩ := replay_soloBlocks hindRd hbsExec1
  have hexFull2 : execTrace A cfg2Fin (StepAct.invokeRead (.reader 0) :: soloBlocksToTrace bs) =
      some cfg2End := by
    simp only [execTrace, hinvRd2]; exact hbsExec2
  -- Step 5: Extract identical read return value `vRet` in both `r'` and `r''`, contradicting `WS-Safety`!
  have hnoHL_crashS : ∀ a ∈ crashServersActs (k := k) (Val := Val) crashS.toList, NoHLAct a := by
    intro a ha; simp only [crashServersActs, List.mem_map] at ha
    obtain ⟨_, _, rfl⟩ := ha; exact noHLAct_crashServer _
  have hnoHL_flush : ∀ a ∈ flushOpsActs (S := S) (Val := Val) covWrites0, NoHLAct a := by
    intro a ha; simp only [flushOpsActs, List.mem_flatten, List.mem_map] at ha
    obtain ⟨_, ⟨_, _, rfl⟩, ha2⟩ := ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha2
    rcases ha2 with rfl | rfl
    · exact noHLAct_linOp _
    · exact noHLAct_respond _
  have hnoHL_crashC : ∀ (cs : List (Client k)) a,
      a ∈ crashClientsActs (S := S) (Val := Val) cs → NoHLAct a := by
    intro cs a ha; simp only [crashClientsActs, List.mem_map] at ha
    obtain ⟨_, _, rfl⟩ := ha; exact noHLAct_crashClient _
  have hnoW_solo := noWrite_reader_solo 0 bs
  -- Analyze `extractHLLog A tr1` and `extractHLLog A tr2`.
  have hlog1_eq : (extractHLLog A tr1).writes = (extractHLLog A tr₀).writes ∧
      (extractHLLog A tr1).reads = [] ∧
      (extractHLLog A tr₀).stepIdx ≤ (extractHLLog A tr1).stepIdx := by
    unfold extractHLLog
    have htail1 : execTrace A cfg₀
        (crashServersActs crashS.toList ++ flushOpsActs covWrites0 ++
          crashClientsActs C₀.toList) = some cfg1Fin := by
      simp only [execTrace_append, hex1Cr, hex1Fl, hex1Fin]
    have htr1Eq : tr1 = tr₀ ++ (crashServersActs crashS.toList ++ flushOpsActs covWrites0 ++
        crashClientsActs C₀.toList) := by simp [tr1, List.append_assoc]
    rw [htr1Eq, extractHLLogAux_append A (initCfg A) cfg₀ _ tr₀ _ hpre]
    have hnoHL1 : ∀ a ∈ crashServersActs (k := k) (Val := Val) crashS.toList ++
        flushOpsActs covWrites0 ++ crashClientsActs C₀.toList,
        (∀ j w, a ≠ .invokeWrite j w) ∧ (∀ j, a ≠ .returnWrite j) ∧
        (∀ c, a ≠ .invokeRead c) ∧ (∀ c, a ≠ .returnRead c) := by
      intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · rcases List.mem_append.1 ha with ha | ha
        · exact hnoHL_crashS a ha
        · exact hnoHL_flush a ha
      · exact hnoHL_crashC _ a ha
    refine ⟨extractHLLogAux_writes_of_noWrite A cfg₀ cfg1Fin _ _ htail1
        (fun a ha => ⟨(hnoHL1 a ha).1, (hnoHL1 a ha).2.1⟩),
      (extractHLLogAux_reads_of_noRead A cfg₀ cfg1Fin _ _ htail1
        (fun a ha => ⟨(hnoHL1 a ha).2.2.1, (hnoHL1 a ha).2.2.2⟩)).trans hlog0_reads, ?_⟩
    rw [extractHLLogAux_stepIdx A cfg₀ cfg1Fin _ _ htail1]; omega
  obtain ⟨midW, hshapeW, hnoHLW⟩ := hsw.hshape
  have hlogSt := extractHLLogAux_singleWrite A cfg₀ st.cfg (extractHLLog A tr₀) ci v midW
    (by rw [← hshapeW]; exact hinv.hexec) hnoHLW hlog0_comp (by rw [hlog0_reads]; simp)
  obtain ⟨⟨wNew, _, hwNewVal, hwNewStart, hwNewEnd, hstW⟩, hstR, hstStep, _⟩ := hlogSt
  have hlog2_eq : (extractHLLog A tr2).writes = (extractHLLog A tr₀).writes ++ [wNew] ∧
      (extractHLLog A tr2).reads = [] ∧
      (extractHLLog A tr₀).stepIdx + 1 + midW.length + 1 ≤ (extractHLLog A tr2).stepIdx := by
    unfold extractHLLog
    have htail2 : execTrace A st.cfg
        (crashServersActs crashS.toList ++ flushOpsActs covWrites0 ++
          crashClientsActs C1.toList) = some cfg2Fin := by
      simp only [execTrace_append, hex2Cr, hex2Fl, hex2Fin]
    have htr2Eq : tr2 = (tr₀ ++ st.ext) ++ (crashServersActs crashS.toList ++
        flushOpsActs covWrites0 ++ crashClientsActs C1.toList) := by simp [tr2, List.append_assoc]
    have hpreSt : execTrace A (initCfg A) (tr₀ ++ st.ext) = some st.cfg :=
      validRun_append hpre hinv.hexec
    rw [htr2Eq, extractHLLogAux_append A (initCfg A) st.cfg _ (tr₀ ++ st.ext) _ hpreSt,
      extractHLLogAux_append A (initCfg A) cfg₀ _ tr₀ st.ext hpre]
    have hnoHL2 : ∀ a ∈ crashServersActs (k := k) (Val := Val) crashS.toList ++
        flushOpsActs covWrites0 ++ crashClientsActs C1.toList,
        (∀ j w, a ≠ .invokeWrite j w) ∧ (∀ j, a ≠ .returnWrite j) ∧
        (∀ c, a ≠ .invokeRead c) ∧ (∀ c, a ≠ .returnRead c) := by
      intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · rcases List.mem_append.1 ha with ha | ha
        · exact hnoHL_crashS a ha
        · exact hnoHL_flush a ha
      · exact hnoHL_crashC _ a ha
    have hEqW : (extractHLLogAux A cfg₀ (extractHLLog A tr₀) st.ext).writes =
        (extractHLLog A tr₀).writes ++ [wNew] := by rw [hshapeW]; exact hstW
    have hEqR : (extractHLLogAux A cfg₀ (extractHLLog A tr₀) st.ext).reads = [] := by
      rw [hshapeW]; exact hstR.trans hlog0_reads
    have hEqS : (extractHLLogAux A cfg₀ (extractHLLogAux A (initCfg A) (emptyHLLog k Val) tr₀)
        st.ext).stepIdx =
        (extractHLLogAux A (initCfg A) (emptyHLLog k Val) tr₀).stepIdx + 1 + midW.length + 1 := by
      rw [hshapeW]; exact hstStep
    refine ⟨(extractHLLogAux_writes_of_noWrite A st.cfg cfg2Fin _ _ htail2
        (fun a ha => ⟨(hnoHL2 a ha).1, (hnoHL2 a ha).2.1⟩)).trans hEqW,
      (extractHLLogAux_reads_of_noRead A st.cfg cfg2Fin _ _ htail2
        (fun a ha => ⟨(hnoHL2 a ha).2.2.1, (hnoHL2 a ha).2.2.2⟩)).trans hEqR, ?_⟩
    rw [extractHLLogAux_stepIdx A st.cfg cfg2Fin _ _ htail2, hEqS]; omega
  obtain ⟨r₁, r₂, vRet, e₁, e₂, hr1, hr2, hv1, hv2, hs1, hs2, he1, he2⟩ :=
    replay_soloRead_same_val bs hind (extractHLLog A tr1) (extractHLLog A tr2)
      (by rw [hlog1_eq.2.1]; simp) (by rw [hlog2_eq.2.1]; simp) hexFull1 hexFull2 hbsDone1
  let full1 := tr1 ++ (StepAct.invokeRead (.reader 0) :: soloBlocksToTrace bs)
  let full2 := tr2 ++ (StepAct.invokeRead (.reader 0) :: soloBlocksToTrace bs)
  have hvalidFull1 : ValidRun A full1 cfg1End := validRun_append hvalid1 hexFull1
  have hvalidFull2 : ValidRun A full2 cfg2End := validRun_append hvalid2 hexFull2
  have hcrEnd1 : cfg1End.crashedServers.card ≤ f := by
    rw [soloBlocks_crashedServers_eq hbsExec1]
    simp only [cfg1Rd, cfg1Fin, h1cs, cfg1Cr]
    exact hS14le
  have hcrEnd2 : cfg2End.crashedServers.card ≤ f := by
    rw [← hindEnd.crashedServers_eq]; exact hcrEnd1
  have hfull1W : (extractHLLog A full1).writes = (extractHLLog A tr₀).writes := by
    unfold extractHLLog
    rw [extractHLLogAux_append A (initCfg A) cfg1Fin _ tr1 _ hvalid1]
    exact (extractHLLogAux_writes_of_noWrite A cfg1Fin cfg1End _ _ hexFull1 hnoW_solo).trans
      hlog1_eq.1
  have hfull2W : (extractHLLog A full2).writes = (extractHLLog A tr₀).writes ++ [wNew] := by
    unfold extractHLLog
    rw [extractHLLogAux_append A (initCfg A) cfg2Fin _ tr2 _ hvalid2]
    exact (extractHLLogAux_writes_of_noWrite A cfg2Fin cfg2End _ _ hexFull2 hnoW_solo).trans
      hlog2_eq.1
  have hwsFull1 : WriteSequential A full1 := by
    unfold WriteSequential; rw [hfull1W]; exact hlog0_ws
  have hwsFull2 : WriteSequential A full2 := by
    unfold WriteSequential; rw [hfull2W]
    intro i j hij hj
    rw [List.length_append, List.length_singleton] at hj
    by_cases hjlt : j < (extractHLLog A tr₀).writes.length
    · simp only [List.getElem_append_left (Nat.lt_trans hij hjlt), List.getElem_append_left hjlt]
      exact hlog0_ws i j hij hjlt
    · have hjeq : j = (extractHLLog A tr₀).writes.length := by omega
      have hilt : i < (extractHLLog A tr₀).writes.length := by omega
      simp only [List.getElem_append_left hilt]
      have hgetR : ((extractHLLog A tr₀).writes ++ [wNew])[j]'
          (by rw [List.length_append, List.length_singleton]; omega) = wNew := by
        simp [hjeq]
      rw [hgetR]
      obtain ⟨e, he, hle⟩ := hlog0_comp _ (List.getElem_mem hilt)
      exact ⟨e, he, by rw [hwNewStart]; omega⟩
  have hprec1 : ∀ w ∈ (extractHLLog A full1).writes, w.iv.precedes r₁.iv := by
    intro w hw
    rw [hfull1W] at hw
    obtain ⟨e, he, hle⟩ := hlog0_comp w hw
    exact ⟨e, he, by rw [hs1]; have := hlog1_eq.2.2; omega⟩
  have hprec2 : ∀ w ∈ (extractHLLog A full2).writes, w.iv.precedes r₂.iv := by
    intro w hw
    rw [hfull2W, List.mem_append, List.mem_singleton] at hw
    rcases hw with hw | rfl
    · obtain ⟨e, he, hle⟩ := hlog0_comp w hw
      exact ⟨e, he, by rw [hs2]; have := hlog2_eq.2.2; omega⟩
    · exact ⟨_, hwNewEnd, by rw [hs2]; have := hlog2_eq.2.2; omega⟩
  have hr1In : r₁ ∈ (extractHLLog A full1).reads := by
    unfold extractHLLog
    rw [extractHLLogAux_append A (initCfg A) cfg1Fin _ tr1 _ hvalid1]
    exact hr1
  have hr2In : r₂ ∈ (extractHLLog A full2).reads := by
    unfold extractHLLog
    rw [extractHLLogAux_append A (initCfg A) cfg2Fin _ tr2 _ hvalid2]
    exact hr2
  have hlin1 := hSafe.wsSafe full1 cfg1End hvalidFull1 hcrEnd1 hwsFull1 r₁ hr1In vRet e₁ hv1 he1
    (fun w hw hconc => hconc.1 (hprec1 w hw))
  have hlin2 := hSafe.wsSafe full2 cfg2End hvalidFull2 hcrEnd2 hwsFull2 r₂ hr2In vRet e₂ hv2 he2
    (fun w hw hconc => hconc.1 (hprec2 w hw))
  have hval1 : vRet = prevVal := by
    have hres := hasReadLinearization_of_all_writes_precede hwsFull1 hprec1 hlin1
    rw [hfull1W] at hres
    rcases hres with ⟨hnil, hEq⟩ | ⟨hpos, hEq⟩
    · rcases hprevVal with ⟨_, hpEq⟩ | ⟨hpos, _⟩
      · exact hEq.trans hpEq.symm
      · rw [hnil] at hpos; simp at hpos
    · rcases hprevVal with ⟨hnil, _⟩ | ⟨_, hpEq⟩
      · rw [hnil] at hpos; simp at hpos
      · exact hEq.trans hpEq.symm
  have hval2 : vRet = v := by
    have hres := hasReadLinearization_of_all_writes_precede hwsFull2 hprec2 hlin2
    rw [hfull2W] at hres
    rcases hres with ⟨hnil, _⟩ | ⟨_, hEq⟩
    · simp at hnil
    · have hgetLast : ((extractHLLog A tr₀).writes ++ [wNew])[((extractHLLog A tr₀).writes ++
          [wNew]).length - 1]'(by simp) = wNew := by
        simp [List.getElem_append_right]
      rw [hgetLast, hwNewVal] at hEq
      exact hEq
  exact hneVal (hval2.symm.trans hval1)

/-- **Corollary 2 (Section 3.2):** Under the hypotheses of `Lemma 4`, at the time `t_r` when `W_i`
returns, `|Q_i(t_r)| = f`. -/
theorem corollary2_Q_card_eq_f {k : ℕ} {S B Val RegVal LState : Type}
    [DecidableEq S] [DecidableEq B] {A : FaultProneAlg k S B Val RegVal LState}
    {F : Finset S} {f : ℕ} {C₀ : Finset (Client k)} {ci : Fin k} {cfg₀ : Cfg A}
    {st : AdState A}
    (hbase : AdBaseInv F f C₀ ci cfg₀)
    (hexec : AdExec F f C₀ (covRegs cfg₀) ci (initAdState cfg₀) st)
    (hgt : 2 * f < (img A.δ (st.tr \ covRegs cfg₀)).card) :
    st.Q.card = f := by
  have hinv := (lemma2_exec hbase (adInv_init hbase) hexec).1
  have hle := hinv.h2_5
  by_contra hne
  have hQlt : st.Q.card < f := by omega
  have hcandLt : (img A.δ (covI (covRegs cfg₀) st) \ F).card < f := by
    by_contra hge
    have := hinv.h2_9 (Nat.le_of_not_lt hge)
    omega
  have hrrEmpty := hinv.h2_10 hcandLt
  have htrSub : st.tr \ covRegs cfg₀ ⊆ covI (covRegs cfg₀) st ∪ st.rr :=
    adExec_tr_sub_covI_union_rr hbase hexec
  have hsub : img A.δ (st.tr \ covRegs cfg₀) \ F ⊆ img A.δ (covI (covRegs cfg₀) st) \ F := by
    intro s hs
    rw [Finset.mem_sdiff] at hs ⊢
    obtain ⟨b, hb, rfl⟩ := mem_img_iff.1 hs.1
    rcases Finset.mem_union.1 (htrSub hb) with hc | hr
    · exact ⟨mem_img_iff.2 ⟨b, hc, rfl⟩, hs.2⟩
    · exfalso
      have hm : A.δ b ∈ img A.δ st.rr \ F := Finset.mem_sdiff.2 ⟨mem_img_iff.2 ⟨b, hr, rfl⟩, hs.2⟩
      rw [hrrEmpty] at hm
      exact Finset.notMem_empty _ hm
  have hsdiffCard : (img A.δ (st.tr \ covRegs cfg₀) \ F).card ≥ f := by
    have hu : img A.δ (st.tr \ covRegs cfg₀) ⊆ (img A.δ (st.tr \ covRegs cfg₀) \ F) ∪ F := by
      intro x hx
      by_cases hF : x ∈ F
      · exact Finset.mem_union_right _ hF
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hx, hF⟩)
    have hcu := le_trans (Finset.card_le_card hu) (Finset.card_union_le _ _)
    have hFc := hbase.hFcard
    omega
  have hle2 := Finset.card_le_card hsub
  omega

/-! ## Section 3: Unconditional `[ChocklerS17-E1]` Repair & Extended `Lemma 1` -/

/-- **Unconditional `[ChocklerS17-E1]` Repair (`G_i(t') = ∅`):** Whenever `|Q_i(t')| = f` in an
`AdInv` state `st'` (which holds for every extension after `Corollary 2`), `G_i(t') = ∅`
unconditionally — whether `|F_i(t')| ≤ f` OR `|F_i(t')| = f + 1`! -/
theorem lemma1_drain_gI_empty {k : ℕ} {S B Val RegVal LState : Type}
    [DecidableEq S] [DecidableEq B] {A : FaultProneAlg k S B Val RegVal LState}
    {F : Finset S} {f : ℕ} {C₀ : Finset (Client k)} {ci : Fin k} {cfg₀ : Cfg A}
    {st' : AdState A}
    (hbase : AdBaseInv F f C₀ ci cfg₀) (_hinv : AdInv F f C₀ ci cfg₀ st')
    (hQeq : st'.Q.card = f) :
    gI F (covRegs cfg₀) st' = ∅ := by
  unfold gI
  by_cases hlt : st'.Q.card < (fI F st').card
  · simp only [hlt, ↓reduceIte]
    have hFge : f + 1 ≤ (fI F st').card := by omega
    have hFsub : fI F st' ⊆ F := Finset.inter_subset_left
    have hFeq : fI F st' = F :=
      Finset.eq_of_subset_of_card_le hFsub (by rw [hbase.hFcard]; exact hFge)
    simp [mI, hFeq]
  · simp [hlt]

/-- **Negative Control (`[ChocklerS17-E1]` Refutation):** The published deduction in `Lemma 1`
(`p. 8`: "`|Q_i(t_r)| = f` and `|F_i(t_r)| - |Q_i(t_r)| ≤ 1` imply `|F_i(t_r)| = f + 1`") is
mathematically FALSE; e.g., `f = 1, |Q_i| = 1, |F_i| = 0` satisfies all premises while `0 ≠ 2`. -/
theorem chocklerS17_E1_paper_step_refutation :
    ¬ (∀ f q fi : ℕ, 1 ≤ f → q = f → fi ≤ q + 1 → fi ≤ f + 1 → fi = f + 1) := by
  intro h
  have := h 1 1 0 (by omega) rfl (by omega) (by omega)
  omega

/-- Draining all pending low-level writes on `δ⁻¹(F)` once `|Q_i(t_r)| = f` via `AdExec`
(`respondWrite` steps only — zero high-level actions!), achieving `δ(Cov(t')) ∩ F = ∅`. -/
theorem lemma1_drain_F_writes {k : ℕ} {S B Val RegVal LState : Type}
    [DecidableEq S] [DecidableEq B] {A : FaultProneAlg k S B Val RegVal LState}
    {F : Finset S} {f : ℕ} {C₀ : Finset (Client k)} {ci : Fin k} {cfg₀ : Cfg A}
    {st : AdState A}
    (hbase : AdBaseInv F f C₀ ci cfg₀) (hinv : AdInv F f C₀ ci cfg₀ st)
    (hQeq : st.Q.card = f) :
    ∃ (st' : AdState A) (drainActs : List (StepAct k S Val)),
      AdExec F f C₀ (covRegs cfg₀) ci st st' ∧
      st'.ext = st.ext ++ drainActs ∧
      (∀ a ∈ drainActs, (∀ j w, a ≠ .invokeWrite j w) ∧ (∀ j, a ≠ .returnWrite j) ∧
        (∀ c, a ≠ .invokeRead c) ∧ (∀ c, a ≠ .returnRead c)) ∧
      st'.cfg.activeOp = st.cfg.activeOp ∧
      Disjoint (img A.δ (covRegs st'.cfg)) F ∧
      (∀ c, c ≠ .writer ci →
        st'.cfg.clientState c = st.cfg.clientState c ∧
        st'.cfg.nextSeq c = st.cfg.nextSeq c) ∧
      (∀ p ∈ st'.cfg.pending, p.id.1 ≠ .writer ci → p ∈ st.cfg.pending) := by
  -- Strong induction on the number of pending writes targeting `F`.
  have hgen : ∀ n (s : AdState A), AdInv F f C₀ ci cfg₀ s → s.Q.card = f →
      (s.cfg.pending.filter (fun p => isWriteOp p.op && decide (A.δ p.reg ∈ F))).length ≤ n →
      ∃ (s' : AdState A) (acts : List (StepAct k S Val)),
        AdExec F f C₀ (covRegs cfg₀) ci s s' ∧
        s'.ext = s.ext ++ acts ∧
        (∀ a ∈ acts, (∀ j w, a ≠ .invokeWrite j w) ∧ (∀ j, a ≠ .returnWrite j) ∧
          (∀ c, a ≠ .invokeRead c) ∧ (∀ c, a ≠ .returnRead c)) ∧
        s'.cfg.activeOp = s.cfg.activeOp ∧
        Disjoint (img A.δ (covRegs s'.cfg)) F := by
    intro n
    induction n with
    | zero =>
      intro s hs _ hlen0
      refine ⟨s, [], AdExec.refl s, by simp, by simp, rfl, ?_⟩
      rw [Finset.disjoint_left]
      intro srv hsImg hsF
      obtain ⟨b, hb, rfl⟩ := mem_img_iff.1 hsImg
      obtain ⟨p, hp, rfl, hpWr⟩ := (mem_covRegs_iff s.cfg b).1 hb
      have hnil : s.cfg.pending.filter (fun q => isWriteOp q.op && decide (A.δ q.reg ∈ F)) = [] :=
        List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hlen0)
      have hmem : p ∈ s.cfg.pending.filter (fun q => isWriteOp q.op && decide (A.δ q.reg ∈ F)) :=
        List.mem_filter.2 ⟨hp, by simp [hpWr, hsF]⟩
      rw [hnil] at hmem; cases hmem
    | succ n ih =>
      intro s hs hQs hlen
      cases hfilt : s.cfg.pending.filter (fun q => isWriteOp q.op && decide (A.δ q.reg ∈ F)) with
      | nil =>
        refine ⟨s, [], AdExec.refl s, by simp, by simp, rfl, ?_⟩
        rw [Finset.disjoint_left]
        intro srv hsImg hsF
        obtain ⟨b, hb, rfl⟩ := mem_img_iff.1 hsImg
        obtain ⟨p, hp, rfl, hpWr⟩ := (mem_covRegs_iff s.cfg b).1 hb
        have hmem : p ∈ s.cfg.pending.filter (fun q => isWriteOp q.op && decide (A.δ q.reg ∈ F)) :=
          List.mem_filter.2 ⟨hp, by simp [hpWr, hsF]⟩
        rw [hfilt] at hmem; cases hmem
      | cons p rest =>
        have hpFilt : p ∈ s.cfg.pending.filter (fun q => isWriteOp q.op && decide (A.δ q.reg ∈ F)) := by
          rw [hfilt]; exact List.mem_cons_self
        obtain ⟨hpMem, hpCond⟩ := List.mem_filter.1 hpFilt
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpCond
        obtain ⟨hpWr, hpF⟩ := hpCond
        cases hop : p.op with
        | read => simp [hop, isWriteOp] at hpWr
        | write w =>
          have hpNot0 : p ∉ cfg₀.pending := by
            intro hp0
            exact Finset.disjoint_left.1 hbase.hcovDisjF
              (mem_img_iff.2 ⟨p.reg, (mem_covRegs_iff cfg₀ p.reg).2 ⟨p, hp0, rfl, hpWr⟩, rfl⟩) hpF
          have hpNotC0 : p.id.1 ∉ C₀ := by
            rcases hs.hnew_write p hpMem hpWr with hp0 | ⟨hci, _⟩
            · exact False.elim (hpNot0 hp0)
            · rw [hci]; exact hbase.hci_not_mem
          have hpNotQ : A.δ p.reg ∉ s.Q := fun hQ => (Finset.mem_sdiff.1 (hs.h2_1 hQ)).2 hpF
          have hgEmpty := lemma1_drain_gI_empty hbase hs hQs
          have hnotBlk : ¬ BlockedWrite F C₀ (covRegs cfg₀) s p := by
            rintro ⟨_, h1 | h2⟩
            · exact hpNotC0 h1
            · rw [hgEmpty, Finset.union_empty] at h2; exact hpNotQ h2
          have hsNotCr : A.δ p.reg ∉ s.cfg.crashedServers := by
            rw [hs.hnoServerCrash]; exact Finset.notMem_empty _
          have hcNotCr : p.id.1 ∉ s.cfg.crashedClients := by
            rw [hs.hnoClientCrash]; exact Finset.notMem_empty _
          have hex := execTrace_flush_one_write hs.hwf hpMem hop (hs.hunlin p hpMem) hsNotCr hcNotCr
          rw [erasePending_setPendingLin_self] at hex
          let cfg1 : Cfg A :=
            { s.cfg with
              mem := Function.update s.cfg.mem p.reg w
              clientState := Function.update s.cfg.clientState p.id.1
                (A.onRespond p.id.1 (s.cfg.clientState p.id.1) p.reg .writeAck)
              pending := erasePending p.id s.cfg.pending }
          let s1 : AdState A :=
            { cfg := cfg1
              tr := s.tr
              rr := if p.reg ∈ covRegs cfg₀ then s.rr else insert p.reg s.rr
              Q := nextQ F f (covRegs cfg₀) s.Q cfg1
              ext := s.ext ++ [.linOp p.id, .respond p.id] }
          have hstep : AdStep F f C₀ (covRegs cfg₀) ci s s1 :=
            AdStep.respondWrite s p w cfg1 hpMem hop hnotBlk hex
          obtain ⟨hs1, hQsub, _, _⟩ := lemma2_step hbase hs hstep rfl
          have hQs1 : s1.Q.card = f := by
            have h1 := Finset.card_le_card hQsub
            have h2 := hs1.h2_5
            omega
          have hlen1 : (s1.cfg.pending.filter
              (fun q => isWriteOp q.op && decide (A.δ q.reg ∈ F))).length ≤ n := by
            -- `erasePending p.id` strictly drops `p` from the filtered list!
            have hlt : (s1.cfg.pending.filter
                (fun q => isWriteOp q.op && decide (A.δ q.reg ∈ F))).length <
                (s.cfg.pending.filter
                  (fun q => isWriteOp q.op && decide (A.δ q.reg ∈ F))).length := by
              have hdrop : ∀ (ls : List (PendingOp k B RegVal)) (pred : PendingOp k B RegVal → Bool),
                  (ls.map PendingOp.id).Nodup → p ∈ ls → pred p = true →
                  ((erasePending p.id ls).filter pred).length + 1 = (ls.filter pred).length := by
                intro ls pred hnd hmem hpr
                induction ls with
                | nil => cases hmem
                | cons a as ihl =>
                  simp only [List.map_cons, List.nodup_cons] at hnd
                  simp only [erasePending]
                  rcases List.mem_cons.1 hmem with rfl | hmem'
                  · simp [hpr]
                  · have hne : a.id ≠ p.id := fun heq =>
                      hnd.1 (heq ▸ List.mem_map_of_mem hmem')
                    simp only [hne, ↓reduceIte, List.filter_cons]
                    split_ifs
                    · simp only [List.length_cons]; have := ihl hnd.2 hmem'; omega
                    · exact ihl hnd.2 hmem'
              have := hdrop s.cfg.pending (fun q => isWriteOp q.op && decide (A.δ q.reg ∈ F))
                hs.hwf.1 hpMem (by simp [hpWr, hpF])
              change ((erasePending p.id s.cfg.pending).filter _).length < _
              omega
            omega
          obtain ⟨s', acts', hex', hext', hnoHL', hao', hdisj'⟩ := ih s1 hs1 hQs1 hlen1
          refine ⟨s', [.linOp p.id, .respond p.id] ++ acts',
            AdExec.trans (AdExec.single hstep) hex', by simp [hext', s1], ?_, hao', hdisj'⟩
          intro a ha
          rcases List.mem_append.1 ha with ha | ha
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl
            · exact noHLAct_linOp _
            · exact noHLAct_respond _
          · exact hnoHL' a ha
  obtain ⟨st', acts, hex, hext, hnoHL, hao, hdisj⟩ :=
    hgen _ st hinv hQeq (le_refl _)
  have hoth := adExec_preserves_other_clients hbase hinv hex
  exact ⟨st', acts, hex, hext, hnoHL, hao, hdisj,
    fun c hc => ⟨(hoth.1 c hc).1, (hoth.1 c hc).2.2⟩, hoth.2⟩

/-- The set of the first `i` writer clients `{.writer 0, ..., .writer (i-1)}`. -/
def firstWriters (k i : ℕ) : Finset (Client k) :=
  (Finset.univ.filter (fun j : Fin k => j.val < i)).image Client.writer

/-- Membership characterization for `firstWriters`. -/
theorem mem_firstWriters_iff {k i : ℕ} {c : Client k} :
    c ∈ firstWriters k i ↔ ∃ j : Fin k, j.val < i ∧ c = Client.writer j := by
  simp [firstWriters]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩

/-- Stage `i` witness packaged by **Extended `Lemma 1`**: a failure-free write-only sequential
run `tr` ending at `cfg` consisting of `i` complete high-level writes of distinct values
`vals 1, ..., vals i` by distinct writers `0, ..., i-1`, satisfying `Lemma 1(a)-(b)` and
`pointContention ≤ 1` (`= 1` when `i ≥ 1`). -/
structure Lemma1Stage {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S] [DecidableEq B]
    (A : FaultProneAlg k S B Val RegVal LState) (F : Finset S) (f : ℕ)
    (vals : Fin (k + 1) → Val) (i : ℕ) (tr : List (StepAct k S Val)) (cfg : Cfg A) : Prop where
  -- Valid run from `initCfg A`.
  hvalid : ValidRun A tr cfg
  -- Failure-free.
  hnoServerCrash : cfg.crashedServers = ∅
  hnoClientCrash : cfg.crashedClients = ∅
  -- Assumption 1 holds.
  hunlin : PendingOpsUnlin cfg
  -- All clients are idle at the end of stage `i`.
  hallIdle : ∀ c, cfg.activeOp c = none
  -- Clients outside `firstWriters k i` remain untouched in their initial states.
  huntouched : ∀ c, c ∉ firstWriters k i →
    cfg.clientState c = A.initState c ∧ cfg.nextSeq c = 0 ∧ ∀ p ∈ cfg.pending, p.id.1 ≠ c
  -- Write-only sequential log of `i` complete writes.
  hws : IsWriteSequentialLog (extractHLLog A tr).writes
  hreads : (extractHLLog A tr).reads = []
  hwLen : (extractHLLog A tr).writes.length = i
  hcomp : ∀ w ∈ (extractHLLog A tr).writes,
    ∃ e, w.iv.endCfg = some e ∧ e ≤ (extractHLLog A tr).stepIdx
  -- Last written value matches `vals ⟨i, _⟩` (or `A.initVal` when `i = 0`).
  hlastVal : (hi : i ≤ k) →
    ((extractHLLog A tr).writes = [] ∧ vals ⟨i, Nat.lt_succ_of_le hi⟩ = A.initVal) ∨
    (∃ (hpos : 0 < (extractHLLog A tr).writes.length),
      vals ⟨i, Nat.lt_succ_of_le hi⟩ =
        ((extractHLLog A tr).writes[(extractHLLog A tr).writes.length - 1]'(by omega)).val)
  -- Point contention is `≤ 1` (and `= 1` when `i ≥ 1`).
  hcont : pointContention A tr = if i = 0 then 0 else 1
  -- **Lemma 1(a):** `|Cov(t_i)| ≥ i * f`.
  h1a : i * f ≤ (covRegs cfg).card
  -- **Lemma 1(b):** `δ(Cov(t_i)) ∩ F = ∅`.
  h1b : Disjoint (img A.δ (covRegs cfg)) F

/-- Single inductive step advancing `Lemma1Stage` from writer `i` to writer `i + 1`. -/
private theorem lemma1_stage_step {k : ℕ} {S B Val RegVal LState : Type}
    [DecidableEq S] [DecidableEq B] {A : FaultProneAlg k S B Val RegVal LState}
    {F : Finset S} {f : ℕ} (hf : 1 ≤ f) (hFcard : F.card = f + 1)
    (hSafe : IsFTolerantWSSafeOF A f)
    (hinitIdle : ∀ c, A.nextAction c (A.initState c) = .idle)
    (vals : Fin (k + 1) → Val) (hvalInj : Function.Injective vals)
    (i : ℕ) (hi : i < k) (tr₀ : List (StepAct k S Val)) (cfg₀ : Cfg A)
    (hS : Lemma1Stage A F f vals i tr₀ cfg₀) :
    ∃ (tr₁ : List (StepAct k S Val)) (cfg₁ : Cfg A) (trSet : Finset B),
      Lemma1Stage A F f vals (i + 1) tr₁ cfg₁ ∧
      2 * f < (img A.δ (trSet \ covRegs cfg₀)).card ∧
      f ≤ (img A.δ (covRegs cfg₁ \ covRegs cfg₀)).card ∧
      covRegs cfg₀ ⊆ covRegs cfg₁ := by
  let ci : Fin k := ⟨i, hi⟩
  let v : Val := vals ⟨i + 1, Nat.succ_lt_succ hi⟩
  let prevVal : Val := vals ⟨i, Nat.lt_succ_of_le (Nat.le_of_lt hi)⟩
  have hciNotIn : Client.writer ci ∉ firstWriters k i := by
    rw [mem_firstWriters_iff]
    rintro ⟨j, hj, heq⟩
    have : ci = j := by cases heq; rfl
    subst this; exact Nat.lt_irrefl i hj
  have hbase : AdBaseInv F f (firstWriters k i) ci cfg₀ := {
    hf := hf, hFcard := hFcard, hci_not_mem := hciNotIn
    hnoServerCrash := hS.hnoServerCrash, hnoClientCrash := hS.hnoClientCrash
    hwf := validRun_pendingWellFormed hS.hvalid, hunlin := hS.hunlin
    hpendingC0 := fun p hp _ => by
      by_contra hnot; exact (hS.huntouched p.id.1 hnot).2.2 p hp rfl
    hcovDisjF := hS.h1b
  }
  have hciUnt := hS.huntouched (.writer ci) hciNotIn
  have hpendingC0 : ∀ p ∈ cfg₀.pending, p.id.1 ∈ firstWriters k i := fun p hp => by
    by_contra hnot; exact (hS.huntouched p.id.1 hnot).2.2 p hp rfl
  obtain ⟨stR, hsw⟩ := lemma3_write_terminates hSafe.obstructionFree hS.hvalid hbase
    hS.hallIdle (by rw [hciUnt.1]; exact hinitIdle (.writer ci)) hpendingC0
  have hrdNotIn : Client.reader 0 ∉ firstWriters k i := by
    rw [mem_firstWriters_iff]; rintro ⟨_, _, h⟩; cases h
  have hrdUnt := hS.huntouched (.reader 0) hrdNotIn
  have hneVal : v ≠ prevVal := by
    intro heq; have := congrArg Fin.val (hvalInj heq); dsimp only at this; omega
  have hgt2f := lemma4_writes_gt_2f_servers hSafe hS.hvalid hbase hsw hS.hallIdle hpendingC0
    ⟨hrdUnt.1, hrdUnt.2.1, hinitIdle (.reader 0), hrdNotIn⟩
    hS.hws hS.hreads hS.hcomp (hS.hlastVal (Nat.le_of_lt hi)) hneVal
  have hQeq := corollary2_Q_card_eq_f hbase hsw.hexecAd hgt2f
  have hinvR := (lemma2_exec hbase (adInv_init hbase) hsw.hexecAd).1
  obtain ⟨stD, drainActs, hexD, hextD, hnoHLD, haoD, hdisjD, _, _⟩ :=
    lemma1_drain_F_writes hbase hinvR hQeq
  have htrSubD : stR.tr ⊆ stD.tr := by
    have hgenTr : ∀ {s₁ s₂ : AdState A},
        AdExec F f (firstWriters k i) (covRegs cfg₀) ci s₁ s₂ → s₁.tr ⊆ s₂.tr := by
      intro s₁ s₂ hEx
      induction hEx with
      | refl => exact Finset.Subset.rfl
      | @tail _ _ _ hst ih =>
        cases hst with
        | triggerWrite _ _ _ _ _ _ => exact Finset.Subset.trans ih (Finset.subset_insert _ _)
        | _ => exact ih
    exact hgenTr hexD
  have hexFull : AdExec F f (firstWriters k i) (covRegs cfg₀) ci (initAdState cfg₀) stD :=
    AdExec.trans hsw.hexecAd hexD
  obtain ⟨hinvD, hQsubD, _, _⟩ := lemma2_exec hbase hinvR hexD
  have hQeqD : stD.Q.card = f := by
    have := Finset.card_le_card hQsubD; have := hinvD.h2_5; omega
  have h1c : 2 * f < (img A.δ (stD.tr \ covRegs cfg₀)).card :=
    lt_of_lt_of_le hgt2f (Finset.card_le_card (img_mono A.δ
      (Finset.sdiff_subset_sdiff htrSubD Finset.Subset.rfl)))
  have h1d : f ≤ (img A.δ (covRegs stD.cfg \ covRegs cfg₀)).card := by
    have hsub : stD.Q ⊆ img A.δ (covRegs stD.cfg \ covRegs cfg₀) :=
      Finset.Subset.trans hinvD.h2_1 Finset.sdiff_subset
    have := Finset.card_le_card hsub; omega
  have h1e : covRegs cfg₀ ⊆ covRegs stD.cfg := (adInv_cov_facts hinvD).1
  have h1a : (i + 1) * f ≤ (covRegs stD.cfg).card := by
    have hadd := Finset.card_sdiff_add_card_eq_card h1e
    have hcovIge : f ≤ (covRegs stD.cfg \ covRegs cfg₀).card := le_trans h1d (card_img_le A.δ _)
    have hprev := hS.h1a; nlinarith
  let tr₁ := tr₀ ++ stD.ext
  have hvalid1 : ValidRun A tr₁ stD.cfg := validRun_append hS.hvalid hinvD.hexec
  have hothAll := adExec_preserves_other_clients hbase (adInv_init hbase) hexFull
  obtain ⟨midW, hshapeW, hnoHLW⟩ := hsw.hshape
  have hlogR := extractHLLogAux_singleWrite A cfg₀ stR.cfg (extractHLLog A tr₀) ci v midW
    (by rw [← hshapeW]; exact hinvR.hexec) hnoHLW hS.hcomp (by rw [hS.hreads]; simp)
  obtain ⟨⟨wNew, _, hwNewVal, hwNewStart, hwNewEnd, hRW⟩, hRR, hRS, hRM⟩ := hlogR
  have hdrainExec : execTrace A stR.cfg drainActs = some stD.cfg := by
    have h := hinvD.hexec; rw [hextD, execTrace_append, hinvR.hexec] at h; exact h
  have hactR : activeCount (extractHLLogAux A cfg₀ (extractHLLog A tr₀) stR.ext) ≤
      (extractHLLogAux A cfg₀ (extractHLLog A tr₀) stR.ext).maxContention := by
    have h0 : activeCount (extractHLLogAux A cfg₀ (extractHLLog A tr₀) stR.ext) = 0 := by
      rw [hshapeW]; unfold activeCount; rw [hRW, hRR, hS.hreads]
      simp only [List.filter_append, List.length_append, List.filter_nil, List.length_nil]
      have hw0 : ((extractHLLog A tr₀).writes.filter (fun w => w.iv.endCfg.isNone)).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro w hw; obtain ⟨e, he, _⟩ := hS.hcomp w hw; simp [he]
      simp [hw0, hwNewEnd]
    omega
  obtain ⟨hDW, hDR, hDM⟩ := extractHLLogAux_unchanged_of_noHL A stR.cfg stD.cfg
    (extractHLLogAux A cfg₀ (extractHLLog A tr₀) stR.ext) drainActs hdrainExec hnoHLD hactR
  have htr1Log : extractHLLog A tr₁ =
      extractHLLogAux A stR.cfg (extractHLLogAux A cfg₀ (extractHLLog A tr₀) stR.ext) drainActs := by
    unfold extractHLLog
    rw [show tr₁ = (tr₀ ++ stR.ext) ++ drainActs by simp [tr₁, hextD, List.append_assoc],
      extractHLLogAux_append A (initCfg A) stR.cfg _ (tr₀ ++ stR.ext) drainActs
        (validRun_append hS.hvalid hinvR.hexec),
      extractHLLogAux_append A (initCfg A) cfg₀ _ tr₀ stR.ext hS.hvalid]
  have htr1W : (extractHLLog A tr₁).writes = (extractHLLog A tr₀).writes ++ [wNew] := by
    rw [htr1Log, hDW, hshapeW, hRW]
  have htr1R : (extractHLLog A tr₁).reads = [] := by
    rw [htr1Log, hDR, hshapeW, hRR, hS.hreads]
  have htr1Step : (extractHLLog A tr₀).stepIdx + 1 + midW.length + 1 ≤
      (extractHLLog A tr₁).stepIdx := by
    rw [htr1Log, extractHLLogAux_stepIdx A stR.cfg stD.cfg _ drainActs hdrainExec, hshapeW, hRS]
    omega
  have htr1Cont : pointContention A tr₁ = 1 := by
    unfold pointContention; rw [htr1Log, hDM, hshapeW, hRM]
    have hc0 := hS.hcont; unfold pointContention at hc0; rw [hc0]; split_ifs <;> omega
  refine ⟨tr₁, stD.cfg, stD.tr, {
    hvalid := hvalid1, hnoServerCrash := hinvD.hnoServerCrash
    hnoClientCrash := hinvD.hnoClientCrash, hunlin := hinvD.hunlin
    hallIdle := fun c => by
      by_cases hci : c = .writer ci
      · subst hci; rw [haoD]; exact hsw.hdone
      · rw [(hothAll.1 c hci).2.1]; exact hS.hallIdle c
    huntouched := fun c hc => by
      have hneCi : c ≠ .writer ci := fun heq =>
        hc (heq ▸ mem_firstWriters_iff.2 ⟨ci, by dsimp only [ci]; omega, rfl⟩)
      have hnotOld : c ∉ firstWriters k i := fun hm => by
        obtain ⟨j, hj, rfl⟩ := mem_firstWriters_iff.1 hm
        exact hc (mem_firstWriters_iff.2 ⟨j, by omega, rfl⟩)
      have h0 := hS.huntouched c hnotOld
      exact ⟨(hothAll.1 c hneCi).1.trans h0.1, (hothAll.1 c hneCi).2.2.trans h0.2.1,
        fun p hp heq => h0.2.2 p (hothAll.2 p hp (heq.symm ▸ hneCi)) heq⟩
    hws := by
      rw [htr1W]; intro a b hab hb; rw [List.length_append, List.length_singleton] at hb
      by_cases hblt : b < (extractHLLog A tr₀).writes.length
      · simp only [List.getElem_append_left (Nat.lt_trans hab hblt), List.getElem_append_left hblt]
        exact hS.hws a b hab hblt
      · have hbeq : b = (extractHLLog A tr₀).writes.length := by omega
        have halt : a < (extractHLLog A tr₀).writes.length := by omega
        simp only [List.getElem_append_left halt]
        have hgetR : ((extractHLLog A tr₀).writes ++ [wNew])[b]'
            (by rw [List.length_append, List.length_singleton]; omega) = wNew := by simp [hbeq]
        rw [hgetR]; obtain ⟨e, he, hle⟩ := hS.hcomp _ (List.getElem_mem halt)
        exact ⟨e, he, by rw [hwNewStart]; omega⟩
    hreads := htr1R
    hwLen := by rw [htr1W, List.length_append, List.length_singleton, hS.hwLen]
    hcomp := fun w hw => by
      rw [htr1W, List.mem_append, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · obtain ⟨e, he, hle⟩ := hS.hcomp w hw; exact ⟨e, he, by omega⟩
      · exact ⟨_, hwNewEnd, htr1Step⟩
    hlastVal := fun _ => Or.inr ⟨by rw [htr1W]; simp, by
      simp only [htr1W]
      have hgetLast : ((extractHLLog A tr₀).writes ++ [wNew])[((extractHLLog A tr₀).writes ++
          [wNew]).length - 1]'(by simp) = wNew := by simp [List.getElem_append_right]
      rw [hgetLast, hwNewVal]⟩
    hcont := by simp [htr1Cont]
    h1a := h1a, h1b := hdisjD
  }, h1c, h1d, h1e⟩

/-- **Extended `Lemma 1` (Section 3.2 & Appendix C, with `[ChocklerS17-E1]` and `[ChocklerS17-E8]`):**
For every `k ≥ 1, f ≥ 1`, `f`-tolerant obstruction-free `WS-Safe` `k`-register emulation `A` with
initially idle clients, distinct value sequence `vals : Fin (k + 1) → Val` (`vals 0 = A.initVal`,
`|Vals| ≥ k + 1`), and server subset `F ⊆ S` with `|F| = f + 1`, there exists a chain of `k + 1`
failure-free sequential write-only runs `r_0, ..., r_k` satisfying all five clauses `(a)–(e)` of
Extended `Lemma 1` and `pointContention r_i = 1` for `i ≥ 1`. -/
theorem lemma1_extended {k : ℕ} {S B Val RegVal LState : Type}
    [DecidableEq S] [DecidableEq B] {A : FaultProneAlg k S B Val RegVal LState}
    {F : Finset S} {f : ℕ} (hf : 1 ≤ f) (hFcard : F.card = f + 1)
    (hSafe : IsFTolerantWSSafeOF A f)
    (hinitIdle : ∀ c, A.nextAction c (A.initState c) = .idle)
    (vals : Fin (k + 1) → Val) (hval0 : vals 0 = A.initVal) (hvalInj : Function.Injective vals) :
    ∀ i, i ≤ k →
      ∃ (tr : List (StepAct k S Val)) (cfg : Cfg A),
        Lemma1Stage A F f vals i tr cfg ∧
        (∀ j : ℕ, j < i →
          ∃ (trPrev trCur : List (StepAct k S Val)) (cfgPrev cfgCur : Cfg A)
            (trSet : Finset B),
            Lemma1Stage A F f vals j trPrev cfgPrev ∧
            Lemma1Stage A F f vals (j + 1) trCur cfgCur ∧
            2 * f < (img A.δ (trSet \ covRegs cfgPrev)).card ∧
            f ≤ (img A.δ (covRegs cfgCur \ covRegs cfgPrev)).card ∧
            covRegs cfgPrev ⊆ covRegs cfgCur) := by
  intro i hi
  induction i with
  | zero =>
    refine ⟨[], initCfg A, {
      hvalid := rfl, hnoServerCrash := rfl, hnoClientCrash := rfl
      hunlin := (initCfg_pendingWellFormed A).2, hallIdle := fun _ => rfl
      huntouched := fun _ _ => ⟨rfl, rfl, fun _ hp => by cases hp⟩
      hws := fun _ _ _ hj => by simp [extractHLLog, extractHLLogAux, emptyHLLog] at hj
      hreads := rfl, hwLen := rfl
      hcomp := fun _ hw => by simp [extractHLLog, extractHLLogAux, emptyHLLog] at hw
      hlastVal := fun _ => Or.inl ⟨rfl, hval0⟩, hcont := rfl
      h1a := by simp, h1b := by simp [covRegs, initCfg]
    }, fun j hj => by omega⟩
  | succ i ih =>
    obtain ⟨tr₀, cfg₀, hS₀, hchain₀⟩ := ih (Nat.le_of_lt hi)
    obtain ⟨tr₁, cfg₁, trSet, hS₁, h1c, h1d, h1e⟩ :=
      lemma1_stage_step hf hFcard hSafe hinitIdle vals hvalInj i hi tr₀ cfg₀ hS₀
    refine ⟨tr₁, cfg₁, hS₁, fun j hj => ?_⟩
    by_cases hji : j < i
    · exact hchain₀ j hji
    · have hjeq : j = i := by omega
      subst hjeq
      exact ⟨tr₀, tr₁, cfg₀, cfg₁, trSet, hS₀, hS₁, h1c, h1d, h1e⟩

/-- Exact chain-of-runs form of Extended `Lemma 1` (needed directly by `Theorem 6`): produces a
single coherent function `stages : (i : Fin (k + 1)) → ...` where each `covRegs (stages (i+1))`
is a superset of `covRegs (stages i)` with `≥ f` newly covered servers outside `F`. -/
theorem lemma1_coherent_chain {k : ℕ} {S B Val RegVal LState : Type}
    [DecidableEq S] [DecidableEq B] {A : FaultProneAlg k S B Val RegVal LState}
    {F : Finset S} {f : ℕ} (hf : 1 ≤ f) (hFcard : F.card = f + 1)
    (hSafe : IsFTolerantWSSafeOF A f)
    (hinitIdle : ∀ c, A.nextAction c (A.initState c) = .idle)
    (vals : Fin (k + 1) → Val) (hval0 : vals 0 = A.initVal) (hvalInj : Function.Injective vals) :
    ∀ m, m ≤ k →
      ∃ (covs : Fin (m + 1) → Finset B) (trK : List (StepAct k S Val)) (cfgK : Cfg A),
        Lemma1Stage A F f vals m trK cfgK ∧
        covs ⟨m, Nat.lt_succ_self m⟩ = covRegs cfgK ∧
        (∀ i : Fin (m + 1), Disjoint (img A.δ (covs i)) F) ∧
        (∀ i : Fin m,
          covs ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⊆ covs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ∧
          f ≤ (img A.δ (covs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ \
            covs ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).card) := by
  intro m hm
  induction m with
  | zero =>
    refine ⟨fun _ => ∅, [], initCfg A, {
      hvalid := rfl, hnoServerCrash := rfl, hnoClientCrash := rfl
      hunlin := (initCfg_pendingWellFormed A).2, hallIdle := fun _ => rfl
      huntouched := fun _ _ => ⟨rfl, rfl, fun _ hp => by cases hp⟩
      hws := fun _ _ _ hj => by simp [extractHLLog, extractHLLogAux, emptyHLLog] at hj
      hreads := rfl, hwLen := rfl
      hcomp := fun _ hw => by simp [extractHLLog, extractHLLogAux, emptyHLLog] at hw
      hlastVal := fun _ => Or.inl ⟨rfl, hval0⟩, hcont := rfl
      h1a := by simp, h1b := by simp [covRegs, initCfg]
    }, by simp [covRegs, initCfg], fun _ => by simp, fun i => by exact Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨covs0, tr0, cfg0, hS0, hcovEnd0, hdisj0, hstep0⟩ := ih (Nat.le_of_lt hm)
    obtain ⟨tr1, cfg1, _, hS1, _, h1d, h1e⟩ :=
      lemma1_stage_step hf hFcard hSafe hinitIdle vals hvalInj m hm tr0 cfg0 hS0
    let covs1 : Fin (m + 2) → Finset B := fun idx =>
      if h : idx.val ≤ m then covs0 ⟨idx.val, Nat.lt_succ_of_le h⟩ else covRegs cfg1
    refine ⟨covs1, tr1, cfg1, hS1, by simp [covs1], ?_, ?_⟩
    · intro idx
      dsimp only [covs1]
      split_ifs with h
      · exact hdisj0 ⟨idx.val, Nat.lt_succ_of_le h⟩
      · exact hS1.h1b
    · intro idx
      by_cases hlt : idx.val < m
      · have h1 : covs1 ⟨idx.val, Nat.lt_succ_of_lt idx.isLt⟩ =
            covs0 ⟨idx.val, Nat.lt_succ_of_lt hlt⟩ := by
          simp [covs1, Nat.le_of_lt hlt]
        have h2 : covs1 ⟨idx.val + 1, Nat.succ_lt_succ idx.isLt⟩ =
            covs0 ⟨idx.val + 1, Nat.succ_lt_succ hlt⟩ := by
          simp [covs1, hlt]
        rw [h1, h2]
        exact hstep0 ⟨idx.val, hlt⟩
      · have heq : idx.val = m := by omega
        have h1 : covs1 ⟨idx.val, Nat.lt_succ_of_lt idx.isLt⟩ = covRegs cfg0 := by
          simp [covs1, heq, ← hcovEnd0]
        have h2 : covs1 ⟨idx.val + 1, Nat.succ_lt_succ idx.isLt⟩ = covRegs cfg1 := by
          simp [covs1, heq]
        rw [h1, h2]
        exact ⟨h1e, h1d⟩

/-! ## Section 4: Repaired `Theorem 1` (`[ChocklerS17-E5]`) & Negative Controls -/

/-- **Theorem 1 (Section 3.2, with `[ChocklerS17-E5]` `F' ⊆ G` subset guard and `[ChocklerS17-E8]`
`|Vals| ≥ k + 1`):** For all `k ≥ 1, f ≥ 1`, any `f`-tolerant obstruction-free `WS-Safe`
`k`-register emulation `A` over `|S| ≥ 2f + 1` servers uses at least
`k * f + ⌈k * f / (|S| - (f + 1))⌉ * (f + 1)` distinct base registers (`(usedRegs A).card` and
hence `Fintype.card B`). -/
theorem theorem1_rw_space_lower_bound {k : ℕ} {S B Val RegVal LState : Type}
    [Fintype S] [Fintype B] [DecidableEq S] [DecidableEq B]
    {A : FaultProneAlg k S B Val RegVal LState} {f : ℕ}
    (_hk : 1 ≤ k) (hf : 1 ≤ f) (hS : 2 * f + 1 ≤ Fintype.card S)
    (hSafe : IsFTolerantWSSafeOF A f)
    (hinitIdle : ∀ c, A.nextAction c (A.initState c) = .idle)
    (vals : Fin (k + 1) → Val) (hval0 : vals 0 = A.initVal) (hvalInj : Function.Injective vals) :
    rwLowerBound k f (Fintype.card S) ≤ (usedRegs A).card ∧
    rwLowerBound k f (Fintype.card S) ≤ Fintype.card B := by
  let U := usedRegs A
  let q := ceilDiv (k * f) (Fintype.card S - (f + 1))
  let G : Finset S := Finset.univ.filter (fun s => q ≤ (U ∩ preimgSingleton A.δ s).card)
  -- Step 1: Prove `|G| ≥ f + 1` by contradiction via `Lemma 1` + pigeonhole.
  have hGcard : f + 1 ≤ G.card := by
    by_contra hlt
    have hGle : G.card ≤ f + 1 := by omega
    obtain ⟨F, hGsubF, hFcard⟩ := exists_superset_card_eq_of_le G hGle (by omega)
    obtain ⟨tr, cfg, hStage, _⟩ :=
      lemma1_extended hf hFcard hSafe hinitIdle vals hval0 hvalInj k (le_refl k)
    have hcovSubU : covRegs cfg ⊆ U := covRegs_subset_usedRegs hStage.hvalid
    have hcovSubPre : covRegs cfg ⊆ preimg A.δ (Finset.univ \ F) :=
      subset_preimg_sdiff_of_disjoint_img hStage.h1b
    have hcovSubInter : covRegs cfg ⊆ U ∩ preimg A.δ (Finset.univ \ F) :=
      Finset.subset_inter hcovSubU hcovSubPre
    have hcompCard : (Finset.univ \ F).card = Fintype.card S - (f + 1) := by
      rw [card_univ_sdiff, hFcard]
    have hcompPos : 1 ≤ (Finset.univ \ F).card := by omega
    have hkfLe : k * f ≤ (U ∩ preimg A.δ (Finset.univ \ F)).card :=
      le_trans hStage.h1a (Finset.card_le_card hcovSubInter)
    obtain ⟨s, hsComp, hsq⟩ :=
      exists_server_ge_ceilDiv A.δ U (Finset.univ \ F) (k * f) hcompPos hkfLe
    rw [hcompCard] at hsq
    have hsG : s ∈ G := Finset.mem_filter.2 ⟨Finset.mem_univ s, hsq⟩
    exact (Finset.mem_sdiff.1 hsComp).2 (hGsubF hsG)
  -- Step 2 (`[ChocklerS17-E5]` repair): Pick any subset `F' ⊆ G` of EXACT cardinality `f + 1`!
  obtain ⟨F', hF'subG, hF'card⟩ := Finset.exists_subset_card_eq hGcard
  have hF'pre : (f + 1) * q ≤ (U ∩ preimg A.δ F').card := by
    have hmul := mul_le_card_inter_preimg A.δ U F' q (fun s hs =>
      (Finset.mem_filter.1 (hF'subG hs)).2)
    rwa [hF'card] at hmul
  -- Step 3: Apply `Lemma 1` to `F'` to force `|U ∩ δ⁻¹(S \ F')| ≥ k * f`.
  obtain ⟨tr', cfg', hStage', _⟩ :=
    lemma1_extended hf hF'card hSafe hinitIdle vals hval0 hvalInj k (le_refl k)
  have hcov'Sub : covRegs cfg' ⊆ U ∩ preimg A.δ (Finset.univ \ F') :=
    Finset.subset_inter (covRegs_subset_usedRegs hStage'.hvalid)
      (subset_preimg_sdiff_of_disjoint_img hStage'.h1b)
  have hCompPre : k * f ≤ (U ∩ preimg A.δ (Finset.univ \ F')).card :=
    le_trans hStage'.h1a (Finset.card_le_card hcov'Sub)
  have hdisj : Disjoint (U ∩ preimg A.δ F') (U ∩ preimg A.δ (Finset.univ \ F')) := by
    rw [Finset.disjoint_left]
    intro b hb1 hb2
    exact Finset.disjoint_left.1 (disjoint_preimg_of_disjoint A.δ Finset.disjoint_sdiff)
      (Finset.mem_inter.1 hb1).2 (Finset.mem_inter.1 hb2).2
  have hunionSub : (U ∩ preimg A.δ F') ∪ (U ∩ preimg A.δ (Finset.univ \ F')) ⊆ U :=
    Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
  have hUge : rwLowerBound k f (Fintype.card S) ≤ U.card := by
    have htot := Finset.card_le_card hunionSub
    rw [Finset.card_union_of_disjoint hdisj] at htot
    unfold rwLowerBound
    change k * f + q * (f + 1) ≤ U.card
    have : q * (f + 1) = (f + 1) * q := Nat.mul_comm q (f + 1)
    omega
  exact ⟨hUge, le_trans hUge (card_usedRegs_le_fintype_card A)⟩

/-- **Negative Control (`[ChocklerS17-E5]`):** In `Theorem 1`, the set `G` of servers holding
`≥ ⌈k*f / (n - (f + 1))⌉` registers can strictly exceed `f + 1` (e.g., on `n = 2f + 1` servers
each hosting `k` registers, `|G| = 2f + 1 > f + 1`), so `Lemma 1` cannot be invoked directly on
`G` without first extracting a subset `F' ⊆ G` of exact size `f + 1`. -/
theorem chocklerS17_E5_G_gt_f_plus_one_witness (f k : ℕ) (hf : 1 ≤ f) (_hk : 1 ≤ k) :
    let n := 2 * f + 1
    let q := ceilDiv (k * f) (n - (f + 1))
    let G : Finset (Fin n) := Finset.univ.filter (fun _ => q ≤ k)
    f + 1 < G.card := by
  intro n q G
  have hsub : n - (f + 1) = f := by omega
  have hq : q = k := by
    dsimp only [q]
    rw [hsub]
    unfold ceilDiv
    have h1 : k * f + f - 1 = f * k + (f - 1) := by
      rw [Nat.mul_comm k f]; omega
    rw [h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]
    omega
  have hG : G = Finset.univ := by
    ext s; simp [G, hq]
  rw [hG, Finset.card_univ, Fintype.card_fin]
  omega

/-- **Negative Control (`[ChocklerS17-E8]`):** When the value domain is a singleton (`Val = Unit`,
`|Vals| = 1 < 2`), a trivial `0`-register emulation (`B = Empty`) satisfies wait-free
`f`-tolerant `WS-Regular` (and `WS-Safe`) register semantics for every `k`, `f`, and `S`,
proving that a non-trivial value domain (`|Vals| ≥ 2` for `Lemma 4`/`Theorem 1`, `|Vals| ≥ k + 1`
for `Lemma 1`'s distinct-write chain) is strictly necessary. -/
def singletonZeroRegAlg (k : ℕ) (S : Type) :
    FaultProneAlg k S Empty Unit Unit (Option Bool) where
  δ := Empty.elim
  initVal := ()
  initReg := Empty.elim
  initState := fun _ => none
  onInvokeWrite := fun _ _ _ => some true
  onInvokeRead := fun _ _ => some false
  onRespond := fun _ st _ _ => st
  nextAction := fun _ st =>
    match st with
    | none => .idle
    | some true => .returnWrite none
    | some false => .returnRead () none

/-- The singleton-domain `0`-register algorithm `singletonZeroRegAlg` is `f`-tolerant wait-free
`WS-Regular` (hence `WS-Safe`) using `0` base registers. -/
theorem chocklerS17_E8_singleton_val_zero_reg_emulation (k f : ℕ) (S : Type) [DecidableEq S] :
    IsFTolerantWSRegWF (singletonZeroRegAlg k S) f ∧
    Fintype.card Empty = 0 := by
  refine ⟨⟨?_, ?_⟩, Fintype.card_empty⟩
  · intro tr cfg _ _ hws log rd _ v e _ _
    classical
    let S_prec := Finset.univ.filter (fun idx : Fin log.writes.length =>
      (log.writes[idx]).iv.precedes rd.iv)
    have hdown : ∀ idx₁ idx₂ : Fin log.writes.length,
        idx₁.val < idx₂.val → idx₂ ∈ S_prec → idx₁ ∈ S_prec := by
      intro idx₁ idx₂ hlt h2
      rw [Finset.mem_filter] at h2 ⊢
      exact ⟨Finset.mem_univ _, ExecInterval.precedes_trans
        (hws idx₁.val idx₂.val hlt idx₂.isLt) h2.2⟩
    have hlt_of_mem : ∀ idx ∈ S_prec, idx.val < S_prec.card := by
      intro idx hidx
      have hsub : Finset.univ.filter (fun j : Fin log.writes.length => j.val ≤ idx.val) ⊆ S_prec := by
        intro j hj
        have hle := (Finset.mem_filter.1 hj).2
        rcases Nat.lt_or_eq_of_le hle with hlt | heq
        · exact hdown j idx hlt hidx
        · have : j = idx := Fin.ext heq; rwa [this]
      have hcard : (Finset.univ.filter (fun j : Fin log.writes.length => j.val ≤ idx.val)).card =
          idx.val + 1 := by
        let emb : Fin (idx.val + 1) → Fin log.writes.length := fun t => ⟨t.val, by omega⟩
        have hembInj : Function.Injective emb :=
          fun a b h => Fin.ext (by simpa [emb] using congrArg Fin.val h)
        have hinj : Finset.image emb Finset.univ =
            Finset.univ.filter (fun j : Fin log.writes.length => j.val ≤ idx.val) := by
          ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
          constructor
          · rintro ⟨t, rfl⟩; have := t.isLt; simp only [emb]; omega
          · intro hle; exact ⟨⟨j.val, by omega⟩, Fin.ext rfl⟩
        rw [← hinj, Finset.card_image_of_injective Finset.univ hembInj,
          Finset.card_univ, Fintype.card_fin]
      have hle := Finset.card_le_card hsub
      omega
    have hge_of_not_mem : ∀ idx : Fin log.writes.length, idx ∉ S_prec → S_prec.card ≤ idx.val := by
      intro idx hnot
      have hsub : S_prec ⊆ Finset.univ.filter (fun j : Fin log.writes.length => j.val < idx.val) := by
        intro j hj
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hge
        rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hgt
        · have : idx = j := Fin.ext heq; exact hnot (this ▸ hj)
        · exact hnot (hdown idx j hgt hj)
      have hcard : (Finset.univ.filter (fun j : Fin log.writes.length => j.val < idx.val)).card =
          idx.val := by
        let emb : Fin idx.val → Fin log.writes.length := fun t => ⟨t.val, by omega⟩
        have hembInj : Function.Injective emb :=
          fun a b h => Fin.ext (by simpa [emb] using congrArg Fin.val h)
        have hinj : Finset.image emb Finset.univ =
            Finset.univ.filter (fun j : Fin log.writes.length => j.val < idx.val) := by
          ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
          constructor
          · rintro ⟨t, rfl⟩; exact t.isLt
          · intro hlt; exact ⟨⟨j.val, hlt⟩, Fin.ext rfl⟩
        rw [← hinj, Finset.card_image_of_injective Finset.univ hembInj,
          Finset.card_univ, Fintype.card_fin]
      exact le_trans (Finset.card_le_card hsub) (le_of_eq hcard)
    refine ⟨fun _ => true, fun idx => (2 * idx.val + 2, 0), (2 * S_prec.card + 1, 0),
      fun _ _ => rfl, ?_, ?_, ?_⟩
    · intro idx₁ idx₂ _ _ hprec
      have hlt : idx₁.val < idx₂.val := by
        by_contra hge
        rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hgt
        · have : idx₁ = idx₂ := Fin.ext heq.symm
          subst this; exact ExecInterval.not_precedes_self _ hprec
        · have hrev := hws idx₂.val idx₁.val hgt idx₁.isLt
          exact ExecInterval.not_precedes_self _ (ExecInterval.precedes_trans hprec hrev)
      simp only [LinPt.lt]; left; omega
    · intro idx _
      refine ⟨fun hprec => ?_, fun hprec => ?_⟩
      · have hm : idx ∈ S_prec := Finset.mem_filter.2 ⟨Finset.mem_univ _, hprec⟩
        have := hlt_of_mem idx hm
        simp only [LinPt.lt]; left; omega
      · have hnot : idx ∉ S_prec := by
          intro hm
          exact ExecInterval.not_precedes_self _
            (ExecInterval.precedes_trans (Finset.mem_filter.1 hm).2 hprec)
        have := hge_of_not_mem idx hnot
        simp only [LinPt.lt]; left; omega
    · by_cases h0 : S_prec.card = 0
      · left
        refine ⟨by cases v; rfl, fun idx _ => by simp only [LinPt.lt]; left; omega⟩
      · right
        have hpos : 0 < S_prec.card := Nat.pos_of_ne_zero h0
        have hltLen : S_prec.card - 1 < log.writes.length := by
          have hle : S_prec.card ≤ Fintype.card (Fin log.writes.length) := Finset.card_le_univ _
          rw [Fintype.card_fin] at hle; omega
        refine ⟨⟨S_prec.card - 1, hltLen⟩, rfl, by cases v; rfl,
          by simp only [LinPt.lt]; left; omega, ?_⟩
        intro idx' _ hlt
        simp only [LinPt.lt] at hlt
        have hvalLt : idx'.val ≤ S_prec.card - 1 := by
          rcases hlt with h1 | ⟨h1, h2⟩ <;> omega
        rcases Nat.lt_or_eq_of_le hvalLt with hlt' | heq'
        · right; simp only [LinPt.lt]; left; omega
        · left; exact Fin.ext heq'
  · intro tr cfg c hrun _ _ hnc hact
    -- Prove by induction on `tr` that active writes/reads match `clientState` and readers never write.
    have hinv : ∀ (t : List (StepAct k S Unit)) (c0 : Cfg (singletonZeroRegAlg k S)),
        execTrace (singletonZeroRegAlg k S) (initCfg (singletonZeroRegAlg k S)) t = some c0 →
        ∀ cl, (c0.activeOp cl = some (.write ()) → c0.clientState cl = some true) ∧
              (c0.activeOp cl = some .read → c0.clientState cl = some false) ∧
              (∀ r, cl = .reader r → c0.activeOp cl ≠ some (.write ())) := by
      intro t
      induction t using List.reverseRecOn with
      | nil =>
        intro c0 hx cl
        simp only [execTrace, Option.some.injEq] at hx; subst hx
        simp [initCfg]
      | append_singleton t a ih =>
        intro c0 hx cl
        rw [execTrace_append] at hx
        cases h1 : execTrace (singletonZeroRegAlg k S) (initCfg (singletonZeroRegAlg k S)) t with
        | none => simp [h1] at hx
        | some cm =>
          simp only [h1, execTrace] at hx
          cases h2 : stepCfg (singletonZeroRegAlg k S) cm a with
          | none => simp [h2] at hx
          | some c1 =>
            simp only [h2, Option.some.injEq] at hx; subst hx
            have ihm := ih cm h1
            cases a with
            | invokeWrite i w =>
              simp only [stepCfg] at h2; split_ifs at h2
              cases hna : (singletonZeroRegAlg k S).nextAction (.writer i) (cm.clientState (.writer i)) <;>
                simp [hna] at h2
              cases h2
              by_cases hcl : cl = .writer i
              · subst hcl
                refine ⟨fun _ => by simp [singletonZeroRegAlg, Function.update_self],
                  fun h => by simp [Function.update_self] at h, fun r h => by cases h⟩
              · simpa [Function.update_of_ne hcl] using ihm cl
            | invokeRead cr =>
              simp only [stepCfg] at h2; split_ifs at h2
              cases hna : (singletonZeroRegAlg k S).nextAction cr (cm.clientState cr) <;>
                simp [hna] at h2
              cases h2
              by_cases hcl : cl = cr
              · subst hcl; simp [singletonZeroRegAlg, Function.update_self]
              · simpa [Function.update_of_ne hcl] using ihm cl
            | trigger cr =>
              simp only [stepCfg] at h2; split_ifs at h2
              cases hst : cm.clientState cr with
              | none => simp [singletonZeroRegAlg, hst] at h2
              | some b => cases b <;> simp [singletonZeroRegAlg, hst] at h2
            | linOp opId =>
              simp only [stepCfg] at h2
              cases hf : cm.pending.find? (fun p => decide (p.id = opId)) with
              | none => simp [hf] at h2
              | some p => exact Empty.elim p.reg
            | respond opId =>
              simp only [stepCfg] at h2
              cases hf : cm.pending.find? (fun p => decide (p.id = opId)) with
              | none => simp [hf] at h2
              | some p => exact Empty.elim p.reg
            | returnWrite i =>
              simp only [stepCfg] at h2; split_ifs at h2
              cases hop : cm.activeOp (.writer i) with
              | none => simp [hop] at h2
              | some ao =>
                cases ao with
                | read => simp [hop] at h2
                | write _ =>
                  cases hna : (singletonZeroRegAlg k S).nextAction (.writer i) (cm.clientState (.writer i)) <;>
                    simp [hop, hna] at h2
                  cases h2
                  by_cases hcl : cl = .writer i
                  · subst hcl; simp [Function.update_self]
                  · simpa [Function.update_of_ne hcl] using ihm cl
            | returnRead cr =>
              simp only [stepCfg] at h2; split_ifs at h2
              cases hop : cm.activeOp cr with
              | none => simp [hop] at h2
              | some ao =>
                cases ao with
                | write _ => simp [hop] at h2
                | read =>
                  cases hna : (singletonZeroRegAlg k S).nextAction cr (cm.clientState cr) <;>
                    simp [hop, hna] at h2
                  cases h2
                  by_cases hcl : cl = cr
                  · subst hcl; simp [Function.update_self]
                  · simpa [Function.update_of_ne hcl] using ihm cl
            | crashServer s =>
              simp only [stepCfg, Option.some.injEq] at h2; cases h2; exact ihm cl
            | crashClient cr =>
              simp only [stepCfg, Option.some.injEq] at h2; cases h2; exact ihm cl
    have hcInv := hinv tr cfg hrun c
    cases hop : cfg.activeOp c with
    | none => exact False.elim (hact hop)
    | some ao =>
      cases ao with
      | write u =>
        cases u
        have hst := hcInv.1 hop
        cases c with
        | writer i =>
          refine ⟨[.returnWrite i rfl],
            { cfg with
              clientState := Function.update cfg.clientState (.writer i) none
              activeOp := Function.update cfg.activeOp (.writer i) none }, ?_, ?_⟩
          · simp [soloBlocksToTrace, SoloBlock.toActs, execTrace, stepCfg, hnc, hop, hst,
              singletonZeroRegAlg]
          · simp
        | reader r =>
          exact False.elim (hcInv.2.2 r rfl hop)
      | read =>
        have hst := hcInv.2.1 hop
        refine ⟨[.returnRead],
          { cfg with
            clientState := Function.update cfg.clientState c none
            activeOp := Function.update cfg.activeOp c none }, ?_, ?_⟩
        · simp [soloBlocksToTrace, SoloBlock.toActs, execTrace, stepCfg, hnc, hop, hst,
            singletonZeroRegAlg]
        · simp

/-! ## Section 5: Appendix C `Theorems 5, 6, 7, and 8` -/

/-- **Theorem 5 (Appendix C, unconditional for all `|S|`):** Every `f`-tolerant obstruction-free
`WS-Safe` `k`-register emulation (`k ≥ 1, f ≥ 1`, non-trivial value domain `v₁ ≠ initVal`)
requires at least `2f + 1` servers (`2 * f + 1 ≤ Fintype.card S`). -/
theorem theorem5_servers_ge_2f_plus_one {k : ℕ} {S B Val RegVal LState : Type}
    [Fintype S] [DecidableEq S] [DecidableEq B]
    {A : FaultProneAlg k S B Val RegVal LState} {f : ℕ}
    (hk : 1 ≤ k) (_hf : 1 ≤ f)
    (hSafe : IsFTolerantWSSafeOF A f)
    (hinitIdle : ∀ c, A.nextAction c (A.initState c) = .idle)
    (v₁ : Val) (hv₁ : v₁ ≠ A.initVal) :
    2 * f + 1 ≤ Fintype.card S := by
  -- Direct 2-partitioning proof working for ALL `|S| ≤ 2f` (including `|S| ≤ f`!).
  by_contra hlt
  have hSle : Fintype.card S ≤ 2 * f := by omega
  -- Partition `S = Sa ∪ Sb` with `|Sa| ≤ f` and `|Sb| ≤ f`.
  have hpart : ∃ Sa Sb : Finset S, Sa ∪ Sb = Finset.univ ∧ Disjoint Sa Sb ∧
      Sa.card ≤ f ∧ Sb.card ≤ f := by
    by_cases hle : Fintype.card S ≤ f
    · exact ⟨Finset.univ, ∅, by simp, Finset.disjoint_empty_right _,
        by rwa [Finset.card_univ], by simp⟩
    · have hfLe : f ≤ (Finset.univ : Finset S).card := by rw [Finset.card_univ]; omega
      obtain ⟨Sa, _, hSacard⟩ := Finset.exists_subset_card_eq hfLe
      refine ⟨Sa, Finset.univ \ Sa, ?_, Finset.disjoint_sdiff, le_of_eq hSacard, ?_⟩
      · ext s; by_cases hs : s ∈ Sa <;> simp [hs]
      · rw [card_univ_sdiff, hSacard]; omega
  obtain ⟨Sa, Sb, hunion, hdisj, hSaLe, hSbLe⟩ := hpart
  let c0 : Fin k := ⟨0, hk⟩
  -- Run 1: crash `Sb` (`|Sb| ≤ f`), invoke `write(v₁)` by `c0`, terminate via `ObstructionFree`.
  let cfgSb : Cfg A := { initCfg A with crashedServers := Sb }
  have hexSb : execTrace A (initCfg A) (crashServersActs Sb.toList) = some cfgSb := by
    rw [execTrace_crashServersActs]; congr 1; simp [cfgSb, initCfg]
  have hinvW : stepCfg A cfgSb (.invokeWrite c0 v₁) =
      some { cfgSb with
        clientState := Function.update cfgSb.clientState (.writer c0)
          (A.onInvokeWrite c0 (A.initState (.writer c0)) v₁)
        activeOp := Function.update cfgSb.activeOp (.writer c0) (some (.write v₁)) } := by
    simp [stepCfg, cfgSb, initCfg, hinitIdle]
  let cfgW0 : Cfg A :=
    { cfgSb with
      clientState := Function.update cfgSb.clientState (.writer c0)
        (A.onInvokeWrite c0 (A.initState (.writer c0)) v₁)
      activeOp := Function.update cfgSb.activeOp (.writer c0) (some (.write v₁)) }
  have hvalW0 : ValidRun A (crashServersActs Sb.toList ++ [.invokeWrite c0 v₁]) cfgW0 := by
    unfold ValidRun; rw [execTrace_append, hexSb]; simp [execTrace, hinvW, cfgW0]
  obtain ⟨bsW, cfgW1, hbsW, hdoneW⟩ :=
    hSafe.obstructionFree _ cfgW0 (.writer c0) hvalW0 (by simp [cfgW0, cfgSb, hSbLe])
      (fun _ hp => by cases hp) (by simp [cfgW0, cfgSb, initCfg])
      (by simp [cfgW0, Function.update_self])
      (fun c' hc' _ => by
        show Function.update cfgSb.activeOp (.writer c0) (some (.write v₁)) c' = none
        rw [Function.update_of_ne hc']; rfl)
      (fun _ hp => by cases hp)
  -- Replay `bsW` WITHOUT crashing `Sb` (so registers in `Sb` stay untouched at `initReg`!),
  -- stopping at the first `returnWrite c0` so we get a clean single completed write!
  have hreplayW : ∀ (bs' : List (SoloBlock k S Val (.writer c0)))
      (cClean cCr : Cfg A),
      cCr = { cClean with crashedServers := Sb } →
      cClean.crashedServers = ∅ →
      cClean.crashedClients = ∅ →
      cClean.activeOp (.writer c0) = some (.write v₁) →
      (∀ c', c' ≠ .writer c0 → cClean.clientState c' = A.initState c' ∧
        cClean.activeOp c' = none ∧ cClean.nextSeq c' = 0) →
      (∀ p ∈ cClean.pending, p.id.1 = .writer c0) →
      (∀ b, A.δ b ∈ Sb → cClean.mem b = A.initReg b) →
      PendingWellFormed cClean →
      PendingOpsUnlin cClean →
      execTrace A cCr (soloBlocksToTrace bs') = some cfgW1 →
      ∃ (mid : List (StepAct k S Val)) (cEnd : Cfg A),
        execTrace A cClean (mid ++ [.returnWrite c0]) = some cEnd ∧
        (∀ a ∈ mid, (∀ j w, a ≠ .invokeWrite j w) ∧ (∀ j, a ≠ .returnWrite j) ∧
          (∀ c, a ≠ .invokeRead c) ∧ (∀ c, a ≠ .returnRead c)) ∧
        cEnd.crashedServers = ∅ ∧ cEnd.crashedClients = ∅ ∧
        cEnd.activeOp (.writer c0) = none ∧
        (∀ c', c' ≠ .writer c0 → cEnd.clientState c' = A.initState c' ∧
          cEnd.activeOp c' = none ∧ cEnd.nextSeq c' = 0) ∧
        (∀ p ∈ cEnd.pending, p.id.1 = .writer c0) ∧
        (∀ b, A.δ b ∈ Sb → cEnd.mem b = A.initReg b) := by
    intro bs'
    induction bs' with
    | nil =>
      intro cClean cCr hcr _ _ hact _ _ _ _ _ hx
      simp only [soloBlocksToTrace, List.map_nil, List.flatten_nil, execTrace,
        Option.some.injEq] at hx
      subst hx; rw [hcr] at hdoneW; simp [hact] at hdoneW
    | cons blk rest ih =>
      intro cClean cCr hcr hnoS hnoC hact hoth hpend hmemSb hwf hunlin hx
      have hnc : Client.writer c0 ∉ cClean.crashedClients := by rw [hnoC]; simp
      cases blk with
      | trigger =>
        simp only [soloBlocksToTrace, List.map_cons, List.flatten_cons, SoloBlock.toActs,
          List.singleton_append, execTrace] at hx
        cases hst : stepCfg A cCr (.trigger (.writer c0)) with
        | none => simp [hst] at hx
        | some cN =>
          simp only [hst] at hx; rw [hcr] at hst; simp only [stepCfg] at hst; split_ifs at hst
          cases hna : A.nextAction (.writer c0) (cClean.clientState (.writer c0)) with
          | trigger b op stL =>
            simp only [hna, Option.some.injEq] at hst
            let cClean' : Cfg A :=
              { cClean with
                clientState := Function.update cClean.clientState (.writer c0) stL
                nextSeq := Function.update cClean.nextSeq (.writer c0)
                  (cClean.nextSeq (.writer c0) + 1)
                pending := cClean.pending ++ [⟨(.writer c0, cClean.nextSeq (.writer c0)),
                  b, op, none⟩] }
            have hstClean : stepCfg A cClean (.trigger (.writer c0)) = some cClean' := by
              simp [stepCfg, hnc, hna, cClean']
            have hwf' := stepCfg_preserves_pendingWellFormed hwf hstClean
            obtain ⟨mid, cEnd, hexEnd, hnoHL, hns, hnc', ha0, ho', hp', hm'⟩ :=
              ih cClean' cN (by rw [← hst]) hnoS hnoC hact
                (fun c' hc' => ⟨by simp [cClean', Function.update_of_ne hc', (hoth c' hc').1],
                  (hoth c' hc').2.1,
                  by simp [cClean', Function.update_of_ne hc', (hoth c' hc').2.2]⟩)
                (fun p hp => by
                  rcases List.mem_append.1 hp with hp | hp
                  · exact hpend p hp
                  · simp only [List.mem_singleton] at hp; subst hp; rfl)
                hmemSb hwf'
                (fun p hp => by
                  rcases List.mem_append.1 hp with hp | hp
                  · exact hunlin p hp
                  · simp only [List.mem_singleton] at hp; subst hp; rfl) hx
            refine ⟨.trigger (.writer c0) :: mid, cEnd, ?_, ?_, hns, hnc', ha0, ho', hp', hm'⟩
            · simp only [List.cons_append, execTrace, hstClean]; exact hexEnd
            · intro a ha
              rcases List.mem_cons.1 ha with rfl | ha'
              · exact noHLAct_trigger _
              · exact hnoHL a ha'
          | _ => simp [hna] at hst
      | returnWrite j hj =>
        have hjeq : c0 = j := by cases hj; rfl
        subst hjeq
        simp only [soloBlocksToTrace, List.map_cons, List.flatten_cons, SoloBlock.toActs,
          List.singleton_append, execTrace] at hx
        cases hst : stepCfg A cCr (.returnWrite c0) with
        | none => simp [hst] at hx
        | some _ =>
          rw [hcr] at hst; simp only [stepCfg] at hst; split_ifs at hst
          cases hna : A.nextAction (.writer c0) (cClean.clientState (.writer c0)) with
          | returnWrite stL =>
            simp only [hact, hna, Option.some.injEq] at hst
            let cEnd : Cfg A :=
              { cClean with
                clientState := Function.update cClean.clientState (.writer c0) stL
                activeOp := Function.update cClean.activeOp (.writer c0) none }
            have hstEnd : stepCfg A cClean (.returnWrite c0) = some cEnd := by
              simp [stepCfg, hnc, hact, hna, cEnd]
            refine ⟨[], cEnd, by simp [execTrace, hstEnd], by simp, hnoS, hnoC,
              by simp [cEnd, Function.update_self],
              fun c' hc' => ⟨by simp [cEnd, Function.update_of_ne hc', (hoth c' hc').1],
                by simp [cEnd, Function.update_of_ne hc', (hoth c' hc').2.1],
                (hoth c' hc').2.2⟩,
              hpend, hmemSb⟩
          | _ => simp [hact, hna] at hst
      | returnRead =>
        simp only [soloBlocksToTrace, List.map_cons, List.flatten_cons, SoloBlock.toActs,
          List.singleton_append, execTrace] at hx
        cases hst : stepCfg A cCr (.returnRead (.writer c0)) with
        | none => simp [hst] at hx
        | some _ => rw [hcr] at hst; simp only [stepCfg] at hst; split_ifs at hst; simp [hact] at hst
      | completeOp seq =>
        simp only [soloBlocksToTrace, List.map_cons, List.flatten_cons, SoloBlock.toActs,
          List.cons_append, List.nil_append, execTrace] at hx
        cases hlin : stepCfg A cCr (.linOp (.writer c0, seq)) with
        | none => simp [hlin] at hx
        | some cMid =>
          simp only [hlin] at hx
          cases hres : stepCfg A cMid (.respond (.writer c0, seq)) with
          | none => simp [hres] at hx
          | some cN =>
            simp only [hres] at hx
            have hlin' := hlin; rw [hcr] at hlin'; simp only [stepCfg] at hlin'
            cases hf : cClean.pending.find? (fun p => decide (p.id = (.writer c0, seq))) with
            | none => simp [hf] at hlin'
            | some p =>
              simp only [hf] at hlin'; split_ifs at hlin' with hcond
              have hpMem := List.mem_of_find?_eq_some hf
              have hpid : p.id = (.writer c0, seq) := by have := List.find?_some hf; simpa using this
              have hpNotSb : A.δ p.reg ∉ Sb := hcond.2
              have hwfCr : PendingWellFormed cCr := by rw [hcr]; exact hwf
              have hpairCr : execTrace A cCr [.linOp p.id, .respond p.id] = some cN := by
                rw [hpid]; simp [execTrace, hlin, hres]
              have hcNEq := execTrace_pair_eq hwfCr (by rw [hcr]; exact hpMem) (hunlin p hpMem) hpairCr
              let res := baseAtomicStep (cClean.mem p.reg) p.op
              let cClean' : Cfg A :=
                { cClean with
                  mem := Function.update cClean.mem p.reg res.1
                  clientState := Function.update cClean.clientState p.id.1
                    (A.onRespond p.id.1 (cClean.clientState p.id.1) p.reg res.2)
                  pending := erasePending p.id cClean.pending }
              have hfindCl := find?_pending_eq_some_of_mem hwf.1 hpMem
              have hnodMid : ((setPendingLin p.id res.2 cClean.pending).map PendingOp.id).Nodup := by
                rw [map_id_setPendingLin]; exact hwf.1
              have hmemMid : { p with linOutcome := some res.2 } ∈
                  setPendingLin p.id res.2 cClean.pending :=
                (mem_setPendingLin_iff hwf.1 _).2 (Or.inr ⟨p, hpMem, rfl, rfl⟩)
              have hfindMid := find?_pending_eq_some_of_mem hnodMid hmemMid
              dsimp only at hfindMid
              have hsNotCr : A.δ p.reg ∉ cClean.crashedServers := by rw [hnoS]; simp
              have hcNotCr : p.id.1 ∉ cClean.crashedClients := by rw [hnoC]; simp
              have hpairClean : execTrace A cClean [.linOp p.id, .respond p.id] = some cClean' := by
                have h1 : stepCfg A cClean (.linOp p.id) =
                    some { cClean with
                      mem := Function.update cClean.mem p.reg res.1
                      pending := setPendingLin p.id res.2 cClean.pending } := by
                  simp [stepCfg, hfindCl, hunlin p hpMem, hsNotCr, res]
                have h2 : stepCfg A
                    { cClean with
                      mem := Function.update cClean.mem p.reg res.1
                      pending := setPendingLin p.id res.2 cClean.pending } (.respond p.id) =
                    some cClean' := by
                  simp [stepCfg, hfindMid, hsNotCr, hcNotCr, erasePending_setPendingLin_self, cClean']
                simp [execTrace, h1, h2]
              have hwf' := execTrace_preserves_pendingWellFormed hwf hpairClean
              obtain ⟨mid, cEnd, hexEnd, hnoHL, hns, hnc', ha0, ho', hp', hm'⟩ :=
                ih cClean' cN (by rw [hcNEq, hcr]) hnoS hnoC hact
                  (fun c' hc' => ⟨by
                    have hne : c' ≠ p.id.1 := by rw [hpid]; exact hc'
                    simp [cClean', Function.update_of_ne hne, (hoth c' hc').1],
                    (hoth c' hc').2.1, (hoth c' hc').2.2⟩)
                  (fun q hq => hpend q ((mem_erasePending_iff hwf.1 q).1 hq).1)
                  (fun b hbSb => by
                    have hne : b ≠ p.reg := fun heq => hpNotSb (heq ▸ hbSb)
                    simp [cClean', Function.update_of_ne hne, hmemSb b hbSb])
                  hwf' (fun q hq => hunlin q ((mem_erasePending_iff hwf.1 q).1 hq).1) hx
              refine ⟨[.linOp p.id, .respond p.id] ++ mid, cEnd, ?_, ?_, hns, hnc', ha0, ho', hp', hm'⟩
              · rw [List.append_assoc, execTrace_append, hpairClean]; exact hexEnd
              · intro a ha
                rcases List.mem_append.1 ha with ha | ha
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
                  rcases ha with rfl | rfl
                  · exact noHLAct_linOp _
                  · exact noHLAct_respond _
                · exact hnoHL a ha
  let cfgW0Clean : Cfg A :=
    { initCfg A with
      clientState := Function.update (initCfg A).clientState (.writer c0)
        (A.onInvokeWrite c0 (A.initState (.writer c0)) v₁)
      activeOp := Function.update (initCfg A).activeOp (.writer c0) (some (.write v₁)) }
  have hinvWClean : stepCfg A (initCfg A) (.invokeWrite c0 v₁) = some cfgW0Clean := by
    simp [stepCfg, initCfg, hinitIdle, cfgW0Clean]
  obtain ⟨midW, cfgWEnd, hexWEnd, hnoHLW, hnoSW, hnoCW, hdoneWEnd, hothW, hpendW, hmemSbW⟩ :=
    hreplayW bsW cfgW0Clean cfgW0 rfl rfl rfl (by simp [cfgW0Clean, Function.update_self])
      (fun c' hc' => ⟨by simp [cfgW0Clean, initCfg, Function.update_of_ne hc'],
        by simp [cfgW0Clean, initCfg, Function.update_of_ne hc'], rfl⟩)
      (fun _ hp => by cases hp) (fun _ _ => rfl)
      (stepCfg_preserves_pendingWellFormed (initCfg_pendingWellFormed A).1 hinvWClean)
      (fun _ hp => by cases hp) hbsW
  let trW : List (StepAct k S Val) := [.invokeWrite c0 v₁] ++ midW ++ [.returnWrite c0]
  have hvalW : ValidRun A trW cfgWEnd := by
    unfold ValidRun
    rw [show trW = [.invokeWrite c0 v₁] ++ (midW ++ [.returnWrite c0]) by simp [trW],
      execTrace_append]
    simp [execTrace, hinvWClean, hexWEnd]
  -- Now build two indistinguishable runs for `.reader 0`:
  -- Run A: crash `Sa` (`|Sa| ≤ f`) from `initCfg A` -> read returns `A.initVal`.
  -- Run B: from `trW` (after `write(v₁)` completes!), crash `Sa` and crash `.writer c0` ->
  -- all non-crashed servers lie in `Sb` where `mem = A.initReg`! So read ALSO returns `A.initVal`,
  -- contradicting `WS-Safety` (`v₁ ≠ A.initVal`)!
  let cfgA : Cfg A := { initCfg A with crashedServers := Sa }
  have hexA : execTrace A (initCfg A) (crashServersActs Sa.toList) = some cfgA := by
    rw [execTrace_crashServersActs]; congr 1; simp [cfgA, initCfg]
  let cfgB : Cfg A :=
    { cfgWEnd with crashedServers := Sa, crashedClients := {Client.writer c0} }
  have hexB : execTrace A cfgWEnd
      (crashServersActs Sa.toList ++ crashClientsActs [.writer c0]) = some cfgB := by
    simp only [execTrace_append, execTrace_crashServersActs, execTrace_crashClientsActs]
    congr 1; simp [cfgB, hnoSW, hnoCW]
  have hrdNe : Client.reader 0 ≠ Client.writer c0 := by intro h; cases h
  have hindAB : ClientIndist (.reader 0) cfgA cfgB := {
    crashedServers_eq := rfl
    mem_eq := fun b hbNotSa => by
      have hbSb : A.δ b ∈ Sb := by
        have hu : A.δ b ∈ Sa ∪ Sb := by rw [hunion]; exact Finset.mem_univ _
        rcases Finset.mem_union.1 hu with hSa | hSb
        · exact False.elim (hbNotSa hSa)
        · exact hSb
      exact (hmemSbW b hbSb).symm
    crashedClient_iff := by simp [cfgA, cfgB, initCfg, hrdNe]
    state_eq := (hothW (.reader 0) hrdNe).1.symm
    activeOp_eq := (hothW (.reader 0) hrdNe).2.1.symm
    nextSeq_eq := (hothW (.reader 0) hrdNe).2.2.symm
    pending_eq := by
      have hBnil : cfgB.pending.filter (fun p => decide (p.id.1 = .reader 0)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp heq; simp only [decide_eq_true_eq] at heq
        have := hpendW p hp; rw [heq] at this; exact hrdNe this
      simp [cfgA, initCfg, hBnil]
  }
  have hinvRdA : stepCfg A cfgA (.invokeRead (.reader 0)) =
      some { cfgA with
        clientState := Function.update cfgA.clientState (.reader 0)
          (A.onInvokeRead (.reader 0) (A.initState (.reader 0)))
        activeOp := Function.update cfgA.activeOp (.reader 0) (some .read) } := by
    simp [stepCfg, cfgA, initCfg, hinitIdle]
  let cfgARd : Cfg A :=
    { cfgA with
      clientState := Function.update cfgA.clientState (.reader 0)
        (A.onInvokeRead (.reader 0) (A.initState (.reader 0)))
      activeOp := Function.update cfgA.activeOp (.reader 0) (some .read) }
  have hvalARd : ValidRun A (crashServersActs Sa.toList ++ [.invokeRead (.reader 0)]) cfgARd := by
    unfold ValidRun; rw [execTrace_append, hexA]; simp [execTrace, hinvRdA, cfgARd]
  obtain ⟨bsR, cfgAEnd, hbsR, hdoneR⟩ :=
    hSafe.obstructionFree _ cfgARd (.reader 0) hvalARd (by simp [cfgARd, cfgA, hSaLe])
      (fun _ hp => by cases hp) (by simp [cfgARd, cfgA, initCfg])
      (by simp [cfgARd, Function.update_self])
      (fun c' hc' _ => by
        show Function.update cfgA.activeOp (.reader 0) (some .read) c' = none
        rw [Function.update_of_ne hc']; rfl)
      (fun _ hp => by cases hp)
  have hexFullA : execTrace A cfgA (StepAct.invokeRead (.reader 0) :: soloBlocksToTrace bsR) =
      some cfgAEnd := by simp only [execTrace, hinvRdA]; exact hbsR
  obtain ⟨cfgBRd, hinvRdB, hindRd⟩ := replay_invokeRead hindAB hinvRdA
  obtain ⟨cfgBEnd, hbsRB, hindEnd⟩ := replay_soloBlocks hindRd hbsR
  have hexFullB : execTrace A cfgB (StepAct.invokeRead (.reader 0) :: soloBlocksToTrace bsR) =
      some cfgBEnd := by simp only [execTrace, hinvRdB]; exact hbsRB
  let trA := crashServersActs (k := k) (Val := Val) Sa.toList
  let trB := trW ++ (crashServersActs Sa.toList ++ crashClientsActs [.writer c0])
  have hvalA : ValidRun A trA cfgA := hexA
  have hvalB : ValidRun A trB cfgB := validRun_append hvalW hexB
  have hnoHL_crA : ∀ a ∈ trA, NoHLAct a := by
    intro a ha; simp only [trA, crashServersActs, List.mem_map] at ha
    obtain ⟨_, _, rfl⟩ := ha; exact noHLAct_crashServer _
  have hnoHL_crB : ∀ a ∈ crashServersActs (k := k) (Val := Val) Sa.toList ++
      crashClientsActs [.writer c0], NoHLAct a := by
    intro a ha; rcases List.mem_append.1 ha with ha | ha
    · exact hnoHL_crA a ha
    · simp only [crashClientsActs, List.mem_map, List.mem_singleton] at ha
      obtain ⟨_, rfl, rfl⟩ := ha; exact noHLAct_crashClient _
  have hlogA : (extractHLLog A trA).writes = [] ∧ (extractHLLog A trA).reads = [] :=
    ⟨extractHLLogAux_writes_of_noWrite A (initCfg A) cfgA (emptyHLLog k Val) trA hvalA
        (fun a ha => ⟨(hnoHL_crA a ha).1, (hnoHL_crA a ha).2.1⟩),
     extractHLLogAux_reads_of_noRead A (initCfg A) cfgA (emptyHLLog k Val) trA hvalA
        (fun a ha => ⟨(hnoHL_crA a ha).2.2.1, (hnoHL_crA a ha).2.2.2⟩)⟩
  have hlogW := extractHLLogAux_singleWrite A (initCfg A) cfgWEnd (emptyHLLog k Val) c0 v₁ midW
    hvalW hnoHLW (by simp [emptyHLLog]) (by simp [emptyHLLog])
  obtain ⟨⟨wNew, _, hwVal, _, hwEnd, hWW⟩, hWR, hWS, _⟩ := hlogW
  have hlogB : (extractHLLog A trB).writes = [wNew] ∧ (extractHLLog A trB).reads = [] ∧
      0 + 1 + midW.length + 1 ≤ (extractHLLog A trB).stepIdx := by
    unfold extractHLLog
    rw [extractHLLogAux_append A (initCfg A) cfgWEnd _ trW _ hvalW]
    refine ⟨(extractHLLogAux_writes_of_noWrite A cfgWEnd cfgB _ _ hexB
        (fun a ha => ⟨(hnoHL_crB a ha).1, (hnoHL_crB a ha).2.1⟩)).trans hWW,
      (extractHLLogAux_reads_of_noRead A cfgWEnd cfgB _ _ hexB
        (fun a ha => ⟨(hnoHL_crB a ha).2.2.1, (hnoHL_crB a ha).2.2.2⟩)).trans hWR, ?_⟩
    rw [extractHLLogAux_stepIdx A cfgWEnd cfgB _ _ hexB, hWS]; omega
  obtain ⟨rA, rB, vRet, eA, eB, hrA, hrB, hvA, hvB, hsA, hsB, heA, heB⟩ :=
    replay_soloRead_same_val bsR hindAB (extractHLLog A trA) (extractHLLog A trB)
      (by rw [hlogA.2]; simp) (by rw [hlogB.2.1]; simp) hexFullA hexFullB hdoneR
  have hnoW_solo := noWrite_reader_solo 0 bsR
  let fullA := trA ++ (StepAct.invokeRead (.reader 0) :: soloBlocksToTrace bsR)
  let fullB := trB ++ (StepAct.invokeRead (.reader 0) :: soloBlocksToTrace bsR)
  have hfullAW : (extractHLLog A fullA).writes = [] := by
    unfold extractHLLog; rw [extractHLLogAux_append A (initCfg A) cfgA _ trA _ hvalA]
    exact (extractHLLogAux_writes_of_noWrite A cfgA cfgAEnd _ _ hexFullA hnoW_solo).trans hlogA.1
  have hfullBW : (extractHLLog A fullB).writes = [wNew] := by
    unfold extractHLLog; rw [extractHLLogAux_append A (initCfg A) cfgB _ trB _ hvalB]
    exact (extractHLLogAux_writes_of_noWrite A cfgB cfgBEnd _ _ hexFullB hnoW_solo).trans hlogB.1
  have hcrAEnd : cfgAEnd.crashedServers.card ≤ f := by
    rw [soloBlocks_crashedServers_eq hbsR]; exact hSaLe
  have hcrBEnd : cfgBEnd.crashedServers.card ≤ f := by
    rw [← hindEnd.crashedServers_eq]; exact hcrAEnd
  have hlinA := hSafe.wsSafe fullA cfgAEnd (validRun_append hvalA hexFullA)
    hcrAEnd (by unfold WriteSequential; rw [hfullAW]; intro _ _ _ hj; simp at hj)
    rA (by unfold extractHLLog; rw [extractHLLogAux_append A (initCfg A) cfgA _ trA _ hvalA]; exact hrA)
    vRet eA hvA heA (fun w hw => by rw [hfullAW] at hw; cases hw)
  have hwsB : WriteSequential A fullB := by
    unfold WriteSequential; rw [hfullBW]; intro i j hij hj; simp at hj; omega
  have hprecB : ∀ w ∈ (extractHLLog A fullB).writes, w.iv.precedes rB.iv := by
    intro w hw; rw [hfullBW, List.mem_singleton] at hw; subst hw
    simp only [emptyHLLog] at hwEnd
    exact ⟨_, hwEnd, by rw [hsB]; have := hlogB.2.2; omega⟩
  have hlinB := hSafe.wsSafe fullB cfgBEnd (validRun_append hvalB hexFullB)
    hcrBEnd hwsB rB
    (by unfold extractHLLog; rw [extractHLLogAux_append A (initCfg A) cfgB _ trB _ hvalB]; exact hrB)
    vRet eB hvB heB (fun w hw hc => hc.1 (hprecB w hw))
  have hvEq0 : vRet = A.initVal := by
    have h := hasReadLinearization_of_all_writes_precede
      (by rw [hfullAW]; intro _ _ _ hj; simp at hj)
      (fun w hw => by rw [hfullAW] at hw; cases hw) hlinA
    rw [hfullAW] at h
    rcases h with ⟨_, heq⟩ | ⟨hpos, _⟩
    · exact heq
    · simp at hpos
  have hvEq1 : vRet = v₁ := by
    have h := hasReadLinearization_of_all_writes_precede hwsB hprecB hlinB
    rw [hfullBW] at h
    rcases h with ⟨hnil, _⟩ | ⟨_, heq⟩
    · cases hnil
    · simpa [hwVal] using heq
  exact hv₁ (hvEq1.symm.trans hvEq0)

/-- **Negative Control (`NC-15`):** At `n = 2 * f`, `Fin (2 * f)` partitions into two disjoint
server sets of size `f` each, explaining why `Theorem 5` (`|S| ≥ 2f + 1`) is tight. -/
theorem chocklerS17_NC15_two_f_split (f : ℕ) :
    let Sa : Finset (Fin (2 * f)) := Finset.univ.filter (fun s => s.val < f)
    let Sb : Finset (Fin (2 * f)) := Finset.univ.filter (fun s => f ≤ s.val)
    Sa ∪ Sb = Finset.univ ∧ Disjoint Sa Sb ∧ Sa.card = f ∧ Sb.card = f := by
  intro Sa Sb
  have hu : Sa ∪ Sb = Finset.univ := by
    ext s; simp only [Sa, Sb, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]; omega
  have hd : Disjoint Sa Sb := by
    rw [Finset.disjoint_left]; intro s hs1 hs2
    simp only [Sa, Sb, Finset.mem_filter] at hs1 hs2; omega
  have hSa : Sa.card = f := by
    let emb : Fin f → Fin (2 * f) := fun i => ⟨i.val, by omega⟩
    have hembInj : Function.Injective emb :=
      fun a b h => Fin.ext (by simpa [emb] using congrArg Fin.val h)
    have hinj : Finset.image emb Finset.univ = Sa := by
      ext s; simp only [Sa, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨i, rfl⟩; exact i.isLt
      · intro h; exact ⟨⟨s.val, h⟩, Fin.ext rfl⟩
    rw [← hinj, Finset.card_image_of_injective Finset.univ hembInj,
      Finset.card_univ, Fintype.card_fin]
  have hSb : Sb.card = f := by
    have hadd := Finset.card_union_of_disjoint hd
    rw [hu, Finset.card_univ, Fintype.card_fin, hSa] at hadd; omega
  exact ⟨hu, hd, hSa, hSb⟩

/-- **Theorem 6 (Appendix C):** When `|S| = 2f + 1`, every `f`-tolerant obstruction-free `WS-Safe`
`k`-register emulation stores at least `k` used base registers on EVERY server `s : S`. -/
theorem theorem6_k_per_server_at_2f_plus_one {k : ℕ} {S B Val RegVal LState : Type}
    [Fintype S] [Fintype B] [DecidableEq S] [DecidableEq B]
    {A : FaultProneAlg k S B Val RegVal LState} {f : ℕ}
    (hf : 1 ≤ f) (hS : Fintype.card S = 2 * f + 1)
    (hSafe : IsFTolerantWSSafeOF A f)
    (hinitIdle : ∀ c, A.nextAction c (A.initState c) = .idle)
    (vals : Fin (k + 1) → Val) (hval0 : vals 0 = A.initVal) (hvalInj : Function.Injective vals)
    (s : S) :
    k ≤ (usedRegs A ∩ preimgSingleton A.δ s).card := by
  -- Pick `F ⊆ S \ {s}` of size `f + 1` (possible since `|S \ {s}| = 2f ≥ f + 1`).
  have hcompl : f + 1 ≤ (Finset.univ.erase s).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, hS]; omega
  obtain ⟨F, hFsub, hFcard⟩ := Finset.exists_subset_card_eq hcompl
  have hsNotF : s ∉ F := fun hsF => (Finset.mem_erase.1 (hFsub hsF)).1 rfl
  obtain ⟨covs, trK, cfgK, hStageK, hcovEnd, hdisj, hstep⟩ :=
    lemma1_coherent_chain hf hFcard hSafe hinitIdle vals hval0 hvalInj k (le_refl k)
  -- For every `i : Fin k`, `δ(covs (i+1) \ covs i) = univ \ F` (size `f`), so `s` is hit by
  -- some `b_i ∈ covs (i+1) \ covs i`!
  have hmono : ∀ a b : Fin (k + 1), a.val ≤ b.val → covs a ⊆ covs b := by
    intro a b hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
    induction d generalizing b with
    | zero =>
      have : a = b := Fin.ext (by omega)
      subst this; exact Finset.Subset.rfl
    | succ d ih =>
      have hblt : a.val + d < k := by omega
      let prev : Fin (k + 1) := ⟨a.val + d, by omega⟩
      have h1 : covs a ⊆ covs prev := ih prev (by dsimp only [prev]; omega) rfl
      have h2 : covs prev ⊆ covs b := by
        have hstep' := (hstep ⟨a.val + d, hblt⟩).1
        have heq : (⟨a.val + d + 1, Nat.succ_lt_succ hblt⟩ : Fin (k + 1)) = b :=
          Fin.ext (by dsimp only; omega)
        rwa [heq] at hstep'
      exact Finset.Subset.trans h1 h2
  have hexReg : ∀ i : Fin k, ∃ b : B,
      b ∈ covs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ \ covs ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ∧
      A.δ b = s := by
    intro i
    let D := img A.δ (covs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ \
      covs ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have hDsub : D ⊆ Finset.univ \ F := by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := mem_img_iff.1 hx
      refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun hF => ?_⟩
      exact Finset.disjoint_left.1 (hdisj ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (mem_img_iff.2 ⟨b, (Finset.mem_sdiff.1 hb).1, rfl⟩) hF
    have hcompCard : (Finset.univ \ F).card = f := by rw [card_univ_sdiff, hS, hFcard]; omega
    have hDeq : D = Finset.univ \ F :=
      Finset.eq_of_subset_of_card_le hDsub (by rw [hcompCard]; exact (hstep i).2)
    have hsInD : s ∈ D := by rw [hDeq]; exact Finset.mem_sdiff.2 ⟨Finset.mem_univ s, hsNotF⟩
    exact mem_img_iff.1 hsInD
  choose fReg hfRegMem hfRegS using hexReg
  have hinj : Function.Injective fReg := by
    intro i j hij
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · have h1 := (Finset.mem_sdiff.1 (hfRegMem i)).1
      have h2 := (Finset.mem_sdiff.1 (hfRegMem j)).2
      rw [← hij] at h2
      exact h2 (hmono ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
        (by dsimp only; omega) h1)
    · have h1 := (Finset.mem_sdiff.1 (hfRegMem j)).1
      have h2 := (Finset.mem_sdiff.1 (hfRegMem i)).2
      rw [hij] at h2
      exact h2 (hmono ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        (by dsimp only; omega) h1)
  have himgSub : Finset.image fReg Finset.univ ⊆ usedRegs A ∩ preimgSingleton A.δ s := by
    intro b hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hb
    have hbK : fReg i ∈ covRegs cfgK := by
      rw [← hcovEnd]
      exact hmono ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨k, Nat.lt_succ_self k⟩
        (by dsimp only; omega) (Finset.mem_sdiff.1 (hfRegMem i)).1
    exact Finset.mem_inter.2 ⟨covRegs_subset_usedRegs hStageK.hvalid hbK,
      mem_preimgSingleton_iff.2 (hfRegS i)⟩
  have hcard := Finset.card_le_card himgSub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard

/-- **Theorem 7 (Appendix C, repaired `[ChocklerS17-E6]` for ALL `|S| ≥ 2f + 1`):** If every
server hosts at most `m ≥ 1` used registers (`∀ s : S, |(usedRegs A) ∩ δ⁻¹({s})| ≤ m`), then
every `f`-tolerant obstruction-free `WS-Safe` `k`-register emulation requires at least
`⌈k * f / m⌉ + f + 1` servers. (Note `|S| ≥ 2f + 1` is inferred automatically from `Theorem 5`.) -/
theorem theorem7_bounded_capacity_servers {k : ℕ} {S B Val RegVal LState : Type}
    [Fintype S] [Fintype B] [DecidableEq S] [DecidableEq B]
    {A : FaultProneAlg k S B Val RegVal LState} {f m : ℕ}
    (hk : 1 ≤ k) (hf : 1 ≤ f) (hm : 1 ≤ m)
    (hcap : ∀ s : S, (usedRegs A ∩ preimgSingleton A.δ s).card ≤ m)
    (hSafe : IsFTolerantWSSafeOF A f)
    (hinitIdle : ∀ c, A.nextAction c (A.initState c) = .idle)
    (vals : Fin (k + 1) → Val) (hval0 : vals 0 = A.initVal) (hvalInj : Function.Injective vals) :
    ceilDiv (k * f) m + f + 1 ≤ Fintype.card S := by
  have hv1ne : vals ⟨1, by omega⟩ ≠ A.initVal := by
    rw [← hval0]
    intro heq
    have hval := congrArg Fin.val (hvalInj heq)
    simp only [Fin.val_zero] at hval; omega
  have hSge : 2 * f + 1 ≤ Fintype.card S :=
    theorem5_servers_ge_2f_plus_one hk hf hSafe hinitIdle _ hv1ne
  obtain ⟨F, _, hFcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset S))
    (by rw [Finset.card_univ]; omega : f + 1 ≤ (Finset.univ : Finset S).card)
  obtain ⟨tr, cfg, hStage, _⟩ :=
    lemma1_extended hf hFcard hSafe hinitIdle vals hval0 hvalInj k (le_refl k)
  have hcovSub : covRegs cfg ⊆ usedRegs A ∩ preimg A.δ (Finset.univ \ F) :=
    Finset.subset_inter (covRegs_subset_usedRegs hStage.hvalid)
      (subset_preimg_sdiff_of_disjoint_img hStage.h1b)
  have h1 : k * f ≤ (usedRegs A ∩ preimg A.δ (Finset.univ \ F)).card :=
    le_trans hStage.h1a (Finset.card_le_card hcovSub)
  have h2 : (usedRegs A ∩ preimg A.δ (Finset.univ \ F)).card ≤ (Finset.univ \ F).card * m :=
    card_inter_preimg_le_mul A.δ (usedRegs A) (Finset.univ \ F) m (fun s _ => hcap s)
  have h3 : k * f ≤ m * (Fintype.card S - (f + 1)) := by
    rw [card_univ_sdiff, hFcard] at h2
    have := le_trans h1 h2
    linarith [Nat.mul_comm (Fintype.card S - (f + 1)) m]
  have hce : ceilDiv (k * f) m ≤ Fintype.card S - (f + 1) := (ceilDiv_le_iff hm).2 h3
  omega

/-- **Negative Control (`NC-20`):** One server short of `Theorem 7`'s bound (`|S| = ⌈k*f/m⌉ + f`)
violates `(|S| - (f + 1)) * m ≥ k * f` (e.g., `k = 3, f = 2, m = 2`: bound is `6`, while `|S| = 5`
provides only `(5 - 3) * 2 = 4 < 6 = k * f` slots). -/
theorem chocklerS17_NC20_one_short_thm7 :
    ceilDiv (3 * 2) 2 + 2 + 1 = 6 ∧ (5 - (2 + 1)) * 2 < 3 * 2 := by
  decide

/-- **Theorem 8 (Appendix C, Part 1 — Per-`k` Sequential Growth at Point Contention `1`):**
For every `k ≥ 1, f ≥ 1`, any `f`-tolerant obstruction-free `WS-Safe` `k`-register emulation `A`
admits a valid failure-free write-sequential run `tr` whose point contention is `1` while its
allocate-on-use space (`AspnesHT18AbortableLockCore.allocateOnUseSpace`) is at least `k * f`. -/
theorem theorem8_sequential_run_space_growth {k : ℕ} {S B Val RegVal LState : Type}
    [Fintype S] [DecidableEq S] [DecidableEq B]
    {A : FaultProneAlg k S B Val RegVal LState} {f : ℕ}
    (hk : 1 ≤ k) (hf : 1 ≤ f)
    (hSafe : IsFTolerantWSSafeOF A f)
    (hinitIdle : ∀ c, A.nextAction c (A.initState c) = .idle)
    (vals : Fin (k + 1) → Val) (hval0 : vals 0 = A.initVal) (hvalInj : Function.Injective vals) :
    ∃ (tr : List (StepAct k S Val)) (cfg : Cfg A),
      ValidRun A tr cfg ∧
      pointContention A tr = 1 ∧
      k * f ≤ allocateOnUseSpace (runToSharedSteps A (initCfg A) tr) := by
  have hv1ne : vals ⟨1, by omega⟩ ≠ A.initVal := by
    rw [← hval0]
    intro heq; have hval := congrArg Fin.val (hvalInj heq)
    simp only [Fin.val_zero] at hval; omega
  have hSge : 2 * f + 1 ≤ Fintype.card S :=
    theorem5_servers_ge_2f_plus_one hk hf hSafe hinitIdle _ hv1ne
  obtain ⟨F, _, hFcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset S))
    (by rw [Finset.card_univ]; omega : f + 1 ≤ (Finset.univ : Finset S).card)
  obtain ⟨tr, cfg, hStage, _⟩ :=
    lemma1_extended hf hFcard hSafe hinitIdle vals hval0 hvalInj k (le_refl k)
  have hsp := card_covRegs_le_allocateOnUseSpace hStage.hvalid
  have hcont : pointContention A tr = 1 := by
    have := hStage.hcont
    have hk0 : k ≠ 0 := by omega
    simpa [hk0] using this
  exact ⟨tr, cfg, hStage.hvalid, hcont, le_trans hStage.h1a (le_trans hsp.1 hsp.2)⟩

/-- A packaged `f`-tolerant obstruction-free `WS-Safe` `k`-register emulation instance equipped
with `k + 1` distinct values (`vals 0 = initVal`). -/
structure SafeOFInstance (k f : ℕ) where
  -- Server type.
  S : Type
  -- Base register type.
  B : Type
  -- Emulated value type.
  Val : Type
  -- Base register value type.
  RegVal : Type
  -- Client local state type.
  LState : Type
  -- Server finiteness and decidable equality instances.
  instFintypeS : Fintype S
  instDecEqS : DecidableEq S
  instDecEqB : DecidableEq B
  -- Underlying fault-prone emulation algorithm.
  alg : FaultProneAlg k S B Val RegVal LState
  -- `f`-tolerant obstruction-free `WS-Safe` correctness.
  hSafe : @IsFTolerantWSSafeOF k S B Val RegVal LState instDecEqS instDecEqB alg f
  -- Initially idle clients.
  hIdle : ∀ c, alg.nextAction c (alg.initState c) = .idle
  -- Sequence of `k + 1` distinct values starting at `alg.initVal`.
  vals : Fin (k + 1) → Val
  hval0 : vals 0 = alg.initVal
  hvalInj : Function.Injective vals

/-- **Theorem 8 (Appendix C, Part 2 — Impossibility of Point-Contention Adaptive Resource
Complexity):** For any `f ≥ 1` and any family of `f`-tolerant obstruction-free `WS-Safe`
`k`-register emulations (one for each `k ≥ 1`), no bounding function `M : ℕ → ℕ` can upper-bound
`allocateOnUseSpace` by `M (pointContention tr)` uniformly across all `k ≥ 1` and all runs `tr`.
-/
theorem theorem8_non_adaptive_point_contention {f : ℕ} (hf : 1 ≤ f)
    (fam : ∀ k : ℕ, 1 ≤ k → SafeOFInstance k f) :
    ¬ ∃ M : ℕ → ℕ, ∀ (k : ℕ) (hk : 1 ≤ k),
      let pkg := fam k hk
      ∀ tr cfg,
        @ValidRun k pkg.S pkg.B pkg.Val pkg.RegVal pkg.LState pkg.instDecEqS pkg.instDecEqB
          pkg.alg tr cfg →
        @allocateOnUseSpace (Client k) pkg.B pkg.instDecEqB
          (@runToSharedSteps k pkg.S pkg.B pkg.Val pkg.RegVal pkg.LState pkg.instDecEqS pkg.instDecEqB
            pkg.alg (initCfg pkg.alg) tr) ≤
          M (@pointContention k pkg.S pkg.B pkg.Val pkg.RegVal pkg.LState pkg.instDecEqS
            pkg.instDecEqB pkg.alg tr) := by
  rintro ⟨M, hM⟩
  let k := M 1 + 1
  have hk : 1 ≤ k := by omega
  let pkg := fam k hk
  obtain ⟨tr, cfg, hrun, hcont, hsp⟩ :=
    @theorem8_sequential_run_space_growth k pkg.S pkg.B pkg.Val pkg.RegVal pkg.LState
      pkg.instFintypeS pkg.instDecEqS pkg.instDecEqB pkg.alg f hk hf
      pkg.hSafe pkg.hIdle pkg.vals pkg.hval0 pkg.hvalInj
  have hbd := hM k hk tr cfg hrun
  dsimp only [pkg] at hcont hsp
  rw [hcont] at hbd
  have hkf : M 1 + 1 ≤ k * f := by
    have : k * 1 ≤ k * f := Nat.mul_le_mul_left k hf
    omega
  omega

end PNP.ChocklerS17CoveringLowerBounds
