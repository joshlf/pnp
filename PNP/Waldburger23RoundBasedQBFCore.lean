/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Waldburger23SharedMemoryCore
import PNP.Waldburger23RoundBasedFootprintCore

/-!
# Round-Based Uninitialized Merge & Repaired `3-QBF` Core (`Waldburger23` + `BMSW22`)

Formalizes the uninitialized merge engine, `3-QBF` quantifier enumeration, and repaired `pQBF`
protocol construction up through `Lemma 24` from:
- Nicolas Waldburger, *"Checking Presence Reachability Properties on Parameterized Shared-Memory
  Systems"*, *48th MFCS 2023*, LIPIcs Vol. 272, Art. 88 (`doi:10.4230/LIPIcs.MFCS.2023.88`);
  extended version `arXiv:2306.17476v2` (`Section 4.2`, `Proposition 19`).
- Nathalie Bertrand, Nicolas Markey, Ocan Sankur, and Nicolas Waldburger, *"Parameterized Safety
  Verification of Round-Based Shared-Memory Systems"*, *49th ICALP 2022*, LIPIcs Vol. 229,
  Art. 113 (`doi:10.4230/LIPIcs.ICALP.2022.113`); extended version `arXiv:2204.11670v1`
  (`Proposition 10`, `Lemmas 24, 25`, `Appendix B.1, B.5`).

This module has zero `Mathlib` imports and imports strictly from
`PNP.Waldburger23SharedMemoryCore` and `PNP.Waldburger23RoundBasedFootprintCore`.

## Main Contents

1. **Uninitialized Round-Based Merge (`Section 1`, `BMSW22 Proposition 10`):**
   - `RBCoverLoc`, `RBCover`, `RBCanWrite`, `rbCover_iff_rbPRP`, `uninit_rb_merge_exec`,
     `uninit_rb_merge_list`, step cover lemmas, and backward inversion `rb_coverLoc_inv`.
2. **3-QBF Valuation Enumeration (`Section 2`, `BMSW22 Lemma 25`):**
   - `QBFLit`, `QBFClause`, `QBF3`, `evalQBF3`, `ValMsg`, `qbfNextBit`, `qbfNext`, and
     `bmsw22_lemma_25`.
3. **Repaired `pQBF` Construction & `BMSW22 Lemma 24` (`Section 3`):**
   - Uninitialized `v = 0, dim = 1` reduction protocol `pQBF φ` repairing all six inverted
     `Figure 7b` gadget write labels, cover/write inversion helpers, and `pQBF_lemma24`.
-/

set_option autoImplicit false

namespace PNP.Waldburger23RoundBasedQBFCore

open PNP.Waldburger23SharedMemoryCore
open PNP.Waldburger23RoundBasedFootprintCore
open PNP.GayMP24CAMPBroadcastCore

/-! ## Section 1: Uninitialized Round-Based Merge (`BMSW22 Proposition 10`) -/

section UninitMerge

/-- Location `(q, k)` is coverable in round-based protocol `P` from some abstract initial state. -/
def RBCoverLoc (P : RBProtocol) (loc : RBLoc P.numStates) : Prop :=
  ∃ σ₀ ρ σ, RBAbstractInit P σ₀ ∧ RBAbstractExec P σ₀ ρ σ ∧ σ.st loc = true

/-- Control state `qf` is coverable at some round `k` in round-based protocol `P`. -/
def RBCover (P : RBProtocol) (qf : Fin P.numStates) : Prop :=
  ∃ k : Nat, RBCoverLoc P (qf, k)

/-- Symbol `d` can be written to register `(k, reg)` in some reachable configuration of `P`. -/
def RBCanWrite (P : RBProtocol) (k : Nat) (reg : Fin P.dim) (d : Fin P.numData) : Prop :=
  ∃ σ₀ ρ σ δ, RBAbstractInit P σ₀ ∧ RBAbstractExec P σ₀ ρ σ ∧
    δ ∈ P.trans ∧ δ.act = .write reg d ∧ σ.st (δ.src, k) = true

/-- Round-based `COVER` is the special case `∃ k, (qf, k) populated` of `RBPRP`. -/
theorem rbCover_iff_rbPRP (P : RBProtocol) (qf : Fin P.numStates) :
    RBCover P qf ↔ RBPRP P (.apc (.existsK (.atom (.populated qf (.varPlus 0))))) := by
  constructor
  · rintro ⟨k, σ₀, ρ, σ, hi, hr, hst⟩
    exact ⟨σ₀, ρ, σ, hi, hr, ⟨k, by simpa [satRBAPC, evalRBProp, evalRBAtom, evalRBTerm] using hst⟩⟩
  · rintro ⟨σ₀, ρ, σ, hi, hr, ⟨k, hst⟩⟩
    exact ⟨k, σ₀, ρ, σ, hi, hr, by simpa [satRBAPC, evalRBProp, evalRBAtom, evalRBTerm] using hst⟩

/-- Writing `d` to `(k, reg)` is possible iff some write transition's source at round `k` is
coverable. -/
theorem rbCanWrite_iff_exists_src (P : RBProtocol) (k : Nat) (reg : Fin P.dim) (d : Fin P.numData) :
    RBCanWrite P k reg d ↔
      ∃ δ ∈ P.trans, δ.act = .write reg d ∧ RBCoverLoc P (δ.src, k) := by
  constructor
  · rintro ⟨σ₀, ρ, σ, δ, hi, hr, hδ, hact, hst⟩
    exact ⟨δ, hδ, hact, σ₀, ρ, σ, hi, hr, hst⟩
  · rintro ⟨δ, hδ, hact, σ₀, ρ, σ, hi, hr, hst⟩
    exact ⟨σ₀, ρ, σ, δ, hi, hr, hδ, hact, hst⟩

private def sysNonDesertRB {Loc Reg Data : Type}
    (ρ : List (RegMove Loc Reg Data × Bool)) : List (RegMove Loc Reg Data × Bool) :=
  ρ.map (fun e => (e.1, false))

private theorem rb_nonDesert_sim {P : RBProtocol}
    {σ₁ σ₂ : RBAbstractCfg P.numStates P.dim P.numData}
    {ρ : List (RegMove (RBLoc P.numStates) (RBReg P.dim) (Fin P.numData) × Bool)}
    (hst : ∀ q, σ₁.st q = true → σ₂.st q = true) (hdata : σ₁.data = σ₂.data)
    (hv : sysExecValid (rbAllowed P) σ₁ ρ) :
    sysExecValid (rbAllowed P) σ₂ (sysNonDesertRB ρ) ∧
    (∀ q, (sysRunFrom σ₁ ρ).st q = true → (sysRunFrom σ₂ (sysNonDesertRB ρ)).st q = true) ∧
    (∀ q, σ₂.st q = true → (sysRunFrom σ₂ (sysNonDesertRB ρ)).st q = true) ∧
    (sysRunFrom σ₂ (sysNonDesertRB ρ)).data = (sysRunFrom σ₁ ρ).data := by
  induction ρ generalizing σ₁ σ₂ with
  | nil => exact ⟨trivial, hst, fun _ h => h, hdata.symm⟩
  | cons e rest ih =>
    rcases e with ⟨m, b⟩
    rcases hv with ⟨⟨hall, hsrc, hact⟩, hvrest⟩
    have hen2 : sysStepEnabled (rbAllowed P) σ₂ m :=
      ⟨hall, hst m.src hsrc, by cases h : m.act <;> rw [h] at hact <;> simp [← hdata, hact]⟩
    have hst' : ∀ q, (sysApplyStep σ₁ m b).st q = true → (sysApplyStep σ₂ m false).st q = true := by
      intro q hq
      simp only [sysApplyStep, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hq ⊢
      by_cases hqd : q = m.dst
      · simp [hqd]
      · simp only [hqd, ↓reduceIte] at hq ⊢
        cases hdb : (b && decide (q = m.src)) <;> simp [hdb] at hq
        exact hst q hq
    have hkeep : ∀ q, σ₂.st q = true → (sysApplyStep σ₂ m false).st q = true := fun q hq => by
      simp only [sysApplyStep, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      by_cases hqd : q = m.dst <;> simp [hqd, hq]
    obtain ⟨hvr, hstr, hkeepr, hdatar⟩ := ih hst' (by simp [sysApplyStep, hdata]) hvrest
    exact ⟨⟨hen2, hvr⟩, hstr, fun q hq => hkeepr q (hkeep q hq), hdatar⟩

private theorem uninit_nonDesert_replay {P : RBProtocol} (hun : P.Uninitialized)
    {σ τ : RBAbstractCfg P.numStates P.dim P.numData}
    (W : RBReg P.dim → Bool)
    {ρ : List (RegMove (RBLoc P.numStates) (RBReg P.dim) (Fin P.numData) × Bool)}
    (hst : ∀ q, σ.st q = true → τ.st q = true)
    (hwr : ∀ r, W r = true → τ.data r = σ.data r)
    (hinit : ∀ r, W r = false → σ.data r = P.d0)
    (hv : sysExecValid (rbAllowed P) σ ρ) :
    sysExecValid (rbAllowed P) τ (sysNonDesertRB ρ) ∧
    (∀ q, (sysRunFrom σ ρ).st q = true → (sysRunFrom τ (sysNonDesertRB ρ)).st q = true) ∧
    (∀ q, τ.st q = true → (sysRunFrom τ (sysNonDesertRB ρ)).st q = true) := by
  induction ρ generalizing σ τ W with
  | nil => exact ⟨trivial, hst, fun _ h => h⟩
  | cons e rest ih =>
    rcases e with ⟨m, b⟩
    rcases hv with ⟨⟨hall, hsrc, hact⟩, hvrest⟩
    have hen : sysStepEnabled (rbAllowed P) τ m := by
      refine ⟨hall, hst m.src hsrc, ?_⟩
      cases hma : m.act with
      | silent => trivial
      | write _ _ => trivial
      | read r v =>
        rw [hma] at hact
        obtain ⟨δ, hδ, k, hmv, _⟩ := hall
        have hne : v ≠ P.d0 := by
          cases ha : δ.act with
          | read off reg val =>
            rw [← hmv, rbMoveOf, ha] at hma
            cases hma
            exact fun heq => hun δ hδ off reg (heq ▸ ha)
          | write _ _ => rw [← hmv, rbMoveOf, ha] at hma; cases hma
          | inc => rw [← hmv, rbMoveOf, ha] at hma; cases hma
        have hWr : W r = true := by
          cases hW : W r with
          | true => rfl
          | false => exact False.elim (hne (hact.symm.trans (hinit r hW)))
        exact (hwr r hWr).trans hact
    let W' : RBReg P.dim → Bool :=
      match m.act with
      | .write r _ => fun r' => if r' = r then true else W r'
      | _ => W
    have hst' : ∀ q, (sysApplyStep σ m b).st q = true → (sysApplyStep τ m false).st q = true := by
      intro q hq
      simp only [sysApplyStep, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hq ⊢
      by_cases hqd : q = m.dst
      · simp [hqd]
      · simp only [hqd, ↓reduceIte] at hq ⊢
        cases hdb : (b && decide (q = m.src)) <;> simp [hdb] at hq
        exact hst q hq
    have hkeep : ∀ q, τ.st q = true → (sysApplyStep τ m false).st q = true := fun q hq => by
      simp only [sysApplyStep, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      by_cases hqd : q = m.dst <;> simp [hqd, hq]
    have hwr' : ∀ r', W' r' = true → (sysApplyStep τ m false).data r' = (sysApplyStep σ m b).data r' := by
      intro r' hr'
      cases hma : m.act with
      | read _ _ =>
        simp only [W', hma] at hr'; simp only [sysApplyStep, hma]; exact hwr r' hr'
      | silent =>
        simp only [W', hma] at hr'; simp only [sysApplyStep, hma]; exact hwr r' hr'
      | write rw vw =>
        simp only [W', hma] at hr'
        simp only [sysApplyStep, hma, fnUpdate]
        by_cases heq : r' = rw
        · simp [heq]
        · simp only [heq, ↓reduceIte] at hr' ⊢; exact hwr r' hr'
    have hinit' : ∀ r', W' r' = false → (sysApplyStep σ m b).data r' = P.d0 := by
      intro r' hr'
      cases hma : m.act with
      | read _ _ =>
        simp only [W', hma] at hr'; simp only [sysApplyStep, hma]; exact hinit r' hr'
      | silent =>
        simp only [W', hma] at hr'; simp only [sysApplyStep, hma]; exact hinit r' hr'
      | write rw vw =>
        simp only [W', hma] at hr'
        simp only [sysApplyStep, hma, fnUpdate]
        by_cases heq : r' = rw
        · simp [heq] at hr'
        · simp only [heq, ↓reduceIte] at hr' ⊢; exact hinit r' hr'
    obtain ⟨hvr, hstr, hkeepr⟩ := ih W' hst' hwr' hinit' hvrest
    exact ⟨⟨hen, hvr⟩, hstr, fun q hq => hkeepr q (hkeep q hq)⟩

/-- **Uninitialized Round-Based Merge (`BMSW22 Proposition 10`, extended to arbitrary `v, dim`).**
Any two valid abstract executions of an uninitialized round-based protocol merge into a single
valid abstract execution whose final support covers both endpoints. -/
theorem uninit_rb_merge_exec {P : RBProtocol} (hun : P.Uninitialized)
    {σ₀₁ σ₁ σ₀₂ σ₂ : RBAbstractCfg P.numStates P.dim P.numData} {ρ₁ ρ₂}
    (hinit₁ : RBAbstractInit P σ₀₁) (hrun₁ : RBAbstractExec P σ₀₁ ρ₁ σ₁)
    (hinit₂ : RBAbstractInit P σ₀₂) (hrun₂ : RBAbstractExec P σ₀₂ ρ₂ σ₂) :
    ∃ σ₀ ρ σ, RBAbstractInit P σ₀ ∧ RBAbstractExec P σ₀ ρ σ ∧
      (∀ loc, σ₁.st loc = true ∨ σ₂.st loc = true → σ.st loc = true) := by
  let σ₀ := σ₀₁.unionSt σ₀₂.st
  have hinit0 : RBAbstractInit P σ₀ := by
    refine ⟨?_, ?_, fun k r => hinit₁.2.2 k r⟩
    · obtain ⟨l, hl⟩ := hinit₁.1
      exact ⟨l, by simp [σ₀, AbstractCfg.unionSt, hl]⟩
    · intro q k hq
      simp only [σ₀, AbstractCfg.unionSt, Bool.or_eq_true] at hq
      cases hq with
      | inl h1 => exact hinit₁.2.1 q k h1
      | inr h2 => exact hinit₂.2.1 q k h2
  obtain ⟨hv1, hcov1, hkeep0, _⟩ :=
    rb_nonDesert_sim (σ₁ := σ₀₁) (σ₂ := σ₀) (fun q hq => by simp [σ₀, AbstractCfg.unionSt, hq]) rfl hrun₁.1
  let τ₁ := sysRunFrom σ₀ (sysNonDesertRB ρ₁)
  have hst02 : ∀ loc, σ₀₂.st loc = true → τ₁.st loc = true := fun loc hl =>
    hkeep0 loc (by simp [σ₀, AbstractCfg.unionSt, hl])
  obtain ⟨hv2, hcov2, hkeep1⟩ :=
    uninit_nonDesert_replay hun (fun _ => false) hst02 (fun _ h => by cases h)
      (fun r _ => hinit₂.2.2 r.1 r.2) hrun₂.1
  refine ⟨σ₀, sysNonDesertRB ρ₁ ++ sysNonDesertRB ρ₂, sysRunFrom τ₁ (sysNonDesertRB ρ₂), hinit0,
    ⟨sysExecValid_append.2 ⟨hv1, hv2⟩, sysRunFrom_append σ₀ _ _⟩, fun loc hloc => ?_⟩
  cases hloc with
  | inl h1 => exact hkeep1 loc (hcov1 loc (hrun₁.2 ▸ h1))
  | inr h2 => exact hcov2 loc (hrun₂.2 ▸ h2)

/-- Any two coverable locations of an uninitialized round-based protocol can be covered
simultaneously in a single execution. -/
theorem uninit_rb_merge_coverLoc {P : RBProtocol} (hun : P.Uninitialized)
    {l₁ l₂ : RBLoc P.numStates} (h₁ : RBCoverLoc P l₁) (h₂ : RBCoverLoc P l₂) :
    ∃ σ₀ ρ σ, RBAbstractInit P σ₀ ∧ RBAbstractExec P σ₀ ρ σ ∧
      σ.st l₁ = true ∧ σ.st l₂ = true := by
  obtain ⟨σ₀₁, ρ₁, σ₁, hi1, hr1, hst1⟩ := h₁
  obtain ⟨σ₀₂, ρ₂, σ₂, hi2, hr2, hst2⟩ := h₂
  obtain ⟨σ₀, ρ, σ, hi, hr, hcov⟩ := uninit_rb_merge_exec hun hi1 hr1 hi2 hr2
  exact ⟨σ₀, ρ, σ, hi, hr, hcov l₁ (Or.inl hst1), hcov l₂ (Or.inr hst2)⟩

/-- Any non-empty finite list of coverable locations in an uninitialized round-based protocol can
be simultaneously covered by a single execution. -/
theorem uninit_rb_merge_list {P : RBProtocol} (hun : P.Uninitialized)
    (l₀ : RBLoc P.numStates) (ls : List (RBLoc P.numStates))
    (hl₀ : RBCoverLoc P l₀) (hls : ∀ l ∈ ls, RBCoverLoc P l) :
    ∃ σ₀ ρ σ, RBAbstractInit P σ₀ ∧ RBAbstractExec P σ₀ ρ σ ∧
      σ.st l₀ = true ∧ ∀ l ∈ ls, σ.st l = true := by
  induction ls generalizing l₀ with
  | nil =>
    obtain ⟨σ₀, ρ, σ, hi, hr, hst⟩ := hl₀
    exact ⟨σ₀, ρ, σ, hi, hr, hst, fun _ h => by cases h⟩
  | cons x xs ih =>
    obtain ⟨σ₀₁, ρ₁, σ₁, hi1, hr1, hl0', hxs⟩ :=
      ih l₀ hl₀ (fun l hl => hls l (List.mem_cons_of_mem x hl))
    obtain ⟨σ₀₂, ρ₂, σ₂, hi2, hr2, hx⟩ := hls x List.mem_cons_self
    obtain ⟨σ₀, ρ, σ, hi, hr, hcov⟩ := uninit_rb_merge_exec hun hi1 hr1 hi2 hr2
    refine ⟨σ₀, ρ, σ, hi, hr, hcov l₀ (Or.inl hl0'), fun l hl => ?_⟩
    rcases List.mem_cons.1 hl with rfl | hm
    · exact hcov l (Or.inr hx)
    · exact hcov l (Or.inl (hxs l hm))

/-- A write transition from a coverable source at round `k` witnesses both `RBCanWrite` and
coverability of its destination at round `k`. -/
theorem rb_step_write_cover {P : RBProtocol} {δ : RBTransition P.numStates P.dim P.numData P.v}
    (hδ : δ ∈ P.trans) {r : Fin P.dim} {d : Fin P.numData} (hact : δ.act = .write r d)
    {k : Nat} (hcov : RBCoverLoc P (δ.src, k)) :
    RBCanWrite P k r d ∧ RBCoverLoc P (δ.dst, k) := by
  obtain ⟨σ₀, ρ, σ, hi, hr, hst⟩ := hcov
  refine ⟨⟨σ₀, ρ, σ, δ, hi, hr, hδ, hact, hst⟩, ?_⟩
  let mv := rbMoveOf δ k
  have hen : sysStepEnabled (rbAllowed P) σ mv :=
    ⟨⟨δ, hδ, k, rfl, fun _ _ _ h => by rw [hact] at h; cases h⟩,
      by simp [mv, rbMoveOf, hact, hst], by simp [mv, rbMoveOf, hact]⟩
  exact ⟨σ₀, ρ ++ [(mv, false)], sysApplyStep σ mv false, hi,
    AbstractExec.append hr ⟨⟨hen, trivial⟩, rfl⟩,
    by simp [sysApplyStep, mv, rbMoveOf, hact]⟩

/-- An increment transition from a coverable source at round `k` covers its destination at `k + 1`. -/
theorem rb_step_inc_cover {P : RBProtocol} {δ : RBTransition P.numStates P.dim P.numData P.v}
    (hδ : δ ∈ P.trans) (hact : δ.act = .inc) {k : Nat} (hcov : RBCoverLoc P (δ.src, k)) :
    RBCoverLoc P (δ.dst, k + 1) := by
  obtain ⟨σ₀, ρ, σ, hi, hr, hst⟩ := hcov
  let mv := rbMoveOf δ k
  have hen : sysStepEnabled (rbAllowed P) σ mv :=
    ⟨⟨δ, hδ, k, rfl, fun _ _ _ h => by rw [hact] at h; cases h⟩,
      by simp [mv, rbMoveOf, hact, hst], by simp [mv, rbMoveOf, hact]⟩
  exact ⟨σ₀, ρ ++ [(mv, false)], sysApplyStep σ mv false, hi,
    AbstractExec.append hr ⟨⟨hen, trivial⟩, rfl⟩,
    by simp [sysApplyStep, mv, rbMoveOf, hact]⟩

/-- In an uninitialized protocol, a read transition at round `k` from a coverable source whose
target register/symbol satisfies `RBCanWrite` covers the destination at round `k`. -/
theorem uninit_rb_step_read_cover {P : RBProtocol} (hun : P.Uninitialized)
    {δ : RBTransition P.numStates P.dim P.numData P.v} (hδ : δ ∈ P.trans)
    {off : Fin (P.v + 1)} {r : Fin P.dim} {d : Fin P.numData} (hact : δ.act = .read off r d)
    {k : Nat} (hoff : off.val ≤ k) (hsrc : RBCoverLoc P (δ.src, k))
    (hw : RBCanWrite P (k - off.val) r d) :
    RBCoverLoc P (δ.dst, k) := by
  obtain ⟨δw, hδw, hactw, hsrcw⟩ := (rbCanWrite_iff_exists_src P (k - off.val) r d).1 hw
  obtain ⟨σ₀, ρ, σ, hi, hr, hst1, hst2⟩ := uninit_rb_merge_coverLoc hun hsrc hsrcw
  let mvw := rbMoveOf δw (k - off.val)
  let mvr := rbMoveOf δ k
  have henw : sysStepEnabled (rbAllowed P) σ mvw :=
    ⟨⟨δw, hδw, k - off.val, rfl, fun _ _ _ h => by rw [hactw] at h; cases h⟩,
      by simp [mvw, rbMoveOf, hactw, hst2], by simp [mvw, rbMoveOf, hactw]⟩
  let σw := sysApplyStep σ mvw false
  have hstw : σw.st (δ.src, k) = true := by
    simp only [σw, sysApplyStep, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    by_cases heq : (δ.src, k) = mvw.dst
    · simp [heq]
    · simp [heq, hst1]
  have henr : sysStepEnabled (rbAllowed P) σw mvr :=
    ⟨⟨δ, hδ, k, rfl, fun _ _ _ h => by rw [hact] at h; cases h; exact hoff⟩,
      by simp [mvr, rbMoveOf, hact, hstw],
      by simp [σw, mvr, mvw, rbMoveOf, hact, hactw, sysApplyStep, fnUpdate]⟩
  exact ⟨σ₀, ρ ++ [(mvw, false), (mvr, false)], sysApplyStep σw mvr false, hi,
    AbstractExec.append hr ⟨⟨henw, henr, trivial⟩, rfl⟩,
    by simp [sysApplyStep, mvr, rbMoveOf, hact]⟩

/-- Any non-`d0` register value reached from `RBAbstractInit` witnesses `RBCanWrite`. -/
theorem rb_data_ne_d0_canWrite {P : RBProtocol}
    {σ₀ : RBAbstractCfg P.numStates P.dim P.numData}
    (hinit : RBAbstractInit P σ₀)
    {ρ : List (RegMove (RBLoc P.numStates) (RBReg P.dim) (Fin P.numData) × Bool)}
    (hv : sysExecValid (rbAllowed P) σ₀ ρ) {k : Nat} {r : Fin P.dim} {d : Fin P.numData}
    (hd : (sysRunFrom σ₀ ρ).data (k, r) = d) (hne : d ≠ P.d0) :
    RBCanWrite P k r d := by
  refine list_reverse_ind
    (P := fun l => sysExecValid (rbAllowed P) σ₀ l →
      (sysRunFrom σ₀ l).data (k, r) = d → RBCanWrite P k r d)
    ?_ ?_ ρ hv hd
  · intro _ h0
    exact False.elim (hne (h0.symm.trans (hinit.2.2 k r)))
  · intro init e ih hve hde
    obtain ⟨hvi, hstep⟩ := sysExecValid_append.1 hve
    rw [sysRunFrom_append] at hde
    rcases e with ⟨mv, b⟩
    rcases hstep.1 with ⟨⟨δ, hδ, k', hmv, _⟩, hsrc, _⟩
    cases ha : δ.act with
    | read _ _ =>
      have hde' : (sysRunFrom σ₀ init).data (k, r) = d := by
        simpa [sysRunFrom, sysApplyStep, ← hmv, rbMoveOf, ha] using hde
      exact ih hvi hde'
    | inc =>
      have hde' : (sysRunFrom σ₀ init).data (k, r) = d := by
        simpa [sysRunFrom, sysApplyStep, ← hmv, rbMoveOf, ha] using hde
      exact ih hvi hde'
    | write rw vw =>
      simp only [sysRunFrom, sysApplyStep, ← hmv, rbMoveOf, ha, fnUpdate] at hde
      by_cases hkr : (k, r) = (k', rw)
      · simp only [hkr, ↓reduceIte] at hde
        have hkEq : k' = k := (congrArg Prod.fst hkr).symm
        have hrEq : rw = r := (congrArg Prod.snd hkr).symm
        subst hkEq hrEq hde
        exact ⟨σ₀, init, sysRunFrom σ₀ init, δ, hinit, ⟨hvi, rfl⟩, hδ, ha,
          by simpa [← hmv, rbMoveOf, ha] using hsrc⟩
      · simp only [hkr, ↓reduceIte] at hde
        exact ih hvi hde

/-- Backward reachability inversion: any coverable non-initial location `(q, k)` is entered by an
allowed transition `δ ∈ P.trans` at some round `k'` from a coverable `(δ.src, k')`, and any read
transition in `δ` requires `off ≤ k'` and either `d = P.d0` or `RBCanWrite P (k' - off) r d`. -/
theorem rb_coverLoc_inv {P : RBProtocol} {q : Fin P.numStates} {k : Nat}
    (hcov : RBCoverLoc P (q, k)) (hnonInit : 0 < k ∨ P.initState q = false) :
    ∃ δ ∈ P.trans, ∃ k' : Nat, (rbMoveOf δ k').dst = (q, k) ∧ RBCoverLoc P (δ.src, k') ∧
      ∀ off r d, δ.act = .read off r d → off.val ≤ k' ∧ (d = P.d0 ∨ RBCanWrite P (k' - off.val) r d) := by
  obtain ⟨σ₀, ρ, σ, hi, ⟨hv, hrun⟩, hst⟩ := hcov
  subst hrun
  refine list_reverse_ind
    (P := fun l => sysExecValid (rbAllowed P) σ₀ l → (sysRunFrom σ₀ l).st (q, k) = true →
      ∃ δ ∈ P.trans, ∃ k' : Nat, (rbMoveOf δ k').dst = (q, k) ∧ RBCoverLoc P (δ.src, k') ∧
        ∀ off r d, δ.act = .read off r d → off.val ≤ k' ∧ (d = P.d0 ∨ RBCanWrite P (k' - off.val) r d))
    ?_ ?_ ρ hv hst
  · intro _ h0
    rcases hi.2.1 q k h0 with ⟨hk0, hq0⟩
    cases hnonInit with
    | inl hk => omega
    | inr hq => rw [hq] at hq0; cases hq0
  · intro init e ih hve hste
    obtain ⟨hvi, hstep⟩ := sysExecValid_append.1 hve
    rw [sysRunFrom_append] at hste
    rcases e with ⟨mv, b⟩
    by_cases hdst : mv.dst = (q, k)
    · rcases hstep.1 with ⟨⟨δ, hδ, k', hmv, hbd⟩, hsrc, hact⟩
      refine ⟨δ, hδ, k', (congrArg RegMove.dst hmv).trans hdst,
        ⟨σ₀, init, sysRunFrom σ₀ init, hi, ⟨hvi, rfl⟩, ?_⟩, ?_⟩
      · cases ha : δ.act <;> rw [← hmv] at hsrc <;> simpa [rbMoveOf, ha] using hsrc
      · intro off r d ha
        refine ⟨hbd off r d ha, ?_⟩
        by_cases hd0 : d = P.d0
        · exact Or.inl hd0
        · refine Or.inr (rb_data_ne_d0_canWrite hi hvi ?_ hd0)
          rw [← hmv] at hact
          simpa [rbMoveOf, ha] using hact
    · have hprev : (sysRunFrom σ₀ init).st (q, k) = true := by
        simp only [sysRunFrom, sysApplyStep, Ne.symm hdst, ↓reduceIte] at hste
        cases hb : (b && decide ((q, k) = mv.src)) <;> simp [hb] at hste
        exact hste
      exact ih hvi hprev

end UninitMerge

/-! ## Section 2: 3-QBF Valuation Enumeration (`BMSW22 Lemma 25`) -/

section QBF3Enum

/-- Literal `(var, pos)` over `n` Boolean variables (`pos = true` means `x_var`). -/
structure QBFLit (n : Nat) where
  -- Variable index `i ∈ [0, n)`.
  var : Fin n
  -- Polarity (`true` for positive `x_i`, `false` for `¬x_i`).
  pos : Bool
  deriving DecidableEq, Repr

/-- Disjunctive 3-literal clause `l1 ∨ l2 ∨ l3` over `n` Boolean variables. -/
structure QBFClause (n : Nat) where
  -- First literal of the clause.
  l1 : QBFLit n
  -- Second literal of the clause.
  l2 : QBFLit n
  -- Third literal of the clause.
  l3 : QBFLit n
  deriving DecidableEq, Repr

/-- Prenex `3-QBF` instance `∀ x_{2m-1} ∃ x_{2m-2} ... ∀ x_1 ∃ x_0, ψ` (`BMSW22 Section 3.3`). -/
structure QBF3 where
  -- Half the number of variables (`2 * m` variables total, alternating `∃` at even and `∀` at odd).
  m : Nat
  -- Clauses of the inner 3-CNF matrix `ψ`.
  clauses : List (QBFClause (2 * m))
  deriving DecidableEq, Repr

/-- Evaluate a literal under valuation `ν`. -/
def evalQBFLit {n : Nat} (ν : Fin n → Bool) (l : QBFLit n) : Bool :=
  if l.pos then ν l.var else !(ν l.var)

/-- Evaluate a 3-literal clause under valuation `ν`. -/
def evalQBFClause {n : Nat} (ν : Fin n → Bool) (c : QBFClause n) : Bool :=
  evalQBFLit ν c.l1 || evalQBFLit ν c.l2 || evalQBFLit ν c.l3

/-- Evaluate the inner 3-CNF matrix `ψ` under valuation `ν`. -/
def evalQBFMatrix (φ : QBF3) (ν : Fin (2 * φ.m) → Bool) : Bool :=
  φ.clauses.all (evalQBFClause ν)

/-- Pointwise update of variable `i` in valuation `ν` to `b`. -/
def qbfUpd {n : Nat} (ν : Fin n → Bool) (i : Nat) (b : Bool) : Fin n → Bool :=
  fun j => if j.val = i then b else ν j

/-- Evaluate the quantifier prefix over variables `x_0, ..., x_{k-1}` with remaining variables
from `ν` (`∃` for even indices, `∀` for odd indices). -/
def evalQBFPrefix (φ : QBF3) : Nat → (Fin (2 * φ.m) → Bool) → Bool
  | 0, ν => evalQBFMatrix φ ν
  | k + 1, ν =>
    if k % 2 = 0 then
      evalQBFPrefix φ k (qbfUpd ν k false) || evalQBFPrefix φ k (qbfUpd ν k true)
    else
      evalQBFPrefix φ k (qbfUpd ν k false) && evalQBFPrefix φ k (qbfUpd ν k true)

/-- Evaluate validity of prenex `3-QBF` formula `φ`. -/
def evalQBF3 (φ : QBF3) : Bool :=
  evalQBFPrefix φ (2 * φ.m) (fun _ => false)

private theorem evalQBFPrefix_agree (φ : QBF3) (k : Nat) {ν₁ ν₂ : Fin (2 * φ.m) → Bool}
    (h : ∀ j : Fin (2 * φ.m), k ≤ j.val → ν₁ j = ν₂ j) :
    evalQBFPrefix φ k ν₁ = evalQBFPrefix φ k ν₂ := by
  induction k generalizing ν₁ ν₂ with
  | zero =>
    have heq : ν₁ = ν₂ := funext fun j => h j (Nat.zero_le j.val)
    subst heq; rfl
  | succ k ih =>
    have hupd : ∀ b, ∀ j : Fin (2 * φ.m), k ≤ j.val → qbfUpd ν₁ k b j = qbfUpd ν₂ k b j := by
      intro b j hj
      simp only [qbfUpd]
      by_cases hjk : j.val = k
      · simp [hjk]
      · simp [hjk, h j (by omega)]
    simp only [evalQBFPrefix]
    rw [ih (hupd false), ih (hupd true)]

private theorem qbfUpd_self {n : Nat} {ν : Fin n → Bool} {k : Nat} (hk : k < n) {b : Bool}
    (hb : ν ⟨k, hk⟩ = b) : qbfUpd ν k b = ν := by
  funext j
  simp only [qbfUpd]
  by_cases hjk : j.val = k
  · have heq : j = ⟨k, hk⟩ := Fin.ext hjk
    subst heq; simp [hb]
  · simp [hjk]

/-- Enumeration message passed along the `G_i` quantifier chain (`{wait, yes, no}`). -/
inductive ValMsg where
  -- More valuations remain to resolve quantifier `i`.
  | wait
  -- Subformula resolved positively.
  | yes
  -- Subformula resolved negatively.
  | no
  deriving DecidableEq, Repr

/-- Canonical index `{0, 1, 2}` of a `ValMsg`. -/
def ValMsg.toNat : ValMsg → Nat
  | .wait => 0
  | .yes => 1
  | .no => 2

/-- Single variable step of the `next` enumeration operator (`BMSW22 Section 3.3`). -/
def qbfNextBit (i : Nat) (val : Bool) (msg : ValMsg) : Bool × ValMsg :=
  match msg with
  | .wait => (val, .wait)
  | .yes =>
    if i % 2 = 0 then (false, .yes)
    else if val then (false, .yes) else (true, .wait)
  | .no =>
    if i % 2 = 0 then if val then (false, .no) else (true, .wait)
    else (false, .no)

/-- Message `b_j` produced at stage `j ≤ 2 * φ.m` during `qbfNext φ ν`. -/
def qbfNextMsgs (φ : QBF3) (ν : Fin (2 * φ.m) → Bool) : Nat → ValMsg
  | 0 => if evalQBFMatrix φ ν then .yes else .no
  | j + 1 => if h : j < 2 * φ.m then (qbfNextBit j (ν ⟨j, h⟩) (qbfNextMsgs φ ν j)).2 else .wait

/-- Next valuation operator `next(ν)` (`BMSW22 Section 3.3`). -/
def qbfNext (φ : QBF3) (ν : Fin (2 * φ.m) → Bool) : Fin (2 * φ.m) → Bool :=
  fun i => (qbfNextBit i.val (ν i) (qbfNextMsgs φ ν i.val)).1

private theorem qbfNextMsgs_wait_add (φ : QBF3) (ν : Fin (2 * φ.m) → Bool) (k d : Nat)
    (hw : qbfNextMsgs φ ν k = .wait) : qbfNextMsgs φ ν (k + d) = .wait := by
  induction d with
  | zero => exact hw
  | succ d ih =>
    rw [← Nat.add_assoc]
    simp only [qbfNextMsgs]
    split
    · rw [ih]; rfl
    · rfl

private theorem qbfNext_ge_of_wait (φ : QBF3) (ν : Fin (2 * φ.m) → Bool) {k : Nat}
    (hw : qbfNextMsgs φ ν k = .wait) {j : Fin (2 * φ.m)} (hj : k ≤ j.val) :
    qbfNext φ ν j = ν j := by
  have hd : j.val = k + (j.val - k) := by omega
  have hwj : qbfNextMsgs φ ν j.val = .wait := by rw [hd]; exact qbfNextMsgs_wait_add φ ν k _ hw
  simp [qbfNext, hwj, qbfNextBit]

private theorem qbfNextBit_fst_false_of_snd_ne_wait {i : Nat} {val : Bool} {msg : ValMsg}
    (hne : (qbfNextBit i val msg).2 ≠ .wait) : (qbfNextBit i val msg).1 = false := by
  cases msg with
  | wait => simp [qbfNextBit] at hne
  | yes =>
    by_cases hev : i % 2 = 0
    · simp [qbfNextBit, hev]
    · cases val <;> simp [qbfNextBit, hev] at hne ⊢
  | no =>
    by_cases hev : i % 2 = 0
    · cases val <;> simp [qbfNextBit, hev] at hne ⊢
    · simp [qbfNextBit, hev]

private theorem qbfNext_lt_false_of_ne_wait (φ : QBF3) (ν : Fin (2 * φ.m) → Bool) {k : Nat}
    (hne : qbfNextMsgs φ ν k ≠ .wait) {j : Fin (2 * φ.m)} (hj : j.val < k) :
    qbfNext φ ν j = false := by
  have hwj1 : qbfNextMsgs φ ν (j.val + 1) ≠ .wait := by
    intro hw
    have hd : k = (j.val + 1) + (k - (j.val + 1)) := by omega
    exact hne (hd ▸ qbfNextMsgs_wait_add φ ν (j.val + 1) (k - (j.val + 1)) hw)
  have hjlt : j.val < 2 * φ.m := j.isLt
  have hbit : (qbfNextBit j.val (ν j) (qbfNextMsgs φ ν j.val)).2 ≠ .wait := by
    simpa [qbfNextMsgs, hjlt] using hwj1
  exact qbfNextBit_fst_false_of_snd_ne_wait hbit

private theorem repeat_add_fn {α : Type} (f : α → α) (a b : Nat) (x : α) :
    Nat.repeat f (a + b) x = Nat.repeat f b (Nat.repeat f a x) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc]; simp only [Nat.repeat]; rw [ih]

private theorem qbfNext_prefix_spec (φ : QBF3) (k : Nat) (hk : k ≤ 2 * φ.m) :
    ∀ ν : Fin (2 * φ.m) → Bool, (∀ j : Fin (2 * φ.m), j.val < k → ν j = false) →
      ∃ t < 2 ^ k,
        (∀ r < t, qbfNextMsgs φ (Nat.repeat (qbfNext φ) r ν) k = .wait) ∧
        (∀ j : Fin (2 * φ.m), k ≤ j.val → Nat.repeat (qbfNext φ) t ν j = ν j) ∧
        qbfNextMsgs φ (Nat.repeat (qbfNext φ) t ν) k =
          if evalQBFPrefix φ k ν then .yes else .no := by
  induction k with
  | zero =>
    intro ν _
    exact ⟨0, Nat.one_pos, fun _ hr => by omega, fun _ _ => rfl, rfl⟩
  | succ k ih =>
    intro ν hzero
    obtain ⟨t1, ht1lt, ht1wait, ht1ge, ht1msg⟩ :=
      ih (by omega) ν (fun j hj => hzero j (by omega))
    let ν1 := Nat.repeat (qbfNext φ) t1 ν
    have hklt : k < 2 * φ.m := hk
    have hνk0 : ν ⟨k, hklt⟩ = false := hzero ⟨k, hklt⟩ (Nat.lt_succ_self k)
    have hν1k0 : ν1 ⟨k, hklt⟩ = false := (ht1ge ⟨k, hklt⟩ (Nat.le_refl k)).trans hνk0
    have ht1msg' : qbfNextMsgs φ ν1 k = if evalQBFPrefix φ k ν then .yes else .no := ht1msg
    have hwaitUp : ∀ r < t1, qbfNextMsgs φ (Nat.repeat (qbfNext φ) r ν) (k + 1) = .wait := by
      intro r hr
      exact qbfNextMsgs_wait_add φ _ k 1 (ht1wait r hr)
    have hpreEq : evalQBFPrefix φ k (qbfUpd ν k false) = evalQBFPrefix φ k ν := by
      rw [qbfUpd_self hklt hνk0]
    have hnextMsgEq : qbfNextMsgs φ ν1 (k + 1) =
        (qbfNextBit k false (if evalQBFPrefix φ k ν then .yes else .no)).2 := by
      change (if h : k < 2 * φ.m then (qbfNextBit k (ν1 ⟨k, h⟩) (qbfNextMsgs φ ν1 k)).2 else .wait) = _
      simp only [hklt, ↓reduceDIte, hν1k0, ht1msg']
    by_cases hresolve : (k % 2 = 0 ∧ evalQBFPrefix φ k ν = true) ∨
        (k % 2 ≠ 0 ∧ evalQBFPrefix φ k ν = false)
    · refine ⟨t1, Nat.lt_of_lt_of_le ht1lt (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_succ k)),
        hwaitUp, fun j hj => ht1ge j (by omega), ?_⟩
      rcases hresolve with ⟨hev, ht⟩ | ⟨hod, hf⟩
      · simp only [evalQBFPrefix, hev, ↓reduceIte, hpreEq, ht, Bool.true_or]
        simpa [hev, ht, qbfNextBit] using hnextMsgEq
      · simp only [evalQBFPrefix, hod, ↓reduceIte, hpreEq, hf, Bool.false_and]
        simpa [hod, hf, qbfNextBit] using hnextMsgEq
    · have hcase2 : (k % 2 = 0 ∧ evalQBFPrefix φ k ν = false) ∨
          (k % 2 ≠ 0 ∧ evalQBFPrefix φ k ν = true) := by
        by_cases hev : k % 2 = 0 <;> cases hp : evalQBFPrefix φ k ν <;> simp_all
      have hν1wait : qbfNextMsgs φ ν1 (k + 1) = .wait := by
        rcases hcase2 with ⟨hev, hf⟩ | ⟨hod, ht⟩
        · simpa [hev, hf, qbfNextBit] using hnextMsgEq
        · simpa [hod, ht, qbfNextBit] using hnextMsgEq
      have hν1ne : qbfNextMsgs φ ν1 k ≠ .wait := by
        rw [ht1msg']; cases evalQBFPrefix φ k ν <;> decide
      let ν2 := qbfNext φ ν1
      have hν2Eq : ν2 = qbfUpd ν k true := by
        funext j
        simp only [qbfUpd]
        by_cases hjk : j.val = k
        · have hjEq : j = ⟨k, hklt⟩ := Fin.ext hjk
          subst hjEq
          rcases hcase2 with ⟨hev, hf⟩ | ⟨hod, ht⟩
          · simp [ν2, qbfNext, ht1msg', hν1k0, hev, hf, qbfNextBit]
          · simp [ν2, qbfNext, ht1msg', hν1k0, hod, ht, qbfNextBit]
        · by_cases hlt : j.val < k
          · simp only [hjk, ↓reduceIte]
            exact qbfNext_lt_false_of_ne_wait φ ν1 hν1ne hlt |>.trans (hzero j (by omega)).symm
          · have hge : k + 1 ≤ j.val := by omega
            simp only [hjk, ↓reduceIte]
            exact (qbfNext_ge_of_wait φ ν1 hν1wait hge).trans (ht1ge j (by omega))
      obtain ⟨t2, ht2lt, ht2wait, ht2ge, ht2msg⟩ := ih (by omega) ν2 (fun j hj => by
        rw [hν2Eq]; simp [qbfUpd, show j.val ≠ k by omega, hzero j (by omega)])
      refine ⟨t1 + 1 + t2, by rw [Nat.pow_succ]; omega, fun r hr => ?_, fun j hj => ?_, ?_⟩
      · by_cases hr1 : r < t1
        · exact hwaitUp r hr1
        · by_cases hreq : r = t1
          · subst hreq; exact hν1wait
          · have hd : r = t1 + 1 + (r - (t1 + 1)) := by omega
            rw [hd, repeat_add_fn (qbfNext φ) (t1 + 1) _ ν, repeat_add_fn (qbfNext φ) t1 1 ν]
            exact qbfNextMsgs_wait_add φ _ k 1 (ht2wait (r - (t1 + 1)) (by omega))
      · rw [repeat_add_fn (qbfNext φ) (t1 + 1) t2 ν, repeat_add_fn (qbfNext φ) t1 1 ν]
        exact (ht2ge j (by omega)).trans (by rw [hν2Eq]; simp [qbfUpd, show j.val ≠ k by omega])
      · rw [repeat_add_fn (qbfNext φ) (t1 + 1) t2 ν, repeat_add_fn (qbfNext φ) t1 1 ν]
        rw [show Nat.repeat (qbfNext φ) 1 (Nat.repeat (qbfNext φ) t1 ν) = ν2 from rfl]
        let νf := Nat.repeat (qbfNext φ) t2 ν2
        have ht2msg' : qbfNextMsgs φ νf k = if evalQBFPrefix φ k ν2 then .yes else .no := ht2msg
        have hνfk : νf ⟨k, hklt⟩ = true := by
          change Nat.repeat (qbfNext φ) t2 ν2 ⟨k, hklt⟩ = true
          rw [ht2ge ⟨k, hklt⟩ (Nat.le_refl k), hν2Eq]
          simp [qbfUpd]
        have hmsgf : qbfNextMsgs φ νf (k + 1) =
            (qbfNextBit k true (if evalQBFPrefix φ k ν2 then .yes else .no)).2 := by
          change (if h : k < 2 * φ.m then (qbfNextBit k (νf ⟨k, h⟩) (qbfNextMsgs φ νf k)).2 else .wait) = _
          simp only [hklt, ↓reduceDIte, hνfk, ht2msg']
        change qbfNextMsgs φ νf (k + 1) = _
        rw [hmsgf, hν2Eq]
        rcases hcase2 with ⟨hev, hf⟩ | ⟨hod, ht⟩
        · simp only [evalQBFPrefix, hev, ↓reduceIte, hpreEq, hf, Bool.false_or]
          cases evalQBFPrefix φ k (qbfUpd ν k true) <;> simp [hev, qbfNextBit]
        · simp only [evalQBFPrefix, hod, ↓reduceIte, hpreEq, ht, Bool.true_and]
          cases evalQBFPrefix φ k (qbfUpd ν k true) <;> simp [hod, qbfNextBit]

private theorem repeat_periodic_of_eq {α : Type} {f : α → α} {p : Nat} {x : α}
    (hper : Nat.repeat f p x = x) (n : Nat) :
    Nat.repeat f n x = Nat.repeat f (n % p) x := by
  have hmul : ∀ q, Nat.repeat f (p * q) x = x := by
    intro q; induction q with
    | zero => rfl
    | succ q ih => rw [Nat.mul_succ, repeat_add_fn, ih, hper]
  have h1 := repeat_add_fn f (p * (n / p)) (n % p) x
  rw [Nat.div_add_mod n p, hmul] at h1
  exact h1

/-- **3-QBF Enumeration Exactness (`BMSW22 Lemma 25`).**
Iterating `qbfNext φ` from the all-false valuation `ν₀` reaches a non-`wait` message `b_{2m}` in
fewer than `2 ^ (2 * φ.m)` steps equal to `.yes` iff `evalQBF3 φ = true` (and `.no` iff `false`),
and across all iterations `k` produces `.yes` iff `evalQBF3 φ = true`. -/
theorem bmsw22_lemma_25 (φ : QBF3) :
    let ν₀ : Fin (2 * φ.m) → Bool := fun _ => false
    (∃ t < 2 ^ (2 * φ.m),
      (∀ r < t, qbfNextMsgs φ (Nat.repeat (qbfNext φ) r ν₀) (2 * φ.m) = .wait) ∧
      qbfNextMsgs φ (Nat.repeat (qbfNext φ) t ν₀) (2 * φ.m) =
        if evalQBF3 φ then .yes else .no) ∧
    ((∃ k : Nat, qbfNextMsgs φ (Nat.repeat (qbfNext φ) k ν₀) (2 * φ.m) = .yes) ↔
      evalQBF3 φ = true) ∧
    ((∃ k : Nat, qbfNextMsgs φ (Nat.repeat (qbfNext φ) k ν₀) (2 * φ.m) = .no) ↔
      evalQBF3 φ = false) := by
  intro ν₀
  obtain ⟨t, htlt, hwait, _, hmsg⟩ :=
    qbfNext_prefix_spec φ (2 * φ.m) (Nat.le_refl _) ν₀ (fun _ _ => rfl)
  have hper : Nat.repeat (qbfNext φ) (t + 1) ν₀ = ν₀ := by
    rw [repeat_add_fn (qbfNext φ) t 1 ν₀]
    funext j
    have hne : qbfNextMsgs φ (Nat.repeat (qbfNext φ) t ν₀) (2 * φ.m) ≠ .wait := by
      rw [hmsg]; cases evalQBFPrefix φ (2 * φ.m) ν₀ <;> decide
    exact qbfNext_lt_false_of_ne_wait φ _ hne j.isLt
  have hmsg' : qbfNextMsgs φ (Nat.repeat (qbfNext φ) t ν₀) (2 * φ.m) =
      if evalQBF3 φ then .yes else .no := hmsg
  have hper' : ∀ target : ValMsg, target ≠ .wait →
      ((∃ k : Nat, qbfNextMsgs φ (Nat.repeat (qbfNext φ) k ν₀) (2 * φ.m) = target) ↔
        (if evalQBF3 φ then ValMsg.yes else ValMsg.no) = target) := by
    intro target hne
    refine ⟨?_, fun ht => ⟨t, hmsg'.trans ht⟩⟩
    rintro ⟨k, hk⟩
    rw [repeat_periodic_of_eq hper k] at hk
    have hmod : k % (t + 1) ≤ t := Nat.le_of_lt_succ (Nat.mod_lt k (Nat.succ_pos t))
    by_cases hlt : k % (t + 1) < t
    · rw [hwait _ hlt] at hk; exact False.elim (hne hk.symm)
    · rw [show k % (t + 1) = t by omega, hmsg'] at hk; exact hk
  refine ⟨⟨t, htlt, hwait, hmsg'⟩,
    (hper' .yes (by decide)).trans (by cases evalQBF3 φ <;> decide),
    (hper' .no (by decide)).trans (by cases evalQBF3 φ <;> decide)⟩

end QBF3Enum

/-! ## Section 3: Repaired `pQBF` Reduction, `Proposition 19`, & `Theorem 20` -/

section PQBFReduction

/-- Convert a Boolean bit to `0` (`false`) or `1` (`true`). -/
def boolBit : Bool → Nat
  | false => 0
  | true => 1

/-- Alphabet size `1 + 2 * (2 * m) + 3 * (2 * m + 1) = 4 + 5 * (2 * m)` of `pQBF φ`. -/
def pQBFNumData (φ : QBF3) : Nat :=
  4 + 5 * (2 * φ.m)

/-- Number of control states `3 * p + 6 + 12 * (2 * m)` of `pQBF φ`. -/
def pQBFNumStates (φ : QBF3) : Nat :=
  3 * φ.clauses.length + 6 + 12 * (2 * φ.m)

/-- Distinguished initial blank register symbol `d_0` of `pQBF φ`. -/
def pQBF_d0 (φ : QBF3) : Fin (pQBFNumData φ) :=
  ⟨0, by unfold pQBFNumData; omega⟩

/-- Data symbol representing literal `x_i` (`val = true`) or `¬x_i` (`val = false`). -/
def pQBF_litSym (φ : QBF3) (i : Fin (2 * φ.m)) (val : Bool) : Fin (pQBFNumData φ) :=
  ⟨1 + 2 * i.val + boolBit val, by
    have := i.isLt; unfold pQBFNumData; cases val <;> simp [boolBit] <;> omega⟩

/-- Data symbol representing message `(msg)_j` (`wait_j, yes_j, no_j`) for `j ≤ 2 * φ.m`. -/
def pQBF_msgSym (φ : QBF3) (j : Fin (2 * φ.m + 1)) (msg : ValMsg) : Fin (pQBFNumData φ) :=
  ⟨1 + 2 * (2 * φ.m) + 3 * j.val + msg.toNat, by
    have := j.isLt; unfold pQBFNumData; cases msg <;> simp [ValMsg.toNat] <;> omega⟩

/-- Data symbol for a literal `l`. -/
def pQBF_litOf (φ : QBF3) (l : QBFLit (2 * φ.m)) : Fin (pQBFNumData φ) :=
  pQBF_litSym φ l.var l.pos

/-- Data symbol for the negation of literal `l`. -/
def pQBF_negLitOf (φ : QBF3) (l : QBFLit (2 * φ.m)) : Fin (pQBFNumData φ) :=
  pQBF_litSym φ l.var (!l.pos)

private theorem pQBF_litSym_ne_d0 (φ : QBF3) (i : Fin (2 * φ.m)) (val : Bool) :
    pQBF_litSym φ i val ≠ pQBF_d0 φ := by
  intro h; have := congrArg Fin.val h; cases val <;> simp [pQBF_litSym, pQBF_d0, boolBit] at this

private theorem pQBF_msgSym_ne_d0 (φ : QBF3) (j : Fin (2 * φ.m + 1)) (msg : ValMsg) :
    pQBF_msgSym φ j msg ≠ pQBF_d0 φ := by
  intro h; have := congrArg Fin.val h; simp [pQBF_msgSym, pQBF_d0] at this

/-- Literal symbols and message symbols of `pQBF` occupy disjoint `Fin` ranges. -/
theorem pQBF_litSym_ne_msgSym (φ : QBF3) (i : Fin (2 * φ.m)) (val : Bool)
    (j : Fin (2 * φ.m + 1)) (msg : ValMsg) :
    pQBF_litSym φ i val ≠ pQBF_msgSym φ j msg := by
  intro h; have hv := congrArg Fin.val h
  simp only [pQBF_litSym, pQBF_msgSym] at hv
  have := i.isLt; cases val <;> cases msg <;> simp [boolBit, ValMsg.toNat] at hv <;> omega

/-- Injectivity of literal symbol encoding `pQBF_litSym`. -/
theorem pQBF_litSym_inj (φ : QBF3) {i₁ i₂ : Fin (2 * φ.m)} {v₁ v₂ : Bool}
    (h : pQBF_litSym φ i₁ v₁ = pQBF_litSym φ i₂ v₂) : i₁ = i₂ ∧ v₁ = v₂ := by
  have hv := congrArg Fin.val h; simp only [pQBF_litSym] at hv
  cases v₁ <;> cases v₂ <;> simp [boolBit] at hv <;> first | exact ⟨Fin.ext (by omega), rfl⟩ | omega

/-- Injectivity of message symbol encoding `pQBF_msgSym`. -/
theorem pQBF_msgSym_inj (φ : QBF3) {j₁ j₂ : Fin (2 * φ.m + 1)} {m₁ m₂ : ValMsg}
    (h : pQBF_msgSym φ j₁ m₁ = pQBF_msgSym φ j₂ m₂) : j₁ = j₂ ∧ m₁ = m₂ := by
  have hv := congrArg Fin.val h; simp only [pQBF_msgSym] at hv
  cases m₁ <;> cases m₂ <;> simp [ValMsg.toNat] at hv <;> first | exact ⟨Fin.ext (by omega), rfl⟩ | omega

/-- Clause-checker chain state `q_j` (`j = 0` is `q_ψ`, `j = p` is `q_yes`). -/
def pQBF_qClause (φ : QBF3) (j : Fin (φ.clauses.length + 1)) : Fin (pQBFNumStates φ) :=
  ⟨j.val, by have := j.isLt; unfold pQBFNumStates; omega⟩

/-- Entry state `q_ψ` of `P_check(ψ)`. -/
def pQBF_qpsi (φ : QBF3) : Fin (pQBFNumStates φ) :=
  pQBF_qClause φ ⟨0, Nat.zero_lt_succ _⟩

/-- Positive exit state `q_yes` of `P_check(ψ)`. -/
def pQBF_qyes (φ : QBF3) : Fin (pQBFNumStates φ) :=
  pQBF_qClause φ ⟨φ.clauses.length, Nat.lt_succ_self _⟩

/-- First negative-witness state after reading `¬a_j`. -/
def pQBF_qNo1 (φ : QBF3) (j : Fin φ.clauses.length) : Fin (pQBFNumStates φ) :=
  ⟨φ.clauses.length + 1 + j.val, by have := j.isLt; unfold pQBFNumStates; omega⟩

/-- Second negative-witness state after reading `¬a_j, ¬b_j`. -/
def pQBF_qNo2 (φ : QBF3) (j : Fin φ.clauses.length) : Fin (pQBFNumStates φ) :=
  ⟨2 * φ.clauses.length + 1 + j.val, by have := j.isLt; unfold pQBFNumStates; omega⟩

/-- Negative exit state `q_no` of `P_check(ψ)`. -/
def pQBF_qno (φ : QBF3) : Fin (pQBFNumStates φ) :=
  ⟨3 * φ.clauses.length + 1, by unfold pQBFNumStates; omega⟩

/-- Post-increment state following `q_yes` that writes `yes_0`. -/
def pQBF_qYesInc (φ : QBF3) : Fin (pQBFNumStates φ) :=
  ⟨3 * φ.clauses.length + 2, by unfold pQBFNumStates; omega⟩

/-- Post-increment state following `q_no` that writes `no_0`. -/
def pQBF_qNoInc (φ : QBF3) : Fin (pQBFNumStates φ) :=
  ⟨3 * φ.clauses.length + 3, by unfold pQBFNumStates; omega⟩

/-- Interrogator state `q_int` ticking across rounds to detect `yes_{2m}`. -/
def pQBF_qint (φ : QBF3) : Fin (pQBFNumStates φ) :=
  ⟨3 * φ.clauses.length + 4, by unfold pQBFNumStates; omega⟩

/-- Target error state `q_err` covered iff `φ` is valid. -/
def pQBF_qerr (φ : QBF3) : Fin (pQBFNumStates φ) :=
  ⟨3 * φ.clauses.length + 5, by unfold pQBFNumStates; omega⟩

/-- Gadget start state `q_{val, i}` for variable `x_i`. -/
def pQBF_gStart (φ : QBF3) (i : Fin (2 * φ.m)) (val : Bool) : Fin (pQBFNumStates φ) :=
  ⟨3 * φ.clauses.length + 6 + 12 * i.val + 6 * boolBit val, by
    have := i.isLt; unfold pQBFNumStates; cases val <;> simp [boolBit] <;> omega⟩

/-- Gadget state right after writing `litSym i val` at the current round. -/
def pQBF_gWrote (φ : QBF3) (i : Fin (2 * φ.m)) (val : Bool) : Fin (pQBFNumStates φ) :=
  ⟨3 * φ.clauses.length + 6 + 12 * i.val + 6 * boolBit val + 1, by
    have := i.isLt; unfold pQBFNumStates; cases val <;> simp [boolBit] <;> omega⟩

/-- Gadget state at the next round ready to read `msgSym i msg`. -/
def pQBF_gReady (φ : QBF3) (i : Fin (2 * φ.m)) (val : Bool) : Fin (pQBFNumStates φ) :=
  ⟨3 * φ.clauses.length + 6 + 12 * i.val + 6 * boolBit val + 2, by
    have := i.isLt; unfold pQBFNumStates; cases val <;> simp [boolBit] <;> omega⟩

/-- Gadget state after reading `msgSym i msg`, about to write `msgSym (i+1) nextMsg`. -/
def pQBF_gRead (φ : QBF3) (i : Fin (2 * φ.m)) (val : Bool) (msg : ValMsg) :
    Fin (pQBFNumStates φ) :=
  ⟨3 * φ.clauses.length + 6 + 12 * i.val + 6 * boolBit val + 3 + msg.toNat, by
    have := i.isLt; unfold pQBFNumStates
    cases val <;> cases msg <;> simp [boolBit, ValMsg.toNat] <;> omega⟩

/-- Clause-checker transitions for clause index `j`. -/
def pQBFClauseTrans (φ : QBF3) (j : Fin φ.clauses.length) :
    List (RBTransition (pQBFNumStates φ) 1 (pQBFNumData φ) 0) :=
  let c := φ.clauses[j]
  let qj := pQBF_qClause φ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
  let qj1 := pQBF_qClause φ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
  [ ⟨qj, .read ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ (pQBF_litOf φ c.l1), qj1⟩,
    ⟨qj, .read ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ (pQBF_litOf φ c.l2), qj1⟩,
    ⟨qj, .read ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ (pQBF_litOf φ c.l3), qj1⟩,
    ⟨qj, .read ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ (pQBF_negLitOf φ c.l1), pQBF_qNo1 φ j⟩,
    ⟨pQBF_qNo1 φ j, .read ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ (pQBF_negLitOf φ c.l2), pQBF_qNo2 φ j⟩,
    ⟨pQBF_qNo2 φ j, .read ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ (pQBF_negLitOf φ c.l3), pQBF_qno φ⟩ ]

/-- Fixed feedback and interrogator transitions of `pQBF φ`. -/
def pQBFFixedTrans (φ : QBF3) :
    List (RBTransition (pQBFNumStates φ) 1 (pQBFNumData φ) 0) :=
  let j0 : Fin (2 * φ.m + 1) := ⟨0, Nat.zero_lt_succ _⟩
  let jn : Fin (2 * φ.m + 1) := ⟨2 * φ.m, Nat.lt_succ_self _⟩
  [ ⟨pQBF_qyes φ, .inc, pQBF_qYesInc φ⟩,
    ⟨pQBF_qYesInc φ, .write ⟨0, Nat.zero_lt_one⟩ (pQBF_msgSym φ j0 .yes), pQBF_qpsi φ⟩,
    ⟨pQBF_qno φ, .inc, pQBF_qNoInc φ⟩,
    ⟨pQBF_qNoInc φ, .write ⟨0, Nat.zero_lt_one⟩ (pQBF_msgSym φ j0 .no), pQBF_qpsi φ⟩,
    ⟨pQBF_qint φ, .inc, pQBF_qint φ⟩,
    ⟨pQBF_qint φ, .read ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ (pQBF_msgSym φ jn .yes), pQBF_qerr φ⟩ ]

/-- Repaired `Figure 7` gadget transitions for variable `i` and state bit `val`.
Fixes all six inverted `write(x_i)` / `write(¬x_i)` labels of `BMSW22 Figure 7b` by uniformly
writing `pQBF_litSym φ i val` from `pQBF_gStart φ i val` for both even and odd `i`. -/
def pQBFGadgetTrans (φ : QBF3) (i : Fin (2 * φ.m)) (val : Bool) :
    List (RBTransition (pQBFNumStates φ) 1 (pQBFNumData φ) 0) :=
  let ji : Fin (2 * φ.m + 1) := ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
  let ji1 : Fin (2 * φ.m + 1) := ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
  let msgStep : ValMsg → List (RBTransition (pQBFNumStates φ) 1 (pQBFNumData φ) 0) :=
    fun msg =>
      let res := qbfNextBit i.val val msg
      [ ⟨pQBF_gReady φ i val, .read ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ (pQBF_msgSym φ ji msg),
          pQBF_gRead φ i val msg⟩,
        ⟨pQBF_gRead φ i val msg, .write ⟨0, Nat.zero_lt_one⟩ (pQBF_msgSym φ ji1 res.2),
          pQBF_gStart φ i res.1⟩ ]
  [ ⟨pQBF_gStart φ i val, .write ⟨0, Nat.zero_lt_one⟩ (pQBF_litSym φ i val), pQBF_gWrote φ i val⟩,
    ⟨pQBF_gWrote φ i val, .inc, pQBF_gReady φ i val⟩ ] ++
    msgStep .wait ++ msgStep .yes ++ msgStep .no

/-- Complete transition list of `pQBF φ`. -/
def pQBFTrans (φ : QBF3) : List (RBTransition (pQBFNumStates φ) 1 (pQBFNumData φ) 0) :=
  (List.finRange φ.clauses.length).flatMap (pQBFClauseTrans φ) ++
  pQBFFixedTrans φ ++
  (finBoolList (2 * φ.m)).flatMap (fun iv => pQBFGadgetTrans φ iv.1 iv.2)

/-- Initial state indicator `Q_0 = {q_ψ, q_int} ∪ {q_{false, i} | i < 2m}` of `pQBF φ`. -/
def pQBFInitState (φ : QBF3) (q : Fin (pQBFNumStates φ)) : Bool :=
  decide (q = pQBF_qpsi φ) || decide (q = pQBF_qint φ) ||
    (List.finRange (2 * φ.m)).any (fun i => decide (q = pQBF_gStart φ i false))

/-- Repaired uninitialized `v = 0, dim = 1` round-based reduction protocol `pQBF φ`
(`BMSW22 Section 3.3`, `Waldburger23 Proposition 19`). -/
def pQBF (φ : QBF3) : RBProtocol where
  numStates := pQBFNumStates φ
  dim := 1
  numData := pQBFNumData φ
  v := 0
  d0 := pQBF_d0 φ
  initState := pQBFInitState φ
  trans := pQBFTrans φ

/-- `(pQBF φ)` has visibility `v = 0` and single register per round `dim = 1`. -/
theorem pQBF_params (φ : QBF3) : (pQBF φ).v = 0 ∧ (pQBF φ).dim = 1 :=
  ⟨rfl, rfl⟩

/-- `(pQBF φ)` is strictly uninitialized (no transition ever reads `d_0`). -/
theorem pQBF_uninit (φ : QBF3) : (pQBF φ).Uninitialized := by
  have hcore : ∀ (δ : RBTransition (pQBFNumStates φ) 1 (pQBFNumData φ) 0),
      δ ∈ pQBFTrans φ → ∀ off r, δ.act ≠ .read off r (pQBF_d0 φ) := by
    intro δ hδ off r hact
    dsimp only [pQBFTrans] at hδ
    rcases List.mem_append.1 hδ with h1 | hgad
    · rcases List.mem_append.1 h1 with hcl | hfix
      · obtain ⟨j, _, hj⟩ := List.mem_flatMap.1 hcl
        simp only [pQBFClauseTrans, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
          · injection hact with _ _ hsym; exact absurd hsym (pQBF_litSym_ne_d0 φ _ _)
      · simp only [pQBFFixedTrans, List.mem_cons, List.not_mem_nil, or_false] at hfix
        rcases hfix with rfl | rfl | rfl | rfl | rfl | rfl
        · cases hact
        · cases hact
        · cases hact
        · cases hact
        · cases hact
        · injection hact with _ _ hsym; exact absurd hsym (pQBF_msgSym_ne_d0 φ _ _)
    · obtain ⟨⟨i, val⟩, _, hiv⟩ := List.mem_flatMap.1 hgad
      simp only [pQBFGadgetTrans, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hiv
      rcases hiv with (((h | h) | h) | h)
      · rcases h with rfl | rfl <;> cases hact
      all_goals
        rcases h with rfl | rfl
        · injection hact with _ _ hsym; exact absurd hsym (pQBF_msgSym_ne_d0 φ _ _)
        · cases hact
  exact fun δ hδ => hcore δ hδ

/-- `(pQBF φ)` is well-formed (no transition ever writes `d_0`). -/
theorem pQBF_wf (φ : QBF3) : (pQBF φ).WellFormed := by
  have hcore : ∀ (δ : RBTransition (pQBFNumStates φ) 1 (pQBFNumData φ) 0),
      δ ∈ pQBFTrans φ → ∀ r d, δ.act = .write r d → d ≠ pQBF_d0 φ := by
    intro δ hδ r d hact
    dsimp only [pQBFTrans] at hδ
    rcases List.mem_append.1 hδ with h1 | hgad
    · rcases List.mem_append.1 h1 with hcl | hfix
      · obtain ⟨j, _, hj⟩ := List.mem_flatMap.1 hcl
        simp only [pQBFClauseTrans, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> cases hact
      · simp only [pQBFFixedTrans, List.mem_cons, List.not_mem_nil, or_false] at hfix
        rcases hfix with rfl | rfl | rfl | rfl | rfl | rfl <;> try cases hact
        all_goals exact pQBF_msgSym_ne_d0 φ _ _
    · obtain ⟨⟨i, val⟩, _, hiv⟩ := List.mem_flatMap.1 hgad
      simp only [pQBFGadgetTrans, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hiv
      rcases hiv with (((h | h) | h) | h)
      · rcases h with rfl | rfl <;> try cases hact
        exact pQBF_litSym_ne_d0 φ _ _
      all_goals
        rcases h with rfl | rfl <;> try cases hact
        exact pQBF_msgSym_ne_d0 φ _ _
  exact fun δ hδ => hcore δ hδ

private theorem list_sum_replicate_nat (k c : Nat) : (List.replicate k c).sum = k * c := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate, ih, Nat.succ_mul, Nat.add_comm]

/-- Linear protocol-size bound `(pQBF φ).size ≤ 9 * |clauses| + 70 * m + 17`. -/
theorem pQBF_size_le (φ : QBF3) :
    (pQBF φ).size ≤ 9 * φ.clauses.length + 70 * φ.m + 17 := by
  have hcl : ((List.finRange φ.clauses.length).flatMap (pQBFClauseTrans φ)).length =
      6 * φ.clauses.length := by
    rw [List.length_flatMap]
    have hmap : ((List.finRange φ.clauses.length).map (fun j => (pQBFClauseTrans φ j).length)) =
        List.replicate φ.clauses.length 6 := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2; simp [pQBFClauseTrans]
    rw [hmap, list_sum_replicate_nat, Nat.mul_comm]
  have hgad : ((finBoolList (2 * φ.m)).flatMap (fun iv => pQBFGadgetTrans φ iv.1 iv.2)).length =
      32 * φ.m := by
    rw [List.length_flatMap]
    have hmap : ((finBoolList (2 * φ.m)).map (fun iv => (pQBFGadgetTrans φ iv.1 iv.2).length)) =
        List.replicate (2 * (2 * φ.m)) 8 := by
      apply List.ext_getElem
      · simp [length_finBoolList]
      · intro i hi1 hi2; simp [pQBFGadgetTrans]
    rw [hmap, list_sum_replicate_nat]; omega
  dsimp only [RBProtocol.size, pQBF, pQBFTrans]
  simp only [List.length_append, hcl, hgad]
  have hfix : (pQBFFixedTrans φ).length = 6 := rfl
  rw [hfix]
  unfold pQBFNumStates pQBFNumData
  omega

private theorem pQBF_initCfg_valid (φ : QBF3) :
    RBAbstractInit (pQBF φ)
      ⟨fun loc => if loc.2 = 0 then pQBFInitState φ loc.1 else false, fun _ => pQBF_d0 φ⟩ := by
  refine ⟨⟨(pQBF_qpsi φ, 0), ?_⟩, fun q k hq => ?_, fun _ _ => rfl⟩
  · simp [pQBFInitState]
  · simp only at hq
    cases hk : k with
    | zero => exact ⟨rfl, by dsimp only [pQBF]; simpa [hk] using hq⟩
    | succ _ => simp [hk] at hq

/-- Round-`0` coverability of `q_ψ`. -/
theorem pQBF_qpsi_init_cover (φ : QBF3) : RBCoverLoc (pQBF φ) (pQBF_qpsi φ, 0) :=
  ⟨_, [], _, pQBF_initCfg_valid φ, ⟨trivial, rfl⟩, by simp [sysRunFrom, pQBFInitState]⟩

/-- Round-`0` coverability of `q_int`. -/
theorem pQBF_qint_init_cover (φ : QBF3) : RBCoverLoc (pQBF φ) (pQBF_qint φ, 0) :=
  ⟨_, [], _, pQBF_initCfg_valid φ, ⟨trivial, rfl⟩, by simp [sysRunFrom, pQBFInitState]⟩

/-- Round-`0` coverability of every gadget initial state `q_{false, i}`. -/
theorem pQBF_gStart_false_init_cover (φ : QBF3) (i : Fin (2 * φ.m)) :
    RBCoverLoc (pQBF φ) (pQBF_gStart φ i false, 0) :=
  ⟨_, [], _, pQBF_initCfg_valid φ, ⟨trivial, rfl⟩, by
    simp [sysRunFrom, pQBFInitState]; exact Or.inr ⟨i, rfl⟩⟩

/-- Characterizes states satisfying `pQBFInitState φ q = true`. -/
theorem pQBF_initState_val (φ : QBF3) {q : Fin (pQBFNumStates φ)}
    (hq : pQBFInitState φ q = true) :
    q = pQBF_qpsi φ ∨ q = pQBF_qint φ ∨ ∃ i : Fin (2 * φ.m), q = pQBF_gStart φ i false := by
  simp only [pQBFInitState, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hq
  rcases hq with (rfl | rfl) | ⟨i, _, hi⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨i, hi⟩)

private theorem pQBF_nonInit_of_gt (φ : QBF3) {q : Fin (pQBFNumStates φ)}
    (h1 : q ≠ pQBF_qpsi φ) (h2 : q ≠ pQBF_qint φ)
    (h3 : ∀ i : Fin (2 * φ.m), q ≠ pQBF_gStart φ i false) :
    pQBFInitState φ q = false := by
  cases h : pQBFInitState φ q
  · rfl
  · rcases pQBF_initState_val φ h with rfl | rfl | ⟨i, rfl⟩
    · exact False.elim (h1 rfl)
    · exact False.elim (h2 rfl)
    · exact False.elim (h3 i rfl)

private theorem pQBF_clauseTrans_mem (φ : QBF3) {j : Fin φ.clauses.length}
    {δ : RBTransition (pQBFNumStates φ) 1 (pQBFNumData φ) 0}
    (h : δ ∈ pQBFClauseTrans φ j) :
    (δ.src = pQBF_qClause φ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ ∧
      δ.dst = pQBF_qClause φ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ ∧
      (δ.act = .read ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ (pQBF_litOf φ (φ.clauses[j]).l1) ∨
       δ.act = .read ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ (pQBF_litOf φ (φ.clauses[j]).l2) ∨
       δ.act = .read ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ (pQBF_litOf φ (φ.clauses[j]).l3))) ∨
    (δ.src = pQBF_qClause φ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ ∧
      δ.dst = pQBF_qNo1 φ j ∧
      δ.act = .read ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ (pQBF_negLitOf φ (φ.clauses[j]).l1)) ∨
    (δ.src = pQBF_qNo1 φ j ∧ δ.dst = pQBF_qNo2 φ j ∧
      δ.act = .read ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ (pQBF_negLitOf φ (φ.clauses[j]).l2)) ∨
    (δ.src = pQBF_qNo2 φ j ∧ δ.dst = pQBF_qno φ ∧
      δ.act = .read ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ (pQBF_negLitOf φ (φ.clauses[j]).l3)) := by
  simp only [pQBFClauseTrans, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨rfl, rfl, Or.inl rfl⟩
  · exact Or.inl ⟨rfl, rfl, Or.inr (Or.inl rfl)⟩
  · exact Or.inl ⟨rfl, rfl, Or.inr (Or.inr rfl)⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))

private theorem pQBF_gadgetTrans_mem (φ : QBF3) {i : Fin (2 * φ.m)} {val : Bool}
    {δ : RBTransition (pQBFNumStates φ) 1 (pQBFNumData φ) 0}
    (h : δ ∈ pQBFGadgetTrans φ i val) :
    (δ.src = pQBF_gStart φ i val ∧ δ.dst = pQBF_gWrote φ i val ∧
      δ.act = .write ⟨0, Nat.zero_lt_one⟩ (pQBF_litSym φ i val)) ∨
    (δ.src = pQBF_gWrote φ i val ∧ δ.dst = pQBF_gReady φ i val ∧ δ.act = .inc) ∨
    (∃ msg : ValMsg,
      (δ.src = pQBF_gReady φ i val ∧ δ.dst = pQBF_gRead φ i val msg ∧
        δ.act = .read ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩
          (pQBF_msgSym φ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ msg)) ∨
      (δ.src = pQBF_gRead φ i val msg ∧ δ.dst = pQBF_gStart φ i (qbfNextBit i.val val msg).1 ∧
        δ.act = .write ⟨0, Nat.zero_lt_one⟩
          (pQBF_msgSym φ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ (qbfNextBit i.val val msg).2))) := by
  simp only [pQBFGadgetTrans, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with (((h | h) | h) | h)
  · rcases h with rfl | rfl
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  · rcases h with rfl | rfl
    · exact Or.inr (Or.inr ⟨.wait, Or.inl ⟨rfl, rfl, rfl⟩⟩)
    · exact Or.inr (Or.inr ⟨.wait, Or.inr ⟨rfl, rfl, rfl⟩⟩)
  · rcases h with rfl | rfl
    · exact Or.inr (Or.inr ⟨.yes, Or.inl ⟨rfl, rfl, rfl⟩⟩)
    · exact Or.inr (Or.inr ⟨.yes, Or.inr ⟨rfl, rfl, rfl⟩⟩)
  · rcases h with rfl | rfl
    · exact Or.inr (Or.inr ⟨.no, Or.inl ⟨rfl, rfl, rfl⟩⟩)
    · exact Or.inr (Or.inr ⟨.no, Or.inr ⟨rfl, rfl, rfl⟩⟩)

/-- Canonical register `0` of `(pQBF φ)` (`dim = 1`). -/
abbrev pQBF_reg0 (φ : QBF3) : Fin (pQBF φ).dim :=
  ⟨0, Nat.zero_lt_one⟩

private theorem pQBF_trans_cases (φ : QBF3)
    {δ : RBTransition (pQBFNumStates φ) 1 (pQBFNumData φ) 0} (h : δ ∈ (pQBF φ).trans) :
    (∃ j : Fin φ.clauses.length, δ ∈ pQBFClauseTrans φ j) ∨
    δ ∈ pQBFFixedTrans φ ∨
    (∃ (i : Fin (2 * φ.m)) (val : Bool), δ ∈ pQBFGadgetTrans φ i val) := by
  dsimp only [pQBF, pQBFTrans] at h
  rcases List.mem_append.1 h with h1 | hgad
  · rcases List.mem_append.1 h1 with hcl | hfix
    · obtain ⟨j, _, hj⟩ := List.mem_flatMap.1 hcl; exact Or.inl ⟨j, hj⟩
    · exact Or.inr (Or.inl hfix)
  · obtain ⟨⟨i, val⟩, _, hiv⟩ := List.mem_flatMap.1 hgad
    exact Or.inr (Or.inr ⟨i, val, hiv⟩)

private theorem pQBF_first_false {n : Nat} (f : Fin n → Bool)
    (hfail : ¬ (∀ i : Fin n, f i = true)) :
    ∃ j : Fin n, f j = false ∧ ∀ a : Fin n, a.val < j.val → f a = true := by
  induction n with
  | zero => exact False.elim (hfail fun i => Fin.elim0 i)
  | succ n ih =>
    by_cases hpre : ∀ i : Fin n, f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = true
    · refine ⟨⟨n, Nat.lt_succ_self n⟩, ?_, fun a ha => hpre ⟨a.val, ha⟩⟩
      cases hn : f ⟨n, Nat.lt_succ_self n⟩
      · rfl
      · exfalso; apply hfail; intro i
        by_cases hi : i.val < n
        · exact hpre ⟨i.val, hi⟩
        · have : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (Nat.eq_of_le_of_lt_succ (Nat.not_lt.1 hi) i.isLt)
          rw [this, hn]
    · obtain ⟨j, hjf, hja⟩ := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) hpre
      exact ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, hjf, fun a ha => hja ⟨a.val, Nat.lt_trans ha j.isLt⟩ ha⟩

/-- Disjunction of all possible immediate predecessor schemas for covering `(q, k)` in `pQBF φ`. -/
abbrev pQBFStepInv (φ : QBF3) (q : Fin (pQBFNumStates φ)) (k : Nat) : Prop :=
  (∃ j : Fin φ.clauses.length,
    q = pQBF_qClause φ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ ∧
    RBCoverLoc (pQBF φ) (pQBF_qClause φ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, k) ∧
    (RBCanWrite (pQBF φ) k (pQBF_reg0 φ) (pQBF_litOf φ (φ.clauses[j]).l1) ∨
     RBCanWrite (pQBF φ) k (pQBF_reg0 φ) (pQBF_litOf φ (φ.clauses[j]).l2) ∨
     RBCanWrite (pQBF φ) k (pQBF_reg0 φ) (pQBF_litOf φ (φ.clauses[j]).l3))) ∨
  (∃ j : Fin φ.clauses.length,
    q = pQBF_qNo1 φ j ∧ RBCoverLoc (pQBF φ) (pQBF_qClause φ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, k) ∧
    RBCanWrite (pQBF φ) k (pQBF_reg0 φ) (pQBF_negLitOf φ (φ.clauses[j]).l1)) ∨
  (∃ j : Fin φ.clauses.length,
    q = pQBF_qNo2 φ j ∧ RBCoverLoc (pQBF φ) (pQBF_qNo1 φ j, k) ∧
    RBCanWrite (pQBF φ) k (pQBF_reg0 φ) (pQBF_negLitOf φ (φ.clauses[j]).l2)) ∨
  (∃ j : Fin φ.clauses.length,
    q = pQBF_qno φ ∧ RBCoverLoc (pQBF φ) (pQBF_qNo2 φ j, k) ∧
    RBCanWrite (pQBF φ) k (pQBF_reg0 φ) (pQBF_negLitOf φ (φ.clauses[j]).l3)) ∨
  (q = pQBF_qYesInc φ ∧ 0 < k ∧ RBCoverLoc (pQBF φ) (pQBF_qyes φ, k - 1)) ∨
  (q = pQBF_qpsi φ ∧ RBCoverLoc (pQBF φ) (pQBF_qYesInc φ, k)) ∨
  (q = pQBF_qNoInc φ ∧ 0 < k ∧ RBCoverLoc (pQBF φ) (pQBF_qno φ, k - 1)) ∨
  (q = pQBF_qpsi φ ∧ RBCoverLoc (pQBF φ) (pQBF_qNoInc φ, k)) ∨
  (q = pQBF_qint φ ∧ 0 < k ∧ RBCoverLoc (pQBF φ) (pQBF_qint φ, k - 1)) ∨
  (q = pQBF_qerr φ ∧ RBCoverLoc (pQBF φ) (pQBF_qint φ, k) ∧
    RBCanWrite (pQBF φ) k (pQBF_reg0 φ) (pQBF_msgSym φ ⟨2 * φ.m, Nat.lt_succ_self _⟩ .yes)) ∨
  (∃ (i : Fin (2 * φ.m)) (val : Bool),
    q = pQBF_gWrote φ i val ∧ RBCoverLoc (pQBF φ) (pQBF_gStart φ i val, k)) ∨
  (∃ (i : Fin (2 * φ.m)) (val : Bool),
    q = pQBF_gReady φ i val ∧ 0 < k ∧ RBCoverLoc (pQBF φ) (pQBF_gWrote φ i val, k - 1)) ∨
  (∃ (i : Fin (2 * φ.m)) (val : Bool) (msg : ValMsg),
    q = pQBF_gRead φ i val msg ∧ RBCoverLoc (pQBF φ) (pQBF_gReady φ i val, k) ∧
    RBCanWrite (pQBF φ) k (pQBF_reg0 φ) (pQBF_msgSym φ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ msg)) ∨
  (∃ (i : Fin (2 * φ.m)) (val : Bool) (msg : ValMsg),
    q = pQBF_gStart φ i (qbfNextBit i.val val msg).1 ∧ RBCoverLoc (pQBF φ) (pQBF_gRead φ i val msg, k))

/-- Backward coverability inversion specialized to `pQBF φ`. -/
theorem pQBF_cover_inv {φ : QBF3} {q : Fin (pQBFNumStates φ)} {k : Nat}
    (hcov : RBCoverLoc (pQBF φ) (q, k)) (hnon : 0 < k ∨ pQBFInitState φ q = false) :
    pQBFStepInv φ q k := by
  obtain ⟨δ0, hδ0, k', hdst0, hsrc0, hrd0⟩ := rb_coverLoc_inv hcov hnon
  have hstep : ∀ (δ : RBTransition (pQBFNumStates φ) 1 (pQBFNumData φ) 0),
      δ ∈ (pQBF φ).trans → (rbMoveOf δ k').dst = (q, k) → RBCoverLoc (pQBF φ) (δ.src, k') →
      (∀ (off : Fin 1) (r : Fin 1) (d : Fin (pQBFNumData φ)),
        δ.act = .read off r d → off.val ≤ k' ∧ (d = pQBF_d0 φ ∨ RBCanWrite (pQBF φ) (k' - off.val) r d)) →
      pQBFStepInv φ q k := by
    intro δ hδ hdst hsrc hrd
    rcases pQBF_trans_cases φ hδ with ⟨j, hj⟩ | hfix | ⟨i, val, hiv⟩
    · rcases pQBF_clauseTrans_mem φ hj with ⟨hds, hdd, ha⟩ | ⟨hds, hdd, ha⟩ | ⟨hds, hdd, ha⟩ | ⟨hds, hdd, ha⟩
      · refine Or.inl ⟨j, ?_, ?_, ?_⟩
        · rcases ha with h1 | h1 | h1 <;> rw [rbMoveOf, h1] at hdst <;>
            exact ((congrArg Prod.fst hdst).symm.trans hdd)
        · rcases ha with h1 | h1 | h1 <;> rw [rbMoveOf, h1] at hdst <;>
            have hkeq : k' = k := congrArg Prod.snd hdst <;> simpa [hkeq, hds] using hsrc
        · rcases ha with h1 | h1 | h1
          · rw [rbMoveOf, h1] at hdst; have hkeq : k' = k := congrArg Prod.snd hdst; subst hkeq
            exact Or.inl ((hrd _ _ _ h1).2.resolve_left (pQBF_litSym_ne_d0 φ _ _))
          · rw [rbMoveOf, h1] at hdst; have hkeq : k' = k := congrArg Prod.snd hdst; subst hkeq
            exact Or.inr (Or.inl ((hrd _ _ _ h1).2.resolve_left (pQBF_litSym_ne_d0 φ _ _)))
          · rw [rbMoveOf, h1] at hdst; have hkeq : k' = k := congrArg Prod.snd hdst; subst hkeq
            exact Or.inr (Or.inr ((hrd _ _ _ h1).2.resolve_left (pQBF_litSym_ne_d0 φ _ _)))
      · rw [rbMoveOf, ha] at hdst; have hkeq : k' = k := congrArg Prod.snd hdst; subst hkeq
        exact Or.inr (Or.inl ⟨j, (congrArg Prod.fst hdst).symm.trans hdd,
          hds ▸ hsrc, (hrd _ _ _ ha).2.resolve_left (pQBF_litSym_ne_d0 φ _ _)⟩)
      · rw [rbMoveOf, ha] at hdst; have hkeq : k' = k := congrArg Prod.snd hdst; subst hkeq
        exact Or.inr (Or.inr (Or.inl ⟨j, (congrArg Prod.fst hdst).symm.trans hdd,
          hds ▸ hsrc, (hrd _ _ _ ha).2.resolve_left (pQBF_litSym_ne_d0 φ _ _)⟩))
      · rw [rbMoveOf, ha] at hdst; have hkeq : k' = k := congrArg Prod.snd hdst; subst hkeq
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, (congrArg Prod.fst hdst).symm.trans hdd,
          hds ▸ hsrc, (hrd _ _ _ ha).2.resolve_left (pQBF_litSym_ne_d0 φ _ _)⟩)))
    · simp only [pQBFFixedTrans, List.mem_cons, List.not_mem_nil, or_false] at hfix
      rcases hfix with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [rbMoveOf] at hdst
        have hkeq : k' + 1 = k := congrArg Prod.snd hdst
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨(congrArg Prod.fst hdst).symm, by omega, by rwa [show k - 1 = k' by omega]⟩))))
      · simp only [rbMoveOf] at hdst
        have hkeq : k' = k := congrArg Prod.snd hdst; subst hkeq
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(congrArg Prod.fst hdst).symm, hsrc⟩)))))
      · simp only [rbMoveOf] at hdst
        have hkeq : k' + 1 = k := congrArg Prod.snd hdst
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨(congrArg Prod.fst hdst).symm, by omega, by rwa [show k - 1 = k' by omega]⟩))))))
      · simp only [rbMoveOf] at hdst
        have hkeq : k' = k := congrArg Prod.snd hdst; subst hkeq
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨(congrArg Prod.fst hdst).symm, hsrc⟩)))))))
      · simp only [rbMoveOf] at hdst
        have hkeq : k' + 1 = k := congrArg Prod.snd hdst
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨(congrArg Prod.fst hdst).symm, by omega, by rwa [show k - 1 = k' by omega]⟩))))))))
      · simp only [rbMoveOf] at hdst
        have hkeq : k' = k := congrArg Prod.snd hdst; subst hkeq
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨(congrArg Prod.fst hdst).symm, hsrc,
            (hrd _ _ _ rfl).2.resolve_left (pQBF_msgSym_ne_d0 φ _ _)⟩)))))))))
    · rcases pQBF_gadgetTrans_mem φ hiv with ⟨hds, hdd, ha⟩ | ⟨hds, hdd, ha⟩ | ⟨msg, ⟨hds, hdd, ha⟩ | ⟨hds, hdd, ha⟩⟩
      · rw [rbMoveOf, ha] at hdst; have hkeq : k' = k := congrArg Prod.snd hdst; subst hkeq
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨i, val, (congrArg Prod.fst hdst).symm.trans hdd, hds ▸ hsrc⟩))))))))))
      · rw [rbMoveOf, ha] at hdst; have hkeq : k' + 1 = k := congrArg Prod.snd hdst
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨i, val, (congrArg Prod.fst hdst).symm.trans hdd, by omega,
            by rw [show k - 1 = k' by omega]; exact hds ▸ hsrc⟩)))))))))))
      · rw [rbMoveOf, ha] at hdst; have hkeq : k' = k := congrArg Prod.snd hdst; subst hkeq
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨i, val, msg, (congrArg Prod.fst hdst).symm.trans hdd, hds ▸ hsrc,
            (hrd _ _ _ ha).2.resolve_left (pQBF_msgSym_ne_d0 φ _ _)⟩))))))))))))
      · rw [rbMoveOf, ha] at hdst; have hkeq : k' = k := congrArg Prod.snd hdst; subst hkeq
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨i, val, msg, (congrArg Prod.fst hdst).symm.trans hdd, hds ▸ hsrc⟩))))))))))))
  exact hstep δ0 hδ0 hdst0 hsrc0 hrd0

/-- Backward `RBCanWrite` inversion specialized to `pQBF φ`. -/
theorem pQBF_canWrite_inv {φ : QBF3} {k : Nat} {d : Fin (pQBFNumData φ)}
    (hw : RBCanWrite (pQBF φ) k (pQBF_reg0 φ) d) :
    (∃ (i : Fin (2 * φ.m)) (val : Bool),
      d = pQBF_litSym φ i val ∧ RBCoverLoc (pQBF φ) (pQBF_gStart φ i val, k)) ∨
    (d = pQBF_msgSym φ ⟨0, Nat.zero_lt_succ _⟩ .yes ∧ RBCoverLoc (pQBF φ) (pQBF_qYesInc φ, k)) ∨
    (d = pQBF_msgSym φ ⟨0, Nat.zero_lt_succ _⟩ .no ∧ RBCoverLoc (pQBF φ) (pQBF_qNoInc φ, k)) ∨
    (∃ (i : Fin (2 * φ.m)) (val : Bool) (msg : ValMsg),
      d = pQBF_msgSym φ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ (qbfNextBit i.val val msg).2 ∧
      RBCoverLoc (pQBF φ) (pQBF_gRead φ i val msg, k)) := by
  obtain ⟨δ0, hδ0, hact0, hsrc0⟩ := (rbCanWrite_iff_exists_src (pQBF φ) k (pQBF_reg0 φ) d).1 hw
  have hstep : ∀ (δ : RBTransition (pQBFNumStates φ) 1 (pQBFNumData φ) 0),
      δ ∈ (pQBF φ).trans → δ.act = .write ⟨0, Nat.zero_lt_one⟩ d → RBCoverLoc (pQBF φ) (δ.src, k) →
      (∃ (i : Fin (2 * φ.m)) (val : Bool),
        d = pQBF_litSym φ i val ∧ RBCoverLoc (pQBF φ) (pQBF_gStart φ i val, k)) ∨
      (d = pQBF_msgSym φ ⟨0, Nat.zero_lt_succ _⟩ .yes ∧ RBCoverLoc (pQBF φ) (pQBF_qYesInc φ, k)) ∨
      (d = pQBF_msgSym φ ⟨0, Nat.zero_lt_succ _⟩ .no ∧ RBCoverLoc (pQBF φ) (pQBF_qNoInc φ, k)) ∨
      (∃ (i : Fin (2 * φ.m)) (val : Bool) (msg : ValMsg),
        d = pQBF_msgSym φ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ (qbfNextBit i.val val msg).2 ∧
        RBCoverLoc (pQBF φ) (pQBF_gRead φ i val msg, k)) := by
    intro δ hδ hact hsrc
    rcases pQBF_trans_cases φ hδ with ⟨j, hj⟩ | hfix | ⟨i, val, hiv⟩
    · rcases pQBF_clauseTrans_mem φ hj with ⟨_, _, ha⟩ | ⟨_, _, ha⟩ | ⟨_, _, ha⟩ | ⟨_, _, ha⟩
      · rcases ha with h1 | h1 | h1 <;> rw [h1] at hact <;> cases hact
      · rw [ha] at hact; cases hact
      · rw [ha] at hact; cases hact
      · rw [ha] at hact; cases hact
    · simp only [pQBFFixedTrans, List.mem_cons, List.not_mem_nil, or_false] at hfix
      rcases hfix with rfl | rfl | rfl | rfl | rfl | rfl <;> try cases hact
      · exact Or.inr (Or.inl ⟨rfl, hsrc⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, hsrc⟩))
    · rcases pQBF_gadgetTrans_mem φ hiv with ⟨hds, _, ha⟩ | ⟨_, _, ha⟩ | ⟨msg, ⟨_, _, ha⟩ | ⟨hds, _, ha⟩⟩
      · rw [ha] at hact; cases hact; exact Or.inl ⟨i, val, rfl, hds ▸ hsrc⟩
      · rw [ha] at hact; cases hact
      · rw [ha] at hact; cases hact
      · rw [ha] at hact; cases hact; exact Or.inr (Or.inr (Or.inr ⟨i, val, msg, rfl, hds ▸ hsrc⟩))
  exact hstep δ0 hδ0 hact0 hsrc0

/-- Value-based criterion proving `pQBFInitState φ q = false`. -/
theorem pQBF_initState_false_of_val (φ : QBF3) {q : Fin (pQBFNumStates φ)}
    (h1 : q.val ≠ 0) (h2 : q.val ≠ 3 * φ.clauses.length + 4)
    (h3 : ∀ i : Fin (2 * φ.m), q.val ≠ 3 * φ.clauses.length + 6 + 12 * i.val) :
    pQBFInitState φ q = false := by
  apply pQBF_nonInit_of_gt
  · intro h; exact h1 (by have := congrArg Fin.val h; simpa [pQBF_qpsi, pQBF_qClause] using this)
  · intro h; exact h2 (by have := congrArg Fin.val h; simpa [pQBF_qint] using this)
  · intro i h; exact h3 i (by have := congrArg Fin.val h; simpa [pQBF_gStart, boolBit] using this)

/-- **Clause Evaluator Correctness (`BMSW22 Lemma 24`).**
If `(q_ψ, k)` is coverable and the writable literal symbols at round `k` match valuation `ν`,
then `(q_yes, k)` is coverable iff `ν ⊨ ψ`, and `(q_no, k)` is coverable iff `ν ⊨ ¬ψ`. -/
theorem pQBF_lemma24 (φ : QBF3) (k : Nat) (ν : Fin (2 * φ.m) → Bool)
    (hqψ : RBCoverLoc (pQBF φ) (pQBF_qpsi φ, k))
    (hν : ∀ i : Fin (2 * φ.m), ∀ val : Bool,
      RBCanWrite (pQBF φ) k (pQBF_reg0 φ) (pQBF_litSym φ i val) ↔ ν i = val) :
    (RBCoverLoc (pQBF φ) (pQBF_qyes φ, k) ↔ evalQBFMatrix φ ν = true) ∧
    (RBCoverLoc (pQBF φ) (pQBF_qno φ, k) ↔ evalQBFMatrix φ ν = false) := by
  have hun : (pQBF φ).Uninitialized := pQBF_uninit φ
  have hprefix : ∀ (c : Nat) (hc : c ≤ φ.clauses.length),
      RBCoverLoc (pQBF φ) (pQBF_qClause φ ⟨c, Nat.lt_succ_of_le hc⟩, k) ↔
        ∀ a : Fin φ.clauses.length, a.val < c → evalQBFClause ν (φ.clauses[a]) = true := by
    intro c
    induction c with
    | zero => intro _; exact ⟨fun _ _ ha => by omega, fun _ => hqψ⟩
    | succ c ih =>
      intro hc
      have hcLe : c ≤ φ.clauses.length := Nat.le_of_lt hc
      let jc : Fin φ.clauses.length := ⟨c, hc⟩
      constructor
      · intro hcov
        have hnon : pQBFInitState φ (pQBF_qClause φ ⟨c + 1, Nat.succ_lt_succ hc⟩) = false :=
          pQBF_initState_false_of_val φ (by simp [pQBF_qClause])
            (by simp [pQBF_qClause]; omega) (fun i => by simp [pQBF_qClause]; omega)
        rcases pQBF_cover_inv hcov (Or.inr hnon) with
          ⟨j, hq, hsrc, hw⟩ | ⟨j, hq, _⟩ | ⟨j, hq, _⟩ | ⟨j, hq, _⟩ |
          ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ |
          ⟨i, val, hq, _⟩ | ⟨i, val, hq, _⟩ | ⟨i, val, msg, hq, _⟩ | ⟨i, val, msg, hq, _⟩
        · have hjEq : j = jc := (Fin.ext (by
            have := congrArg Fin.val hq; simp [pQBF_qClause] at this; exact this)).symm
          subst hjEq
          have hprev := (ih hcLe).1 hsrc
          intro a ha
          by_cases hac : a.val = c
          · have haEq : a = jc := Fin.ext hac; subst haEq
            have hlit : ∀ l : QBFLit (2 * φ.m),
                RBCanWrite (pQBF φ) k (pQBF_reg0 φ) (pQBF_litOf φ l) → evalQBFLit ν l = true := by
              intro l hwl
              have hνl := (hν l.var l.pos).1 (by simpa [pQBF_litOf] using hwl)
              simp only [evalQBFLit]; cases hp : l.pos <;> simp_all
            rcases hw with h1 | h2 | h3
            · rw [evalQBFClause, Bool.or_eq_true, Bool.or_eq_true]
              exact Or.inl (Or.inl (hlit _ h1))
            · rw [evalQBFClause, Bool.or_eq_true, Bool.or_eq_true]
              exact Or.inl (Or.inr (hlit _ h2))
            · rw [evalQBFClause, Bool.or_eq_true, Bool.or_eq_true]
              exact Or.inr (hlit _ h3)
          · exact hprev a (by omega)
        all_goals
          exfalso; have hv := congrArg Fin.val hq
          simp [pQBF_qClause, pQBF_qNo1, pQBF_qNo2, pQBF_qno, pQBF_qYesInc, pQBF_qpsi,
            pQBF_qNoInc, pQBF_qint, pQBF_qerr, pQBF_gWrote, pQBF_gReady, pQBF_gRead, pQBF_gStart] at hv
          try omega
      · intro hall
        have hprev := (ih hcLe).2 (fun a ha => hall a (Nat.lt_succ_of_lt ha))
        have hcSat := hall jc (Nat.lt_succ_self c)
        simp only [evalQBFClause, Bool.or_eq_true] at hcSat
        have hstepLit : ∀ l : QBFLit (2 * φ.m), evalQBFLit ν l = true →
            RBCanWrite (pQBF φ) k (pQBF_reg0 φ) (pQBF_litOf φ l) := fun l hl =>
          (hν l.var l.pos).2 (by simp only [evalQBFLit] at hl; cases hp : l.pos <;> simp_all)
        rcases hcSat with (hl1 | hl2) | hl3
        · exact uninit_rb_step_read_cover hun
            (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2
              ⟨jc, List.mem_finRange jc, List.mem_cons_self⟩)))
            rfl (Nat.zero_le k) hprev (hstepLit _ hl1)
        · exact uninit_rb_step_read_cover hun
            (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2
              ⟨jc, List.mem_finRange jc, List.mem_cons_of_mem _ List.mem_cons_self⟩)))
            rfl (Nat.zero_le k) hprev (hstepLit _ hl2)
        · exact uninit_rb_step_read_cover hun
            (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2
              ⟨jc, List.mem_finRange jc, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)))
            rfl (Nat.zero_le k) hprev (hstepLit _ hl3)
  have hmatIff : (∀ a : Fin φ.clauses.length, evalQBFClause ν (φ.clauses[a]) = true) ↔
      evalQBFMatrix φ ν = true := by
    simp only [evalQBFMatrix, List.all_eq_true]
    exact ⟨fun h x hx => by obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hx; exact h ⟨a, ha⟩,
      fun h a => h (φ.clauses[a]) (List.getElem_mem a.isLt)⟩
  refine ⟨(hprefix φ.clauses.length (Nat.le_refl _)).trans
    ⟨fun h => hmatIff.1 (fun a => h a a.isLt), fun h a _ => hmatIff.2 h a⟩, ?_⟩
  have hqnoNon : pQBFInitState φ (pQBF_qno φ) = false :=
    pQBF_initState_false_of_val φ (by simp [pQBF_qno]) (by simp [pQBF_qno])
      (fun i => by simp [pQBF_qno]; omega)
  have hqNo1Non : ∀ j : Fin φ.clauses.length, pQBFInitState φ (pQBF_qNo1 φ j) = false := fun j =>
    pQBF_initState_false_of_val φ (by simp [pQBF_qNo1]) (by simp [pQBF_qNo1]; omega)
      (fun i => by simp [pQBF_qNo1]; omega)
  have hqNo2Non : ∀ j : Fin φ.clauses.length, pQBFInitState φ (pQBF_qNo2 φ j) = false := fun j =>
    pQBF_initState_false_of_val φ (by simp [pQBF_qNo2]) (by simp [pQBF_qNo2]; omega)
      (fun i => by simp [pQBF_qNo2]; omega)
  constructor
  · intro hcov
    have ⟨j, hsrc3, hw3⟩ : ∃ j : Fin φ.clauses.length, RBCoverLoc (pQBF φ) (pQBF_qNo2 φ j, k) ∧
        RBCanWrite (pQBF φ) k (pQBF_reg0 φ) (pQBF_negLitOf φ (φ.clauses[j]).l3) := by
      rcases pQBF_cover_inv hcov (Or.inr hqnoNon) with
        ⟨j, hq, _⟩ | ⟨j, hq, _⟩ | ⟨j, hq, _⟩ | ⟨j, _, hs, hw⟩ |
        ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ |
        ⟨i, val, hq, _⟩ | ⟨i, val, hq, _⟩ | ⟨i, val, msg, hq, _⟩ | ⟨i, val, msg, hq, _⟩
      · exfalso; have hv := congrArg Fin.val hq; simp [pQBF_qno, pQBF_qClause] at hv; omega
      · exfalso; have hv := congrArg Fin.val hq; simp [pQBF_qno, pQBF_qNo1] at hv; omega
      · exfalso; have hv := congrArg Fin.val hq; simp [pQBF_qno, pQBF_qNo2] at hv; omega
      · exact ⟨j, hs, hw⟩
      all_goals
        exfalso; have hv := congrArg Fin.val hq
        simp [pQBF_qno, pQBF_qYesInc, pQBF_qpsi, pQBF_qClause, pQBF_qNoInc, pQBF_qint, pQBF_qerr,
          pQBF_gWrote, pQBF_gReady, pQBF_gRead, pQBF_gStart] at hv
        try omega
    have ⟨hsrc2, hw2⟩ : RBCoverLoc (pQBF φ) (pQBF_qNo1 φ j, k) ∧
        RBCanWrite (pQBF φ) k (pQBF_reg0 φ) (pQBF_negLitOf φ (φ.clauses[j]).l2) := by
      rcases pQBF_cover_inv hsrc3 (Or.inr (hqNo2Non j)) with
        ⟨j', hq, _⟩ | ⟨j', hq, _⟩ | ⟨j', hq, hs, hw⟩ | ⟨j', hq, _⟩ |
        ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ |
        ⟨i, val, hq, _⟩ | ⟨i, val, hq, _⟩ | ⟨i, val, msg, hq, _⟩ | ⟨i, val, msg, hq, _⟩
      · exfalso; have hv := congrArg Fin.val hq; simp [pQBF_qNo2, pQBF_qClause] at hv; omega
      · exfalso; have hv := congrArg Fin.val hq; simp [pQBF_qNo2, pQBF_qNo1] at hv; omega
      · have hjEq : j' = j := (Fin.ext (by have := congrArg Fin.val hq; simp [pQBF_qNo2] at this; exact this)).symm
        subst hjEq; exact ⟨hs, hw⟩
      all_goals
        exfalso; have hv := congrArg Fin.val hq
        simp [pQBF_qNo2, pQBF_qno, pQBF_qYesInc, pQBF_qpsi, pQBF_qClause, pQBF_qNoInc, pQBF_qint,
          pQBF_qerr, pQBF_gWrote, pQBF_gReady, pQBF_gRead, pQBF_gStart] at hv
        try omega
    have hw1 : RBCanWrite (pQBF φ) k (pQBF_reg0 φ) (pQBF_negLitOf φ (φ.clauses[j]).l1) := by
      rcases pQBF_cover_inv hsrc2 (Or.inr (hqNo1Non j)) with
        ⟨j', hq, _⟩ | ⟨j', hq, _, hw⟩ | ⟨j', hq, _⟩ | ⟨j', hq, _⟩ |
        ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ |
        ⟨i, val, hq, _⟩ | ⟨i, val, hq, _⟩ | ⟨i, val, msg, hq, _⟩ | ⟨i, val, msg, hq, _⟩
      · exfalso; have hv := congrArg Fin.val hq; simp [pQBF_qNo1, pQBF_qClause] at hv; omega
      · have hjEq : j' = j := (Fin.ext (by have := congrArg Fin.val hq; simp [pQBF_qNo1] at this; exact this)).symm
        subst hjEq; exact hw
      all_goals
        exfalso; have hv := congrArg Fin.val hq
        simp [pQBF_qNo1, pQBF_qNo2, pQBF_qno, pQBF_qYesInc, pQBF_qpsi, pQBF_qClause, pQBF_qNoInc,
          pQBF_qint, pQBF_qerr, pQBF_gWrote, pQBF_gReady, pQBF_gRead, pQBF_gStart] at hv
        try omega
    have hfalseLit : ∀ l : QBFLit (2 * φ.m),
        RBCanWrite (pQBF φ) k (pQBF_reg0 φ) (pQBF_negLitOf φ l) → evalQBFLit ν l = false := by
      intro l hwl
      have hνl := (hν l.var (!l.pos)).1 (by simpa [pQBF_negLitOf] using hwl)
      simp only [evalQBFLit]; cases hp : l.pos <;> simp_all
    have hcf : evalQBFClause ν (φ.clauses[j]) = false := by
      have h1 := hfalseLit _ hw1; have h2 := hfalseLit _ hw2; have h3 := hfalseLit _ hw3
      rw [evalQBFClause, h1, h2, h3]; rfl
    cases hm : evalQBFMatrix φ ν
    · rfl
    · have := List.all_eq_true.1 hm (φ.clauses[j]) (List.getElem_mem j.isLt)
      rw [hcf] at this; cases this
  · intro hm
    have hnot : ¬ (∀ a : Fin φ.clauses.length, evalQBFClause ν (φ.clauses[a]) = true) := by
      intro h; have := hmatIff.1 h; rw [hm] at this; cases this
    obtain ⟨j, hjf, hja⟩ := pQBF_first_false (fun a => evalQBFClause ν (φ.clauses[a])) hnot
    have hcovJ := (hprefix j.val (Nat.le_of_lt j.isLt)).2 hja
    have hnegLit : ∀ l : QBFLit (2 * φ.m), evalQBFLit ν l = false →
        RBCanWrite (pQBF φ) k (pQBF_reg0 φ) (pQBF_negLitOf φ l) := fun l hl =>
      (hν l.var (!l.pos)).2 (by simp only [evalQBFLit] at hl; cases hp : l.pos <;> simp_all)
    simp only [evalQBFClause, Bool.or_eq_false_iff] at hjf
    have hno1 := uninit_rb_step_read_cover hun
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2
        ⟨j, List.mem_finRange j, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))⟩)))
      rfl (Nat.zero_le k) hcovJ (hnegLit _ hjf.1.1)
    have hno2 := uninit_rb_step_read_cover hun
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2
        ⟨j, List.mem_finRange j, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)))⟩)))
      rfl (Nat.zero_le k) hno1 (hnegLit _ hjf.1.2)
    exact uninit_rb_step_read_cover hun
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2
        ⟨j, List.mem_finRange j, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))⟩)))
      rfl (Nat.zero_le k) hno2 (hnegLit _ hjf.2)

end PQBFReduction

end PNP.Waldburger23RoundBasedQBFCore
